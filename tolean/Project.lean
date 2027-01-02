import tolean.Chain.Emit
import tolean.TypeScript.Translate
import tolean.TypeScript.Certify
import tolean.TypeScript.ModuleResolution
import tolean.Go.Translate
import tolean.Go.Certify
import tolean.Sql.Translate

/-!
The project file, `tolean.json`. It lists what to translate, so that
`tolean translate` builds a whole project without file names on the command
line.

Each language has an object. Its settings apply to every source, `sources`
lists globs, and `overrides` changes settings for the files its own `sources`
match. Each language groups the matched files into the unit it translates: a
TypeScript file, a Go package (the files of one directory), or a SQL query
file. Settings resolve per unit: first the language's own, then each
override that matches one of the unit's files, in order, so the last value
wins.

A glob is a path in which `*` matches within one directory and `**` matches
any number of directories. Files are taken in sorted order, so migrations
replay in order.
-/
namespace tolean.Project

open Lean (Json)

/-! ### Globs -/

/-- `*` in one path segment matches any run of characters. -/
partial def segmentMatch (pat name : List Char) : Bool :=
  match pat, name with
  | [], [] => true
  | '*' :: ps, ns => segmentMatch ps ns || (match ns with | _ :: rest => segmentMatch pat rest | [] => false)
  | p :: ps, n :: ns => p == n && segmentMatch ps ns
  | _, _ => false

/-- `**` matches any number of segments. -/
partial def globMatch : List String → List String → Bool
  | [], [] => true
  | "**" :: ps, segs => globMatch ps segs || (match segs with | _ :: rest => globMatch ("**" :: ps) rest | [] => false)
  | p :: ps, s :: segs => segmentMatch p.toList s.toList && globMatch ps segs
  | _, _ => false

def segments (path : String) : List String :=
  (path.splitOn "/").filter (· != "") |>.filter (· != ".")

def fits (glob path : String) : Bool := globMatch (segments glob) (segments path)

/-- Every file under the project root, as a relative path, without build and
tool directories. -/
def projectFiles (root : System.FilePath) : IO (List String) := do
  let skip := [".lake", ".git", "node_modules"]
  let all ← root.walkDir fun p => return !skip.contains (p.fileName.getD "")
  let rootStr := root.toString
  let rel := all.toList.filterMap fun (p : System.FilePath) =>
    let s := p.toString
    let s := if s.startsWith (rootStr ++ "/") then (s.drop (rootStr.length + 1)).toString else s
    if s.startsWith "./" then some (s.drop 2).toString else some (s : String)
  rel.filterMapM fun (s : String) => do
    if ← (root / s).isDir then return none else return some s

/-- The files that `globs` match, sorted and without duplicates. -/
def expand (files : List String) (globs : List String) : List String :=
  (files.filter fun f => globs.any (fits · f)).mergeSort (· < ·) |>.eraseDups

/-! ### Settings -/

def strings (j : Json) (key : String) : List String :=
  (j.getObjValAs? (List String) key).toOption.getD []

def string? (j : Json) (key : String) : Option String := (j.getObjValAs? String key).toOption

def bool (j : Json) (key : String) (default : Bool) : Bool :=
  (j.getObjValAs? Bool key).toOption.getD default

/-- The settings of a unit whose files are `unitFiles`. -/
def settings (lang : Json) (unitFiles : List String) : Json := Id.run do
  let strip (j : Json) : Json := match j with
    | .obj kvs => .obj ((kvs.erase "sources").erase "overrides")
    | j => j
  let mut s := strip lang
  let overrides := (lang.getObjValAs? (List Json) "overrides").toOption.getD []
  for o in overrides do
    if unitFiles.any fun f => (strings o "sources").any (fits · f) then
      s := s.mergeObj (strip o)
  return s

/-! ### Units -/

def dirOf (path : String) : String :=
  match (segments path).dropLast with
  | [] => ""
  | ds => "/".intercalate ds ++ "/"

def stem (path : String) : String :=
  let name := ((segments path).getLast?).getD path
  ((name.splitOn ".").head?).getD name

/-- A component of a Lean name, in `«»` when Lean would not read it as one,
as for `my-lib` or `end`. -/
def nameSegment (s : String) : String :=
  let plain := match s.toList with
    | c :: cs => (c.isAlpha || c == '_') && cs.all fun c => c.isAlphanum || c == '_' || c == '\''
    | [] => false
  if plain && !TypeScript.Translate.leanReserved.contains s then s else s!"«{s}»"

/-- `src/sensor/Raise.lean` has the namespace `src.sensor.Raise`. -/
def namespaceOf (output : String) : String :=
  ".".intercalate ((segments ((output.dropEnd 5).toString)).map nameSegment)

/-- The Lean module of the file `path`, as Lake names it: its path from
`moduleRoot`, the directory that the Lean package's module names start from.
Both paths are relative to the project root. -/
def moduleOf (moduleRoot path : String) : Except String String := do
  let root := segments moduleRoot
  let parts := segments ((path.dropEnd 5).toString)
  unless root.isPrefixOf parts && root.length < parts.length do
    throw s!"{path} is not under the moduleRoot '{moduleRoot}'"
  return ".".intercalate ((parts.drop root.length).map nameSegment)

/-- One file to write, or one to remove because it is stale. -/
inductive Write where
  | file (path text : String)
  | remove (path : String)

def certPath (output : String) : String := (output.dropEnd 5).toString ++ "Cert.lean"

def ok {A : Type} (e : Except String A) : IO A :=
  match e with
  | .ok v => return v
  | .error m => throw (IO.userError m)

/-- One translation unit, with its resolved settings: a TypeScript file, a Go
  package or a SQL query file. -/
inductive Job where
  | typescript (settings : Json) (source : String)
  | go (settings : Json) (files : List String)
  | sql (settings : Json) (queryFile : String) (migrations : List String)

/-- The units that the project file asks for, given every file in the project. -/
def units (config : Json) (files : List String) : List Job := Id.run do
  let mut out : List Job := []
  if let .ok ts := config.getObjVal? "typescript" then
    for f in expand files (strings ts "sources") do
      out := out ++ [.typescript (settings ts [f]) f]
  if let .ok go := config.getObjVal? "go" then
    let matched := expand files (strings go "sources")
    for dir in (matched.map dirOf).eraseDups do
      let pkg := matched.filter (dirOf · == dir)
      out := out ++ [.go (settings go pkg) pkg]
  if let .ok sql := config.getObjVal? "sql" then
    for f in expand files (strings sql "sources") do
      let s := settings sql [f]
      out := out ++ [.sql s f (expand files (strings s "migrations"))]
  return out

/-- Resolve the project-wide tsconfig setting before per-file translation. -/
def configuredUnits (config : Json) (files : List String) (tsconfig : Option Json) :
    Except String (List Job) :=
  (units config files).mapM fun
    | .typescript s f => do
      if tsconfig.isNone then
        if let .ok value := s.getObjVal? "moduleResolution" then
          unless value matches .str _ do
            throw "tolean.json: typescript.moduleResolution must be a string"
      let resolution ← TypeScript.ModuleResolution.setting tsconfig (string? s "moduleResolution")
      let name := match resolution with
        | .explicit => "explicit"
        | .bundler => "bundler"
        | .node => "node16"
      return .typescript (s.mergeObj (Json.mkObj [("moduleResolution", Json.str name)])) f
    | j => pure j

/-- Replace import specifiers only after parsing, so spans still refer to the
original text. The interpreter and translator see concrete relative paths. -/
def resolvedImports (s : Json) (files : List String) (source text : String)
    (target : TypeScript.Edition) : Except String (List (String × String)) := do
  let m ← (TypeScript.Syntax.parse text target).mapError (·.render source)
  let mode := TypeScript.ModuleResolution.mode ((string? s "moduleResolution").getD "")
  let mut out := []
  let specifiers := m.decls.filterMap fun
    | .import span _ path | .exports span _ (some path) => some (span, path)
    | _ => none
  for (span, path) in specifiers do
    -- Keep the existing translator's diagnostics for explicit-only projects.
    if mode == .explicit && !(path.endsWith ".d.ts") then continue
    let resolved ← (TypeScript.ModuleResolution.resolve mode files source path).mapError fun e =>
      s!"{source}:{span.start.line}:{span.start.col}: {e}"
    let relative := "./" ++ String.join (List.replicate (segments source).dropLast.length "../") ++ resolved
    out := out ++ [(path, relative)]
  return out

/-- The files that a unit reads. -/
def Job.sources : Job → List String
  | .typescript _ f => [f]
  | .go _ fs => fs
  | .sql _ f ms => ms ++ [f]

/-- A unit's translation: the output path, its Lean module and namespace, and
the Lean text. For a TypeScript file, `exports` is what it exports, and
`imports` are the files that it imports from and the files that those import
from. Its meaning depends on all of them, so its manifest lists them among its
sources. -/
structure Translation where
  output : String
  module : String
  ns : String
  lean : String
  exports : Option TypeScript.Translate.ModuleExports := none
  imports : List String := []

/-- The names of the sqlc queries in a file: each `-- name: X` line. -/
def queryNames (text : String) : List String :=
  (text.splitOn "\n").filterMap fun line =>
    match (line.trimAscii.toString.splitOn " ").filter (· != "") with
    | "--" :: "name:" :: n :: _ => some n
    | _ => none

/-- A unit's resolved settings. -/
def Job.settings : Job → Json
  | .typescript s _ | .go s _ | .sql s _ _ => s

/-- The file that a unit writes: its `output` setting, or the default next to
its source. -/
def Job.output : Job → String
  | .typescript s source => (string? s "output").getD s!"{dirOf source}{(stem source).capitalize}.lean"
  | .go s files =>
    let dir := dirOf (files.head!)
    let pkgName := ((segments dir).getLast?).getD "Package"
    (string? s "output").getD s!"{dir}{pkgName.capitalize}.lean"
  | .sql s queryFile _ => (string? s "output").getD s!"{dirOf queryFile}{(stem queryFile).capitalize}.lean"

/-- The directory that the Lean package's module names start from. -/
def Job.moduleRoot (u : Job) : String :=
  (string? u.settings "moduleRoot").getD ""

/-- The options of a Go unit: its `roots`, or the exported functions of the
package when it names none. -/
def goConfig (s : Json) (sources : List (String × String)) : Except String Go.Translate.Config := do
  let roots ← match strings s "roots" with
    | [] => Go.Translate.exportedFunctions sources
    | rs => pure rs
  return { roots, eraseTypes := strings s "eraseTypes", erasePackages := strings s "erasePackages" }

/-- Translate one unit, given the text of each file it reads. This does no IO,
so the playground runs it in the browser. -/
def translateUnit (u : Job) (read : String → Except String String)
    (deps : List (String × TypeScript.Translate.Dependency) := []) (files : List String := []) :
    Except String Translation := do
  let output := u.output
  let module ← moduleOf u.moduleRoot output
  let ns := (string? u.settings "namespace").getD (namespaceOf output)
  match u with
  | .typescript s source =>
    let targetName := (string? s "target").getD TypeScript.Edition.default.name
    let some target := TypeScript.Edition.parse? targetName
      | throw s!"{source}: unknown target '{targetName}'"
    let text ← read source
    let resolved ← resolvedImports s files source text target
    let t ← TypeScript.Translate.translateWith source text ns target deps resolved (project := true)
    return { output, module, ns, lean := t.lean, exports := some t.exports, imports := t.imports }
  | .go s files =>
    let sources ← files.mapM fun f => return (f, ← read f)
    let cfg ← goConfig s sources
    let (_, ns) ← Go.Translate.parseNamespace ns
    return { output, module, ns, lean := ← Go.Translate.translate sources cfg ns }
  | .sql s queryFile migrations =>
    let text ← read queryFile
    let queries := match strings s "queries" with
      | [] => queryNames text
      | qs => qs
    let migrationTexts ← migrations.mapM fun f => return (f, ← read f)
    return { output, module, ns, lean := ← Sql.Translate.translate migrationTexts [(queryFile, text)] queries ns }

/-- The TypeScript files of the project that `source` imports from, as the
parser reads it for the edition `target`. -/
def typescriptImports (sources : List String) (read : String → Except String String)
    (target : TypeScript.Edition) (source : String) (s : Json) (files : List String) : List String :=
  match read source with
  | .error _ => []
  | .ok text =>
    match TypeScript.Syntax.parse text target with
    | .error _ => []
    | .ok m =>
      let resolved := (resolvedImports s files source text target).toOption.getD []
      let m := { m with decls := m.decls.map fun
        | .import sp names path => .import sp names ((resolved.lookup path).getD path)
        | .exports sp names (some path) => .exports sp names (some ((resolved.lookup path).getD path))
        | d => d }
      (TypeScript.Translate.importedFiles source m).filter sources.contains

/-- The edition that a unit's settings name, or the default one. -/
def Job.edition : Job → TypeScript.Edition
  | .typescript s _ =>
    ((string? s "target").bind TypeScript.Edition.parse?).getD TypeScript.Edition.default
  | _ => TypeScript.Edition.default

/-- The units, with each TypeScript file after the files it imports from, and
an error for each TypeScript file that an import cycle leaves out. -/
def typescriptOrder (jobs : List Job) (read : String → Except String String) (files : List String := []) :
    List Job × List (Job × String) := Id.run do
  let ts := jobs.filter (· matches .typescript ..)
  let others := jobs.filter fun j => !(j matches .typescript ..)
  let sources := ts.flatMap Job.sources
  let imports := ts.map fun j =>
    (j, j.sources.flatMap fun f => typescriptImports sources read j.edition f j.settings files)
  -- Kahn's algorithm: take a file when every file it imports is taken.
  let mut done : List String := []
  let mut ordered : List Job := []
  let mut left := imports
  for _ in ts do
    let (ready, rest) := left.partition fun (_, is) => is.all done.contains
    if ready.isEmpty then break
    ordered := ordered ++ ready.map (·.1)
    done := done ++ ready.flatMap (·.1.sources)
    left := rest
  let cycle := ", ".intercalate (left.flatMap (·.1.sources))
  return (ordered ++ others,
    left.map fun (j, _) => (j, s!"{", ".intercalate j.sources}: an import cycle, or an import of a file in one: {cycle}"))

/-- The error for a unit that writes the same file as a unit before it in
`jobs`. The two would overwrite each other, as `foo.ts` and `foo.node.ts` both
write `Foo.lean` by default. -/
def outputClash (jobs : List Job) (u : Job) : Option String := do
  let first ← jobs.find? (·.output == u.output)
  if first.sources == u.sources then none
  some (s!"{", ".intercalate u.sources} and {", ".intercalate first.sources} both translate to " ++
    s!"{u.output}; set output for one of them")

/-- Translate every unit. A TypeScript file comes after the files it imports
from, and it sees what they export. -/
def translateAll (jobs : List Job) (read : String → Except String String) (files : List String := []) :
    List (Job × Except String Translation) := Id.run do
  let (ordered, cyclic) := typescriptOrder jobs read files
  let mut deps : List (String × TypeScript.Translate.Dependency) := []
  let mut out : List (Job × Except String Translation) := []
  for j in ordered do
    let t : Except String Translation := match outputClash ordered j with
      | some e => .error e
      | none => translateUnit j read deps files
    if let (.typescript _ source, .ok tr) := (j, t) then
      if let some exports := tr.exports then
        deps := deps ++ [(source, { module := tr.module, ns := tr.ns, exports, imports := tr.imports })]
    out := out ++ [(j, t)]
  return out ++ cyclic.map fun (j, e) => (j, .error e)

/-- The language name and target that a unit's manifest records. -/
def Job.chainLanguage : Job → String × Option String
  | .typescript s _ =>
    ("typescript", some ((string? s "target").getD TypeScript.Edition.default.name))
  | .go .. => ("go", none)
  | .sql .. => ("sql", some "PostgreSQL 18")

/-- What one unit writes: its Lean file and manifest, and for a TypeScript
file or a Go package with `certify`, its certificate. -/
def unitWrites (u : Job) (read : String → Except String String) (result : Except String Translation)
    (proofs : List Chain.Obligation := [])
    (configInputs : List (String × String) := [])
    (results : List (Job × Except String Translation) := []) :
    IO (List Write) := do
  let t ← ok result
  let (language, target) := u.chainLanguage
  let classElaboration ← match u with
    | .typescript _ source => do
      let text ← ok (read source)
      let (_, _, hasClasses) ← ok (TypeScript.Certify.certifiedFunctions text u.edition)
      pure hasClasses
    | _ => pure false
  let m ← Chain.fileManifest language target (u.sources ++ t.imports) t.output t.lean t.module
    classElaboration
  let m := { m with sources := m.sources ++ configInputs.map fun (path, text) => Chain.textRef path text }
  let manifest (m : Chain.FileManifest) : Write := .file (t.output ++ ".chain.json") (Chain.manifestText m)
  if let .go s files := u then
    for note in Chain.assumptions t.lean do IO.eprintln s!"warning: tolean {note}"
    unless bool s "certify" false do return [.file t.output t.lean, manifest m]
    -- As for TypeScript, `certify` makes a package with no function that can
    -- have a theorem an error. The Go parser is a `partial def`, so the
    -- manifest keeps it trusted.
    let sources ← ok (files.mapM fun f => return (f, ← read f))
    let cfg ← ok (goConfig s sources)
    let cert := certPath t.output
    let certNs := Go.Translate.certNamespace t.ns
    let c ← ok (Go.Certify.certify sources cfg t.module t.ns certNs)
    let certModule ← ok (moduleOf u.moduleRoot cert)
    let m := Chain.withCertificate m cert c.text certModule certNs
      (c.covered.map fun f => (f, s!"{certNs}.{f}_cert")) c.all
      (parserProved := false) (semantics := Go.Certify.semantics) (storeEntries := c.storeEntries)
    return [.file t.output t.lean, .file cert c.text, manifest m]
  let .typescript s source := u | return [.file t.output t.lean, manifest m]
  unless bool s "certify" false do return [.file t.output t.lean, manifest m]
  -- `certify` asks for a certificate, so a file that cannot have one is an
  -- error, not a certificate that silently goes away. The translation
  -- succeeded, so the unit's target names an edition.
  let text ← ok (read source)
  let cert := certPath t.output
  let certNs := t.ns ++ "Cert"
  -- A file with imports: its certificate holds each file that it imports
  -- from, directly or through other files, in the order of translation.
  let deps ← results.filterMapM fun
    | (.typescript _ dep, .ok d) =>
      if t.imports.contains dep then do
        return some { file := dep, source := ← ok (read dep), ns := d.ns : TypeScript.Certify.Dependency }
      else pure none
    | _ => pure none
  let certText ← ok (TypeScript.Certify.certify source text t.module t.ns certNs u.edition proofs deps)
  let certModule ← ok (moduleOf u.moduleRoot cert)
  let (fns, all, classElaboration) ← ok (TypeScript.Certify.certifiedFunctions text u.edition)
  let m := Chain.withCertificate m cert certText certModule certNs
    (fns.map fun f => (f, s!"{certNs}.{f}_cert")) all classElaboration
    (importedFiles := deps.map (·.file))
  return [.file t.output t.lean, .file cert certText, manifest m]

/-- What the project file asks for: every file to write or to remove. Paths
are relative to the project root, which must be the working directory. -/
def plan (config : Json) : IO (List Write) := do
  let proofs ← match config.getObjVal? "proofManifest" with
    | .error _ => pure []
    | .ok value => do
      let path ← ok (Lean.fromJson? (α := String) value)
      let manifest : Chain.ProjectManifest ← Chain.readJson path
      pure manifest.obligations
  let files ← projectFiles "."
  let hasTypeScript := (units config files).any (· matches .typescript ..)
  let configs ← if hasTypeScript && files.contains "tsconfig.json" then do
      let loaded ← ((TypeScript.ModuleResolution.collectConfigs
        (fun path => (liftM (do
          if (← System.FilePath.pathExists path) && !(← System.FilePath.isDir path) then
            return some (← IO.FS.readFile path)
          else return none : IO (Option String)) : ExceptT String IO (Option String)))
        1024 [] "tsconfig.json").run []).run
      pure (← ok loaded).2
    else pure []
  let tsconfig ← if configs.isEmpty then pure none else do
      pure (some (← ok (TypeScript.ModuleResolution.loadOptions (configs.map (·.1))
        (fun path => match configs.lookup path with
          | some text => .ok text
          | none => .error s!"{path}: no config file")
        (configs.length + 1) [] "tsconfig.json")))
  let jobs ← ok (configuredUnits config files tsconfig)
  let texts ← (jobs.flatMap Job.sources).eraseDups.mapM fun (f : String) => do
    return (f, ← IO.FS.readFile f)
  let read (f : String) : Except String String :=
    match texts.lookup f with
    | some t => .ok t
    | none => .error s!"{f}: not read"
  let results := translateAll jobs read files
  return (← results.mapM fun (u, t) =>
    unitWrites u read t proofs (if u matches .typescript .. then configs else []) results).flatten

/-! ### Workspaces as JSON

`tolean translate-workspace` and the playground's WebAssembly build take a
whole workspace as JSON, `{"files": [{"path", "text"}, …]}` with
`tolean.json` among the files, and return each unit's result:
`{"units": [{"output", "lean"} or {"sources", "error"}, …]}`, or `{"error"}`
when the workspace has no valid `tolean.json`. One unit's error does not hide
the others, and nothing here reads or writes files. -/

def unitJson (job : Job) (result : Except String Translation) : Json :=
  match result with
  | .ok t => Json.mkObj [("output", t.output), ("lean", t.lean)]
  | .error e => Json.mkObj [("sources", Lean.toJson job.sources), ("error", e)]

def translateWorkspace (input : String) : Except String Json := do
  let ws ← Json.parse input
  let files ← ws.getObjValAs? (List Json) "files"
  let texts ← files.mapM fun f => do
    return ((← f.getObjValAs? String "path"), (← f.getObjValAs? String "text"))
  -- External entries supply config text only, never translation sources.
  let projectFiles := (texts.map (·.1)).filter fun path =>
    !(path.splitOn "/").contains ".."
  let some configText := texts.lookup "tolean.json"
    | throw "the workspace has no tolean.json"
  let config ← (Json.parse configText).mapError (s!"tolean.json: {·}")
  let read (f : String) : Except String String :=
    match texts.lookup f with
    | some t => .ok t
    | none => .error s!"{f}: no such file"
  let hasTypeScript := (units config projectFiles).any (· matches .typescript ..)
  let configs ← if hasTypeScript && (texts.lookup "tsconfig.json").isSome then
      pure (← (TypeScript.ModuleResolution.collectConfigs (fun path => pure (texts.lookup path))
        1024 [] "tsconfig.json").run []).2
    else pure []
  let tsconfig ← if hasTypeScript && (texts.lookup "tsconfig.json").isSome then
      some <$> TypeScript.ModuleResolution.loadOptions (texts.map (·.1)) read
        (texts.length + 1) [] "tsconfig.json"
    else pure none
  let jobs ← configuredUnits config projectFiles tsconfig
  let results := translateAll jobs read projectFiles
  -- Report the units in the project's order, whatever order they ran in.
  let ordered := jobs.filterMap fun j => (results.find? fun (k, _) => k.sources == j.sources).map
    fun (_, r) => unitJson j r
  let inputs := configs.map fun (path, text) => Lean.toJson (Chain.textRef path text)
  return Json.mkObj ([("units", Json.arr ordered.toArray)] ++
    if inputs.isEmpty then [] else [("configInputs", Lean.toJson inputs)])

/-- `translateWorkspace` as JSON text, with an error as `{"error"}`. -/
def workspaceJson (input : String) : String :=
  match translateWorkspace input with
  | .ok j => j.compress
  | .error e => (Json.mkObj [("error", e)]).compress

/-- Write the plan, or with `check`, report each file that differs and write
nothing. Returns the number of stale files. -/
def apply (writes : List Write) (check : Bool) : IO Nat := do
  let mut stale := 0
  for w in writes do
    match w with
    | .file path text =>
      let current ← if ← System.FilePath.pathExists path then some <$> IO.FS.readFile path else pure none
      if current != some text then
        if check then
          IO.eprintln s!"{path} is not current; run tolean translate"
          stale := stale + 1
        else
          if let some parent := (System.FilePath.mk path).parent then IO.FS.createDirAll parent
          IO.FS.writeFile path text
    | .remove path =>
      if ← System.FilePath.pathExists path then
        if check then
          IO.eprintln s!"{path} is stale; run tolean translate"
          stale := stale + 1
        else IO.FS.removeFile path
  return stale

end tolean.Project
