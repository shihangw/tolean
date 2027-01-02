import tolean.Chain.Manifest
import tolean.Chain.Sha256
import tolean.Version

/-!
The chain each translator writes next to its output. The nodes say what the
translation relies on; Tolean's own CI runs the checks named `by: tolean`.
-/
namespace tolean.Chain

def fileRef (path : String) : IO FileRef := do
  return { path, sha256 := sha256Hex (← IO.FS.readBinFile path) }

private def toleanCheck (check reference : String) : Option Evidence :=
  some { check := some check, «by» := some "tolean", reference := some reference }

/-- The links of one language's chain, from the source to what runs. -/
def languageChain : String → List Node × List (String × String)
  | "typescript" =>
    ([{ id := "parser", kind := "parser", status := .tested, label := "TypeScript parser"
        evidence := toleanCheck "typescript-parse" "tsc" },
      { id := "translator", kind := "translator", status := .tested, label := "TypeScript translator"
        evidence := toleanCheck "typescript-translate" "fixed corpus output and random programs" },
      { id := "spec", kind := "spec", status := .tested, label := "JavaScript number laws"
        module := some "tolean.TypeScript.Spec.Number"
        evidence := toleanCheck "typescript-engines" "Node 22 and 24" },
      { id := "runtime", kind := "runtime", status := .trusted, label := "JavaScript engine" }],
     [("source", "parser"), ("parser", "translator"), ("translator", "output"),
      ("spec", "output"), ("runtime", "output")])
  | "go" =>
    ([{ id := "parser", kind := "parser", status := .tested, label := "Go parser"
        evidence := toleanCheck "go-check" "go/parser" },
      { id := "translator", kind := "translator", status := .tested, label := "Go translator"
        evidence := toleanCheck "go-check" "fixed corpus output" },
      { id := "spec", kind := "spec", status := .trusted, label := "Go Spec"
        module := some "tolean.Go.Spec.Basic" },
      { id := "runtime", kind := "runtime", status := .trusted, label := "Go compiler" }],
     [("source", "parser"), ("parser", "translator"), ("translator", "output"),
      ("spec", "output"), ("runtime", "output")])
  | _ =>
    ([{ id := "parser", kind := "parser", status := .tested, label := "SQL parser"
        evidence := toleanCheck "sql-corpus" "PostgreSQL 18" },
      { id := "translator", kind := "translator", status := .tested, label := "SQL translator"
        evidence := toleanCheck "sql-corpus" "PostgreSQL 18" },
      { id := "spec", kind := "spec", status := .tested, label := "Postgres Spec"
        module := some "tolean.Sql.Spec.Basic"
        evidence := toleanCheck "sql-corpus" "PostgreSQL 18" },
      { id := "isolation", kind := "model", status := .tested, label := "READ COMMITTED model"
        module := some "tolean.Sql.Spec.ReadCommitted"
        evidence := toleanCheck "sql-corpus" "PostgreSQL 18" },
      { id := "runtime", kind := "runtime", status := .trusted, label := "PostgreSQL server" }],
     [("source", "parser"), ("parser", "translator"), ("translator", "output"),
      ("spec", "output"), ("isolation", "output"), ("runtime", "output")])

def textRef (path text : String) : FileRef :=
  { path, sha256 := sha256Hex text.toUTF8 }

def markClassElaboration (m : FileManifest) : FileManifest :=
  { m with
    nodes := m.nodes ++ [
      { id := "class-elaboration", kind := "translator", status := .tested
        label := "ordinary-class elaboration semantic preservation"
        evidence := toleanCheck "typescript-class-semantics" "Node 22 and 24" }]
    edges := m.edges.filter (· != ("parser", "translator")) ++
      [("parser", "class-elaboration"), ("class-elaboration", "translator")]
    classElaboration := true }

/-- What the translation in `lean` assumes, from its comment lines. -/
def assumptions (lean : String) : List String :=
  (lean.splitOn "\n").filterMap fun line =>
    if line.startsWith "-- tolean: assumes " then some (line.drop "-- tolean: ".length).toString
    else none

/-- The manifest of a translation whose output is `outputText`. -/
def fileManifest (language : String) (target : Option String) (sources : List String)
    (output outputText module : String) (classElaboration : Bool := false) :
    IO FileManifest := do
  let (nodes, edges) := languageChain language
  -- `chain trust` then lists what the Go translation assumes. A TypeScript
  -- translation names its assumptions in the certificate instead.
  let assumed : List Node := if language != "go" then [] else
    (assumptions outputText).zipIdx.map fun (note, i) =>
      { id := s!"assumption:{i + 1}", kind := "assumption", status := .trusted, label := note }
  let m : FileManifest := { tolean := version, language, target, sources := ← sources.mapM fileRef
                            output := textRef output outputText, module
                            nodes := nodes ++ assumed
                            edges := edges ++ assumed.map fun n => (n.id, "output") }
  return if classElaboration then markClassElaboration m else m

/-- A manifest as the text of its file. -/
def manifestText (m : FileManifest) : String := (compact (Lean.toJson m)).pretty ++ "\n"

/-- Write `<output>.chain.json` for a translation that just wrote `output`. -/
def emit (language : String) (target : Option String) (sources : List String)
    (output module : String) (classElaboration : Bool := false) : IO Unit := do
  let m ← fileManifest language target sources output (← IO.FS.readFile output) module
    classElaboration
  IO.FS.writeFile (output ++ ".chain.json") (manifestText m)

/-- Record a certificate in the file manifest at `path`. Each function that
has a theorem gets a proved node. When every function has one and no unproved
class-elaboration boundary remains, the translator is proved for this file.
The interpreter is then the link the proof trusts. A class certificate proves
the structural elaboration result, but it keeps semantic preservation tested.
The certificate also proves that the parser gives the program its theorems
are about, so the printer that wrote the program is not trusted. The
certificate of a file with imports also proves the parse of each file in
`importedFiles`, in the order of its program. A Go
certificate cannot prove that, because the Go parser is a `partial def`:
with `parserProved` false, the parser stays a trusted link of each theorem,
and `semantics` names the interpreter that the theorems are about. -/
def withCertificate (m : FileManifest) (certFile certText certModule certNs : String)
    (theorems : List (String × String)) (allFunctions : Bool)
    (classElaboration : Bool := false) (parserProved : Bool := true)
    (semantics : String × String :=
      ("TypeScript semantics (interpreter)", "tolean.TypeScript.Spec.Eval"))
    (importedFiles : List String := []) (storeEntries : List String := []) : FileManifest :=
  let axioms := ["propext", "Classical.choice", "Quot.sound"]
  let storeOnly := !storeEntries.isEmpty && theorems.all fun (fn, _) => storeEntries.contains fn
  let storeId := if storeOnly then "semantics" else "store-semantics"
  let certNodes := theorems.map fun (fn, thm) =>
    let label := if storeEntries.contains fn then
        s!"{fn}: with signed 64-bit integer inputs, the store interpreter reaches the translated result or panic with some fuel in left-to-right order"
      else s!"{fn}: interpreter equals translation"
    ({ id := s!"certificate:{fn}", kind := "proof", status := .proved
       label, module := some certModule
       «theorem» := some thm, axioms } : Node)
  let extra : List Node := (if storeOnly then [] else [
    { id := "semantics", kind := "spec", status := .trusted
      label := semantics.1, module := some semantics.2 }]) ++
    (if storeEntries.isEmpty then [] else [
      { id := storeId, kind := "spec", status := .trusted
        label := "Go semantics (store interpreter)", module := some "tolean.Go.Spec.Run" }]) ++
    (if parserProved then [
      { id := "parsed", kind := "proof", status := .proved
        label := "the parser gives the program of the certificate", module := some certModule
        «theorem» := some s!"{certNs}.program_parsed", axioms }] ++
      importedFiles.zipIdx.map fun (f, i) =>
        { id := s!"parsed:{f}", kind := "proof", status := .proved
          label := s!"the parser gives {f}, which the certificate's program imports"
          module := some certModule
          «theorem» := some s!"{certNs}.importedProgram{i + 1}_parsed", axioms }
    else []) ++
    (if classElaboration then [
      { id := "elaborated", kind := "proof", status := .proved
        label := "the kernel checks the structural class elaboration result"
        module := some certModule, «theorem» := some s!"{certNs}.program_elaborated", axioms },
      { id := "class-elaboration", kind := "translator", status := .tested
        label := "ordinary-class elaboration semantic preservation"
        evidence := toleanCheck "typescript-class-semantics" "Node 22 and 24" }]
    else [])
  let nodes := (m.nodes.filter fun n => !(n.id.startsWith "certificate:") && n.id != "semantics" && n.id != "store-semantics" &&
      n.id != "parsed" && !(n.id.startsWith "parsed:") && n.id != "elaborated" &&
      n.id != "class-elaboration").map fun n =>
    if n.id == "translator" && allFunctions && !classElaboration then
      { n with status := .proved, label := n.label ++ " (certified for this file)"
               evidence := none }
    else n
  let classEdges := if classElaboration then
      [("parsed", "elaborated"), ("elaborated", "class-elaboration")] ++
      theorems.map fun (fn, _) => ("class-elaboration", s!"certificate:{fn}")
    else []
  -- Without a proof of the parse, the certificate's theorems are about the
  -- tree that the trusted parser gave, so they rest on the parser itself.
  let parsed := if parserProved then "parsed" else "parser"
  let importedParses := if parserProved then importedFiles.map (s!"parsed:{·}") else []
  let certEdges := (if parserProved then [("parser", "parsed")] else []) ++
    importedParses.map (("parser", ·)) ++ classEdges ++
    theorems.flatMap fun (fn, _) =>
    [(if classElaboration then ("elaborated", s!"certificate:{fn}") else
        (parsed, s!"certificate:{fn}")),
     ((if storeEntries.contains fn then storeId else "semantics"), s!"certificate:{fn}"),
     (s!"certificate:{fn}", "translator")] ++
    importedParses.map (·, s!"certificate:{fn}")
  { m with
    nodes := nodes ++ extra ++ certNodes
    edges := (m.edges.filter fun ((a, b) : String × String) =>
      !(a.startsWith "certificate:" || b.startsWith "certificate:" ||
        b.startsWith "parsed:")) ++ certEdges
    certificate := some (textRef certFile certText)
    classElaboration }

/-- Record a certificate in the file manifest at `path`. -/
def recordCertificate (path : System.FilePath) (certFile certModule certNs : String)
    (theorems : List (String × String)) (allFunctions : Bool)
    (classElaboration : Bool := false) (parserProved : Bool := true)
    (semantics : String × String :=
      ("TypeScript semantics (interpreter)", "tolean.TypeScript.Spec.Eval"))
    (storeEntries : List String := []) : IO Unit := do
  let m : FileManifest ← readJson path
  writeJson path
    (withCertificate m certFile (← IO.FS.readFile certFile) certModule certNs theorems
      allFunctions classElaboration parserProved semantics (storeEntries := storeEntries))

end tolean.Chain
