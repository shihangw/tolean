import tolean.TypeScript.Proof.Expr
import tolean.TypeScript.Interpret

/-! # §16 ECMAScript Language: Scripts and Modules {#sec-ecmascript-language-scripts-and-modules} -/
namespace tolean.TypeScript.Coverage

open tolean.TypeScript tolean.TypeScript.Syntax tolean.TypeScript.Translate tolean.TypeScript.Proof

/-! ### §16.2.1.6.4 InitializeEnvironment {#sec-source-text-module-record-initialize-environment}

A module binds each of its function declarations in the module's
environment, and the outer environment of that one is the global one. So a
function of the module hides a global of the same name. -/

/-- A function or an interface is never named `NaN`, `Infinity`, `Number` or `undefined`,
which would hide the global that the subset reads under that name. -/
theorem declareTopLevel_not_global {sp : Span} {name : String} {s s' : Ctx} {u : Unit}
    (h : declareTopLevel sp name s = .ok u s') :
    name ≠ "NaN" ∧ name ≠ "Infinity" ∧ name ≠ "Number" ∧ name ≠ "undefined" := by
  simp only [declareTopLevel, bind_ok, get_ok, ite_state] at h
  obtain ⟨c, s₁, ⟨rfl, rfl⟩, h⟩ := h
  split at h
  · simp at h
  · simp only [pure_bind, ite_state] at h
    split at h
    · simp at h
    · rename_i hg
      refine ⟨?_, ?_, ?_, ?_⟩ <;> rintro rfl <;> simp [isGlobalName, isNumberName] at hg

/-! ### §16.2.1.8 HostLoadImportedModule {#sec-HostLoadImportedModule}

ECMA-262 leaves it to the host to find the module that a specifier names.
The subset follows Node, where the specifier names the `.ts` file itself by a
relative path. Node reads the specifier as a URL, so the translator and the
interpreter refuse a specifier that Node would read another way. -/

/-- A source with `%`, `?`, `#` or `\` names no file: Node reads a percent
escape, a query, a fragment and a backslash otherwise. -/
theorem resolvePath_url {file source : String}
    (h : (source.any fun c => c == '%' || c == '?' || c == '#' || c == '\\') = true) :
    Eval.resolvePath file source = none := by
  simp [Eval.resolvePath, h]

/-- A source that does not start with `./` or `../` names no file. -/
theorem resolvePath_relative {file source : String}
    (h₁ : (source.splitOn "/").head? ≠ some ".") (h₂ : (source.splitOn "/").head? ≠ some "..") :
    Eval.resolvePath file source = none := by
  unfold Eval.resolvePath
  split
  · rfl
  · simp [h₁, h₂]

/-- A source whose last segment is not a `.ts` file's name names no file, such
as `"./b.js"`, `"./b"` and `"./b.ts/."`, which names a directory in Node. -/
theorem resolvePath_last {file source raw : String} (hraw : (source.splitOn "/").getLast? = some raw)
    (h : raw.endsWith ".ts" = false ∨ raw = ".ts") :
    Eval.resolvePath file source = none := by
  rcases h with h | h
  · simp [Eval.resolvePath, hraw, h]
  · subst h
    simp [Eval.resolvePath, hraw]

#guard Eval.resolvePath "a/b.ts" "./c.ts" == some "a/c.ts"
#guard Eval.resolvePath "a/b.ts" "../c.ts" == some "c.ts"
#guard Eval.resolvePath "a/b.ts" "../../c.ts" == none
-- The importing file's own path is normalized first.
#guard Eval.resolvePath "a/./b.ts" "./c.ts" == some "a/c.ts"
#guard Eval.resolvePath "./x.ts" "../y.ts" == none
#guard Eval.resolvePath "x.ts" "./y.js" == none
#guard Eval.resolvePath "x.ts" "./y" == none
#guard Eval.resolvePath "x.ts" "./y.ts/." == none
#guard Eval.resolvePath "x.ts" "./y.ts?v=1" == none
#guard Eval.resolvePath "x.ts" "./y.ts#a" == none
#guard Eval.resolvePath "x.ts" "./y%2Ets" == none
#guard Eval.resolvePath "x.ts" "./sub\\y.ts" == none
#guard Eval.resolvePath "x.ts" "y.ts" == none

/-! ### Error classes keep their origin across files

Two files may each declare an error class named `ValidationError`. JavaScript
makes them two classes, and so do the interpreter and the IR: an error holds
its class's origin, the file that declares the class and the name it has
there. Each call below throws an error with the message `"bad"` and no
other field, so only the origin tells the two errors apart. The IR's lift
of each call's error keeps the origin. -/

private def originFiles : List (String × String) :=
  [("address.ts", "export class ValidationError extends Error {}\n" ++
      "export function checkAddress(): string { throw new ValidationError('bad'); }\n"),
   ("count.ts", "export class ValidationError extends Error {}\n" ++
      "export function checkCount(): string { throw new ValidationError('bad'); }\n"),
   ("app.ts", "import { checkAddress } from './address.ts';\n" ++
      "import { checkCount } from './count.ts';\n" ++
      "export function address(): string { const s = checkAddress(); return s; }\n" ++
      "export function count(): string { return checkCount(); }\n")]

/-- Translate the files in order, each with the ones before it: the
interpreter's program and the output of each file. -/
private def translateOrigins : Except String (Eval.Program × List (String × List IR.Decl)) := do
  let (p, outs, _) ← originFiles.foldlM (init := ([], [], [])) fun
      ((p, outs, deps) : Eval.Program × List (String × List IR.Decl) × List (String × Translate.Dependency))
      (path, source) => do
    let (m, _, decls, iface) ← Translate.translateFile path source .default deps
    let ns := "File" ++ toString deps.length
    let dep : Translate.Dependency :=
      { module := ns, ns, exports := iface, imports := Translate.importedFiles path m }
    pure (p ++ [(path, m)], outs ++ [(path, decls)], deps ++ [(path, dep)])
  pure (p, outs)

/-- The origin and the fields of the error that a call of `name` of `app.ts`
throws, in the interpreter and in the IR. -/
private def thrownBy (name : String) : Option ((DeclRef × List (String × String)) × (DeclRef × List (String × String))) :=
  let fields : List (String × Eval.Val Float) → List (String × String) :=
    List.map fun (k, v) => (k, match v with | .str s => s.toString | _ => "?")
  match translateOrigins with
  | .ok (p, outs) =>
    match Eval.callIn (N := Float) p ⟨"app.ts", name⟩ [],
        IR.callProgramIn (N := Float) outs ⟨"app.ts", name⟩ [] with
    | some (.error (.error c fs)), some (.error (.error c' fs')) => some ((c, fields fs), (c', fields fs'))
    | _, _ => none
  | .error _ => none

#guard thrownBy "address" == some ((⟨"address.ts", "ValidationError"⟩, [("message", "bad")]),
  (⟨"address.ts", "ValidationError"⟩, [("message", "bad")]))
#guard thrownBy "count" == some ((⟨"count.ts", "ValidationError"⟩, [("message", "bad")]),
  (⟨"count.ts", "ValidationError"⟩, [("message", "bad")]))
-- The two errors have the same class name and the same fields, but they
-- are different values, because their origins differ.
#guard (thrownBy "address").map (·.1.1) != (thrownBy "count").map (·.1.1)

end tolean.TypeScript.Coverage
