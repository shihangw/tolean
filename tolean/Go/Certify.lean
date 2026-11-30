import tolean.Go.Translate

/-!
A certificate for the translation of one Go package. `tolean translate-go
--certify` writes it, and so does `tolean translate` for a Go unit with
`"certify": true`.

The certificate holds the parsed declarations of the package and the IR that
`Pure.lean` gives for them, both as Lean terms, and two theorems for each
function that it covers:

```
theorem Add_link (x0 x1 : Int) :
    IR.runIn (IR.functions ir) ⟨"", "Add"⟩ [.int x0, .int x1] = some (.ok (.int (A.Add x0 x1)))
theorem Add_cert (x0 x1 : Int) :
    Eval.runIn (Eval.program decls) "Add" [.int x0, .int x1] = some (.ok (.int (A.Add x0 x1)))
```

`A.Add` is the definition that `tolean translate-go` printed. The first
theorem is the link from the printer: the printed definition computes what
`IR/Eval.lean` gives for the IR, and `go_link` proves it by unfolding the
evaluator. The second follows from `translate_sound`, once the kernel has
checked that `Pure.translateFuncs` gives `ir` for `decls`. So when the
certificate compiles, every function that it covers returns what the
interpreter in `Spec/Eval.lean` returns for the same call, or panics with the
same message, for every input.

The certificate does not prove that `decls` is what the source says. The Go
parser is a `partial def`, so the kernel cannot run it, and it stays a link
that a test compares with `go/parser`.

This module does not need to be trusted. If it writes a wrong term or a wrong
theorem, Lean refuses the file.

A theorem covers a function whose parameters and result are `int`, `int64`,
`bool` or `string`, or that panics and returns such a value, and whose body
and callees have no loop. Each other function of the proved path is left out,
with the reason. A loop would need a lemma about the fold, as TypeScript's
certificates have, and the printed types of structs, slices and tuples need
encoders.
-/
namespace tolean.Go.Syntax

deriving instance Repr for Expr, Field, Spec, GenDecl, Stmt, CaseClause
deriving instance Repr for Decl

end tolean.Go.Syntax

namespace tolean.Go.Certify

open tolean tolean.Go.Syntax

/-- Whether a body has a loop. -/
def hasFold : IR.Body → Bool
  | .handle a _ b => hasFold a || hasFold b
  | .value _ | .state _ | .yield .. | .done .. | .exit .. | .throw _ => false
  | .let _ _ rest | .letArray _ _ _ rest | .letTuple _ _ rest |
      .bind _ _ _ rest | .letBorrow _ _ _ _ _ _ rest | .letLifted _ _ rest => hasFold rest
  | .ite _ a b | .matchNull _ _ a b | .matchTag _ _ _ _ _ a b |
      .letState _ a b => hasFold a || hasFold b
  | .fold .. => true
  | .letCall _ _ _ _ _ _ _ body _ rest => hasFold body || hasFold rest

/-- The Lean type and the encoder of a parameter or result type that a
theorem covers. -/
def basic : IR.Ty → Option (String × String)
  | .int => some ("Int", ".int")
  | .bool => some ("Bool", ".bool")
  | .string => some ("String", ".str")
  | _ => none

/-- The interpreter's result for the printed result `call` of type `ret`. -/
def resultCode (ret : IR.Ty) (call : String) : Option String :=
  match ret with
  | .except .string t => do
    let (_, enc) ← basic t
    return s!"encExcept ({enc}) ({call})"
  | t => do
    let (_, enc) ← basic t
    return s!".ok ({enc} ({call}))"

def term {α : Type} [Repr α] (x : α) : String := (repr x).pretty 100

def indent (text : String) : String :=
  "\n".intercalate ((text.splitOn "\n").map ("  " ++ ·))

/-- Why the certificate leaves out the function `d`, or `none` when it has
a theorem. `covered` holds the functions before it that have one. -/
def refusal (prog : Eval.Program) (covered : List String) : IR.Decl → Option String
  | .function name params ret body =>
    if name.contains '.' then some "a method has no certificate yet"
    else if prog.stateful.contains name then
      some "a function that uses a package-level variable that changes has no certificate yet"
    else if hasFold body then some "a loop has no certificate yet"
    else if !(params.all fun (_, t) => (basic t).isSome) || (resultCode ret "").isNone then
      some "only int, int64, bool and string parameters and results have a certificate yet"
    else if !(body.refs.all fun r => covered.contains r.name) then
      some "it calls a function that has no certificate"
    else none
  | _ => some "not a function"

/-- A certificate and what it covers. -/
structure Certificate where
  text : String
  /-- The functions with a theorem. -/
  covered : List String
  /-- Each other function of the proved path, with the reason. -/
  skipped : List (String × String)
  /-- Every function of the translation has a theorem. -/
  all : Bool

/-- The interpreter that a certificate's theorems are about, for the chain
manifest. -/
def semantics : String × String := ("Go semantics (interpreter)", "tolean.Go.Spec.Eval")

/-- The certificate of the package in `files` (path and source), translated
with `cfg` as the Lean module `leanModule` with namespace `transNs`. Each
function that qualifies gets theorems, and the certificate lists every other
function of the proved path with the reason. It is an error only when no
function qualifies. -/
def certify (files : List (String × String)) (cfg : Translate.Config)
    (leanModule transNs certNs : String) : Except String Certificate := do
  let parsed ← files.mapM fun (path, src) =>
    match parse src with
    | .ok f => .ok (path, f)
    | .error e => .error (e.render path)
  let pkg ← Translate.readPkg parsed
  -- The translation must succeed, so the printed definitions exist.
  discard <| Translate.translate files cfg transNs
  let decls := parsed.flatMap (·.2.decls)
  let order := Translate.pureOrder pkg cfg
  let ir := (Pure.translateFuncs decls order).map (·.1)
  let prog := Eval.program decls
  let mut covered : List String := []
  let mut skipped : List (String × String) := []
  let mut theorems : Array String := #[]
  for d in ir do
    let .function name params ret _ := d | continue
    if let some reason := refusal prog covered d then
      skipped := skipped ++ [(name, reason)]
      continue
    covered := covered ++ [name]
    let xs := (List.range params.length).map (s!"x{·}")
    let types := params.map fun (_, t) => ((basic t).map Prod.fst).getD ""
    let encs := params.map fun (_, t) => ((basic t).map Prod.snd).getD ""
    let binders := " ".intercalate ((xs.zip types).map fun (x, t) => s!"({x} : {t})")
    let args := ", ".intercalate ((encs.zip xs).map fun (e, x) => s!"{e} {x}")
    let printed := s!"_root_.{transNs}.{tolean.IR.identName name}"
    let call := " ".intercalate (printed :: xs)
    let result := (resultCode ret call).getD ""
    let lname := tolean.IR.identName s!"{name}_link"
    let cname := tolean.IR.identName s!"{name}_cert"
    let callees := (covered.map fun c => s!"_root_.{transNs}.{tolean.IR.identName c}")
    theorems := theorems.push <|
      s!"theorem {lname} {binders} :\n" ++
      s!"    tolean.Go.IR.runIn (tolean.Go.IR.functions ir) ⟨\"\", {Sexp.quote name}⟩ [{args}] =\n" ++
      s!"      some ({result}) := by\n" ++
      s!"  go_link [{", ".intercalate ("ir" :: callees)}]"
    theorems := theorems.push <|
      s!"/-- `{name}` returns what the interpreter returns for the same call. -/\n" ++
      s!"theorem {cname} {binders} :\n" ++
      s!"    tolean.Go.Eval.runIn (tolean.Go.Eval.program decls) {Sexp.quote name} [{args}] =\n" ++
      s!"      some ({result}) :=\n" ++
      s!"  tolean.Go.Proof.translate_sound decls order {Sexp.quote name} _ _ _\n" ++
      s!"    (by rw [translated]; exact {lname} {" ".intercalate xs})"
  if theorems.isEmpty then
    throw <| "there is no function to certify" ++ String.join (skipped.map fun (n, r) =>
      s!"\n  {n}: {r}")
  let leftOut := if skipped.isEmpty then [] else
    ["-- The proved path also translates these functions, which have no theorem here:"] ++
      skipped.map fun (n, r) => s!"-- {n}: {r}"
  let text := "\n".intercalate ([
    s!"-- Generated by tolean from {", ".intercalate (files.map (·.1))}. Do not edit.",
    "import tolean.Go.Certify.Tactic",
    s!"import {leanModule}",
    "",
    s!"namespace {certNs}",
    "",
    "open tolean.Go.Certify",
    ""] ++ leftOut ++ (if leftOut.isEmpty then [] else [""]) ++ [
    "/-- The declarations of the package, as the parser read them. -/",
    "def decls : List tolean.Go.Syntax.Decl :=",
    indent (term decls),
    "",
    "/-- The order in which the translator reads the functions. -/",
    s!"def order : List String := {term order}",
    "",
    "/-- The IR of the functions that the proved path translates. -/",
    "def ir : List tolean.Go.IR.Decl :=",
    indent (term ir),
    "",
    "/-- `Pure.lean` gives `ir` for `decls`: the kernel runs the translator. -/",
    "theorem translated : (tolean.Go.Pure.translateFuncs decls order).map (·.1) = ir := by",
    "  decide +kernel",
    ""] ++ theorems.toList.intersperse "" ++ ["", s!"end {certNs}", ""])
  let all := skipped.isEmpty && (Translate.funcOrderOf pkg cfg).all covered.contains
  return { text, covered, skipped, all }

end tolean.Go.Certify
