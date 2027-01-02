import tolean.Go.Translate
import tolean.Go.Proof.PointerPass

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
theorem Add_cert (late : Expr → Bool) (x0 x1 : Int) :
    Eval.runIn ((Eval.program decls).ordered late) "Add" [.int x0, .int x1] = some (.ok (.int (A.Add x0 x1)))
```

`A.Add` is the definition that `tolean translate-go` printed. The first
theorem is the link from the printer: the printed definition computes what
`IR/Eval.lean` gives for the IR, and `go_link` proves it by unfolding the
evaluator. The second follows from `translate_sound`, once the kernel has
checked that `Pure.translateFuncs` gives `ir` for `decls`. So when the
certificate compiles, every function that it covers returns what the
interpreter in `Spec/Eval.lean` returns for the same call, or panics with the
same panic, for every input and every order of evaluation `late`.

For a package that passes `PointerPass.check`, the certificate first proves
theorems about the owner form. Then `PointerPass.source_sound` relates each
entry that needs the pass to the store interpreter on the original declarations.
Independent functions keep their all-orders theorems on the original tree.
The manifest lists only the theorems about the original declarations.

The certificate does not prove that the parsed tree is what the source says. The Go
parser is a `partial def`, so the kernel cannot run it, and it stays a link
that a test compares with `go/parser`.

This module does not need to be trusted. If it writes a wrong term or a wrong
theorem, Lean refuses the file.

A theorem covers a function whose parameters and result are `int`, `int64`,
`bool`, `string`, a struct of the package, or a slice of these or of
slices of them, or that panics and returns such a value. A small loop-free
function can also take or return the abstract error value `Go.error`.
The certificate defines an encoder for each struct, which gives the
interpreter's value of a printed structure, and a slice maps the encoder of
its elements. A function with several results returns a tuple, which the
interpreter gives as `Val.pair` of the first and the rest. Each other
function of the proved path is left out, with the reason.

A loop gets a lemma of its own before the theorem of its function, as in
TypeScript's certificates. The lemma states that the evaluator runs the
loop as the printed `List.foldl`, in every environment where the locals
that the loop changes or reads have values of their types. The lemma reads
them back with decoders such as `decInt`, and follows from `exec_fold` in
`Certify/Loop.lean`. The link theorem rewrites the loop with it. A loop that
a `break` can end is printed with `forIn`, and its lemma follows from
`exec_forIn`. A loop whose body can panic runs in `Except Go.Panic`, printed
with `List.foldlM`, or with `forIn` when it can also break. Its lemma
follows from `exec_foldM` or `exec_forInM`. A loop has a lemma when its body
holds no loop and calls only functions that have a theorem, and
its locals and elements are `int`, `bool`, `string`, structs of these, or
slices of these. A struct is read back with its decoder, such as `dec.Point`.
-/
namespace tolean.Go.Syntax

deriving instance Repr for Expr, Field, Spec, GenDecl, Stmt, CaseClause
deriving instance Repr for Decl

end tolean.Go.Syntax

namespace tolean.Go.Certify

open tolean tolean.Go.Syntax

/-- The structs that a certificate can encode: each struct of the package
whose fields have predeclared types, with the IR type of each field. -/
abbrev Structs := List (String × List (String × IR.Ty))

/-- The structs of `rest` after those of `ready`, each after the structs that
its fields hold, because its encoder calls theirs. A round places every
struct whose fields are placed, so structs of basic fields keep their order. -/
def fieldsFirst : Nat → Structs → Structs → Structs
  | 0, ready, rest => ready ++ rest
  | rounds + 1, ready, rest =>
    let (next, later) := rest.partition fun (_, fields) => fields.all fun
      | (_, .struct r) => ready.any (·.1 == r.name)
      | _ => true
    if next.isEmpty then ready ++ later else fieldsFirst rounds (ready ++ next) later

/-- The Lean type and the encoder of a parameter or result type that a
theorem covers, in a certificate of the translation with namespace `ns`.
The encoder is a function to `Eval.Val`. A struct has the encoder `enc.S`
that the certificate defines, a slice maps the encoder of its elements, and
the results of a function with several results are `Val.pair` of the first
and the rest, as `Eval.tupleVal` builds them. -/
def encoder (structs : Structs) (ns : String) : IR.Ty → Option (String × String)
  | .int => some ("Int", "Val.int")
  | .bool => some ("Bool", "Val.bool")
  | .string => some ("String", "Val.str")
  | .ext .error => some ("_root_.tolean.Go.error", "Val.err")
  | .struct ⟨"", name⟩ =>
    if (structs.lookup name).isSome then
      some (s!"_root_.{ns}.{tolean.IR.identName name}", s!"enc.{tolean.IR.identName name}")
    else none
  | .tuple (a :: b :: rest) => do
    let parts ← (a :: b :: rest).attach.mapM fun ⟨t, _⟩ => encoder structs ns t
    let n := parts.length
    -- The `i`th part of `t : A × B × C` is `t.2.….1`, and the last is
    -- `t.2.….2`.
    let proj (i : Nat) : String :=
      "t" ++ String.join (List.replicate (min i (n - 1)) ".2") ++ (if i + 1 < n then ".1" else "")
    let encs := parts.mapIdx fun i (_, enc) => s!"({enc} {proj i})"
    let value := encs.dropLast.foldr (fun e acc => s!"(Val.pair {e} {acc})") (encs.getLast?.getD "")
    return (s!"({" × ".intercalate (parts.map (·.1))})", s!"(fun t => {value})")
  | .list t => do
    let (ty, enc) ← encoder structs ns t
    return (s!"(List {ty})", s!"(fun xs => Val.slice (xs.map {enc}))")
  | _ => none

/-- The interpreter's result for the printed result `call` of type `ret`. -/
def resultCode (structs : Structs) (ns : String) (ret : IR.Ty) (call : String) : Option String :=
  match ret with
  | .except (.ext .panic) t => do
    let (_, enc) ← encoder structs ns t
    return s!"encExcept {enc} ({call})"
  | t => do
    let (_, enc) ← encoder structs ns t
    return s!".ok ({enc} ({call}))"

/-- The definition of the encoder of the struct `name`, whose fields have
the types `fields`: the struct value with each field, in order. -/
def structEncoder (structs : Structs) (ns name : String) (fields : List (String × IR.Ty)) :
    String :=
  let ty := s!"_root_.{ns}.{tolean.IR.identName name}"
  let items := fields.map fun (f, t) =>
    let enc := ((encoder structs ns t).map Prod.snd).getD ""
    s!"({Sexp.quote f}, {enc} v.{tolean.IR.identName f})"
  s!"/-- The value of a `{name}` in the interpreter. -/
" ++
  s!"def {s!"enc.{tolean.IR.identName name}"} (v : {ty}) : Val :=
" ++
  s!"  .strct [{", ".intercalate items}]"


/-- The structs whose `structEq` the certificate states: each field has a basic
type, or the type of such a struct. `structs` lists a struct after those its
fields hold. -/
def comparableStructs (structs : Structs) : List String :=
  structs.foldl (init := []) fun known (name, fields) =>
    if fields.all (fun
        | (_, .int) | (_, .bool) | (_, .string) => true
        | (_, .struct r) => known.contains r.name
        | _ => false) then known ++ [name]
    else known

/-- The equation that `a = b` for the struct `name` decides by its fields, as
`Eval.eqVal` compares two struct values, when it is in `comparableStructs`:
the output derives `DecidableEq` for such a struct only. A link theorem
rewrites with it a comparison of two struct parameters, whose fields
`simp` cannot see. -/
def structEq (comparable : List String) (ns name : String) (fields : List (String × IR.Ty)) :
    Option String :=
  if !comparable.contains name then
    none
  else
    let ty := s!"_root_.{ns}.{tolean.IR.identName name}"
    let parts := fields.map fun (f, _) =>
      s!"decide (a.{tolean.IR.identName f} = b.{tolean.IR.identName f})"
    -- `&&` nests to the right, as `simp` writes `decide` of a conjunction.
    let rhs := match parts.reverse with
      | [] => "true"
      | last :: rest => rest.foldl (fun acc p => s!"{p} && ({acc})") last
    some (s!"/-- Two `{name}`s are equal when their fields are. -/
" ++
      s!"theorem {s!"eq.{tolean.IR.identName name}"} (a b : {ty}) :
" ++
      s!"    decide (a = b) = ({rhs}) := by
" ++
      "  cases a; cases b; simp\n")

mutual

/-- The variables that `e` reads. -/
def exprVars : IR.Expr → List String
  | .const _ => []
  | .var n => [n]
  | .push n a | .update _ n a => n :: exprVars a
  | .matchNull n a b _ => n :: (exprVars a ++ exprVars b)
  | .letIn n a b => n :: (exprVars a ++ exprVars b)
  | .call _ args | .tuple args | .ext _ args | .list args _ => exprVarsList args
  | .struct fields _ _ => exprVarsFields fields
  | .structUpdate base fields => exprVars base ++ exprVarsFields fields
  | .field a _ _ | .propNot a | .not a | .neg a | .isNone a | .isSome a
  | .decide a | .inject _ _ a | .proj a _ _ | .ascribe a _ => exprVars a
  | .ite a b c => exprVars a ++ exprVars b ++ exprVars c
  | .coalesce a b _ | .intOp _ a b | .order _ a b | .division _ a b
  | .eq a b | .ne a b | .propAnd a b | .propOr a b | .and a b | .or a b =>
    exprVars a ++ exprVars b
  | .listMethod _ items ⟨_, body⟩ _ => exprVars items ++ exprVars body
  | .listFold items init ⟨_, body⟩ _ => exprVars items ++ exprVars init ++ exprVars body
  | .int _ | .none | .bool _ | .string _ | .enumCase .. | .tagValue _ => []

def exprVarsList : List IR.Expr → List String
  | [] => []
  | e :: es => exprVars e ++ exprVarsList es

def exprVarsFields : List (String × IR.Expr) → List String
  | [] => []
  | (_, e) :: fs => exprVars e ++ exprVarsFields fs

end

/-- The variables that a loop body reads, and the names that it binds. -/
def bodyVars : IR.Body → List String × List String
  | .value e | .throw e | .exit e _ => (exprVars e, [])
  | .state ns | .yield ns _ | .done ns _ => (ns, [])
  | .let n e rest | .letLifted n e rest =>
    let (r, b) := bodyVars rest
    (exprVars e ++ r, n :: b)
  | .letTuple ns e rest =>
    let (r, b) := bodyVars rest
    (exprVars e ++ r, ns ++ b)
  | .ite c a b =>
    let (ra, ba) := bodyVars a
    let (rb, bb) := bodyVars b
    (exprVars c ++ ra ++ rb, ba ++ bb)
  | .letState ns a b =>
    let (ra, ba) := bodyVars a
    let (rb, bb) := bodyVars b
    (ra ++ rb, ns ++ ba ++ bb)
  | .handle a _ b | .matchNull _ _ a b | .matchTag _ _ _ _ _ a b =>
    let (ra, ba) := bodyVars a
    let (rb, bb) := bodyVars b
    (ra ++ rb, ba ++ bb)
  | .fold ns e body items rest _ =>
    let (r1, b1) := bodyVars body
    let (r2, b2) := bodyVars rest
    (exprVars items ++ r1 ++ r2, e :: ns ++ b1 ++ b2)
  | .bind n _ args rest | .bindLift n _ args _ rest =>
    let (r, b) := bodyVars rest
    (exprVarsList args ++ r, n :: b)
  | .letArray n _ elems rest =>
    let (r, b) := bodyVars rest
    (exprVarsList elems ++ r, n :: b)
  | .letBorrow _ result ns _ _ args rest =>
    let (r, b) := bodyVars rest
    (exprVarsList args ++ r, result.toList ++ ns ++ b)
  | .letCall ns _ _ value _ _ _ body args rest =>
    let (r1, b1) := bodyVars body
    let (r2, b2) := bodyVars rest
    (exprVars value ++ r1 ++ exprVarsList args ++ r2, ns ++ b1 ++ b2)

mutual

/-- `e` and each expression inside it. -/
def subExprs (e : IR.Expr) : List IR.Expr :=
  e :: match e with
  | .const _ => []
  | .var _ | .int _ | .none | .bool _ | .string _ | .enumCase .. | .tagValue _ => []
  | .push _ a | .update _ _ a => subExprs a
  | .matchNull _ a b _ => subExprs a ++ subExprs b
  | .letIn _ a b => subExprs a ++ subExprs b
  | .call _ args | .tuple args | .ext _ args | .list args _ => subExprsList args
  | .struct fields _ _ => subExprsFields fields
  | .structUpdate base fields => subExprs base ++ subExprsFields fields
  | .field a _ _ | .propNot a | .not a | .neg a | .isNone a | .isSome a
  | .decide a | .inject _ _ a | .proj a _ _ | .ascribe a _ => subExprs a
  | .ite a b c => subExprs a ++ subExprs b ++ subExprs c
  | .coalesce a b _ | .intOp _ a b | .order _ a b | .division _ a b
  | .eq a b | .ne a b | .propAnd a b | .propOr a b | .and a b | .or a b =>
    subExprs a ++ subExprs b
  | .listMethod _ items ⟨_, body⟩ _ => subExprs items ++ subExprs body
  | .listFold items init ⟨_, body⟩ _ => subExprs items ++ subExprs init ++ subExprs body

def subExprsList : List IR.Expr → List IR.Expr
  | [] => []
  | e :: es => subExprs e ++ subExprsList es

def subExprsFields : List (String × IR.Expr) → List IR.Expr
  | [] => []
  | (_, e) :: fs => subExprs e ++ subExprsFields fs

end

/-- The expressions of `b`, with each expression inside them, and the types
that it names: of list literals, arrays and loops. -/
def bodyParts : IR.Body → List IR.Expr × List IR.Ty
  | .value e | .throw e | .exit e _ => (subExprs e, [])
  | .state _ | .yield .. | .done .. => ([], [])
  | .let _ e rest | .letLifted _ e rest | .letTuple _ e rest =>
    let (es, ts) := bodyParts rest
    (subExprs e ++ es, ts)
  | .ite c a b =>
    let (ea, ta) := bodyParts a
    let (eb, tb) := bodyParts b
    (subExprs c ++ ea ++ eb, ta ++ tb)
  | .letState _ a b | .handle a _ b | .matchNull _ _ a b | .matchTag _ _ _ _ _ a b =>
    let (ea, ta) := bodyParts a
    let (eb, tb) := bodyParts b
    (ea ++ eb, ta ++ tb)
  | .fold _ _ body items rest info =>
    let (e1, t1) := bodyParts body
    let (e2, t2) := bodyParts rest
    (subExprs items ++ e1 ++ e2, info.elem :: info.stateTypes ++ info.scope.map (·.2) ++ t1 ++ t2)
  | .bind _ _ args rest | .bindLift _ _ args _ rest | .letBorrow _ _ _ _ _ args rest =>
    let (es, ts) := bodyParts rest
    (subExprsList args ++ es, ts)
  | .letArray _ t args rest =>
    let (es, ts) := bodyParts rest
    (subExprsList args ++ es, .list t :: ts)
  | .letCall _ _ _ value _ _ _ body args rest =>
    let (e1, t1) := bodyParts body
    let (e2, t2) := bodyParts rest
    (subExprs value ++ subExprsList args ++ e1 ++ e2, t1 ++ t2)

/-- Whether `e` is an index, or a test or update of one: `xs[i]` of a slice
or a string. -/
def isIndex : IR.Expr → Bool
  | .ext .sliceAt _ | .ext .byteAt _ | .ext .sliceFault _ | .ext .indexFault _
  | .ext .sliceSet _ => true
  | _ => false

/-- The names that `b` binds, once for each binding, with the value of a
`let` and the items of a loop. -/
def binders : IR.Body → List (String × Option IR.Expr)
  | .value _ | .throw _ | .exit .. | .state _ | .yield .. | .done .. => []
  | .let n e rest | .letLifted n e rest => (n, some e) :: binders rest
  | .letTuple ns _ rest => ns.map (·, none) ++ binders rest
  | .letArray n _ _ rest => (n, none) :: binders rest
  | .ite _ a b | .letState _ a b | .matchTag _ _ _ _ _ a b => binders a ++ binders b
  | .matchNull n _ a b => (n, none) :: binders a ++ binders b
  | .handle a bind b => bind.toList.map (·, none) ++ binders a ++ binders b
  | .fold ns x body items rest _ =>
    ns.map (·, none) ++ (x, some items) :: binders body ++ binders rest
  | .bind n _ _ rest | .bindLift n _ _ _ rest => (n, none) :: binders rest
  | .letBorrow _ r ns _ _ _ rest => (r.toList ++ ns).map (·, none) ++ binders rest
  | .letCall ns _ _ _ _ _ _ body _ rest => ns.map (·, none) ++ binders body ++ binders rest

/-- The state of each loop in `b`, once for each loop. -/
def loopStates : IR.Body → List String
  | .value _ | .throw _ | .exit .. | .state _ | .yield .. | .done .. => []
  | .let _ _ rest | .letLifted _ _ rest | .letTuple _ _ rest | .letArray _ _ _ rest
  | .bind _ _ _ rest | .bindLift _ _ _ _ rest | .letBorrow _ _ _ _ _ _ rest => loopStates rest
  | .ite _ a b | .letState _ a b | .matchTag _ _ _ _ _ a b | .matchNull _ _ a b
  | .handle a _ b => loopStates a ++ loopStates b
  | .fold ns _ body _ rest _ => ns ++ loopStates body ++ loopStates rest
  | .letCall _ _ _ _ _ _ _ body _ rest => loopStates body ++ loopStates rest

/-- Whether `e` may be an item of a list literal that `deepIndex` lets the
proof index: built from constants, other literals, and names that `param`
allows, without an index, a call or another local. -/
def literalItem (param : String → Bool) : IR.Expr → Bool
  | .int _ | .bool _ | .string _ => true
  | .var n => param n
  | .ext .wrap64 [a] | .neg a => literalItem param a
  | .intOp _ a b => literalItem param a && literalItem param b
  | .list items _ => literalItemList param items
  | _ => false
where
  literalItemList (param : String → Bool) : List IR.Expr → Bool
    | [] => true
    | e :: es => literalItem param e && literalItemList param es

mutual

/-- Whether `e` is a slice that the link proof can index (`deepIndex`):
a name that `slice` allows, or an index of one at a position that
`allowedPosition` allows. -/
def allowedSlice (slice position : String → Bool) : IR.Expr → Bool
  | .var n => slice n
  | .ext .sliceAt [xs, i, _] => allowedSlice slice position xs && allowedPosition slice position i
  | _ => false

/-- Whether `e` is a position that the link proof can index at: built from
constants, names that `position` allows, and `len` of an allowed slice. -/
def allowedPosition (slice position : String → Bool) : IR.Expr → Bool
  | .int _ => true
  | .var n => position n
  | .ext .wrap64 [a] | .neg a => allowedPosition slice position a
  | .intOp _ a b | .division _ a b =>
    allowedPosition slice position a && allowedPosition slice position b
  | .ext .sliceLen [xs] | .ext .byteLen [xs] => allowedSlice slice position xs
  | _ => false

end

/-- The calls that `b` binds, with their callees and arguments. -/
def callArgs : IR.Body → List (String × List IR.Expr)
  | .value _ | .throw _ | .exit .. | .state _ | .yield .. | .done .. => []
  | .let _ _ rest | .letLifted _ _ rest | .letTuple _ _ rest | .letArray _ _ _ rest =>
    callArgs rest
  | .ite _ a b | .letState _ a b | .matchTag _ _ _ _ _ a b | .matchNull _ _ a b
  | .handle a _ b => callArgs a ++ callArgs b
  | .fold _ _ body _ rest _ => callArgs body ++ callArgs rest
  | .bind _ r args rest | .bindLift _ r args _ rest | .letBorrow _ _ _ r _ args rest => (r.name, args) :: callArgs rest
  | .letCall _ r _ _ _ _ _ body args rest => (r.name, args) :: callArgs body ++ callArgs rest

/-- Whether `e` indexes or slices: `xs[i]`, `s[i]`, `xs[i:]`, their tests,
or `xs[i] = v`. -/
def slicing : IR.Expr → Bool
  | .ext .sliceFrom _ | .ext .sliceFromFault _ => true
  | e => isIndex e

/-- Whether the function `name` with `body` is free of indexes, given the
functions before it that are (`free`). It must neither index nor slice,
and call only such functions of the package: an imported or a recursive
callee, which is not among them, counts as one that indexes. A method
(`T.M`) counts like a function (#425). A struct that it builds (`types`) is
no callee. -/
def indexFree (free types : List String) (_name : String) (body : IR.Body) : Bool :=
  !((bodyParts body).1.any slicing) &&
    body.refs.all fun r => free.contains r.name || types.contains r.name

/-- How many levels of index `e` reads: `g[i][j]` reads two, and so does
`int(s[j])` when the local `s` is `g[i]`. `binding` gives the value of a
local; `fuel` bounds the locals it follows. -/
def indexDepth (binding : String → Option IR.Expr) : Nat → IR.Expr → Nat
  | fuel + 1, .ext .sliceAt (xs :: _) | fuel + 1, .ext .byteAt (xs :: _)
  | fuel + 1, .ext .sliceFault (xs :: _) | fuel + 1, .ext .indexFault (xs :: _) =>
    indexDepth binding fuel xs + 1
  | fuel + 1, .var n => match binding n with
    | some e => indexDepth binding fuel e
    | none => 0
  | _, _ => 0

/-- The parts of the bodies of the loops in `b`, nested loops included. -/
def loopParts : IR.Body → List IR.Expr
  | .ite _ a b | .letState _ a b | .handle a _ b | .matchNull _ _ a b | .matchTag _ _ _ _ _ a b =>
    loopParts a ++ loopParts b
  | .let _ _ rest | .letTuple _ _ rest | .bind _ _ _ rest | .bindLift _ _ _ _ rest | .letArray _ _ _ rest
  | .letBorrow _ _ _ _ _ _ rest | .letLifted _ _ rest => loopParts rest
  | .letCall _ _ _ _ _ _ _ body _ rest => loopParts body ++ loopParts rest
  | .fold _ _ body _ rest _ => (bodyParts body).1 ++ loopParts rest
  | .value _ | .state _ | .yield .. | .done .. | .exit .. | .throw _ => []

/-- The expressions of `b` outside the bodies of its loops, with the items
of each loop. -/
def outerParts : IR.Body → List IR.Expr
  | .value e | .throw e | .exit e _ => subExprs e
  | .state _ | .yield .. | .done .. => []
  | .let _ e rest | .letLifted _ e rest | .letTuple _ e rest => subExprs e ++ outerParts rest
  | .ite c a b => subExprs c ++ outerParts a ++ outerParts b
  | .letState _ a b | .handle a _ b | .matchNull _ _ a b | .matchTag _ _ _ _ _ a b =>
    outerParts a ++ outerParts b
  | .fold _ _ _ items rest _ => subExprs items ++ outerParts rest
  | .bind _ _ args rest | .bindLift _ _ args _ rest | .letBorrow _ _ _ _ _ args rest | .letArray _ _ args rest =>
    subExprsList args ++ outerParts rest
  | .letCall _ _ _ value _ _ _ body args rest =>
    subExprs value ++ subExprsList args ++ outerParts body ++ outerParts rest

/-- The functions that the bodies of the loops in `b` call. -/
def loopCallees : IR.Body → List String
  | .ite _ a b | .letState _ a b | .handle a _ b | .matchNull _ _ a b | .matchTag _ _ _ _ _ a b =>
    loopCallees a ++ loopCallees b
  | .let _ _ rest | .letTuple _ _ rest | .bind _ _ _ rest | .bindLift _ _ _ _ rest | .letArray _ _ _ rest
  | .letBorrow _ _ _ _ _ _ rest | .letLifted _ _ rest => loopCallees rest
  | .letCall _ _ _ _ _ _ _ body _ rest => loopCallees body ++ loopCallees rest
  | .fold _ _ body _ rest _ =>
    (callArgs body).map (·.1) ++
      (bodyParts body).1.filterMap (fun | .call r _ => some r.name | _ => none) ++
      loopCallees rest
  | .value _ | .state _ | .yield .. | .done .. | .exit .. | .throw _ => []

/-- The local or parameter that the index `e` reads in the end: `g` for
`g[i][j]`, and also when a local `a` holds `g[i]` and `e` is `a[j]`. -/
def indexRoot (binding : String → Option IR.Expr) : Nat → IR.Expr → Option String
  | fuel + 1, .ext .sliceAt (xs :: _) | fuel + 1, .ext .byteAt (xs :: _)
  | fuel + 1, .ext .sliceFault (xs :: _) | fuel + 1, .ext .indexFault (xs :: _) =>
    indexRoot binding fuel xs
  | fuel + 1, .var n => match binding n with
    | some e => if isIndex e then indexRoot binding fuel e else some n
    | none => some n
  | _, _ => none

/-- The type of the items of a slice of type `t`, after all its levels. -/
def itemTy : IR.Ty → IR.Ty
  | .list t => itemTy t
  | t => t

/-- The type of the items that the index `e` reads in the end, when its root
(see `indexRoot`) is a parameter of a slice type in `params`, a local bound
to one, such as the element of a loop over one, or a local list literal
(#425). -/
def indexItems (params : List (String × IR.Ty)) (binding : String → Option IR.Expr)
    (fuel : Nat) (e : IR.Expr) : Option IR.Ty :=
  let param (n : String) := (params.lookup n).bind fun
    | t@(.list _) => some (itemTy t)
    | _ => none
  if !isIndex e then none else match indexRoot binding fuel e with
    | some n => (param n).orElse fun _ => match binding n with
      | some (.var m) => param m
      | some (.list _ t) => some (itemTy t)
      | _ => none
    | none => none

/-- Whether the index `e` reads a slice of structs in the end (`indexItems`). -/
def structIndex (params : List (String × IR.Ty)) (binding : String → Option IR.Expr)
    (fuel : Nat) (e : IR.Expr) : Bool :=
  indexItems params binding fuel e matches some (.struct _)

/-- Whether the index `e` reads a slice of bools in the end (`indexItems`). -/
def boolIndex (params : List (String × IR.Ty)) (binding : String → Option IR.Expr)
    (fuel : Nat) (e : IR.Expr) : Bool :=
  indexItems params binding fuel e == some .bool

/-- Whether `b` has a branch or a loop of its own: an `if`, a `switch`, a
match or a loop. The test of a fault, an `if` whose branch throws, such as
the bounds check of an index, is no branch. -/
def hasBranch : IR.Body → Bool
  | .ite _ (.throw _) b => hasBranch b
  | .ite .. | .matchNull .. | .matchTag .. | .fold .. => true
  | .letState _ a b | .handle a _ b => hasBranch a || hasBranch b
  | .let _ _ rest | .letTuple _ _ rest | .bind _ _ _ rest | .bindLift _ _ _ _ rest | .letArray _ _ _ rest
  | .letBorrow _ _ _ _ _ _ rest | .letLifted _ _ rest => hasBranch rest
  | .letCall _ _ _ _ _ _ _ body _ rest => hasBranch body || hasBranch rest
  | .value _ | .state _ | .yield .. | .done .. | .exit .. | .throw _ => false

/-- The weighted index depth that `branchIndex` limits: the levels of the
deepest read of a slice of bools or structs, which counts one level more,
plus the levels of the deepest other read or of the deepest function the
function calls (`bodyIndexDepth`). The two add up because the proof splits
the other read again in each case of the bool or the struct
(`BranchBool1IntD2` in tests/go/enumerate). -/
def weightedDepth (depths : List (String × Nat)) (params : List (String × IR.Ty))
    (body : IR.Body) : Nat :=
  let es := (bodyParts body).1
  let bound := binders body
  let binding (n : String) : Option IR.Expr := (bound.find? (·.1 == n)).bind (·.2)
  let fuel := bound.length + 8
  let costly (e : IR.Expr) := structIndex params binding fuel e || boolIndex params binding fuel e
  let reads := es.filter isIndex
  let family := reads.foldl (fun m e => if costly e then max m (indexDepth binding fuel e + 1) else m) 0
  let other := reads.foldl (fun m e => if costly e then m else max m (indexDepth binding fuel e)) 0
  let calls := (callArgs body).map (·.1) ++ es.filterMap (fun | .call r _ => some r.name | _ => none)
  family + calls.foldl (fun m c => max m ((depths.lookup c).getD 0)) other

/-- The blanket limit of #425: a function whose weighted index depth
(`weightedDepth`) reaches three, and that branches or loops, itself or
through a callee (`branchy`), has no certificate. Each case split of a
branch multiplies the splits of the indexes, and the rules of `deepIndex`
for single shapes kept missing combinations (`MixedIf` in
tests/certificates/issue-425.go). It applies only to the functions that
main's rules refuse (`legacyIndex`); those keep main's admission. -/
def branchIndex (depths : List (String × Nat)) (branchy : List (String × Bool)) (name : String)
    (params : List (String × IR.Ty)) (body : IR.Body) : Option String :=
  if weightedDepth depths params body < 3 || !(branchy.lookup name).getD false then none
  else some "only up to two levels of index in all, where an index of structs or bools counts one more and adds to the deepest other index or callee, have a certificate yet in a function that branches or loops (#425)"

/-- How many levels of index the function with `params` and `body` reads,
counting the byte of a string as one, an index of structs or bools as one
more (`structIndex`, `boolIndex`), and those of the functions it calls: `depths` holds them
for the functions before it. -/
def bodyIndexDepth (depths : List (String × Nat)) (params : List (String × IR.Ty))
    (body : IR.Body) : Nat :=
  let es := (bodyParts body).1
  let bound := binders body
  let binding (n : String) : Option IR.Expr := (bound.find? (·.1 == n)).bind (·.2)
  let fuel := bound.length + 8
  let own := es.foldl (fun m e =>
    if isIndex e then
      let extra := structIndex params binding fuel e || boolIndex params binding fuel e
      max m (indexDepth binding fuel e + if extra then 1 else 0)
    else m) 0
  let calls := (callArgs body).map (·.1) ++ es.filterMap (fun | .call r _ => some r.name | _ => none)
  calls.foldl (fun m c => max m ((depths.lookup c).getD 0)) own

/-- An integer list literal and its append must be consecutive bindings in
one block. A flat list of bindings loses the branch or loop between them.
An append behind a condition would split the proof at each such list. -/
private def appendedLiterals (item : String → Bool) : IR.Body → List String
  | .let n (.list xs .int) (.let m (.ext .sliceAppend [.var x, .list ys .int]) rest) =>
    let more := appendedLiterals item rest
    if n == m && n == x && xs.all (literalItem item) && ys.all (literalItem item) then n :: more else more
  | .let _ _ rest | .letLifted _ _ rest | .letTuple _ _ rest | .letArray _ _ _ rest
  | .bind _ _ _ rest | .bindLift _ _ _ _ rest | .letBorrow _ _ _ _ _ _ rest => appendedLiterals item rest
  | .ite _ a b | .letState _ a b | .matchTag _ _ _ _ _ a b | .matchNull _ _ a b
  | .handle a _ b | .fold _ _ a _ b _ | .letCall _ _ _ _ _ _ _ a _ b =>
    appendedLiterals item a ++ appendedLiterals item b
  | _ => []

/-- Why the function with `params`, result `ret` and `body` indexes in a
way that the link proof cannot afford, or `none` when it can (#406, #425).
The proof unfolds and splits each index again, and when an index takes its
position or its slice from another index, through a local, a call, a
branch, a loop or a write, the splits multiply past the heartbeat limit.

Two rounds of review each found a shape that a rule of exclusions let
through, so the rule is an allowlist. A function gets a theorem only when
each of these holds:

- Each argument of a call of a function that may index is a constant, a
  parameter or counter that keeps its value, `len` of an allowed slice, or
  arithmetic and division on them, since the callee may index at it.
- A call in a loop body is of a function that reads at most two levels of
  index, its callees' included, where an index of structs or bools counts
  one more (`bodyIndexDepth`).
- Each index reads an allowed slice at an allowed position. The position is
  built from `int` parameters, constants, the counters of loops over a list
  literal of constants or up to such a bound, and `len` of such a slice.
  The slice is a parameter, a local list literal of constants and
  parameters that hold no slice, a local that indexes one of them once, or
  an index of one of them, where none is bound again. A single write to a
  flat slice is no binding, but a write to a slice of slices or strings
  that the function also reads is. An integer list literal can also have
  one append of literal items as its only other binding, immediately after
  the literal in the same block (`appendedLiterals`). A function that uses
  this has at most four index checks on any slice.
- An index that ends in a byte of a string reads at most three levels.
- An index in a loop body reads at most three levels.
- Outside a loop, an index of a local list literal reads one level, and
  not of a literal of bools.
- An index of a slice of structs or bools reads at most two levels outside
  a loop body and one inside (`structIndex`, `boolIndex`).
- Beside a read of a slice of bools in a loop body, every other read in the
  function and every callee reads one level. Beside a read of a slice of
  structs in a loop body, every other read in a loop body reads one level,
  and every other read and callee two. An index of
  structs reads one level as the argument of a call, such as the receiver
  of a method.

A function that branches or loops also reads at most two weighted levels
in all (`branchIndex`). These rules apply only to the functions that main's
rules refuse: a function that `legacyIndex` admits keeps main's admission
and link proof.

Levels count the byte of a string and follow locals. tests/go/enumerate
certifies each combination of these shapes and checks that Lean accepts
every theorem. -/
def deepIndex (free : List String) (depths : List (String × Nat)) (params : List (String × IR.Ty))
    (_ret : IR.Ty) (body : IR.Body) : Option String :=
  let (es, _) := bodyParts body
  let bound := binders body
  -- A write `xs[i] = v` binds `xs` again to `sliceSet xs i v`. The link
  -- proof reads an index after a single write, so one write does not count
  -- as a binding. After two, a read splits on both writes and exceeds the
  -- heartbeat limit (`WriteTwice` in tests/certificates/issue-425.go), so
  -- each write counts then.
  let write (n : String) : String × Option IR.Expr → Bool
    | (m, some (.ext .sliceSet (.var x :: _))) => m == n && x == n
    | _ => false
  -- A loop binds its state again, which only writes change.
  let states := loopStates body
  -- A read after a write to a slice of slices splits on the write at each
  -- level and exceeds the limit too (`Nested` in issue-425.go), so the
  -- exception holds only for a slice whose items are no slices, or one that
  -- nothing reads by index.
  -- A string item is such a level too: `int(xs[j][k])` after `xs[i] = "abc"`
  -- exceeds the limit as well (#425).
  let nested (n : String) :=
    es.any (fun | .ext .sliceAt (.var m :: _) => m == n | _ => false) &&
    (params.any (fun (m, t) => m == n && (t matches .list (.list _) || t == .list .string)) ||
      bound.any fun
      | (m, some (.list _ t)) => m == n && (t matches .list _ || t == .string)
      | _ => false)
  let once (n : String) :=
    let writes := (bound.filter (write n)).length
    (bound.filter fun b => b.1 == n && (writes > 1 || nested n || !write n b)).length -
      (states.filter (· == n)).length
  let param (n : String) :=
    params.any (fun (m, t) => m == n && t == .int) && once n == 0
  -- A parameter that keeps its value and holds no slice: an item of a list
  -- literal that the proof may index.
  let item (n : String) :=
    params.any (fun (m, t) => m == n && !(t matches .list _)) && once n == 0
  let appended := appendedLiterals item body
  -- Eight such lists, each read under its own `if` in one loop, exhaust the
  -- heartbeat limit. Reads of other slices add to the same cost, so count
  -- them too. Count bounds checks rather than sliceAt: the panic arm can
  -- repeat the expression that the success arm reads.
  let checks := es.countP fun
    | .ext .sliceFault _ => true
    | _ => false
  let extended (n : String) :=
    checks ≤ 4 && appended.contains n && !(params.any (·.1 == n)) && bound.countP (·.1 == n) == 2
  -- A parameter or a local list literal whose items index nothing.
  let literal (n : String) :=
    (params.any (·.1 == n) && once n == 0) || extended n || (once n == 1 && bound.any fun
      | (m, some (.list items _)) => m == n && !(params.any (·.1 == n)) &&
        items.all (literalItem item)
      | _ => false)
  -- Also a local with a single binding to an index of such a slice, or the
  -- element of a loop over one. The link proof rewrites each index of a
  -- slice of slices to an encoded list, so the depth costs nothing (#406).
  -- A slice that an index at another index gives stays out.
  let slice (n : String) :=
    literal n || (once n == 1 && !(params.any (·.1 == n)) && bound.any fun
      | (m, some e) => m == n && allowedSlice literal param e
      | _ => false)
  -- An `int` parameter that keeps its value, or the counter of a loop over
  -- a list literal that nothing binds again.
  -- The bounds of a counter: built from such parameters, constants and `len`.
  let bounds := allowedPosition slice param
  let position (n : String) :=
    param n || (once n == 1 && !(params.any (·.1 == n)) && bound.any fun
        | (m, some (.list items _)) => m == n && items.all fun
          | .int _ => true
          | _ => false
        | (m, some (.ext .upTo [a, b])) => m == n && bounds a && bounds b
        -- The element of a loop over an `int` slice parameter: the proof
        -- reads it from the loop lemma, not from an index (#425).
        | (m, some (.var xs)) => m == n && once xs == 0 &&
          params.any (fun (p, t) => p == xs && t == .list .int)
        | _ => false)
  let base := allowedSlice slice position
  let pos := allowedPosition slice position
  let allowed : IR.Expr → Bool
    | .ext .sliceAt (xs :: i :: _) | .ext .sliceFault (xs :: i :: _)
    | .ext .byteAt (xs :: i :: _) | .ext .indexFault (xs :: i :: _)
    | .ext .sliceSet (xs :: i :: _) => base xs && pos i
    | _ => true
  let binding (n : String) : Option IR.Expr :=
    (bound.find? (·.1 == n)).bind (·.2)
  let depth := indexDepth binding (bound.length + 8)
  -- A callee may index at an argument, so an argument that carries an index,
  -- directly or through a local, chains the two indexes. Whether or not the
  -- function indexes itself, each argument of a callee that may index
  -- (`indexFree`) is a constant, a parameter or a counter that keeps its
  -- value, `len` of an allowed slice, or arithmetic on them.
  let argName (n : String) := (params.any (·.1 == n) && once n == 0) || position n
  let field : IR.Expr → Bool
    | .bool _ | .string _ => true
    | a => allowedPosition slice argName a
  -- A struct literal of such fields carries no index, also through a local
  -- with a single binding (#425).
  let record (n : String) :=
    once n == 1 && !(params.any (·.1 == n)) && bound.any fun
      | (m, some (.struct fs _ _)) => m == n && fs.all (field ·.2)
      | _ => false
  let argument : IR.Expr → Bool
    | .struct fs _ _ => fs.all (field ·.2)
    | .var n => record n || field (.var n)
    | a => field a
  let reads (e : IR.Expr) := isIndex e && !(e matches .ext .sliceSet _)
  -- A read whose items are structs, directly or through a local.
  let structIdx (e : IR.Expr) := match e with
    | .var n => match binding n with
      | some v => reads v && structIndex params binding (bound.length + 8) v
      | none => false
    | e => reads e && structIndex params binding (bound.length + 8) e
  -- A read of a slice of bools, on which the proof splits.
  let boolIdx (e : IR.Expr) := reads e && boolIndex params binding (bound.length + 8) e
  -- The local list literal that a read reads in the end, if any.
  let literalRoot (e : IR.Expr) := match indexRoot binding (bound.length + 8) e with
    | some n => !(params.any (·.1 == n)) && bound.any fun
      | (m, some (.list _ _)) => m == n
      | _ => false
    | none => false
  -- Whether that literal holds bools.
  let boolLiteral (e : IR.Expr) := match indexRoot binding (bound.length + 8) e with
    | some n => bound.any fun
      | (m, some (.list _ t)) => m == n && t == .bool
      | _ => false
    | none => false
  -- The allowlist. Each check names the shape that it refuses, and every
  -- shape it lets through is one that tests/go/enumerate certifies and Lean
  -- accepts.
  if (callArgs body ++ es.filterMap (fun | .call r args => some (r.name, args) | _ => none)).any
      (fun (callee, args) => !free.contains callee && !args.all argument) then
    some "only calls whose arguments are constants, parameters, counters, len and arithmetic on them have a certificate yet, since the callee may index at them (#406)"
  -- The loop step unfolds the link of each callee, so the callee's levels
  -- count in the loop: three exceed the limit (`Deep3Loop` in issue-425.go).
  else if (loopCallees body).any (fun c => (depths.lookup c).getD 0 > 2) then
    some "only calls in a loop body of functions that index at most two levels deep have a certificate yet (#425)"
  else if !(es.any isIndex) then none
  else if !(es.all allowed) then
    some "only indexes of parameters, local list literals and locals that index them once, at positions built from int parameters, constants, counters and len, have a certificate yet (#406)"
  -- Four levels that end in a byte of a string, or four levels in a loop
  -- body, exceed the limit (`Bytes4` and `Loop4` in issue-425.go).
  else if es.any (fun | e@(.ext .byteAt _) => depth e > 3 | _ => false) then
    some "only up to three levels of index that end in a byte of a string have a certificate yet (#425)"
  else if (loopParts body).any (fun e => reads e && depth e > 3) then
    some "only up to three levels of index in a loop body have a certificate yet (#425)"
  -- An index of a slice of structs or bools costs more than one of ints:
  -- the proof unfolds a struct again for each field, and splits on a bool
  -- for each branch. Lean accepts two levels outside a loop and one in a
  -- loop body, and a struct of one level as the receiver of a method or
  -- the argument of a call, but rejects one more of each (`Pt3`, `Pt2Meth`
  -- and `Bool3` in issue-425.go).
  else if (outerParts body).any (fun e => (structIdx e || boolIdx e) && depth e > 2) then
    some "only up to two levels of index of a slice of structs or bools have a certificate yet (#425)"
  else if (loopParts body).any (fun e => structIdx e && depth e > 1) then
    some "only one level of index of a slice of structs in a loop body has a certificate yet (#425)"
  -- Two levels of bools in a loop body exceed the limit with the link
  -- proof of #425; main's rules admit the shapes of them that Lean accepts
  -- with main's proof (`Bool2Loop` in issue-425.go).
  else if (loopParts body).any (fun e => boolIdx e && depth e > 1) then
    some "only one level of index of a slice of bools in a loop body has a certificate yet (#425)"
  else if (callArgs body ++ es.filterMap (fun | .call r args => some (r.name, args) | _ => none)).any
      (fun (_, args) => args.any fun a => structIdx a && depth a > 1) then
    some "only one level of index of a slice of structs as the receiver of a method or the argument of a call has a certificate yet (#425)"
  -- A loop body that reads both a slice of bools and another index splits
  -- on the bool for each case of the other read, so the step or the link
  -- exceeds the limit once the other read, anywhere in the function or in a
  -- function it calls, reads two levels (`MixedLoop` and
  -- `HiddenOutside` in issue-425.go). The deepest of the
  -- other reads and callees sets the limit for all of them together.
  else if (loopParts body).any (fun e => boolIdx e) &&
      ((es.any fun e => reads e && depth e > 1 && !((loopParts body).contains e && boolIdx e)) ||
       body.refs.any fun r => (depths.lookup r.name).any (· > 1)) then
    some "only one level of index beside a read of a slice of bools in a loop body has a certificate yet, also in the functions it calls (#425)"
  -- The same holds for a slice of structs and another read in a loop body
  -- in a loop body. Outside the loop, in the function or
  -- a function it calls, two levels pass and three exceed the limit
  -- (`MixedPt1OuterD3` and `MixedPt1HelperD3` in tests/go/enumerate).
  else if (loopParts body).any (fun e => structIdx e) &&
      ((loopParts body).any (fun e => reads e && depth e > 1 && !structIdx e) ||
       (es.any fun e => reads e && depth e > 2 && !structIdx e) ||
       body.refs.any fun r => (depths.lookup r.name).any (· > 2)) then
    some "only one level of index beside a read of a slice of structs in a loop body, and two outside it and in the functions it calls, have a certificate yet (#425)"
  -- Outside a loop, two levels of a local list literal exceed the cases
  -- that `go_bools` splits (`D2IntLitW0` in tests/go/enumerate).
  else if (outerParts body).any (fun e => reads e && literalRoot e && depth e > 1) then
    some "only one level of index of a local list literal outside a loop has a certificate yet (#425)"
  -- Nor does it split a branch on a bool that such an index reads
  -- (`D1BoolLitW0` in tests/go/enumerate).
  else if (outerParts body).any (fun e => reads e && literalRoot e && boolLiteral e) then
    some "only an index of a local list literal of ints or strings outside a loop has a certificate yet (#425)"
  else none

/-- The decoder of a type that a loop lemma reads back from the environment:
a function from `Eval.Val` to the Lean value. -/
def decoder (structs : Structs) : IR.Ty → Option String
  | .int => some "tolean.Go.Certify.decInt"
  | .bool => some "tolean.Go.Certify.decBool"
  | .string => some "tolean.Go.Certify.decStr"
  | .list t => do return s!"(tolean.Go.Certify.decSlice {← decoder structs t})"
  | .struct ⟨"", name⟩ =>
    if (structs.lookup name).isSome then some (s!"dec.{tolean.IR.identName name}") else none
  | _ => none

/-- The definition of the decoder of the struct `name`, the inverse of its
encoder, and the simp lemma that says so. `none` when a field has no
decoder. -/
def structDecoder (structs : Structs) (ns name : String) (fields : List (String × IR.Ty)) :
    Option String := do
  let ty := s!"_root_.{ns}.{tolean.IR.identName name}"
  let decs ← fields.mapM fun (_, t) => decoder structs t
  let pats := ", ".intercalate ((List.range fields.length).map fun i => s!"(_, v{i})")
  let inits := ", ".intercalate ((fields.zip decs).zipIdx.map fun (((f, _), d), i) =>
    s!"{tolean.IR.identName f} := {d} v{i}")
  let dec := s!"dec.{tolean.IR.identName name}"
  let enc := s!"enc.{tolean.IR.identName name}"
  return s!"/-- The `{name}` that a value of the interpreter holds. -/\n" ++
    s!"def {dec} : Val → {ty}\n" ++
    s!"  | .strct [{pats}] => \{ {inits} }\n" ++
    s!"  | _ => default\n\n" ++
    s!"@[simp] theorem dec.{tolean.IR.identName s!"{name}_enc"}.{tolean.IR.identName name} (v : {ty}) : {dec} ({enc} v) = v := by\n" ++
    s!"  cases v; simp [{dec}, {enc}]\n"

/-- The loops of a body, outer ones first. -/
def loopsOf : IR.Body → List IR.Body
  | .ite _ a b | .letState _ a b | .handle a _ b | .matchNull _ _ a b | .matchTag _ _ _ _ _ a b =>
    loopsOf a ++ loopsOf b
  | .let _ _ rest | .letTuple _ _ rest | .bind _ _ _ rest | .bindLift _ _ _ _ rest | .letArray _ _ _ rest
  | .letBorrow _ _ _ _ _ _ rest | .letLifted _ _ rest => loopsOf rest
  | .letCall _ _ _ _ _ _ _ body _ rest => loopsOf body ++ loopsOf rest
  | f@(.fold _ _ body _ rest _) => f :: (loopsOf body ++ loopsOf rest)
  | .value _ | .state _ | .yield .. | .done .. | .exit .. | .throw _ => []

def term {α : Type} [Repr α] (x : α) : String := (repr x).pretty 100

def indent (text : String) : String :=
  "\n".intercalate ((text.splitOn "\n").map ("  " ++ ·))

/-- `term x`, with each line after the first indented by `by_`. -/
def termIn {α : Type} [Repr α] (by_ : String) (x : α) : String :=
  "\n".intercalate (match (term x).splitOn "\n" with
    | first :: rest => first :: rest.map (by_ ++ ·)
    | [] => [])

/-- What a link theorem needs besides the loop lemmas to run a loop. -/
def loopSimps : List String :=
  ["tolean.Go.Certify.decAt", "tolean.Go.Certify.setNames", "tolean.Go.IR.Expr.items", "List.foldl_map", "List.foldlM_map", "afterFold",
    "Function.comp_def"]

/-- What a loop lemma needs to know about the rest of the function and the
package. -/
structure LoopCalls where
  /-- The types of the locals in scope where the loop runs. -/
  locals : List (String × IR.Ty) := []
  /-- For each function with a theorem and no loop, how deep its calls go:
  `0` for one that calls none. -/
  depth : List (String × Nat) := []
  /-- A mixed package has two IR tables. A loop with calls must use the
  same table as the link theorem that uses it. -/
  program : String := "ir"
  /-- The functions that run a loop, directly or through a call. -/
  loopUsers : List String := []
  /-- The definitions that unfold a call: `ir` and the printed functions. -/
  defs : List String := []
  /-- The loop lemmas of the functions before this one. -/
  loops : List String := []
  /-- The structs of the package, with the namespace of the printed code. -/
  structs : Structs := []
  ns : String := ""
  /-- Whether admission used the rules of #425. Both tactic names now use
  the same compositional link proof. -/
  deep : Bool := false
  /-- The function uses a struct that holds a struct. -/
  nested : Bool := false
  /-- The encoders of the structs. -/
  encoders : List String := []

/-- The type of `e` where the locals have the types `env`, when it is plain
to see: a literal, a local, a list with its element type, a struct or an
integer operation. -/
def exprTy (env : List (String × IR.Ty)) : IR.Expr → Option IR.Ty
  | .int _ => some .int
  | .bool _ => some .bool
  | .string _ => some .string
  | .var n => env.lookup n
  | .list _ t => some (.list t)
  | .struct _ ref [] => some (.struct ref)
  | .structUpdate base _ => exprTy env base
  | .intOp .. => some .int
  | .ext .wrap64 _ => some .int
  | .ext .sliceLen _ => some .int
  | .ext .sliceFrom (a :: _) | .ext .sliceAppend (a :: _) => exprTy env a
  | _ => none

/-- Each loop of `b`, in the order of `loopsOf`, with the types of the
locals in scope where it runs: `env`, and those that `let` binds before it on
its path, where it can tell them. The latest binding of a name comes first,
and a branch does not see the locals of the other. -/
def loopsTyped (env : List (String × IR.Ty)) : IR.Body → List (IR.Body × List (String × IR.Ty))
  | .let n e rest =>
    let env := match exprTy env e with
      | some t => (n, t) :: env
      | none => env.filter (·.1 != n)
    loopsTyped env rest
  | .ite _ a b | .handle a _ b | .matchNull _ _ a b | .matchTag _ _ _ _ _ a b =>
    loopsTyped env a ++ loopsTyped env b
  -- A local that a binding without a plain type gives a new value leaves
  -- `env`, rather than keep a type from an earlier binding.
  | .letState _ a b => loopsTyped env a ++ loopsTyped env b
  | .letTuple ns _ rest => loopsTyped (env.filter (!ns.contains ·.1)) rest
  | .bind n _ _ rest | .bindLift n _ _ _ rest | .letArray n _ _ rest | .letLifted n _ rest =>
    loopsTyped (env.filter (·.1 != n)) rest
  | .letBorrow _ _ _ _ _ _ rest => loopsTyped env rest
  | .letCall _ _ _ _ _ _ _ body _ rest => loopsTyped env body ++ loopsTyped env rest
  | f@(.fold _ _ body _ rest _) => (f, env) :: (loopsTyped env body ++ loopsTyped env rest)
  | .value _ | .state _ | .yield .. | .done .. | .exit .. | .throw _ => []

/-- A rewrite rule, named `lname`, for the loop `fold` of the function
`fname` with the parameters `params`: the evaluator runs it as the printed
`List.foldl`, `List.foldlM` or `forIn`, in each environment where the locals
that it reads have values of their types. Its proof applies `exec_fold` or
one of its variants. The error says why the loop has none. -/
def loopLemma (names : tolean.IR.Names) (fname lname : String) (params : List (String × IR.Ty))
    (calls : LoopCalls) : IR.Body → Except String String
  | .fold stateNames element body items _ info => do
    if info.returns.isSome then
      throw "a loop that a return can end has no certificate yet"
    if !(loopsOf body).isEmpty then throw "a loop in a loop has no certificate yet"
    -- A body that calls a function runs the function's body from `ir`, and
    -- needs the fuel for the deepest chain of calls.
    let callRefs := (body.refs.map (·.name)).filter fun r => (calls.structs.lookup r).isNone
    let fuelNeed ← callRefs.foldlM (fun m r => do
      let some d := calls.depth.lookup r
        | throw "a loop whose body calls a function that has no certificate has no lemma"
      return max m (d + 1)) 0
    let withCalls := !callRefs.isEmpty
    let fs := "fs"
    if stateNames.isEmpty then throw "a loop that changes no local has no certificate yet"
    match items with
    | .var _ | .ext .upTo _ | .list .. => pure ()
    | _ => throw "a range loop over a slice expression other than a local has no certificate yet"
    let typed := stateNames.zip info.stateTypes ++ info.scope ++ calls.locals ++ params
    let (reads, binds) := bodyVars body
    let captured := reads.eraseDups.filter fun n =>
      n != element && !stateNames.contains n && !binds.contains n
    let unsupported := "only int, bool, string, struct and slice locals have a loop certificate yet"
    -- Each local of the state, then each other local that the body reads:
    -- its name, Lean type, encoder and decoder.
    let codec (n : String) : Except String (String × String × String × String) := do
      let some t := typed.lookup n | throw s!"cannot infer the type of local '{n}' for the loop certificate"
      let some (ty, enc) := encoder calls.structs calls.ns t | throw unsupported
      let some dec := decoder calls.structs t | throw unsupported
      return (n, ty, enc, dec)
    let state ← stateNames.mapM codec
    let others ← captured.mapM codec
    let some (_, encX) := encoder calls.structs calls.ns info.elem | throw unsupported
    let some decX := decoder calls.structs info.elem | throw unsupported
    let quote := Sexp.quote
    let inv (ρ : String) : String :=
      " ∧ ".intercalate ((state ++ others).map fun (n, _, enc, dec) =>
        s!"{ρ}.lookup {quote n} = some ({enc} (tolean.Go.Certify.decAt {dec} {ρ} {quote n}))")
    let count := state.length
    let stateTy := " × ".intercalate (state.map (·.2.1))
    -- The `i`th part of the state `t`, as `encoder` writes it for a tuple.
    let proj (i : Nat) : String :=
      "t" ++ String.join (List.replicate (min i (count - 1)) ".2") ++ (if i + 1 < count then ".1" else "")
    let encS := s!"(fun (t : {stateTy}) => [{", ".intercalate (state.mapIdx fun i (_, _, enc, _) => s!"{enc} {proj i}")}])"
    let decS (ρ : String) : String :=
      let parts := state.map fun (n, _, _, dec) => s!"tolean.Go.Certify.decAt {dec} {ρ} {quote n}"
      if count == 1 then String.join parts else "(" ++ ", ".intercalate parts ++ ")"
    -- A body that can panic runs in `Except Go.Panic`, and the output folds it
    -- with `List.foldlM`.
    let throws := body.throws
    let lines := "\n".intercalate (tolean.IR.indentBy "        " (body.lines names throws))
    -- A loop that a `break` can end runs with `forIn`, and its step gives a
    -- `ForInStep`.
    let breaks := info.breaks
    let stepVal := if breaks then s!"{tolean.IR.leanName names "ForInStep"} ({stateTy})" else stateTy
    let stepTy := if throws then s!"Except tolean.Go.Panic ({stepVal})"
      else if breaks then s!"{tolean.IR.leanName names "Id"} ({stepVal})" else stateTy
    let fn := s!"fun {tolean.IR.foldBinders names stateNames element info} => (\n{lines} : {stepTy})"
    let fn := if others.isEmpty then fn else
      s!"(fun {" ".intercalate (others.map fun (n, ty, _, _) => s!"({tolean.IR.identName n} : {ty})")} => {fn}) " ++
        " ".intercalate (others.map fun (n, _, _, dec) => s!"(tolean.Go.Certify.decAt {dec} ρ {quote n})")
    let step := s!"(fun ({if others.isEmpty then "_" else "ρ"} : tolean.Go.Eval.Env) => {fn})"
    let hyps := (List.range (count + others.length)).map (s!"h{·}")
    let bindHyps := if hyps.length == 1 then "have h0 := hI"
      else "obtain ⟨" ++ ", ".intercalate hyps ++ "⟩ := hI"
    let destruct := if count ≤ 1 then "" else
      s!"    obtain ⟨{", ".intercalate ((List.range count).map (s!"s{·}"))}⟩ := s\n"
    let alts := " | ".intercalate (List.replicate count "rfl")
    let stateHyps := (List.range count).map fun i => s!"set_of_lookup h{i}"
    let run := if breaks then s!"forIn vs ({decS "ρ"}) (fun v s => {step} ρ ({decX} v) s)"
      else if throws then s!"vs.foldlM (fun s v => {step} ρ s ({decX} v)) ({decS "ρ"})"
      else s!"vs.foldl (fun s v => {step} ρ s ({decX} v)) ({decS "ρ"})"
    let result := if throws then
        s!"        afterFold (fun t => tolean.Go.IR.Body.exec {fs} fuel (tolean.Go.Certify.setNames ρ {term stateNames} ({encS} t)) rest)\n" ++
        s!"          ({run}) := by\n"
      else
        s!"        tolean.Go.IR.Body.exec {fs} fuel (tolean.Go.Certify.setNames ρ {term stateNames} ({encS}\n" ++
        s!"          ({if breaks then s!"{tolean.IR.leanName names "Id.run"} ({run})" else run}))) rest := by\n"
    let what := if breaks then "forIn" else if throws then "List.foldlM" else "List.foldl"
    let rule := match breaks, throws with
      | true, true => "exec_forInM" | true, false => "exec_forIn"
      | false, true => "exec_foldM" | false, false => "exec_fold"
    return s!"open tolean in\n" ++
      s!"/-- The loop over `{element}` in `{fname}` runs as the printed `{what}`. -/\n" ++
      (if withCalls then s!"theorem {lname} (fs : List (tolean.DeclRef × List String × tolean.Go.IR.Body))\n" ++
          s!"    (hfs : fs = tolean.Go.IR.functions {calls.program}) (fuel : Nat) (hfuel : {fuelNeed} ≤ fuel)\n"
        else s!"theorem {lname} (fs : List (tolean.DeclRef × List String × tolean.Go.IR.Body)) (fuel : Nat)\n") ++
      s!"    (rest : tolean.Go.IR.Body) (info : tolean.IR.LoopInfo tolean.Go.IR.TyExt)\n" ++
      s!"    (ρ : tolean.Go.Eval.Env) (hI : {inv "ρ"})\n" ++
      s!"    (hv : ∀ vs, tolean.Go.IR.Expr.items {fs} fuel ρ ({termIn "        " items}) = some vs →\n" ++
      s!"      ∀ v ∈ vs, {encX} ({decX} v) = v) :\n" ++
      s!"    tolean.Go.IR.Body.exec {fs} fuel ρ (tolean.IR.Body.fold {term stateNames} {quote element}\n" ++
      s!"      ({termIn "        " body})\n" ++
      s!"      ({termIn "        " items}) rest info) =\n" ++
      s!"      (tolean.Go.IR.Expr.items {fs} fuel ρ ({termIn "        " items})).bind fun vs =>\n" ++
      result ++
      (if withCalls then s!"  subst hfs\n  obtain ⟨k, rfl⟩ : ∃ k, fuel = k + {fuelNeed} := ⟨fuel - {fuelNeed}, by omega⟩\n" else "") ++
      s!"  refine {rule} _ _ {term stateNames} {quote element} _ _ rest info {encX} {decX} {encS} (fun ρ => {decS "ρ"})\n" ++
      s!"    {step}\n" ++
      s!"    (fun ρ => {inv "ρ"}) (by decide) (fun _ => rfl) ?_ ?_ ?_ ρ hI hv\n" ++
      s!"  · intro ρ hI n hn\n" ++
      s!"    {bindHyps}\n" ++
      s!"    simp only [List.mem_cons, List.not_mem_nil, or_false] at hn\n" ++
      s!"    rcases hn with {alts} <;> simp [{", ".intercalate ((List.range count).map (s!"h{·}"))}]\n" ++
      s!"  · intro ρ s x hI\n" ++
      s!"    {bindHyps}\n" ++ destruct ++
      -- A callee with a loop runs it through that loop's lemma.
      -- Unrelated loop lemmas unfold decoders that a step with only ordinary
      -- calls does not need. With a condition loop this can make simp recurse.
      (let calleeLoops := withCalls && !calls.loops.isEmpty &&
         callRefs.any calls.loopUsers.contains
       let extra := calls.encoders ++ (if !withCalls then [] else calls.defs) ++
         (if calleeLoops then calls.loops ++ loopSimps else [])
       let extra := extra.eraseDups
       -- `decAt` unfolds there, for the callee's locals, so the locals
       -- of this loop become variables first: `h0` would rewrite its own
       -- `decAt` forever.
       let gens := if calleeLoops then String.join ((state ++ others).zipIdx.map fun ((n, _, _, dec), i) =>
         s!"    generalize tolean.Go.Certify.decAt {dec} ρ {quote n} = c{i} at *\n") else ""
       gens ++ s!"    {if calls.nested then (if calleeLoops then "go_nested_loop_link" else "go_nested_link") else if calleeLoops then (if calls.deep then "go_deep_loop_link" else "go_loop_link") else if calls.deep then "go_deep_link" else "go_link"} [tolean.Go.Certify.setNames, lookup_set_self, lookup_set_ne, isSome_lookup_set, Id.run, {", ".intercalate (hyps ++ extra)}]\n") ++
      s!"  · intro ρ hI\n" ++
      s!"    {bindHyps}\n" ++
      s!"    simp [tolean.Go.Certify.setNames, {", ".intercalate stateHyps}]"
  | _ => throw "not a loop"

/-! ### Main's admission (#425)

These rules preserve the earlier type and index limits. Only a function
that the legacy layer refuses goes through the rules of #406 and #425
(`deepIndex`, `branchIndex`). The historical tactic names remain in the
generated text, but both now invoke the same compositional proof. -/

/-- How many indexes a value of type `t` takes in a row: one for a slice
and one for a string, so `2` for `[]string` and `3` for `[][][]int`. -/
def legacyIndexLevels : IR.Ty → Nat
  | .list t => legacyIndexLevels t + 1
  | .string => 1
  | _ => 0

/-- Whether the function `name` with `body` is free of indexes, given the
functions before it that are (`free`). It must neither index nor slice,
and call only such functions of the package: an imported or a recursive
callee, which is not among them, counts as one that indexes, and so does a
method (`T.M`). A struct that it builds (`types`) is no callee. -/
def legacyIndexFree (free types : List String) (name : String) (body : IR.Body) : Bool :=
  !name.contains '.' && !((bodyParts body).1.any slicing) &&
    body.refs.all fun r => free.contains r.name || types.contains r.name

/-- Whether the function with `params`, result `ret` and `body` may index
in a way that the link proof cannot afford (#406). The proof unfolds and
splits each index again, and when an index takes its position or its slice
from another index, through a local, a call, a branch, a loop or a write,
the splits multiply past the heartbeat limit.

Following values through the function missed one form after another, so
the rule allows only indexes whose parts it can read off the syntax: the
position is built from `int` parameters, constants, the counters of loops
over a list literal of constants or up to such a bound, and `len` of such a
slice, and the slice is a parameter, a local list literal of constants and
parameters that hold no slice, or an index of one of them, where neither is
bound again. A loop element, the result of a call and a slice written through are
not such slices. Each argument of a call of a function that may index, also
in a function that does not index itself, is a constant, a parameter or counter that keeps its value, `len` of
such a slice, or arithmetic and division on them, since the callee may
index at it. Types still bound the depth: in a function that indexes,
no parameter, result, literal or loop may have a type that takes three
indexes, counting a string as one. -/
def legacyIndex (free : List String) (params : List (String × IR.Ty)) (ret : IR.Ty) (body : IR.Body) : Bool :=
  let (es, ts) := bodyParts body
  let tys := ret :: params.map (·.2) ++ ts ++ es.filterMap fun
    | .list _ t => some (.list t)
    | _ => none
  let bound := binders body
  let once (n : String) := (bound.filter (·.1 == n)).length
  let param (n : String) :=
    params.any (fun (m, t) => m == n && t == .int) && once n == 0
  -- A parameter that keeps its value and holds no slice: an item of a list
  -- literal that the proof may index.
  let item (n : String) :=
    params.any (fun (m, t) => m == n && !(t matches .list _)) && once n == 0
  -- A parameter, or a local with a single binding, the `let` of a list literal
  -- whose items index nothing.
  let slice (n : String) :=
    (params.any (·.1 == n) && once n == 0) || (once n == 1 && bound.any fun
      | (m, some (.list items _)) => m == n && !(params.any (·.1 == n)) &&
        items.all (literalItem item)
      | _ => false)
  -- An `int` parameter that keeps its value, or the counter of a loop over
  -- a list literal that nothing binds again.
  -- The bounds of a counter: built from such parameters, constants and `len`.
  let bounds := allowedPosition slice param
  let position (n : String) :=
    param n || (once n == 1 && !(params.any (·.1 == n)) && bound.any fun
        | (m, some (.list items _)) => m == n && items.all fun
          | .int _ => true
          | _ => false
        | (m, some (.ext .upTo [a, b])) => m == n && bounds a && bounds b
        | _ => false)
  let base := allowedSlice slice position
  let pos := allowedPosition slice position
  let allowed : IR.Expr → Bool
    | .ext .sliceAt (xs :: i :: _) | .ext .sliceFault (xs :: i :: _)
    | .ext .byteAt (xs :: i :: _) | .ext .indexFault (xs :: i :: _)
    | .ext .sliceSet (xs :: i :: _) => base xs && pos i
    | _ => true
  -- A callee may index at an argument, so an argument that carries an index,
  -- directly or through a local, chains the two indexes. Whether or not the
  -- function indexes itself, each argument of a callee that may index
  -- (`indexFree`) is a constant, a parameter or a counter that keeps its
  -- value, `len` of an allowed slice, or arithmetic on them.
  let argName (n : String) := (params.any (·.1 == n) && once n == 0) || position n
  let argument : IR.Expr → Bool
    | .bool _ | .string _ => true
    | a => allowedPosition slice argName a
  (callArgs body ++ es.filterMap (fun | .call r args => some (r.name, args) | _ => none)).any
    (fun (callee, args) => !free.contains callee && !args.all argument) ||
  -- A function that indexes nothing keeps its theorem, whatever its types.
  es.any isIndex && (tys.any (fun t => legacyIndexLevels t ≥ 3 || match t with
      | .except _ t => legacyIndexLevels t ≥ 3
      | .tuple ts => ts.any (legacyIndexLevels · ≥ 3)
      | _ => false) ||
    !(es.all allowed))

/-- The proved translator puts errors directly in the signature or among
multiple results, not in a slice or struct. A panic adds an outer Except. -/
private def errorSignature (params : List (String × IR.Ty)) (ret : IR.Ty) : Bool :=
  let isErr := fun (t : IR.Ty) => t matches .ext .error
  let result := match ret with | .except _ t => t | t => t
  params.any (fun p => isErr p.2) || match result with
    | .tuple ts => ts.any isErr
    | t => isErr t

/-- The first error links unfold small, loop-free bodies. Count a helper
once per use, since the link proof unfolds each call. A missing cost means
that a loop, index or larger body lies somewhere in the call tree. -/
private def errorCost (costs : List (String × Nat)) (calls : List String)
    (arity : Nat) (body : IR.Body) : Option Nat := do
  guard (loopsOf body).isEmpty
  let mut cost := arity + (bodyParts body).1.length + (binders body).length
  for name in calls do cost := cost + (← costs.lookup name)
  guard (cost ≤ 48)
  return cost

/-- Main's reason for leaving out the function `d` (`refusal` on main), or
`none` when main gives it a theorem. -/
def legacyRefusal (structs : Structs) (ns : String) (covered free : List String) :
    IR.Decl → Option String
  | .function _ params ret body =>
    if !(params.all fun (_, t) => (encoder structs ns t).isSome) ||
        (resultCode structs ns ret "").isNone then
      some "this parameter or result type has no certificate yet"
    else if !(body.refs.all fun r => covered.contains r.name || (structs.lookup r.name).isSome) then
      some "it calls a function that has no certificate"
    else if legacyIndex free params ret body then
      some "only indexes of parameters and local list literals at positions built from int parameters, constants, counters and len, up to two levels, and calls whose arguments are constants, parameters, counters, len and arithmetic on them, have a certificate yet (#406)"
    else none
  | _ => some "not a function"

/-- Why the certificate leaves out the function `d`, or `none` when it has
a theorem. `covered` holds the functions before it that have one, and `free`
the ones that are free of indexes (`indexFree`). -/
def refusal (structs : Structs) (ns : String) (covered free : List String) (depths : List (String × Nat)) :
    IR.Decl → Option String
  | .function _ params ret body =>
    if !(params.all fun (_, t) => (encoder structs ns t).isSome) ||
        (resultCode structs ns ret "").isNone then
      some "this parameter or result type has no certificate yet"
    else if !(body.refs.all fun r => covered.contains r.name || (structs.lookup r.name).isSome) then
      some "it calls a function that has no certificate"
    -- The link proof unfolds and splits each index, and `g[i][j][k]`
    -- already exceeds the heartbeat limit (#406).
    else deepIndex free depths params ret body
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
  /-- The entries whose source theorem uses the store interpreter. -/
  storeEntries : List String := []

/-- The interpreter that a certificate's theorems are about, for the chain
manifest. -/
def semantics : String × String := ("Go semantics (interpreter)", "tolean.Go.Spec.Eval")

-- The kernel checks this table once. Each source theorem then checks only
-- its own row, without reducing the pointer pass again.
private def signatures (d : Run.PointerPass.Shape) : Option String := do
  let kind : Run.Kind → Option String := fun
    | .int => some ".int"
    | .bool => some ".bool"
    | .str => some ".str"
    | _ => none
  let rows ← d.roots.mapM fun g => do
    let ks ← (d.params g).mapM kind
    let k ← kind (d.result g)
    return s!"({Sexp.quote g}, [{", ".intercalate ks}], {k})"
  return "theorem signatures : tolean.Go.Run.PointerPass.entries source =\n" ++
    "    [" ++ ",\n     ".intercalate rows ++ "] := rfl"

-- The four strings give the kind, the store argument, the proof that its
-- value agrees with the encoded argument and the bound needed for that proof.
private def storeArg (x : String) : IR.Ty → Option (String × String × String × String)
  | .int => some (".int", s!"(.int {x}, .num \"int\" true 64)",
      s!"(.int ⟨\"int\", rfl⟩ h{x})", s!" (h{x} : tolean.Go.Run.InRange {x})")
  | .bool => some (".bool", s!"(.bool {x}, .bool)", "(.bool (.inl rfl))", "")
  | .string => some (".str", s!"(.str {x}, .string)", "(.str (.inl rfl))", "")
  | _ => none

private def sourceTheorem (name cname lowered binders args result : String) (xs : List String)
    (types : List IR.Ty) (ret : IR.Ty) : Option String := do
  let inputs ← (xs.zip types).mapM fun (x, t) => storeArg x t
  let (kind, _) ← storeArg "" (match ret with | .except _ t => t | t => t)
  let kinds := ", ".intercalate (inputs.map (·.1))
  let ws := ", ".intercalate (inputs.map (·.2.1))
  let bounds := String.join (inputs.map (·.2.2.2))
  let proof := inputs.foldr (fun input rest => s!"(.cons (.inl rfl) {input.2.2.1} {rest})") ".nil"
  return s!"/-- The source call returns the result of `{name}` or raises the same panic. -/\n" ++
    s!"theorem {cname} {binders}{bounds} :\n" ++
    s!"    tolean.Go.Run.PointerPass.Matches (tolean.Go.Run.program \{} source) {Sexp.quote name}\n" ++
    s!"      [{ws}] {kind} ({result}) :=\n" ++
    s!"  tolean.Go.Run.PointerPass.source_sound (ks := [{kinds}]) (vs := [{args}])\n" ++
    s!"    checked signatures rfl {proof}\n" ++
    s!"    ({lowered} (fun _ => false){String.join (xs.map (" " ++ ·))})"

/-- The `maxRecDepth` that a certificate sets, if any, for `lines` lines of
declarations. -/
def recDepth (loopFree : Bool) (lines : Nat) : Option Nat :=
  if lines > 5000 then some 100000
  else if !loopFree || lines > 1000 then some 20000
  else none

/-! ### Nested structs

A proof that Lean rejects takes the other theorems of the file with it. So a
function that uses a struct that holds a struct, directly or through a call,
gets a theorem only within limits that we measured. The limits are in the certificate only: the function
is still translated. Such a function had no theorem before it was admitted,
so no limit here takes one away. -/

/-- The scalar fields of each struct, through the structs that it holds.
`structs` lists a struct after those that it holds. A count stops at 1000,
which a struct of `holders` with more than 32 fields also gets. -/
def leafCounts (p : Eval.Program) (holders structs : List String) : List (String × Nat) :=
  structs.foldl (init := []) fun table name =>
    let fields := (p.structs.lookup name).getD []
    let n := fields.foldl (init := 0) fun n (_, te) => n + match te with
      | .ident _ t => (table.lookup t).getD 1
      | _ => 1
    (name, if holders.contains name && fields.length > 32 then 1000 else min n 1000) :: table

/-- The branches of a body, and its tests before a panic. -/
def branchCounts : IR.Body → Nat × Nat
  | .ite _ (.throw _) b => let n := branchCounts b; (n.1, n.2 + 1)
  | .ite _ a b =>
    let x := branchCounts a
    let y := branchCounts b
    (x.1 + y.1 + 1, x.2 + y.2)
  | .letState _ a b | .handle a _ b | .matchNull _ _ a b | .matchTag _ _ _ _ _ a b
  | .fold _ _ a _ b _ | .letCall _ _ _ _ _ _ _ a _ b =>
    let x := branchCounts a
    let y := branchCounts b
    (x.1 + y.1, x.2 + y.2)
  | .let _ _ rest | .letLifted _ _ rest | .letTuple _ _ rest | .letArray _ _ _ rest
  | .bind _ _ _ rest | .bindLift _ _ _ _ rest | .letBorrow _ _ _ _ _ _ rest => branchCounts rest
  | .value _ | .throw _ | .exit .. | .state _ | .yield .. | .done .. => (0, 0)

/-- Why a function that uses a struct with `leaves` scalar fields has no
theorem yet. A comparison may be one of two structs unless a side is a
literal, and its proof grows with the square of the fields. -/
def nestedLimit (leaves : Nat) (body : IR.Body) : Option String :=
  let (branches, checks) := branchCounts body
  let comparisons := ((bodyParts body).1.filter fun
    | .eq a b | .ne a b => !(a matches .int _ | .bool _ | .string _) &&
        !(b matches .int _ | .bool _ | .string _)
    | _ => false).length
  if branches ≤ 8 && checks ≤ 16 && leaves ≤ 64 && comparisons * leaves * leaves ≤ 1024 then none
  else some "a function that uses a struct that holds a struct has a certificate yet only with at most 8 branches, 16 tests before a panic, 64 fields in all in each struct, and few comparisons of large structs (#628)"

/-- The certificate of the package in `files` (path and source), translated
with `cfg` as the Lean module `leanModule` with namespace `transNs`. Each
function that qualifies gets theorems, and the certificate lists every other
function of the proved path with the reason. It is an error only when no
function qualifies. -/
def certify (files : List (String × String)) (cfg : Translate.Config)
    (leanModule transNs certNs : String) : Except String Certificate := do
  let (components, transNs) ← Translate.parseNamespace transNs
  let (certComponents, certNs) ← Translate.parseNamespace certNs
  let cfg := cfg.goNames
  let parsed ← files.mapM fun (path, src) =>
    match Translate.parseGo src with
    | .ok f => .ok (path, f)
    | .error e => .error (e.render path)
  let pkg ← Translate.readPkg parsed
  -- The translation must succeed, so the printed definitions exist.
  discard <| Translate.translate files cfg transNs
  let source := parsed.flatMap (·.2.decls)
  let pointed := source.any Pointers.usesPointers
  -- If the check fails, keep the existing certificates for independent
  -- functions. In particular, never feed the owner form to that path.
  let shape := if pointed && Run.PointerPass.check source then Run.PointerPass.infer source else none
  let decls := if shape.isSome then Pointers.lower source else source
  let mut entries : List String := []
  let mut storeEntries : List String := []
  let order := Translate.pureOrder pkg cfg decls
  -- A function the proved path already translates from the original tree
  -- needs no pointer proof, even when the same package has pointer calls.
  let direct := if shape.isSome then Pure.translateFuncs source order else []
  let independent := direct.map (·.2.name)
  let ir := (Pure.translateFuncs decls order).map (·.1)
  let prog := Eval.program decls
  -- Only the structs that the translation defines: those the roots reach (#423).
  let reached := Translate.closure pkg cfg.roots
  -- The output writes a field of an erased type as `Unit`, which no encoder
  -- takes.
  let written : Pure.Ctx :=
    { program := Eval.program (decls.map (Translate.hideFieldTypes cfg.eraseTypes)), known := [] }
  let declared : Structs := prog.structs.filterMap fun (name, _) =>
    if !reached.contains name || cfg.eraseTypes.contains name then none else
    (Pure.structTys written name).map fun tys => (name, tys.map fun (f, t) => (f, t.lean))
  let ordered := fieldsFirst declared.length [] declared
  -- The structs that hold a struct. The link theorems of the functions that
  -- use one are proved one statement at a time first.
  let holders := prog.structs.filterMap fun (name, fields) =>
    if fields.any fun
        | (_, .ident _ t) => (prog.structs.lookup t).isSome
        | _ => false
    then some name else none
  let leaves := leafCounts prog holders (ordered.map (·.1))
  -- The functions that use one, directly or through a call, with the size of
  -- the largest.
  let mut nestedUsers : List (String × Nat) := []
  -- A large one has no encoder: Lean rejects the decoder of a struct with
  -- more than 32 fields, and the functions that use it have no theorem.
  let structs := ordered.filter fun (name, _) =>
    !(holders.contains name && (leaves.lookup name).getD 1 > 64)
  let comparable := comparableStructs structs
  let encoders := structs.map (fun (n, _) => s!"enc.{tolean.IR.identName n}") ++
    structs.filterMap fun (n, fs) => (structEq comparable transNs n fs).map fun _ => s!"eq.{tolean.IR.identName n}"
  -- The decoders of the structs that have one, which a link theorem
  -- unfolds on the struct values that a loop starts from.
  let decoders := structs.filterMap fun (n, fs) =>
    (structDecoder structs transNs n fs).map fun _ => s!"dec.{tolean.IR.identName n}"
  let mut covered : List String := []
  let mut skipped : List (String × String) := []
  -- Only newly covered signatures and their callers use the error rule.
  let mut errorUsers : List String := []
  let mut errorCosts : List (String × Nat) := []
  -- The functions so far that neither index nor call one that may.
  let mut free : List String := []
  -- The same for main's rules (`legacyIndexFree`), and the functions
  -- that main's rules admit (`legacyRefusal`).
  let mut legacyFree : List String := []
  let mut legacyCovered : List String := []
  -- The loop lemmas and call depths that main has at this point: a function
  -- that main's rules admit sees only these, so its certificate is main's.
  let mut legacyLoopNames : List String := []
  let mut legacyDepths : List (String × Nat) := []
  -- How many levels of index each function so far reads (`bodyIndexDepth`).
  let mut indexDepths : List (String × Nat) := []
  -- Whether each function so far branches or loops, its callees' included.
  let mut branchy : List (String × Bool) := []
  let mut theorems : Array String := #[]
  -- The loop lemmas so far: a theorem uses those of its callees too.
  let mut loopNames : List String := []
  let mut directLoops : List String := []
  let mut loopUsers : List String := []
  -- How deep the calls of each covered function without a loop go.
  let mut depths : List (String × Nat) := []
  -- The loop lemmas write the printed code in the namespace of the certificate.
  let captured := Translate.capturedModelNames pkg cfg components [certComponents]
  let names : tolean.IR.Names := {
    clashes := prog.names ++ captured
    namespacePrefix := s!"_root_.{transNs}." }
  for d in ir do
    let .function name params ret body := d | continue
    let used := (d.refs.map (·.name)).filterMap fun r =>
      if holders.contains r then some ((leaves.lookup r).getD 1) else nestedUsers.lookup r
    let nested := !used.isEmpty
    let size := used.foldl max 1
    if nested then nestedUsers := (name, size) :: nestedUsers
    -- A local of the function can take the place of `Id` and its like.
    let locals := (pkg.funcs.find? (·.name == name)).map (·.declares)
    let names := { names with
      clashes := names.clashes ++ (locals.getD []).filter Translate.shadowable.contains }
    if indexFree free (structs.map (·.1)) name body then
      free := name :: free
    indexDepths := indexDepths ++ [(name, bodyIndexDepth indexDepths params body)]
    let calls := (callArgs body).map (·.1) ++ (bodyParts body).1.filterMap
      (fun | .call r _ => some r.name | _ => none)
    branchy := branchy ++ [(name, hasBranch body || calls.any fun c => (branchy.lookup c).getD false)]
    if legacyIndexFree legacyFree (structs.map (·.1)) name body then
      legacyFree := name :: legacyFree
    -- Main's rules first: a function that they admit keeps main's proof.
    let usesError := errorSignature params ret || calls.any errorUsers.contains
    let legacy := !usesError && (legacyRefusal structs transNs legacyCovered legacyFree d).isNone
    if !legacy then
      if let some reason := refusal structs transNs covered free indexDepths d then
        skipped := skipped ++ [(name, reason)]
        continue
      if let some reason := branchIndex indexDepths branchy name params body then
        skipped := skipped ++ [(name, reason)]
        continue
    if nested then
      if let some reason := nestedLimit size body then
        skipped := skipped ++ [(name, reason)]
        continue
    let cost := if free.contains name then errorCost errorCosts calls params.length body else none
    if let some n := cost then
      errorCosts := (name, n) :: errorCosts
    else if usesError then
      skipped := skipped ++ [(name, "an error parameter or result needs a small body without loops or indexes, including in helpers")]
      continue
    -- Keep the earlier proofs' simplification rules unchanged.
    let seen := if legacy then legacyCovered else if usesError then covered else
      covered.filter (!errorUsers.contains ·)
    let seenLoops := if legacy then legacyLoopNames else loopNames
    if usesError then errorUsers := name :: errorUsers
    let original := independent.contains name
    let calls : LoopCalls := {
      loopUsers
      depth := if legacy then legacyDepths else depths
      defs := "ir" :: encoders ++
        seen.map fun c => s!"_root_.{transNs}.{tolean.IR.identName c}"
      loops := seenLoops
      structs, ns := transNs, encoders, deep := !legacy }
    -- Each loop sees the types of the locals in its own scope.
    let lemmas := (loopsTyped params body).zipIdx.mapM fun ((l, locals), i) => do
      let lname := tolean.IR.identName s!"{name}_loop{i + 1}"
      let lemmaText ← loopLemma names name lname params { calls with locals, nested } l
      if !original then return [lemmaText]
      -- A pointer entry may call a direct function, so its loop also needs
      -- the owner lemma above. The direct theorem uses only the original IR.
      let directCalls := { calls with
        locals, nested, program := "originalIR", loops := directLoops,
        defs := "originalIR" :: calls.defs.tail }
      let directText ← loopLemma names name ("original." ++ lname) params directCalls l
      return [lemmaText, directText]
    let lemmas ← match lemmas with
      | .ok ls => pure ls
      | .error reason =>
        skipped := skipped ++ [(name, reason)]
        continue
    let lemmaNames := ((loopsOf body).zipIdx.map fun (_, i) => tolean.IR.identName s!"{name}_loop{i + 1}")
    loopNames := loopNames ++ lemmaNames
    if original then directLoops := directLoops ++ lemmaNames.map ("original." ++ ·)
    if !lemmas.isEmpty || body.refs.any (fun r => loopUsers.contains r.name) then
      loopUsers := name :: loopUsers
    theorems := theorems ++ lemmas.flatten.toArray
    covered := covered ++ [name]
    -- A struct literal is a reference too, but no call.
    let refDepths := (body.refs.filter fun r => (structs.lookup r.name).isNone).map fun r =>
      (depths.lookup r.name).map (· + 1)
    if refDepths.all Option.isSome then
      depths := depths ++ [(name, refDepths.foldl (fun m d => max m (d.getD 0)) 0)]
    if legacy then
      legacyCovered := legacyCovered ++ [name]
      legacyLoopNames := legacyLoopNames ++ lemmaNames
      let refDepths := (body.refs.filter fun r => (structs.lookup r.name).isNone).map fun r =>
        (legacyDepths.lookup r.name).map (· + 1)
      if refDepths.all Option.isSome then
        legacyDepths := legacyDepths ++ [(name, refDepths.foldl (fun m d => max m (d.getD 0)) 0)]
    let xs := (List.range params.length).map (s!"x{·}")
    let types := params.map fun (_, t) => ((encoder structs transNs t).map Prod.fst).getD ""
    let encs := params.map fun (_, t) => ((encoder structs transNs t).map Prod.snd).getD ""
    let binders := " ".intercalate ((xs.zip types).map fun (x, t) => s!"({x} : {t})")
    let args := ", ".intercalate ((encs.zip xs).map fun (e, x) => s!"{e} {x}")
    let printed := s!"_root_.{transNs}.{tolean.IR.identName name}"
    let call := " ".intercalate (printed :: xs)
    let result := (resultCode structs transNs ret call).getD ""
    let lname := tolean.IR.identName s!"{name}_link"
    let cname := tolean.IR.identName s!"{name}_cert"
    let owner := shape.isSome && !original
    let valueName := if owner then s!"owner.{cname}" else cname
    let tree := if owner then "lowered" else "decls"
    let code := if original then "originalIR" else "ir"
    let translated := if original then "originalTranslated" else "translated"
    -- A function with loops, or one that calls one, rewrites each loop with
    -- its lemma.
    let available := if original then directLoops else seenLoops ++ lemmaNames
    let loopSet := if usesError || available.isEmpty || (lemmas.isEmpty && body.refs.isEmpty) then [] else
      available ++ loopSimps ++ decoders
    let callees := ((seen ++ [name]).map fun c => s!"_root_.{transNs}.{tolean.IR.identName c}")
    theorems := theorems.push <|
      s!"theorem {lname} {binders} :\n" ++
      s!"    tolean.Go.IR.runIn (tolean.Go.IR.functions {code}) ⟨\"\", {Sexp.quote name}⟩ [{args}] =\n" ++
      s!"      some ({result}) := by\n" ++
      s!"  {if nested then (if loopSet.isEmpty then "go_nested_link" else "go_nested_loop_link") else if loopSet.isEmpty then (if legacy then "go_link" else "go_deep_link") else if legacy then "go_loop_link" else "go_deep_loop_link"} [{", ".intercalate (code :: callees ++ encoders ++ loopSet)}]"
    theorems := theorems.push <|
      s!"/-- `{name}` returns what the interpreter returns for the same call, in every order\nof evaluation `late`. -/\n" ++
      s!"theorem {valueName} (late : tolean.Go.Syntax.Expr → Bool) {binders} :\n" ++
      s!"    tolean.Go.Eval.runIn ((tolean.Go.Eval.program {tree}).ordered late) {Sexp.quote name} [{args}] =\n" ++
      s!"      some ({result}) :=\n" ++
      s!"  tolean.Go.Proof.translate_sound {tree} order late {Sexp.quote name} _ _ _\n" ++
      s!"    (by rw [{translated}]; exact {lname} {" ".intercalate xs})"
    if let some d := shape then
      if original then
        entries := entries ++ [name]
      else if name ∈ d.roots then
        if let some thm := sourceTheorem name cname valueName binders args result xs (params.map (·.2)) ret then
          entries := entries ++ [name]
          storeEntries := storeEntries ++ [name]
          theorems := theorems.push thm
  if shape.isSome then covered := entries
  let functions := Translate.funcOrderOf pkg cfg
  if pointed then
    for name in functions do
      unless covered.contains name || (skipped.lookup name).isSome do
        let reason := match shape with
          | none => "pointer code has no certificate"
          | some d =>
            if d.roots.contains name then "the proved path did not certify this entry"
            else "no separate source theorem for a method or constructor"
        skipped := skipped ++ [(name, reason)]
  if covered.isEmpty then
    let why := if pointed then ": pointer code has no certificate" else ""
    throw <| "there is no function to certify" ++ why ++ String.join (skipped.map fun (n, r) =>
      if pointed then s!"\n  {n}: no theorem: {r}" else s!"\n  {n}: {r}")
  let leftOut := if skipped.isEmpty then [] else
    [if pointed then "-- These functions have no source theorem here:"
     else "-- The proved path also translates these functions, which have no theorem here:"] ++
      skipped.map fun (n, r) => s!"-- {n}: {r}"
  let notices := if pointed && shape.isNone then
      ["-- Pointer code has no certificate. These theorems cover only independent functions."] ++ leftOut
    else leftOut
  let declsText := indent (term source)
  let table ← match shape with
    | none => pure ""
    | some d => match signatures d with
      | some text => pure text
      | none => throw "there is no function to certify: unsupported pointer entry signature"
  let declarations := if shape.isSome then [
    "/-- The package before the pointer pass. -/",
    "def source : List tolean.Go.Syntax.Decl :=", declsText, "",
    "theorem checked : tolean.Go.Run.PointerPass.check source = true := by",
    "  decide +kernel", "", table, "",
    "def decls := source", "",
    "/-- The owner form that the translator reads. -/",
    "def lowered := tolean.Go.Pointers.lower source"] else [
    "/-- The declarations of the package, as the parser read them. -/",
    "def decls : List tolean.Go.Syntax.Decl :=", declsText]
  let tree := if shape.isSome then "lowered" else "decls"
  let directProof := if direct.isEmpty then [] else [
    "def originalIR : List tolean.Go.IR.Decl :=", indent (term (direct.map (·.1))), "",
    "theorem originalTranslated : (tolean.Go.Pure.translateFuncs decls order).map (·.1) = originalIR := by",
    "  decide +kernel", ""]
  let text := "\n".intercalate ([
    s!"-- Generated by tolean from {", ".intercalate (files.map (·.1))}. Do not edit.",
    "import tolean.Go.Certify.Tactic"] ++
    (if shape.isSome then ["import tolean.Go.Certify.Pointer"] else []) ++ [
    s!"import {leanModule}",
    "",
    s!"namespace {certNs}",
    "",
    s!"open {if captured.contains "tolean" then "_root_." else ""}tolean.Go.Certify",
    s!"open {if captured.contains "tolean" then "_root_." else ""}tolean.Go.Eval (Val)",
    ""] ++
    -- A link theorem unfolds the IR of the whole package. Its depth grows
    -- with list and tuple width and with call depth, so every package with
    -- a loop keeps the raised limit until the link proofs are split (#438).
    -- So does a large package: elaborating `decls` recurses deeper with each
    -- declaration and statement. 64 declarations of a few lines can pass the
    -- default limit, and 40 long ones can pass 20000. The limit bounds only
    -- the elaborator; the kernel checks the theorems the same way.
    (match recDepth loopNames.isEmpty (declsText.splitOn "\n").length with
      | some depth => [s!"set_option maxRecDepth {depth}", ""]
      | none => []) ++ notices ++ (if notices.isEmpty then [] else [""]) ++ [
    ] ++ (structs.map fun (n, fs) => structEncoder structs transNs n fs ++ "\n") ++
    (structs.filterMap fun (n, fs) => structEq comparable transNs n fs) ++
    (structs.filterMap fun (n, fs) => structDecoder structs transNs n fs) ++ declarations ++ [
    "",
    "/-- The order in which the translator reads the functions. -/",
    s!"def order : List String := {term order}",
    "",
    "/-- The IR of the functions that the proved path translates. -/",
    "def ir : List tolean.Go.IR.Decl :=",
    indent (term ir),
    "",
    s!"/-- `Pure.lean` gives `ir` for `{tree}`: the kernel runs the translator. -/",
    s!"theorem translated : (tolean.Go.Pure.translateFuncs {tree} order).map (·.1) = ir := by",
    "  decide +kernel",
    ""] ++ directProof ++     -- Each loop lemma opens the model itself.
    (theorems.toList.map fun t => if captured.contains "tolean" then
      t.replace "open tolean in\n" "open _root_.tolean in\n" else t).intersperse "" ++
    ["", s!"end {certNs}", ""])
  let all := skipped.isEmpty && functions.all covered.contains
  return { text, covered, skipped, all, storeEntries }

end tolean.Go.Certify
