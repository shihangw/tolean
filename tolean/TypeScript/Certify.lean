import tolean.TypeScript.Syntax.Parser
import tolean.TypeScript.Certify.Term
import tolean.TypeScript.Certify.Record
import tolean.TypeScript.Certify.Match
import tolean.TypeScript.Spec.Eval
import tolean.Runtime.LoopResult
import tolean.TypeScript.Translate
import tolean.Chain.Manifest

/-!
`tolean certify`: a per-file certificate for a translation.

For one TypeScript file, the certificate holds the parsed program and the
Tolean IR that the translator gives for it as Lean terms, an encoding of each translated Lean
value as a JavaScript value, and one theorem per function:

```
theorem raise_cert (g step) :
    run program "raise" [encGauge g, .int step] = some (encGauge (raise g step))
```

`run` is the interpreter in `Spec/Eval.lean`. When the theorems compile, the
translation of that file is proved: for every input, the translated function
returns what the program returns. This module does not need to be trusted. If
it writes a wrong encoding, a wrong IR or a wrong theorem, Lean refuses the
file.

The theorem follows from `decls_sound` in `Proof/Link.lean`, so it does not
unfold the interpreter. The kernel checks that the parser gives the program
for the source and that the translator gives the IR for the program. Then
a `link` theorem for each function states that the printed definition
computes what `IR/Eval.lean` gives for the IR, and `link_tac` proves it
by unfolding the evaluator.

A loop gets a lemma of its own before the theorem of its function. The lemma
states that the evaluator runs the loop's fold as the printed `List.foldl`,
for every environment whose variables have values of the right types. It
follows from `runFold_foldl`, or from `runFold_forIn` for a loop that a
`break` can end, or from `runFold_forInRet` for one that a `return` can end,
and the theorem of the function uses it as a rewrite rule. To be usable that way, the lemma reads the loop's starting
state, and the other variables that the body reads, back out of the
environment with decoders.

A `number` is a value of the abstract model `JSNumber N`, in the
interpreter as in the translation, so every theorem holds for every `N`.
-/
namespace tolean.TypeScript.Certify

open tolean tolean.TypeScript.Syntax

/-- How the certificate writes the names it uses. A theorem binds the
parameters of its function, and a loop lemma binds locals, so a source name
would hide a Lean name with the same first part. Such a name is written from
the root, as the printer writes the Lean names that the source declares. -/
structure Refs where
  /-- Every identifier in the source. -/
  idents : List String
  /-- The namespace of the certificate. -/
  certNs : String
  /-- The codec variables for the type parameters in the current declaration. -/
  codecs : List (String × String) := []

/-- `short`, or `full` from the root when a source name would hide `short`. -/
def Refs.write (r : Refs) (short full : String) : String :=
  if r.idents.contains ((short.splitOn ".").headD short) then s!"_root_.{full}" else short

/-- The string literal `s` as a `JSString`, as the interpreter gives it. -/
def Refs.jsString (r : Refs) (s : String) : String :=
  s!"({r.write "JSString.ofString" "tolean.TypeScript.JSString.ofString"} {str s})"

/-- Lean code that picks the arm of the string `s`: `if s = "a" then x else
if …`, with `other` when no arm's string is `s`. A `match` cannot test a
`JSString` against `JSString.ofString "a"`, which is not a constructor. `simp`
decides each test with `JSString.ofString_inj`, and `rfl` decides it because
the kernel reduces `ofString` on a literal. -/
def Refs.strArms (r : Refs) (indent : String) (arms : List (String × String)) (other : String) :
    String :=
  String.join (arms.zipIdx.map fun ((t, code), i) =>
    s!"{indent}{if i == 0 then "" else "else "}if s = {r.jsString t} then {code}\n") ++
  s!"{indent}else {other}\n"

/-- A name of `Spec/Eval.lean` or of its lemmas, which the certificate opens. -/
def Refs.eval (r : Refs) (name : String) : String := r.write name s!"tolean.TypeScript.Eval.{name}"

/-- A name that the certificate declares. -/
def Refs.cert (r : Refs) (name : String) : String := r.write name s!"{r.certNs}.{name}"

/-- A name that is already written in full. -/
def Refs.full (r : Refs) (name : String) : String := r.write name name

/-- The codec variable for a source type parameter. -/
def Refs.codec (r : Refs) (name : String) : Option String :=
  (r.codecs.find? (·.1 == name)).map (·.2)

/-- Allocate codecs together so that neither source names nor earlier codecs
can hide a binder in this declaration. -/
def Refs.withCodecs (r : Refs) (params : List String) : Refs := Id.run do
  let mut used := r.idents
  let mut codecs := []
  for name in params do
    let base := s!"toleanCodec_{name}"
    let candidates := (List.range (used.length + 1)).map fun n =>
      base ++ String.join (List.replicate n "_")
    let fresh := (candidates.find? fun candidate => !(used.contains candidate)).getD (base ++ "_")
    used := fresh :: used
    codecs := codecs ++ [(name, fresh)]
  return { r with codecs }

/-- The binders for codecs that a generic declaration needs. -/
def Refs.codecBinders (r : Refs) (nv : String) : String :=
  String.join (r.codecs.map fun (name, codec) =>
    s!" \{{tolean.IR.identName name} : Type} ({codec} : tolean.TypeScript.Eval.Codec {nv} {tolean.IR.identName name})")

/-- The lemmas that read a trusted Record, an object without a prototype. -/
def trustedSimpSet : String :=
  ", tolean.TypeScript.Eval.encTrustedRecord, tolean.TypeScript.Eval.decTrustedRecord, " ++
  "tolean.TypeScript.Eval.getOwnKey_encRecord, tolean.TypeScript.Eval.getOwnKey_encRecord_join, " ++
  "tolean.TypeScript.Eval.recordOwn_encRecord, tolean.TypeScript.JSRecord.hasOwn, " ++
  "tolean.TypeScript.Eval.encUndef_eq_undefined, tolean.TypeScript.Eval.encUndef_join, " ++
  "tolean.TypeScript.Eval.encUndef_ne_null, tolean.TypeScript.Eval.encUndef_of_ne_none"

/-- The steps after `link_tac` for a trusted Record read: simplify with
`trustedSimpSet`, then name the value of a read that is present, which the
remaining goal reads. -/
def trustedFinish (indent simpSet : String) : String :=
  s!"{indent}all_goals (try simp_all [{simpSet}])\n" ++
  s!"{indent}all_goals (try (obtain ⟨_, _⟩ := Option.ne_none_iff_exists'.mp ‹_ ≠ none›; simp_all [encUndef]))\n" ++
  s!"{indent}all_goals (try first | assumption | rfl | contradiction)"

/-- Every identifier in `source`, at any level, as `Translate.translateFile`
finds them. -/
def sourceIdents (source : String) (target : Edition) : List String :=
  match Syntax.lex source target with
  | .ok tokens => tokens.toList.filterMap fun (t : Syntax.Token) => match t.kind with
    | .ident name => some name
    | _ => none
  | .error _ => []

mutual

/-- How a value of a Lean type of the output becomes a `Val`. -/
def encoderOf (r : Refs) : IR.Ty → Option String
  | .int => some (r.eval "Val.int")
  | .bool => some (r.eval "Val.bool")
  | .string => some (r.eval "Val.str")
  | .option t => do return s!"({r.eval "encNull"} {← encoderOf r t})"
  | .optional t => do return s!"({r.eval "encUndef"} {← encoderOf r t})"
  | .list t => do return s!"({r.eval "encList"} {← encoderOf r t})"
  | .struct ref | .enum ref | .tagged ref => some (r.cert s!"encode{ref.name}")
  | .number => some (r.eval "Val.num")
  | .tuple ts => do return s!"({r.eval "encTuple"} {← elementsEncoder r ts})"
  -- A type parameter uses the codec that its function or interface certificate
  -- binds. A generic application is supported when every argument is such a
  -- parameter; other applications have no codec yet.
  | .param name => do return s!"({← r.codec name}.encode)"
  | .app ref args => do
    if ref == IR.dictionaryRef then
      let [value] := args | none
      return s!"({r.eval "encRecord"} {← encoderOf r value})"
    if ref == IR.trustedDictionaryRef then
      let [value] := args | none
      return s!"({r.eval "encTrustedRecord"} {← encoderOf r value})"
    let codecs ← args.mapM fun
      | .param name => r.codec name
      | _ => none
    return s!"({r.cert s!"encode{ref.name}"} {String.intercalate " " codecs})"
  | .null | .tag _ | .map .. | .set _ | .except .. | .fn .. | .error | .date | .regexp | .ext .closure => none

/-- How the elements of a tuple of the types `ts` become a list of `Val`s. -/
def elementsEncoder (r : Refs) : List IR.Ty → Option String
  | [] => none
  | [t] => do return s!"({r.eval "encLast"} {← encoderOf r t})"
  | t :: ts => do return s!"({r.eval "encCons"} {← encoderOf r t} {← elementsEncoder r ts})"

end

mutual

/-- How a variable's value becomes a Lean value of type `t` again. -/
def decoderOf (r : Refs) : IR.Ty → Option String
  | .int => some (r.eval "decInt")
  | .bool => some (r.eval "decBool")
  | .string => some (r.eval "decStr")
  | .option t => do return s!"({r.eval "decNull"} {← decoderOf r t})"
  | .optional t => do return s!"({r.eval "decUndef"} {← decoderOf r t})"
  | .list t => do return s!"({r.eval "decList"} {← decoderOf r t})"
  | .struct ref | .enum ref | .tagged ref => some (r.cert s!"decode{ref.name}")
  | .number => some (r.eval "decNum")
  | .tuple ts => do return s!"({r.eval "decTuple"} {← elementsDecoder r ts})"
  | .param name => do return s!"({← r.codec name}.decode)"
  | .app ref args => do
    if ref == IR.dictionaryRef then
      let [value] := args | none
      return s!"({r.eval "decRecord"} {← decoderOf r value})"
    if ref == IR.trustedDictionaryRef then
      let [value] := args | none
      return s!"({r.eval "decTrustedRecord"} {← decoderOf r value})"
    let codecs ← args.mapM fun
      | .param name => r.codec name
      | _ => none
    return s!"({r.cert s!"decode{ref.name}"} {String.intercalate " " codecs})"
  | .null | .tag _ | .map .. | .set _ | .except .. | .fn .. | .error | .date | .regexp | .ext .closure => none

/-- How a list of `Val`s becomes the elements of a tuple of the types `ts`. -/
def elementsDecoder (r : Refs) : List IR.Ty → Option String
  | [] => none
  | [t] => do return s!"({r.eval "decLast"} {← decoderOf r t})"
  | t :: ts => do return s!"({r.eval "decCons"} {← decoderOf r t} {← elementsDecoder r ts})"

end

/-- The constructor of `Val` for a value of the primitive type `t`. -/
def valPattern : IR.Ty → Option String
  | .int => some ".int"
  | .bool => some ".bool"
  | .string => some ".str"
  | .number => some ".num"
  | _ => none

/-- The statements of a function body, with nested ones. -/
partial def stmtsOf : Stmt → List Stmt
  | .tryCatch s b n h => .tryCatch s b n h :: stmtsOf b ++ stmtsOf h
  | .block _ body => .block default body :: body.flatMap stmtsOf
  | .ifStmt s t a b => .ifStmt s t a b :: stmtsOf a ++ ((b.map stmtsOf).getD [])
  | .forOfStmt s k n i b => .forOfStmt s k n i b :: stmtsOf b
  | .forOfPattern s k p i b => .forOfPattern s k p i b :: stmtsOf b
  | .forStmt s i t u b => .forStmt s i t u b :: stmtsOf b
  | .whileStmt s t b => .whileStmt s t b :: stmtsOf b
  | .funDecl s n tps ps r b => .funDecl s n tps ps r b :: stmtsOf b
  | .switchStmt s d cs => .switchStmt s d cs :: cs.flatMap fun (_, body) => body.flatMap stmtsOf
  | s => [s]

partial def exprCalls : Expr → List String
  | .call _ (.ident _ f) args => f :: args.flatMap exprCalls
  | .call _ c args => exprCalls c ++ args.flatMap exprCalls
  | .paren _ e | .member _ e _ | .optMember _ e _ | .unary _ _ e | .prefix _ _ e | .postfix _ _ e
  | .asConst _ e | .satisfies _ e _ | .spread _ e =>
    exprCalls e
  | .index _ a b | .optIndex _ a b | .binary _ _ a b | .assign _ _ a b => exprCalls a ++ exprCalls b
  | .cond _ a b c => exprCalls a ++ exprCalls b ++ exprCalls c
  | .array _ es => es.flatMap exprCalls
  | .object _ ps => ps.flatMap fun
      | .keyValue _ _ v | .spread _ v => exprCalls v
      | .shorthand .. => []
  | .arrow _ _ _ body => exprCalls body
  | _ => []

/-- The text of each number literal in `e`. -/
partial def exprNumbers : Expr → List String
  | .number _ t => [t]
  | .call _ c args => exprNumbers c ++ args.flatMap exprNumbers
  | .paren _ e | .member _ e _ | .optMember _ e _ | .unary _ _ e | .prefix _ _ e | .postfix _ _ e
  | .asConst _ e | .satisfies _ e _ | .spread _ e =>
    exprNumbers e
  | .index _ a b | .optIndex _ a b | .binary _ _ a b | .assign _ _ a b => exprNumbers a ++ exprNumbers b
  | .cond _ a b c => exprNumbers a ++ exprNumbers b ++ exprNumbers c
  | .array _ es => es.flatMap exprNumbers
  | .object _ ps => ps.flatMap fun | .keyValue _ _ v => exprNumbers v | _ => []
  | .arrow _ _ _ body => exprNumbers body
  | _ => []

def stmtNumbers : Stmt → List String
  | .varDecl _ d => (d.init.map exprNumbers).getD []
  | .exprStmt _ e | .ifStmt _ e _ _ | .whileStmt _ e _ | .forOfStmt _ _ _ e _ | .forOfPattern _ _ _ e _ | .destructure _ _ _ _ e | .objectDestructure _ _ _ _ e => exprNumbers e
  | .returnStmt _ e => (e.map exprNumbers).getD []
  | .forStmt _ i t u _ =>
    (((i.bind (·.init)).map exprNumbers).getD []) ++ ((t.map exprNumbers).getD []) ++ ((u.map exprNumbers).getD [])
  | _ => []

def stmtCalls : Stmt → List String
  | .varDecl _ d => (d.init.map exprCalls).getD []
  | .exprStmt _ e | .ifStmt _ e _ _ | .whileStmt _ e _ | .forOfStmt _ _ _ e _ | .forOfPattern _ _ _ e _ | .destructure _ _ _ _ e | .objectDestructure _ _ _ _ e => exprCalls e
  | .returnStmt _ e => (e.map exprCalls).getD []
  | .forStmt _ i t u _ =>
    (((i.bind (·.init)).map exprCalls).getD []) ++ ((t.map exprCalls).getD []) ++ ((u.map exprCalls).getD [])
  | .switchStmt _ d cs => exprCalls d ++ cs.flatMap fun (t, _) => (t.map exprCalls).getD []
  | _ => []

def functionsOf (m : Module) : List (String × List Param × Option TypeExpr × Stmt) :=
  m.decls.filterMap fun
    | .function _ _ n _ ps r b => some (n, ps, r, b)
    | _ => none

/-- The functions that get a certificate: all of them. -/
def certifiable (m : Module) : List String := (functionsOf m).map (·.1)

/-- How deep the calls of `calls`, and the calls in their bodies, nest: the
fuel that the interpreter needs to run them. `certify` refuses a function
that calls itself, so the depth is finite. -/
partial def callsDepth (m : Module) (calls : List String) : Nat :=
  let rec go (fuel : Nat) (calls : List String) : Nat :=
    match fuel with
    | 0 => 0
    | fuel + 1 =>
      calls.foldl (init := 0) fun acc f =>
        match (functionsOf m).find? (·.1 == f) with
        | some (_, _, _, body) => max acc (go fuel ((stmtsOf body).flatMap stmtCalls) + 1)
        | none => acc
  go ((functionsOf m).length + 1) calls

/-- How deep the calls in `s` nest. -/
def callDepth (m : Module) (s : Stmt) : Nat := callsDepth m ((stmtsOf s).flatMap stmtCalls)

/-- `e` and every expression inside it. -/
partial def subExprs (e : Expr) : List Expr :=
  e :: match e with
    | .call _ c args => subExprs c ++ args.flatMap subExprs
    | .paren _ e | .member _ e _ | .optMember _ e _ | .unary _ _ e | .prefix _ _ e | .postfix _ _ e
    | .arrow _ _ _ e | .spread _ e => subExprs e
    | .index _ a b | .optIndex _ a b | .binary _ _ a b | .assign _ _ a b => subExprs a ++ subExprs b
    | .cond _ a b c => subExprs a ++ subExprs b ++ subExprs c
    | .array _ es => es.flatMap subExprs
    | .object _ ps => ps.flatMap fun | .keyValue _ _ v => subExprs v | _ => []
    | _ => []

/-- The expressions that a statement holds, outside its nested statements. -/
def stmtExprs : Stmt → List Expr
  | .varDecl _ d => d.init.toList
  | .exprStmt _ e | .ifStmt _ e _ _ | .whileStmt _ e _ | .forOfStmt _ _ _ e _ | .forOfPattern _ _ _ e _ | .destructure _ _ _ _ e | .objectDestructure _ _ _ _ e => [e]
  | .returnStmt _ e => e.toList
  | .switchStmt _ d cs => d :: cs.filterMap (·.1)
  | _ => []

/-- The call at `span` in `s`, such as `xs.map(x => e)`. -/
def callAt (s : Stmt) (span : Span) : Option Expr :=
  ((stmtsOf s).flatMap stmtExprs).findSome? fun e =>
    (subExprs e).find? fun
      | .call sp _ _ => sp == span
      | _ => false

/-- What a callback is for: a `List` function such as `List.map`, or
`List.foldl`, whose function also binds the value so far to `acc`. -/
inductive CallbackKind where
  | list (method : IR.ListMethod)
  | fold (acc : String)

/-- A call of a `List` function with a callback: what it is for, the parameter,
its type, the body and what a certificate needs to know about it. -/
abbrev Callback := CallbackKind × String × IR.Ty × IR.Expr × IR.CallbackInfo IR.TyExt × IR.Expr

/-- The type at a comparator's field path, in the translated declarations. -/
def keyPathType (decls : List IR.Decl) : IR.Ty → List String → Option IR.Ty
  | ty, [] => some ty
  | .struct ref, field :: rest => do
    let ty ← decls.findSome? fun
      | .struct name _ fields => if name == ref.name then fields.lookup field else none
      | _ => none
    keyPathType decls ty rest
  | _, _ => none

mutual
/-- List expressions whose encodings the sort link tactic can reconstruct. -/
def sortInputShape : IR.Expr → Bool
  | .var _ => true
  | .field e _ _ | .ascribe e _ => sortInputShape e
  | .ext .nullishFlatten [e] | .ext (.optField _ _) [e] => sortInputShape e
  | .coalesce a b _ => sortInputShape a && sortInputShape b
  | .ext .append es => sortInputShapes es
  | .list _ _ => true
  | .listMethod .map items _ _ | .listMethod .filter items _ _
  | .listMethod (.mapIdx _) items _ _ => sortInputShape items
  | .ext (.slice _ _) [items] | .ext .sliceInt (items :: _) => sortInputShape items
  | .call _ _ => true
  | .ite _ a b => sortInputShape a && sortInputShape b
  | _ => false

def sortInputShapes : List IR.Expr → Bool
  | [] => true
  | e :: es => sortInputShape e && sortInputShapes es
end

mutual

/-- `e` compares or subtracts numbers. A comparator of keys holds such a
test only for `number` keys. -/
partial def comparesNumbers : IR.Expr → Bool
  | .ext (.numberOp _) _ => true
  | .ext _ args => args.any comparesNumbers
  | .ite a b c => comparesNumbers a || comparesNumbers b || comparesNumbers c
  | .decide a | .not a | .neg a => comparesNumbers a
  | _ => false

/-- The callbacks in `e`, inner ones first, in the order of the source. -/
partial def exprCallbacks : IR.Expr → List Callback
  | .const _ => []
  | .listMethod method items callback info =>
    exprCallbacks items ++ exprCallbacks callback.body ++
      ((callback.param? 0).map fun (param, elem) =>
        (.list method, param, elem, callback.body, info, items)).toList
  | .listFold items init callback info =>
    exprCallbacks items ++ exprCallbacks init ++ exprCallbacks callback.body ++
      ((callback.param? 0).bind fun (acc, _) =>
        (callback.param? 1).map fun (param, elem) =>
          (.fold acc, param, elem, callback.body, info, items)).toList
  | .field a _ _ | .propNot a | .not a | .neg a | .isNone a | .isSome a | .decide a | .push _ a
  | .update _ _ a | .inject _ _ a | .ascribe a _ => exprCallbacks a
  | .ite a b c => exprCallbacks a ++ exprCallbacks b ++ exprCallbacks c
  | .matchNull _ a b _ | .letIn _ a b | .coalesce a b _ | .intOp _ a b | .order _ a b | .division _ a b
  | .eq a b | .ne a b | .propAnd a b | .propOr a b | .and a b | .or a b =>
    exprCallbacks a ++ exprCallbacks b
  | .call _ args | .list args _ | .ext _ args => args.flatMap exprCallbacks
  | .struct fields _ _ => fields.flatMap (exprCallbacks ·.2)
  | .structUpdate base fields => exprCallbacks base ++ fields.flatMap (exprCallbacks ·.2)
  | .tuple es => es.flatMap exprCallbacks
  | .proj e _ _ => exprCallbacks e
  | .int _ | .none | .bool _ | .string _ | .var _ | .enumCase .. | .tagValue _ => []

/-- The names that `e` reads. -/
partial def exprNames : IR.Expr → List String
  | .const _ => []
  | .var n => [n]
  | .listMethod _ items ⟨_, body⟩ _ => exprNames items ++ exprNames body
  | .listFold items init ⟨_, body⟩ _ => exprNames items ++ exprNames init ++ exprNames body
  | .push n a | .update _ n a => n :: exprNames a
  | .matchNull n a b _ => n :: exprNames a ++ exprNames b
  | .letIn _ a b => exprNames a ++ exprNames b
  | .field a _ _ | .propNot a | .not a | .neg a | .isNone a | .isSome a | .decide a
  | .inject _ _ a | .ascribe a _ => exprNames a
  | .ite a b c => exprNames a ++ exprNames b ++ exprNames c
  | .coalesce a b _ | .intOp _ a b | .order _ a b | .division _ a b
  | .eq a b | .ne a b | .propAnd a b | .propOr a b | .and a b | .or a b =>
    exprNames a ++ exprNames b
  | .call _ args | .list args _ | .ext _ args => args.flatMap exprNames
  | .struct fields _ _ => fields.flatMap (exprNames ·.2)
  | .structUpdate base fields => exprNames base ++ fields.flatMap (exprNames ·.2)
  | .tuple es => es.flatMap exprNames
  | .proj e _ _ => exprNames e
  | .int _ | .none | .bool _ | .string _ | .enumCase .. | .tagValue _ => []

end

/-- The names that a loop body reads. -/
def bodyNames : IR.Body → List String
  | .handle a _ b => bodyNames a ++ bodyNames b
  | .value e => exprNames e
  | .state _ | .yield .. | .done .. => []
  | .exit e _ | .throw e => exprNames e
  | .let _ e rest | .letTuple _ e rest => exprNames e ++ bodyNames rest
  | .letArray _ _ elems rest => elems.flatMap exprNames ++ bodyNames rest
  | .ite c a b => exprNames c ++ bodyNames a ++ bodyNames b
  | .matchNull name _ a b | .matchTag name _ _ _ _ a b =>
    name :: (bodyNames a ++ bodyNames b)
  | .letState _ branch rest => bodyNames branch ++ bodyNames rest
  | .fold _ _ body items rest _ => exprNames items ++ bodyNames body ++ bodyNames rest
  | .bind _ _ args rest | .bindLift _ _ args _ rest | .letBorrow _ _ _ _ _ args rest => args.flatMap exprNames ++ bodyNames rest
  | .letCall _ _ _ value _ _ _ body args rest =>
    exprNames value ++ bodyNames body ++ args.flatMap exprNames ++ bodyNames rest
  | .letLifted _ e rest => exprNames e ++ bodyNames rest

mutual
  /-- Whether a type contains a source type parameter. -/
  def tyHasParam : IR.Ty → Bool
    | .param _ => true
    | .option t | .optional t | .list t | .set t => tyHasParam t
    | .tuple ts => tyListHasParam ts
    | .app _ ts => tyListHasParam ts
    | .map k v | .except k v => tyHasParam k || tyHasParam v
    | _ => false

  def tyListHasParam : List IR.Ty → Bool
    | [] => false
    | t :: ts => tyHasParam t || tyListHasParam ts
end

/-- The callbacks in a body, inner ones first, in the order of the source. -/
partial def bodyCallbacks : IR.Body → List Callback
  | .handle a _ b => bodyCallbacks a ++ bodyCallbacks b
  | .value e => exprCallbacks e
  | .state _ | .yield .. | .done .. => []
  | .exit e _ => exprCallbacks e
  | .let _ e rest | .letTuple _ e rest => exprCallbacks e ++ bodyCallbacks rest
  | .letArray _ _ elems rest => elems.flatMap exprCallbacks ++ bodyCallbacks rest
  | .ite c a b => exprCallbacks c ++ bodyCallbacks a ++ bodyCallbacks b
  | .matchNull _ _ a b | .matchTag _ _ _ _ _ a b | .letState _ a b => bodyCallbacks a ++ bodyCallbacks b
  | .fold _ _ body items rest _ => exprCallbacks items ++ bodyCallbacks body ++ bodyCallbacks rest
  | .throw e => exprCallbacks e
  | .bind _ _ args rest | .bindLift _ _ args _ rest | .letBorrow _ _ _ _ _ args rest => args.flatMap exprCallbacks ++ bodyCallbacks rest
  | .letCall _ _ _ _ _ _ _ body args rest =>
    args.flatMap exprCallbacks ++ bodyCallbacks body ++ bodyCallbacks rest
  | .letLifted _ _ rest => bodyCallbacks rest

mutual
/-- Free names of list inputs and their callbacks. Each callback removes
its own binders after visiting nested callbacks. -/
def sortInputNames : IR.Expr → List String
  | .const _ => []
  | .listMethod _ items ⟨params, body⟩ _ =>
    let bound := params.map (·.2.1)
    sortInputNames items ++ (sortInputNames body).filter (fun n => !bound.contains n)
  | .listFold items init ⟨params, body⟩ _ =>
    sortInputNames items ++ sortInputNames init ++
      (sortInputNames body).filter (fun n => !(params.map (·.2.1)).contains n)
  | .field e _ _ | .proj e _ _ | .ascribe e _ | .decide e | .not e | .neg e
  | .isNone e | .isSome e | .propNot e | .inject _ _ e => sortInputNames e
  | .push n e | .update _ n e => n :: sortInputNames e
  | .matchNull n a b _ => n :: sortInputNames a ++ sortInputNames b
  | .letIn n a b => sortInputNames a ++ (sortInputNames b).filter (· != n)
  | .intOp _ a b | .order _ a b | .division _ a b | .eq a b | .ne a b
  | .propAnd a b | .propOr a b | .and a b | .or a b | .coalesce a b _ =>
    sortInputNames a ++ sortInputNames b
  | .ext _ es | .call _ es | .list es _ | .tuple es => sortInputNamesList es
  | .ite c a b => sortInputNames c ++ sortInputNames a ++ sortInputNames b
  | .struct fields _ _ => sortInputFieldNames fields
  | .structUpdate base fields => sortInputNames base ++ sortInputFieldNames fields
  | .var n => [n]
  | .int _ | .none | .bool _ | .string _ | .enumCase .. | .tagValue _ => []

def sortInputNamesList : List IR.Expr → List String
  | [] => []
  | e :: es => sortInputNames e ++ sortInputNamesList es

def sortInputFieldNames : List (String × IR.Expr) → List String
  | [] => []
  | (_, e) :: fields => sortInputNames e ++ sortInputFieldNames fields
end

/-- Leading bindings remain in source order. A callback's scope determines
which of them precede it. -/
def leadingBindings : IR.Body → List (String × IR.Expr)
  | .let name value rest => (name, value) :: leadingBindings rest
  | _ => []

/-- A call's nullish branches, followed by its actual arguments.
The last flag records whether a statement narrowed the null arm. -/
abbrev ConditionalCall := List (String × Bool × IR.MatchNullKind × Bool) × List IR.Expr

def guardCondition (r : Refs) (guards : List (String × Bool × IR.MatchNullKind × Bool))
    (condition : String) : String :=
  guards.foldr (fun (n, valueBranch, kind, narrowedNull) rest =>
    let n := tolean.IR.identName n
    match kind with
    | .nullable | .optional =>
      if valueBranch then s!"(match {n} with | .none => _root_.True | .some {n} => {rest})"
      else s!"(match {n} with | .none => {rest} | .some _ => _root_.True)"
    | .nullish =>
      let nullish := r.write "JSNullish" "tolean.TypeScript.JSNullish"
      if valueBranch then
        s!"(match {n} with | {nullish}.undefined => _root_.True | {nullish}.null => _root_.True | {nullish}.value {n} => {rest})"
      else
        s!"(match {n} with | {nullish}.undefined => {rest} | {nullish}.null => {rest} | {nullish}.value _ => _root_.True)"
    | .strictNull =>
      let nullish := r.write "JSNullish" "tolean.TypeScript.JSNullish"
      if valueBranch then
        s!"(match {n} with | {nullish}.undefined => (let {n} := {r.write "Option.join" "Option.join"} {n}; {rest}) | {nullish}.null => _root_.True | {nullish}.value {n} => (let {n} := _root_.Option.some {n}; {rest}))"
      else
        let rest := if narrowedNull then
          s!"(let {n} \{α : Type} : _root_.Option α := _root_.Option.none; {rest})" else rest
        s!"(match {n} with | {nullish}.undefined => _root_.True | {nullish}.null => {rest} | {nullish}.value _ => _root_.True)"
    | .strictUndefined =>
      let nullish := r.write "JSNullish" "tolean.TypeScript.JSNullish"
      if valueBranch then
        s!"(match {n} with | {nullish}.undefined => _root_.True | {nullish}.null => (let {n} := {r.write "Option.join" "Option.join"} {n}; {rest}) | {nullish}.value {n} => (let {n} := _root_.Option.some {n}; {rest}))"
      else
        s!"(match {n} with | {nullish}.undefined => {rest} | {nullish}.null => _root_.True | {nullish}.value _ => _root_.True)") condition

mutual
/-- Calls outside callback bodies. A source-call count below checks that no
call which needs a condition was hidden in a callback or another scope. -/
def conditionCalls (callee : String) : IR.Expr → List ConditionalCall
  | .const _ => []
  | .call ref args => (if ref.name == callee then [([], args)] else []) ++ conditionCallsList callee args
  | .listMethod _ items _ _ => conditionCalls callee items
  | .listFold items init _ _ => conditionCalls callee items ++ conditionCalls callee init
  | .field e _ _ | .proj e _ _ | .ascribe e _ | .decide e | .not e | .neg e
  | .isNone e | .isSome e | .propNot e | .inject _ _ e | .push _ e | .update _ _ e =>
    conditionCalls callee e
  | .ite a b c => conditionCalls callee a ++ conditionCalls callee b ++ conditionCalls callee c
  | .letIn _ a b => conditionCalls callee a ++ conditionCalls callee b
  | .matchNull n a b kind =>
    (conditionCalls callee a).map (fun (guards, args) => ((n, false, kind, false) :: guards, args)) ++
      (conditionCalls callee b).map (fun (guards, args) => ((n, true, kind, false) :: guards, args))
  | .intOp _ a b | .order _ a b | .division _ a b | .eq a b | .ne a b
  | .propAnd a b | .propOr a b | .and a b | .or a b | .coalesce a b _ =>
    conditionCalls callee a ++ conditionCalls callee b
  | .ext _ es | .list es _ | .tuple es => conditionCallsList callee es
  | .struct fields _ _ => conditionCallFields callee fields
  | .structUpdate base fields => conditionCalls callee base ++ conditionCallFields callee fields
  | .int _ | .none | .bool _ | .string _ | .var _ | .enumCase .. | .tagValue _ => []

def conditionCallsList (callee : String) : List IR.Expr → List ConditionalCall
  | [] => []
  | e :: es => conditionCalls callee e ++ conditionCallsList callee es

def conditionCallFields (callee : String) : List (String × IR.Expr) → List ConditionalCall
  | [] => []
  | (_, e) :: fields => conditionCalls callee e ++ conditionCallFields callee fields
end

def bodyConditionCalls (callee : String) : IR.Body → List ConditionalCall
  | .handle a _ b => bodyConditionCalls callee a ++ bodyConditionCalls callee b
  | .value e | .exit e _ => conditionCalls callee e
  | .let _ e rest | .letTuple _ e rest => conditionCalls callee e ++ bodyConditionCalls callee rest
  | .letState _ a b => bodyConditionCalls callee a ++ bodyConditionCalls callee b
  | .ite c a b => conditionCalls callee c ++ bodyConditionCalls callee a ++ bodyConditionCalls callee b
  | .matchNull n kind a b =>
    (bodyConditionCalls callee a).map (fun (guards, args) => ((n, false, kind, true) :: guards, args)) ++
      (bodyConditionCalls callee b).map (fun (guards, args) => ((n, true, kind, true) :: guards, args))
  -- Tagged branches rebind the scrutinee at a narrower type.
  -- Do not lift their conditions into the original parameter scope.
  | .matchTag .. => []
  | .state _ | .yield .. | .done .. => []
  | .letArray .. | .fold .. | .throw ..
  | .bind .. | .bindLift .. | .letCall .. | .letLifted .. | .letBorrow .. => []

/-- Tagged narrowing needs guarded conditions over the original union value. -/
def hasTaggedConditionScope : IR.Body → Bool
  | .handle a _ b => hasTaggedConditionScope a || hasTaggedConditionScope b
  | .matchTag .. => true
  | .let _ _ rest | .letTuple _ _ rest | .letArray _ _ _ rest
  | .bind _ _ _ rest | .bindLift _ _ _ _ rest | .letCall _ _ _ _ _ _ _ _ _ rest | .letLifted _ _ rest
  | .letBorrow _ _ _ _ _ _ rest =>
    hasTaggedConditionScope rest
  | .ite _ a b | .matchNull _ _ a b | .letState _ a b =>
    hasTaggedConditionScope a || hasTaggedConditionScope b
  | .fold _ _ body _ rest _ => hasTaggedConditionScope body || hasTaggedConditionScope rest
  | .value _ | .exit .. | .state _ | .yield .. | .done .. | .throw _ => false

/-- The body of the loop statement at `span`. -/
def loopBody (s : Stmt) (span : Span) : Option Stmt :=
  (stmtsOf s).findSome? fun
    | .forOfStmt sp _ _ _ body | .forOfPattern sp _ _ _ body => if sp == span then some body else none
    | .forStmt sp _ _ _ body => if sp == span then some body else none
    | _ => none

/-- The tactics that split the variable `name` of type `t`, so that each case
sees a known value: a nullable value on `none` and `some`, a literal union on
its constructors, and a value of an interface of the file into its fields,
each of which is split in turn. So
`p.inner.x ?? 1n` sees a known value for `x`, and so does a field of a
nullable interface. An interface names only the interfaces before it, so
`fuel`, the number of declarations, bounds how deep the fields nest. -/
def splitSteps (decls : List IR.Decl) : Nat → String → IR.Ty → List String
  | 0, _, _ => []
  | fuel + 1, name, .option t | fuel + 1, name, .optional t =>
    s!"rcases {tolean.IR.identName name} with _ | {tolean.IR.identName name}" :: splitSteps decls fuel name t
  | _ + 1, name, .enum _ => [s!"cases {tolean.IR.identName name}"]
  | fuel + 1, name, .struct ref =>
    let fields := decls.findSome? fun
      | .struct n _ fields => if n == ref.name then some fields else none
      | _ => none
    match fields with
    | some fields =>
      -- The structure leaves its tag fields out.
      let fields := fields.filter fun (_, ft) => !(ft matches .tag _)
      let inner := fields.flatMap fun (f, ft) => splitSteps decls fuel s!"{name}_{f}" ft
      if inner.isEmpty then []
      else s!"rcases {tolean.IR.identName name} with ⟨{", ".intercalate
        (fields.map fun (f, _) => tolean.IR.identName s!"{name}_{f}")}⟩" :: inner
    | none => []
  | fuel + 1, name, .tuple ts =>
    let parts := (List.range ts.length).map (s!"{name}_{·}")
    let inner := (parts.zip ts).flatMap fun (n, t) => splitSteps decls fuel n t
    if inner.isEmpty then []
    else s!"rcases {tolean.IR.identName name} with ⟨{", ".intercalate (parts.map tolean.IR.identName)}⟩" :: inner
  | fuel + 1, name, .tagged ref =>
    let members := decls.findSome? fun
      | .tagged n _ members => if n == ref.name then some members else none
      | _ => none
    match members with
    | some members =>
      s!"rcases {tolean.IR.identName name} with {" | ".intercalate (members.map fun _ => tolean.IR.identName name)}" ::
        members.flatMap fun (_, member) => splitSteps decls fuel name member
    | none => []
  | _ + 1, _, _ => []

/-- The splits of `vars`, as a prefix of the tactic that follows them. Each
split runs under `try`, because the `none` case of a nullable value has no
fields to split. -/
def casesOn (decls : List IR.Decl) (vars : List (String × IR.Ty)) : String :=
  String.join ((vars.flatMap fun (n, t) => splitSteps decls (decls.length + 1) n t).map
    (s!"(try {·}) <;> "))

/-- The loops of a body, inner ones first, in the order of the source. -/
partial def loopsOf : IR.Body → List (List String × String × IR.Body × IR.LoopInfo × IR.Expr)
  | .handle a _ b => loopsOf a ++ loopsOf b
  | .value _ | .state _ | .yield .. | .done .. | .exit .. => []
  | .let _ _ rest | .letArray _ _ _ rest | .letTuple _ _ rest => loopsOf rest
  | .ite _ a b | .matchNull _ _ a b | .matchTag _ _ _ _ _ a b => loopsOf a ++ loopsOf b
  | .letState _ branch rest => loopsOf branch ++ loopsOf rest
  | .fold names element body items rest info => loopsOf body ++ [(names, element, body, info, items)] ++ loopsOf rest
  | .throw _ => []
  | .letCall _ _ _ _ _ _ _ body _ rest => loopsOf body ++ loopsOf rest
  | .bind _ _ _ rest | .bindLift _ _ _ _ rest | .letLifted _ _ rest | .letBorrow _ _ _ _ _ _ rest => loopsOf rest

/-- Nullish branches on the path to a loop, in outermost-first order. -/
def loopGuards (span : Span) : IR.Body →
    Option (List (String × Bool × IR.MatchNullKind × Bool))
  | .matchNull n kind a b =>
    ((loopGuards span a).map ((n, false, kind, true) :: ·)).orElse fun _ =>
      (loopGuards span b).map ((n, true, kind, true) :: ·)
  | .handle a _ b | .ite _ a b | .letState _ a b |
      .matchTag _ _ _ _ _ a b =>
    (loopGuards span a).orElse fun _ => loopGuards span b
  | .fold _ _ body _ rest info =>
    if info.span == span then some []
    else (loopGuards span body).orElse fun _ => loopGuards span rest
  | .let _ _ rest | .letArray _ _ _ rest | .letTuple _ _ rest |
      .bind _ _ _ rest | .bindLift _ _ _ _ rest | .letLifted _ _ rest | .letBorrow _ _ _ _ _ _ rest =>
    loopGuards span rest
  | .letCall _ _ _ _ _ _ _ body _ rest =>
    (loopGuards span body).orElse fun _ => loopGuards span rest
  | .value _ | .state _ | .yield .. | .done .. | .exit .. | .throw _ => none

/-- The closure values that calls in a body require from their environment. -/
def closureReads : IR.Body → List (String × IR.Expr)
  | .handle a _ b => closureReads a ++ closureReads b
  | .value _ | .state _ | .yield .. | .done .. | .exit .. | .throw _ => []
  | .let _ _ rest | .letArray _ _ _ rest | .letTuple _ _ rest |
    .bind _ _ _ rest | .bindLift _ _ _ _ rest | .letLifted _ _ rest | .letBorrow _ _ _ _ _ _ rest => closureReads rest
  | .ite _ a b | .matchNull _ _ a b | .matchTag _ _ _ _ _ a b |
    .letState _ a b => closureReads a ++ closureReads b
  | .fold _ _ body _ rest _ => closureReads body ++ closureReads rest
  | .letCall _ _ name value _ _ _ body _ rest =>
    (name, value) :: closureReads body ++ closureReads rest

/-- Whether a body calls a function of another file through the lift of that
file's errors into its own. -/
def liftsErrors : IR.Body → Bool
  | .handle a _ b => liftsErrors a || liftsErrors b
  | .value _ | .state _ | .yield .. | .done .. | .exit .. | .throw _ => false
  | .bindLift .. => true
  | .let _ _ rest | .letArray _ _ _ rest | .letTuple _ _ rest |
    .bind _ _ _ rest | .letLifted _ _ rest | .letBorrow _ _ _ _ _ _ rest => liftsErrors rest
  | .ite _ a b | .matchNull _ _ a b | .matchTag _ _ _ _ _ a b |
    .letState _ a b => liftsErrors a || liftsErrors b
  | .fold _ _ body _ rest _ => liftsErrors body || liftsErrors rest
  | .letCall _ _ _ _ _ _ _ body _ rest => liftsErrors body || liftsErrors rest

/-- `s`, the state of a loop with the locals `names`, as the path to one of
them: `s`, `s.1`, `s.2.1`, and so on. -/
def project (s : String) (count index : Nat) : String :=
  if count == 1 then s
  else
    let seconds := String.join (List.replicate index ".2")
    if index + 1 == count then s!"{s}{seconds}" else s!"{s}{seconds}.1"

/-- A closure needs its syntax tree as a term, not the debug printer's
`<statement>` marker. Other operations use their derived representation. -/
private def exprExtTerm (x : IR.ExprExt) (prec : Nat) : Std.Format :=
  match x with
  | .closure params body =>
    Std.Format.text s!"(tolean.TypeScript.IR.ExprExt.closure {list (params.map str)} {stmt body})"
  | _ => reprPrec x prec

local instance : Repr IR.ExprExt := ⟨exprExtTerm⟩

/-- A value as a Lean term. The kernel checks that it is the translator's
output, so this printer need not be trusted. -/
def term {α : Type} [Repr α] (x : α) : String := (repr x).pretty 100

/-- A file that a certified file imports from, directly or through other
files: its path in the project, its source, and the namespace of its
translation. -/
structure Dependency where
  file : String
  source : String
  ns : String

/-- A dependency, translated as the project translates it. -/
structure DependencyTranslation where
  dep : Dependency
  /-- The module that the parser gives for its source. -/
  module : Module
  decls : List IR.Decl
  translated : Translate.Dependency
  /-- The files whose constants its translation may inline. -/
  inlineFiles : List String

/-- Refuse the certificate of `file` when `m`, the module of `path` in its
program, names a file of an import or a re-export through the project's
module resolution: with a `.js` extension for the `.ts` file, or with no
extension. The project translates such a file, because it rewrites the path
first. The certificate does not, because the kernel resolves the path as
the source writes it. -/
def checkImportPaths (file path : String) (m : Module) : Except String Unit := do
  for d in m.decls do
    let source? := match d with
      | .import _ _ source | .exports _ _ (some source) => some source
      | _ => none
    if let some source := source? then
      if (Eval.resolvePath path source).isNone then
        let whose := if path == file then "" else s!"{path}, which it imports from, "
        throw (s!"{file}: {whose}imports '{source}', which only the project's module resolution " ++
          "maps to a .ts file, as it maps a .js extension or no extension; certificates do not " ++
          "cover that mapping, so the import must name the .ts file itself, such as './x.ts'")

/-- Translate the files that `file` imports from, in the order of `deps`, which
puts each file after the files that it imports from. -/
def translateDependencies (file : String) (target : Edition) (deps : List Dependency) :
    Except String (List DependencyTranslation) := do
  let mut done : List DependencyTranslation := []
  for d in deps do
    let parsed ← (Syntax.parse d.source target).mapError (·.render d.file)
    checkImportPaths file d.file parsed
    if parsed.decls.any (· matches .classDecl _) then
      throw s!"{file}: {d.file}, which it imports from, declares a class, and certificates do not cover imported classes yet"
    let src := d.source.toList.toArray
    unless (Translate.trustedAliases d.file target src (Translate.lineStarts src) parsed) matches .ok [] do
      throw s!"{file}: {d.file}, which it imports from, has a trusted type alias, which the certificate of an importing file does not cover yet"
    let prior := done.map fun c => (c.dep.file, c.translated)
    let (m, _, decls, exports) ← Translate.translateFile d.file d.source target prior
    let imported := (Translate.importedFiles d.file m).filterMap fun f => (prior.lookup f).map (f, ·)
    let chain := ((Translate.importedFiles d.file m).flatMap fun f =>
      f :: ((prior.lookup f).map (·.imports)).getD []).eraseDups
    let translated : Translate.Dependency :=
      { module := "", ns := d.ns, exports := exports, imports := chain }
    let entry : DependencyTranslation :=
      { dep := d, module := m, decls := decls, translated := translated,
        inlineFiles := imported.flatMap fun (f, x) => f :: x.imports }
    done := done ++ [entry]
  return done

/-- Refuse the certificate of a file with imports when a function that it
calls from another file, directly or through other functions, needs a lemma
that only the certificate of its own file would state: a loop, a callback, a
local function, a Record read, a function value, a throw or a call of itself.
The link proof unfolds every function that it calls, so the others need no
lemma. -/
def checkCalledDependencies (file : String) (decls : List IR.Decl)
    (closure : List DependencyTranslation) : Except String Unit := do
  let fns : List (DeclRef × IR.Ty × IR.Body) := closure.flatMap fun c => c.decls.filterMap fun
    | .function n _ ret body => some (⟨c.dep.file, n⟩, ret, body)
    | _ => none
  let ownBodies := decls.filterMap fun
    | .function _ _ _ body => some body
    | _ => none
  let mut reached := fns.filter fun (ref, _) => ownBodies.any (·.calls ref)
  for _ in fns do
    reached := reached ++ fns.filter fun (ref, _) =>
      !(reached.any (·.1 == ref)) && reached.any fun (_, _, body) => body.calls ref
  for (ref, ret, body) in reached do
    let why? : Option String :=
      if ret matches .except .. && !(ret matches .except (.ext .error) _) then some "throws an error class"
      else if body.calls ref then some "calls itself"
      else if !(loopsOf body).isEmpty then some "has a loop"
      else if !(bodyCallbacks body).isEmpty then some "has a callback"
      else if !body.lifted.isEmpty then some "has a local function"
      else if !(recordBodyReadKeys body).isEmpty then some "reads a Record"
      else if body.anyOp (· matches .lam ..) then some "passes a function value"
      else none
    if let some why := why? then
      throw s!"{file}: it calls {ref.name} of {ref.file}, which {why}; the certificate of an importing file does not cover such a function yet"

/-- The certificate file for `source`, translated as the Lean module `leanModule`
with namespace `transNs`. -/
def certify (file source leanModule transNs certNs : String) (target : Edition := .default)
    (proofs : List tolean.Chain.Obligation := []) (deps : List Dependency := []) :
    Except String String := do
  if let .ok m := Syntax.parse source target then
    if deps.isEmpty && m.decls.any (· matches .import ..) then
      throw s!"{file}: a file with imports has a certificate only in a project"
  -- A file without imports is the file "" of its certificate's program, so
  -- the tree names its own declarations under "". A file with imports keeps
  -- its path, and so does each file that it imports from.
  let own := if deps.isEmpty then "" else file
  unless deps.isEmpty do
    if let .ok m := Syntax.parse source target then checkImportPaths file file m
  let closure ← translateDependencies file target deps
  let (m, names, decls, _) ← (Translate.translateFile own source target
    (closure.map fun c => (c.dep.file, c.translated))).mapError
    (fun e => if deps.isEmpty then file ++ e else e)
  let parsed ← (Syntax.parse source target).mapError (·.render file)
  unless deps.isEmpty do
    if parsed.decls.any (· matches .classDecl _) then
      throw s!"{file}: a file with imports that declares a class has no certificate yet"
    -- `program_sound` covers a lift's case map, but the caller's result
    -- holds its file's `Thrown` type, which has no codec (decision record
    -- of 2026-12-07). Callees that throw an error class are refused below.
    for d in decls do
      if let .function name _ _ body := d then
        if liftsErrors body then
          throw s!"{file}: {name} calls a function of another file through the lift of its errors, which certificates do not cover yet"
    checkCalledDependencies file decls closure
  -- The declarations of every file of the program, each with its file. A
  -- type of another file has the codecs of the importing file's certificate.
  let allDecls : List (String × IR.Decl) :=
    closure.flatMap (fun c => c.decls.map (c.dep.file, ·)) ++ decls.map (own, ·)
  let typeDecls := allDecls.map (·.2)
  let typeNames := typeDecls.filterMap fun
    | .struct n .. | .enum n _ | .tagged n .. => some n
    | _ => none
  if let some n := typeNames.find? fun n => typeNames.count n > 1 then
    throw s!"{file}: two files of its program declare the type {n}, which certificates do not tell apart yet"
  if let some why := Match.check decls (sourceIdents source target) then
    throw s!"{file}: {Match.reason why}"
  -- The type aliases that `/** @tolean trusted */` marks. Each is an
  -- assumption, which every theorem that uses it names.
  let trustedSpans := match Translate.trustedAliases file target source.toList.toArray
      (Translate.lineStarts source.toList.toArray) parsed with
    | .ok aliases => aliases
    | .error _ => []
  let trustedNames := trustedSpans.map (·.1)
  let hasClasses := parsed.decls.any (· matches .classDecl _)
  if !(Eval.borrowsOf ⟨closure.map (fun c => (c.dep.file, c.module)) ++ [(own, m)], own⟩).isEmpty then
    throw s!"{file}: a map borrow has no certificate yet"
  let r : Refs := { idents := sourceIdents source target, certNs }
  -- A loop lemma's step function binds the loop's locals, so the printer
  -- writes the translation's names as `Refs` does.
  let names := { names with namespacePrefix := r.full transNs ++ "." }
  let fns := certifiable m
  if fns.isEmpty then throw s!"{file}: there is no function to certify"
  -- A theorem runs the interpreter with the fuel that the depth of the calls
  -- needs, and a function that calls itself has no such depth.
  for d in decls do
    if let .function name _ _ body := d then
      if body.calls ⟨own, name⟩ then throw s!"{file}: the recursive function {name} has no certificate yet"
  -- `JSON.stringify` is opaque in the output and in the interpreter, so no
  -- proof links one to the other.
  if m.decls.any fun d => match d with
      | .function _ _ _ _ _ _ body =>
        ((stmtsOf body).flatMap stmtExprs).any fun e => (subExprs e).any fun
          | .call _ (.member _ (.ident _ "JSON") _) _ => true
          | _ => false
      | _ => false then
    throw s!"{file}: JSON.stringify has no certificate"
  let nv := names.typeParam
  -- Every theorem is about every number model. A sort reads the signs of
  -- `-1` and `1`, which hold in every model with the laws of safe integers,
  -- so the theorems of a file that sorts take those laws as hypotheses.
  let sorts := decls.any fun
    | .function _ _ _ body => (bodyCallbacks body).any (·.1 matches .list (.sortWith _))
    | _ => false
  let laws := if sorts then s!" [tolean.TypeScript.SafeIntLaws {nv}]" else ""
  let numericSorts := decls.any fun
    | .function _ _ _ body => (bodyCallbacks body).any fun (method, _, _, cb, _, _) =>
        (method matches .list (.sortWith _)) && comparesNumbers cb
    | _ => false
  let laws := laws ++ if numericSorts then s!" [tolean.TypeScript.NumberOrderLaws {nv}]" else ""
  let differences := numericSorts && (functionsOf m).any fun (_, _, _, body) =>
    ((stmtsOf body).flatMap stmtExprs).any fun e => (subExprs e).any fun
      | .call _ (.member _ _ method) [arrow] =>
        match Eval.arrowClosure? arrow with
        | some ([a, b], body) =>
          (method == "sort" || method == "toSorted") &&
            (((Translate.callbackExpression? body).bind
              (Translate.keyComparator? a.name b.name)).getD []).any (·.2.1)
        | _ => false
      | _ => false
  let laws := laws ++ if differences then s!" [tolean.TypeScript.SpecialValueLaws {nv}]" else ""
  let generic := s!"\{{nv} : Type} [tolean.TypeScript.JSNumber {nv}]{laws}"
  -- A generic translated definition takes the model by name, as the
  -- translation's own calls do.
  let callN := if names.generic then s!" ({nv} := {nv})" else ""
  let structTy (df name : String) : String := (IR.Ty.struct ⟨df, name⟩ : IR.Ty).print names
  let mut encs : Array String := #[]
  let mut lemmaNames : Array String :=
    #["encList", "decInt", "decBool", "decStr", "decNum"].map r.eval
  -- The codecs of the declarations, in their order: a type names only the
  -- types before it, so each codec comes after the codecs it uses.
  for (df, d) in allDecls do
    -- A literal union: each constructor is its string.
    if let .enum name members := d then
      let ty := (IR.Ty.enum ⟨df, name⟩ : IR.Ty).print names
      let ctor (m : String) : String := (IR.Expr.enumCase ⟨df, name⟩ m : IR.Expr).print names
      let first := members.head?.getD ""
      encs := encs.push <|
        s!"def encode{name} {generic} : {ty} → Val {nv}\n" ++
        "\n".intercalate (members.map fun m => s!"  | {ctor m} => Val.str {r.jsString m}")
      encs := encs.push <|
        s!"def decode{name} {generic} : Option (Val {nv}) → {ty}\n" ++
        "  | some (.str s) =>\n" ++
        r.strArms "    " (members.map fun m => (m, ctor m)) (ctor first) ++
        s!"  | _ => {ctor first}"
      encs := encs.push <|
        s!"@[simp] theorem decode{name}_encode{name} {generic} (x : {ty}) : decode{name} (some (encode{name} ({nv} := {nv}) x)) = x := by\n" ++
        s!"  cases x <;> rfl"
      encs := encs.push <|
        s!"@[simp] theorem encode{name}_ne_null {generic} (x : {ty}) : encode{name} ({nv} := {nv}) x ≠ Val.null := by\n" ++
        s!"  cases x <;> simp [encode{name}]"
      encs := encs.push <|
        s!"@[simp] theorem encode{name}_ne_undefined {generic} (x : {ty}) : encode{name} ({nv} := {nv}) x ≠ Val.undefined := by\n" ++
        s!"  cases x <;> simp [encode{name}]"
      encs := encs.push <|
        s!"@[simp] theorem decList_decode{name} {generic} (xs : List {ty}) : decList decode{name} (some (Val.list (List.map (encode{name} ({nv} := {nv})) xs))) = xs :=\n" ++
        s!"  decList_list _ _ decode{name}_encode{name} xs"
      -- The same for an array of nullable values, which `simp` would
      -- otherwise reach only through side conditions that it cannot discharge
      -- once it unfolds the encoder.
      encs := encs.push <|
        s!"@[simp] theorem decList_decNull_decode{name} {generic} (xs : List (Option {ty})) : decList (decNull decode{name}) (some (Val.list (List.map (encNull (encode{name} ({nv} := {nv}))) xs))) = xs :=\n" ++
        s!"  decList_list_null _ _ decode{name}_encode{name} encode{name}_ne_null xs"
      -- `simp` keeps the encoder and the decoder folded and uses these, so
      -- that `decode{name}_encode{name}` still applies where a value is not
      -- split.
      for (m, i) in members.zipIdx do
        encs := encs.push <|
          s!"@[simp] theorem encode{name}_{i} {generic} : encode{name} ({nv} := {nv}) {ctor m} = Val.str {r.jsString m} := rfl"
        encs := encs.push <|
          s!"@[simp] theorem decode{name}_{i} {generic} : decode{name} ({nv} := {nv}) (some (Val.str {r.jsString m})) = {ctor m} := rfl"
        -- `xs.includes(x)` on the union: the value of `x` is the string of
        -- the constructor, which is the same as an element's encoding only
        -- when the element is that constructor.
        encs := encs.push <|
          s!"@[simp] theorem includes{name}_{i} {generic} (xs : List {ty}) : " ++
          s!"{r.eval "includesVal"} ({nv} := {nv}) (Val.str {r.jsString m}) (List.map encode{name} xs) = " ++
          s!"some (decide ({ctor m} ∈ xs)) :=\n" ++
          s!"  tolean.TypeScript.Proof.includesVal_enc _ _ _ (fun y => by cases y <;> " ++
          s!"simp [encode{name}, {r.eval "sameValueZero"}, {r.eval "strictEq"}]) xs"
    -- An interface.
    if let .struct name typeParams allFields := d then
      let structRefs := r.withCodecs typeParams
      let structGeneric := generic ++ structRefs.codecBinders nv
      let structType := if typeParams.isEmpty then structTy df name else
        (IR.Ty.app ⟨df, name⟩ (typeParams.map IR.Ty.param) : IR.Ty).print names
      let codecArgs := String.join (structRefs.codecs.map fun (_, codec) => s!" ({codec})")
      let decodeCall := if typeParams.isEmpty then s!"decode{name}"
        else s!"(decode{name}{codecArgs})"
      let decodeEncodeLaw := if typeParams.isEmpty then s!"decode{name}_encode{name}"
        else s!"(decode{name}_encode{name}{codecArgs})"
      let encodeNeNullLaw := if typeParams.isEmpty then s!"encode{name}_ne_null"
        else s!"(encode{name}_ne_null{codecArgs})"
      -- The encoder of an interface that refers to itself would be recursive.
      if allFields.any (fun (_, t) => t.refs.any (·.name == name)) then
        throw s!"{file}: the recursive interface {name} has no certificate yet"
      -- An optional field is a key only when it holds a value, as in an
      -- object literal that leaves it out.
      let parts ← allFields.mapM fun (f, t) => do
        if let .tag v := t then return (s!"({str f}, Val.str {r.jsString v})", false)
        if let .optional u := t then
          let some e := encoderOf structRefs u | throw s!"{file}: cannot encode the field {name}.{f}"
          return (s!"({r.eval "encField"} {str f} {e} x.{tolean.IR.identName f})", true)
        let some e := encoderOf structRefs t | throw s!"{file}: cannot encode the field {name}.{f}"
        return (s!"({str f}, {e} x.{tolean.IR.identName f})", false)
      let hasOptional := parts.any (·.2)
      let objList := if hasOptional then
          " ++ ".intercalate (parts.map fun (p, opt) => if opt then p else s!"[{p}]")
        else list (parts.map (·.1))
      -- The structure has no tag fields, so the decoder reads none.
      let fields := allFields.filter fun (_, t) => !(t matches .tag _)
      let decs ← fields.mapM fun (f, t) => do
        let some dec := decoderOf structRefs t | throw s!"{file}: cannot decode the field {name}.{f}"
        return (f, dec)
      let some_ := ", ".intercalate (decs.map fun (f, dec) => s!"{tolean.IR.identName f} := {dec} (fs.lookup {str f})")
      let none_ := ", ".intercalate (decs.map fun (f, dec) => s!"{tolean.IR.identName f} := {dec} (none : Option (Val {nv}))")
      encs := encs.push s!"def encode{name} {structGeneric} (x : {structType}) : Val {nv} := Val.obj {if hasOptional then s!"({objList})" else objList}"
      encs := encs.push <|
        s!"def decode{name} {structGeneric} : Option (Val {nv}) → {structType}\n" ++
        s!"  | some (.obj fs) => \{ {some_} }\n" ++
        s!"  | _ => \{ {none_} }"
      -- With optional fields, the proof splits each into its two cases.
      let optionalFields := fields.filterMap fun (f, t) => if t matches .optional _ then some f else none
      let splitOptional := if optionalFields.isEmpty then "cases x"
        else s!"obtain ⟨{", ".intercalate (fields.map fun (f, _) => tolean.IR.identName s!"x_{f}")}⟩ := x\n  " ++
          String.join (optionalFields.map fun f => s!"cases {tolean.IR.identName s!"x_{f}"} <;> ")
      encs := encs.push <|
        s!"@[simp] theorem decode{name}_encode{name} {structGeneric} (x : {structType}) : decode{name}{codecArgs} (some (encode{name} ({nv} := {nv}){codecArgs} x)) = x := by\n" ++
        s!"  {splitOptional}{if optionalFields.isEmpty then "; " else ""}simp [decode{name}, encode{name}, List.lookup, encList{if typeParams.isEmpty then "" else ", " ++ String.intercalate ", " (structRefs.codecs.map fun (_, codec) => s!"{codec}.decode_encode, {codec}.encode_ne_null, {codec}.encode_ne_undefined")}]"
      encs := encs.push <|
        s!"@[simp] theorem encode{name}_ne_null {structGeneric} (x : {structType}) : encode{name} ({nv} := {nv}){codecArgs} x ≠ Val.null := by\n" ++
        s!"  simp [encode{name}]"
      encs := encs.push <|
        s!"@[simp] theorem encode{name}_ne_undefined {structGeneric} (x : {structType}) : encode{name} ({nv} := {nv}){codecArgs} x ≠ Val.undefined := by\n" ++
        s!"  simp [encode{name}]"
      -- An array of the interface, as a loop over it reads its variable back.
      -- `simp` cannot find this from `decList_list` when the fields nest, so
      -- the certificate states it.
      encs := encs.push <|
        s!"@[simp] theorem decList_decode{name} {structGeneric} (xs : List {structType}) : decList {decodeCall} (some (Val.list (List.map (encode{name} ({nv} := {nv}){codecArgs}) xs))) = xs :=\n" ++
        s!"  decList_list _ _ {decodeEncodeLaw} xs"
      -- The same for an array of nullable values, which `simp` would
      -- otherwise reach only through side conditions that it cannot discharge
      -- once it unfolds the encoder.
      encs := encs.push <|
        s!"@[simp] theorem decList_decNull_decode{name} {structGeneric} (xs : List (Option {structType})) : decList (decNull {decodeCall}) (some (Val.list (List.map (encNull (encode{name} ({nv} := {nv}){codecArgs})) xs))) = xs :=\n" ++
        s!"  decList_list_null _ _ {decodeEncodeLaw} {encodeNeNullLaw} xs"
      unless typeParams.isEmpty do
        let genericTy := (IR.Ty.app ⟨df, name⟩ (typeParams.map IR.Ty.param) : IR.Ty).print names
        encs := encs.push <|
          s!"def codec{name} {structGeneric} : tolean.TypeScript.Eval.Codec {nv} ({genericTy}) where\n" ++
          s!"  encode x := .list [encode{name}{codecArgs} x]\n" ++
          s!"  decode\n    | some (.list [v]) => decode{name}{codecArgs} (some v)\n" ++
          s!"    | _ => decode{name}{codecArgs} none\n" ++
          s!"  decode_encode x := by simp [decode{name}_encode{name}]\n" ++
          s!"  encode_ne_null x := by simp\n" ++
          s!"  encode_ne_undefined x := by simp"
      lemmaNames := lemmaNames ++ #[r.cert s!"encode{name}", r.cert s!"decode{name}"]
    -- A union of primitive types: each member is its value, and the decoder
    -- reads the kind of the value to pick the member.
    if let .tagged name none members := d then
      let ty := (IR.Ty.tagged ⟨df, name⟩ : IR.Ty).print names
      let ctor (t : String) : String := s!"{(names.ref ⟨df, name⟩).1}.{IR.memberName t}"
      let some (firstTag, firstTy) := members.head? | throw s!"{file}: the union {name} has no members"
      let some firstDec := decoderOf r firstTy | throw s!"{file}: cannot decode the union {name}"
      let codecs ← members.mapM fun (t, mt) => do
        let (some enc, some pat) := (encoderOf r mt, valPattern mt)
          | throw s!"{file}: cannot encode the member {t} of {name}"
        return (t, enc, pat)
      encs := encs.push <|
        s!"def encode{name} {generic} : {ty} → Val {nv}\n" ++
        "\n".intercalate (codecs.map fun (t, enc, _) => s!"  | {ctor t} v => {enc} v")
      encs := encs.push <|
        s!"def decode{name} {generic} : Option (Val {nv}) → {ty}\n" ++
        String.join (codecs.map fun (t, _, pat) => s!"  | some ({pat} v) => {ctor t} v\n") ++
        s!"  | _ => {ctor firstTag} ({firstDec} (none : Option (Val {nv})))"
      encs := encs.push <|
        s!"@[simp] theorem decode{name}_encode{name} {generic} (x : {ty}) : decode{name} (some (encode{name} ({nv} := {nv}) x)) = x := by\n" ++
        s!"  cases x <;> rfl"
      encs := encs.push <|
        s!"@[simp] theorem encode{name}_ne_null {generic} (x : {ty}) : encode{name} ({nv} := {nv}) x ≠ Val.null := by\n" ++
        s!"  cases x <;> simp [encode{name}]"
      encs := encs.push <|
        s!"@[simp] theorem decList_decode{name} {generic} (xs : List {ty}) : decList decode{name} (some (Val.list (List.map (encode{name} ({nv} := {nv})) xs))) = xs :=\n" ++
        s!"  decList_list _ _ decode{name}_encode{name} xs"
      lemmaNames := lemmaNames ++ #[r.cert s!"encode{name}", r.cert s!"decode{name}"]
    -- A tagged union of structures: each member is the object of its
    -- structure, which holds the tag, and the decoder reads the tag to pick
    -- the member.
    if let .tagged name (some field) members := d then
      let ty := (IR.Ty.tagged ⟨df, name⟩ : IR.Ty).print names
      let ctor (t : String) : String := s!"{(names.ref ⟨df, name⟩).1}.{IR.memberName t}"
      let members := members.filterMap fun
        | (t, .struct m) => some (t, m)
        | _ => none
      let some (firstTag, firstRef) := members.head? | throw s!"{file}: the union {name} has no members"
      encs := encs.push <|
        s!"def encode{name} {generic} : {ty} → Val {nv}\n" ++
        "\n".intercalate (members.map fun (t, m) => s!"  | {ctor t} v => encode{m.name} v")
      encs := encs.push <|
        s!"def decode{name} {generic} : Option (Val {nv}) → {ty}\n" ++
        s!"  | some (.obj fs) =>\n    match fs.lookup {str field} with\n" ++
        "    | some (.str s) =>\n" ++
        r.strArms "      "
          (members.map fun (t, m) => (t, s!"{ctor t} (decode{m.name} ({nv} := {nv}) (some (.obj fs)))"))
          s!"{ctor firstTag} (decode{firstRef.name} ({nv} := {nv}) none)" ++
        s!"    | _ => {ctor firstTag} (decode{firstRef.name} ({nv} := {nv}) none)\n" ++
        s!"  | _ => {ctor firstTag} (decode{firstRef.name} ({nv} := {nv}) none)"
      let memberDefs := ", ".intercalate (members.flatMap fun (_, m) => [s!"encode{m.name}", s!"decode{m.name}"])
      -- One arm for each member. As for an interface, the proof splits each
      -- optional field of the member's structure into its two cases.
      let memberFields (ref : DeclRef) : List (String × IR.Ty) :=
        ((typeDecls.findSome? fun
          | .struct n _ fs => if n == ref.name then some fs else none
          | _ => none).getD []).filter fun (_, t) => !(t matches .tag _)
      let arms := members.map fun (t, m) =>
        let fs := memberFields m
        let opts := fs.filterMap fun (f, t) => if t matches .optional _ then some f else none
        let split := if opts.isEmpty then "cases v <;> "
          else s!"obtain ⟨{", ".intercalate (fs.map fun (f, _) => tolean.IR.identName s!"v_{f}")}⟩ := v\n    " ++
            String.join (opts.map fun f => s!"cases {tolean.IR.identName s!"v_{f}"} <;> ")
        s!"  | {IR.memberName t} v =>\n    {split}simp [decode{name}, encode{name}, {memberDefs}, List.lookup, encList]"
      encs := encs.push <|
        s!"@[simp] theorem decode{name}_encode{name} {generic} (x : {ty}) : decode{name} (some (encode{name} ({nv} := {nv}) x)) = x := by\n" ++
        "  cases x with\n" ++ "\n".intercalate arms
      encs := encs.push <|
        s!"@[simp] theorem encode{name}_ne_null {generic} (x : {ty}) : encode{name} ({nv} := {nv}) x ≠ Val.null := by\n" ++
        s!"  cases x <;> simp [encode{name}, {memberDefs}]"
      encs := encs.push <|
        s!"@[simp] theorem encode{name}_ne_undefined {generic} (x : {ty}) : encode{name} ({nv} := {nv}) x ≠ Val.undefined := by\n" ++
        s!"  cases x <;> simp [encode{name}, {memberDefs}]"
      encs := encs.push <|
        s!"@[simp] theorem decList_decode{name} {generic} (xs : List {ty}) : decList decode{name} (some (Val.list (List.map (encode{name} ({nv} := {nv})) xs))) = xs :=\n" ++
        s!"  decList_list _ _ decode{name}_encode{name} xs"
      -- The same for an array of nullable values, which `simp` would
      -- otherwise reach only through side conditions that it cannot discharge
      -- once it unfolds the encoder.
      encs := encs.push <|
        s!"@[simp] theorem decList_decNull_decode{name} {generic} (xs : List (Option {ty})) : decList (decNull decode{name}) (some (Val.list (List.map (encNull (encode{name} ({nv} := {nv}))) xs))) = xs :=\n" ++
        s!"  decList_list_null _ _ decode{name}_encode{name} encode{name}_ne_null xs"
      lemmaNames := lemmaNames ++ #[r.cert s!"encode{name}", r.cert s!"decode{name}"]
  let defs := [r.write "JSNumber.countUp?_eq_of_isSome" "tolean.TypeScript.JSNumber.countUp?_eq_of_isSome"] ++
    (decls.flatMap fun
      | .function name _ _ body =>
        r.full s!"{transNs}.{name}" ::
          body.lifted.map (fun (ref, _, _, _) => r.full s!"{transNs}.{ref.name}")
      -- A module constant: the proof reads its literal from the table that
      -- `callIn` builds, and the printed definition unfolds to the same value.
      | .const name _ _ => [r.full s!"{transNs}.{name}"]
      | _ => [])
  -- A local function lifted with guards returns an `if` that its caller
  -- binds, so the bind must move into the branches.
  let guarded := decls.any fun d => match d with
    | .function _ _ _ body => body.lifted.any (fun (_, _, _, b) => b matches .ite ..)
    | _ => false
  let defs := defs ++ (if guarded then [r.full "tolean.TypeScript.IR.ite_optionBind"] else [])
  -- The IR of each file that the file imports from, and the printed
  -- definitions that the proof unfolds where the file calls them.
  let depDecls := closure.zipIdx.map fun (c, i) => (c, s!"importedDecls{i + 1}")
  let declsNames := depDecls.map (fun (_, n) => r.cert n) ++ [r.cert "decls"]
  let defs := defs ++ depDecls.flatMap fun (c, n) => r.cert n :: c.decls.flatMap fun
    | .function name .. | .const name .. => [(names.ref ⟨c.dep.file, name⟩).1]
    | _ => []
  let outputFs := s!"({r.full "tolean.TypeScript.IR.functionsOf"} [" ++
    ", ".intercalate (depDecls.map (fun (c, n) => s!"({str c.dep.file}, {r.cert n})") ++ [s!"({str own}, {r.cert "decls"})"]) ++ "])"
  let envLemmas := ["Env.set_cons", "Env.lookup_cons", "Env.lookup_set_same", "Env.lookup_set_ne",
    "Env.set_set", "Env.length_set"].map r.eval
  let mut loopLemmas : Array String := #[]
  let mut conditionalLemmas : List String := []
  let mut thms : Array String := #[]
  -- Each safe key prefix that a Record read uses, proved safe once.
  let safePrefixes := (decls.flatMap fun d => match d with
    | .function _ _ _ body => (recordBodyReadKeys body).filterMap safeRecordKey
    | _ => []).eraseDups
  let safeProofName := fun (i : Nat) => s!"safe_key_prefix_{i}"
  for (p, i) in safePrefixes.zipIdx do
    if r.idents.contains (safeProofName i) then
      throw s!"{file}: reserved certificate theorem name {safeProofName i}"
    thms := thms.push <|
      s!"theorem {safeProofName i} : {r.full "tolean.TypeScript.Eval.safeKeyPrefix"} {(repr p).pretty} = true := by decide"
  let safeProof := fun (p : String) =>
    r.cert (safeProofName ((safePrefixes.idxOf? p).getD safePrefixes.length))
  -- Each safe literal key, such as "apple" in `r["apple"]`, proved once.
  let safeLiterals := (decls.flatMap fun d => match d with
    | .function _ _ _ body => (recordBodyReadKeys body).filterMap safeRecordLiteral
    | _ => []).eraseDups
  let safeLiteralName := fun (i : Nat) => s!"safe_key_literal_{i}"
  for (p, i) in safeLiterals.zipIdx do
    if r.idents.contains (safeLiteralName i) then
      throw s!"{file}: reserved certificate theorem name {safeLiteralName i}"
    thms := thms.push <|
      s!"theorem {safeLiteralName i} : {r.full "tolean.TypeScript.Eval.safeKeyLiteral"} {(repr p).pretty} = true := by decide"
  let safeLiteralProof := fun (p : String) =>
    r.cert (safeLiteralName ((safeLiterals.idxOf? p).getD safeLiterals.length))
  let safeKeyLemmas := safeKeyLemmas safeProof safeLiteralProof
  let mut proofModules : List String := []
  let mut provedSortObligations : List String := []
  -- The translator requires a callee before its caller, so the condition
  -- of a callee is available when the caller's theorem is written.
  let mut functionConditions : List (String × (List (String × IR.Ty) × List String)) := []
  let mut recordConditionalFunctions : List String := []
  -- The Record read keys of each function, with those of the functions it
  -- calls. A caller's proof unfolds its callees, so it needs the safe-prefix
  -- lemmas for their reads too.
  let mut functionReadKeys : List (String × List IR.Expr) := []
  for d in m.decls do
    let .function _ _ name typeParams params _ syntaxBody := d | continue
    unless fns.contains name do continue
    let some (.function _ outParams outRet outBody) := decls.find? fun
        | .function n .. => n == name
        | _ => false
      | throw s!"{file}: no translation of {name}"
    -- The Record read keys of the functions that `calls` names. Each entry
    -- of `functionReadKeys` is already transitive and free of duplicates.
    let calleeReadKeys := fun (calls : tolean.DeclRef → Bool) =>
      functionReadKeys.flatMap fun (callee, keys) => if calls ⟨own, callee⟩ then keys else []
    if (outRet matches .except ..) && !(loopsOf outBody).isEmpty then
      throw s!"{file}: certificates for loops in functions that can throw need an exception-aware loop invariant"
    -- `program_sound` covers a call that passes a function value, but no
    -- link lemma does: the callee's parameter of a function type has no
    -- codec, and a link lemma does not state what an arrow function's
    -- output gives (plan step 33).
    if outBody.anyOp (· matches .lam ..) then
      throw s!"{file}: {name} passes a function value, which certificates do not cover yet"
    let r := r.withCodecs typeParams
    let functionGeneric := generic ++ r.codecBinders nv
    let functionLoopLemmasStart := loopLemmas.size
    -- The IR keeps a Record's kind in its parameter types, not in each
    -- read, so a body's proof uses the trusted lemmas when the file has one.
    let fileTrusted := outParams.any (fun p => p.2.refs.contains IR.trustedDictionaryRef) ||
      outRet.refs.contains IR.trustedDictionaryRef
    let codecLemmas := r.codecs.flatMap fun (_, c) =>
      [s!"{c}.decode_encode", s!"{c}.encode_ne_null", s!"{c}.encode_ne_undefined"]
    -- A callback gets a lemma before the loops, because a loop's body can
    -- hold one, and before the callbacks that hold it.
    let mut cbIndex := 0
    let mut obligations : List (String × String) := []
    let mut inputConditions : List String := []
    let mut literalMaps : List String := []
    let callbacks := bodyCallbacks outBody
    let parentOf := fun span => callbacks.find? fun (_, _, _, cb, _, _) =>
      (exprCallbacks cb).any fun (_, _, _, _, child, _) => child.span == span
    let mut callbackConditions : List (Span × String) := []
    let mut loopConditions : List (Span × String) := []
    let mut countedConditions : List (Span × String) := []
    let mut callbackCalls : List String := []
    let enclosingLoopsOf := fun span => (loopsOf outBody).filter fun (_, _, body, _, _) =>
      (bodyCallbacks body).any fun (_, _, _, _, child, _) => child.span == span
    let parentLoopOf := fun span => (loopsOf outBody).find? fun (_, _, body, _, _) =>
      (loopsOf body).any fun (_, _, _, child, _) => child.span == span
    for (method, param, elem, cbBody, info, items) in bodyCallbacks outBody do
      cbIndex := cbIndex + 1
      let lemmaName := s!"{name}_cb{cbIndex}"
      let parent := parentOf info.span
      let enclosingLoop := (enclosingLoopsOf info.span).head?
      let mut childConditions := callbackConditions.filterMap fun (span, condition) =>
        match parentOf span with
        | some (_, _, _, _, parentInfo, _) => if parentInfo.span == info.span then some condition else none
        | none => none
      for (callee, (formals, conditions)) in functionConditions do
        if conditions.isEmpty then continue
        for (guards, actuals) in conditionCalls callee cbBody do
          unless actuals.length == formals.length do
            throw s!"{file}: missing callback argument for a sort condition in {name}"
          let available := param :: info.scope.map (·.1)
          unless guards.all (fun (n, _, _) => available.contains n) &&
              (actuals.zip formals).all (fun (e, _, ty) =>
              (sortInputNames e).all available.contains &&
              (!(ty matches .list _) || sortInputShape e)) do
            throw s!"{file}: callback sort arguments must be reachable from its element or captured inputs in {name}"
          for (stateNames, _, _, _, _) in enclosingLoopsOf info.span do
            if actuals.any (fun e => (sortInputNames e).any stateNames.contains) ||
                guards.any (fun (n, _, _) => stateNames.contains n) then
              throw s!"{file}: a sort condition depends on changing loop state in {name}"
          callbackCalls := callee :: callbackCalls
          for (_, ty) in formals do
            let .list itemTy := ty | continue
            let some enc := encoderOf r itemTy | continue
            literalMaps := literalMaps ++ [s!"← List.map_singleton (f := {enc})",
              s!"← List.map_cons (f := {enc})"]
          for condition in conditions do
            let binders := " ".intercalate (formals.map fun (p, t) => s!"({tolean.IR.identName p} : {t.print names})")
            let arguments := " ".intercalate (actuals.map fun e => s!"({e.print names})")
            childConditions := childConditions ++ [guardCondition r guards s!"((fun {binders} => {condition}) {arguments})"]
      unless childConditions.isEmpty ||
          (method matches .list .map | .list .filter | .list .any | .list .find | .list .all |
            .list .findIndex) do
        throw s!"{file}: sort conditions in this callback need an element-restricted link lemma in {name}"
      if comparesNumbers cbBody || !childConditions.isEmpty then
        let outerScope := match parent, enclosingLoop with
          | some (_, p, ty, _, parentInfo, _), _ => (p, ty) :: parentInfo.scope
          | none, some (_, p, _, loopInfo, _) => (p, loopInfo.elem) :: loopInfo.scope
          | none, none => outParams
        if info.scope.any (fun (n, ty) => (outerScope.lookup n).any (fun outer => outer.print names != ty.print names)) then
          throw s!"{file}: sort conditions across an enclosing nullable narrowing need scope propagation in {name}"
      let some encX := encoderOf r elem
        | throw s!"{file}: cannot encode the elements of a callback in {name}"
      let some encY := encoderOf r info.result
        | throw s!"{file}: cannot encode the value of a callback in {name}"
      -- The lemma reads back only the locals that the body reads.
      let reads := exprNames cbBody
      let scope := info.scope.filter fun (n, _) => reads.contains n
      let coded ← scope.mapM fun (n, t) => do
        let (some e, some dec) := (encoderOf r t, decoderOf r t)
          | throw s!"{file}: cannot encode the variable {n} in {name}"
        return (n, e, dec)
      let decode (n : String) : String :=
        match coded.find? (·.1 == n) with
        | some (_, _, dec) => s!"({dec} (ρ.lookup {str n}))"
        | none => "default"
      -- The callback's function binds the locals that its body reads, as a
      -- loop's step does, and the lemma reads them back out of `ρ`.
      let captured := if scope.isEmpty then "" else
        s!"fun {" ".intercalate (scope.map fun (n, t) => s!"({tolean.IR.identName n} : {t.print names})")} => "
      -- The function of `List.mapIdx` binds the index first, as a `Nat`, and
      -- then as the number that the body reads, as the printer writes it.
      let binders := match method with
        | .fold acc => s!"fun ({tolean.IR.identName acc} : {info.result.print names}) ({tolean.IR.identName param} : {elem.print names}) => "
        | .list (.mapIdx index) =>
          s!"fun ({tolean.IR.identName index} : {tolean.IR.leanName names "Nat"}) ({tolean.IR.identName param} : {elem.print names}) => " ++
            s!"let {tolean.IR.identName index} := {tolean.IR.PrintTy.indexValue (T := IR.TyExt) names (tolean.IR.identName index)}; "
        | .list (.sortWith other) =>
          s!"fun ({tolean.IR.identName param} : {elem.print names}) ({tolean.IR.identName other} : {elem.print names}) => "
        | _ => s!"fun ({tolean.IR.identName param} : {elem.print names}) => "
      let fn := s!"(({captured}{binders}({cbBody.print names} : {info.result.print names}))" ++
        String.join (scope.map fun (n, _) => s!" {decode n}") ++ ")"
      -- A body with calls needs the fuel of their depth, as a loop's does.
      let depth := match callAt syntaxBody info.span with
        | some (.call _ _ (arrow :: _)) =>
          ((Eval.arrowClosure? arrow).map fun (_, body) => callDepth m body).getD 0
        | _ => 0
      let fuel := if depth == 0 then "fuel" else s!"(fuel + {depth})"
      let callbackApply (params : List (Nat × String)) :=
        s!"(tolean.TypeScript.IR.Expr.evalCallback fs {fuel} ρ [" ++
          ", ".intercalate (params.map fun (i, n) => s!"({i}, {str n})") ++ s!"] ({term cbBody}))"
      let indexValue := "(fun (i : _root_.Nat) => tolean.TypeScript.Eval.Val.num (tolean.TypeScript.JSNumber.ofSafeInt i))"
      let comparator (other : String) :=
        "(tolean.TypeScript.ArrayCallback.compare tolean.TypeScript.Eval.arrayCallbackModel.isUndefined " ++
          s!"tolean.TypeScript.Eval.arrayCallbackModel.sign {callbackApply [(1, other), (0, param)]})"
      let hfs := if depth == 0 then "" else s!" (hfs : fs = {outputFs})"
      let substHfs := if depth == 0 then "" else "  subst hfs\n"
      let hfsName := if depth == 0 then [] else declsNames
      let inv := " ∧ ".intercalate (coded.map fun (n, e, dec) =>
        s!"ρ.lookup {str n} = some ({e} ({dec} (ρ.lookup {str n})))")
      let hI := if coded.isEmpty then "" else s!" (hI : {inv})"
      let hypNames := (List.range coded.length).map (s!"h{·}")
      let unpack := if coded.isEmpty then "" else
        -- Here `obtain` would give names that the tactics after it cannot
        -- see, so each part of `hI` gets a `have`.
        String.join (hypNames.zipIdx.map fun (h, i) => s!"  have {h} := hI{project "" coded.length i}\n") ++
          "  try simp only []\n" ++
          String.join (coded.zipIdx.map fun ((n, _, dec), i) =>
            s!"  generalize {dec} (ρ.lookup {str n}) = v{i} at h{i} ⊢\n")
      -- An `Object.hasOwn(r, k)` guard around the callback covers its reads
      -- of `r[k]` when `r` and `k` are captured. The lemma takes each such
      -- guard as a premise about `ρ`, and the function's proof gives it from
      -- the branch that the callback is in. Only the guards that a read
      -- needs become premises, so a callback that guards its own reads keeps
      -- a lemma with no premise.
      let capturedNames := coded.map (·.1)
      let candidates : RecordOwners := capturedNames.flatMap fun record =>
        capturedNames.filterMap fun key => if record != key then some (record, key) else none
      let outerOwners := if unguardedRecordExpr [] cbBody && !unguardedRecordExpr candidates cbBody then
          candidates.filter fun owner => unguardedRecordExpr (candidates.erase owner) cbBody
        else []
      let ownNames := (List.range outerOwners.length).map (s!"hown{·}")
      let ownHyps := String.join (outerOwners.zipIdx.map fun ((record, key), i) =>
        s!"\n    (hown{i} : tolean.TypeScript.JSRecord.hasOwn {decode record} {decode key} = true)")
      let unpack := coded.zipIdx.foldl (fun text (_, i) =>
        text.replace s!" at h{i} ⊢" (" at " ++ " ".intercalate (s!"h{i}" :: ownNames) ++ " ⊢")) unpack
      let simpSet := ", ".intercalate (hfsName ++ envLemmas ++ lemmaNames.toList ++ codecLemmas ++ loopLemmas.toList ++ defs ++ hypNames ++ ownNames) ++
        (if outerOwners.isEmpty then "" else
          ", tolean.TypeScript.Proof.decRecord_encRecord, Option.isSome_iff_ne_none")
      let itemsTy := (IR.Ty.list elem).print names
      -- A callback of `reduce`: the lemma holds for every value so far `a`,
      -- which the body reads under the name of the first parameter. It holds
      -- for every initial value `v` that decodes and encodes back to itself,
      -- because the proof of the function sees the initial value with its
      -- encoding unfolded, such as `Val.list (List.map Val.int init)`.
      if let .fold acc := method then
        let some decY := decoderOf r info.result
          | throw s!"{file}: cannot decode the value of a callback in {name}"
        -- The link proof unfolds `Eval.mapOfItems` and `Eval.setOfItems` only
        -- on a list that it can see. When the initial value builds a map or a
        -- set from another list, such as a parameter, Lean would reject the
        -- certificate, so refuse it here.
        let initArgs := match callAt syntaxBody info.span with
          | some (.call _ _ (_ :: rest)) => rest
          | _ => []
        let hiddenItems := (initArgs.flatMap subExprs).any fun
          | .new _ c _ [arg] => (c == "Map" || c == "Set") && !(arg matches .array ..)
          | _ => false
        if hiddenItems then
          throw s!"{file}: the initial value of a reduce in {name} builds a Map or Set from a list the certificate cannot see"
        let vars := ("a", info.result) :: ("x", elem) :: scope.zipIdx.map fun ((_, t), i) => (s!"v{i}", t)
        -- A guarded Record read in the callback: the same lemmas as for the
        -- callbacks of `map` and `filter` below.
        let cbCalleeKeys := calleeReadKeys (cbBody.calls ·)
        let record := cbBody.anyOp dynamicRecordOp || !cbCalleeKeys.isEmpty
        let recordSimpSet := simpSet ++ if record then
          ", tolean.TypeScript.Eval.encRecord, tolean.TypeScript.JSRecord.hasOwn, tolean.TypeScript.Eval.getKey_encRecord_of_own, tolean.TypeScript.Eval.recordOwn_encRecord, Option.getD" ++
            safeKeyLemmas (recordReadKeys cbBody ++ cbCalleeKeys).eraseDups
          else ""
        loopLemmas := loopLemmas.push (r.cert lemmaName)
        thms := thms.push <|
          s!"theorem {lemmaName} {functionGeneric} (fs : List (tolean.DeclRef × List String × tolean.TypeScript.IR.Body)){hfs}\n" ++
          s!"    (fuel : Nat) (ρ : Env {nv}){hI} (items : {itemsTy}) (v : Val {nv})\n" ++
          s!"    (hv : {encY} ({decY} (some v)) = v){ownHyps} :\n" ++
          s!"    tolean.TypeScript.ArrayCallback.reduce {indexValue} {callbackApply [(0, acc), (1, param)]}\n" ++
          s!"      v (List.map {encX} items) = some ({encY} (List.foldl {fn} ({decY} (some v)) items)) := by\n" ++
          s!"  refine tolean.TypeScript.Proof.evalReduce_foldl_val fs {fuel} ρ {str acc} {str param} _ {encY} {encX} {fn} {decY} ?_ items v hv\n" ++
          s!"  intro a x\n" ++ substHfs ++ unpack ++
          (if record then "  try clear hI\n" else "") ++
          s!"  {casesOn typeDecls vars}link_tac [{recordSimpSet}]" ++
          (if record then
            s!"\n  all_goals (try (split_record <;> simp_all [{recordSimpSet}]))" else "")
        continue
      let .list method := method | continue
      -- A sort: the lemma needs the comparator to be consistent for every
      -- list. Its keys come from the source, and `sort_tac` shows that the
      -- comparator's sign is their lexicographic comparison, which
      -- `Std.TransCmp` says is a total preorder. A number key instead uses
      -- consistency on the input and an explicit hypothesis on its keys.
      if let .sortWith other := method then
        let some (.call _ _ [arrow]) := callAt syntaxBody info.span
          | throw s!"{file}: no comparator at {info.span.start.line}:{info.span.start.col} in {name}"
        let some ([p, q], body) := Eval.arrowClosure? arrow
          | throw s!"{file}: no two-parameter comparator at {info.span.start.line}:{info.span.start.col} in {name}"
        let arrowBody := Translate.callbackExpression? body
        let elemTy := elem.print names
        if (arrowBody.bind (Translate.keyComparator? p.name q.name)).isNone then
          let spec := transNs ++ "." ++ Translate.SortObligation.key info.span
          let statement := transNs ++ "." ++ Translate.SortObligation.name info.span
          let supplied := proofs.filter (·.spec == spec)
          if supplied.length > 1 then
            throw s!"{file}: duplicate proofs for {spec}"
          if supplied.isEmpty && arrowBody.bind (fun e => Eval.intLiteral? e.stripParens) != some 0 then
            throw s!"{file}: missing project proof for {spec}"
          if let some proof := supplied.head? then
            proofModules := proofModules ++ [proof.module]
          let consistencyName := transNs ++ ".«" ++ Translate.SortObligation.key info.span ++ " proof»"
          let allScope := info.scope
          let arguments ← allScope.mapM fun (n, t) => do
            let some dec := decoderOf r t
              | throw s!"{file}: cannot decode obligation parameter {n} in {name}"
            return s!" ({dec} (ρ.lookup {str n}))"
          unless provedSortObligations.contains spec do
            let proof := match supplied.head? with
              | some proof => s!"  exact _root_.{proof.proof.toName}"
              | none =>
                s!"  unfold _root_.{statement}\n" ++
                s!"  intro {nv} _ _ {" ".intercalate (allScope.map (fun (n, _) => tolean.IR.identName n))}\n" ++
                s!"  refine _root_.tolean.TypeScript.Proof.consistentOn_of_transCmp (_root_.compareOn (fun (_ : {elemTy}) => (0 : _root_.Int))) ?_\n" ++
                s!"  sort_tac"
            thms := thms.push <|
              s!"theorem _root_.{consistencyName} : _root_.{statement} := by\n" ++
              proof
            provedSortObligations := spec :: provedSortObligations
          let vars := ("x", elem) :: ("y", elem) :: scope.zipIdx.map fun ((_, t), i) => (s!"v{i}", t)
          loopLemmas := loopLemmas.push (r.cert lemmaName)
          thms := thms.push <|
            s!"theorem {lemmaName} {functionGeneric} (fs : List (tolean.DeclRef × List String × tolean.TypeScript.IR.Body)){hfs}\n" ++
            s!"    (fuel : Nat) (ρ : Env {nv}){hI} (items : {itemsTy}) :\n" ++
            s!"    tolean.TypeScript.Eval.sortValues {comparator other}\n" ++
            s!"      (List.map {encX} items) = some (List.map {encX} (tolean.TypeScript.JSNumber.sortWith {fn} items)) := by\n" ++
            s!"  refine tolean.TypeScript.Proof.sortValues_sortWith fs {fuel} ρ {str param} {str other} _ {encX} {fn} ?_\n" ++
            s!"    (fun _ => by simp) ({consistencyName} ({nv} := {nv}){String.join arguments}) items\n" ++
            s!"  intro x y\n" ++ substHfs ++ unpack ++
            s!"  {casesOn typeDecls vars}link_tac [{simpSet}]"
          continue
        let keys := (arrowBody.bind (Translate.keyComparator? p.name q.name)).getD []
        if comparesNumbers cbBody then
          conditionalLemmas := conditionalLemmas ++ [r.cert lemmaName]
          literalMaps := literalMaps ++ [s!"← List.map_singleton (f := {encX})",
            s!"← List.map_cons (f := {encX})"]
          let nested := parent.isSome || enclosingLoop.isSome
          let bindings := if nested then [] else (leadingBindings outBody).filter fun (n, _) =>
            info.scope.any fun (p, _) => p == n
          let mut available := if nested then info.scope.map (·.1) else outParams.map (·.1)
          for (stateNames, _, _, _, _) in enclosingLoopsOf info.span do
            if (sortInputNames items).any stateNames.contains then
              throw s!"{file}: a sort condition depends on changing loop state in {name}"
          if let some (_, loopElement, _, loopInfo, _) := enclosingLoop then
            let callbackParams := callbacks.filterMap fun (_, p, _, cb, _, _) =>
              if (exprCallbacks cb).any (fun (_, _, _, _, child, _) => child.span == info.span) then some p else none
            let reachable := loopElement :: loopInfo.scope.map (·.1) ++ callbackParams
            unless (sortInputNames items).all reachable.contains do
              throw s!"{file}: a loop sort condition depends on body locals in {name}"
          for (localName, value) in bindings do
            unless sortInputShape value && !(sortInputNames value).isEmpty &&
                (sortInputNames value).all available.contains do
              throw s!"{file}: the sorted list must be reachable from parameters through list bindings in {name}"
            available := localName :: available
          unless !(sortInputNames items).isEmpty && (sortInputNames items).all available.contains &&
              scope.isEmpty && sortInputShape items do
            throw s!"{file}: the sorted list must be reachable from parameters and its comparator must not capture locals in {name}"
          let lets := String.join (bindings.map fun (n, e) => s!"let {tolean.IR.identName n} := {e.print names}; ")
          let input := s!"({lets}{items.print names})"
          if keys.length > 1 then
            let subtype := "{ x : " ++ elemTy ++ " // x ∈ items }"
            let mut hypotheses := ""
            let mut instances := ""
            let mut facts := ""
            let mut comparisons : List String := []
            for ((path, difference, up), ki) in keys.zipIdx do
              let some ty := keyPathType typeDecls elem path
                | throw s!"{file}: cannot read a comparator key type in {name}"
              let key := s!"(fun ({tolean.IR.identName param} : {elemTy}) => {".".intercalate ((param :: path).map tolean.IR.identName)})"
              let numeric := ty matches .number
              if numeric then
                let hn := s!"hkeys{ki}"
                let hname := s!"{name}_sort_precondition{obligations.length}"
                if r.idents.contains hname then
                  throw s!"{file}: reserved certificate hypothesis name {hname}"
                let predicate := if difference then "isFinite" else "isNaN"
                let truth := if difference then "true" else "false"
                let condition := fun xs => s!"∀ _sortItem' ∈ {xs}, tolean.TypeScript.JSNumber.{predicate} ({key} _sortItem') = {truth}"
                hypotheses := hypotheses ++ s!" ({hn} : {condition "items"})"
                if parent.isSome then
                  callbackConditions := callbackConditions ++ [(info.span, condition input)]
                else if let some (_, _, _, loopInfo, _) := enclosingLoop then
                  loopConditions := loopConditions ++ [(loopInfo.span, condition input)]
                else
                  obligations := obligations ++ [(hname, condition input)]
                  inputConditions := inputConditions ++ [condition input]
                let validity := if difference then
                  s!"tolean.TypeScript.SpecialValueLaws.isFinite_not_nan ({hn} a.val a.property)"
                  else s!"{hn} a.val a.property"
                instances := instances ++
                  s!"    letI : Std.TransCmp (fun (a b : {subtype}) => tolean.TypeScript.Proof.numberOrder ({key} a.val) ({key} b.val)) :=\n" ++
                  s!"      tolean.TypeScript.Proof.transCmp_numberOrder (fun (a : {subtype}) => {key} a.val) (fun a => {validity})\n"
                facts := facts ++ s!"    have h{ki}a := {hn} a.val a.property\n    have h{ki}b := {hn} b.val b.property\n"
              let cmp := if numeric then
                s!"(fun (a b : {subtype}) => tolean.TypeScript.Proof.numberOrder ({key} a.val) ({key} b.val))"
                else s!"({r.full "compareOn"} (fun (a : {subtype}) => {key} a.val))"
              comparisons := comparisons ++ [if up then cmp else s!"(fun (a b : {subtype}) => {cmp} b a)"]
            let o := match comparisons.reverse with
              | [] => "(fun _ _ => Ordering.eq)"
              | last :: rest => rest.foldl (fun acc c => s!"({r.full "compareLex"} {c} {acc})") last
            loopLemmas := loopLemmas.push (r.cert lemmaName)
            thms := thms.push <|
              s!"theorem {lemmaName} {functionGeneric} (fs : List (tolean.DeclRef × List String × tolean.TypeScript.IR.Body)){hfs}\n" ++
              s!"    (fuel : Nat) (ρ : Env {nv}) (items : {itemsTy}){hypotheses} :\n" ++
              s!"    tolean.TypeScript.Eval.sortValues {comparator other}\n" ++
              s!"      (List.map {encX} items) = some (List.map {encX} (tolean.TypeScript.JSNumber.sortWith {fn} items)) := by\n" ++
              s!"  refine tolean.TypeScript.Proof.sortValues_sortWith_on fs {fuel} ρ {str param} {str other} _ {encX} {fn} ?_ (fun _ => by simp) items ?_\n" ++
              s!"  · intro x y\n    {casesOn typeDecls [("x", elem), ("y", elem)]}link_tac [{simpSet}]\n" ++
              "  ·\n" ++ instances ++
              s!"    apply tolean.TypeScript.Proof.consistentOn_of_transCmp_on items {o}\n" ++
              "    intro a b\n" ++ facts ++
              "    simp only []\n    repeat' split\n" ++
              "    all_goals simp_all [tolean.TypeScript.Proof.numberOrder, tolean.TypeScript.Proof.compareSign_sub,\n" ++
              "      tolean.TypeScript.compareSign_one, tolean.TypeScript.compareSign_zero,\n" ++
              "      tolean.TypeScript.compareSign_neg_one, tolean.TypeScript.compareSign_neg_zero,\n" ++
              "      compareLex, compareOn, Ordering.then, tolean.TypeScript.JSString.compare_of_lt,\n" ++
              "      tolean.TypeScript.JSString.compare_of_gt, tolean.TypeScript.JSString.compare_of_eq,\n" ++
              "      tolean.TypeScript.Proof.int_compare_of_lt, tolean.TypeScript.Proof.int_compare_of_gt,\n" ++
              "      tolean.TypeScript.Proof.int_compare_of_eq]"
            continue
          let [(path, difference, up)] := keys
            | throw s!"{file}: empty comparator keys in {name}"
          let key := s!"(fun ({tolean.IR.identName param} : {elemTy}) => {".".intercalate ((param :: path).map tolean.IR.identName)})"
          let hname := s!"{name}_sort_precondition" ++
            if obligations.isEmpty then "" else toString obligations.length
          if r.idents.contains hname then
            throw s!"{file}: reserved certificate hypothesis name {hname}"
          let predicate := if difference then "isFinite" else "isNaN"
          let truth := if difference then "true" else "false"
          let condition := fun items => s!"∀ _sortItem' ∈ {items}, tolean.TypeScript.JSNumber.{predicate} ({key} _sortItem') = {truth}"
          let orderLemma := "tolean.TypeScript.Proof.consistentOn_numberOrder" ++ if up then "" else "_reverse"
          let (left, right) := if up then ("a", "b") else ("b", "a")
          let consistency := if difference then
            s!"  · rw [tolean.TypeScript.Proof.consistentOn_congr_on (fun a ha b hb =>\n" ++
            s!"      tolean.TypeScript.Proof.compareSign_sub (hkeys {left} h{left}) (hkeys {right} h{right}))]\n" ++
            s!"    exact {orderLemma} {key} items (fun x hx => tolean.TypeScript.SpecialValueLaws.isFinite_not_nan (hkeys x hx))"
            else
            s!"  · have hs : ∀ a b, tolean.TypeScript.JSNumber.compareSign ({fn} a b) =\n" ++
            s!"        some (tolean.TypeScript.Proof.numberOrder ({key} {left}) ({key} {right})) := by\n" ++
            "      intro a b\n      simp only []\n      unfold tolean.TypeScript.Proof.numberOrder\n      repeat' split\n" ++
            "      all_goals simp_all [tolean.TypeScript.compareSign_one, tolean.TypeScript.compareSign_zero,\n" ++
            "        tolean.TypeScript.compareSign_neg_one, tolean.TypeScript.compareSign_neg_zero]\n" ++
            s!"    simpa only [hs] using {orderLemma} {key} items hkeys"
          if parent.isSome then
            callbackConditions := callbackConditions ++ [(info.span, condition input)]
          else if let some (_, _, _, loopInfo, _) := enclosingLoop then
            loopConditions := loopConditions ++ [(loopInfo.span, condition input)]
          else
            obligations := obligations ++ [(hname, condition input)]
            inputConditions := inputConditions ++ [condition input]
          loopLemmas := loopLemmas.push (r.cert lemmaName)
          thms := thms.push <|
            s!"theorem {lemmaName} {functionGeneric} (fs : List (tolean.DeclRef × List String × tolean.TypeScript.IR.Body)){hfs}\n" ++
            s!"    (fuel : Nat) (ρ : Env {nv}) (items : {itemsTy}) (hkeys : {condition "items"}) :\n" ++
            s!"    tolean.TypeScript.Eval.sortValues {comparator other}\n" ++
            s!"      (List.map {encX} items) = some (List.map {encX} (tolean.TypeScript.JSNumber.sortWith {fn} items)) := by\n" ++
            s!"  refine tolean.TypeScript.Proof.sortValues_sortWith_on fs {fuel} ρ {str param} {str other} _ {encX} {fn} ?_\n" ++
            s!"    (fun _ => by simp) items ?_\n" ++
            s!"  · intro x y\n    {casesOn typeDecls [("x", elem), ("y", elem)]}link_tac [{simpSet}]\n" ++
            consistency
          continue
        let keyCmp : List String × Bool × Bool → String := fun (path, _, up) =>
          let key := s!"(fun ({tolean.IR.identName param} : {elemTy}) => {".".intercalate ((param :: path).map tolean.IR.identName)})"
          let cmp := s!"({r.full "compareOn"} {key})"
          if up then cmp else s!"(fun (x y : {elemTy}) => {cmp} y x)"
        let o := match (keys.map keyCmp).reverse with
          | [] => "(fun _ _ => Ordering.eq)"
          | last :: rest => rest.foldl (fun acc c => s!"({r.full "compareLex"} {c} {acc})") last
        let vars := ("x", elem) :: ("y", elem) :: scope.zipIdx.map fun ((_, t), i) => (s!"v{i}", t)
        loopLemmas := loopLemmas.push (r.cert lemmaName)
        thms := thms.push <|
          s!"theorem {lemmaName} {functionGeneric} (fs : List (tolean.DeclRef × List String × tolean.TypeScript.IR.Body)){hfs}\n" ++
          s!"    (fuel : Nat) (ρ : Env {nv}){hI} (items : {itemsTy}) :\n" ++
          s!"    tolean.TypeScript.Eval.sortValues {comparator other}\n" ++
          s!"      (List.map {encX} items) = some (List.map {encX} (tolean.TypeScript.JSNumber.sortWith {fn} items)) := by\n" ++
          s!"  refine tolean.TypeScript.Proof.sortValues_sortWith fs {fuel} ρ {str param} {str other} _ {encX} {fn} ?_\n" ++
          s!"    (fun _ => by simp) (tolean.TypeScript.Proof.consistentOn_of_transCmp {o} (by sort_tac)) items\n" ++
          s!"  intro x y\n" ++ substHfs ++ unpack ++
          s!"  {casesOn typeDecls vars}link_tac [{simpSet}]"
        continue
      let unary := callbackApply [(0, param)]
      let (callbackCall, result, fromLemma) := match method with
        | .map => (s!"tolean.TypeScript.ArrayCallback.map {indexValue} {unary} 0", s!"List.map {encY} (List.map {fn} items)",
            s!"evalMap_map fs {fuel} ρ {str param} _ {encX} {encY} {fn}")
        | .mapIdx index => (s!"tolean.TypeScript.ArrayCallback.map {indexValue} {callbackApply [(1, index), (0, param)]} 0", s!"List.map {encY} (List.mapIdx {fn} items)",
            s!"evalMapIdx_mapIdx fs {fuel} ρ {str param} {str index} _ {encX} {encY} {fn}")
        | .filter => (s!"tolean.TypeScript.ArrayCallback.filter tolean.TypeScript.Eval.Val.truthy {indexValue} {unary}", s!"List.map {encX} (List.filter {fn} items)",
            s!"evalFilter_filter fs {fuel} ρ {str param} _ {encX} {fn}")
        -- `findLast` is `find` on the reversed list, which `link_tac` writes as
        -- `List.map encX` of the reversed elements, so the same lemma applies.
        | .any | .find | .findLast => (s!"tolean.TypeScript.ArrayCallback.find tolean.TypeScript.Eval.Val.truthy {indexValue} {unary} true", s!"Option.map {encX} (List.find? {fn} items)",
            s!"evalFind_true fs {fuel} ρ {str param} _ {encX} {fn}")
        | .findIndex => (s!"tolean.TypeScript.ArrayCallback.findIndex tolean.TypeScript.Eval.Val.truthy {indexValue} {unary}", s!"List.findIdx? {fn} items",
            s!"evalFindIdx_findIdx fs {fuel} ρ {str param} _ {encX} {fn}")
        | .all => (s!"tolean.TypeScript.ArrayCallback.find tolean.TypeScript.Eval.Val.truthy {indexValue} {unary} false", s!"Option.map {encX} (List.find? (fun x => !({fn} x)) items)",
            s!"evalFind_false fs {fuel} ρ {str param} _ {encX} {fn}")
        -- Written above.
        | .sortWith _ => ("", "", "")
      let intros := match method with
        -- The proof names the index `idx`, not by its name in the source,
        -- which could hide one of the lemma's hypotheses, such as `hI`.
        | .mapIdx _ => "idx x"
        | _ => "x"
      if !childConditions.isEmpty then
        unless method matches .map | .filter | .any | .find | .all | .findIndex do
          throw s!"{file}: sort conditions in this callback need an element-restricted link lemma in {name}"
        let predicate := " ∧ ".intercalate (childConditions.map fun c => s!"({c})")
        let abstracted := s!"(fun ({tolean.IR.identName param} : {elem.print names}) " ++
          " ".intercalate (scope.map fun (n, t) => s!"({tolean.IR.identName n} : {t.print names})") ++ s!" => {predicate})"
        let applied := s!"({abstracted} x" ++ String.join (scope.map fun (n, _) => s!" {decode n}") ++ ")"
        let raw := s!"∀ _sortElement' ∈ ({items.print names}), ((fun ({tolean.IR.identName param} : {elem.print names}) => {predicate}) _sortElement')"
        if parent.isSome then
          callbackConditions := callbackConditions ++ [(info.span, raw)]
        else if let some (_, _, _, loopInfo, _) := enclosingLoop then
          loopConditions := loopConditions ++ [(loopInfo.span, raw)]
        else
          let bindings := (leadingBindings outBody).filter fun (n, _) => info.scope.any fun (p, _) => p == n
          let mut available := outParams.map (·.1)
          for (n, value) in bindings do
            unless sortInputShape value && (sortInputNames value).all available.contains do
              throw s!"{file}: callback sort conditions must be reachable from parameters in {name}"
            available := n :: available
          -- Closed inputs, such as a literal array, also give a predicate
          -- whose free names are all parameters.
          unless sortInputShape items &&
              (sortInputNames items).all available.contains do
            throw s!"{file}: callback sort conditions must be reachable from parameters in {name}"
          let condition := "(" ++ String.join (bindings.map fun (n, e) => s!"let {tolean.IR.identName n} := {e.print names}; ") ++ raw ++ ")"
          let hn := s!"{name}_sort_precondition{obligations.length}"
          if r.idents.contains hn then throw s!"{file}: reserved certificate hypothesis name {hn}"
          obligations := obligations ++ [(hn, condition)]
          inputConditions := inputConditions ++ [condition]
        -- Each lemma here needs the callback to agree with `fn` only on the
        -- elements of the list, which the sort conditions describe.
        let restricted := match method with
          | .map => s!"evalMap_map_on fs {fuel} ρ {str param} _ {encX} {encY} {fn}"
          | .any | .find => s!"evalFind_true_on fs {fuel} ρ {str param} _ {encX} {fn}"
          | .all => s!"evalFind_false_on fs {fuel} ρ {str param} _ {encX} {fn}"
          | .findIndex => s!"evalFindIdx_findIdx_on fs {fuel} ρ {str param} _ {encX} {fn}"
          | _ => s!"evalFilter_filter_on fs {fuel} ρ {str param} _ {encX} {fn}"
        let unpackKeys := hypNames.foldl (fun text h => text.replace s!" at {h} " s!" at {h} hkeys ") unpack
        let vars := ("x", elem) :: scope.zipIdx.map fun ((_, t), i) => (s!"v{i}", t)
        let rewrites := if conditionalLemmas.isEmpty then "" else
          "  all_goals repeat' first\n" ++ String.join (conditionalLemmas.map fun lemma =>
            s!"    | rw [{lemma}]\n")
        loopLemmas := loopLemmas.push (r.cert lemmaName)
        conditionalLemmas := conditionalLemmas ++ [r.cert lemmaName]
        thms := thms.push <|
          s!"theorem {lemmaName} {functionGeneric} (fs : List (tolean.DeclRef × List String × tolean.TypeScript.IR.Body)){hfs}\n" ++
          s!"    (fuel : Nat) (ρ : Env {nv}){hI} (items : {itemsTy}) (hkeys : ∀ x ∈ items, {applied}){ownHyps} :\n" ++
          s!"    {callbackCall}\n" ++
          s!"      (List.map {encX} items) = some ({result}) := by\n" ++
          s!"  refine tolean.TypeScript.Proof.{restricted} items ?_\n" ++
          "  intro x hx\n" ++ substHfs ++ unpackKeys ++
          "  have hs := hkeys x hx\n" ++
          s!"  {casesOn typeDecls vars}link_tac [{simpSet}, hs]\n" ++
          (if literalMaps.isEmpty then "" else s!"  all_goals (try simp only [{", ".intercalate literalMaps}, ← List.map_append])\n") ++
          rewrites ++
          s!"  all_goals (try simp_all [{simpSet}, hs])\n" ++
          "  all_goals first | assumption | rfl | (intros; rfl)\n"
        continue
      let vars := ("x", elem) :: scope.zipIdx.map fun ((_, t), i) => (s!"v{i}", t)
      let cbCalleeKeys := calleeReadKeys (cbBody.calls ·)
      let simpSet := simpSet ++ if cbBody.anyOp dynamicRecordOp || !cbCalleeKeys.isEmpty then
        ", tolean.TypeScript.Eval.encRecord, tolean.TypeScript.JSRecord.hasOwn, tolean.TypeScript.Eval.getKey_encRecord_of_own, tolean.TypeScript.Eval.recordOwn_encRecord, Option.getD" ++
          safeKeyLemmas (recordReadKeys cbBody ++ cbCalleeKeys).eraseDups
        else ""
      let trustedBody := fileTrusted
      let simpSet := simpSet ++ if trustedBody then ", Function.comp_def" ++ trustedSimpSet else ""
      loopLemmas := loopLemmas.push (r.cert lemmaName)
      thms := thms.push <|
        s!"theorem {lemmaName} {functionGeneric} (fs : List (tolean.DeclRef × List String × tolean.TypeScript.IR.Body)){hfs}\n" ++
        s!"    (fuel : Nat) (ρ : Env {nv}){hI} (items : {itemsTy}){ownHyps} :\n" ++
        s!"    {callbackCall}\n" ++
        s!"      (List.map {encX} items) = some ({result}) := by\n" ++
        s!"  refine tolean.TypeScript.Proof.{fromLemma} ?_ items\n" ++
        s!"  intro {intros}\n" ++ substHfs ++ unpack ++
        -- A trusted Record read keeps `hI`, which states the read in terms of
        -- itself, and `simp_all` would rewrite with it until it runs out of
        -- recursion depth. The generalized copy is enough.
        (if cbBody.anyOp dynamicRecordOp || !cbCalleeKeys.isEmpty || trustedBody then "  try clear hI\n" else "") ++
        s!"  {casesOn typeDecls vars}link_tac [{simpSet}]" ++
        (if cbBody.anyOp dynamicRecordOp || !cbCalleeKeys.isEmpty then
          s!"\n  all_goals (try (split_record <;> simp_all [{simpSet}]))" else "") ++
        (if trustedBody then "\n" ++ trustedFinish "  " simpSet else "")
    let mut index := 0
    let mut returnsLoop := false
    let loopSteps (indent simpSet : String) (lemmas : List String) :=
      String.join (lemmas.map fun lemma =>
        indent ++ "all_goals (try (\n" ++
        indent ++ s!"  loop_prepare [{simpSet}]\n" ++
        indent ++ "  rw [tolean.TypeScript.Proof.bodyExec_fold_compose]\n" ++
        indent ++ s!"  loop_prepare [{simpSet}]\n" ++
        indent ++ s!"  rw [{lemma}]\n" ++
        indent ++ s!"  all_goals loop_prepare [{simpSet}]\n" ++
        indent ++ "  all_goals (try split_loop_result)\n" ++
        indent ++ "  all_goals (try simp only [tolean.Runtime.LoopResult.run])))\n")
    for (stateNames, element, body, info, loopItems) in loopsOf outBody do
      index := index + 1
      let lemmaName := s!"{name}_loop{index}"
      if let .ext (.countUp k) [bound] := loopItems then
        let parameterNames := outParams.map (·.1)
        unless (sortInputNames bound).all parameterNames.contains do
          throw s!"{file}: counted loop bounds must read only function parameters in {name}"
        let hname := s!"{name}_counted_loop_precondition{obligations.length}"
        if r.idents.contains hname then throw s!"{file}: reserved certificate hypothesis name {hname}"
        let condition :=
          s!"({r.write "JSNumber.countUp?" "tolean.TypeScript.JSNumber.countUp?"} ({k} : _root_.Int) ({bound.print names})).isSome"
        let relevantGuards := fun guards =>
          guards.filter fun (n, _, _, _) => (sortInputNames bound).contains n
        -- Each enclosing step needs the child's safety condition in its own
        -- scope. The function hypothesis alone cannot justify a loop lemma.
        for (_, _, outerBody, outerInfo, _) in loopsOf outBody do
          if let some guards := loopGuards info.span outerBody then
            countedConditions := countedConditions ++
              [(outerInfo.span, guardCondition r (relevantGuards guards) condition)]
        let some guards := loopGuards info.span outBody
          | throw s!"{file}: no narrowing context for counted loop in {name}"
        let condition := guardCondition r (relevantGuards guards) condition
        obligations := obligations ++ [(hname, condition)]
        inputConditions := inputConditions ++ [condition]
      let parentLoop := parentLoopOf info.span
      let mut conditions := loopConditions.filterMap fun (span, condition) =>
        if span == info.span then some condition else none
      for (callee, (formals, calleeConditions)) in functionConditions do
        if calleeConditions.isEmpty then continue
        for (guards, actuals) in bodyConditionCalls callee body do
          let available := element :: info.scope.map (·.1)
          let ancestorState := (loopsOf outBody).flatMap fun (ns, _, b, _, _) =>
            if (loopsOf b).any (fun (_, _, _, child, _) => child.span == info.span) then ns else []
          unless actuals.length == formals.length &&
              guards.all (fun (n, _, _) => available.contains n && !ancestorState.contains n) &&
              actuals.all (fun e => (sortInputNames e).all available.contains &&
                !(sortInputNames e).any ancestorState.contains) do
            throw s!"{file}: a loop sort condition depends on changing state or body locals in {name}"
          callbackCalls := callee :: callbackCalls
          for (_, ty) in formals do
            let .list itemTy := ty | continue
            let some enc := encoderOf r itemTy | continue
            literalMaps := literalMaps ++ [s!"← List.map_singleton (f := {enc})",
              s!"← List.map_cons (f := {enc})"]
          for condition in calleeConditions do
            let binders := " ".intercalate (formals.map fun (p, t) => s!"({tolean.IR.identName p} : {t.print names})")
            let arguments := " ".intercalate (actuals.map fun e => s!"({e.print names})")
            conditions := conditions ++ [guardCondition r guards s!"((fun {binders} => {condition}) {arguments})"]
      let sortRestricted := !conditions.isEmpty
      if sortRestricted then
        let outerScope := match parentLoop with
          | some (_, p, _, outerInfo, _) => (p, outerInfo.elem) :: outerInfo.scope
          | none => outParams
        if info.scope.any (fun (n, ty) => (outerScope.lookup n).any (fun outer => outer.print names != ty.print names)) then
          throw s!"{file}: sort conditions across an enclosing nullable narrowing need scope propagation in {name}"
      let sortConditions := conditions
      conditions := conditions ++ countedConditions.filterMap fun (span, condition) =>
        if span == info.span then some condition else none
      let restricted := !conditions.isEmpty
      let some bodyStmt := loopBody syntaxBody info.span
        | throw s!"{file}: no loop at {info.span.start.line}:{info.span.start.col} in {name}"
      -- The loop lemma's rewrite does not reach a list of encoded lists yet,
      -- so a loop over arrays gets no certificate instead of one that fails.
      if (info.elem matches .list ..) && !restricted then
        throw s!"{file}: cannot certify a loop over arrays of arrays in {name} yet"
      let some encX := encoderOf r info.elem | throw s!"{file}: cannot encode the elements of a loop in {name}"
      let closures := (closureReads body).foldl (init := []) fun found entry =>
        if found.any (·.1 == entry.1) then found else found ++ [entry]
      let closures ← closures.mapM fun (n, value) => do
        let .ext (.closure params body) [] := value
          | throw s!"{file}: cannot state the closure invariant for {n}"
        pure (n, s!"{r.eval "Val.closure"} {list (params.map str)} {stmt body}")
      -- A step that ignores its element can also run over raw interpreter
      -- values, so callers need no codec for an irrelevant type parameter.
      let independentElement :=
        !(bodyNames body).contains element &&
        info.scope.all (fun (n, _) => !(bodyNames body).contains n) &&
        info.stateTypes.all (fun t => !tyHasParam t) &&
        closures.isEmpty && body.refs.isEmpty && (bodyCallbacks body).isEmpty &&
        !restricted && !info.breaks && info.returns.isNone
      let scope := info.scope
      let state := stateNames.zip info.stateTypes
      let vars := state ++ scope
      let coded ← vars.mapM fun (n, t) => do
        let (some e, some dec) := (encoderOf r t, decoderOf r t)
          | throw s!"{file}: cannot encode the variable {n} in {name}"
        return (n, e, dec)
      let decode (ρ n : String) : String :=
        match coded.find? (·.1 == n) with
        | some (_, _, dec) => s!"({dec} ({ρ}.lookup {str n}))"
        | none => "default"
      -- The same ownership premises as for a callback become part of the
      -- loop invariant. Neither loop state nor the element may replace them.
      let capturedNames := (bodyOwners
        (scope.flatMap fun (record, _) =>
          scope.filterMap fun (key, _) => if record != key then some (record, key) else none)
        (element :: stateNames))
      let outerOwners := if unguardedRecordBody [] [] body &&
          !unguardedRecordBody capturedNames [] body then
          capturedNames.filter fun owner => unguardedRecordBody (capturedNames.erase owner) [] body
        else []
      let ownNames := (List.range outerOwners.length).map (s!"hown{·}")
      let ownership (ρ : String) := outerOwners.map fun (record, key) =>
        s!"tolean.TypeScript.JSRecord.hasOwn {decode ρ record} {decode ρ key} = true"
      let predicate := " ∧ ".intercalate (conditions.map fun c => s!"({c})")
      let keyInvariant (ρ : String) : String :=
        let binders := " ".intercalate (info.scope.map fun (n, t) => s!"({tolean.IR.identName n} : {t.print names})")
        let arguments := String.join (info.scope.map fun (n, _) => s!" {decode ρ n}")
        s!"∀ x ∈ items, ((fun ({tolean.IR.identName element} : {info.elem.print names}) {binders} => {predicate}) x{arguments})"
      if sortRestricted then
        let sortPredicate := " ∧ ".intercalate (sortConditions.map fun c => s!"({c})")
        let raw := s!"∀ _sortElement' ∈ ({loopItems.print names}), ((fun ({tolean.IR.identName element} : {info.elem.print names}) => {sortPredicate}) _sortElement')"
        if let some (outerState, _, _, outerInfo, _) := parentLoop then
          if (sortInputNames loopItems).any outerState.contains then
            throw s!"{file}: a nested sort condition depends on changing loop state in {name}"
          loopConditions := loopConditions ++ [(outerInfo.span, raw)]
        else
          let bindings := (leadingBindings outBody).filter fun (n, _) => info.scope.any fun (p, _) => p == n
          let mut available := outParams.map (·.1)
          for (n, e) in bindings do
            unless sortInputShape e && (sortInputNames e).all available.contains do
              throw s!"{file}: loop sort conditions must be reachable from parameters in {name}"
            available := n :: available
          unless sortInputShape loopItems && !(sortInputNames loopItems).isEmpty &&
              (sortInputNames loopItems).all available.contains do
            throw s!"{file}: loop sort conditions must be reachable from parameters in {name}"
          let condition := "(" ++ String.join (bindings.map fun (n, e) => s!"let {tolean.IR.identName n} := {e.print names}; ") ++ raw ++ ")"
          let hn := s!"{name}_sort_precondition{obligations.length}"
          if r.idents.contains hn then throw s!"{file}: reserved certificate hypothesis name {hn}"
          obligations := obligations ++ [(hn, condition)]
          inputConditions := inputConditions ++ [condition]
      let count := stateNames.length
      let upd (s ρ : String) : String :=
        (stateNames.zipIdx.foldl (init := ρ) fun acc (n, i) =>
          match coded.find? (·.1 == n) with
          | some (_, e, _) => s!"({acc}.set {str n} ({e} {project s count i}))"
          | none => acc)
      let decState (ρ : String) : String :=
        if count == 1 then decode ρ stateNames.head! else
          "(" ++ ", ".intercalate (stateNames.map (decode ρ)) ++ ")"
      let inv (ρ : String) : String :=
        let shape := " ∧ ".intercalate ((coded.map fun (n, e, dec) =>
          s!"{ρ}.lookup {str n} = some ({e} ({dec} ({ρ}.lookup {str n})))") ++
          (closures.map fun (n, value) =>
            s!"{ρ}.lookup {str n} = some ({value})") ++ ownership ρ)
        if restricted then s!"({shape}) ∧ ({keyInvariant ρ})" else shape
      let scopeNames := scope.map (·.1)
      let stepLines := IR.indentBy "        " (body.lines names)
      -- Every binder has its type, as in the output's loop (see `IR.foldBinders`).
      let captured := if scopeNames.isEmpty then "" else
        s!"fun {" ".intercalate (scope.map fun (n, t) => s!"({tolean.IR.identName n} : {t.print names})")} => "
      -- A loop that a `break` can end runs with `forIn`, and its step gives a
      -- `ForInStep` of the state. The type says `Id`, as `forIn` expects in the
      -- printed definition, so that the two `if`s have the same type and the
      -- link theorem can rewrite one with the other.
      -- In a loop that a `return` can end, the state starts with the value to
      -- return, which the lemma reads with `getRet`; `getS` reads the locals,
      -- and `init` starts the state with no value.
      let stateTy := match info.returns with
        | some ty =>
          let slotTy := (tolean.IR.Ty.option ty).print names
          if count == 0 then slotTy else s!"{slotTy} × {IR.foldState names info}"
        | none => IR.foldState names info
      let stepTy := if info.breaks then s!"Id (ForInStep ({stateTy}))" else stateTy
      let (getRet, getS, init) := if count == 0
        then (r.write "id" "id", "(fun _ => ())", s!"(fun _ => {r.write "none" "Option.none"})")
        else (r.write "Prod.fst" "Prod.fst", r.write "Prod.snd" "Prod.snd",
          s!"(fun s => ({r.write "none" "Option.none"}, s))")
      let encR := match info.returns with
        | some ty => (encoderOf r ty).getD "default"
        | none => "default"
      let stepFn (ρ : String) : String :=
        -- The result has its type too: alone, Lean would not coerce a `T` in
        -- the body to the state's `Option T`.
        s!"((({captured}fun {IR.foldBinders names stateNames element info} => (\n" ++ "\n".intercalate stepLines ++
          s!" : {stepTy}))" ++
          String.join (scopeNames.map fun n => s!" {decode ρ n}") ++ "))"
      let runLoop (ρ : String) : String :=
        if info.returns.isSome then s!"(Id.run (forIn items ({init} {decState ρ}) {stepFn ρ}))"
        else if info.breaks then s!"(Id.run (forIn items {decState ρ} {stepFn ρ}))"
        else s!"(List.foldl {stepFn ρ} {decState ρ} items)"
      -- What the evaluator's fold gives: the locals at the end of the loop,
      -- or the value to return.
      let result (ρ : String) : String :=
        if info.returns.isSome then
          s!"(tolean.TypeScript.Proof.retResult {encR} {getRet} {getS} (fun s ρ => {upd "s" "ρ"}) {ρ} {runLoop ρ})"
        else s!"(.normal {upd (runLoop ρ) ρ})"
      let loopLemma := (if info.returns.isSome then "runFold_forInRet"
        else if info.breaks then "runFold_forIn" else "runFold_foldl") ++
        (if restricted then "_on" else "")
      let loopArgs := if info.returns.isSome then s!"{encX} {encR} {getRet} {getS} {init}" else encX
      let initProof := if info.returns.isSome then " (fun _ => ⟨rfl, rfl⟩)" else ""
      let stepNames := if info.returns.isSome then
          ["tolean.TypeScript.Proof.retOutcome", "ForInStep.value"]
        else if info.breaks then ["tolean.TypeScript.Proof.stepOutcome", "ForInStep.value"] else []
      if info.returns.isSome then
        returnsLoop := true
      let depth := if closures.isEmpty then callDepth m bodyStmt else callDepth m syntaxBody + closures.length
      let fuel := if depth == 0 then "fuel" else s!"(fuel + {depth})"
      -- A body with calls looks the functions up in the output, so the lemma
      -- is about the output's functions.
      let hfs := if depth == 0 then "" else s!" (hfs : fs = {outputFs})"
      let substHfs := if depth == 0 then "" else "    subst hfs\n"
      let hfsName := if depth == 0 then [] else declsNames
      -- `List (Option Int)`, with the parentheses that an element type needs.
      let itemsTy := (tolean.IR.Ty.list info.elem).print names
      let hypNames := (List.range (coded.length + closures.length)).map (s!"h{·}")
      -- `obtain h0 := hI` would lose the name, so one hypothesis gets a `have`.
      let allHypNames := hypNames ++ ownNames
      let bindHyps := if allHypNames.length == 1 then s!"have {allHypNames.head!} := hI"
        else "obtain ⟨" ++ ", ".intercalate allHypNames ++ "⟩ := hI"
      let bindHyps := (if restricted then "obtain ⟨hI, hkeys⟩ := hI\n    " else "") ++ bindHyps
      let generalize (ρ : String) (which : List (String × String × String)) : String :=
        String.join (which.zipIdx.map fun ((n, _, dec), i) =>
          s!"    generalize {dec} ({ρ}.lookup {str n}) = v{i} at h{i}{if ownNames.isEmpty then "" else " " ++ " ".intercalate ownNames}{if restricted then " hkeys" else ""} ⊢\n")
      let stateCoded := coded.take count
      let destruct := if count ≤ 1 then "" else
        s!"    obtain ⟨{", ".intercalate ((List.range count).map (s!"s{·}"))}⟩ := s\n"
      let closureLemmas := if closures.isEmpty then [] else ["tolean.TypeScript.Proof.lookup_ite"]
      -- A child loop's lemma already quantifies over its incoming environment.
      -- Apply it explicitly to expose the invariant for the updated state,
      -- which the simplifier's conditional rewriting cannot always discharge.
      -- The evaluator expression does not mention codecs, so supply those too.
      let children := loopsOf body
      let instantiatedLoops := (loopsOf outBody).zipIdx.filterMap fun ((_, _, _, child, _), i) =>
        if children.any (fun (_, _, _, c, _) => c.span == child.span) then
          some ("(" ++ " ".intercalate (r.cert s!"{name}_loop{i + 1}" :: r.codecs.map (·.2)) ++ ")")
        else none
      let simpSet := ", ".intercalate (hfsName ++ stepNames ++ closureLemmas ++ envLemmas ++ lemmaNames.toList ++ codecLemmas ++
        loopLemmas.toList ++ instantiatedLoops ++ defs ++ ownNames) ++
        (if outerOwners.isEmpty then "" else
          ", tolean.TypeScript.Proof.decRecord_encRecord, Option.isSome_iff_ne_none")
      let bodyCalleeKeys := calleeReadKeys (body.calls ·)
      let simpSet := simpSet ++ if body.anyOp dynamicRecordOp || !bodyCalleeKeys.isEmpty then
        ", tolean.TypeScript.Eval.encRecord, tolean.TypeScript.JSRecord.hasOwn, tolean.TypeScript.Eval.getKey_encRecord_of_own, tolean.TypeScript.Eval.recordOwn_encRecord, Option.getD" ++
          safeKeyLemmas (recordBodyReadKeys body ++ bodyCalleeKeys).eraseDups
        else ""
      let trustedBody := fileTrusted
      let simpSet := simpSet ++ if trustedBody then ", Function.comp_def" ++ trustedSimpSet else ""
      let childRewrites := String.join (instantiatedLoops.map fun lemma =>
        s!"    all_goals (try rw [{lemma}])\n") ++
        (if instantiatedLoops.isEmpty then "" else
          s!"    all_goals link_tac [{simpSet}, {", ".intercalate hypNames}]\n")
      let childSimpSet := ", ".intercalate
        (hfsName ++ stepNames ++ closureLemmas ++ envLemmas ++ lemmaNames.toList ++
          codecLemmas ++ defs ++ hypNames)
      -- The values that one step sees: the element, the state, and the other
      -- locals, which the lemma generalizes to `v0`, `v1` and so on.
      let stateVars := if count ≤ 1 then ["s"].zip info.stateTypes
        else (List.range count).map (s!"s{·}") |>.zip info.stateTypes
      let loopVars := ("x", info.elem) :: stateVars ++ vars.zipIdx.map fun ((_, t), i) => (s!"v{i}", t)
      let childSteps := if instantiatedLoops.isEmpty then "" else
        s!"    {casesOn typeDecls loopVars}loop_prepare [{childSimpSet}]\n" ++
        loopSteps "    " childSimpSet instantiatedLoops
      let rewrites := if !restricted || conditionalLemmas.isEmpty then "" else
        "    all_goals repeat' first\n" ++ String.join (conditionalLemmas.map fun lemma =>
          s!"      | rw [{lemma}]\n")
      loopLemmas := loopLemmas.push (r.cert lemmaName)
      if restricted then conditionalLemmas := conditionalLemmas ++ [r.cert lemmaName]
      thms := thms.push <|
        -- A loop that calls a local function keeps the function in its
        -- invariant. The step proof for one such loop in the corpus
        -- (localFunctionStateValue) needs between 250000 and 300000
        -- heartbeats, more than the default (#438).
        (if closures.isEmpty then "" else "set_option maxHeartbeats 400000 in\n") ++
        s!"theorem {lemmaName} {functionGeneric} (fs : List (tolean.DeclRef × List String × tolean.TypeScript.IR.Body)){hfs}\n" ++
        s!"    (fuel : Nat) (items : {itemsTy}) (ρ : Env {nv}) (hI : {inv "ρ"}) :\n" ++
        s!"    tolean.TypeScript.IR.Body.runFold fs {fuel} {list (stateNames.map str)} {str element}\n" ++
        s!"      ({term body}) ρ (List.map {encX} items) =\n" ++
        s!"      some {result "ρ"} := by\n" ++
        s!"  refine tolean.TypeScript.Proof.{loopLemma} fs {fuel} _ {str element} _ {loopArgs} (fun s ρ => {upd "s" "ρ"})\n" ++
        s!"    (fun ρ => {decState "ρ"}) (fun ρ => {stepFn "ρ"}) (fun ρ => {inv "ρ"}){initProof}" ++
        (if restricted then " items ?_ ?_ ρ hI\n" else " ?_ ?_ items ρ hI\n") ++
        s!"  · intro ρ s x hI{if restricted then " hx" else ""}\n" ++
        substHfs ++
        s!"    {bindHyps}\n    try simp only []\n" ++
        generalize "ρ" coded ++ destruct ++
        (if body.anyOp dynamicRecordOp || !bodyCalleeKeys.isEmpty then "    try clear hI\n" else "") ++
        (if restricted then "    have hs := hkeys x hx\n" else "") ++
        childSteps ++
        s!"    {if instantiatedLoops.isEmpty then casesOn typeDecls loopVars else "all_goals "}link_tac [{simpSet}, {", ".intercalate hypNames}{if restricted then ", hs" else ""}]\n" ++
        (if body.anyOp dynamicRecordOp || !bodyCalleeKeys.isEmpty then
          s!"    all_goals (try (split_record <;> simp_all [{simpSet}]))\n" else "") ++
        (if trustedBody then trustedFinish "    " simpSet ++ "\n" else "") ++
        childRewrites ++
        (if !restricted || literalMaps.isEmpty then "" else
          s!"    all_goals (try simp only [{", ".intercalate literalMaps}, ← List.map_append])\n") ++
        rewrites ++
        (if restricted then s!"    all_goals (try simp_all [{simpSet}, hs])\n" ++
          s!"    all_goals (try link_tac [{simpSet}, hs, {", ".intercalate hypNames}])\n" ++
          "    all_goals first | assumption | rfl | (intros; rfl)\n" else "") ++
        s!"  · intro ρ hI\n" ++
        s!"    {bindHyps}\n    try simp only []\n" ++
        generalize "ρ" stateCoded ++
        -- With no locals in the state, the goal is `ρ = ρ`, which the step
        -- before may already close.
        s!"    all_goals simp [{", ".intercalate ((List.range count).map fun i => s!"Env.set_of_lookup _ _ _ h{i}")}]"
      if independentElement && count > 0 then
        let untypedName := s!"{lemmaName}_untyped"
        if r.idents.contains untypedName then
          throw s!"{file}: reserved certificate lemma name {untypedName}"
        let foldMapLemma := r.cert "foldl_map_encoded"
        unless lemmaNames.contains foldMapLemma do
          -- The interpreter folds encoded elements, but the translation folds
          -- source values. A step that ignores each element preserves the fold.
          encs := encs.push <|
            s!"theorem {foldMapLemma} \{α β σ : Type} (encode : α → β) (f : σ → α → σ) " ++
            s!"(g : σ → β → σ) (h : ∀ s x, g s (encode x) = f s x) (init : σ) (xs : List α) :\n" ++
            s!"    List.foldl g init (List.map encode xs) = List.foldl f init xs := by\n" ++
            "  induction xs generalizing init with\n" ++
            "  | nil => rfl\n" ++
            "  | cons x xs ih => simp only [List.map_cons, List.foldl_cons, h, ih]"
          lemmaNames := lemmaNames.push foldMapLemma
        let untypedCoded := coded.take count
        let untypedHypNames := (List.range count).map (s!"h{·}")
        let untypedBindHyps := if count == 1 then "have h0 := hI"
          else "obtain ⟨" ++ ", ".intercalate untypedHypNames ++ "⟩ := hI"
        let untypedInv (ρ : String) :=
          " ∧ ".intercalate (untypedCoded.map fun (n, e, dec) =>
            s!"{ρ}.lookup {str n} = some ({e} ({dec} ({ρ}.lookup {str n})))")
        let untypedStep (_ρ : String) :=
          s!"(fun ({IR.tuple stateNames} : {IR.foldState names info}) ({tolean.IR.identName element} : Val {nv}) => (\n" ++
            "\n".intercalate stepLines ++ s!" : {stepTy}))"
        let untypedRun (ρ : String) :=
          s!"(List.foldl {untypedStep ρ} {decState ρ} items)"
        let untypedResult (ρ : String) :=
          s!"(.normal {upd (untypedRun ρ) ρ})"
        let untypedSimpSet := ", ".intercalate
          (envLemmas ++ lemmaNames.toList ++ untypedHypNames)
        loopLemmas := loopLemmas.push (r.cert untypedName)
        thms := thms.push <|
          s!"theorem {untypedName} {generic} (fs : List (tolean.DeclRef × List String × tolean.TypeScript.IR.Body))\n" ++
          s!"    (fuel : Nat) (items : List (Val {nv})) (ρ : Env {nv}) (hI : {untypedInv "ρ"}) :\n" ++
          s!"    tolean.TypeScript.IR.Body.runFold fs {fuel} {list (stateNames.map str)} {str element}\n" ++
          s!"      ({term body}) ρ items = some {untypedResult "ρ"} := by\n" ++
          s!"  suffices h : tolean.TypeScript.IR.Body.runFold fs {fuel} {list (stateNames.map str)} {str element}\n" ++
          s!"      ({term body}) ρ (List.map id items) = some {untypedResult "ρ"} by\n" ++
          "    simpa only [List.map_id] using h\n" ++
          s!"  refine tolean.TypeScript.Proof.runFold_foldl fs {fuel} _ {str element} _ id\n" ++
          s!"      (fun s ρ => {upd "s" "ρ"}) (fun ρ => {decState "ρ"}) (fun ρ => {untypedStep "ρ"})\n" ++
          s!"    (fun ρ => {untypedInv "ρ"}) ?_ ?_ items ρ hI\n" ++
          s!"  · intro ρ s x hI\n" ++
          s!"    {untypedBindHyps}\n    try simp only []\n" ++
          generalize "ρ" untypedCoded ++ destruct ++
          s!"    {casesOn typeDecls stateVars}link_tac [{untypedSimpSet}, {", ".intercalate untypedHypNames}]\n" ++
          s!"  · intro ρ hI\n" ++
          s!"    {untypedBindHyps}\n    try simp only []\n" ++
          generalize "ρ" untypedCoded ++
          s!"    all_goals simp [{", ".intercalate ((List.range count).map fun i => s!"Env.set_of_lookup _ _ _ h{i}")}]"
    -- A direct forwarding call applies the callee's conditions to its actual
    -- arguments. Lambda binding avoids capturing names in those arguments.
    for callee in ((stmtsOf syntaxBody).flatMap stmtCalls).eraseDups do
      let (formals, conditions) := (functionConditions.lookup callee).getD ([], [])
      if conditions.isEmpty then continue
      let calls := bodyConditionCalls callee outBody
      let sourceCount := (((stmtsOf syntaxBody).flatMap stmtCalls).filter (· == callee)).length -
        (callbackCalls.filter (· == callee)).length
      unless calls.length == sourceCount do
        if hasTaggedConditionScope outBody then
          throw s!"{file}: a call with number-sort preconditions in unsupported tagged narrowing scope in {name}"
        throw s!"{file}: a call with number-sort preconditions inside a callback or unsupported scope in {name}"
      for (guards, actuals) in calls do
        unless actuals.length == formals.length do
          throw s!"{file}: missing argument for the sort precondition in {name}"
        unless guards.all (fun (n, _, _) => outParams.any (fun (p, _) => p == n)) &&
            (actuals.zip formals).all (fun (e, _, ty) =>
            (sortInputNames e).all (fun n => outParams.any (fun (p, _) => p == n)) &&
            (!(ty matches .list _) || (sortInputShape e && !(sortInputNames e).isEmpty))) do
          throw s!"{file}: a sort precondition needs arguments reachable from parameters in {name}"
        for (_, ty) in formals do
          let .list elem := ty | continue
          let some enc := encoderOf r elem | continue
          literalMaps := literalMaps ++ [s!"← List.map_singleton (f := {enc})",
            s!"← List.map_cons (f := {enc})", s!"← List.map_nil (f := {enc})"]
        for condition in conditions do
          let hname := s!"{name}_sort_precondition{obligations.length}"
          if r.idents.contains hname then
            throw s!"{file}: reserved certificate hypothesis name {hname}"
          let binders := " ".intercalate (formals.map fun (p, t) => s!"({tolean.IR.identName p} : {t.print names})")
          let arguments := " ".intercalate (actuals.map fun e => s!"({e.print names})")
          let applied := guardCondition r guards s!"((fun {binders} => {condition}) {arguments})"
          obligations := obligations ++ [(hname, applied)]
          inputConditions := inputConditions ++ [applied]
    functionConditions := (name, (outParams, inputConditions)) :: functionConditions
    -- The encoders follow the types of the output, which the translator has
    -- already worked out from the source's types.
    let (resultType, retainsError) := match outRet with
      | .except (.ext .error) result => (result, true)
      | t => (t, false)
    let some valueEnc := encoderOf r resultType | throw s!"{file}: cannot encode the result of {name}"
    let retEnc := if retainsError then
        let ok := r.full "Except.ok"
        let error := r.full "Except.error"
        s!"(fun result => match result with | {ok} value => {ok} ({valueEnc} value) | " ++
          s!"{error} error => {error} ({r.full "tolean.TypeScript.IR.errorVal"} (N := {nv}) error))"
      else valueEnc
    let args ← outParams.mapM fun (p, t) => do
      let some e := encoderOf r t | throw s!"{file}: cannot encode the parameter {p}"
      return s!"({e} {tolean.IR.identName p})"
    let binders := " ".intercalate (outParams.map fun (p, t) => s!"({tolean.IR.identName p} : {t.print names})") ++
      String.join (obligations.map fun (n, p) => s!" ({tolean.IR.identName n} : {p})")
    let call := " ".intercalate ((r.full s!"{transNs}.{name}" ++ callN) :: params.map (tolean.IR.identName ·.name))
    let retNames := if returnsLoop then
      ["tolean.TypeScript.Proof.retResult", "tolean.TypeScript.Proof.retResult_pair"] else []
    let resultCarrierNames := if returnsLoop then
      ["tolean.Runtime.LoopResult.runOption", "tolean.Runtime.LoopResult.runPair",
        "tolean.Runtime.LoopResult.run", "tolean.Runtime.LoopResult.ofParts"] else []
    let simpSet := ", ".intercalate
      (declsNames ++ retNames ++ resultCarrierNames ++ envLemmas ++ lemmaNames.toList ++ codecLemmas ++
        loopLemmas.toList ++ defs ++ obligations.map (·.1))
    let some_ := r.write "some" "Option.some"
    -- A read of a key with a safe literal prefix succeeds, so only the
    -- other reads need the success premise.
    let dynamicLookup := (recordBodyReadKeys outBody).any (fun key => !safeKey key) ||
      recordConditionalFunctions.any (fun callee => outBody.calls ⟨own, callee⟩)
    if unguardedRecordBody [] [] outBody &&
        (outRet.refs ++ outParams.flatMap (fun p => p.2.refs) ++ outBody.refs).contains IR.dictionaryRef then
      let note := if (recordBodyGuards outBody).isEmpty then "" else
        "; an outer guard covers a body only while the record and key stay unchanged"
      throw s!"{file}: an unguarded Record<string, V> read can find an inherited Object.prototype property such as toString: use a Map, guard the read with Object.hasOwn(record, key), or mark the type alias /** @tolean trusted */ when its keys are own keys only{note}"
    if dynamicLookup then recordConditionalFunctions := name :: recordConditionalFunctions
    let successName := name ++ "_record_success"
    let runName := r.full (if retainsError then "tolean.TypeScript.IR.callIn" else "tolean.TypeScript.IR.runIn")
    if dynamicLookup && r.idents.contains successName then
      throw s!"{file}: reserved certificate hypothesis name {successName}"
    let successBinder := if dynamicLookup then
      s!" ({successName} : ({runName} (N := {nv}) {outputFs} ⟨{str own}, {str name}⟩ {list args}).isSome = true)"
      else ""
    let binders := binders ++ successBinder
    let allRefs := outRet.refs ++ outParams.flatMap (fun p => p.2.refs) ++ outBody.refs
    -- Without duplicates: a key shared down a call graph would otherwise
    -- be counted once per path to it.
    let readKeys := (recordBodyReadKeys outBody ++ calleeReadKeys (outBody.calls ·)).eraseDups
    functionReadKeys := (name, readKeys) :: functionReadKeys
    -- A trusted Record is an object without a prototype in the spec, so its
    -- reads need no premise. The theorem names the assumption instead.
    let hasTrusted := allRefs.contains IR.trustedDictionaryRef
    let hasDictionary := dynamicLookup || hasTrusted || allRefs.contains IR.dictionaryRef ||
      readKeys.any safeKey
    let recordSimpSet := if dynamicLookup then
      ", tolean.TypeScript.Eval.getKey_encRecord_join_of_own, tolean.TypeScript.Eval.getKey_encRecord_join_of_get, tolean.TypeScript.Eval.getKey_encRecord_of_get, tolean.TypeScript.Eval.getKey_encRecord_of_own, tolean.TypeScript.Eval.recordOwn_encRecord_none, tolean.TypeScript.Eval.recordOwn_encRecord"
      else
      ", tolean.TypeScript.Eval.getKey_encRecord_of_own, tolean.TypeScript.Eval.recordOwn_encRecord"
    let hasUntrusted := dynamicLookup || allRefs.contains IR.dictionaryRef
    let safeKeys := safeKeyLemmas readKeys
    let safeOnly := !dynamicLookup && !safeKeys.isEmpty
    let simpSet := simpSet ++ if hasTrusted && !hasUntrusted then
      -- Only trusted Records: each read is the record's own lookup, so the
      -- proof keeps `JSRecord.get?` folded and reasons about its result.
      ", Function.comp_def" ++ trustedSimpSet
      else if hasDictionary then
      ", tolean.TypeScript.Eval.encRecord, tolean.TypeScript.Eval.decRecord, Function.comp_def, tolean.TypeScript.JSRecord.hasOwn" ++
        (if dynamicLookup || safeOnly then ", Option.getD" else ", tolean.TypeScript.JSRecord.get?, List.find?_map, Function.comp_def, tolean.TypeScript.Eval.encUndef") ++ recordSimpSet ++ safeKeys
        ++ (if hasTrusted then trustedSimpSet else "") ++
        ", Option.isSome_iff_ne_none"
      else ""
    let rfl := r.full "rfl"
    let sourceCall := if !deps.isEmpty then
        s!"{r.eval (if retainsError then "callIn" else "runIn")} (N := {nv}) {r.cert "programs"} ⟨{str own}, {str name}⟩"
      else if retainsError then
        s!"{r.eval "callIn"} (N := {nv}) [(\"\", {r.cert "program"})] ⟨\"\", {str name}⟩"
      else s!"{r.eval "run"} (N := {nv}) {r.cert "program"} {str name}"
    let soundName := r.full (if !deps.isEmpty then
        (if retainsError then "tolean.TypeScript.Proof.files_sound_call" else "tolean.TypeScript.Proof.files_sound")
      else if retainsError then "tolean.TypeScript.Proof.decls_sound_call"
      else "tolean.TypeScript.Proof.decls_sound")
    let soundArgs := if deps.isEmpty then
        s!"{rfl} {rfl} {rfl} {r.cert "program_translated"} {str name} _ 64 _"
      else s!"{r.cert "program_translated"} (by decide +kernel) ⟨{str own}, {str name}⟩ _ 64 _"
    let conditionRewrites := if conditionalLemmas.isEmpty then "" else
      "\n  all_goals repeat' first\n" ++ String.join (conditionalLemmas.map fun lemma =>
        s!"    | rw [{lemma}]\n") ++
      s!"  callback_calls [{simpSet}]\n  all_goals (try simp_all [{simpSet}])\n  all_goals first | assumption | rfl | (intros; first | rfl | simp_all)" ++
      -- `simp_all` states a `find` that found nothing as a fact about every
      -- element, so the goal's `List.find?` needs that fact turned back.
      " | (rename_i h; rw [List.find?_eq_none.mpr (fun x hx => by simp [h x hx])]; rfl)"
      -- A `find` that found an element gives the witness of an `∃`.
      ++ " | find_witness"
    let functionLoopLemmas := loopLemmas.toList.drop functionLoopLemmasStart
    let functionPostLoopLemmas := functionLoopLemmas
    let stagedSimpSet := ", ".intercalate
      (declsNames ++ ["tolean.TypeScript.Proof.retResult",
        "tolean.Runtime.LoopResult.runOption", "tolean.Runtime.LoopResult.runPair"] ++
        envLemmas ++ lemmaNames.toList ++ codecLemmas ++ defs ++ obligations.map (·.1))
    let topLoops := (loopsOf outBody).zipIdx.filterMap fun ((_, _, _, info, _), i) =>
      if (parentLoopOf info.span).isNone then
        some ("(" ++ " ".intercalate (r.cert s!"{name}_loop{i + 1}" :: r.codecs.map (·.2)) ++ ")")
      else none
    let stagedLoops := if !returnsLoop then "" else
      s!"  {casesOn typeDecls outParams}loop_prepare [{stagedSimpSet}]\n" ++
      loopSteps "  " stagedSimpSet topLoops
    let loopRewrites := String.join (functionPostLoopLemmas.map fun lemma =>
      s!"\n  all_goals (try rw [{lemma}])\n  all_goals (try simp_all [{simpSet}])")
    let loopRewrites := if functionLoopLemmas.isEmpty then "" else
      loopRewrites ++
      s!"\n  all_goals first | assumption | rfl | (intros; first | rfl | (try simp_all [{simpSet}]))" ++
      -- A `find` that found an element gives the witness of an `∃`.
      "\n  all_goals (try find_witness)"
    thms := thms.push <|
      (if hasTrusted then
        s!"/-- This link {", ".intercalate (trustedNames.map Translate.trustNote)}. -/\n"
      else if dynamicLookup then
        "/-- This link assumes that the IR run returns a result. -/\n"
        else "") ++
      s!"theorem {name}_link {functionGeneric} {binders} :\n" ++
      s!"    {runName} (N := {nv}) {outputFs} ⟨{str own}, {str name}⟩ {list args} =\n" ++
      s!"      {some_} ({retEnc} ({call})) := by\n" ++
      stagedLoops ++
      (if dynamicLookup then s!"  revert {successName}\n" else "") ++
      s!"  {if returnsLoop then "all_goals " else casesOn typeDecls outParams}link_tac [{simpSet}]" ++
      (if hasDictionary then
        "\n  all_goals (try simp_all [List.find?_isSome, beq_iff_eq, tolean.TypeScript.Eval.recordFind_isSome_of_mem, tolean.TypeScript.Eval.findMap_snd_getD_of_some, tolean.TypeScript.Eval.recordFind_num_ne_null, tolean.TypeScript.Eval.recordFind_num_ne_undefined, tolean.TypeScript.Eval.recordFind_num_ne_null_of_found, tolean.TypeScript.Eval.recordFind_num_ne_undefined_of_found, tolean.TypeScript.Eval.getKey_encRecord_of_success, tolean.TypeScript.Eval.getKey_encRecord_of_own, tolean.TypeScript.Eval.getKey_encRecord_join_of_own, tolean.TypeScript.Eval.getKey_encRecord_join_of_get, tolean.TypeScript.Eval.getKey_encRecord_of_get, tolean.TypeScript.Eval.recordOwn_encRecord_none, tolean.TypeScript.Eval.encUndef_join])" ++
        "\n  all_goals (try simp_all)" ++
        -- A trusted read that is present: name its value, which the
        -- remaining goal then reads.
        (if hasTrusted then
          "\n  all_goals (try (obtain ⟨_, _⟩ := Option.ne_none_iff_exists'.mp ‹_ ≠ none›; simp_all [encUndef]))"
          else "") ++
        "\n  all_goals (try first | assumption | rfl | contradiction)" ++
        -- A safe-prefix read passed to a call leaves a match on the read's
        -- value: split on the record lookup.
        (if safeOnly then
          s!"\n  all_goals (try (repeat' (split_record <;> simp_all [{simpSet}, tolean.TypeScript.Eval.encUndef])))"
          else "")
        else "") ++
      (if literalMaps.isEmpty then "" else
        s!"\n  all_goals (try simp only [{", ".intercalate literalMaps}, ← List.map_append])\n" ++
        s!"  all_goals (try simp_all [{simpSet}, -List.map_cons, -List.map_nil, -List.map_map, ← List.map_append])") ++
      conditionRewrites ++
      loopRewrites ++
      -- After a loop that a `return` can end, the evaluator matches on the
      -- loop's outcome, which is itself a match on the value to return. Once
      -- that match is split, the arms for a `break` or a `continue` close, and
      -- the arm for the end of the loop reads the locals from its state.
      -- `link_eqs` relates the loop's result to the printed loop's, whose
      -- `match`es have other auxiliary functions.
      -- Split again when a hypothesis still matches on that result. Its
      -- scrutinee can agree by unfolding without matching syntactically.
      (if returnsLoop then
        "\n  all_goals repeat' (split at * <;> (subst_vars; link_eqs; simp_all [List.lookup]))\n" ++
        "  all_goals (subst_vars; link_eqs; try simp_all [List.lookup])" ++
        loopRewrites else "")
    thms := thms.push <|
      s!"theorem {name}_cert {functionGeneric} {binders} :\n" ++
      s!"    {sourceCall} {list args} = {some_} ({retEnc} ({call})) :=\n" ++
      s!"  {soundName} {soundArgs}\n" ++
      s!"    ({" ".intercalate ([r.cert s!"{name}_link"] ++ r.codecs.map (·.2) ++ params.map (tolean.IR.identName ·.name) ++ obligations.map (·.1) ++
        (if dynamicLookup then [successName] else []))})"
  let inlineField (files : List String) : String :=
    if files.isEmpty then "" else s!", inlineFiles := {list (files.map str)}"
  let ownInline := ((Translate.importedFiles own m).filterMap fun f =>
    (closure.find? (·.dep.file == f)).map fun c => f :: c.translated.imports).flatten
  let importedBlocks := closure.zipIdx.flatMap fun (c, i) =>
    let n := i + 1
    [s!"/-- {c.dep.file}, a file that {file} imports from, as the parser read it. -/",
      s!"def importedProgram{n} : tolean.TypeScript.Syntax.Module :=\n  {module c.module}",
      "",
      s!"def importedSourceLines{n} : List (List Char) := [\n  " ++
        ",\n  ".intercalate ((c.dep.source.splitOn "\n").map fun line => s!"chars!{str line}") ++ "]",
      "",
      s!"def importedSourceChars{n} : List Char := tolean.TypeScript.Syntax.joinLines importedSourceLines{n}",
      "",
      s!"theorem importedProgram{n}_parsed : tolean.TypeScript.Syntax.parseChars importedSourceChars{n} .{target.name.toLower} = Except.ok importedProgram{n} :=",
      "  tolean.TypeScript.Syntax.parseChars_eq_of_parsesTo (by decide +kernel)",
      "",
      s!"/-- The Tolean IR, as the translator gives it for {c.dep.file}. -/",
      s!"def importedDecls{n} : List tolean.TypeScript.IR.Decl :=\n  {term c.decls}",
      ""]
  let fileStart (c : DependencyTranslation) (n : Nat) : String :=
    s!"\{ file := {str c.dep.file}, module := importedProgram{n},\n" ++
    s!"    start := \{ file := {str c.dep.file}, target := .{target.name.toLower}, src := #[], lineStarts := #[], " ++
    s!"fuel := 4 * importedSourceChars{n}.length + 4{inlineField c.inlineFiles} },\n" ++
    s!"    usesNumber := {c.translated.exports.usesNumber}, numberVar := {str c.translated.exports.numberVar} }"
  let translatedBlock := if deps.isEmpty then [
      "/-- The translator gives `decls` for the program: the kernel runs it and",
      "compares the trees. With a `link` theorem for each function, the theorems",
      "below then trust neither the translator nor the printer. -/",
      "theorem program_translated : tolean.TypeScript.Proof.translatesTo program start decls = true := by",
      "  decide +kernel",
      ""]
    else [
      "/-- The files of the program, each after the files that it imports from, as",
      "the project translates them. -/",
      "def files : List tolean.TypeScript.Proof.FileStart := [\n  " ++
        ",\n  ".intercalate (closure.zipIdx.map (fun (c, i) => fileStart c (i + 1)) ++
          [s!"\{ file := {str own}, module := program, start := start,\n" ++
            s!"    usesNumber := {names.generic}, numberVar := {str nv} }"]) ++ "]",
      "",
      "/-- The program that the theorems run: the file and every file that it",
      "imports from, directly or through other files. -/",
      "def programs : tolean.TypeScript.Eval.Program := [" ++
        ", ".intercalate (closure.zipIdx.map (fun (c, i) => s!"({str c.dep.file}, importedProgram{i + 1})") ++
          [s!"({str own}, program)"]) ++ "]",
      "",
      "/-- The translator gives the IR of each file of the program, each from the",
      "export tables of the files before it: the kernel runs it and compares the",
      "trees. The theorems below then trust neither the translator nor the printer,",
      "for this file and for each function of another file that it calls. -/",
      "theorem program_translated : tolean.TypeScript.Proof.translatesFiles files [] [" ++
        ", ".intercalate (closure.zipIdx.map (fun (c, i) => s!"({str c.dep.file}, importedDecls{i + 1})") ++
          [s!"({str own}, decls)"]) ++ "] = true := by",
      "  decide +kernel",
      ""]
  return "\n".intercalate ([
    s!"-- Certificate written by tolean for {file}. Do not edit.",
    "import tolean.TypeScript.Spec.Lemmas.Eval",
    "import tolean.TypeScript.Syntax.Parser",
    "import tolean.TypeScript.Proof.Link",
    s!"import {leanModule}"] ++
    ((proofModules.map (s!"import {·.toName}")).eraseDups) ++ [
    "",
    s!"namespace {certNs}",
    "",
    "open tolean.TypeScript tolean.TypeScript.Eval tolean.TypeScript.Syntax",
    "",
    "-- The proofs pass the same lemmas everywhere, so some go unused.",
    "set_option linter.unusedSimpArgs false",
    "set_option linter.unusedVariables false",
    "-- Records and wide tuples unfold deeper than the default allows (#438).",
    "-- A sort obligation can contain a deeply nested comparator expression.",
    "set_option maxRecDepth 10000",
    ""] ++ importedBlocks ++ [
    (if hasClasses then "/-- The program after ordinary-class elaboration. -/"
      else "/-- The program, as the parser read it. -/"),
    s!"def program : tolean.TypeScript.Syntax.Module :=\n  {module m}" ++ (if hasClasses then
      s!"\n\n/-- The original syntax, before class elaboration. -/\ndef parsedProgram : tolean.TypeScript.Syntax.Module :=\n  {module parsed}"
      else ""),
    "",
    "/-- The source file, one line at a time. -/",
    s!"def sourceLines : List (List Char) := [\n  " ++
      ",\n  ".intercalate ((source.splitOn "\n").map fun line => s!"chars!{str line}") ++ "]",
    "",
    "def sourceChars : List Char := tolean.TypeScript.Syntax.joinLines sourceLines",
    "",
    "/-- The parser gives `program` for the source: the kernel runs the parser and",
    "compares the trees. So the theorems below are about the source file, and the",
    "printer that wrote `program` need not be trusted. -/",
    s!"theorem program_parsed : tolean.TypeScript.Syntax.parseChars sourceChars .{target.name.toLower} = Except.ok {if hasClasses then "parsedProgram" else "program"} :=",
    "  tolean.TypeScript.Syntax.parseChars_eq_of_parsesTo (by decide +kernel)" ++ (if hasClasses then
      "\n\n/-- The kernel checks the elaboration result structurally. This is not a\n" ++
      "semantic-preservation theorem for the original JavaScript program. -/\n" ++
      s!"theorem program_elaborated : tolean.TypeScript.Elaborate.runChars sourceChars .{target.name.toLower} parsedProgram = Except.ok program :=\n" ++
      "  tolean.TypeScript.Elaborate.runChars_eq_of_elaboratesTo (by\n" ++
      s!"    have hSource : (tolean.TypeScript.Elaborate.checkSource sourceChars .{target.name.toLower}).toBool = true := by decide +kernel\n" ++
      "    unfold tolean.TypeScript.Elaborate.elaboratesTo tolean.TypeScript.Elaborate.runChars\n" ++
      "    simp only [tolean.TypeScript.Elaborate.checkSource_eq_of_checked hSource]\n" ++
      "    cbv)"
      else ""),
    "",
    "/-- The Tolean IR, as the translator gives it for the program. -/",
    s!"def decls : List tolean.TypeScript.IR.Decl :=\n  {term decls}",
    "",
    "/-- The state that the translator starts from. The source text serves only in",
    "the message of a refusal, so the start leaves it out. -/",
    "def start : tolean.TypeScript.Translate.Ctx :=",
    s!"  \{ file := {str own}, target := .{target.name.toLower}, src := #[], lineStarts := #[], fuel := 4 * sourceChars.length + 4" ++
      inlineField ownInline ++
      (if trustedSpans.isEmpty then "" else
        -- The aliases that `/** @tolean trusted */` marks: the assumption is
        -- part of the translator's start, so the reader sees it here too.
        ",\n    trusted := [" ++ ", ".intercalate (trustedSpans.map fun (_, s) =>
          s!"⟨⟨{s.start.line}, {s.start.col}⟩, ⟨{s.stop.line}, {s.stop.col}⟩⟩") ++ "]") ++ " }",
    ""] ++ translatedBlock ++ encs.toList.map (· ++ "\n") ++ thms.toList.map (· ++ "\n") ++ [s!"end {certNs}", ""])

/-- The functions of `source` that get a certificate, and whether that is all
of them. -/
def certifiedFunctions (source : String) (target : Edition := .default) :
    Except String (List String × Bool × Bool) := do
  let parsed ← (parse source target).mapError (·.message)
  let hasClasses := parsed.decls.any fun | .classDecl _ => true | _ => false
  let m ← Elaborate.run source target parsed
  let all := m.decls.filterMap fun | .function _ _ n .. => some n | _ => none
  let fns := certifiable m
  return (fns, fns.length == all.length, hasClasses)

end tolean.TypeScript.Certify
