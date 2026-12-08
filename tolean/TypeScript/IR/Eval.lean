import tolean.TypeScript.IR
import tolean.TypeScript.Spec.Eval
import tolean.TypeScript.Spec.Error

/-!
The meaning of the Tolean IR with the TypeScript extension, as an evaluator
over the values of the interpreter in `Spec/Eval.lean`.

Each constructor of `IR.Expr` and `IR.Body` is one form of Lean code.
The evaluator gives it the value that the printed Lean computes, written as a
JavaScript value: an `Int` is `Val.int`, `none` is `Val.null`, `some v` is the
value of `v`, a list is `Val.list`, and a structure is `Val.obj` with its
fields in the declared order. A `let` adds a binding in front, as Lean's
shadowing does, and `let (x, y) := …` gives `x` and `y` their new values. An
operation that TypeScript adds, such as `JSNumber.add`, gets the values of its
arguments, and `ExprExt.apply` gives its value.

`translate_sound` in `Proof/Module.lean` proves one direction for every
program that the translator accepts: when this evaluator gives a value for a
call, the interpreter gives the same value. So this file is trusted to mean
what the printed Lean means, and to give a value where the printed Lean does.
A certificate checks that for its file (`Proof/Link.lean`), so a certified
file does not trust this evaluator.
-/
namespace tolean.TypeScript.IR

open tolean.TypeScript.Eval (Val Env Outcome)

/-- The immutable module values visible throughout one evaluation. Recursive
calls share this table, but local bindings remain in `Env`. -/
class Constants (N : Type) where
  values : List (DeclRef × Val N)

/-- Code without module constants keeps the existing evaluator interface. -/
instance (priority := low) emptyConstants : Constants N := ⟨[]⟩

variable {N : Type} [JSNumber N] [Constants N]

/-- The value in the interpreter of an error that a translated function
throws: the object of `new Error(m)`, or the `RangeError` of a built-in
operation. A certificate encodes the error of an `Except JSError R` with it. -/
@[simp] def errorVal : JSError → Val N
  | .mk m => .error (Eval.builtinError "Error") [("message", .str m)]
  | .rangeError => Eval.rangeError

/-- The case of an error's class in a lift: none for a built-in error, which
the case `error` holds, and the class's origin otherwise. -/
def liftKey (cls : DeclRef) : Option DeclRef :=
  if cls.file == "" then none else some cls

/-- What a lift with the cases `cases` gives for the error `v`, as the
printed `Decl.lift` maps it. The case of `v` maps to the case of the
caller that `cases` gives, which holds an error of that case's class with
the same fields. The case `error` holds a built-in error, which passes on
as it is. A lift without cases maps every built-in error to `error`. There
is no value for an error that no case maps, or for a map from a class to
`error` or back. -/
def liftError (cases : List tolean.IR.LiftCase) : Val N → Option (Val N)
  | .error cls fields =>
    if cases.isEmpty then
      if liftKey cls == none then some (.error cls fields) else none
    else do
      let c ← cases.find? (·.source == liftKey cls)
      match liftKey cls, c.target with
      | none, none => some (.error cls fields)
      | some _, some target => some (.error target fields)
      | _, _ => none
  | _ => none

/-- The functions of the output of `file`, by name: their parameters and their
body. -/
def functions (decls : List Decl) : List (String × List String × Body) :=
  decls.filterMap fun
    | .function name params _ body => some (name, params.map (·.1), body)
    | .struct .. | .alias .. | .enum .. | .tagged .. | .errors .. | .lift .. | .const .. => none

/-- The callable functions and their immutable module initializers. Constants
stay outside the callable list, but a program call retains their declarations
so it can initialize the global table before executing a body. -/
structure FunctionTable where
  functions : List (DeclRef × List String × Body)
  initializers : List (DeclRef × Expr) := []

instance : Coe FunctionTable (List (DeclRef × List String × Body)) :=
  ⟨FunctionTable.functions⟩

instance : Coe (List (DeclRef × List String × Body)) FunctionTable :=
  ⟨fun fs => ⟨fs, []⟩⟩

/-- Keep each file's functions and constant initializers under that file's
path. Coercion to a function list never includes a constant. -/
def functionsOf (program : List (String × List Decl)) : FunctionTable :=
  ⟨program.flatMap fun (file, decls) =>
    (functions decls).map fun (name, params, body) => (⟨file, name⟩, params, body),
   program.flatMap fun (file, decls) => decls.filterMap fun
    | .const name _ value => some (⟨file, name⟩, value)
    | _ => none⟩

/-- `=` on the values that the output compares: integers, booleans and
strings. -/
def eqVal : Val N → Val N → Option Bool
  | .int a, .int b => some (decide (a = b))
  | .bool a, .bool b => some (decide (a = b))
  | .str a, .str b => some (decide (a = b))
  | _, _ => none

def NumberOp.apply : NumberOp → N → N → Val N
  | .add, a, b => .num (JSNumber.add a b)
  | .sub, a, b => .num (JSNumber.sub a b)
  | .mul, a, b => .num (JSNumber.mul a b)
  | .div, a, b => .num (JSNumber.div a b)
  | .bitAnd, a, b => .num (JSNumber.bitAnd a b)
  | .bitOr, a, b => .num (JSNumber.bitOr a b)
  | .bitXor, a, b => .num (JSNumber.bitXor a b)
  | .shiftLeft, a, b => .num (JSNumber.shiftLeft a b)
  | .shiftRight, a, b => .num (JSNumber.shiftRight a b)
  | .unsignedShiftRight, a, b => .num (JSNumber.unsignedShiftRight a b)
  | .lt, a, b => .bool (JSNumber.lt a b)
  | .le, a, b => .bool (JSNumber.le a b)
  | .eq, a, b => .bool (JSNumber.eq a b)

def NumberConstant.value : NumberConstant → N
  | .nan => JSNumber.nan | .posInf => JSNumber.posInf | .negInf => JSNumber.negInf

def NumberTest.apply : NumberTest → N → Bool
  | .isSafeInteger, a => (JSNumber.toSafeInt a).isSome
  | .isNaN, a => JSNumber.isNaN a
  | .isFinite, a => JSNumber.isFinite a
  | .isInteger, a => JSNumber.isInteger a

def NumberFn.apply : NumberFn → N → N
  | .floor => JSNumber.floor | .ceil => JSNumber.ceil | .trunc => JSNumber.trunc
  | .round => JSNumber.round | .abs => JSNumber.abs | .bitNot => JSNumber.bitNot

def BigintOp.apply : BigintOp → Int → Int → Int
  | .bitAnd => JSBigInt.bitAnd | .bitOr => JSBigInt.bitOr | .bitXor => JSBigInt.bitXor
  | .shiftLeft => JSBigInt.shiftLeft | .shiftRight => JSBigInt.shiftRight

/-- The string that ToString gives for one operand of `a + b` on strings. -/
def StringPart.toStr : StringPart → Val N → Option JSString
  | .string, .str s => some s
  | .bigint, .int i => some (JSString.ofInt i)
  | .boolean, .bool b => some (JSString.ofBool b)
  | .number, .num n => some (JSNumber.toStr n)
  | _, _ => none

/-- A method of a string, on the string, the values of its arguments, and the
integer literal that each argument is, if it is one, as the spec's
`stringMethod` takes them. -/
def StringMethod.apply : StringMethod → JSString → List (Val N) → List (Option Int) → Option (Val N)
  | .startsWith, s, args, lits =>
    Eval.stringAndInt (fun p => .bool (s.startsWith p)) (fun p k => .bool (s.startsWithFrom p k)) args lits
  | .endsWith, s, args, lits =>
    Eval.stringAndInt (fun p => .bool (s.endsWith p)) (fun p k => .bool (s.endsWithAt p k)) args lits
  | .includes, s, args, lits =>
    Eval.stringAndInt (fun p => .bool (s.includes p)) (fun p k => .bool (s.includesFrom p k)) args lits
  | .indexOf, s, args, lits =>
    Eval.stringAndInt (fun p => .num (JSNumber.ofSafeInt (s.indexOf p)))
      (fun p k => .num (JSNumber.ofSafeInt (s.indexOfFrom p k))) args lits
  | .trim, s, args, _ => Eval.noArgs (.str s.trim) args
  | .trimStart, s, args, _ => Eval.noArgs (.str s.trimStart) args
  | .trimEnd, s, args, _ => Eval.noArgs (.str s.trimEnd) args
  | .split, s, args, lits =>
    Eval.stringAndInt (fun sep => .list ((s.split sep).map .str))
      (fun sep k => .list ((s.splitLimit sep k).map .str)) args lits
  | .at, s, args, lits => Eval.oneInt (Eval.stringAt s) args lits
  | .slice, s, args, lits => Eval.sliceArgs s args lits
  | .padStart, s, args, lits => Eval.padArgs s.padStart args lits
  | .padEnd, s, args, lits => Eval.padArgs s.padEnd args lits
  | .toUpperCase, s, args, _ => Eval.asciiCase s.toUpperAscii s args
  | .toLowerCase, s, args, _ => Eval.asciiCase s.toLowerAscii s args
  | .regexpReplace, s, args, _ => Eval.regexpReplace s args
  | .regexpReplaceAll, s, args, _ => Eval.regexpReplaceAll s args
  | .regexpMatch, s, args, _ => Eval.regexpMatch s args

/-- The elements of a list. -/
def listItems? : Val N → Option (List (Val N))
  | .list items => some items
  | _ => none

/-- Read a number index only when an optional array is present. -/
@[simp] def optionalNumberIndex : List (Val N) → Option (Val N)
  | [.null, _] | [.undefined, _] => some .undefined
  | [.list xs, .num i] => some (Eval.elementAt xs (JSNumber.toSafeInt i))
  | _ => none

/-- Read a literal index only when its optional array or tuple is present. -/
@[simp] def optionalLiteralIndex (k : Nat) : List (Val N) → Option (Val N)
  | [.null] | [.undefined] => some .undefined
  | [.list xs] => some (Eval.elementAt xs (some k))
  | _ => none

/-- Read a record key only when its optional receiver is present. -/
@[simp] def optionalRecordIndex : List (Val N) → Option (Val N)
  | [.null, _] | [.undefined, _] => some .undefined
  | [.obj fields, .str k] => Eval.getKey fields k
  | [.dict fields, .str k] => some (Eval.getOwnKey fields k)
  | _ => none

/-- An operation that TypeScript adds, on the values of its arguments. The
operation is matched before its arguments, so a proof about one operation
does not reduce the argument cases of every other one. -/
def ExprExt.apply : ExprExt → List (Val N) → Option (Val N)
  | op, args =>
    match op with
    | .number n => match args with
      | [] => some (.num (JSNumber.ofSafeInt n))
      | _ => none
    | .numberConstant c => match args with
      | [] => some (.num c.value)
      | _ => none
    | .numberNeg => match args with
      | [.num a] => some (.num (JSNumber.neg a))
      | _ => none
    | .numberOp op => match args with
      | [.num a, .num b] => some (op.apply a b)
      | _ => none
    | .numberNe => match args with
      | [.num a, .num b] => some (.bool !(JSNumber.eq a b))
      | _ => none
    | .numberTest test => match args with
      | [.num a] => some (.bool (test.apply a))
      | _ => none
    | .numberFn f => match args with
      | [.num a] => some (.num (f.apply a))
      | _ => none
    | .dateOfNumber => match args with
      | [.num t] => some (.date (JSDate.timeClip t))
      | _ => none
    | .dateMethod name => match args with
      | [.date t] => Eval.dateMethod name t []
      | _ => none
    | .dateUtc => (Eval.numbers? args).map fun xs => .num (JSDate.utc xs)
    | .dateParse time => match args with
      | [] => some (.num (JSDate.number time))
      | _ => none
    | .regexpLiteral r => match args with
      | [] => some (.regexp r)
      | _ => none
    | .regexpTest => match args with
      | [.regexp r, .str s] => if r.flags.stateful then none else some (.bool (r.test s))
      | _ => none
    | .regexpTestFresh => match args with
      | [.regexp r, .str s] => some (.bool (r.test s))
      | _ => none
    | .numberSameValue => match args with
      | [.num a, .num b] => some (.bool (JSNumber.sameValue a b))
      | _ => none
    | .numberOfInt => match args with
      | [.int i] => some (.num (JSNumber.ofInt i))
      | _ => none
    | .numberFold isMax =>
      (Eval.numbers? args).map fun xs =>
        .num (if isMax then JSNumber.maximum xs else JSNumber.minimum xs)
    | .bigintOp op => match args with
      | [.int a, .int b] => some (.int (op.apply a b))
      | _ => none
    | .bigintNot => match args with
      | [.int a] => some (.int (JSBigInt.bitNot a))
      | _ => none
    | .bigintPow k => match args with
      | [.int a] => some (.int (a ^ k))
      | _ => none
    | .errorName => match args with
      | [.error cls fields] => Eval.getErrorProp cls fields "name"
      | _ => none
    | .errorIsRange => match args with
      | [.error cls _] => some (.bool (cls == Eval.builtinError "RangeError"))
      | _ => none
    | .bigintPowInt => match args with
      | [.int a, .int b] => some (.int (a ^ b.toNat))
      | _ => none
    | .bigintOfNumber => match args with
      | [.num x] => some (.int ((JSNumber.toBigInt? x).getD 0))
      | _ => none
    | .bigintOfNumberFails => match args with
      | [.num x] => some (.bool (JSNumber.toBigInt? x).isNone)
      | _ => none
    | .dateISOString => match args with
      | [.date t] => some (.str (JSDate.toISOString ⟨t⟩))
      | _ => none
    | .dateInvalid => match args with
      | [.date t] => some (.bool (JSDate.isInvalid ⟨t⟩))
      | _ => none
    | .stringOrder le => match args with
      | [.str a, .str b] => some (.bool (if le then a.le b else a.lt b))
      | _ => none
    | .stringLength => match args with
      | [.str s] => some (.num (JSNumber.ofSafeInt s.length))
      | _ => none
    | .stringMethod method lits => match args with
      | .str s :: rest => method.apply s rest lits
      | _ => none
    | .stringAppend left right => match args with
      | [a, b] => do
        return .str ((← left.toStr a) ++ (← right.toStr b))
      | _ => none
    | .undefined | .nullishUndefined => match args with
      | [] => some .undefined
      | _ => none
    | .present | .nullishFlatten => match args with
      | [a] => some a
      | _ => none
    -- `a === undefined` and `a !== undefined`, as `IsStrictlyEqual` gives them.
    | .isUndefined => match args with
      | [a] => some (.bool (a matches .undefined))
      | _ => none
    | .isDefined => match args with
      | [a] => some (.bool !(a matches .undefined))
      | _ => none
    | .isNull => match args with
      | [a] => some (.bool (a matches .null))
      | _ => none
    | .isNullish => match args with
      | [a] => some (.bool ((a matches .null) || (a matches .undefined)))
      | _ => none
    -- `a?.f.g`, as the spec evaluates it.
    | .optField path _ => match args with
      | [.null] | [.undefined] => some .undefined
      | [.obj fields] => Eval.getPath fields path
      | _ => none
    -- `r[k]`, as the spec evaluates it: the property that the string `k` names.
    | .recordGet _ _ | .recordGetFlatten _ _ => match args with
      | [.obj fields, .str k] => Eval.getKey fields k
      | [.dict fields, .str k] => some (Eval.getOwnKey fields k)
      | _ => none
    | .recordKeys => match args with
      | [.obj fields] | [.dict fields] => some (Eval.recordProperties fields false)
      | _ => none
    | .recordEntries => match args with
      | [.obj fields] | [.dict fields] => some (Eval.recordProperties fields true)
      | _ => none
    | .recordHasOwn => match args with
      | [.obj fields, .str key] | [.dict fields, .str key] => some (.bool (Eval.recordOwn fields key))
      | _ => none
    | .optRecordGet _ _ _ | .optRecordGetFlatten _ _ _ => optionalRecordIndex args
    -- `x ∈ xs` and `List.any xs (JSNumber.sameValueZero x)`: whether an
    -- element is `x`, as `includes` compares them.
    | .includes | .includesNumber => match args with
      | [.list xs, x] => (Eval.includesVal x xs).map .bool
      | _ => none
    -- `xs.length`, `xs[k]?`, `JSNumber.elementAt? xs i` and `xs.at(k)`, as the
    -- spec reads them: `none` is `undefined`.
    | .length => match args with
      | [.list xs] => some (.num (JSNumber.ofSafeInt xs.length))
      | _ => none
    | .indexLit k => match args with
      | [.list xs] => some (Eval.elementAt xs (some k))
      | _ => none
    | .objectTuple keys => match args with
      | [.obj fields] => (keys.mapM (Eval.getProp fields)).map .list
      | _ => none
    | .optIndexLit k _ => optionalLiteralIndex k args
    | .indexNumber => match args with
      | [.list xs, .num i] => some (Eval.elementAt xs (JSNumber.toSafeInt i))
      | _ => none
    | .optIndexNumber => optionalNumberIndex args
    -- `JSNumber.countUp k b`: the values that the interpreter's counted loop
    -- visits. It has no value where `countUp?` gives none.
    | .countUp k => match args with
      | [.num b] => (JSNumber.countUp? k b).map fun xs => .list (xs.map .num)
      | _ => none
    | .at k => match args with
      | [.list xs] => some (Eval.atVal xs k)
      | _ => none
    | .slice start stop => match args with
      | [.list xs] => some (.list (Eval.sliceList xs start stop))
      | _ => none
    -- `at` and `slice` with an argument that is not a literal, as the spec
    -- reads its integer.
    | .atNumber => match args with
      | [.list xs, .num i] => some (Eval.atVal xs (JSNumber.toIndexInt i))
      | _ => none
    | .toIndexInt => match args with
      | [.num i] => some (.int (JSNumber.toIndexInt i))
      | _ => none
    | .sliceInt => match args with
      | [.list xs, .int a] => some (.list (JSNumber.sliceInt xs a none))
      | [.list xs, .int a, .int b] => some (.list (JSNumber.sliceInt xs a (some b)))
      | _ => none
    -- The operations of a `Map`, as the spec gives them.
    | .mapEmpty => match args with
      | [] => some (.map [])
      | _ => none
    | .mapGet => match args with
      | [.map entries, k] => (Eval.mapFind entries k).map (·.getD .undefined)
      | _ => none
    | .mapHas => match args with
      | [.map entries, k] => (Eval.mapFind entries k).map (.bool ·.isSome)
      | _ => none
    | .mapSize => match args with
      | [.map entries] => some (.num (JSNumber.ofSafeInt entries.length))
      | _ => none
    | .mapSet => match args with
      | [.map entries, k, v] => (Eval.mapSet entries k v).map .map
      | _ => none
    | .mapDelete => match args with
      | [.map entries, k] => (Eval.mapDelete entries k).map .map
      | _ => none
    -- The operations of a `Set`, as the spec gives them.
    | .setEmpty => match args with
      | [] => some (.set [])
      | _ => none
    | .setHas => match args with
      | [.set elems, x] => (Eval.setHas elems x).map .bool
      | _ => none
    | .setSize => match args with
      | [.set elems] => some (.num (JSNumber.ofSafeInt elems.length))
      | _ => none
    | .setAdd => match args with
      | [.set elems, x] => (Eval.setAdd elems x).map .set
      | _ => none
    | .setDelete => match args with
      | [.set elems, x] => (Eval.setDelete elems x).map .set
      | _ => none
    -- What a loop visits, as the spec's `iterValues` gives it: a JS entry is
    -- the array `[key, value]`, as a Lean pair is.
    | .setElems => match args with
      | [.set elems] => some (.list elems)
      | _ => none
    | .mapEntries => match args with
      | [.map entries] => some (.list (entries.map fun (k, v) => .list [k, v]))
      | _ => none
    -- What a loop visits in `xs.entries()`, as the spec's `evalIter` gives it.
    | .arrayEntries => match args with
      | [.list xs] => some (.list (Eval.entriesOf xs))
      | _ => none
    | .stringCodePoints => match args with
      | [.str s] => some (.list (s.codePoints.map .str))
      | _ => none
    | .jsonStringify => match args with
      | [v] => Eval.jsonStringify v
      | _ => none
    | .mapOfList => match args with
      | [.list items] => (Eval.mapOfItems items).map .map
      | _ => none
    | .setOfList => match args with
      | [.list items] => (Eval.setOfItems items).map .set
      | _ => none
    -- The elements of an array literal with a spread, in order.
    | .append => (args.mapM listItems?).map fun items => .list items.flatten
    -- `pure a` is the value of `a`, as the result of a function that does not
    -- throw this time.
    | .pure => match args with
      | [a] => some a
      | _ => none
    -- `JSError.mk m` is the object that `new Error(m)` makes.
    | .error => match args with
      | [.str m] => some (.error (Eval.builtinError "Error") [("message", .str m)])
      | _ => none
    -- `JSError.rangeError` is the `RangeError` of a built-in operation.
    | .rangeError => match args with
      | [] => some Eval.rangeError
      | _ => none
    | .closure params body => match args with
      | [] => some (.closure params body)
      | _ => none
    -- `Expr.eval` applies a function value, because it runs the output of
    -- the function's body.
    | .applyFn => none
    -- `Expr.eval` gives the value of an arrow function, from the variables
    -- in scope rather than from the values of its arguments.
    | .lam .. => none
    -- `Thrown.«C» m a b` is the object that `new C(m, a, b)` makes: the
    -- message, then the fields.
    | .errorCase _ cls fields => match args with
      | .str m :: rest =>
        if fields.length == rest.length + 1 then
          some (.error cls ((fields.zip (.str m :: rest)).filterMap fun (f, a) => f.map (·, a)))
        else none
      | _ => none

/-- The tag of `v`, a value of a tagged union: the string in its tag field
`field`, or the result of `typeof v` when the union has no tag field. -/
def tagOf : Option String → Val N → Option JSString
  | some field, .obj fields =>
    match fields.lookup field with
    | some (.str k) => some k
    | _ => none
  | some _, _ => none
  | none, v => some (JSString.ofString v.typeOf)

/-- The bindings that `let (x, y) := …` makes: each of `names`, with its value
in `inner`. A name that is bound already gets the new value in its place,
and a new name goes in front. So every lookup gives what Lean's shadowing
gives, and a loop leaves the environment the same length, which a
certificate's loop lemma needs. -/
def bindState (names : List String) (inner outer : Env N) : Option (Env N) :=
  names.foldlM (fun ρ n => do
    let v ← inner.lookup n
    return if (ρ.lookup n).isSome then Eval.Env.set ρ n v else (n, v) :: ρ) outer

/-- The bindings for `names` that the value `w` of a lifted call gives: the
value itself for one name, and its elements in order for a tuple. -/
def callResult : List String → Val N → Option (Env N)
  | [x], w => some [(x, w)]
  | names, .list ws => if names.length == ws.length then some (names.zip ws) else none
  | _, _ => none

abbrev callbackParameters (param : String) : tolean.IR.ListMethod → List (Nat × String)
  | .mapIdx index | .sortWith index => [(1, index), (0, param)]
  | _ => [(0, param)]

/-- The arrow function of the output whose source is the arrow function of
the file `file` with the parameters `params` and the body `body`: the one
that a `Val.fn` names. The body holds the arrow function's position in the
file. -/
def findLam (fs : List (DeclRef × List String × Body)) (file : String) (params : List String)
    (body : Syntax.Stmt) : Option FnLam :=
  (lamsOf fs).find? fun l => l.file == file && l.params == params && decide (l.body = body)

/-- The variables with which the output of the body of `l` runs on the
arguments `vs`, when the function value copied `captured`: the parameters
bound to the arguments, in front of the copy. It gives none when the number
of arguments differs, or when the copy names other variables than `l` does. -/
def FnLam.env (l : FnLam) (captured : Env N) (vs : List (Val N)) : Option (Env N) :=
  if vs.length == l.names.length && l.captures.all (fun n => (captured.lookup n).isSome) &&
      captured.all (fun c => l.captures.contains c.1) then
    some ((((List.range l.names.length).zip l.names).map fun (i, x) => (x, vs[i]?.getD .undefined)).reverse ++
      captured)
  else none

mutual

/-- The value of `e`. `fuel` bounds the depth of nested calls. -/
def Expr.eval (fs : List (DeclRef × List String × Body)) (fuel : Nat) (ρ : Env N) :
    Expr → Option (Val N)
  | .const ref => Constants.values.lookup ref
  | .int n => some (.int n)
  | .none => some .null
  | .ascribe e _ => Expr.eval fs fuel ρ e
  | .bool b => some (.bool b)
  | .string s => some (.str (JSString.ofString s))
  | .var name => ρ.lookup name
  -- A constructor of a literal union is its string, as in JS.
  | .enumCase _ member => some (.str (JSString.ofString member))
  -- A tag field is its string in the object.
  | .tagValue value => some (.str (JSString.ofString value))
  -- A member of a tagged union is the value of the member: the object of
  -- its structure, or the primitive value itself.
  | .inject _ _ e => Expr.eval fs fuel ρ e
  -- A field that the object does not have is `undefined`, as in JS.
  | .field obj _ name => do
    match ← Expr.eval fs fuel ρ obj with
    | .obj fields => Eval.getProp fields name
    | _ => none
  | .propNot p | .not p => do
    let .bool b ← Expr.eval fs fuel ρ p | none
    return .bool !b
  | .neg a => do
    let .int i ← Expr.eval fs fuel ρ a | none
    return .int (-i)
  | .ite c a b => do
    let .bool t ← Expr.eval fs fuel ρ c | none
    if t then Expr.eval fs fuel ρ a else Expr.eval fs fuel ρ b
  -- A call that throws gives no value here. `Body.bind` runs a call that can
  -- throw.
  | .call ref args => do (← Expr.evalCall fs fuel ρ ref args).toOption
  | .list elems _ => do return .list (← Expr.evalList fs fuel ρ elems)
  -- A tuple is an array in JS, so its value is the list of its elements.
  | .tuple elems => do return .list (← Expr.evalList fs fuel ρ elems)
  | .proj e index _ => do
    let .list items ← Expr.eval fs fuel ρ e | none
    items[index]?
  -- `let x := v; body` evaluates `body` with `x` bound to the value of `v`.
  | .letIn name value body => do
    Expr.eval fs fuel ((name, ← Expr.eval fs fuel ρ value) :: ρ) body
  | .struct fields _ _ => do return .obj (← Expr.evalFields fs fuel ρ fields)
  -- `{ base with f := e }` sets each field of the object `base` in its place,
  -- as the spread of `base` and then the properties do.
  | .structUpdate base fields => do
    let .obj obj ← Expr.eval fs fuel ρ base | none
    let us ← Expr.evalFields fs fuel ρ fields
    return .obj (us.foldl (fun acc (k, v) => Eval.setProp acc k v) obj)
  -- A value of `T | null` is never `undefined`. JS tells `undefined` from
  -- `null` with `===` but not with `==`, so the tests of `null` give no value
  -- for it.
  | .isNone a => do
    match ← Expr.eval fs fuel ρ a with
    | .null => return .bool true
    | .undefined => none
    | _ => return .bool false
  | .isSome a => do
    match ← Expr.eval fs fuel ρ a with
    | .null => return .bool false
    | .undefined => none
    | _ => return .bool true
  | .matchNull name whenNull whenValue kind => do
    match ← ρ.lookup name with
    | .null =>
      match kind with
      | .nullable | .strictNull => Expr.eval fs fuel ρ whenNull
      | .optional => Expr.eval fs fuel ρ whenValue
      | .nullish => Expr.eval fs fuel ρ whenNull
      | .strictUndefined => Expr.eval fs fuel ρ whenValue
    | .undefined =>
      match kind with
      | .nullable => none
      | .optional | .nullish | .strictUndefined => Expr.eval fs fuel ρ whenNull
      | .strictNull => Expr.eval fs fuel ρ whenValue
    | _ => Expr.eval fs fuel ρ whenValue
  -- `none` is `null`, or `undefined` for an optional field, and `some v` is
  -- the value of `v`. So both forms take `a` unless it is `null` or
  -- `undefined`, as `??` does, and only then evaluate `b`.
  | .coalesce a b _ => do
    match ← Expr.eval fs fuel ρ a with
    | .null | .undefined => Expr.eval fs fuel ρ b
    | w => some w
  | .intOp op a b => do
    let .int x ← Expr.eval fs fuel ρ a | none
    let .int y ← Expr.eval fs fuel ρ b | none
    return .int (op.apply x y)
  | .order op a b => do
    let .int x ← Expr.eval fs fuel ρ a | none
    let .int y ← Expr.eval fs fuel ρ b | none
    return .bool (op.apply x y)
  | .division op a b => do
    let .int x ← Expr.eval fs fuel ρ a | none
    let .int y ← Expr.eval fs fuel ρ b | none
    return .int (op.apply x y)
  | .eq a b => do
    return .bool (← eqVal (← Expr.eval fs fuel ρ a) (← Expr.eval fs fuel ρ b))
  | .ne a b => do
    return .bool !(← eqVal (← Expr.eval fs fuel ρ a) (← Expr.eval fs fuel ρ b))
  | .propAnd p q | .and p q => do
    let .bool x ← Expr.eval fs fuel ρ p | none
    let .bool y ← Expr.eval fs fuel ρ q | none
    return .bool (x && y)
  | .propOr p q | .or p q => do
    let .bool x ← Expr.eval fs fuel ρ p | none
    let .bool y ← Expr.eval fs fuel ρ q | none
    return .bool (x || y)
  | .decide p => Expr.eval fs fuel ρ p
  | .push name a => do
    let .list xs ← ρ.lookup name | none
    return .list (xs ++ [← Expr.eval fs fuel ρ a])
  | .update op name a => do
    let .int x ← ρ.lookup name | none
    let .int y ← Expr.eval fs fuel ρ a | none
    return .int (op.apply x y)
  -- `fun x => b` is the function value that the interpreter makes of the
  -- arrow function that it stands for (`Eval.fnValue`): it names the source
  -- body, with a copy of the variables that the body reads.
  -- `f a b` applies the function value of `f`: it finds the arrow function
  -- that the value names (`findLam`), and runs the output of its body with
  -- the arguments and the copy, as the interpreter runs the source body.
  -- Like a call, it takes one unit of fuel.
  | .ext op args => match op with
    | .lam _ file sourceParams body _ => do Eval.fnCopy file ρ (← sourceParams) body
    | .applyFn => do
      match ← Expr.evalList fs fuel ρ args, fuel with
      | .fn file params body captured :: vs, fuel + 1 => do
        let l ← findLam fs file params body
        Expr.eval fs fuel (← l.env captured vs) l.code
      | _, _ => none
    | op => do op.apply (← Expr.evalList fs fuel ρ args)
  -- `fun x => body` runs on each element in order, as the callback of the
  -- source's method does, and `List.any`, `List.all` and `List.find?` stop
  -- where it does. `List.find?` gives `none` when no element passes, which is
  -- `undefined`, as in JS.
  | .listMethod method items callback _ => do
    let .list xs ← Expr.eval fs fuel ρ items | none
    ArrayCallback.run Eval.arrayCallbackModel (callbackOperation method)
      (callback.applyBound .undefined (fun inner => Expr.eval fs fuel inner callback.body) ρ) xs
  -- `List.foldl` runs the function on each element in order, with the value
  -- so far bound to `acc`, as the callback of `reduce` does.
  | .listFold items init callback _ => do
    let .list xs ← Expr.eval fs fuel ρ items | none
    let initial ← Expr.eval fs fuel ρ init
    ArrayCallback.run Eval.arrayCallbackModel .reduce
      (callback.applyBound .undefined (fun inner => Expr.eval fs fuel inner callback.body) ρ) xs (some initial)
termination_by e => (fuel, sizeOf e, 0)
decreasing_by
  all_goals first
    | decreasing_tactic
    | (cases callback
       simp_wf
       apply Prod.Lex.right
       apply Prod.Lex.left
       omega)

/-- A call of the function `ref` of the output with `args`: `.ok` of the
value it returns, or `.error` of the error it throws. -/
def Expr.evalCall (fs : List (DeclRef × List String × Body)) (fuel : Nat) (ρ : Env N) (ref : DeclRef)
    (args : List Expr) : Option (Except (Val N) (Val N)) := do
  let vs ← Expr.evalList fs fuel ρ args
  match fuel with
  | 0 => none
  | fuel + 1 =>
    let (params, body) ← fs.lookup ref
    if params.length != vs.length then none
    -- A body that ends in a state is a map borrow, which only `letBorrow`
    -- may call.
    if body.returnedState.isSome then none
    match ← Body.exec fs fuel (params.zip vs).reverse body with
    | .ret r => some r
    | .normal _ | .brk _ | .cont _ => none
termination_by (fuel, sizeOf args, 1)

/-- Apply a callback after the method has supplied its argument values.
The binder selects only declared arguments and shares its ordering with
the source binder. -/
def Expr.evalCallback (fs : List (DeclRef × List String × Body)) (fuel : Nat) (ρ : Env N)
    (params : List (Nat × String)) (body : Expr) (args : List (Val N)) : Option (Val N) :=
  Expr.eval fs fuel ((params.map fun (i, name) => (name, args[i]?.getD .undefined)).reverse ++ ρ) body

def Expr.evalList (fs : List (DeclRef × List String × Body)) (fuel : Nat) (ρ : Env N) :
    List Expr → Option (List (Val N))
  | [] => some []
  | e :: es => do return (← Expr.eval fs fuel ρ e) :: (← Expr.evalList fs fuel ρ es)
termination_by es => (fuel, sizeOf es, 0)

def Expr.evalFields (fs : List (DeclRef × List String × Body)) (fuel : Nat) (ρ : Env N) :
    List (String × Expr) → Option (List (String × Val N))
  | [] => some []
  | (key, e) :: rest => do
    return (key, ← Expr.eval fs fuel ρ e) :: (← Expr.evalFields fs fuel ρ rest)
termination_by fields => (fuel, sizeOf fields, 0)

/-- Run a body: it returns the function's value, or it ends in the state of a
branch or a loop body, with the bindings it has made. -/
def Body.exec (fs : List (DeclRef × List String × Body)) (fuel : Nat) (ρ : Env N) :
    Body → Option (Outcome N)
  | .handle attempt bind handler => do
    match ← Body.exec fs fuel ρ attempt with
    | .ret (.error t) => Body.exec fs fuel ((bind.map (·, t)).toList ++ ρ) handler
    | outcome => some outcome
  | .value e => do return .ret (.ok (← Expr.eval fs fuel ρ e))
  | .state _ | .yield .. => some (.normal ρ)
  | .done .. => some (.brk ρ)
  | .exit e _ => do return .ret (.ok (← Expr.eval fs fuel ρ e))
  | .throw e => do return .ret (.error (← Expr.eval fs fuel ρ e))
  -- `>>=` passes the error of the call on, and runs `rest` on its value.
  | .bind name ref args rest => do
    match ← Expr.evalCall fs fuel ρ ref args with
    | .ok v => Body.exec fs fuel ((name, v) :: ρ) rest
    | .error t => some (.ret (.error t))
  -- The lift maps the callee's error to a case of the caller's error
  -- (`liftError`).
  | .bindLift name ref args lift rest => do
    match ← Expr.evalCall fs fuel ρ ref args with
    | .ok v => Body.exec fs fuel ((name, v) :: ρ) rest
    | .error t => return .ret (.error (← liftError lift.cases t))
  | .let name e rest => do Body.exec fs fuel ((name, ← Expr.eval fs fuel ρ e) :: ρ) rest
  -- A tuple is the list of its elements, and each name takes one, in order,
  -- as a `let` would.
  | .letTuple names e rest => do
    let .list vs ← Expr.eval fs fuel ρ e | none
    if names.length != vs.length then none
    Body.exec fs fuel ((names.zip vs).reverse ++ ρ) rest
  | .letArray name _ elems rest => do
    Body.exec fs fuel ((name, .list (← Expr.evalList fs fuel ρ elems)) :: ρ) rest
  | .ite c whenTrue whenFalse => do
    let .bool t ← Expr.eval fs fuel ρ c | none
    if t then Body.exec fs fuel ρ whenTrue else Body.exec fs fuel ρ whenFalse
  -- A value of `T | null` is never `undefined`, and an optional value is
  -- never `null`. So each test gives no value for the other, as the tests of
  -- `null` in expressions do.
  | .matchNull name kind whenNull whenValue => do
    match ← ρ.lookup name with
    | .null =>
      match kind with
      | .nullable | .strictNull => Body.exec fs fuel ρ whenNull
      | .optional => Body.exec fs fuel ρ whenValue
      | .nullish => Body.exec fs fuel ρ whenNull
      | .strictUndefined => Body.exec fs fuel ρ whenValue
    | .undefined =>
      match kind with
      | .nullable => none
      | .optional | .nullish | .strictUndefined => Body.exec fs fuel ρ whenNull
      | .strictNull => Body.exec fs fuel ρ whenValue
    | _ => Body.exec fs fuel ρ whenValue
  -- The tag is a field of the object, or the type of the value, so the
  -- evaluator reads it, as JS does. The arm of the one member left runs only
  -- for its tag, as the printed `match` on its constructor does.
  | .matchTag name _ field tag other whenTag whenOther => do
    let k ← tagOf field (← ρ.lookup name)
    if k == JSString.ofString tag then Body.exec fs fuel ρ whenTag
    else if other.all (JSString.ofString · == k) then Body.exec fs fuel ρ whenOther else none
  -- A branch that throws ends the function, as `>>=` passes the error on.
  | .letState names branch rest => do
    match ← Body.exec fs fuel ρ branch with
    | .normal inner => Body.exec fs fuel (← bindState names inner ρ) rest
    | .ret v => some (.ret v)
    | .brk _ | .cont _ => none
  -- The lifted function runs with each parameter bound to its argument, as
  -- a call of a function of the program does. It ends in the state `names`,
  -- or returns their value, and each name takes its part, as `letState`
  -- binds the state of a branch. The local `fn` must hold the function
  -- `value`, as the source's call finds the function under its name.
  | .letCall names _ fn value params _ returns body args rest => do
    let .closure ps b ← Expr.eval fs fuel ρ value | none
    let some (.closure ps' b') := ρ.lookup fn | none
    if !(ps == ps' && b == b') then none
    let vs ← Expr.evalList fs fuel ρ args
    match fuel with
    | 0 => none
    | k + 1 =>
      if params.length != vs.length then none
      let inner ← match returns, ← Body.exec fs k ((params.map (·.1)).zip vs).reverse body with
        | false, .normal inner => some inner
        | true, .ret (.ok w) => callResult names w
        | _, _ => none
      Body.exec fs (k + 1) (← bindState names inner ρ) rest
  | .letBorrow _ none names ref indices args rest => do
    if !Eval.holdMaps ρ names then none
    let vs ← Expr.evalList fs fuel ρ args
    let fuel + 1 := fuel | none
    let (params, body) ← fs.lookup ref
    if params.length != vs.length then none
    let ps ← indices.mapM (params[·]?)
    if names.length != ps.length then none
    if body.returnedState != some ps then none
    match ← Body.exec fs fuel (params.zip vs).reverse body with
    | .normal after => Body.exec fs (fuel + 1) (← bindState names (← Eval.borrowedMaps after (names.zip ps)) ρ) rest
    | .ret (.error t) => some (.ret (.error t))
    | _ => none
  -- The body ends with the state of its value `r` and the final maps. The
  -- call binds `r` first, as the source's call does. Each map goes back
  -- into its variable, and then `x` takes the value, as the source declares
  -- `x` after the call. A throw out of the body passes on.
  | .letBorrow _ (some x) names ref indices args rest => do
    if !Eval.holdMaps ρ names then none
    let vs ← Expr.evalList fs fuel ρ args
    let fuel + 1 := fuel | none
    let (params, body) ← fs.lookup ref
    if params.length != vs.length then none
    let ps ← indices.mapM (params[·]?)
    if names.length != ps.length then none
    let some (r :: ps') := body.returnedState | none
    if ps' != ps || params.contains r then none
    match ← Body.exec fs fuel ((r, .undefined) :: (params.zip vs).reverse) body with
    | .normal after =>
      let w ← after.lookup r
      let inner ← Eval.borrowedMaps after (names.zip ps)
      Body.exec fs (fuel + 1) ((x, w) :: (← bindState names inner ρ)) rest
    | .ret (.error t) => some (.ret (.error t))
    | _ => none
  | .letLifted name e rest => do Body.exec fs fuel ((name, ← Expr.eval fs fuel ρ e) :: ρ) rest
  | .fold names element body items rest _ => do
    let .list vs ← Expr.eval fs fuel ρ items | none
    match ← Body.runFold fs fuel names element body ρ vs with
    | .normal ρ' => Body.exec fs fuel ρ' rest
    | .ret v => some (.ret v)
    | .brk _ | .cont _ => none
termination_by b => (fuel, sizeOf b, 0)

/-- `List.foldl` over `items` with the step `fun (names) element => body`: the
bindings of `names` after each element, on top of `ρ`. A `break` in the body
ends the loop with the bindings it has then, as `forIn` stops at a
`ForInStep.done`. A `return` in the body ends it with the value to return. -/
def Body.runFold (fs : List (DeclRef × List String × Body)) (fuel : Nat) (names : List String)
    (element : String) (body : Body) (ρ : Env N) : List (Val N) → Option (Outcome N)
  | [] => some (.normal ρ)
  | x :: xs => do
    match ← Body.exec fs fuel ((element, x) :: ρ) body with
    | .normal inner => Body.runFold fs fuel names element body (← bindState names inner ρ) xs
    | .brk inner => return .normal (← bindState names inner ρ)
    | .ret v => some (.ret v)
    | .cont _ => none
termination_by xs => (fuel, sizeOf body, xs.length + 1)

end

/-- The same callable application used inside expression evaluation. Keeping
this named interface outside the evaluator mutual avoids an extra recursive
state containing the callable's type annotations. -/
def Expr.evalLambda (fs : List (DeclRef × List String × Body)) (fuel : Nat) (ρ : Env N)
    (fn : tolean.IR.Lambda Ty Expr) (args : List (Val N)) : Option (Val N) :=
  fn.applyBound .undefined (fun inner => Expr.eval fs fuel inner fn.body) ρ args

/-- Initialize immutable declarations in program order. A constant is not a
function, so `functionsOf` does not expose it as a callable declaration.
Initializers run in an empty local environment and see only prior constants. -/
def initializeConstants (initializers : List (DeclRef × Expr)) : Option (Constants N) :=
  initializers.foldlM (fun table (ref, value) =>
      letI : Constants N := table
      (Expr.eval [] 0 [] value).map fun v => ⟨table.values ++ [(ref, v)]⟩) ⟨[]⟩

/-- Build a program's constant table independently of its callable list. -/
def constantsOf (program : List (String × List Decl)) : Option (Constants N) :=
  initializeConstants (functionsOf program).initializers

/-- Call the function `key` of the output with `args`: `.ok` of the value it
returns, or `.error` of the error it throws. Internal calls retain the table
that their enclosing program call initialized. -/
def callFunctionsIn (fs : List (DeclRef × List String × Body)) (key : DeclRef) (args : List (Val N))
    (fuel : Nat := 64) : Option (Except (Val N) (Val N)) := do
  let (params, body) ← fs.lookup key
  if params.length != args.length then none
  -- Only `letBorrow` may call a map borrow.
  if body.returnedState.isSome then none
  match ← Body.exec fs fuel (params.zip args).reverse body with
  | Outcome.ret r => some r
  | Outcome.normal _ | Outcome.brk _ | Outcome.cont _ => none

/-- Initialize a program's immutable table, then call one of its functions.
The public entry point does not accept an arbitrary ambient constant table. -/
def callIn (fs : FunctionTable) (key : DeclRef) (args : List (Val N))
    (fuel : Nat := 64) : Option (Except (Val N) (Val N)) :=
  (initializeConstants fs.initializers).bind fun table =>
    letI : Constants N := table
    callFunctionsIn fs.functions key args fuel

/-- The value that the call of the function `key` of the output returns, or
none when it throws. -/
def runIn (fs : FunctionTable) (key : DeclRef) (args : List (Val N))
    (fuel : Nat := 64) : Option (Val N) :=
  (callIn fs key args fuel).bind Except.toOption

/-- Call a program after its immutable module declarations have initialized. -/
def callProgramIn (program : List (String × List Decl)) (key : DeclRef)
    (args : List (Val N)) (fuel : Nat := 64) : Option (Except (Val N) (Val N)) :=
  callIn (functionsOf program) key args fuel

/-- The returned value of a program call, after constant initialization. -/
def runProgramIn (program : List (String × List Decl)) (key : DeclRef)
    (args : List (Val N)) (fuel : Nat := 64) : Option (Val N) :=
  (callProgramIn program key args fuel).bind Except.toOption

end tolean.TypeScript.IR
