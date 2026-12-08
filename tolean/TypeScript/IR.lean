import tolean.IR
import tolean.TypeScript.Syntax.Equality
import tolean.TypeScript.Spec.Date
import tolean.TypeScript.Spec.Nullish
import tolean.TypeScript.Spec.RegExp
import tolean.TypeScript.Spec.Array

/-!
The TypeScript extension of the Tolean IR: the types and operations that the
TypeScript translator adds to the shared IR in `tolean/IR.lean`.

TypeScript adds the number type of the abstract number model `JSNumber`, and
`Option Empty` as the type of `null` alone. It adds the operations of the
number model, such as `JSNumber.add`. `Ty`, `Expr`, `Body` and `Decl` here
are the shared types with these added, and definitions such as
`Expr.numberOp` name each added form, so that code and proofs can match on
it as on a constructor.

`IR/Eval.lean` gives the IR a meaning, so that a theorem can state what the
translator writes for every program it accepts.
-/
namespace tolean.TypeScript.IR

/-- The runtime record type is external to every translated module. -/
def dictionaryRef : DeclRef := ⟨"#tolean-record", "_root_.tolean.TypeScript.JSRecord"⟩

/-- A `Record<string, V>` whose type alias carries `/** @tolean trusted */`. The
output type is the same `JSRecord`, but the spec models its values as objects
without a prototype, so a read of a missing key gives `undefined`. -/
def trustedDictionaryRef : DeclRef := ⟨"#tolean-trusted-record", "_root_.tolean.TypeScript.JSRecord"⟩

/-- Whether `ref` is the string-keyed record type, trusted or not. -/
def isDictionaryRef (ref : DeclRef) : Bool :=
  ref == dictionaryRef || ref == trustedDictionaryRef

export tolean.IR (IntOp Order Division Names ImportedFile leanReserved memberName)

/-- An operation of the abstract number model `JSNumber` on two numbers. -/
inductive NumberOp where
  | add | sub | mul | div | lt | le | eq
  | bitAnd | bitOr | bitXor | shiftLeft | shiftRight | unsignedShiftRight
deriving BEq, Repr, Inhabited, DecidableEq

/-- A constant of the number model. -/
inductive NumberConstant where
  | nan | posInf | negInf
deriving BEq, Repr, Inhabited, DecidableEq

/-- A test of the number model on one number. -/
inductive NumberTest where
  | isSafeInteger | isNaN | isFinite | isInteger
deriving BEq, Repr, Inhabited, DecidableEq

/-- A function of the number model on one number: `Math.floor` and its
relatives. -/
inductive NumberFn where
  | floor | ceil | trunc | round | abs | bitNot
deriving BEq, Repr, Inhabited, DecidableEq

def NumberFn.name : NumberFn → String
  | .floor => "floor" | .ceil => "ceil" | .trunc => "trunc" | .round => "round" | .abs => "abs"
  | .bitNot => "bitNot"

/-- An operation of `JSBigInt` on two bigints: `&`, `|`, `^`, `<<` and `>>`. -/
inductive BigintOp where
  | bitAnd | bitOr | bitXor | shiftLeft | shiftRight
deriving BEq, Repr, Inhabited, DecidableEq

def BigintOp.name : BigintOp → String
  | .bitAnd => "bitAnd" | .bitOr => "bitOr" | .bitXor => "bitXor"
  | .shiftLeft => "shiftLeft" | .shiftRight => "shiftRight"

/-- How one operand of `a + b` on strings becomes a string, by ToString: a
string stays itself, and a bigint or a boolean becomes its text. -/
inductive StringPart where
  | string | bigint | boolean | number
deriving BEq, Repr, Inhabited, DecidableEq

/-- A method of a string that the subset has. -/
inductive StringMethod where
  | startsWith | endsWith | includes | indexOf | trim | trimStart | trimEnd | split
  | at | slice | padStart | padEnd | toUpperCase | toLowerCase
  | regexpReplace | regexpReplaceAll | regexpMatch
deriving BEq, Repr, Inhabited, DecidableEq

def StringMethod.name : StringMethod → String
  | .startsWith => "startsWith" | .endsWith => "endsWith" | .includes => "includes"
  | .indexOf => "indexOf" | .trim => "trim" | .trimStart => "trimStart" | .trimEnd => "trimEnd"
  | .split => "split" | .at => "at" | .slice => "slice" | .padStart => "padStart"
  | .padEnd => "padEnd" | .toUpperCase => "toUpperCase" | .toLowerCase => "toLowerCase"
  | .regexpReplace => "replace" | .regexpReplaceAll => "replaceAll"
  | .regexpMatch => "match"

/-- An integer literal as a Lean term, in parentheses when it is negative. -/
def intTerm (k : Int) : String := if 0 ≤ k then s!"{k}" else s!"({k})"

/-- The Lean function that a call of a string method with `count`
arguments becomes, when it is not its own name: a position, an end
position or a limit picks the function that takes it. -/
def StringMethod.leanName : StringMethod → Nat → String
  | .startsWith, 2 => "startsWithFrom"
  | .endsWith, 2 => "endsWithAt"
  | .includes, 2 => "includesFrom"
  | .indexOf, 2 => "indexOfFrom"
  | .split, 2 => "splitLimit"
  | .at, _ => "at?"
  | .toUpperCase, _ => "toUpperAscii"
  | .toLowerCase, _ => "toLowerAscii"
  | m, _ => m.name

/-- The types that TypeScript adds to the IR. -/
inductive TyExt where
  /-- The number type parameter, `N`. -/
  | number
  /-- `Option Empty`, the type of `null` alone. -/
  | null
  /-- `JSError`, what `throw new Error(message)` throws. -/
  | error
  /-- `JSDate`, a `Date` (`Spec/Date.lean`). -/
  | date
  /-- A captured local closure is checked only by the evaluator. Calls name
  its lifted definition, so the printed parameter is Unit. -/
  | closure
  /-- A compiled flagless literal, with no observable object identity. -/
  | regexp
deriving BEq, Repr, Inhabited, DecidableEq

/-- The operations that TypeScript adds to the IR, each with the number of
arguments it takes. -/
inductive ExprExt where
  /-- `(JSNumber.ofSafeInt (N := N) (n : Int))`, on no arguments. -/
  | number (n : Int)
  /-- `(JSNumber.nan (N := N))`, on no arguments. -/
  | numberConstant (c : NumberConstant)
  /-- `(JSNumber.neg a)`. -/
  | numberNeg
  /-- `(JSNumber.add a b)`. -/
  | numberOp (op : NumberOp)
  /-- `!(JSNumber.eq a b)`. -/
  | numberNe
  /-- `(JSNumber.isNaN a)`, or `(JSNumber.toSafeInt a).isSome`. -/
  | numberTest (test : NumberTest)
  /-- `(JSDate.ofNumber t)`: `new Date(t)` on a number. -/
  | dateOfNumber
  /-- `(JSDate.getTime (N := N) d)`, or another method of a date that takes no
  arguments, on `d`: `d.getTime()`, where `name` is the name of the method
  in the source. -/
  | dateMethod (name : String)
  /-- `(JSDate.utc (N := N) [y, m])`, on the numbers: `Date.UTC(y, m)`. -/
  | dateUtc
  /-- The time value of a Date Time String Format literal, or NaN. The
  translator folds the format parser, not an engine's fallback parser. -/
  | dateParse (time : Option Int)
  | regexpLiteral (value : JSRegExp.Regex)
  /-- `RegExp.prototype.test`, on a regular expression without `g` and `y`
  and a string. -/
  | regexpTest
  /-- `RegExp.prototype.test` on a literal that is its direct receiver, a
  fresh object whose `lastIndex` is 0, so it may have `g` or `y`. -/
  | regexpTestFresh
  /-- `(JSNumber.sameValue a b)`: `Object.is(a, b)` on numbers. -/
  | numberSameValue
  /-- `(JSNumber.ofInt a)`: `Number(a)` on a bigint. -/
  | numberOfInt
  /-- `(JSNumber.floor a)`, or another function on one number: `Math.floor(a)`. -/
  | numberFn (f : NumberFn)
  /-- `(JSNumber.minimum (N := N) [a, b])`, or `JSNumber.maximum` when `isMax`,
  on any count of numbers: `Math.min(a, b)` or `Math.max(a, b)`. -/
  | numberFold (isMax : Bool)
  /-- `(JSBigInt.bitAnd a b)`, or another operation of `JSBigInt` on two
  bigints. -/
  | bigintOp (op : BigintOp)
  /-- `(JSBigInt.bitNot a)`: `~a` on a bigint. -/
  | bigintNot
  /-- `(a ^ (k : Nat))`, on `a`: `a ** k` on bigints, where `k` is a bigint
  literal, which is never negative. -/
  | bigintPow (k : Nat)
  /-- `(a ^ (Int.toNat b))`, on `a` and `b`: `a ** b` on bigints, where `b`
  is not a literal. The output tests `b < 0` first and throws a `RangeError`
  then, so `Int.toNat` never cuts a negative exponent to zero. -/
  | bigintPowInt
  /-- `(JSError.name e)`, on a caught error `e`: `e.name`, which is
  `"RangeError"` for the error of a built-in operation and `"Error"` for
  the error of `new Error(m)`. -/
  | errorName
  /-- `(JSError.isRangeError e)`, on a caught error `e`:
  `e instanceof RangeError`. -/
  | errorIsRange
  /-- `((JSNumber.toBigInt? x).getD 0)`, on `x`: `BigInt(x)` on a number.
  The output tests `bigintOfNumberFails` first and throws a `RangeError`
  then, so the default never shows. -/
  | bigintOfNumber
  /-- `(JSNumber.toBigInt? x).isNone`, on `x`: `BigInt(x)` throws a
  `RangeError`, because `x` is not integral. -/
  | bigintOfNumberFails
  /-- `(JSDate.toISOString d)`, on `d`: `d.toISOString()`. The output tests
  `dateInvalid` first and throws a `RangeError` then, so the empty string
  of an invalid date never shows. -/
  | dateISOString
  /-- `(JSDate.isInvalid d)`, on `d`: `d.toISOString()` throws a
  `RangeError`, because `d` is an invalid date. -/
  | dateInvalid
  /-- `none`, on no arguments, as an optional value: `undefined`, such as
  the argument of an optional parameter that a call leaves out. -/
  | undefined
  /-- `JSNullish.undefined`, as the absent argument of a three-state value. -/
  | nullishUndefined
  /-- Add the outer presence layer without changing the JavaScript value. -/
  | present
  /-- Flatten both nullish layers before an optional projection. -/
  | nullishFlatten
  /-- `a.isNone`, on an optional value: `a === undefined`. -/
  | isUndefined
  /-- `a.isSome`, on an optional value: `a !== undefined`. -/
  | isDefined
  /-- Strict `a === null` on a three-state nullish value. -/
  | isNull
  /-- Loose `a == null` on a three-state nullish value. -/
  | isNullish
  /-- `a.map (·.f.g)`, or `a.bind (·.f.g)` when the last field is optional:
  `a?.f.g`, which is `undefined` when `a` is `null` or `undefined`. The
  fields before the last are required. -/
  | optField (path : List String) (bind : Bool)
  /-- `(JSString.lt a b)`, or `(JSString.le a b)` when `le` is true: `a < b`
  or `a <= b` on strings. The translator swaps the operands for `>` and
  `>=`. -/
  | stringOrder (le : Bool)
  /-- `(a ++ b)`, where `left` and `right` say how each operand becomes a
  string, such as `(a ++ JSString.ofInt b)`: `a + b` where one operand is a
  string. -/
  | stringAppend (left right : StringPart)
  /-- `(JSNumber.ofSafeInt (N := N) ((JSString.length s : Nat) : Int))`, on
  `s`: `s.length`, the number of code units. -/
  | stringLength
  /-- `(JSString.startsWith s p)`, or the other method, on `s` and the
  arguments: `s.startsWith(p)`. `indexOf` gives an index, which the output
  makes a number: `(JSNumber.ofSafeInt (N := N) (JSString.indexOf s p))`.
  `lits` holds the integer literal that each argument is, if it is one. The
  output writes a number argument as its literal, such as
  `(JSString.slice s 1 none)` for `s.slice(1)`, or applies
  `JSNumber.toIndexInt` when it is not a literal. -/
  | stringMethod (method : StringMethod) (lits : List (Option Int))
  /-- `(JSString.codePoints s)`, on `s`: the strings that `for (const c of s)`
  and `[...s]` visit, one for each code point. -/
  | stringCodePoints
  /-- `(JSString.json x)`, on `x`: `JSON.stringify(x)`, a function that the
  model declares but does not define. -/
  | jsonStringify
  /-- `match k with | K.a => r.a | …`, on `r` and `k`: `r[k]`, where `r` is a
  `Record<K, V>` with the keys `keys`, and `K` is the literal union `key`. -/
  | recordGet (key : DeclRef) (keys : List String)
  /-- `Record<string, T | undefined>[k]`: a missing property and an own
  property whose value is `undefined` both produce `undefined`. -/
  | recordGetFlatten (key : DeclRef) (keys : List String)
  | recordKeys
  | recordEntries
  | recordHasOwn
  /-- Bind an optional record before reading its selected field. -/
  | optRecordGet (key : DeclRef) (keys : List String) (bind : Bool)
  | optRecordGetFlatten (key : DeclRef) (keys : List String) (bind : Bool)
  /-- `x ∈ xs`, a `Prop`, on `xs` and `x`: `xs.includes(x)`, where the
  elements are integers, booleans, strings or constructors of a literal
  union, which SameValueZero compares as `=` does. -/
  | includes
  /-- `(List.any xs (JSNumber.sameValueZero x))`, on `xs` and `x`:
  `xs.includes(x)` on numbers, where `NaN` is the same as `NaN`. -/
  | includesNumber
  /-- `(JSNumber.ofSafeInt (N := N) (List.length xs : Int))`, on `xs`:
  `xs.length`. -/
  | length
  /-- `xs[k]?`, on `xs`: `xs[k]` with a number literal `k`, which is the
  element at `k` or `undefined`. -/
  | indexLit (k : Nat)
  /-- Extract fields from one structure value as a tuple. The printed
  expression uses a structure pattern, so it evaluates its argument once. -/
  | objectTuple (fields : List String)
  /-- Bind an optional array or tuple before reading a literal index. -/
  | optIndexLit (k : Nat) (tupleSize : Option (Nat × Bool))
  /-- `(JSNumber.elementAt? xs i)`, on `xs` and `i`: `xs[i]` with a number
  `i`. -/
  | indexNumber
  /-- An optional array binds its value before reading a number index. -/
  | optIndexNumber
  /-- `(JSNumber.countUp (k : Int) b)`, on `b`: the values of `i` in
  `for (let i = k; i < b; i++)`. -/
  | countUp (k : Int)
  /-- `xs[k]?`, or `(List.reverse xs)[-k - 1]?` when `k` is negative, on
  `xs`: `xs.at(k)` with an integer literal `k`. -/
  | at (k : Int)
  /-- `List.take` and `List.drop` on `xs`, with `List.reverse` for a negative
  bound: `xs.slice(start, stop)` with integer literals. For a negative
  `start` with a `stop` that is not negative, the drop counts back from
  `List.length xs`. -/
  | slice (start : Int) (stop : Option Int)
  /-- `(JSNumber.atIndex? xs i)`, on `xs` and `i`: `xs.at(i)` with a number
  `i` that is not an integer literal. -/
  | atNumber
  /-- `(JSNumber.toIndexInt i)`, on `i`: the integer that `at` and `slice`
  read from the number `i`. -/
  | toIndexInt
  /-- `(JSNumber.sliceInt xs a none)` on `xs` and `a`, and
  `(JSNumber.sliceInt xs a (some b))` on `xs`, `a` and `b`, where `a` and `b`
  are integers: `xs.slice(a, b)` where a bound is not an integer literal. -/
  | sliceInt
  /-- `(JSNumber.entries (N := N) xs)`, on `xs`: what a loop or a spread
  visits in `xs.entries()`, each element with its index. -/
  | arrayEntries
  /-- `JSMap.empty`, on no arguments: `new Map()`. The translator writes the
  type of the map after it. -/
  | mapEmpty
  /-- `(JSMap.get? m k)`: `m.get(k)`, which is `undefined` when `m` has no
  key `k`. -/
  | mapGet
  /-- `(JSMap.has m k)`: `m.has(k)`. -/
  | mapHas
  /-- `(JSNumber.ofSafeInt (JSMap.size m : Int))`: `m.size`, a number. -/
  | mapSize
  /-- `(JSMap.set m k v)`: the map after `m.set(k, v)`. -/
  | mapSet
  /-- `(JSMap.delete m k)`: the map after `m.delete(k)`. -/
  | mapDelete
  /-- `JSSet.empty`, on no arguments: `new Set()`. The translator writes the
  type of the set after it. -/
  | setEmpty
  /-- `(JSSet.has s x)`: `s.has(x)`. -/
  | setHas
  /-- `(JSNumber.ofSafeInt (JSSet.size s : Int))`: `s.size`, a number. -/
  | setSize
  /-- `(JSSet.add s x)`: the set after `s.add(x)`. -/
  | setAdd
  /-- `(JSSet.delete s x)`: the set after `s.delete(x)`. -/
  | setDelete
  /-- `s.elems`: the elements of a set, which `for (const x of s)` visits. -/
  | setElems
  /-- `m.entries`: the entries of a map, which `for (const e of m)` visits,
  each as a pair. -/
  | mapEntries
  /-- `(JSMap.ofList xs)`: `new Map(items)`, where the output's `xs` is the
  list of pairs that `items` visits. The translator writes the type after it. -/
  | mapOfList
  /-- `(JSSet.ofList xs)`: `new Set(items)`, in the same way. -/
  | setOfList
  /-- `(a ++ b ++ c)`, on one list or more, and `a` alone on one: an array
  literal with a spread, such as `[...xs, x]`, which is `xs ++ [x]`. -/
  | append
  /-- `(pure a)`: the value `a` as the result of a function that can throw. -/
  | pure
  /-- `(JSError.mk m)`: the error that `new Error(m)` makes, from its message. -/
  | error
  /-- `JSError.rangeError`, on no arguments: the `RangeError` that a
  built-in operation throws, whose message the engine chooses. -/
  | rangeError
  /-- A local function, with the names of its parameters and its body in the
  source, on no arguments. Only `Body.letLifted` binds one, for the IR's
  meaning: the output lifts the function out, and prints no value for it. -/
  | closure (params : List String) (body : Syntax.Stmt)
  /-- `(Thrown.«C» m a)`: the error that `new C(m, a, b)` makes, for an
  error class whose errors the inductive `thrown` holds. The error belongs
  to the class `cls`, its origin: the file that declares it and the name it
  has there. Its case of `thrown` is the one that `IR.caseIn` names for
  `cls` in the file of `thrown`. The arguments are the message and then the arguments of the constructor, and
  `fields` names the field that each one sets, starting with `message`, or
  is none for an argument that only the message used, which the output
  leaves out. -/
  | errorCase (thrown : DeclRef) (cls : DeclRef) (fields : List (Option String))
  /-- `(f a b)` on `f`, `a` and `b`, and `(f ())` on `f` alone: a call of a
  parameter of a function type, `f(a, b)` or `f()`. -/
  | applyFn
  /-- `(fun x y => b)` on `b`, and `(fun _ => b)` when `params` is empty: an
  arrow function that a call passes to a parameter of a function type. It
  also holds the arrow function as the source writes it, for the IR's
  meaning: the file that declares it, the names of its parameters
  (`Eval.fnParams`), and its body. The function value that it gives names
  that body, as the interpreter's does (`Eval.fnValue`). `captures` names
  the variables that the function value copies, which the translator
  checks. A call of the function value runs `b` with them
  (`ExprExt.applyFn`). The output prints none of this. -/
  | lam (params : List String) (file : String) (sourceParams : Option (List String)) (body : Syntax.Stmt)
    (captures : List String)
deriving BEq, Repr, Inhabited, DecidableEq

/-- An operation on maps or sets, whose output names `JSMap` or `JSSet`. -/
def ExprExt.onMap : ExprExt → Bool
  | .mapEmpty | .mapGet | .mapHas | .mapSize | .mapSet | .mapDelete => true
  | .setEmpty | .setHas | .setSize | .setAdd | .setDelete | .setElems | .mapEntries => true
  | .mapOfList | .setOfList => true
  | _ => false

abbrev Ty := tolean.IR.Ty TyExt
abbrev Expr := tolean.IR.Expr TyExt ExprExt
abbrev Body := tolean.IR.Body TyExt ExprExt
abbrev Decl := tolean.IR.Decl TyExt ExprExt
abbrev LoopInfo := tolean.IR.LoopInfo TyExt

/-- The number type parameter, `N`. -/
@[match_pattern] abbrev Ty.number : Ty := .ext .number
/-- `Option Empty`, the type of `null` alone. -/
@[match_pattern] abbrev Ty.null : Ty := .ext .null

@[match_pattern] abbrev Expr.number (n : Int) : Expr := .ext (.number n) []
@[match_pattern] abbrev Expr.numberConstant (c : NumberConstant) : Expr :=
  .ext (.numberConstant c) []
@[match_pattern] abbrev Expr.numberNeg (a : Expr) : Expr := .ext .numberNeg [a]
@[match_pattern] abbrev Expr.numberOp (op : NumberOp) (a b : Expr) : Expr :=
  .ext (.numberOp op) [a, b]
@[match_pattern] abbrev Expr.numberNe (a b : Expr) : Expr := .ext .numberNe [a, b]
@[match_pattern] abbrev Expr.numberTest (test : NumberTest) (a : Expr) : Expr :=
  .ext (.numberTest test) [a]
@[match_pattern] abbrev Expr.undefined : Expr := .ext .undefined []

@[match_pattern] abbrev Expr.nullishUndefined : Expr := .ext .nullishUndefined []
@[match_pattern] abbrev Expr.isUndefined (a : Expr) : Expr := .ext .isUndefined [a]
@[match_pattern] abbrev Expr.isDefined (a : Expr) : Expr := .ext .isDefined [a]
@[match_pattern] abbrev Ty.error : Ty := .ext .error
@[match_pattern] abbrev Ty.date : Ty := .ext .date
@[match_pattern] abbrev Ty.regexp : Ty := .ext .regexp
@[match_pattern] abbrev Expr.pure (a : Expr) : Expr := .ext .pure [a]
@[match_pattern] abbrev Expr.error (message : Expr) : Expr := .ext .error [message]
@[match_pattern] abbrev Expr.closure (params : List String) (body : Syntax.Stmt) : Expr :=
  .ext (.closure params body) []

/-! ### Printing -/

/-- The Lean names the output uses, with their full names from the root. -/
def leanNames : List (String × String) :=
  tolean.IR.leanNames ++
    [("JSNumber", "tolean.TypeScript.JSNumber"), ("JSString", "tolean.TypeScript.JSString"),
     ("JSMap", "tolean.TypeScript.JSMap"), ("JSSet", "tolean.TypeScript.JSSet"),
     ("JSError", "tolean.TypeScript.JSError"), ("JSBigInt", "tolean.TypeScript.JSBigInt"),
     ("JSDate", "tolean.TypeScript.JSDate"),
     ("JSNullish", "tolean.TypeScript.JSNullish"),
     ("JSRegExp", "tolean.TypeScript.JSRegExp"),
     ("pure", "Pure.pure"),
     ("Nat", "Nat")]

/-- Write the Lean name `name` (or `name.rest`), from the root when the source
declares the same name. -/
def leanName (names : Names) (name : String) : String :=
  tolean.IR.leanNameIn leanNames names name

def NumberOp.name : NumberOp → String
  | .add => "add" | .sub => "sub" | .mul => "mul" | .div => "div" | .lt => "lt" | .le => "le"
  | .eq => "eq" | .bitAnd => "bitAnd" | .bitOr => "bitOr" | .bitXor => "bitXor"
  | .shiftLeft => "shiftLeft" | .shiftRight => "shiftRight"
  | .unsignedShiftRight => "unsignedShiftRight"

def NumberConstant.name : NumberConstant → String
  | .nan => "nan" | .posInf => "posInf" | .negInf => "negInf"

instance : tolean.IR.PrintTy TyExt where
  print names
    | .number => names.typeParam
    | .null => s!"({leanName names "Option"} Empty)"
    | .error => leanName names "JSError"
    | .date => leanName names "JSDate"
    | .closure => leanName names "Unit"
    | .regexp => leanName names "JSRegExp.Regex"
  erased
    | .closure => true
    | _ => false
  namesParam _
    | .number => true
    | .null | .error | .date | .closure | .regexp => false
  binders names :=
    let n := names.typeParam
    s!" \{{n} : Type} [{leanName names "JSNumber"} {n}]"
  -- A JS string is a list of UTF-16 code units, not a Lean `String`
  -- (`Spec/String.lean`), and a literal encodes its text.
  string names := leanName names "JSString"
  -- A JS `Map` keeps its entries in insertion order (`tolean/TypeScript/Map.lean`).
  map names := leanName names "JSMap"
  set names := leanName names "JSSet"
  structLiteral _ ref type fields :=
    if isDictionaryRef ref then
      some ("({ fields := [" ++ ", ".intercalate (fields.map fun (key, value) =>
        "(" ++ tolean.Sexp.quote key ++ ", " ++ value ++ ")") ++ "] } : " ++ type ++ ")")
    else none
  stringLit names s := s!"{leanName names "JSString.ofString"} {tolean.Sexp.quote s}"
  -- The index that `Array.prototype.map` passes is a number (ECMA-262
  -- §23.1.3.21), and an array has fewer than 2^32 elements, so the index is a
  -- safe integer.
  indexValue names i :=
    s!"({leanName names "JSNumber"}.ofSafeInt (N := {names.typeParam}) ({i} : {leanName names "Int"}))"
  -- A comparator gives a number, whose sign says the order
  -- (`JSNumber.sortWith`, `Spec/Number.lean`).
  sortCall names fn xs := s!"({leanName names "JSNumber.sortWith"} {fn} {xs})"

/-- Whether one pair of parentheses holds all of `code`, as in `(f x)` but not
in `(a) ++ (b)`. A parenthesis in a string literal does not count. -/
def wholeParens (code : String) : Bool :=
  go code.toList 0 false
where
  go : List Char → Nat → Bool → Bool
    | [], _, _ => false
    | '\\' :: _ :: cs, d, true => go cs d true
    | '"' :: cs, d, str => go cs d !str
    | _ :: cs, d, true => go cs d true
    | '(' :: cs, d, false => go cs (d + 1) false
    | ')' :: cs, d, false => if d == 1 then cs.isEmpty else go cs (d - 1) false
    | _ :: cs, d, false => d != 0 && go cs d false

/-- The flags of a literal as a Lean term: `{}` without flags, otherwise the
fields that hold. -/
def regexpFlagsTerm (f : JSRegExp.Flags) : String :=
  let set := [("global", f.global), ("ignoreCase", f.ignoreCase), ("multiline", f.multiline),
    ("dotAll", f.dotAll), ("sticky", f.sticky), ("unicode", f.unicode)].filterMap fun (name, on) => if on then some s!"{name} := true" else none
  if set.isEmpty then "{}" else "{ " ++ ", ".intercalate set ++ " }"

def regexpPatternTerm : JSRegExp.Pattern → String
  | .empty => ".empty"
  | .unit u => s!"(.unit {u.toNat})"
  | .charClass negated ranges =>
    let ranges := ranges.map fun (lo, hi) => s!"({lo.toNat}, {hi.toNat})"
    s!"(.charClass {negated} [{", ".intercalate ranges}])"
  | .dot => ".dot"
  | .beginInput => ".beginInput"
  | .endInput => ".endInput"
  | .seq a b => s!"(.seq {regexpPatternTerm a} {regexpPatternTerm b})"
  | .alt a b => s!"(.alt {regexpPatternTerm a} {regexpPatternTerm b})"
  | .capture i p => s!"(.capture {i} {regexpPatternTerm p})"
  | .repeat p minimum maximum =>
    let bound := match maximum with | none => ".none" | some n => s!"(.some {n})"
    s!"(.repeat {regexpPatternTerm p} {minimum} {bound})"
  | .char c => s!"(.char {c})"
  | .chars negated ranges =>
    let ranges := ranges.map fun (lo, hi) => s!"({lo}, {hi})"
    s!"(.chars {negated} [{", ".intercalate ranges}])"

open tolean.IR (argument) in
private def printRecordGet (names : Names) (key : DeclRef) (keys : List String)
    (r k : String) (flatten : Bool) : String :=
  if isDictionaryRef key then
    let get := s!"(_root_.tolean.TypeScript.JSRecord.get? {argument r} {argument k})"
    if flatten then s!"(_root_.Option.join {get})" else get
  else
  let case (f : String) := s!"{(names.ref key).1}.{memberName f}"
  match keys.find? (case · == k) with
  | some f => s!"{argument r}.{f}"
  | Option.none =>
    s!"(match {k} with{String.join (keys.map fun f => s!" | {case f} => {argument r}.{f}")})"

open tolean.IR (argument) in
/-- An operation on its printed arguments. The translator gives each one the
number of arguments it takes, and the printer writes nothing more for others. -/
def ExprExt.print (names : Names) (op : ExprExt) (args : List String) : String :=
  let js := leanName names "JSNumber"
  match op, args with
  | .number n, _ =>
    s!"({js}.ofSafeInt (N := {names.typeParam}) ({n} : {leanName names "Int"}))"
  | .numberConstant c, _ => s!"({js}.{c.name} (N := {names.typeParam}))"
  | .numberNeg, [a] => s!"({js}.neg {argument a})"
  | .numberOp op, [a, b] => s!"({js}.{op.name} {argument a} {argument b})"
  | .numberNe, [a, b] => s!"!({js}.eq {argument a} {argument b})"
  | .numberTest .isSafeInteger, [a] => s!"({js}.toSafeInt {argument a}).isSome"
  | .numberTest .isNaN, [a] => s!"({js}.isNaN {argument a})"
  | .numberTest .isFinite, [a] => s!"({js}.isFinite {argument a})"
  | .numberTest .isInteger, [a] => s!"({js}.isInteger {argument a})"
  | .numberFn f, [a] => s!"({js}.{f.name} {argument a})"
  | .dateOfNumber, [t] => s!"({leanName names "JSDate"}.ofNumber {argument t})"
  | .dateMethod name, [d] =>
    s!"({leanName names "JSDate"}.{(JSDate.methodName? name).getD name} (N := {names.typeParam}) {argument d})"
  | .dateUtc, args =>
    s!"({leanName names "JSDate"}.utc (N := {names.typeParam}) [{", ".intercalate args}])"
  | .dateParse time, [] =>
    let t := match time with
      | none => leanName names "none"
      | some t => s!"({leanName names "some"} {intTerm t})"
    s!"({leanName names "JSDate"}.number (N := {names.typeParam}) {t})"
  | .regexpLiteral r, [] =>
    s!"({leanName names "JSRegExp.Regex"}.mk {regexpPatternTerm r.pattern} {r.captureCount} {regexpFlagsTerm r.flags})"
  | .regexpTest, [r, s] | .regexpTestFresh, [r, s] =>
    s!"({leanName names "JSRegExp.Regex"}.test {argument r} {argument s})"
  | .numberSameValue, [a, b] => s!"({js}.sameValue {argument a} {argument b})"
  | .numberOfInt, [a] => s!"({js}.ofInt (N := {names.typeParam}) {argument a})"
  | .numberFold isMax, args =>
    s!"({js}.{if isMax then "maximum" else "minimum"} (N := {names.typeParam}) [{", ".intercalate args}])"
  | .bigintOp op, [a, b] => s!"({leanName names "JSBigInt"}.{op.name} {argument a} {argument b})"
  | .bigintNot, [a] => s!"({leanName names "JSBigInt"}.bitNot {argument a})"
  | .bigintPow k, [a] => s!"({argument a} ^ ({k} : {leanName names "Nat"}))"
  | .errorName, [a] => s!"({leanName names "JSError"}.name {argument a})"
  | .errorIsRange, [a] => s!"({leanName names "JSError"}.isRangeError {argument a})"
  | .bigintPowInt, [a, b] => s!"({argument a} ^ ({leanName names "Int.toNat"} {argument b}))"
  | .bigintOfNumber, [a] => s!"(({js}.toBigInt? {argument a}).getD 0)"
  | .bigintOfNumberFails, [a] => s!"({js}.toBigInt? {argument a}).isNone"
  | .dateISOString, [d] => s!"({leanName names "JSDate"}.toISOString {argument d})"
  | .dateInvalid, [d] => s!"({leanName names "JSDate"}.isInvalid {argument d})"
  | .stringOrder le, [a, b] =>
    s!"({leanName names "JSString"}.{if le then "le" else "lt"} {argument a} {argument b})"
  | .stringAppend left right, [a, b] =>
    -- The printer writes a string as an atom, an application or code in
    -- parentheses, and an application binds tighter than `++`, so a string
    -- operand needs no parentheses of its own.
    let part (p : StringPart) (x : String) : String := match p with
      | .string => x
      | .bigint => s!"({leanName names "JSString"}.ofInt {argument x})"
      | .boolean => s!"({leanName names "JSString"}.ofBool {argument x})"
      | .number => s!"({js}.toStr {argument x})"
    s!"({part left a} ++ {part right b})"
  | .stringLength, [a] =>
    s!"({js}.ofSafeInt (N := {names.typeParam}) (({leanName names "JSString"}.length {argument a} : " ++
      s!"{leanName names "Nat"}) : {leanName names "Int"}))"
  | .stringMethod method lits, s :: args =>
    let str := leanName names "JSString"
    -- Literal numbers keep their old output. Other number arguments use
    -- ToIntegerOrInfinity; split then reduces the integer modulo 2^32.
    let terms := (args.zip (lits ++ List.replicate args.length none)).mapIdx fun i pair =>
      match pair with
      | (_, some k) => intTerm k
      | (a, none) =>
        let numeric := match method with
          | .at | .slice => true
          | .startsWith | .endsWith | .includes | .indexOf | .split => i == 1
          | .padStart | .padEnd => i == 0
          | _ => false
        if numeric then s!"({js}.toIndexInt {argument a})" else argument a
    -- `slice` and the padding take the arguments that the call leaves out.
    let terms := match method, terms with
      | .slice, [] => ["0", leanName names "none"]
      | .slice, [k] => [k, leanName names "none"]
      | .slice, [k, j] => [k, s!"({leanName names "some"} {j})"]
      | .padStart, [n] | .padEnd, [n] => [n, s!"({leanName names "JSString.ofString"} {tolean.Sexp.quote " "})"]
      | _, ts => ts
    let call := match method, terms with
      | .regexpReplace, [r, replacement] | .regexpReplaceAll, [r, replacement] =>
        s!"{leanName names "JSRegExp.Regex"}.replace {r} {argument s} {replacement}"
      | .regexpMatch, [r] => s!"{leanName names "JSRegExp.Regex"}.stringMatch {r} {argument s}"
      | _, _ => s!"{str}.{method.leanName args.length} {" ".intercalate (argument s :: terms)}"
    if method == .indexOf then s!"({js}.ofSafeInt (N := {names.typeParam}) ({call}))"
    else s!"({call})"
  | .stringCodePoints, [s] => s!"({leanName names "JSString"}.codePoints {argument s})"
  | .jsonStringify, [x] => s!"({leanName names "JSString"}.json {argument x})"
  | .undefined, _ => leanName names "none"
  | .nullishUndefined, _ => s!"{leanName names "JSNullish"}.undefined"
  | .present, [a] =>
    s!"(match {a} with | {leanName names "none"} => {leanName names "JSNullish"}.null | " ++
      s!"{leanName names "some"} v => {leanName names "JSNullish"}.value v)"
  | .nullishFlatten, [a] => s!"{argument a}.join"
  | .isUndefined, [a] => s!"{argument a}.isNone"
  | .isDefined, [a] => s!"{argument a}.isSome"
  | .isNull, [a] => s!"{leanName names "JSNullish"}.isNull {argument a}"
  | .isNullish, [a] => s!"{leanName names "JSNullish"}.isNullish {argument a}"
  | .optField path bind, [a] =>
    s!"({argument a}.{if bind then "bind" else "map"} (·.{".".intercalate (path.map tolean.IR.identName)}))"
  | .mapEmpty, _ => s!"{leanName names "JSMap"}.empty"
  | .mapGet, [m, k] => s!"({leanName names "JSMap"}.get? {argument m} {argument k})"
  | .mapHas, [m, k] => s!"({leanName names "JSMap"}.has {argument m} {argument k})"
  | .mapSize, [m] =>
    s!"({js}.ofSafeInt (N := {names.typeParam}) ({leanName names "JSMap"}.size {argument m} : {leanName names "Int"}))"
  | .mapSet, [m, k, v] => s!"({leanName names "JSMap"}.set {argument m} {argument k} {argument v})"
  | .mapDelete, [m, k] => s!"({leanName names "JSMap"}.delete {argument m} {argument k})"
  | .setEmpty, _ => s!"{leanName names "JSSet"}.empty"
  | .setHas, [s, x] => s!"({leanName names "JSSet"}.has {argument s} {argument x})"
  | .setSize, [s] =>
    s!"({js}.ofSafeInt (N := {names.typeParam}) ({leanName names "JSSet"}.size {argument s} : {leanName names "Int"}))"
  | .setAdd, [s, x] => s!"({leanName names "JSSet"}.add {argument s} {argument x})"
  | .setDelete, [s, x] => s!"({leanName names "JSSet"}.delete {argument s} {argument x})"
  | .setElems, [s] => s!"({leanName names "JSSet"}.elems {argument s})"
  | .mapEntries, [m] => s!"({leanName names "JSMap"}.entries {argument m})"
  | .arrayEntries, [xs] => s!"({js}.entries (N := {names.typeParam}) {argument xs})"
  | .mapOfList, [xs] => s!"({leanName names "JSMap"}.ofList {argument xs})"
  | .setOfList, [xs] => s!"({leanName names "JSSet"}.ofList {argument xs})"
  | .append, [a] => a
  | .append, lists =>
    s!"({" ++ ".intercalate (lists.map fun a => if wholeParens a then a else argument a)})"
  | .recordGet key keys, [r, k] => printRecordGet names key keys r k false
  | .recordGetFlatten key keys, [r, k] => printRecordGet names key keys r k true
  | .recordKeys, [r] => s!"(_root_.tolean.TypeScript.JSRecord.keys {argument r})"
  | .recordEntries, [r] => s!"(_root_.tolean.TypeScript.JSRecord.entries {argument r})"
  | .recordHasOwn, [r, k] => s!"(_root_.tolean.TypeScript.JSRecord.hasOwn {argument r} {argument k})"
  | .optRecordGet key keys bind, [r, k] =>
    let value := printRecordGet names key keys "_record'" k false
    let body := if bind then value else s!"{leanName names "some"} {argument value}"
    s!"({argument r}.bind (fun _record' => {body}))"
  | .optRecordGetFlatten key keys bind, [r, k] =>
    let value := printRecordGet names key keys "_record'" k true
    let body := if bind then value else s!"{leanName names "some"} {argument value}"
    s!"({argument r}.bind (fun _record' => {body}))"
  | .includes, [xs, x] => s!"{argument x} ∈ {argument xs}"
  | .includesNumber, [xs, x] =>
    s!"({leanName names "List.any"} {argument xs} ({js}.sameValueZero {argument x}))"
  | .length, [xs] =>
    let int := leanName names "Int"
    s!"({js}.ofSafeInt (N := {names.typeParam}) (({leanName names "List.length"} {argument xs} : {leanName names "Nat"}) : {int}))"
  | .indexLit k, [xs] => s!"{argument xs}[{k}]?"
  | .objectTuple fields, [source] =>
    let keys := fields.eraseDups
    let localName := fun key => s!"_objectField{keys.idxOf key}"
    let bindings := keys.map fun key => s!"{memberName key} := {localName key}"
    let pattern := String.intercalate ", " (bindings ++ [".."])
    let result := tolean.IR.tuple (fields.map localName)
    s!"(let \{ {pattern} } := {source}; {result})"
  | .optIndexLit k none, [xs] => s!"({argument xs}.bind (·[{k}]?))"
  | .optIndexLit k (some (size, bind)), [xs] =>
    let value := s!"_tuple'{tolean.IR.projPath k size}"
    let body := if bind then value else s!"{leanName names "some"} {value}"
    s!"({argument xs}.bind (fun _tuple' => {body}))"
  | .indexNumber, [xs, i] => s!"({js}.elementAt? {argument xs} {argument i})"
  | .optIndexNumber, [xs, i] =>
    s!"({argument xs}.bind (fun _xs' => {js}.elementAt? _xs' {argument i}))"
  | .countUp k, [b] => s!"({js}.countUp ({k} : {leanName names "Int"}) {argument b})"
  | .at k, [xs] =>
    if 0 ≤ k then s!"{argument xs}[{k.toNat}]?"
    else s!"({leanName names "List.reverse"} {argument xs})[{(-k - 1).toNat}]?"
  | .slice start stop, [xs] =>
    -- Each step takes its list as an argument already, and leaves out a drop
    -- of nothing.
    let rev (x : String) := s!"({leanName names "List.reverse"} {x})"
    let take (n : Int) (x : String) := s!"({leanName names "List.take"} {n.toNat} {x})"
    let drop (n : Int) (x : String) := if n == 0 then x else s!"({leanName names "List.drop"} {n.toNat} {x})"
    let xs := argument xs
    -- A negative bound counts from the end, which is the start of the
    -- reversed list.
    match stop with
    | Option.none => if 0 ≤ start then drop start xs else rev (take (-start) (rev xs))
    | some e =>
      if 0 ≤ start && 0 ≤ e then drop start (take e xs)
      else if 0 ≤ start then drop start (rev (drop (-e) (rev xs)))
      else if e < 0 then rev (drop (-e) (take (-start) (rev xs)))
      -- The start counts from the end and the end from the start, so the
      -- drop needs the length of the list.
      else s!"({leanName names "List.drop"} ({leanName names "List.length"} {xs} - {(-start).toNat}) {take e xs})"
  | .atNumber, [xs, i] => s!"({js}.atIndex? {argument xs} {argument i})"
  | .toIndexInt, [i] => s!"({js}.toIndexInt {argument i})"
  | .sliceInt, [xs, a] => s!"({js}.sliceInt {argument xs} {argument a} {leanName names "none"})"
  | .sliceInt, [xs, a, b] =>
    s!"({js}.sliceInt {argument xs} {argument a} ({leanName names "some"} {argument b}))"
  | .pure, [a] => s!"({tolean.IR.wrapped (leanName names "pure") a})"
  | .error, [m] => s!"({tolean.IR.wrapped (leanName names "JSError.mk") m})"
  | .rangeError, [] => leanName names "JSError.rangeError"
  | .errorCase thrown cls fields, args =>
    let kept := (fields.zip args).filterMap fun (f, a) => if f.isSome then some (tolean.IR.argument a) else none
    s!"({(names.ref thrown).1}.{tolean.IR.memberName (tolean.IR.caseIn (some cls) thrown.file)} {" ".intercalate kept})"
  | .applyFn, [f] => s!"({argument f} ())"
  | .applyFn, f :: args => s!"({argument f} {" ".intercalate (args.map argument)})"
  | .lam params .., [b] =>
    let binders := if params.isEmpty then "_" else " ".intercalate (params.map tolean.IR.identName)
    s!"fun {binders} => {b}"
  | _, _ => ""

instance : tolean.IR.PrintOp ExprExt := ⟨ExprExt.print⟩

/-- An arrow function of the output (`ExprExt.lam`): the names of its
parameters in the output, the file that declares it, the names of its
parameters and its body in the source, the variables that it copies, and the
output of its body. -/
structure FnLam where
  names : List String
  file : String
  params : List String
  body : Syntax.Stmt
  captures : List String
  code : Expr

/-- The arrow function that `.ext op args` writes, if it is one. -/
def lamOf : ExprExt → List Expr → List FnLam
  | .lam names file (some params) body captures, [code] => [⟨names, file, params, body, captures, code⟩]
  | _, _ => []

/-- The arrow functions in the bodies of the functions `fs`. -/
def lamsOf (fs : List (DeclRef × List String × Body)) : List FnLam :=
  fs.flatMap fun f => f.2.2.collectOps lamOf


/-- The operation names the string type, so the output imports its model.
An operation on strings may stand where no string type or literal is in
sight, such as `a.key < b.key` on an interface of another file. -/
def ExprExt.usesString : ExprExt → Bool
  | .stringOrder _ | .stringAppend .. | .stringLength | .stringMethod .. | .stringCodePoints | .jsonStringify => true
  | _ => false

/-- The operation names `JSDate`, so the output imports its model. -/
def ExprExt.onDate : ExprExt → Bool
  | .dateOfNumber | .dateMethod _ | .dateUtc | .dateParse _ => true
  | _ => false

def ExprExt.onRegExp : ExprExt → Bool
  | .regexpLiteral _ | .regexpTest | .regexpTestFresh => true
  | .stringMethod .regexpReplace _ | .stringMethod .regexpReplaceAll _
  | .stringMethod .regexpMatch _ => true
  | _ => false

/-- The operation names `JSBigInt`, so the output imports its model. -/
def ExprExt.onBigInt : ExprExt → Bool
  | .bigintOp _ | .bigintNot => true
  | _ => false

/-- The generic operation ignores printing metadata such as an index name. -/
def callbackOperation : tolean.IR.ListMethod → ArrayCallback.Method
  | .map | .mapIdx _ => .map
  | .filter => .filter | .any => .any | .all => .every
  | .find => .find | .findIndex => .findIndex | .findLast => .findLast
  | .sortWith _ => .sort

end tolean.TypeScript.IR
