import tolean.TypeScript.Syntax.Ast
import tolean.TypeScript.Syntax.RegExp
import tolean.TypeScript.Spec.Guards
import tolean.TypeScript.Spec.Lexical
import tolean.TypeScript.Spec.BigInt
import tolean.TypeScript.Spec.Date
import tolean.TypeScript.Spec.Number
import tolean.TypeScript.Spec.String
import tolean.TypeScript.Spec.Record
import tolean.TypeScript.Spec.Array

/-!
The meaning of the translated TypeScript subset, as an interpreter in Lean.

`eval` runs a parsed program: it reads the syntax tree that the parser
returns, with no translation in between. A certificate (`tolean certify`)
proves, for each function of one file, that `eval` and the translated Lean
give the same result. Then that file's translation no longer needs to be
trusted: only this interpreter and the parser do.

This file is trusted. Each rule follows ECMA-262 for the values the subset
has, and names the operation it follows. A rule returns `none` when the
program would throw, or when it leaves the subset; a certificate then fails.

A `number` is a value of an abstract type `N` with the operations of
`JSNumber` (`Spec/Number.lean`), the same model that the translation uses. So
the interpreter assumes nothing about doubles, and a certificate holds for
every model, real doubles among them.
-/
namespace tolean.TypeScript.Eval

open tolean.TypeScript.Syntax

variable {N : Type} [JSNumber N]

/-- A span, written short in certificates. -/
abbrev sp (a b c d : Nat) : tolean.Span := ⟨⟨a, b⟩, ⟨c, d⟩⟩

/-- A JavaScript value of the subset. A string is a `JSString`, its UTF-16
code units (`Spec/String.lean`). An object is a list of fields, in the order
the program wrote them. -/
inductive Val (N : Type) where
  | int (i : Int)
  | num (n : N)
  | bool (b : Bool)
  | str (s : JSString)
  | null
  /-- `undefined`, the value of a property that an object does not have. -/
  | undefined
  | list (items : List (Val N))
  | obj (fields : List (String × Val N))
  /-- An object whose prototype is `null`, as `Object.create(null)` makes one
  (ECMA-262 §20.1.2.2 and OrdinaryObjectCreate, §10.1.12). It inherits no
  property, so a read of a key that it does not have gives `undefined`. A
  value of a trusted `Record<string, V>` type is one of these. -/
  | dict (fields : List (String × Val N))
  /-- A `Map`: its entries, in the order that `set` first added each key
  (ECMA-262 §24.1). -/
  | map (entries : List (Val N × Val N))
  /-- A `Set`: its elements, in the order that `add` first added each one
  (ECMA-262 §24.2). -/
  | set (elems : List (Val N))
  /-- An error object: the class that made it, and its own properties.
  The class is its origin, the file that declares it and the name it has
  there, so two classes with one name from two files make different
  errors. A built-in class, such as `Error`, has the empty file
  (`builtinError`). `new Error(m)` has one property, `message`. -/
  | error (cls : DeclRef) (fields : List (String × Val N))
  /-- A `Date`: its time value, or `none` when it is invalid (`JSDate`). -/
  | date (time : Option Int)
  /-- A flagless literal. No operation of the subset observes its identity. -/
  | regexp (value : JSRegExp.Regex)
  /-- A function that a block of another function declares: the names of
  its parameters and its body. A call finds the variables it sees in the
  caller's environment, by the names that the body mentions
  (`captures`). That is the variable that JS closes over when no
  declaration between the function and the call hides the name. When one
  would, a call of the function of the module runs a body in which each
  binding has a name of its own (`Lexical.scopedFn`), and the translator
  refuses the function. -/
  | closure (params : List String) (body : Stmt)
  /-- A function value: an arrow function that a call of a function passes
  (`fnValue`). It holds the file that declares it, the names of its
  parameters, its body, and a copy of the variables that it reads from
  outside. Each copy is a primitive or another function value, and the
  binding never changes (`Lexical.unstable`), so the copy is what JS reads. -/
  | fn (file : String) (params : List String) (body : Stmt) (captured : List (String × Val N))
deriving Inhabited

/-- The origin of the built-in error class `name`, such as `Error`.
Built-in errors use the empty-file origin. `Eval.run` also runs a
one-file program under the empty path `""`, but nothing observes that
overlap because the translator refuses classes named `Error` or
`RangeError` and a one-file program never lifts. -/
@[simp] def builtinError (name : String) : DeclRef := ⟨"", name⟩

/-- A certificate's encoding of an opaque TypeScript type parameter. The
round-trip law lets the evaluator read values back from its environment. The
two exclusions keep a payload distinct from the `null` and `undefined` cases
of a surrounding nullable type. -/
structure Codec (N : Type) (α : Type) where
  encode : α → Val N
  decode : Option (Val N) → α
  decode_encode : ∀ x, decode (some (encode x)) = x
  encode_ne_null : ∀ x, encode x ≠ Val.null
  encode_ne_undefined : ∀ x, encode x ≠ Val.undefined

/-- `ToBoolean` (ECMA-262 §7.1.2), on the values of the subset. A number is
false when it is `+0`, `-0` or `NaN`, and `-0 === 0`. -/
def Val.truthy : Val N → Bool
  | .regexp _ => true
  | .int i => i != 0
  | .num n => !(JSNumber.isNaN n || JSNumber.eq n (JSNumber.ofSafeInt 0))
  | .bool b => b
  | .str s => !s.isEmpty
  | .null | .undefined => false
  | .list _ | .obj _ | .dict _ | .map _ | .set _ | .error _ _ | .date _ | .closure _ _ | .fn .. => true

/-- The result of `typeof` (ECMA-262 §13.5.3.1) on the values of the
subset. `null` is `"object"`, and so are an array and an object, which are
not callable. -/
def Val.typeOf : Val N → String
  | .regexp _ => "object"
  | .int _ => "bigint"
  | .num _ => "number"
  | .bool _ => "boolean"
  | .str _ => "string"
  | .undefined => "undefined"
  | .null | .list _ | .obj _ | .dict _ | .map _ | .set _ | .error _ _ | .date _ => "object"
  | .closure _ _ | .fn .. => "function"

/-- The variables in scope, innermost first. -/
abbrev Env (N : Type) := List (String × Val N)

/-- Change the innermost variable named `name`. -/
def Env.set (env : Env N) (name : String) (v : Val N) : Env N :=
  match env with
  | [] => []
  | (n, old) :: rest => if n == name then (n, v) :: rest else (n, old) :: Env.set rest name v

/-- The maps that a borrowing call copies back: for each pair of a caller
variable and a callee parameter, the variable with the map that the
parameter holds in `after`. -/
def borrowedMaps (after : Env N) (pairs : List (String × String)) : Option (Env N) :=
  pairs.mapM fun (target, param) => do
    let .map entries ← after.lookup param | none
    return (target, .map entries)

/-- Whether each of `names` holds a map. -/
def holdMaps (env : Env N) (names : List String) : Bool :=
  names.all fun n => match env.lookup n with
    | some (.map _) => true
    | _ => false

/-- Change each variable of `binds` in `env`, in order. -/
def Env.setAll (env : Env N) (binds : Env N) : Env N :=
  binds.foldl (fun e (n, v) => e.set n v) env

/-- The value of one digit in base `radix`, or none. -/
def digitIn (radix : Nat) (c : Char) : Option Nat :=
  let v := if c.isDigit then c.toNat - '0'.toNat
    else if 'a' ≤ c && c ≤ 'f' then c.toNat - 'a'.toNat + 10
    else if 'A' ≤ c && c ≤ 'F' then c.toNat - 'A'.toNat + 10
    else radix
  if v < radix then some v else none

/-- The value of digits in base `radix`, or none if one is not a digit. -/
def digitsIn (radix : Nat) (digits : List Char) : Option Nat :=
  if digits.isEmpty then none
  else digits.foldlM (fun n c => return n * radix + (← digitIn radix c)) 0

/-- The value of a bigint literal such as `12n`, `1_000n` or `0x1fn`: the
MV of its `DecimalBigIntegerLiteral` or `NonDecimalIntegerLiteral`, with
separators dropped (`BigInt` literal, ECMA-262 §12.9.3). -/
def bigintLiteral (text : String) : Option Int :=
  let chars := (text.toList.filter (· != '_')).dropLast
  let value := match chars with
    | '0' :: p :: digits =>
      if p == 'x' || p == 'X' then digitsIn 16 digits
      else if p == 'o' || p == 'O' then digitsIn 8 digits
      else if p == 'b' || p == 'B' then digitsIn 2 digits
      else digitsIn 10 chars
    | _ => digitsIn 10 chars
  value.map (Int.ofNat ·)

/-- The value of a number literal such as `12`, `1_000`, `0x1f` or `1e3`, when
it is a safe integer: the MV of its `NumericLiteral`, with separators dropped
(ECMA-262 §12.9.3). A safe integer is exactly a double, so the literal is that
number. A literal with a fraction, or above `2^53 - 1`, leaves the subset. -/
def numberLiteral (text : String) : Option Int := do
  let chars := text.toList.filter (· != '_')
  let value : Int ← match chars with
    | '0' :: p :: digits =>
      if p == 'x' || p == 'X' then Int.ofNat <$> digitsIn 16 digits
      else if p == 'o' || p == 'O' then Int.ofNat <$> digitsIn 8 digits
      else if p == 'b' || p == 'B' then Int.ofNat <$> digitsIn 2 digits
      else decimal chars
    | _ => decimal chars
  if -maxSafe ≤ value && value ≤ maxSafe then some value else none
where
  /-- A `DecimalLiteral`, `digits.digits e±digits`, when its value is an integer. -/
  decimal (chars : List Char) : Option Int := do
    let (mantissa, exponent) := chars.span fun c => c != 'e' && c != 'E'
    let exp : Int ← match exponent with
      | [] => some 0
      | _ :: '-' :: ds => (fun n => -(n : Int)) <$> digitsIn 10 ds
      | _ :: '+' :: ds | _ :: ds => (fun n => (n : Int)) <$> digitsIn 10 ds
    let (whole, fraction) := mantissa.span (· != '.')
    let fraction := fraction.drop 1
    let m ← digitsIn 10 (whole ++ fraction)
    let scale := exp - fraction.length
    if scale ≥ 0 then
      -- Above 2^53 the literal leaves the subset anyway, so a large exponent
      -- need not be computed.
      if scale > 20 then (if m == 0 then some 0 else none) else some (m * 10 ^ scale.toNat)
    else
      let k := (-scale).toNat
      -- A long fraction of zeros is still zero.
      if m == 0 then some 0
      else if k > 400 then none else if m % 10 ^ k == 0 then some (m / 10 ^ k : Nat) else none

/-- `IsStrictlyEqual` (ECMA-262 §7.2.15) on primitive values, and between
`null` and any value. Values of different types are not equal, so `null` is
never equal to an object. Two objects compare by identity, which the subset
does not model, so they leave it. -/
def strictEq : Val N → Val N → Option Bool
  | .int a, .int b => some (decide (a = b))
  | .num a, .num b => some (JSNumber.eq a b)
  | .bool a, .bool b => some (decide (a = b))
  | .str a, .str b => some (decide (a = b))
  | .null, .null => some true
  | .undefined, .undefined => some true
  | .regexp _, .null | .null, .regexp _ | .regexp _, .undefined | .undefined, .regexp _ => some false
  | .undefined, .int _ | .undefined, .num _ | .undefined, .bool _ | .undefined, .str _
  | .undefined, .null | .undefined, .list _ | .undefined, .obj _ | .undefined, .dict _ | .undefined, .map _
  | .undefined, .set _ | .undefined, .error _ _ | .undefined, .date _ | .undefined, .closure _ _
  | .undefined, .fn .. => some false
  | .int _, .undefined | .num _, .undefined | .bool _, .undefined | .str _, .undefined
  | .null, .undefined | .list _, .undefined | .obj _, .undefined | .dict _, .undefined | .map _, .undefined
  | .set _, .undefined | .error _ _, .undefined | .date _, .undefined | .closure _ _, .undefined
  | .fn .., .undefined => some false
  | .null, .int _ | .null, .num _ | .null, .bool _ | .null, .str _ | .null, .list _
  | .null, .obj _ | .null, .dict _ | .null, .map _ | .null, .set _ | .null, .error _ _ | .null, .date _
  | .null, .closure _ _ | .null, .fn .. => some false
  | .int _, .null | .num _, .null | .bool _, .null | .str _, .null | .list _, .null
  | .obj _, .null | .dict _, .null | .map _, .null | .set _, .null | .error _ _, .null | .date _, .null
  | .closure _ _, .null | .fn .., .null => some false
  | _, _ => none

/-- `IsLooselyEqual` (ECMA-262 §7.2.14) when one operand is `null` or
`undefined`. Each is loosely equal to itself and to the other, and to no
other value, so against any other value the test is `IsStrictlyEqual`.
Between two other values `==` converts its operands, which the subset does
not model, so they leave it. -/
def looseEq : Val N → Val N → Option Bool
  | .null, .undefined | .undefined, .null | .undefined, .undefined => some true
  | .undefined, b => strictEq .undefined b
  | a, .undefined => strictEq a .undefined
  | .null, b => strictEq .null b
  | a, .null => strictEq a .null
  | _, _ => none

/-- The properties of `Object.prototype` (ECMA-262 §20.1.3, and `__proto__`
and the accessor methods of Annex B.2.2). An object of the subset is an
object literal, so a read of a property that it does not have finds one of
these, or else `undefined`. -/
def objectPrototypeNames : List String :=
  ["constructor", "hasOwnProperty", "isPrototypeOf", "propertyIsEnumerable", "toLocaleString",
   "toString", "valueOf", "__proto__", "__defineGetter__", "__defineSetter__", "__lookupGetter__",
   "__lookupSetter__"]

/-- No name of `Object.prototype` starts with the code units of `p`, so no
key that starts with `p`, such as `` `item:${id}` ``, names one of them.
The certificate generator uses this to prove a read of such a key with no
guard. -/
def safeKeyPrefix (p : String) : Bool :=
  objectPrototypeNames.all fun n => !(JSString.ofString p).units.isPrefixOf (JSString.ofString n).units

/-- The literal `p` is no name of `Object.prototype`, so a read of the key
`p` alone, such as `r["apple"]`, finds an own property or `undefined`. The
certificate generator uses this to prove such a read with no guard. -/
def safeKeyLiteral (p : String) : Bool :=
  !objectPrototypeNames.any fun n => JSString.ofString n == JSString.ofString p

/-- `obj.name` on an object literal with `fields` (`OrdinaryGet`, ECMA-262
§10.1.8.1): the value of its own property, or `undefined` when it has none.
A property of `Object.prototype` leaves the subset. -/
def getProp (fields : List (String × Val N)) (name : String) : Option (Val N) :=
  match fields.lookup name with
  | some v => some v
  | none => if objectPrototypeNames.contains name then none else some .undefined

/-- Error.prototype supplies the name when the instance has no own name.
The constructor tag is independent of this ordinary property. Other reads
require a modeled own field: errors omit stack and the prototype chain. -/
def getErrorProp (cls : DeclRef) (fields : List (String × Val N)) (name : String) : Option (Val N) :=
  if name == "name" then
    -- RangeError.prototype has its own name (NativeError.prototype.name,
    -- ECMA-262 §20.5.6.3.3). The translator refuses a class named
    -- `RangeError`, so only a built-in operation makes this class.
    some ((fields.lookup name).getD (.str (JSString.ofString (if cls == builtinError "RangeError" then "RangeError" else "Error"))))
  else fields.lookup name

/-- `obj[key]` with a string key: the property whose name is `key`, as
`getProp` reads it. A property name is a Lean `String`, so `getKey` compares
its UTF-16 code units with the key's. A key that holds a lone surrogate
then names no property, as in JS, where decoding the key would turn the
surrogate into U+FFFD and read a property of that name. -/
def getKey (fields : List (String × Val N)) (key : JSString) : Option (Val N) :=
  match (fields.find? fun p => JSString.ofString p.1 == key).map (·.2) with
  | some v => some v
  | none => if objectPrototypeNames.any (fun n => JSString.ofString n == key) then none else some .undefined

/-- `obj[key]` on an object without a prototype: the own property whose name
is `key`, or `undefined` when it has none (`OrdinaryGet`, ECMA-262
§10.1.8.1, where `[[GetPrototypeOf]]` gives `null`). Names compare by their
UTF-16 code units, as in `getKey`. -/
def getOwnKey (fields : List (String × Val N)) (key : JSString) : Val N :=
  ((fields.find? fun p => JSString.ofString p.1 == key).map (·.2)).getD .undefined

/-- The own properties of an object, with or without a prototype. `Object.keys`,
`Object.entries` and `Object.hasOwn` read only these. -/
def Val.ownFields? : Val N → Option (List (String × Val N))
  | .obj fields | .dict fields => some fields
  | _ => none

/-- Object.keys and Object.entries use OrdinaryOwnPropertyKeys
(ECMA-262 §10.1.11.1, §20.1.2.19 and §20.1.2.5). -/
def recordProperties (fields : List (String × Val N)) (entries : Bool) : Val N :=
  .list ((orderedRecordEntries fields).map fun (key, value) =>
    if entries then .list [.str (JSString.ofString key), value] else .str (JSString.ofString key))

/-- Object.hasOwn tests the object's own properties, not its prototype
(ECMA-262 §20.1.2.13). -/
def recordOwn (fields : List (String × Val N)) (key : JSString) : Bool :=
  (fields.find? fun entry => JSString.ofString entry.1 == key).isSome

/-- Set the property `key` of an object with the fields `fields` to `v`
(`CreateDataProperty` on an ordinary object, ECMA-262 §7.3.5 and §10.1.6.3):
in its place when the object has it, and at the end when it does not. -/
def setProp (fields : List (String × Val N)) (key : String) (v : Val N) : List (String × Val N) :=
  if fields.any (·.1 == key) then fields.map fun (k, w) => (k, if k == key then v else w)
  else fields ++ [(key, v)]

/-- The property at `path` of an object with the fields `fields`, where each
property before the last is an object. -/
def getPath (fields : List (String × Val N)) : List String → Option (Val N)
  | [] => none
  | [f] => getProp fields f
  | f :: rest => do
    match ← getProp fields f with
    | .obj inner => getPath inner rest
    | _ => none

/-- A binary operator on two values, when neither operand short-circuits.
Bigint `/` and `%` truncate toward zero and throw on a zero divisor
(`BigInt::divide`, `BigInt::remainder`). On numbers and on strings, `a > b`
is `b < a` and `a >= b` is `b <= a`, as `IsLessThan` evaluates them
(ECMA-262 §13.10.1). Strings compare by their code units (§7.2.13). When
one operand of `+` is a string, `+` converts the other with ToString and
joins the code units (ApplyStringOrNumericBinaryOperator, §13.15.3). The
subset converts strings, bigints, booleans and numbers. A number becomes
`JSNumber.toStr`, which the model leaves abstract: `SafeIntLaws.toStr` says
what it gives for a safe integer. `/` on numbers is Number::divide
(§6.1.6.1.5), and the subset has no `%` on numbers.

On bigints, `a ** b` throws a `RangeError` when `b` is negative
(BigInt::exponentiate, §6.1.6.2.3), and `&`, `|`, `^`, `<<` and `>>` are the
operations of `JSBigInt` (`Spec/BigInt.lean`). `>>>` throws a `TypeError` on
bigints, so it has no rule there. On numbers, the bitwise operators work on
ToInt32 and ToUint32 of their operands, as `JSNumber.bitAnd` and its
relatives do (`Spec/Number.lean`). -/
def binary : BinOp → Val N → Val N → Option (Val N)
  | .add, .int a, .int b => some (.int (a + b))
  | .add, .str a, .str b => some (.str (a ++ b))
  | .add, .str a, .int b => some (.str (a ++ JSString.ofInt b))
  | .add, .int a, .str b => some (.str (JSString.ofInt a ++ b))
  | .add, .str a, .bool b => some (.str (a ++ JSString.ofBool b))
  | .add, .bool a, .str b => some (.str (JSString.ofBool a ++ b))
  | .add, .str a, .num n => some (.str (a ++ JSNumber.toStr n))
  | .add, .num n, .str b => some (.str (JSNumber.toStr n ++ b))
  | .sub, .int a, .int b => some (.int (a - b))
  | .mul, .int a, .int b => some (.int (a * b))
  | .div, .int a, .int b => if b == 0 then none else some (.int (a.tdiv b))
  | .mod, .int a, .int b => if b == 0 then none else some (.int (a.tmod b))
  | .exp, .int a, .int b => if b < 0 then none else some (.int (a ^ b.toNat))
  | .bitAnd, .int a, .int b => some (.int (JSBigInt.bitAnd a b))
  | .bitOr, .int a, .int b => some (.int (JSBigInt.bitOr a b))
  | .bitXor, .int a, .int b => some (.int (JSBigInt.bitXor a b))
  | .shl, .int a, .int b => some (.int (JSBigInt.shiftLeft a b))
  | .shr, .int a, .int b => some (.int (JSBigInt.shiftRight a b))
  | .lt, .int a, .int b => some (.bool (decide (a < b)))
  | .gt, .int a, .int b => some (.bool (decide (a > b)))
  | .le, .int a, .int b => some (.bool (decide (a ≤ b)))
  | .ge, .int a, .int b => some (.bool (decide (a ≥ b)))
  | .add, .num a, .num b => some (.num (JSNumber.add a b))
  | .sub, .num a, .num b => some (.num (JSNumber.sub a b))
  | .mul, .num a, .num b => some (.num (JSNumber.mul a b))
  | .div, .num a, .num b => some (.num (JSNumber.div a b))
  | .bitAnd, .num a, .num b => some (.num (JSNumber.bitAnd a b))
  | .bitOr, .num a, .num b => some (.num (JSNumber.bitOr a b))
  | .bitXor, .num a, .num b => some (.num (JSNumber.bitXor a b))
  | .shl, .num a, .num b => some (.num (JSNumber.shiftLeft a b))
  | .shr, .num a, .num b => some (.num (JSNumber.shiftRight a b))
  | .ushr, .num a, .num b => some (.num (JSNumber.unsignedShiftRight a b))
  | .lt, .num a, .num b => some (.bool (JSNumber.lt a b))
  | .gt, .num a, .num b => some (.bool (JSNumber.lt b a))
  | .le, .num a, .num b => some (.bool (JSNumber.le a b))
  | .ge, .num a, .num b => some (.bool (JSNumber.le b a))
  | .lt, .str a, .str b => some (.bool (a.lt b))
  | .gt, .str a, .str b => some (.bool (b.lt a))
  | .le, .str a, .str b => some (.bool (a.le b))
  | .ge, .str a, .str b => some (.bool (b.le a))
  | .strictEq, a, b => (strictEq a b).map .bool
  | .strictNe, a, b => (strictEq a b).map (.bool ∘ not)
  | .looseEq, a, b => (looseEq a b).map .bool
  | .looseNe, a, b => (looseEq a b).map (.bool ∘ not)
  | _, _, _ => none

/-- The `RangeError` that a built-in operation throws (NativeError objects,
ECMA-262 §20.5.5.2). The engine chooses its message, so the value has no
`message` property and a program that reads one has no value. -/
def rangeError : Val N := .error (builtinError "RangeError") []

/-- `a ** b` as the whole value of a declaration or a `return`: on bigints, it
throws a `RangeError` when `b` is negative (BigInt::exponentiate,
§6.1.6.2.3). Otherwise it is `binary`. -/
def powTop (a b : Val N) : Option (Except (Val N) (Val N)) :=
  match a, b with
  | .int x, .int y => if y < 0 then some (.error rangeError) else some (.ok (.int (x ^ y.toNat)))
  | _, _ => (binary .exp a b).map .ok

/-- `BigInt(x)` on a number (the BigInt constructor, ECMA-262 §21.2.1.1):
NumberToBigInt (§21.2.1.1.1) gives the integer `x` is when `x` is integral,
and throws a `RangeError` otherwise, as for `0.5`, `NaN` and `Infinity`.
The subset passes only numbers. -/
def bigintOf : List (Val N) → Option (Except (Val N) (Val N))
  | [.num x] => match JSNumber.toBigInt? x with
    | some i => some (.ok (.int i))
    | none => some (.error rangeError)
  | _ => none

/-- `e` is a bigint literal, perhaps in parentheses, with a value. -/
def Expr.isBigintLiteral : Expr → Bool
  | .paren _ inner => Expr.isBigintLiteral inner
  | .bigint _ text => (bigintLiteral text).isSome
  | _ => false

/-- `e` is `a ** b` whose exponent is not a bigint literal, perhaps in
parentheses. On bigints it can throw a `RangeError`. -/
def Expr.powMayThrow : Expr → Bool
  | .binary _ .exp _ r => !Expr.isBigintLiteral r
  | _ => false

/-- `e` is `BigInt(x)`, which throws a `RangeError` when `x` is not an
integral number. -/
def Expr.isBigIntCall : Expr → Bool
  | .call _ (.ident _ "BigInt") [_] => true
  | _ => false

/-- `e` is a call `d.toISOString()`, which throws a `RangeError` on an
invalid date. -/
def Expr.isISOCall : Expr → Bool
  | .call _ (.member _ _ "toISOString") [] => true
  | _ => false

/-- `e` can throw a built-in `RangeError` as the whole value of a
declaration or a `return`. -/
def Expr.mayRangeError (e : Expr) : Bool := Expr.powMayThrow e || Expr.isBigIntCall e || Expr.isISOCall e

/-- SameValueZero (ECMA-262 §7.2.11) on the values of the subset. Two numbers
are the same when they are `===` or both `NaN`, and `+0` is the same as `-0`.
Any other two values are the same when they are `===` (SameValueNonNumber,
§7.2.12), so two objects leave the subset, as they do for `===`. -/
def sameValueZero : Val N → Val N → Option Bool
  | .num a, .num b => some (JSNumber.sameValueZero a b)
  | a, b => strictEq a b

/-- SameValue (ECMA-262 §7.2.10), which `Object.is` gives: on two numbers,
`===` except that `NaN` is the same as `NaN` and `+0` is not the same as
`-0`, and on any other two values, SameValueNonNumber, as for
`sameValueZero`. -/
def sameValue : Val N → Val N → Option Bool
  | .num a, .num b => some (JSNumber.sameValue a b)
  | a, b => strictEq a b

/-- A method of a date with the time value `t` that takes no arguments, on
the values of its arguments (`JSDate.method?`). -/
def dateMethod (method : String) (t : Option Int) : List (Val N) → Option (Val N)
  | [] =>
    -- `d.toISOString()` gives no value for an invalid date, and `evalTop`
    -- throws the `RangeError` then.
    if method == "toISOString" then t.map fun t => .str (JSString.ofString (JSDate.isoString t))
    else (JSDate.method? method).map fun f => .num (f ⟨t⟩)
  | _ => none

/-- Date.parse accepts only a recognized literal, with no evaluation of a
host-dependent fallback format. -/
def dateParseArgs : List Expr → Option (Val N)
  | [.string _ text] =>
    (JSDate.parseFormat (JSString.ofString text)).map fun time => .num (JSDate.number time)
  | _ => none

/-- `Number(v)` (§21.1.1.1) on the value of its one argument: a bigint
becomes the Number value for it, and a number stays itself. ToNumber of a
string or a boolean is not modelled. -/
def numberOf : List (Val N) → Option (Val N)
  | [.int i] => some (.num (JSNumber.ofInt i))
  | [.num x] => some (.num x)
  | _ => none

/-- Whether an element of `items` is the same as `v` by SameValueZero. This
is the loop of `Array.prototype.includes` (ECMA-262 §23.1.3.16), which
compares the elements in order and stops at the first that is. -/
def includesVal (v : Val N) : List (Val N) → Option Bool
  | [] => some false
  | x :: xs => do if ← sameValueZero v x then return true else includesVal v xs

/-- A method of an array that takes no callback, on the elements of the
array and the values of the arguments: `includes` with one argument
(`Array.prototype.includes`, ECMA-262 §23.1.3.16). Its second argument, the
index to start at, leaves the subset, and so does every other method. -/
def arrayMethod (method : String) (items : List (Val N)) : List (Val N) → Option (Val N)
  | [v] => if method == "includes" then (includesVal v items).map .bool else none
  | _ => none

/-- The value `f p` of a method whose arguments are one string `p`. Other
arguments leave the subset. -/
def oneString (f : JSString → Val N) : List (Val N) → Option (Val N)
  | [.str p] => some (f p)
  | _ => none

/-- The value `v` of a method that takes no arguments here. -/
def noArgs (v : Val N) : List (Val N) → Option (Val N)
  | [] => some v
  | _ => none

/-- The integer of a number argument, as ToIntegerOrInfinity gives it
(ECMA-262 §7.1.5): the integer that a literal names, whatever the model of
numbers, as for `xs.at(k)`, or else `JSNumber.toIndexInt`. `lit` is the integer
literal that the argument is, if it is one. A non-number leaves the subset.
For `split`, the subsequent reduction modulo 2^32 turns either infinity
sentinel into zero, as ToUint32 requires. -/
def intArg : Option Int → Val N → Option Int
  | some k, _ => some k
  | none, .num n => some (JSNumber.toIndexInt n)
  | none, _ => none

/-- The value of a method whose arguments are a string `p` and perhaps a
number: `f p` without the number, and `g p k` with it, where `k` is its
integer. -/
def stringAndInt (f : JSString → Val N) (g : JSString → Int → Val N) :
    List (Val N) → List (Option Int) → Option (Val N)
  | [.str p], _ => some (f p)
  | [.str p, v], [_, k] => (intArg k v).map (g p)
  | _, _ => none

/-- The value `g k` of a method whose argument is one number, with the
integer `k`. -/
def oneInt (g : Int → Val N) : List (Val N) → List (Option Int) → Option (Val N)
  | [v], [k] => (intArg k v).map g
  | _, _ => none

/-- `s.slice(start, end)` on the values of its arguments: a missing start is
`0`, and a missing end is the length (ECMA-262 §22.1.3.22). -/
def sliceArgs (s : JSString) : List (Val N) → List (Option Int) → Option (Val N)
  | [], _ => some (.str (s.slice 0 none))
  | [a], [ka] => do return .str (s.slice (← intArg ka a) none)
  | [a, b], [ka, kb] => do return .str (s.slice (← intArg ka a) (some (← intArg kb b)))
  | _, _ => none

/-- `padStart` or `padEnd` on the values of its arguments, where `g n fill` is
the padded string: a missing filler is `" "` (ECMA-262 §22.1.3.17.1).
Padding keeps its previous safe-integer restriction. In particular, an
infinity must not become an index sentinel and then an allocation size. -/
def padArgs (g : Int → JSString → JSString) : List (Val N) → List (Option Int) → Option (Val N)
  | [v], [k] => (lengthArg k v).map fun n => .str (g n (JSString.ofString " "))
  | [v, .str fill], [k, _] => (lengthArg k v).map fun n => .str (g n fill)
  | _, _ => none
where
  lengthArg : Option Int → Val N → Option Int
    | some k, _ => some k
    | none, .num n => JSNumber.toSafeInt n
    | none, _ => none

/-- `toUpperCase` or `toLowerCase` on `s`, where `r` is the result that the
ASCII rule gives. Any other string leaves the subset, because its result
follows the Unicode version of the engine (ECMA-262 §22.1.3.30). -/
def asciiCase (r s : JSString) (args : List (Val N)) : Option (Val N) :=
  if s.isAscii then noArgs (.str r) args else none

/-- `s.at(k)` as a value: the string of one code unit, or `undefined`. -/
def stringAt (s : JSString) (k : Int) : Val N :=
  match s.at? k with
  | some c => .str c
  | none => .undefined

/-- `s.replace(r, replacement)` with a regular expression, global or not.
The translator admits only replacement literals whose GetSubstitution result
is the same in every edition. -/
def regexpReplace (s : JSString) : List (Val N) → Option (Val N)
  | [.regexp r, .str replacement] => some (.str (r.replace s replacement))
  | _ => none

/-- `s.replaceAll(r, replacement)` with a regular expression
(§22.1.3.20). Without `g` it throws a `TypeError` (step 2.b.iii), which
the model leaves out. -/
def regexpReplaceAll (s : JSString) : List (Val N) → Option (Val N)
  | [.regexp r, .str replacement] =>
    if r.flags.global then some (.str (r.replace s replacement)) else none
  | _ => none

/-- `s.match(r)` with a regular expression (§22.1.3.13): `null` when
nothing matches, and otherwise an array of strings, with `undefined` for a
capture that did not take part (`JSRegExp.Regex.stringMatch`). -/
def regexpMatch (s : JSString) : List (Val N) → Option (Val N)
  | [.regexp r] => some (match r.stringMatch s with
    | none => .null
    | some items => .list (items.map fun
      | some t => .str t
      | none => .undefined))
  | _ => none

/-- A method of the string `s` that takes no callback, on the values of its
arguments `args`, where `lits` holds the integer literal that each argument
is, if it is one:

- `startsWith`, `endsWith`, `includes` and `indexOf` (ECMA-262 §22.1.3.25,
  §22.1.3.7, §22.1.3.8 and §22.1.3.9), with a string and perhaps a position;
- `trim`, `trimStart` and `trimEnd` (§22.1.3.32 to §22.1.3.34);
- `split` (§22.1.3.23), with a string separator and perhaps a limit;
- `at` (§22.1.3.1) and `slice` (§22.1.3.22);
- `toUpperCase` and `toLowerCase` (§22.1.3.30 and §22.1.3.28) on ASCII
  strings;
- `padStart` and `padEnd` (§22.1.3.17 and §22.1.3.16), with a length and
  perhaps a string to fill with;
- `replace`, `replaceAll` and `match` (§22.1.3.19, §22.1.3.20 and
  §22.1.3.13) with a regular expression.

ToString converts a string argument, and the subset has it on strings only.
ToIntegerOrInfinity converts a number argument (`intArg`). For `split`,
ToUint32 also reduces that integer modulo 2^32. Other arguments leave the
subset. -/
def stringMethod (method : String) (s : JSString) (args : List (Val N)) (lits : List (Option Int)) :
    Option (Val N) :=
  if method == "startsWith" then
    stringAndInt (fun p => .bool (s.startsWith p)) (fun p k => .bool (s.startsWithFrom p k)) args lits
  else if method == "endsWith" then
    stringAndInt (fun p => .bool (s.endsWith p)) (fun p k => .bool (s.endsWithAt p k)) args lits
  else if method == "includes" then
    stringAndInt (fun p => .bool (s.includes p)) (fun p k => .bool (s.includesFrom p k)) args lits
  else if method == "indexOf" then
    stringAndInt (fun p => .num (JSNumber.ofSafeInt (s.indexOf p)))
      (fun p k => .num (JSNumber.ofSafeInt (s.indexOfFrom p k))) args lits
  else if method == "trim" then noArgs (.str s.trim) args
  else if method == "trimStart" then noArgs (.str s.trimStart) args
  else if method == "trimEnd" then noArgs (.str s.trimEnd) args
  else if method == "split" then
    stringAndInt (fun sep => .list ((s.split sep).map .str))
      (fun sep k => .list ((s.splitLimit sep k).map .str)) args lits
  else if method == "at" then oneInt (stringAt s) args lits
  else if method == "slice" then sliceArgs s args lits
  else if method == "padStart" then padArgs s.padStart args lits
  else if method == "padEnd" then padArgs s.padEnd args lits
  else if method == "toUpperCase" then asciiCase s.toUpperAscii s args
  else if method == "toLowerCase" then asciiCase s.toLowerAscii s args
  else if method == "replace" then regexpReplace s args
  else if method == "replaceAll" then regexpReplaceAll s args
  else if method == "match" then regexpMatch s args
  else none

mutual
/-- `JSON.stringify` throws a `TypeError` on `v`, because it reaches a bigint
(SerializeJSONProperty, ECMA-262 §25.5.2.2, step 10). It reads the elements of
an array and the own properties of an object, but not the entries of a map or
a set, which have no own properties. It also holds where `v` reaches a local
function: JS writes nothing for one, and the model gives no value there. -/
def Val.jsonThrows : Val N → Bool
  | .int _ => true
  | .closure _ _ | .fn .. => true
  | .list items => jsonThrowsList items
  | .obj fields | .dict fields | .error _ fields => jsonThrowsFields fields
  | _ => false

/-- `JSON.stringify` throws on an element of `items`. -/
def jsonThrowsList : List (Val N) → Bool
  | [] => false
  | x :: xs => x.jsonThrows || jsonThrowsList xs

/-- `JSON.stringify` throws on the value of a field of `fields`. -/
def jsonThrowsFields : List (String × Val N) → Bool
  | [] => false
  | (_, x) :: fs => x.jsonThrows || jsonThrowsFields fs
end

/-- The code units of `text`, which is ASCII. -/
private def ascii (text : String) : List UInt16 := text.toList.map fun c => c.toNat.toUInt16

/-- QuoteJSONString (ECMA-262 §25.5.2.3): `s` in double quotes, with `"`, `\`
and the control characters escaped, and each lone surrogate as `\uXXXX`. -/
private def jsonQuote (s : JSString) : List UInt16 :=
  let hex (n : Nat) : List UInt16 :=
    ascii ("\\u" ++ String.ofList ((Nat.toDigits 16 (n + 0x10000)).drop 1))
  let escape : List UInt16 → List UInt16
    | [u] =>
      if u = 0x08 then ascii "\\b" else if u = 0x09 then ascii "\\t"
      else if u = 0x0A then ascii "\\n" else if u = 0x0C then ascii "\\f"
      else if u = 0x0D then ascii "\\r" else if u = 0x22 then ascii "\\\""
      else if u = 0x5C then ascii "\\\\"
      else if u.toNat < 0x20 || (0xD800 ≤ u.toNat && u.toNat < 0xE000) then hex u.toNat
      else [u]
    | pair => pair
  ascii "\"" ++ (JSString.codePointUnits s.units).flatMap escape ++ ascii "\""

/-- The text that `JSON.stringify(v)` gives, for the interpreter. A finite
number is its ToString, and `NaN` and the infinities are `null`
(SerializeJSONProperty, ECMA-262 §25.5.2.2, step 9). -/
private partial def jsonTextImpl {N : Type} [JSNumber N] (v : Val N) : JSString :=
  ⟨go v⟩
where
  go : Val N → List UInt16
    | .regexp _ => ascii "{}"
    | .null | .undefined => ascii "null"
    | .bool b => ascii (if b then "true" else "false")
    | .str s => jsonQuote s
    -- `Date.prototype.toJSON` (§21.4.4.37) gives `null` for an invalid date
    -- and the text of `toISOString` for a valid one.
    | .date none => ascii "null"
    | .date (some t) => jsonQuote (JSString.ofString (JSDate.isoString t))
    | .num n => if JSNumber.isNaN n || !JSNumber.isFinite n then ascii "null" else (JSNumber.toStr n).units
    | .int _ => panic! "JSON.stringify throws on a bigint"
    | .list items => ascii "[" ++ (ascii ",").intercalate (items.map go) ++ ascii "]"
    | .obj fields | .dict fields | .error _ fields =>
      let present := fields.filter fun (_, x) => !(x matches .undefined)
      ascii "{" ++
        (ascii ",").intercalate (present.map fun (k, x) => jsonQuote (JSString.ofString k) ++ ascii ":" ++ go x) ++
        ascii "}"
    | .map _ | .set _ => ascii "{}"
    | .closure _ _ | .fn .. => panic! "the interpreter does not write a function as JSON"

/-- The text of `JSON.stringify(v)` (ECMA-262 §25.5.2), where `v` is not
`undefined` and reaches no bigint. The spec defines it fully, but the model
does not: it is opaque, so a proof cannot depend on the text. A theorem then
holds for the real `JSON.stringify`, because the text is a function of the
value. The interpreter writes the text with `jsonTextImpl`, which the logic
never sees. -/
@[implemented_by jsonTextImpl]
opaque jsonText {N : Type} [JSNumber N] (v : Val N) : JSString

/-- `JSON.stringify(v)`, with no replacer and no indent (ECMA-262 §25.5.2.1):
`undefined` for `undefined`, no value where it throws on a bigint, and the
opaque text otherwise. -/
def jsonStringify (v : Val N) : Option (Val N) :=
  match v with
  | .undefined => some .undefined
  | v => if v.jsonThrows then none else some (.str (jsonText v))

/-- The element of the array `items` whose index is the safe integer `i`, or
`undefined` when `i` is none or no index of the array. -/
def elementAt (items : List (Val N)) : Option Int → Val N
  | some i => if 0 ≤ i then items[i.toNat]?.getD .undefined else .undefined
  | none => .undefined

/-- SameValueZero (ECMA-262 §7.2.11), which a `Map` uses to compare keys, on
the keys of the subset: numbers, bigints, booleans and strings. Two numbers
are the same when they are `===` or both `NaN`, so a map has at most one `NaN`
key, and `+0` is the same key as `-0`. On the other keys SameValueZero is
`IsStrictlyEqual`. A key of another type leaves the subset. -/
def sameKey : Val N → Val N → Option Bool
  | .num a, .num b => some (JSNumber.sameValueZero a b)
  | .int a, .int b => some (decide (a = b))
  | .bool a, .bool b => some (decide (a = b))
  | .str a, .str b => some (decide (a = b))
  | _, _ => none

/-- The key that a map or a set stores when it adds `k`: `+0` when `k` is
`-0`, and `k` otherwise (`Map.prototype.set` and `Set.prototype.add`, ECMA-262
§24.1.3.9 and §24.2.4.1). A loop over the keys therefore never sees `-0`.
A number is `+0` or `-0` exactly when it is `=== 0`. -/
def storedKey : Val N → Val N
  | .num a => .num (if JSNumber.eq a (JSNumber.ofSafeInt 0) then JSNumber.ofSafeInt 0 else a)
  | k => k

/-- The value of the key `k` in the entries of a map, or `none` when no entry
has the key (`Map.prototype.get`, ECMA-262 §24.1.3.6). -/
def mapFind : List (Val N × Val N) → Val N → Option (Option (Val N))
  | [], _ => some none
  | (k', v) :: rest, k => do if ← sameKey k' k then return some v else mapFind rest k

/-- The entries after `Map.prototype.set` (ECMA-262 §24.1.3.9): the entry of
`k` gets the value `v` in its place, or a new entry goes last when no entry
has the key. The entry keeps the key that it has, and a new entry stores
`storedKey k`. -/
def mapSet : List (Val N × Val N) → Val N → Val N → Option (List (Val N × Val N))
  | [], k, v => some [(storedKey k, v)]
  | (k', v') :: rest, k, v => do
    if ← sameKey k' k then return (k', v) :: rest else return (k', v') :: (← mapSet rest k v)

/-- The entries after `Map.prototype.delete` (ECMA-262 §24.1.3.3), which
removes the entry of `k`. The other entries keep their order. -/
def mapDelete : List (Val N × Val N) → Val N → Option (List (Val N × Val N))
  | [], _ => some []
  | (k', v') :: rest, k => do
    if ← sameKey k' k then return rest else return (k', v') :: (← mapDelete rest k)

/-- Whether a set with the elements `elems` has `x` (`Set.prototype.has`,
ECMA-262 §24.2.4.8). -/
def setHas : List (Val N) → Val N → Option Bool
  | [], _ => some false
  | y :: rest, x => do if ← sameKey y x then return true else setHas rest x

/-- The elements after `Set.prototype.add` (ECMA-262 §24.2.4.1): `storedKey x`
goes last when the set does not have `x`, and the set stays as it is when it
does. -/
def setAdd (elems : List (Val N)) (x : Val N) : Option (List (Val N)) := do
  if ← setHas elems x then return elems else return elems ++ [storedKey x]

/-- The elements after `Set.prototype.delete` (ECMA-262 §24.2.4.4), which
removes `x`. The other elements keep their order. -/
def setDelete : List (Val N) → Val N → Option (List (Val N))
  | [], _ => some []
  | y :: rest, x => do
    if ← sameKey y x then return rest else return y :: (← setDelete rest x)

/-- The values that `for … of` visits in `v`: the elements of an array, in
order (`CreateArrayIterator`, ECMA-262 §23.1.5.1), the elements of a set, in
the order of insertion (`CreateSetIterator`, §24.2.6.1), and the entries of a
map, in the same order, each as the array `[key, value]` (`CreateMapIterator`,
§24.1.5.1). The subset does not change a map or a set while a loop runs over
it, so the loop sees the values that it had when it started. A string visits
its code points, each as a string (`CreateStringIterator`, §22.1.5.1), so a
surrogate pair is one value. -/
def iterValues : Val N → Option (List (Val N))
  | .list items => some items
  | .set elems => some elems
  | .map entries => some (entries.map fun (k, v) => .list [k, v])
  | .str s => some (s.codePoints.map .str)
  | _ => none

/-- The values that the iterator of `xs.entries()` gives on an array of
`items` (`CreateArrayIterator` with the kind key+value, ECMA-262 §23.1.5.1):
each element with its index, as the array `[i, x]`. -/
def entriesOf (items : List (Val N)) : List (Val N) :=
  (JSNumber.entries (N := N) items).map fun (i, x) => .list [.num i, x]

/-- The entries of a map that `new Map(items)` makes: each item, an array
`[key, value]`, is set in order, as `Map.prototype.set` sets it. An item of
another shape leaves the subset. -/
def mapOfItems (items : List (Val N)) : Option (List (Val N × Val N)) :=
  items.foldlM (fun entries item =>
    match item with
    | .list [k, v] => mapSet entries k v
    | _ => none) []

/-- The elements of a set that `new Set(items)` makes: each item is added in
order, as `Set.prototype.add` adds it. -/
def setOfItems (items : List (Val N)) : Option (List (Val N)) := items.foldlM setAdd []

/-- What a statement list does: it runs to its end with the variables it
leaves, or it ends the function, or a `break` or a `continue` ends it with the
variables at that point. These are the completion records of ECMA-262
(§6.2.4) that the subset can make. -/
inductive Outcome (N : Type) where
  | normal (env : Env N)
  /-- The function ends: it returns `v` when `r` is `.ok v`, and it throws `v`
  when `r` is `.error v`. A catch distinguishes these two completions.
  The accepted try bodies preserve outer state, so their handlers can use
  the entry environment without storing one on this completion. -/
  | ret (r : Except (Val N) (Val N))
  | brk (env : Env N)
  | cont (env : Env N)
deriving Inhabited

/-- The names that the places of an array pattern bind, from the values that
iterating the value gives (`IteratorBindingInitialization`, ECMA-262
§8.6.3): each place takes the next value, or `undefined` when none is left,
and a hole skips one. -/
def placeBindings : List (Option String) → List (Val N) → List (String × Val N)
  | [], _ => []
  | x :: xs, vs => (x.map (·, vs.headD .undefined)).toList ++ placeBindings xs vs.tail

/-- The names that an array pattern binds from the values `vs`, in order. The
rest takes a new array of the values that the places leave. -/
def patternBindings (p : ArrayPattern) (vs : List (Val N)) : List (String × Val N) :=
  placeBindings p.elems vs ++ (p.rest.map (·, .list (vs.drop p.elems.length))).toList

/-- The bindings that a callback parameter initializes from its argument. -/
def callbackBindings (p : Param) (argument : Val N) : Option (Env N) := do
  match p.pattern with
  | none => return [(p.name, argument)]
  | some pattern => return patternBindings pattern (← iterValues argument)

/-- Initialize a callback parameter from its argument. Array bindings use
IteratorBindingInitialization (ECMA-262 §8.6.3), just as a local array
declaration does. Each place consumes one iterator value, including holes;
an exhausted iterator supplies `undefined`. A non-iterable leaves the subset. -/
def callbackEnv (env : Env N) (p : Param) (argument : Val N) : Option (Env N) := do
  return (← callbackBindings p argument).reverse ++ env

/-- A regular expression literal. Each evaluation of one makes a new
object whose `lastIndex` is 0 (§13.2.7.3), so a method called on it
directly cannot see an earlier call. -/
def _root_.tolean.TypeScript.Syntax.Expr.isRegexpLiteral : Expr → Bool
  | .regexp .. => true
  | _ => false

/-- The text of a number literal. -/
def numberText? : Expr → Option String
  | .number _ text => some text
  | _ => none

/-- The integer that a number literal names, or a number literal after `-`,
such as `-1`. A literal is that integer whatever the model of numbers, as it
is for `xs[0]`. -/
def intLiteral? : Expr → Option Int
  | .number _ text => numberLiteral text
  | .unary _ .neg (.number _ text) => (numberLiteral text).map (- ·)
  | _ => none

/-- The start of a counted loop: an integer literal, perhaps after `-`, as
its integer. `-0` is not one, because its value is `-0` and not `0`. -/
def countStart? : Expr → Option Int
  | .number _ text => numberLiteral text
  | .unary _ .neg (.number _ text) => (numberLiteral text).bind fun k => if k == 0 then none else some (-k)
  | _ => none

/-- `items.at(k)` (`Array.prototype.at`, ECMA-262 §23.1.3.1), where `k` is
the integer of the argument: a negative `k` counts from the end. An index
outside the array gives `undefined`. -/
def atVal (items : List (Val N)) (k : Int) : Val N :=
  elementAt items (some (if 0 ≤ k then k else items.length + k))

/-- A relative index into an array of `len` elements, as `slice` reads its
arguments: a negative `k` counts from the end, and the result is clamped to
`0` and `len`. It is `JSNumber.clampIndex`, which the output also calls, so
the two cannot drift apart. -/
def relIndex (len : Nat) (k : Int) : Nat := JSNumber.clampIndex len k

/-- `items.slice(start, stop)` (`Array.prototype.slice`, ECMA-262
§23.1.3.28), where `start` and `stop` are the integers of the arguments: the
elements from `start` up to `stop`, or to the end when `stop` is none. It is
`JSNumber.sliceInt`, which the output calls for a slice with a bound that is
not a literal. -/
def sliceList {α : Type} (items : List α) (start : Int) (stop : Option Int) : List α :=
  JSNumber.sliceInt items start stop

/-- The comparator `cmp` is consistent for `items` (ECMA-262 §23.1.3.30.1):
for every pair of elements it gives a sign, the sign for `(b, a)` is the
reverse of the sign for `(a, b)`, and "`a` does not come after `b`" is
transitive. These are the conditions that the spec lists, with the order
between `<` and `=` made explicit. They make "does not come after" a total
preorder, and then exactly one order of the elements is sorted and stable. -/
def consistentOn {α : Type} (cmp : α → α → Option Ordering) (items : List α) : Bool :=
  items.all fun a => items.all fun b =>
    (cmp a b).isSome && cmp b a == (cmp a b).map Ordering.swap &&
      items.all fun c => !(cmp a b != some .gt && cmp b c != some .gt) || cmp a c != some .gt

/-- A comparator is consistent on every finite input list. -/
def Consistent {α : Type} (cmp : α → α → N) : Prop :=
  ∀ items, consistentOn (fun a b => JSNumber.compareSign (cmp a b)) items = true

/-- The elements of `items` in the order that `Array.prototype.sort` gives
them with the comparator `cmp` (SortIndexedProperties, ECMA-262
§23.1.3.30.1). An element comes after another only when `cmp` says that it
is greater, so equal elements keep their order: the sort is stable, as the
spec has required since ES2019. The spec leaves the order to the engine when
the comparator is not consistent for the elements, so the subset gives none
there. -/
def sortValues {α : Type} (cmp : α → α → Option Ordering) (items : List α) : Option (List α) :=
  if consistentOn cmp items then some (items.mergeSort fun a b => cmp a b != some .gt) else none


/-! ### Calls that can throw inside larger expressions

JS evaluates the operands of an expression in order, and a call that throws
ends the statement at once (ECMA-262 §13.15.2 and §13.3.6.1, and the
completion records of §6.2.4). The model rewrites each statement so that such
a call stands on its own: `const r0' = f(x)` before the statement, which then
reads `r0'` in its place. Every operand that JS evaluates before the call
moves out the same way, so the rewritten statements run the same operations
in the same order as the source. A statement whose whole value is a call
keeps it, because the statement already passes what the call throws on.

The translator rewrites a function body with the same function before it
translates it, so the body it translates is the body the model runs. Which
calls move depends on which functions can throw, and the model decides that
from the module alone (`mayThrow`): a function whose body has a `throw`, or
calls a function of the module that can throw, can throw. A name that the
module does not declare as a function, such as an imported function, does
not count, so a call of it stays where it is. The translator then refuses
such a call inside a larger expression when the function can throw.

JS has no `'` in a name, so no hoisted name hides a name of the source. -/


/-- The interpreter does not model readonly `message`, `stack` or `__proto__`
fields. Plain constructor parameters do not create fields and may use those
names. -/
def errorCtorSupported : Option ErrorCtor → Bool
  | none => true
  | some (ps, _, _) => ps.all fun p =>
      !(p.readonly && ["message", "stack", "__proto__"].contains p.param.name)

/-- The constructor of the error class `name` among the declarations `ds`,
when one declares it: its parameters and its message, or none for a class
without a constructor. -/
def errorClassOfDecls (name : String) : List Decl → Option (Option ErrorCtor)
  | [] => none
  | .errorClass _ _ n ctor :: ds =>
    if n == name then
      some ctor
    else errorClassOfDecls name ds
  | _ :: ds => errorClassOfDecls name ds

/-- The constructor of the error class `name` of `m`, when `m` declares one. -/
def errorClassOf (m : Module) (name : String) : Option (Option ErrorCtor) :=
  errorClassOfDecls name m.decls

/-- The parameters of the constructor `ctor` of an error class. -/
def ctorParams : Option ErrorCtor → List CtorParam
  | none => []
  | some (ps, _) => ps

/-- An own name property exists only when the constructor assigns it.
Otherwise the error inherits `"Error"` from Error.prototype. -/
def ctorName (ctor : Option ErrorCtor) : Option String :=
  ctor.bind fun (_, _, name) => name

def errorNameFields {N : Type} (name : Option String) : List (String × Val N) :=
  name.toList.map fun n => ("name", .str (JSString.ofString n))

/-- The fields of an error made by the constructor `ctor`, from the values
of its arguments: each `readonly` parameter, with its argument. The other
arguments have served the message already, which `Stmt.hoisted` wrote over
them. -/
def fieldArgs {α : Type} (ctor : Option ErrorCtor) (args : List α) : List (String × α) :=
  ((ctorParams ctor).zip args).filterMap fun (p, a) => if p.readonly then some (p.param.name, a) else none

mutual

/-- `e` with each name of `σ` replaced by its expression. The message of an
error class is written over its constructor's parameters. An arrow function
inside `e` binds its own parameters, so the substitution stops at them. Each
replacement is a literal or a hoisted name, which no binder of the source
can bind, so no binder captures one. -/
def Expr.subst (σ : List (String × Expr)) : Expr → Expr
  | .ident s n => match σ.lookup n with | some e => e | none => .ident s n
  | .number s t => .number s t
  | .bigint s t => .bigint s t
  | .string s v => .string s v
  | .regexp s v target fl => .regexp s v target fl
  | .bool s b => .bool s b
  | .null s => .null s
  | .this s => .this s
  | .array s es => .array s (Expr.substList σ es)
  | .object s ps => .object s (Property.substList σ ps)
  | .paren s e => .paren s (Expr.subst σ e)
  | .member s e n => .member s (Expr.subst σ e) n
  | .optMember s e n => .optMember s (Expr.subst σ e) n
  | .index s a b => .index s (Expr.subst σ a) (Expr.subst σ b)
  | .optIndex s a b => .optIndex s (Expr.subst σ a) (Expr.subst σ b)
  | .call s c args => .call s (Expr.subst σ c) (Expr.substList σ args)
  | .unary s op e => .unary s op (Expr.subst σ e)
  | .prefix s op e => .prefix s op (Expr.subst σ e)
  | .postfix s op e => .postfix s op (Expr.subst σ e)
  | .binary s op a b => .binary s op (Expr.subst σ a) (Expr.subst σ b)
  | .cond s t a b => .cond s (Expr.subst σ t) (Expr.subst σ a) (Expr.subst σ b)
  | .assign s op t v => .assign s op (Expr.subst σ t) (Expr.subst σ v)
  | .arrow s p ps body =>
    .arrow s p ps (Expr.subst (σ.filter fun (n, _) => !(ps.flatMap Param.boundNames).contains n) body)
  -- Statement bodies are not substituted here.
  | .arrowBlock s p ps body => .arrowBlock s p ps body
  | .asConst s e => .asConst s (Expr.subst σ e)
  | .satisfies s e t => .satisfies s (Expr.subst σ e) t
  | .new s c ts args => .new s c ts (Expr.substList σ args)
  | .spread s e => .spread s (Expr.subst σ e)

def Expr.substList (σ : List (String × Expr)) : List Expr → List Expr
  | [] => []
  | e :: es => Expr.subst σ e :: Expr.substList σ es

def Property.substList (σ : List (String × Expr)) : List Property → List Property
  | [] => []
  | .shorthand s n :: ps =>
    -- `{ n }` reads `n`, so it becomes `{ n: e }` when `σ` replaces `n`.
    (match σ.lookup n with
      | some e => Property.keyValue s (.ident n) e
      | none => Property.shorthand s n) :: Property.substList σ ps
  | .keyValue s k v :: ps => Property.keyValue s k (Expr.subst σ v) :: Property.substList σ ps
  | .spread s v :: ps => Property.spread s (Expr.subst σ v) :: Property.substList σ ps

end

/-- The name of the `k`-th value that a function body hoists: `r0'`, `r1'`, … -/
def hoistName (k : Nat) : String := s!"r{k}'"

mutual

/-- The names of the functions that `e` calls, anywhere in it. -/
def Expr.callNames : Expr → List String
  | .regexp .. => []
  | .ident .. | .number .. | .bigint .. | .string .. | .bool .. | .null _ | .this _ => []
  | .array _ es => Expr.callNamesList es
  | .object _ ps => Property.callNamesList ps
  | .paren _ e | .member _ e _ | .optMember _ e _ | .unary _ _ e | .prefix _ _ e | .postfix _ _ e
  | .spread _ e | .asConst _ e | .satisfies _ e _ => Expr.callNames e
  | .index _ a b | .optIndex _ a b | .binary _ _ a b | .assign _ _ a b => Expr.callNames a ++ Expr.callNames b
  | .call _ (.ident _ name) args => name :: Expr.callNamesList args
  | .call _ c args => Expr.callNames c ++ Expr.callNamesList args
  | .cond _ a b c => Expr.callNames a ++ Expr.callNames b ++ Expr.callNames c
  | .arrow _ _ _ body => Expr.callNames body
  | .arrowBlock _ _ _ body => Stmt.callNames body
  | .new _ _ _ args => Expr.callNamesList args

def Expr.callNamesList : List Expr → List String
  | [] => []
  | e :: es => Expr.callNames e ++ Expr.callNamesList es

def Property.callNamesList : List Property → List String
  | [] => []
  | .shorthand .. :: ps => Property.callNamesList ps
  | .keyValue _ _ v :: ps | .spread _ v :: ps => Expr.callNames v ++ Property.callNamesList ps


/-- The names of the functions that `s` calls, anywhere in it. -/
def Stmt.callNames : Stmt → List String
  | .tryCatch _ b _ h => Stmt.callNames b ++ Stmt.callNames h
  | .varDecl _ { init := some e, .. } | .destructure _ _ _ _ e | .objectDestructure _ _ _ _ e | .exprStmt _ e | .returnStmt _ (some e)
  | .throwStmt _ e => Expr.callNames e
  | .varDecl _ { init := none, .. } | .returnStmt _ none | .breakStmt _ | .continueStmt _ | .empty _ => []
  | .ifStmt _ t a (some b) => Expr.callNames t ++ Stmt.callNames a ++ Stmt.callNames b
  | .ifStmt _ t a none => Expr.callNames t ++ Stmt.callNames a
  | .forOfStmt _ _ _ e body | .forOfPattern _ _ _ e body | .whileStmt _ e body => Expr.callNames e ++ Stmt.callNames body
  | .forStmt _ init test update body =>
    (match init with | some { init := some e, .. } => Expr.callNames e | _ => []) ++
      (match test with | some e => Expr.callNames e | none => []) ++
      (match update with | some e => Expr.callNames e | none => []) ++ Stmt.callNames body
  | .block _ ss => Stmt.callNamesList ss
  | .switchStmt _ d cs => Expr.callNames d ++ Stmt.callNamesClauses cs
  -- A local function runs where it is called, and its calls with it.
  | .funDecl _ _ _ _ _ body => Stmt.callNames body

def Stmt.callNamesList : List Stmt → List String
  | [] => []
  | s :: ss => Stmt.callNames s ++ Stmt.callNamesList ss

def Stmt.callNamesClauses : List (Option Expr × List Stmt) → List String
  | [] => []
  | (t, ss) :: cs =>
    (match t with | some e => Expr.callNames e | none => []) ++ Stmt.callNamesList ss ++ Stmt.callNamesClauses cs

end

mutual

/-- `s` holds a `throw` statement. -/
def Stmt.hasThrow : Stmt → Bool
  | .tryCatch .. => true
  | .throwStmt .. => true
  | .ifStmt _ _ a (some b) => Stmt.hasThrow a || Stmt.hasThrow b
  | .ifStmt _ _ a none => Stmt.hasThrow a
  | .forOfStmt _ _ _ _ body | .forOfPattern _ _ _ _ body | .forStmt _ _ _ _ body | .whileStmt _ _ body =>
    Stmt.hasThrow body
  | .block _ ss => Stmt.hasThrowList ss
  | .switchStmt _ _ cs => Stmt.hasThrowClauses cs
  -- A `throw` in a local function throws from the function that calls it.
  | .funDecl _ _ _ _ _ body => Stmt.hasThrow body
  -- `a ** b` with an exponent that is not a literal throws a `RangeError`
  -- when `b` is negative.
  | .varDecl _ { init := some e, .. } | .returnStmt _ (some e) => Expr.mayRangeError e
  | .varDecl .. | .destructure .. | .objectDestructure .. | .exprStmt .. | .returnStmt .. | .breakStmt _ | .continueStmt _
  | .empty _ => false

def Stmt.hasThrowList : List Stmt → Bool
  | [] => false
  | s :: ss => Stmt.hasThrow s || Stmt.hasThrowList ss

def Stmt.hasThrowClauses : List (Option Expr × List Stmt) → Bool
  | [] => false
  | (_, ss) :: cs => Stmt.hasThrowList ss || Stmt.hasThrowClauses cs

end

/-- The body of the function `name` of `m`, if `m` declares one. -/
def functionBody (m : Module) (name : String) : Option Stmt :=
  m.decls.findSome? fun
    | .function _ _ n _ _ _ body => if n == name then some body else none
    | _ => none

/-- `name` is a function of `m` that can throw, as far as `fuel` calls deep:
its body has a `throw`, or calls a function of `m` that can throw. -/
def mayThrowIn (m : Module) : Nat → String → Bool
  | 0, _ => false
  | fuel + 1, name =>
    match functionBody m name with
    | none => false
    | some body => Stmt.hasThrow body || (Stmt.callNames body).any (mayThrowIn m fuel)

/-- `name`, called from `m`, is a function that can throw. A chain of calls
through the functions of `m` is at most as long as the module, so that many
steps decide it. -/
def mayThrow (m : Module) (name : String) : Bool := mayThrowIn m (m.decls.length + 1) name

/-- The type argument that `Stmt.hoisted` puts on `new C(message, args)` when
it rewrites `throw new C(args)` for an error class `C`. No construction of
the source has it, because the parser reads no type named by a quote. So a
source `new C(…)` with one argument more than the constructor takes cannot
pass for a rewritten one. -/
def hoistedMark : TypeExpr := .keyword default "'"

/-- Whether `typeArgs` carries the mark that `Stmt.hoisted` puts on an error
class construction. The source parser cannot read a quote as a keyword. -/
def hasHoistedMark : List TypeExpr → Bool
  | [.keyword _ "'"] => true
  | _ => false

/-- `e` is a name or a literal, which hoisting would only rename. -/
def Expr.isAtom : Expr → Bool
  | .regexp .. => true
  | .ident .. | .number .. | .bigint .. | .string .. | .bool .. | .null _ => true
  | _ => false

mutual

/-- `e` is a literal whose parts are all literals: it reads no local and runs
no call, so where it runs changes nothing that the model observes. Such an
operand stays in place, because its type comes from its position. -/
def Expr.isClosedLiteral : Expr → Bool
  | .regexp .. => true
  | .number .. | .bigint .. | .string .. | .bool .. | .null _ => true
  | .unary _ .neg (.number ..) | .unary _ .neg (.bigint ..) => true
  | .paren _ e => Expr.isClosedLiteral e
  | .array _ es => Expr.isClosedLiteralList es
  | .object _ ps => Property.isClosedLiteralList ps
  | _ => false

def Expr.isClosedLiteralList : List Expr → Bool
  | [] => true
  | e :: es => Expr.isClosedLiteral e && Expr.isClosedLiteralList es

def Property.isClosedLiteralList : List Property → Bool
  | [] => true
  | .keyValue _ _ v :: ps => Expr.isClosedLiteral v && Property.isClosedLiteralList ps
  | .shorthand .. :: _ | .spread .. :: _ => false

end

mutual

/-- `e` holds a call of a function that `thr` says can throw, in a place that
JS evaluates whenever it evaluates `e`. A call in a branch of `?:`, after
`&&`, `||` or `??`, or in an arrow function may not run, so it stays where
it is. -/
def Expr.hoists (thr : String → Bool) : Expr → Bool
  | .regexp .. | .ident .. | .number .. | .bigint .. | .string .. | .bool .. | .null _ | .this _ | .arrow .. | .arrowBlock .. => false
  | .array _ es => Expr.hoistsList thr es
  | .object _ ps => Property.hoistsList thr ps
  | .paren _ e | .member _ e _ | .optMember _ e _ | .unary _ _ e | .prefix _ _ e | .postfix _ _ e
  | .spread _ e | .asConst _ e | .satisfies _ e _ => Expr.hoists thr e
  | .index _ a b | .optIndex _ a b | .assign _ _ a b => Expr.hoists thr a || Expr.hoists thr b
  | .binary _ .and a _ | .binary _ .or a _ | .binary _ .coalesce a _ => Expr.hoists thr a
  | .binary _ _ a b => Expr.hoists thr a || Expr.hoists thr b
  | .call _ (.ident _ name) args => thr name || Expr.hoistsList thr args
  | .call _ c args => Expr.hoists thr c || Expr.hoistsList thr args
  | .cond _ t _ _ => Expr.hoists thr t
  | .new _ _ _ args => Expr.hoistsList thr args

def Expr.hoistsList (thr : String → Bool) : List Expr → Bool
  | [] => false
  | e :: es => Expr.hoists thr e || Expr.hoistsList thr es

def Property.hoistsList (thr : String → Bool) : List Property → Bool
  | [] => false
  | .shorthand .. :: ps => Property.hoistsList thr ps
  | .keyValue _ _ v :: ps | .spread _ v :: ps => Expr.hoists thr v || Property.hoistsList thr ps

end

/-- What hoisting has produced so far: the declarations to put before the
statement, in order, and the number of the next name. -/
structure Hoisted where
  decls : List Stmt
  next : Nat

/-- Bind `e` to a fresh name before the statement, whatever `e` is. -/
def Hoisted.fresh (h : Hoisted) (e : Expr) : Expr × Hoisted :=
  let name := hoistName h.next
  (.ident (Expr.span e) name,
    { decls := h.decls ++ [.varDecl (Expr.span e) { kind := .const, name, type := none, init := some e }],
      next := h.next + 1 })

/-- Bind `e` to a fresh name before the statement, and read the name in its
place. An atom stays as it is, and so does a literal whose parts are all
literals. -/
def Hoisted.bind (h : Hoisted) (e : Expr) : Expr × Hoisted :=
  if Expr.isAtom e || Expr.isClosedLiteral e then (e, h) else h.fresh e

/-- An argument of an error class's constructor: a literal stays, and any
other argument, a name among them, moves out to a fresh name. The message
is then written over literals and hoisted names, which no binder of the
source can bind. -/
def Hoisted.bindArg (h : Hoisted) (e : Expr) : Expr × Hoisted :=
  if Expr.isClosedLiteral e then (e, h) else h.fresh e

/-- An operand that JS evaluates before a call that can throw, after its own
calls have moved out: it moves out whole, so that it still runs before them.
An arrow function stays, and a spread moves its value. -/
def Hoisted.bindOperand (h : Hoisted) : Expr → Expr × Hoisted
  | .arrow s p ps body => (.arrow s p ps body, h)
  | .spread s e => let (e', h) := h.bind e; (.spread s e', h)
  | e => h.bind e

mutual

/-- Hoist the calls out of `e` that `thr` says can throw: each moves to a
declaration before the statement, with every operand that JS evaluates
before it, and `e` reads the names in their place. -/
def Expr.hoist (thr : String → Bool) (cls : String → Option (Option ErrorCtor)) (h : Hoisted) :
    Expr → Expr × Hoisted
  | .call s (.ident sn name) args =>
    let (args', h) := Expr.hoistOperands thr cls h args
    if thr name then h.bind (.call s (.ident sn name) args') else (.call s (.ident sn name) args', h)
  | .call s (.member ms recv mname) args =>
    -- The receiver of a method is evaluated before the arguments.
    let (recv', h) := Expr.hoist thr cls h recv
    let (recv', h) := if Expr.hoistsList thr args then h.bindOperand recv' else (recv', h)
    let (args', h) := Expr.hoistOperands thr cls h args
    (.call s (.member ms recv' mname) args', h)
  | .call s c args =>
    let (c', h) := Expr.hoist thr cls h c
    let (args', h) := Expr.hoistOperands thr cls h args
    (.call s c' args', h)
  | .array s es => let (es', h) := Expr.hoistOperands thr cls h es; (.array s es', h)
  | .object s ps => let (ps', h) := Property.hoistOperands thr cls h ps; (.object s ps', h)
  | .paren s e => let (e', h) := Expr.hoist thr cls h e; (.paren s e', h)
  | .member s e n => let (e', h) := Expr.hoist thr cls h e; (.member s e' n, h)
  | .optMember s e n => let (e', h) := Expr.hoist thr cls h e; (.optMember s e' n, h)
  | .optIndex s a b => let (a', h) := Expr.hoist thr cls h a; (.optIndex s a' b, h)
  | .unary s op e => let (e', h) := Expr.hoist thr cls h e; (.unary s op e', h)
  | .spread s e => let (e', h) := Expr.hoist thr cls h e; (.spread s e', h)
  | .asConst s e => let (e', h) := Expr.hoist thr cls h e; (.asConst s e', h)
  | .satisfies s e t => let (e', h) := Expr.hoist thr cls h e; (.satisfies s e' t, h)
  | .index s a b =>
    let (a', h) := Expr.hoist thr cls h a
    let (a', h) := if Expr.hoists thr b then h.bindOperand a' else (a', h)
    let (b', h) := Expr.hoist thr cls h b
    (.index s a' b', h)
  | .binary s .and a b => let (a', h) := Expr.hoist thr cls h a; (.binary s .and a' b, h)
  | .binary s .or a b => let (a', h) := Expr.hoist thr cls h a; (.binary s .or a' b, h)
  | .binary s .coalesce a b => let (a', h) := Expr.hoist thr cls h a; (.binary s .coalesce a' b, h)
  | .binary s op a b =>
    let (a', h) := Expr.hoist thr cls h a
    let (a', h) := if Expr.hoists thr b then h.bindOperand a' else (a', h)
    let (b', h) := Expr.hoist thr cls h b
    (.binary s op a' b', h)
  | .assign s op target value => let (v', h) := Expr.hoist thr cls h value; (.assign s op target v', h)
  | .cond s t a b => let (t', h) := Expr.hoist thr cls h t; (.cond s t' a b, h)
  -- `new C(args)` for an error class `C` of the file: each argument moves out
  -- to a name, and the message of the class, written over those names,
  -- comes first: `new C(message, args)`, with `hoistedMark` as the type
  -- argument. So the statement that runs the constructor needs no scope of
  -- its own. A construction with the wrong number of arguments stays as it
  -- is, and so has no mark. An inherited Error constructor accepts no
  -- arguments too, which gives it the empty message.
  | .new s c ts args =>
    match cls c with
    | some ctor =>
      let (args', h) := Expr.hoistAtoms thr cls h args
      if ts.isEmpty then
        match ctor with
        | none =>
          if args'.isEmpty then (.new s c [hoistedMark] [.string s ""], h)
          else if args'.length == 1 then (.new s c [hoistedMark] args', h)
          else (.new s c ts args', h)
        | some (params, message, _) =>
          if params.length == args'.length then
            (.new s c [hoistedMark] (Expr.subst ((params.map (·.param.name)).zip args') message :: args'), h)
          else (.new s c ts args', h)
      else (.new s c ts args', h)
    | none => let (args', h) := Expr.hoistOperands thr cls h args; (.new s c ts args', h)
  | e => (e, h)
termination_by structural e => e

/-- The arguments of an error class's constructor: each that is not a
literal moves out to a name, after its own calls. -/
def Expr.hoistAtoms (thr : String → Bool) (cls : String → Option (Option ErrorCtor))
    (h : Hoisted) : List Expr → List Expr × Hoisted
  | [] => ([], h)
  | e :: es =>
    let (e', h) := Expr.hoist thr cls h e
    let (e', h) := h.bindArg e'
    let (es', h) := Expr.hoistAtoms thr cls h es
    (e' :: es', h)
termination_by structural es => es

/-- Hoist the calls out of operands that JS evaluates in order. An operand
before the last one that holds such a call moves out whole, after its own
calls, so that it still runs before them. -/
def Expr.hoistOperands (thr : String → Bool) (cls : String → Option (Option ErrorCtor))
    (h : Hoisted) : List Expr → List Expr × Hoisted
  | [] => ([], h)
  | e :: es =>
    let (e', h) := Expr.hoist thr cls h e
    let (e', h) := if Expr.hoistsList thr es then h.bindOperand e' else (e', h)
    let (es', h) := Expr.hoistOperands thr cls h es
    (e' :: es', h)
termination_by structural es => es

/-- The values of the properties of an object literal, in order. -/
def Property.hoistOperands (thr : String → Bool) (cls : String → Option (Option ErrorCtor))
    (h : Hoisted) : List Property → List Property × Hoisted
  | [] => ([], h)
  | p :: ps =>
    let later := Property.hoistsList thr ps
    let (p', h) := match p with
      | .shorthand s n => (Property.shorthand s n, h)
      | .keyValue s k v =>
        let (v', h) := Expr.hoist thr cls h v
        let (v', h) := if later then h.bindOperand v' else (v', h)
        (Property.keyValue s k v', h)
      | .spread s v =>
        let (v', h) := Expr.hoist thr cls h v
        let (v', h) := if later then h.bindOperand v' else (v', h)
        (Property.spread s v', h)
    let (ps', h) := Property.hoistOperands thr cls h ps
    (p' :: ps', h)
termination_by structural ps => ps

end

/-- Hoist the calls out of the value of a statement. A value that is itself
a call keeps it, after the calls in its arguments, because the statement
passes what the call throws on. -/
def Expr.hoistValue (thr : String → Bool) (cls : String → Option (Option ErrorCtor))
    (h : Hoisted) : Expr → Expr × Hoisted
  | .call s (.ident sn name) args =>
    let (args', h) := Expr.hoistOperands thr cls h args
    (.call s (.ident sn name) args', h)
  | e => Expr.hoist thr cls h e

/-- The body of a loop or a branch, from the statements that replace its
one statement `s`. When hoisting adds declarations before it, a block holds
them, as the body of a loop does. -/
def asBody (s : Stmt) : List Stmt → Stmt
  | [s'] => s'
  | ss => .block (Stmt.span s) ss

mutual

/-- The statements of a body with the calls that can throw hoisted out of
their statements, numbering the fresh names from `k` on. -/
def Stmt.hoistList (thr : String → Bool) (cls : String → Option (Option ErrorCtor)) (k : Nat) :
    List Stmt → List Stmt × Nat
  | [] => ([], k)
  | s :: ss =>
    let (ds, k) := Stmt.hoistOne thr cls k s
    let (ss', k) := Stmt.hoistList thr cls k ss
    (ds ++ ss', k)
termination_by structural ss => ss

/-- One statement, as the statements that replace it: the hoisted
declarations, then the statement with the names in place of the calls. -/
def Stmt.hoistOne (thr : String → Bool) (cls : String → Option (Option ErrorCtor)) (k : Nat) :
    Stmt → List Stmt × Nat
  | .varDecl s ⟨kind, name, type, some e⟩ =>
    let (e', h) := Expr.hoistValue thr cls ⟨[], k⟩ e
    (h.decls ++ [.varDecl s ⟨kind, name, type, some e'⟩], h.next)
  | .destructure s kind p t e =>
    let (e', h) := Expr.hoistValue thr cls ⟨[], k⟩ e
    (h.decls ++ [.destructure s kind p t e'], h.next)
  | .objectDestructure s kind p t e =>
    let (e', h) := Expr.hoistValue thr cls ⟨[], k⟩ e
    (h.decls ++ [.objectDestructure s kind p t e'], h.next)
  | .returnStmt s (some e) =>
    let (e', h) := Expr.hoistValue thr cls ⟨[], k⟩ e
    (h.decls ++ [.returnStmt s (some e')], h.next)
  | .exprStmt s e =>
    let (e', h) := Expr.hoist thr cls ⟨[], k⟩ e
    -- `f(x);`, where `f` can throw: the declaration that the hoisting adds
    -- makes the call, and reading its fresh name again would do nothing.
    match e, e' with
    | .call _ (.ident _ _) _, .ident .. => (h.decls, h.next)
    | _, _ => (h.decls ++ [.exprStmt s e'], h.next)
  | .throwStmt s e =>
    let (e', h) := Expr.hoist thr cls ⟨[], k⟩ e
    (h.decls ++ [.throwStmt s e'], h.next)
  | .ifStmt s t a b =>
    let (t', h) := Expr.hoist thr cls ⟨[], k⟩ t
    let (as, k) := Stmt.hoistOne thr cls h.next a
    match b with
    | some b =>
      let (bs, k) := Stmt.hoistOne thr cls k b
      (h.decls ++ [.ifStmt s t' (asBody a as) (some (asBody b bs))], k)
    | none => (h.decls ++ [.ifStmt s t' (asBody a as) none], k)
  | .forOfStmt s kind x e body =>
    let (e', h) := Expr.hoist thr cls ⟨[], k⟩ e
    let (bs, k) := Stmt.hoistOne thr cls h.next body
    (h.decls ++ [.forOfStmt s kind x e' (asBody body bs)], k)
  | .forOfPattern s kind p e body =>
    let (e', h) := Expr.hoist thr cls ⟨[], k⟩ e
    let (bs, k) := Stmt.hoistOne thr cls h.next body
    (h.decls ++ [.forOfPattern s kind p e' (asBody body bs)], k)
  -- JS evaluates the test and the update of a counted loop before each run,
  -- so a call in them stays where it is.
  | .forStmt s init test update body =>
    let (bs, k) := Stmt.hoistOne thr cls k body
    ([.forStmt s init test update (asBody body bs)], k)
  | .whileStmt s t body =>
    let (bs, k) := Stmt.hoistOne thr cls k body
    ([.whileStmt s t (asBody body bs)], k)
  | .block s ss =>
    let (ss', k) := Stmt.hoistList thr cls k ss
    ([.block s ss'], k)
  | .tryCatch s b n h =>
    let (bs, k) := Stmt.hoistOne thr cls k b
    let (hs, k) := Stmt.hoistOne thr cls k h
    ([.tryCatch s (asBody b bs) n (asBody h hs)], k)
  | .switchStmt s d cs =>
    let (d', h) := Expr.hoist thr cls ⟨[], k⟩ d
    let (cs', k) := Stmt.hoistClauses thr cls h.next cs
    (h.decls ++ [.switchStmt s d' cs'], k)
  | s => ([s], k)
termination_by structural s => s

def Stmt.hoistClauses (thr : String → Bool) (cls : String → Option (Option ErrorCtor)) (k : Nat) :
    List (Option Expr × List Stmt) → List (Option Expr × List Stmt) × Nat
  | [] => ([], k)
  | (t, ss) :: cs =>
    let (ss', k) := Stmt.hoistList thr cls k ss
    let (cs', k) := Stmt.hoistClauses thr cls k cs
    ((t, ss') :: cs', k)
termination_by structural cs => cs

end

/-- A function body with the calls that can throw hoisted out of its
statements. The model runs this body, and the translator translates it. -/
def Stmt.hoisted (thr : String → Bool) (cls : String → Option (Option ErrorCtor)) : Stmt → Stmt
  | .block s ss => .block s (Stmt.hoistList thr cls 0 ss).1
  | s => s

/-- The functions of the declarations `ds`, by name, where `thr` says which
functions can throw: their parameters and their body, with the calls that
can throw hoisted out of its statements. -/
def preparedBody (thr : String → Bool) (cls : String → Option (Option ErrorCtor))
    (guards : List (String × GuardTest))
    (params : List Param) (ret : Option TypeExpr) (body : Stmt) : Stmt :=
  Lexical.markStmt (Stmt.hoisted thr cls (guardedBody guards params ret
    (match borrowCandidate? params ret body with
      | some _ => body.borrowBody ret (borrowResultName (params.map (·.name)) body)
      | none => body)))

def functionsIn (thr : String → Bool) (cls : String → Option (Option ErrorCtor))
    (guards : List (String × GuardTest))
    (ds : List Decl) : List (String × List String × Stmt) :=
  ds.filterMap fun
    | .function _ _ name _ params ret body =>
      some (name, params.map (·.name), preparedBody thr cls guards params ret body)
    | _ => none

/-- Borrow signatures checked in declaration order. A forwarding function
must put each of its maps at a borrowed argument index of an earlier
checked callee. Imports and generic functions are outside this borrow case. -/
def moduleBorrows (file : Module) : List (String × List Nat) :=
  file.decls.foldl (fun borrows decl =>
    match decl with
    | .function _ _ name [] ps ret body =>
      match borrowParam? borrows ps ret body with
      | some is => borrows ++ [(name, is)]
      | none => borrows
    | _ => borrows) []

/-- The functions whose calls `Stmt.hoisted` moves into declarations of
their own: those that can throw, except a borrowing function. A call of a
borrowing function stays a statement, because only the statement copies
the changed maps back (`execStmt`). -/
def hoistThrows (m : Module) (name : String) : Bool :=
  mayThrow m name && ((moduleBorrows m).lookup name).isNone

/-- The functions of the module, by name. -/
def functions (m : Module) : List (String × List String × Stmt) :=
  functionsIn (hoistThrows m) (errorClassOf m) (guardTests m) m.decls

/-! ### Programs of several files

A program is a list of files, each with its path and its module. In the
subset a file declares only functions, types and string enums. The only code
it runs of its own makes the object of each enum, when the file loads and so
before any function of the program runs. So an import binds a name to a
function or an enum of another file and does nothing else (ECMA-262
§16.2.1.6, `InitializeEnvironment`). A call looks up the name in the file
that runs: first among its own functions, then among the names it imports. A
name that no variable binds is looked up the same way among the enums. -/

/-- A program: the path of each file, and its module. -/
abbrev Program := List (String × Module)

/-- Where code runs: a program, and the file whose code it is. -/
structure Scope where
  program : Program
  file : String

/-- `path` with `.` and `..` segments resolved, or none when `..` would leave
the root. -/
def normalizeSegments : List String → List String → Option (List String)
  | acc, [] => some acc
  | acc, "." :: rest => normalizeSegments acc rest
  | acc, ".." :: rest => if acc.isEmpty then none else normalizeSegments acc.dropLast rest
  | acc, s :: rest => if s.isEmpty then none else normalizeSegments (acc ++ [s]) rest

/-- The pieces of `chars` between the slashes, each reversed onto `acc`
first. -/
def splitPathChars : List Char → List Char → List (List Char)
  | [], acc => [acc.reverse]
  | c :: rest, acc => if c == '/' then acc.reverse :: splitPathChars rest [] else splitPathChars rest (c :: acc)

/-- The segments of a path, the pieces between its slashes, as
`path.splitOn "/"` gives them. The certificate of a file with imports runs
the translator in the kernel, which evaluates lists of characters but not
`String.splitOn`. `Coverage.splitPath_eq_splitOn` proves that the two agree. -/
def splitPath (path : String) : List String :=
  (splitPathChars path.toList []).map String.ofList

/-- The file that `import … from source` in `file` names: `source` relative to
the directory of `file`. The source must name the `.ts` file itself, as
Node's type stripping requires and a bundler accepts, so that the import
names the same file wherever the code runs. Node reads a source as a URL, so
a source with `%`, `?`, `#` or `\` names no file here: a percent escape, a
query, a fragment and a backslash mean something else there. So does a source
whose last segment is not the file's name, such as `"./b.ts/."`, which names
a directory there. Any other source names no file of the program. -/
def resolvePath (file source : String) : Option String := do
  if source.toList.any fun c => c == '%' || c == '?' || c == '#' || c == '\\' then none
  let segments := splitPath source
  unless segments.head? == some "." || segments.head? == some ".." do none
  let raw ← segments.getLast?
  unless raw.endsWith ".ts" && raw != ".ts" do none
  let dir ← normalizeSegments [] (splitPath file).dropLast
  let path ← normalizeSegments dir segments
  return "/".intercalate path

/-- `m` declares a function named `name`. -/
def declaresFunction (m : Module) (name : String) : Bool :=
  m.decls.any fun
    | .function _ _ n _ _ _ _ => n == name
    | _ => false

/-- The function of `m` that `m` exports as `name`: a function with `export`
before it, or else the first function that an export list without `from`
exports as `name`, `export { name }` or `export { f as name }`. -/
def exportedFunction (m : Module) (name : String) : Option String :=
  if m.decls.any (fun
    | .function _ true n _ _ _ _ => n == name
    | _ => false) then some name
  else m.decls.findSome? fun
    | .exports _ names none => names.findSome? fun n =>
      if !n.typeOnly && n.binding == name && declaresFunction m n.name then some n.name else none
    | _ => none

/-- The file that a re-export of `m`, the module of `file`, names `name`
from, and the name that file exports it as: the first
`export { name } from "source"` or `export { other as name } from "source"`
without `type`. -/
def reexportSource (file : String) (m : Module) (name : String) : Option (String × String) :=
  m.decls.findSome? fun
    | .exports _ names (some source) =>
      (names.find? fun n => !n.typeOnly && n.binding == name).bind fun n =>
        (resolvePath file source).map (·, n.name)
    | _ => none

/-- The function that the file `file` exports as `name`, as `ResolveExport`
finds it (ECMA-262 §16.2.1.6.3): the file's own exported function, or else
what the file it re-exports `name` from exports under the name before `as`.
A re-export binds no name in the file that re-exports it. A cycle of
re-exports resolves to nothing in JS, and here it uses up `fuel`, which is
the number of files of the program, so a chain without a cycle never runs
out. -/
def resolveExport (p : Program) : Nat → String → String → Option DeclRef
  | 0, _, _ => none
  | fuel + 1, file, name => do
    let m ← p.lookup file
    if let some own := exportedFunction m name then return ⟨file, own⟩
    let (target, other) ← reexportSource file m name
    resolveExport p fuel target other

/-- The file that an import of `m`, the module of `file`, names `name` from,
and the name that file exports it as: the first import without `type` that
binds `name`. -/
def importSource (file : String) (m : Module) (name : String) : Option (String × String) :=
  m.decls.findSome? fun
    | .import _ names source =>
      (names.find? fun n => !n.typeOnly && n.binding == name).bind fun n =>
        (resolvePath file source).map (·, n.name)
    | _ => none

/-- The error class of `m` that `m` exports as `name`: a class with `export`
before it, or else one that an export list without `from` names without
`as`. -/
def exportedErrorClass (m : Module) (name : String) : Option String :=
  if m.decls.any (fun
    | .errorClass _ true n _ => n == name
    | _ => false) then some name
  else m.decls.findSome? fun
    | .exports _ names none => names.findSome? fun n =>
      if !n.typeOnly && n.binding == name && n.name == name && (errorClassOf m name).isSome then
        some name
      else none
    | _ => none

/-- The error class that the file `file` exports as `name`, through any
re-exports, with the same cycle bound as function exports (ECMA-262
§16.2.1.6.3, ResolveExport): its origin, the file that declares it and the
name it has there, and its constructor. -/
def resolveExportErrorClass (p : Program) : Nat → String → String → Option (DeclRef × Option ErrorCtor)
  | 0, _, _ => none
  | fuel + 1, file, name => do
    let m ← p.lookup file
    if let some own := exportedErrorClass m name then (errorClassOf m own).map (⟨file, own⟩, ·)
    else
      let (target, other) ← reexportSource file m name
      resolveExportErrorClass p fuel target other

/-- The error class that the name `name` means in `m`, the module of `file`
in `p`: the file's own class, or else the class that the file imports as
`name`. The result is the class's origin, the file that declares it and
the name it has there, and its constructor. The class keeps its identity
across files: `new` makes an error of its origin wherever the code runs,
even when an import renames it with `as`. -/
def errorClassAt (p : Program) (file : String) (m : Module) (name : String) :
    Option (DeclRef × Option ErrorCtor) :=
  ((errorClassOf m name).map (⟨file, name⟩, ·)).orElse fun _ =>
    (importSource file m name).bind fun (target, other) => resolveExportErrorClass p p.length target other

/-- The error class `name` in the file of `s`, its own or an imported one:
its origin and its constructor. -/
def errorClassIn (s : Scope) (name : String) : Option (DeclRef × Option ErrorCtor) :=
  (s.program.lookup s.file).bind fun m => errorClassAt s.program s.file m name

/-- The function that a call of `name` runs, in the file of `s`: the file's
own function, or else the function that the file it imports `name` from
exports under the name before `as`, through any re-exports. -/
def resolve (s : Scope) (name : String) : Option DeclRef := do
  let m ← s.program.lookup s.file
  if (functions m).any (·.1 == name) then return ⟨s.file, name⟩
  let (target, other) ← m.decls.findSome? fun
    | .import _ names source =>
      (names.find? fun n => !n.typeOnly && n.binding == name).bind fun n =>
        (resolvePath s.file source).map (·, n.name)
    | _ => none
  resolveExport s.program s.program.length target other

/-- The names of the module constants that a declaration makes: the name of
a `const`, or each name of a `const` array or object pattern. -/
def declNames : Decl → List String
  | .exportedVar _ c | .stmt (.varDecl _ c) => if c.kind == .const then [c.name] else []
  | .stmt (.destructure _ kind p _ _) => if kind == .const then p.names else []
  | .stmt (.objectDestructure _ kind p _ _) => if kind == .const then p.objectBindingNames else []
  | _ => []

/-- A module's own lexical constant declaration. Its initializer is checked
separately, so an unsupported initializer cannot expose an imported binding
with the same name (ECMA-262 §16.2.1.6, InitializeEnvironment). -/
def constantOf (m : Module) (name : String) : Option Unit :=
  if m.decls.any fun d => (declNames d).contains name then some () else none

/-- The local name exported as `name`, either directly or by a local export
list. A re-export is resolved by `resolveExportConstant`. -/
def exportedConstant (m : Module) (name : String) : Option String :=
  if m.decls.any (fun
    | .exportedVar _ d => d.kind == .const && d.name == name
    | _ => false) then some name
  else m.decls.findSome? fun
    | .exports _ names none => names.findSome? fun n =>
      if !n.typeOnly && n.binding == name && (constantOf m n.name).isSome then
        some n.name
      else none
    | _ => none

/-- Resolve an exported constant through named re-exports, with the same
cycle bound as function exports (ECMA-262 §16.2.1.6.3, ResolveExport). -/
def resolveExportConstant (p : Program) : Nat → String → String → Option DeclRef
  | 0, _, _ => none
  | fuel + 1, file, name => do
    let m ← p.lookup file
    if let some own := exportedConstant m name then return ⟨file, own⟩
    let (target, other) ← reexportSource file m name
    resolveExportConstant p fuel target other

/-- Resolve a constant locally first, then through a value import. A
re-export without an import does not bind a name in its own module. -/
def resolveConstant (s : Scope) (name : String) : Option DeclRef := do
  let m ← s.program.lookup s.file
  if (constantOf m name).isSome then return ⟨s.file, name⟩
  let (target, other) ← m.decls.findSome? fun
    | .import _ names source =>
      (names.find? fun n => !n.typeOnly && n.binding == name).bind fun n =>
        (resolvePath s.file source).map (·, n.name)
    | _ => none
  resolveExportConstant s.program s.program.length target other

mutual

/-- The value of a module constant's initializer. A module evaluates each
lexical declaration once, in source order, with no locals (ECMA-262
§16.2.1.6.4, InitializeEnvironment, and §14.3.1.2). `read` gives the value
of each constant that the module declared before this one. Any other name
has no value here: a later constant is still in its temporal dead zone,
where JS throws a ReferenceError (§9.1.1.1.6). A call has no value either,
so the value never depends on when the module runs. -/
def constantExpr (read : String → Option (Val N)) : Expr → Option (Val N)
  | .ident _ name => read name
  | .number _ text => (numberLiteral text).map (.num ∘ JSNumber.ofSafeInt)
  | .bigint _ text => (bigintLiteral text).map .int
  | .string _ text => some (.str (JSString.ofString text))
  | .bool _ value => some (.bool value)
  | .null _ => some .null
  -- Type stripping removes `as const`.
  | .paren _ e | .asConst _ e => constantExpr read e
  -- Negation uses the number model, so `-0` keeps its sign (§13.5.5).
  | .unary _ .neg arg => do
    match ← constantExpr read arg with
    | .int i => some (.int (-i))
    | .num n => some (.num (JSNumber.neg n))
    | _ => none
  | .unary _ .not arg => do return .bool !(← constantExpr read arg).truthy
  -- `&&` and `||` evaluate their right side only when they need it
  -- (§13.13.1), and return an operand.
  | .binary _ .and l r => do
    let a ← constantExpr read l
    if a.truthy then constantExpr read r else some a
  | .binary _ .or l r => do
    let a ← constantExpr read l
    if a.truthy then some a else constantExpr read r
  | .binary _ .coalesce _ _ | .binary _ .instanceof _ _ => none
  | .binary _ op l r => do binary op (← constantExpr read l) (← constantExpr read r)
  | .cond _ test t f => do
    if (← constantExpr read test).truthy then constantExpr read t else constantExpr read f
  -- An array literal without spreads (§13.2.4.1).
  | .array _ elems => (constantElems read elems).map .list
  -- An object literal of `key: value` and `{ a }` properties, without
  -- `__proto__` (§13.2.5.5), as `evalProps` reads it.
  | .object _ props => (constantProps read props).map .obj
  -- `new Map()` and `new Set()`, or either of them on an array literal
  -- without spreads (§24.1.1.1 and §24.2.2.1). The constructor iterates the
  -- array and sets each `[key, value]` entry, or adds each element, in
  -- order, as `mapOfItems` and `setOfItems` do.
  | .new _ "Map" _ [] => some (.map [])
  | .new _ "Set" _ [] => some (.set [])
  | .new _ "Map" _ [.array _ elems] => do return .map (← mapOfItems (← constantElems read elems))
  | .new _ "Set" _ [.array _ elems] => do return .set (← setOfItems (← constantElems read elems))
  | _ => none

def constantElems (read : String → Option (Val N)) : List Expr → Option (List (Val N))
  | [] => some []
  | .spread .. :: _ => none
  | e :: es => do return (← constantExpr read e) :: (← constantElems read es)

def constantProps (read : String → Option (Val N)) : List Property → Option (List (String × Val N))
  | [] => some []
  | .shorthand _ name :: ps => do return (name, ← read name) :: (← constantProps read ps)
  | .keyValue _ (.ident key) v :: ps => do
    if key == "__proto__" then none
    return (key, ← constantExpr read v) :: (← constantProps read ps)
  | _ :: _ => none

end

/-- The module constants that a declaration makes, each with its value when
the subset has one. `read` gives the constants before the declaration. An
array pattern iterates the value of its initializer and binds each name to
the value in its place (§8.6.3, IteratorBindingInitialization). An object
pattern reads each key of an object (§14.3.3.3, KeyedBindingInitialization).
Every name of a pattern is in its temporal dead zone while the initializer
runs, so `read` gives none of them. -/
def declValues (read : String → Option (Val N)) : Decl → List (String × Option (Val N))
  | .exportedVar _ c | .stmt (.varDecl _ c) =>
    if c.kind == .const then [(c.name, c.init.bind (constantExpr read))] else []
  | .stmt (.destructure _ kind p _ init) =>
    if kind == .const then
      p.names.map fun n => (n, (constantExpr read init).bind fun v =>
        (iterValues v).bind fun vs => (patternBindings p vs).lookup n)
    else []
  | .stmt (.objectDestructure _ kind p _ init) =>
    if kind == .const then
      p.objectBindingNames.map fun n => (n, match constantExpr read init with
        | some (.obj fields) => (p.objectBindings.find? (·.2 == n)).bind fun b => getProp fields b.1
        | _ => none)
    else []
  | _ => []

/-- The constants of a module in declaration order, each with its name and
its value when it has one. Each declaration reads the constants before it. -/
def constantTable (decls : List Decl) : List (String × Option (Val N)) :=
  decls.foldl (fun table d => table ++ declValues (fun n => (table.lookup n).join) d) []

/-- Read a resolved module constant, independently of a function's locals.
The program already retains every module's declarations. -/
def constantValue (s : Scope) (ref : DeclRef) : Option (Val N) := do
  let m ← s.program.lookup ref.file
  ((constantTable m.decls).lookup ref.name).join

/-- The lexical bindings of this statement's surrounding block. A loop's
binding belongs to the loop instead, not the surrounding block. -/
def blockBindings : Stmt → List String
  | .varDecl _ d => [d.name]
  | .destructure _ _ pattern _ _ => pattern.names
  | .objectDestructure _ _ pattern _ _ => pattern.objectBindingNames
  | .funDecl _ name _ _ _ _ => [name]
  | _ => []

/-- Reads before this statement initializes its own bindings. Nested blocks
use a conservative mention check; declining a result is safe at this
interpreter boundary, and the translator applies the same check. -/
def readsBeforeBinding (name : String) : Stmt → Bool
  | .varDecl _ d => d.init.any (·.mayHold (· == name))
  | .destructure _ _ _ _ init | .objectDestructure _ _ _ _ init =>
    init.mayHold (· == name)
  | .forOfStmt _ _ binding iterable body =>
    iterable.mayHold (· == name) || (binding != name && body.mentions name)
  | .forOfPattern _ _ pattern iterable body =>
    iterable.mayHold (· == name) ||
      (!pattern.names.contains name && body.mentions name)
  | st => st.mentions name

/-- Do not read a module constant through a local's temporal dead zone.
The environment contains initialized locals only, so this check prevents a
missing local from falling back to the module binding (ECMA-262 §9.1.1.1.6).
An iterator expression is inside its loop binding's temporal dead zone too. -/
def shadowsModuleConstant (isConstant : String → Bool) (st : Stmt) (rest : List Stmt) : Bool :=
  let loopBindings := match st with
    | .forOfStmt _ _ name _ _ => [name]
    | .forOfPattern _ _ pattern _ _ => pattern.names
    | _ => []
  (loopBindings ++ blockBindings st ++ rest.flatMap blockBindings).any fun name =>
    isConstant name && readsBeforeBinding name st

mutual

/-- A function body must not read an outer module binding through a local's
temporal dead zone. The interpreter declines these bodies, as it does other
uninitialized local reads. It checks each block with all its declarations in
scope, before running its statements (ECMA-262 §9.1.1.1.6 and §14.2.3). -/
def moduleTDZ (isConstant : String → Bool) : Stmt → Bool
  | .block _ ss => moduleTDZList isConstant ss
  | .ifStmt _ _ yes no =>
    moduleTDZ isConstant yes || (match no with
      | some no => moduleTDZ isConstant no
      | none => false)
  | st@(.forOfStmt _ _ _ _ body) | st@(.forOfPattern _ _ _ _ body)
  | st@(.forStmt _ _ _ _ body) | st@(.whileStmt _ _ body) =>
    shadowsModuleConstant isConstant st [] || moduleTDZ isConstant body
  | .tryCatch _ body _ handler =>
    moduleTDZ isConstant body || moduleTDZ isConstant handler
  | .switchStmt _ _ clauses => moduleTDZClauses isConstant clauses
  | .funDecl _ _ _ _ _ body => moduleTDZ isConstant body
  | st => shadowsModuleConstant isConstant st []

def moduleTDZList (isConstant : String → Bool) : List Stmt → Bool
  | [] => false
  | st :: rest =>
    shadowsModuleConstant isConstant st rest ||
      moduleTDZ isConstant st || moduleTDZList isConstant rest

def moduleTDZClauses (isConstant : String → Bool) : List (Option Expr × List Stmt) → Bool
  | [] => false
  | (_, ss) :: rest => moduleTDZList isConstant ss || moduleTDZClauses isConstant rest

end

/-- The string enums that `m` declares, or only the exported ones when
`exportedOnly`: each with its name, and the name and the string of each
member. -/
def enumsOf (m : Module) (exportedOnly : Bool) : List (String × List (String × String)) :=
  m.decls.filterMap fun
    | .enum _ exported name members =>
      if exported || !exportedOnly then some (name, members.map fun x => (x.name, x.value)) else none
    | _ => none

/-- The string enum that the file `file` exports as `name`, with the name and
the string of each member: its own exported enum, or else what the file it
re-exports `name` from exports, as `resolveExport` finds a function. -/
def exportedEnum (p : Program) : Nat → String → String → Option (List (String × String))
  | 0, _, _ => none
  | fuel + 1, file, name => do
    let m ← p.lookup file
    match (enumsOf m true).lookup name with
    | some members => some members
    | none =>
      let (target, other) ← reexportSource file m name
      exportedEnum p fuel target other

/-- The parameters that the function `key` of `p` borrows, as its own file
finds them (`moduleBorrows`), or none when it borrows none. -/
def borrowAt (p : Program) (key : DeclRef) : Option (List Nat) := do
  let m ← p.lookup key.file
  (moduleBorrows m).lookup key.name

/-- The borrowing functions that `m`, the module of `file`, imports, each
under the name that the import binds, with the parameters it borrows. Each
imported name is bound to what the file it names exports under it
(`resolveExport`). A name that file exports as a string enum is the enum, and
a module exports each name once, so such a name borrows nothing. -/
def importedBorrows (p : Program) (file : String) (m : Module) : List (String × List Nat) :=
  m.decls.flatMap fun
    | .import _ names source => (names.filter (!·.typeOnly)).filterMap fun n => do
      let target ← resolvePath file source
      if (exportedEnum p p.length target n.name).isSome then none
      let key ← resolveExport p p.length target n.name
      let is ← borrowAt p key
      return (n.binding, is)
    | _ => []

/-- The functions that a call in the file of `m` treats as borrowing ones:
the file's own (`moduleBorrows`) and the ones it imports. -/
def borrowsOf (m : Scope) : List (String × List Nat) :=
  match m.program.lookup m.file with
  | some md => moduleBorrows md ++ importedBorrows m.program m.file md
  | none => []

/-- What the declaration `d` of the file `file` binds the name `name` to, when
it is a string enum or an import of `name` without `type`: the members of the
enum, or none when an import names something that is not an exported string
enum. -/
def enumBinding (p : Program) (file name : String) : Decl → Option (Option (List (String × String)))
  | .enum _ _ n members => if n == name then some (some (members.map fun x => (x.name, x.value))) else none
  | .import _ names source =>
    (names.find? fun n => !n.typeOnly && n.binding == name).map fun n => do
      let target ← resolvePath file source
      exportedEnum p p.length target n.name
  | _ => none

/-- The members of the enum that the name `name` reads in the file of `s`. A
module binds each name once (ECMA-262 §16.2.1.1), so in a program that loads
the first declaration that binds it is the only one: the file's own enum, or
an import, which binds the exported enum of the file it names. An import with
`type` binds no value. -/
def resolveEnum (s : Scope) (name : String) : Option (List (String × String)) := do
  let m ← s.program.lookup s.file
  let members ← m.decls.findSome? (enumBinding s.program s.file name)
  members

/-- The object of a string enum. TypeScript compiles `enum T { A = "a" }` to
code that makes an object and sets the property `A` of it to `"a"`, for each
member in order. A string member has no reverse mapping, so the object has
no other property. -/
def enumObject (members : List (String × String)) : Val N :=
  .obj (members.map fun (k, v) => (k, .str v))

/-- The functions of `m`, the module of `file` in `p`, by name. A `new` of an
error class that `m` imports is hoisted as one of its own. -/
def functionsAt (p : Program) (file : String) (m : Module) : List (String × List String × Stmt) :=
  functionsIn (hoistThrows m) (fun n => (errorClassAt p file m n).map (·.2)) (guardTests m) m.decls

/-- Every function of the files `files` of the program `p`, under the file
that declares it. -/
def functionsWith (p files : Program) : List (DeclRef × List String × Stmt) :=
  files.flatMap fun (file, m) => (functionsAt p file m).map fun (name, params, body) => (⟨file, name⟩, params, body)

/-- Every function of the program, under the file that declares it. -/
def functionsOf (p : Program) : List (DeclRef × List String × Stmt) :=
  functionsWith p p

/-- The environment of a call: each parameter bound to its argument
(`FunctionDeclarationInstantiation`, ECMA-262 §10.2.11). A parameter that
the call passes no argument for is `undefined`, as an optional parameter is
when a call leaves it out. JS ignores arguments beyond the parameters, but
TypeScript refuses them, and the model gives no value for such a call. -/
def bindArgs (params : List String) (vs : List (Val N)) : Option (Env N) :=
  if params.length < vs.length then none
  else some (params.zip (vs ++ List.replicate (params.length - vs.length) .undefined)).reverse

/-- Synthetic spans belong only to the implicit return of a concise arrow.
They never reach source diagnostics or the printer. -/
def callbackReturn (e : Expr) : Stmt :=
  .block ⟨⟨0, 0⟩, ⟨0, 0⟩⟩ [.returnStmt ⟨⟨0, 0⟩, ⟨0, 0⟩⟩ (some e)]

@[simp] theorem callbackReturn_size (e : Expr) :
    sizeOf (callbackReturn e) = sizeOf e + 11 := by
  simp +arith [callbackReturn]

/-- ConciseBody normalization is shared by the evaluator and translator.
Every consumer below this boundary receives a statement-bodied callable. -/
def arrowClosure? : Expr → Option (List Param × Stmt)
  | .arrow _ _ params body => some (params, callbackReturn body)
  | .arrowBlock _ _ params body => some (params, body)
  | _ => none

/-- Argument positions and lexical binding order, independently of the
callback's body. The final element parameter may destructure its argument. -/
def callbackLayout? (method : ArrayCallback.Method) : List Param → Option (List (Nat × Param))
  | [p] =>
    if method == .reduce || method == .sort then none else some [(0, p)]
  | [p, q] =>
    match method with
    | .map | .sort =>
      if q.pattern.isSome || p.boundNames.contains q.name ||
          (method == .sort && p.pattern.isSome) then none
      else some [(1, q), (0, p)]
    | .reduce =>
      if p.pattern.isSome || q.boundNames.contains p.name then none
      else some [(0, p), (1, q)]
    | _ => none
  | _ => none

/-- A binder describes its argument position. Methods may supply more
arguments than the arrow declares; those arguments are ignored here. -/
def bindCallbackArgs (params : List (Nat × Param)) (vs : List (Val N)) : Option (Env N) := do
  return (← params.mapM fun (i, p) => callbackBindings p (vs[i]?.getD .undefined)).flatten.reverse

/-- The value model is shared with the output evaluator. -/
def arrayCallbackModel : ArrayCallback.Model (Val N) :=
  { array := .list, boolean := .bool, number := fun n => .num (JSNumber.ofSafeInt n),
    undefined := .undefined, truthy := Val.truthy,
    isUndefined := fun v => match v with | .undefined => true | _ => false,
    sign := fun v => match v with | .num n => JSNumber.compareSign n | _ => none,
    sortValues }

def callbackMethod? : String → Option ArrayCallback.Method
  | "map" => some .map | "filter" => some .filter
  | "some" => some .any | "every" => some .every
  | "find" => some .find | "findIndex" => some .findIndex
  | "findLast" => some .findLast | "reduce" => some .reduce
  | "sort" | "toSorted" => some .sort
  | _ => none

private theorem callback_span_size (s : Span) : 3 ≤ sizeOf s := by
  rcases s with ⟨⟨a, b⟩, ⟨c, d⟩⟩
  simp +arith

private theorem callback_call_size (cs ms sa : Span) (recv : Expr) (name : String)
    (par : Bool) (ps : List Param) (body : Expr) (tail : List Expr) :
    sizeOf body + 11 <
      sizeOf (Expr.call cs (.member ms recv name) (.arrow sa par ps body :: tail)) := by
  have hc := callback_span_size cs
  have hm := callback_span_size ms
  have ha := callback_span_size sa
  cases par <;> simp only [Expr.call.sizeOf_spec, Expr.member.sizeOf_spec,
    Expr.arrow.sizeOf_spec, List.cons.sizeOf_spec,
    Bool.false.sizeOf_spec, Bool.true.sizeOf_spec] <;> omega

private theorem arrowClosure_call_size (cs ms : Span) (recv callback : Expr)
    (name : String) (tail : List Expr) {params : List Param} {body : Stmt}
    (h : arrowClosure? callback = some (params, body)) :
    sizeOf body < sizeOf (Expr.call cs (.member ms recv name) (callback :: tail)) := by
  cases callback <;> simp only [arrowClosure?] at h <;> try contradiction
  case arrow sa par ps e =>
    cases h
    simpa using callback_call_size cs ms sa recv name par _ e tail
  case arrowBlock sa par ps block =>
    cases h
    simp +arith

/-- The numbers among `vs`, when every value is a number. -/
def numbers? : List (Val N) → Option (List N)
  | [] => some []
  | .num x :: vs => (numbers? vs).map (x :: ·)
  | _ :: _ => none

/-- A function of `Math` that the subset has, on the values of its arguments:
`Math.floor`, `ceil`, `trunc`, `round` and `abs` on one number, and
`Math.min` and `Math.max` on any count of numbers (ECMA-262 §21.3.2). These
convert a value of another type with ToNumber, or throw on a bigint, so the
subset has them on numbers only. -/
def mathCall (f : String) (args : List (Val N)) : Option (Val N) :=
  if f == "min" then (numbers? args).map (.num ∘ JSNumber.minimum)
  else if f == "max" then (numbers? args).map (.num ∘ JSNumber.maximum)
  else
    match args with
    | [.num x] =>
      if f == "floor" then some (.num (JSNumber.floor x))
      else if f == "ceil" then some (.num (JSNumber.ceil x))
      else if f == "trunc" then some (.num (JSNumber.trunc x))
      else if f == "round" then some (.num (JSNumber.round x))
      else if f == "abs" then some (.num (JSNumber.abs x))
      else none
    | _ => none

/-- The variables of `env` that a local function with the parameters `params`
and the body `body` can read and change: the ones whose names the body
mentions and no parameter hides, in the order of `env`. -/
def captures (env : Env N) (params : List String) (body : Stmt) : Env N :=
  env.filter fun p => body.mentions p.1 && !params.contains p.1

/-- Insert `n` into `names`, a list in strictly increasing order, unless it is
there already. -/
def insertName (n : String) : List String → List String
  | [] => [n]
  | x :: xs => if n < x then n :: x :: xs else if n = x then x :: xs else x :: insertName n xs

/-- The names of `names` in strictly increasing order, each once. Two lists
with the same names give the same list, whatever their order. -/
def sortedNames (names : List String) : List String := names.foldr insertName []

/-- The variables of `env` that a function value with the parameters `params`
and the body `body` copies: each name that the body mentions and no parameter
hides, once, with the value that a read of it finds. The names come in
increasing order, so the copy depends only on what each name reads, not on
how `env` lists the variables. -/
def copiedVars (env : Env N) (params : List String) (body : Stmt) : Env N :=
  (sortedNames ((env.map (·.1)).filter fun n => body.mentions n && !params.contains n)).filterMap
    fun n => (env.lookup n).map (n, ·)

/-- A value that a function value may hold a copy of: a primitive, which no
code can change, or another function value. -/
def Val.stableCapture : Val N → Bool
  | .int _ | .num _ | .bool _ | .str _ | .null | .undefined | .fn .. => true
  | _ => false

/-- The names of the parameters of a marked arrow function (`fnValue`), or
none when the arrow function has no mark or a parameter is a pattern. -/
def fnParams (ps : List Param) : Option (List String) := do
  let last ← ps.getLast?
  if last.name != Lexical.fnMark then none
  let ps := ps.dropLast
  if ps.any (·.pattern.isSome) then none
  some (ps.map (·.name))

/-- The function value of an arrow function of the file `file` with the
parameters `params` and the body `body`, which copies the variables of `env`
that the body reads (`fnValue`). -/
def fnCopy (file : String) (env : Env N) (params : List String) (body : Stmt) : Option (Val N) :=
  let captured := copiedVars env params body
  if !captured.all (·.2.stableCapture) then none
  else some (.fn file params body captured)

/-- The value of an arrow function with the parameters `ps` and the body
`body` (`InstantiateArrowFunctionExpression`, ECMA-262 §15.3.4). Only an
arrow function that `Lexical.markFn` marked gives one: an argument of a call
of a named function. The value copies the variables that the body reads.
JS keeps the bindings instead, and the copy reads the same values because
each is a primitive or a function value, and `Lexical.unstable` checks that
no binding the copy holds is ever assigned. A name that the body reads and
that is not bound yet finds no copy. `Lexical.hazard` then holds, so the
function runs with a name of its own for each binding (`Lexical.renamed`),
where such a read finds nothing else either and gives no value. `file` is the
file that declares the arrow function. -/
def fnValue (file : String) (env : Env N) (ps : List Param) (body : Stmt) : Option (Val N) := do
  fnCopy file env (← fnParams ps) body

/-- The body may change one of the variables of `env` that it captures: it
assigns it, changes the collection it holds, or calls it as a statement. A
local function called as a statement returns nothing, so the call is there
to change the variables that the callee captures, which the caller then
sees through `writeBack`. -/
def changesCaptured (env : Env N) (params : List String) (body : Stmt) : Bool :=
  (captures env params body).any fun p => body.changesName p.1

/-- `env` after a call of a local function with the parameters `params` and
the body `body`, which ended with the variables `after`: each variable of
`env` that the function captures takes the value that it has in `after`. The
body is a block, which drops the variables it declares, so a name that no
parameter has finds the captured variable in `after`. -/
def writeBack (env after : Env N) (params : List String) (body : Stmt) : Env N :=
  (captures env params body).foldl (fun e p => match after.lookup p.1 with
    | some v => e.set p.1 v
    | none => e) env

/-- Whether the last statement returns a value. The translator's
`localReturnIdent` accepts the identifier case of this shape. The interpreter
also evaluates expressions that the translator refuses, so dispatch must
retain those final returns too. -/
def endsValueReturn : List Stmt → Bool
  | [.returnStmt _ (some _)] => true
  | _ :: rest => endsValueReturn rest
  | [] => false

-- With the array callbacks and the map and set methods in `eval`, and the
-- calls of local functions, this block takes several times the default 200000
-- heartbeats to elaborate, most of it in the proofs that each recursive call
-- is smaller.
/-- Read an index after the receiver of an optional chain is known to be present. -/
def optionalIndexValue (receiver : Val N) (key : Expr) (readKey : Unit → Option (Val N)) : Option (Val N) := do
  match receiver with
  | .list items =>
    match numberText? key with
    | some text => return elementAt items (some (← numberLiteral text))
    | none =>
      let .num n ← readKey () | none
      return elementAt items (JSNumber.toSafeInt n)
  | .obj fields =>
    let .str k ← readKey () | none
    getKey fields k
  | .dict fields =>
    let .str k ← readKey () | none
    return getOwnKey fields k
  | _ => none

set_option maxHeartbeats 800000 in
set_option backward.eqns.deepRecursiveSplit false in
mutual

/-- The value of `e`. `fuel` bounds the depth of nested calls, so that the
interpreter is a total function. -/
def eval (m : Scope) (fuel : Nat) (env : Env N) : Expr → Option (Val N)
  -- `NaN` and `Infinity` are properties of the global object (ECMA-262
  -- §19.1), unless a variable of the program hides them. Any other name
  -- that no variable binds can be a string enum of the module, or one that
  -- it imports, which is a binding of the module. In JS such a binding would
  -- also hide a global of the same name, and this rule reads the global
  -- instead, so an enum named `NaN` makes it less defined than JS. The
  -- translator refuses such a name.
  | .ident _ name =>
    match env.lookup name with
    | some v => some v
    | none =>
      match resolveConstant m name with
      | some ref => constantValue m ref
      | none =>
        if name == "NaN" then some (.num JSNumber.nan)
        else if name == "Infinity" then some (.num JSNumber.posInf)
        else if name == "undefined" then some .undefined
        else (resolveEnum m name).map enumObject
  | .bigint _ text => (bigintLiteral text).map .int
  | .number _ text => (numberLiteral text).map (.num ∘ JSNumber.ofSafeInt)
  | .bool _ b => some (.bool b)
  | .string _ s => some (.str (JSString.ofString s))
  | .regexp _ source target flags =>
    (Syntax.RegExp.literal source target flags).toOption.map .regexp
  | .null _ => some .null
  | .paren _ inner => eval m fuel env inner
  -- Type stripping removes `as const` and `satisfies T`.
  | .asConst _ e | .satisfies _ e _ => eval m fuel env e
  | .array _ elems => (evalElems m fuel env elems).map .list
  -- `{ ...e, a: v }`: the properties of the object `e`, in its order
  -- (`CopyDataProperties`, ECMA-262 §7.3.26), then each later property, set in
  -- its place when the object has it. A spread of anything but an object
  -- leaves the subset.
  | .object _ (.spread _ e :: ps) => do
    let .obj fs ← eval m fuel env e | none
    let rest ← evalProps m fuel env ps
    return .obj (rest.foldl (fun acc (k, v) => setProp acc k v) fs)
  | .object _ props => (evalProps m fuel env props).map .obj
  -- A property read after a `?.` is a part of its optional chain, which is
  -- `undefined` as a whole where the `?.` meets `null` or `undefined`
  -- (ECMA-262 §13.3.9.1). So `a?.b.c` is `undefined` when `a` is `null`,
  -- but `(a?.b).c` reads `.c` of `undefined`, which throws.
  | .member _ obj name =>
    if obj.optSpine then do
      match ← evalChain m fuel env obj with
      | none => some .undefined
      | some (.obj fields) => getProp fields name
      | some _ => none
    else do
      match ← eval m fuel env obj with
      | .obj fields => getProp fields name
      | .error cls fields => getErrorProp cls fields name
      -- `xs.length`, the number of elements of an array (ECMA-262 §10.4.2).
      -- An array of the subset has fewer than 2^53 elements, so its length
      -- is a safe integer.
      | .list items => if name == "length" then some (.num (JSNumber.ofSafeInt items.length)) else none
      -- `s.length`: the number of code units (ECMA-262 §22.1.4.1). The
      -- subset reads no other property of a string.
      | .str s => if name == "length" then some (.num (JSNumber.ofSafeInt s.length)) else none
      -- `m.size` (ECMA-262 §24.1.3.10): the number of entries. A map has
      -- fewer than 2^53 entries, so the number is a safe integer.
      | .map entries =>
        if name == "size" then some (.num (JSNumber.ofSafeInt entries.length)) else none
      -- `s.size` (ECMA-262 §24.2.4.14), the number of elements.
      | .set elems => if name == "size" then some (.num (JSNumber.ofSafeInt elems.length)) else none
      | _ => none
  -- `obj?.name` is `undefined` when `obj` is `null` or `undefined`
  -- (ECMA-262 §13.3.9.1).
  | .optMember _ obj name => do
    match ← eval m fuel env obj with
    | .null | .undefined => some .undefined
    | .obj fields => getProp fields name
    | _ => none
  | .optIndex _ obj key => do
    match ← eval m fuel env obj with
    | .null | .undefined => some .undefined
    | receiver => optionalIndexValue receiver key (fun _ => eval m fuel env key)
  -- `xs[i]` on an array, with a number `i` (`OrdinaryGet` on an array exotic
  -- object, ECMA-262 §10.4.2): the element when `i` is an index of the
  -- array. Any other number is `undefined`, because no element and no
  -- property of `Array.prototype` has its string as a key. `-0` reads the
  -- element `0`, as its string is `"0"`. A number literal is the integer it
  -- names, whatever the model of numbers, so the rule reads that integer.
  --
  -- `obj[key]` with a string key (ECMA-262 §13.3.2.1): `ToPropertyKey` of a
  -- string is the string itself, so this reads the property as `obj.key`
  -- does. A key of another type leaves the subset.
  | .index _ obj key => do
    match ← eval m fuel env obj with
    | .list items =>
      match numberText? key with
      | some text => return elementAt items (some (← numberLiteral text))
      | none =>
        let .num n ← eval m fuel env key | none
        return elementAt items (JSNumber.toSafeInt n)
    | .obj fields =>
      let .str k ← eval m fuel env key | none
      getKey fields k
    | .dict fields =>
      let .str k ← eval m fuel env key | none
      return getOwnKey fields k
    | _ => none
  | .unary _ .not arg => do return .bool !(← eval m fuel env arg).truthy
  -- `typeof x` names the type of the value of `x` (ECMA-262 §13.5.3.1). On a
  -- name that is not bound, JS gives `"undefined"`, and the subset has no
  -- such value, so the rule gives none there, as for every unbound name.
  | .unary _ .typeof arg => do return .str (JSString.ofString (← eval m fuel env arg).typeOf)
  -- The source text `-Infinity` is `negInf`, the model's name for it. A
  -- variable named `Infinity` is negated as any other value is.
  | .unary _ .neg (.ident _ "Infinity") => do
    match env.lookup "Infinity" with
    | some (.int i) => some (.int (-i))
    | some (.num n) => some (.num (JSNumber.neg n))
    | some _ => none
    | none => some (.num JSNumber.negInf)
  | .unary _ .neg arg => do
    match ← eval m fuel env arg with
    | .int i => some (.int (-i))
    | .num n => some (.num (JSNumber.neg n))
    | _ => none
  -- `~a` on a bigint is `-a - 1` (BigInt::bitwiseNOT, §6.1.6.2.2), and on a
  -- number it is that of ToInt32 (Number::bitwiseNOT, §6.1.6.1.2).
  | .unary _ .bitNot arg => do
    match ← eval m fuel env arg with
    | .int i => some (.int (JSBigInt.bitNot i))
    | .num n => some (.num (JSNumber.bitNot n))
    | _ => none
  -- `&&`, `||` and `??` evaluate their right side only when they need it
  -- (ECMA-262 §13.13.1), and return an operand, not a boolean.
  | .binary _ .and l r => do
    let a ← eval m fuel env l
    if a.truthy then eval m fuel env r else some a
  | .binary _ .or l r => do
    let a ← eval m fuel env l
    if a.truthy then some a else eval m fuel env r
  | .binary _ .coalesce l r => do
    let a ← eval m fuel env l
    match a with
    | .null | .undefined => eval m fuel env r
    | _ => some a
  -- `x instanceof RangeError` (InstanceofOperator, ECMA-262 §13.10.2), unless
  -- a variable hides `RangeError`. An error of the subset is a `RangeError`
  -- exactly when a built-in operation made it.
  | .binary _ .instanceof l (.ident _ "RangeError") => do
    if (env.lookup "RangeError").isSome then none
    match ← eval m fuel env l with
    | .error cls _ => some (.bool (cls == builtinError "RangeError"))
    | _ => none
  | .binary _ op l r => do binary op (← eval m fuel env l) (← eval m fuel env r)
  | .cond _ test t f => do
    if (← eval m fuel env test).truthy then eval m fuel env t else eval m fuel env f
  -- `Number.isNaN(x)`, `Number.isFinite(x)`, `Number.isSafeInteger(x)` and
  -- `Number.isInteger(x)` on a number (ECMA-262 §21.1.2), unless a variable
  -- hides `Number`.
  | .call _ (.member _ (.ident _ "Number") test) [arg] => do
    if (env.lookup "Number").isSome then none
    let .num n ← eval m fuel env arg | none
    if test == "isNaN" then some (.bool (JSNumber.isNaN n))
    else if test == "isFinite" then some (.bool (JSNumber.isFinite n))
    else if test == "isSafeInteger" then some (.bool (JSNumber.toSafeInt n).isSome)
    else if test == "isInteger" then some (.bool (JSNumber.isInteger n))
    else none
  -- `JSON.stringify(x)` (ECMA-262 §25.5.2.1), unless a variable hides `JSON`.
  -- The method and the arguments are checked in the body, as for `Math`, so
  -- that the rule adds few cases to the equations of `eval`.
  | .call _ (.member _ (.ident _ "JSON") f) args => do
    if (env.lookup "JSON").isSome || f != "stringify" then none
    let [arg] := args | none
    jsonStringify (← eval m fuel env arg)
  -- `Math.floor(x)` and the other functions of `Math` that `mathCall` has,
  -- unless a variable hides `Math`.
  | .call _ (.member _ (.ident _ "Math") f) args => do
    if (env.lookup "Math").isSome then none
    mathCall f (← evalList m fuel env args)
  -- `Date.UTC(year, month, …)` (§21.4.3.4) on numbers, unless a variable
  -- hides `Date`.
  | .call _ (.member _ (.ident _ "Date") method) args => do
    if (env.lookup "Date").isSome then none
    if method == "UTC" then
      return .num (JSDate.utc (← numbers? (← evalList m fuel env args)))
    else if method == "parse" then dateParseArgs args
    else none
  -- `Object.is(a, b)` (§20.1.2.15), unless a variable hides `Object`.
  | .call _ (.member _ (.ident _ "Object") "is") [a, b] => do
    if (env.lookup "Object").isSome then none
    return .bool (← sameValue (← eval m fuel env a) (← eval m fuel env b))
  | .call _ (.member _ (.ident _ "Object") "keys") [arg] => do
    if (env.lookup "Object").isSome then none
    let some fields := (← eval m fuel env arg).ownFields? | none
    return recordProperties fields false
  | .call _ (.member _ (.ident _ "Object") "entries") [arg] => do
    if (env.lookup "Object").isSome then none
    let some fields := (← eval m fuel env arg).ownFields? | none
    return recordProperties fields true
  | .call _ (.member _ (.ident _ "Object") "hasOwn") [arg, key] => do
    if (env.lookup "Object").isSome then none
    let some fields := (← eval m fuel env arg).ownFields? | none
    let .str key ← eval m fuel env key | none
    return .bool (recordOwn fields key)
  -- `xs.map(x => e)` and the other methods of an array that take a callback
  -- (`Array.prototype.map`, `filter`, `some`, `every` and `find`, ECMA-262
  -- §23.1.3.21, §23.1.3.8, §23.1.3.29, §23.1.3.6 and §23.1.3.9). The callback
  -- runs on each element in order, with `x` bound to it, until the method has
  -- its answer. It is an arrow function written at the call, so it sees the
  -- variables of the call, and nothing changes them while the method runs. The
  -- method also passes the index and the array, which an arrow with one
  -- parameter ignores.
  -- The parameter may be an array pattern, such as `([k, v]) => e`, and then
  -- `callbackEnv` binds its names from the element.
  -- `xs.at(k)` (`Array.prototype.at`, ECMA-262 §23.1.3.1). Its argument
  -- becomes an integer by `ToIntegerOrInfinity`. A literal is the integer it
  -- names, whatever the model of numbers. Any other number gives the integer
  -- of `JSNumber.toIndexInt`.
  -- `s.at(k)` on a string is a string method, as the last rule takes it.
  | .call _ (.member _ recv "at") [arg] => do
    match ← eval m fuel env recv with
    | .list items =>
      match intLiteral? arg with
      | some k => return atVal items k
      | none =>
        let .num n ← eval m fuel env arg | none
        return atVal items (JSNumber.toIndexInt n)
    | .str s => stringMethod "at" s [← eval m fuel env arg] [intLiteral? arg]
    | _ => none
  -- `xs.slice(start, end)` (`Array.prototype.slice`, ECMA-262 §23.1.3.28).
  -- Each argument becomes an integer as the argument of `at` does. A missing
  -- start is `0`, and a missing end is the length. `s.slice` on a string is a
  -- string method.
  | .call _ (.member _ recv "slice") args => do
    match ← eval m fuel env recv with
    | .list items =>
      match args with
      | [] => return .list (sliceList items 0 none)
      | [a] => return .list (sliceList items (← evalInt m fuel env a) none)
      | [a, b] => return .list (sliceList items (← evalInt m fuel env a) (some (← evalInt m fuel env b)))
      | _ => none
    | .str s => stringMethod "slice" s (← evalList m fuel env args) (args.map intLiteral?)
    | _ => none
  -- `xs.map((x, i) => e)`: `map` passes the index too, as a number
  -- (ECMA-262 §23.1.3.21, step 6.c.ii). An array has fewer than 2^32
  -- elements, so the index is a safe integer. Two parameters of one arrow
  -- function may not have the same name (§15.3.1). The element may be an
  -- array pattern, and the index is a name.
  --
  -- `xs.toSorted((a, b) => e)` (`Array.prototype.toSorted`, ECMA-262
  -- §23.1.3.34) gives a new array of the elements of `xs`, in the order that
  -- the comparator gives (`sortValues`). `sort` (§23.1.3.30) gives the same
  -- order, and it changes the array that it sorts. So the subset sorts only
  -- an array literal, such as `[...xs].sort((a, b) => e)`, which nothing else
  -- holds, and then the value is all that the call changes.
  -- `xs.reduce((acc, x) => e, init)` (`Array.prototype.reduce`, ECMA-262
  -- §23.1.3.24) with an initial value: the callback runs on each element in
  -- order, with `acc` bound to the value so far, which starts at `init`.
  -- `reduce` also passes the index and the array, which an arrow with two
  -- parameters ignores. Two parameters of one arrow function may not have the
  -- same name (§15.3.1). The element may be an array pattern, and the
  -- accumulator is a name.
  -- `m.get(k)` and `m.has(k)` on a map (ECMA-262 §24.1.3.6 and §24.1.3.7).
  -- `get` gives `undefined` for a key that the map does not have.
  -- `s.has(x)` on a set (ECMA-262 §24.2.4.8).
  | .call _cs (.member _ms recv method) args => do
    match ← eval m fuel env recv with
    | .list items =>
      match callbackMethod? method with
      | some op =>
        let callback :: tail := args | none
        match _hclosure : arrowClosure? callback with
        | none => none
        | some (params, body) => do
          let layout ← callbackLayout? op params
          if changesCaptured env (params.flatMap Param.boundNames) body then none
          if method == "sort" && !recv.isArrayLiteral then none
          let init ← match op, tail with
            | .reduce, [initial] => some <$> eval m fuel env initial
            | .reduce, _ => none
            | _, [] => some none
            | _, _ => none
          ArrayCallback.run arrayCallbackModel op
            (applyCallback m fuel env (bindCallbackArgs layout) body) items init
      | none => arrayMethod method items (← evalList m fuel env args)
    | .regexp r =>
      let [arg] := args | none
      -- With `g` or `y`, `test` reads and sets `lastIndex` (§22.2.7.2),
      -- which the model does not keep. On a literal receiver it is 0.
      if method == "test" && (recv.isRegexpLiteral || !r.flags.stateful) then
        let .str input ← eval m fuel env arg | none
        return .bool (r.test input)
      else none
    | .map entries =>
      let [arg] := args | none
      let found ← mapFind entries (← eval m fuel env arg)
      if method == "get" then return found.getD .undefined
      else if method == "has" then return .bool found.isSome
      else none
    | .set elems =>
      let [arg] := args | none
      let found ← setHas elems (← eval m fuel env arg)
      if method == "has" then return .bool found else none
    | .str s => stringMethod method s (← evalList m fuel env args) (args.map intLiteral?)
    -- `d.getTime()` and the UTC getters of a date, which take no arguments.
    | .date t => dateMethod method t (← evalList m fuel env args)
    | _ => none
  -- A call that throws inside an expression gives no value. Only a call that
  -- is the whole value of a declaration or a `return` passes its throw on
  -- (`evalTop`).
  | .call _ (.ident _ name) args => do (← evalCall m fuel env name args).toOption
  | .arrow _ _ ps body => fnValue m.file env ps (callbackReturn body)
  | .arrowBlock _ _ ps body => fnValue m.file env ps body
  -- The mark that `Stmt.hoisted` puts on `new C(message, args)` separates an
  -- error class `C` of the file from an unmarked built-in construction. Check
  -- it before the built-in constructors because a declared class may shadow
  -- a name such as `Set`.
  | .new _ c typeArgs args =>
    if hasHoistedMark typeArgs then
      match args with
      | msg :: args =>
        match errorClassIn m c with
        | none => none
        | some (cls, ctor) =>
          if !errorCtorSupported ctor || (env.lookup c).isSome then none else do
            let .str s ← eval m fuel env msg | none
            let vs ← evalList m fuel env args
            if (ctorParams ctor).length != vs.length then none
            return .error cls (("message", .str s) :: (fieldArgs ctor vs ++ errorNameFields (ctorName ctor)))
      | [] => none
    else
      if (errorClassIn m c).isSome then none
      else match c, typeArgs, args with
      -- `new Map()` (ECMA-262 §24.1.1.1): a map without entries, unless a
      -- variable hides the global `Map`.
      | "Map", _, [] => if (env.lookup "Map").isSome then none else some (.map [])
      -- `new Set()` (ECMA-262 §24.2.2.1), in the same way.
      | "Set", _, [] => if (env.lookup "Set").isSome then none else some (.set [])
      -- `new Date(t)` on a number (§21.4.2.1): the date whose time value is
      -- TimeClip of `t`.
      | "Date", _, [arg] => do
        if (env.lookup "Date").isSome then none
        let .num t ← eval m fuel env arg | none
        return .date (JSDate.timeClip t)
      -- `new Map(items)` and `new Set(items)` (`AddEntriesFromIterable`,
      -- ECMA-262 §24.1.1.2 and §24.2.2.1): set or add each visited item.
      | "Map", _, [arg] => do
        if (env.lookup "Map").isSome then none
        return .map (← mapOfItems (← evalIter m fuel env arg))
      | "Set", _, [arg] => do
        if (env.lookup "Set").isSome then none
        return .set (← setOfItems (← evalIter m fuel env arg))
      -- `new Error(message)` with a string message (`Error`, ECMA-262
      -- §20.5.1.1): an error object whose own property `message` is the string.
      | "Error", [], [msg] => do
        if (env.lookup "Error").isSome then none
        let .str s ← eval m fuel env msg | none
        return .error (builtinError "Error") [("message", .str s)]
      | _, _, _ => none
  | _ => none
termination_by e => (fuel, sizeOf e, 0)
decreasing_by
  all_goals first
    | decreasing_tactic
    | (simp_wf
       apply Prod.Lex.right
       apply Prod.Lex.left
       first
       | simpa only [Expr.call.sizeOf_spec, Expr.member.sizeOf_spec, List.cons.sizeOf_spec]
           using arrowClosure_call_size _cs _ms recv callback method tail _hclosure
       | omega)

/-- A call of the function `name` of the program with `args`
(`EvaluateCall`, ECMA-262 §13.3.6.2): `.ok` of the value it returns, or
`.error` of the value it throws. -/
def evalCall (m : Scope) (fuel : Nat) (env : Env N) (name : String) (args : List Expr) :
    Option (Except (Val N) (Val N)) := do
  let vs ← evalList m fuel env args
  -- `Number(b)`, unless a variable hides `Number`. A declaration of the
  -- module named `Number` would hide it too, and the translator refuses it.
  if name == "Number" && (env.lookup "Number").isNone then return .ok (← numberOf vs)
  -- `BigInt(x)`, unless a variable hides `BigInt`. The translator refuses
  -- a declaration of the module with that name.
  if name == "BigInt" && (env.lookup "BigInt").isNone then return ← bigintOf vs
  match fuel with
  | 0 => none
  | fuel + 1 =>
    match env.lookup name with
    -- A local function (`callLocal`). An expression keeps no change to a
    -- variable, so the model gives no value for a body that may make one.
    | some (.closure params body) =>
      if changesCaptured env params body then none
      return (← callLocal m fuel env params body vs).1
    -- A function value runs its body in its own file, with its parameters
    -- in front of the variables that it copied (`fnValue`).
    | some (.fn file params body captured) =>
      match ← applyCallbackBody { m with file := file } fuel captured (bindArgs params) body vs with
      | .ret r => some r
      | .normal _ => some (.ok .undefined)
      | .brk _ | .cont _ => none
    -- A call of a value that is not a function throws a `TypeError`.
    | some _ => none
    | none =>
    let key ← resolve m name
    let (params, body) ← (functionsOf m.program).lookup key
    if moduleTDZ (fun name => (resolveConstant { m with file := key.file } name).isSome) body then none
    -- The model holds a collection as a value, which is exact only when
    -- nothing else holds the object while the function changes it.
    if !Stmt.ownsChangesBorrow (borrowsOf { m with file := key.file }) params body then none
    -- A local function finds the names it reads in its own scope (#476).
    let (params, body) := Lexical.scopedFn params body
    -- A `break` or a `continue` outside a loop is an early error
    -- (ECMA-262 §14.8.1 and §14.9.1), so the model gives no value.
    match ← execStmt { m with file := key.file } fuel (← bindArgs params vs) body with
    | .ret r => some r
    | .normal _ | .brk _ | .cont _ => none
termination_by (fuel, sizeOf args, 1)

/-- A call of a local function with the parameters `params`, the body `body`
and the arguments `vs` (`[[Call]]`, ECMA-262 §10.2.1): the body runs with
each parameter bound to its argument, in front of the variables of the
caller that it captures. The call gives what the body returns, or
`undefined` when the body runs to its end, and the caller's variables with
the values that the body left in them. For a final return, `execGuarded`
keeps the environment alongside the value, also at a guard's return. Any
other earlier return in a body that changes captured variables still gives
no result. -/
def callLocal (m : Scope) (fuel : Nat) (env : Env N) (params : List String) (body : Stmt)
    (vs : List (Val N)) : Option (Except (Val N) (Val N) × Env N) := do
  -- A function declaration has a block for its body.
  let .block sp ss := body | none
  let inner := (← bindArgs params vs) ++ captures env params body
  if changesCaptured env params body && endsValueReturn ss then do
    let (value, after) ← execGuarded m fuel inner ss
    return (value, writeBack env after params body)
  match ← applyCallbackBody m fuel (captures env params body) (bindArgs params) (.block sp ss) vs with
  | .normal after => some (.ok .undefined, writeBack env after params body)
  | .ret r =>
    if changesCaptured env params body then none
    else some (r, env)
  | .brk _ | .cont _ => none
termination_by (fuel, sizeOf body, 2)

/-- The common application core. Named calls keep their explicit-argument
arity check in `bindArgs`; callback binders ignore implicit extra arguments.
Neither path consumes another call step while running this core. -/
def applyCallbackBody (m : Scope) (fuel : Nat) (captured : Env N)
    (bind : List (Val N) → Option (Env N)) (body : Stmt) (args : List (Val N)) :
    Option (Outcome N) := do
  execStmt m fuel ((← bind args) ++ captured) body
termination_by (fuel, sizeOf body, 1)

/-- Apply a callback closure at unchanged fuel. Only normal completion and
a successful return produce a callback value. -/
def applyCallback (m : Scope) (fuel : Nat) (captured : Env N)
    (bind : List (Val N) → Option (Env N)) (body : Stmt) (args : List (Val N)) :
    Option (Val N) := do
  match ← applyCallbackBody m fuel captured bind body args with
  | .ret (.ok value) => some value
  | .normal _ => some .undefined
  | _ => none
termination_by (fuel, sizeOf body, 2)

/-- A final return keeps the environment in which its expression runs.
An earlier return in the prefix gives no result. -/
def execReturnState (m : Scope) (fuel : Nat) (env : Env N) :
    List Stmt → Option (Except (Val N) (Val N) × Env N)
  | [.returnStmt _ (some e)] => do
    match evalTop m fuel env e with
    | some r => return (r, env)
    | none => evalTopState m fuel env e
  | s :: rest => do
    if s.constAssignedIn rest then none
    let .normal after ← execStmt m fuel env s | none
    execReturnState m fuel after rest
  | [] => none
termination_by ss => (fuel, sizeOf ss, 0)

/-- The body of a state-writing local function that may start with guards,
`if (c) return e;` or `if (c) { return e; }`, each before the rest of the
body, which ends in a return: where the test holds, the guard's return ends
the call, with the environment in which it runs; otherwise the rest runs.
A guard counts only where the statements after it end in a return. The
statements after the guards run as `execReturnState` runs them. -/
def execGuarded (m : Scope) (fuel : Nat) (env : Env N) :
    List Stmt → Option (Except (Val N) (Val N) × Env N)
  | .ifStmt sp test (.returnStmt rp (some e)) none :: rest => do
    if (Stmt.ifStmt sp test (.returnStmt rp (some e)) none).constAssignedIn rest then none
    if (← eval m fuel env test).truthy then
      if endsValueReturn rest then execReturnState m fuel env [.returnStmt rp (some e)] else none
    else execGuarded m fuel env rest
  | .ifStmt sp test (.block bp [.returnStmt rp (some e)]) none :: rest => do
    if (Stmt.ifStmt sp test (.block bp [.returnStmt rp (some e)]) none).constAssignedIn rest then none
    if (← eval m fuel env test).truthy then
      if endsValueReturn rest then execReturnState m fuel env [.returnStmt rp (some e)] else none
    else execGuarded m fuel env rest
  | ss => execReturnState m fuel env ss
termination_by ss => (fuel, sizeOf ss, 1)

/-- The value of `e` as the whole value of a declaration or a `return`: `.ok`
of its value, or `.error` of what it throws when it is a call that throws or
a bigint `**` that throws a `RangeError` (`powTop`). -/
def evalTop (m : Scope) (fuel : Nat) (env : Env N) : Expr → Option (Except (Val N) (Val N))
  | .call _ (.ident _ name) args => evalCall m fuel env name args
  | .binary _ .exp l r => do powTop (← eval m fuel env l) (← eval m fuel env r)
  -- `d.toISOString()` throws a `RangeError` when `d` is an invalid date
  -- (Date.prototype.toISOString, §21.4.4.36).
  | .call s (.member sp recv "toISOString") [] =>
    match eval m fuel env (.call s (.member sp recv "toISOString") []) with
    | some w => some (.ok w)
    | none => match eval m fuel env recv with
      | some (.date none) => some (.error rangeError)
      | _ => none
  | e => (eval m fuel env e).map .ok
termination_by e => (fuel, sizeOf e, 1)

/-- A whole-statement local call can return captured state with its value.
Ordinary expressions still use `evalTop`, which keeps no state. -/
def evalTopState (m : Scope) (fuel : Nat) (env : Env N) :
    Expr → Option (Except (Val N) (Val N) × Env N)
  | .call _ (.ident _ name) args => do
    match env.lookup name with
    | some (.closure params body) =>
      if !changesCaptured env params body then none
      let vs ← evalList m fuel env args
      match fuel with
      | 0 => none
      | k + 1 => callLocal m k env params body vs
    | some _ => none
    -- A borrowing function that returns a value: its body assigns the value
    -- to a variable `r` of its own, which the call binds first. The value of
    -- `r` at the end is the result, and each changed map goes back into the
    -- caller's variable, as for a call statement.
    | none =>
      let vs ← evalList m fuel env args
      match fuel with
      | 0 => none
      | k + 1 =>
        let key ← resolve m name
        let is ← (borrowsOf { m with file := key.file }).lookup key.name
        let targets ← borrowTargetsAt args is
        let targets := targets.map (·.2)
        if !decide targets.Nodup then none
        let (params, body) ← (functionsOf m.program).lookup key
        if !holdMaps env targets then none
        let ps ← is.mapM (params[·]?)
        let r ← body.borrowResult?
        -- A throw out of the body ends the declaration with the same
        -- error. The maps are not copied back: the body of a `try` may not
        -- make a call, so no caller can observe them.
        match ← execStmt { m with file := key.file } k ((r, .undefined) :: (← bindArgs params vs)) body with
        | .normal after =>
          let v ← after.lookup r
          let inner ← borrowedMaps after (targets.zip ps)
          return (.ok v, env.setAll inner)
        | .ret (.error t) => return (.error t, env)
        | _ => none
  | _ => none
termination_by e => (fuel, sizeOf e, 1)

/-- An optional chain such as `a?.b.c`: `none` where a `?.` meets `null` or
`undefined`, which skips the rest of the chain, and the value of the chain
otherwise. -/
def evalChain (m : Scope) (fuel : Nat) (env : Env N) : Expr → Option (Option (Val N))
  | .optIndex _ obj key => do
    match ← eval m fuel env obj with
    | .null | .undefined => some none
    | receiver => (optionalIndexValue receiver key (fun _ => eval m fuel env key)).map some
  | .optMember _ obj name => do
    match ← eval m fuel env obj with
    | .null | .undefined => some none
    | .obj fields => (getProp fields name).map some
    | _ => none
  | .member _ obj name => do
    match ← evalChain m fuel env obj with
    | none => some none
    | some (.obj fields) => (getProp fields name).map some
    | some _ => none
  | e => (eval m fuel env e).map some
termination_by e => (fuel, sizeOf e, 1)

/-- The integer of an argument such as the start of `slice`, by
`ToIntegerOrInfinity` (ECMA-262 §7.1.5): a literal is the integer it names,
whatever the model of numbers, and any other number gives the integer of
`JSNumber.toIndexInt`. -/
def evalInt (m : Scope) (fuel : Nat) (env : Env N) (e : Expr) : Option Int :=
  match intLiteral? e with
  | some k => some k
  | none => do
    let .num n ← eval m fuel env e | none
    return JSNumber.toIndexInt n
termination_by (fuel, sizeOf e, 1)

/-- The values that a form which iterates `e` visits (`GetIterator`, ECMA-262
§7.4.3): those that `iterValues` gives for the value of `e`, except for a
call `xs.entries()`, in any number of parentheses. That call makes a new
iterator (§23.1.3.4 on an array, §24.1.3.4 on a map), which the form uses
up at once. An array's iterator gives each element with its index, as
`[i, x]`, and a map's gives its entries, as iterating the map does. The
subset reads an iterator nowhere else, so `eval` gives `xs.entries()` no
value. -/
def evalIter (m : Scope) (fuel : Nat) (env : Env N) (e : Expr) : Option (List (Val N)) :=
  match _h : e.stripParens with
  | .call _ (.member _ recv "entries") [] => do
    match ← eval m fuel env recv with
    | .list items => return entriesOf items
    | .map entries => iterValues (.map entries)
    | _ => none
  | _ => do iterValues (← eval m fuel env e)
termination_by (fuel, sizeOf e, 1)
-- The receiver is a part of what `stripParens` gives, which is no larger
-- than `e`.
decreasing_by
  all_goals first
    | decreasing_tactic
    | (simp_wf
       have hle := Expr.sizeOf_stripParens_le e
       rw [_h] at hle
       simp only [Expr.call.sizeOf_spec, Expr.member.sizeOf_spec, List.nil.sizeOf_spec] at hle
       exact Prod.Lex.right _ (Prod.Lex.left _ _ (by omega)))

def evalList (m : Scope) (fuel : Nat) (env : Env N) : List Expr → Option (List (Val N))
  | [] => some []
  | e :: es => do return (← eval m fuel env e) :: (← evalList m fuel env es)
termination_by es => (fuel, sizeOf es, 0)

/-- The values that an array literal holds (`ArrayAccumulation`, ECMA-262
§13.2.4.1): the value of each element, and in place of a spread `...e` each
value that iterating `e` gives, in order. The subset iterates an array, a set
and a map as `for … of` does (`evalIter`), and a spread of anything else
leaves the subset. -/
def evalElems (m : Scope) (fuel : Nat) (env : Env N) : List Expr → Option (List (Val N))
  | [] => some []
  | .spread _ e :: es => do
    return (← evalIter m fuel env e) ++ (← evalElems m fuel env es)
  | e :: es => do return (← eval m fuel env e) :: (← evalElems m fuel env es)
termination_by es => (fuel, sizeOf es, 0)

def evalProps (m : Scope) (fuel : Nat) (env : Env N) :
    List Property → Option (List (String × Val N))
  | [] => some []
  -- `{ a }` evaluates the name `a`, so `{ NaN }` reads the global
  -- (`PropertyDefinitionEvaluation`, ECMA-262 §13.2.5.5).
  | .shorthand s name :: ps => do
    return (name, ← eval m fuel env (.ident s name)) :: (← evalProps m fuel env ps)
  -- `{ __proto__: v }` sets the prototype of the object instead of a key
  -- (ECMA-262 §13.2.5.5), and the model has no prototypes but
  -- `Object.prototype`.
  | .keyValue _ (.ident key) v :: ps => do
    if key == "__proto__" then none
    return (key, ← eval m fuel env v) :: (← evalProps m fuel env ps)
  | _ :: _ => none
termination_by ps => (fuel, sizeOf ps, 0)

/-- Run one statement. A block, and the branch of an `if`, keep the changes
they make to outer variables and drop the variables they declare. -/
def execStmt (m : Scope) (fuel : Nat) (env : Env N) : Stmt → Option (Outcome N)
  -- The handler sees the thrown value under its binding. Where it does not
  -- mention the binding, the model leaves it out.
  | .tryCatch _ b name h => do
    if !b.catchSafe then none
    else
      match ← execStmt m fuel env b with
      | .ret (.error t) => execStmt m fuel ((if h.mentions name then [(name, t)] else []) ++ env) h
      | outcome => some outcome
  | .varDecl _ { name, init := some init, .. } => do
    match evalTop m fuel env init with
    | some (.ok v) => return .normal ((name, v) :: env)
    | some (.error t) => return .ret (.error t)
    | none =>
      let (value, after) ← evalTopState m fuel env init
      match value with
      | .ok v => return .normal ((name, v) :: after)
      | .error t => return .ret (.error t)
  -- `const [a, , b, ...r] = e` (ECMA-262 §14.3.3.1): the pattern iterates the
  -- value of `e`, as `for … of` does, and binds each name in order. A value
  -- that the subset cannot iterate leaves it.
  | .destructure _ _ p _ init => do
    match ← evalTop m fuel env init with
    | .ok v => return .normal ((patternBindings p (← iterValues v)).reverse ++ env)
    | .error t => return .ret (.error t)
  | .objectDestructure _ _ p _ init => do
    if init.mayHold p.objectBindingNames.contains then none else do
      match ← evalTop m fuel env init with
      | .ok (.obj fields) =>
        let bindings ← p.objectBindings.mapM fun (key, name) => do
          return (name, ← getProp fields key)
        return .normal (bindings.reverse ++ env)
      | .ok _ => none
      | .error t => return .ret (.error t)
  | .returnStmt _ (some e) => do
    match evalTop m fuel env e with
    | some r => return .ret r
    | none => return .ret (← evalTopState m fuel env e).1
  -- `throw e` ends the function with what it throws (ECMA-262 §14.14.1).
  | .throwStmt _ e => do return .ret (.error (← eval m fuel env e))
  -- `xs.push(v)` adds `v` at the end (`Array.prototype.push`, ECMA-262
  -- §23.1.3.23). The subset pushes only onto an array that the function owns,
  -- which nothing else can see, so the push changes only the variable.
  -- `evalCall` checks that the function owns it (`Stmt.ownsChanges`).
  | .exprStmt _ (.call _ (.member _ (.ident _ name) "push") [arg]) => do
    let .list items ← env.lookup name | none
    return .normal (env.set name (.list (items ++ [← eval m fuel env arg])))
  -- `m.set(k, v)` and `m.delete(k)` (ECMA-262 §24.1.3.9 and §24.1.3.3) on a
  -- map that the function owns, as for `push`: nothing else can see the
  -- map, so the change shows only in the variable. `evalCall` checks that
  -- the function owns the map, as for `push`.
  | .exprStmt _ (.call _ (.member _ (.ident _ name) "set") [key, value]) => do
    let .map entries ← env.lookup name | none
    let k ← eval m fuel env key
    let v ← eval m fuel env value
    return .normal (env.set name (.map (← mapSet entries k v)))
  -- `s.add(x)` and `s.delete(x)` on a set (ECMA-262 §24.2.4.1 and
  -- §24.2.4.4), in the same way.
  | .exprStmt _ (.call _ (.member _ (.ident _ name) "delete") [key]) => do
    match ← env.lookup name with
    | .map entries => return .normal (env.set name (.map (← mapDelete entries (← eval m fuel env key))))
    | .set elems => return .normal (env.set name (.set (← setDelete elems (← eval m fuel env key))))
    | _ => none
  | .exprStmt _ (.call _ (.member _ (.ident _ name) "add") [elem]) => do
    let .set elems ← env.lookup name | none
    return .normal (env.set name (.set (← setAdd elems (← eval m fuel env elem))))
  -- `f(args);`, where `f` is a local function: the call keeps the changes
  -- that the body makes to the caller's variables (`callLocal`).
  | .exprStmt _ (.call _ (.ident _ name) args) => do
    let vs ← evalList m fuel env args
    match fuel with
    | 0 => none
    | fuel + 1 =>
      match env.lookup name with
      | some (.closure params body) =>
        match ← callLocal m fuel env params body vs with
        | (.ok _, after) => some (.normal after)
        | (.error t, _) => some (.ret (.error t))
      | some _ => none
      | none =>
        -- The function runs in its own file (`resolve`), as `evalCall` runs
        -- one, and that file says which parameters it borrows.
        let key ← resolve m name
        let is ← (borrowsOf { m with file := key.file }).lookup key.name
        let targets ← borrowTargetsAt args is
        let targets := targets.map (·.2)
        -- One map passed for two changed parameters would be shared, so
        -- copying each parameter back would not be the JS meaning.
        if !decide targets.Nodup then none
        let (params, body) ← (functionsOf m.program).lookup key
        if !holdMaps env targets then none
        let ps ← is.mapM (params[·]?)
        match ← execStmt { m with file := key.file } fuel (← bindArgs params vs) body with
        | .normal after => return .normal (env.setAll (← borrowedMaps after (targets.zip ps)))
        -- A throw ends the caller too. No `try` body may make a call
        -- (`Stmt.catchSafe`), so nothing can observe the maps after it.
        | .ret (.error t) => return .ret (.error t)
        | _ => none
  | .exprStmt _ (.assign _ .assign (.ident _ name) value) => do
    let _ ← env.lookup name
    return .normal (env.set name (← eval m fuel env value))
  -- `x ??= e` (`LogicalAssignment`, ECMA-262 §13.15.2): `e` runs, and its
  -- value goes to `x`, only when `x` is `null` or `undefined`.
  | .exprStmt _ (.assign _ .coalesce (.ident _ name) value) => do
    match ← env.lookup name with
    | .null | .undefined => return .normal (env.set name (← eval m fuel env value))
    | _ => return .normal env
  | .exprStmt _ (.assign _ op (.ident _ name) value) => do
    let bop ← match op with
      | .add => some BinOp.add | .sub => some .sub | .mul => some .mul | _ => none
    return .normal (env.set name (← binary bop (← env.lookup name) (← eval m fuel env value)))
  | .ifStmt _ test t f => do
    let out ← if (← eval m fuel env test).truthy then execStmt m fuel env t
      else match f with
        | some f => execStmt m fuel env f
        | none => some (.normal env)
    match out with
    | .ret v => some (.ret v)
    | .normal env' => some (.normal (env'.drop (env'.length - env.length)))
    | .brk env' => some (.brk (env'.drop (env'.length - env.length)))
    | .cont env' => some (.cont (env'.drop (env'.length - env.length)))
  | .block _ body => do
    match ← exec m fuel env body with
    | .ret v => some (.ret v)
    | .normal env' => some (.normal (env'.drop (env'.length - env.length)))
    | .brk env' => some (.brk (env'.drop (env'.length - env.length)))
    | .cont env' => some (.cont (env'.drop (env'.length - env.length)))
  | .empty _ => some (.normal env)
  -- `break` and `continue` without a label (ECMA-262 §14.8.2 and §14.9.2).
  | .breakStmt _ => some (.brk env)
  | .continueStmt _ => some (.cont env)
  -- `for (const x of xs)` on an array, a set, a map or a string: the body runs once for
  -- each value that `evalIter` gives, in order, with `x` bound to it in a
  -- new scope (`ForIn/OfBodyEvaluation`, ECMA-262 §14.7.5.7).
  -- A JS loop sees a change to what it runs over while it runs: it visits an
  -- element that the body pushes or adds, and skips one that the body
  -- deletes before the loop reaches it. The model takes the values when the
  -- loop starts, so it gives no value for a body that changes them.
  | .forOfStmt _ .const name iterable body => do
    if Stmt.constLoopAssignedIn .const [name] body then none
    if Stmt.mutatesIterable iterable body then none
    execLoop m fuel env (fun v => some [(name, v)]) body (← evalIter m fuel env iterable)
  -- `for (const [k, v] of xs)`: each run binds the names of the pattern to
  -- the values that iterating the item gives, as `const [k, v] = item` does
  -- (`ForDeclarationBindingInitialization`, ECMA-262 §14.7.5.3).
  | .forOfPattern _ .const p iterable body => do
    if Stmt.constLoopAssignedIn .const p.names body then none
    if Stmt.mutatesIterable iterable body then none
    execLoop m fuel env (fun v => do return (patternBindings p (← iterValues v)).reverse) body
      (← evalIter m fuel env iterable)
  -- `for (let i = k; i < b; i++)` (`ForStatement`, ECMA-262 §14.7.4.2), where
  -- the start `k` is an integer literal: `execCounted` runs the body once for
  -- each value of `i`, in order, with `i` bound to it in a new scope, as in
  -- `CreatePerIterationEnvironment`. JS reads `b` before each run, and the
  -- model reads it once. `countedChanges` checks that the body changes
  -- nothing that `b` reads, so each read gives the same value.
  | .forStmt _ (some ⟨.let, name, _, some start⟩) (some (.binary _ .lt (.ident _ n) bound)) (some update)
      body => do
    if !(n == name && update.incrementsName name) then none
    if Stmt.countedChanges name bound body then none
    let k ← countStart? start
    let .num b ← eval m fuel env bound | none
    execCounted m fuel env name body b k (maxSafe - k + 1).toNat
  -- `switch (d) { … }` (`SwitchStatement` Evaluation, ECMA-262 §14.12.4): the
  -- clauses run in a new scope, and a `break` at the top of a clause ends the
  -- statement. The model leaves out a local declared at the top of a clause,
  -- which the whole case block shares.
  | .switchStmt _ disc clauses => do
    if clausesDeclare clauses then none
    let v ← eval m fuel env disc
    match ← execSwitch m fuel env v clauses with
    | .ret r => some (.ret r)
    | .normal env' => some (.normal (env'.drop (env'.length - env.length)))
    | .brk env' => some (.brk (env'.drop (env'.length - env.length)))
    | .cont env' => some (.cont (env'.drop (env'.length - env.length)))
  -- A function declaration in a block (ECMA-262 §15.2.4) binds its name to
  -- the function. JS binds every declaration of a block when the block
  -- starts, so a call may come before the declaration, and a second
  -- declaration of the name replaces the first for every call. The model
  -- binds the name where the declaration stands, so it gives no value for a
  -- name that is bound already: a second declaration, or a `let` of the
  -- same name. A call before the declaration is a gap that
  -- `interpreter.test.ts` lists, and the translator refuses it.
  | .funDecl _ name _ params _ body =>
    if (env.lookup name).isSome then none
    else some (.normal ((name, .closure (params.map (·.name)) body) :: env))
  | _ => none
termination_by s => (fuel, sizeOf s, 0)

/-- `CaseBlockEvaluation` (ECMA-262 §14.12.4), for a case block whose
`default`, if it has one, is its last clause: the tests of the `case` clauses
run in order, and the first that is `===` to `v` selects its clause. That
clause and the ones after it run. When no test holds, the `default` clause
runs. The interpreter leaves a `default` before other clauses out of the
subset. -/
def execSwitch (m : Scope) (fuel : Nat) (env : Env N) (v : Val N) :
    List (Option Expr × List Stmt) → Option (Outcome N)
  | [] => some (.normal env)
  | [(none, body)] => execFrom m fuel env [(none, body)]
  | (none, _) :: _ :: _ => none
  | (some test, body) :: rest => do
    if ← strictEq v (← eval m fuel env test) then execFrom m fuel env ((some test, body) :: rest)
    else execSwitch m fuel env v rest
termination_by cs => (fuel, sizeOf cs, 1)

/-- Run the statements of `clauses`, from the selected one on: a clause that
does not end in `break` or `return` runs into the next. -/
def execFrom (m : Scope) (fuel : Nat) (env : Env N) :
    List (Option Expr × List Stmt) → Option (Outcome N)
  | [] => some (.normal env)
  | (_, body) :: rest => do
    match ← execCase m fuel env body with
    | (.ret r, _) => some (.ret r)
    | (.normal env', true) => some (.normal env')
    | (.normal env', false) => execFrom m fuel env' rest
    | (.brk env', _) => some (.brk env')
    | (.cont env', _) => some (.cont env')
termination_by cs => (fuel, sizeOf cs, 0)

/-- Run the statements of one clause, up to a `break`, a `continue` or a
`return`. The flag says whether a `break` ended it: a `break` leaves the
`switch` (ECMA-262 §14.12.4), and a `continue` leaves it for the loop around
it. -/
def execCase (m : Scope) (fuel : Nat) (env : Env N) : List Stmt → Option (Outcome N × Bool)
  | [] => some (.normal env, false)
  | s :: rest =>
    if s matches .breakStmt _ then some (.normal env, true) else do
      -- As in `exec`: an assignment to a `const` throws.
      if s.constAssignedIn rest then none
      match ← execStmt m fuel env s with
      | .ret r => some (.ret r, false)
      | .normal env' => execCase m fuel env' rest
      | .brk env' => some (.normal env', true)
      | .cont env' => some (.cont env', false)
termination_by ss => (fuel, sizeOf ss, 0)

/-- Run the body of a `for … of` loop once for each of `items`, in a new scope
with the names that `bind` gives the item: `[(x, v)]` for `for (const x of …)`,
or the names of a pattern. Each run keeps the changes to outer variables, and
drops those names and the variables the body declares. A `continue` ends one
run, and a `break` ends the loop (`LoopContinues`, ECMA-262 §14.7.1.2). -/
def execLoop (m : Scope) (fuel : Nat) (env : Env N) (bind : Val N → Option (Env N)) (body : Stmt) :
    List (Val N) → Option (Outcome N)
  | [] => some (.normal env)
  | x :: xs => do
    match ← execStmt m fuel ((← bind x) ++ env) body with
    | .ret v => some (.ret v)
    | .normal env' => execLoop m fuel (env'.drop (env'.length - env.length)) bind body xs
    | .cont env' => execLoop m fuel (env'.drop (env'.length - env.length)) bind body xs
    | .brk env' => some (.normal (env'.drop (env'.length - env.length)))
termination_by xs => (fuel, sizeOf body, xs.length + 1)

/-- Run the body of `for (let name = k; name < b; name++)`, from the value `k`
of `name` on, while `name < b` holds. Each run keeps the changes to outer
variables, and drops `name` and the variables the body declares. A `continue`
ends one run, the update then adds one to `name`, and a `break` ends the
loop. At most `left` runs may come. The model gives no value for a loop that
would go on past them, as one past `Number.MAX_SAFE_INTEGER` would. -/
def execCounted (m : Scope) (fuel : Nat) (env : Env N) (name : String) (body : Stmt) (b : N) (k : Int) :
    Nat → Option (Outcome N)
  | 0 => none
  | left + 1 =>
    if JSNumber.lt (JSNumber.ofSafeInt k) b then do
      match ← execStmt m fuel ((name, .num (JSNumber.ofSafeInt k)) :: env) body with
      | .ret v => some (.ret v)
      | .normal env' => execCounted m fuel (env'.drop (env'.length - env.length)) name body b (k + 1) left
      | .cont env' => execCounted m fuel (env'.drop (env'.length - env.length)) name body b (k + 1) left
      | .brk env' => some (.normal (env'.drop (env'.length - env.length)))
    else some (.normal env)
termination_by left => (fuel, sizeOf body, left + 1)

/-- Run a statement list, up to its end or its first `return`, `break` or
`continue`. -/
def exec (m : Scope) (fuel : Nat) (env : Env N) : List Stmt → Option (Outcome N)
  | [] => some (.normal env)
  | s :: rest => do
    -- An assignment to a `const` throws; the model gives no value then.
    if s.constAssignedIn rest then none
    match ← execStmt m fuel env s with
    | .ret v => some (.ret v)
    | .normal env' => exec m fuel env' rest
    | .brk env' => some (.brk env')
    | .cont env' => some (.cont env')
termination_by ss => (fuel, sizeOf ss, 0)

end

/-- Call the function `key` of `p` with `args`, as a call expression would
(ECMA-262 §10.2.1): bind each parameter to its argument and run the body.
The result is `.ok` of the value that the body returns, or `.error` of the
value that it throws. -/
def callIn (p : Program) (key : DeclRef) (args : List (Val N)) (fuel : Nat := 64) :
    Option (Except (Val N) (Val N)) := do
  let (params, body) ← (functionsOf p).lookup key
  if moduleTDZ (fun name => (resolveConstant ⟨p, key.file⟩ name).isSome) body then none
  -- As in `evalCall`: the function changes only collections that it owns.
  if !Stmt.ownsChangesBorrow (borrowsOf ⟨p, key.file⟩) params body then none
  let (params, body) := Lexical.scopedFn params body
  match ← execStmt ⟨p, key.file⟩ fuel (← bindArgs params args) body with
  | .ret r => some r
  | .normal _ | .brk _ | .cont _ => none

/-- The value that the call of `key` returns, or none when it throws. -/
def runIn (p : Program) (key : DeclRef) (args : List (Val N)) (fuel : Nat := 64) : Option (Val N) :=
  (callIn p key args fuel).bind Except.toOption

/-- Call the function `name` of the one-file program `m`. -/
def run (m : Module) (name : String) (args : List (Val N)) (fuel : Nat := 64) : Option (Val N) :=
  runIn [("", m)] ⟨"", name⟩ args fuel

end tolean.TypeScript.Eval
