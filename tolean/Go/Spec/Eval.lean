import tolean.Go.Spec.Basic
import tolean.Go.Syntax.Ast
import tolean.Core.Loop
import tolean.Core.Except

/-!
The meaning of the pure Go subset, as an interpreter in Lean.

`eval` and `exec` run the syntax tree that the parser returns, with no
translation in between. `translate_sound` in `tolean/Go/Proof/Package.lean`
proves that when a function that the translator writes as IR gives a value,
this interpreter gives the same value for the same call, and that when it
panics, this interpreter panics too. So a pure function trusts this
interpreter, and no longer the translator.

This file is trusted. Each rule follows the Go specification for the values
that the subset has, and the comments name the section. An expression gives
a `Res`: a value, a panic, or `none` when it leaves the subset. A statement
gives an `Outcome`, which can be a panic too.

The interpreter assumes a program that `go build` accepts. It does not check
types, so it gives a value to some programs that Go refuses, such as
`x := true; x++`. No claim depends on those values, because the translator
refuses such programs.

- `int` and `int64` values are `Int`. Each `+`, `-` and `*` wraps its
  result into the 64-bit range with `wrap64`, as Go's two's-complement
  arithmetic does. So `int` is 64 bits wide, as on every 64-bit platform.
- `/` and `%` on integers panic when the divisor is zero (Go specification,
  "Integer operators" and "Run-time panics"). The panic value is the kind
  of the runtime error (`Panic`), because the specification defines no text
  for it.
- A string is a Lean `String`. Go strings are bytes, but `+` and `==` on
  valid UTF-8 agree with `++` and `=` on Lean strings. The interpreter refuses
  the escapes that can make other bytes, such as `\xff`.
-/
namespace tolean.Go.Eval

open tolean.Go.Syntax
open tolean.Core (Res)

/-- A Go value of the subset. `pair` holds the results of a function with
several results (Go specification, "Function types" and "Return
statements"): `(a, b, c)` is `pair a (pair b c)`, nested to the right as
Lean's tuples are. No Go variable holds a `pair`; an assignment takes it
apart. -/
inductive Val where
  | int (i : Int)
  | bool (b : Bool)
  | str (s : String)
  /-- A struct: the value of each field, in the order that its type declares
  them (Go specification, "Struct types"). -/
  | strct (fields : List (String × Val))
  /-- The results of a call with several results: `pair a (pair b c)` for
  `a, b, c`. -/
  | pair (a b : Val)
  /-- A slice: its elements, in order (Go specification, "Slice types"). The
  subset never changes an element or appends, so a slice is its list of
  elements, which no other slice shares. -/
  | slice (elems : List Val)
  /-- A value of type `error`: `none` is `nil`, and otherwise how the error
  was made (`errors.New` or `fmt.Errorf` with a leading `%w`). -/
  | err (e : tolean.Go.error)
  /-- What a check of an operation finds: the panic that the operation causes,
  or `none`. The value of a panic is `fault (some p)`. No Go variable holds
  one. -/
  | fault (p : Option tolean.Go.Panic)
deriving Inhabited, Repr

mutual

/-- Equality of values. `deriving DecidableEq` does not handle the list of
fields, so it is written out. -/
def Val.decEq : (a b : Val) → Decidable (a = b)
  | .int a, .int b => if h : a = b then isTrue (h ▸ rfl) else isFalse (by simp [h])
  | .bool a, .bool b => if h : a = b then isTrue (h ▸ rfl) else isFalse (by simp [h])
  | .str a, .str b => if h : a = b then isTrue (h ▸ rfl) else isFalse (by simp [h])
  | .strct a, .strct b =>
    match Val.decEqFields a b with
    | isTrue h => isTrue (h ▸ rfl)
    | isFalse h => isFalse (by simp [h])
  | .pair a b, .pair c d =>
    match Val.decEq a c, Val.decEq b d with
    | isTrue h1, isTrue h2 => isTrue (by rw [h1, h2])
    | isFalse h, _ => isFalse (by simp [h])
    | _, isFalse h => isFalse (by simp [h])
  | .slice a, .slice b =>
    match Val.decEqList a b with
    | isTrue h => isTrue (h ▸ rfl)
    | isFalse h => isFalse (by simp [h])
  | .err a, .err b => if h : a = b then isTrue (h ▸ rfl) else isFalse (by simp [h])
  | .fault a, .fault b => if h : a = b then isTrue (h ▸ rfl) else isFalse (by simp [h])
  | .int _, .bool _ | .int _, .str _ | .int _, .strct _
  | .bool _, .int _ | .bool _, .str _ | .bool _, .strct _
  | .str _, .int _ | .str _, .bool _ | .str _, .strct _
  | .strct _, .int _ | .strct _, .bool _ | .strct _, .str _
  | .int _, .pair .. | .bool _, .pair .. | .str _, .pair .. | .strct _, .pair ..
  | .pair .., .int _ | .pair .., .bool _ | .pair .., .str _ | .pair .., .strct _
  | .slice _, .int _ | .slice _, .bool _ | .slice _, .str _ | .slice _, .strct _ | .slice _, .pair ..
  | .int _, .slice _ | .bool _, .slice _ | .str _, .slice _ | .strct _, .slice _ | .pair .., .slice _
  | .err _, .int _ | .err _, .bool _ | .err _, .str _ | .err _, .strct _ | .err _, .pair ..
  | .err _, .slice _ | .int _, .err _ | .bool _, .err _ | .str _, .err _ | .strct _, .err _
  | .pair .., .err _ | .slice _, .err _
  | .fault _, .int _ | .fault _, .bool _ | .fault _, .str _ | .fault _, .strct _ | .fault _, .pair ..
  | .fault _, .slice _ | .fault _, .err _ | .int _, .fault _ | .bool _, .fault _ | .str _, .fault _
  | .strct _, .fault _ | .pair .., .fault _ | .slice _, .fault _ | .err _, .fault _ =>
    isFalse (by simp)

def Val.decEqFields : (a b : List (String × Val)) → Decidable (a = b)
  | [], [] => isTrue rfl
  | [], _ :: _ | _ :: _, [] => isFalse (by simp)
  | (n, v) :: a, (m, w) :: b =>
    if hn : n = m then
      match Val.decEq v w, Val.decEqFields a b with
      | isTrue hv, isTrue ha => isTrue (by rw [hn, hv, ha])
      | isFalse hv, _ => isFalse (by simp [hv])
      | _, isFalse ha => isFalse (by simp [ha])
    else isFalse (by simp [hn])

def Val.decEqList : (a b : List Val) → Decidable (a = b)
  | [], [] => isTrue rfl
  | [], _ :: _ | _ :: _, [] => isFalse (by simp)
  | v :: a, w :: b =>
    match Val.decEq v w, Val.decEqList a b with
    | isTrue hv, isTrue ha => isTrue (by rw [hv, ha])
    | isFalse hv, _ => isFalse (by simp [hv])
    | _, isFalse ha => isFalse (by simp [ha])

end

instance : DecidableEq Val := Val.decEq

/-- The value of a panic. -/
@[match_pattern] abbrev Val.panic (p : tolean.Go.Panic) : Val := .fault (some p)

/-- The variables in scope, innermost first. -/
abbrev Env := List (String × Val)

/-- Change the innermost variable named `name`. -/
def Env.set (env : Env) (name : String) (v : Val) : Env :=
  match env with
  | [] => []
  | (n, old) :: rest => if n == name then (n, v) :: rest else (n, old) :: Env.set rest name v

/-! ### Literals -/

/-- The value of one digit, or 99 for a character that is no digit. -/
def digitValue (c : Char) : Nat :=
  if c.isDigit then c.toNat - '0'.toNat
  else if 'a' ≤ c && c ≤ 'f' then c.toNat - 'a'.toNat + 10
  else if 'A' ≤ c && c ≤ 'F' then c.toNat - 'A'.toNat + 10
  else 99

/-- The value of a nonempty list of digits in base `radix`. -/
def digitsIn (radix : Nat) (digits : List Char) : Option Nat :=
  if digits.isEmpty then none
  else digits.foldlM (fun acc c =>
    let d := digitValue c
    if d < radix then some (acc * radix + d) else none) 0

/-- The value of an integer literal (Go specification, "Integer literals").
An `_` may stand between digits. `0x`, `0b` and `0o` start a hexadecimal,
binary or octal literal, and a `0` before more digits starts an octal one. -/
def intLit? (raw : String) : Option Int :=
  match raw.toList.filter (· != '_') with
  | '0' :: 'x' :: ds | '0' :: 'X' :: ds => Int.ofNat <$> digitsIn 16 ds
  | '0' :: 'b' :: ds | '0' :: 'B' :: ds => Int.ofNat <$> digitsIn 2 ds
  | '0' :: 'o' :: ds | '0' :: 'O' :: ds => Int.ofNat <$> digitsIn 8 ds
  | '0' :: d :: ds => Int.ofNat <$> digitsIn 8 (d :: ds)
  | ds => Int.ofNat <$> digitsIn 10 ds

/-- The characters of an interpreted string literal after its escapes, or
none for an escape that the subset leaves out (Go specification, "String
literals"). The octal, `\x`, `\u` and `\U` escapes are left out, because the
first two can make bytes that are not UTF-8. `\'` is valid only in a rune
literal, so Go refuses it in a string. -/
def unescape : List Char → Option (List Char)
  | [] => some []
  | '\\' :: c :: rest => do
    let e ← match c with
      | 'a' => some (Char.ofNat 7)
      | 'b' => some (Char.ofNat 8)
      | 'f' => some (Char.ofNat 12)
      | 'n' => some '\n'
      | 'r' => some '\r'
      | 't' => some '\t'
      | 'v' => some (Char.ofNat 11)
      | '\\' => some '\\'
      | '"' => some '"'
      | _ => none
    return e :: (← unescape rest)
  | '\\' :: [] => none
  | c :: rest => do return c :: (← unescape rest)

/-- The value of a string literal (Go specification, "String literals"). A
raw literal, in backquotes, holds its text without the carriage returns. -/
def stringLit? (raw : String) : Option String :=
  match raw.toList with
  | '`' :: rest => some (String.ofList (rest.dropLast.filter (· != '\r')))
  | '"' :: rest => String.ofList <$> unescape rest.dropLast
  | _ => none

/-! ### Operators -/

/-- A binary operator of the subset. -/
inductive BinOp where
  | add | sub | mul | quo | rem | eq | ne | lt | le | gt | ge | land | lor
deriving DecidableEq, Repr, Inhabited

def BinOp.ofString? : String → Option BinOp
  | "+" => some .add | "-" => some .sub | "*" => some .mul
  | "/" => some .quo | "%" => some .rem
  | "==" => some .eq | "!=" => some .ne
  | "<" => some .lt | "<=" => some .le | ">" => some .gt | ">=" => some .ge
  | "&&" => some .land | "||" => some .lor
  | _ => none

/-- `==` on two values of the same type (Go specification, "Comparison
operators"). -/
def eqBasic : Val → Val → Option Bool
  | .int a, .int b => some (decide (a = b))
  | .bool a, .bool b => some (decide (a = b))
  | .str a, .str b => some (decide (a = b))
  | _, _ => none

/-- Two structs with the same field names are equal when each pair of
fields is (Go specification, "Comparison operators": "Struct types are
comparable if all their field types are comparable. Two struct values are
equal if their corresponding non-blank field values are equal."). The subset's
fields have basic types. -/
def eqFields : List (String × Val) → List (String × Val) → Option Bool
  | [], [] => some true
  | (f, a) :: fs, (g, b) :: gs => do
    unless f == g do none
    let x ← eqBasic a b
    let y ← eqFields fs gs
    return x && y
  | _, _ => none

def eqVal : Val → Val → Option Bool
  | .int a, .int b => some (decide (a = b))
  | .bool a, .bool b => some (decide (a = b))
  | .str a, .str b => some (decide (a = b))
  | .strct fs, .strct gs => eqFields fs gs
  -- Go compares an error with `nil`. Two errors that are not `nil` compare
  -- by the identity of what made them, which the model leaves out.
  | .err a, .err b => if a.isNone || b.isNone then some (a.isNone && b.isNone) else none
  | _, _ => none

theorem eqFields_nil : eqFields [] [] = some true := rfl
theorem eqFields_cons (f g : String) (a b : Val) (fs gs : List (String × Val)) :
    eqFields ((f, a) :: fs) ((g, b) :: gs) =
      if f = g then (do let x ← eqBasic a b; let y ← eqFields fs gs; return x && y) else none := by
  simp only [eqFields]
  by_cases h : f = g <;> simp [h]

/-- The bytes of a string (Go specification, "String types"): a Go string is
a sequence of bytes, and the bytes of a Lean `String` are its UTF-8
encoding. -/
def strBytes (s : String) : List UInt8 := s.toUTF8.toList

/-- A binary operator on the values of its operands (Go specification,
"Arithmetic operators" and "Comparison operators"). Integer `+`, `-` and `*`
wrap, and `+` on strings joins them. `&&` and `||` evaluate their right
operand only when they need it, so `eval` runs them itself, and this gives
their value once both operands have one. -/
def binary : BinOp → Val → Val → Option Val
  | .add, .int a, .int b => some (.int (wrap64 (a + b)))
  | .add, .str a, .str b => some (.str (a ++ b))
  | .sub, .int a, .int b => some (.int (wrap64 (a - b)))
  | .mul, .int a, .int b => some (.int (wrap64 (a * b)))
  | .eq, a, b => (eqVal a b).map .bool
  | .ne, a, b => (eqVal a b).map (.bool ∘ not)
  | .lt, .int a, .int b => some (.bool (decide (a < b)))
  | .le, .int a, .int b => some (.bool (decide (a ≤ b)))
  | .gt, .int a, .int b => some (.bool (decide (a > b)))
  | .ge, .int a, .int b => some (.bool (decide (a ≥ b)))
  -- Strings are ordered lexically, byte by byte (Go specification,
  -- "Comparison operators").
  | .lt, .str a, .str b => some (.bool (decide (strBytes a < strBytes b)))
  | .le, .str a, .str b => some (.bool (decide (strBytes a ≤ strBytes b)))
  | .gt, .str a, .str b => some (.bool (decide (strBytes a > strBytes b)))
  | .ge, .str a, .str b => some (.bool (decide (strBytes a ≥ strBytes b)))
  | .land, .bool a, .bool b => some (.bool (a && b))
  | .lor, .bool a, .bool b => some (.bool (a || b))
  | _, _, _ => none

/-- The value of the run-time panic that an integer division by zero causes
(Go specification, "Run-time panics"). Go panics with a `runtime.Error`, and
the interpreter models it by the text of its `Error` method. -/
def divideByZero : Val := .panic .divideByZero

/-- A binary operator on the values of its operands, which can panic (Go
specification, "Integer operators"). `/` truncates toward zero and `%` takes
the sign of the dividend, as `Int.tdiv` and `Int.tmod` do. A zero divisor
panics. The quotient of the most negative value and `-1` overflows, and it
wraps to the most negative value, as `wrap64` does. The remainder never
overflows. The other operators are `binary`. -/
def operate : BinOp → Val → Val → Res Val Val
  | .quo, .int a, .int b =>
    if b = 0 then .fail divideByZero else .ok (.int (wrap64 (a.tdiv b)))
  | .rem, .int a, .int b =>
    if b = 0 then .fail divideByZero else .ok (.int (a.tmod b))
  | o, a, b => Res.lift (binary o a b)

/-- `s[i]` on a string or a slice (Go specification, "Index expressions"): the
byte at index `i` of a string, of type `byte`, which the interpreter holds as
an integer, or the element at index `i` of a slice. An index out of range
panics. -/
def indexString : Val → Val → Res Val Val
  | .str s, .int i =>
    if h : 0 ≤ i ∧ i.toNat < (strBytes s).length then .ok (.int (strBytes s)[i.toNat].toNat)
    else .fail (.panic .indexOutOfRange)
  -- On a slice, the element at index `i`.
  | .slice vs, .int i =>
    if h : 0 ≤ i ∧ i.toNat < vs.length then .ok vs[i.toNat]
    else .fail (.panic .indexOutOfRange)
  | _, _ => none

/-- `s[a:]` on a slice (Go specification, "Slice expressions"): the elements
from index `a` on, after the test `0 ≤ a ≤ len(s)`. The high bound is the
length, so the capacity never matters. -/
def sliceFromVal : Val → Val → Res Val Val
  | .slice vs, .int a =>
    if 0 ≤ a ∧ a.toNat ≤ vs.length then .ok (.slice (vs.drop a.toNat))
    else .fail (.panic .sliceOutOfRange)
  | _, _ => none

/-- `s[i] = v` on a slice (Go specification, "Assignment statements"): the
slice with `v` at index `i`, after the test of the index. -/
def setIndex : Val → Val → Val → Res Val Val
  | .slice vs, .int i, v =>
    if 0 ≤ i ∧ i.toNat < vs.length then .ok (.slice (vs.set i.toNat v))
    else .fail (.panic .indexOutOfRange)
  | _, _, _ => none

/-- A predeclared function of the subset: `len`, the conversions to `int` and
`int64`, `append` and `make`. `convert u` is a conversion to a type of the
package whose underlying type is the predeclared type `u`. -/
inductive Builtin where
  | len | toInt | toInt64 | append | make
  | convert (u : String)
deriving DecidableEq, Repr

/-- A predeclared function on the value of its argument. `len` of a string is
its number of bytes, and of a slice its number of elements (Go specification,
"Length and capacity"). A conversion
of an integer to `int` or `int64` keeps its value, because every integer
type of the subset fits in 64 bits (Go specification, "Conversions"). Go
refuses a conversion of a `bool` or a `string` to an integer type, so the
interpreter keeps any value, as it does for other programs that Go
refuses. `limit` is `Program.lengthLimit`. -/
def applyBuiltin (limit : Option Nat) : Builtin → Val → Option Val
  | .len, .str s =>
    if limit.all ((strBytes s).length ≤ ·) then some (.int (strBytes s).length) else none
  | .len, .slice vs => some (.int vs.length)
  | .len, _ => none
  | .toInt, v => some v
  | .toInt64, v => some v
  -- `append` and `make` take other arguments, and `eval` runs them itself.
  | .append, _ | .make, _ => none
  -- A conversion to a type with the same underlying type keeps the value
  -- (Go specification, "Conversions"). An integer converted to a string
  -- type is the UTF-8 encoding of a code point, which the subset leaves out.
  | .convert u, v =>
    if u == "string" then match v with
      | .str s => some (.str s)
      | _ => none
    else some v

/-- A unary operator on the value of its operand. `-` wraps, as `0 - x`
does. -/
def unary : String → Val → Option Val
  | "-", .int i => some (.int (wrap64 (-i)))
  | "!", .bool b => some (.bool !b)
  | _, _ => none

/-- What an assignment operator does (Go specification, "Assignment
statements"): `:=` declares, `=` assigns, and `x op= y` assigns `x op y`. -/
inductive AssignKind where
  | define | assign
  | compound (op : BinOp)
deriving DecidableEq, Repr

def AssignKind.ofString? : String → Option AssignKind
  | ":=" => some .define | "=" => some .assign
  | "+=" => some (.compound .add) | "-=" => some (.compound .sub)
  | "*=" => some (.compound .mul)
  | "/=" => some (.compound .quo) | "%=" => some (.compound .rem)
  | _ => none

/-- `x++` is `x += 1`, and `x--` is `x -= 1` (Go specification, "IncDec
statements"). -/
def incDecOp? : String → Option BinOp
  | "++" => some .add | "--" => some .sub
  | _ => none

/-! ### Programs -/

/-- What a statement list does: it runs to its end with the variables it
leaves, it returns a value, it panics with a value, or it runs `break` or
`continue` with the variables at that point (Go specification, "Break
statements" and "Continue statements"). -/
inductive Outcome where
  | normal (env : Env)
  | ret (v : Val)
  | panic (v : Val)
  | brk (env : Env)
  | cont (env : Env)
deriving Inhabited

/-- A loop ends the function both when its body returns and when it panics,
so the shared loop runner carries both as its return value: `.ok` for a
return and `.error` for a panic. -/
def Outcome.toLoop : Outcome → tolean.Core.Loop.Outcome Env (Except Val Val)
  | .normal env => .normal env
  | .ret value => .ret (.ok value)
  | .panic value => .ret (.error value)
  | .brk env => .brk env
  | .cont env => .cont env

def Outcome.fromLoop : tolean.Core.Loop.Outcome Env (Except Val Val) → Option Outcome
  | .normal env => some (.normal env)
  | .ret (.ok value) => some (.ret value)
  | .ret (.error value) => some (.panic value)
  | _ => none

/-- Run `k` on the value of an expression. When the expression panics, the
statement panics with the same value. -/
def withValue (r : Res Val Val) (k : Val → Option Outcome) : Option Outcome :=
  match r with
  | none => none
  | some (.error x) => some (.panic x)
  | some (.ok v) => k v

@[simp] theorem withValue_ok (v : Val) (k : Val → Option Outcome) :
    withValue (some (.ok v)) k = k v := rfl

@[simp] theorem withValue_error (x : Val) (k : Val → Option Outcome) :
    withValue (some (.error x)) k = some (.panic x) := rfl

@[simp] theorem withValue_none (k : Val → Option Outcome) : withValue none k = none := rfl

/-- Run `k` on the values of a list of expressions, as `withValue` does. -/
def withValues (r : Res Val (List Val)) (k : List Val → Option Outcome) : Option Outcome :=
  match r with
  | none => none
  | some (.error x) => some (.panic x)
  | some (.ok vs) => k vs

@[simp] theorem withValues_ok (vs : List Val) (k : List Val → Option Outcome) :
    withValues (some (.ok vs)) k = k vs := rfl

@[simp] theorem withValues_error (x : Val) (k : List Val → Option Outcome) :
    withValues (some (.error x)) k = some (.panic x) := rfl

@[simp] theorem withValues_none (k : List Val → Option Outcome) : withValues none k = none := rfl

/-! ### Several values -/

/-- The results of a function with several results, as one value. -/
def tupleVal : List Val → Val
  | [] => .bool true
  | [v] => v
  | v :: vs => .pair v (tupleVal vs)

/-- The `n` results that the value `v` holds, for `n` at least 1. -/
def untuple : Nat → Val → Option (List Val)
  | 0, _ => none
  | 1, v => some [v]
  | n + 2, .pair a b => do return a :: (← untuple (n + 1) b)
  | _ + 2, _ => none

/-- The names on the left of an assignment, which must all be identifiers.
`_` is the blank identifier. -/
def lhsNames : List Expr → Option (List String)
  | [] => some []
  | .ident _ x :: rest => do return x :: (← lhsNames rest)
  | _ :: _ => none

/-- The variables that the names get, in order, without the blank
identifier, which declares and assigns nothing (Go specification, "Blank
identifier"). -/
def bindings (names : List String) (vs : List Val) : List (String × Val) :=
  (names.zip vs).filter (·.1 != "_")

/-- Declare each variable of `bs` in order. -/
def pushAll (bs : List (String × Val)) (env : Env) : Env :=
  bs.foldl (fun env b => b :: env) env

/-- Assign each variable of `bs` in order, when every one is in scope. -/
def setAll (env : Env) : List (String × Val) → Option Env
  | [] => some env
  | (x, v) :: bs => do
    let _ ← env.lookup x
    setAll (env.set x v) bs

/-- The key that stands for `len(s)` among the names that a bound reads. No
Go identifier contains a parenthesis, so it is never a name. A body may
change the elements of `s`, but not its length, when the bound reads `s`
only through `len(s)`. -/
def lenKey (s : String) : String := "len(" ++ s ++ ")"

/-- The names that a bound of a counted loop reads, when the bound is an
integer literal, a name, `len` of a name, or `+`, `-` and `*` of such bounds.
`len(s)` reads `len` and `lenKey s`. Other bounds give `none`. -/
def boundReads : Expr → Option (List String)
  | .ident _ name => some [name]
  | .lit _ .int _ => some []
  | .paren _ e => boundReads e
  | .call _ (.ident _ "len") [.ident _ s] false => some ["len", lenKey s]
  | .binary _ op a b =>
    if op == "+" || op == "-" || op == "*" then do
      return (← boundReads a) ++ (← boundReads b)
    else none
  | _ => none

/-- A counted head `for i := a; i < b; i++`: the counter, the bounds, and the
names that `b` reads. Go evaluates `b` before each iteration. The bound may
not read the counter, and `countedBodySafe` keeps the body from changing
what it reads, so each test sees the value that `b` has before the loop. The
counter stays below `b`, so `i++` never passes Go's signed 64-bit range. -/
def countedHead : Option Stmt → Option Expr → Option Stmt →
    Option (String × Expr × Expr × List String)
  | some (.assign _ ":=" [.ident _ index] [start]),
      some (.binary _ "<" (.ident _ test) stop),
      some (.incDec _ "++" (.ident _ step)) => do
    if index != test || index != step then none
    let _ ← boundReads start
    let reads ← boundReads stop
    if reads.contains index then none
    return (index, start, stop, reads)
  | _, _, _ => none

mutual

/-- `name` is one that the body must neither change nor shadow: one of
`fixed`, or a slice whose length `fixed` reads (`lenKey`). -/
def fixedName (fixed : List String) (name : String) : Bool :=
  fixed.contains name || fixed.contains (lenKey name)

/-- This subset does not allow the body to change or shadow the counter or a
name that the bound reads, given in `fixed`. It may set an element of a
slice whose length alone the bound reads, which keeps the length
(`Proof.Bound.counted_bound_fixed`). It also excludes nested loops until
their frame proof is available. -/
def countedBodySafe (fixed : List String) : Stmt → Bool
  | .assign _ _ [.ident _ name] [_] => !fixedName fixed name
  | .assign _ "=" [.index _ (.ident _ name) _] [_] => !fixed.contains name
  -- `a, b := g(…)`, as a call of a function that assigns state gives.
  | .assign _ _ (l₁ :: l₂ :: ls) [_] =>
    match lhsNames (l₁ :: l₂ :: ls) with
    | some names => !names.any (fixedName fixed)
    | none => false
  | .incDec _ _ (.ident _ name) => !fixedName fixed name
  | .ret _ _ => true
  | .brk _ | .cont _ => true
  | .block _ ss => countedStatementsSafe fixed ss
  | .ifStmt _ none _ t none => countedBodySafe fixed t
  | .ifStmt _ none _ t (some e) => countedBodySafe fixed t && countedBodySafe fixed e
  | .switchStmt _ none _ _ cs => countedClausesSafe fixed cs
  | .decl _ (.mk _ "var" [.value _ [name] _ _]) => !fixedName fixed name
  | _ => false

def countedStatementsSafe (fixed : List String) : List Stmt → Bool
  | [] => true
  | s :: ss => countedBodySafe fixed s && countedStatementsSafe fixed ss

def countedClausesSafe (fixed : List String) : List CaseClause → Bool
  | [] => true
  | .mk _ _ body :: cs => countedStatementsSafe fixed body && countedClausesSafe fixed cs

end


mutual

/-- Some `continue` of the statement goes to the loop around it. The subset
has no loop inside a condition-only loop, so every `continue` does. -/
def stmtContinues : Stmt → Bool
  | .cont _ => true
  | .block _ ss => stmtsContinue ss
  | .ifStmt _ _ _ t e => stmtContinues t || optStmtContinues e
  | .switchStmt _ _ _ _ cs => clausesContinue cs
  | _ => false

def stmtsContinue : List Stmt → Bool
  | [] => false
  | s :: ss => stmtContinues s || stmtsContinue ss

def optStmtContinues : Option Stmt → Bool
  | none => false
  | some s => stmtContinues s

def clausesContinue : List CaseClause → Bool
  | [] => false
  | .mk _ _ body :: cs => stmtsContinue body || clausesContinue cs

end

/-- The name under which the interpreter keeps the value of a
condition-only loop's counter for one iteration. Go names have no `'`, so no
Go code reads or writes it. -/
def whileIndex (index : String) : String := index ++ "'"

/-- A condition-only loop `for i < b { …; i++ }` (Go specification, "For
statements with single condition"), as the counted loop
`for i' := i; i' < b; i'++ { i = i'; …; i++ }`, where `i'` is
`whileIndex i`.

The body ends with `i++` and changes `i` nowhere else, and it has no
`continue`, which would skip the `i++`. The counted loop then gives `i` the
same values: each iteration starts with `i = i'`, the value that the
condition-only loop has there, and ends with `i++`, so after the last
iteration `i` is `b`, as after the condition fails. `countedBodySafe` on the
counted body keeps `b` from reading `i` and keeps the body from changing what
`b` reads, so the condition sees the bound that it has before the loop. -/
def whileForm (sp : Span) (init : Option Stmt) (cond : Option Expr) (post : Option Stmt)
    (bsp : Span) (body : List Stmt) : Option Stmt :=
  match init, cond, post with
  | none, some (.binary csp "<" (.ident isp index) stop), none =>
    match body.getLast? with
    | some (.incDec _ "++" (.ident _ step)) =>
      if step != index || !countedStatementsSafe [index] body.dropLast || stmtsContinue body then
        none
      else
        let k := whileIndex index
        some (.forStmt sp (some (.assign sp ":=" [.ident isp k] [.ident isp index]))
          (some (.binary csp "<" (.ident isp k) stop)) (some (.incDec sp "++" (.ident isp k)))
          (.block bsp (.assign sp "=" [.ident isp index] [.ident isp k] :: body)))
    | _ => none
  | _, _, _ => none

/-- The functions of a package and the names it declares at the top level. -/
structure Program where
  /-- Each function without a receiver: its name, the names of its
  parameters in order, and its body. -/
  funcs : List (String × List String × Stmt)
  /-- The names that the package or its imports declare. A name such as
  `int` or `true` is predeclared only when the package does not declare it. -/
  names : List String
  /-- Each package-level constant, and each package-level variable that
  never changes, that the subset models: its name, its type when the
  declaration names one, and its value. -/
  consts : List (String × Option Expr × Val) := []
  /-- Each struct type that the package declares: its name, and the name and
  type of each field, in order. -/
  structs : List (String × List (String × Expr)) := []
  /-- Each type that the package declares over a predeclared type, such as
  `type Celsius int`: its name and the name of the predeclared type. -/
  types : List (String × String) := []
  /-- Each package-level variable that some code of the package changes and
  that the subset models: its name, its type when the declaration names one,
  and its initial value. A function that uses one takes the current value of
  each as a parameter, in front of its own parameters. -/
  vars : List (String × Option Expr × Val) := []
  /-- The functions that use a variable of `vars`, or call such a function. -/
  stateful : List String := []
  /-- The functions whose body assigns a variable of `vars`, or calls such a
  function. Each returns the final value of every variable of `vars` after
  its own results. -/
  writers : List String := []
  /-- The number of results of each function. -/
  arities : List (String × Nat) := []
  /-- Each method name that one method of the package declares, and the
  name of its function, `T.M`. -/
  methods : List (String × String) := []
  /-- The complete paths of the packages that the file imports under their
  own names, such as `errors`, `fmt` or `example.com/errors`. -/
  imports : List String := []
  /-- When this is `some n`, `append` has no result for a slice of more than `n`
  elements, and `len` has none for a string of more than `n` bytes. `program` has
  no limit, as the translated code has none, but the length of a Go slice or
  string fits in an `int`. The proof that `Spec/Run.lean` agrees sets this limit,
  so it says nothing about longer ones. -/
  lengthLimit : Option Nat := none

/-- The names of the parameters, in order. A parameter without a name, as in
`func f(int) int`, still takes an argument, and its name is `_`, which no
code can read. -/
def paramNames (fields : List Field) : List String :=
  fields.flatMap fun
    | .mk _ [] _ _ => ["_"]
    | .mk _ names _ _ => names

/-- The last part of an import path, without the quotes of its literal. The
quotes are dropped character by character rather than with `String.replace`.
In Lean 4.30, `replace` with a string pattern compiles to a call of a
standard library helper that the WebAssembly build of the library does not
have, so the playground's translator would not link. -/
def importName (raw : String) : String :=
  String.ofList (((raw.splitOn "/").getLast?.getD raw).toList.filter (· != '"'))

/-- The quoted path of an import without its quotes, dropped character by
character for the same reason as in `importName`. -/
def importPath (raw : String) : String :=
  String.ofList (raw.toList.filter (· != '"'))

/-- The UTF-8 bytes of one character. -/
def utf8Bytes (c : Char) : List Nat :=
  (String.singleton c).toUTF8.toList.map (·.toNat)

/-- The bytes of an interpreted import path after its escapes (Go
specification, "Rune literals" and "String literals"): the simple escapes of
`unescape`, `\x` with two hex digits and `\` with three octal digits for one
byte, and `\u` and `\U` with four and eight hex digits for a character in
UTF-8. An escape that Go refuses gives none. -/
def importBytes : List Char → Option (List Nat)
  | [] => some []
  | '\\' :: 'x' :: a :: b :: rest => do
    let n ← digitsIn 16 [a, b]
    return n :: (← importBytes rest)
  | '\\' :: 'u' :: a :: b :: c :: d :: rest => do
    let n ← digitsIn 16 [a, b, c, d]
    if n.isValidChar then return utf8Bytes (Char.ofNat n) ++ (← importBytes rest)
    else none
  | '\\' :: 'U' :: a :: b :: c :: d :: e :: f :: g :: k :: rest => do
    let n ← digitsIn 16 [a, b, c, d, e, f, g, k]
    if n.isValidChar then return utf8Bytes (Char.ofNat n) ++ (← importBytes rest)
    else none
  | '\\' :: a :: b :: c :: rest => do
    if digitValue a < 8 then
      let n ← digitsIn 8 [a, b, c]
      if n < 256 then return n :: (← importBytes rest) else none
    else
      let e ← unescape ['\\', a]
      return (e.flatMap utf8Bytes) ++ (← importBytes (b :: c :: rest))
  | '\\' :: a :: rest => do
    let e ← unescape ['\\', a]
    return (e.flatMap utf8Bytes) ++ (← importBytes rest)
  | '\\' :: [] => none
  | c :: rest => do return utf8Bytes c ++ (← importBytes rest)
termination_by l => l.length

/-- The path of an import: the value of its literal, raw or interpreted, or
none when the literal does not decode to UTF-8 text. -/
def importLit? (raw : String) : Option String :=
  match raw.toList with
  | '"' :: rest => do
    let bytes ← importBytes rest.dropLast
    String.fromUTF8? (ByteArray.mk (bytes.map (·.toUInt8)).toArray)
  | _ => stringLit? raw

/-- The path of an import, decoded, or its text without quotes when it does
not decode. `importFails` then refuses the package, so the second form
never gives a meaning. -/
def importPathOf (raw : String) : String :=
  (importLit? raw).getD (importPath raw)

/-- Whether some import of the declaration does not decode. -/
def importFails : Decl → Bool
  | .gen (.mk _ _ specs) => specs.any fun
    | .import _ raw _ => (importLit? raw).isNone
    | _ => false
  | _ => false

/-- The complete paths of the packages that one declaration imports under
their own names. The subset gives standard library meaning to `errors.New`
and `fmt.Errorf` only when the path is exactly `errors` or `fmt`: a package
`example.com/errors` also has the name `errors` but may define `New`
otherwise. -/
def importsOf : Decl → List String
  | .gen (.mk _ _ specs) => specs.flatMap fun
    | .import _ raw none => [importPathOf raw]
    | _ => []
  | _ => []

/-- The name and complete path of each import of one declaration: its
alias when it has one, else the last part of its path. The path is the
value of its literal (`importLit?`), so `` `fmt` ``, `"\x66mt"`, `"\146mt"`
and `"\u0066mt"` are all `fmt`. -/
def importBindings : Decl → List (String × String)
  | .gen (.mk _ _ specs) => specs.flatMap fun
    | .import _ raw alias =>
      let p := importPathOf raw
      [(alias.getD ((p.splitOn "/").getLast?.getD p), p)]
    | _ => []
  | _ => []

/-- Standard library paths whose package clause names the last part of the
path, so that an import of one without an alias binds that name. -/
def knownStdPaths : List String :=
  ["errors", "fmt", "strings", "strconv", "bytes", "math", "math/bits", "sort",
   "unicode", "unicode/utf8", "time", "context", "io", "os", "sync", "slices", "maps"]

/-- The paths that the package imports under their own names, keeping a
path only when no import of any file may bind the same name to another path.
The declarations of a package come from all its files, and each file has
its own imports: `a.go` may import `errors` while `b.go` imports
`example.com/errors`, so a call `errors.New` in `b.go` is not the
standard library's. An import without an alias binds the name in the
package clause of the imported package, which need not be the last part of
its path: `example.com/custom` may say `package errors`. The translator
does not read that clause, so an import without an alias of a path outside
`knownStdPaths` may bind any name, and then no path keeps its meaning.
Since the declarations do not record their file, a name that two imports
bind to different paths gives no package meaning at all. -/
def packageImports (decls : List Decl) : List String :=
  let bindings := decls.flatMap importBindings
  let unknown := (decls.flatMap importsOf).any (!knownStdPaths.contains ·)
  if unknown || decls.any importFails then []
  else (decls.flatMap importsOf).filter fun path =>
    bindings.all fun (n, q) => n != importName path || q == path

/-- `x` names a package whose functions the subset calls, `errors` or `fmt`.
A method call on `x` is then a call of the package. -/
def pkgName : Expr → Bool
  | .ident _ n => n == "errors" || n == "fmt"
  | _ => false

/-- A format of `fmt.Errorf` that the subset models: a string literal that
starts with `%w` and has no other verb, so that the error wraps the first
argument, its only one, and the rest of the message is text. -/
def errorfFormat : Expr → Bool
  | .lit _ .string raw =>
    match stringLit? raw with
    | some f => f.startsWith "%w" && (f.toList.filter (· == '%')).length == 1
    | none => false
  | _ => false

/-- The names that one top-level declaration binds. `init` and `_` bind
nothing, and a method binds no package name. An import binds its name, or the
last part of its path, which is all a file can use to name it. -/
def declNames : Decl → List String
  | .func _ none name .. => if name == "init" || name == "_" then [] else [name]
  | .func _ (some _) .. => []
  | .gen (.mk _ _ specs) => specs.flatMap fun
    | .type _ name _ _ => [name]
    | .value _ names _ _ => names
    | .import _ raw alias => alias.toList ++ [importName raw]

/-- The declarations of a function's named results. Each named result is a
local that starts at the zero value of its type (Go specification, "Function
types" and "Return statements"), so the body runs as if it began with
`var r T` for each result `r`. Results without names declare nothing. -/
def resultDecls : Option (List Field) → List Stmt
  | none => []
  | some fs => fs.flatMap fun
    | .mk sp names t _ => names.map fun x => .decl sp (.mk sp "var" [.value sp [x] (some t) []])

/-- A function's body after the declarations of its named results. -/
def withResults (results : Option (List Field)) : Stmt → Stmt
  | .block sp ss => .block sp (resultDecls results ++ ss)
  | s => s

/-- The name and the type name of a value receiver `(r T)` or `(T)`. A
pointer receiver `(r *T)` leaves the subset. -/
def recvOf : List Field → Option (String × String)
  | [.mk _ [r] (.ident _ t) _] => some (r, t)
  | [.mk _ [] (.ident _ t) _] => some ("_", t)
  | _ => none

/-- The name of the function that a method `M` with a receiver of type `T`
is: `T.M`, which no Go identifier can be. -/
def methodName (t m : String) : String := t ++ "." ++ m

/-- A declaration as a function without a receiver. A method
`func (r T) M(ps) R { … }` is the function `T.M(r T, ps) R` (Go
specification, "Method declarations" and "Method values": `x.M(a)` calls it
with `x` as its first argument). -/
def asFunc : Decl → Option Decl
  | .func sp none name params results body => some (.func sp none name params results body)
  | .func sp (some recv) name params results body =>
    match recvOf recv with
    | some (r, t) =>
      if name == "_" then none
      else some (.func sp none (methodName t name) (.mk sp [r] (.ident sp t) none :: params) results body)
    | none => none
  | .gen _ => none

/-! ### Writes that need several steps

In `xs[i] = e`, gc runs the checks of both sides in this order:

1. calls, slice expressions, `&&` and `||`, of the index and then of `e`;
2. arithmetic, and struct or slice literals, of the index;
3. the rest of `e`;
4. the remaining index checks of the index, then the target's own check.

One order of the two operands is often enough, and `indexFirst` picks it.
Otherwise `splitWrite` rewrites the write as one statement for each step, as
in `index'1 := ys[a:]; index'2 := zs[j]; xs[index'1[0]] = index'2`. The Go
specification ("Order of evaluation") fixes only step 1. -/

mutual

/-- Evaluating `e` may panic. `calls` holds the names of functions. A call of
one counts, whatever it does, unless it is `len`. Other calls convert. -/
def mayCheck (calls : List String) : Expr → Bool
  | .ident _ _ | .lit _ _ _ => false
  | .paren _ e | .unary _ _ e | .selector _ e _ | .keyValue _ _ e => mayCheck calls e
  | .binary _ op a b => ["/", "%", "<<", ">>"].contains op || mayCheck calls a || mayCheck calls b
  | .composite _ _ es => mayCheckAny calls es
  | .call _ (.ident _ f) args _ => (f != "len" && calls.contains f) || mayCheckAny calls args
  | _ => true

def mayCheckAny (calls : List String) : List Expr → Bool
  | [] => false
  | e :: es => mayCheck calls e || mayCheckAny calls es

end

/-- `e` has no call, slice expression, `&&`, `||`, `==` or `!=`, whose operands
gc can evaluate before the other operands. -/
def noLexical : Expr → Bool
  | .ident _ _ | .lit _ _ _ => true
  | .paren _ e | .unary _ _ e | .selector _ e _ => noLexical e
  | .binary _ op a b => !["&&", "||", "==", "!="].contains op && noLexical a && noLexical b
  | .index _ a b => noLexical a && noLexical b
  | _ => false

/-- The name of the `n`th value that `splitWrite` adds to a function. Go names
have no `'`, and `whileIndex` ends in one, so no other name is equal. -/
def stepName (n : Nat) : String := "index'" ++ toString n

/-- `name` is a `stepName`, or `whileIndex "index"`. -/
def isStep (name : String) : Bool := name.toList.take 6 == "index'".toList

/-- `e`, and the name that replaces it, when it is the `n`th value. -/
def takeStep (n : Nat) (e : Expr) : Option (List Expr × Expr) :=
  some ([e], .ident e.span (stepName n))

mutual

/-- The parts of `e` that gc evaluates in step 1, and `e` with a name for each.
`calls` holds the names of functions, and `types` those of types. It is `none`
for a form whose step is not known, such as a comparison that may be of
structs. -/
def takeCalls (calls types : List String) (n : Nat) : Expr → Option (List Expr × Expr)
  | .paren sp e => do let (ts, e) ← takeCalls calls types n e; return (ts, .paren sp e)
  | .selector sp e f => do let (ts, e) ← takeCalls calls types n e; return (ts, .selector sp e f)
  | .keyValue sp k e => do let (ts, e) ← takeCalls calls types n e; return (ts, .keyValue sp k e)
  | .unary sp op e =>
    if op == "-" || op == "!" then do
      let (ts, e) ← takeCalls calls types n e
      return (ts, .unary sp op e)
    else none
  | .binary sp op a b =>
    if op == "&&" || op == "||" then
      if mayCheck calls a || mayCheck calls b then takeStep n (.binary sp op a b) else some ([], .binary sp op a b)
    else if ["+", "-", "*", "/", "%", "<", "<=", ">", ">="].contains op ||
        ((op == "==" || op == "!=") && ((a matches .lit ..) || (b matches .lit ..))) then do
      let (ts, a) ← takeCalls calls types n a
      let (us, b) ← takeCalls calls types (n + ts.length) b
      return (ts ++ us, .binary sp op a b)
    else none
  | .index sp a b => do
    let (ts, a) ← takeCalls calls types n a
    let (us, b) ← takeCalls calls types (n + ts.length) b
    return (ts ++ us, .index sp a b)
  | .composite sp type es => do
    let (ts, es) ← takeCallsList calls types n es
    return (ts, .composite sp type es)
  | .sliceExpr sp a low high => takeStep n (.sliceExpr sp a low high)
  | .call sp (.ident fsp f) args dots =>
    if !calls.contains f then
      if types.contains f then do
        let (ts, args) ← takeCallsList calls types n args
        return (ts, .call sp (.ident fsp f) args dots)
      else none
    else if f == "len" && !mayCheckAny calls args then some ([], .call sp (.ident fsp f) args dots)
    else takeStep n (.call sp (.ident fsp f) args dots)
  | .ident sp x => some ([], .ident sp x)
  | .lit sp k raw => some ([], .lit sp k raw)
  | _ => none

def takeCallsList (calls types : List String) (n : Nat) : List Expr → Option (List Expr × List Expr)
  | [] => some ([], [])
  | e :: es => do
    let (ts, e) ← takeCalls calls types n e
    let (us, es) ← takeCallsList calls types (n + ts.length) es
    return (ts ++ us, e :: es)

end

/-- The parts of an index that gc evaluates in step 2, after `takeCalls`. A
conversion such as `int(ys[i])` belongs to step 2 only when it changes the
type. The translator knows the types, and refuses it otherwise. -/
def takeEager (calls : List String) (n : Nat) : Expr → Option (List Expr × Expr)
  | .paren sp e => do let (ts, e) ← takeEager calls n e; return (ts, .paren sp e)
  | .unary sp op e => take (.unary sp op e)
  | .binary sp op a b => take (.binary sp op a b)
  | .composite sp type es => take (.composite sp type es)
  | .call sp f args dots => take (.call sp f args dots)
  | .selector sp e f =>
    if e matches .composite .. then take (.selector sp e f)
    else do let (ts, e) ← takeEager calls n e; return (ts, .selector sp e f)
  | .index sp a b => do
    let (ts, a) ← takeEager calls n a
    let (us, b) ← takeEager calls (n + ts.length) b
    return (ts ++ us, .index sp a b)
  | .ident sp x => some ([], .ident sp x)
  | .lit sp k raw => some ([], .lit sp k raw)
  | _ => none
where
  take (e : Expr) : Option (List Expr × Expr) :=
    if mayCheck calls e then takeStep n e else some ([], e)

/-- `index'n := e` for each `e`, from `n` on. -/
def stepDefs (sp : Span) (n : Nat) : List Expr → List Stmt
  | [] => []
  | e :: es => .assign sp ":=" [.ident sp (stepName n)] [e] :: stepDefs sp (n + 1) es

/-- `e` is a struct or slice literal. -/
def isComposite : Expr → Bool
  | .composite _ _ _ => true
  | .paren _ e => isComposite e
  | _ => false

/-- gc computes the whole value of `e` before the other operands: a `call`, or
`&&` or `||`, also below `!` or parentheses. -/
def isHoisted (call : Expr → Bool) : Expr → Bool
  | .paren _ e | .unary _ "!" e => isHoisted call e
  | .binary _ op _ _ => op == "&&" || op == "||"
  | e => call e

/-- Whether `xs[i] = e` evaluates `i` before `e`, given whether each is a call
of a function. `indexFirst` explains the choice. -/
def indexFirstOf (call : Expr → Bool) (i e : Expr) : Bool :=
  call i || (eager i && !(isHoisted call e && noLexical i))
where
  eager : Expr → Bool
    | .binary _ op _ _ => ["+", "-", "*", "/", "%"].contains op
    | .unary _ "-" _ => true
    | .selector _ obj _ => isComposite obj
    | .paren _ e => eager e
    | _ => false

/-- `e` is a call of one of the functions `calls`, as `isCall` says. -/
def isCallOf (calls : List String) : Expr → Bool
  | .paren _ e => isCallOf calls e
  | .call _ (.ident _ f) _ _ => calls.contains f
  | _ => false

/-- All checks of `e` are those of elements that it reads, as in `ys[zs[i]]`. -/
def isPlainIndex (calls : List String) : Expr → Bool
  | .paren _ e => isPlainIndex calls e
  | .index _ a b => isPlainIndex calls a && isPlainIndex calls b
  | e => !mayCheck calls e

/-- Two operands in a row: whether they have checks of step 1 or of a literal,
and whether they have others. It is `none` when one of the first kind follows
one of the second, so that gc does not go from left to right. -/
def joinSteps : Option (Bool × Bool) → Option (Bool × Bool) → Option (Bool × Bool)
  | some (h, o), some (h', o') => if o && h' then none else some (h || h', o || o')
  | _, _ => none

mutual

/-- The checks of `e`, as `joinSteps` describes them. -/
def stepsOf (calls : List String) : Expr → Option (Bool × Bool)
  | .ident _ _ | .lit _ _ _ => some (false, false)
  | .paren _ e | .unary _ _ e | .keyValue _ _ e => stepsOf calls e
  | .selector _ e _ => do
    let (h, o) ← stepsOf calls e
    return (h || (o && isComposite e), o)
  | .binary _ op a b =>
    if op == "&&" || op == "||" then some (mayCheck calls a || mayCheck calls b, false)
    else joinSteps (joinSteps (stepsOf calls a) (stepsOf calls b))
      (some (false, ["/", "%", "<<", ">>"].contains op))
  | .index _ a b => joinSteps (joinSteps (stepsOf calls a) (stepsOf calls b)) (some (false, true))
  | .composite _ _ es => stepsOfList calls es
  | .call _ (.ident _ f) args _ =>
    if calls.contains f then some (f != "len" || mayCheckAny calls args, false)
    else stepsOfList calls args
  | .sliceExpr .. => some (true, false)
  | _ => none

def stepsOfList (calls : List String) : List Expr → Option (Bool × Bool)
  | [] => some (false, false)
  | e :: es => joinSteps (stepsOf calls e) (stepsOfList calls es)

end

/-- The write `xs[i] = e` as one statement for each step. It is `none` when
evaluating all of `i` and all of `e` one after the other, as `indexFirst`
says, is already gc's order. A conversion in the index always gets a step, so
that the translator can check its type. -/
def splitWrite (calls types : List String) (n : Nat) (sp tsp xsp : Span) (x : String) (i e : Expr) :
    Option (List Stmt) := do
  let (ci, i') ← takeCalls calls types n i
  let (ce, e') ← takeCalls calls types (n + ci.length) e
  -- When the rest of `e` has no check, steps 2 and 4 are one.
  let (ai, i') ← if mayCheck calls e' then takeEager calls (n + ci.length + ce.length) i'
    else some ([], i')
  let (ri, re) := (mayCheck calls i', mayCheck calls e')
  let (si, se) := (stepsOf calls i, stepsOf calls e)
  let whole := if indexFirstOf (isCallOf calls) i e
    then (ce.isEmpty || (ai.isEmpty && !ri)) && !(ri && re) && (joinSteps si se).isSome
    else ai.isEmpty && (ci.isEmpty || (ce.isEmpty && !re)) && (joinSteps se si).isSome &&
      (!mayCheck calls e || isPlainIndex calls i || isHoisted (isCallOf calls) e)
  if whole && !ai.any (· matches .call ..)
  then none
  else return stepDefs sp n (ci ++ ce ++ ai) ++ [.assign sp "=" [.index tsp (.ident xsp x) i'] [e']]

mutual

/-- Apply `splitWrite` to every write in a statement that holds others. -/
def splitStmt (calls types : List String) (n : Nat) : Stmt → Nat × Stmt
  | .block sp ss => let (n, ss) := splitStmts calls types n ss; (n, .block sp ss)
  | .ifStmt sp init c t none => let (n, t) := splitStmt calls types n t; (n, .ifStmt sp init c t none)
  | .ifStmt sp init c t (some e) =>
    let (n, t) := splitStmt calls types n t
    let (n, e) := splitStmt calls types n e
    (n, .ifStmt sp init c t (some e))
  | .forStmt sp init c post body =>
    let (n, body) := splitStmt calls types n body
    (n, .forStmt sp init c post body)
  | .range sp op k v e body =>
    let (n, body) := splitStmt calls types n body
    (n, .range sp op k v e body)
  | .switchStmt sp init tag bsp cs =>
    let (n, cs) := splitClauses calls types n cs
    (n, .switchStmt sp init tag bsp cs)
  | s => (n, s)

def splitStmts (calls types : List String) (n : Nat) : List Stmt → Nat × List Stmt
  | [] => (n, [])
  | s :: ss =>
    let one := fun (_ : Unit) =>
      let (n, s) := splitStmt calls types n s
      let (n, ss) := splitStmts calls types n ss
      (n, s :: ss)
    match s with
    | .assign sp "=" [.index tsp (.ident xsp x) i] [e] =>
      match splitWrite calls types n sp tsp xsp x i e with
      | some steps =>
        let (m, ss) := splitStmts calls types (n + steps.length - 1) ss
        (m, steps ++ ss)
      | none => one ()
    | _ => one ()

def splitClauses (calls types : List String) (n : Nat) : List CaseClause → Nat × List CaseClause
  | [] => (n, [])
  | .mk sp es body :: cs =>
    let (n, body) := splitStmts calls types n body
    let (n, cs) := splitClauses calls types n cs
    (n, .mk sp es body :: cs)

end

/-- The names of the types that a declaration declares. -/
def typeNames : Decl → List String
  | .gen (.mk _ "type" specs) => specs.filterMap fun
    | .type _ n .. => some n
    | _ => none
  | _ => []

/-- `splitStmt` on the body of a function. -/
def splitFunc (calls types : List String) : Decl → Decl
  | .func sp recv name params results body =>
    .func sp recv name params results (splitStmt calls types 1 body).2
  | d => d

/-- The function declarations of a package, with each method as a function and
each write as its steps. -/
def funcDecls (decls : List Decl) : List Decl :=
  let fs := decls.filterMap asFunc
  let names := fs.filterMap fun | .func _ _ name .. => some name | _ => none
  let declared := decls.flatMap declNames
  let free := fun n => !declared.contains n
  -- `mayCheck` takes `len` for the predeclared one.
  if names.contains "len" then fs
  else fs.map (splitFunc (["len"].filter free ++ names)
      (["int", "int64", "bool"].filter free ++ decls.flatMap typeNames))

/-- The names of all methods of the declarations, with their repeats. -/
def methodNames (decls : List Decl) : List String :=
  decls.filterMap fun
    | .func _ (some _) name .. => some name
    | _ => none

/-- Each method name that one method of the package declares, and the
function of that method. A call `x.M(…)` with such a name can only call
that method, since the subset has no embedded fields, interfaces or
function-typed fields. A name that several types declare is left out. -/
def methodTable (decls : List Decl) : List (String × String) :=
  decls.filterMap fun
    | .func _ (some recv) name .. =>
      match recvOf recv with
      | some (_, t) =>
        if name != "_" && (methodNames decls).count name == 1 then some (name, methodName t name)
        else none
      | none => none
    | _ => none

/-- The value of a predeclared name, unless the package declares it. -/
def predeclared (p : Program) (name : String) : Option Val :=
  if p.names.contains name then none
  else match name with
    | "true" => some (.bool true)
    | "false" => some (.bool false)
    -- `nil` as an error. The subset uses it only where an error goes.
    | "nil" => some (.err none)
    | _ => none

/-- The predeclared function that the name `f` calls, unless the package
declares the name (Go specification, "Predeclared identifiers"). -/
def builtin (p : Program) (f : String) : Option Builtin :=
  match p.types.lookup f with
  | some u => some (.convert u)
  | none =>
  if p.names.contains f then none
  else match f with
    | "len" => some .len
    | "int" => some .toInt
    | "int64" => some .toInt64
    | "append" => some .append
    | "make" => some .make
    | _ => none

/-- `len` in a bound is the predeclared function: the package does not declare
the name. A body may set an element of a slice whose length the bound reads,
and only the predeclared `len` keeps its result. -/
def lenBuiltin (p : Program) (reads : List String) : Bool :=
  !reads.contains "len" || builtin p "len" == some .len

/-- The value of a constant's expression (Go specification, "Constants" and
"Constant declarations"): an integer or string literal, an integer literal
after `-`, or `true` or `false` when the package does not declare the name.
`names` holds the names that the package declares. Any other constant
expression, such as one that uses `iota` or another constant, leaves the
subset. A typed constant has the value of its expression, because `go build`
refuses one whose value its type cannot represent. -/
def constValue? (names : List String) : Expr → Option Val
  | .lit _ .int raw => (.int ·) <$> intLit? raw
  | .lit _ .string raw => (.str ·) <$> stringLit? raw
  | .unary _ "-" (.lit _ .int raw) => (fun n => .int (-n)) <$> intLit? raw
  | .paren _ e => constValue? names e
  | .ident _ name =>
    if names.contains name then none
    else match name with
      | "true" => some (.bool true)
      | "false" => some (.bool false)
      | _ => none
  | _ => none

/-- The largest shift count of a constant expression that the subset
evaluates. Go evaluates constants exactly, and a larger count would only
make huge numbers. -/
def maxConstShift : Nat := 512

/-- The predeclared type under the type name `t` of a constant: `t` itself
when it is a predeclared type of the subset that the package does not
declare, or the one that `types` (the package's `declTypes`) gives it. -/
def constBasic (names : List String) (types : List (String × String)) (t : String) :
    Option String :=
  if ["int", "int64", "bool", "string"].contains t && !names.contains t then some t
  else types.lookup t

/-- Whether the value `v` is representable by the type named `t` (Go
specification, "Representability"): an `int` or `int64` in the range of
`int64`, a `bool` or a `string`. A type the subset does not know fits
nothing. -/
def constFits (names : List String) (types : List (String × String)) (t : String) :
    Val → Bool
  | .int n => ["int", "int64"].contains (constBasic names types t |>.getD "") &&
      decide (-(2 ^ 63) ≤ n ∧ n < 2 ^ 63)
  | .bool _ => constBasic names types t == some "bool"
  | .str _ => constBasic names types t == some "string"
  | _ => false

/-- The value and the type name, `none` when untyped, of a constant
expression (Go specification, "Constant expressions"): what `constValue?`
reads, `iota` when `iota` is `some`, an earlier constant of the package
in `env` with its type, and the operators `-`, `!`, `+`, `-`, `*`,
`/`, `%`, `<<`, `>>`, comparisons, `&&` and `||` on them.

Go evaluates constants exactly, without wrapping, so exact `Int` arithmetic
gives Go's value. `/` truncates and `%` takes the sign of the dividend,
as on integers at run time. The type follows Go too: an operation on a typed
operand and an untyped one has the typed one's type, a shift has the type of
its left operand, and a comparison is an untyped boolean. Two typed operands
must have the same type name, so `A + B` for constants of the types `D`
and `W` over `int` leaves the subset, as `go build` refuses it; an alias
and its target are refused the same way, conservatively. Every typed result,
also an intermediate one, must fit its type, or `go build` refuses the
program, so `A * 4 / 8` for `A` of type `int64` equal to `1 << 62`
leaves the subset. A zero divisor, a negative or too large shift count, or a
name the package declares otherwise leave it too. -/
def constExpr (names : List String) (types : List (String × String))
    (env : List (String × Option String × Val)) (iota : Option Int) :
    Expr → Option (Val × Option String)
  | .paren _ e => constExpr names types env iota e
  | .ident sp name =>
    match env.lookup name with
    | some (t, v) => some (v, t)
    | none =>
      if name == "iota" && !names.contains "iota" then (fun i => (.int i, none)) <$> iota
      else (·, none) <$> constValue? names (.ident sp name)
  | .unary _ "-" a =>
    match constExpr names types env iota a with
    | some (.int n, t) => typed (.int (-n)) t
    | _ => none
  | .unary _ "!" a =>
    match constExpr names types env iota a with
    | some (.bool x, t) => some (.bool !x, t)
    | _ => none
  | .binary _ op a b =>
    match constExpr names types env iota a, constExpr names types env iota b with
    | some (x, tx), some (y, ty) =>
      if op == "<<" || op == ">>" then
        constBinary op x y >>= (typed · tx)
      else
        let t : Option (Option String) := match tx, ty with
          | some p, some q => if p == q then some (some p) else none
          | p, q => some (p <|> q)
        -- Go converts an untyped operand to the type of the typed one, and
        -- that conversion must fit, also before a comparison.
        let converts := match tx, ty with
          | some p, none => constFits names types p y
          | none, some q => constFits names types q x
          | _, _ => true
        match t, (if converts then constBinary op x y else none) with
        | some t, some v =>
          if ["==", "!=", "<", "<=", ">", ">="].contains op then some (v, none)
          else typed v t
        | _, _ => none
    | _, _ => none
  | e => (·, none) <$> constValue? names e
where
  /-- `v` with the type `t`, when it fits that type. -/
  typed (v : Val) : Option String → Option (Val × Option String)
    | none => some (v, none)
    | some t => if constFits names types t v then some (v, some t) else none
  /-- One binary operator on two constant values. -/
  constBinary : String → Val → Val → Option Val
    | "+", .int a, .int b => some (.int (a + b))
    | "+", .str a, .str b => some (.str (a ++ b))
    | "-", .int a, .int b => some (.int (a - b))
    | "*", .int a, .int b => some (.int (a * b))
    | "/", .int a, .int b => if b = 0 then none else some (.int (a.tdiv b))
    | "%", .int a, .int b => if b = 0 then none else some (.int (a.tmod b))
    | "<<", .int a, .int b =>
      if 0 ≤ b && b ≤ maxConstShift then some (.int (a * 2 ^ b.toNat)) else none
    | ">>", .int a, .int b =>
      if 0 ≤ b && b ≤ maxConstShift then some (.int (a / 2 ^ b.toNat)) else none
    | "==", .int a, .int b => some (.bool (decide (a = b)))
    | "!=", .int a, .int b => some (.bool (decide (a ≠ b)))
    | "<", .int a, .int b => some (.bool (decide (a < b)))
    | "<=", .int a, .int b => some (.bool (decide (a ≤ b)))
    | ">", .int a, .int b => some (.bool (decide (a > b)))
    | ">=", .int a, .int b => some (.bool (decide (a ≥ b)))
    | "==", .str a, .str b => some (.bool (decide (a = b)))
    | "!=", .str a, .str b => some (.bool (decide (a ≠ b)))
    | "==", .bool a, .bool b => some (.bool (a == b))
    | "!=", .bool a, .bool b => some (.bool (a != b))
    | "&&", .bool a, .bool b => some (.bool (a && b))
    | "||", .bool a, .bool b => some (.bool (a || b))
    | _, _, _ => none

/-- The constants `env` of the package as `constExpr` reads them: a type
that is no type name leaves the type unknown, so it gives no entry. -/
def constEnv (env : List (String × Option Expr × Val)) :
    List (String × Option String × Val) :=
  env.filterMap fun
    | (n, none, v) => some (n, none, v)
    | (n, some (.ident _ t), v) => some (n, some t, v)
    | _ => none

/-- The type and value of a constant or variable of the type `type`, when
there is one, with the value of `e`: the type of `e` when it has none of
its own. With a type, `e` must be untyped or of the same type name, and its
value must fit the type, as `go build` requires. -/
def constSpec (names : List String) (types : List (String × String))
    (env : List (String × Option Expr × Val)) (iota : Option Int) (type : Option Expr)
    (e : Expr) : Option (Option Expr × Val) :=
  match constExpr names types (constEnv env) iota e, type with
  | some (v, t), none => some ((Expr.ident default ·) <$> t, v)
  | some (v, t), some (.ident sp d) =>
    if (t == none || t == some d) && constFits names types d v then some (some (.ident sp d), v)
    else none
  | _, _ => none

/-- The constants of one `const` declaration, after the constants `env` of
the declarations before it (Go specification, "Constant declarations" and
"Iota"). The `i`th spec has `iota` = `i`. A spec without a type and values
repeats the type and values of the last one that has values. A constant
without a type takes the type of its expression, so `B = A + 1` for a
constant `A` of type `T` is a `T`. A spec gives a constant for each name
whose value `constSpec` reads, and the names and values must be as many. A
constant that uses a later one leaves the subset. -/
def specConsts (names : List String) (types : List (String × String)) :
    List (String × Option Expr × Val) → Nat → Option (Option Expr × List Expr) → List Spec →
      List (String × Option Expr × Val)
  | env, _, _, [] => env
  | env, i, last, spec :: rest =>
    match spec with
    | .value _ xs type values =>
      let cur := if values.isEmpty && type.isNone then last else some (type, values)
      match cur with
      | some (te, es) =>
        let vs := if xs.length == es.length then
          (xs.zip es).filterMap fun (x, e) =>
            if x == "_" then none
            else (fun (t, v) => (x, t, v)) <$> constSpec names types env (some i) te e
          else []
        specConsts names types (env ++ vs) (i + 1) cur rest
      | none => specConsts names types env (i + 1) cur rest
    | _ => specConsts names types env (i + 1) last rest

/-- The constants of the package that the subset models, in the order of the
declarations, each declaration after the ones before it. `types` is the
package's `declTypes`. -/
def packageConsts (names : List String) (types : List (String × String)) :
    List (String × Option Expr × Val) → List Decl → List (String × Option Expr × Val)
  | env, [] => env
  | env, .gen (.mk _ "const" specs) :: ds =>
    packageConsts names types (specConsts names types env 0 none specs) ds
  | env, _ :: ds => packageConsts names types env ds

/-- The fields of a struct type, each with its own name (Go specification,
"Struct types"): `X, Y int` declares two. An embedded field has no name of
its own, so a struct with one leaves the subset, as does one whose field
names repeat, which Go refuses. -/
def structFields (fields : List Field) : Option (List (String × Expr)) := do
  let fs ← fields.mapM fun
    | .mk _ [] _ _ => none
    | .mk _ names type _ => some (names.map (·, type))
  let fs := fs.flatten
  if (fs.map (·.1)).Nodup then some fs else none

/-- The struct types of one top-level declaration (Go specification, "Type
declarations"): `type S struct { … }`. -/
def declStructs : Decl → List (String × List (String × Expr))
  | .gen (.mk _ "type" specs) => specs.filterMap fun
    | .type _ x (.structType _ fields) false => (x, ·) <$> structFields fields
    | _ => none
  | _ => []

/-- The predeclared types that a type of the package may have as its
underlying type. -/
def basicTypes : List String := ["int", "int64", "bool", "string"]

/-- The type definitions and aliases of one top-level declaration whose type
is a name, such as `type Celsius int` or `type Temp Celsius`. -/
def declNamedTypes : Decl → List (String × String)
  | .gen (.mk _ "type" specs) => specs.filterMap fun
    | .type _ x (.ident _ u) _ => some (x, u)
    | _ => none
  | _ => []

/-- The predeclared type under the type name `u`, following the types of
the package in `named` at most `fuel` times: `u` itself when it is a
predeclared type of the subset that the package does not declare, or the
type under the type that the package gives `u`. -/
def underlying (names : List String) (named : List (String × String)) :
    Nat → String → Option String
  | fuel, u =>
    if basicTypes.contains u && !names.contains u then some u
    else match fuel with
      | 0 => none
      | n + 1 =>
        match named.lookup u with
        | some v => underlying names named n v
        | none => none

/-- The types of the package that the subset models (Go specification,
"Type declarations" and "Underlying types"): a type definition or alias
over a predeclared type, such as `type Celsius int`, when the package does
not declare the predeclared name, or over another such type of the package,
such as `type Temp Celsius`. Its underlying type is that predeclared type.
A type over a composite type, or a cycle, leaves the subset. -/
def declTypes (names : List String) (decls : List Decl) : List (String × String) :=
  let named := decls.flatMap declNamedTypes
  named.filterMap fun (x, u) => (x, ·) <$> underlying names named named.length u

/-! ### Package-level variables

A package-level variable joins the program's values only when nothing can
change it after package initialization. Then every read gives its initial
value, as a constant does. The checks below are syntactic and conservative:
they look at every function, method, `init` function and function literal of
the package, and they reject a name on the left of any assignment, as the
target of `++` or `--` or of a `range` with `=`, or after `&`, even where a
local of the same name is meant. Another package can assign an exported
variable, so only an unexported one qualifies. -/

/-- The variable that an assignment to `e` changes, or whose address `&e`
takes: `x` for `x`, `x.f`, `x[i]`, `x[i:j]`, `*x` and `(x)`. -/
def rootName : Expr → Option String
  | .ident _ n => some n
  | .selector _ o _ => rootName o
  | .index _ o _ => rootName o
  | .sliceExpr _ o _ _ => rootName o
  | .paren _ e => rootName e
  | .star _ e => rootName e
  | _ => none

mutual

/-- The names that `&` takes the address of somewhere in an expression,
including in the body of a function literal. -/
def Expr.writes : Expr → List String
  | .ident .. | .lit .. => []
  | .composite _ t es => optExprWrites t ++ exprsWrites es
  | .keyValue _ k v => Expr.writes k ++ Expr.writes v
  | .paren _ e => Expr.writes e
  | .selector _ o _ => Expr.writes o
  | .index _ o i => Expr.writes o ++ Expr.writes i
  | .sliceExpr _ o l h => Expr.writes o ++ optExprWrites l ++ optExprWrites h
  | .call _ f as _ => Expr.writes f ++ exprsWrites as
  | .star _ e => Expr.writes e
  | .unary _ op a => (if op == "&" then (rootName a).toList else []) ++ Expr.writes a
  | .binary _ _ l r => Expr.writes l ++ Expr.writes r
  | .sliceType .. | .arrayType .. | .mapType .. | .structType .. | .interfaceType ..
  | .funcType .. | .ellipsis .. => []
  | .typeAssert _ o _ => Expr.writes o
  | .funcLit _ _ b => Stmt.writes b

def exprsWrites : List Expr → List String
  | [] => []
  | e :: es => Expr.writes e ++ exprsWrites es

def optExprWrites : Option Expr → List String
  | none => []
  | some e => Expr.writes e

/-- The names that a statement may change: the roots of its assignment
targets, and the names whose address it takes. -/
def Stmt.writes : Stmt → List String
  | .block _ ss => stmtsWrites ss
  | .expr _ e => Expr.writes e
  | .assign _ _ lhs rhs => lhs.filterMap rootName ++ exprsWrites lhs ++ exprsWrites rhs
  | .incDec _ _ t => (rootName t).toList ++ Expr.writes t
  | .decl _ d => genWrites d
  | .ret _ es => exprsWrites es
  | .brk _ | .cont _ => []
  | .ifStmt _ i c b e => optStmtWrites i ++ Expr.writes c ++ Stmt.writes b ++ optStmtWrites e
  | .forStmt _ i c p b => optStmtWrites i ++ optExprWrites c ++ optStmtWrites p ++ Stmt.writes b
  | .range _ op k v x b =>
    (if op == some "=" then (k.bind rootName).toList ++ (v.bind rootName).toList else []) ++
      optExprWrites k ++ optExprWrites v ++ Expr.writes x ++ Stmt.writes b
  | .switchStmt _ i t _ cs => optStmtWrites i ++ optExprWrites t ++ clausesWrites cs
  | .typeSwitch _ i g _ cs => optStmtWrites i ++ Stmt.writes g ++ clausesWrites cs
  | .deferStmt _ c => Expr.writes c

def stmtsWrites : List Stmt → List String
  | [] => []
  | s :: ss => Stmt.writes s ++ stmtsWrites ss

def optStmtWrites : Option Stmt → List String
  | none => []
  | some s => Stmt.writes s

def clausesWrites : List CaseClause → List String
  | [] => []
  | .mk _ es body :: cs => (match es with | some es => exprsWrites es | none => []) ++
      stmtsWrites body ++ clausesWrites cs

/-- The writes of a declaration inside a function: the initial values of a
`var` or `const`. -/
def genWrites : GenDecl → List String
  | .mk _ _ specs => specsWrites specs

def specsWrites : List Spec → List String
  | [] => []
  | .value _ _ _ vs :: rest => exprsWrites vs ++ specsWrites rest
  | _ :: rest => specsWrites rest

end

/-- The names that some function of the package may change, and those whose
address some initial value of the package takes. -/
def declWrites : Decl → List String
  | .func _ _ _ _ _ body => Stmt.writes body
  | .gen d => genWrites d

/-- A name is exported when it starts with an upper-case letter (Go
specification, "Exported identifiers"). The parser reads ASCII names only. -/
def exported (name : String) : Bool :=
  match name.toList with
  | c :: _ => c.isUpper
  | [] => false

/-- The zero value of a predeclared type name, unless the package declares
it (Go specification, "The zero value"). -/
def basicZero (names : List String) : Expr → Option Val
  | .ident _ n =>
    if names.contains n then none
    else match n with
      | "int" | "int64" => some (.int 0)
      | "bool" => some (.bool false)
      | "string" => some (.str "")
      -- An error is `nil`.
      | "error" => some (.err none)
      | _ => none
  | _ => none

/-- The variables of one top-level declaration that never change (Go
specification, "Variable declarations" and "Package initialization"): a
`var` spec that declares one unexported name that nothing writes, with a
literal value, as a constant has, or with a type and no value, so that it
starts at the type's zero value. Without a type, an integer variable is an
`int`, the default type of its literal. A variable with any other initial value
leaves the subset, because its value would depend on the order of package
initialization. -/
def declVars (names written : List String) (mutable : Bool := false)
    (types : List (String × String) := []) (consts : List (String × Option Expr × Val) := []) :
    Decl → List (String × Option Expr × Val)
  | .gen (.mk _ "var" specs) => specs.filterMap fun
    | .value _ [x] type values =>
      if exported x || written.contains x != mutable || x == "_" then none
      else match values, type with
        | [e], _ =>
          -- A constant expression, such as `Base + 1`, has its value. Without
          -- a type, an integer variable takes the type of its expression,
          -- which may be a typed constant's, so only a literal gives `int`.
          match constSpec names types consts none type e, type with
          | some (_, .int _), none => constValue? names e |>.map fun v =>
            (x, some (.ident default "int"), v)
          | some (_, v), _ => some (x, type, v)
          | none, _ => none
        | [], some t => (fun v => (x, some t, v)) <$> basicZero names t
        | _, _ => none
    | _ => none
  | _ => []

/-! ### Package-level variables that change

A variable that some function changes is state. The interpreter models it by
passing: a function that uses such a variable takes the current value of every
one as a parameter, in front of its own, and a function that assigns one
returns the final value of every one after its own results. A call of a
function that assigns one is outside the model, since a call inside an
expression gives one value. The check that a function uses a variable is
syntactic: it names it. A function that uses state and declares a local, a
parameter or a result with the name of such a variable is outside the model,
because the value that the function passes on would be the local's. -/

mutual

/-- Every name that an expression mentions, outside function literals. -/
def Expr.idents : Expr → List String
  | .ident _ n => [n]
  | .lit .. => []
  | .composite _ t es => optExprIdents t ++ exprsIdents es
  | .keyValue _ k v => Expr.idents k ++ Expr.idents v
  | .paren _ e => Expr.idents e
  | .selector _ o _ => Expr.idents o
  | .index _ o i => Expr.idents o ++ Expr.idents i
  | .sliceExpr _ o l h => Expr.idents o ++ optExprIdents l ++ optExprIdents h
  | .call _ f as _ => Expr.idents f ++ exprsIdents as
  | .star _ e => Expr.idents e
  | .unary _ _ a => Expr.idents a
  | .binary _ _ l r => Expr.idents l ++ Expr.idents r
  | .sliceType .. | .arrayType .. | .mapType .. | .structType .. | .interfaceType ..
  | .funcType .. | .ellipsis .. | .funcLit .. => []
  | .typeAssert _ o _ => Expr.idents o

def exprsIdents : List Expr → List String
  | [] => []
  | e :: es => Expr.idents e ++ exprsIdents es

def optExprIdents : Option Expr → List String
  | none => []
  | some e => Expr.idents e

/-- Every name that a statement mentions or declares, outside function
literals. -/
def Stmt.idents : Stmt → List String
  | .block _ ss => stmtsIdents ss
  | .expr _ e => Expr.idents e
  | .assign _ _ lhs rhs => exprsIdents lhs ++ exprsIdents rhs
  | .incDec _ _ t => Expr.idents t
  | .decl _ (.mk _ _ specs) => specsIdents specs
  | .ret _ es => exprsIdents es
  | .brk _ | .cont _ => []
  | .ifStmt _ i c b e => optStmtIdents i ++ Expr.idents c ++ Stmt.idents b ++ optStmtIdents e
  | .forStmt _ i c p b => optStmtIdents i ++ optExprIdents c ++ optStmtIdents p ++ Stmt.idents b
  | .range _ _ k v x b => optExprIdents k ++ optExprIdents v ++ Expr.idents x ++ Stmt.idents b
  | .switchStmt _ i t _ cs => optStmtIdents i ++ optExprIdents t ++ clausesIdents cs
  | .typeSwitch _ i g _ cs => optStmtIdents i ++ Stmt.idents g ++ clausesIdents cs
  | .deferStmt _ c => Expr.idents c

def stmtsIdents : List Stmt → List String
  | [] => []
  | s :: ss => Stmt.idents s ++ stmtsIdents ss

def optStmtIdents : Option Stmt → List String
  | none => []
  | some s => Stmt.idents s

def clausesIdents : List CaseClause → List String
  | [] => []
  | .mk _ es body :: cs => (match es with | some es => exprsIdents es | none => []) ++
      stmtsIdents body ++ clausesIdents cs

def specsIdents : List Spec → List String
  | [] => []
  | .value _ ns _ vs :: rest => ns ++ exprsIdents vs ++ specsIdents rest
  | _ :: rest => specsIdents rest

end

mutual

/-- The names that a statement declares: the left of `:=`, of a `range`
with `:=` and of a type switch's guard, and the names of `var` and `const`
specs. -/
def Stmt.declares : Stmt → List String
  | .block _ ss => stmtsDeclares ss
  | .assign _ ":=" lhs _ => exprsIdents lhs
  | .decl _ (.mk _ _ specs) => specs.flatMap fun
    | .value _ ns _ _ => ns
    | _ => []
  | .ifStmt _ i _ b e => optStmtDeclares i ++ Stmt.declares b ++ optStmtDeclares e
  | .forStmt _ i _ p b => optStmtDeclares i ++ optStmtDeclares p ++ Stmt.declares b
  | .range _ op k v _ b =>
    (if op == some ":=" then optExprIdents k ++ optExprIdents v else []) ++ Stmt.declares b
  | .switchStmt _ i _ _ cs => optStmtDeclares i ++ clausesDeclares cs
  | .typeSwitch _ i g _ cs => optStmtDeclares i ++ Stmt.declares g ++ clausesDeclares cs
  | _ => []

/-- `Stmt.declares` of each statement, in order. -/
def stmtsDeclares : List Stmt → List String
  | [] => []
  | s :: ss => Stmt.declares s ++ stmtsDeclares ss

def optStmtDeclares : Option Stmt → List String
  | none => []
  | some s => Stmt.declares s

/-- `Stmt.declares` of each statement of each clause. -/
def clausesDeclares : List CaseClause → List String
  | [] => []
  | .mk _ _ body :: cs => stmtsDeclares body ++ clausesDeclares cs

end

/-- The names of the parameters or results of a function, with `_` for one
without a name. -/
def fieldNames (fields : List Field) : List String :=
  fields.flatMap fun
    | .mk _ [] _ _ => []
    | .mk _ names _ _ => names

/-- The functions of the declarations that name a variable of `vars` or a
function of `prev`. -/
def statefulStep (decls : List Decl) (vars prev : List String) : List String :=
  decls.filterMap fun
    | .func _ none name _ _ body =>
      if (Stmt.idents body).any fun x => vars.contains x || prev.contains x then some name else none
    | _ => none

/-- `statefulStep` applied to `prev` at most `n` times, until it adds no
function. Each step keeps the functions of the one before, so a step that
adds none gives the same list as every later step. -/
def statefulFrom (decls : List Decl) (vars prev : List String) : Nat → List String
  | 0 => prev
  | n + 1 =>
    let next := statefulStep decls vars prev
    if next.length ≤ prev.length then next else statefulFrom decls vars next n

/-- The functions of the declarations that use state: those that name a
variable of `vars`, then, up to `n` times, those that name one of these.
The search stops as soon as a step adds no function, so a package costs a
few passes over its declarations rather than one for each function. -/
def statefulFuncs (decls : List Decl) (vars : List String) (n : Nat) : List String :=
  statefulFrom decls vars (statefulStep decls vars []) n

/-- The functions of the declarations whose body assigns a variable of
`vars`, then, `n` times, those that name one of these. -/
def writerFuncs (decls : List Decl) (vars : List String) : Nat → List String
  | 0 => decls.filterMap fun
    | .func _ none name _ _ body => if (Stmt.writes body).any vars.contains then some name else none
    | _ => none
  | n + 1 =>
    let prev := writerFuncs decls vars n
    decls.filterMap fun
    | .func _ none name _ _ body =>
      if (Stmt.writes body).any vars.contains || (Stmt.idents body).any prev.contains then some name
      else none
    | _ => none

/-- The number of results that the result list of a function declares. -/
def resultCount (results : Option (List Field)) : Nat :=
  (results.getD []).foldr (fun (.mk _ names _ _) n => max names.length 1 + n) 0

/-- The number of results of each function of the declarations. -/
def arityTable (decls : List Decl) : List (String × Nat) :=
  decls.filterMap fun
    | .func _ none name _ results _ => some (name, resultCount results)
    | _ => none

/-- `e` is a call `g(…)` of a function `g` of `writers`. -/
def writerCall? (writers : List String) : Expr → Option String
  | .call _ (.ident _ g) _ false => if writers.contains g then some g else none
  | _ => none

/-- None of the names is one of `writers`. -/
def noWriter (writers : List String) (names : List String) : Bool :=
  !names.any writers.contains

mutual

/-- Each call of a function of `writers` in the statement stands alone: as a
statement `g(…)`, after `=` or `:=`, or after `return`, with no such call in
its arguments, and only in a block, a branch of an `if`, the body of a loop or
a clause of a switch. A call inside an expression would change the state at
a point that Go leaves unspecified ("Order of evaluation"), so it is outside
the model. -/
def Stmt.callsOK (writers : List String) : Stmt → Bool
  | .block _ ss => stmtsCallsOK writers ss
  | .expr _ (.call _ (.ident _ _) args false) => noWriter writers (exprsIdents args)
  | .assign _ op lhs [.call _ (.ident _ g) args false] =>
    (op == "=" || op == ":=" || !writers.contains g) &&
      noWriter writers (exprsIdents lhs ++ exprsIdents args)
  | .ret _ [.call _ (.ident _ _) args false] => noWriter writers (exprsIdents args)
  | .ifStmt _ i c b e =>
    noWriter writers (optStmtIdents i ++ Expr.idents c) && Stmt.callsOK writers b &&
      optCallsOK writers e
  | .forStmt _ i c p b =>
    noWriter writers (optStmtIdents i ++ optExprIdents c ++ optStmtIdents p) && Stmt.callsOK writers b
  | .range _ _ k v x b =>
    noWriter writers (optExprIdents k ++ optExprIdents v ++ Expr.idents x) && Stmt.callsOK writers b
  | .switchStmt _ i t _ cs =>
    noWriter writers (optStmtIdents i ++ optExprIdents t) && clausesCallsOK writers cs
  | s => noWriter writers (Stmt.idents s)

/-- `Stmt.callsOK` of each statement. -/
def stmtsCallsOK (writers : List String) : List Stmt → Bool
  | [] => true
  | s :: ss => Stmt.callsOK writers s && stmtsCallsOK writers ss

def optCallsOK (writers : List String) : Option Stmt → Bool
  | none => true
  | some s => Stmt.callsOK writers s

/-- Each clause calls no writer in its expressions, and its statements pass
`Stmt.callsOK`. -/
def clausesCallsOK (writers : List String) : List CaseClause → Bool
  | [] => true
  | .mk _ es body :: cs =>
    (noWriter writers (match es with | some es => exprsIdents es | none => []) &&
      stmtsCallsOK writers body) && clausesCallsOK writers cs

end

/-- The name under which a call of a function that assigns state at `sp`
gives the new value of `x`. Go names have no `'`, so no Go code reads it. -/
def stateName (x : String) (sp : Span) : String := s!"{x}'{sp.start.line}_{sp.start.col}"

/-- `x = x'` for each variable `x` of `vars`. -/
def stateBack (vars : List String) (sp : Span) : List Stmt :=
  vars.map fun x => .assign sp "=" [.ident sp x] [.ident sp (stateName x sp)]

/-- One statement for a list that stands where one is expected: the
statement itself, or a block of the list. -/
def Stmt.threadOne (sp : Span) : List Stmt → Stmt
  | [s] => s
  | ss => .block sp ss

mutual

/-- The statement with each call `g(…)` of a function that assigns state
taking the new state (Go specification, "Calls"). `vars` are the variables of
state, `arity` gives the number of results of each function, and `k` is the
number of results of the function that the statement stands in.

- `g(…)` becomes `_, …, _, v₁, …, vₙ = g(…)`;
- `a, b = g(…)` becomes `a, b, v₁, …, vₙ = g(…)`;
- `a, b := g(…)` becomes `a, b, v₁', …, vₙ' := g(…)`, then `vᵢ = vᵢ'`;
- `return g(…)` becomes `r₁', …, rₖ', v₁', …, vₙ' := g(…)`, then `vᵢ = vᵢ'`,
  then `return r₁', …, rₖ'`. -/
def Stmt.thread (vars writers : List String) (arity : List (String × Nat)) (k : Nat) :
    Stmt → List Stmt
  | .block sp ss => [.block sp (stmtsThread vars writers arity k ss)]
  | .expr sp e =>
    match writerCall? writers e with
    | some g =>
      [.assign sp "=" (List.replicate ((arity.lookup g).getD 0) (.ident sp "_") ++
        vars.map (.ident sp)) [e]]
    | none => [.expr sp e]
  | .assign sp op lhs [e] =>
    match writerCall? writers e with
    | some _ =>
      if op == "=" then [.assign sp "=" (lhs ++ vars.map (.ident sp)) [e]]
      else if op == ":=" then
        .assign sp ":=" (lhs ++ vars.map fun x => .ident sp (stateName x sp)) [e] :: stateBack vars sp
      else [.assign sp op lhs [e]]
    | none => [.assign sp op lhs [e]]
  | .ret sp [e] =>
    match writerCall? writers e with
    | some _ =>
      let rs := (List.range k).map fun i => stateName s!"result{i}" sp
      .assign sp ":=" ((rs ++ vars.map (stateName · sp)).map (.ident sp)) [e] ::
        (stateBack vars sp ++ [.ret sp (rs.map (.ident sp))])
    | none => [.ret sp [e]]
  | .ifStmt sp i c b e =>
    [.ifStmt sp i c (Stmt.threadOne sp (Stmt.thread vars writers arity k b))
      (optThread vars writers arity k sp e)]
  | .forStmt sp i c p b => [.forStmt sp i c p (Stmt.threadOne sp (Stmt.thread vars writers arity k b))]
  | .range sp op key v x b =>
    [.range sp op key v x (Stmt.threadOne sp (Stmt.thread vars writers arity k b))]
  | .switchStmt sp i t bsp cs => [.switchStmt sp i t bsp (clausesThread vars writers arity k cs)]
  | s => [s]

/-- `Stmt.thread` of each statement, in order. -/
def stmtsThread (vars writers : List String) (arity : List (String × Nat)) (k : Nat) :
    List Stmt → List Stmt
  | [] => []
  | s :: ss => Stmt.thread vars writers arity k s ++ stmtsThread vars writers arity k ss

def optThread (vars writers : List String) (arity : List (String × Nat)) (k : Nat) (sp : Span) :
    Option Stmt → Option Stmt
  | none => none
  | some e => some (Stmt.threadOne sp (Stmt.thread vars writers arity k e))

/-- `stmtsThread` of the statements of each clause. -/
def clausesThread (vars writers : List String) (arity : List (String × Nat)) (k : Nat) :
    List CaseClause → List CaseClause
  | [] => []
  | .mk csp es body :: cs => .mk csp es (stmtsThread vars writers arity k body) ::
      clausesThread vars writers arity k cs

end

mutual

/-- `return es` in a function that assigns state: the values, then the final
value of each variable of `vars`. A bare `return` of a function with named
results stays as it is, outside the model. -/
def Stmt.withState (vars : List String) (named : Bool) : Stmt → Stmt
  | .block sp ss => .block sp (stmtsWithState vars named ss)
  | .ret sp es =>
    if named && es.isEmpty then .ret sp es else .ret sp (es ++ vars.map (.ident sp))
  | .ifStmt sp i c b e =>
    .ifStmt sp i c (Stmt.withState vars named b) (optWithState vars named e)
  | .forStmt sp i c p b => .forStmt sp i c p (Stmt.withState vars named b)
  | .range sp op k v x b => .range sp op k v x (Stmt.withState vars named b)
  | .switchStmt sp i t bsp cs => .switchStmt sp i t bsp (clausesWithState vars named cs)
  | .typeSwitch sp i g bsp cs => .typeSwitch sp i g bsp (clausesWithState vars named cs)
  | s => s

/-- `Stmt.withState` of each statement. -/
def stmtsWithState (vars : List String) (named : Bool) : List Stmt → List Stmt
  | [] => []
  | s :: ss => Stmt.withState vars named s :: stmtsWithState vars named ss

def optWithState (vars : List String) (named : Bool) : Option Stmt → Option Stmt
  | none => none
  | some e => some (Stmt.withState vars named e)

/-- `stmtsWithState` of the statements of each clause. -/
def clausesWithState (vars : List String) (named : Bool) : List CaseClause → List CaseClause
  | [] => []
  | .mk csp es body :: cs => .mk csp es (stmtsWithState vars named body) ::
      clausesWithState vars named cs

end

/-- The body that a function of the program runs. A function that assigns
state returns the state after its results, and one without results returns
the state when it reaches its end. -/
def funcBody (vars writers : List String) (arity : List (String × Nat)) (writer : Bool)
    (results : Option (List Field)) (body : Stmt) : Stmt :=
  if !writer then withResults results body
  else
    let body := Stmt.threadOne default (Stmt.thread vars writers arity (resultCount results) body)
    match body, results with
    | .block sp ss, none =>
      .block sp ((ss.map (Stmt.withState vars false)) ++ [.ret sp (vars.map (.ident sp))])
    | _, _ => Stmt.withState vars (!(fieldNames (results.getD [])).isEmpty) (withResults results body)

/-- The function `f` of the declarations, as a call of `f` finds it. `vars`
are the variables of state, `stateful` the functions that use them and
`writers` those that assign them. -/
def funcOf (vars stateful writers : List String) (arity : List (String × Nat)) :
    Decl → Option (String × List String × Stmt)
  | .func _ none name params results body =>
    if name == "init" || name == "_" then none
    else if stateful.contains name then
      if (paramNames params ++ fieldNames (results.getD []) ++ Stmt.declares body).any vars.contains ||
        !Stmt.callsOK writers body
      then none
      else some (name, vars ++ paramNames params,
        funcBody vars writers arity (writers.contains name) results body)
    else some (name, paramNames params, withResults results body)
  | _ => none

/-- The program of the declarations of a package's files. -/
def program (decls : List Decl) : Program :=
  let names := decls.flatMap declNames
  let types := declTypes names decls
  let consts := packageConsts names types [] decls
  let fs := funcDecls decls
  let vars := decls.flatMap (declVars names (decls.flatMap declWrites) true types consts)
  let stateful := statefulFuncs fs (vars.map (·.1)) fs.length
  let writers := writerFuncs fs (vars.map (·.1)) fs.length
  let arities := arityTable fs
  { funcs := fs.filterMap (funcOf (vars.map (·.1)) stateful writers arities)
    arities := arities
    methods := methodTable decls
    imports := packageImports decls
    names := names
    types := types
    consts := consts ++
      decls.flatMap (declVars names (decls.flatMap declWrites) false types consts)
    structs := decls.flatMap declStructs
    vars := vars
    stateful := stateful
    writers := writers }

/-- The value of a package-level name that no variable hides: a constant of
the package, or a predeclared name that the package does not declare (Go
specification, "Declarations and scope"). -/
def global (p : Program) (name : String) : Option Val :=
  match p.consts.lookup name with
  | some (_, v) => some v
  | none => predeclared p name

/-- The zero value of a predeclared type of the subset. -/
def zeroOfBasic : String → Option Val
  | "int" | "int64" => some (.int 0)
  | "bool" => some (.bool false)
  | "string" => some (.str "")
  | _ => none

/-- The zero value of a type other than a struct type: a predeclared type of
the subset, unless the package declares the name, or a type of the package
over one, which has the zero value of its underlying type. -/
def basicZeroOf (p : Program) : Expr → Option Val
  | .ident _ name =>
    match p.types.lookup name with
    | some u => zeroOfBasic u
    | none =>
    if p.names.contains name then none
    else match name with
      | "int" | "int64" => some (.int 0)
      | "bool" => some (.bool false)
      | "string" => some (.str "")
      -- `error`, whose zero value is `nil`.
      | "error" => some (.err none)
      | _ => none
  | _ => none

/-- The zero value of a type (Go specification, "The zero value"). A struct's
is the zero value of each field, and the subset's fields have predeclared
types. -/
def zeroOf (p : Program) (te : Expr) : Option Val :=
  match te with
  | .ident _ name =>
    match p.structs.lookup name with
    | some fields => (.strct ·) <$> fields.mapM fun (f, t) => (f, ·) <$> basicZeroOf p t
    | none => basicZeroOf p te
  -- A slice is `nil`, which has no elements.
  | .sliceType _ _ => some (.slice [])
  | _ => none

/-- The bound on the index that a key of a slice literal gives. -/
def maxSliceKey : Nat := 2 ^ 20

/-- The index of each element of a slice literal (Go specification,
"Composite literals"), the first being at least `next`: a key gives the
index, and an element without one takes the index after the previous. The
subset takes keys that are integer literals up to `maxSliceKey`, with indices
that grow, so the elements are in the order of their indices; Go refuses a
key that repeats an index. -/
def slicePositions : Nat → List Expr → Option (List Nat)
  | _, [] => some []
  | next, .keyValue _ (.lit _ .int raw) _ :: es => do
    let n ← intLit? raw
    if n < next || maxSliceKey < n then none
    else (n.toNat :: ·) <$> slicePositions (n.toNat + 1) es
  | _, .keyValue .. :: _ => none
  | next, _ :: es => (next :: ·) <$> slicePositions (next + 1) es

/-- The values `vs` at the positions `ps`, which grow from `next`, with `z`
in the gaps: the elements of a slice literal with keys. -/
def placeAt {α : Type} (z : α) : Nat → List Nat → List α → List α
  | next, p :: ps, v :: vs => List.replicate (p - next) z ++ v :: placeAt z (p + 1) ps vs
  | _, _, _ => []

/-- The element of a composite literal without its key. -/
def elemValue : Expr → Expr
  | .keyValue _ _ v => v
  | e => e

/-- The element of a composite literal has a key. -/
def isKeyed : Expr → Bool
  | .keyValue .. => true
  | _ => false

/-- The field that a key of a struct literal names. -/
def keyName? : Expr → Option String
  | .keyValue _ (.ident _ f) _ => some f
  | _ => none

/-- The value of a struct literal of a type with `fields`, whose elements
`elts` have the values `vals` (Go specification, "Composite literals"). The
elements are all keyed or none is. A keyed literal gives each field it names
its element's value and the others their zero value, and every key must name
a field once. One without keys gives every field in order. -/
def structLit (p : Program) (fields : List (String × Expr)) (elts : List Expr) (vals : List Val) :
    Option Val :=
  if elts.all (keyName? · |>.isSome) then do
    let keys ← elts.mapM keyName?
    unless keys.Nodup && keys.all (fields.lookup · |>.isSome) do none
    let given := keys.zip vals
    return .strct (← fields.mapM fun (f, t) =>
      match given.lookup f with
      | some v => some (f, v)
      | none => (f, ·) <$> basicZeroOf p t)
  else if elts.any (keyName? · |>.isSome) || vals.length != fields.length then none
  else some (.strct ((fields.map (·.1)).zip vals))

/-- The field `f` of a struct (Go specification, "Selectors"). -/
def fieldOf (v : Val) (f : String) : Option Val :=
  match v with
  | .strct fs => fs.lookup f
  | _ => none

/-- A struct with the field `f` set to `w`. -/
def setField (v : Val) (f : String) (w : Val) : Option Val :=
  match v with
  | .strct fs => if (fs.lookup f).isSome then some (.strct (fs.map fun (g, u) => (g, if g == f then w else u))) else none
  | _ => none

/-- `append(s, a, b, …)` on a slice: its elements, then the others (Go
specification, "Appending to and copying slices"). Go writes them into the
array of `s` when it has room, and the list is exact when no other slice
shares that array; the translator checks that (`tolean/Go/Translate/Owned.lean`).
`limit` is `Program.lengthLimit`. -/
def appendVals (limit : Option Nat) (s : Val) (ws : List Val) : Option Val :=
  match s with
  | .slice vs => if limit.all (vs.length + ws.length ≤ ·) then some (.slice (vs ++ ws)) else none
  | _ => none

/-- The run-time panic of `make` with a length or a capacity out of range
(Go specification, "Making slices, maps and channels" and "Run-time panics"). -/
def makeSliceSize : Val := .panic .makeSliceSize

/-- `make([]T, n)` or `make([]T, n, c)`: `n` zero values of the element type
`te`. A negative length, or a capacity below the length, panics. The
capacity is not part of the value, because the subset reads no capacity. An
empty slice needs no zero value. -/
def makeSlice (p : Program) (te : Expr) (sizes : List Val) : Res Val Val :=
  let mk (n c : Int) : Res Val Val :=
    if n < 0 ∨ c < n then .fail makeSliceSize
    else if n = 0 then .ok (.slice [])
    else match zeroOf p te with
      | some z => .ok (.slice (List.replicate n.toNat z))
      | none => none
  match sizes with
  | [.int n] => mk n n
  | [.int n, .int c] => mk n c
  | _ => none

/-- Every statement has a positive size, so that a statement with an init
statement is larger than the same statement without it. -/
theorem stmt_size_pos (s : Stmt) : 0 < sizeOf s := by
  cases s <;> simp <;> omega

/-- The value of the name `name`: a variable hides a constant of the package
and a predeclared name (Go specification, "Declarations and scope"). -/
def evalIdent (p : Program) (env : Env) (name : String) : Res Val Val :=
  match env.lookup name with
  | some v => .ok v
  | none => Res.lift (global p name)

/-- The values of the names `xs`, in order. -/
def evalIdents (p : Program) (env : Env) : List String → Res Val (List Val)
  | [] => .ok []
  | x :: xs => (evalIdent p env x).andThen fun v => (evalIdents p env xs).andThen fun vs => .ok (v :: vs)

/-- The variables of state that a call of `f` passes in front of its
arguments: all of them when `f` uses state, and none otherwise. -/
def stateNames (p : Program) (f : String) : List String :=
  if p.stateful.contains f then p.vars.map (·.1) else []

/-- The arguments of a call of `f` as the translator writes them: the
variables of state that it passes, then the call's own arguments. A call
reads the state before its arguments, which cannot change it, because a call
of a function that assigns state is outside the model inside an expression. -/
def stateArgs (p : Program) (f : String) (args : List Expr) : List Expr :=
  (stateNames p f).map (.ident default) ++ args

/-- A function of a package that the subset calls. -/
inductive PkgFn where
  /-- `errors.New(s)`. -/
  | errorsNew
  /-- `fmt.Errorf("%w…", e)`. -/
  | errorf
deriving DecidableEq

/-- The function of a package that `x.m(args)` calls, when `x` names the
package `errors` or `fmt`: the file imports it and no variable hides it. -/
def pkgCall (p : Program) (env : Env) : Expr → String → List Expr → Option PkgFn
  | .ident _ n, m, args =>
    if (env.lookup n).isSome then none
    else if n == "errors" && m == "New" && args.length == 1 && p.imports.contains "errors" then
      some .errorsNew
    else if n == "fmt" && m == "Errorf" && p.imports.contains "fmt" &&
        (match args with | [f, _] => errorfFormat f | _ => false) then
      some .errorf
    else none
  | _, _, _ => none

/-- `e` is a call of a function of the package or of `len`, not a conversion.
All its checks are inside the call. -/
def isCall (p : Program) : Expr → Bool
  | .paren _ e => isCall p e
  | .call _ (.ident _ f) _ _ => (builtin p f matches some .len) || (p.funcs.lookup f).isSome
  | _ => false

/-- An element, a field or a name, whose value gc reads only when it stores
the arguments of `append`. -/
def isRead : Expr → Bool
  | .paren _ e => isRead e
  | .ident _ _ | .lit _ _ _ | .index _ _ _ | .selector _ _ _ => true
  | _ => false

/-- `isRead`, where gc reads every index then too. It computes `ys[i]+1` in
`ys[ys[i]+1]` earlier, but `i+1` in `ys[i+1]` has no check, so that is one. -/
def isPlainRead : Expr → Bool
  | .ident _ _ | .lit _ _ _ => true
  | .paren _ e | .selector _ e _ => isPlainRead e
  | .index _ a b => isPlainRead a && (isPlainRead b || noCheck b)
  | _ => false
where
  noCheck : Expr → Bool
    | .ident _ _ | .lit _ _ _ => true
    | .paren _ e | .unary _ _ e => noCheck e
    | .binary _ op a b => op != "/" && op != "%" && noCheck a && noCheck b
    | _ => false

/-- Whether the index value of `x[i] = e` comes before `e`. gc evaluates
calls first, from left to right, then arithmetic index values, unary minus
and fields of struct literals, and then the rest of the right side. So an
index that is a call comes first, and a right side that is a call, `&&` or
`||` comes before an index with arithmetic only. Unary plus is not unary minus: gc can
erase it. The final target bounds check still follows both operands. The
translator refuses other forms when both sides have checks. -/
def indexFirst (p : Program) (i e : Expr) : Bool := indexFirstOf (isCall p) i e

mutual

/-- The value of `e`. `fuel` bounds the depth of nested calls, so that the
interpreter is a total function. Operands are evaluated from left to right
(Go specification, "Order of evaluation"), and a panic in one ends the
evaluation. -/
def eval (p : Program) (fuel : Nat) (env : Env) : Expr → Res Val Val
  -- A variable hides a constant of the package and a predeclared name (Go
  -- specification, "Declarations and scope").
  | .ident _ name => evalIdent p env name
  | .lit _ .int raw => Res.lift (do return .int (← intLit? raw))
  | .lit _ .string raw => Res.lift (do return .str (← stringLit? raw))
  | .paren _ e => eval p fuel env e
  | .unary _ op a => (eval p fuel env a).andThen fun x => Res.lift (unary op x)
  -- `&&` and `||` evaluate the right operand only when the left one does
  -- not decide the result (Go specification, "Logical operators").
  | .binary _ op l r =>
    match BinOp.ofString? op with
    | some .land =>
      (eval p fuel env l).andThen fun
        | .bool true => (eval p fuel env r).andThen fun
          | .bool y => .ok (.bool y)
          | _ => none
        | .bool false => .ok (.bool false)
        | _ => none
    | some .lor =>
      (eval p fuel env l).andThen fun
        | .bool true => .ok (.bool true)
        | .bool false => (eval p fuel env r).andThen fun
          | .bool y => .ok (.bool y)
          | _ => none
        | _ => none
    | some o => (eval p fuel env l).andThen fun x => (eval p fuel env r).andThen fun y => operate o x y
    | none => none
  -- `s[i]` (Go specification, "Index expressions"): `s` and `i` are
  -- evaluated in order, then the index is checked.
  | .index _ s i =>
    (eval p fuel env s).andThen fun x => (eval p fuel env i).andThen fun y => indexString x y
  -- `s[a:]` and `s[:]`, which is `s[0:]`, on a slice: `s`, then `a`, then the
  -- test of the bound. A high bound may exceed the length up to the
  -- capacity, which the subset does not model, so it is left out.
  | .sliceExpr _ s (some a) none =>
    (eval p fuel env s).andThen fun x => (eval p fuel env a).andThen fun y => sliceFromVal x y
  | .sliceExpr _ s none none =>
    (eval p fuel env s).andThen fun x => sliceFromVal x (.int 0)
  -- A call of a predeclared function, `len` or a conversion, which takes
  -- one argument, or of a function of the package. A variable of the same
  -- name would hide the function, and the subset has no function values.
  | .call _ (.ident _ f) args false =>
    if (env.lookup f).isSome then none
    else match builtin p f with
      | some b =>
        match b, args with
        -- `append(s, a, b, …)` evaluates its arguments in order (Go
        -- specification, "Appending to and copying slices").
        | .append, a :: es =>
          (eval p fuel env a).andThen fun x =>
            (evalList p fuel env es).andThen fun ws => Res.lift (appendVals p.lengthLimit x ws)
        -- `make([]T, n)` and `make([]T, n, c)` (Go specification, "Making
        -- slices, maps and channels").
        | .make, .sliceType _ te :: sizes =>
          (evalList p fuel env sizes).andThen fun ns => makeSlice p te ns
        | _, [a] => (eval p fuel env a).andThen fun x => Res.lift (applyBuiltin p.lengthLimit b x)
        | _, _ => none
      -- A call of a function that assigns state stands alone in a statement
      -- (`Stmt.callsOK`), and gives the new state after its results.
      | none => callFunc p fuel env f args
  -- `errors.New(s)`: a new error that is not `nil` (package `errors`), and
  -- `fmt.Errorf("%w…", e)`: an error that wraps `e` (package `fmt`). The
  -- format is a string literal, so evaluating it cannot fail. Otherwise
  -- `x.M(a, …)` calls the method `M` with `x` as the receiver, evaluated
  -- before the arguments (Go specification, "Calls" and "Order of
  -- evaluation"). A method that assigns state is outside the model here too.
  | .call _ (.selector _ x m) args false =>
    match pkgCall p env x m args with
    | some .errorsNew =>
      (evalList p fuel env args).andThen fun
        | [.str s] => .ok (.err (tolean.Go.errorsNew s))
        | _ => none
    | some .errorf =>
      (evalList p fuel env args).andThen fun
        | [_, .err e] => .ok (.err (tolean.Go.errorf e))
        | _ => none
    | none =>
      match p.methods.lookup m with
      | some f => if p.writers.contains f then none else callFunc p fuel env f (x :: args)
      | none => none
  -- `x.f` reads the field `f` of the struct `x`.
  | .selector _ x f => (eval p fuel env x).andThen fun v => Res.lift (fieldOf v f)
  -- `T{…}`: the elements are evaluated in order (Go specification, "Order
  -- of evaluation"), then the struct is built.
  | .composite _ (some (.ident _ t)) elts =>
    match p.structs.lookup t with
    | some fields => (evalElems p fuel env elts).andThen fun vs => Res.lift (structLit p fields elts vs)
    | none => none
  -- `[]T{a, b, …}`: a slice of the elements, evaluated in order. With keys,
  -- each element goes to its index, and the zero value of `T` fills the
  -- gaps (Go specification, "Composite literals").
  | .composite _ (some (.sliceType _ te)) elts =>
    if elts.any isKeyed then
      match slicePositions 0 elts, zeroOf p te with
      | some ps, some z =>
        (evalElems p fuel env elts).andThen fun vs => .ok (.slice (placeAt z 0 ps vs))
      | _, _ => none
    else (evalList p fuel env elts).andThen fun vs => .ok (.slice vs)
  | _ => none
termination_by e => (fuel, sizeOf e, 0)

/-- A call of the function `f` of the package (Go specification, "Calls"):
the arguments are evaluated in order, each parameter is a new variable bound
to its argument, and the body runs. A panic in the body is a panic of the
call (Go specification, "Handling panics"), because the subset has no
`recover`. -/
def callFunc (p : Program) (fuel : Nat) (env : Env) (f : String) (args : List Expr) : Res Val Val :=
    (evalIdents p env (stateNames p f)).andThen fun ss =>
    (evalList p fuel env args).andThen fun vs =>
      let vs := ss ++ vs
      match fuel with
      | 0 => none
      | fuel + 1 =>
        match p.funcs.lookup f with
        | none => none
        | some (params, body) =>
          if params.length != vs.length then none
          else match execStmt p fuel (params.zip vs).reverse body with
            | some (.ret v) => .ok v
            | some (.panic x) => .fail x
            | _ => none
termination_by (fuel, sizeOf args, 1)

def evalList (p : Program) (fuel : Nat) (env : Env) : List Expr → Res Val (List Val)
  | [] => .ok []
  | e :: es => (eval p fuel env e).andThen fun v => (evalList p fuel env es).andThen fun vs => .ok (v :: vs)
termination_by es => (fuel, sizeOf es, 0)

/-- The values of the elements of a composite literal, in order, without
their keys. -/
def evalElems (p : Program) (fuel : Nat) (env : Env) : List Expr → Res Val (List Val)
  | [] => .ok []
  | .keyValue _ _ v :: es => (eval p fuel env v).andThen fun x =>
    (evalElems p fuel env es).andThen fun xs => .ok (x :: xs)
  | e :: es => (eval p fuel env e).andThen fun x =>
    (evalElems p fuel env es).andThen fun xs => .ok (x :: xs)
termination_by es => (fuel, sizeOf es, 0)

/-- The `n` values on the right of an assignment to `n` names: the results of
one call, or `n` expressions, evaluated in order. -/
def assignValues (p : Program) (fuel : Nat) (env : Env) (n : Nat) : List Expr → Res Val (List Val)
  | [e] => (eval p fuel env e).andThen fun v => Res.lift (untuple n v)
  | es => if es.length = n then evalList p fuel env es else none
termination_by es => (fuel, sizeOf es, 1)

def execStmt (p : Program) (fuel : Nat) (env : Env) : Stmt → Option Outcome
  | .ret _ [e] => withValue (eval p fuel env e) fun v => some (.ret v)
  -- `return a, b`: the values are evaluated in order, and the function
  -- returns all of them (Go specification, "Return statements").
  | .ret _ (e₁ :: e₂ :: es) =>
    withValues (evalList p fuel env (e₁ :: e₂ :: es)) fun vs => some (.ret (tupleVal vs))
  -- `a, b := …` and `a, b = …` (Go specification, "Assignment statements"
  -- and "Short variable declarations"). The right side is one call of a
  -- function with as many results as the left side has names, or as many
  -- expressions, evaluated in order. Then the variables are declared, or
  -- assigned from left to right. A `:=` whose names include one in scope
  -- would assign it if the scope is the innermost one, so the subset
  -- leaves it out.
  | .assign _ op (l₁ :: l₂ :: ls) rhs => do
    let names ← lhsNames (l₁ :: l₂ :: ls)
    let kind ← AssignKind.ofString? op
    withValues (assignValues p fuel env names.length rhs) fun vs =>
      match kind with
      | .define =>
        if names.any (fun x => x != "_" && (env.lookup x).isSome) then none
        else some (.normal (pushAll (bindings names vs) env))
      | .assign => do return .normal (← setAll env (bindings names vs))
      | .compound _ => none
  | .assign _ op [.ident _ x] [e] =>
    match AssignKind.ofString? op with
    -- `x := e` declares `x` in the innermost scope.
    | some .define => withValue (eval p fuel env e) fun v => some (.normal ((x, v) :: env))
    -- `x = e` changes the innermost variable `x`.
    | some .assign =>
      withValue (eval p fuel env e) fun v => do
        let _ ← env.lookup x
        return .normal (env.set x v)
    -- `x op= e` is `x = x op e`, with `x` evaluated once.
    | some (.compound o) =>
      match env.lookup x with
      | none => none
      | some old =>
        withValue ((eval p fuel env e).andThen fun v => operate o old v) fun w =>
          some (.normal (env.set x w))
    | none => none
  -- `x.f = e`: `e` is evaluated, then the field `f` of the variable `x`
  -- changes (Go specification, "Assignment statements").
  | .assign _ "=" [.selector _ (.ident _ x) f] [e] =>
    withValue (eval p fuel env e) fun v => do
      let old ← env.lookup x
      return .normal (env.set x (← setField old f v))
  -- `x[i] = e` on a local slice `x`. `indexFirst` says which operand
  -- comes first. A deferred index check follows the value. Go's "Assignment statements"
  -- and "Order of evaluation" leave this order open for ordinary operands;
  -- gc evaluates the right side before the left side's deferred checks.
  -- The translator refuses source forms whose eager or hoisted checks need
  -- phases that this evaluator does not yet distinguish.
  | .assign _ "=" [.index _ (.ident _ x) i] [e] =>
    match env.lookup x with
    | none => none
    | some old =>
      if indexFirst p i e then
        withValue ((evalList p fuel env [i, e]).andThen fun
            | [vi, ve] => setIndex old vi ve
            | _ => none) fun w =>
          some (.normal (env.set x w))
      else
        withValue ((evalList p fuel env [e, i]).andThen fun
            | [ve, vi] => setIndex old vi ve
            | _ => none) fun w =>
          some (.normal (env.set x w))
  | .incDec _ op (.ident _ x) => do
    let o ← incDecOp? op
    let old ← env.lookup x
    return .normal (env.set x (← binary o old (.int 1)))
  -- `var x T = e` and `var x T` (Go specification, "Variable
  -- declarations"): without a value, `x` starts at the zero value of `T`.
  | .decl _ (.mk _ "var" [.value _ [x] (some type) values]) =>
    match values with
    | [e] => withValue (eval p fuel env e) fun v => some (.normal ((x, v) :: env))
    | [] => do return .normal ((x, ← zeroOf p type) :: env)
    | _ => none
  -- `if c { … } else …` (Go specification, "If statements"). Each branch is
  -- a block, so what it declares goes out of scope at its end.
  -- `if s; c { … } else …` (Go specification, "If statements"): the simple
  -- statement `s` runs first, and the `if` is its own implicit block, so what
  -- `s` declares goes out of scope at the end of the `if`.
  | .ifStmt sp (some s) c t els => do
    match ← execStmt p fuel env s with
    | .ret v => some (.ret v)
    | .panic x => some (.panic x)
    | .brk env' => some (.brk (env'.drop (env'.length - env.length)))
    | .cont env' => some (.cont (env'.drop (env'.length - env.length)))
    | .normal env1 =>
      have := stmt_size_pos s
      match ← execStmt p fuel env1 (.ifStmt sp none c t els) with
      | .ret v => some (.ret v)
      | .panic x => some (.panic x)
      | .normal env' => some (.normal (env'.drop (env'.length - env.length)))
      | .brk env' => some (.brk (env'.drop (env'.length - env.length)))
      | .cont env' => some (.cont (env'.drop (env'.length - env.length)))
  | .ifStmt _ none c t els =>
    withValue (eval p fuel env c) fun
      | .bool b => do
        let out ← if b then execStmt p fuel env t
          else match els with
            | some f => execStmt p fuel env f
            | none => some (.normal env)
        match out with
        | .ret v => some (.ret v)
        | .panic x => some (.panic x)
        | .normal env' => some (.normal (env'.drop (env'.length - env.length)))
        | .brk env' => some (.brk (env'.drop (env'.length - env.length)))
        | .cont env' => some (.cont (env'.drop (env'.length - env.length)))
      | _ => none
  -- `switch s; x { case a, b: … default: … }` (Go specification, "Switch
  -- statements"). The simple statement `s` runs first, in the implicit block
  -- of the `switch`.
  | .switchStmt sp (some s) tag bsp clauses => do
    match ← execStmt p fuel env s with
    | .ret v => some (.ret v)
    | .panic x => some (.panic x)
    | .brk env' => some (.brk (env'.drop (env'.length - env.length)))
    | .cont env' => some (.cont (env'.drop (env'.length - env.length)))
    | .normal env1 =>
      have := stmt_size_pos s
      match ← execStmt p fuel env1 (.switchStmt sp none tag bsp clauses) with
      | .ret v => some (.ret v)
      | .panic x => some (.panic x)
      | .normal env' => some (.normal (env'.drop (env'.length - env.length)))
      | .brk env' => some (.brk (env'.drop (env'.length - env.length)))
      | .cont env' => some (.cont (env'.drop (env'.length - env.length)))
  -- The switch expression is evaluated exactly once, and a missing one stands
  -- for the boolean value `true`. Each clause is an implicit block, so what
  -- it declares goes out of scope at its end. The subset has no
  -- `fallthrough`: the parser refuses it. A `break` in a clause ends the
  -- switch, which then completes normally (Go specification, "Break
  -- statements").
  | .switchStmt _ none tag _ clauses =>
    withValue (match tag with
        | none => Res.ok (.bool true)
        | some x => eval p fuel env x) fun v => do
      match ← execClauses p fuel env v clauses none with
      | .ret v => some (.ret v)
      | .panic x => some (.panic x)
      | .normal env' => some (.normal (env'.drop (env'.length - env.length)))
      | .brk env' => some (.normal (env'.drop (env'.length - env.length)))
      | .cont env' => some (.cont (env'.drop (env'.length - env.length)))
  | .block _ body => do
    match ← exec p fuel env body with
    | .ret v => some (.ret v)
    | .panic x => some (.panic x)
    | .normal env' => some (.normal (env'.drop (env'.length - env.length)))
    | .brk env' => some (.brk (env'.drop (env'.length - env.length)))
    | .cont env' => some (.cont (env'.drop (env'.length - env.length)))
  -- `break` and `continue` without a label (Go specification, "Break
  -- statements" and "Continue statements"). The innermost `for` or `switch`
  -- around them handles the outcome. `go build` refuses one outside them.
  | .brk _ => some (.brk env)
  | .cont _ => some (.cont env)
  -- Go specification, "For statements with for clause". The init statement
  -- runs once, and the condition before each iteration. The body cannot
  -- change the counter or what the bound reads, so the bound keeps the value
  -- that it has before the loop, and the counter takes the values of `upTo`.
  | .forStmt _ init@(some (.assign _ ":=" [.ident _ _] [start]))
      cond@(some (.binary _ "<" (.ident _ _) stop)) post (.block span body) => do
    let (index, _, _, reads) ← countedHead init cond post
    if !countedBodySafe (index :: reads) (.block span body) || !lenBuiltin p reads then none
    withValue (eval p fuel env start) fun lo =>
    withValue (eval p fuel env stop) fun hi => do
    let .int lo := lo | none
    let .int hi := hi | none
    let out ← tolean.Core.Loop.execLoop
      (fun inner => (exec p fuel inner body).map Outcome.toLoop)
      (fun value outer => some ((index, value) :: outer))
      (fun outer inner => some (inner.drop (inner.length - outer.length))) env
      ((upTo lo hi).map .int)
    match out with
    | .normal inner => some (.normal inner)
    | .ret (.ok value) => some (.ret value)
    | .ret (.error value) => some (.panic value)
    | _ => none
  -- A condition-only loop `for i < b { …; i++ }` (Go specification, "For
  -- statements with single condition"). `whileForm` gives the conditions on
  -- it, and this runs the counted loop that it gives, with the statement
  -- `i = i'` that starts each iteration folded into the binding of `i'`.
  | .forStmt sp none cond@(some (.binary _ "<" (.ident isp index) stop)) none (.block bsp body) => do
    let _ ← whileForm sp none cond none bsp body
    let k := whileIndex index
    let reads ← boundReads stop
    if reads.contains k then none
    if !countedBodySafe (k :: reads)
        (.block bsp (.assign sp "=" [.ident isp index] [.ident isp k] :: body)) ||
        !lenBuiltin p reads then none
    withValue (eval p fuel env (.ident isp index)) fun lo =>
    withValue (eval p fuel env stop) fun hi => do
    let .int lo := lo | none
    let .int hi := hi | none
    let out ← tolean.Core.Loop.execLoop
      (fun inner => (exec p fuel inner body).map Outcome.toLoop)
      (fun value outer => (outer.lookup index).map fun _ => (k, value) :: outer.set index value)
      (fun outer inner => some (inner.drop (inner.length - outer.length))) env
      ((upTo lo hi).map .int)
    match out with
    | .normal inner => some (.normal inner)
    | .ret (.ok value) => some (.ret value)
    | .ret (.error value) => some (.panic value)
    | _ => none
  -- `for _, x := range e` over a slice (Go specification, "For statements
  -- with range clause"). The range expression is evaluated once, before
  -- the loop, and each iteration binds a new `x` to the next element. The
  -- body cannot change `x` or a name that `e` reads, so the elements are
  -- those of the slice before the loop.
  | .range _ (some ":=") (some (.ident _ "_")) (some (.ident _ x)) e
      (.block bsp body) => do
    if x == "_" || (Expr.idents e).contains x ||
        !countedBodySafe (x :: Expr.idents e) (.block bsp body) then none
    withValue (eval p fuel env e) fun v => do
    let .slice vs := v | none
    let out ← tolean.Core.Loop.execLoop
      (fun inner => (exec p fuel inner body).map Outcome.toLoop)
      (fun value outer => some ((x, value) :: outer))
      (fun outer inner => some (inner.drop (inner.length - outer.length))) env vs
    match out with
    | .normal inner => some (.normal inner)
    | .ret (.ok value) => some (.ret value)
    | .ret (.error value) => some (.panic value)
    | _ => none
  -- `for i, x := range s` over a local slice (Go specification, "For
  -- statements with range clause"). The range expression is evaluated once,
  -- and each iteration binds a new `i` to the next index and a new `x` to
  -- the element at it. The body cannot change `i` or `s`, so `s[i]` is
  -- that element, and each iteration runs `x := s[i]` and then the body.
  | .range rsp (some ":=") (some (.ident isp i)) (some (.ident xsp x)) (.ident ssp s)
      (.block bsp (b :: body)) => do
    if i == "_" || x == "_" || i == s || x == s || i == x ||
        !countedBodySafe [i, s] (.block bsp (b :: body)) then none
    withValue (eval p fuel env (.ident ssp s)) fun v => do
    let .slice vs := v | none
    let out ← tolean.Core.Loop.execLoop
      (fun inner => ((do
        match ← execStmt p fuel inner
            (.assign bsp ":=" [.ident xsp x] [.index rsp (.ident ssp s) (.ident isp i)]) with
        | .ret v => some (.ret v)
        | .panic x => some (.panic x)
        | .brk env' => some (.brk env')
        | .cont env' => some (.cont env')
        | .normal env' => exec p fuel env' (b :: body)) : Option Outcome).map Outcome.toLoop)
      (fun value outer => some ((i, value) :: outer))
      (fun outer inner => some (inner.drop (inner.length - outer.length))) env
      ((upTo 0 (sliceLen vs)).map .int)
    match out with
    | .normal inner => some (.normal inner)
    | .ret (.ok value) => some (.ret value)
    | .ret (.error value) => some (.panic value)
    | _ => none
  -- `for i := range s` over a local slice (Go specification, "For
  -- statements with range clause"). The range expression is evaluated once,
  -- and each iteration binds a new `i` to the next index, from 0 up to below
  -- the length of the slice. The body cannot change `i` or `s`.
  | .range _ (some ":=") (some (.ident _ i)) none (.ident ssp s) (.block bsp body) => do
    if i == "_" || i == s || !countedBodySafe [i, s] (.block bsp body) then none
    withValue (eval p fuel env (.ident ssp s)) fun v => do
    let .slice vs := v | none
    let out ← tolean.Core.Loop.execLoop
      (fun inner => (exec p fuel inner body).map Outcome.toLoop)
      (fun value outer => some ((i, value) :: outer))
      (fun outer inner => some (inner.drop (inner.length - outer.length))) env
      ((upTo 0 (sliceLen vs)).map .int)
    match out with
    | .normal inner => some (.normal inner)
    | .ret (.ok value) => some (.ret value)
    | .ret (.error value) => some (.panic value)
    | _ => none
  | _ => none
termination_by s => (fuel, sizeOf s, 0)
decreasing_by
  all_goals first
    | decreasing_tactic
    | (apply Prod.Lex.right
       apply Prod.Lex.left
       simp only [Stmt.assign.sizeOf_spec, Stmt.range.sizeOf_spec, Stmt.block.sizeOf_spec,
         Expr.ident.sizeOf_spec, Expr.index.sizeOf_spec, List.cons.sizeOf_spec, List.nil.sizeOf_spec,
         Option.some.sizeOf_spec]
       have : 0 < sizeOf ‹List Stmt› := by cases ‹List Stmt› <;> simp <;> omega
       omega)

/-- The clauses of an expression switch whose switch expression has the
value `v` (Go specification, "Expression switches"). The case expressions are
evaluated left to right and top to bottom, and the first one that equals `v`
picks its clause. When none does, the `default` clause runs, wherever it
stands. `dflt` is the body of the `default` clause seen so far. A panic in a
case expression is a panic of the switch. -/
def execClauses (p : Program) (fuel : Nat) (env : Env) (v : Val) :
    List CaseClause → Option (List Stmt) → Option Outcome
  | [], none => some (.normal env)
  | [], some body => exec p fuel env body
  | .mk _ none body :: rest, _ => execClauses p fuel env v rest (some body)
  | .mk _ (some es) body :: rest, dflt =>
    match matchAny p fuel env v es with
    | none => none
    | some (.error x) => some (.panic x)
    | some (.ok true) => exec p fuel env body
    | some (.ok false) => execClauses p fuel env v rest dflt
termination_by cs dflt => (fuel, sizeOf cs + sizeOf dflt, 0)

/-- Some case expression of `es` equals `v`. They are evaluated in order,
until one does. -/
def matchAny (p : Program) (fuel : Nat) (env : Env) (v : Val) : List Expr → Res Val Bool
  | [] => Res.ok false
  | e :: es => (eval p fuel env e).andThen fun w =>
    match eqVal v w with
    | none => none
    | some true => Res.ok true
    | some false => matchAny p fuel env v es
termination_by es => (fuel, sizeOf es, 0)

/-- Run statements in order, until one returns or panics. -/
def exec (p : Program) (fuel : Nat) (env : Env) : List Stmt → Option Outcome
  | [] => some (.normal env)
  | s :: rest => do
    match ← execStmt p fuel env s with
    | .ret v => some (.ret v)
    | .panic x => some (.panic x)
    | .brk env' => some (.brk env')
    | .cont env' => some (.cont env')
    | .normal env' => exec p fuel env' rest
termination_by ss => (fuel, sizeOf ss, 0)

end

/-- The body of an iteration of `for i, x := range s`, `x := s[i]` and then
the loop body, is `exec` of the statements. -/
theorem pairRunner_eq (p : Program) (fuel : Nat) (a b : Stmt) (body : List Stmt) :
    (fun inner => ((do
        match ← execStmt p fuel inner a with
        | .ret v => some (.ret v)
        | .panic x => some (.panic x)
        | .brk env' => some (.brk env')
        | .cont env' => some (.cont env')
        | .normal env' => exec p fuel env' (b :: body)) : Option Outcome).map Outcome.toLoop) =
      fun inner => (exec p fuel inner (a :: b :: body)).map Outcome.toLoop := by
  funext inner
  rw [exec]

/-- Call the function `name` of `p` with `args`, as a call expression
would: `.ok` of the value it returns, or `.error` of the value it panics
with. -/
def runIn (p : Program) (name : String) (args : List Val) (fuel : Nat := 64) :
    Option (Except Val Val) := do
  let (params, body) ← p.funcs.lookup name
  if params.length != args.length then none
  match ← execStmt p fuel (params.zip args).reverse body with
  | .ret v => some (.ok v)
  | .panic x => some (.error x)
  | _ => none

end tolean.Go.Eval
