import tolean.Go.IR
import tolean.IR.Equality
import tolean.Go.Spec.Eval
import tolean.Go.Translate.Owned

/-!
The part of the Go translator that builds the Tolean IR, for pure functions.

A pure function here takes and returns `int`, `int64`, `bool` and `string`
values, structs, and slices of the first four, and calls only pure functions
that this part has already translated. A slice is a `List`: the subset never
changes an element of a slice or appends to one, so no two slices share
elements that change, and `len(xs)` and `xs[i]` read the list.
It may read a constant of the package whose value is a literal, or a
package-level variable with such a value that nothing in the package
changes, and the output writes that value where the function reads the name. Its body may declare and assign locals, use `+=`, `-=`, `*=`,
`/=`, `%=`, `++` and `--`, test with `if`, `else` and `switch`, and return.
An `if` or a `switch` may have an init statement. Integer arithmetic wraps
through `Go.wrap64`, as Go's does.

Integer `/` and `%` are `Int.tdiv` and `Int.tmod`. Go panics when the divisor
is zero, and Lean divides by zero without a panic, so a statement that
divides first tests its divisors. When one of them is zero, the function
throws the kind of Go's panic. A function that can panic returns
`Except Go.Panic T` rather than `T`. A call of it must stand alone on the right
of `:=`, `=` or `var`, or after `return`, and the output binds it with
`>>=`, so that its panic is the caller's panic.

The translator is a total function, so that Lean can reason about it.
`translate_sound` in `tolean/Go/Proof/Package.lean` proves that every
function it writes means what the source means: when the IR evaluator gives
a value for a call, the interpreter in `tolean/Go/Spec/Eval.lean` gives the
same value. `tolean/Go/Translate.lean` uses this part for every pure function
that it accepts, and its older string translation for everything else.

The translator gives each expression the type that Go gives it, and it
refuses what it cannot type exactly. An integer literal is an untyped
constant, which takes the type of the other operand. The translator refuses
an operator on two untyped constants. Go evaluates such an operator exactly,
with no wrapping. In Go, `9223372036854775807 + 1 > 0` is true, but the
wrapping arithmetic of the output would make it false.
-/
namespace tolean.Go.Pure

open tolean.Go.Syntax
open tolean.Go.Eval (BinOp AssignKind)

/-- A Go type of the subset. `untyped` is the type of an integer constant
that no typed value has fixed yet. A `byte` is what indexing a string gives;
no parameter, result or declared variable has that type. -/
inductive Ty where
  | int | int64 | bool | string | untyped | byte
  /-- The results of a function with several results: `pair a (pair b c)`
  for `(a, b, c)`, as Lean nests the tuple `A × B × C`. -/
  | pair (a b : Ty)
  /-- A struct type that the package declares, by its name. -/
  | strct (name : String)
  /-- A slice of elements of a type, which the subset never changes. -/
  | slice (elem : Ty)
  /-- Go's `error`, as `Go.error`. -/
  | error
deriving DecidableEq, Repr, Inhabited

/-- The types of the results that a type holds: the elements of a `pair`, or
the type itself. -/
def Ty.parts : Ty → List Ty
  | .pair a b => a :: b.parts
  | t => [t]

/-- The type of a function's results. -/
def Ty.tuple : List Ty → Ty
  | [] => .bool
  | [t] => t
  | t :: ts => .pair t (Ty.tuple ts)

mutual

def Ty.lean : Ty → IR.Ty
  | .bool => .bool
  | .string => .string
  | .int | .int64 | .untyped | .byte => .int
  | .strct name => .struct ⟨"", name⟩
  | .pair a b => .tuple (a.lean :: Ty.leanRest b)
  | .slice a => .list a.lean
  | .error => .ext .error

/-- The elements of `A × B × C` after the first. -/
def Ty.leanRest : Ty → List IR.Ty
  | .pair a b => a.lean :: Ty.leanRest b
  | .bool => [.bool]
  | .string => [.string]
  | .int | .int64 | .untyped | .byte => [.int]
  | .strct name => [.struct ⟨"", name⟩]
  | .slice a => [.list a.lean]
  | .error => [.ext .error]

end

/-- The types of `+`, `-`, `*`, `/` and `%`. Arithmetic on a `byte` wraps
at 8 bits, which the subset leaves out. -/
def Ty.isInt : Ty → Bool
  | .int | .int64 | .untyped => true
  | .bool | .string | .byte | .pair .. | .strct _ | .slice _ | .error => false

/-- The integer types, which an integer constant can take and which the
orders compare. -/
def Ty.isNum : Ty → Bool
  | .int | .int64 | .untyped | .byte => true
  | .bool | .string | .pair .. | .strct _ | .slice _ | .error => false

/-- The type that two operands share: the same type, or an untyped constant
and an integer type. Two untyped constants share none, because the subset
leaves out constant expressions. -/
def Ty.unify : Ty → Ty → Option Ty
  | .untyped, .untyped => none
  | .untyped, t => if t.isNum then some t else none
  | t, .untyped => if t.isNum then some t else none
  | a, b => if a = b then some a else none

/-- A value of type `source` can stand where Go expects a `target`. -/
def Ty.fits (source target : Ty) : Bool := source.unify target == some target

/-- The type of a local that `:=` declares: an untyped constant becomes an
`int`. -/
def Ty.typed : Ty → Ty
  | .untyped => .int
  | t => t

structure Local where
  name : String
  type : Ty
deriving Inhabited

/-- The locals in scope, in the order they were declared. The translator never
declares a name twice, so the order does not change a lookup. -/
abbrev Env := List Local

def Env.lookup (env : Env) (name : String) : Option Local := env.find? (·.name == name)

def Env.has (env : Env) (name : String) : Bool := (env.lookup name).isSome

/-- What a call of a translated function needs to know. -/
structure FnSig where
  name : String
  params : List Ty
  result : Ty
  /-- The function can panic, so its output returns an `Except`. -/
  panics : Bool := false
deriving Inhabited

structure Ctx where
  program : Eval.Program
  /-- The functions translated so far. A function may call only these, so
  that the output declares each function before its callers. -/
  known : List FnSig

abbrev TM := Except String

def reject {A : Type} (sp : Span) (reason : String) : TM A :=
  throw s!"{sp.start.line}:{sp.start.col}: {reason}"

/-- The bound on the depth of an expression. -/
def exprFuel : Nat := 256

/-- The bound on the depth of the statements of a function. -/
def stmtFuel : Nat := 4096

/-- Words that Lean reads as keywords or that the output of the older string
translation uses, so that a Go name must be quoted as `«name»` to be one.
Both paths of the translator read this list. -/
def leanKeywords : List String :=
  ["at", "by", "do", "then", "else", "if", "match", "with", "let", "have", "show", "from",
   "in", "fun", "end", "open", "namespace", "section", "return", "mut", "for", "unless",
   "where", "instance", "structure", "class", "theorem", "def", "axiom", "variable",
   "universe", "Type", "Prop", "Sort", "import", "deriving", "extends", "calc", "try",
   "catch", "finally", "break", "continue", "nomatch", "nofun", "macro", "syntax", "local",
   "private", "protected", "partial", "unsafe", "noncomputable", "example", "abbrev",
   "opaque", "inductive", "export", "attribute", "notation", "this", "rest", "pure",
   "mutual", "termination_by", "decreasing_by", "suffices", "nonrec", "omit", "include"]

/-- Names that the output of this part may not bind. They are the names that
would need quotes, the Lean names that the output uses, and Go's predeclared
names, whose meaning a local would change. This part never quotes a name. It
refuses the function instead, and the older string translation writes it. -/
def takenNames : List String :=
  leanKeywords ++ tolean.IR.leanReserved ++ IR.leanNames.map (·.1) ++
    ["tolean", "true", "false", "int", "int64", "bool", "string", "nil", "_", "init"]

/-- Lean keywords that the printer quotes as `«name»` (`IR.identName`), so a
Go name may be one. -/
def quotedOK (name : String) : Bool :=
  tolean.IR.leanReserved.contains name && !["_root_", "Type", "Prop", "Sort"].contains name

def nameOK (name : String) : Bool := !takenNames.contains name

/-- A name that a function, a parameter or a local may have: one that
`nameOK` accepts, or a keyword that the printer quotes. A field keeps to
`nameOK`, because the printer writes field names as they are. -/
def bindOK (name : String) : Bool := nameOK name || quotedOK name

/-- The type of the subset that a predeclared type name names. -/
def basicType : String → Option Ty
  | "int" => some .int
  | "int64" => some .int64
  | "bool" => some .bool
  | "string" => some .string
  | _ => none

/-- The type that a type expression names other than a struct type: a
predeclared type, unless the package declares the name, or a type of the package over a predeclared type.
Such a type is its underlying type here. Go's type checker keeps the two
apart, and a value of either has the same representation, so the output
uses the underlying type. -/
def basicTypeOf (ctx : Ctx) : Expr → Option Ty
  | .ident _ name =>
    match ctx.program.types.lookup name with
    | some u => basicType u
    | none =>
    if ctx.program.names.contains name then none
    else basicType name
  | _ => none

/-- The type of the elements of a slice type `[]T`: a struct type of the
package, what `basicTypeOf` gives, or a slice of such elements. -/
def elemTypeOf (ctx : Ctx) (te : Expr) : Option Ty :=
  match te with
  | .ident _ name =>
    if (ctx.program.structs.lookup name).isSome then some (.strct name) else basicTypeOf ctx te
  | .sliceType _ elem => (.slice ·) <$> elemTypeOf ctx elem
  | _ => none

/-- The type that a type expression names: a struct type of the package, or
what `basicTypeOf` gives. -/
def resolveType (ctx : Ctx) (te : Expr) : Option Ty :=
  match te with
  | .ident _ name =>
    if (ctx.program.structs.lookup name).isSome then some (.strct name)
    -- `error`, unless the package declares the name.
    else if name == "error" && (ctx.program.types.lookup name).isNone &&
        !ctx.program.names.contains name then some .error
    else basicTypeOf ctx te
  -- `[]T`: the subset takes slices of predeclared types.
  | .sliceType _ elem => (.slice ·) <$> elemTypeOf ctx elem
  | _ => none

/-- The types of struct fields, when each has a predeclared type and a name
that the output may use. -/
def fieldTys (ctx : Ctx) : List (String × Expr) → Option (List (String × Ty))
  | [] => some []
  | (f, te) :: fs => do
    let t ← basicTypeOf ctx te
    if nameOK f then return (f, t) :: (← fieldTys ctx fs) else none

/-- The fields of a struct type, with their types, when the type has a name
that the output may use, its fields have distinct names, and `fieldTys`
gives their types. -/
def structTys (ctx : Ctx) (name : String) : Option (List (String × Ty)) := do
  let fields ← ctx.program.structs.lookup name
  if nameOK name && (fields.map (·.1)).Nodup then fieldTys ctx fields else none

/-- Whether a value of type `t` holds an error: the type `error`, or a struct
with such a field. Without fuel the answer is yes, which refuses. -/
def holdsError (ctx : Ctx) : Nat → Ty → Bool
  | 0, _ => true
  | _ + 1, .error => true
  | n + 1, .strct name =>
    match structTys ctx name with
    | some tys => tys.any fun ft => holdsError ctx n ft.2
    | none => true
  | _ + 1, _ => false

/-- Whether `o` is `==` or `!=` on structs that hold an error. Go compares
two errors by identity (Go specification, "Comparison operators"), and the
values of the output do not keep it. -/
def errorEquality (ctx : Ctx) (o : BinOp) (t : Ty) : Bool :=
  match o, t with
  | .eq, .strct _ | .ne, .strct _ => holdsError ctx 64 t
  | _, _ => false

/-- The zero value of a type, as code. -/
def zeroCode : Ty → IR.Expr
  | .bool => .bool false
  | .string => .string ""
  | .int | .int64 | .untyped | .byte => .int 0
  -- The translator writes no zero value of a struct this way.
  | .strct _ => .none
  -- No declared variable has several values.
  | .pair .. => .none
  -- A slice is `nil`, which has no elements.
  | .slice t => .list [] t.lean
  -- An error is `nil`.
  | .error => .ext .errNil []

/-- The zero value of an element of a slice, as code: a struct with the zero
value of each field, or `zeroCode`. The output gives it for an index out of
range, which then panics, so the value is never used. -/
def elemZero (ctx : Ctx) : Ty → IR.Expr
  | .strct name =>
    match structTys ctx name with
    | some tys => .struct (tys.map fun (f, t) => (f, zeroCode t)) ⟨"", name⟩ []
    | none => .none
  | t => zeroCode t

/-! ### Expressions -/

mutual

/-- The code that makes an error the way `e` was made. -/
def errCode : tolean.Go.error → IR.Expr
  | none => .ext .errNil []
  | some (.sentinel s) => .ext .errorsNew [.string s]
  | some (.wrapped i) => .ext .errorf [errCode i]
  | some (.named n s) => .ext .errNamed [.string n, .string s]

/-- The code of a value: a literal. The translator writes it for constants,
which are never structs, and for the items of a counted loop. -/
def valueCode : Eval.Val → IR.Expr
  | .int n => .int n
  | .bool b => .bool b
  | .str s => .string s
  | .pair a b => .tuple [valueCode a, valueCode b]
  | .strct fs => .struct (valueCodeFields fs) ⟨"", ""⟩ []
  -- No constant and no item of a counted loop is a slice, so the translator
  -- writes no slice this way, and the element type `Int` is never printed.
  | .slice vs => .list (valueCodeList vs) .int
  -- No constant and no item of a counted loop is an error or a panic either.
  | .err e => errCode e
  | .fault p => .ext (.fault p) []

def valueCodeFields : List (String × Eval.Val) → List (String × IR.Expr)
  | [] => []
  | (f, v) :: fs => (f, valueCode v) :: valueCodeFields fs

def valueCodeList : List Eval.Val → List IR.Expr
  | [] => []
  | v :: vs => valueCode v :: valueCodeList vs

end

/-- The items of a counted loop from `lo` up to below `hi`. Two literal
bounds with at most 256 values give the list of the values, and other
bounds give `Go.upTo`, which the output evaluates. The limit keeps a written
list within Lean's compilation recursion depth. -/
def countedItems (lo hi : IR.Expr) : IR.Expr :=
  match lo, hi with
  | .int a, .int b =>
    if (b - a).toNat ≤ 256 then .list ((tolean.Go.upTo a b).map (valueCode ∘ .int)) .int
    else .ext .upTo [lo, hi]
  | _, _ => .ext .upTo [lo, hi]

/-- The type of a constant of the package whose declaration names the type
`type`, if any, and whose value is `v`. A constant without a type is untyped,
as an integer, string or boolean literal is. An integer must fit in `int64`,
because the output does not compute with exact constants. -/
def constType (ctx : Ctx) (type : Option Expr) (v : Eval.Val) : Option Ty :=
  let t? : Option Ty := match type, v with
    | none, .int _ => some .untyped
    | none, .bool _ => some .bool
    | none, .str _ => some .string
    | none, .pair .. | none, .strct _ | none, .slice _ | none, .err _ | none, .fault _ => none
    | some te, _ => resolveType ctx te
  match t?, v with
  | some t, .int n => if t.isInt && -2 ^ 63 ≤ n && n < 2 ^ 63 then some t else none
  | some .bool, .bool _ => some .bool
  | some .string, .str _ => some .string
  | _, _ => none

/-- `a op b` on integers, which wraps. -/
def arith (sp : Span) (op : tolean.IR.IntOp) (a : IR.Expr) (ta : Ty) (b : IR.Expr) (tb : Ty) :
    TM (IR.Expr × Ty) :=
  match ta.unify tb with
  | some t => if t.isInt then pure (.wrap64 (.intOp op a b), t) else reject sp "this operator needs integers"
  | none => reject sp "the operands do not have one integer type"

/-- The order of strings for an order of integers. -/
def strOrder : tolean.IR.Order → IR.ExprExt
  | .lt => .strLt
  | .le => .strLe
  | .gt => .strGt
  | .ge => .strGe

/-- `a < b` and the other orders, on integers, and on strings byte by byte. -/
def compare (sp : Span) (op : tolean.IR.Order) (a : IR.Expr) (ta : Ty) (b : IR.Expr) (tb : Ty) :
    TM (IR.Expr × Ty) :=
  if ta = .string ∧ tb = .string then pure (.ext (strOrder op) [a, b], .bool)
  else match ta.unify tb with
  | some t => if t.isNum then pure (.decide (.order op a b), .bool) else reject sp "the subset orders only integers and strings"
  | none => reject sp "the operands do not have one integer type"

/-! ### Division -/

/-- The divisor `b`, unless it is an integer literal other than zero, which
needs no test. -/
def tested : IR.Expr → List IR.Expr
  | .int n => if n = 0 then [.int n] else []
  | b => [b]

/-- The checks of `c`, in the order in which Go makes them: the divisors of
its divisions, and `Go.indexFault s i` for each index `s[i]`. A statement
that evaluates `c` panics in Go exactly when one of them fails, a divisor
when it is zero and an index when it is not `none`, and the first
that fails gives the panic. Go makes each check when it evaluates the
expression, so after the operands and in the order of evaluation. The
translator refuses a check that Go might not make: one in the right operand
of `&&` or `||`. -/
def divisors : IR.Expr → List IR.Expr
  | .division _ a b => divisors a ++ divisors b ++ tested b
  | .ext .byteAt args => divisorsList args ++ [.ext .indexFault args]
  | .ext .sliceAt args => divisorsList args ++ [.ext .sliceFault (args.take 2)]
  | .ext .sliceSet [base, index, value] =>
    divisors value ++ divisors base ++ divisors index ++ [.ext .sliceFault [base, index]]
  | .ext .sliceSetIndexFirst args => divisorsList args ++ [.ext .sliceFault (args.take 2)]
  | .ext .sliceFrom args => divisorsList args ++ [.ext .sliceFromFault args]
  | .not a => divisors a
  | .neg a => divisors a
  | .decide a => divisors a
  | .intOp _ a b => divisors a ++ divisors b
  | .order _ a b => divisors a ++ divisors b
  | .eq a b => divisors a ++ divisors b
  | .ne a b => divisors a ++ divisors b
  | .and a b => divisors a ++ divisors b
  | .or a b => divisors a ++ divisors b
  | .call _ args => divisorsList args
  | .ext _ args => divisorsList args
  | .tuple es => divisorsList es
  | .field a _ _ => divisors a
  | .struct fields _ _ => divisorsFields fields
  | .structUpdate base fields => divisors base ++ divisorsFields fields
  | .list items _ => divisorsList items
  | _ => []
where
  divisorsList : List IR.Expr → List IR.Expr
    | [] => []
    | e :: es => divisors e ++ divisorsList es
  divisorsFields : List (String × IR.Expr) → List IR.Expr
    | [] => []
    | (_, e) :: es => divisors e ++ divisorsFields es

/-- `decide (d = 0)`. -/
def isZero (d : IR.Expr) : IR.Expr := .decide (.eq d (.int 0))

/-- Some divisor of `ds` is zero, as a `Bool`. -/
def anyZero : List IR.Expr → IR.Expr
  | [] => .bool false
  | [d] => isZero d
  | d :: ds => .or (isZero d) (anyZero ds)

/-- The test before a statement whose expressions divide by `ds`: `d = 0` for
one divisor, and a `||` of `decide (d = 0)` for more. -/
def zeroTest : List IR.Expr → IR.Expr
  | [d] => .eq d (.int 0)
  | ds => anyZero ds

/-- Go's panic for a division by zero. -/
def panicCode : IR.Expr := .ext (.fault (some .divideByZero)) []

/-- The check is the test of an index, rather than a divisor. -/
def isIndexCheck : IR.Expr → Bool
  | .ext .indexFault _ => true
  | .ext .sliceFault _ => true
  | .ext .sliceFromFault _ => true
  | _ => false

/-- `c` is the counter list `Go.upTo a b`, which a loop reads as integers
rather than as a slice. The translation of an expression never gives one. -/
def isUpTo : IR.Expr → Bool
  | .ext .upTo _ => true
  | _ => false

/-- The test that the check `k` fails, and its panic. -/
def failTest (k : IR.Expr) : IR.Expr :=
  if isIndexCheck k then .ext .isFault [k] else .eq k (.int 0)

def failPanic : IR.Expr → IR.Expr
  | .ext .indexFault _ | .ext .sliceFault _ => .ext (.fault (some .indexOutOfRange)) []
  | .ext .sliceFromFault _ => .ext (.fault (some .sliceOutOfRange)) []
  | _ => panicCode

/-- The checks `ks` in order, before `body`: the first that fails throws its
panic, after the output evaluates `c`. -/
def checkChain (c : IR.Expr) : List IR.Expr → IR.Body → IR.Body
  | [], body => body
  | k :: ks, body => .ite (failTest k) (.throw (.ext .after [c, failPanic k])) (checkChain c ks body)

/-- `body`, after the checks of `c`, which `body` evaluates first. When a
check fails, the output evaluates `c` and throws Go's panic. `c` divides by
zero or reads an index out of range then without a panic, as Lean does, and
its value is unused. The output evaluates it so that the evaluator reaches the
same expressions as the interpreter, which panics only when it reaches the
check. A statement that only divides tests all its divisors at once, because
each gives the same panic. A statement that checks an index tests the checks
one by one, in Go's order, because their panics differ. A statement without
checks keeps `body` as it is. -/
def guarded (c : IR.Expr) (body : IR.Body) : IR.Body :=
  if (divisors c).isEmpty then body
  else if (divisors c).any isIndexCheck then checkChain c (divisors c) body
  else .ite (zeroTest (divisors c)) (.let "_" c (.throw panicCode)) body

/-- The code of an untyped constant is zero. Such a constant is a literal,
possibly negated, because the translator refuses an operator on two
constants. -/
def constZero : IR.Expr → Bool
  | .int 0 => true
  | .ext .wrap64 [.neg a] => constZero a
  | _ => false

/-- `a / b` and `a % b` on integers. A constant zero divisor is an error in
Go (Go specification, "Integer operators"), so the translator refuses it. -/
def divide (sp : Span) (op : tolean.IR.Division) (a : IR.Expr) (ta : Ty) (b : IR.Expr) (tb : Ty) :
    TM (IR.Expr × Ty) :=
  match ta.unify tb with
  | some t =>
    if !t.isInt then reject sp "this operator needs integers"
    else if tb = .untyped && constZero b then reject sp "division by the constant zero"
    else match op with
      | .tdiv => pure (.wrap64 (.division .tdiv a b), t)
      | .tmod => pure (.division .tmod a b, t)
  | none => reject sp "the operands do not have one integer type"

/-- In a comparison of two errors, the operand other than `nil`, when one
of them is `nil`. -/
def nilOther : IR.Expr → IR.Expr → Option IR.Expr
  | .ext .errNil [], b => some b
  | a, .ext .errNil [] => some a
  | _, _ => none

/-- A binary operator on translated operands. -/
def translateBinary (sp : Span) (o : BinOp) (a : IR.Expr) (ta : Ty) (b : IR.Expr) (tb : Ty) :
    TM (IR.Expr × Ty) :=
  match o with
  | .land =>
    if !(divisors b).isEmpty then reject sp "the right operand of && may not divide or index a string"
    else if ta = .bool ∧ tb = .bool then pure (.and a b, .bool) else reject sp "&& needs booleans"
  | .lor =>
    if !(divisors b).isEmpty then reject sp "the right operand of || may not divide or index a string"
    else if ta = .bool ∧ tb = .bool then pure (.or a b, .bool) else reject sp "|| needs booleans"
  | .quo => divide sp .tdiv a ta b tb
  | .rem => divide sp .tmod a ta b tb
  | .add =>
    if ta = .string ∧ tb = .string then pure (.append a b, .string) else arith sp .add a ta b tb
  | .sub => arith sp .sub a ta b tb
  | .mul => arith sp .mul a ta b tb
  | .lt => compare sp .lt a ta b tb
  | .le => compare sp .le a ta b tb
  | .gt => compare sp .gt a ta b tb
  | .ge => compare sp .ge a ta b tb
  | .eq =>
    match ta.unify tb with
    | some (.slice _) => reject sp "the subset does not compare slices"
    | some .error =>
      match nilOther a b with
      | some x => pure (.ext .isNil [x], .bool)
      | none => reject sp "the subset compares an error only with nil"
    | some (.strct _) =>
      pure (.decide (.eq (.ext .structOperand [a]) (.ext .structOperand [b])), .bool)
    | some _ => pure (.decide (.eq a b), .bool)
    | none => reject sp "the operands do not have one type"
  | .ne =>
    match ta.unify tb with
    | some (.slice _) => reject sp "the subset does not compare slices"
    | some .error =>
      match nilOther a b with
      | some x => pure (.not (.ext .isNil [x]), .bool)
      | none => reject sp "the subset compares an error only with nil"
    | some (.strct _) =>
      pure (.decide (.ne (.ext .structOperand [a]) (.ext .structOperand [b])), .bool)
    | some _ => pure (.decide (.ne a b), .bool)
    | none => reject sp "the operands do not have one type"

/-- The elements of a struct literal have no keys, or a key for each field
in `names`, in order. -/
def keysInOrder (elts : List Expr) (names : List String) : Bool :=
  !elts.any (Eval.keyName? · |>.isSome) || elts.map Eval.keyName? == names.map some

/-- The fields of a keyed struct literal whose keys `keys` name some of the
fields `tys`, in the order of the fields: the code of the element for a field
that a key names, and the zero code for each other field. Each element's
type must fit its field. -/
def fillKeyed : List (String × Ty) → List String → List (IR.Expr × Ty) →
    Option (List (String × IR.Expr))
  | [], [], [] => some []
  | (f, t) :: tys, [], [] => ((f, zeroCode t) :: ·) <$> fillKeyed tys [] []
  | (f, t) :: tys, k :: ks, c :: cs =>
    if k == f then
      if c.2.fits t then ((f, c.1) :: ·) <$> fillKeyed tys ks cs else none
    else ((f, zeroCode t) :: ·) <$> fillKeyed tys (k :: ks) (c :: cs)
  | _, _, _ => none

/-- The object of `c.f` needs parentheses unless it is a name. -/
def fieldWrap : IR.Expr → Bool
  | .var _ => false
  | _ => true

/-- A literal from 0 up to 2^20, a capacity that `make` can always allocate. -/
def smallLit (raw : String) : Bool :=
  match Eval.intLit? raw with
  | some k => decide (0 ≤ k ∧ k ≤ 1048576)
  | none => false

/-- The sizes of `make([]T, 0)` or `make([]T, 0, c)`: the length is the
literal `0`, and the capacity a small literal (`smallLit`). -/
def sizesOK : List Expr → Bool
  | [.lit _ .int raw] => Eval.intLit? raw == some 0
  | [.lit _ .int raw, .lit _ .int rc] => Eval.intLit? raw == some 0 && smallLit rc
  | _ => false

/-- The arguments fit the parameters, one for one. -/
def argsFit (codes : List (IR.Expr × Ty)) (params : List Ty) : Bool :=
  codes.length == params.length && (codes.zip params).all fun (c, p) => c.2.fits p

mutual

/-- The code of an expression, and its type. -/
def translateExpr (ctx : Ctx) (env : Env) : Nat → Expr → TM (IR.Expr × Ty)
  | 0, e => reject e.span "the expression is nested too deeply"
  | fuel + 1, e =>
    match e with
    | .ident sp name =>
      match env.lookup name with
      | some l => pure (.var name, l.type)
      | none =>
        -- A constant of the package, or a variable that nothing changes, is
        -- its value.
        match ctx.program.consts.lookup name with
        | some (te, v) =>
          match constType ctx te v with
          | some t => pure (valueCode v, t)
          | none => reject sp s!"the package-level '{name}' has a type outside the subset"
        | none =>
        match Eval.predeclared ctx.program name with
        | some (.bool b) => pure (.bool b, .bool)
        | some (.err none) => pure (.ext .errNil [], .error)
        | _ => reject sp s!"unknown name '{name}'"
    | .lit sp .int raw =>
      match Eval.intLit? raw with
      | some n => if n < 2 ^ 63 then pure (.int n, .untyped) else reject sp "the literal does not fit in int64"
      | none => reject sp "this integer literal is not supported"
    | .lit sp .string raw =>
      match Eval.stringLit? raw with
      | some s => pure (.string s, .string)
      | none => reject sp "this string literal has an escape that the subset leaves out"
    | .paren _ inner => translateExpr ctx env fuel inner
    | .unary sp op a => do
      let (c, t) ← translateExpr ctx env fuel a
      match op with
      | "-" => if t.isInt then pure (.wrap64 (.neg c), t) else reject sp "- needs an integer"
      | "!" => if t = .bool then pure (.not c, .bool) else reject sp "! needs a boolean"
      | _ => reject sp s!"the operator '{op}' is not supported"
    | .binary sp op l r => do
      let some o := BinOp.ofString? op | reject sp s!"the operator '{op}' is not supported"
      let (a, ta) ← translateExpr ctx env fuel l
      let (b, tb) ← translateExpr ctx env fuel r
      if errorEquality ctx o ta then
        reject sp "Go compares the errors inside these structs by identity, which the output does not keep"
      else translateBinary sp o a ta b tb
    -- `s[i]` on a string, a byte, or on a slice, an element, after a test of
    -- the index.
    | .index sp s i => do
      let (cs, ts) ← translateExpr ctx env fuel s
      let (ci, ti) ← translateExpr ctx env fuel i
      match ts with
      | .string =>
        unless ti.isNum do reject sp "an index must be an integer"
        pure (.ext .byteAt [cs, ci], .byte)
      | .slice t =>
        unless ti.isNum do reject sp "an index must be an integer"
        pure (.ext .sliceAt [cs, ci, elemZero ctx t], t)
      | _ => reject sp "the subset indexes only strings and slices"
    -- `xs[a:]` and `xs[:]` on a slice, after a test of the bound. The result
    -- shares the array of `xs`, so `Owned.check` keeps both from changing.
    | .sliceExpr sp s lo none => do
      let (cs, ts) ← translateExpr ctx env fuel s
      let (ci, ti) ← match lo with
        | some a => translateExpr ctx env fuel a
        | none => pure (.int 0, .int)
      match ts with
      | .slice t =>
        unless ti.isNum do reject sp "a slice bound must be an integer"
        pure (.ext .sliceFrom [cs, ci], .slice t)
      | _ => reject sp "the subset slices only slices, with no high bound"
    | .call sp (.ident _ f) args false => do
      if env.has f then reject sp s!"'{f}' is a local, not a function"
      match Eval.builtin ctx.program f with
      | some b =>
        -- `append(s, a, b, …)`: the list of `s`, then the others.
        if b = .append then
          match args with
          | a :: es => do
          let (ca, ta) ← translateExpr ctx env fuel a
          let .slice t := ta | reject sp "append needs a slice"
          let codes ← translateArgs ctx env fuel es
          unless codes.all (·.2.fits t) do reject sp "the elements do not fit the slice"
          pure (.ext .sliceAppend [ca, .list (codes.map (·.1)) t.lean], .slice t)
          | [] => reject sp "append needs a slice"
        -- `make([]T, 0)` and `make([]T, 0, c)` with a small literal
        -- capacity: an empty slice. Go panics on a length or a capacity out
        -- of range, which these sizes rule out.
        else if b = .make then
          match args with
          | .sliceType _ te :: sizes => do
          let some t := basicTypeOf ctx te | reject sp "the subset makes slices only of predeclared types"
          unless sizesOK sizes do reject sp "the subset makes only empty slices, with a literal capacity"
          pure (.list [] t.lean, .slice t)
          | _ => reject sp "make needs a slice type"
        else
        match args with
        | [a] => do
          let (c, t) ← translateExpr ctx env fuel a
          match b with
          | .len =>
            match t with
            | .string => pure (.ext .byteLen [c], .int)
            | .slice _ => pure (.ext .sliceLen [c], .int)
            | _ => reject sp "the subset takes len only of a string or a slice"
          | .toInt => if t.isNum then pure (c, .int) else reject sp "the subset converts only integers"
          | .toInt64 => if t.isNum then pure (c, .int64) else reject sp "the subset converts only integers"
          | .convert u =>
            match basicType u with
            | some .int => if t.isNum then pure (c, .int) else reject sp "the subset converts only integers to an integer type"
            | some .int64 => if t.isNum then pure (c, .int64) else reject sp "the subset converts only integers to an integer type"
            | some .bool => if t = .bool then pure (c, .bool) else reject sp "the subset converts only a bool to a bool type"
            | some .string =>
              if t = .string then pure (.ext .asString [c], .string)
              else reject sp "the subset converts only a string to a string type"
            | _ => reject sp s!"the subset leaves out conversions to '{f}'"
          | .append | .make => reject sp s!"the subset leaves out this call of '{f}'"
        | _ => reject sp s!"'{f}' takes one argument"
      | none => do
        let some sig := ctx.known.find? (·.name == f) | reject sp s!"'{f}' is not a pure function translated before this one"
        if sig.panics then
          reject sp s!"'{f}' can panic, so a call of it must stand alone after :=, =, var or return"
        let codes ← translateArgs ctx env fuel (Eval.stateArgs ctx.program f args)
        unless argsFit codes sig.params do reject sp "the arguments do not fit the parameters"
        pure (.call ⟨"", f⟩ (codes.map (·.1)), sig.result)
    -- `errors.New(s)`.
    | .call sp (.selector _ (.ident _ "errors") "New") [a] false =>
      if env.has "errors" || !ctx.program.imports.contains "errors" then
        reject sp "errors.New needs the package errors"
      else do
        let (c, t) ← translateExpr ctx env fuel a
        match t with
        | .string => pure (.ext .errorsNew [c], .error)
        | _ => reject sp "errors.New needs a string"
    -- `fmt.Errorf("%w…", e)`: an error that wraps `e`.
    | .call sp (.selector _ (.ident _ "fmt") "Errorf") [f, a] false =>
      if env.has "fmt" || !ctx.program.imports.contains "fmt" || !Eval.errorfFormat f then
        reject sp "the subset takes fmt.Errorf only from the package fmt, with a literal format that starts with %w and has no other verb"
      else do
        let (c, t) ← translateExpr ctx env fuel a
        match t with
        | .error => pure (.ext .errorf [c], .error)
        | _ => reject sp "%w needs an error"
    -- `x.M(a, …)`: the method `M` of the struct type of `x`, as a call of
    -- its function `T.M` with `x` first.
    | .call sp (.selector _ x m) args false =>
      if Eval.pkgName x then reject sp "the subset calls only errors.New and fmt.Errorf of a package"
      else do
        let codes ← translateArgs ctx env fuel (x :: args)
        let some (_, .strct t) := codes.head? | reject sp "the subset calls methods only on structs"
        let f := Eval.methodName t m
        unless ctx.program.methods.lookup m == some f do
          reject sp s!"'{m}' is not the only method of that name, on '{t}'"
        let some sig := ctx.known.find? (·.name == f) | reject sp s!"'{f}' is not a pure method translated before this function"
        if sig.panics then
          reject sp s!"'{f}' can panic, and the subset leaves out calls of methods that can panic"
        if ctx.program.stateful.contains f || ctx.program.writers.contains f then
          reject sp s!"'{f}' uses a package-level variable that changes, and the subset leaves out calls of such methods"
        unless argsFit codes sig.params do reject sp "the arguments do not fit the parameters"
        pure (.call ⟨"", f⟩ (codes.map (·.1)), sig.result)
    -- `x.f`: a field of a struct.
    | .selector sp x f => do
      let (c, t) ← translateExpr ctx env fuel x
      let .strct name := t | reject sp "the subset selects only fields of structs"
      let some tys := structTys ctx name | reject sp s!"the struct '{name}' has a field outside the subset"
      let some ft := tys.lookup f | reject sp s!"'{name}' has no field '{f}'"
      pure (.field c (fieldWrap c) f, ft)
    -- `S{…}`: a struct literal with no elements, with every field in order,
    -- or with a key for every field in order.
    | .composite sp (some (.ident _ name)) elts => do
      let some tys := structTys ctx name | reject sp s!"'{name}' is not a struct type of the subset"
      let ref : DeclRef := ⟨"", name⟩
      if elts.isEmpty then pure (.struct (tys.map fun (f, t) => (f, zeroCode t)) ref [], .strct name)
      else if elts.any (Eval.keyName? · |>.isSome) && !keysInOrder elts (tys.map (·.1)) then do
        -- Keys that leave out fields: the others get their zero values.
        let some keys := elts.mapM Eval.keyName?
          | reject sp "a struct literal must key all its elements or none"
        let codes ← translateArgs ctx env fuel (elts.map Eval.elemValue)
        let some fl := fillKeyed tys keys codes
          | reject sp "a keyed struct literal must name fields once, in the order of the fields, with values that fit"
        pure (.struct fl ref [], .strct name)
      else
        unless keysInOrder elts (tys.map (·.1)) do
          reject sp "a keyed struct literal must name every field once, in order"
        let codes ← translateArgs ctx env fuel (elts.map Eval.elemValue)
        unless argsFit codes (tys.map (·.2)) do reject sp "the elements do not fit the fields"
        pure (.struct ((tys.map (·.1)).zip (codes.map (·.1))) ref [], .strct name)
    -- `[]T{a, b, …}`: a slice of elements of a predeclared type or a struct
    -- type, without keys.
    | .composite sp (some (.sliceType _ te)) elts => do
      let some t := elemTypeOf ctx te | reject sp "the subset takes slices only of predeclared types and structs"
      if elts.any Eval.isKeyed then
        -- With keys, each element at its index and zeros in the gaps.
        let some ps := Eval.slicePositions 0 elts
          | reject sp "the keys of a slice literal must be integer literals that grow, up to 2^20"
        if t matches .strct _ | .slice _ then reject sp "the subset fills the gaps of a keyed slice literal only with zeros of predeclared types"
        let codes ← translateArgs ctx env fuel (elts.map Eval.elemValue)
        unless codes.all (·.2.fits t) do reject sp "the elements do not fit the element type"
        pure (.list (Eval.placeAt (zeroCode t) 0 ps (codes.map (·.1))) t.lean, .slice t)
      else
      let codes ← translateArgs ctx env fuel elts
      unless codes.all (·.2.fits t) do reject sp "the elements do not fit the element type"
      pure (.list (codes.map (·.1)) t.lean, .slice t)
    | e => reject e.span "this expression is not supported"

def translateArgs (ctx : Ctx) (env : Env) : Nat → List Expr → TM (List (IR.Expr × Ty))
  | _, [] => pure []
  | 0, e :: _ => reject e.span "the expression is nested too deeply"
  | fuel + 1, e :: es => do
    return (← translateExpr ctx env fuel e) :: (← translateArgs ctx env fuel es)

end

/-! ### Statements -/

/-- `e` is a conversion of an element that does not change its type. gc drops
it, and checks the element later than a conversion that computes a value. -/
def keepsType (ctx : Ctx) (env : Env) : Expr → Bool
  | .paren _ e => keepsType ctx env e
  | .call sp (.ident fsp f) [a] dots =>
    (match Eval.builtin ctx.program f with
      | some .toInt | some .toInt64 | some (.convert _) => true
      | _ => false) &&
    match translateExpr ctx env exprFuel (.call sp (.ident fsp f) [a] dots), translateExpr ctx env exprFuel a with
    | .ok (_, t), .ok (_, u) => t == u && (reads a || keepsType ctx env a)
    | _, _ => true
  | _ => false
where
  reads : Expr → Bool
    | .paren _ e | .selector _ e _ => reads e
    | .index .. => true
    | _ => false

/-- At most one of the codes has a check that can panic. Go fixes the order
of calls only (Go specification, "Order of evaluation"), and gc may test a
later value's divisor before an earlier value's index, so the subset leaves
out two values that may panic. -/
def checkedOnce (codes : List IR.Expr) : Bool :=
  (codes.filter fun c => !(divisors c).isEmpty).length ≤ 1

/-- Source forms whose index-value computations gc can leave until after
the assignment's right side. `safeExpr` leaves names, literals and nested
index operands alone. Other forms may need a temporary first, including
conversions that `translateExpr` erases. This intentionally keeps the source
expression rather than trying to recover this distinction from the IR. -/
def deferredIndex : Expr → Bool
  | .ident _ _ | .lit _ _ _ => true
  | .paren _ e => deferredIndex e
  | .index _ base index => deferredIndex base && (deferredIndex index || unchecked index)
  | _ => false
where
  /-- An index value that gc can compute early, because it cannot panic. A
  function that can panic is refused in an expression. -/
  unchecked : Expr → Bool
    | .ident _ _ | .lit _ _ _ => true
    | .paren _ e | .unary _ _ e | .selector _ e _ | .keyValue _ _ e => unchecked e
    | .binary _ op a b => !["/", "%", "<<", ">>"].contains op && unchecked a && unchecked b
    | .composite _ (some (.ident _ _)) es => uncheckedAll es
    | .call _ (.ident _ _) args false => uncheckedAll args
    | _ => false
  uncheckedAll : List Expr → Bool
    | [] => true
    | e :: es => unchecked e && uncheckedAll es

/-! ### The order of the checks

Go fixes the order of calls and binary logical operations (Go specification,
"Order of evaluation"). gc evaluates these operations, and `len` and
`append`, before its other operands, so the checks in their operands come
first: in `s[1][len(s[3])]` gc tests the index `3` before the index `1`. The
interpreter and the output test the checks left to right. They agree with gc
when these hoisted checks precede every ordinary check in each scope.
Selecting a field of a direct literal also materializes its fields, and so
does indexing a slice literal. The same analysis checks that order separately because later calls can still
precede those materialization checks. -/

/-- Combines what two parts hold: a check inside a call, `len`, `append` or
binary logical operation or a struct-comparison operand, and an ordinary
check outside them. An ordinary check before a later hoisted one gives
`none`; a hoisted prefix is already in order. -/
def orderJoin : Option (Bool × Bool) → Option (Bool × Bool) → Option (Bool × Bool)
  | some (h₁, p₁), some (h₂, p₂) =>
    if p₁ && h₂ then none else some (h₁ || h₂, p₁ || p₂)
  | _, _ => none

/-- The operands of an operation that gc evaluates in lexical order first. -/
def orderHoist : Option (Bool × Bool) → Option (Bool × Bool)
  | some (h, p) => some (h || p, false)
  | none => none

/-- A comparison with `c` is known not to call gc's runtime: `c` is not a
string, or it is `""`, which gc compares by length. -/
def notString : IR.Expr → Bool
  | .string "" => true
  | .field (.ext .sliceAt [_, _, .struct fields _ _]) _ name =>
    match fields.lookup name with
    | some (.int _) | some (.bool _) => true
    | _ => false
  | .int _ | .bool _ | .intOp _ _ _ | .division _ _ _ | .neg _ | .not _ | .decide _ => true
  | .and _ _ | .or _ _ | .order _ _ _ => true
  | .ext .byteLen _ | .ext .sliceLen _ | .ext .byteAt _ | .ext .structOperand _ => true
  | .ext .strLt _ | .ext .strLe _ | .ext .strGt _ | .ext .strGe _ => true
  | .ext .sliceAt [_, _, .int _] | .ext .sliceAt [_, _, .bool _] => true
  | _ => false

/-- What holds an expression, where that changes the order of its checks. -/
inductive OrderPlace where
  | operand
  /-- A concatenation, or `==` or `!=` on strings: gc computes a concatenation
  there as a part of it. -/
  | text
  /-- A call: gc evaluates a struct literal there early. -/
  | argument

/-- Whether `c` holds hoisted and ordinary checks, after refusing an ordinary
check before a later hoisted one. With `composites`, selected direct literals
also hoist their fields, and slice literals their items. With `structs`, so do
the operands of a struct comparison that are not literals; literal operands
always do. With `strings`, so do a concatenation and a comparison of strings,
which gc computes with a call of its runtime. Every pass must succeed: materialization must not
hide ordinary checks from a later lexical operation. The existing typed
struct nodes supply this context without another IR marker.
Unsupported IR forms give `none`. In particular, Go has no conditional
expression; shared IR conditionals and other short-circuit forms must not
silently count as check-free if a future translation starts emitting them.
`place` says what holds `c`. -/
def orderScopeAt (composites structs strings : Bool) (c : IR.Expr)
    (place : OrderPlace := .operand) : Option (Bool × Bool) :=
  match c with
  | .ext .append [a, b] =>
    let c := orderJoin (orderScopeAt composites structs strings a .text)
      (orderScopeAt composites structs strings b .text)
    if strings && !(place matches .text) then orderHoist c else c
  | .ext .strLt args => if strings then orderHoist (orderList args) else orderList args
  | .ext .strLe args => if strings then orderHoist (orderList args) else orderList args
  | .ext .strGt args => if strings then orderHoist (orderList args) else orderList args
  | .ext .strGe args => if strings then orderHoist (orderList args) else orderList args
  | .ext .structOperand [.struct fields _ _] => orderHoist (orderFields fields)
  | .ext .structOperand args => if structs then orderHoist (orderList args) else orderList args
  | .call _ args => orderHoist (orderArguments args)
  | .ext .byteLen args => orderHoist (orderList args)
  | .ext .sliceLen args => orderHoist (orderList args)
  -- `append(xs, a, b)` holds `[a, b]`, but gc orders `a` and `b` as arguments.
  | .ext .sliceAppend [xs, .list items _] =>
    let args := orderArguments items
    orderHoist (orderJoin (orderScopeAt composites structs strings xs)
      (if composites then orderHoist args else args))
  | .ext .sliceAppend args => orderHoist (orderList args)
  | .ext .errorsNew args => orderHoist (orderList args)
  | .ext .errorf args => orderHoist (orderList args)
  | .ext .byteAt args => orderJoin (orderList args) (some (false, true))
  | .ext .sliceAt args => orderJoin (orderList args) (some (false, true))
  | .ext .sliceSet args => orderJoin (orderList args) (some (false, true))
  | .ext .sliceSetIndexFirst args => orderJoin (orderList args) (some (false, true))
  -- gc tests a bound before the string operations too. `slicesFirst` orders it.
  | .ext .sliceFrom args =>
    let c := orderJoin (orderList args) (some (false, true))
    if strings then orderHoist c else c
  | .division _ a b =>
    orderJoin (orderJoin (orderScopeAt composites structs strings a) (orderScopeAt composites structs strings b)) (some (false, !(tested b).isEmpty))
  | .not a => orderScopeAt composites structs strings a
  | .neg a => orderScopeAt composites structs strings a
  | .decide a => orderScopeAt composites structs strings a
  | .intOp _ a b => orderJoin (orderScopeAt composites structs strings a) (orderScopeAt composites structs strings b)
  | .order _ a b => orderJoin (orderScopeAt composites structs strings a) (orderScopeAt composites structs strings b)
  | .eq a b =>
    if strings && !notString a && !notString b then orderHoist
      (orderJoin (orderScopeAt composites structs strings a .text)
        (orderScopeAt composites structs strings b .text))
    else orderJoin (orderScopeAt composites structs strings a) (orderScopeAt composites structs strings b)
  | .ne a b =>
    if strings && !notString a && !notString b then orderHoist
      (orderJoin (orderScopeAt composites structs strings a .text)
        (orderScopeAt composites structs strings b .text))
    else orderJoin (orderScopeAt composites structs strings a) (orderScopeAt composites structs strings b)
  | .and a b => orderHoist (orderNext (orderScopeAt composites structs strings a) (orderScopeAt composites structs strings b))
  | .or a b => orderHoist (orderNext (orderScopeAt composites structs strings a) (orderScopeAt composites structs strings b))
  | .ext _ args => orderList args
  | .tuple es => orderItems es
  | .field (.struct fields _ _) _ _ =>
    if composites then orderHoist (orderFields fields) else orderFields fields
  | .field a _ _ => orderScopeAt composites structs strings a
  | .struct fields _ _ =>
    if composites && place matches .argument then orderHoist (orderFields fields) else orderFields fields
  | .structUpdate base fields => orderJoin (orderScopeAt composites structs strings base) (orderFields fields)
  | .list items _ => if composites then orderHoist (orderItems items) else orderItems items
  | .int _ | .none | .bool _ | .string _ | .var _ | .const _ => some (false, false)
  | _ => none
where
  -- A string operation cannot pass the check of an earlier field, element,
  -- result or operand of `&&`. The other passes compare the parts.
  orderNext (a b : Option (Bool × Bool)) : Option (Bool × Bool) :=
    if strings then a.bind fun (h₁, p₁) => b.map fun (h₂, p₂) => (h₁ || h₂, p₁ || p₂)
    else orderJoin a b
  orderItems : List IR.Expr → Option (Bool × Bool)
    | [] => some (false, false)
    | e :: es => orderNext (orderScopeAt composites structs strings e) (orderItems es)
  orderArguments : List IR.Expr → Option (Bool × Bool)
    | [] => some (false, false)
    | e :: es => orderJoin (orderScopeAt composites structs strings e .argument) (orderArguments es)
  orderList : List IR.Expr → Option (Bool × Bool)
    | [] => some (false, false)
    | e :: es => orderJoin (orderScopeAt composites structs strings e) (orderList es)
  orderFields : List (String × IR.Expr) → Option (Bool × Bool)
    | [] => some (false, false)
    | (_, e) :: es => orderNext (orderScopeAt composites structs strings e) (orderFields es)

/-- The lexical-operation checks, before composite materialization. -/
def orderScope := orderScopeAt false true false

/-- `orderScope`, with the operands of a struct comparison such as `ps[i]`
counted as ordinary. gc evaluates calls, logical operations and literals before
them, and them before the other checks. -/
def orderCalls := orderScopeAt false false false

/-- The check is the low bound of `xs[a:]`. -/
def isSliceFromCheck : IR.Expr → Bool
  | .ext .sliceFromFault _ => true
  | _ => false

/-- The checks of each outermost `xs[a:]` of `c`, in order: those of `xs` and
`a`, then the test of the bound. -/
def sliceChecks : IR.Expr → List IR.Expr
  | .ext .sliceFrom args => divisors (.ext .sliceFrom args)
  | .ext _ args => sliceChecksList args
  | .call _ args => sliceChecksList args
  | .division _ a b => sliceChecks a ++ sliceChecks b
  | .intOp _ a b => sliceChecks a ++ sliceChecks b
  | .order _ a b => sliceChecks a ++ sliceChecks b
  | .eq a b => sliceChecks a ++ sliceChecks b
  | .ne a b => sliceChecks a ++ sliceChecks b
  | .and a b => sliceChecks a ++ sliceChecks b
  | .or a b => sliceChecks a ++ sliceChecks b
  | .not a => sliceChecks a
  | .neg a => sliceChecks a
  | .decide a => sliceChecks a
  | .field a _ _ => sliceChecks a
  | .tuple es => sliceChecksList es
  | .list items _ => sliceChecksList items
  | .struct fields _ _ => sliceChecksFields fields
  | .structUpdate base fields => sliceChecks base ++ sliceChecksFields fields
  | _ => []
where
  sliceChecksList : List IR.Expr → List IR.Expr
    | [] => []
    | e :: es => sliceChecks e ++ sliceChecksList es
  sliceChecksFields : List (String × IR.Expr) → List IR.Expr
    | [] => []
    | (_, e) :: es => sliceChecks e ++ sliceChecksFields es

/-- gc evaluates each `xs[a:]` of an expression, with the checks that its
value needs, before the other checks: `s[3] + t[2:][0]` panics with
`slice bounds out of range [2:1]` on go1.26, where the interpreter tests
`s[3]` first. Its order is the interpreter's when the checks of the slices
come first in the checks of `c`. A slice inside the argument of a call,
`len` or `append` with a check outside them, or the reverse, mixes the two
kinds that `orderScope` tells apart, so `orderKnown` refuses it. -/
def slicesFirst (c : IR.Expr) : Bool :=
  let ds := divisors c
  let ss := sliceChecks c
  !ds.any isSliceFromCheck ||
    (decide (ds.take ss.length = ss) &&
      (ds.drop ss.length).all (!isSliceFromCheck ·))

/-- The base of `xs[a:]` and its bound do not both have a check other than
the bound of an inner slice. gc may test such a check of the bound before
one of the base: with `x = 0` and `ss` empty, `len(ss[:][3][1/x:])` panics
with a division by zero, where the interpreter tests `[3]` first. -/
def baseBoundApart : List IR.Expr → Bool
  | base :: bounds =>
    (divisors base).all isSliceFromCheck ||
      (divisors (.tuple bounds)).all isSliceFromCheck
  | [] => true

/-- `slicesFirst` holds inside each `xs[a:]` of `c` too: gc evaluates the
base and the bound of a slice as it evaluates a statement, so an inner slice
in them comes before their other checks. With `x = 0`,
`len(xs[1/x + xs[2:][0]:])` panics with `slice bounds out of range`, not with
a division by zero (#394). -/
def slicesNested : IR.Expr → Bool
  | .ext .sliceFrom args =>
    slicesFirst (.tuple args) && baseBoundApart args && slicesNestedList args
  | .ext _ args => slicesNestedList args
  | .call _ args => slicesNestedList args
  | .division _ a b => slicesNested a && slicesNested b
  | .intOp _ a b => slicesNested a && slicesNested b
  | .order _ a b => slicesNested a && slicesNested b
  | .eq a b => slicesNested a && slicesNested b
  | .ne a b => slicesNested a && slicesNested b
  | .and a b => slicesNested a && slicesNested b
  | .or a b => slicesNested a && slicesNested b
  | .not a => slicesNested a
  | .neg a => slicesNested a
  | .decide a => slicesNested a
  | .field a _ _ => slicesNested a
  | .tuple es => slicesNestedList es
  | .list items _ => slicesNestedList items
  | .struct fields _ _ => slicesNestedFields fields
  | .structUpdate base fields => slicesNested base && slicesNestedFields fields
  | _ => true
where
  slicesNestedList : List IR.Expr → Bool
    | [] => true
    | e :: es => slicesNested e && slicesNestedList es
  slicesNestedFields : List (String × IR.Expr) → Bool
    | [] => true
    | (_, e) :: es => slicesNested e && slicesNestedFields es

/-- Every pass finds a known order for the checks of `c`, or `c` has no index
check, so any order gives the same panic. -/
def passesKnown (c : IR.Expr) : Bool :=
  !(divisors c).any isIndexCheck ||
    ((orderScope c).isSome && (orderScopeAt true true false c).isSome &&
      (orderCalls c).isSome && (orderScopeAt true false false c).isSome &&
      (orderScopeAt false true true c).isSome && (orderScopeAt false false true c).isSome)

/-- gc tests the checks of `c` in the order of the interpreter, or the order
does not matter. -/
def orderKnown (c : IR.Expr) : Bool :=
  slicesFirst c && slicesNested c && passesKnown c

/-- `e`, translated to `c`, is not an `append` that reads an element or a field
with a check before a value with a check that gc computes. gc computes `ys[j]+1` in
`append(xs, ys[i], ys[j]+1)` first, and reads `ys[i]` when it stores it. -/
def appendKnown (e : Expr) (c : IR.Expr) : Bool :=
  match e, c with
  | .call _ _ (_ :: es) _, .ext .sliceAppend [_, .list items _] =>
    let checked := (es.zip items).filter fun x => !(divisors x.2).isEmpty
    ((checked.dropWhile (!Eval.isRead ·.1)).drop 1).all (Eval.isPlainRead ·.1)
  | .call _ _ _ _, _ => true
  | _, .ext .sliceAppend _ => false
  | _, _ => true

/-- The expression of a statement, when gc tests its checks in the
interpreter's order. -/
def translateStmtExpr (ctx : Ctx) (env : Env) (e : Expr) : TM (IR.Expr × Ty) := do
  let r ← translateExpr ctx env exprFuel e
  unless orderKnown r.1 && appendKnown e r.1 do
    reject e.span "gc may test checks inside a call, len, &&, ||, a struct comparison or a selected struct literal, or the bound of xs[a:], before the other checks"
  pure r

theorem translateStmtExpr_ok {ctx : Ctx} {env : Env} {e : Expr} {r : IR.Expr × Ty}
    (h : translateStmtExpr ctx env e = .ok r) : translateExpr ctx env exprFuel e = .ok r := by
  unfold translateStmtExpr at h
  cases hr : translateExpr ctx env exprFuel e with
  | error => simp [hr, bind, Except.bind] at h
  | ok r' =>
    simp only [hr, bind, Except.bind] at h
    split at h <;> simp_all [reject, throw, throwThe, MonadExceptOf.throw, pure, Except.pure]

/-- The arguments of a call bound by a statement, when gc tests their checks
in the interpreter's order. -/
def translateTopArgs (ctx : Ctx) (env : Env) (sp : Span) (es : List Expr) (call : Bool := false) :
    TM (List (IR.Expr × Ty)) := do
  let codes ← translateArgs ctx env exprFuel es
  -- The passes order the arguments of a call by its node, not by a tuple.
  unless orderKnown (.tuple (codes.map (·.1))) &&
      (!call || passesKnown (.call ⟨"", ""⟩ (codes.map (·.1)))) do
    reject sp "gc may test checks inside a call, len, &&, ||, a struct comparison or a selected struct literal, or the bound of xs[a:], before the other checks"
  pure codes

theorem translateTopArgs_ok {ctx : Ctx} {env : Env} {sp : Span} {es : List Expr} {call : Bool}
    {r : List (IR.Expr × Ty)}
    (h : translateTopArgs ctx env sp es call = .ok r) : translateArgs ctx env exprFuel es = .ok r := by
  unfold translateTopArgs at h
  cases hr : translateArgs ctx env exprFuel es with
  | error => simp [hr, bind, Except.bind] at h
  | ok r' =>
    simp only [hr, bind, Except.bind] at h
    split at h <;> simp_all [reject, throw, throwThe, MonadExceptOf.throw, pure, Except.pure]

/-- Every check of `c` is inside a call, `len`, `append`, `&&` or `||`. gc
runs these in lexical order, and before the other checks. -/
def allHoisted (c : IR.Expr) : Bool :=
  match orderCalls c with
  | some (_, ordinary) => !ordinary
  | none => false

/-- The index value and the value of `x[i] = e`, when the index comes first.
An index whose checks are all hoisted comes before any right side, also
before a slice bound in it. -/
def translateIndexFirst (ctx : Ctx) (env : Env) (sp : Span) (es : List Expr) :
    TM (List (IR.Expr × Ty)) := do
  let codes ← translateArgs ctx env exprFuel es
  unless orderKnown (.tuple (codes.map (·.1))) || (codes.all (orderKnown ·.1) &&
      (codes.head?.all (allHoisted ·.1))) do
    reject sp "gc may test checks of the assigned value before the checks of the index"
  pure codes

theorem translateIndexFirst_ok {ctx : Ctx} {env : Env} {sp : Span} {es : List Expr}
    {r : List (IR.Expr × Ty)}
    (h : translateIndexFirst ctx env sp es = .ok r) : translateArgs ctx env exprFuel es = .ok r := by
  unfold translateIndexFirst at h
  cases hr : translateArgs ctx env exprFuel es with
  | error => simp [hr, bind, Except.bind] at h
  | ok r' =>
    simp only [hr, bind, Except.bind] at h
    split at h <;> simp_all [reject, throw, throwThe, MonadExceptOf.throw, pure, Except.pure]

/-- The values on the right of `a, b := …` or `a, b = …`, as one tuple, and
their types: a call with several results, or several expressions. -/
def translateValues (ctx : Ctx) (env : Env) (sp : Span) : List Expr → TM (IR.Expr × List Ty)
  | [e] => do
    let (c, t) ← translateStmtExpr ctx env e
    pure (c, t.parts)
  | es => do
    let codes ← translateTopArgs ctx env sp es
    unless checkedOnce (codes.map (·.1)) do
      reject sp "at most one value may divide or index"
    pure (IR.Expr.tuple (codes.map (·.1)), codes.map (·.2))

/-- A statement that binds a call of a function that can panic: `return`,
`x := …`, `x = …`, `var x T = …`, or `a, b := …` or `a, b = …` with the
operator `op` and the names on the left. -/
inductive BindForm where
  | ret
  | define (x : String)
  | assign (x : String)
  | var (x : String) (type : Expr)
  | tuple (op : String) (names : List String)

/-- `e` is a call `f(args)` of a function `f` that can panic: `f`, the
arguments and the signature of `f`. -/
def panicCallee? (ctx : Ctx) (env : Env) : Expr → Option (String × List Expr × FnSig)
  | .call _ (.ident _ f) args false =>
    if env.has f || (Eval.builtin ctx.program f).isSome then none
    else match ctx.known.find? (·.name == f) with
      | some sig => if sig.panics then some (f, Eval.stateArgs ctx.program f args, sig) else none
      | none => none
  | _ => none

/-- `st` is a call of a function `f` that can panic, `f(args)`, in a form of
`BindForm`: the form, its span, `f`, the arguments and the signature of `f`. -/
def bindCall? (ctx : Ctx) (env : Env) (st : Stmt) :
    Option (BindForm × Span × String × List Expr × FnSig) :=
  match st with
  | .ret sp [e] => (panicCallee? ctx env e).map fun (f, args, sig) => (.ret, sp, f, args, sig)
  | .assign sp ":=" [.ident _ x] [e] =>
    (panicCallee? ctx env e).map fun (f, args, sig) => (.define x, sp, f, args, sig)
  | .assign sp "=" [.ident _ x] [e] =>
    (panicCallee? ctx env e).map fun (f, args, sig) => (.assign x, sp, f, args, sig)
  | .decl sp (.mk _ "var" [.value _ [x] (some te) [e]]) =>
    (panicCallee? ctx env e).map fun (f, args, sig) => (.var x te, sp, f, args, sig)
  | .assign sp op (l₁ :: l₂ :: ls) [e] =>
    (Eval.lhsNames (l₁ :: l₂ :: ls)).bind fun names =>
      (panicCallee? ctx env e).map fun (f, args, sig) => (.tuple op names, sp, f, args, sig)
  | _ => none

/-- The name that `return f(…)` binds the value of the call to. The body
after the bind only returns it, so it may hide a local. -/
def resultName : String := "result"

/-- What the end of a statement list gives: the function's value, or the
locals that a branch changes. A function that can panic (`monadic`) returns
`pure` of its value. -/
inductive Tail where
  | ret (result : Ty) (monadic : Bool)
  | state (names : List String)
  /-- The body of a loop that `break` or `continue` can end, with the locals
  that it changes. Its end and `continue` give `ForInStep.yield`, and `break`
  gives `ForInStep.done`. When `canEnd` is false, the statements must not run
  to their end, because they stand in a branch that skips the code after it. -/
  | loop (names : List String) (canEnd : Bool)
  /-- The clauses of a switch that `break` can end, with the locals that the
  switch changes. Its end and `break` give them. `canEnd` is as for `loop`. -/
  | switch (names : List String) (canEnd : Bool)

/-- A `return`, `break` or `continue` can end the statements: the code after
a branch that does joins the other branch. -/
def Tail.jumps : Tail → Bool
  | .state _ => false
  | _ => true

/-- The tail of a branch that skips the code after it: the branch must not
run to its end. -/
def Tail.close : Tail → Tail
  | .loop names _ => .loop names false
  | .switch names _ => .switch names false
  | t => t

def blockStatements : Stmt → List Stmt
  | .block _ ss => ss
  | s => [s]

/-- The statements of an `else`, which is a block or another `if`. -/
def elseStatements : Option Stmt → List Stmt
  | some e => blockStatements e
  | none => []

mutual

/-- The names that a statement may assign. -/
def stmtChanges : Stmt → List String
  | .assign _ _ lhs _ => lhs.filterMap fun
    | .ident _ n => some n
    | .selector _ (.ident _ n) _ => some n
    | .index _ (.ident _ n) _ => some n
    | _ => none
  | .incDec _ _ (.ident _ n) => [n]
  | .block _ ss => changesList ss
  | .ifStmt _ init _ t e => changesOption init ++ stmtChanges t ++ changesOption e
  | .switchStmt _ init _ _ cs => changesOption init ++ changesClauses cs
  | .forStmt _ _ _ _ body => stmtChanges body
  -- `for i, x := range s` runs `x := s[i]` first.
  | .range _ _ _ none _ body => stmtChanges body
  | .range _ _ (some (.ident _ "_")) _ _ body => stmtChanges body
  | .range _ _ (some (.ident _ _)) (some (.ident _ v)) _ body => v :: stmtChanges body
  | .range _ _ _ _ _ body => stmtChanges body
  | _ => []

def changesList : List Stmt → List String
  | [] => []
  | s :: ss => stmtChanges s ++ changesList ss

def changesOption : Option Stmt → List String
  | none => []
  | some s => stmtChanges s

def changesClauses : List CaseClause → List String
  | [] => []
  | .mk _ _ body :: cs => changesList body ++ changesClauses cs

end

mutual

/-- The statement can end the statements around it early: it holds a
`return` or a `continue`, or a `break` when `brk`. A `break` in a nested
switch ends that switch, so it does not count there. -/
def exits (brk : Bool) : Stmt → Bool
  | .ret .. | .cont _ => true
  | .brk _ => brk
  | .block _ ss => exitsList brk ss
  | .ifStmt _ _ _ t e => exits brk t || exitsOption brk e
  | .switchStmt _ _ _ _ cs => exitsClauses cs
  | _ => false

def exitsList (brk : Bool) : List Stmt → Bool
  | [] => false
  | s :: ss => exits brk s || exitsList brk ss

def exitsOption (brk : Bool) : Option Stmt → Bool
  | none => false
  | some s => exits brk s

def exitsClauses : List CaseClause → Bool
  | [] => false
  | .mk _ _ body :: cs => exitsList false body || exitsClauses cs

end

mutual

/-- The statement holds a `break` that ends a loop or a switch around it,
outside any switch or loop of its own. -/
def breaks : Stmt → Bool
  | .brk _ => true
  | .block _ ss => breaksList ss
  | .ifStmt _ init _ t e => breaksOption init || breaks t || breaksOption e
  | .switchStmt _ init _ _ _ => breaksOption init
  | _ => false

def breaksList : List Stmt → Bool
  | [] => false
  | s :: ss => breaks s || breaksList ss

def breaksOption : Option Stmt → Bool
  | none => false
  | some s => breaks s

end

/-- Some clause of a switch holds a `break` that ends the switch. -/
def clausesBreak : List CaseClause → Bool
  | [] => false
  | .mk _ _ body :: cs => breaksList body || clausesBreak cs

/-! ### Switch statements

The translator writes an expression switch as the chain of `if` statements
that means the same. `Proof/Switch.lean` proves that the interpreter gives the
chain the meaning that it gives the switch. -/

/-- The test of one case expression `e`: `x == e` for the switch expression
`x`, and `e` itself in a switch without one. -/
def caseTest (sp : Span) : Option Expr → Expr → Expr
  | none, e => e
  | some x, e => .binary sp "==" x e

/-- The test of a case clause, which holds when one of its expressions
matches: `x == a || x == b`. None for a clause without expressions. -/
def caseCond (sp : Span) (tag : Option Expr) : List Expr → Option Expr
  | [] => none
  | e :: es =>
    match caseCond sp tag es with
    | none => some (caseTest sp tag e)
    | some r => some (.binary sp "||" (caseTest sp tag e) r)

/-- The chain of `if` statements for the clauses of a switch. `dflt` is the
`default` clause seen so far, which runs when no case matches. Each clause
body is a block, as it is in Go. -/
def switchChain (tag : Option Expr) : Option (Span × List Stmt) → List CaseClause → Option Stmt
  | none, [] => none
  | some (sp, body), [] => some (.block sp body)
  | _, .mk sp none body :: rest => switchChain tag (some (sp, body)) rest
  | dflt, .mk sp (some es) body :: rest =>
    match caseCond sp tag es with
    | none => switchChain tag dflt rest
    | some c => some (.ifStmt sp none c (.block sp body) (switchChain tag dflt rest))

/-- Some clause has a case expression, so that the chain evaluates the switch
expression, as the switch does. -/
def hasCase : List CaseClause → Bool
  | [] => false
  | .mk _ (some (_ :: _)) _ :: _ => true
  | _ :: cs => hasCase cs

/-- The locals of `env` that the statements may assign, in the order of
`env`. -/
def changedNames (ss : List Stmt) (env : Env) : List String :=
  (env.filter fun l => (changesList ss).contains l.name).map (·.name)

/-- Declare a new local. The translator refuses a name that is in scope
already, so a lookup never depends on the order of the scope. -/
def declare (env : Env) (sp : Span) (name : String) (type : Ty) : TM Env :=
  if env.has name then reject sp s!"'{name}' is declared already; the subset does not shadow"
  else if !bindOK name then reject sp s!"the name '{name}' is reserved"
  else pure (env ++ [⟨name, type⟩])

/-- Declare the names that `a, b := …` gives values of the types `ts`. `_`
declares nothing. -/
def declareAll (env : Env) (sp : Span) : List (String × Ty) → TM Env
  | [] => pure env
  | (x, t) :: rest => do
    if x == "_" then declareAll env sp rest
    else declareAll (← declare env sp x t.typed) sp rest

/-- Each name that `a, b = …` assigns is a local, and its value fits it. `_`
takes any value. -/
def assignsFit (env : Env) (xs : List (String × Ty)) : Bool :=
  xs.all fun (x, t) => x == "_" || match env.lookup x with
    | some l => t.fits l.type
    | none => false

/-- The name that an init statement `x := e` declares. -/
def initName? : Stmt → Option String
  | .assign _ ":=" [.ident _ x] [_] => some x
  | _ => none

/-- `body` is the block `{ s; st }` of an `if` or `switch` with the init
statement `s`, which declares a name that `rest` does not use and that is
no variable of the package. -/
def initScopeEnds (p : Eval.Program) (body rest : List Stmt) : Bool :=
  match body with
  | [s, st] =>
    match initName? s with
    | some x =>
      (match st with
        | .ifStmt _ none _ _ _ => true
        | .switchStmt _ none _ _ _ => true
        | _ => false) &&
      !(Eval.stmtsIdents rest).contains x && !(p.vars.any (·.1 == x))
    | none => false
  | _ => false

mutual

/-- The body for the statements `ss`, which end as `tail` says. -/
def translateStmts (ctx : Ctx) (env : Env) (tail : Tail) : Nat → List Stmt → TM IR.Body
  | 0, _ => throw "the statements are nested too deeply"
  | _ + 1, [] =>
    match tail with
    | .ret .. => throw "the function can end without a return"
    | .state names => pure (.state names)
    | .loop names true => pure (.yield names false)
    | .switch names true => pure (.state names)
    | .loop _ false | .switch _ false =>
      throw "a branch that skips the code after its if must end with break, continue or return"
  | fuel + 1, st :: rest =>
    match bindCall? ctx env st with
    | some (form, sp, f, args, sig) => do
      let codes ← translateTopArgs ctx env sp args true
      unless argsFit codes sig.params do reject sp "the arguments do not fit the parameters"
      let cs := codes.map (·.1)
      let ref : DeclRef := ⟨"", f⟩
      -- The test of the arguments' divisors evaluates the arguments, but not
      -- the call: the callee could panic for the values that a zero divisor
      -- gives in Lean, and the panic must be the division's.
      let bound (x : String) (rb : IR.Body) : IR.Body := guarded (.ext .args cs) (.bind x ref cs rb)
      match form with
      | .ret =>
        let .ret result monadic := tail | reject sp "only a branch that always returns may return"
        unless rest.isEmpty do reject sp "the code after return is unreachable"
        unless sig.result.fits result do reject sp "the value does not have the result type"
        let r := IR.Expr.var resultName
        pure (bound resultName (.value (if monadic then IR.Expr.pure r else r)))
      | .define x =>
        let env' ← declare env sp x sig.result.typed
        return bound x (← translateStmts ctx env' tail fuel rest)
      | .assign x =>
        let some l := env.lookup x | reject sp s!"unknown local '{x}'"
        unless sig.result.fits l.type do reject sp "the value does not have the type of the local"
        return bound x (← translateStmts ctx env tail fuel rest)
      | .var x te =>
        let some t := resolveType ctx te | reject sp "the subset has no such type"
        unless sig.result.fits t do reject sp "the value does not have the declared type"
        let env' ← declare env sp x t
        return bound x (← translateStmts ctx env' tail fuel rest)
      -- `a, b := f(…)`: the call's tuple is bound to the first name that is
      -- not `_`, and `let (a, b) := a` then gives each name its value. The
      -- tuple's binding stays below that name's new one, so no later code
      -- sees it.
      | .tuple op names =>
        let ts := sig.result.parts
        unless ts.length = names.length do reject sp "the values do not match the names"
        let some x := names.find? (· != "_") | reject sp "no name on the left takes a value"
        match AssignKind.ofString? op with
        | some .define =>
          let env' ← declareAll env sp (names.zip ts)
          return bound x (.letTuple names (.var x) (← translateStmts ctx env' tail fuel rest))
        | some .assign =>
          unless (names.filter (· != "_")).Nodup do reject sp "a name is assigned twice"
          unless assignsFit env (names.zip ts) do reject sp "a value does not fit its local"
          return bound x (.letTuple names (.var x) (← translateStmts ctx env tail fuel rest))
        | _ => reject sp s!"the operator '{op}' does not take several values"
    | none =>
    match st with
    | .ret sp [e] => do
      let .ret result monadic := tail | reject sp "only a branch that always returns may return"
      unless rest.isEmpty do reject sp "the code after return is unreachable"
      let (c, t) ← translateStmtExpr ctx env e
      unless t.fits result do reject sp "the value does not have the result type"
      pure (guarded c (.value (if monadic then IR.Expr.pure c else c)))
    -- `return a, b`: a tuple of the values.
    | .ret sp (e₁ :: e₂ :: es) => do
      let .ret result monadic := tail | reject sp "only a branch that always returns may return"
      unless rest.isEmpty do reject sp "the code after return is unreachable"
      let codes ← translateTopArgs ctx env sp (e₁ :: e₂ :: es)
      unless argsFit codes result.parts do reject sp "the values do not fit the results"
      unless checkedOnce (codes.map (·.1)) do reject sp "at most one value may divide or index"
      let c := IR.Expr.tuple (codes.map (·.1))
      pure (guarded c (.value (if monadic then IR.Expr.pure c else c)))
    -- `a, b := …` and `a, b = …`, from a call with several results or from
    -- as many values: `let (a, b) := …`.
    | .assign sp op (l₁ :: l₂ :: ls) rhs => do
      let some names := Eval.lhsNames (l₁ :: l₂ :: ls) | reject sp "the subset assigns only to names"
      let (c, ts) ← translateValues ctx env sp rhs
      unless ts.length = names.length do reject sp "the values do not match the names"
      match AssignKind.ofString? op with
      | some .define =>
        unless names.any (· != "_") do reject sp "no new variables on the left of :="
        let env' ← declareAll env sp (names.zip ts)
        return guarded c (.letTuple names c (← translateStmts ctx env' tail fuel rest))
      | some .assign =>
        unless (names.filter (· != "_")).Nodup do reject sp "a name is assigned twice"
        unless assignsFit env (names.zip ts) do reject sp "a value does not fit its local"
        return guarded c (.letTuple names c (← translateStmts ctx env tail fuel rest))
      | _ => reject sp s!"the operator '{op}' does not take several values"
    | .assign sp op [.ident _ x] [e] => do
      let some kind := AssignKind.ofString? op | reject sp s!"the operator '{op}' is not supported"
      if Eval.isStep x && keepsType ctx env e then
        reject sp "gc may drop a conversion that does not change the type, and check its operand later"
      let (c, t) ← translateStmtExpr ctx env e
      match kind with
      | .define =>
        let env' ← declare env sp x t.typed
        return guarded c (.let x c (← translateStmts ctx env' tail fuel rest))
      | .assign =>
        let some l := env.lookup x | reject sp s!"unknown local '{x}'"
        unless t.fits l.type do reject sp "the value does not have the type of the local"
        return guarded c (.let x c (← translateStmts ctx env tail fuel rest))
      | .compound o =>
        let some l := env.lookup x | reject sp s!"unknown local '{x}'"
        let (c', t') ← translateBinary sp o (.var x) l.type c t
        unless t' = l.type do reject sp "the value does not have the type of the local"
        return guarded c' (.let x c' (← translateStmts ctx env tail fuel rest))
    -- `x.f = e` sets the field `f` of the local struct `x`.
    | .assign sp "=" [.selector _ (.ident _ x) f] [e] => do
      let some l := env.lookup x | reject sp s!"unknown local '{x}'"
      let .strct name := l.type | reject sp "the subset sets only fields of structs"
      let some tys := structTys ctx name | reject sp s!"the struct '{name}' has a field outside the subset"
      let some ft := tys.lookup f | reject sp s!"'{name}' has no field '{f}'"
      let (c, t) ← translateStmtExpr ctx env e
      unless t.fits ft do reject sp "the value does not have the type of the field"
      let c' : IR.Expr := .structUpdate (.var x) [(f, c)]
      return guarded c' (.let x c' (← translateStmts ctx env tail fuel rest))
    -- `Eval.indexFirst` gives the order of the index value and `e`.
    -- Plain nested index checks can be
    -- deferred, but only the final target check always waits for both sides.
    | .assign sp "=" [.index _ (.ident _ x) i] [e] => do
      let some l := env.lookup x | reject sp s!"unknown local '{x}'"
      let .slice et := l.type | reject sp "the subset sets only elements of slices"
      if Eval.indexFirst ctx.program i e then
        let codes ← translateIndexFirst ctx env sp [i, e]
        let [(ci, ti), (ce, te)] := codes | reject sp "an index and a value"
        unless ti.isNum do reject sp "an index must be an integer"
        unless te.fits et do reject sp "the value does not have the type of the elements"
        let c' : IR.Expr := .ext .sliceSetIndexFirst [.var x, ci, ce]
        return guarded c' (.let x c' (← translateStmts ctx env tail fuel rest))
      let codes ← translateTopArgs ctx env sp [e, i]
      let [(ce, te), (ci, ti)] := codes | reject sp "a value and an index"
      unless (divisors ce).isEmpty || (((divisors ci).isEmpty || deferredIndex i || Eval.isHoisted (Eval.isCall ctx.program) e) &&
          (sliceChecks ci).isEmpty && match orderScope ci with
          | some (hoisted, _) => !hoisted
          | none => false) do
        reject sp "a checked assignment value with eager or hoisted checks in the left index needs evaluation phases that the subset does not lower"
      unless ti.isNum do reject sp "an index must be an integer"
      unless te.fits et do reject sp "the value does not have the type of the elements"
      let c' : IR.Expr := .ext .sliceSet [.var x, ci, ce]
      return guarded c' (.let x c' (← translateStmts ctx env tail fuel rest))
    | .incDec sp op (.ident _ x) => do
      let some o := Eval.incDecOp? op | reject sp s!"the operator '{op}' is not supported"
      let some l := env.lookup x | reject sp s!"unknown local '{x}'"
      let (c', t') ← translateBinary sp o (.var x) l.type (.int 1) .untyped
      unless t' = l.type do reject sp "++ and -- need an integer local"
      return .let x c' (← translateStmts ctx env tail fuel rest)
    | .decl sp (.mk _ "var" [.value _ [x] (some te) values]) => do
      let some t := resolveType ctx te | reject sp "the subset has no such type"
      let c ← match values with
        | [e] => do
          let (c, t') ← translateStmtExpr ctx env e
          unless t'.fits t do reject sp "the value does not have the declared type"
          pure c
        | [] => pure (elemZero ctx t)
        | _ => reject sp "declare one variable at a time"
      let env' ← declare env sp x t
      return guarded c (.let x c (← translateStmts ctx env' tail fuel rest))
    | .ifStmt sp none c t els => translateIf ctx env tail fuel sp c t els rest
    | .forStmt sp init cond post (.block bsp ss) => do
      -- `for i < b { …; i++ }` is a counted loop (`Eval.whileForm`).
      if let some d := Eval.whileForm sp init cond post bsp ss then
        return ← translateStmts ctx env tail fuel (d :: rest)
      let some (index, start, stop, reads) := Eval.countedHead init cond post
        | reject sp "a counted loop needs the form for i := a; i < b; i++, where b reads names, integer literals, len, +, - and *, but not i"
      unless Eval.countedBodySafe (index :: reads) (.block bsp ss) do
        reject sp "the counted body must not change its counter or what its bound reads, or contain another loop"
      unless Eval.lenBuiltin ctx.program reads do
        reject sp "a counted bound may call len only when the package does not declare the name len"
      let (lo, tlo) ← translateExpr ctx env exprFuel start
      let (hi, thi) ← translateExpr ctx env exprFuel stop
      unless tlo.fits .int && thi.fits .int do reject sp "the bounds of a counted loop must be ints"
      unless (divisors lo).isEmpty && (divisors hi).isEmpty do
        reject sp "the bounds of a counted loop must not panic"
      let inner ← declare env sp index .int
      let changed := (env.filter fun l => (changesList ss).contains l.name)
      -- A body that breaks or continues runs with `forIn`, and each run
      -- gives a `ForInStep`.
      let jumps := exitsList true ss
      let loopTail := if jumps then .loop (changed.map (·.name)) true
        else .state (changed.map (·.name))
      let body ← translateStmts ctx inner loopTail fuel ss
      let next ← translateStmts ctx env tail fuel rest
      return tolean.Core.Loop.lowerLoop sp (changed.map fun l => (l.name, l.type.lean))
        index .int body (countedItems lo hi) next jumps none
    -- `for _, x := range s` over a local slice `s`: a loop over its
    -- elements.
    | .range sp (some ":=") (some (.ident _ "_")) (some (.ident _ x)) (.ident _ s) (.block bsp ss) => do
      if x == "_" || x == s then reject sp "the element of a range loop needs its own name"
      unless Eval.countedBodySafe [x, s] (.block bsp ss) do
        reject sp "a range body must not change its element or the slice, or contain another loop"
      let some l := env.lookup s | reject sp "the subset ranges only over a local slice"
      let .slice t := l.type | reject sp "the subset ranges only over a local slice"
      let inner ← declare env sp x t
      let changed := (env.filter fun l => (changesList ss).contains l.name)
      let jumps := exitsList true ss
      let loopTail := if jumps then .loop (changed.map (·.name)) true
        else .state (changed.map (·.name))
      let body ← translateStmts ctx inner loopTail fuel ss
      let next ← translateStmts ctx env tail fuel rest
      return tolean.Core.Loop.lowerLoop sp (changed.map fun l => (l.name, l.type.lean))
        x t.lean body (.var s) next jumps none
    -- `for i, x := range s` over a local slice `s`: the loop over its
    -- indices, whose body starts with `x := s[i]`.
    | .range sp (some ":=") (some (.ident isp i)) (some (.ident xsp x)) (.ident ssp s)
        (.block bsp (b :: body)) => do
      if i == "_" || x == "_" || i == s || x == s || i == x then
        reject sp "the index and the element of a range loop need their own names"
      unless Eval.countedBodySafe [i, s] (.block bsp (b :: body)) do
        reject sp "a range body must not change its index or the slice, or contain another loop"
      let some l := env.lookup s | reject sp "the subset ranges only over a local slice"
      let .slice _ := l.type | reject sp "the subset ranges only over a local slice"
      let ss := Stmt.assign bsp ":=" [.ident xsp x] [.index sp (.ident ssp s) (.ident isp i)] ::
        b :: body
      let inner ← declare env sp i .int
      let changed := (env.filter fun l => (changesList ss).contains l.name)
      let jumps := exitsList true ss
      let loopTail := if jumps then .loop (changed.map (·.name)) true
        else .state (changed.map (·.name))
      let loopBody ← translateStmts ctx inner loopTail fuel ss
      let next ← translateStmts ctx env tail fuel rest
      return tolean.Core.Loop.lowerLoop sp (changed.map fun l => (l.name, l.type.lean))
        i .int loopBody (.ext .upTo [.int 0, .ext .sliceLen [.var s]]) next jumps none
    -- `for _, x := range e` over another expression of a slice, such as a
    -- call, a literal or `xs[:]`: a loop over the elements of its value,
    -- which the output computes once, after the tests of its checks, such
    -- as the bound of `xs[a:]`: the source panics there before the loop.
    | .range sp (some ":=") (some (.ident _ "_")) (some (.ident _ x)) e (.block bsp ss) => do
      if x == "_" || (Eval.Expr.idents e).contains x then
        reject sp "the element of a range loop needs its own name"
      unless Eval.countedBodySafe (x :: Eval.Expr.idents e) (.block bsp ss) do
        reject sp "a range body must not change its element or what the range expression reads, or contain another loop"
      let (c, te) ← translateStmtExpr ctx env e
      let .slice t := te | reject sp "the subset ranges only over a slice"
      if isUpTo c then reject sp "the range expression must be a slice"
      let inner ← declare env sp x t
      let changed := (env.filter fun l => (changesList ss).contains l.name)
      let jumps := exitsList true ss
      let loopTail := if jumps then .loop (changed.map (·.name)) true
        else .state (changed.map (·.name))
      let body ← translateStmts ctx inner loopTail fuel ss
      let next ← translateStmts ctx env tail fuel rest
      return guarded c (tolean.Core.Loop.lowerLoop sp
        (changed.map fun l => (l.name, l.type.lean)) x t.lean body c next jumps none)
    -- `for i := range s` over a local slice `s`: a loop over its indices,
    -- `Go.upTo 0 (Go.sliceLen s)`.
    | .range sp (some ":=") (some (.ident _ i)) none (.ident _ s) (.block bsp ss) => do
      if i == "_" || i == s then reject sp "the index of a range loop needs its own name"
      unless Eval.countedBodySafe [i, s] (.block bsp ss) do
        reject sp "a range body must not change its index or the slice, or contain another loop"
      let some l := env.lookup s | reject sp "the subset ranges only over a local slice"
      let .slice _ := l.type | reject sp "the subset ranges only over a local slice"
      let inner ← declare env sp i .int
      let changed := (env.filter fun l => (changesList ss).contains l.name)
      let jumps := exitsList true ss
      let loopTail := if jumps then .loop (changed.map (·.name)) true
        else .state (changed.map (·.name))
      let body ← translateStmts ctx inner loopTail fuel ss
      let next ← translateStmts ctx env tail fuel rest
      return tolean.Core.Loop.lowerLoop sp (changed.map fun l => (l.name, l.type.lean))
        i .int body (.ext .upTo [.int 0, .ext .sliceLen [.var s]]) next jumps none
    -- `if s; c { … }` is the block `{ s; if c { … } }`.
    | .ifStmt sp (some s) c t els =>
      translateStmts ctx env tail fuel (.block sp [s, .ifStmt sp none c t els] :: rest)
    -- A switch is a chain of `if` statements, inside a block after its init
    -- statement. When a clause breaks, the chain is a branch whose end and
    -- `break` give the locals that the switch changes, and the code after
    -- the switch follows it.
    | .switchStmt sp init tag bsp clauses => do
      if tag.isSome && !hasCase clauses then
        reject sp "a switch with an expression needs a case"
      let some chain := switchChain tag none clauses | reject sp "a switch needs a clause"
      let st' := match init with
        | none => chain
        | some s => .block bsp [s, chain]
      if clausesBreak clauses then
        match init with
        | some s =>
          translateStmts ctx env tail fuel
            (.block bsp [s, .switchStmt sp none tag bsp clauses] :: rest)
        | none =>
          let names := changedNames [chain] env
          if names.isEmpty then reject sp "a switch that breaks must change a local"
          let inner ← translateStmts ctx env (.switch names true) fuel [chain]
          return .letState names inner (← translateStmts ctx env tail fuel rest)
      else
        translateStmts ctx env tail fuel (st' :: rest)
    -- `break` ends the innermost loop or switch, and `continue` the run of
    -- the innermost loop's body.
    | .brk sp => do
      unless rest.isEmpty do reject sp "the code after break is unreachable"
      match tail with
      | .loop names _ => pure (.done names false)
      | .switch names _ => pure (.state names)
      | _ => reject sp "break must be in a for loop or a switch"
    | .cont sp => do
      unless rest.isEmpty do reject sp "the code after continue is unreachable"
      match tail with
      | .loop names _ => pure (.yield names false)
      | _ => reject sp "continue must be in a for loop, outside a switch that breaks"
    -- A block: what it declares goes out of scope at its end. When it
    -- returns, it must end the function. Otherwise it gives the locals that it
    -- changes, as a branch does.
    | .block sp body => do
      if exitsList true body then
        unless tail.jumps do reject sp "only a branch that always returns may return"
        if rest.isEmpty then translateStmts ctx env tail fuel body
        -- `if v := f(); c { return … }` with more code after it: the code
        -- after it does not read `v`, so `v` may stay in scope there.
        else if initScopeEnds ctx.program body rest then
          translateStmts ctx env tail fuel (body ++ rest)
        else
          reject sp "a block, or an if or switch with an init statement, that returns, breaks or continues must end its statements, unless it is an if or switch whose init statement declares one name that the code after it does not use"
      else
        let names := changedNames body env
        if names.isEmpty then reject sp "a block that does not return must change a local"
        let inner ← translateStmts ctx env (.state names) fuel body
        return .letState names inner (← translateStmts ctx env tail fuel rest)
    | _ => reject st.span "this statement is not supported"

/-- `if c { … } else …`, then `rest`. When a branch returns, the code after
the `if` joins the other branch, so the `if` must have no `else` unless
nothing follows it. Otherwise the branches give the locals they change, and
`rest` follows. -/
def translateIf (ctx : Ctx) (env : Env) (tail : Tail) : Nat → Span → Expr → Stmt →
    Option Stmt → List Stmt → TM IR.Body
  | 0, sp, _, _, _, _ => reject sp "the statements are nested too deeply"
  | fuel + 1, sp, c, t, els, rest => do
    let (cond, ct) ← translateStmtExpr ctx env c
    unless ct = .bool do reject sp "a condition must be a boolean"
    let thenSS := blockStatements t
    let elseSS := elseStatements els
    if exitsList true (thenSS ++ elseSS) then
      unless tail.jumps do reject sp "only a branch that always returns may return"
      if els.isSome && !rest.isEmpty then
        reject sp "when a branch returns, breaks or continues and the if has an else, nothing may follow the if"
      let whenTrue ← translateStmts ctx env (if rest.isEmpty then tail else tail.close) fuel thenSS
      let whenFalse ← translateStmts ctx env tail fuel (elseSS ++ rest)
      return guarded cond (.ite cond whenTrue whenFalse)
    else
      let names := changedNames (thenSS ++ elseSS) env
      if names.isEmpty then reject sp "an if that does not return must change a local"
      let whenTrue ← translateStmts ctx env (.state names) fuel thenSS
      let whenFalse ← translateStmts ctx env (.state names) fuel elseSS
      return guarded cond
        (.letState names (.ite cond whenTrue whenFalse) (← translateStmts ctx env tail fuel rest))

end

/-! ### Functions -/

/-- The body of a function. A counted loop may stand anywhere in it, and the
statement translation handles it. -/
def translateTop (ctx : Ctx) (env : Env) (result : Ty) (monadic : Bool) (ss : List Stmt) :
    TM IR.Body :=
  translateStmts ctx env (.ret result monadic) stmtFuel ss

/-- The parameters and their types. A parameter without a name, as in
`func f(int) int`, still takes an argument. It gets the name `_`, as the
interpreter binds it (`Eval.paramNames`), which no Go code can read. -/
def paramList (ctx : Ctx) : List Field → Option (List (String × Ty))
  | [] => some []
  | .mk _ [] te _ :: rest => do
    let t ← resolveType ctx te
    return ("_", t) :: (← paramList ctx rest)
  | .mk _ names te _ :: rest => do
    let t ← resolveType ctx te
    return names.map (·, t) ++ (← paramList ctx rest)

/-- The types of the results. A field without names is one result, and a
field with names, as in `(q, r int)`, is one result for each name. -/
def resultList (ctx : Ctx) : List Field → Option (List Ty)
  | [] => some []
  | .mk _ names rt none :: rest => do
    let t ← resolveType ctx rt
    return List.replicate (max names.length 1) t ++ (← resultList ctx rest)
  | _ :: _ => none

/-- The type of the results: one type, or a `pair` for several. -/
def resultTy (ctx : Ctx) (results : List Field) : Option Ty := do
  let ts ← resultList ctx results
  if ts.isEmpty then none else some (Ty.tuple ts)

/-- The type of a variable of state: the type that its declaration names, or
the default type of its literal. -/
def stateType (ctx : Ctx) : Option Expr → Eval.Val → Option Ty
  | some te, _ => resolveType ctx te
  | none, .bool _ => some .bool
  | none, .str _ => some .string
  | none, _ => none

/-- The variables of state, each with its type, as parameters. -/
def stateParams (ctx : Ctx) : List (String × Option Expr × Eval.Val) → Option (List (String × Ty))
  | [] => some []
  | (x, te, v) :: rest => do
    let t ← stateType ctx te v
    return (x, t) :: (← stateParams ctx rest)

/-- What a function of the package runs, as `Eval.funcOf` gives it: its
parameters, with the variables of state in front when it uses state, its
result types, with the state's after them when it assigns state, and its
statements. -/
def funcShape (ctx : Ctx) (sp : Span) (name : String) (params : List Field)
    (results : Option (List Field)) (bsp : Span) (body : List Stmt) :
    TM (List (String × Ty) × Ty × List Stmt) := do
  let some ps := paramList ctx params | reject sp "a parameter has a type outside the subset"
  let some rs := resultList ctx (results.getD []) | reject sp "the result has a type outside the subset"
  let p := ctx.program
  if !p.stateful.contains name then
    if rs.isEmpty then reject sp "only a function with results, or one that assigns a package-level variable, can be pure"
    return (ps, Ty.tuple rs, Eval.resultDecls results ++ body)
  let vars := p.vars.map (·.1)
  if (Eval.paramNames params ++ Eval.fieldNames (results.getD []) ++
      Eval.Stmt.declares (.block bsp body)).any vars.contains then
    reject sp s!"'{name}' declares a name of a package-level variable that it uses"
  unless Eval.Stmt.callsOK p.writers (.block bsp body) do
    let ws := p.writers.filter (Eval.Stmt.idents (.block bsp body)).contains
    reject sp s!"'{name}' calls {", ".intercalate (ws.map (s!"'{·}'"))}, which assigns a package-level variable, inside an expression; such a call must stand alone as a statement, after = or :=, or after return"
  let some st := stateParams ctx p.vars | reject sp "a package-level variable has a type outside the subset"
  let writer := p.writers.contains name
  let result := if writer then rs ++ st.map (·.2) else rs
  if result.isEmpty then reject sp "only a function with results, or one that assigns a package-level variable, can be pure"
  let .block _ ss := Eval.funcBody vars p.writers p.arities writer results (.block bsp body)
    | reject sp "the body is not a block"
  return (st ++ ps, Ty.tuple result, ss)

/-- A pure function: its declaration in the output, and its signature. -/
def translateFunc (ctx : Ctx) : Decl → TM (IR.Decl × FnSig)
  | .func sp none name params results (.block bsp body) => do
    unless bindOK name do reject sp s!"the name '{name}' is reserved"
    -- Named results are locals that start at their zero values, as
    -- `Eval.withResults` declares them. A function that uses state takes it
    -- in front of its parameters, and one that assigns it returns it.
    let (ps, result, body) ← funcShape ctx sp name params results bsp body
    -- Several parameters may be `_`: the interpreter binds none of them.
    unless ((ps.map (·.1)).filter (· != "_")).Nodup do reject sp "two parameters have one name"
    unless ps.all (fun (n, _) => n == "_" || bindOK n) do reject sp "a parameter has a reserved name"
    let env : Env := ps.map fun (n, t) => ⟨n, t⟩
    let b ← translateTop ctx env result false body
    if !b.throws then
      return (.function name (ps.map fun (n, t) => (n, t.lean)) result.lean b,
        ⟨name, ps.map (·.2), result, false⟩)
    -- The function can panic, so it returns an `Except` and `pure` of its
    -- value. The output writes `throw`, which a declaration of the package
    -- would hide.
    if ctx.program.names.contains "throw" then reject sp "the package declares 'throw'"
    let b ← translateTop ctx env result true body
    return (.function name (ps.map fun (n, t) => (n, t.lean)) (.except (.ext .panic) result.lean) b,
      ⟨name, ps.map (·.2), result, true⟩)
  | .func sp .. => reject sp "only a function with a body and no receiver can be pure"
  | .gen _ => throw "not a function"

/-- The function appends to and sets elements of only slices that it owns (`Owned.check`). -/
def ownsSlices : Decl → Bool
  | .func _ _ _ params _ body => Owned.check (Eval.paramNames params) body
  | .gen _ => true

/-- The function `name` of the declarations, as a call of `name` finds it. -/
def findFunc (decls : List Decl) (name : String) : Option Decl :=
  (Eval.funcDecls decls).find? fun
    | .func _ none n .. => n == name && !(n == "init" || n == "_")
    | _ => false

/-- Translate the functions named in `order`, in that order, after those in
`acc`. A function that the translator refuses is left out, and so is any
function that calls it. -/
def translateFuncsFrom (decls : List Decl) (p : Eval.Program) : List String → List (IR.Decl × FnSig) →
    List (IR.Decl × FnSig)
  | [], acc => acc
  | n :: ns, acc =>
    if acc.any (·.2.name == n) then translateFuncsFrom decls p ns acc
    else match findFunc decls n with
      | none => translateFuncsFrom decls p ns acc
      | some d =>
        if !ownsSlices d then translateFuncsFrom decls p ns acc else
        match translateFunc ⟨p, acc.map (·.2)⟩ d with
        | .ok r => if r.2.name == n then translateFuncsFrom decls p ns (acc ++ [r])
          else translateFuncsFrom decls p ns acc
        | .error _ => translateFuncsFrom decls p ns acc

/-- The pure functions of a package that the translator accepts, from the
declarations of all its files, in the order `order`. -/
def translateFuncs (decls : List Decl) (order : List String) : List (IR.Decl × FnSig) :=
  let p := Eval.program decls
  let out := translateFuncsFrom decls p order []
  -- A function that uses a package-level variable that changes is kept only
  -- when every function that assigns one is translated too.
  if p.writers.all fun w => out.any (·.2.name == w) then out
  else out.filter fun r => !p.stateful.contains r.2.name

end tolean.Go.Pure
