import tolean.Go.Spec.Store
import tolean.Go.Spec.Eval
import tolean.Go.Syntax.Ast

/-!
The meaning of Go functions over the shared store, as an interpreter in Lean.

`Spec/Eval.lean` keeps each slice as a list of its own and runs a program after
several rewrites of its syntax tree. This interpreter runs the syntax tree
that the parser returns, and every variable, slice, pointer and map lives in
the store of `Spec/Store.lean`. No certificate uses it yet. Step 2 of
`docs/plans/go-proofs.md` says how it takes over.

Each rule follows the Go specification, and the comments name the section.

- The interpreter assumes a program that `go build` accepts with the language
  version 1.22 or later. A run is stuck (`none`) when the program leaves the
  subset, when the fuel runs out, or when the specification leaves the result
  open and the interpreter does not say how.
- The width of `int` and the capacity that `append` adds belong to the
  implementation, so they are the arguments `Impl` of a run.
- **Order of evaluation is one of several permitted orders.** Operands are
  evaluated from left to right. The specification orders only calls and
  logical operators, so another order can panic in another way.
  `translate_sound` shows that every order gives one result for a function on
  the proved path.
- Package variables start in dependency order, and the `init` functions run
  after them, in the order of the declarations. `go build` gives the files of
  a package to the compiler in some order, which the specification leaves
  open, and the interpreter takes the order that it is given.
- An error comes from `errors.New`, or from `fmt.Errorf` with a leading `%w`
  and no other verb. The model has no identity of errors, so `==` on two errors
  that are not `nil` is stuck. Step 6 of the plan adds it.
- Interfaces other than `error`, function values, `defer` and a `range` over a
  map or a string are stuck.
-/
namespace tolean.Go.Run

open tolean.Go.Syntax
open tolean.Go.Memory
open tolean.Core (Res)
open tolean.Go.Eval (intLit? stringLit?)

/-! ### Types -/

/-- The type of a value. The last four are the types of untyped constants and
of `nil`, which have no type until they are used (Go specification,
"Constants"). -/
inductive Ty where
  /-- An integer type: its name, whether it has a sign, and its size. The name
  keeps `int` and `int64` apart, which are different types at any width. -/
  | num (name : String) (signed : Bool) (bits : Nat)
  | bool
  | string
  | error
  | named (name : String)
  | strct (fields : List (String × Ty))
  | array (len : Nat) (elem : Ty)
  | slice (elem : Ty)
  | ptr (target : Ty)
  | map (key elem : Ty)
  | untypedInt
  | untypedBool
  | untypedString
  | untypedNil
deriving Inhabited, Repr

/-- What the specification leaves to the implementation. -/
structure Impl where
  /-- The size of `int` and `uint`: 32 or 64 bits (Go specification, "Numeric
  types"). -/
  width : Nat := 64
  /-- The capacity beyond the length that `append` gives a new array. It can
  differ from call to call, so it depends on the store, which grows with every
  such call. -/
  spare : Store → Nat := fun _ => 0

/-- A parameter or a result: its name, `""` when it has none, and its type. -/
abbrev Param := String × Expr

/-- A function or a method. A method has its receiver as the first
parameter. -/
structure Func where
  params : List Param
  results : List Param
  /-- The last parameter is `...T`. -/
  variadic : Bool
  body : List Stmt

/-- The variables of one `var` spec that start together: one variable with its
value, or several with the results of one call. Without a value they start at
the zero value. -/
structure VarSpec where
  names : List String
  type : Option Expr
  value : Option Expr
deriving Inhabited

/-- The declarations of a package. -/
structure Program where
  impl : Impl := {}
  funcs : List (String × Func) := []
  /-- Each method, by the name of its receiver's base type and its own name,
  and whether the receiver is a pointer. -/
  methods : List ((String × String) × Bool × Func) := []
  /-- Each type: its name, its type, and whether it is an alias. -/
  types : List (String × Expr × Bool) := []
  /-- Each package constant: its name, its type when it has one, and its
  expression, with the value of `iota` in place. -/
  consts : List (String × Option Expr × Expr) := []
  vars : List VarSpec := []
  /-- The `init` functions, in order. -/
  inits : List Func := []
  /-- Every name that the package declares or imports. -/
  names : List String := []
  /-- The paths of the packages that the files import under their own names. -/
  imports : List String := []
  /-- The package variables that have their value: the outermost block of
  every function. -/
  globals : List (String × Nat × Ty) := []

/-- The bound on the nesting of a type. -/
def typeFuel : Nat := 64

/-- The predeclared type of a name (Go specification, "Predeclared
identifiers"). -/
def basicType (width : Nat) : String → Option Ty
  | "int" => some (.num "int" true width)
  | "int8" => some (.num "int8" true 8)
  | "int16" => some (.num "int16" true 16)
  | "int32" | "rune" => some (.num "int32" true 32)
  | "int64" => some (.num "int64" true 64)
  | "uint" => some (.num "uint" false width)
  | "uint8" | "byte" => some (.num "uint8" false 8)
  | "uint16" => some (.num "uint16" false 16)
  | "uint32" => some (.num "uint32" false 32)
  | "uint64" => some (.num "uint64" false 64)
  | "bool" => some .bool
  | "string" => some .string
  | "error" => some .error
  | _ => none

/-- The type that a type expression denotes (Go specification, "Types"). -/
def typeAt (p : Program) : Nat → Expr → Option Ty
  | 0, _ => none
  | n + 1, e =>
    match e with
    | .paren _ e => typeAt p n e
    | .ident _ x =>
      match p.types.lookup x with
      | some (t, true) => typeAt p n t
      | some (_, false) => some (.named x)
      | none => if p.names.contains x then none else basicType p.impl.width x
    | .sliceType _ e => .slice <$> typeAt p n e
    | .arrayType _ (.lit _ .int raw) e => do
      let len ← intLit? raw
      return .array len.toNat (← typeAt p n e)
    | .star _ e => .ptr <$> typeAt p n e
    | .mapType _ k e => return .map (← typeAt p n k) (← typeAt p n e)
    -- An embedded field has no name here, and it leaves the subset.
    | .structType _ fields => do
      let fs ← fields.mapM fun
        | .mk _ [] _ _ => none
        | .mk _ names t _ => do
          let t ← typeAt p n t
          return names.map (·, t)
      return .strct fs.flatten
    | _ => none

/-- The type that a type expression denotes, up to a fixed nesting. -/
def typeOf (p : Program) (e : Expr) : Option Ty := typeAt p typeFuel e

/-- The underlying type (Go specification, "Underlying types"). -/
def under (p : Program) (t : Ty) : Option Ty := go typeFuel t
where
  go : Nat → Ty → Option Ty
    | 0, _ => none
    | n + 1, .named x => do
      let (e, _) ← p.types.lookup x
      go n (← typeOf p e)
    | _, t => some t

/-- The zero value of a type (Go specification, "The zero value"). -/
def zeroAt (p : Program) : Nat → Ty → Option Val
  | 0, _ => none
  | n + 1, t => do
    match ← under p t with
    | .num .. => return .int 0
    | .bool => return .bool false
    | .string => return .str ""
    | .error => return .err none
    | .strct fs => return .strct (← fs.mapM fun (f, t) => (f, ·) <$> zeroAt p n t)
    | .array len e => return .array (List.replicate len (← zeroAt p n e))
    | .slice _ => return .slice none
    | .ptr _ => return .ptr none
    | .map _ _ => return .map none
    | _ => none

def zero (p : Program) (t : Ty) : Option Val := zeroAt p typeFuel t

/-! ### Integers -/

/-- The value of an integer in a type of `bits` bits: the result of an
operation, without the bits that do not fit (Go specification, "Integer
overflow"). -/
def wrap (signed : Bool) (bits : Nat) (i : Int) : Int :=
  if signed then i.bmod (2 ^ bits) else i % 2 ^ bits

/-- Whether a type can represent an integer (Go specification,
"Representability"). -/
def fits (signed : Bool) (bits : Nat) (i : Int) : Bool := wrap signed bits i == i

/-- The largest shift count of an untyped constant that the interpreter
evaluates. -/
def maxConstShift : Nat := 512

/-- An operator on two integers of a type (Go specification, "Arithmetic
operators" and "Integer operators"). Division truncates toward zero. -/
def arith (signed : Bool) (bits : Nat) (op : String) (a b : Int) : Res Panic Int :=
  let bitwise (f : BitVec bits → BitVec bits → BitVec bits) : Res Panic Int :=
    .ok (wrap signed bits (f (.ofInt bits a) (.ofInt bits b)).toNat)
  match op with
  | "+" => .ok (wrap signed bits (a + b))
  | "-" => .ok (wrap signed bits (a - b))
  | "*" => .ok (wrap signed bits (a * b))
  | "/" => if b = 0 then .fail .divideByZero else .ok (wrap signed bits (a.tdiv b))
  | "%" => if b = 0 then .fail .divideByZero else .ok (wrap signed bits (a.tmod b))
  | "&" => bitwise (· &&& ·)
  | "|" => bitwise (· ||| ·)
  | "^" => bitwise (· ^^^ ·)
  | "&^" => bitwise (fun x y => x &&& ~~~y)
  | _ => none

/-- `a << b` and `a >> b` for `a` of a type (Go specification, "Integer
operators"). The count has its own type, and a negative count panics. There is
no upper limit, and a right shift of a signed value rounds down. -/
def shift (signed : Bool) (bits : Nat) (op : String) (a b : Int) : Res Panic Int :=
  if b < 0 then .fail .negativeShift
  else match op with
    -- A shift by the size of the type or more leaves no bit.
    | "<<" => .ok (if b.toNat < bits then wrap signed bits (a * 2 ^ b.toNat) else 0)
    | ">>" => .ok (if b.toNat < bits then a / 2 ^ b.toNat else if a < 0 then -1 else 0)
    | _ => none

/-- An operator on two untyped constants, which are exact (Go specification,
"Constant expressions"). -/
def constArith (op : String) (a b : Int) : Option Int :=
  match op with
  | "+" => some (a + b)
  | "-" => some (a - b)
  | "*" => some (a * b)
  | "/" => if b = 0 then none else some (a.tdiv b)
  | "%" => if b = 0 then none else some (a.tmod b)
  | "<<" => if 0 ≤ b ∧ b ≤ maxConstShift then some (a * 2 ^ b.toNat) else none
  | ">>" => if 0 ≤ b ∧ b ≤ maxConstShift then some (a / 2 ^ b.toNat) else none
  | _ => none

/-! ### Runs -/

/-- A step of a run. It changes the store, and it gives a value, panics or
gets stuck. A panic keeps the store, because a caller can see the changes that
were made before it. -/
abbrev M := ExceptT Panic (StateT Store Option)

def stuck {α : Type} : M α := fun _ => none

def ofOption {α : Type} : Option α → M α
  | some a => pure a
  | none => stuck

def ofRes {α : Type} : Res Panic α → M α
  | some (.ok a) => pure a
  | some (.error e) => throw e
  | none => stuck

/-- A step that reads the store. -/
def reads {α : Type} (f : Store → Option α) : M α := do ofOption (f (← get))

/-- A step that replaces the store. -/
def writes (f : Store → Option Store) : M Unit := do set (← ofOption (f (← get)))

def allocate (o : Object) : M Nat := do
  let (a, m) := alloc (← get) o
  set m
  return a

/-- A value with its type. -/
abbrev TVal := Val × Ty

/-- The blocks around a point in the program, innermost first. Each has its
variables: a name, the address and the type (Go specification, "Blocks" and
"Declarations and scope"). -/
abbrev Env := List (List (String × Nat × Ty))

def Env.find (env : Env) (x : String) : Option (Nat × Ty) := env.findSome? (·.lookup x)

/-- Declare a variable in the innermost block. The blank identifier declares
nothing. -/
def declare (env : Env) (x : String) (v : Val) (t : Ty) : M Env := do
  if x == "_" || x == "" then return env
  let a ← allocate (.var v)
  match env with
  | [] => return [[(x, a, t)]]
  | b :: bs => return ((x, a, t) :: b) :: bs

/-- A value as a value of the type `t` (Go specification, "Assignability"): an
untyped constant and `nil` take the type, and any other value keeps its form.
A value of another type that is stored as an `error` leaves the subset. -/
def assignable (p : Program) (t : Ty) : TVal → Option Val
  | (.int i, .untypedInt) => do
    match ← under p t with
    | .num _ signed bits => if fits signed bits i then some (.int i) else none
    | _ => none
  | (_, .untypedNil) => do
    match ← under p t with
    | .slice _ | .ptr _ | .map _ _ | .error => zero p t
    | _ => none
  | (v, s) => do
    match ← under p t, s with
    | .error, .error => some v
    | .error, _ => none
    | _, _ => some v

/-- The type that a variable gets from its initial value (Go specification,
"Variable declarations"). -/
def defaultType (p : Program) : Ty → Option Ty
  | .untypedInt => basicType p.impl.width "int"
  | .untypedBool => some .bool
  | .untypedString => some .string
  | .untypedNil => none
  | t => some t

/-! ### Operands -/

/-- One step from a location to a part of it. The index of an array element is
not tested yet, and `len` is the length of the array. -/
inductive Part where
  | field (name : String)
  | at (index : Int) (len : Nat)

/-- The path of parts whose indices are in range. -/
def Part.steps : List Part → Res Panic (List Step)
  | [] => .ok []
  | .field f :: ps => (steps ps).andThen fun ss => .ok (.field f :: ss)
  | .at i len :: ps =>
    if 0 ≤ i ∧ i < len then (steps ps).andThen fun ss => .ok (.elem i.toNat :: ss)
    else .fail .indexOutOfRange

/-- What an expression denotes before its value is read. An assignment
evaluates the operands of an index expression and of a pointer indirection
first, and it uses the location later (Go specification, "Assignment
statements"), so a location keeps the tests that can still panic. This holds
for each part of the location: `p[0] = e` on a pointer to an array is
`(*p)[0] = e`, and `e` is evaluated before `p` is found to be `nil`. -/
inductive Operand where
  | value (v : Val) (t : Ty)
  /-- The part at `path` of a variable. -/
  | place (p : Place) (path : List Part) (t : Ty)
  /-- The part at `path` of the element `i` of a slice. -/
  | elem (s : Option SliceRef) (i : Int) (path : List Part) (t : Ty)
  /-- The part at `path` of what a pointer points to. -/
  | target (p : Option Place) (path : List Part) (t : Ty)
  /-- The element of a map for a key, of the type `t`. -/
  | entry (m : Option Nat) (key : Val) (t : Ty)
  | blank

/-- The location of a part of a location. -/
def partOf (p : Place) (path : List Part) : M Place := do
  return { p with path := p.path ++ (← ofRes (Part.steps path)) }

/-- The location of an operand that has one, after its tests, from the
outermost part to the innermost. -/
def Operand.locate : Operand → M (Place × Ty)
  | .place p path t => return (← partOf p path, t)
  | .elem s i path t => do return (← partOf (← ofRes (elemPlace s i)) path, t)
  | .target none _ _ => throw .nilDereference
  | .target (some p) path t => return (← partOf p path, t)
  | _ => stuck

/-- The value of an operand. A key that a map does not have gives the zero
value (Go specification, "Index expressions"). -/
def Operand.read (p : Program) : Operand → M TVal
  | .value v t => return (v, t)
  | .entry m k t => do
    match ← reads (mapGet · m k) with
    | some v => return (v, t)
    | none => return (← ofOption (zero p t), t)
  | .blank => stuck
  | o => do
    let (l, t) ← o.locate
    return (← reads (load · l), t)

/-- Assign to an operand. The blank identifier takes any value. -/
def Operand.assign (p : Program) (o : Operand) (v : TVal) : M Unit := do
  match o with
  | .value .. => stuck
  | .blank => return
  | .entry m k t => do
    let v ← ofOption (assignable p t v)
    set (← ofRes (mapSet (← get) m k v))
  | o => do
    let (l, t) ← o.locate
    let v ← ofOption (assignable p t v)
    writes (store · l v)

/-- A part of an operand. An element of a map has no location, so its value is
read first. -/
def Operand.part (p : Program) (o : Operand) (s : Part) (t : Ty) : M Operand := do
  match o with
  | .place a path _ => return .place a (path ++ [s]) t
  | .elem r i path _ => return .elem r i (path ++ [s]) t
  | .target a path _ => return .target a (path ++ [s]) t
  | o =>
    let (v, _) ← o.read p
    return .value (← ofOption (v.get (← ofRes (Part.steps [s])))) t

/-! ### Operators -/

/-- Two operands of one type: an untyped one takes the type of the other (Go
specification, "Operators"). -/
def unify (p : Program) (a b : TVal) : Option (Val × Val × Ty) :=
  match a.2, b.2 with
  | .untypedInt, .untypedInt | .untypedBool, .untypedBool
  | .untypedString, .untypedString => some (a.1, b.1, a.2)
  | .untypedInt, t | .untypedNil, t | .untypedBool, t | .untypedString, t =>
    return (← assignable p t a, b.1, t)
  | t, _ => return (a.1, ← assignable p t b, t)

/-- `a == b` (Go specification, "Comparison operators"). A slice and a map
compare only with `nil`. -/
def equal (p : Program) (m : Store) (a b : TVal) : Option Bool := do
  let (x, y, _) ← unify p a b
  match a.2, b.2, x, y with
  | .untypedNil, _, .slice r, _ | _, .untypedNil, .slice r, _ =>
    let .slice s := y | none
    some (r.isNone && s.isNone)
  | .untypedNil, _, .map r, _ | _, .untypedNil, .map r, _ =>
    let .map s := y | none
    some (r.isNone && s.isNone)
  | _, _, _, _ => eqVal m x y

/-- The orders `<`, `<=`, `>` and `>=`: integers by value and strings by their
bytes. -/
def order (op : String) (a b : Val) : Option Bool :=
  let pick {α : Type} [LT α] [DecidableLT α] (x y : α) : Option Bool :=
    match op with
    | "<" => some (decide (x < y))
    | "<=" => some (!decide (y < x))
    | ">" => some (decide (y < x))
    | ">=" => some (!decide (x < y))
    | _ => none
  match a, b with
  | .int a, .int b => pick a b
  | .str a, .str b => pick (tolean.Go.bytes a) (tolean.Go.bytes b)
  | _, _ => none

/-- A binary operator other than `&&` and `||`. A comparison gives an untyped
boolean. -/
def binary (p : Program) (op : String) (a b : TVal) : M TVal := do
  match op with
  | "==" => return (.bool (← reads (equal p · a b)), .untypedBool)
  | "!=" => return (.bool !(← reads (equal p · a b)), .untypedBool)
  | "<" | "<=" | ">" | ">=" =>
    let (x, y, _) ← ofOption (unify p a b)
    return (.bool (← ofOption (order op x y)), .untypedBool)
  | "<<" | ">>" =>
    match a, b with
    | (.int x, .untypedInt), (.int y, .untypedInt) =>
      return (.int (← ofOption (constArith op x y)), .untypedInt)
    -- An untyped constant that is shifted by a variable takes its type from the
    -- context, which this function does not see.
    | (_, .untypedInt), _ => stuck
    | (.int x, t), (.int y, _) =>
      let .num _ signed bits ← ofOption (under p t) | stuck
      return (.int (← ofRes (shift signed bits op x y)), t)
    | _, _ => stuck
  | _ =>
    let (x, y, t) ← ofOption (unify p a b)
    match x, y, ← ofOption (under p t) with
    | .int x, .int y, .untypedInt => return (.int (← ofOption (constArith op x y)), t)
    | .int x, .int y, .num _ signed bits => return (.int (← ofRes (arith signed bits op x y)), t)
    | .str x, .str y, _ => if op == "+" then return (.str (x ++ y), t) else stuck
    | _, _, _ => stuck

/-- A unary operator on a value (Go specification, "Arithmetic operators" and
"Logical operators"). -/
def unary (p : Program) (op : String) (a : TVal) : M TVal := do
  match op, a.1, ← ofOption (under p a.2) with
  | "!", .bool b, _ => return (.bool !b, a.2)
  | "+", .int _, _ => return a
  | "-", .int i, .untypedInt => return (.int (-i), a.2)
  | "-", .int i, .num _ signed bits => return (.int (wrap signed bits (-i)), a.2)
  | "^", .int i, .num _ signed bits => return (.int (wrap signed bits (-1 - i)), a.2)
  | _, _, _ => stuck

/-- `T(v)` (Go specification, "Conversions"): between integer types, which
keeps the low bits, and between types with the same underlying type. A
constant must be representable. A conversion between strings, integers and
slices leaves the subset. -/
def convert (p : Program) (t : Ty) (v : TVal) : Option TVal := do
  match v.1, ← under p v.2, ← under p t with
  | .int i, .num .., .num _ signed bits => some (.int (wrap signed bits i), t)
  | _, .untypedInt, _ | _, .untypedNil, _ => return (← assignable p t v, t)
  | .bool _, _, .bool | .str _, _, .string | .strct _, _, .strct _ | .array _, _, .array _ _
  | .slice _, _, .slice _ | .ptr _, _, .ptr _ | .map _, _, .map _ _ => some (v.1, t)
  | _, _, _ => none

/-- An index or a size as an integer. -/
def asInt (v : TVal) : M Int :=
  match v.1 with
  | .int i => pure i
  | _ => stuck

/-! ### Statements and calls -/

/-- How a statement ends. -/
inductive Flow where
  | normal
  | brk
  | cont
  | ret (vs : List TVal)

/-- The type name that a method call looks up, and whether the operand is a
pointer to it. -/
def methodBase : Ty → Option (String × Bool)
  | .named t => some (t, false)
  | .ptr (.named t) => some (t, true)
  | _ => none

/-- The index of each element of an array or slice literal (Go specification,
"Composite literals"): a constant key gives the index, and an element without
a key follows the one before it. -/
def literalIndexes : Nat → List Expr → Option (List (Nat × Expr))
  | _, [] => some []
  | _, .keyValue _ (.lit _ .int raw) e :: es => do
    let i ← intLit? raw
    if i.toNat > maxLiteralIndex then none
    return (i.toNat, e) :: (← literalIndexes (i.toNat + 1) es)
  | _, .keyValue .. :: _ => none
  | n, e :: es => return (n, e) :: (← literalIndexes (n + 1) es)
where
  /-- The bound on the index that a key gives. -/
  maxLiteralIndex : Nat := 2 ^ 20

/-- A new variable for each variable of the innermost block, with the same
value. Each iteration of a `for` statement has its own copy of the variables
that its init statement declares, made before the post statement (Go
specification, "For statements with for clause"). -/
def freshCopies : Env → M Env
  | [] => return []
  | b :: bs => do
    let b ← b.mapM fun (x, a, t) => do
      let v ← reads (load · { addr := a })
      return (x, ← allocate (.var v), t)
    return b :: bs

/-- An expression without the parentheses around it. -/
def stripParens : Expr → Expr
  | .paren _ e => stripParens e
  | e => e

/-- The type of an operand. The blank identifier has none. -/
def Operand.type : Operand → Option Ty
  | .value _ t | .place _ _ t | .elem _ _ _ t | .target _ _ t | .entry _ _ t => some t
  | .blank => none

/-- The parameters of one field of a parameter list, in order. -/
def paramsOf : Field → List Param
  | .mk _ [] t _ => [("_", t)]
  | .mk _ names t _ => names.map (·, t)

/-- The arguments of a variadic call without `...` (Go specification, "Passing
arguments to ... parameters"): the last ones become the elements of a new
slice, or `nil` when there are none. -/
def packVariadic (p : Program) (fn : Func) (args : List TVal) : M (List TVal) := do
  let k := fn.params.length - 1
  if args.length < k then stuck
  let some (_, te) := fn.params.getLast? | stuck
  let t ← ofOption (typeOf p te)
  let .slice e := t | stuck
  match args.drop k with
  | [] => return args.take k ++ [(.slice none, t)]
  | rest =>
    let vs ← ofOption (rest.mapM (assignable p e))
    let (s, m) := newSlice (← get) vs vs.length
    set m
    return args.take k ++ [(.slice (some s), t)]

/-- Declare parameters with their arguments, or named results with their zero
values. -/
def bindParams (p : Program) (env : Env) : List (Param × Option TVal) → M Env
  | [] => return env
  | ((x, te), v) :: rest => do
    let t ← ofOption (typeOf p te)
    let v ← match v with
      | some v => ofOption (assignable p t v)
      | none => ofOption (zero p t)
    bindParams p (← declare env x v t) rest

/-- The second phase of an assignment (Go specification, "Assignment
statements"): the values go to the operands `os` from left to right. For
`:=`, each name on the left declares a new variable, unless the innermost block
already has one of that name, which is then assigned (Go specification, "Short
variable declarations"). -/
def assignAll (p : Program) (env : Env) (op : String) (ls : List Expr) (os : List Operand)
    (vs : List TVal) : M (Flow × Env) := do
  if op == ":=" then
    if ls.length != vs.length then stuck
    let env ← (ls.zip vs).foldlM (init := env) fun env (l, v) => do
      let .ident _ x := l | stuck
      match env.head?.bind (·.lookup x) with
      | some (a, t) =>
        (Operand.place { addr := a } [] t).assign p v
        return env
      | none =>
        let t ← ofOption (defaultType p v.2)
        declare env x (← ofOption (assignable p t v)) t
    return (.normal, env)
  else
    if os.length != vs.length then stuck
    (os.zip vs).forM fun (o, v) => o.assign p v
    return (.normal, env)

/-- The type that the callee of a call denotes: the call is a conversion. -/
def calledType (p : Program) (env : Env) (f : Expr) : Option Ty :=
  match stripParens f with
  | .ident sp x => if (env.find x).isSome then none else typeOf p (.ident sp x)
  | f => typeOf p f

/-- Whether an expression calls a function. `maybe` means that it has a call
of `len` or `cap`, which can be a constant, or a form that this does not
read. -/
inductive Calls where
  | no
  | maybe
  | yes

def Calls.or : Calls → Calls → Calls
  | .yes, _ | _, .yes => .yes
  | .no, .no => .no
  | _, _ => .maybe

/-! ### Errors -/

/-- The function that `x.m(args)` calls, when it is `errors.New`, or
`fmt.Errorf` with a format that `Spec/Eval.lean` models. No variable hides the
package. -/
def errorCall (p : Program) (env : Env) : Expr → String → List Expr → Option Eval.PkgFn
  | .ident _ x, m, args =>
    if (env.find x).isSome || !p.imports.contains x then none
    else match x, m, args with
      | "errors", "New", [_] => some .errorsNew
      | "fmt", "Errorf", [f, _] => if Eval.errorfFormat f then some .errorf else none
      | _, _, _ => none
  | _, _, _ => none

/-- The error that the function makes from its arguments. It is not `nil`. -/
def makeError (p : Program) : Eval.PkgFn → List TVal → Option Val
  | .errorsNew, [v] => do
    let .str s ← assignable p .string v | none
    return .err (errorsNew s)
  | .errorf, [_, v] => do
    let .err e ← assignable p .error v | none
    return .err (errorf e)
  | _, _ => none

mutual

def callsIn (p : Program) (env : Env) : Expr → Calls
  | .ident .. | .lit .. => .no
  | .paren _ e | .star _ e | .selector _ e _ | .unary _ _ e => callsIn p env e
  | .binary _ _ a b | .index _ a b | .keyValue _ a b => (callsIn p env a).or (callsIn p env b)
  | .composite _ _ es => callsInAny p env es
  -- A conversion is not a call of a function.
  | .call _ f args _ =>
    if (calledType p env f).isSome then callsInAny p env args
    else match stripParens f with
      | .ident _ x =>
        if (x == "len" || x == "cap") && (env.find x).isNone && !p.names.contains x then
          Calls.maybe.or (callsInAny p env args)
        else .yes
      | _ => .yes
  | _ => .maybe

def callsInAny (p : Program) (env : Env) : List Expr → Calls
  | [] => .no
  | e :: es => (callsIn p env e).or (callsInAny p env es)

end

/-- The type of an operand, without evaluating it. It has every form of an
expression without a call whose type is an array or a pointer to one. -/
def staticType (p : Program) (env : Env) : Expr → Option Ty
  | .ident _ x => (·.2) <$> env.find x
  | .paren _ e => staticType p env e
  | .unary _ "&" e => .ptr <$> staticType p env e
  | .composite _ (some te) _ => typeOf p te
  -- A conversion.
  | .call _ f [_] _ => calledType p env f
  | .star _ e => do
    match ← under p (← staticType p env e) with
    | .ptr t => some t
    | _ => none
  | .selector _ e f => do
    match ← under p (← staticType p env e) with
    | .strct fs => fs.lookup f
    | .ptr t => do
      let .strct fs ← under p t | none
      fs.lookup f
    | _ => none
  | .index _ e _ => do
    match ← under p (← staticType p env e) with
    | .slice t | .array _ t | .map _ t => some t
    | .ptr t => do
      let .array _ t ← under p t | none
      some t
    | _ => none
  | _ => none

/-- The length of an array, or of what a pointer to an array points to, when
the expression calls no function. `len`, `cap` and a `range` without a value
are then constant, and they do not evaluate the expression, so it cannot panic
(Go specification, "Length and capacity" and "For statements with range
clause"). `none` inside means that they evaluate it. It is stuck when this does
not find out whether the expression calls a function. -/
def constLen (p : Program) (env : Env) (e : Expr) : M (Option Nat) := do
  let len := do
    match ← under p (← staticType p env e) with
    | .array n _ => some n
    | .ptr t => do
      let .array n _ ← under p t | none
      some n
    | _ => none
  match len, callsIn p env e with
  | none, _ | _, .yes => return none
  | len, .no => return len
  | _, .maybe => stuck

/-- The expression with `i` for `iota` (Go specification, "Iota"). An `iota` in
an expression of another form stays, and then the run is stuck. -/
def withIota (i : Nat) : Expr → Expr
  | .ident sp "iota" => .lit sp .int (toString i)
  | .paren sp e => .paren sp (withIota i e)
  | .unary sp op e => .unary sp op (withIota i e)
  | .binary sp op a b => .binary sp op (withIota i a) (withIota i b)
  | .call sp f [a] dots => .call sp f [withIota i a] dots
  | e => e

/-- The constants of one declaration, one entry for each spec (Go
specification, "Constant declarations"). A spec without values repeats the type
and the values of the one before it. `iota` is the index of the spec, unless
the program declares that name, which can also happen in an earlier spec of
the same declaration. -/
def constGroups (hasIota : Bool) (i : Nat) (last : Option (Option Expr × List Expr)) :
    List Spec → List (List String × Option Expr × List Expr)
  | [] => []
  | .value _ xs te es :: specs =>
    let later := hasIota && !xs.contains "iota"
    let cur := if es.isEmpty then last else some (te, es)
    match cur with
    | some (te, es) =>
      (xs, te, if hasIota then es.map (withIota i) else es) ::
        constGroups later (i + 1) cur specs
    -- `go build` refuses a first spec without values.
    | none => (xs, te, []) :: constGroups later (i + 1) none specs
  | _ :: specs => constGroups hasIota (i + 1) last specs

mutual

/-- What an expression denotes. `fuel` bounds the depth of the run, so that
the interpreter is a total function. -/
def operand (p : Program) (fuel : Nat) (env : Env) (e : Expr) : M Operand :=
  match fuel with
  | 0 => stuck
  | n + 1 => do
    match e with
    | .paren _ e => operand p n env e
    | .ident _ x =>
      if x == "_" then return .blank
      match env.find x with
      | some (a, t) => return .place { addr := a } [] t
      | none =>
        -- A constant has no location, so its expression is evaluated at each
        -- use. It reads no variable.
        if let some (te, e) := p.consts.lookup x then
          let (v, t) ← eval p n [p.globals] e
          match te with
          | none => return .value v t
          | some te =>
            let c ← ofOption (typeOf p te)
            return .value (← ofOption (assignable p c (v, t))) c
        if p.names.contains x then stuck
        match x with
        | "true" => return .value (.bool true) .untypedBool
        | "false" => return .value (.bool false) .untypedBool
        | "nil" => return .value (.ptr none) .untypedNil
        | _ => stuck
    | .lit _ .int raw => return .value (.int (← ofOption (intLit? raw))) .untypedInt
    | .lit _ .string raw => return .value (.str (← ofOption (stringLit? raw))) .untypedString
    -- `*x` (Go specification, "Address operators").
    | .star _ e =>
      let (v, t) ← eval p n env e
      match v, ← ofOption (under p t) with
      | .ptr q, .ptr t => return .target q [] t
      | _, _ => stuck
    -- `x.f`, which is `(*x).f` when `x` is a pointer (Go specification,
    -- "Selectors").
    | .selector _ x f =>
      let o ← operand p n env x
      let t ← ofOption o.type
      match ← ofOption (under p t) with
      | .strct fs => o.part p (.field f) (← ofOption (fs.lookup f))
      | .ptr t =>
        let .strct fs ← ofOption (under p t) | stuck
        let (.ptr q, _) ← o.read p | stuck
        return .target q [.field f] (← ofOption (fs.lookup f))
      | _ => stuck
    -- `x[i]` (Go specification, "Index expressions").
    | .index _ x i =>
      let o ← operand p n env x
      let t ← ofOption o.type
      match ← ofOption (under p t) with
      | .slice t =>
        let (.slice s, _) ← o.read p | stuck
        return .elem s (← asInt (← eval p n env i)) [] t
      | .array len t => o.part p (.at (← asInt (← eval p n env i)) len) t
      -- `p[i]` is `(*p)[i]` for a pointer to an array.
      | .ptr t =>
        let .array len t ← ofOption (under p t) | stuck
        let (.ptr q, _) ← o.read p | stuck
        return .target q [.at (← asInt (← eval p n env i)) len] t
      | .string | .untypedString =>
        let (.str s, _) ← o.read p | stuck
        let i ← asInt (← eval p n env i)
        match if 0 ≤ i then (tolean.Go.bytes s)[i.toNat]? else none with
        | some b => return .value (.int b.toNat) (.num "uint8" false 8)
        | none => throw .indexOutOfRange
      | .map k t =>
        let (.map m, _) ← o.read p | stuck
        let key ← eval p n env i
        return .entry m (← ofOption (assignable p k key)) t
      | _ => stuck
    -- `x[a:b]` (Go specification, "Slice expressions"). An array must be
    -- addressable, and the result shares it. A string leaves the subset.
    | .sliceExpr _ x low high =>
      let o ← operand p n env x
      let t ← ofOption o.type
      let (s, t) ← match ← ofOption (under p t) with
        | .slice _ => do
          let (.slice s, _) ← o.read p | stuck
          pure (s, t)
        | .array len e => do
          let (a, _) ← o.locate
          pure (some { array := a, offset := 0, len := len, cap := len }, .slice e)
        -- A pointer to an array is dereferenced first.
        | .ptr e => do
          let .array len e ← ofOption (under p e) | stuck
          let (.ptr q, _) ← o.read p | stuck
          let some a := q | throw .nilDereference
          pure (some { array := a, offset := 0, len := len, cap := len }, .slice e)
        | _ => stuck
      let low ← evalOpt p n env low
      let high ← evalOpt p n env high
      return .value (.slice (← ofRes (reslice s low high none))) t
    -- `&x`, and `&T{…}`, which is a new variable (Go specification, "Address
    -- operators" and "Composite literals").
    | .unary _ "&" e =>
      match stripParens e with
      | .composite sp (some te) elts =>
        let (v, t) ← eval p n env (.composite sp (some te) elts)
        let a ← allocate (.var v)
        return .value (.ptr (some { addr := a })) (.ptr t)
      | _ =>
        let (l, t) ← (← operand p n env e).locate
        return .value (.ptr (some l)) (.ptr t)
    | .unary _ op e => do
      let (v, t) ← unary p op (← eval p n env e)
      return .value v t
    -- `&&` and `||` evaluate the right operand only when the left one does
    -- not decide the result (Go specification, "Logical operators").
    | .binary _ op l r =>
      if op == "&&" || op == "||" then
        let (.bool a, t) ← eval p n env l | stuck
        if a == (op == "||") then return .value (.bool a) t
        let (.bool b, s) ← eval p n env r | stuck
        return .value (.bool b) (match t with | .untypedBool => s | _ => t)
      else
        let a ← eval p n env l
        let b ← eval p n env r
        let (v, t) ← binary p op a b
        return .value v t
    | .composite _ (some te) elts =>
      let t ← ofOption (typeOf p te)
      return .value (← literal p n env t elts) t
    | .call .. =>
      match ← call p n env e with
      | [(v, t)] => return .value v t
      | _ => stuck
    | _ => stuck

/-- The value of an expression. -/
def eval (p : Program) (fuel : Nat) (env : Env) (e : Expr) : M TVal :=
  match fuel with
  | 0 => stuck
  | n + 1 => do (← operand p n env e).read p

/-- The bound of a slice expression, when there is one. -/
def evalOpt (p : Program) (fuel : Nat) (env : Env) (e : Option Expr) : M (Option Int) :=
  match fuel with
  | 0 => stuck
  | n + 1 => do
    match e with
    | none => return none
    | some e => return some (← asInt (← eval p n env e))

/-- The values of expressions, from left to right. -/
def evalList (p : Program) (fuel : Nat) (env : Env) (es : List Expr) : M (List TVal) :=
  match fuel with
  | 0 => stuck
  | n + 1 => do
    match es with
    | [] => return []
    | e :: es => return (← eval p n env e) :: (← evalList p n env es)

/-- The values on the right of an assignment, a `return` or a call: the results
of one call, or one value for each expression (Go specification, "Assignment
statements" and "Calls"). -/
def evalMulti (p : Program) (fuel : Nat) (env : Env) (es : List Expr) : M (List TVal) :=
  match fuel with
  | 0 => stuck
  | n + 1 => do
    match es with
    | [e] =>
      match stripParens e with
      | .call sp f args dots => call p n env (.call sp f args dots)
      | e => return [← eval p n env e]
    | es => evalList p n env es

/-- An element of a composite literal of the type `t`. A literal inside can
leave out its type, and then `{…}` for a pointer type `*T` is `&T{…}` (Go
specification, "Composite literals"). -/
def element (p : Program) (fuel : Nat) (env : Env) (t : Ty) (e : Expr) : M Val :=
  match fuel with
  | 0 => stuck
  | n + 1 => do
    match e with
    | .composite _ none elts =>
      match ← ofOption (under p t) with
      | .ptr t =>
        let v ← literal p n env t elts
        return .ptr (some { addr := ← allocate (.var v) })
      | _ => literal p n env t elts
    | e => ofOption (assignable p t (← eval p n env e))

/-- The value of a composite literal (Go specification, "Composite
literals"). -/
def literal (p : Program) (fuel : Nat) (env : Env) (t : Ty) (elts : List Expr) : M Val :=
  match fuel with
  | 0 => stuck
  | n + 1 => do
    match ← ofOption (under p t) with
    | .strct fs =>
      let z ← ofOption (zero p t)
      match elts with
      | .keyValue .. :: _ => literalFields p n env fs z elts
      | [] => return z
      | _ =>
        if elts.length != fs.length then stuck
        literalFields p n env fs z
          ((fs.zip elts).map fun (f, e) => .keyValue e.span (.ident e.span f.1) e)
    | .array len e =>
      let es ← ofOption (literalIndexes 0 elts)
      let zs := List.replicate len (← ofOption (zero p e))
      return .array (← literalElems p n env e zs es)
    | .slice e =>
      let es ← ofOption (literalIndexes 0 elts)
      let len := es.foldl (fun n (i, _) => max n (i + 1)) 0
      let vs ← literalElems p n env e (List.replicate len (← ofOption (zero p e))) es
      let (s, m) := newSlice (← get) vs len
      set m
      return .slice (some s)
    | .map k e =>
      let a ← allocate (.map [])
      literalEntries p n env a k e elts
      return .map (some a)
    | _ => stuck

/-- The fields of a keyed struct literal, in order. -/
def literalFields (p : Program) (fuel : Nat) (env : Env) (fs : List (String × Ty)) (v : Val)
    (elts : List Expr) : M Val :=
  match fuel with
  | 0 => stuck
  | n + 1 => do
    match elts with
    | [] => return v
    | .keyValue _ (.ident _ f) e :: elts =>
      let w ← element p n env (← ofOption (fs.lookup f)) e
      literalFields p n env fs (← ofOption (v.setChild (.field f) w)) elts
    | _ => stuck

/-- The elements of an array or slice literal, in order. -/
def literalElems (p : Program) (fuel : Nat) (env : Env) (t : Ty) (vs : List Val)
    (es : List (Nat × Expr)) : M (List Val) :=
  match fuel with
  | 0 => stuck
  | n + 1 => do
    match es with
    | [] => return vs
    | (i, e) :: es =>
      if i ≥ vs.length then stuck
      literalElems p n env t (vs.set i (← element p n env t e)) es

/-- The entries of a map literal, in order. -/
def literalEntries (p : Program) (fuel : Nat) (env : Env) (a : Nat) (k t : Ty)
    (elts : List Expr) : M Unit :=
  match fuel with
  | 0 => stuck
  | n + 1 => do
    match elts with
    | [] => return
    | .keyValue _ key e :: elts =>
      let key ← element p n env k key
      let v ← element p n env t e
      set (← ofRes (mapSet (← get) (some a) key v))
      literalEntries p n env a k t elts
    | _ => stuck

/-- A call: its results, in order (Go specification, "Calls"). The callee is a
predeclared function, a type, a function of the package or a method. -/
def call (p : Program) (fuel : Nat) (env : Env) (e : Expr) : M (List TVal) :=
  match fuel with
  | 0 => stuck
  | n + 1 => do
    let .call _ f args dots := e | stuck
    match stripParens f with
    | .ident sp x =>
      if (env.find x).isSome then stuck
      match p.funcs.lookup x with
      | some fn => invoke p n fn (← evalMulti p n env args) dots
      | none =>
        match typeOf p (.ident sp x), args with
        | some t, [a] => return [← ofOption (convert p t (← eval p n env a))]
        | some _, _ => stuck
        | none, _ => if p.names.contains x then stuck else builtin p n env x args dots
    -- `x.m(…)` (Go specification, "Calls" and "Method sets"): `x` is evaluated
    -- first. It is `(&x).m` when the receiver is a pointer and `x` is not, and
    -- `(*x).m` when only `x` is a pointer.
    | .selector _ x m =>
      match errorCall p env x m args with
      | some fn => return [(← ofOption (makeError p fn (← evalMulti p n env args)), .error)]
      | none =>
      let o ← operand p n env x
      let (t, isPtr) ← ofOption (do methodBase (← o.type))
      let some (wantsPtr, fn) := p.methods.lookup (t, m) | stuck
      let recv ← match isPtr, wantsPtr with
        | false, true => do
          let (l, t) ← o.locate
          pure (.ptr (some l), .ptr t)
        | true, false => do
          let (.ptr q, _) ← o.read p | stuck
          (Operand.target q [] (.named t)).read p
        | _, _ => o.read p
      invoke p n fn (recv :: (← evalMulti p n env args)) dots
    | f =>
      match typeOf p f, args with
      | some t, [a] => return [← ofOption (convert p t (← eval p n env a))]
      | _, _ => stuck

/-- Run a function with the values of its arguments. Each parameter is a new
variable, and so is each named result, which starts at its zero value (Go
specification, "Function types" and "Return statements"). -/
def invoke (p : Program) (fuel : Nat) (fn : Func) (args : List TVal) (dots : Bool) :
    M (List TVal) :=
  match fuel with
  | 0 => stuck
  | n + 1 => do
    let args ← if fn.variadic && !dots then packVariadic p fn args else pure args
    if args.length != fn.params.length then stuck
    let env ← bindParams p [[], p.globals] (fn.params.zip (args.map some))
    let env ← bindParams p env (fn.results.map (·, none))
    let types ← ofOption (fn.results.mapM fun r => typeOf p r.2)
    match ← execList p n env fn.body with
    | (.normal, _) => if types.isEmpty then return [] else stuck
    | (.ret [], _) =>
      -- A `return` without values gives the named results. The variables are
      -- those of the function's own block, which the `return` can see.
      (fn.results.zip types).mapM fun ((x, _), t) => do
        if x == "_" then return (← ofOption (zero p t), t)
        let (a, t) ← ofOption (env.find x)
        return (← reads (load · { addr := a }), t)
    | (.ret vs, _) =>
      if vs.length != types.length then stuck
      (vs.zip types).mapM fun (v, t) => return (← ofOption (assignable p t v), t)
    | _ => stuck

/-- A predeclared function (Go specification, "Built-in functions"). -/
def builtin (p : Program) (fuel : Nat) (env : Env) (f : String) (args : List Expr) (dots : Bool) :
    M (List TVal) :=
  match fuel with
  | 0 => stuck
  | n + 1 => do
    let int ← ofOption (basicType p.impl.width "int")
    match f, args with
    | "len", [a] =>
      if let some len ← constLen p env a then return [(.int len, int)]
      let (v, t) ← eval p n env a
      match v, ← ofOption (under p t) with
      | .str s, _ => return [(.int (tolean.Go.bytes s).length, int)]
      | .slice s, _ => return [(.int (Memory.sliceLen s), int)]
      | .array vs, _ => return [(.int vs.length, int)]
      | .map a, _ => return [(.int (← reads (mapLen · a)), int)]
      | _, _ => stuck
    | "cap", [a] =>
      if let some len ← constLen p env a then return [(.int len, int)]
      let (v, _) ← eval p n env a
      match v with
      | .slice s => return [(.int (sliceCap s), int)]
      | .array vs => return [(.int vs.length, int)]
      | _ => stuck
    -- `append(s, a, b)` and `append(s, t...)` (Go specification, "Appending to
    -- and copying slices").
    | "append", a :: es =>
      let (.slice s, t) ← eval p n env a | stuck
      let .slice e ← ofOption (under p t) | stuck
      let vs ← evalList p n env es
      let vs ← match dots, vs with
        | true, [(.slice r, _)] => reads (elems · r)
        | true, [(_, .untypedNil)] => pure []
        | true, _ => stuck
        | false, vs => ofOption (vs.mapM (assignable p e))
      let z ← ofOption (zero p e)
      let m ← get
      let (r, m) ← ofOption (Memory.append m z (p.impl.spare m) s vs)
      set m
      return [(.slice r, t)]
    | "copy", [a, b] =>
      let (.slice d, _) ← eval p n env a | stuck
      let (.slice s, _) ← eval p n env b | stuck
      let (k, m) ← reads (copy · d s)
      set m
      return [(.int k, int)]
    | "make", te :: sizes =>
      let t ← ofOption (typeOf p te)
      match ← ofOption (under p t), ← (← evalList p n env sizes).mapM asInt with
      | .slice e, [len] =>
        let (s, m) ← ofRes (Memory.makeSlice (← get) (← ofOption (zero p e)) len len)
        set m
        return [(.slice (some s), t)]
      | .slice e, [len, cap] =>
        let (s, m) ← ofRes (Memory.makeSlice (← get) (← ofOption (zero p e)) len cap)
        set m
        return [(.slice (some s), t)]
      -- The size of a map is only a hint. A negative one can panic, so it is
      -- stuck.
      | .map _ _, ns =>
        if ns.any (· < 0) then stuck
        return [(.map (some (← allocate (.map []))), t)]
      | _, _ => stuck
    | "new", [te] =>
      let t ← ofOption (typeOf p te)
      let a ← allocate (.var (← ofOption (zero p t)))
      return [(.ptr (some { addr := a }), .ptr t)]
    | "delete", [a, k] =>
      let (.map m, t) ← eval p n env a | stuck
      let .map kt _ ← ofOption (under p t) | stuck
      let key ← ofOption (assignable p kt (← eval p n env k))
      writes (mapDelete · m key)
      return []
    | _, _ => stuck

/-- Run a statement in a block, and give the block with what the statement
declares. -/
def exec (p : Program) (fuel : Nat) (env : Env) (s : Stmt) : M (Flow × Env) :=
  match fuel with
  | 0 => stuck
  | n + 1 => do
    match s with
    | .block _ ss => return ((← execList p n ([] :: env) ss).1, env)
    | .expr _ e =>
      let .call sp f args dots := stripParens e | stuck
      let _ ← call p n env (.call sp f args dots)
      return (.normal, env)
    | .ret _ es => return (.ret (← evalMulti p n env es), env)
    | .brk _ => return (.brk, env)
    | .cont _ => return (.cont, env)
    -- `v, ok = m[k]` and `v, ok := m[k]` (Go specification, "Index
    -- expressions").
    | .assign _ op [l₁, l₂] [e] =>
      match stripParens e with
      | .index sp x i =>
        -- The locations on the left come first, as in every assignment.
        let ls ← if op == ":=" then pure [] else operands p n env [l₁, l₂]
        let .entry m k t ← operand p n env (.index sp x i) | stuck
        let found ← reads (mapGet · m k)
        let v ← match found with
          | some v => pure v
          | none => ofOption (zero p t)
        assignAll p env op [l₁, l₂] ls [(v, t), (.bool found.isSome, .untypedBool)]
      | _ =>
        let ls ← if op == ":=" then pure [] else operands p n env [l₁, l₂]
        assignAll p env op [l₁, l₂] ls (← evalMulti p n env [e])
    | .assign _ op ls es =>
      if op == ":=" then assignAll p env op ls [] (← evalMulti p n env es)
      else if op == "=" then
        let os ← operands p n env ls
        assignAll p env op ls os (← evalMulti p n env es)
      else
        match ls, es with
        | [l], [e] =>
          let o ← operand p n env l
          let old ← o.read p
          let v ← binary p (op.dropEnd 1).toString old (← eval p n env e)
          o.assign p v
          return (.normal, env)
        | _, _ => stuck
    -- `x++` is `x += 1` (Go specification, "IncDec statements").
    | .incDec _ op l =>
      let o ← operand p n env l
      let v ← binary p (if op == "++" then "+" else "-") (← o.read p) (.int 1, .untypedInt)
      o.assign p v
      return (.normal, env)
    | .decl _ (.mk _ "var" specs) => return (.normal, ← declareVars p n env specs)
    | .decl _ (.mk _ "const" specs) =>
      let groups := constGroups ((env.find "iota").isNone && !p.names.contains "iota") 0 none specs
      return (.normal, ← declareConsts p n env groups)
    -- The `if`, `for` and `switch` statements are blocks of their own, and the
    -- init statement declares its variables there (Go specification, "Blocks").
    | .ifStmt _ init c t els =>
      let inner ← execInit p n ([] :: env) init
      let (.bool b, _) ← eval p n inner c | stuck
      if b then return ((← exec p n inner t).1, env)
      else match els with
        | some s => return ((← exec p n inner s).1, env)
        | none => return (.normal, env)
    | .switchStmt _ init tag _ clauses =>
      let inner ← execInit p n ([] :: env) init
      let v ← match tag with
        | some e => do
          let (v, t) ← eval p n inner e
          let t ← ofOption (defaultType p t)
          pure (← ofOption (assignable p t (v, t)), t)
        | none => pure (.bool true, .bool)
      match ← execClauses p n inner v clauses none with
      | .brk => return (.normal, env)
      | f => return (f, env)
    | .forStmt _ init cond post body =>
      let inner ← execInit p n ([] :: env) init
      return (← loop p n inner cond post body, env)
    | .range _ op k v e body => return (← execRange p n env op k v e body, env)
    | _ => stuck

/-- Run statements in order, until one does not complete normally. -/
def execList (p : Program) (fuel : Nat) (env : Env) (ss : List Stmt) : M (Flow × Env) :=
  match fuel with
  | 0 => stuck
  | n + 1 => do
    match ss with
    | [] => return (.normal, env)
    | s :: ss =>
      match ← exec p n env s with
      | (.normal, env) => execList p n env ss
      | r => return r

/-- Run the init statement of an `if`, `for` or `switch`, when there is one. -/
def execInit (p : Program) (fuel : Nat) (env : Env) (s : Option Stmt) : M Env :=
  match fuel with
  | 0 => stuck
  | n + 1 => do
    match s with
    | none => return env
    | some s => return (← exec p n env s).2

/-- What the left sides of an assignment denote, from left to right. -/
def operands (p : Program) (fuel : Nat) (env : Env) (es : List Expr) : M (List Operand) :=
  match fuel with
  | 0 => stuck
  | n + 1 => do
    match es with
    | [] => return []
    | e :: es => return (← operand p n env e) :: (← operands p n env es)

/-- Declare the variables of `var` (Go specification, "Variable
declarations"). -/
def declareVars (p : Program) (fuel : Nat) (env : Env) (specs : List Spec) : M Env :=
  match fuel with
  | 0 => stuck
  | n + 1 => do
    match specs with
    | [] => return env
    | .value _ xs te es :: specs =>
      let t ← match te with
        | some te => some <$> ofOption (typeOf p te)
        | none => pure none
      let vs ← match es, t with
        | [], some t => do
          let z ← ofOption (zero p t)
          pure (xs.map fun _ => (z, t))
        | es, _ => evalMulti p n env es
      if vs.length != xs.length then stuck
      let env ← (xs.zip vs).foldlM (init := env) fun env (x, v) => do
        let t ← match t with
          | some t => pure t
          | none => ofOption (defaultType p v.2)
        declare env x (← ofOption (assignable p t v)) t
      declareVars p n env specs
    | _ => stuck

/-- Declare the constants of a function (Go specification, "Constant
declarations"), after the values of the same spec. A constant is kept as a
variable that nothing can assign, and an untyped one keeps its untyped
type. -/
def declareConsts (p : Program) (fuel : Nat) (env : Env)
    (groups : List (List String × Option Expr × List Expr)) : M Env :=
  match fuel with
  | 0 => stuck
  | n + 1 => do
    match groups with
    | [] => return env
    | (xs, te, es) :: rest =>
      let vs ← evalList p n env es
      if vs.length != xs.length then stuck
      let env ← (xs.zip vs).foldlM (init := env) fun env (x, v) => do
        match te with
        | none => declare env x v.1 v.2
        | some te =>
          let t ← ofOption (typeOf p te)
          declare env x (← ofOption (assignable p t v)) t
      declareConsts p n env rest

/-- The clause of a `switch` on `v` (Go specification, "Expression switches"):
the cases are compared from top to bottom and from left to right, and
`default` runs when none is equal, wherever it stands. -/
def execClauses (p : Program) (fuel : Nat) (env : Env) (v : TVal) (clauses : List CaseClause)
    (dflt : Option (List Stmt)) : M Flow :=
  match fuel with
  | 0 => stuck
  | n + 1 => do
    match clauses with
    | [] =>
      match dflt with
      | none => return .normal
      | some body => return (← execList p n ([] :: env) body).1
    | .mk _ none body :: rest => execClauses p n env v rest (some body)
    | .mk _ (some es) body :: rest =>
      if ← matches? p n env v es then return (← execList p n ([] :: env) body).1
      else execClauses p n env v rest dflt

/-- Whether some expression equals `v`. Those after the first match are not
evaluated. -/
def matches? (p : Program) (fuel : Nat) (env : Env) (v : TVal) (es : List Expr) : M Bool :=
  match fuel with
  | 0 => stuck
  | n + 1 => do
    match es with
    | [] => return false
    | e :: es =>
      let w ← eval p n env e
      if ← reads (equal p · v w) then return true
      else matches? p n env v es

/-- A `for` statement after its init statement (Go specification, "For
statements"). A missing condition is `true`. -/
def loop (p : Program) (fuel : Nat) (env : Env) (cond : Option Expr) (post : Option Stmt)
    (body : Stmt) : M Flow :=
  match fuel with
  | 0 => stuck
  | n + 1 => do
    let go ← match cond with
      | none => pure true
      | some c => do
        let (.bool b, _) ← eval p n env c | stuck
        pure b
    if !go then return .normal
    match (← exec p n env body).1 with
    | .brk => return .normal
    | .ret vs => return .ret vs
    | _ =>
      let env ← freshCopies env
      let env ← execInit p n env post
      loop p n env cond post body

/-- `for k, v := range e` (Go specification, "For statements with range
clause") over an integer, a slice or an array. The range expression is
evaluated once. A slice keeps its length, and each element is read when its
iteration starts, so the loop sees a write to a later element. An array is
copied. -/
def execRange (p : Program) (fuel : Nat) (env : Env) (op : Option String) (k v : Option Expr)
    (e : Expr) (body : Stmt) : M Flow :=
  match fuel with
  | 0 => stuck
  | n + 1 => do
    let int ← ofOption (basicType p.impl.width "int")
    if v.isNone then
      if let some len ← constLen p env e then
        return ← rounds p n env op k v body int none 0 len
    let (x, t) ← eval p n env e
    match x, ← ofOption (under p t) with
    | .int hi, _ =>
      let t ← ofOption (defaultType p t)
      rounds p n env op k v body t none 0 hi.toNat
    | .slice s, .slice e => rounds p n env op k v body int (some (.slice s, e)) 0 (Memory.sliceLen s)
    | .array vs, .array _ e => rounds p n env op k v body int (some (.array vs, e)) 0 vs.length
    | _, _ => stuck

/-- The iterations of a `range` loop from `i` up to below `hi`, over the elements
of `src` when there are any. With `:=` each iteration has its own variables,
and with `=` it assigns to the operands on the left. -/
def rounds (p : Program) (fuel : Nat) (env : Env) (op : Option String) (k v : Option Expr)
    (body : Stmt) (keyType : Ty) (src : Option (Val × Ty)) (i hi : Nat) : M Flow :=
  match fuel with
  | 0 => stuck
  | n + 1 => do
    if i ≥ hi then return .normal
    let ls := k.toList ++ v.toList
    let os ← if op == some "=" then operands p n env ls else pure []
    let vs ← match v, src with
      | none, _ => pure []
      | some _, some (.slice s, t) => do
        pure [(← ofRes (Memory.index (← get) s i), t)]
      | some _, some (.array xs, t) => do pure [(← ofOption xs[i]?, t)]
      | _, _ => stuck
    let vs := (k.toList.map fun _ => (.int i, keyType)) ++ vs
    let (_, inner) ← assignAll p ([] :: env) (op.getD ":=") ls os vs
    match (← exec p n inner body).1 with
    | .brk => return .normal
    | .ret vs => return .ret vs
    | _ => rounds p n env op k v body keyType src (i + 1) hi

end

/-! ### Package initialization -/

/-- How code mentions a name. A name can stand for a name of the package or
for one that the code declares, and this does not tell them apart. -/
inductive Mention where
  /-- The name `x` in an expression or a type. -/
  | use (x : String)
  /-- `.m`, a field or a method. -/
  | dot (m : String)
  /-- `x: e` in a literal, a field or an expression. -/
  | key (x : String)
  /-- A variable, a constant or a type that the code declares. -/
  | declared (x : String)
  /-- A function literal, whose parameters are not listed. -/
  | literal

/-- The names on the left of `:=`. -/
def declaredBy (op : String) (es : List Expr) : List Mention :=
  if op != ":=" then []
  else es.filterMap fun
    | .ident _ x => some (.declared x)
    | _ => none

mutual

def mentions : Expr → List Mention
  | .ident _ x => [.use x]
  | .lit .. => []
  | .composite _ t es => mentionsOpt t ++ mentionsList es
  | .keyValue _ (.ident _ x) b => .key x :: .use x :: mentions b
  | .selector _ a m => .dot m :: mentions a
  | .keyValue _ a b | .index _ a b | .binary _ _ a b | .arrayType _ a b | .mapType _ a b =>
    mentions a ++ mentions b
  | .paren _ a | .star _ a | .unary _ _ a | .sliceType _ a | .ellipsis _ a => mentions a
  | .sliceExpr _ a l h => mentions a ++ mentionsOpt l ++ mentionsOpt h
  | .call _ f as _ => mentions f ++ mentionsList as
  | .typeAssert _ a t => mentions a ++ mentionsOpt t
  | .funcLit _ t b => .literal :: (mentions t ++ mentionsStmt b)
  | .structType _ fs | .interfaceType _ fs | .funcType _ fs none => mentionsFields fs
  | .funcType _ fs (some rs) => mentionsFields fs ++ mentionsFields rs

def mentionsFields : List Field → List Mention
  | [] => []
  | .mk _ _ t _ :: fs => mentions t ++ mentionsFields fs

def mentionsList : List Expr → List Mention
  | [] => []
  | e :: es => mentions e ++ mentionsList es

def mentionsOpt : Option Expr → List Mention
  | none => []
  | some e => mentions e

def mentionsStmt : Stmt → List Mention
  | .block _ ss => mentionsStmts ss
  | .expr _ e | .incDec _ _ e | .deferStmt _ e => mentions e
  | .assign _ op ls es => declaredBy op ls ++ mentionsList ls ++ mentionsList es
  | .decl _ (.mk _ _ specs) => mentionsSpecs specs
  | .ret _ es => mentionsList es
  | .brk _ | .cont _ => []
  | .ifStmt _ i c t e => mentionsInit i ++ mentions c ++ mentionsStmt t ++ mentionsInit e
  | .forStmt _ i c post b =>
    mentionsInit i ++ mentionsOpt c ++ mentionsInit post ++ mentionsStmt b
  | .range _ op k v e b =>
    declaredBy (op.getD "") (k.toList ++ v.toList) ++ mentionsOpt k ++ mentionsOpt v ++
      mentions e ++ mentionsStmt b
  | .switchStmt _ i t _ cs => mentionsInit i ++ mentionsOpt t ++ mentionsClauses cs
  | .typeSwitch _ i g _ cs => mentionsInit i ++ mentionsStmt g ++ mentionsClauses cs

def mentionsStmts : List Stmt → List Mention
  | [] => []
  | s :: ss => mentionsStmt s ++ mentionsStmts ss

def mentionsInit : Option Stmt → List Mention
  | none => []
  | some s => mentionsStmt s

def mentionsSpecs : List Spec → List Mention
  | [] => []
  | .value _ xs t es :: specs =>
    xs.map .declared ++ mentionsOpt t ++ mentionsList es ++ mentionsSpecs specs
  | .type _ x t _ :: specs => .declared x :: mentions t ++ mentionsSpecs specs
  | .import .. :: specs => mentionsSpecs specs

def mentionsClauses : List CaseClause → List Mention
  | [] => []
  | .mk _ none ss :: cs => mentionsStmts ss ++ mentionsClauses cs
  | .mk _ (some es) ss :: cs => mentionsList es ++ mentionsStmts ss ++ mentionsClauses cs

end

/-- What code refers to: names of the package, and methods as `.m`. An exact
answer needs the scope of each name and the type of each selector, so there
are two approximations. The large one, with `large = true`, has every name
that the code uses, and every method whose name follows a dot. The small one
leaves out a name that the code also declares or uses as a key, and all
methods. It is empty when the code has a function literal. -/
def references (large : Bool) (ms : List Mention) : List String :=
  if large then
    ms.filterMap fun
      | .use x => some x
      | .dot m => some ("." ++ m)
      | _ => none
  else if ms.any (· matches .literal) then []
  else
    let hidden := ms.filterMap fun
      | .key x | .declared x => some x
      | _ => none
    ms.filterMap fun
      | .use x => if hidden.contains x then none else some x
      | _ => none

/-- What a function refers to. -/
def funcReferences (large : Bool) (f : Func) : List String :=
  references large
    ((f.params ++ f.results).flatMap (fun (x, t) => .declared x :: mentions t) ++
      mentionsStmts f.body)

/-- The names that `names` reach through functions and methods, in at most
`n` rounds. -/
def reach (funcs : List (String × List String)) : Nat → List String → List String
  | 0, names => names
  | n + 1, names =>
    let more := funcs.flatMap fun (f, refs) => if names.contains f then refs else []
    let new := more.eraseDups.filter (!names.contains ·)
    if new.isEmpty then names else reach funcs n (names ++ new)

/-- The variables with a value, in the order in which they start (Go
specification, "Package initialization"): the next one is the first in the
order of the declarations that refers to no variable without its value,
directly or through functions. `todo` has each one with the names that it
reaches. -/
def initOrder : Nat → List (VarSpec × List String) → Option (List VarSpec)
  | _, [] => some []
  | 0, _ => none
  | n + 1, todo => do
    let waiting := todo.flatMap (·.1.names)
    let i ← todo.findIdx? fun (_, refs) => !refs.any fun x => x != "_" && waiting.contains x
    let (v, _) ← todo[i]?
    return v :: (← initOrder n (todo.eraseIdx i))

/-- The order for one approximation of the references. -/
def orderFor (p : Program) (large : Bool) : Option (List VarSpec) :=
  let funcs := p.funcs.map (fun (x, f) => (x, funcReferences large f)) ++
    p.methods.map fun ((_, m), _, f) => ("." ++ m, funcReferences large f)
  let vars := p.vars.filter (·.value.isSome)
  initOrder vars.length <| vars.map fun v =>
    (v, reach funcs (funcs.length + 1)
      (references large (mentionsOpt v.type ++ mentionsOpt v.value)))

/-- The order in which the variables start. The exact references lie between
the two approximations. When both give the same order, each choice is the
first variable that is ready for the small one and is ready for the large one,
so it is the choice for the exact references too. Otherwise there is no
answer. -/
def startOrder (p : Program) : Option (List VarSpec) := do
  let small ← orderFor p false
  let large ← orderFor p true
  let places (vs : List VarSpec) := vs.map fun v => v.value.map (·.span.start)
  if places small == places large then some small else none

/-- Give the package its variables, then run its `init` functions (Go
specification, "Package initialization"). A reference that the order missed
finds no variable, so it is stuck. -/
def start (p : Program) (fuel : Nat) : M Program := do
  -- A variable without a value has its zero value from the start.
  let p ← (p.vars.filter (·.value.isNone)).foldlM (init := p) fun p v => do
    let t ← ofOption (do typeOf p (← v.type))
    let z ← ofOption (zero p t)
    v.names.foldlM (init := p) fun p x => bind p x t z
  let p ← (← ofOption (startOrder p)).foldlM (init := p) fun p v => do
    let vs ← evalMulti p fuel [p.globals] v.value.toList
    if vs.length != v.names.length then stuck
    (v.names.zip vs).foldlM (init := p) fun p (x, w) => do
      let t ← ofOption (match v.type with
        | some te => typeOf p te
        | none => defaultType p w.2)
      bind p x t (← ofOption (assignable p t w))
  p.inits.forM fun f => do
    let _ ← invoke p fuel f [] false
  return p
where
  bind (p : Program) (x : String) (t : Ty) (v : Val) : M Program := do
    match ← declare [p.globals] x v t with
    | [globals] => return { p with globals }
    | _ => stuck

/-- The `var` specs of a declaration (Go specification, "Variable
declarations"). `var a, b = 1, 2` is two variables, each with its own value. -/
def varSpecs : Decl → List VarSpec
  | .gen (.mk _ "var" specs) => specs.flatMap fun
    | .value _ xs type [] => [{ names := xs, type, value := none }]
    | .value _ xs type es =>
      if xs.length == es.length then
        (xs.zip es).map fun (x, e) => { names := [x], type, value := some e }
      -- One call with several results. `go build` refuses other counts.
      else [{ names := xs, type, value := es.head? }]
    | _ => []
  | _ => []

/-- The declarations of a package, for a run on an implementation. -/
def program (impl : Impl) (decls : List Decl) : Program :=
  let names := decls.flatMap fun
    | .func _ none name .. => [name]
    | .func .. => []
    | .gen (.mk _ _ specs) => specs.flatMap fun
      | .import _ _ name => name.toList
      | .type _ x _ _ => [x]
      | .value _ xs _ _ => xs
  { impl, names
    imports := Eval.packageImports decls
    funcs := decls.filterMap fun
      -- Nothing can refer to a function `init` or `_`.
      | .func _ none name params results body =>
        if name == "init" || name == "_" then none
        else (name, ·) <$> func none params results body
      | _ => none
    inits := decls.filterMap fun
      | .func _ none "init" params results body => func none params results body
      | _ => none
    consts := decls.flatMap fun
      | .gen (.mk _ "const" specs) =>
        (constGroups (!names.contains "iota") 0 none specs).flatMap fun (xs, te, es) =>
          (xs.zip es).filterMap fun (x, e) => if x == "_" then none else some (x, te, e)
      | _ => []
    vars := decls.flatMap varSpecs
    methods := decls.filterMap fun
      | .func _ (some [.mk sp names t tag]) name params results body => do
        let (base, isPtr) ← match stripParens t with
          | .star _ (.ident _ t) => some (t, true)
          | .ident _ t => some (t, false)
          | _ => none
        let f ← func (some (.mk sp names t tag)) params results body
        return ((base, name), isPtr, f)
      | _ => none
    types := decls.flatMap fun
      | .gen (.mk _ "type" specs) => specs.filterMap fun
        | .type _ x t alias => some (x, t, alias)
        | _ => none
      | _ => [] }
where
  func (recv : Option Field) (params : List Field) (results : Option (List Field)) :
      Stmt → Option Func
    | .block _ body =>
      let ps := params.flatMap paramsOf
      let variadic := ps.getLast?.any (·.2 matches .ellipsis ..)
      some {
        params := (recv.toList.flatMap paramsOf ++ ps).map fun
          | (x, .ellipsis sp t) => (x, .sliceType sp t)
          | q => q
        results := (results.getD []).flatMap paramsOf
        variadic, body }
    | _ => none

/-- Start the package on a store, then run the function `name` with the values
of its arguments: the store at the end, and the results or the panic. -/
def run (p : Program) (fuel : Nat) (name : String) (args : List TVal) (m : Store := []) :
    Option (Except Panic (List TVal) × Store) := do
  let f ← p.funcs.lookup name
  let go : M (List TVal) := do
    let p ← start p fuel
    invoke p fuel f args f.variadic
  go.run.run m

end tolean.Go.Run
