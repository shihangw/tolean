import tolean.Sexp
import tolean.Version
import tolean.TypeScript.Edition
import tolean.TypeScript.Syntax.Parser
import tolean.TypeScript.Syntax.Source
import tolean.TypeScript.Elaborate
import tolean.TypeScript.IR
import tolean.TypeScript.IR.Equality
import tolean.TypeScript.Spec.Eval

/-!
Translate one TypeScript module, in Tolean's subset, to Lean 4 definitions that
compute the same values.

The translation is a shallow embedding: each function becomes a `def`, each
interface a `structure`, and local mutation becomes shadowed `let`s. A
`for…of` loop becomes `List.foldl` over the tuple of locals it changes. That is
sound only because the subset rules out aliasing: the only mutable values are
locals the function owns (`let` scalars, and `const` arrays that start as
`[]`), and nothing else can observe them.

`number` is never Lean's `Float`. Definitions become generic over an abstract
number type `N` (`tolean.TypeScript.JSNumber`), and `T | null` becomes
`Option T`, with TypeScript's null narrowing as a `match`.

There is no `tsc` here, so the translator types the subset itself: every
expression gets the type that `tsc` gives it, with the same narrowing on
`null`. Where it cannot tell, it refuses. It refuses everything outside the
subset with a position and a reason; nothing is approximated.

The translator does not write text. It builds the Tolean IR (`IR.lean`),
and the printer there writes it. So the translator is a function from a
syntax tree to the IR, which a theorem can be about.
-/
namespace tolean.TypeScript.Translate

open tolean tolean.TypeScript.Syntax

/-- A type of the subset, after narrowing. -/
inductive Ty where
  | bigint | number | boolean | string | null
  /-- `T | null`, where `T` is not `null` and not nullable. -/
  | nullable (value : Ty)
  /-- The value of an optional field `f?: T`: a `T`, or `undefined` when the
  object has no such field. A nullable `T` retains its own inner option. -/
  | optional (value : Ty)
  | array (elem : Ty)
  /-- An interface of the program: one that the file declares, or one that it
  imports. `args` are the types of a generic interface's type parameters. -/
  | struct (ref : DeclRef) (args : List Ty)
  /-- A literal union of strings, `type T = 'a' | 'b'`, of the program. -/
  | enum (ref : DeclRef)
  /-- A tagged union of interfaces of the program, `type T = A | B`, narrowed
  to the members with the tags `tags`. -/
  | tagged (ref : DeclRef) (tags : List String)
  /-- The type of a tag field, one string literal such as `'circle'`. -/
  | literal (value : String)
  /-- A tuple `[A, B]` of two elements or more. -/
  | tuple (elems : List Ty)
  /-- A type parameter of a generic function, such as `T` in
  `function first<T>(xs: T[]): T | null`. -/
  | param (name : String)
  /-- `Map<K, V>` or `ReadonlyMap<K, V>`, where `K` is a number, a bigint, a string, a
  boolean or a literal union of strings. -/
  | map (key value : Ty)
  /-- `Set<T>` or `ReadonlySet<T>`, where `T` is a type that a map key may
  have. -/
  | set (elem : Ty)
  /-- `Date`, which the subset never changes, so a value stands for it. -/
  | date
  /-- An inferred flagless literal. `RegExp` parameter types stay refused. -/
  | regexp
  /-- A function type `(x: A, y: B) => R`, the type of a parameter that
  holds a function value. Parameter names do not matter. -/
  | fn (params : List Ty) (result : Ty)
deriving Repr, Inhabited

-- `Ty` holds lists of itself, so Lean's derived `BEq` would not reduce in the
-- kernel, which runs the translator for a certificate. These recurse on the
-- type instead.
mutual

def Ty.beq : Ty → Ty → Bool
  | .bigint, .bigint | .number, .number | .boolean, .boolean | .string, .string | .null, .null => true
  | .date, .date => true
  | .regexp, .regexp => true
  | .nullable a, .nullable b | .optional a, .optional b | .array a, .array b => Ty.beq a b
  | .struct a as, .struct b bs => a == b && Ty.beqList as bs
  | .enum a, .enum b => a == b
  | .tagged a ts, .tagged b us => a == b && ts == us
  | .literal a, .literal b => a == b
  | .tuple as, .tuple bs => Ty.beqList as bs
  | .param a, .param b => a == b
  | .map a a', .map b b' => Ty.beq a b && Ty.beq a' b'
  | .set a, .set b => Ty.beq a b
  | .fn as a, .fn bs b => Ty.beqList as bs && Ty.beq a b
  | _, _ => false

def Ty.beqList : List Ty → List Ty → Bool
  | [], [] => true
  | a :: as, b :: bs => Ty.beq a b && Ty.beqList as bs
  | _, _ => false

end

instance : BEq Ty := ⟨Ty.beq⟩

mutual

/-- A value of type `source` has the Lean type of `target` as it is: the same
type, `null` where `T | null` is expected, a union narrowed to some of its
members, or a tuple of such elements. A `T` where `T | null` is expected is
not one: Lean converts a value to `Option T`, but not each element of a pair.
-/
def Ty.sameLean (source target : Ty) : Bool :=
  source == target ||
    match target, source with
    | .nullable _, .null => true
    | .tagged ref tags, .tagged ref' tags' => ref' == ref && tags'.all tags.contains
    | .tuple ts, .tuple ss => Ty.sameLeanList ss ts
    | _, _ => false

def Ty.sameLeanList : List Ty → List Ty → Bool
  | [], [] => true
  | s :: ss, t :: ts => s.sameLean t && Ty.sameLeanList ss ts
  | _, _ => false

end

/-- A value of type `source` can stand where `target` is expected. Arrays and
structures must match exactly. A tuple can stand where each of its elements
has the Lean type of its place: `[null, x]` is a `[T | null, T]`, but a tuple
of type `[T, T]` is not. -/
def Ty.assignableTo (source target : Ty) : Bool :=
  source.sameLean target ||
    match target with
    | .nullable value | .optional value => source == value
    | _ => false

/-- A value of type `source` can be the argument of a parameter of type
`param`. An optional parameter takes a `T` too, which Lean coerces to
`some`. -/
def Ty.passableTo (source param : Ty) : Bool :=
  source.assignableTo param ||
    match param with
    | .optional t => source.assignableTo t
    | _ => false

/-- The type of `c ? a : b`. -/
def Ty.join (a b : Ty) : Option Ty :=
  if a == b then some a
  else match a, b with
    | .null, .nullable t | .nullable t, .null => some (.nullable t)
    | .nullable t, u | u, .nullable t => if t == u then some (.nullable t) else none
    -- A conditional still needs conversions between the nested optional
    -- nullable type and a single nullable or optional branch.
    | .null, .optional _ | .optional _, .null => none
    | .null, t | t, .null => some (.nullable t)
    | _, _ => none

/-- The branches of a narrowed match may join a defined value with an
optional one. The missing branch prints first, so Lean infers `Option`. -/
def Ty.joinOptional (a b : Ty) : Option Ty :=
  (a.join b).orElse fun _ =>
    match a, b with
    | .optional t, u | u, .optional t => if t == u then some (.optional t) else none
    | _, _ => none

/-- The type of the value that an optional field holds when it is set. -/
def Ty.unoptional : Ty → Ty
  | .optional t => t
  | t => t

def Ty.flattenOptional : Ty → Ty
  | .optional (.optional t) => .optional t
  | t => t

def Ty.unnullable : Ty → Ty
  | .nullable t => t
  | t => t

/-- The spread that an object literal starts with, and the properties after
it. -/
def spreadOf : List Property → Option (Expr × List Property)
  | .spread _ base :: rest => some (base, rest)
  | _ => none

/-- The operand of a spread `...e`. -/
def _root_.tolean.TypeScript.Syntax.Expr.spreadArg? : Expr → Option (Span × Expr)
  | .spread sp e => some (sp, e)
  | _ => none

/-- The interface of a value of an interface type, with its type arguments. -/
def Ty.structRef? : Ty → Option (DeclRef × List Ty)
  | .struct ref args => some (ref, args)
  | _ => none

/-- An optional field, or a tag field, which a property after a spread may
not set. -/
def Ty.isMaybeField : Ty → Bool
  | .optional _ | .literal _ => true
  | _ => false

/-- The type of a tag field, one string literal. -/
def Ty.isLiteral : Ty → Bool
  | .literal _ => true
  | _ => false

/-- `T | null`. -/
def Ty.isNullable : Ty → Bool
  | .nullable _ => true
  | _ => false

/-- `null`, `T | null` or an optional value: a type whose values the output
writes with `none`. -/
def Ty.isMaybe : Ty → Bool
  | .null | .nullable _ | .optional _ => true
  | _ => false

/-- The value of an optional field `f?: T`. -/
def Ty.isOptional : Ty → Bool
  | .optional _ => true
  | _ => false

/-- The type of a present nullable or optional value. -/
def Ty.maybeValue? : Ty → Option Ty
  | .nullable t | .optional t => some t
  | _ => none

/-- A primitive that `===` compares by value and the output compares with `=`. -/
def Ty.isEqPrimitive : Ty → Bool
  | .boolean | .string | .bigint | .enum _ => true
  | _ => false

/-- An object, which `===` compares by identity. A tuple is an array. -/
def Ty.isObject : Ty → Bool
  | .array _ | .struct .. | .tagged .. | .tuple _ | .map .. | .set _ | .date | .regexp => true
  | _ => false

/-- A value that is or may be an object, which a function that receives it
could change. -/
def Ty.holdsObject : Ty → Bool
  | .nullable t | .optional t => t.holdsObject
  | t => t.isObject

/-- A function type, `(x: A) => R`. -/
def Ty.isFn : Ty → Bool
  | .fn .. => true
  | _ => false

/-- The element types of a tuple type. -/
def Ty.tupleElems? : Ty → Option (List Ty)
  | .tuple ts => some ts
  | _ => none

/-- What `typeof` gives for a value of type `t`, when `t` is a primitive type
that a union of primitive types may have as a member. -/
def Ty.typeOf? : Ty → Option String
  | .bigint => some "bigint"
  | .number => some "number"
  | .boolean => some "boolean"
  | .string => some "string"
  | _ => none

mutual

/-- The Lean type that the output gives a value of type `t`. -/
def Ty.lean : Ty → IR.Ty
  | .bigint => .int
  | .number => .number
  | .boolean => .bool
  | .string => .string
  | .null => .null
  | .nullable t => .option t.lean
  | .optional t => .optional t.lean
  | .array t => .list t.lean
  | .struct ref [] => .struct ref
  | .struct ref (a :: as) => .app ref (Ty.leanList (a :: as))
  | .enum ref => .enum ref
  | .tagged ref _ => .tagged ref
  | .literal value => .tag value
  | .tuple ts => .tuple (Ty.leanList ts)
  | .param name => .param name
  | .map k v => .map k.lean v.lean
  | .set t => .set t.lean
  | .date => .date
  | .regexp => .regexp
  | .fn ps r => .fn (Ty.leanList ps) r.lean

def Ty.leanList : List Ty → List IR.Ty
  | [] => []
  | t :: ts => t.lean :: Ty.leanList ts

end

/-- `t` names a type parameter. -/
def Ty.isGeneric (t : Ty) : Bool := !t.lean.typeVars.isEmpty

/-- The type that the context expects of a value where `t` is expected, while
the type parameters that `t` names are not fixed yet: `t` itself when it names
none, and a tuple's shape, so that an array literal is still read as a tuple.
Each element of the tuple is then read on its own terms. -/
def Ty.callExpected (t : Ty) : Option Ty :=
  if !t.isGeneric then some t
  else if t matches .tuple _ then some t
  else none

/-- A type that a type parameter may stand for. `T | null` stands for one
Lean type, `Option T`, so `T` may not be nullable itself: `Option (Option U)`
has two values where JS has one `null`. A tag literal is not a type of its
own in the output. -/
def Ty.bindable : Ty → Bool
  | .null | .nullable _ | .optional _ | .literal _ => false
  | _ => true

mutual

/-- `t` with each type parameter that `sol` gives a type replaced by it. -/
def Ty.subst (sol : List (String × Ty)) : Ty → Ty
  | .param name => (sol.lookup name).getD (.param name)
  | .nullable t => .nullable (t.subst sol)
  | .optional t => .optional (t.subst sol)
  | .array t => .array (t.subst sol)
  | .tuple ts => .tuple (Ty.substList sol ts)
  | .struct ref args => .struct ref (Ty.substList sol args)
  | .map k v => .map (k.subst sol) (v.subst sol)
  | .set t => .set (t.subst sol)
  | t => t

def Ty.substList (sol : List (String × Ty)) : List Ty → List Ty
  | [] => []
  | t :: ts => t.subst sol :: Ty.substList sol ts

end

mutual

/-- The free type parameters, in traversal order. -/
def Ty.parameters : Ty → List String
  | .param name => [name]
  | .nullable t | .optional t | .array t | .set t => t.parameters
  | .tuple ts | .struct _ ts => Ty.parametersList ts
  | .map k v => k.parameters ++ v.parameters
  | .fn ps r => Ty.parametersList ps ++ r.parameters
  | .bigint | .number | .boolean | .string | .null | .enum _ | .tagged _ _ | .literal _
  | .date | .regexp => []

def Ty.parametersList : List Ty → List String
  | [] => []
  | t :: ts => t.parameters ++ Ty.parametersList ts

end

mutual

/-- The type names a declaration of this file, which Lean writes without an
imported namespace. A field binder could hide such a name in a later field. -/
def Ty.namesDecl (file name : String) : Ty → Bool
  | .struct r rs => (r.file == file && r.name == name) || Ty.namesDeclList file name rs
  | .enum r | .tagged r _ => r.file == file && r.name == name
  | .nullable t | .optional t | .array t | .set t => t.namesDecl file name
  | .tuple ts => Ty.namesDeclList file name ts
  | .map k v => k.namesDecl file name || v.namesDecl file name
  | .fn ps r => Ty.namesDeclList file name ps || r.namesDecl file name
  | .bigint | .number | .boolean | .string | .null | .literal _ | .param _ | .date | .regexp => false

def Ty.namesDeclList (file name : String) : List Ty → Bool
  | [] => false
  | t :: ts => t.namesDecl file name || Ty.namesDeclList file name ts

end

mutual

/-- `sol`, the types found so far for the type parameters of a call, with the
ones that an argument of type `t` gives for a parameter of type `pattern`. A
parameter of type `T | null` takes `null` without fixing `T`. -/
def Ty.unify (sol : List (String × Ty)) : Ty → Ty → List (String × Ty)
  | .param name, t => if (sol.lookup name).isNone && t.bindable then sol ++ [(name, t)] else sol
  | .nullable p, .nullable t => Ty.unify sol p t
  | .nullable p, t => Ty.unify sol p t
  | .optional p, .optional t => Ty.unify sol p t
  -- An optional parameter takes a value of its type too, which fixes the type
  -- parameters as the type would.
  | .optional p, t => Ty.unify sol p t
  | .array p, .array t => Ty.unify sol p t
  | .tuple ps, .tuple ts | .struct _ ps, .struct _ ts => Ty.unifyList sol ps ts
  | .map pk pv, .map tk tv => Ty.unify (Ty.unify sol pk tk) pv tv
  | .set p, .set t => Ty.unify sol p t
  | _, _ => sol

def Ty.unifyList (sol : List (String × Ty)) : List Ty → List Ty → List (String × Ty)
  | p :: ps, t :: ts => Ty.unifyList (Ty.unify sol p t) ps ts
  | _, _ => sol

end

mutual

/-- Alias expansion collapses repeated null unions and refuses mixed null unions.
Function type
substitution keeps the wrapper shape of the generic Lean function. -/
def Ty.normalizeNulls : Ty → Option Ty
  | .nullable t => do
    match ← t.normalizeNulls with
    | .optional _ => none
    | .null => some .null
    | .nullable value => some (.nullable value)
    | value => some (.nullable value)
  | .optional t => do
    match ← t.normalizeNulls with
    | .nullable _ | .null => none
    | .optional value => some (.optional value)
    | value => some (.optional value)
  | .array t => return .array (← t.normalizeNulls)
  | .tuple ts => return .tuple (← Ty.normalizeNullsList ts)
  | .struct ref args => return .struct ref (← Ty.normalizeNullsList args)
  | .map k v => return .map (← k.normalizeNulls) (← v.normalizeNulls)
  | .set t => return .set (← t.normalizeNulls)
  | t => some t

def Ty.normalizeNullsList : List Ty → Option (List Ty)
  | [] => some []
  | t :: ts => return (← t.normalizeNulls) :: (← Ty.normalizeNullsList ts)

end

/-- A tagged union of the program, with the file that declares it: a union
of interfaces, `type T = A | B`, or a union of primitive types,
`type T = string | bigint`. `members` maps each tag to the type of its
member. Each interface of a union of interfaces has the field `field`, whose
type is one string literal, the tag. A union of primitive types has no
`field`, and the tag of each member is the `typeof` of its values. -/
structure UnionInfo where
  file : String
  name : String
  exported : Bool := false
  field : Option String
  members : List (String × Ty)

def UnionInfo.ref (i : UnionInfo) : DeclRef := ⟨i.file, i.name⟩

/-- The type of the binding of a catch handler that reads it. No source type
has this name, and code may read only `e.name` and `e instanceof RangeError`
of it. -/
def caughtTy : Ty := .param "%caught"

/-- How a name in scope may be used. Only `let`, `array` and `map` locals
change. An `array` or a `map` local is owned: the function made it, and
nothing else holds it. A `map` local holds a map or a set. -/
inductive Binding where
  | param | const | «let» | array | map
  /-- A local function, which code may only call (`LocalFn`). -/
  | fn
deriving BEq, Repr, Inhabited

structure Local where
  name : String
  binding : Binding
  type : Ty

/-- An interface of the program, with the file that declares it. -/
structure StructInfo where
  file : String
  name : String
  exported : Bool := false
  /-- The type parameters of a generic interface, which its field types name. -/
  typeParams : List String := []
  fields : List (String × Ty)
  /-- Anonymous shapes share their identity when their resolved fields agree.
  Named interfaces retain their existing nominal identity. -/
  anonymous : Bool := false
  /-- For `type T = Record<K, V>`, the literal union `K`, whose strings are
  the fields. An index `r[k]` with a key of type `K` reads one. -/
  key : Option DeclRef := none

def StructInfo.ref (i : StructInfo) : DeclRef := ⟨i.file, i.name⟩

/-- The fields of the interface where its type parameters are `args`. -/
def StructInfo.fieldsAt (i : StructInfo) (args : List Ty) : List (String × Ty) :=
  i.fields.map fun (f, t) => (f, t.subst (i.typeParams.zip args))

/-- Insert a field in name order. These structural recursors, unlike the
well-founded library merge sort, compute inside `decide +kernel`. Objects
have few fields, and this order is used only for shape keys. -/
def insertInlineField (field : String × Ty) : List (String × Ty) → List (String × Ty)
  | [] => [field]
  | head :: tail =>
    if field.1 ≤ head.1 then field :: head :: tail else head :: insertInlineField field tail

def orderedInlineFields : List (String × Ty) → List (String × Ty)
  | [] => []
  | field :: fields => insertInlineField field (orderedInlineFields fields)

/-- A structural key uses field names in sorted order and replaces captured
parameters by their positions. The markers occur only in keys, never in Lean
output or in a source scope. -/
def inlineShapeKey (fields : List (String × Ty)) : List (String × Ty) :=
  let fields := orderedInlineFields fields
  let params := (fields.flatMap (·.2.parameters)).eraseDups
  let markers := (List.range params.length).map fun n => Ty.param s!"${n}"
  fields.map fun (name, type) => (name, type.subst (params.zip markers))

/-- Instantiate a previously declared generic anonymous shape only when all
its fields then agree exactly. This does not coerce or drop any value. -/
def StructInfo.inlineInstance? (info : StructInfo) (fields : List (String × Ty)) : Option (List Ty) := do
  if info.typeParams.isEmpty then none else do
    let actual := orderedInlineFields fields
    let pattern := orderedInlineFields info.fields
    let solution := (pattern.zip actual).foldl (fun sol (p, a) => Ty.unify sol p.2 a.2) []
    let args ← info.typeParams.mapM fun param => List.lookup param solution
    if args.all Ty.bindable &&
        orderedInlineFields (info.fieldsAt args) == actual then
      some args
    else none

/-- A function of the program, with the file that declares it. -/
structure FnInfo where
  file : String
  name : String
  exported : Bool := false
  /-- The type parameters of a generic function, which its parameter types
  and its result type name. -/
  typeParams : List String := []
  params : List Ty
  ret : Ty
  /-- The function can throw, so its output returns `Except JSError R`. -/
  throws : Bool := false
  /-- The hoisting (`Eval.hoistThrows`) knows that the function can throw, so a
  call of it may stand inside a larger expression. It does not know a
  function that throws only through an imported function. -/
  hoists : Bool := false
  /-- A normal-completion map borrow returns the parameters at these
  indices, in order, instead of void. -/
  borrow : Option (List Nat) := none
  /-- The type of the value that a borrowing function returns besides its
  maps, if it returns one. -/
  borrowValue : Option Ty := none
  /-- The name that the file `file` declares the function under, when the
  function is known here under another name: `import { f as g }`, or
  `export { f as g }`. -/
  declName : Option String := none

def FnInfo.ref (f : FnInfo) : DeclRef := ⟨f.file, f.declName.getD f.name⟩

/-- The function `f` known under the name `name`: the same declaration. -/
def FnInfo.rename (f : FnInfo) (name : String) : FnInfo :=
  { f with name, declName := some f.ref.name }

@[simp] theorem FnInfo.ref_rename (f : FnInfo) (name : String) : (f.rename name).ref = f.ref := rfl

/-- An immutable module binding. Imports keep its defining declaration even
when the local binding or an intermediate re-export uses another name. -/
structure ConstantInfo where
  file : String
  name : String
  type : Ty
  exported : Bool := false
  declName : Option String := none

def ConstantInfo.ref (c : ConstantInfo) : DeclRef :=
  ⟨c.file, c.declName.getD c.name⟩

def ConstantInfo.rename (c : ConstantInfo) (name : String) : ConstantInfo :=
  { c with name, declName := some c.ref.name }

/-- An error class of the file, `class C extends Error`: the parameters of
its constructor, each with its type and whether `readonly` makes it a field,
in order. A class without a constructor has no parameters; `new C(m)` then
takes only the message. -/
structure ClassInfo where
  file : String
  name : String
  exported : Bool := false
  /-- The class declares a constructor. Without one, `new C(m)` takes only
  the message. -/
  hasCtor : Bool := false
  runtimeName : Option String := none
  params : List (String × Ty × Bool)
  /-- The constructor as the source declares it, which a file that imports
  the class hoists a `throw` of it with, as the declaring file does. -/
  ctor : Option ErrorCtor := none
  /-- The name that `file` declares the class under. `name` is the name that
  code uses, which an import or a re-export with `as` changes. The class is
  the same wherever it goes: `file` and `declared` are its origin. -/
  declared : String := name

/-- The name of the case of the `Thrown` of the file `file` for the class
`k`. A class that `file` declares has a case with its own name. An imported
class has a case named by its origin, the declaring file's path and the
declared name with a colon between them, such as `errors.ts:ShipError`. No
name of a class has a colon, so two origins never share a case, and no
imported case has the name of a class of the file. -/
def ClassInfo.caseName (file : String) (k : ClassInfo) : String :=
  IR.caseIn (some ⟨k.file, k.declared⟩) file

/-- The class's origin: the file that declares it and the name it has there.
The interpreter's errors of the class carry it. -/
def ClassInfo.origin (k : ClassInfo) : DeclRef := ⟨k.file, k.declared⟩

/-- The fields of an error of the class, with their types: the `readonly`
parameters, in order. -/
def ClassInfo.fields (c : ClassInfo) : List (String × Ty) :=
  (c.params.filterMap fun (n, t, ro) => if ro then some (n, t) else none) ++
    c.runtimeName.toList.map (fun _ => ("name", .string))

def ClassInfo.errorMarks (c : ClassInfo) : List (Option String) :=
  some "message" :: (c.params.map fun (n, _, ro) => if ro then some n else none) ++
    c.runtimeName.toList.map (fun _ => some "name")

def ClassInfo.errorArgs (c : ClassInfo) (message : IR.Expr) (args : List IR.Expr) : List IR.Expr :=
  message :: args ++ c.runtimeName.toList.map IR.Expr.string


/-- A string enum whose members code may read, such as `Color.Red`: its
name in the file, its declaration, and the name and the string of each
member. -/
structure EnumValue where
  name : String
  ref : DeclRef
  members : List (String × String)

/-- A function that the body of the function being translated declares. The
translator lifts it out: the output declares it before that function, under
the name `ref`, with the locals around it that its body names as parameters
in front of its own. -/
structure LocalFn where
  name : String
  ref : DeclRef
  /-- The locals of the function around it that its body names, as they were
  where it is declared. -/
  captured : List Local
  /-- The captured `let` locals that its body changes. The lifted function
  returns their tuple, and each call binds them again. -/
  changes : List String
  /-- Its own parameters. -/
  params : List Local
  /-- What it returns, or `none` when it returns nothing (`void`). -/
  ret : Option Ty
  body : Stmt
  /-- The lifted body as the declaration translated it, so that each call can
  check that it translates it the same way. -/
  translated : Option IR.Body := none
  /-- The return type as the source writes it. -/
  retType : Option TypeExpr := none

/-- An arrow function that the translator gave a function value (plan step
33), as `fnValueBody` translated it: the fuel, the parameter types and the
result type of its function type, its parameters without the mark, its body,
and the locals that it copies. A function's translation ends by translating
each one again from this, so that a proof knows how the output of each arrow
function was made (`checkFnValues`). -/
structure FnValueScope where
  fuel : Nat
  types : List Ty
  result : Ty
  params : List Param
  body : Stmt
  locals : List Local

/-- The names in scope, in the order they were declared, and the functions
that a call may name. -/
structure Env where
  locals : List Local := []
  constants : List ConstantInfo := []
  functions : List FnInfo := []
  /-- The tagged unions whose tags a test may read. -/
  unions : List UnionInfo := []
  /-- The string enums whose members code may read: the file's own, and the
  ones it imports without `type`. -/
  enums : List EnumValue := []
  /-- The error classes of the file, which a `throw` may make an error of. -/
  classes : List ClassInfo := []
  /-- The local functions in scope, each also a local with the binding `fn`. -/
  localFns : List LocalFn := []
  /-- The file of the function being translated, which a function value
  names. -/
  file : String := ""

/-- Each local function in scope, with the locals that a call of it changes. -/
def Env.fnChanges (env : Env) : List (String × List String) := env.localFns.map fun f => (f.name, f.changes)

def Env.lookup (env : Env) (name : String) : Option Local := env.locals.find? (·.name == name)

def Env.has (env : Env) (name : String) : Bool := (env.lookup name).isSome

/-- The parameter types and the result type of the local `name`, when it
holds a function value. -/
def Env.fnParam? (env : Env) (name : String) : Option (List Ty × Ty) :=
  match (env.lookup name).map (·.type) with
  | some (Ty.fn ps r) => some (ps, r)
  | _ => none

/-- The leftmost operand of a chain of binary operators. -/
def leftmostOperand : Expr → Expr
  | .binary _ _ l _ => leftmostOperand l
  | e => e

/-- `e` is an operand that TypeScript lets `as const` apply to (TS1355): a
string, number, bigint or boolean literal, `-` right on a number or bigint
literal, `+` right on a number literal (TypeScript refuses `+1n`), an array or object literal, a template literal, a member of
an enum that `env` names, or one of these in parentheses. The lexer reads a
template literal with a substitution as `("a" + (e))`, with a made-up
`(` at the backtick, so the parentheses start where their first string does,
which written parentheses cannot. -/
def asConstOperand (env : Env) : Expr → Bool
  | .paren sp e =>
    (match leftmostOperand e with
      | .string ss _ => ss.start == sp.start
      | _ => false) || asConstOperand env e
  | .number .. | .bigint .. | .string .. | .bool .. | .array .. | .object .. => true
  | .unary _ .neg (.number ..) | .unary _ .neg (.bigint ..)
  | .unary _ .plus (.number ..) => true
  | .member _ (.ident _ n) _ | .index _ (.ident _ n) (.string ..) =>
    !env.has n && env.enums.any (·.name == n)
  | _ => false

/-- Why `as const` on an operand that is not a literal leaves the subset. -/
def asConstMessage : String :=
  "'as const' applies only to a literal, such as an array, an object, a string or a number, or to an enum member, as TypeScript requires (TS1355)"

def Env.add (env : Env) (l : Local) : Env := { env with locals := env.locals ++ [l] }

/-- `name` has the type `type` from here on, as after `x !== null`. -/
def Env.narrow (env : Env) (name : String) (type : Ty) : Env :=
  { env with locals := env.locals.map fun l => if l.name == name then { l with type } else l }

/-- A new local or a narrower type keeps the local functions in scope. -/
@[simp] theorem Env.fnChanges_add (env : Env) (l : Local) : (env.add l).fnChanges = env.fnChanges := rfl

@[simp] theorem Env.fnChanges_narrow (env : Env) (name : String) (type : Ty) :
    (env.narrow name type).fnChanges = env.fnChanges := rfl

/-- A literal union of strings of the program, `type T = 'a' | 'b'`, with the
file that declares it and its strings in the order of the source. A string
enum, `enum T { A = 'a', B = 'b' }`, is one too, with the name and the
string of each member in `named`. -/
structure EnumInfo where
  file : String
  name : String
  exported : Bool := false
  members : List String
  named : Option (List (String × String)) := none
  /-- The name that the file `file` declares the enum under, when the enum
  is known here under another name, as for a function. -/
  declName : Option String := none

def EnumInfo.ref (i : EnumInfo) : DeclRef := ⟨i.file, i.declName.getD i.name⟩

/-- The enum `i` known under the name `name`. -/
def EnumInfo.rename (i : EnumInfo) (name : String) : EnumInfo :=
  { i with name, declName := some i.ref.name }

@[simp] theorem EnumInfo.ref_rename (i : EnumInfo) (name : String) : (i.rename name).ref = i.ref := rfl

/-- A type alias of the program, `type T = U`, with the file that declares
it. `type` is the type of `U`, which the translator writes wherever the
source names `T`. -/
structure AliasInfo where
  file : String
  name : String
  exported : Bool := false
  /-- The type parameters of a generic alias, which `type` may name. -/
  typeParams : List String := []
  type : Ty

/-- The translated comparator and the lexical values its statement binds. -/
structure SortObligation where
  span : Span
  param : String
  other : String
  elem : IR.Ty
  body : IR.Expr
  scope : List (String × IR.Ty)

def SortObligation.key (s : Span) : String :=
  s!"sort obligation at {s.start.line}:{s.start.col}"

def SortObligation.name (s : Span) : String :=
  s!"«{SortObligation.key s}»"

mutual
/-- Read requirements from the translated tree, because isolated declaration
translation restores its temporary state. -/
def exprSortObligations : IR.Expr → List SortObligation
  | .const _ => []
  | .listMethod method items callback info =>
    exprSortObligations items ++ exprSortObligations callback.body ++
      (match method with
       | .sortWith other =>
         if info.sortObligation then
            ((callback.param? 0).map fun (param, elem) =>
              { span := info.span, param, other, elem, body := callback.body, scope := info.scope }).toList
         else []
       | _ => [])
  | .listFold items init ⟨_, body⟩ _ =>
    exprSortObligations items ++ exprSortObligations init ++ exprSortObligations body
  | .field a _ _ | .propNot a | .not a | .neg a | .isNone a | .isSome a | .decide a | .push _ a
  | .update _ _ a | .inject _ _ a | .ascribe a _ | .proj a _ _ => exprSortObligations a
  | .ite a b c => exprSortObligations a ++ exprSortObligations b ++ exprSortObligations c
  | .matchNull _ a b _ | .letIn _ a b | .coalesce a b _ | .intOp _ a b | .order _ a b | .division _ a b
  | .eq a b | .ne a b | .propAnd a b | .propOr a b | .and a b | .or a b =>
    exprSortObligations a ++ exprSortObligations b
  | .call _ args | .list args _ | .ext _ args | .tuple args => exprListSortObligations args
  | .struct fields _ _ => fieldSortObligations fields
  | .structUpdate base fields => exprSortObligations base ++ fieldSortObligations fields
  | .int _ | .none | .bool _ | .string _ | .var _ | .enumCase .. | .tagValue _ => []

def exprListSortObligations : List IR.Expr → List SortObligation
  | [] => []
  | e :: es => exprSortObligations e ++ exprListSortObligations es

def fieldSortObligations : List (String × IR.Expr) → List SortObligation
  | [] => []
  | (_, e) :: es => exprSortObligations e ++ fieldSortObligations es
end

def bodySortObligations : IR.Body → List SortObligation
  | .handle attempt _ handler => bodySortObligations attempt ++ bodySortObligations handler
  | .value e | .exit e _ | .throw e => exprSortObligations e
  | .state _ | .yield .. | .done .. => []
  | .let _ e rest | .letTuple _ e rest | .letLifted _ e rest =>
    exprSortObligations e ++ bodySortObligations rest
  | .letArray _ _ elems rest => exprListSortObligations elems ++ bodySortObligations rest
  | .ite c a b => exprSortObligations c ++ bodySortObligations a ++ bodySortObligations b
  | .matchNull _ _ a b | .matchTag _ _ _ _ _ a b | .letState _ a b =>
    bodySortObligations a ++ bodySortObligations b
  | .fold _ _ body items rest _ =>
    exprSortObligations items ++ bodySortObligations body ++ bodySortObligations rest
  | .bind _ _ args rest | .bindLift _ _ args _ rest | .letBorrow _ _ _ _ _ args rest =>
    exprListSortObligations args ++ bodySortObligations rest
  | .letCall _ _ _ value _ _ _ body args rest =>
    exprSortObligations value ++ bodySortObligations body ++
      exprListSortObligations args ++ bodySortObligations rest

/-- Whether an exported name means a value, a type or both, as TypeScript's
`SymbolFlags` tell them apart. A string enum is both: an object that code
reads and the type of its members. -/
inductive Namespace where
  | value
  | type
  | both
  deriving DecidableEq, Repr

/-- What an exported declaration is, with what a translation that uses it
needs to know about it. -/
inductive DeclarationKind where
  | function (info : FnInfo)
  | constant (info : ConstantInfo)
  | «interface» (info : StructInfo)
  | alias (info : AliasInfo)
  | enum (info : EnumInfo)
  | union (info : UnionInfo)
  | errorClass (info : ClassInfo)
  /-- An ordinary class. The file offers its parts as declarations of their
  own: its interface, its constructor function and its method functions. This
  entry tells an importer which of them make up the class, and the elaboration
  of the importing file replaces the class's name with them. -/
  | «class» (info : Elaborate.ClassExport)

/-- The file that declares a declaration, and the name it declares it under.
A re-export and an import under another name keep it. -/
abbrev DeclarationOrigin := DeclRef

/-- The name that the table offers a declaration of this kind under. -/
def DeclarationKind.name : DeclarationKind → String
  | .function info => info.name
  | .constant info => info.name
  | .interface info => info.name
  | .alias info => info.name
  | .enum info => info.name
  | .union info => info.name
  | .errorClass info => info.name
  | .class info => info.name

/-- The word that a message uses for a declaration of this kind. -/
def DeclarationKind.word : DeclarationKind → String
  | .function _ => "function"
  | .constant _ => "constant"
  | .interface _ => "interface"
  | .alias _ => "type alias"
  | .enum info => if info.named.isSome then "string enum" else "union of string literals"
  | .union _ => "tagged union"
  | .errorClass _ => "error class"
  | .class _ => "class"

/-- The article before `word`. -/
def DeclarationKind.article : DeclarationKind → String
  | .interface _ | .errorClass _ => "an"
  | _ => "a"

/-- Which meanings a name of this kind has. -/
def DeclarationKind.«namespace» : DeclarationKind → Namespace
  | .function _ | .constant _ => .value
  | .interface _ | .alias _ | .union _ => .type
  | .enum info => if info.named.isSome then .both else .type
  | .errorClass _ => .both
  | .class _ => .both

/-- The declaration that a name of this kind stands for. `rename` keeps the
reference of a function, a constant and an enum. So a re-export keeps the
origin, and so does an import under another name, and the identity survives
a chain. -/
def DeclarationKind.origin : DeclarationKind → DeclarationOrigin
  | .function info => info.ref
  | .constant info => info.ref
  | .interface info => ⟨info.file, info.name⟩
  | .alias info => ⟨info.file, info.name⟩
  | .enum info => info.ref
  | .union info => ⟨info.file, info.name⟩
  | .errorClass info => info.origin
  | .class info => info.origin

/-- Whether another file may import a declaration of this kind by name. The
table also holds the private interfaces, enums and unions that an exported
declaration names, so that an importer can read and build their fields.
These keep `exported := false`. -/
def DeclarationKind.importable : DeclarationKind → Bool
  | .interface info => info.exported
  | .enum info => info.exported
  | .union info => info.exported
  | .errorClass info => info.exported
  -- The translator never resolves the class itself: the elaboration has
  -- replaced each import of it with its parts, which the table offers.
  | .class _ => false
  | _ => true

/-- A declaration that a file offers to the files that import from it. Its
name, namespace and origin are functions of its kind, so they cannot
disagree with it. -/
structure Declaration where
  kind : DeclarationKind

namespace Declaration

/-- The name that the table offers the declaration under: its key. -/
def name (d : Declaration) : String := d.kind.name

/-- Whether the name means a value, a type or both. -/
def «namespace» (d : Declaration) : Namespace := d.kind.«namespace»

/-- The file that declares the declaration and the name it has there. -/
def origin (d : Declaration) : DeclarationOrigin := d.kind.origin

/-- Whether another file may import the declaration by name. -/
def importable (d : Declaration) : Bool := d.kind.importable

end Declaration

/-- Whether a name with the meanings `have` answers a request for `want`. A
request for both takes a name with both meanings. -/
def Namespace.serves : Namespace → Namespace → Bool
  | .both, _ => true
  | .value, .value => true
  | .type, .type => true
  | _, _ => false

/-- The table of a file's exports. Constants come first, then type aliases,
enums, functions, unions, interfaces and error classes. A lookup takes the
first entry with the name in the namespace it asks for, so this order decides
between two entries that share a name and a namespace. -/
def exportEntries (constants : List ConstantInfo) (functions : List FnInfo)
    (structs : List StructInfo) (aliases : List AliasInfo) (enums : List EnumInfo)
    (unions : List UnionInfo) (classes : List ClassInfo) (ordinary : List Elaborate.ClassExport := []) :
    List Declaration :=
  constants.map (fun info => ⟨.constant info⟩) ++
    aliases.map (fun info => ⟨.alias info⟩) ++
    enums.map (fun info => ⟨.enum info⟩) ++
    functions.map (fun info => ⟨.function info⟩) ++
    unions.map (fun info => ⟨.union info⟩) ++
    structs.map (fun info => ⟨.interface info⟩) ++
    classes.map (fun info => ⟨.errorClass info⟩) ++
    ordinary.map (fun info => ⟨.class info⟩)

/-- What a file offers its importers, and the obligations its output states. -/
structure ModuleExports where
  /-- The declarations that the file offers, each under its own name. -/
  entries : List Declaration := []
  usesNumber : Bool := false
  /-- The name under which its declarations bind the number type. -/
  numberVar : String := "N"
  /-- The edition that it is translated for. A file may import from it only
  when the file's own edition is at least as new. -/
  target : Edition := .default
  /-- The file has a `Thrown`: it declares error classes, imports one that
  its code names, or calls a function of another file that throws one. Its
  functions that can throw then return `Except Thrown R` for its own
  `Thrown`, and a file that calls one of them lifts the error into its own. -/
  errorClasses : Bool := false
  /-- The classes that the file's `Thrown` has a case for, in its order after
  `error`, each with its origin. A file that calls one of its functions that
  can throw gets a case for each of them. -/
  thrown : List ClassInfo := []
  sortObligations : List SortObligation := []

namespace ModuleExports

/-- The constants of the table, in its order. -/
def constants (e : ModuleExports) : List ConstantInfo :=
  e.entries.filterMap fun d => match d.kind with | .constant info => some info | _ => none

/-- The functions of the table, in its order. -/
def functions (e : ModuleExports) : List FnInfo :=
  e.entries.filterMap fun d => match d.kind with | .function info => some info | _ => none

/-- The interfaces of the table, in its order. -/
def structs (e : ModuleExports) : List StructInfo :=
  e.entries.filterMap fun d => match d.kind with | .interface info => some info | _ => none

/-- The type aliases of the table, in its order. -/
def aliases (e : ModuleExports) : List AliasInfo :=
  e.entries.filterMap fun d => match d.kind with | .alias info => some info | _ => none

/-- The enums of the table, in its order. -/
def enums (e : ModuleExports) : List EnumInfo :=
  e.entries.filterMap fun d => match d.kind with | .enum info => some info | _ => none

/-- The unions of the table, in its order. -/
def unions (e : ModuleExports) : List UnionInfo :=
  e.entries.filterMap fun d => match d.kind with | .union info => some info | _ => none

/-- The error classes of the table, in its order. -/
def classes (e : ModuleExports) : List ClassInfo :=
  e.entries.filterMap fun d => match d.kind with | .errorClass info => some info | _ => none

/-- The error class that the table offers as `name`. Only an error class
answers, whatever else has the name, so that the translator and the
interpreter (`Eval.resolveExportErrorClass`) look for the same thing. -/
def errorClass? (e : ModuleExports) (name : String) : Option ClassInfo :=
  e.classes.find? fun k => k.name == name && k.exported

/-- The error class that the table offers as `name`: the name that its file
declares it under, and its constructor. -/
def errorClassCtor? (e : ModuleExports) (name : String) : Option (DeclRef × Option ErrorCtor) :=
  (e.errorClass? name).map fun k => (k.origin, k.ctor)

/-- The ordinary class that the table offers as `name`. -/
def classExport? (e : ModuleExports) (name : String) : Option Elaborate.ClassExport :=
  e.entries.findSome? fun d => match d.kind with
    | .class info => if info.name == name then some info else none
    | _ => none

/-- The first entry of the table whose key is `name`, which has a meaning in
the namespace `space`, and which another file may name in an import. -/
def find? (e : ModuleExports) (space : Namespace) (name : String) : Option Declaration :=
  e.entries.find? fun d => d.name == name && d.importable && d.«namespace».serves space

/-- The declaration that an import or a re-export of `name` names, in the
namespace `space`: a name with `type` asks for a type, and a name without it
for a value. A request for `.both` takes a value before a type. Every import
and re-export finds its declaration here. -/
def resolve (e : ModuleExports) (space : Namespace) (name : String) : Option DeclarationKind :=
  match space with
  | .both => ((e.find? .value name).orElse fun _ => e.find? .type name).map (·.kind)
  | space => (e.find? space name).map (·.kind)

/-- The constant that a value import of `name` names, if it names one. -/
def constant? (e : ModuleExports) (name : String) : Option ConstantInfo :=
  match e.resolve .value name with
  | some (.constant info) => some info
  | _ => none

/-- The function that a value import of `name` names, if it names one. -/
def function? (e : ModuleExports) (name : String) : Option FnInfo :=
  match e.resolve .value name with
  | some (.function info) => some info
  | _ => none

/-- The string enum that a value import of `name` names, with the name and
the string of each member. -/
def stringEnum? (e : ModuleExports) (name : String) : Option (EnumInfo × List (String × String)) :=
  match e.resolve .value name with
  | some (.enum info) => info.named.map (info, ·)
  | _ => none

/-- The origin of the constant that a value import of `name` names: the
declaration that a read of it reaches, whatever name the import binds. -/
def constantOrigin? (e : ModuleExports) (name : String) : Option DeclarationOrigin :=
  (e.find? .value name).bind fun d => match d.kind with
    | .constant _ => some d.origin
    | _ => none

end ModuleExports

section

private theorem filterMap_to_none {α β : Type} (l : List α) : l.filterMap (fun _ => (none : Option β)) = [] := by
  induction l <;> simp_all

variable {constants : List ConstantInfo} {functions : List FnInfo} {structs : List StructInfo}
  {aliases : List AliasInfo} {enums : List EnumInfo} {unions : List UnionInfo} {classes : List ClassInfo}
  {ordinary : List Elaborate.ClassExport} {e : ModuleExports}

/-- A table that `exportEntries` builds gives back the constants it was built from. -/
theorem constants_of_entries (h : e.entries = exportEntries constants functions structs aliases enums unions classes ordinary) :
    e.constants = constants := by
  simp [ModuleExports.constants, h, exportEntries, List.filterMap_append,
    List.filterMap_map, Function.comp_def, filterMap_to_none]

/-- A table that `exportEntries` builds gives back its functions. -/
theorem functions_of_entries (h : e.entries = exportEntries constants functions structs aliases enums unions classes ordinary) :
    e.functions = functions := by
  simp [ModuleExports.functions, h, exportEntries, List.filterMap_append,
    List.filterMap_map, Function.comp_def, filterMap_to_none]

/-- A table that `exportEntries` builds gives back its enums. -/
theorem enums_of_entries (h : e.entries = exportEntries constants functions structs aliases enums unions classes ordinary) :
    e.enums = enums := by
  simp [ModuleExports.enums, h, exportEntries, List.filterMap_append,
    List.filterMap_map, Function.comp_def, filterMap_to_none]

/-- A table that `exportEntries` builds gives back its error classes. -/
theorem classes_of_entries (h : e.entries = exportEntries constants functions structs aliases enums unions classes ordinary) :
    e.classes = classes := by
  simp [ModuleExports.classes, h, exportEntries, List.filterMap_append,
    List.filterMap_map, Function.comp_def, filterMap_to_none]

/-- In a table that `exportEntries` builds, the constants come first, so the
constant that a value import of a name finds is the first constant with that
name. -/
theorem constant?_of_entries {name : String}
    (h : e.entries = exportEntries constants functions structs aliases enums unions classes ordinary) :
    e.constant? name = constants.find? (·.name == name) := by
  unfold ModuleExports.constant? ModuleExports.resolve ModuleExports.find?
  rw [h]
  simp only [exportEntries, List.append_assoc]
  rw [List.find?_append, List.find?_map]
  have hp : ((fun d : Declaration => d.name == name && d.importable && d.«namespace».serves .value) ∘
      fun info : ConstantInfo => (⟨.constant info⟩ : Declaration)) = (·.name == name) := by
    funext info
    simp [Declaration.name, Declaration.importable, Declaration.namespace, DeclarationKind.name,
      DeclarationKind.importable, DeclarationKind.namespace, Namespace.serves]
  rw [hp]
  cases hc : constants.find? (·.name == name) with
  | some c => simp
  | none =>
    simp only [Option.map_none, Option.none_or]
    split
    · rename_i info heq
      obtain ⟨d, hd, hk⟩ := Option.map_eq_some_iff.mp heq
      have := List.mem_of_find?_eq_some hd
      simp only [List.mem_append, List.mem_map] at this
      rcases this with ⟨i, -, rfl⟩ | ⟨i, -, rfl⟩ | ⟨i, -, rfl⟩ | ⟨i, -, rfl⟩ | ⟨i, -, rfl⟩ | ⟨i, -, rfl⟩ |
        ⟨i, -, rfl⟩ <;> cases hk
    · rfl

/-- What a value lookup finds is an entry of the table with that name. -/
theorem ModuleExports.find?_some {space : Namespace} {name : String} {d : Declaration}
    (h : e.find? space name = some d) :
    d ∈ e.entries ∧ d.kind.name = name ∧ d.kind.importable = true ∧ d.kind.«namespace».serves space = true := by
  have := List.find?_some h
  simp only [Bool.and_eq_true, beq_iff_eq] at this
  exact ⟨List.mem_of_find?_eq_some h, this.1.1, this.1.2, this.2⟩

end

structure Ctx where
  file : String
  constants : List ConstantInfo := []
  /-- The first pass gathers constants before any function body translates. -/
  preparingConstants : Bool := false
  /-- The names that imports of constants and error classes bind in this
  pass. `constants` holds every constant of the file already, and
  `importedClasses` every imported error class, so these keep a second import
  of a name from passing. -/
  importedConstants : List String := []
  sortObligations : List SortObligation := []
  /-- All source borrow signatures, including declarations later in the file.
  The interpreter uses the same list for its ownership guard. -/
  borrows : List (String × List Nat) := []
  /-- The edition the code runs on. A feature newer than it is refused. -/
  target : Edition
  src : Array Char
  lineStarts : Array Nat
  /-- The spans of the types of the aliases that `/** @tolean trusted */`
  marks. Such a `Record<string, V>` is a trusted Record. -/
  trusted : List Span := []
  structs : List StructInfo := []
  /-- The canonical anonymous structures that earlier annotations need. -/
  inlineStructs : List StructInfo := []
  /-- One prefix per source declaration, so generated structures appear after
  their dependencies and before the declaration that first needs them. -/
  inlinePrefixes : List (List StructInfo) := []
  /-- Every source identifier, including local bindings and field names. -/
  inlineReserved : List String := []
  /-- Source dependencies whose anonymous shapes are in scope. Unrelated
  project units must not change a file's generated types or certificates. -/
  inlineFiles : List String := []
  /-- Only the annotation preparation pass may allocate a new shape. -/
  inlineCollecting : Bool := false
  /-- The type aliases that the file declares or imports. -/
  aliases : List AliasInfo := []
  /-- The literal unions that the file declares or imports. -/
  enums : List EnumInfo := []
  /-- The tagged unions that the file declares or imports. -/
  unions : List UnionInfo := []
  functions : List FnInfo := []
  /-- The string enums whose members the file's code may read. -/
  enumValues : List EnumValue := []
  /-- The files that this file may import from, by path. -/
  fileExports : List (String × ModuleExports) := []
  /-- The ordinary classes that the file offers, which `classExportsOf`
  finds before the elaboration erases them. -/
  classExports : List Elaborate.ClassExport := []
  /-- The error classes of the file, which `translateErrorTypes` records
  before the declarations translate. -/
  errorClasses : List ClassInfo := []
  /-- The error classes that the file imports and that its code names, each
  under the name that the import binds, with its origin: the file that
  declares it and its declared name. `translateDecls` records them before
  the declarations translate. The file's `Thrown` has a case for each
  origin, after its own classes. -/
  importedClasses : List ClassInfo := []
  /-- The error classes that the functions of other files that this file
  calls can throw: the cases of each such file's `Thrown`, with their
  origins. `translateDecls` records them with `importedClasses`. The file's
  `Thrown` has a case for each, after the imported classes, so a class has
  one case however it reaches the file. -/
  liftedClasses : List ClassInfo := []
  /-- The files whose functions that can throw this file calls. The output
  declares a lift from each one's error type into the file's `Thrown`
  (`liftName`). -/
  liftSources : List String := []
  /-- The declarations of the file. An error class resolves the types of its
  fields among the declarations before it, because `translateErrorTypes`
  runs before the declarations translate. -/
  errorScope : List Decl := []
  /-- The error classes declared so far, in the order of the declarations. A
  `throw` may make an error only of a class declared before its function, as
  a call may name only a function declared earlier. -/
  declaredClasses : List String := []
  currentFunction : String := ""
  /-- The type parameters of the function being translated. -/
  typeParams : List String := []
  returnType : Ty := .boolean
  /-- The function being translated can throw, so its output returns
  `Except JSError R`, and each value it returns is `pure` of the value. -/
  throws : Bool := false
  /-- A bound on how deep the translator's calls nest. Each nesting of the
  program takes at most a few calls, so four per character of the source is
  more than enough, and running out is a refusal. With the bound, every
  function of the translator is total. -/
  fuel : Nat := 0
  /-- True while translating a `return` value. An owned array may be read
  only there: a later push would shadow the array in Lean but change it in
  JS, so an earlier read (an alias, a field, a loop over it) could see a
  stale value. -/
  returning : Bool := false
  /-- True while translating the body of a local function. -/
  inLocal : Bool := false
  /-- The arrow functions that the function being translated gives function
  values, for `checkFnValues`. -/
  fnValueScopes : List FnValueScope := []

abbrev TM := EStateM String Ctx

/-- The interfaces whose fields the file may read or build: its own and the
ones it imports, and the exported interfaces of the files before it. A value
of an interface that the file does not import can reach it through a field
of one that it does. -/
def Ctx.knownStructs (c : Ctx) : List StructInfo :=
  c.structs ++ c.inlineStructs ++ c.fileExports.flatMap (·.2.structs)

/-- The literal unions whose strings the file may write: its own and the ones
it imports, and the exported ones of the files before it, which can reach it
through a field. -/
def Ctx.knownEnums (c : Ctx) : List EnumInfo :=
  c.enums ++ c.fileExports.flatMap (·.2.enums)

/-- The tagged unions whose values the file may build and test, as
`knownStructs` has the interfaces. -/
def Ctx.knownUnions (c : Ctx) : List UnionInfo :=
  c.unions ++ c.fileExports.flatMap (·.2.unions)

/-- A translated expression. `prop` is true when the code is a Lean `Prop`,
not a `Bool`. -/
structure Code where
  code : IR.Expr
  prop : Bool
  type : Ty

/-- A nullable conditional needs its type where an optional projection reads
it, because Lean elaborates the receiver before the projection. -/
def nullableConditionalReceiver (e : Expr) (code : IR.Expr) (type : Ty) : IR.Expr :=
  if type matches .optional (.nullable _) then
    .ext .nullishFlatten [.ascribe code type.lean]
  else
    match e.stripParens with
    | .cond .. => if type.isNullable then .ascribe code type.lean else code
    | _ => code

/-- In value position, a `Prop` becomes a `Bool` with `decide`. -/
def Code.value (c : Code) : IR.Expr :=
  if c.prop then .decide c.code else c.code

/-- Record both option layers so the printer can coalesce both nullish states. -/
def Code.coalesceValue (c : Code) : IR.Expr :=
  match c.type with
  | .optional (.nullable _) => .ascribe c.value c.type.lean
  | _ => c.value

/-- A present nullable field needs an explicit outer constructor. -/
def Code.fieldValue (c : Code) (target : Ty) : IR.Expr :=
  match target with
  | .optional (.nullable t) => .ext .present [.ascribe c.value (.option t.lean)]
  | _ => c.value

/-- An `undefined` argument whose type names type parameters of the function
that it is passed to, which the other arguments have to fix. -/
def Code.unfixed (c : Code) : Bool :=
  (c.value matches .undefined || c.value matches .nullishUndefined) && c.type.isGeneric

/-- The type parameters of a function that the arguments of a call other than
its `undefined` ones fix. A type parameter may be fixed to a type that names
the caller's own type parameters. -/
def fixedParams (params : List Ty) (first : List Code) : List (String × Ty) :=
  let fixing := params.zip first |>.filter fun (_, c) => !c.unfixed
  Ty.unifyList [] (fixing.map (·.1)) (fixing.map (·.2.type))

/-- An `undefined` argument whose type names a type parameter that the other
arguments do not fix. -/
def Code.unfixedBy (known : List (String × Ty)) (c : Code) : Bool :=
  c.unfixed && !(c.type.lean.typeVars.all fun v => (known.lookup v).isSome)

/-- The arguments of a call, where each `undefined` argument for a generic
optional parameter gets that parameter's type with the type parameters that
the other arguments fix. -/
def fixArgs (params : List Ty) (first : List Code) : List Code :=
  let known := fixedParams params first
  first.map fun c => if c.unfixed then { c with type := c.type.subst known } else c

/-- `c` where the context expects a value of type `expected`. A value of a
member of a union of primitive types, such as a `string` where
`string | bigint` is expected, becomes the member's constructor. In JS the
value stays the same. Before Lean widens a value to an option, its source
type must fix overloaded operations such as negation and exponentiation. -/
def Code.into (unions : List UnionInfo) (c : Code) (expected : Option Ty) : Code :=
  match expected with
  | some (.tagged ref tags) | some (.nullable (.tagged ref tags)) =>
    match c.type.typeOf? with
    | some k =>
      if (unions.any fun u => u.ref == ref && u.field.isNone) && tags.contains k then
        ⟨.inject ref k c.value, false, .tagged ref tags⟩
      else c
    | none => c
  | some (.optional _) | some (.nullable _) =>
    if c.type != .null && some c.type != expected &&
        !(c.value matches .undefined) && !(c.value matches .nullishUndefined) then
      match c.value with
      | .ascribe _ type =>
        if type == c.type.lean then c else ⟨.ascribe c.value c.type.lean, false, c.type⟩
      | _ => ⟨.ascribe c.value c.type.lean, false, c.type⟩
    else c
  | _ => c

mutual

/-- A value of type `a` has the type `t`, where a value of a member of a union
of primitive types counts as a value of the union, inside arrays, tuples and
nullable types too. This is how TypeScript checks `satisfies`; the value
keeps the type `a`. -/
def Ty.fits (unions : List UnionInfo) : Ty → Ty → Bool
  | a, .tagged ref tags => a.assignableTo (.tagged ref tags) ||
    a.typeOf?.any fun k => (unions.any fun u => u.ref == ref && u.field.isNone) && tags.contains k
  | a, .nullable t => a.assignableTo (.nullable t) || a == .null ||
    match a with
    | .nullable a' => Ty.fits unions a' t
    | _ => Ty.fits unions a t
  | a, .array t => a.assignableTo (.array t) ||
    match a with
    | .array a' => Ty.fits unions a' t
    | _ => false
  | a, .tuple ts => a.assignableTo (.tuple ts) ||
    match a with
    | .tuple as => Ty.fitsList unions as ts
    | _ => false
  | a, t => a.assignableTo t

/-- Each type of `as` fits the type of `ts` at its place. -/
def Ty.fitsList (unions : List UnionInfo) : List Ty → List Ty → Bool
  | [], [] => true
  | a :: as, t :: ts => Ty.fits unions a t && Ty.fitsList unions as ts
  | _, _ => false

end

/-- What a statement list ends in: a `return`, or the tuple of changed locals. -/
inductive Tail where
  | ret
  /-- The end of a branch, or of a clause of a `switch`. -/
  | state (names : List String)
  /-- The end of a loop body, which a `continue` also reaches. `breaks` says
  whether a `break` or a `return` can end the loop, so that each run of the
  body gives a `ForInStep`. `returns` says whether a `return` can, so that
  the state starts with the value to return. -/
  | loop (names : List String) (breaks returns : Bool)
  /-- A `continue`, a `break` or a `return`, which every path must reach: the
  statements are a branch that ends one run of a loop body. -/
  | cont (names : List String) (breaks returns : Bool)

def Tail.isRet : Tail → Bool
  | .ret => true
  | _ => false

/-- The end of one run of a loop body with the locals `names`: their tuple,
or `ForInStep.yield` of it in a loop that a `break` or a `return` can end. -/
def stepEnd (names : List String) (breaks returns : Bool) : IR.Body :=
  if breaks then .yield names returns else .state names

/-- The end of one run of a loop body, where a `continue` may end the
statements. -/
def Tail.continues : Tail → Option IR.Body
  | .loop names b r | .cont names b r => some (stepEnd names b r)
  | _ => none

/-- The end of a loop, where a `break` may end the statements. -/
def Tail.breaks : Tail → Option IR.Body
  | .loop names true r | .cont names true r => some (.done names r)
  | _ => none

/-- A `return` may end the statements: they are a function body, or the body
of a loop that a `return` can end. -/
def Tail.canReturn : Tail → Bool
  | .ret => true
  | .loop _ _ r | .cont _ _ r => r
  | .state _ => false

/-- What a `return` of `code` gives: the function's value, or in a loop body,
the end of the loop with the value to return. -/
def Tail.returnBody (tail : Tail) (code : IR.Expr) : IR.Body :=
  match tail with
  | .loop names _ _ | .cont names _ _ => .exit code names
  | _ => .value code

def leanReserved : List String := IR.leanReserved

/-- The file declares no error class and imports none that its code names, so
it has no `Thrown`. -/
def Ctx.noThrown (c : Ctx) : Bool :=
  c.errorClasses.isEmpty && c.importedClasses.isEmpty && c.liftedClasses.isEmpty

/-- The classes that the file's `Thrown` has a case for, after `error`, in
order: its own, the imported ones and the lifted ones. Two that share a
case, such as a class that the file imports and that a function it calls
throws, keep the first. -/
def Ctx.thrownCases (c : Ctx) : List ClassInfo :=
  (c.errorClasses ++ c.importedClasses ++ c.liftedClasses).foldl
    (fun acc k => if acc.any (·.caseName c.file == k.caseName c.file) then acc else acc ++ [k]) []

/-- The name of the function that lifts an error of the file `source` into
the `Thrown` of the file that calls it. No case of `Thrown` has a space in
its name, so the lift never clashes with one. -/
def liftName (source : String) : String := s!"Thrown.«lift {source}»"

/-- The lift of an error of the file `source` into the `Thrown` of the file
of `c`. Each case of the callee's `Thrown` maps to the case of this one for
the same class, and `error` maps to `error`. When the callee has no
`Thrown`, the lift has no cases, and it wraps each `JSError` in `error`. -/
def Ctx.liftOf (c : Ctx) (source : String) : IR.Lift :=
  let callee := (c.fileExports.lookup source).filter (·.errorClasses)
  { ref := ⟨c.file, liftName source⟩, source,
    cases := (callee.map fun e => ⟨none, none, 1⟩ :: e.thrown.map fun k =>
      ⟨some k.origin, some k.origin, 1 + k.fields.length⟩).getD [] }

/-- The type of the errors that the file's functions throw: `JSError`, or the
file's `Thrown` when it declares or imports error classes. -/
def Ctx.errorType (c : Ctx) : IR.Ty :=
  if c.noThrown then IR.Ty.error else .tagged ⟨c.file, "Thrown"⟩

/-- The error that `new Error(m)` makes, as a value of the file's error type:
`Thrown.error` of it when the file declares or imports error classes. -/
def Ctx.wrapError (c : Ctx) (e : IR.Expr) : IR.Expr :=
  if c.noThrown then e else .inject ⟨c.file, "Thrown"⟩ "error" e

/-- The type of the output of a function whose result has the type `ret`:
`Except E R` when it can throw, for the file's error type `E`. -/
def leanResult (err : IR.Ty) (throws : Bool) (ret : Ty) : IR.Ty :=
  if throws then .except err ret.lean else ret.lean

/-- The parts of `e` when it is a call of a function of `fns` that can
throw: the spans of the call and of the name, the name, and the arguments. -/
def throwingCall? (fns : List FnInfo) : Expr → Option (Span × Span × String × List Expr)
  | .call cs (.ident sp name) args =>
    if (fns.find? (·.name == name)).any (·.throws) then some (cs, sp, name, args) else none
  | _ => none

/-- `e` is a call of a function of `fns` that can throw. -/
def callsThrowing (fns : List FnInfo) (e : Expr) : Bool := (throwingCall? fns e).isSome

mutual

/-- `s` can throw: it holds a `throw`, or a declaration or a `return` whose
value is a call of a function of `fns` that can throw, or a bigint `**` whose
exponent is not a literal, which throws a `RangeError` when it is negative. -/
def stmtThrows (fns : List FnInfo) : Stmt → Bool
  | .tryCatch .. => true
  | .throwStmt .. => true
  | .varDecl _ { init := some e, .. } | .returnStmt _ (some e) => callsThrowing fns e || Eval.Expr.mayRangeError e
  -- Only a map borrow that can throw stays a statement call after the
  -- hoisting (`Eval.hoistThrows`).
  | .exprStmt _ e => callsThrowing fns e
  | .ifStmt _ _ t (some e) => stmtThrows fns t || stmtThrows fns e
  | .ifStmt _ _ t none => stmtThrows fns t
  | .forOfStmt _ _ _ _ body | .forOfPattern _ _ _ _ body | .forStmt _ _ _ _ body | .whileStmt _ _ body =>
    stmtThrows fns body
  | .block _ body => stmtsThrow fns body
  | .switchStmt _ _ clauses => clausesThrow fns clauses
  | _ => false

def stmtsThrow (fns : List FnInfo) : List Stmt → Bool
  | [] => false
  | s :: rest => stmtThrows fns s || stmtsThrow fns rest

def clausesThrow (fns : List FnInfo) : List (Option Expr × List Stmt) → Bool
  | [] => false
  | (_, body) :: rest => stmtsThrow fns body || clausesThrow fns rest

end

/-! ### Literal values

The translator reads a literal with the interpreter's own functions,
`Eval.bigintLiteral` and `Eval.numberLiteral`, so the two cannot disagree on
its value. -/

/-- The value of a bigint literal, such as `0xffn`. -/
def bigintValue? (text : String) : Option Int := Eval.bigintLiteral text

/-- The safe integer that a number literal denotes exactly, or none. A literal
such as `0.5`, or one above `2^53 - 1`, has none. -/
def safeIntegerValue? (text : String) : Option Int := Eval.numberLiteral text

/-! ### Errors -/

/-- The source text of `span`, at most 80 characters, without the spaces
that the cut may leave at its end. A message never ends in a space, so the
native command and the WebAssembly build give the same text whether or not
their caller trims it. -/
def spanText (ctx : Ctx) (span : Span) : String :=
  let index (p : Pos) : Nat := (ctx.lineStarts[p.line - 1]?.getD 0) + p.col - 1
  let first := index span.start
  let last := min (index span.stop) (first + 80)
  ((ctx.src.extract first last).foldl String.push "").trimAsciiEnd.toString

def reject {A : Type} (span : Span) (reason : String) : TM A := do
  let ctx ← get
  throw s!"{ctx.file}:{span.start.line}:{span.start.col}: {reason}: {spanText ctx span}"

/-- Refuse a call of `fn` that can throw, unless the call is the whole value
of a declaration or a `return` (`top`). The output passes the error of such
a call on with `>>=`, which only a statement can do. `Eval.Stmt.hoisted` has
moved every such call of a function of the file that JS always evaluates into
a declaration of its own, so one that is left stands where JS may not
evaluate it, or calls an imported function, which the hoisting does not
follow yet. -/
def checkThrowingCall (s : Span) (name : String) (fn : FnInfo) (top : Bool) : TM Unit := do
  if fn.borrow.isSome then reject s "a map borrow must be a statement of its own"
  if fn.throws && !top then
    if fn.file != (← get).file then
      reject s s!"'{name}' is imported and can throw, so a call of it must be the whole value of a const, a let or a return"
    else if !fn.hoists then
      reject s s!"'{name}' can throw only through an imported function, so a call of it must be the whole value of a const, a let or a return"
    else
      reject s (s!"'{name}' can throw, so a call of it may not stand in a branch of ?:, after &&, || or ??, " ++
        "in the test or the update of a for loop, or in an arrow function")
  else pure ()

/-- The lift that a call of `ref`, a function that can throw, needs. A
function of this file needs none, and neither does a call from a file
without a `Thrown`, because the callee then throws a `JSError` too. Otherwise
the call lifts the callee's error with the function that
`translateErrorTypes` declares for the callee's file. -/
def liftFor (s : Span) (ref : DeclRef) : TM (Option IR.Lift) := do
  let c ← get
  if ref.file == c.file then return none
  if c.noThrown then
    if (c.fileExports.lookup ref.file).any (·.errorClasses) then
      reject s "the called function can throw an error class, but this file has no case for it"
    return none
  unless c.liftSources.contains ref.file do
    reject s "the called function can throw, but this file declares no lift of its errors"
  let l := c.liftOf ref.file
  -- Each case maps to the case of the same class, which `exec_bindVia`
  -- needs. `Ctx.liftOf` makes only such cases.
  unless l.faithful do reject s "the lift maps an error to a case of another class"
  return some l

/-- Refuse a map borrow of `fn`, a function of another file that can throw,
from a file with a `Thrown`. `Body.letBorrow` has no lift of the error yet. -/
def checkBorrowLift (s : Span) (fn : FnInfo) : TM Unit := do
  let c ← get
  if fn.throws && fn.file != c.file && !c.noThrown then
    reject s "a map borrow of a function of another file that can throw needs a file without error classes"
  else pure ()

/-- `(f a b) >>= fun x =>`, then `rest`, with the error of the call lifted
by `lift` when it has one. -/
def bindVia (lift : Option IR.Lift) (name : String) (ref : DeclRef) (args : List IR.Expr)
    (rest : IR.Body) : IR.Body :=
  match lift with
  | none => .bind name ref args rest
  | some l => .bindLift name ref args l rest

/-- The program nests deeper than `Ctx.fuel` allows. -/
def tooDeep {A : Type} : TM A := do
  throw s!"{(← get).file}: the program is nested too deeply for the translator"

/-- `Ctx.fuel`, for a call into the translator from outside it. -/
def fuelLimit : TM Nat := do return (← get).fuel

/-- The value inside `o`, or a refusal at `span`. A proof about the translator
reads `orReject` through `orReject_ok`, which it cannot do for a
`let some x := o | reject …`. -/
def orReject {A : Type} (o : Option A) (span : Span) (reason : String) : TM A :=
  match o with
  | some a => pure a
  | none => reject span reason

/-- The result of `x`, when `x` gives one that `fits` accepts, or else the
result of `y`, which runs from the state that `x` started from. -/
def firstFitting {A : Type} (x y : TM A) (fits : A → Bool) : TM A := fun s =>
  match x s with
  | .ok a s' => if fits a then .ok a s' else y s
  | .error _ _ => y s

/-- Try narrowing only when the ordinary translation fails. If neither
translation succeeds, keep the original diagnostic. -/
def narrowFallback {A : Type} (ordinary narrowed : TM A) : TM A := fun s =>
  match ordinary s with
  | .ok a s' => .ok a s'
  | .error err s' =>
    match narrowed s with
    | .ok a s'' => .ok a s''
    | .error _ _ => .error err s'

/-- Refuse the node at `span` unless the target edition has `f`. -/
def requireFeature (span : Span) (f : Feature) : TM Unit := do
  let target := (← get).target
  unless target.supports f do reject span (f.refusal target)

/-- The globals that the subset reads by name. A file that names one of them
needs the number type. -/
def isNumberName (name : String) : Bool :=
  name == "Number" || name == "NaN" || name == "Infinity" || name == "Math" || name == "Date"

/-- The globals that the subset reads by name, so that no declaration may
hide them. -/
def isGlobalName (name : String) : Bool :=
  isNumberName name || name == "undefined" || name == "Map" || name == "Set" || name == "Error" ||
    name == "Object" || name == "Date" || name == "RangeError" || name == "BigInt"

/-- The names that `isGlobalName` accepts, as a list. -/
def globalNames : List String :=
  ["Number", "NaN", "Infinity", "Math", "Date", "undefined", "Map", "Set", "Error", "Object", "RangeError",
    "BigInt"]

theorem mem_globalNames {name : String} (h : isGlobalName name = true) : name ∈ globalNames := by
  refine Classical.byContradiction fun hn => ?_
  simp only [globalNames, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
  simp_all [isGlobalName, isNumberName]

def checkName (span : Span) (name : String) (quoted : Bool := false) : TM String := do
  if name == "_root_" || (!quoted && leanReserved.contains name) then
    reject span s!"name '{name}' is reserved in Lean"
  return name

/-- The name of a parameter or a local. TypeScript keeps types and values
apart, but Lean does not, and the output writes an interface of the file by
its bare name. So a local with that name would hide the interface. -/
def checkLocalName (span : Span) (name : String) (quoted : Bool := false) : TM String := do
  let ctx ← get
  if ctx.structs.any fun i => i.name == name && i.file == ctx.file then
    reject span s!"'{name}' would hide the interface {name} in Lean; choose another name"
  if (ctx.enums.any fun i => i.name == name && i.file == ctx.file) ||
      (ctx.unions.any fun i => i.name == name && i.file == ctx.file) then
    reject span s!"'{name}' would hide the type {name} in Lean; choose another name"
  if ctx.typeParams.contains name then
    reject span s!"'{name}' would hide the type parameter {name} in Lean; choose another name"
  if ctx.errorClasses.any fun c => c.name == name then
    reject span s!"'{name}' would hide the error class {name}; choose another name"
  checkName span name quoted

def declare (env : Env) (span : Span) (name : String) (binding : Binding) (type : Ty) (quoted : Bool := false) :
    TM Env := do
  if env.has name then reject span s!"'{name}' shadows a name already in scope"
  -- A local is in its temporal dead zone from the start of its block, so a
  -- use of the name before the declaration throws in JS. The subset reads
  -- such a use as the function or the global, so it refuses the local.
  if env.functions.any (·.name == name) || isGlobalName name then
    reject span s!"'{name}' would hide the function or global {name} in its whole block; choose another name"
  if env.enums.any (·.name == name) then
    reject span s!"'{name}' would hide the enum {name} in its whole block; choose another name"
  let _ ← checkLocalName span name quoted
  -- A local of type `null` is always `null`, and Lean gives it the type
  -- `Option Empty`, which no other value of a nullable type has.
  if type == .null then reject span s!"'{name}' is always null; declare its type, such as bigint | null"
  return env.add { name, binding, type }

/-! ### Types -/

def unsupportedType {A : Type} (t : TypeExpr) : TM A :=
  reject t.span
    ("unsupported type (use bigint, number, boolean, string, T | null, arrays, " ++
      "or an interface or type declared above)")

/-- The strings of a literal union of strings, `'a' | 'b'`, or of one string
literal type. -/
def stringLiterals : TypeExpr → Option (List String)
  | .literal _ (.string v) => some [v]
  | .paren _ t => stringLiterals t
  | .union _ members => members.mapM fun
    | .literal _ (.string v) => some v
    | _ => none
  | _ => none

/-- The primitive types that a union of primitive types may have as members,
by the `typeof` of their values. -/
def primitiveType? : String → Option Ty
  | "bigint" => some .bigint
  | "number" => some .number
  | "boolean" => some .boolean
  | "string" => some .string
  | _ => none

/-- The keywords of a union of primitive types, such as `string | bigint`. -/
def primitiveMembers : TypeExpr → Option (List String)
  | .union _ members => members.mapM fun
    | .keyword _ k => if (primitiveType? k).isSome then some k else none
    | _ => none
  | _ => none

/-- The refusal for a type named with the wrong number of type arguments. -/
def typeArgsMessage (name : String) : Nat → String
  | 0 => s!"'{name}' takes no type arguments"
  | 1 => s!"'{name}' takes 1 type argument"
  | n => s!"'{name}' takes {n} type arguments"

/-- The key type of a map. A `Map` compares keys with SameValueZero, which the
output's `JSKey` gives: Lean's equality on bigints, booleans and strings, and
`JSNumber.sameValueZero` on numbers. An object key compares by identity, which
the output cannot. -/
def mapKey (s : Span) (k : Ty) (what : String := "a map key") : TM Ty := do
  match k with
  | .number | .bigint | .string | .boolean | .enum _ => return k
  | _ => reject s s!"{what} must be a number, a bigint, a string, a boolean or a literal union of strings"

/-- Pick a deterministic generated identifier that no source identifier or
earlier generated declaration can hide. The search has more candidates than
the forbidden list has entries. -/
def freshInlineName (span : Span) (stem : String) (forbidden : List String) : TM String :=
  orReject ((List.range (forbidden.length + 1)).map (fun n => s!"{stem}{n + 1}") |>.find?
    (!forbidden.contains ·)) span "could not allocate a fresh inline-object name"

/-- The shared check of a type that a composite value may hold: a field of
an interface or of an error class, an element of an array, a tuple or a
set, or a key or value of a map or a Record. Every type that names data
qualifies, nested in any way; a function value and a regular expression do
not. A named interface or Record counts by its name, because its own
declaration checked its fields. `fuel` bounds the nesting. -/
def fieldTy : Nat → Ty → Bool
  | 0, _ => false
  | _, .bigint | _, .number | _, .boolean | _, .string | _, .null | _, .enum _ | _, .literal _
  | _, .tagged .. | _, .date | _, .param _ => true
  | fuel + 1, .nullable t | fuel + 1, .optional t | fuel + 1, .array t | fuel + 1, .set t =>
    fieldTy fuel t
  | fuel + 1, .map k v => fieldTy fuel k && fieldTy fuel v
  | fuel + 1, .tuple ts | fuel + 1, .struct _ ts => ts.all (fieldTy fuel)
  | _, .regexp | _, .fn .. => false

/-- The caller supplies the recursive translation as a monadic value. Keeping
this wrapper outside the recursive group lets type translation recurse
structurally, so certificates can compute it in the kernel. -/
def translateFieldType (span : Span) (optional : Bool) (field : String) (type : TypeExpr)
    (ordinary : TM Ty) : TM Ty := do
  let type ← match type with
    | .literal _ (.string value) =>
      if optional then reject span "a tag field may not be optional" else pure (Ty.literal value)
    | _ => ordinary
  if type matches .optional _ then
    reject span "a field type may not include undefined; use an optional field instead"
  let type ← if !optional then pure type
    else if Eval.objectPrototypeNames.contains field then
      reject span s!"an optional field may not be named '{field}', because an object without it has Object.prototype.{field}"
    else pure (Ty.optional type)
  return type

/-- Why a field of a structure may not have the name `field`. -/
def structureNameRefusal (field : String) : String :=
  s!"a field cannot have the name '{field}', which Lean declares for every structure; choose another name"

/-- Refuse a field of an interface or an object type that has a name that Lean
declares for every structure. The structure leaves a tag field out, so a tag
may have any name. -/
def checkStructureName (span : Span) (field : String) (type : Ty) : TM Unit := do
  if IR.structureNames.contains field && !(type.lean matches .tag _) then
    reject span (structureNameRefusal field)

mutual

/-- The type of `t` in the subset. The output writes it as `Ty.lean`. -/
def translateType (t : TypeExpr) : TM Ty := do
  -- The output needs a name for the inductive type of a literal union, and of
  -- a union of primitive types.
  if (stringLiterals t).isSome then
    reject t.span "a literal union needs a name; declare it as a type, such as type T = 'a' | 'b'"
  if (primitiveMembers t).isSome then
    reject t.span
      "a union of primitive types needs a name; declare it as a type, such as type T = string | bigint"
  if let .union s members := t then
    let rest := members.filter fun m => !(m matches .null _)
    if rest.length ≥ 2 && rest.length < members.length && (primitiveMembers (.union s rest)).isSome then
      reject t.span ("a union of primitive types and null needs a name for its primitive types; " ++
        "declare type T = string | bigint and write T | null")
  match t with
  | .predicate s _ _ => reject s "type guards are not supported: the tag test and call-site narrowing must be checked"
  | .function s _ _ => reject s "a function type may stand only as the type of a parameter of a function for now; step 36 of the plan adds the rest"
  | .keyword s "bigint" =>
    requireFeature s .bigint
    return .bigint
  | .keyword _ "boolean" => return .boolean
  | .keyword _ "string" => return .string
  | .keyword _ "number" => return .number
  | .null _ => return .null
  | .union _ [a, b] =>
    -- `T | null`: exactly two members, one of them `null`.
    match a, b with
    | .null _, .null _ => unsupportedType t
    | .null _, value | value, .null _ =>
      -- `Maybe | null`, where the alias `Maybe` is nullable already, is
      -- `Maybe`, as in TypeScript.
      match ← translateType value with
      | .optional _ => reject t.span "a type may not include both null and undefined"
      | .nullable t => return .nullable t
      | t => return .nullable t
    | .keyword _ "undefined", value | value, .keyword _ "undefined" =>
      match ← translateType value with
      | .nullable _ | .null => reject t.span "a type may not include both null and undefined"
      | .optional t => return .optional t
      | t => return .optional t
    | _, _ => unsupportedType t
  | .array _ elem => return .array (← translateType elem)
  | .ref _ "Record" [.keyword _ "string", value]
    | .ref _ "Readonly" [.ref _ "Record" [.keyword _ "string", value]] =>
    -- The type of an alias that `/** @tolean trusted */` marks is a trusted
    -- Record, whose values the spec models as objects without a prototype.
    let trusted := (← get).trusted.contains t.span
    if trusted then requireFeature t.span .trustedRecord
    let ref := if trusted then IR.trustedDictionaryRef else IR.dictionaryRef
    return .struct ref [← translateType value]
  | .indexed s receiver key =>
    let ty ← translateType receiver
    let .struct ref args := ty |
      reject s "an indexed access receiver must resolve to a declared interface or object type"
    let info ← orReject ((← get).knownStructs.find? (·.ref == ref)) s
      "the indexed access receiver has no known fields"
    let field ← orReject ((info.fieldsAt args).lookup key) s s!"'{key}' is not a field of {ref.name}"
    if field matches .literal _ then
      reject s "indexed access to a single-literal tag field is not supported; use a named literal-union type"
    return field
  | .ref _ "Record" [_, _] | .ref _ "Readonly" [.ref _ "Record" [_, _]] =>
    reject t.span "a Record type needs a name; declare it as a type, such as type T = Record<K, V>"
  | .ref _ name [elem] =>
    if name == "Array" || name == "ReadonlyArray" then return .array (← translateType elem)
    let ctx ← get
    -- `Set<T>` and `ReadonlySet<T>`, unless the program declares a type of
    -- that name.
    if (name == "Set" || name == "ReadonlySet") && (ctx.structs.find? (·.name == name)).isNone &&
        (ctx.aliases.find? (·.name == name)).isNone then
      return .set (← mapKey t.span (← translateType elem) "a set element")
    let args ← translateTypes [elem]
    match ctx.structs.find? (·.name == name), ctx.aliases.find? (·.name == name) with
    | some info, _ =>
      unless info.typeParams.length == 1 do reject t.span (typeArgsMessage name info.typeParams.length)
      return .struct info.ref args
    | none, some info =>
      unless info.typeParams.length == 1 do reject t.span (typeArgsMessage name info.typeParams.length)
      match (info.type.subst (info.typeParams.zip args)).normalizeNulls with
      | some type => return type
      | none => reject t.span "a type may not include both null and undefined"
    | none, none => unsupportedType t
  | .ref _ name [] =>
    let ctx ← get
    if ctx.typeParams.contains name then return .param name
    -- `Date`, which no declaration may hide.
    if name == "Date" then return .date
    match ctx.structs.find? (·.name == name) with
    | some info =>
      unless info.typeParams.isEmpty do reject t.span (typeArgsMessage name info.typeParams.length)
      return .struct info.ref []
    | none =>
      match ctx.enums.find? (·.name == name) with
      | some info => return .enum info.ref
      | none =>
        match ctx.unions.find? (·.name == name) with
        | some info => return .tagged info.ref (info.members.map (·.1))
        | none =>
          match ctx.aliases.find? (·.name == name) with
          | some info =>
            unless info.typeParams.isEmpty do
              reject t.span (typeArgsMessage name info.typeParams.length)
            return info.type
          | none => unsupportedType t
  | .ref s name args =>
    let ctx ← get
    let tys ← translateTypes args
    -- `Map<K, V>` and `ReadonlyMap<K, V>`, unless the program declares a
    -- type of that name.
    if let [k, v] := tys then
      if (name == "Map" || name == "ReadonlyMap") && (ctx.structs.find? (·.name == name)).isNone &&
          (ctx.aliases.find? (·.name == name)).isNone then
        return .map (← mapKey s k) v
    match ctx.structs.find? (·.name == name), ctx.aliases.find? (·.name == name) with
    | some info, _ =>
      unless info.typeParams.length == tys.length do
        reject t.span (typeArgsMessage name info.typeParams.length)
      return .struct info.ref tys
    | none, some info =>
      unless info.typeParams.length == tys.length do
        reject t.span (typeArgsMessage name info.typeParams.length)
      match (info.type.subst (info.typeParams.zip tys)).normalizeNulls with
      | some type => return type
      | none => reject t.span "a type may not include both null and undefined"
    | none, none => unsupportedType t
  -- A tuple. Lean has no tuple of one element.
  | .tuple s _ elems =>
    if elems.length < 2 then reject s "a tuple needs two elements or more"
    return .tuple (← translateTypes elems)
  | .object s fields =>
    let fields ← translateInlineFields [] fields
    let captured := ((orderedInlineFields fields).flatMap (·.2.parameters)).eraseDups
    let key := inlineShapeKey fields
    let ctx ← get
    let available := ctx.knownStructs.filter fun i =>
      i.anonymous && (i.file == ctx.file || ctx.inlineFiles.contains i.file)
    if let some info := available.find? (inlineShapeKey ·.fields == key) then
      return .struct info.ref (captured.map .param)
    if let some (info, args) := available.findSome? fun info =>
        (info.inlineInstance? fields).map (info, ·) then
      return .struct info.ref args
    unless ctx.inlineCollecting do
      reject s "inline object type was not prepared before its use"
    let forbidden := ctx.inlineReserved ++ ctx.structs.map (·.name) ++ ctx.inlineStructs.map (·.name) ++
      ctx.aliases.map (·.name) ++ ctx.enums.map (·.name) ++ ctx.unions.map (·.name) ++
      ctx.functions.map (·.name) ++ ctx.errorClasses.map (·.name)
    let name ← freshInlineName s "ToleanInline" forbidden
    let params ← captured.foldlM (init := ([] : List String)) fun params _ => do
      let param ← freshInlineName s "ToleanInlineType" (forbidden ++ params)
      return params ++ [param]
    let fields := fields.map fun (field, type) =>
      (field, type.subst (captured.zip (params.map .param)))
    let _ ← fields.foldlM (init := ([] : List String)) fun seen (field, type) => do
      if let some hidden := seen.find? (type.namesDecl ctx.file) then
        reject s s!"the field '{hidden}' before this one would hide the type {hidden} in Lean; rename the field"
      return seen ++ [field]
    let info : StructInfo := { file := ctx.file, name, typeParams := params, fields, anonymous := true }
    modify fun c => { c with inlineStructs := c.inlineStructs ++ [info] }
    return .struct info.ref (captured.map .param)
  | _ => unsupportedType t
termination_by structural t

def translateTypes : List TypeExpr → TM (List Ty)
  | [] => return []
  | t :: ts => return (← translateType t) :: (← translateTypes ts)
termination_by structural ts => ts

def translateInlineFields (seen : List String) : List TypeField → TM (List (String × Ty))
  | [] => return []
  | .field span _ name optional type :: fields => do
    let name ← checkName span name true
    if seen.contains name then reject span s!"'{name}' is declared twice"
    let type ← translateFieldType span optional name type (translateType type)
    checkStructureName span name type
    return (name, type) :: (← translateInlineFields (name :: seen) fields)
termination_by structural fields => fields

end

/-! ### What statements do -/

def blockStatements : Stmt → List Stmt
  | .block _ body => body
  | s => [s]

/-- The clause ends in `break`. -/
def endsInBreak : List Stmt → Bool
  | [] => false
  | [s] => s.isBreak
  | _ :: rest => endsInBreak rest

/-- The statements of a clause end in a `throw`, which ends the function, so
the clause does not run into the next one. -/
def endsInThrow : List Stmt → Bool
  | [] => false
  | [s] => (s matches .throwStmt ..)
  | _ :: rest => endsInThrow rest

/-- The clause does not run into the next: it ends in `break` or in `throw`. -/
def clauseEnds (body : List Stmt) : Bool := endsInBreak body || endsInThrow body

/-- The body that runs for a clause whose statements are `body`, followed
by the clauses `more`, and the clauses after that body. A clause with no
statements, as in `case 'a': case 'b': return 1;`, runs straight into the
next one (CaseBlockEvaluation, ECMA-262 §14.12.4), so its labels share the
next clause's body. -/
def clauseGroup : List Stmt → List (Option Expr × List Stmt) → List Stmt × List (Option Expr × List Stmt)
  | [], (_, ss) :: more => clauseGroup ss more
  | ss, more => (ss, more)

/-- The statements of a clause without the `break` it ends in. -/
def dropBreak : List Stmt → List Stmt
  | [] => []
  | [s] => if s.isBreak then [] else [s]
  | s :: rest => s :: dropBreak rest

mutual

-- Each call is on a part of its argument, so the recursion is structural and
-- the kernel can run it, as a certificate's check of the translation needs.

/-- Every path through `statements` ends in a jump, a statement that
`isJump` accepts. -/
def alwaysEnds (isJump : Stmt → Bool) : List Stmt → Bool
  | [] => false
  | s :: rest => if rest.isEmpty then endsIn isJump s else alwaysEnds isJump rest

/-- `s`, the last statement of a list, ends every path in a jump. -/
def endsIn (isJump : Stmt → Bool) : Stmt → Bool
  | .tryCatch _ b _ h => branchEnds isJump b && branchEnds isJump h
  | .ifStmt _ _ thenBranch (some elseBranch) =>
    branchEnds isJump thenBranch && branchEnds isJump elseBranch
  | s => isJump s

/-- `alwaysEnds isJump (blockStatements s)`. -/
def branchEnds (isJump : Stmt → Bool) : Stmt → Bool
  | .tryCatch _ b _ h => branchEnds isJump b && branchEnds isJump h
  | .block _ body => alwaysEnds isJump body
  | .ifStmt _ _ thenBranch (some elseBranch) =>
    branchEnds isJump thenBranch && branchEnds isJump elseBranch
  | s => isJump s

end

/-- Every path through `statements` ends in a `return` or a `throw`, which
both end the function. -/
def alwaysReturns : List Stmt → Bool :=
  alwaysEnds fun s => s matches .returnStmt .. || s matches .throwStmt ..

/-- `s` ends one run of a loop body: a `continue`, a `throw`, or a `break`
or a `return` in a loop that one can end. -/
def isLoopJump (breaks returns : Bool) : Stmt → Bool
  | .continueStmt _ | .throwStmt .. => true
  | .breakStmt _ => breaks
  | .returnStmt .. => returns
  | _ => false

/-- Every path through `statements` ends in a `throw`. -/
def alwaysThrows : List Stmt → Bool :=
  alwaysEnds fun s => s matches .throwStmt ..

mutual

/-- `s` contains a `return`, or a `break` or `continue` that leaves `s`. The
flags say whether a `break` and a `continue` count. Inside a loop that `s`
contains, neither counts, because they leave only that loop. A `throw` is
not a jump here: it ends the function from anywhere, through the `Except`
monad, so a branch or a loop body may hold one. -/
def containsJump (brk cont : Bool) : Stmt → Bool
  | .tryCatch _ b _ h => containsJump brk cont b || containsJump brk cont h
  | .returnStmt .. => true
  | .breakStmt _ => brk
  | .continueStmt _ => cont
  | .ifStmt _ _ t (some e) => containsJump brk cont t || containsJump brk cont e
  | .ifStmt _ _ t none => containsJump brk cont t
  | .forOfStmt _ _ _ _ body | .forOfPattern _ _ _ _ body | .forStmt _ _ _ _ body | .whileStmt _ _ body =>
    containsJump false false body
  | .block _ body => anyContainsJump brk cont body
  | .switchStmt _ _ clauses => clausesContainJump brk cont clauses
  | _ => false

def anyContainsJump (brk cont : Bool) : List Stmt → Bool
  | [] => false
  | s :: rest => containsJump brk cont s || anyContainsJump brk cont rest

/-- The statements of a clause contain a jump, apart from the `break` they
end in, which leaves only the `switch`. -/
def clauseContainsJump (brk cont : Bool) : List Stmt → Bool
  | [] => false
  | [s] => !s.isBreak && containsJump brk cont s
  | s :: rest => containsJump brk cont s || clauseContainsJump brk cont rest

def clausesContainJump (brk cont : Bool) : List (Option Expr × List Stmt) → Bool
  | [] => false
  | (_, body) :: rest => clauseContainsJump brk cont body || clausesContainJump brk cont rest

end

/-- Why an `if` whose branches both end early may have no statements after it. -/
def bothEndReason : String :=
  "code after an if whose branches both end in a return, a throw, a break or a continue is unreachable"

/-- Why an `if` whose first branch ends early, and whose `else` does not, may
not have statements after it. -/
def afterEarlyReason : String :=
  "after an if whose first branch ends in a return, a throw, a break or a continue, put the code that follows in its else branch"

/-- The tail of the first branch of an `if`, when every path through it,
`thenStatements`, ends the statements that end in `tail`: a `return` or a
`throw` in a function body, a `continue`, `break`, `return` or `throw` in a
loop body, or a `throw` in a branch that ends in its state. A `throw` ends
the function from anywhere, so the branch that throws is translated as the
end of the function; it may hold no other jump, which the function's tail
would also accept. -/
def earlyTail (tail : Tail) (thenStatements : List Stmt) : Option Tail :=
  match tail with
  | .ret => if alwaysReturns thenStatements then some .ret else none
  | .loop names b r | .cont names b r =>
    if alwaysEnds (isLoopJump b r) thenStatements then some (.cont names b r) else none
  | .state _ =>
    if alwaysThrows thenStatements && !anyContainsJump true true thenStatements then some .ret else none

mutual

/-- The locals that a call with the callee `callee` changes by itself: the
array of `xs.push(v)`, the map or set of `m.set(k, v)`, `s.add(x)` and
`m.delete(k)`, and what the body of a local function changes, as `fns` gives
it. -/
def calleeChanges (fns : List (String × List String)) (callee : Expr) : List String :=
  match callee with
  | .ident _ name => (fns.lookup name).getD []
  | .member _ (.ident _ name) method =>
    if method == "push" || method == "set" || method == "delete" || method == "add" then [name] else []
  | _ => []

/-- The names that `e` assigns, increments or pushes to, where `fns` gives the
locals that a call of each local function changes. -/
def exprChanges (fns : List (String × List String)) : Expr → List String
  | .assign _ op target value =>
    let own := match target with
      | .ident _ name => if op.isSimple || op == .coalesce then [name] else []
      | _ => []
    own ++ exprChanges fns target ++ exprChanges fns value
  | .prefix _ _ (.ident _ name) | .postfix _ _ (.ident _ name) => [name]
  | .prefix _ _ e | .postfix _ _ e | .paren _ e | .unary _ _ e | .member _ e _ | .optMember _ e _
  | .asConst _ e | .satisfies _ e _ | .spread _ e =>
    exprChanges fns e
  | .call _ callee args =>
    calleeChanges fns callee ++ exprChanges fns callee ++ exprsChanges fns args
  | .array _ elems => exprsChanges fns elems
  | .object _ props => propsChanges fns props
  | .index _ a b | .optIndex _ a b | .binary _ _ a b => exprChanges fns a ++ exprChanges fns b
  | .cond _ a b c => exprChanges fns a ++ exprChanges fns b ++ exprChanges fns c
  | _ => []

def exprsChanges (fns : List (String × List String)) : List Expr → List String
  | [] => []
  | e :: es => exprChanges fns e ++ exprsChanges fns es

def propsChanges (fns : List (String × List String)) : List Property → List String
  | [] => []
  | .keyValue _ _ v :: ps | .spread _ v :: ps => exprChanges fns v ++ propsChanges fns ps
  | .shorthand .. :: ps => propsChanges fns ps

end

def optionChanges (fns : List (String × List String)) : Option Expr → List String
  | some e => exprChanges fns e
  | none => []

mutual

def stmtChanges (fns : List (String × List String)) : Stmt → List String
  | .tryCatch _ b _ h => stmtChanges fns b ++ stmtChanges fns h
  -- `const v = f(m, a)` may change the map `m`, when `f` borrows it.
  | .varDecl _ { init := some (.call _ (.ident _ name) args), .. } =>
    match fns.lookup name with
    | some _ => calleeChanges fns (.ident default name) ++ exprsChanges fns args
    | none => args.filterMap (fun e => match e with | .ident _ n => some n | _ => none) ++ exprsChanges fns args
  | .varDecl _ d => optionChanges fns d.init
  | .destructure _ _ _ _ init | .objectDestructure _ _ _ _ init => exprChanges fns init
  | .exprStmt _ (.call _ (.ident _ name) args) =>
    match fns.lookup name with
    | some _ => calleeChanges fns (.ident default name) ++ exprsChanges fns args
    | none => args.filterMap (fun e => match e with | .ident _ n => some n | _ => none) ++ exprsChanges fns args
  | .exprStmt _ e => exprChanges fns e
  | .returnStmt _ v => optionChanges fns v
  | .ifStmt _ test t (some e) => exprChanges fns test ++ stmtChanges fns t ++ stmtChanges fns e
  | .ifStmt _ test t none => exprChanges fns test ++ stmtChanges fns t
  | .forOfStmt _ _ _ iterable body | .forOfPattern _ _ _ iterable body =>
    exprChanges fns iterable ++ stmtChanges fns body
  | .forStmt _ init test update body =>
    optionChanges fns (init.bind (·.init)) ++ optionChanges fns test ++ optionChanges fns update ++ stmtChanges fns body
  | .whileStmt _ test body => exprChanges fns test ++ stmtChanges fns body
  | .block _ body => stmtsChanges fns body
  | .switchStmt _ disc clauses => exprChanges fns disc ++ clausesChanges fns clauses
  | _ => []

def stmtsChanges (fns : List (String × List String)) : List Stmt → List String
  | [] => []
  | s :: rest => stmtChanges fns s ++ stmtsChanges fns rest

def clausesChanges (fns : List (String × List String)) : List (Option Expr × List Stmt) → List String
  | [] => []
  | (test, body) :: rest => optionChanges fns test ++ stmtsChanges fns body ++ clausesChanges fns rest

end

/-- The locals of `env` that `statements` change, in the order of `env`. -/
def changedNames (statements : List Stmt) (env : Env) : List String :=
  let changed := stmtsChanges env.fnChanges statements
  (env.locals.filter fun l => changed.contains l.name).map (·.name)

/-- The operators that can test a value against `null`: `some true` for `===`
and `==`, and `some false` for `!==` and `!=`. In the subset `==` and `===`
agree on such a test, because no value is `undefined` (`Eval.looseEq`). -/
def nullOp? : BinOp → Option Bool
  | .strictEq | .looseEq => some true
  | .strictNe | .looseNe => some false
  | _ => none

/-- `x === null`, `x == null`, or their negations, where `x` may be null:
the name, whether the test is equality, its non-null type, and its match mode. -/
def nullTestOf (env : Env) (e : Expr) : Option (String × Bool × Ty × IR.MatchNullKind) :=
  match e.stripParens with
  | .binary _ op l r =>
    match nullOp? op with
    | none => none
    | some isEquality =>
      let other? := if r.isNull then some l else if l.isNull then some r else none
      match other? with
      | some (.ident _ name) =>
        match env.lookup name with
        | some { type := .nullable value, .. } =>
          some (name, isEquality, value, .nullable)
        | some { type := .optional (.nullable value), .. } =>
          if op == .looseEq || op == .looseNe then
            some (name, isEquality, value, .nullish)
          else
            some (name, isEquality, .optional value, .strictNull)
        | _ => none
      | _ => none
  | _ => none

/-- `x === undefined` or `x !== undefined`, where `x` is optional and no
local hides `undefined`: the name, equality flag, defined type, and match mode. -/
def undefinedTestOf (env : Env) (e : Expr) :
    Option (String × Bool × Ty × IR.MatchNullKind) :=
  if env.has "undefined" then none else
  match e.stripParens with
  | .binary _ op l r =>
    let isEquality? : Option Bool := match op with
      | .strictEq => some true
      | .strictNe => some false
      | _ => none
    match isEquality? with
    | none => none
    | some isEquality =>
      let other? := if r.isUndefinedName then some l else if l.isUndefinedName then some r else none
      match other? with
      | some (.ident _ name) =>
        match env.lookup name with
        | some { type := .optional (.nullable value), .. } =>
          some (name, isEquality, .nullable value, .strictUndefined)
        | some { type := .optional value, .. } =>
          some (name, isEquality, value, .optional)
        | _ => none
      | _ => none
  | _ => none

/-- A test that narrows a name: its equality flag, narrowed type, and match mode. -/
def noneTestOf (env : Env) (e : Expr) :
    Option (String × Bool × Ty × IR.MatchNullKind) :=
  match nullTestOf env e with
  | some test => some test
  | none => undefinedTestOf env e

/-- A direct test of an absent value, or its negation. -/
def optionTestOf (env : Env) (e : Expr) :
    Option (String × Bool × Ty × IR.MatchNullKind) :=
  match e.stripParens with
  | .unary _ .not inner =>
    (noneTestOf env inner).map fun (name, isEquality, value, kind) =>
      (name, !isEquality, value, kind)
  | _ => noneTestOf env e

/-- The tag that an object literal sets: the string of its property `field`. -/
def tagOfProps (field : String) (props : List Property) : Option String :=
  props.findSome? fun
    | .keyValue _ (.ident k) (.string _ v) => if k == field then some v else none
    | _ => none

/-- A test of the tag of a tagged union, as `x.kind === 'circle'` or
`typeof x === 'string'` reads it: the local, the union, its tag field and
the tag, whether the test is `===`, and the types of the local where the tag
matches and where it does not. A test of `typeof` has no tag field. When one
member is left where the tag does not match, `other` is its tag. -/
structure TagTest where
  name : String
  ref : DeclRef
  field : Option String
  tag : String
  isEq : Bool
  whenTag : Ty
  whenOther : Ty
  other : Option String

/-- The local, the field and the string of `x.kind` and `'circle'`, or the
local and the string of `typeof x` and `'string'`, in either order. -/
def tagSide (l r : Expr) : Option (String × Option String × String) :=
  match l, r with
  | .member _ (.ident _ n) f, .string _ t => some (n, some f, t)
  | .string _ t, .member _ (.ident _ n) f => some (n, some f, t)
  | .unary _ .typeof (.ident _ n), .string _ t => some (n, none, t)
  | .string _ t, .unary _ .typeof (.ident _ n) => some (n, none, t)
  | _, _ => none

/-- The type of a local of the union `ref` where its tag is none of the one
just tested, and the tag of the member when one is left. -/
def otherOf (u : UnionInfo) (ref : DeclRef) (rest : List String) : Ty × Option String :=
  match rest with
  | [o] =>
    match u.members.lookup o with
    | some member => (member, some o)
    | none => (.tagged ref rest, none)
  | _ => (.tagged ref rest, none)

/-- `x.kind === 'circle'` or `x.kind !== 'circle'`, with the string on either
side, where `x` is a local of a tagged union whose tag field is `kind` and
which may have the tag here. Or `typeof x === 'string'` and the like, where
`x` is a local of a union of primitive types. -/
def tagTestOf (env : Env) (e : Expr) : Option TagTest := do
  let .binary _ op l r := e.stripParens | none
  unless op == .strictEq || op == .strictNe do none
  let (n, f, t) ← tagSide l r
  let local_ ← env.lookup n
  let .tagged ref tags := local_.type | none
  let u ← env.unions.find? (·.ref == ref)
  let member ← u.members.lookup t
  unless u.field == f && tags.contains t do none
  let (whenOther, other) := otherOf u ref (tags.filter (· != t))
  return { name := n, ref, field := f, tag := t, isEq := op == .strictEq,
           whenTag := member, whenOther, other }

/-- A predicate is accepted only when both outcomes of its test describe the
annotation exactly. An annotation alone is never evidence for narrowing. -/
def translateReturnType (env : Env) (params : List Param) (annotation : TypeExpr) (body : Stmt) : TM Ty := do
  match annotation with
  | .predicate s _ target =>
    let some guard := Eval.guardTest params (some annotation) body
      | reject s "a type guard must have one required parameter and return exactly a strict test of its tag"
    let some test := tagTestOf env (guard.expr s guard.parameter)
      | reject s "a type guard must test the tag of its union parameter"
    let targetType ← translateType target
    let trueType := if test.isEq then test.whenTag else test.whenOther
    unless trueType == targetType do
      reject s "a type guard must be true exactly on its annotated type, not a subset or another member"
    return .boolean
  | _ => translateType annotation

/-- What `switch (x.kind)` tests: the local, its tagged union, the union's
tag field, and the tags that the local may have where the `switch` starts. -/
structure SwitchOn where
  name : String
  ref : DeclRef
  field : String
  union : UnionInfo
  tags : List String

/-- `switch (x.kind)`, where `x` is a local of a tagged union whose tag field
is `kind`. -/
def switchOf (env : Env) (disc : Expr) : Option SwitchOn := do
  let .member _ (.ident _ n) f := disc.stripParens | none
  let local_ ← env.lookup n
  let .tagged ref tags := local_.type | none
  let u ← env.unions.find? (·.ref == ref)
  unless u.field == f do none
  return { name := n, ref, field := f, union := u, tags }

/-- The statements of a clause of a `switch`: those of its block, when it is
one block, as in `case 'a': { … }`. -/
def clauseStatements : List Stmt → List Stmt
  | [.block _ body] => body
  | body => body

/-- `clauses` is a `default` clause that checks that the cases before it
cover every member: its first statement is `const x: never = name;`, where
`name` is the local that the `switch` tests. TypeScript accepts it only
where no member is left, so it never runs, and the output leaves it out. -/
def checksNever (name : String) : List (Option Expr × List Stmt) → Bool
  | [(none, body)] =>
    match clauseStatements body with
    | .varDecl _ { kind := .const, type := some (.keyword _ "never"), init := some init, .. } :: _ =>
      match init.stripParens with
      | .ident _ n => n == name
      | _ => false
    | _ => false
  | _ => false

/-- Why a `default` that assigns `name` to `never` is wrong where the
members with the tags `tags` are left. -/
def neverLeftReason (name : String) (tags : List String) : String :=
  s!"'{name}' is not never in this default, because no case takes '{tags.headD ""}'"

/-- Why a clause of a `switch` must end in `return`. -/
def fallthroughReason : String :=
  "every clause of a switch must end in a return, or every clause in a break or a throw; Tolean does not translate fallthrough"

/-- The arm for the other members of a test of `name`'s tag tests it again
only as more arms of the same `match`: first, or not at all. -/
def nestsTag (name : String) : IR.Body → Bool
  | .matchTag n .. => n == name
  | b => !b.testsTag name

/-- A bigint literal other than `0n`, such as `2n` or `-(3n)`. -/
def isNonzeroBigintLiteral : Expr → Bool
  | .paren _ inner | .unary _ .neg inner => isNonzeroBigintLiteral inner
  | .bigint _ text => (bigintValue? text).any (· != 0)
  | _ => false

/-- The value of a bigint literal, perhaps in parentheses, such as `3n`.
Its value is never negative. -/
def bigintLiteralNat? : Expr → Option Nat
  | .paren _ inner => bigintLiteralNat? inner
  | .bigint _ text => (bigintValue? text).map Int.toNat
  | _ => none


/-- `op` on two bigints, when JS gives a value. `/` and `%` throw a
RangeError on `0n`, and `**` throws one on a negative exponent
(ECMA-262 §6.1.6.2). -/
def bigintBinary : BinOp → Int → Int → Option Int
  | .add, a, b => some (a + b)
  | .sub, a, b => some (a - b)
  | .mul, a, b => some (a * b)
  | .div, a, b => if b == 0 then none else some (a.tdiv b)
  | .mod, a, b => if b == 0 then none else some (a.tmod b)
  | .exp, a, b => if b < 0 then none else some (a ^ b.toNat)
  | .bitAnd, a, b => some (JSBigInt.bitAnd a b)
  | .bitOr, a, b => some (JSBigInt.bitOr a b)
  | .bitXor, a, b => some (JSBigInt.bitXor a b)
  | .shl, a, b => some (JSBigInt.shiftLeft a b)
  | .shr, a, b => some (JSBigInt.shiftRight a b)
  | _, _, _ => none

/-- The value of `e` when it is bigint arithmetic on bigint literals and on
names whose values `read` gives. It is none for every other expression, and
when the arithmetic would throw. -/
def bigintValueOf (read : String → Option Int) : Expr → Option Int
  | .bigint _ text => Eval.bigintLiteral text
  | .ident _ name => read name
  | .paren _ e | .asConst _ e => bigintValueOf read e
  | .unary _ .neg e => (bigintValueOf read e).map (- ·)
  | .binary _ op l r => do bigintBinary op (← bigintValueOf read l) (← bigintValueOf read r)
  | _ => none

/-- The bigint value of each module constant that a declaration makes, as
`Eval.declValues` gives the values. A name of a pattern has none. -/
def bigintDeclValues (read : String → Option Int) (d : Decl) : List (String × Option Int) :=
  match d with
  | .exportedVar _ c | .stmt (.varDecl _ c) =>
    if c.kind == .const then [(c.name, c.init.bind (bigintValueOf read))] else []
  | _ => (Eval.declNames d).map (·, none)

/-- The bigint value of each module constant of `decls`, in order, as
`Eval.constantTable` builds the values of all constants. -/
def bigintTable (decls : List Decl) : List (String × Option Int) :=
  decls.foldl (fun table d => table ++ bigintDeclValues (fun n => (table.lookup n).join) d) []

mutual

/-- `e` has a `/` or `%` whose divisor is not a nonzero bigint literal, or a
`**` whose exponent is not a bigint literal, where `p` holds of that operand,
inside parentheses, unary operators, binary operators, `?:`, array literals
and object literals. -/
def guardIn (p : Expr → Bool) : Expr → Bool
  | .paren _ e | .asConst _ e | .unary _ _ e => guardIn p e
  | .binary _ op l r =>
    ((((op == .div || op == .mod) && !isNonzeroBigintLiteral r) ||
        (op == .exp && (bigintLiteralNat? r).isNone)) && p r) ||
      guardIn p l || guardIn p r
  | .cond _ t a b => guardIn p t || guardIn p a || guardIn p b
  | .array _ elems => guardInList p elems
  | .object _ props => guardInProps p props
  | _ => false

def guardInList (p : Expr → Bool) : List Expr → Bool
  | [] => false
  | e :: es => guardIn p e || guardInList p es

def guardInProps (p : Expr → Bool) : List Property → Bool
  | [] => false
  | .keyValue _ _ v :: ps => guardIn p v || guardInProps p ps
  | _ :: ps => guardInProps p ps

end

/-- A module constant needs the value of a divisor or exponent that is not a
literal, when it is a bigint (see `guardIn`). -/
def computedGuard (e : Expr) : Bool := guardIn (fun _ => true) e

def numberTest? : String → Option IR.NumberTest
  | "isSafeInteger" => some .isSafeInteger
  | "isNaN" => some .isNaN
  | "isFinite" => some .isFinite
  | "isInteger" => some .isInteger
  | _ => none

/-- The function of the number model that `Math.f` of one number becomes. -/
def numberFn? : String → Option IR.NumberFn
  | "floor" => some .floor
  | "ceil" => some .ceil
  | "trunc" => some .trunc
  | "round" => some .round
  | "abs" => some .abs
  | _ => none

/-- `Math.floor(x)`, `Math.min(a, b)` and the other functions of `Math` that
the number model has, where `tr` translates an argument. Each takes numbers
only: on a value of another type, JS converts it with ToNumber, or throws on
a bigint. -/
def translateMathCall (tr : Expr → TM Code) (s : Span) (f : String) (args : List Expr) : TM Code := do
  if let some fn := numberFn? f then
    let [arg] := args | reject s s!"Math.{f} takes one number"
    let a ← tr arg
    unless a.type == .number do
      reject arg.span s!"Math.{f} needs a number operand (narrow a nullable value first)"
    return ⟨.ext (.numberFn fn) [a.value], false, .number⟩
  unless f == "min" || f == "max" do
    reject s (s!"Math.{f} is not in the subset; it has Math.floor, ceil, trunc, round, abs, min " ++
      "and max, whose results ECMA-262 defines exactly")
  let codes ← args.mapM tr
  for (c, e) in codes.zip args do
    unless c.type == .number do reject e.span s!"Math.{f} needs number operands"
  return ⟨.ext (.numberFold (f == "max")) (codes.map (·.value)), false, .number⟩

/-- `Object.is(a, b)`, where `tr` translates an argument. On two numbers it
is SameValue, which tells `NaN` and `-0` apart from `===`. On two values of
another primitive type it is `===`. -/
def translateObjectIs (tr : Expr → TM Code) (s : Span) (args : List Expr) : TM Code := do
  let [x, y] := args | reject s "Object.is takes two values"
  let a ← tr x
  let b ← tr y
  if a.type == .number && b.type == .number then
    return ⟨.ext .numberSameValue [a.value, b.value], false, .boolean⟩
  unless a.type == b.type && a.type.isEqPrimitive do
    reject s "Object.is needs two numbers, or two values of one primitive type"
  return ⟨.eq a.value b.value, true, .boolean⟩

/-- `Number(b)` on a bigint, where `tr` translates the argument: the Number
value for `b`, the double nearest to it. -/
def translateNumberCall (tr : Expr → TM Code) (s : Span) (args : List Expr) : TM Code := do
  let [x] := args | reject s "Number takes one bigint here"
  let a ← tr x
  unless a.type == .bigint do
    reject x.span "Number(v) needs a bigint; ToNumber of other values is not modelled"
  return ⟨.ext .numberOfInt [a.value], false, .number⟩

/-- `Date.UTC(year, month, …)`, where `tr` translates an argument: the time
value of the date, as a number. Before ES2017, a call with one argument is
up to the engine, so it needs two arguments or more. -/
def translateDateUtc (tr : Expr → TM Code) (s : Span) (args : List Expr) : TM Code := do
  unless 2 ≤ args.length && args.length ≤ 7 do
    reject s "Date.UTC takes from two to seven numbers: the year, the month, and then the date and the time"
  let codes ← args.mapM tr
  for (c, e) in codes.zip args do
    unless c.type == .number do reject e.span "Date.UTC needs number operands"
  return ⟨.ext .dateUtc (codes.map (·.value)), false, .number⟩

/-- Date.parse on a recognized format literal. An explicit offset is
required on date-time forms; date-only forms use UTC. -/
def translateDateParse (s : Span) (args : List Expr) : TM Code := do
  requireFeature s .dateParseFormat
  let [.string _ text] := args |
    reject s "Date.parse needs a Date Time String Format string literal"
  let time ← orReject (JSDate.parseFormat (JSString.ofString text)) s
    "Date.parse needs a Date Time String Format literal; date-time forms need an explicit UTC offset"
  return ⟨.ext (.dateParse time) [], false, .number⟩

/-- `d.getTime()` and the UTC getters of the date `d`. The getters of local
time depend on the time zone of the host, so they stay refused. -/
def translateDateCall (s : Span) (method : String) (d : Code) (args : List Expr) : TM Code := do
  unless (JSDate.methodName? method).isSome do
    reject s (s!"a Date has no method '{method}' in the subset; it has getTime, valueOf and the " ++
        "UTC getters, such as getUTCFullYear, whose results do not depend on the time zone")
  unless args.isEmpty do reject s s!"'{method}' takes no arguments"
  return ⟨.ext (.dateMethod method) [d.value], false, .number⟩

def numberConstant? : String → Option IR.NumberConstant
  | "NaN" => some .nan
  | "Infinity" => some .posInf
  | _ => none

/-- For a value of type `t`, a `Record<K, V>`: the literal union `K`, the
keys, and `V`. The file must declare or import `K`, so that the output can
name its constructors. -/
def recordIndex (c : Ctx) : Ty → Option (DeclRef × List String × Ty)
  | .struct ref [value] =>
    if IR.isDictionaryRef ref then some (ref, [], .optional value) else none
  | .struct ref [] => do
    let info ← c.knownStructs.find? (·.ref == ref)
    let key ← info.key
    let _ ← c.enums.find? (·.ref == key)
    let (_, type) ← info.fields.head?
    return (key, info.fields.map (·.1), type)
  | _ => none

/-- A literal inherited name is refused even when a particular dictionary
could have an own property with that name. -/
def inheritedRecordKey : Expr → Bool
  | .string _ key => Eval.objectPrototypeNames.contains key
  | .paren _ key => inheritedRecordKey key
  | _ => false

/-- A dictionary literal supplies its own fields rather than fixing them
in a declaration. The existing object-literal checks still check each value,
reject duplicate names and reject prototype setters. -/
def dictionaryInfo (ref : DeclRef) (args : List Ty) (props : List Property) : Option StructInfo := do
  unless ref == IR.dictionaryRef do none
  let [value] := args | none
  let fields ← props.mapM fun
    | .shorthand _ name | .keyValue _ (.ident name) _ => some (name, value)
    | _ => none
  return { file := ref.file, name := ref.name, fields }

/-- Object operations on string-keyed dictionaries. Only hasOwn consults a
second argument; all three operations ignore inherited properties. -/
def translateDictionaryCall (tr : Expr → TM Code) (s : Span)
    (method : String) (args : List Expr) : TM Code := do
  let obj :: rest := args | reject s "an Object dictionary operation needs a record"
  let record ← tr obj
  let .struct ref [value] := record.type |
    reject s "calls may name only the function itself, functions declared earlier in this file, or imported ones"
  unless IR.isDictionaryRef ref do
    reject s "calls may name only the function itself, functions declared earlier in this file, or imported ones"
  match method, rest with
  | "keys", [] => return ⟨.ext .recordKeys [record.value], false, .array .string⟩
  | "entries", [] => return ⟨.ext .recordEntries [record.value], false, .array (.tuple [.string, value])⟩
  | "hasOwn", [key] =>
    requireFeature s .objectHasOwn
    let key ← tr key
    unless key.type == .string do reject s "Object.hasOwn needs a string key"
    return ⟨.ext .recordHasOwn [record.value, key.value], false, .boolean⟩
  | _, _ => reject s "use Object.keys(record), Object.entries(record), or Object.hasOwn(record, key)"

/-! ### Expressions -/

/-- The element type of an array literal: the type that the context gives, or
else the one type of its elements. -/
def elementType (s : Span) (expected : Option Ty) (codes : List Code) : TM Ty :=
  match expected with
  | some t => pure t
  | none => do
    let first ← orReject codes.head? s
      "an empty array needs a declared type, such as 'const xs: ReadonlyArray<bigint> = []'"
    orReject (codes.foldl (fun acc c => acc.bind (·.join c.type)) (some first.type)) s
      "the elements of an array must have one type"

/-- `c`, or the constructor of a literal union when `c` is one of its strings
and the other operand has the union's type, as in `status === 'open'`. Both
are the same string in JS. -/
def enumOperand (known : List EnumInfo) (c : Code) (other : Ty) : Code :=
  match c.code, other with
  | .string m, .enum ref =>
    if (known.find? (·.ref == ref)).any fun i => i.named.isNone && i.members.contains m then
      ⟨.enumCase ref m, false, .enum ref⟩
    else c
  | _, _ => c

/-- How the operands of `a + b`, of the types `s` and `t`, become strings,
when one of them is a string. ToString of a number is not modelled yet. -/
def concatParts? : Ty → Ty → Option (IR.StringPart × IR.StringPart)
  | .string, .string => some (.string, .string)
  | .string, .bigint => some (.string, .bigint)
  | .bigint, .string => some (.bigint, .string)
  | .string, .boolean => some (.string, .boolean)
  | .boolean, .string => some (.boolean, .string)
  | .string, .number => some (.string, .number)
  | .number, .string => some (.number, .string)
  | _, _ => none

/-- `a + b` where one operand is a string: ToString converts the other
operand, and the code units join. -/
def concatOperands (s : Span) (a b : Code) : TM Code := do
  let some (left, right) := concatParts? a.type b.type
    | reject s "'+' on a string needs a string, a number, a bigint or a boolean on the other side"
  return ⟨.ext (.stringAppend left right) [a.value, b.value], false, .string⟩

/-- The code for `op` on the operands `a` and `b`, which the translator has
already translated. `r` is the right operand, which `/` and `%` read. -/
def applyOperator (s : Span) (op : BinOp) (r : Expr) (a b : Code) : TM Code := do
  let bothBigInt := a.type == .bigint && b.type == .bigint
  let bothNumber := a.type == .number && b.type == .number
  let call (op : IR.NumberOp) (x y : Code) (type : Ty) : Code :=
    ⟨.numberOp op x.value y.value, false, type⟩
  let arithmetic (bigintOp : IR.IntOp) (numberOp : IR.NumberOp) : TM Code := do
    if bothNumber then return call numberOp a b .number
    unless bothBigInt do reject s "arithmetic needs two bigints or two numbers"
    return ⟨.intOp bigintOp a.value b.value, false, .bigint⟩
  -- `a > b` is `b < a`, and `a >= b` is `b <= a`.
  let compare (bigintOp : IR.Order) (numberOp : IR.NumberOp) (swap : Bool) : TM Code := do
    if bothNumber then
      return if swap then call numberOp b a .boolean else call numberOp a b .boolean
    -- Strings compare by their code units, as IsLessThan does.
    if a.type == .string && b.type == .string then
      let le := numberOp == .le
      return if swap then ⟨.ext (.stringOrder le) [b.value, a.value], false, .boolean⟩
        else ⟨.ext (.stringOrder le) [a.value, b.value], false, .boolean⟩
    unless bothBigInt do reject s "ordering needs two bigints, two numbers or two strings"
    return ⟨.order bigintOp a.value b.value, true, .boolean⟩
  let equal (negated : Bool) : TM Code := do
    if bothNumber then
      return if negated then ⟨.numberNe a.value b.value, false, .boolean⟩
        else call .eq a b .boolean
    if a.type.isObject || b.type.isObject || a.type.isNullable || b.type.isNullable then
      reject s ("=== here would compare objects or nullable values; " ++
        "only primitives and null tests are supported")
    unless a.type == b.type && a.type.isEqPrimitive do
      reject s "=== needs two values of the same primitive type"
    return ⟨if negated then .ne a.value b.value else .eq a.value b.value, true, .boolean⟩
  -- bigint `/` truncates toward zero and `%` takes the sign of the dividend:
  -- Lean's `Int.tdiv` and `Int.tmod`. JS throws on a zero divisor, where Lean
  -- gives a value, so the divisor must be a nonzero literal.
  let divide (operation : IR.Division) : TM Code := do
    unless bothBigInt && isNonzeroBigintLiteral r do
      reject s "'/' and '%' need two bigints and a nonzero bigint literal divisor (JS throws on 0n)"
    requireFeature s .bigintDivision
    return ⟨.division operation a.value b.value, false, .bigint⟩
  -- `a ** k` on bigints throws when `k` is negative, so the exponent must be
  -- a literal: a bigint literal is never negative. ECMA-262 lets `**` on
  -- numbers differ between engines (Number::exponentiate, §6.1.6.1.3).
  let power : TM Code := do
    let message := "'**' needs two bigints and a bigint literal exponent, such as x ** 2n " ++
      "(JS throws on a negative one)"
    unless bothBigInt do reject s message
    let some k := bigintLiteralNat? r
      | reject s ("'**' with an exponent that is not a literal must be the whole value of a " ++
          "declaration or a return, where the output can throw its RangeError")
    requireFeature s .bigintBitwise
    return ⟨.ext (.bigintPow k) [a.value], false, .bigint⟩
  -- On numbers, the operators work on ToInt32 of each operand (§7.1.6).
  let bitwise (operation : IR.BigintOp) (numberOp : IR.NumberOp) : TM Code := do
    if bothNumber then return call numberOp a b .number
    unless bothBigInt do
      reject s s!"'{op.symbol}' needs two bigints or two numbers"
    requireFeature s .bigintBitwise
    return ⟨.ext (.bigintOp operation) [a.value, b.value], false, .bigint⟩
  let logical (isAnd : Bool) : TM Code := do
    unless a.type == .boolean && b.type == .boolean do
      reject s s!"'{op.symbol}' needs two booleans"
    if a.prop && b.prop then
      return ⟨if isAnd then .propAnd a.code b.code else .propOr a.code b.code, true, .boolean⟩
    return ⟨if isAnd then .and a.value b.value else .or a.value b.value, false, .boolean⟩
  match op with
  -- `+` with a string on either side joins strings.
  | .add => if a.type == .string || b.type == .string then concatOperands s a b else arithmetic .add .add
  | .sub => arithmetic .sub .sub
  | .mul => arithmetic .mul .mul
  | .div => if bothNumber then return call .div a b .number else divide .tdiv
  | .mod => divide .tmod
  | .exp => power
  | .bitAnd => bitwise .bitAnd .bitAnd
  | .bitOr => bitwise .bitOr .bitOr
  | .bitXor => bitwise .bitXor .bitXor
  | .shl => bitwise .shiftLeft .shiftLeft
  | .shr => bitwise .shiftRight .shiftRight
  | .ushr =>
    if bothNumber then return call .unsignedShiftRight a b .number
    else reject s "'>>>' needs two numbers, and JS throws a TypeError for it on bigints"
  | .lt => compare .lt .lt false
  | .le => compare .le .le false
  | .gt => compare .gt .lt true
  | .ge => compare .ge .le true
  | .strictEq => equal false
  | .strictNe => equal true
  | .and => logical true
  | .or => logical false
  | _ => reject s "unsupported binary operator"

/-- The field `name` that `obj?.name` reads from a value of type `t`: whether
the field is optional, and the type of `obj?.name`. -/
def optFieldType (s : Span) (t : Ty) (name : String) : TM (Bool × Ty) := do
  let some (ref, args) := (match t with
      | .nullable (.struct ref args) | .optional (.struct ref args)
      | .optional (.nullable (.struct ref args)) => some (ref, args)
      | _ => none : Option (DeclRef × List Ty))
    | reject s (if t matches .struct .. then
        "the left side of '?.' is never null or undefined here, so '?.' does nothing; use '.'"
      else "'?.' needs a value of an interface type, or null or undefined")
  let ctx : Ctx ← get
  let field? := (ctx.knownStructs.find? fun (i : StructInfo) => i.ref == ref).bind
    fun info => (info.fieldsAt args).lookup name
  match field? with
  | some (.optional v) =>
    return (true, .optional v)
  | some (.literal _) => reject s "a tag field may be read only in a test of its union, such as x.kind === 'circle'"
  | some v =>
    return (false, .optional v)
  | none => reject s "only fields of interfaces declared in this file, or exported by the files before it, may be read"

/-- The string enum that `obj` names, as in `T.A`: a name that no local binds.
The interpreter reads a global such as `NaN` before an enum, so an enum may
not have such a name, which `declareTopLevel` refuses too. -/
def enumOf? (env : Env) : Expr → Option EnumValue
  | .ident _ n => if env.has n || isGlobalName n then none else env.enums.find? (·.name == n)
  | _ => none

/-- The function on lists that the method `name` of an array becomes, for the
methods that take a callback. -/
def listMethod? (name : String) : Option IR.ListMethod :=
  if name == "map" then some .map
  else if name == "filter" then some .filter
  else if name == "some" then some .any
  else if name == "every" then some .all
  else if name == "find" then some .find
  else if name == "findIndex" then some .findIndex
  else if name == "findLast" then some .findLast
  else none

/-- The receiver and the method of a call such as `xs.map(…)`, when the
method takes a callback. -/
def arrayMethodOf : Expr → Option (Expr × IR.ListMethod)
  | .member _ recv name => (listMethod? name).map (recv, ·)
  | _ => none

/-- The type of the field `key` that a property after a spread sets, where
`seen` are the keys set before it. JS appends a key that the spread did not
copy, and Lean keeps the declared order, so the field may not be optional. A
tag field holds its one string already. -/
def spreadFieldType (structName : String) (fields : List (String × Ty)) (seen : List String) (span : Span)
    (key : String) : TM Ty := do
  let t ← orReject (fields.lookup key) span s!"'{key}' is not a field of {structName}"
  if seen.contains key then reject span s!"'{key}' is set twice"
  if t.isMaybeField then
    reject span s!"'{key}' is optional or a tag; after a spread only a required field may be set"
  return t
/-- The receiver of a call of `reduce`. -/
def reduceOf : Expr → Option Expr
  | .member _ recv "reduce" => some recv
  | _ => none

/-- Why a parameter that must be a name, such as the index of `map` or the
accumulator of `reduce`, is refused when it is an array pattern. -/
def namedParamReason : String := "this parameter must be a name, not an array pattern"

/-- `e` is the name of a global object whose calls the interpreter reads by
their own rules, before the methods of a value: `Number`, `Math`, `Object`,
`Date` or `JSON`, as in `Number.isNaN(x)` and `JSON.stringify(x)`. -/
def _root_.tolean.TypeScript.Syntax.Expr.namesGlobal : Expr → Bool
  | .ident _ "Number" | .ident _ "Math" | .ident _ "Object" | .ident _ "Date" | .ident _ "JSON" => true
  | _ => false

/-- `m.get(k)` and `m.has(k)`, as the method and the operation of the output. -/
def mapMethodOf : Expr → Option (Expr × IR.ExprExt)
  | .member _ recv "get" => some (recv, .mapGet)
  | .member _ recv "has" => some (recv, .mapHas)
  | _ => none

/-- An owned map, which the function may read through `get`, `has` and
`size`: the read does not keep the map, so a later `set` cannot change what
it gives. -/
def ownedMap? (env : Env) : Expr → Option Code
  | .ident _ name =>
    match env.lookup name with
    | some { binding := .map, type, .. } => some ⟨.var name, false, type⟩
    | _ => none
  | _ => none

/-- How a local that `kind` declares with the value `init` may be used.
`const m = new Map()` is an owned map, which the function may change with
`set` and `delete`, and `const s = new Set()` an owned set. A map in a `let`
is a value: the `let` could later name another map, which the function does
not own. -/
def varBinding (kind : VarKind) (init : Expr) : Binding :=
  match kind, init with
  | .const, .new _ "Map" _ _ | .const, .new _ "Set" _ _ => .map
  | .const, _ => .const
  | .«let», _ => .«let»

/-- The type of `new Map<K, V>()`: the type arguments, or the map type that
the context expects. -/
def newMapType (s : Span) (typeArgs : List TypeExpr) (expected : Option Ty) : TM Ty := do
  match typeArgs, expected with
  | [k, v], _ => return .map (← mapKey s (← translateType k)) (← translateType v)
  | [], some (.map k v) => return .map k v
  | _, _ => reject s "new Map needs the types of its keys and values, such as new Map<string, bigint>()"

/-- The map type of `new Map<K, V>(items)` that the type arguments or the
context give, if they give one. -/
def declaredMapType (s : Span) (typeArgs : List TypeExpr) (expected : Option Ty) : TM (Option Ty) := do
  match typeArgs, expected with
  | [k, v], _ => return some (.map (← mapKey s (← translateType k)) (← translateType v))
  | [], some (.map k v) => return some (.map k v)
  | [], _ => return none
  | _, _ => reject s "Map takes two type arguments"

/-- The set type of `new Set<T>(items)` that the type argument or the context
give, if they give one. Hoisting uses an unparseable quote keyword to mark
error-class constructions, so Set type translation must reject it. -/
def declaredSetType (s : Span) (typeArgs : List TypeExpr) (expected : Option Ty) : TM (Option Ty) := do
  match typeArgs, expected with
  | [t], _ =>
    if t matches .keyword _ "'" then unsupportedType t
    return some (.set (← mapKey s (← translateType t) "a set element"))
  | [], some (.set t) => return some (.set t)
  | [], _ => return none
  | _, _ => reject s "Set takes one type argument"

/-- What the argument of `new Map` is translated for: an array of entries. -/
def Ty.entriesOf : Ty → Ty
  | .map k v => .array (.tuple [k, v])
  | t => t

/-- What the argument of `new Set` is translated for: an array of elements. -/
def Ty.elemsOf : Ty → Ty
  | .set t => .array t
  | t => t

/-- The type of `new Map(items)`, where `items` visits values of type `elem`. -/
def mapOfEntriesType (s : Span) (declared : Option Ty) (elem : Ty) : TM Ty := do
  match declared, elem with
  | some (.map k v), _ =>
    unless elem == .tuple [k, v] do reject s "the entries do not have the key and value types of the map"
    return .map k v
  | none, .tuple [k, v] => return .map (← mapKey s k) v
  | _, _ => reject s "new Map takes an array of [key, value] entries, or a map"

/-- The type of `new Set(items)`, where `items` visits values of type `elem`. -/
def setOfElemsType (s : Span) (declared : Option Ty) (elem : Ty) : TM Ty := do
  match declared with
  | some (.set t) =>
    unless elem == t do reject s "the elements do not have the element type of the set"
    return .set t
  | _ => return .set (← mapKey s elem "a set element")

/-- The type of `new Set<T>()`: the type argument, or the set type that the
context expects. -/
def newSetType (s : Span) (typeArgs : List TypeExpr) (expected : Option Ty) : TM Ty := do
  match typeArgs, expected with
  | [t], _ =>
    if t matches .keyword _ "'" then unsupportedType t
    return .set (← mapKey s (← translateType t) "a set element")
  | [], some (.set t) => return .set t
  | _, _ => reject s "new Set needs the type of its elements, such as new Set<string>()"

/-- What `for (const x of items)` visits, with its type: the elements of an
array or a set, the entries of a map, which a loop sees as tuples
`[key, value]`, or the code points of a string, each as a string. -/
def loopOver (items : Code) : Option (Ty × IR.Expr) :=
  match items.type with
  | .array t => some (t, items.code)
  | .set t => some (t, .ext .setElems [items.value])
  | .map k v => some (.tuple [k, v], .ext .mapEntries [items.value])
  | .string => some (.string, .ext .stringCodePoints [items.value])
  | _ => none

/-- The receiver `xs` of a call `xs.entries()`, in any number of
parentheses, which the spec's `evalIter` reads as an iterator. -/
def entriesRecv? (e : Expr) : Option Expr :=
  match e.stripParens with
  | .call _ (.member _ recv "entries") [] => some recv
  | _ => none

/-- What a form that iterates `iterable` visits, as the spec's `evalIter`
reads it, with the type of each value. `trItems` translates the iterable,
and `trRecv` the receiver of `xs.entries()`. On an array, `xs.entries()`
visits each element with its index, a tuple `[number, T]`. On a map it
visits the entries, as a loop over the map does. Any other iterable visits
what `loopOver` gives. -/
def iterOf (trItems trRecv : Expr → TM Code) (iterable : Expr) : TM (Option (Ty × IR.Expr)) :=
  match entriesRecv? iterable with
  | some recv => do
    let xs ← trRecv recv
    match xs.type with
    | .array t => pure (some (.tuple [.number, t], .ext .arrayEntries [xs.value]))
    | .map _ _ => pure (loopOver xs)
    | _ => pure none
  | none => do pure (loopOver (← trItems iterable))

/-- What a loop over `iterable` visits, when `iterOf` found `found` and the
loop body is `body`. -/
def loopItems (iterable : Expr) (body : Stmt) (found : Option (Ty × IR.Expr)) : TM (Ty × IR.Expr) := do
  if Stmt.mutatesIterable iterable body then
    reject iterable.span "a loop may not change the map or set that it runs over"
  orReject found iterable.span "a loop must run over an array, a set, a map, a string or xs.entries()"

/-- A piece of an array literal: an element, or the list of values that a
spread `...e` gives, with their type. -/
inductive ElemPart where
  | one (c : Code)
  | many (elem : Ty) (items : IR.Expr)

/-- The piece as a `Code`, for `elementType`, which reads only its type. -/
def ElemPart.asCode : ElemPart → Code
  | .one c => c
  | .many t items => ⟨items, false, t⟩

/-- An element of an array literal, where `expected` is the type of the array
when the context gives one, and `tr` translates an expression. A spread
`...e` iterates `e` (ECMA-262 §13.2.4.1), so it gives the values that a loop
over `e` visits: the elements of an array or a set, the entries of a map,
or what `iterOf` finds in `xs.entries()`. -/
def translateElem (tr : Option Ty → Expr → TM Code) (expected : Option Ty) (e : Expr) :
    TM ElemPart :=
  match e.spreadArg? with
  | some (sp, x) => do
    let (t, li) ← orReject (← iterOf (tr expected) (tr none) x) sp
      "a spread '...' in an array needs an array, a set, a map, a string or xs.entries()"
    pure (.many t li)
  | none => do
    let elem := match expected with
      | some (.array t) => some t
      | _ => none
    pure (.one (← tr elem e))

/-- The lists that the output joins with `++`: each spread's list, and one
literal for each run of elements between them. -/
def partLists (unions : List UnionInfo) (t : Ty) : List ElemPart → List IR.Expr
  | [] => []
  | .many _ items :: ps => items :: partLists unions t ps
  | .one c :: ps =>
    let value := (c.into unions (some t)).value
    match partLists unions t ps with
    | .list xs _ :: rest => .list (value :: xs) t.lean :: rest
    | rest => .list [value] t.lean :: rest

/-- Each piece has the array's element type `elem`. An element may have a
type that fits `elem`, which Lean converts it to in the literal, but Lean does
not convert the elements of a list, so a spread must have `elem` itself. -/
def checkParts (elem : Ty) : List (ElemPart × Expr) → TM Unit
  | [] => pure ()
  | (.one c, e) :: ps => do
    unless c.type.assignableTo elem do reject e.span "the element does not have the array's element type"
    checkParts elem ps
  | (.many t _, e) :: ps => do
    unless t == elem do reject e.span "the spread's elements do not have the array's element type"
    checkParts elem ps

/-- An array literal with a spread, such as `[...xs, x]`: `xs ++ [x]`. The
element type comes from the context, or else from the elements and the
spreads. -/
def translateSpreadArray (tr : Option Ty → Expr → TM Code) (expected : Option Ty) (s : Span)
    (elems : List Expr) : TM Code := do
  let parts ← elems.mapM (translateElem tr expected)
  let expectedElem := match expected with
    | some (.array t) => some t
    | _ => none
  let elem ← elementType s expectedElem (parts.map ElemPart.asCode)
  checkParts elem (parts.zip elems)
  let unions := (← get).unions
  return ⟨.ext .append (partLists unions elem parts), false, .array elem⟩

/-- The receiver of `size`, `get` or `has`: an owned map as its local, as
`ownedMap?` reads it, and any other expression as `tr` translates it. -/
def translateRecv (tr : Expr → TM Code) (env : Env) (e : Expr) : TM Code :=
  match ownedMap? env e with
  | some c => pure c
  | none => tr e

/-- `new Date(t)` on a number. `new Date()` reads the clock, and a date from
its parts or from a string reads the time zone or parses, so they stay
refused. -/
def translateNewDate (tr : Option Ty → Expr → TM Code) (env : Env) (s : Span) (args : List Expr) :
    TM Code := do
  if env.has "Date" then reject s "a local named Date hides the global Date"
  let [arg] := args
    | reject s ("new Date takes one number here: new Date() reads the clock, and new Date(y, m, …) " ++
        "reads the time zone of the host")
  let t ← tr none arg
  unless t.type == .number do
    reject arg.span "new Date(v) needs a number; a string would be parsed, which is up to the engine"
  return ⟨.ext .dateOfNumber [t.value], false, .date⟩

/-- `new Map()` or `new Set()`, a map or a set without entries, or
`new Map(items)` or `new Set(items)`, which sets each `[key, value]` or adds
each value that `items` visits. `tr` translates an expression where a type is
expected. The type comes from the type arguments, or from the context, as in
`const m: Map<K, V> = new Map()`, or else from `items`. -/
def translateNew (tr : Option Ty → Expr → TM Code) (env : Env) (expected : Option Ty) (s : Span)
    (callee : String) (typeArgs : List TypeExpr) (args : List Expr) : TM Code := do
  -- `Date` is not generic, so tsc refuses type arguments for it (TS2558).
  if callee == "Date" then
    if typeArgs.isEmpty then translateNewDate tr env s args
    else reject s "new Date takes no type arguments"
  else
  let isMap := callee == "Map"
  unless isMap || callee == "Set" do reject s "only new Date(t), new Map() and new Set() are supported"
  if env.has callee then reject s s!"a local named {callee} hides the global {callee}"
  match args with
  | [] =>
    let type ← if isMap then newMapType s typeArgs expected else newSetType s typeArgs expected
    return ⟨.ascribe (.ext (if isMap then .mapEmpty else .setEmpty) []) type.lean, false, type⟩
  | [arg] =>
    let declared ← if isMap then declaredMapType s typeArgs expected else declaredSetType s typeArgs expected
    let found ← iterOf (translateRecv (tr (declared.map fun t => if isMap then t.entriesOf else t.elemsOf)) env)
      (translateRecv (tr none) env) arg
    let (elem, li) ← orReject found arg.span
      (if isMap then "new Map takes an array of [key, value] entries, or a map"
       else "new Set takes an array, a set, a map or a string")
    let type ← if isMap then mapOfEntriesType arg.span declared elem else setOfElemsType arg.span declared elem
    return ⟨.ascribe (.ext (if isMap then .mapOfList else .setOfList) [li]) type.lean, false, type⟩
  | _ => reject s s!"new {callee} takes at most one argument"

/-- The element type of an array. -/
def Ty.element? : Ty → Option Ty
  | .array t => some t
  | _ => none

/-- `T | undefined` for a `T` that is neither nullable nor optional, as an
element of a `match` result is. -/
def Ty.isPlainOptional : Ty → Bool
  | .optional t => !t.isMaybe
  | _ => false

/-- The type of `xs[i]` on an array of elements of type `elem`: the element,
or `undefined` when `i` is not an index. An element that may be `undefined`
already gives `undefined` there, so its type stays. -/
def indexType (elem : Ty) : Ty := if elem.isPlainOptional then elem else .optional elem

/-- The code of `xs[i]` from the code of the lookup, whose Lean value is an
`Option` of the element. When an element may be `undefined`, `undefined`
in it and past the end are the same JS value, so `join` merges the two
layers. The value is the same: `nullishFlatten` passes it on. -/
def flattenIndex (elem : Ty) (code : IR.Expr) : IR.Expr :=
  if elem.isPlainOptional then
    .ext .nullishFlatten [match code with
      | .ascribe .. => code
      | _ => .ascribe code (Ty.optional elem).lean]
  else code

/-- `xs[k]` with a number literal `k`, on the array `xs` of elements of type
`elem`. A number literal is the integer it names, whatever the model of
numbers. -/
def indexLiteral (s : Span) (text : String) (xs : Code) (elem : Ty) : TM Code := do
  let k ← orReject (safeIntegerValue? text) s "a number literal must be a safe integer"
  unless 0 ≤ k do reject s "an index must not be negative"
  -- `xs[k]?` needs its type written out: Lean picks the element type from
  -- the context first, which can be wrong, as in `let v := xs[1]?`.
  return ⟨flattenIndex elem (.ascribe (.ext (.indexLit k.toNat) [xs.value]) (Ty.optional elem).lean), false,
    indexType elem⟩

/-- `xs[i]` with the code `i` of a number. -/
def indexNumber (s : Span) (xs i : Code) (elem : Ty) : TM Code := do
  unless i.type == .number do reject s "the index of an array must be a number"
  return ⟨flattenIndex elem (.ext .indexNumber [xs.value, i.value]), false, indexType elem⟩

/-- The receiver and the method of a call such as `xs.includes(v)`, for a
method that takes no callback. `Number.isNaN(x)` and the like are calls of the
global `Number`, not of an array. -/
def arrayCallOf : Expr → Option (Expr × String)
  | .member _ recv name => if recv.namesGlobal then none else some (recv, name)
  | _ => none

/-- The start and the end of `slice`, from the integers of its arguments: a
missing start is `0`, and a missing end is none, the length. -/
def sliceBounds : List Int → Option (Int × Option Int)
  | [] => some (0, none)
  | [k] => some (k, none)
  | [k, e] => some (k, some e)
  | _ => none

/-- The code of the integer `k`: `(k : Int)`, or `(-(k : Int))` for a negative
`k`, because the IR writes only literals that are not negative. -/
def intCode (k : Int) : IR.Expr :=
  if 0 ≤ k then .int k else .neg (.int (-k))

/-- A bound of `slice` as an integer, in a call where some bound is not an
integer literal: a literal is its integer, and any other argument must be a
number, which `JSNumber.toIndexInt` reads as `slice` does. `tr` translates
the argument. -/
def sliceBound (tr : Expr → TM Code) (arg : Expr) : TM IR.Expr :=
  match Eval.intLiteral? arg with
  | some k => pure (intCode k)
  | none => do
    let c ← tr arg
    unless c.type == .number do reject arg.span "an argument of 'slice' must be a number"
    pure (.ext .toIndexInt [c.value])

/-- `e` is an arrow function. -/
def _root_.tolean.TypeScript.Syntax.Expr.isArrow : Expr → Bool
  | .arrow .. | .arrowBlock .. => true
  | _ => false

/-- Why an arrow function with a body in braces is refused. -/
def blockCallbackReason : String :=
  "an arrow function with a body in braces is not translated yet (#452); " ++
    "write the body as an expression, or move it into a local function"

/-- The methods of a string that the subset has. -/
def stringMethods : List IR.StringMethod :=
  [.startsWith, .endsWith, .includes, .indexOf, .trim, .trimStart, .trimEnd, .split, .at, .slice,
   .padStart, .padEnd, .toUpperCase, .toLowerCase, .regexpReplace,
   .regexpReplaceAll, .regexpMatch]

/-- The method of a string that `name` names, among those the subset has. -/
def stringMethod? (name : String) : Option IR.StringMethod :=
  stringMethods.find? (·.name == name)

/-- The types of the arguments that a method of a string takes here: those
that a call must pass, then those that it may leave out. JS converts a string
argument with ToString, which the subset has only on strings, and a number
argument with ToIntegerOrInfinity. Padding still needs an integer literal
so that the translator can check the engine's length limit. -/
def StringMethod.params : IR.StringMethod → List Ty × List Ty
  | .startsWith | .endsWith | .includes | .indexOf | .split => ([.string], [.number])
  | .trim | .trimStart | .trimEnd | .toUpperCase | .toLowerCase => ([], [])
  | .at => ([.number], [])
  | .slice => ([], [.number, .number])
  | .padStart | .padEnd => ([.number], [.string])
  | .regexpReplace | .regexpReplaceAll => ([.regexp, .string], [])
  | .regexpMatch => ([.regexp], [])

/-- The arguments of a call fit the method: there are at least as many as it
must take and no more than it can, each has the type of its parameter, and
each padding length is an integer literal. `types` are the types of the arguments, and
`lits` are the integer literals that they are. -/
def StringMethod.fits (m : IR.StringMethod) (types : List Ty) (lits : List (Option Int)) : Bool :=
  let all := (StringMethod.params m).1 ++ (StringMethod.params m).2
  (StringMethod.params m).1.length ≤ types.length && types.length ≤ all.length &&
    types == all.take types.length &&
    (types.zip lits).all fun (t, k) =>
      t != .number || k.isSome || (m != .padStart && m != .padEnd)

/-- What a call of the method must pass, for the message that refuses another
call. -/
def StringMethod.usage (method : String) : IR.StringMethod → String
  | .regexpReplace => "'replace' takes a regular expression literal and a literal string"
  | .regexpReplaceAll => "'replaceAll' takes a regular expression literal with the flag 'g' and a literal string"
  | .regexpMatch => "'match' takes one regular expression"
  | .startsWith | .endsWith | .includes | .indexOf =>
    s!"'{method}' takes a string and perhaps a number position"
  | .split => "'split' takes a string separator and perhaps a number limit"
  | .trim | .trimStart | .trimEnd | .toUpperCase | .toLowerCase => s!"'{method}' takes no arguments"
  | .at => "'at' on a string takes one number"
  | .slice => "'slice' on a string takes at most two numbers"
  | .padStart | .padEnd =>
    s!"'{method}' takes an integer literal length and perhaps a string to fill with; " ++
    "a dynamic length can throw RangeError, whose engine-defined message is not modeled"

/-- The longest string that every engine can make. V8 has the smallest limit,
2^28 - 16 code units on 32-bit systems. JS throws a `RangeError` for a longer
one, which the model does not. -/
def maxStringLength : Int := 2 ^ 28 - 16

/-- The call pads to a length that an engine may refuse to make. -/
def StringMethod.padsTooFar : IR.StringMethod → List (Option Int) → Bool
  | .padStart, some n :: _ | .padEnd, some n :: _ => maxStringLength < n
  | _, _ => false

/-- The type of the value of a method of a string. -/
def StringMethod.result : IR.StringMethod → Ty
  | .regexpReplace | .regexpReplaceAll => .string
  -- RegExpMatchArray | null. An element is undefined for a capture that did
  -- not take part, so the type says so, unlike the `string` of TypeScript.
  | .regexpMatch => .nullable (.array (.optional .string))
  | .startsWith | .endsWith | .includes => .boolean
  | .indexOf => .number
  | .trim | .trimStart | .trimEnd | .slice | .padStart | .padEnd | .toUpperCase | .toLowerCase => .string
  | .split => .array .string
  | .at => .optional .string

/-- The edition from which a method of a string means what the model says,
when that is later than ES2015. -/
def StringMethod.feature : IR.StringMethod → Option Feature
  | .regexpReplace => some .regexpReplace
  | .regexpReplaceAll => some .stringReplaceAll
  | .regexpMatch => some .regexpMatch
  | .trim => some .trimWhiteSpace
  | .trimStart | .trimEnd => some .trimStartEnd
  | .padStart | .padEnd => some .stringPad
  | .at => some .stringAt
  | _ => none

/-- `JSON.stringify` gives a string on a value of type `t`, and the Lean value
fixes the text: a string, a number, a boolean, `null`, a member of a literal
union, a `Date`, or an array, a tuple or a nullable value of such values. A
date writes `null` when it is invalid and the text of `toISOString`
otherwise (Date.prototype.toJSON, ECMA-262 §21.4.4.37), so its time value
fixes the text. Two JS values
that Tolean gives the same Lean value must give the same text, or a theorem
about the output could be false in JS. An object breaks that: a caller may
pass `{ y: 1, x: 2 }` for an interface that declares `x` first, or an object
with more properties, and `JSON.stringify` writes them in their own order. A
map or a set could carry properties of its own too. A bigint makes
`JSON.stringify` throw (ECMA-262 §25.5.2.2), `undefined` gives `undefined`,
and a type parameter could be either. Two types that Lean writes alike break
it too. Lean writes `[A, [B, C]]` and `[A, B, C]` both as `A × B × C`, so a
tuple whose last element is a tuple is refused. A type of one string literal,
such as `'circle'`, is a tag, which another literal could share. `fuel`
bounds the depth of the type. -/
def Ty.jsonSafe : Nat → Ty → Bool
  | 0, _ => false
  | fuel + 1, t =>
    match t with
    | .number | .boolean | .string | .null | .enum _ | .date => true
    | .nullable v | .array v => Ty.jsonSafe fuel v
    | .tuple ts => !(ts.getLast?.any (· matches .tuple _)) && ts.all (Ty.jsonSafe fuel)
    | _ => false

/-- How deep `JSON.stringify` may look into the type of its argument. -/
def jsonDepth : Nat := 64

/-- A value of type `t` may hold a `Date`, which `JSON.stringify` writes
through Date.prototype.toJSON. `fuel` bounds the depth of the type. -/
def Ty.jsonDate : Nat → Ty → Bool
  | 0, _ => false
  | fuel + 1, t =>
    match t with
    | .date => true
    | .nullable v | .array v => Ty.jsonDate fuel v
    | .tuple ts => ts.any (Ty.jsonDate fuel)
    | _ => false

/-- The code for `JSON.stringify(x)`, where `a` is the code of `x`, at `span`. -/
def jsonCall (span : Span) (a : Code) : TM Code := do
  unless Ty.jsonSafe jsonDepth a.type do
    reject span ("JSON.stringify needs a string, a number, a boolean, null or a Date, or an array, a tuple or a " ++
      "nullable value of them; an object's text depends on the order of its keys, which a caller chooses")
  if Ty.jsonDate jsonDepth a.type then requireFeature span .dateToJSON
  return ⟨.ext .jsonStringify [.ascribe a.value a.type.lean], false, .string⟩

/-- The method changes case, which the model has only on ASCII strings. -/
def StringMethod.changesCase : IR.StringMethod → Bool
  | .toUpperCase | .toLowerCase => true
  | _ => false

/-- The translator can show that the string that `e` gives is ASCII: a
literal of ASCII text, or `+`, `trim`, `trimStart`, `trimEnd`, `slice` or a
case change of such strings. -/
def asciiString : IR.Expr → Bool
  | .string text => text.toList.all fun (c : Char) => c.toNat < 0x80
  | .ext (.stringAppend .string .string) [a, b] => asciiString a && asciiString b
  | .ext (.stringMethod m _) (s :: _) =>
    [IR.StringMethod.trim, .trimStart, .trimEnd, .slice, .toUpperCase, .toLowerCase].contains m &&
      asciiString s
  | _ => false

/-- Refuse the code when the target does not have `f`. -/
def requireFeature? (s : Span) : Option Feature → TM Unit
  | some f => requireFeature s f
  | none => pure ()

/-- A replacement template whose GetSubstitution result is the same from
ES2015 to ES2024, for a pattern with `count` captures. ES2015 to ES2022 leave
`$n` and `$nn` to the engine when the index exceeds the capture count, and
ES2023 defines a fallback, so such a reference and `$0` are refused. -/
def stableSubstitution (count : Nat) : List Char → Bool
  | '$' :: '$' :: rest => stableSubstitution count rest
  | '$' :: d :: e :: more =>
    let one := d.toNat - 48
    if d.isDigit then
      if e.isDigit then
        let two := one * 10 + (e.toNat - 48)
        1 ≤ two && two ≤ count && stableSubstitution count more
      else 1 ≤ one && one ≤ count && stableSubstitution count (e :: more)
    else stableSubstitution count (d :: e :: more)
  | ['$', d] => !d.isDigit || (1 ≤ d.toNat - 48 && d.toNat - 48 ≤ count)
  | _ :: rest => stableSubstitution count rest
  | [] => true

/-- Replacement needs a direct literal pattern and a literal template whose
substitutions every edition defines alike. `replaceAll` also needs the flag
`g`, without which it throws a `TypeError`. -/
def unsafeReplacement (method : IR.StringMethod) (args : List Code) : Bool :=
  if method == .regexpReplace || method == .regexpReplaceAll then
    match args.map Code.value with
    | [.ext (.regexpLiteral r) [], .string text] =>
      !stableSubstitution r.captureCount text.toList ||
        (method == .regexpReplaceAll && !r.flags.global)
    | _ => true
  else false

/-- A regular expression literal. The flags `g` and `y` make `test` and
`exec` read and write `lastIndex`, so `fresh` admits them only where the
literal is a new object that nothing else sees: the direct argument of
`replace`, `replaceAll` or `match`, or the direct receiver of `test`. Its
`lastIndex` is then 0. `s` dates from ES2018. -/
def regexpLiteral (s : Span) (source : String) (target : Edition) (flags : String) (fresh : Bool) :
    TM Code := do
  requireFeature s .regexp
  if (Syntax.RegExp.hasFlag flags 'g' || Syntax.RegExp.hasFlag flags 'y') && !fresh then
    reject s "the regular expression flags 'g' and 'y' are supported only on a literal that is the direct argument of 'replace', 'replaceAll' or 'match' or the direct receiver of 'test'"
  if Syntax.RegExp.hasFlag flags 'y' then requireFeature s .regexpSticky
  if Syntax.RegExp.hasFlag flags 's' then requireFeature s .regexpDotAll
  if Syntax.RegExp.hasFlag flags 'u' then requireFeature s .regexpUnicode
  match Syntax.RegExp.literal source target flags with
  | .error msg => reject s msg
  | .ok r => return ⟨.ext (.regexpLiteral r) [], false, .regexp⟩

/-- The receiver of a method call, where `other` translates any receiver
but a regular expression literal. Such a literal is a fresh object, so it
may have `g` or `y`; only `test` is accepted on it. -/
def callRecv (recv : Expr) (other : TM Code) : TM Code :=
  match recv with
  | .regexp s source target flags => regexpLiteral s source target flags true
  | _ => other

/-- The code for `str.method(args)`, a method of a string, where `str` is the
code of the receiver, `args` are the codes of the arguments, and `lits` are
the integer literals that the arguments are. -/
def stringCall (s : Span) (method : String) (str : Code) (args : List Code) (lits : List (Option Int)) :
    TM Code :=
  if str.type == .string then
    match stringMethod? method with
    | some m =>
      if StringMethod.fits m (args.map (·.type)) lits then
        if StringMethod.padsTooFar m lits then
          reject s s!"'{method}' to more than {maxStringLength} code units could make a string that an engine refuses"
        else if unsafeReplacement m args || (StringMethod.changesCase m && !asciiString str.value) then
          reject s (if m == .regexpReplace || m == .regexpReplaceAll then
            s!"'{method}' needs a direct regular expression literal, with the flag 'g' for 'replaceAll', and a literal replacement; '$0' and '$n' past the last capture are refused because ES2015 to ES2022 leave them to the engine"
          else s!"'{method}' is supported only on a string that is ASCII, such as a literal; " ++
            "on other strings its result depends on the Unicode version of the engine")
        else do
          requireFeature? s (StringMethod.feature m)
          return ⟨.ext (.stringMethod m lits) (str.value :: args.map (·.value)), false, StringMethod.result m⟩
      else reject s (StringMethod.usage method m)
    | none => reject s s!"the string method '{method}' is not supported here"
  else reject s s!"only a string has the method '{method}' here"

/-- The type that the context gives the arguments of the array method
`method` on elements of type `elem`: for `includes`, the element type, so that
a string can be a constructor of a literal union. -/
def arrayArgExpected (method : String) (elem : Ty) : Option Ty :=
  if method == "includes" then some elem else none

/-- The operation that `xs.includes(x)` becomes on elements of type `elem`.
SameValueZero is `=` on integers, booleans, strings and the constructors of a
literal union. On numbers it is `JSNumber.eq`, except that `NaN` is the same
as `NaN`. On objects it compares identities, which the output cannot. -/
def includesOp? (elem : Ty) : Option IR.ExprExt :=
  if elem == .number then some .includesNumber
  else if elem.isEqPrimitive then some .includes
  else none

/-- The code for `xs.method(args)`, a method of an array that takes no
callback, where the elements of `xs` have the type `elem` and `args` are the
codes of the arguments. -/
def arrayCall (s : Span) (method : String) (elem : Ty) (xs : Code) (args : List Code) : TM Code := do
  if method == "includes" then
    let [x] := args
      | reject s "'includes' takes one argument here; the index to start at is not supported"
    unless x.type == elem do reject s "the argument of 'includes' must have the element type of the array"
    requireFeature s .arrayIncludes
    let op ← orReject (includesOp? elem) s
      "'includes' needs an array of numbers, bigints, booleans, strings or a literal union"
    -- `x ∈ xs` is a `Prop`.
    return ⟨.ext op [xs.value, x.value], op == .includes, .boolean⟩
  reject s s!"the array method '{method}' is not supported here"

/-- The places of a pattern on a tuple `v` of `size` elements, from the
element `i` on: each name with the type of its element and the code that
reads it. -/
def tuplePlaces (v : IR.Expr) (size : Nat) : List (Option String) → List Ty → Nat →
    List (String × Ty × IR.Expr)
  | x :: xs, t :: ts, i => (x.map fun n => (n, t, .proj v i size)).toList ++ tuplePlaces v size xs ts (i + 1)
  | _, _, _ => []

/-- Declare each name of a pattern, in order. -/
def declarePlaces (s : Span) (binding : Binding) (env : Env) (reads : List (String × Ty × IR.Expr))
    (quoted : Bool := false) : TM Env :=
  match reads with
  | [] => pure env
  | (n, t, _) :: ps => do declarePlaces s binding (← declare env s n binding t quoted) ps quoted

/-- `let a := e₁; let b := e₂; body`: each name of `reads` bound to the value
of its code, in order, around `body`. -/
def letsIn : List (String × Ty × IR.Expr) → IR.Expr → IR.Expr
  | [], body => body
  | (n, _, e) :: reads, body => .letIn n e (letsIn reads body)

/-- Declare the element parameter `p` of a callback whose elements have the
type `elem`. The result is the scope of the body, the name of the output's
parameter, and the reads that bind the names of a pattern. A pattern
`([a, b]) => e` on an array of tuples becomes `fun b => let a := b.1; let b :=
b.2.1; e`: the function's parameter is the last name, which the last `let`
shadows, so it hides no name of the scope that the body reads. -/
def declareCallbackParam (env : Env) (p : Param) (elem : Ty) :
    TM (Env × String × List (String × Ty × IR.Expr)) :=
  match p.pattern with
  | none => do pure (← declare env p.span p.name .param elem, p.name, [])
  | some pattern => do
    let tys ← orReject elem.tupleElems? p.span
      "an array pattern parameter needs an array of tuples, such as [bigint, string][]"
    if pattern.rest.isSome then reject p.span "a rest element on a tuple is not supported"
    unless pattern.elems.length ≤ tys.length do reject p.span s!"the tuple has only {tys.length} elements"
    let root ← orReject (pattern.elems.filterMap id).getLast? p.span "the pattern must name an element"
    let reads := tuplePlaces (.var root) tys.length pattern.elems tys 0
    pure (← declarePlaces p.span .param env reads, root, reads)

/-- A callback parameter annotation must match the supplied argument type. -/
def checkParamType (p : Param) (elem : Ty) : TM Unit := do
  if let some t := p.type then
    unless (← translateType t) == elem do
      reject p.span "the callback parameter must have its expected argument type"

/-- A parameter that the translation binds by its name: not an array
pattern. -/
def checkNamedParam (p : Param) : TM Unit := do
  if p.pattern.isSome then reject p.span namedParamReason

/-- The first parameter of the callback of `reduce`, if it has a type, has the
type of the initial value. -/
def checkAccType (a : Param) (accType : Ty) : TM Unit := do
  if let some t := a.type then
    unless (← translateType t) == accType do
      reject a.span "the first parameter of 'reduce' must have the type of the initial value"

/-- The index parameter of a callback of `map`, if it has a type, has the type
`number`. -/
def checkIndexType (q : Param) : TM Unit := do
  if let some t := q.type then
    unless (← translateType t) == .number do reject q.span "the index of an array is a number"

/-- The type that the body of a callback is translated for: for `map`, the
element type of the array that the context expects, which an object literal
needs. -/
def callbackExpected : IR.ListMethod → Option Ty → Option Ty
  | .map, some (.array t) => some t
  | _, _ => none

/-- The type of `xs.method(cb)`, where the elements of `xs` have the type
`elem` and the body of `cb` has the type `body`. -/
def callbackResult (s bodySpan : Span) (method : IR.ListMethod) (elem body : Ty) : TM Ty := do
  if method == .map then
    if body == .null || body matches .optional _ || body matches .literal _ then
      reject bodySpan "the callback of 'map' must give a value of a type that an array can hold"
    return .array body
  unless body == .boolean do reject bodySpan "the callback must give a boolean"
  match method with
  | .filter => return .array elem
  | .find | .findLast =>
    if method == .findLast then requireFeature s .arrayFindLast
    -- The output has one `none` for `undefined` and `null`.
    if elem.isNullable || elem matches .optional _ then
      reject s "'find' on an array of nullable values could give null or undefined"
    return .optional elem
  | .findIndex => return .number
  | _ => return .boolean

/-- The type of `x.f1.f2…` after `?.`, where `x` has the interface `ref`:
whether the last field is optional, and the type of the chain. Each field
before the last must be a required field of an interface type, because
`.` on `null` or `undefined` throws. -/
def optPathRest (s : Span) (ref : DeclRef) (args : List Ty) : List String → TM (Bool × Ty)
  | [] => reject s "a chain after '?.' must read a property"
  | [f] => optFieldType s (.nullable (.struct ref args)) f
  | f :: rest => do
    let ctx : Ctx ← get
    let field? := (ctx.knownStructs.find? fun (i : StructInfo) => i.ref == ref).bind
      fun info => (info.fieldsAt args).lookup f
    match field? with
    | some (.struct ref' args') => optPathRest s ref' args' rest
    | some (.optional _) | some (.nullable _) =>
      reject s s!"'{f}' may be null or undefined, so the property after it needs '?.' too"
    | some _ => reject s s!"a property after '{f}' needs a value of an interface type"
    | none => reject s "only fields of interfaces declared in this file, or exported by the files before it, may be read"

/-- The type of `x?.f1.f2…` on a value of type `t`: whether the last field is
optional, and the type of the chain, which is `undefined` when `x` is
`null` or `undefined`. -/
def optPathType (s : Span) (t : Ty) : List String → TM (Bool × Ty)
  | [] => reject s "a chain after '?.' must read a property"
  | [f] => optFieldType s t f
  | f :: rest => do
    let (bind, ft) ← optFieldType s t f
    if bind then reject s s!"'{f}' may be undefined, so the property after it needs '?.' too"
    let .optional (.struct ref args) := ft
      | reject s s!"a property after '{f}' needs a value of an interface type"
    optPathRest s ref args rest

/-- The receiver and the method of `xs.toSorted(…)` or `xs.sort(…)`. -/
def sortOf : Expr → Option (Expr × String)
  | .member _ recv "toSorted" => some (recv, "toSorted")
  | .member _ recv "sort" => some (recv, "sort")
  | _ => none

/-- The fields that `e` reads from the parameter `name`: `[]` for `name`,
`["k"]` for `name.k`, and so on. -/
def keyPath? (name : String) : Expr → Option (List String)
  | .ident _ n => if n == name then some [] else none
  | .member _ obj f => (keyPath? name obj).map (· ++ [f])
  | .paren _ e => keyPath? name e
  | _ => none

/-- `x < y` or `x > y`, where one side reads a key of `a` and the other the
same key of `b`: the fields of the key, and whether the test holds when the
key of `a` is the smaller one. -/
def keyTest? (a b : String) : Expr → Option (List String × Bool)
  | .paren _ e => keyTest? a b e
  | .binary _ op x y =>
    let less := if op == .lt then some true else if op == .gt then some false else none
    match less, keyPath? a x, keyPath? b y, keyPath? b x, keyPath? a y with
    | some l, some p, some q, _, _ => if p == q then some (p, l) else none
    | some l, _, _, some p, some q => if p == q then some (p, !l) else none
    | _, _, _, _, _ => none
  | _ => none

/-- `x - y`, where one side reads a key of `a` and the other the same key of
`b`: the fields of the key, and whether `x` is the key of `a`, which sorts
from the least. -/
def keyDifference? (a b : String) : Expr → Option (List String × Bool)
  | .paren _ e => keyDifference? a b e
  | .binary _ .sub x y =>
    match keyPath? a x, keyPath? b y, keyPath? b x, keyPath? a y with
    | some p, some q, _, _ => if p == q then some (p, true) else none
    | _, _, some p, some q => if p == q then some (p, false) else none
    | _, _, _, _ => none
  | _ => none

mutual

/-- The keys that a comparator of `a` and `b` compares, in order, when it
has the shape `(a.k < b.k) ? -1 : (a.k > b.k) ? 1 : rest`. The tests may
come in the other order, the signs may be reversed to sort from the
greatest, and `rest` is `0` or a comparison of the next key. The last
comparison may also be a difference, `a.k - b.k` or `b.k - a.k`. Each key
comes with whether it is a difference, and whether it sorts from the least.
Such a comparator is consistent when each key is totally ordered on the
elements. -/
def keyComparator? (a b : String) : Expr → Option (List (List String × Bool × Bool))
  | .paren _ e => keyComparator? a b e
  | .cond _ t r e => keySecond? a b t r e
  | e => (keyDifference? a b e).map fun (p, up) => [(p, true, up)]

/-- The rest of `keyComparator?` after `t ? r : `, on the expression after
the `:`. -/
def keySecond? (a b : String) (t r : Expr) : Expr → Option (List (List String × Bool × Bool))
  | .paren _ e => keySecond? a b t r e
  | .cond _ t' r' rest => do
    let (p, less) ← keyTest? a b t
    let (p', less') ← keyTest? a b t'
    let s ← Eval.intLiteral? r
    let s' ← Eval.intLiteral? r'
    unless p == p' && less != less' && (s == 1 || s == -1) && s' == -s do none
    let tail ← if Eval.intLiteral? rest == some 0 then some [] else keyComparator? a b rest
    -- `-1` where the key of `a` is the smaller one sorts from the least.
    return (p, false, less == (s == -1)) :: tail
  | _ => none

end

/-- The type of the key at `path` in a value of type `t`: the type of a field,
of a field of it, and so on. -/
def keyType (s : Span) : Ty → List String → TM Ty
  | t, [] => pure t
  | .struct ref args, f :: rest => do
    let info ← orReject ((← get).knownStructs.find? (·.ref == ref)) s
      "only fields of interfaces declared in this file, or exported by the files before it, may be read"
    let t ← orReject ((info.fieldsAt args).lookup f) s s!"'{f}' is not a field"
    keyType s t rest
  | _, _ :: _ => reject s "a key of a comparator must be a field of an interface"

/-- `applyOperator`, after a string operand becomes a constructor where the
other operand is of a literal union. -/
def translateOperator (s : Span) (op : BinOp) (r : Expr) (a b : Code) : TM Code := do
  let known := (← get).knownEnums
  applyOperator s op r (enumOperand known a b.type) (enumOperand known b a.type)

/-- The defined branch of a short-circuiting absent-value test. -/
def translateBooleanMatch (rhs : Env → TM Code) (env : Env) (name : String)
    (value : Ty) (kind : IR.MatchNullKind) (op : BinOp) (span : Span) : TM Code := do
  let whenSome ← rhs (env.narrow name value)
  unless whenSome.type == .boolean do reject span s!"'{op.symbol}' needs two booleans"
  return ⟨.matchNull name (.bool (op == .or)) whenSome.value kind, false, .boolean⟩

/-- The value assigned by a simple or arithmetic callback assignment. -/
def callbackAssignment : Expr → Option (String × Expr)
  | .assign s op (.ident ns name) rhs =>
    match op with
    | .assign => some (name, rhs)
    | .add => some (name, .binary s .add (.ident ns name) rhs)
    | .sub => some (name, .binary s .sub (.ident ns name) rhs)
    | .mul => some (name, .binary s .mul (.ident ns name) rhs)
    | _ => none
  | _ => none

def compileCallbackUpdate (tr : Env → Option Ty → Expr → TM Code)
    (env : Env) (s : Span) (e : Expr) : TM (String × Code) := do
  let (name, value) ← orReject (callbackAssignment e) s "a callback statement must assign a let local"
  let loc ← orReject (env.lookup name) s "the assigned callback local is not declared"
  unless loc.binding == .«let» do reject s "only a local declared with let may be assigned"
  let c ← tr env (some loc.type) value
  unless c.type == loc.type do reject s "the value must have the local's type"
  return (name, c)

mutual

/-- A branch that updates existing locals and then evaluates `k`. Its source
environment keeps its length, so leaving a block cannot expose new bindings. -/
def compileCallbackChanges (fuel : Nat) (tr : Env → Option Ty → Expr → TM Code)
    (env : Env) (s : Span) (stmt : Stmt) (k : Code) : TM Code := do
  let fuel + 1 := fuel | tooDeep
  match stmt with
  | .empty _ => return k
  | .exprStmt sp e =>
    let (name, c) ← compileCallbackUpdate tr env sp e
    return ⟨.letIn name c.value k.value, false, k.type⟩
  | .block _ ss => compileCallbackChangesList fuel tr env s ss k
  | .ifStmt sp test t f =>
    let c ← tr env (some .boolean) test
    unless c.type == .boolean do reject test.span "a condition must be a boolean"
    let a ← compileCallbackChanges fuel tr env s t k
    let b ← compileCallbackChanges fuel tr env s (f.getD (.empty sp)) k
    return ⟨.ite c.value a.value b.value, false, k.type⟩
  | _ => reject stmt.span "a callback branch that continues may contain assignments, but not declarations, returns or loops"

def compileCallbackChangesList (fuel : Nat) (tr : Env → Option Ty → Expr → TM Code)
    (env : Env) (s : Span) (ss : List Stmt) (k : Code) : TM Code := do
  let fuel + 1 := fuel | tooDeep
  match ss with
  | [] => return k
  | stmt :: rest =>
    if stmt.constAssignedIn rest then reject stmt.span "a callback may not assign a const"
    let tail ← compileCallbackChangesList fuel tr env s rest k
    compileCallbackChanges fuel tr env s stmt tail

end

mutual

/-- Check a continuing branch before compiling its continuation. Otherwise a
later assignment could report a missing local before its declaration refuses. -/
def callbackChangesUnsupported : Stmt → Option (Span × String)
  | .empty _ => none
  | .exprStmt s e =>
    if (callbackAssignment e).isSome then none
    else some (s, "a non-assignment expression statement")
  | .varDecl s _ => some (s, "a declaration")
  | .destructure s _ _ _ _ | .objectDestructure s _ _ _ _ =>
    some (s, "a destructuring declaration")
  | .returnStmt s _ => some (s, "a return")
  | .forOfStmt s _ _ _ _ | .forOfPattern s _ _ _ _ | .forStmt s _ _ _ _ |
    .whileStmt s _ _ => some (s, "a loop")
  | .block _ ss => callbackChangesListUnsupported ss
  | .ifStmt _ _ t f =>
    match callbackChangesUnsupported t with
    | some issue => some issue
    | none =>
      match f with
      | some f => callbackChangesUnsupported f
      | none => none
  | stmt => some (stmt.span, "this statement")

def callbackChangesListUnsupported : List Stmt → Option (Span × String)
  | [] => none
  | stmt :: rest =>
    match callbackChangesUnsupported stmt with
    | some issue => some issue
    | none => callbackChangesListUnsupported rest

end

mutual

/-- Choose standalone return lowering rather than an updating continuation.
Soundness comes from the selected compiler, not from this syntactic test. -/
def callbackReturns : Stmt → Bool
  | .returnStmt _ (some _) => true
  | .block _ ss => callbackListReturns ss
  | .ifStmt _ _ t (some f) => callbackReturns t && callbackReturns f
  | _ => false

def callbackListReturns : List Stmt → Bool
  | [] => false
  | stmt :: rest => callbackReturns stmt || callbackListReturns rest

end

mutual

def compileCallbackBody (fuel : Nat) (tr : Env → Option Ty → Expr → TM Code)
    (env : Env) (expected : Option Ty) (span : Span) (ss : List Stmt) : TM Code := do
  let fuel + 1 := fuel | tooDeep
  match ss with
  | [] => reject span "a block callback must return a value"
  | stmt :: rest =>
    if stmt.constAssignedIn rest then reject stmt.span "a callback may not assign a const"
    match stmt with
    | .returnStmt rs (some e) =>
      unless rest.isEmpty do reject rs "code after a callback return is unreachable"
      tr env expected e
    | .varDecl s d =>
      let init ← orReject d.init s "a callback declaration needs an initializer"
      let declared ← d.type.mapM translateType
      let c ← tr env declared init
      unless declared.all (· == c.type) do reject s "the value must have the declared type"
      let inner ← declare env s d.name (varBinding d.kind init) c.type
      let b ← compileCallbackBody fuel tr inner expected span rest
      return ⟨.letIn d.name c.value b.value, false, b.type⟩
    | .ifStmt s test t f =>
      let c ← tr env (some .boolean) test
      unless c.type == .boolean do reject test.span "a condition must be a boolean"
      let a ← compileCallbackArm fuel tr env expected span t rest
      let b ← compileCallbackArm fuel tr env (some a.type) span (f.getD (.empty s)) rest
      unless b.type == a.type do reject s "the callback branches must return the same type"
      return ⟨.ite c.value a.value b.value, false, a.type⟩
    | _ =>
      match callbackChangesUnsupported stmt with
      | some (sp, construct) =>
        reject sp s!"{construct} in a callback branch that continues is not supported"
      | none =>
        let k ← compileCallbackBody fuel tr env expected span rest
        compileCallbackChanges fuel tr env span stmt k

def compileCallbackArm (fuel : Nat) (tr : Env → Option Ty → Expr → TM Code)
    (env : Env) (expected : Option Ty) (span : Span) (stmt : Stmt) (rest : List Stmt) : TM Code := do
  let fuel + 1 := fuel | tooDeep
  if callbackReturns stmt then
    compileCallbackBody fuel tr env expected span (blockStatements stmt)
  else
    match callbackChangesUnsupported stmt with
    | some (sp, construct) =>
      reject sp s!"{construct} in a callback branch that continues is not supported"
    | none =>
      let k ← compileCallbackBody fuel tr env expected span rest
      compileCallbackChanges fuel tr env span stmt k

end

/-- The expression translator decreases its own fuel across nested callbacks.
This separate statement budget never restarts that expression fuel. -/
def translateCallbackStatements (tr : Env → Option Ty → Expr → TM Code)
    (env : Env) (expected : Option Ty) (span : Span) (ss : List Stmt) : TM Code := do
  compileCallbackBody (← fuelLimit) tr env expected span ss

/-- The concise-body optimization examines the normalized statement body,
not the original arrow syntax. -/
def callbackExpression? (body : Stmt) : Option Expr :=
  match blockStatements body with
  | [.returnStmt _ (some e)] => some e
  | _ => none

def callbackSpan (body : Stmt) : Span :=
  ((callbackExpression? body).map Expr.span).getD body.span

/-- Prepare the lexical binders independently of method and body syntax.
Only the final binder may destructure: every supported method places its
element binder last in this lexical order. -/
def prepareCallbackParams (env : Env) :
    List (Nat × Param × Ty) → TM (Env × List (Nat × String × IR.Ty) ×
      List (String × Ty × IR.Expr))
  | [] => pure (env, [], [])
  | (position, param, type) :: rest => do
    unless rest.isEmpty do checkNamedParam param
    checkParamType param type
    let (inner, name, reads) ← declareCallbackParam env param type
    let (last, params, after) ← prepareCallbackParams inner rest
    return (last, (position, name, type.lean) :: params, reads ++ after)

/-- Array methods supply their argument types; preparation and lowering do
not distinguish an index parameter from an accumulator or an element. -/
def callbackArgumentType (method : ArrayCallback.Method) (elem acc : Ty) (position : Nat) : Ty :=
  match method, position with
  | .map, 1 => .number
  | .reduce, 0 => acc
  | _, _ => elem

/-- Printing metadata is derived from the callable's argument layout, rather
than another callback implementation for indexed or binary parameters. -/
def callbackListMethod? (method : ArrayCallback.Method)
    (callback : tolean.IR.Lambda IR.Ty IR.Expr) : Option IR.ListMethod :=
  match method with
  | .map => some (match callback.param? 1 with
      | some (index, _) => .mapIdx index
      | none => .map)
  | .filter => some .filter
  | .any => some .any
  | .every => some .all
  | .find => some .find
  | .findIndex => some .findIndex
  | .findLast => some .findLast
  | .sort => do return .sortWith (← callback.param? 1).1
  | .reduce => none

def callbackMethodName : IR.ListMethod → String
  | .map | .mapIdx _ => "map"
  | .filter => "filter" | .any => "some" | .all => "every"
  | .find => "find" | .findIndex => "findIndex" | .findLast => "findLast"
  | .sortWith _ => "toSorted"

/-- A callback's validation steps are kept separate from body lowering. -/
def callbackCheck (s : Span) (ok : Bool) (message : String) : TM Unit :=
  if ok then pure () else reject s message

def checkCallbackSort (s : Span) (recv : Expr) (method : ArrayCallback.Method)
    (name : String) : TM Unit := do
  if method == .sort then
    callbackCheck s (!(name == "sort" && !recv.isArrayLiteral))
      "'sort' changes the array that it sorts, so it may sort only a new array, such as [...xs].sort(cmp); use xs.toSorted(cmp)"
    requireFeature s (if name == "sort" then .stableSort else .arrayToSorted)

def callbackInitial (tr : Env → Option Ty → Expr → TM Code)
    (env : Env) (expected : Option Ty) (s : Span) (method : ArrayCallback.Method)
    (name : String) (tail : List Expr) : TM (Option Code) :=
  match method, tail with
  | .reduce, [init] => some <$> tr env expected init
  | .reduce, _ => reject s "'reduce' needs an initial value"
  | _, [] => pure none
  | _, _ => reject s s!"'{name}' takes only its callback here"

/-- Lower a normalized anonymous function once. A single return retains the
old expression lambda verbatim; all other bodies use the proved continuation
compiler. Parameter preparation supplies only its argument layout and reads. -/
def translateCallback (tr : Env → Option Ty → Expr → TM Code)
    (env : Env) (expected : Option Ty) (params : List (Nat × String × IR.Ty))
    (reads : List (String × Ty × IR.Expr)) (body : Stmt) :
    TM (Code × tolean.IR.Lambda IR.Ty IR.Expr) := do
  let b ← match callbackExpression? body with
    | some e => tr env expected e
    | none => translateCallbackStatements tr env expected body.span (blockStatements body)
  return (b, ⟨params, letsIn reads b.value⟩)

/-- A value that a function value may hold a copy of: a primitive, which no
code can change, or another function value (`Eval.Val.stableCapture`). A
value of a type parameter may be an object, so it is not one. -/
def Ty.stableCapture : Ty → Bool
  | .bigint | .number | .boolean | .string | .null | .enum _ | .literal _ | .fn .. => true
  | .nullable t | .optional t => t.stableCapture
  | _ => false

/-- An arrow function with the parameters `ps` and the body `body`, which a
call passes where the function type `expected` is expected (plan step 33):
the names of its parameters, the output of its body, and its type. The
parser's arrow function carries the mark `Lexical.fnMark` when the interpreter
makes a function value of it, which is when a call of a named function
passes it.

The function value must write nothing outside itself and must not throw,
because the output types it as a pure Lean function. The callback
translation gives no output that throws, the parameters of a function type
hold no object (`functionParamType`), and the body may change no variable of
the scope. It may read a variable of the scope only when the variable holds
a primitive or a function value. The interpreter copies these when it makes
the function value, and `Lexical.hazard` refuses the function when it
assigns one of them. -/
def fnValueCore (tr : Env → Option Ty → Expr → TM Code) (env : Env) (types : List Ty) (result : Ty)
    (ps : List Param) (body : Stmt) : TM (List (Nat × String) × IR.Expr) := do
  let specs := (List.range ps.length).zip (ps.zip types) |>.map fun (i, p, t) => (i, p, t)
  for (_, p, t) in specs do
    checkNamedParam p
    checkParamType p t
  let (inner, binders, reads) ← prepareCallbackParams env specs
  let (b, callback) ← translateCallback tr inner (some result) binders reads body
  unless b.type.passableTo result do
    reject (callbackSpan body) "the arrow function does not give a value of the function type's result"
  return (binders.map fun (i, n, _) => (i, n), callback.body)

/-- The locals of `env` that a function value with the parameters `ps` and
the body `body` copies: those that the body names and no parameter hides. -/
def fnValueLocals (env : Env) (ps : List Param) (body : Stmt) : List Local :=
  env.locals.filter fun l => body.mentions l.name && !(ps.map (·.name)).contains l.name

/-- The scope in which the translator translates the body of a function
value: the scope of the function `env` with only the locals `locals`, which
the function value copies, and no local function. -/
def fnValueEnv (env : Env) (locals : List Local) : Env := { env with locals, localFns := [] }

def fnValueBody (fuel : Nat) (tr : Env → Option Ty → Expr → TM Code) (env : Env) (expected : Option Ty) (s : Span)
    (ps : List Param) (body : Stmt) : TM (List String × IR.Expr × Ty) := do
  let some (.fn types result) := expected
    | reject s "an arrow function may stand only as a callback of an array method, or as an argument of a parameter of a function type"
  unless ps.getLast?.any (·.name == Lexical.fnMark) do
    reject s "an arrow function of a function type may only be passed straight to a function of the program"
  let ps := ps.dropLast
  unless ps.length == types.length do
    reject s s!"the function type takes {types.length} parameters, and the arrow function takes {ps.length}"
  for l in env.locals do
    if body.mentions l.name then
      if l.binding == .fn then
        reject s s!"a function value may not read the local function '{l.name}' yet; step 36 of the plan adds it"
      unless l.type.stableCapture do
        reject s s!"a function value may read only variables that hold a primitive or a function value, and '{l.name}' does not; step 35 of the plan adds the rest"
      if body.changesName l.name then
        reject s s!"a function value may not change '{l.name}', a variable outside itself"
  -- The body is translated in a scope with only the locals that the
  -- function value copies, because a call of it runs with only those.
  let locals := fnValueLocals env ps body
  modify fun c => { c with fnValueScopes := c.fnValueScopes ++ [{ fuel, types, result, params := ps, body, locals }] }
  let (names, b) ← fnValueCore tr (fnValueEnv env locals) types result ps body
  return (names.map (·.2), b, .fn types result)

/-- `f(a, b)`, where `f` holds a function value of the type `(x: A, y: B) => R`:
`(f a b)`, or `(f ())` when the function takes no parameters. Each argument
is translated where its parameter's type is expected. -/
def translateApply (tr : Option Ty → Expr → TM Code) (s : Span) (name : String) (ps : List Ty) (r : Ty)
    (args : List Expr) : TM Code := do
  unless args.length == ps.length do reject s s!"'{name}' takes {ps.length} arguments"
  let codes ← (args.zip ps).mapM fun (arg, p) => tr (some p) arg
  (args.zip (codes.zip ps)).forM fun (arg, c, p) => do
    unless c.type.passableTo p do reject arg.span "the argument does not have the parameter's type"
  return ⟨.ext .applyFn (.var name :: codes.map (·.value)), false, r⟩

mutual

/-- `expected` is the type the context gives, which an object literal needs:
the return type, a declared type, a parameter type or a field type. Where it
is a union of primitive types, a value of one of its members becomes the
member's constructor. -/
def translateExpr (fuel : Nat) (env : Env) (expected : Option Ty) (e : Expr) : TM Code := do
  let fuel + 1 := fuel | tooDeep
  return (← translateExprCore fuel env expected e).into env.unions expected

/-- `translateExpr`, before a value becomes a member of the union that the
context expects. -/
def translateExprCore (fuel : Nat) (env : Env) (expected : Option Ty) (e : Expr) : TM Code := do
  let fuel + 1 := fuel | tooDeep
  match e with
  -- An arrow function that a call passes to a parameter of a function type.
  | .arrow s _ ps body => do
    let (names, b, ty) ← fnValueBody fuel (translateExpr fuel) env expected s ps (Eval.callbackReturn body)
    return ⟨.ext (.lam names env.file (Eval.fnParams ps) (Eval.callbackReturn body)
      ((fnValueLocals env (ps.dropLast) (Eval.callbackReturn body)).map (·.name))) [b], false, ty⟩
  | .arrowBlock s _ ps body => do
    let (names, b, ty) ← fnValueBody fuel (translateExpr fuel) env expected s ps body
    return ⟨.ext (.lam names env.file (Eval.fnParams ps) body
      ((fnValueLocals env (ps.dropLast) body).map (·.name))) [b], false, ty⟩
  -- Parentheses and `as const` pass the operand on before it becomes a member
  -- of a union, so that `(s) satisfies U` keeps the type of `s`, as
  -- `s satisfies U` does. `translateExpr` makes the whole expression a member
  -- once, where the context expects the union.
  | .paren _ inner => translateExprCore fuel env expected inner
  -- Type stripping removes `as const`, which only keeps the literal types of
  -- the value. The output types a literal by its context, as without it.
  | .asConst s inner =>
    if asConstOperand env inner then translateExprCore fuel env expected inner
    else reject s asConstMessage
  -- `satisfies T` checks the value against `T`, and the value keeps its own
  -- type. A member of a union of primitive types is checked as the union's
  -- constructor would be, but it does not become one, so `s satisfies U` and
  -- `(b ? s : t) satisfies U` are still a `string`. The value is typed in the
  -- context of `T` only when it needs a context to be typed at all, as an
  -- object literal does, or when its own type does not fit `T`, as a string
  -- literal of a literal union does not.
  | .satisfies s inner type =>
    let t ← translateType type
    let fits (c : Code) : Bool := c.type.fits env.unions t
    let code ← firstFitting (translateExprCore fuel env none inner)
      (translateExprCore fuel env (some t) inner) fits
    unless fits code do
      reject s "the value does not have the type that 'satisfies' names"
    return code
  | .bigint _ text =>
    -- Typed, so Lean never defaults a numeral to `Nat`, where `0 - 1 = 0`.
    let v ← orReject (bigintValue? text) e.span "a bigint literal must be an integer"
    return ⟨.int v, false, .bigint⟩
  | .number s text =>
    let v ← orReject (safeIntegerValue? text) s "a number literal must be a safe integer"
    return ⟨.number v, false, .number⟩
  | .null _ => return ⟨.none, false, .null⟩
  | .bool _ value => return ⟨.bool value, false, .boolean⟩
  | .regexp s source target flags => regexpLiteral s source target flags false
  | .string s value =>
    -- In the context of a literal union, a string is one of its constructors.
    match expected with
    | some (.enum ref) | some (.nullable (.enum ref)) =>
      let info ← orReject ((← get).knownEnums.find? (·.ref == ref)) s "unknown literal union"
      if info.named.isSome then
        reject s s!"a value of the enum {info.name} is one of its members, such as {info.name}.A, not a string"
      unless info.members.contains value do
        reject s s!"'{value}' is not one of the strings of {info.name}"
      return ⟨.enumCase ref value, false, .enum ref⟩
    -- The tag field of an object literal of an interface.
    | some (.literal tag) =>
      unless value == tag do reject s s!"the tag here must be '{tag}'"
      return ⟨.tagValue value, false, .literal value⟩
    | _ => return ⟨.string value, false, .string⟩
  | .ident s name =>
    match env.lookup name with
    | none =>
      if let some constant := env.constants.find? (·.name == name) then
        return ⟨.const constant.ref, false, constant.type⟩
      -- `undefined` where an optional value is expected, such as the
      -- argument of an optional parameter. A field of an object literal
      -- expects the type of the value that it holds, so it refuses
      -- `undefined`: JS tells a key that holds it from a missing key.
      if name == "undefined" then
        let some (.optional t) := expected
          | reject s "undefined may stand only where an optional value is expected, such as the argument of an optional parameter"
        return ⟨.undefined, false, .optional t⟩
      let some constant := numberConstant? name
        | reject s "only parameters and locals may be referenced"
      return ⟨.numberConstant constant, false, .number⟩
    | some l =>
      if l.binding == .fn then
        reject s ("a local function may be called only as a statement of its own, or as the whole " ++
          "value of a const, a let or a return")
      -- A function value may only be called, or passed where the same
      -- function type is expected, such as to a parameter of a function of
      -- the program. Any other read would let it reach a value that the
      -- output cannot hold yet.
      if l.type.isFn && !expected.any Ty.isFn then
        reject s "a function value may only be called, or passed to a parameter of a function type"
      if l.binding == .array && !(← get).returning then
        reject s "an owned array may be read only in the return value"
      if l.binding == .map && !(← get).returning then
        reject s "an owned map or set may be read only through get, has and size, or in the return value"
      return ⟨.var name, false, l.type⟩
  | .member s obj name =>
    match enumOf? env obj with
    -- `T.A`, a member of a string enum: its string, which the output writes
    -- as the constructor that the string names.
    | some e =>
      let value ← orReject (e.members.lookup name) s s!"'{name}' is not a member of the enum {e.name}"
      return ⟨.enumCase e.ref value, false, .enum e.ref⟩
    | none =>
    -- A read after `?.` is a part of the optional chain, so `a?.b.c` is one
    -- `map` over `a`, not `(a?.b).c`.
    if obj.optSpine then
      let some (base, path) := (Expr.member s obj name).optChain?
        | reject s "a chain after '?.' must read a property"
      let o ← translateExpr fuel env none base
      let (bind, type) ← optPathType s o.type path
      return ⟨.ext (.optField path bind) [nullableConditionalReceiver base o.code o.type], false, type⟩
    let o ← translateRecv (translateExpr fuel env none) env obj
    -- `xs.length`, the number of elements of an array.
    if o.type.element?.isSome && name == "length" then
      return ⟨.ext .length [o.value], false, .number⟩
    -- `e.name`, on the binding of a catch handler.
    if o.type == caughtTy then
      unless name == "name" do reject s "a caught error may be read only through e.name; its message is up to the engine"
      return ⟨.ext .errorName [o.value], false, .string⟩
    -- `m.size`, the number of entries of a map.
    if let .map _ _ := o.type then
      unless name == "size" do reject s "a map has no fields here; use get, has and size"
      return ⟨.ext .mapSize [o.value], false, .number⟩
    -- `s.length`: the number of code units of a string (ECMA-262 §22.1.4.1).
    if let .string := o.type then
      unless name == "length" do reject s s!"a string has no property '{name}' here, only 'length'"
      return ⟨.ext .stringLength [o.value], false, .number⟩
    -- `s.size`, the number of elements of a set.
    if let .set _ := o.type then
      unless name == "size" do reject s "a set has no fields here; use has and size"
      return ⟨.ext .setSize [o.value], false, .number⟩
    let ctx : Ctx ← get
    let field? := match o.type with
      | .struct ref args =>
        (ctx.knownStructs.find? fun (i : StructInfo) => i.ref == ref).bind
          fun info => (info.fieldsAt args).lookup name
      | _ => none
    let message := match o.type, field? with
      | .tagged .., _ => "a field of a tagged union may be read only after a test of its tag"
      | _, some (.literal _) =>
        "a tag field may be read only in a test of its union, such as x.kind === 'circle'"
      | .array _, _ =>
        if name == "index" || name == "input" || name == "groups" then
          s!"the property '{name}' of a 'match' result is not supported; only its elements and its length are"
        else "only fields of interfaces declared in this file, or exported by the files before it, may be read"
      | _, _ =>
        "only fields of interfaces declared in this file, or exported by the files before it, may be read"
    -- The structure has no tag field, so the output cannot read one.
    let type ← orReject (field?.filter fun t => !(t matches .literal _)) s message
    return ⟨.field o.code (!obj.isIdent) name, false, type⟩
  | .optMember s obj name =>
    let o ← translateExpr fuel env none obj
    let (bind, type) ← optFieldType s o.type name
    return ⟨.ext (.optField [name] bind) [nullableConditionalReceiver obj o.code o.type], false, type⟩
  | .optIndex s obj key =>
    let o ← translateExpr fuel env none obj
    let receiver := nullableConditionalReceiver obj o.value o.type
    let underlying := o.type.maybeValue?
    match underlying.bind Ty.tupleElems? with
    | some tys =>
      let .number _ text := key | reject key.span "the index of a tuple must be a number literal, such as t[0]"
      let k ← orReject (safeIntegerValue? text) key.span "the index of a tuple must be an integer"
      let elem ← orReject tys[k.toNat]? key.span s!"the tuple has no element {k}"
      unless 0 ≤ k do reject key.span s!"the tuple has no element {k}"
      if elem.isMaybe && !elem.isOptional then reject s "an optional tuple index could give null or undefined"
      let result := if elem.isOptional then elem else .optional elem
      return ⟨.ascribe (.ext (.optIndexLit k.toNat (some (tys.length, elem.isOptional))) [receiver])
        result.lean, false, result⟩
    | none =>
      let ctx ← get
      match underlying.bind (recordIndex ctx) with
      | some (keyRef, keys, type) =>
        if type.isMaybe && !type.isOptional then reject s "an optional Record index could give null or undefined"
        let keyType := if IR.isDictionaryRef keyRef then Ty.string else .enum keyRef
        let k ← translateExpr fuel env (some keyType) key
        unless k.type == keyType do reject key.span "the key must have the key type of the Record"
        let result := (if type.isOptional then type else .optional type).flattenOptional
        let flatten := type matches .optional (.optional _)
        let op := if flatten then IR.ExprExt.optRecordGetFlatten keyRef keys type.isOptional
          else IR.ExprExt.optRecordGet keyRef keys type.isOptional
        return ⟨.ext op [receiver, k.value], false, result⟩
      | none =>
        let elem ← orReject (match o.type with
          | .optional (.array t) | .nullable (.array t) => some t
          | _ => none) s "optional indexing requires a nullable or optional array, tuple or Record"
        if elem.isMaybe && !elem.isPlainOptional then
          reject s "an index of an array of nullable values could give null or undefined"
        match key with
        | .number _ text =>
          let k ← orReject (safeIntegerValue? text) key.span "a number literal must be a safe integer"
          unless 0 ≤ k do reject key.span "an index must not be negative"
          return ⟨flattenIndex elem (.ascribe (.ext (.optIndexLit k.toNat none) [receiver]) (Ty.optional elem).lean),
            false, indexType elem⟩
        | _ =>
          let i ← translateExpr fuel env none key
          unless i.type == .number do reject key.span "the index of an array must be a number"
          return ⟨flattenIndex elem (.ext .optIndexNumber [receiver, i.value]), false, indexType elem⟩
  | .index s obj key =>
    let o ← translateExpr fuel env none obj
    match o.type.tupleElems? with
    -- `t[0]`: an element of a tuple, at an index that is a number literal.
    | some tys =>
      let .number _ text := key | reject key.span "the index of a tuple must be a number literal, such as t[0]"
      let i ← orReject (safeIntegerValue? text) key.span "the index of a tuple must be an integer"
      match tys[i.toNat]? with
      | some t =>
        unless 0 ≤ i do reject key.span s!"the tuple has no element {i}"
        return ⟨.proj o.code i.toNat tys.length, false, t⟩
      | none => reject key.span s!"the tuple has no element {i}"
    | none =>
    match o.type.element? with
    -- `xs[i]` on an array: the element, or `undefined` when `i` is not an
    -- index of the array. So its type is that of an optional field, which
    -- `??`, `?.` and `=== undefined` read.
    | some elem => translateArrayIndex fuel env s o elem key
    -- `r[k]` on a `Record<K, V>`.
    | none =>
      let (keyRef, keys, type) ← orReject (recordIndex (← get) o.type) s
        ("only an array, a tuple, or a value of a Record type, such as type T = Record<K, V>, whose key type K " ++
          "this file declares or imports, may be indexed")
      let keyType := if IR.isDictionaryRef keyRef then Ty.string else .enum keyRef
      let k ← translateExpr fuel env (some keyType) key
      unless k.type == keyType && !(keyRef == IR.dictionaryRef && inheritedRecordKey key) do
        reject key.span (if IR.isDictionaryRef keyRef then
          "the key must be a string and may not be a literal Object.prototype name"
          else "the key must have the key type of the Record")
      let flatten := type matches .optional (.optional _)
      let op := if flatten then IR.ExprExt.recordGetFlatten keyRef keys
        else IR.ExprExt.recordGet keyRef keys
      return ⟨.ext op [o.code, k.value], false, type.flattenOptional⟩
  | .unary s op arg =>
    if op == .neg && arg.isInfinity && !env.has "Infinity" then
      return ⟨.numberConstant .negInf, false, .number⟩
    let a ← translateExpr fuel env none arg
    match op with
    | .not =>
      unless a.type == .boolean do reject s "'!' needs a boolean"
      return if a.prop then ⟨.propNot a.code, true, .boolean⟩
        else ⟨.not a.code, false, .boolean⟩
    | .neg =>
      match a.type with
      | .bigint => return ⟨.neg a.value, false, .bigint⟩
      | .number => return ⟨.numberNeg a.value, false, .number⟩
      | _ => reject s "unsupported unary operator"
    | .bitNot =>
      if a.type == .number then return ⟨.ext (.numberFn .bitNot) [a.value], false, .number⟩
      unless a.type == .bigint do reject s "'~' needs a bigint or a number"
      requireFeature s .bigintBitwise
      return ⟨.ext .bigintNot [a.value], false, .bigint⟩
    | .typeof =>
      reject s ("typeof may only test, in an if, a local of a union of primitive types " ++
        "against one of its members, as in if (typeof x === 'string') where x has a type " ++
        "such as type T = string | bigint; test a nullable value against null first")
    | _ => reject s "unsupported unary operator"
  | .binary s op l r => translateBinary fuel env s op l r
  | .cond s test ifTrue ifFalse =>
    narrowFallback (do
      let c ← translateExpr fuel env none test
      unless c.type == .boolean do reject test.span "a condition must be a boolean"
      let a ← translateExpr fuel env expected ifTrue
      let b ← translateExpr fuel env expected ifFalse
      let message := match a.type.join b.type with
        | some (.literal _) => "a tag field must be its string literal itself, not the value of '?:'"
        | _ => "the branches of '?:' have different types"
      let type ← orReject ((a.type.join b.type).filter fun t => !(t matches .literal _)) s message
      let code := IR.Expr.ite c.code (a.into env.unions (some type)).value
        (b.into env.unions (some type)).value
      -- `null` is polymorphic, but two non-null branches need the joined type
      -- to coerce a value into `Option`.
      let needsAscription := type.isNullable && a.type != .null && b.type != .null
      return ⟨if needsAscription then .ascribe code type.lean else code, false, type⟩) (do
      let some (name, isEq, value, kind) := optionTestOf env test
        | reject s "the conditional expression cannot be typed; only a direct null or undefined test narrows its branches"
      let a ← translateExpr fuel (if isEq then env else env.narrow name value) expected ifTrue
      let b ← translateExpr fuel (if isEq then env.narrow name value else env) expected ifFalse
      let type ← orReject ((a.type.joinOptional b.type).filter fun t => !(t matches .literal _)) s
        "the branches of '?:' have different types"
      let av := (a.into env.unions (some type)).value
      let bv := (b.into env.unions (some type)).value
      return ⟨.matchNull name (if isEq then av else bv)
        (if isEq then bv else av) kind, false, type⟩)
  | .call s callee args =>
    match reduceOf callee with
    | some recv => translateReduce fuel env expected s recv args
    | none =>
    match sortOf callee with
    | some (recv, method) => translateSort fuel env s recv method args
    | none =>
    match arrayMethodOf callee with
    | some (recv, method) => translateArrayMethod fuel env expected s recv method args
    | none =>
      match mapMethodOf callee with
      | some (recv, op) => translateMapMethod fuel env s recv op args
      | none =>
        match arrayCallOf callee with
        | some (recv, method) => translateArrayCall fuel env s recv method args
        | none => translateCall fuel env s callee args false
  -- `new Map()` and `new Set()`, with or without the values to start with.
  | .new s callee typeArgs args =>
    translateNew (fun exp e => translateExpr fuel env exp e) env expected s callee typeArgs args
  | .object s props =>
    match spreadOf props with
    | some (base, rest) => translateSpread fuel env s base rest
    | none => translateObject fuel env expected s props
  | .array s elems =>
    match expected with
    | some (.tuple tys) =>
      -- A tuple: each element where its own type is expected. In JS the
      -- tuple is an array.
      unless elems.length == tys.length do reject s s!"the tuple needs {tys.length} elements"
      -- An element where the type names a type parameter has its own type,
      -- which the context checks: a call, after it fixes the parameter, or a
      -- return or a declaration in a generic function. A `null` keeps its
      -- own type, so that in a `T | null` it leaves `T` to the other
      -- arguments of a call. Another element that fits takes the type of its
      -- place, which Lean converts it to in the literal.
      let codes ← (elems.zip tys).mapM fun (elem, t) => do
        let a ← translateExpr fuel env (if t.isGeneric then t.callExpected else some t) elem
        unless t.isGeneric || a.type.assignableTo t do
          reject elem.span "the element does not have the tuple's element type"
        pure a
      let types := (codes.zip tys).map fun (a, t) =>
        if !t.isGeneric then t
        else if a.type == .null || !a.type.assignableTo t then a.type
        else t
      return ⟨.tuple (codes.map (·.value)), false, .tuple types⟩
    | _ => translateArray fuel env expected s elems
  -- An array literal translates its own spreads; a tuple literal and the
  -- arguments of a call do not take one yet.
  | .spread sp _ => reject sp "a spread '...' may only be an element of an array literal"
  | _ => reject e.span "unsupported expression"

/-- An array literal, as a list. In JS a literal makes a new array, and only
an owned array may be pushed to, so nothing changes the array after it is
made, and a Lean list has its meaning. The element type comes from the
context, or else from the elements. A literal with a spread, such as
`[...xs, x]`, joins lists with `++` (`translateSpreadArray`). -/
def translateArray (fuel : Nat) (env : Env) (expected : Option Ty) (s : Span) (elems : List Expr) :
    TM Code := do
  let fuel + 1 := fuel | tooDeep
  if elems.any (·.spreadArg?.isSome) then
    translateSpreadArray (translateExpr fuel env) expected s elems
  else
    let (values, elem) ← translateElements fuel env expected s elems
    return ⟨.list values elem.lean, false, .array elem⟩

/-- The elements of an array literal, and their type. -/
def translateElements (fuel : Nat) (env : Env) (expected : Option Ty) (s : Span) (elems : List Expr) :
    TM (List IR.Expr × Ty) := do
  let fuel + 1 := fuel | tooDeep
  let expectedElem := match expected with
    | some (.array t) => some t
    | _ => none
  let codes ← elems.mapM (translateExpr fuel env expectedElem)
  let elem ← elementType s expectedElem codes
  for (c, e) in codes.zip elems do
    unless c.type.assignableTo elem do reject e.span "the element does not have the array's element type"
  let unions := (← get).unions
  let values := codes.map fun c => (c.into unions (some elem)).value
  return (values, elem)

def translateCall (fuel : Nat) (env : Env) (s : Span) (callee : Expr) (args : List Expr) (top : Bool) :
    TM Code := do
  let fuel + 1 := fuel | tooDeep
  -- `JSON.stringify(x)`: an opaque function of the value, on a value whose
  -- text JS gives and which the Lean value fixes.
  if let .member _ (.ident _ "JSON") method := callee then
    if env.has "JSON" then reject s "a local named JSON hides the global JSON"
    unless method == "stringify" do reject s "only JSON.stringify is supported"
    let [arg] := args | reject s "JSON.stringify takes one value here; a replacer and an indent are not supported"
    let a ← translateExpr fuel env none arg
    return ← jsonCall arg.span a
  -- `Number.isNaN(x)` and the like. TypeScript lets them take any value; the
  -- model has them on numbers only.
  if let .member _ (.ident _ "Number") test := callee then
    if let (false, some form, [arg]) := (env.has "Number", numberTest? test, args) then
      let a ← translateExpr fuel env none arg
      unless a.type == .number do
        reject arg.span s!"Number.{test} needs a number operand (narrow a nullable value first)"
      return ⟨.numberTest form a.value, false, .boolean⟩
  if let .member _ (.ident _ "Math") f := callee then
    if !env.has "Math" then
      return ← translateMathCall (translateExpr fuel env none) s f args
  if let .member _ (.ident _ "Object") "is" := callee then
    if !env.has "Object" then
      return ← translateObjectIs (translateExpr fuel env none) s args
  if let .member _ (.ident _ "Object") method := callee then
    if !env.has "Object" then
      return ← translateDictionaryCall (translateExpr fuel env none) s method args
  if let .member _ (.ident _ "Date") "UTC" := callee then
    if !env.has "Date" then
      return ← translateDateUtc (translateExpr fuel env none) s args
  if let .member _ (.ident _ "Date") "parse" := callee then
    if !env.has "Date" then
      return ← translateDateParse s args
  let noCallMessage :=
    "calls may name only the function itself, functions declared earlier in this file, or imported ones"
  let noCall {A : Type} : TM A := reject s noCallMessage
  let .ident _ name := callee | noCall
  -- `Number(b)`. No declaration may be named `Number`, so a call of that
  -- name that a local does not hide is the conversion.
  if name == "Number" then
    if env.has "Number" then noCall
    return ← translateNumberCall (translateExpr fuel env none) s args
  if name == "BigInt" then
    reject s "BigInt(x) must be the whole value of a const, a let or a return, where the output can throw its RangeError"
  -- A call of a parameter of a function type applies the function value
  -- that it holds.
  if let some (ps, r) := env.fnParam? name then
    return ← translateApply (translateExpr fuel env) s name ps r args
  if (name == "isNaN" || name == "isFinite") && !env.functions.any (·.name == name) then
    reject s s!"the global {name} converts its argument to a number; use Number.{name}"
  let fn ← orReject (env.functions.find? (·.name == name)) s
    (if (env.lookup name).any (·.binding == .fn) then
      "a local function may be called only as a statement of its own, or as the whole value of a const, a let or a return"
     else noCallMessage)
  if env.has name then noCall
  checkThrowingCall s name fn top
  -- A call may leave out optional parameters, which come last. Each is
  -- `undefined` then, and the output passes `none` for it.
  let required := (fn.params.filter fun t => !(t matches .optional _)).length
  unless args.length ≤ fn.params.length && (fn.params.drop args.length).all (· matches .optional _) do
    reject s (if required == fn.params.length then s!"'{name}' takes {fn.params.length} arguments"
      else s!"'{name}' takes {required} to {fn.params.length} arguments")
  -- An argument is translated where its parameter's type is expected. When
  -- that type names a type parameter, the arguments' types fix it, and only
  -- the shape of a tuple is expected. `undefined`, with or without
  -- parentheses, is read where the optional parameter's type is expected, as
  -- for a call that leaves the argument out. Its type then names the type
  -- parameters, which the other arguments fix. Each argument is translated
  -- once, because a second translation would double the work of each nested
  -- call.
  let undefinedArg (arg : Expr) (paramType : Ty) : Bool :=
    arg.stripParens.isUndefinedName && !env.has "undefined" && paramType matches .optional _
  let first ← (args.zip fn.params).mapM fun (arg, paramType) =>
    translateExpr fuel env (if undefinedArg arg paramType then some paramType else paramType.callExpected) arg
  let known := fixedParams fn.params first
  (args.zip first).forM fun (arg, c) => do
    if c.unfixedBy known then
      reject arg.span "undefined may stand only where an optional value is expected, such as the argument of an optional parameter, and the other arguments must fix its type"
  let codes := fixArgs fn.params first
  let sol := Ty.unifyList [] fn.params (codes.map (·.type))
  fn.typeParams.forM fun v => do
    unless (sol.lookup v).isSome do
      reject s s!"the arguments do not fix the type parameter {v} of '{name}'"
  (args.zip (codes.zip fn.params)).forM fun (arg, c, paramType) => do
    unless c.type.passableTo (paramType.subst sol) do
      reject arg.span "the argument does not have the parameter's type"
  let unions := (← get).unions
  let missing := (fn.params.drop args.length).map fun param =>
    if param matches .optional (.nullable _) then IR.Expr.nullishUndefined else IR.Expr.undefined
  return ⟨.call fn.ref (optArgs unions sol codes fn.params ++ missing), false, fn.ret.subst sol⟩

/-- Arguments of a generic optional parameter need the substituted destination
type after the source value has been typed. -/
def optArgs (unions : List UnionInfo) (sol : List (String × Ty)) : List Code → List Ty → List IR.Expr
  | c :: cs, p :: ps =>
    let c := c.into unions (some (p.subst sol))
    (if p matches .optional (.nullable _) then
      if c.value matches .undefined then IR.Expr.nullishUndefined
      else if c.type.isOptional then c.value else c.fieldValue (p.subst sol)
     else if p matches .optional _ && p.isGeneric then
       if c.type == .null || c.type == p.subst sol ||
           c.value matches .undefined || c.value matches .nullishUndefined then c.value
       else .ascribe c.value (p.subst sol).lean
     else c.value) ::
      optArgs unions sol cs ps
  | cs, [] => cs.map (·.value)
  | [], _ :: _ => []

/-- `xs.map(x => e)`, and `filter`, `some`, `every` and `find`: the `List`
function with `fun (x : T) => e`. The callback is an arrow function written at
the call, so it sees the locals of the call, and its body is an expression,
which changes no local. JS also passes the index and the array, which a
callback with one parameter ignores. -/
def translateArrayMethod (fuel : Nat) (env : Env) (expected : Option Ty) (s : Span) (recv : Expr)
    (method : IR.ListMethod) (args : List Expr) : TM Code := do
  let fuel + 1 := fuel | tooDeep
  translateCallbackMethod (translateExpr fuel) env expected s recv
    (IR.callbackOperation method) (callbackMethodName method) args

/-- `xs[i]` on an array whose code is `o` and whose elements have the type
`elem`: the element, or `undefined` when `i` is not an index of the array. -/
def translateArrayIndex (fuel : Nat) (env : Env) (s : Span) (o : Code) (elem : Ty) (key : Expr) :
    TM Code := do
  let fuel + 1 := fuel | tooDeep
  -- The output has one `none` for `undefined` and `null`. An element that
  -- is only optional, as in a `match` result, keeps `undefined` alone.
  if elem.isMaybe && !elem.isPlainOptional then
    reject s "an index of an array of nullable values could give null or undefined"
  match key with
  | .number _ text => indexLiteral key.span text o elem
  | _ => indexNumber key.span o (← translateExpr fuel env none key) elem

/-- `xs.includes(v)` or `s.startsWith(p)`, a method of an array or a string that
takes no callback: the receiver, then each argument, then `arrayCall` or
`stringCall` on their codes. An arrow function is a callback, which no such
method takes. -/
def translateArrayCall (fuel : Nat) (env : Env) (s : Span) (recv : Expr) (method : String)
    (args : List Expr) : TM Code := do
  let fuel + 1 := fuel | tooDeep
  if args.any (·.isArrow) then reject s s!"'{method}' does not take a callback here"
  let xs ← callRecv recv (translateExpr fuel env none recv)
  if xs.type == .string then
    -- A regular expression literal may have `g` or `y` here; `stringCall`
    -- admits one only as the pattern of `replace` or `replaceAll`.
    let codes ← args.mapM fun
      | .regexp s source target flags => regexpLiteral s source target flags true
      | e => translateExpr fuel env none e
    stringCall s method xs codes (args.map Eval.intLiteral?)
  else
  if xs.type == .date then translateDateCall s method xs args
  else
  if xs.type == .regexp then
    unless method == "test" do reject s "only 'test' is supported on a regular expression"
    let [arg] := args | reject s "'test' takes one string argument"
    let input ← translateExpr fuel env (some .string) arg
    unless input.type == .string do reject arg.span "the argument of 'test' must be a string"
    if recv.isRegexpLiteral then return ⟨.ext .regexpTestFresh [xs.value, input.value], false, .boolean⟩
    return ⟨.ext .regexpTest [xs.value, input.value], false, .boolean⟩
  else
  let elem ← orReject xs.type.element? recv.span "only an array or a string has this method"
  -- `xs.at(k)`: the element at `k`, counted from the end when `k` is
  -- negative, or `undefined`. An integer literal is the integer it names,
  -- and any other number goes through `JSNumber.toIndexInt`, which truncates
  -- it as `ToIntegerOrInfinity` does.
  if method == "at" then
    let [arg] := args | reject s "'at' takes one argument"
    requireFeature s .arrayAt
    if elem.isMaybe then reject s "'at' on an array of nullable values could give null or undefined"
    match Eval.intLiteral? arg with
    | some k => return ⟨.ascribe (.ext (.at k) [xs.value]) (Ty.optional elem).lean, false, .optional elem⟩
    | none =>
      let i ← translateExpr fuel env none arg
      unless i.type == .number do reject arg.span "the argument of 'at' must be a number"
      return ⟨.ext .atNumber [xs.value, i.value], false, .optional elem⟩
  -- `xs.slice(start, end)`: a new array of the elements from `start` up to
  -- `end`, where a negative bound counts from the end. Integer literals
  -- become `List.drop` and `List.take`. When a bound is any other number,
  -- the output is `JSNumber.sliceInt` on the integers of the bounds.
  if method == "slice" then
    match args.mapM Eval.intLiteral? with
    | some bounds =>
      let (start, stop) ← orReject (sliceBounds bounds) s "'slice' takes at most two arguments"
      return ⟨.ext (.slice start stop) [xs.value], false, xs.type⟩
    | none =>
      unless args.length ≤ 2 do reject s "'slice' takes at most two arguments"
      let bounds ← args.mapM (sliceBound (translateExpr fuel env none))
      return ⟨.ext .sliceInt (xs.value :: bounds), false, xs.type⟩
  let codes ← args.mapM (translateExpr fuel env (arrayArgExpected method elem))
  arrayCall s method elem xs codes

/-- `xs.reduce((acc, x) => e, init)`: `List.foldl (fun acc x => e) init xs`.
The value so far has the type of `init`, and the body must give that type.
JS also passes the index and the array, which a callback with two parameters
ignores. -/
def translateReduce (fuel : Nat) (env : Env) (expected : Option Ty) (s : Span) (recv : Expr)
    (args : List Expr) : TM Code := do
  let fuel + 1 := fuel | tooDeep
  translateCallbackMethod (translateExpr fuel) env expected s recv .reduce "reduce" args

/-- A number expression that the IR can prove is a safe-integer constant.
`Math.min` and `Math.max` preserve that property when all their arguments do. -/
def constantSafeNumber? : IR.Expr → Option Int
  | .ext (.number n) [] => some n
  | .ext .numberNeg [value] => (- ·) <$> constantSafeNumber? value
  | .ext (.numberFold isMax) values => do
    let values ← constantSafeNumbers? values
    let first :: rest := values | none
    some (rest.foldl (fun acc n => if isMax then max acc n else min acc n) first)
  | .ext (.stringMethod .indexOf _) [.string source, .string search] =>
    some (JSString.indexOf (JSString.ofString source) (JSString.ofString search))
  | .ext (.stringMethod .indexOf [_, some pos])
      [.string source, .string search, _] =>
    some (JSString.indexOfFrom (JSString.ofString source) (JSString.ofString search) pos)
  | _ => none

def constantSafeNumbers? : List IR.Expr → Option (List Int)
  | [] => some []
  | value :: values => do
    let n ← constantSafeNumber? value
    let ns ← constantSafeNumbers? values
    return n :: ns

/-- Unknown comparator shapes produce a statement, not an assumption.
Certificates must prove that statement before they can link the sort. -/
def sortKeys (s : Span) (p q : Param) (body : Option Expr) (elem : Ty)
    (value : IR.Expr) (env : Env) : TM (List (List String × Bool × Bool)) := do
  if let some keys := body.bind (keyComparator? p.name q.name) then return keys
  if let some n := body.bind (fun e => Eval.intLiteral? e.stripParens) then
    unless n == 0 do
      reject s "a constant nonzero comparator is inconsistent: comparing an element with itself must give zero"
  if value matches .numberConstant _ then
    reject s "a NaN or infinite comparator cannot satisfy the required consistency obligation"
  let constant := constantSafeNumber? value
  if let some n := constant then
    unless n == 0 do
      reject s "a constant nonzero comparator is inconsistent: comparing an element with itself must give zero"
  unless elem == .bigint do
    reject s "a comparator proof obligation currently requires bigint elements"
  let scope := (env.locals.filter fun l => l.binding != .fn).map fun l => (l.name, l.type.lean)
  unless (tolean.IR.Ty.typeVarsList (scope.map (·.2))).isEmpty do
    reject s "a comparator proof obligation cannot capture generic types yet"
  modify fun ctx => { ctx with sortObligations := ctx.sortObligations ++
    [{ span := s, param := p.name, other := q.name, elem := elem.lean, body := value, scope }] }
  return []

/-- Result validation is independent of callback creation and application. -/
def callbackMethodResult (s : Span) (env : Env) (method : ArrayCallback.Method)
    (listMethod : IR.ListMethod) (params : List Param) (body : Stmt)
    (xs b : Code) (elem : Ty) (callback : tolean.IR.Lambda IR.Ty IR.Expr) : TM Ty :=
  if method == .sort then do
    callbackCheck (callbackSpan body) (b.type == .number) "a comparator must give a number"
    let [p, q] := params | reject s "a comparator needs two parameters"
    let keys ← sortKeys s p q (callbackExpression? body) elem callback.body env
    for (key, difference, _) in keys do
      let t ← keyType (callbackSpan body) elem key
      if difference then
        callbackCheck (callbackSpan body) (t == .number)
          "the keys of a difference in a comparator must be numbers"
      else
        callbackCheck (callbackSpan body) (t == .bigint || t == .string || t == .number)
          "a key of a comparator must be a bigint, a string or a number"
    pure xs.type
  else callbackResult s (callbackSpan body) (if method == .map then .map else listMethod) elem b.type

/-- `xs.toSorted((a, b) => e)` and `[...xs].sort((a, b) => e)`:
`JSNumber.sortWith (fun a b => e) xs`. `sort` changes the array it sorts, so
it may sort only an array literal, which nothing else holds. The comparator
must compare keys (`keyComparator?`) that are bigints, strings or numbers.
Then it is consistent for every array whose number keys are not `NaN`, and
whose keys of a difference are finite. The spec also compares each element
with itself, and `Infinity - Infinity` is `NaN`, so one infinite key of a
difference is enough to make it inconsistent. Elsewhere the interpreter
gives no value, and the translation makes no claim. -/
def translateSort (fuel : Nat) (env : Env) (s : Span) (recv : Expr) (method : String)
    (args : List Expr) : TM Code := do
  let fuel + 1 := fuel | tooDeep
  translateCallbackMethod (translateExpr fuel) env none s recv .sort method args

/-- One syntax adapter for all array callbacks. Methods choose argument
types and result packaging; normalization, lexical preparation and body
lowering are shared. -/
def translateCallbackMethod (tr : Env → Option Ty → Expr → TM Code)
    (env : Env) (expected : Option Ty) (s : Span) (recv : Expr)
    (method : ArrayCallback.Method) (name : String) (args : List Expr) : TM Code := do
  let arrow :: tail := args
    | reject s s!"'{name}' needs an arrow callback"
  let (params, body) ← orReject (Eval.arrowClosure? arrow) arrow.span
    s!"'{name}' needs an arrow callback"
  let layout ← orReject (Eval.callbackLayout? method params) arrow.span
    s!"'{name}' does not support this callback parameter count or array pattern; index, accumulator and comparator parameters must be names"
  callbackCheck (callbackSpan body) (env.locals.all (fun l => !body.changesName l.name))
    "a callback may not change captured variables"
  checkCallbackSort s recv method name
  callbackCheck recv.span (!recv.namesGlobal) "only an array has this method"
  let xs ← tr env none recv
  let elem ← orReject xs.type.element? recv.span "only an array has this method"
  callbackCheck s (!(method == .sort && elem.isMaybe))
    s!"'{name}' on an array of nullable values is not supported"
  let initial ← callbackInitial tr env expected s method name tail
  let acc := (initial.map Code.type).getD elem
  callbackCheck s (!(method == .reduce && (acc == .null || acc.isLiteral)))
    "the initial value of 'reduce' needs a type that a local can have"
  let specs := layout.map fun (position, param) =>
    (position, param, callbackArgumentType method elem acc position)
  let (inner, binders, reads) ← prepareCallbackParams env specs
  let resultExpected := match method with
    | .reduce => some acc
    | .sort => some .number
    | .map => callbackExpected .map expected
    | _ => none
  let (b, callback) ← translateCallback tr inner resultExpected binders reads body
  let scope := (env.locals.filter fun l => l.binding != .fn).map fun l => (l.name, l.type.lean)
  match method, initial with
  | .reduce, some init =>
    callbackCheck (callbackSpan body) (b.type == acc)
      "the callback of 'reduce' must give a value of the type of the initial value"
    let info : IR.CallbackInfo IR.TyExt := { span := s, result := acc.lean, scope }
    return ⟨.listFold xs.value init.value callback info, false, acc⟩
  | .reduce, none => reject s "'reduce' needs an initial value"
  | _, _ =>
    let listMethod ← orReject (callbackListMethod? method callback) s
      "the callback is missing a required argument binder"
    let result ← callbackMethodResult s env method listMethod params body xs b elem callback
    let sortObligation := match method, params with
      | .sort, [p, q] => ((callbackExpression? body).bind (keyComparator? p.name q.name)).isNone
      | _, _ => false
    let info : IR.CallbackInfo IR.TyExt :=
      { span := s, result := b.type.lean, sortObligation, scope }
    return ⟨.listMethod listMethod xs.value callback info, false, result⟩

/-- `m.get(k)` and `m.has(k)` on a map. An owned map may be read here, as
`ownedMap?` says. `get` gives `undefined` for a key that the map does not
have, so its value has the type of an optional field. -/
def translateMapMethod (fuel : Nat) (env : Env) (s : Span) (recv : Expr) (op : IR.ExprExt)
    (args : List Expr) : TM Code := do
  let fuel + 1 := fuel | tooDeep
  -- `Number.get` would be a property of the global `Number`, not of a map.
  if recv.namesGlobal then reject recv.span "only a map or a set has get and has"
  let [key] := args | reject s "get and has take one key"
  if key matches .arrow .. then reject key.span "a key cannot be an arrow function"
  let o ← translateRecv (translateExpr fuel env none) env recv
  match o.type with
  | .map k v =>
    let kc ← translateExpr fuel env (some k) key
    unless kc.type == k do reject key.span "the key does not have the map's key type"
    if op == .mapHas then return ⟨.ext .mapHas [o.value, kc.value], false, .boolean⟩
    if v.isNullable || v.isOptional then
      reject s "get on a map of nullable values is not supported: the output's none would stand for both null and undefined"
    return ⟨.ext .mapGet [o.value, kc.value], false, .optional v⟩
  -- `s.has(x)` on a set. A set has no `get`.
  | .set t =>
    unless op == .mapHas do reject s "a set has no get; use has"
    let xc ← translateExpr fuel env (some t) key
    unless xc.type == t do reject key.span "the value does not have the set's element type"
    return ⟨.ext .setHas [o.value, xc.value], false, .boolean⟩
  | _ => reject recv.span "only a map or a set has get and has"

def translateObject (fuel : Nat) (env : Env) (expected : Option Ty) (s : Span) (props : List Property) :
    TM Code := do
  let fuel + 1 := fuel | tooDeep
  let ctx ← get
  let notStructMessage :=
    "an object literal must build an interface declared in this file, or exported by the files before it"
  -- A member of a tagged union: its tag picks the interface, and the
  -- output wraps the structure in the member's constructor.
  if let some (.tagged uref tags) := expected then
    let union ← orReject (ctx.knownUnions.find? (·.ref == uref)) s notStructMessage
    -- A union of primitive types has no tag field, and no object member.
    let field ← orReject union.field s notStructMessage
    let tag ← orReject (tagOfProps field props) s
      s!"an object of {union.name} must set '{field}' to one of its tags"
    unless tags.contains tag do reject s s!"'{tag}' is not a tag of {union.name} here"
    let member ← orReject (union.members.lookup tag) s s!"'{tag}' is not a tag of {union.name}"
    let c ← translateObject fuel env (some member) s props
    return ⟨.inject uref tag c.code, false, .tagged uref tags⟩
  let some (.struct ref args) := expected | reject s notStructMessage
  let info ← orReject ((ctx.knownStructs.find? (·.ref == ref)).orElse
    fun _ => dictionaryInfo ref args props) s notStructMessage
  let structName := ref.name
  -- The keys seen so far, and the fields translated so far.
  let (seen, parts) ← props.foldlM (init := (([] : List String), ([] : List (String × IR.Expr))))
    fun (seen, parts) p => do
      let (key, value, span) ← match p with
        | .shorthand ps name => pure (name, Expr.ident ps name, ps)
        | .spread ps _ => reject ps "a spread '...' may only come first in an object literal"
        | .keyValue ps (.ident key) v =>
          if key == "__proto__" then reject ps "'__proto__: v' sets the prototype of the object, not a field"
          else pure (key, v, ps)
        | .keyValue ps _ _ => reject ps "object literal fields must be plain name: value pairs"
      let fieldType ← orReject ((info.fieldsAt args).lookup key) span s!"'{key}' is not a field of {structName}"
      if seen.contains key then reject span s!"'{key}' is set twice"
      -- The representation models the value of a field read, not whether
      -- the object owns the key, so explicit undefined fields remain refused.
      let v ← translateExpr fuel env (some fieldType.unoptional) value
      unless v.type.assignableTo fieldType.unoptional do reject span s!"'{key}' does not have the field's type"
      let v := v.into ctx.unions (some fieldType)
      pure (seen ++ [key], parts ++ [(key, v.fieldValue fieldType)])
  for (field, type) in info.fieldsAt args do
    unless seen.contains field || type matches .optional _ do
      reject s s!"the object lacks the field '{field}'"
  -- A JS object keeps its keys in the order the literal writes them, and the
  -- caller can see that order, through `Object.keys` or `JSON.stringify`. A
  -- Lean structure has no order, so the literal must use the declared one.
  let declared := (info.fields.map (·.1)).filter seen.contains
  unless seen == declared do
    reject s s!"write the fields in the order that {structName} declares them: {", ".intercalate declared}"
  return ⟨.struct parts ref (Ty.leanList args), false, .struct ref args⟩

/-- `{ ...a, f: e }`, where `a` has an interface: `{ a with f := e }`. The
spread keeps the keys of `a` in their order, and each property after it sets
a field of `a` in its place, so the object keeps the declared order. -/
def translateSpread (fuel : Nat) (env : Env) (s : Span) (base : Expr) (rest : List Property) :
    TM Code := do
  let fuel + 1 := fuel | tooDeep
  let b ← translateExpr fuel env none base
  let some (ref, args) := b.type.structRef?
    | reject s "a spread '...' needs a value of an interface declared in this file, or exported by the files before it"
  let info ← orReject ((← get).knownStructs.find? (·.ref == ref)) base.span
    "a spread '...' needs a value of an interface declared in this file, or exported by the files before it"
  let (_, parts) ← rest.foldlM (init := (([] : List String), ([] : List (String × IR.Expr))))
    fun (seen, parts) p => do
      let (key, value, span) ← match p with
        | .shorthand ps name => pure (name, Expr.ident ps name, ps)
        | .spread ps _ => reject ps "a spread '...' may only come first in an object literal"
        | .keyValue ps (.ident key) v =>
          if key == "__proto__" then reject ps "'__proto__: v' sets the prototype of the object, not a field"
          else pure (key, v, ps)
        | .keyValue ps _ _ => reject ps "object literal fields must be plain name: value pairs"
      let fieldType ← spreadFieldType info.name (info.fieldsAt args) seen span key
      let v ← translateExpr fuel env (some fieldType) value
      unless v.type.assignableTo fieldType do reject span s!"'{key}' does not have the field's type"
      pure (seen ++ [key], parts ++ [(key, v.value)])
  -- Lean does not infer the parameters of the structure, such as the number
  -- model `N`, from `a`, so the update writes its type out, as a literal does.
  return ⟨.ascribe (.structUpdate b.value parts) b.type.lean, false, b.type⟩

def translateBinary (fuel : Nat) (env : Env) (s : Span) (op : BinOp) (l r : Expr) : TM Code := do
  let fuel + 1 := fuel | tooDeep
  -- `e instanceof RangeError`, on the binding of a catch handler.
  if op == .instanceof then
    let .ident _ "RangeError" := r | reject s "instanceof may test only a caught error against RangeError"
    if env.has "RangeError" then reject s "a local named RangeError hides the global"
    let a ← translateExpr fuel env none l
    unless a.type == caughtTy do reject s "instanceof may test only a caught error against RangeError"
    return ⟨.ext .errorIsRange [a.value], false, .boolean⟩
  -- `a ?? b`: `a` unless it is `null`. JS evaluates `b` only when `a` is
  -- `null`, and so does the evaluator of the output.
  if op == .coalesce then
    let a ← translateExpr fuel env none l
    let some value := (match a.type with
        | .nullable v => some v
        | .optional v => some v.unnullable
        | _ => none : Option Ty)
      | reject l.span "the left side of '??' is never null here, so '??' does nothing; remove it"
    let b ← translateExpr fuel env (some value) r
    if b.type.assignableTo value then return ⟨.coalesce a.coalesceValue b.value false, false, value⟩
    let result := match a.type with
      | .optional (.nullable t) => Ty.nullable t
      | t => t
    unless b.type.assignableTo result do
      reject r.span "the right side of '??' must have the type of the left side"
    return ⟨.coalesce a.coalesceValue b.value true, false, result⟩
  -- `x === undefined` and `x !== undefined`, on an optional value: a test on
  -- a Lean `Option`, unless a local hides `undefined`. Other uses of
  -- `undefined` reach the general path, which refuses the name.
  if (l.isUndefinedName || r.isUndefinedName) && !env.has "undefined" && (op == .strictEq || op == .strictNe) then
    let o ← translateExpr fuel env none (if l.isUndefinedName then r else l)
    match o.type with
    | .optional _ => return ⟨if op == .strictEq then .isUndefined o.code else .isDefined o.code, false, .boolean⟩
    | _ => reject s "only the value of an optional field can be undefined here"
  -- `x === null` and `x !== null`, or `==` and `!=`: a test on a Lean `Option`.
  if (nullOp? op).isSome && (l.isNull || r.isNull) then
    let other := if l.isNull then r else l
    if other.isNull then reject s "compare null with a value, not with null"
    let isEquality := nullOp? op == some true
    let o ← translateExpr fuel env none other
    match o.type with
    | .optional (.nullable _) =>
      let testOp := if op == .looseEq || op == .looseNe then .isNullish else .isNull
      let test := IR.Expr.ext testOp [o.code]
      return ⟨if isEquality then test else .not test, false, .boolean⟩
    | .nullable _ =>
      return ⟨if isEquality then .isNone o.code else .isSome o.code, false, .boolean⟩
    | _ =>
      -- The type fixes the answer, as after `if (x === null) return …`. The
      -- test then does nothing, and a constant answer would drop the operand,
      -- which the interpreter still evaluates. So the subset refuses it.
      reject s (if o.type matches .optional _ then
          "the value of an optional field is undefined when the object lacks it, not null; compare it with === undefined"
        else "the type fixes the answer of this test with null, so it does nothing; remove it")
  -- `x === null || e` and `x !== null && e`: TypeScript narrows `x` in `e`,
  -- so Lean matches on `x` and binds it to the value inside.
  if let some (name, isNullTest, value, kind) := optionTestOf env l then
    if (op == .or && isNullTest) || (op == .and && !isNullTest) then
      let narrowed := translateBooleanMatch (fun env => translateExpr fuel env none r)
        env name value kind op r.span
      if (nullTestOf env l).isSome then return ← narrowed
      return ← narrowFallback (do
        let a ← translateExpr fuel env none l
        let b ← translateExpr fuel env none r
        translateOperator s op r a b) narrowed
  let a ← translateExpr fuel env none l
  let b ← translateExpr fuel env none r
  translateOperator s op r a b

end

/-! ### Statements -/

def assignOps? : AssignOp → Option (IR.IntOp × IR.NumberOp)
  | .add => some (.add, .add)
  | .sub => some (.sub, .sub)
  | .mul => some (.mul, .mul)
  | _ => none

/-- The value `e`, of type `source`, of a local of type `t`, with the type
written out where Lean would infer another: a `T` or `null` where the local
is `T | null`, and an `if` with `none` in one branch. -/
def withType (e : IR.Expr) (t source : Ty) : IR.Expr :=
  if (t.isNullable && (source != t || e matches .none || e matches .ite ..)) ||
      ((t matches .optional _) && (source != t || e matches .undefined)) then
    .ascribe e t.lean
  else e

/-- One mutation statement, as the local it changes and its new value. -/
def translateUpdate (env : Env) (s : Span) (e : Expr) : TM (String × IR.Expr) := do
  let refuse {A : Type} : TM A :=
    reject s "an expression statement must assign a let local, push to an owned array or change an owned map"
  let refuseMap {A : Type} : TM A :=
    reject s ("set, add and delete are allowed only on an owned map or set: a const that the " ++
      "function made with new Map() or new Set()")
  match e with
  -- `m.set(k, v)` and `m.delete(k)` on an owned map: the new map.
  | .call _ (.member _ (.ident _ target) "set") args =>
    let some { binding := .map, type := .map k v, .. } := env.lookup target | refuseMap
    let [key, value] := args | reject s "set takes a key and a value"
    let kc ← translateExpr (← fuelLimit) env (some k) key
    unless kc.type == k do reject key.span "the key does not have the map's key type"
    let vc ← translateExpr (← fuelLimit) env (some v) value
    unless vc.type.assignableTo v do reject value.span "the value does not have the map's value type"
    return (target, .ext .mapSet [.var target, kc.value, vc.value])
  | .call _ (.member _ (.ident _ target) "delete") args =>
    match env.lookup target with
    | some { binding := .map, type := .map k _, .. } =>
      let [key] := args | reject s "delete takes a key"
      let kc ← translateExpr (← fuelLimit) env (some k) key
      unless kc.type == k do reject key.span "the key does not have the map's key type"
      return (target, .ext .mapDelete [.var target, kc.value])
    | some { binding := .map, type := .set t, .. } =>
      let [x] := args | reject s "delete takes a value"
      let xc ← translateExpr (← fuelLimit) env (some t) x
      unless xc.type == t do reject x.span "the value does not have the set's element type"
      return (target, .ext .setDelete [.var target, xc.value])
    | _ => refuseMap
  -- `s.add(x)` on an owned set: the new set.
  | .call _ (.member _ (.ident _ target) "add") args =>
    let some { binding := .map, type := .set t, .. } := env.lookup target | refuseMap
    let [x] := args | reject s "add takes a value"
    let xc ← translateExpr (← fuelLimit) env (some t) x
    unless xc.type == t do reject x.span "the value does not have the set's element type"
    return (target, .ext .setAdd [.var target, xc.value])
  | .call _ (.member _ (.ident _ target) "push") args =>
    let refusePush {A : Type} : TM A :=
      reject s "push is allowed only onto an owned array, one element at a time"
    let some { binding := .array, type := .array elemType, .. } := env.lookup target | refusePush
    let [element] := args | refusePush
    let v ← translateExpr (← fuelLimit) env (some elemType) element
    unless v.type.assignableTo elemType do
      reject element.span "the element does not have the array's element type"
    return (target, .push target v.value)
  | .assign _ op (.ident _ name) right =>
    -- `x ??= e` on a local of `T | null`: `x` unless it is `null`, and then
    -- `e`, which JS evaluates only then. `x` keeps its type.
    if op == .coalesce then
      let some { binding := .«let», type := .nullable value, .. } := env.lookup name
        | reject s "'??=' needs a local declared with let, of a type T | null"
      let v ← translateExpr (← fuelLimit) env (some value) right
      unless v.type.assignableTo (.nullable value) do reject s "the value does not have the local's type"
      let v := v.into (← get).unions (some (.nullable value))
      return (name, .coalesce (.var name) v.value true)
    unless op.isSimple do refuse
    let some { binding := .«let», type, .. } := env.lookup name
      | reject s "only a local declared with let may be assigned"
    let v ← translateExpr (← fuelLimit) env (some type) right
    match assignOps? op with
    | none =>
      unless v.type.assignableTo type do reject s "the value does not have the local's type"
      return (name, withType v.value type v.type)
    | some (bigintOp, numberOp) =>
      -- On `number` the operation goes through the abstract number model.
      if type == .number && v.type == .number then
        return (name, .numberOp numberOp (.var name) v.value)
      -- `s += e` on a string joins strings, as `s = s + e` does.
      if type == .string && bigintOp == .add then
        let c ← concatOperands s ⟨.var name, false, .string⟩ v
        return (name, c.value)
      unless type == .bigint && v.type == .bigint do
        reject s "arithmetic needs two bigints or two numbers"
      return (name, .update bigintOp name v.value)
  | _ => refuse

/-- The type that an annotation such as `: T` names, if there is one. -/
def translateAnnotation : Option TypeExpr → TM (Option Ty)
  | some annotation => some <$> translateType annotation
  | none => pure none

/-- `const x = f(a)` or `let x = f(a)`, where `f` can throw: the call of the
output, and the scope after the declaration. The output passes the error of
the call on. -/
def translateBindHead (env : Env) (s : Span) (d : VarDecl) (cs sp : Span) (name : String)
    (args : List Expr) : TM (DeclRef × List IR.Expr × Option IR.Lift × Env) := do
  let code ← translateCall (← fuelLimit) env cs (.ident sp name) args true
  let declared ← translateAnnotation d.type
  unless declared.all (· == code.type) do reject s "the call must have the declared type"
  let .call ref outs := code.code | reject s "unsupported call"
  let lift ← liftFor cs ref
  let env' ← declare env s d.name (if d.kind == .const then .const else .«let») code.type
  return (ref, outs, lift, env')

/-- `return f(a)`, where `f` can throw: the call of the output. The output
passes the error of the call on. -/
def translateReturnCall (env : Env) (s : Span) (cs sp : Span) (name : String)
    (args : List Expr) : TM (DeclRef × List IR.Expr × Option IR.Lift) := do
  let returnType := (← get).returnType
  let code ← translateCall (← fuelLimit) env cs (.ident sp name) args true
  unless code.type == returnType do reject s "the call must have the function's return type"
  let .call ref outs := code.code | reject s "unsupported call"
  return (ref, outs, ← liftFor cs ref)

/-- `a ** b` on bigints, where `b` is not a literal, as the whole value of a
declaration or a `return`: the code of the power, and of the test `b < 0`
on which JS throws a `RangeError` (BigInt::exponentiate, ECMA-262
§6.1.6.2.3). The function must return `Except`; a local function cannot
throw. -/
def translateRangePow (env : Env) (s : Span) (l r : Expr) : TM (IR.Expr × IR.Expr) := do
  unless (← get).throws do reject s "a local function may not throw; move the '**' out of it"
  let a ← translateExpr (← fuelLimit) env (some .bigint) l
  let b ← translateExpr (← fuelLimit) env (some .bigint) r
  unless a.type == .bigint && b.type == .bigint do reject s "'**' needs two bigints"
  requireFeature s .bigintRangeError
  return (.ext .bigintPowInt [a.value, b.value], .order .lt b.value (.int 0))

/-- `BigInt(x)` on a number, as the whole value of a declaration or a
`return`: the code of the integer, and of the test that `x` is not
integral, on which JS throws a `RangeError` (NumberToBigInt, ECMA-262
§21.2.1.1.1). -/
def translateRangeBigInt (env : Env) (s : Span) (x : Expr) : TM (IR.Expr × IR.Expr) := do
  unless (← get).throws do reject s "a local function may not throw; move the BigInt call out of it"
  if env.has "BigInt" then reject s "a local named BigInt hides the global"
  let a ← translateExpr (← fuelLimit) env (some .number) x
  unless a.type == .number do reject s "BigInt(x) needs a number"
  requireFeature s .bigintOfNumber
  return (.ext .bigintOfNumber [a.value], .ext .bigintOfNumberFails [a.value])

/-- `d.toISOString()` on a date, as the whole value of a declaration or a
`return`: the code of the text, and of the test that `d` is invalid, on
which JS throws a `RangeError` (Date.prototype.toISOString, ECMA-262
§21.4.4.36). -/
def translateRangeISO (env : Env) (s : Span) (recv : Expr) : TM (IR.Expr × IR.Expr) := do
  unless (← get).throws do reject s "a local function may not throw; move the toISOString call out of it"
  if recv.namesGlobal then reject s "toISOString needs a date"
  let d ← translateExpr (← fuelLimit) env none recv
  unless d.type == .date do reject s "toISOString needs a date"
  requireFeature s .dateToISOString
  return (.ext .dateISOString [d.value], .ext .dateInvalid [d.value])

/-- The type of the value of an operation that `translateRange` takes: the
text of `d.toISOString()` is a string, and the others give a bigint. -/
def rangeType : Expr → Ty
  | .call _ (.member _ _ "toISOString") [] => .string
  | _ => .bigint

/-- An operation that can throw a built-in `RangeError`, as the whole value
of a declaration or a `return` (`Eval.Expr.mayRangeError`): the code of
its value, and of the test on which it throws. -/
def translateRange (env : Env) : Expr → TM (IR.Expr × IR.Expr)
  | .binary s .exp l r => translateRangePow env s l r
  | .call s (.ident _ "BigInt") [x] => translateRangeBigInt env s x
  | .call s (.member _ recv "toISOString") [] => translateRangeISO env s recv
  | e => reject e.span "unsupported operation"

/-- The output of a `RangeError` of `a ** b`: it evaluates the power, so that
the output gives no value where the source's operands give none, and throws
`JSError.rangeError`, as `Thrown.error` of it when the file declares error
classes. Lean drops the unused `let`. -/
def rangeThrow (c : Ctx) (pow : IR.Expr) : IR.Body :=
  .let "_" pow (.throw (c.wrapError (.ext .rangeError [])))

/-- `throw new Error(m)` ends the function with the error. `throw new C(m,
args)`, for an error class `C` of the file as `Eval.Stmt.hoisted` writes it,
throws `Thrown.«C»` of the message and the fields. -/
def translateThrow (env : Env) (value : Expr) : TM IR.Body := do
  match value with
  | .new _ "Error" [] [msg] =>
    if env.has "Error" then reject value.span "a local named Error hides the global"
    let code ← translateExpr (← fuelLimit) env (some .string) msg
    unless code.type == .string do reject msg.span "the message of an Error must be a string"
    return .throw ((← get).wrapError (IR.Expr.error code.value))
  -- `new C(message, args)` with the mark of `Eval.Stmt.hoisted`.
  | .new sn c [.keyword _ "'"] (msg :: atoms) =>
    let ctx ← get
    let some info := env.classes.find? (·.name == c)
      | reject value.span "tolean supports only 'throw new Error(message)', or 'throw new C(…)' for an error class C that this file declares or imports"
    unless ctx.declaredClasses.contains c || ctx.importedClasses.any (·.name == c) do
      reject sn "declare the error class before the function that throws it"
    if env.has c then reject sn s!"a local named {c} hides the error class"
    unless atoms.length == info.params.length do reject value.span s!"'{c}' takes {info.params.length} arguments"
    -- The arguments first: a wrong one is a fault of the throw, and the
    -- message, written over them, would blame the class for it.
    let codes ← (atoms.zip info.params).mapM fun (a, (_, t, _)) => do
      let ca ← translateExpr (← fuelLimit) env (some t) a
      unless ca.type.assignableTo t do reject a.span "the argument does not have the parameter's type"
      pure ca
    let code ← translateExpr (← fuelLimit) env (some .string) msg
    unless code.type == .string do reject msg.span "the message of an error must be a string"
    return .throw (.ext (.errorCase ⟨ctx.file, "Thrown"⟩ info.origin info.errorMarks)
      (info.errorArgs code.value (codes.map (·.value))))
  -- A construction of an error class that the hoisting left alone has the
  -- wrong number of arguments.
  | .new _ c _ _ =>
    match env.classes.find? (·.name == c) with
    | some info =>
      let n := if info.hasCtor then info.params.length else 1
      reject value.span s!"'{c}' takes {n} argument{if n == 1 then "" else "s"}"
    | none => reject value.span "tolean supports only 'throw new Error(message)', or 'throw new C(…)' for an error class C that this file declares or imports"
  | _ => reject value.span "tolean supports only 'throw new Error(message)', or 'throw new C(…)' for an error class C that this file declares or imports"

/-- The places of a pattern on the list `li` of the values that iterating
gives, from the position `i` on: each name, as the optional value at its
position, which is `undefined` past the end, as `xs[i]` is. -/
def listPlaces (elem : Ty) (li : IR.Expr) : List (Option String) → Nat → List (String × Ty × IR.Expr)
  | [], _ => []
  | x :: xs, i =>
    (x.map fun n => (n, .optional elem, .ascribe (.ext (.indexLit i) [li]) (Ty.optional elem).lean)).toList ++
      listPlaces elem li xs (i + 1)

/-- What `const [a, , b, ...r] = e` binds, where `c` is the code of `e`: each
name, with its type and the code that reads its value. A tuple gives its
elements. An array, a set, a map or a string gives the values that a loop over it
visits, each optional, and the rest is the list of the values after the
places. -/
def patternReads (s : Span) (p : ArrayPattern) (c : Code) : TM (List (String × Ty × IR.Expr)) := do
  match c.type.tupleElems? with
  | some tys =>
    if p.rest.isSome then reject s "a rest element on a tuple is not supported; destructure an array"
    unless p.elems.length ≤ tys.length do reject s s!"the tuple has only {tys.length} elements"
    return tuplePlaces c.value tys.length p.elems tys 0
  | none =>
    let (elem, li) ← orReject (loopOver c) s "destructuring needs a tuple, an array, a set, a map or a string"
    -- The output has one `none` for `undefined` and `null`.
    if elem.isMaybe then reject s "destructuring an array of nullable values could give null or undefined"
    return listPlaces elem li p.elems 0 ++
      (p.rest.map fun r => (r, .array elem, .ext (.slice p.elems.length none) [li])).toList

/-- The type that an annotation declares, if any. -/
def declaredType : Option TypeExpr → TM (Option Ty)
  | some annotation => some <$> translateType annotation
  | none => pure none

/-- The type of a value: the declared one, which the value's type must fit,
or else the value's own. -/
def fitDeclared (s : Span) (declared : Option Ty) (code : Code) : TM Ty :=
  match declared with
  | some t => if code.type.assignableTo t then pure t else reject s "the value does not have the declared type"
  | none => pure code.type

/-- The pattern names every element of the tuple type `t`, in order. -/
def exactTuple (p : ArrayPattern) : Ty → Bool
  | .tuple tys => p.rest.isNone && p.elems.all Option.isSome && p.elems.length == tys.length
  | _ => false

/-- The output of a pattern whose names `reads` read the value `value` of type
`t`, then `rest`: one `let` for one name, and one `let (a, b) := …` for more,
which binds the tuple itself when the pattern names each of its elements. -/
def destructureBody (p : ArrayPattern) (t : Ty) (value : IR.Expr) (reads : List (String × Ty × IR.Expr))
    (rest : IR.Body) : Option IR.Body :=
  match reads with
  | [] => none
  | [(n, _, e)] => some (.let n e rest)
  | _ => some (.letTuple (reads.map (·.1))
      (if exactTuple p t then value else .tuple (reads.map (·.2.2))) rest)

/-- `const [a, b] = e`, then the statements after it, which `k` translates in
the scope with the names. The output reads `e` once: a tuple with as many
names as elements binds them all with `let (a, b) := e`, and any other
pattern binds `let (a, b) := (e.1, e.2.1)` or `(xs[0]?, xs[1]?)`. `tr`
translates an expression in the scope before the names. -/
def translateDestructure (tr : Option Ty → Expr → TM Code) (k : Env → TM IR.Body) (env : Env)
    (s : Span) (kind : VarKind) (p : ArrayPattern) (type : Option TypeExpr) (init : Expr) : TM IR.Body := do
  let declared ← declaredType type
  let code ← tr declared init
  let t ← fitDeclared s declared code
  let reads ← patternReads s p ⟨withType code.value t code.type, false, t⟩
  let env' ← declarePlaces s (if kind == .const then .const else .«let») env reads
  let rest ← k env'
  orReject (destructureBody p t (withType code.value t code.type) reads rest) s "a pattern must declare a name"

/-- A field to bind with a Lean structure pattern. Literal tags are not
stored as structure fields, so the pattern cannot name them. -/
def objectField (s : Span) (source : Code) (key : String) : TM Code := do
  let type ← keyType s source.type [key]
  if type matches .literal _ then
    reject s "a literal tag is not stored in the Lean structure; it may only be read in a test of its union"
  return ⟨.field source.value true key, false, type⟩

/-- Object bindings extract a tuple with a structure pattern. The pattern's
locals belong to that expression, not to the continuation's environment. -/
def translateObjectDestructure (tr : Option Ty → Expr → TM Code) (k : Env → TM IR.Body) (env : Env)
    (s : Span) (kind : VarKind) (p : Expr) (type : Option TypeExpr) (init : Expr) : TM IR.Body := do
  unless p.isObjectPattern do reject s "invalid object binding pattern"
  if init.mayHold p.objectBindingNames.contains then
    reject init.span "the source reads a name declared by this pattern before initialization"
  let declared ← declaredType type
  let code ← tr declared init
  let _ ← fitDeclared s declared code
  unless code.type.structRef?.isSome do reject s "an object pattern needs an interface or an object literal"
  let reads ← p.objectBindings.mapM fun (key, name) => do
    let field ← objectField s code key
    return (name, field.type, field.value)
  let env' ← declarePlaces s (if kind == .const then .const else .«let») env reads true
  let rest ← k env'
  return .letTuple (reads.map (·.1)) (.ext (.objectTuple (p.objectBindings.map Prod.fst)) [code.value]) rest

/-- Where a local function may stand. -/
def localFunctionPlace : String :=
  "a local function must stand in the body of the function around it, " ++
    "outside every branch, loop and other local function"

mutual

/-- `s` declares a local function, itself or in a block, a branch or a loop
inside it. -/
def stmtDeclaresFunction : Stmt → Bool
  | .funDecl .. => true
  | .block _ body => stmtsDeclareFunction body
  | .ifStmt _ _ t (some e) => stmtDeclaresFunction t || stmtDeclaresFunction e
  | .ifStmt _ _ t none => stmtDeclaresFunction t
  | .forOfStmt _ _ _ _ body | .forOfPattern _ _ _ _ body | .forStmt _ _ _ _ body | .whileStmt _ _ body =>
    stmtDeclaresFunction body
  | .switchStmt _ _ clauses => clausesDeclareFunction clauses
  | _ => false

def stmtsDeclareFunction : List Stmt → Bool
  | [] => false
  | s :: rest => stmtDeclaresFunction s || stmtsDeclareFunction rest

def clausesDeclareFunction : List (Option Expr × List Stmt) → Bool
  | [] => false
  | (_, body) :: rest => stmtsDeclareFunction body || clausesDeclareFunction rest

end

/-- Why a branch or a loop body that seems to change no local is refused. A
local function there is the real reason: the analysis of changes does not
see what its calls change, and a local function may not stand there anyway. -/
def noChangeReason (statements : List Stmt) (reason : String) : String :=
  if stmtsDeclareFunction statements then localFunctionPlace else reason

/-- `for (const [k, v] of xs) body`, then the statements after it, as
`translateLoop` translates a loop. The fold binds each element to the first
name of the pattern, and the body starts by binding the names of the pattern
as `const [k, v] = element` does, which hides that first binding. `items`
translates the iterable, `kBody` the body in its scope and `kRest` the
statements after the loop. -/
def translateForOfPattern (items : TM (Option (Ty × IR.Expr))) (kBody : Env → Tail → List Stmt → TM IR.Body)
    (kRest : TM IR.Body) (env : Env) (s : Span) (kind : VarKind) (p : ArrayPattern) (iterable : Expr)
    (body : Stmt) (tail : Tail) : TM IR.Body := do
  unless kind == .const do reject s "a loop must be 'for (const [a, b] of xs)'"
  if Stmt.constLoopAssignedIn kind p.names body then
    reject s "the body of a for-of loop may not assign its const binding"
  let bodyStatements := blockStatements body
  let returns := bodyStatements.any (containsJump false false)
  if returns && !tail.isRet then
    reject s "a loop body may return only where the statements after the loop end in a return"
  let breaks := bodyStatements.any (containsJump true false)
  let names := changedNames bodyStatements env
  if names.isEmpty && !returns then
    reject s (noChangeReason bodyStatements
      "a loop must change a local or return; a body that only throws does not count yet")
  let (elemType, loopItems) ← loopItems iterable body (← items)
  let x ← orReject p.names.head? s "a pattern must declare a name"
  let reads ← patternReads s p ⟨.var x, false, elemType⟩
  let bodyEnv ← declarePlaces s .const env reads
  let bodyOut ← kBody bodyEnv (.loop names breaks returns) bodyStatements
  let step ← orReject (destructureBody p elemType (.var x) reads bodyOut) s "a pattern must declare a name"
  let returnType := (← get).returnType
  let throws := (← get).throws
  let err := (← get).errorType
  let info : IR.LoopInfo :=
    { span := s, elem := elemType.lean,
      stateTypes := names.filterMap fun n => (env.lookup n).map (·.type.lean),
      scope := (env.locals.filter fun l => !names.contains l.name && l.binding != .fn).map fun l => (l.name, l.type.lean),
      breaks, returns := if returns then some (leanResult err throws returnType) else none }
  return .fold names x step loopItems (← kRest) info

/-- The head of a loop that the output runs as a fold: `for (kind x of xs)`,
or a counted `for` with its declaration, its test and its update. -/
inductive LoopHead where
  | forOf (kind : VarKind) (element : String) (iterable : Expr)
  | counted (init : Option VarDecl) (test update : Option Expr)

/-- The loop with the head `h` and the body `body`. -/
def LoopHead.stmt (s : Span) (body : Stmt) : LoopHead → Stmt
  | .forOf kind element iterable => .forOfStmt s kind element iterable body
  | .counted init test update => .forStmt s init test update body

/-- Why the translator refuses a counted loop of another shape. -/
def countedReason : String :=
  "a counted loop must be 'for (let i = a; i < b; i++)', with '++i' or 'i += 1' as the update"

/-- What `for (let i = k; i < b; i++)` visits: the name `i`, the type of its
values and the list of them in the output, `JSNumber.countUp k b`. That list
is `k`, then each integer after it that is less than `b`. The start `k` must
be an integer literal, which the interpreter reads as the translation does. -/
def countedHead (env : Env) (s : Span) (body : Stmt) (init : Option VarDecl) (test update : Option Expr) :
    TM (String × Ty × IR.Expr) := do
  match init, test, update with
  | some ⟨.let, name, type, some start⟩, some (.binary _ .lt (.ident _ n) bound), some update => do
    unless n == name && update.incrementsName name do reject s countedReason
    unless type.all (· matches .keyword _ "number") do reject s "the variable of a counted loop must be a number"
    -- JS reads the bound again before each run of the body, and the output
    -- reads it once.
    if Stmt.countedChanges name bound body then
      reject s "the body of a counted loop may not assign its variable or change what its bound reads"
    let some k := Eval.countStart? start
      | reject start.span "the start of a counted loop must be an integer literal, such as 0"
    let b ← translateExpr (← fuelLimit) env (some .number) bound
    unless b.type == .number do reject bound.span "the bound of a counted loop must be a number"
    return (name, .number, .ext (.countUp k) [b.value])
  | _, _, _ => reject s countedReason

/-- What the loop with the head `h` visits: the name of its variable, the type
of the values and the list of them in the output. `for (const x of xs)`
visits the values of `xs`. -/
def loopHead (env : Env) (s : Span) (body : Stmt) : LoopHead → TM (String × Ty × IR.Expr)
  | .forOf kind element iterable => do
    unless kind == .const do reject s "a loop must be 'for (const x of xs)'"
    if Stmt.constLoopAssignedIn kind [element] body then
      reject s "the body of a for-of loop may not assign its const binding"
    -- An owned map or set may be the iterable, as long as the body does not
    -- change it: a JS loop would visit the values that the body adds.
    let fl ← fuelLimit
    let found ← iterOf (translateRecv (translateExpr fl env none) env) (translateRecv (translateExpr fl env none) env)
      iterable
    let (elemType, items) ← loopItems iterable body found
    return (element, elemType, items)
  | .counted init test update => countedHead env s body init test update

/-! ### Local functions

A function declaration in the body of a function becomes a function of the
output that the translator lifts out of it: the output declares it before
the function around it. The lifted function takes the locals around it that
its body names, then its own parameters. It returns their new values when
its body changes some of them, and each call binds them again, as a loop
binds the state it changes. -/

/-- The call `f(args)` of a local function in scope: the arguments and the
function. -/
def localCall? (env : Env) : Expr → Option (List Expr × LocalFn)
  | .call _ (.ident _ name) args => (env.localFns.find? (·.name == name)).map (args, ·)
  | _ => none

/-- The scope of the body of `fn`, where `env` is the scope at a call: its
parameters and the locals it captures, and the functions of `env`. -/
def LocalFn.bodyEnv (fn : LocalFn) (env : Env) : Env :=
  { env with locals := fn.params ++ fn.captured }

/-- What the body of `fn` ends in: the tuple of the locals it changes, when
it returns nothing, or a `return`. -/
def LocalFn.tail (fn : LocalFn) : Tail :=
  match fn.ret with
  | none => .state fn.changes
  | some _ => .ret

/-- The parameters of the lifted function: the captured locals, then its own. -/
def LocalFn.leanParams (fn : LocalFn) : List (String × IR.Ty) :=
  (fn.captured ++ fn.params).map fun l =>
    (l.name, if l.binding == .fn then .ext .closure else l.type.lean)

/-- The result type of the lifted function: what it returns, or the tuple of
the locals it changes. -/
def localReturnIdent : List Stmt → Option (List Stmt × String)
  | [.returnStmt _ (some (.ident _ name))] => some ([], name)
  | s :: rest => (fun (ss, name) => (s :: ss, name)) <$> localReturnIdent rest
  | [] => none

/-- The statements before a final `return e`, and `e`. -/
def localReturnValue : List Stmt → Option (List Stmt × Expr)
  | [.returnStmt _ (some e)] => some ([], e)
  | s :: rest => (fun (ss, e) => (s :: ss, e)) <$> localReturnValue rest
  | [] => none

/-- A state-writing local can return one of the captured variables that its
state tuple already contains. The caller reads the returned value from that
tuple instead of copying the same value into it twice. -/
def LocalFn.stateReturn (fn : LocalFn) : Option (List Stmt × String) :=
  if fn.ret.isSome && !fn.changes.isEmpty then localReturnIdent (blockStatements fn.body)
  else none

/-- A state-writing local whose final return is not a name: the statements
before it and the returned expression. The lifted function returns the tuple
of the changed locals followed by the value. -/
def LocalFn.stateValue (fn : LocalFn) : Option (List Stmt × Expr) :=
  if fn.ret.isSome && !fn.changes.isEmpty && fn.stateReturn.isNone then
    localReturnValue (blockStatements fn.body)
  else none

def LocalFn.leanRet (fn : LocalFn) : IR.Ty :=
  if fn.stateValue.isSome then
    .tuple (fn.changes.map (fun c => ((fn.captured.find? (·.name == c)).map (·.type.lean)).getD .int) ++
      [(fn.ret.getD .boolean).lean])
  else
  match if fn.stateReturn.isSome then none else fn.ret with
  | some t => t.lean
  | none =>
    match fn.changes.map fun c => ((fn.captured.find? (·.name == c)).map (·.type.lean)).getD .int with
    | [t] => t
    | ts => .tuple ts

/-- The value that the name of `fn` holds in the IR's meaning. -/
def LocalFn.closure (fn : LocalFn) : IR.Expr := IR.Expr.closure (fn.params.map (·.name)) fn.body

/-- Translate the body of a local function with `x`, in a context that
returns `ret` and cannot throw. -/
def withLocalBody (ret : Ty) (x : TM IR.Body) : TM IR.Body := do
  let c ← get
  modify fun c => { c with returnType := ret, throws := false, returning := false, inLocal := true }
  let b ← x
  modify fun c' =>
    { c' with returnType := c.returnType, throws := c.throws, returning := c.returning, inLocal := c.inLocal }
  return b

/-- The parts of `function name(params): T { body }` in the body of a function,
where `env` is the scope at the declaration. Each call checks again the
facts that its proof needs (`translateLocalCall`), so this only refuses what
the subset leaves out. -/
def translateLocalHead (env : Env) (s : Span) (name : String) (typeParams : List String)
    (params : List Param) (returnType : Option TypeExpr) (body : Stmt) (tail : Tail) : TM LocalFn := do
  let ctx ← get
  unless tail.isRet && !ctx.inLocal do
    reject s localFunctionPlace
  unless typeParams.isEmpty do reject s "a local function may not have type parameters"
  let some returnType := returnType | reject s "a local function needs a return type"
  if body.mentions name then reject s s!"'{name}' calls itself, which a local function may not do yet"
  if body.mentions ctx.currentFunction then
    reject s s!"a local function may not call '{ctx.currentFunction}', the function around it"
  let penv ← params.foldlM (init := env) fun penv p => do
    let type ← orReject p.type p.span "parameters must be plain, typed identifiers"
    if p.optional then reject p.span "a parameter of a local function may not be optional"
    declare penv p.span p.name .param (← translateType type)
  let own := penv.locals.drop env.locals.length
  let captured := env.locals.filter fun l => body.mentions l.name
  for l in captured do
    if l.binding == .fn then
      requireFeature s .localSiblingCalls
      let some sibling := env.localFns.find? (·.name == l.name)
        | reject s s!"the local function '{l.name}' is not declared here"
      unless sibling.captured.all (fun c => body.mentions c.name && !own.any (·.name == c.name)) do
        reject s "a sibling call requires each captured variable to be named in its caller"
    if l.binding == .array || l.binding == .map then
      reject s s!"a local function may not use '{l.name}', which the function around it owns"
  let changed := stmtsChanges env.fnChanges (blockStatements body)
  let changes := (captured.filter fun l => changed.contains l.name).map (·.name)
  for c in changes do
    unless (captured.find? (·.name == c)).any (·.binding == .«let») do
      reject s s!"a local function may change only a let local of the function around it, and '{c}' is not one"
  -- A call that can throw may stand anywhere in the body, inside a larger
  -- expression too, so look at every call, as the hoisting of such calls does.
  if stmtsThrow env.functions (blockStatements body) ||
      (Eval.Stmt.callNames body).any (fun n => (env.functions.find? (·.name == n)).any (·.throws)) then
    reject s "a local function may not throw"
  let ret ← match returnType with
    | .keyword _ "void" => pure none
    | t => some <$> translateReturnType penv params t body
  match ret with
  | none =>
    if changes.isEmpty then
      reject s "a local function that returns nothing must change a let local of the function around it"
  | some _ =>
    if !changes.isEmpty then
      unless captured.any (fun l => body.changesName l.name) do
        reject s "a value-returning local function that changes captured state must write a captured variable or call a sibling as a statement"
      requireFeature s .localReturnState
      match localReturnIdent (blockStatements body) with
      | some (_, result) =>
        unless changes.contains result && (captured.find? (·.name == result)).any (fun l => some l.type == ret) do
          reject s "a state-writing local function must return a changed captured variable of its return type"
      | none =>
        let some (_, e) := localReturnValue (blockStatements body)
          | reject s "a state-writing local function must end with a return"
        requireFeature e.span .localReturnValue
  return { name, ref := ⟨ctx.file, ctx.currentFunction ++ "." ++ name⟩, captured, changes, params := own,
            ret, body, retType := some returnType }

/-- `s` is a block, as the body of a function is. -/
def isBlockBody : Stmt → Bool
  | .block .. => true
  | _ => false

/-- The arguments of a call of a local function with the parameters `ps`, each
where the type of its parameter is expected. -/
def translateLocalArgs (env : Env) : List Local → List Expr → TM (List IR.Expr)
  | p :: ps, a :: as => do
    let code ← translateExpr (← fuelLimit) env (some p.type) a
    unless code.type.assignableTo p.type do reject a.span "the argument does not have the parameter's type"
    return withType code.value p.type code.type :: (← translateLocalArgs env ps as)
  | _, _ => pure []

/-- The local in `env` that the body of `fn` names but that `fn` does not
capture or take as a parameter: one that the function around it declares
after it. -/
def LocalFn.late (fn : LocalFn) (l : Local) : Bool :=
  fn.body.mentions l.name && !(fn.captured.any (·.name == l.name) || fn.params.any (·.name == l.name))

/-- Why a call of `fn` with `args` in the scope `env` is outside the subset,
if it is: each check is a fact that the proof of the call needs. -/
def localCallProblem (env : Env) (fn : LocalFn) (args : List Expr) : Option String :=
  if !isBlockBody fn.body then some s!"the body of '{fn.name}' must be a block"
  else if !(fn.captured.all fun l => fn.body.mentions l.name && (env.lookup l.name).any (·.type == l.type) &&
      !fn.params.any (·.name == l.name)) then
    some (s!"a local that '{fn.name}' uses has another type here than where it is declared; " ++
      "narrow it in the body of the function instead")
  else if env.locals.any fn.late then
    let name := ((env.locals.find? fn.late).map (·.name)).getD ""
    some (s!"the function around '{fn.name}' declares '{name}' after '{fn.name}', and the " ++
      s!"body of '{fn.name}' names '{name}' too; rename one of them")
  else if !(fn.changes.all (fun c => fn.captured.any (·.name == c)) &&
      fn.captured.all (fun l => fn.changes.contains l.name ||
        !(stmtsChanges (fn.bodyEnv env).fnChanges (blockStatements fn.body)).contains l.name)) then
    some s!"'{fn.name}' changes a local that it does not return"
  else if fn.ret.isSome && fn.captured.any (fun l => fn.body.changesName l.name) then
    some s!"'{fn.name}' returns a value and changes a variable of the function around it"
  else if args.length != fn.params.length then some s!"'{fn.name}' takes {fn.params.length} arguments"
  else none

/-- A call of the local function `fn` with `args`, in the scope `env`: the
body of the lifted function, which `body` translates again, and the
arguments of the output's call. -/
def translateLocalCall (env : Env) (s : Span) (fn : LocalFn) (args : List Expr) (body : TM IR.Body) :
    TM (IR.Body × List IR.Expr) := do
  match localCallProblem env fn args with
  | some why => reject s why
  | none => pure ()
  let outs ← translateLocalArgs env fn.params args
  let b ← withLocalBody (fn.ret.getD .boolean) body
  unless decide (some b = fn.translated) do reject s s!"a call of '{fn.name}' translates its body another way"
  return (b, fn.captured.map (fun l => IR.Expr.var l.name) ++ outs)

/-- Check a state-writing local call whose result is in its state tuple. -/
def translateLocalStateCall (env : Env) (s : Span) (fn : LocalFn) (args : List Expr)
    (result : String) (body : TM IR.Body) : TM (IR.Body × List IR.Expr) := do
  unless fn.captured.any (fun l => fn.body.changesName l.name) do
    reject s "the local function must write a captured variable"
  unless fn.changes.contains result && (fn.bodyEnv env).has result do
    reject s "the local return must name a changed captured variable"
  match localCallProblem env { fn with ret := none } args with
  | some why => reject s why
  | none => pure ()
  let outs ← translateLocalArgs env fn.params args
  let b ← withLocalBody (fn.ret.getD .boolean) body
  unless decide (some b = fn.translated) do
    reject s s!"a call of '{fn.name}' translates its body another way"
  return (b, fn.captured.map (fun l => IR.Expr.var l.name) ++ outs)

/-- A borrowing global function called as a statement. -/
def borrowCall? (env : Env) : Expr → Option (FnInfo × List Nat × List Expr)
  | .call _ (.ident _ name) args => do
    let fn ← env.functions.find? (·.name == name)
    let is ← fn.borrow
    return (fn, is, args)
  | _ => none

/-- Translate the exclusive map argument without treating it as an escaping
value. The whole-body source guard checks all other holders of that map. -/
def translateBorrowPlain (env : Env) (ty : Ty) (arg : Expr) : TM IR.Expr := do
  let code ← translateExpr (← fuelLimit) env (some ty) arg
  unless code.type.assignableTo ty do reject arg.span "the argument does not have the parameter's type"
  return withType code.value ty code.type

def translateBorrowArg (env : Env) (targets : List (String × Ty)) (ty : Ty) (arg : Expr) : TM IR.Expr :=
  match arg with
  | .ident sp name => do
    if let some mapType := targets.lookup name then
      unless mapType == ty do reject sp "the borrowed map has the wrong type"
      return IR.Expr.var name
    else translateBorrowPlain env ty arg
  | _ => translateBorrowPlain env ty arg

def translateBorrowArgs (env : Env) (targets : List (String × Ty)) :
    List Ty → List Expr → TM (List IR.Expr)
  | ty :: ps, arg :: args => do
    let code ← translateBorrowArg env targets ty arg
    return code :: (← translateBorrowArgs env targets ps args)
  | _, _ => pure []

/-- The caller's variable at each borrowed index, with its type. Each must
be a map that the caller owns exclusively. -/
def borrowTargetTypes (env : Env) (s : Span) (args : List Expr) : List Nat → TM (List (String × Ty))
  | [] => pure []
  | i :: is => do
    let some (.ident _ name) := args[i]? | reject s "a map borrow needs an owned map variable"
    let some binding := env.lookup name | reject s "a map borrow needs an owned map variable"
    unless binding.binding == .map do reject s "a map borrow needs an exclusively owned map"
    return (name, binding.type) :: (← borrowTargetTypes env s args is)

def translateBorrowCall (env : Env) (s : Span) (fn : FnInfo) (is : List Nat) (args : List Expr) :
    TM (List String × IR.Expr) := do
  checkBorrowLift s fn
  if env.has fn.name then reject s "a local hides the borrowing function"
  unless args.length == fn.params.length do reject s "a map borrow needs every argument"
  let targets ← borrowTargetTypes env s args is
  unless decide (targets.map (·.1)).Nodup do
    reject s "a map borrow may not pass one map for two changed parameters"
  let outs ← translateBorrowArgs env targets fn.params args
  return (targets.map (·.1), .call fn.ref outs)

/-- Check a state-writing local call whose lifted body returns the changed
locals and then the value, which the call binds to `result`. -/
def translateLocalValueCall (env : Env) (s : Span) (fn : LocalFn) (args : List Expr)
    (result : String) (body : TM IR.Body) : TM (IR.Body × List IR.Expr) := do
  unless fn.captured.any (fun l => fn.body.changesName l.name) do
    reject s "the local function must write a captured variable"
  if fn.changes.contains result || env.has result then
    reject s s!"the name '{result}' is taken"
  match localCallProblem env { fn with ret := none } args with
  | some why => reject s why
  | none => pure ()
  let outs ← translateLocalArgs env fn.params args
  let b ← withLocalBody (fn.ret.getD .boolean) body
  unless decide (some b = fn.translated) do
    reject s s!"a call of '{fn.name}' translates its body another way"
  return (b, fn.captured.map (fun l => IR.Expr.var l.name) ++ outs)

/-- The name that the lifted body of a `stateValue` local gives its value. -/
def LocalFn.valueName (fn : LocalFn) : String := fn.name ++ "'"

/-- The statements of a `stateValue` local with its final `return e` made a
declaration of `valueName`, so that `e` runs where the body's own locals are
in scope. -/
def LocalFn.valueStatements (fn : LocalFn) (ss : List Stmt) (e : Expr) : List Stmt :=
  ss ++ [.varDecl e.span { kind := .const, name := fn.valueName, type := fn.retType, init := some e }]

/-- The lifted body of a `stateValue` local: the statements `ss`, then a
declaration of `valueName` for the value of `e`, which end with the changed
locals and that name. The function returns their tuple. -/
def translateStateLeaf (stmts : Env → Tail → List Stmt → TM IR.Body) (env : Env) (fn : LocalFn)
    (ss : List Stmt) (e : Expr) : TM IR.Body := do
  if fn.body.mentions fn.valueName then
    reject e.span s!"the name '{fn.valueName}' is taken"
  let ss' := fn.valueStatements ss e
  unless fn.captured.all (fun l => fn.changes.contains l.name ||
      !(stmtsChanges (fn.bodyEnv env).fnChanges ss').contains l.name) do
    reject e.span s!"'{fn.name}' changes a local that it does not return"
  let names := fn.changes ++ [fn.valueName]
  let b ← stmts (fn.bodyEnv env) (.state names) ss'
  -- The lifted function returns the tuple only at its end.
  unless b.valueFree do
    reject e.span "a state-writing local function may return early only in a guard at the start of its body"
  return .letState names b (.value (.tuple (names.map IR.Expr.var)))

/-- A guard, `if (c) return e;` or `if (c) { return e; }`: its test and the
expression it returns. -/
def guardReturn? : Stmt → Option (Expr × Expr)
  | .ifStmt _ test (.returnStmt _ (some e)) none => some (test, e)
  | .ifStmt _ test (.block _ [.returnStmt _ (some e)]) none => some (test, e)
  | _ => none

/-- The lifted body of a `stateValue` local whose statements `ss` may start
with guards: each guard is an `if` whose first branch returns the tuple of
the changed locals, unchanged so far, and the guard's value, and whose other
branch is the rest of the body. The statements after the guards are
translated as `translateStateLeaf` does. -/
def translateStateValue (stmts : Env → Tail → List Stmt → TM IR.Body) (env : Env) (fn : LocalFn) :
    List Stmt → Expr → TM IR.Body
  | s :: ss, e => do
    match guardReturn? s with
    | some (test, r) =>
      requireFeature test.span .localGuardReturn
      let c ← translateExpr (← fuelLimit) (fn.bodyEnv env) none test
      unless c.type == .boolean do reject test.span "a condition must be a boolean"
      return .ite c.code (← translateStateLeaf stmts env fn [] r) (← translateStateValue stmts env fn ss e)
    | none => translateStateLeaf stmts env fn (s :: ss) e
  | [], e => translateStateLeaf stmts env fn [] e

mutual

def translateStatements (fuel : Nat) (env : Env) (tail : Tail) (statements : List Stmt) :
    TM IR.Body := do
  let fuel + 1 := fuel | tooDeep
  match statements with
  | [] =>
    match tail with
    | .ret =>
      let ctx ← get
      throw s!"{ctx.file}: '{ctx.currentFunction}' can end without a return"
    | .state names => return .state names
    | .loop names b r => return stepEnd names b r
    | .cont .. =>
      let ctx ← get
      throw s!"{ctx.file}: a branch of '{ctx.currentFunction}' that must end in continue or break can end without one"
  | stmt :: rest =>
    match stmt with
    | .returnStmt s value =>
      let ([], some v, true) := (rest, value, tail.canReturn)
        | reject s "return must be the last statement of a function or a loop body and carry a value"
      -- `return f(x)`, where `f` is a local function.
      if let some (args, fn) := localCall? env v then
        let some r := fn.ret | reject s s!"'{fn.name}' returns nothing"
        unless r == (← get).returnType do reject s "the call must have the function's return type"
        if let some (ss, result) := fn.stateReturn then
          let (b, outs) ← translateLocalStateCall env s fn args result
            (translateStatements fuel (fn.bodyEnv env) (.state fn.changes) ss)
          return .letCall fn.changes fn.ref fn.name fn.closure fn.leanParams fn.leanRet false b outs
            (tail.returnBody (if (← get).throws then IR.Expr.pure (.var result) else .var result))
        if let some (ss, e) := fn.stateValue then
          let result := fn.name ++ "'"
          let (b, outs) ← translateLocalValueCall env s fn args result
            (translateStateValue (translateStatements fuel) env fn ss e)
          return .letCall (fn.changes ++ [result]) fn.ref fn.name fn.closure fn.leanParams fn.leanRet true b outs
            (tail.returnBody (if (← get).throws then IR.Expr.pure (.var result) else .var result))
        let (b, outs) ← translateLocalCall env s fn args
          (translateStatements fuel (fn.bodyEnv env) fn.tail (blockStatements fn.body))
        let code := IR.Expr.var fn.name
        return .letCall [fn.name] fn.ref fn.name fn.closure fn.leanParams fn.leanRet true b outs
          (tail.returnBody (if (← get).throws then IR.Expr.pure code else code))
      match throwingCall? env.functions v with
      -- `return f(x)`, where `f` can throw: the output passes its error on.
      | some (cs, sp, name, args) =>
        let (ref, outs, lift) ← translateReturnCall env s cs sp name args
        return bindVia lift "r" ref outs (tail.returnBody (IR.Expr.pure (.var "r")))
      | none =>
        -- `return a ** b`, where `b` is not a literal, or `return BigInt(x)`:
        -- these can throw a `RangeError`.
        if Eval.Expr.mayRangeError v then
          let (pow, test) ← translateRange env v
          unless (← get).returnType == rangeType v do
            reject s "the value does not have the function's return type"
          return .ite test (rangeThrow (← get) pow) (tail.returnBody (IR.Expr.pure pow))
        modify fun c => { c with returning := true }
        let returnType := (← get).returnType
        let code ← translateExpr (← fuelLimit) env (some returnType) v
        unless code.type.assignableTo returnType do
          reject v.span "the value does not have the function's return type"
        modify fun c => { c with returning := false }
        return tail.returnBody (if (← get).throws then IR.Expr.pure code.value else code.value)
    | .varDecl s d => translateVariable fuel env s d rest tail
    | .objectDestructure s kind p type init =>
      if stmt.constAssignedIn rest then
        reject s "a name of the pattern is a const, and a later statement assigns it; declare it with let"
      if (throwingCall? env.functions init).isSome then
        reject init.span "a pattern may not take the value of a call that can throw; declare a const for the call first"
      translateObjectDestructure (fun exp e => do translateExpr (← fuelLimit) env exp e)
        (fun env' => translateStatements fuel env' tail rest) env s kind p type init
    | .destructure s kind p type init =>
      if stmt.constAssignedIn rest then
        reject s "a name of the pattern is a const, and a later statement assigns it; declare it with let"
      if (throwingCall? env.functions init).isSome then
        reject init.span "a pattern may not take the value of a call that can throw; declare a const for the call first"
      translateDestructure (fun exp e => do translateExpr (← fuelLimit) env exp e)
        (fun env' => translateStatements fuel env' tail rest) env s kind p type init
    | .exprStmt s e =>
      -- `f(x);`, where `f` is a local function: the call binds the locals
      -- that it changes again.
      if let some (args, fn) := localCall? env e then
        unless fn.ret.isNone do
          reject s s!"a call of '{fn.name}' as a statement drops its value; declare a const for it"
        let (b, outs) ← translateLocalCall env s fn args
          (translateStatements fuel (fn.bodyEnv env) fn.tail (blockStatements fn.body))
        return .letCall fn.changes fn.ref fn.name fn.closure fn.leanParams fn.leanRet false b outs
          (← translateStatements fuel env tail rest)
      if let some (fn, is, args) := borrowCall? env e then
        if fn.borrowValue.isSome then
          reject s s!"a call of '{fn.name}' as a statement drops its value; declare a const for it"
        let (names, call) ← translateBorrowCall env s fn is args
        let .call ref outs := call | reject s "invalid map borrow"
        return .letBorrow fn.throws none names ref is outs (← translateStatements fuel env tail rest)
      let (name, update) ← translateUpdate env s e
      return .let name update (← translateStatements fuel env tail rest)
    -- `function g(x: T): R { … }` in the body of the function: the output
    -- lifts it out, and the IR's meaning binds `g` to the function.
    | .funDecl s name typeParams params returnType body =>
      let fn ← translateLocalHead env s name typeParams params returnType body tail
      let b ← withLocalBody (fn.ret.getD .boolean)
        (match fn.stateReturn with
        | some (ss, _) => translateStatements fuel (fn.bodyEnv env) (.state fn.changes) ss
        | none =>
          match fn.stateValue with
          | some (ss, e) => translateStateValue (translateStatements fuel) env fn ss e
          | none => translateStatements fuel (fn.bodyEnv env) fn.tail (blockStatements fn.body))
      let fn := { fn with translated := some b }
      let env' ← declare env s name .fn (fn.ret.getD .boolean)
      let env' := { env' with localFns := env'.localFns ++ [fn] }
      return .letLifted name (IR.Expr.closure (params.map (·.name)) body)
        (← translateStatements fuel env' tail rest)
    | .ifStmt s test thenBranch elseBranch =>
      translateIf fuel env s test thenBranch elseBranch rest tail
    | .forOfStmt s kind name iterable body =>
      translateLoop fuel env s (.forOf kind name iterable) body rest tail
    | .forOfPattern s kind p iterable body =>
      translateForOfPattern
        (do
          let fl ← fuelLimit
          iterOf (translateRecv (translateExpr fl env none) env) (translateRecv (translateExpr fl env none) env)
            iterable)
        (fun env' t ss => translateStatements fuel env' t ss) (translateStatements fuel env tail rest)
        env s kind p iterable body tail
    | .forStmt s init test update body =>
      translateLoop fuel env s (.counted init test update) body rest tail
    | .switchStmt s disc clauses => translateSwitch fuel env s disc clauses rest tail
    -- `throw` ends the function with the error, from a loop body or a branch
    -- as well: the output runs those in the `Except` monad.
    | .throwStmt s value =>
      unless rest.isEmpty do reject s "code after throw is unreachable"
      translateThrow env value
    | .tryCatch s attempt name handler =>
      unless rest.isEmpty && tail.isRet do
        reject s "try and catch must end the function or a returning branch"
      unless attempt.catchSafe do
        reject s "try bodies allow only literal values, reads, strict equality, local initializers, if, return and throw new Error; mutation, calls and other operations need exception analysis"
      let .block _ bs := attempt | reject s "try requires a block"
      let .block _ hs := handler | reject s "catch requires a block"
      let b ← translateStatements fuel env .ret bs
      -- A handler that reads its binding sees the thrown `JSError`, of which
      -- it may read `e.name` and test `e instanceof RangeError`.
      if handler.mentions name then
        unless (← get).noThrown do
          reject s "a handler may read its binding only in a file without error classes"
        requireFeature s .caughtError
        let env' ← declare env s name .const caughtTy
        let h ← translateStatements fuel env' .ret hs
        return .handle b (some name) h
      let h ← translateStatements fuel env .ret hs
      return .handle b none h
    -- `continue` ends one run of the loop body with the state as it is.
    | .continueStmt s =>
      let some next := tail.continues
        | reject s "continue may only end a loop body, or a branch of an if at the top of one"
      unless rest.isEmpty do reject s "code after continue is unreachable"
      return next
    -- `break` ends the loop with the state as it is. A `break` that ends a
    -- clause of a `switch` never comes here.
    | .breakStmt s =>
      let some done := tail.breaks
        | reject s "break may only end a loop body, a branch of an if at the top of one, or a clause of a switch"
      unless rest.isEmpty do reject s "code after break is unreachable"
      return done
    | _ => reject stmt.span "unsupported statement"

/-- The parameter type of an error class at which a later `throw` passes the
name `name`, when only declarations come between. `Eval.Stmt.hoisted` moves
an object literal argument of `new C(…)` to such a name, so the literal gets
the parameter's type as a declared one would give it. -/
def hoistedArgType (env : Env) (name : String) : List Stmt → Option Ty
  | .throwStmt _ (.new _ c [.keyword _ "'"] (_ :: atoms)) :: _ =>
    (env.classes.find? (·.name == c)).bind fun info =>
      (atoms.zip info.params).findSome? fun (a, (_, t, _)) =>
        match a with
        | .ident _ n => if n == name then some t else none
        | _ => none
  | .varDecl _ _ :: rest => hoistedArgType env name rest
  | _ => none

/-- The type that a construction `init`, the value of `name`, takes from a
later `throw` (`hoistedArgType`): an object literal, an array literal or a
`new`. Such an expression is typed by the type that its place expects, as
it is in an argument, a return or an annotated constant. -/
def objectArgType (env : Env) (name : String) (init : Expr) (rest : List Stmt) : Option Ty :=
  match init with
  | .object .. | .array .. | .new .. => hoistedArgType env name rest
  | _ => none

/-- The binding of the local that `d` declares with the value `init`. A map
or set that moved out of a `throw` to a hoisted name is only the argument
of the error, so the function owns no map to change. -/
def declBinding (env : Env) (d : VarDecl) (init : Expr) (rest : List Stmt) : Binding :=
  if d.type.isNone && (objectArgType env d.name init rest).isSome then .const
  else varBinding d.kind init

def translateVariable (fuel : Nat) (env : Env) (s : Span) (d : VarDecl) (rest : List Stmt)
    (tail : Tail) : TM IR.Body := do
  let fuel + 1 := fuel | tooDeep
  if (Stmt.varDecl s d).constAssignedIn rest then
    reject s s!"'{d.name}' is a const, and a later statement assigns it; declare it with let"
  let init ← orReject d.init s "declare one const or let identifier with an initializer"
  -- `const x = f(a)`, where `f` is a local function.
  if let some (args, fn) := localCall? env init then
    let some r := fn.ret | reject s s!"'{fn.name}' returns nothing"
    let declared ← translateAnnotation d.type
    unless declared.all (· == r) do reject s "the call must have the declared type"
    if let some (ss, result) := fn.stateReturn then
      let (b, outs) ← translateLocalStateCall env s fn args result
        (translateStatements fuel (fn.bodyEnv env) (.state fn.changes) ss)
      let env' ← declare env s d.name (if d.kind == .const then .const else .«let») r
      return .letCall fn.changes fn.ref fn.name fn.closure fn.leanParams fn.leanRet false b outs
        (.let d.name (.var result) (← translateStatements fuel env' tail rest))
    if let some (ss, e) := fn.stateValue then
      let (b, outs) ← translateLocalValueCall env s fn args d.name
        (translateStateValue (translateStatements fuel) env fn ss e)
      let env' ← declare env s d.name (if d.kind == .const then .const else .«let») r
      return .letCall (fn.changes ++ [d.name]) fn.ref fn.name fn.closure fn.leanParams fn.leanRet true b outs
        (← translateStatements fuel env' tail rest)
    let (b, outs) ← translateLocalCall env s fn args
      (translateStatements fuel (fn.bodyEnv env) fn.tail (blockStatements fn.body))
    let env' ← declare env s d.name (if d.kind == .const then .const else .«let») r
    return .letCall [d.name] fn.ref fn.name fn.closure fn.leanParams fn.leanRet true b outs
      (← translateStatements fuel env' tail rest)
  -- `const x = f(m, a)`, where `f` changes the map `m` and returns a value:
  -- the call binds `x` and the maps again.
  if let some (fn, is, args) := borrowCall? env init then
    let some r := fn.borrowValue
      | reject s s!"'{fn.name}' returns nothing; call it as a statement of its own"
    if fn.name == "Number" then reject s "invalid map borrow"
    if fn.name == "BigInt" then reject s "invalid map borrow"
    let declared ← translateAnnotation d.type
    unless declared.all (· == r) do reject s "the call must have the declared type"
    let (names, call) ← translateBorrowCall env s fn is args
    let .call ref outs := call | reject s "invalid map borrow"
    let env' ← declare env s d.name (if d.kind == .const then .const else .«let») r
    return .letBorrow fn.throws (some d.name) names ref is outs (← translateStatements fuel env' tail rest)
  match throwingCall? env.functions init with
  -- `const x = f(a)`, where `f` can throw: the output passes its error on, and
  -- binds `x` to the value otherwise.
  | some (cs, sp, name, args) =>
    let (ref, outs, lift, env') ← translateBindHead env s d cs sp name args
    return bindVia lift d.name ref outs (← translateStatements fuel env' tail rest)
  | none =>
    -- `const x = a ** b`, where `b` is not a literal, or `const x =
    -- BigInt(y)`: these can throw a `RangeError`.
    if Eval.Expr.mayRangeError init then
      let (pow, test) ← translateRange env init
      let declared ← translateAnnotation d.type
      unless declared.all (· == rangeType init) do reject s "the value must have the declared type"
      let env' ← declare env s d.name (if d.kind == .const then .const else .«let») (rangeType init)
      return .ite test (rangeThrow (← get) pow) (.let d.name pow (← translateStatements fuel env' tail rest))
    -- `const xs: Array<T> = [...]` (or `T[]`) is an owned array, which the
    -- function may push to. Any other array literal is a value.
    let mutableAnnotation := match d.type with
      | some (.ref _ "Array" [_]) | some (.array _ _) => true
      | _ => false
    if init.isArrayLiteral then
      if mutableAnnotation then
        unless d.kind == .const do
          reject s "an array that the function pushes to must be 'const xs: Array<T> = [...]'; use ReadonlyArray<T> for a value"
        let some annotation := d.type | unreachable!
        let type ← translateType annotation
        let .array sa elems := init | unreachable!
        if elems.any (·.spreadArg?.isSome) then
          -- `const xs: Array<T> = [...ys, y]` copies `ys`, so the function
          -- owns the new array as it owns any other literal.
          let code ← translateArray (← fuelLimit) env (some type) sa elems
          let env' ← declare env s d.name .array type
          return .let d.name code.value (← translateStatements fuel env' tail rest)
        -- The `let` states the type, so the list needs no ascription.
        let (values, _) ← translateElements (← fuelLimit) env (some type) s elems
        let env' ← declare env s d.name .array type
        return .letArray d.name type.lean values (← translateStatements fuel env' tail rest)
    let declared ← match d.type with
      | some annotation => some <$> translateType annotation
      | none => pure (objectArgType env d.name init rest)
    let code ← translateExpr (← fuelLimit) env declared init
    let type ← match declared with
      | some t =>
        if code.type.assignableTo t then pure t
        else reject s "the value does not have the declared type"
      | none => pure code.type
    let env' ← declare env s d.name (declBinding env d init rest) type
    return .let d.name (withType code.value type code.type) (← translateStatements fuel env' tail rest)

def translateIf (fuel : Nat) (env : Env) (s : Span) (test : Expr) (thenBranch : Stmt)
    (elseBranch : Option Stmt) (rest : List Stmt) (tail : Tail) : TM IR.Body := do
  let fuel + 1 := fuel | tooDeep
  let thenStatements := blockStatements thenBranch
  let elseStatements := (elseBranch.map blockStatements).getD []
  -- `if (x === null)` and `if (x !== null)`, or `x === undefined` and
  -- `x !== undefined` on an optional value: TypeScript narrows `x` in each
  -- branch, so Lean matches on `x` and binds it to the value. Where an
  -- optional `x` is `undefined`, the subset has no type for it alone, so it
  -- keeps its optional type, and `x ?? d` still reads it.
  let nullTest := noneTestOf env test
  -- `if (x.kind === 'circle')`: TypeScript narrows `x` to the member in one
  -- branch and to the other members in the other, so Lean matches on the
  -- constructor.
  let tagTest := tagTestOf env test
  let noneType (value : Ty) (kind : IR.MatchNullKind) : Ty :=
    match kind with
    | .nullable | .strictNull => .null
    | .optional | .strictUndefined => .optional value
    | .nullish => .optional (.nullable value)
  let (envTrue, envFalse) := match nullTest, tagTest with
    | some (name, true, value, kind), _ =>
      (env.narrow name (noneType value kind), env.narrow name value)
    | some (name, false, value, kind), _ =>
      (env.narrow name value, env.narrow name (noneType value kind))
    | none, some t =>
      if t.isEq then (env.narrow t.name t.whenTag, env.narrow t.name t.whenOther)
      else (env.narrow t.name t.whenOther, env.narrow t.name t.whenTag)
    | none, none => (env, env)
  let branch (whenTrue whenFalse : IR.Body) : TM IR.Body := do
    match nullTest, tagTest with
    | none, none =>
      let c ← translateExpr (← fuelLimit) env none test
      unless c.type == .boolean do reject test.span "a condition must be a boolean"
      return .ite c.code whenTrue whenFalse
    | some (name, isNullTest, _, kind), _ =>
      return if isNullTest then .matchNull name kind whenTrue whenFalse
        else .matchNull name kind whenFalse whenTrue
    | none, some t =>
      let (whenTag, whenOther) := if t.isEq then (whenTrue, whenFalse) else (whenFalse, whenTrue)
      -- Where more than one member is left, Lean matches the others with a
      -- catch-all. A further test of the local is exhaustive only as more
      -- arms of the same `match`, so it must come first there.
      if t.other.isNone && !(nestsTag t.name whenOther) then
        reject s ("where more than one member of the union is left, a further test of its tag " ++
          "must come right after, as in a chain of 'if (x.kind === 'a') return …'")
      return .matchTag t.name t.ref t.field t.tag t.other whenTag whenOther
  -- `if (c) return …;` in a function body, or `if (c) continue;` in a loop
  -- body: the statements after the `if` run only when `c` does not hold, so
  -- they join its other branch.
  if let some thenTail := earlyTail tail thenStatements then
    if elseBranch.isSome && !rest.isEmpty then
      reject s (if (earlyTail tail elseStatements).isSome then bothEndReason else afterEarlyReason)
    let whenTrue ← translateStatements fuel envTrue thenTail thenStatements
    let whenFalse ← translateStatements fuel envFalse tail (elseStatements ++ rest)
    return (← branch whenTrue whenFalse)
  if (thenStatements ++ elseStatements).any (containsJump true true) then
    reject s "a branch that does not always return may not return, break or continue"
  let names := changedNames (thenStatements ++ elseStatements) env
  if names.isEmpty then
    reject s (noChangeReason (thenStatements ++ elseStatements) "an if without a return must change a local")
  let tested := match nullTest, tagTest with
    | some (name, _, _, _), _ => some name
    | none, some t => some t.name
    | none, none => none
  if let some name := tested then
    if names.contains name then
      reject s "a local that the test narrows may not be assigned in that if"
  let state := Tail.state names
  let whenTrue ← translateStatements fuel envTrue state thenStatements
  let whenFalse ← translateStatements fuel envFalse state elseStatements
  return .letState names (← branch whenTrue whenFalse) (← translateStatements fuel env tail rest)

/-- `switch (x.kind) { … }`, where every clause returns: a `match` on the
member, as a chain of `if (x.kind === 'a') return …` gives. -/
def translateSwitch (fuel : Nat) (env : Env) (s : Span) (disc : Expr)
    (clauses : List (Option Expr × List Stmt)) (rest : List Stmt) (tail : Tail) : TM IR.Body := do
  let fuel + 1 := fuel | tooDeep
  let some sw := switchOf env disc
    | reject disc.span "a switch must test the tag of a local of a tagged union, as 'switch (x.kind)' does"
  if clausesDeclare clauses then
    reject s "a case that declares a local needs braces, as in case 'a': { const n = 1n; return n; }"
  unless 2 ≤ sw.tags.length do reject s "a switch needs at least two members of its union left to test"
  match clauses with
  | (some _, _) :: _ =>
    -- A clause with no statements shares the body of the next one.
    if tail.isRet && clauses.all (fun c => c.2.isEmpty || alwaysReturns (clauseStatements c.2)) then
      translateClauses fuel env s sw sw.tags none clauses rest
    else if clauses.dropLast.any (fun c => !(c.2.isEmpty || alwaysReturns (clauseStatements c.2) || clauseEnds c.2)) then
      reject s fallthroughReason
    else
      -- The clauses end in `break` and change locals, as the branches of an
      -- `if` without a return do.
      let names := changedNames (clauses.flatMap (·.2)) env
      if names.isEmpty then reject s "a switch whose clauses do not return must change a local"
      else if names.contains sw.name then
        reject s "the local that a switch tests may not be assigned in its clauses"
      else
        let branch ← translateStateClauses fuel env s sw sw.tags none names clauses
        return .letState names branch (← translateStatements fuel env tail rest)
  | _ => reject s "the first clause of a switch must be a case"

/-- The clauses of a `switch` from one of them on, where the local may have
the tags `tags`, and where an outer `match` has already found that its tag is
`known`. Each case adds an arm to the `match`. Where one member is left, its
arm runs only for its tag, so the case that names it needs no test of its
own. -/
def translateClauses (fuel : Nat) (env : Env) (s : Span) (sw : SwitchOn) (tags : List String)
    (known : Option String) (clauses : List (Option Expr × List Stmt)) (rest : List Stmt) :
    TM IR.Body := do
  let fuel + 1 := fuel | tooDeep
  match clauses with
  | [] =>
    if tags.isEmpty then reject s "code after a switch whose cases cover every member is unreachable"
    else translateStatements fuel env .ret rest
  | [(none, body)] =>
    if checksNever sw.name [(none, body)] then reject s (neverLeftReason sw.name tags)
    else if !rest.isEmpty then reject s "code after a switch with a default is unreachable"
    else if !alwaysReturns (clauseStatements body) then reject s fallthroughReason
    else translateStatements fuel env .ret (clauseStatements body)
  | (none, _) :: _ :: _ => reject s "the default must be the last clause of a switch"
  | (some test, body) :: more =>
    match test.stripParens with
    | .string _ tag =>
      match sw.union.members.lookup tag with
      | some member =>
        if !tags.contains tag then
          reject test.span s!"an earlier case of the switch already takes '{tag}'"
        else if !alwaysReturns (clauseStatements (clauseGroup body more).1) then reject test.span fallthroughReason
        else
          let whenTag ←
            translateStatements fuel (env.narrow sw.name member) .ret (clauseStatements (clauseGroup body more).1)
          let others := tags.filter (· != tag)
          if others.isEmpty then
            if known != some tag then
              reject test.span "the member of this case must be the one left after the cases before it"
            else if !(more.isEmpty || checksNever sw.name more) then
              reject s "the cases before this clause cover every member, so it never runs"
            else if !rest.isEmpty then
              reject s "code after a switch whose cases cover every member is unreachable"
            else return whenTag
          else
            -- The type of the local where the tag is none of the cases so
            -- far, and the member left, when only one is.
            let o := otherOf sw.union sw.ref others
            let whenOther ← translateClauses fuel (env.narrow sw.name o.1) s sw others o.2 more rest
            if o.2.isNone && !(nestsTag sw.name whenOther) then
              reject s ("where more than one member of the union is left, a further test of its tag " ++
                "must be the next case of the switch")
            else return .matchTag sw.name sw.ref sw.field tag o.2 whenTag whenOther
      | none => reject test.span s!"'{tag}' is not the tag of a member of the union"
    | _ => reject test.span "a case of a switch on a tag must be a string"

/-- The clauses of a `switch` whose clauses end in `break`, from one of them
on, as `translateClauses` reads them. Each arm ends in the state of `names`,
and the members that no clause takes keep it as it is. -/
def translateStateClauses (fuel : Nat) (env : Env) (s : Span) (sw : SwitchOn) (tags : List String)
    (known : Option String) (names : List String) (clauses : List (Option Expr × List Stmt)) :
    TM IR.Body := do
  let fuel + 1 := fuel | tooDeep
  match clauses with
  | [] =>
    if tags.isEmpty then reject s "the cases of the switch cover every member, so nothing is left"
    else return .state names
  | [(none, body)] =>
    if checksNever sw.name [(none, body)] then reject s (neverLeftReason sw.name tags)
    else translateStateClause fuel env s names true body
  | (none, _) :: _ :: _ => reject s "the default must be the last clause of a switch"
  | (some test, body) :: more =>
    match test.stripParens with
    | .string _ tag =>
      match sw.union.members.lookup tag with
      | some member =>
        if !tags.contains tag then
          reject test.span s!"an earlier case of the switch already takes '{tag}'"
        else
          let whenTag ←
            translateStateClause fuel (env.narrow sw.name member) test.span names (clauseGroup body more).2.isEmpty
              (clauseGroup body more).1
          let others := tags.filter (· != tag)
          if others.isEmpty then
            if known != some tag then
              reject test.span "the member of this case must be the one left after the cases before it"
            else if !(more.isEmpty || checksNever sw.name more) then
              reject s "the cases before this clause cover every member, so it never runs"
            else return whenTag
          else
            let o := otherOf sw.union sw.ref others
            let whenOther ← translateStateClauses fuel (env.narrow sw.name o.1) s sw others o.2 names more
            if o.2.isNone && !(nestsTag sw.name whenOther) then
              reject s ("where more than one member of the union is left, a further test of its tag " ++
                "must be the next case of the switch")
            else return .matchTag sw.name sw.ref sw.field tag o.2 whenTag whenOther
      | none => reject test.span s!"'{tag}' is not the tag of a member of the union"
    | _ => reject test.span "a case of a switch on a tag must be a string"

/-- One clause of a `switch` whose clauses end in `break`: its statements,
which end in the state of `names`, or throw. Only the last clause may leave
out its `break`. -/
def translateStateClause (fuel : Nat) (env : Env) (s : Span) (names : List String) (last : Bool)
    (body : List Stmt) : TM IR.Body := do
  let fuel + 1 := fuel | tooDeep
  if !(last || clauseEnds body) then reject s fallthroughReason
  else if anyContainsJump true true (dropBreak body) then
    reject s "a clause of a switch that ends in break may not return, break or continue before its end"
  else translateStatements fuel env (.state names) (dropBreak body)

def translateLoop (fuel : Nat) (env : Env) (s : Span) (head : LoopHead) (body : Stmt)
    (rest : List Stmt) (tail : Tail) : TM IR.Body := do
  let fuel + 1 := fuel | tooDeep
  let bodyStatements := blockStatements body
  -- A `return` ends the function, so the statements after the loop must end
  -- it too. A `break` of this loop, and not of a loop inside it, or a
  -- `return`, makes it a `forIn`.
  let returns := bodyStatements.any (containsJump false false)
  if returns && !tail.isRet then
    reject s "a loop body may return only where the statements after the loop end in a return"
  let breaks := bodyStatements.any (containsJump true false)
  let names := changedNames bodyStatements env
  if names.isEmpty && !returns then
    reject s (noChangeReason bodyStatements
      "a loop must change a local or return; a body that only throws does not count yet")
  let (element, elemType, loopItems) ← loopHead env s body head
  let bodyEnv ← declare env s element .const elemType
  let bodyOut ← translateStatements fuel bodyEnv (.loop names breaks returns) bodyStatements
  let returnType := (← get).returnType
  let throws := (← get).throws
  let err := (← get).errorType
  let info : IR.LoopInfo :=
    { span := s, elem := elemType.lean,
      stateTypes := names.filterMap fun n => (env.lookup n).map (·.type.lean),
      scope := (env.locals.filter fun l => !names.contains l.name && l.binding != .fn).map fun l => (l.name, l.type.lean),
      breaks, returns := if returns then some (leanResult err throws returnType) else none }
  return .fold names element bodyOut loopItems (← translateStatements fuel env tail rest) info

end

/-! ### Declarations -/

/-- Run `x` for its result, and keep the state from before it. The parts of a
declaration that only read the state, or change only flags of their own, run
this way: its types, its fields and parameters, and a function body. So the
declarations after it start from the state that the declaration itself sets,
and a proof can read that state from here. -/
def isolated {A : Type} (x : TM A) : TM A := do
  let c ← get
  let r ← x
  set c
  return r

/-- The file has declared or imported `name` as a type or a function, or this
pass has imported it as a constant. `declareTopLevel` checks `constants` too. -/
def Ctx.taken (ctx : Ctx) (name : String) : Bool :=
  ctx.structs.any (·.name == name) || ctx.aliases.any (·.name == name) ||
    ctx.enums.any (·.name == name) || ctx.unions.any (·.name == name) ||
    ctx.functions.any (·.name == name) || ctx.importedConstants.contains name

def declareTopLevel (s : Span) (name : String) : TM Unit := do
  let ctx ← get
  if ctx.taken name || ctx.constants.any (·.name == name) || ctx.errorClasses.any (·.name == name) then
    reject s s!"'{name}' is declared twice"
  -- A declaration of the module hides the global of the same name, and the
  -- subset reads these names as the globals.
  -- The certificate builds names such as `encodeItem` from this one.
  if isGlobalName name || name.toList.contains '$' then
    reject s (if isGlobalName name then s!"'{name}' would hide the global {name}; choose another name"
      else s!"the name '{name}' of a declaration has a '$', which Lean does not allow; choose another name")

mutual

/-- `t` names the type `name`, as a type parameter does in the types that use
it. -/
def typeNames (name : String) : TypeExpr → Bool
  | .ref _ n args => n == name || typesName name args
  | .array _ e | .indexed _ e _ | .paren _ e | .predicate _ _ e => typeNames name e
  | .union _ members | .tuple _ _ members => typesName name members
  | .object _ fields => typeFieldsName name fields
  | .function _ params result => typeParamsName name params || typeNames name result
  | .keyword _ _ | .null _ | .literal _ _ => false

def typeParamsName (name : String) : List TypeParam → Bool
  | [] => false
  | .param _ t :: ps => typeNames name t || typeParamsName name ps

def typesName (name : String) : List TypeExpr → Bool
  | [] => false
  | t :: ts => typeNames name t || typesName name ts

def typeFieldsName (name : String) : List TypeField → Bool
  | [] => false
  | .field _ _ _ _ type :: fields => typeNames name type || typeFieldsName name fields

end

/-- The type parameters `vs` of a declaration, after the ones in `seen`: each
one a fresh name. A function's must each be `named` by a parameter's type, so
that the arguments of a call fix it. -/
def checkTypeParams (s : Span) (named : String → Bool) (seen : List String) : List String → TM Unit
  | [] => return ()
  | v :: vs => do
    let _ ← checkName s v
    if v.toList.contains '$' then
      reject s s!"the type parameter '{v}' has a '$', which Lean does not allow; choose another name"
    if seen.contains v then reject s s!"the type parameter '{v}' is declared twice"
    if (← get).taken v || (← get).constants.any (·.name == v) then
      reject s s!"the type parameter '{v}' would hide the type or function {v} in Lean; choose another name"
    unless named v do
      reject s s!"no parameter's type names the type parameter '{v}', so a call could not fix it"
    checkTypeParams s named (seen ++ [v]) vs

mutual

/-- Every use of the interface `self` in the type passes it `args`. -/
def Ty.namesSelfWith (self : DeclRef) (args : List Ty) : Ty → Bool
  | .struct r rs => (r != self || rs == args) && Ty.namesSelfWithList self args rs
  | .nullable t | .optional t | .array t => t.namesSelfWith self args
  | .tuple ts => Ty.namesSelfWithList self args ts
  | _ => true

def Ty.namesSelfWithList (self : DeclRef) (args : List Ty) : List Ty → Bool
  | [] => true
  | t :: ts => t.namesSelfWith self args && Ty.namesSelfWithList self args ts

end

def translateInterface (s : Span) (exported : Bool) (name : String) (typeParams : List String)
    (fields : List Field) : TM IR.Decl := do
  let name ← checkName s name
  declareTopLevel s name
  checkTypeParams s (fun _ => true) [] typeParams
  modify fun c => { c with typeParams }
  -- A field may name the interface itself, as a tree node names its
  -- children, so the interface is in scope while its fields translate. Lean
  -- reads such a structure as a nested inductive type.
  let infos ← isolated do
    modify fun c => { c with structs := c.structs ++ [{ file := c.file, name, exported, typeParams, fields := [] }] }
    fields.foldlM (init := ([] : List (String × Ty))) fun infos f => do
      let field ← checkName f.span f.name true
      if infos.any (·.1 == field) then reject f.span s!"'{field}' is declared twice"
      -- A Lean structure's fields are in scope in the types of the fields after
      -- them, so a field may not hide a type parameter.
      if typeParams.contains field then
        reject f.span s!"'{field}' would hide the type parameter {field} in Lean; choose another name"
      let type ← translateFieldType f.span f.optional field f.type (translateType f.type)
      unless fieldTy 16 type do reject f.span "a field may not hold a function or a regular expression"
      checkStructureName f.span field type
      -- Lean's kernel accepts a structure that refers to itself only with
      -- its own type parameters, in order.
      unless type.namesSelfWith ⟨(← get).file, name⟩ (typeParams.map .param) do
        reject f.span s!"'{name}' may refer to itself only with its own type parameters, in order"
      -- The same holds for a field that has the name of a type, such as the
      -- interface itself, which the type of a later field names.
      let file := (← get).file
      if let some (hidden, _) := infos.find? fun (g, _) => type.namesDecl file g then
        reject f.span s!"the field '{hidden}' before this one would hide the type {hidden} in Lean; rename the field"
      pure (infos ++ [(field, type)])
  modify fun c => { c with
    typeParams := [], structs := c.structs ++ [{ file := c.file, name, exported, typeParams, fields := infos }] }
  return .struct name typeParams (infos.map fun (field, type) => (field, type.lean))

/-- The names that Lean declares itself for every inductive type, so a
constructor may not have one. -/
def inductiveReserved : List String :=
  ["rec", "recOn", "casesOn", "noConfusion", "noConfusionType", "ctorIdx", "toCtorIdx", "ofNat",
   "ctorElim", "ctorElimType"]

/-- A string of a literal union that can name a constructor: a letter, then
letters, digits and `_`, all ASCII. -/
def memberOK (m : String) : Bool :=
  match m.toList with
  | c :: cs => c.isAlpha && cs.all (fun c => c.isAlphanum || c == '_') && !inductiveReserved.contains m
  | [] => false

/-- The first string of a literal union that cannot name a constructor, with
the reason. -/
def badMember (members : List String) : Option String :=
  members.findSome? fun m =>
    if !memberOK m then
      some s!"'{m}' cannot name a Lean constructor; a literal union needs strings such as 'open'"
    else if members.count m > 1 then some s!"'{m}' is in the union twice"
    else none

/-- `type T = 'a' | 'b'`. A value of the type is one of the strings, and the
output gives the type one constructor for each, so a claim can match on it.
In JS and in the interpreter a value is still the string. -/
def translateEnum (s : Span) (exported : Bool) (name : String) (members : List String) :
    TM IR.Decl := do
  match badMember members with
  | some reason => reject s reason
  | none =>
    modify fun c => { c with enums := c.enums ++ [{ file := c.file, name, exported, members }] }
    return .enum name members

/-- Why the subset refuses the members of a string enum, and where: an enum
needs a member, two members may not have one name, and a member may not have
the name of a property of `Object.prototype`. The object of the enum is an
ordinary object, and setting `__proto__` on it sets its prototype instead of
a property. Each string must also name a constructor, as for a literal
union, and two members may not have one string, because the output names a
constructor by its string. -/
def enumRefusal (s : Span) (members : List EnumMember) : Option (Span × String) :=
  if members.isEmpty then some (s, "an enum needs a member")
  else match members.findSome? fun m =>
      if (members.filter (·.name == m.name)).length > 1 then some (m.span, s!"'{m.name}' is declared twice")
      else if Eval.objectPrototypeNames.contains m.name then
        some (m.span, s!"a member may not be named '{m.name}', the name of a property of Object.prototype")
      else if !memberOK m.value then
        some (m.span, s!"'{m.value}' cannot name a Lean constructor; a string enum needs strings such as 'open'")
      else if (members.filter (·.value == m.value)).length > 1 then
        some (m.span, s!"two members have the string '{m.value}'")
      else none with
    | some r => some r
    | none => (badMember (members.map (·.value))).map (s, ·)

/-- `enum T { A = 'a', B = 'b' }`. TypeScript compiles it to an object with a
property for each member, whose value is the member's string, so `T.A` is
`'a'`. The output declares the inductive type of the literal union
`'a' | 'b'`, and `T.A` becomes its constructor `T.a`. -/
def translateStringEnum (s : Span) (exported : Bool) (name : String) (members : List EnumMember) :
    TM IR.Decl := do
  let name ← checkName s name
  declareTopLevel s name
  match enumRefusal s members with
  | some (sp, reason) => reject sp reason
  | none =>
    let pairs := members.map fun m => (m.name, m.value)
    modify fun c => { c with
      enums := c.enums ++ [{ file := c.file, name, exported, members := pairs.map (·.2), named := some pairs }],
      enumValues := c.enumValues ++ [{ name, ref := ⟨c.file, name⟩, members := pairs }] }
    return .enum name (pairs.map (·.2))

/-- The interfaces of a union `A | B` of interfaces that the file declares or
imports, or none when a member is something else. -/
def unionMembers (ctx : Ctx) : TypeExpr → Option (List StructInfo)
  | .union _ members => members.mapM fun member =>
    match translateType member ctx with
    | .ok (.struct ref []) _ => ctx.knownStructs.find? (·.ref == ref)
    | _ => none
  | _ => none

/-- The tag field of interfaces: a field that each of them has, with one
string literal type, and a different one in each. -/
def tagFieldOf (members : List StructInfo) : Option (String × List String) :=
  match members with
  | [] => none
  | first :: _ =>
    first.fields.findSome? fun (f, _) =>
      let tags := members.filterMap fun m =>
        match m.fields.lookup f with
        | some (.literal t) => some t
        | _ => none
      if tags.length == members.length && tags.eraseDups.length == tags.length then some (f, tags)
      else none

/-- A tagged union with the tag field `field`, or none, and the tag and the
type of each member. The output gives the type one constructor for each
member, which holds the member's value, so a claim can match on it. -/
def declareUnion (s : Span) (exported : Bool) (name : String) (field : Option String)
    (members : List (String × Ty)) : TM IR.Decl := do
  match badMember (members.map (·.1)) with
  | some reason => reject s reason
  | none =>
    modify fun c => { c with unions := c.unions ++ [{ file := c.file, name, exported, field, members }] }
    return .tagged name field (members.map fun (tag, type) => (tag, type.lean))

/-- `type T = A | B`, a union of interfaces with a tag field. Each constructor
holds the member's structure. In JS and in the interpreter a value is still
the object, which has the tag. -/
def translateUnion (s : Span) (exported : Bool) (name : String) (members : List StructInfo) :
    TM IR.Decl := do
  match tagFieldOf members with
  | none =>
    reject s ("a union of interfaces needs a tag: a field that each of them has, " ++
      "with a different string literal type, such as kind: 'circle'")
  | some (field, tags) =>
    declareUnion s exported name (some field) (tags.zip (members.map (.struct ·.ref [])))

/-- `type T = string | bigint`, a union of primitive types. Each constructor
holds a value of its type, and its tag is what `typeof` gives for that value,
so `typeof x === 'string'` tests it. In JS and in the interpreter a value is
still the primitive value. -/
def translatePrimitiveUnion (s : Span) (exported : Bool) (name : String) (members : List String) :
    TM IR.Decl := do
  if members.contains "bigint" then requireFeature s .bigint
  declareUnion s exported name none (members.filterMap fun k => (primitiveType? k).map (k, ·))

/-- `t` is a union of names only, such as `A | B`, which a type alias declares
as a union of interfaces. -/
def isNameUnion : TypeExpr → Bool
  | .union _ members => members.all fun
    | .ref _ _ [] | .object _ _ => true
    | _ => false
  | _ => false

/-- The key and value types of a fixed-key Record. String-keyed records use
the ordinary alias path because their runtime type needs no declaration. -/
def recordArgs : TypeExpr → Option (TypeExpr × TypeExpr)
  | .ref _ "Record" [.keyword _ "string", _]
    | .ref _ "Readonly" [.ref _ "Record" [.keyword _ "string", _]] => none
  | .ref _ "Record" [k, v] | .ref _ "Readonly" [.ref _ "Record" [k, v]] => some (k, v)
  | _ => none

/-- `type T = Record<K, V>`, where `K` is a literal union of strings that the
file declares or imports. A value of the type has a property for each string
of `K`, so the output declares a structure with one field of type `V` for
each, in the order of `K`. An object literal must set every key in that
order, as for an interface. `r[k]` reads the field that `k` names. -/
def translateRecord (exported : Bool) (name : String) (key value : TypeExpr) :
    TM IR.Decl := do
  let keyType ← isolated (translateType key)
  let ctx ← get
  let info ← orReject (match keyType with
      | .enum ref => ctx.enums.find? (·.ref == ref)
      | _ => none) key.span
    (if keyType == .string then
      "Record<string, V> is not supported yet: dynamic string lookup needs a certificate condition for inherited Object.prototype properties; naming the Record does not remove this requirement"
    else
      "the keys of a Record must be a literal union of strings that this file declares or imports, such as type K = 'a' | 'b'")
  let type ← isolated (translateType value)
  if let some m := info.members.find? leanReserved.contains then
    reject key.span s!"name '{m}' is reserved in Lean, so it cannot name a field of the Record"
  if let some m := info.members.find? IR.structureNames.contains then
    reject key.span (structureNameRefusal m)
  let fields := info.members.map fun m => (m, type)
  modify fun c =>
    { c with structs := c.structs ++ [{ file := c.file, name, exported, fields, key := some info.ref }] }
  return .struct name [] (fields.map fun (field, type) => (field, type.lean))

/-- `type T = U`. The translator writes the type of `U` wherever the source
names `T`, so a type alias changes no code. The output declares it as an
`abbrev`, for the claims about the code to use. An alias must come before its
uses, as an interface must. -/
def translateAlias (s : Span) (exported : Bool) (name : String) (typeParams : List String) (type : TypeExpr) :
    TM IR.Decl := do
  let name ← checkName s name
  declareTopLevel s name
  -- A union, or a Record, becomes a type of its own, which takes no type
  -- parameters.
  if !typeParams.isEmpty && ((stringLiterals type).isSome || (primitiveMembers type).isSome ||
      isNameUnion type || (recordArgs type).isSome) then
    reject s "a union of string literals, primitive types or interfaces, or a Record, may not have type parameters"
  if let some members := stringLiterals type then
    return ← translateEnum s exported name members
  if let some members := unionMembers (← get) type then
    return ← translateUnion s exported name members
  if let some members := primitiveMembers type then
    return ← translatePrimitiveUnion s exported name members
  if let some (key, value) := recordArgs type then
    return ← translateRecord exported name key value
  checkTypeParams s (fun _ => true) [] typeParams
  modify fun c => { c with typeParams }
  let ty ← isolated (translateType type)
  modify fun c => { c with
    typeParams := [], aliases := c.aliases ++ [{ file := c.file, name, exported, typeParams, type := ty }] }
  return .alias name typeParams ty.lean

/-- Why a function that returns `void` is not a map borrow, at the place
that stops it. Only a map borrow may return `void`, so without this the
error would name `void` as the unsupported type. -/
def borrowRefusal (typeParams : List String) (params : List Param) (ret : TypeExpr) (body : Stmt) :
    Option (Span × String) :=
  let is := mapParamIndices params
  let ps := paramNamesAt params is
  let pre := "a function that returns void must be a map borrow, which changes its Map parameters: "
  if !typeParams.isEmpty then some (ret.span, pre ++ "a generic function cannot be one")
  else if is.isEmpty then some (ret.span, pre ++ "this function has no parameter of type Map")
  else match params.find? (·.optional) with
  | some p => some (p.span, pre ++ "a map borrow may not have optional parameters")
  | none =>
    match body.borrowSplit (some ret) with
    | none => some (body.span, pre ++ "the body must be a block")
    | some (ss, _) =>
      match ss.find? (fun s => !s.borrowTop ps false) with
      | some s => some (s.span, pre ++ "a map borrow may hold only set, delete and throw statements, \
          calls that pass its maps on, const declarations, if statements, switch statements whose \
          clauses end in break or return, for…of loops over a variable and early returns, and its expressions may only read values, with get, has, \
          fields and operators, and call no other function")
      | none =>
        match ps.find? (fun p => !ss.any fun s => (s.borrowView.borrowTargets ps).contains p) with
        | some p => some (ret.span, pre ++ s!"the map parameter '{p}' is never changed")
        | none => none

/-- The type of a parameter `f: (x: A, y: B) => R` that holds a function
value, which the output writes as `A → B → R`. Each parameter and the
result have a type of their own, which is not a function type. -/
def functionParamType (span : Span) (params : List TypeParam) (result : TypeExpr) : TM Ty := do
  if let .keyword _ "void" := result then
    reject span "a function type must give a value; a void result is not supported"
  let ps ← params.mapM fun (.param _ t) => do
    let p ← translateType t
    -- The output types the function as pure. A function that receives an
    -- object, such as an array, a map, a set or an interface value, could
    -- change it, and the caller would see the change in JavaScript but not
    -- in Lean. So each parameter must hold a plain value for now.
    if p.holdsObject then
      reject t.span "a parameter of a function type may not hold an object, such as an array, a map, a set or an interface value, because the function could change it; steps 33 and 35 of the plan decide when it may"
    return p
  let ty := Ty.fn ps (← translateType result)
  if ty.isGeneric then reject span "a function type may not name a type parameter yet"
  return ty

/-- The type of a parameter of type `type`, after parameters of the types
`before`: `T`, or the optional `T` of `x?: T`, which is `undefined` when a
call leaves it out. TypeScript lets no required parameter follow an optional
one. A nullable payload retains an inner option, so an omitted argument
differs from a null argument. -/
def paramType (span : Span) (optional : Bool) (type : TypeExpr) (before : List Ty) : TM Ty := do
  -- A parameter of a function type holds a function value. It may not be
  -- optional, because the output would need an `Option` of a function.
  if let .function s params result := type then
    if optional then reject s "an optional parameter of a function type is not supported"
    if before.any (· matches .optional _) then
      reject span "a required parameter may not follow an optional one"
    return ← functionParamType s params result
  let ty ← translateType type
  if !optional then
    if before.any (· matches .optional _) then
      reject span "a required parameter may not follow an optional one"
    return ty
  if ty == .null then reject span "an optional parameter of only null is not supported"
  return .optional ty.unoptional

def functionReturnType (borrow : Option (List Nat)) (value : Option Ty) (types : List Ty) (s : Span)
    (rt : TypeExpr) (env : Env) (params : List Param) (body : Stmt) : TM Ty :=
  match borrow, value with
  | some [i], none => orReject types[i]? s "the borrowed parameter has no type"
  | some is, none => do
    let tys ← orReject (is.mapM (types[·]?)) s "the borrowed parameter has no type"
    return .tuple tys
  | some is, some v => do
    let tys ← orReject (is.mapM (types[·]?)) s "the borrowed parameter has no type"
    return .tuple (v :: tys)
  | none, _ => isolated do
    -- Only a map borrow may return `void`, so say why this function is not
    -- one, rather than that `void` is not a type.
    if let .keyword _ "void" := rt then
      if let some (sp, why) := borrowRefusal (← get).typeParams params rt body then
        reject sp why
    translateReturnType env params rt body

/-- A borrowing function must keep the borrow that the module gives it and
return its value and its changed maps on normal completion. No other call
may run it, so the spec refuses any other call of it (`owns` is false), as
it does for a function that changes a parameter. -/
def checkBorrowResult (s : Span) (borrow : Option (List Nat)) (result : Option String) (name : String)
    (borrows : List (String × List Nat)) (params : Option (List String)) (out : IR.Body) (owns : Bool) :
    TM Unit :=
  match borrow, params with
  | some indices, some params => do
    unless borrows.lookup name == some indices && out.returnedState == some (result.toList ++ params) &&
        !owns do
      reject s "a map borrow must return its changed parameters on normal completion"
  | some _, none => reject s "the borrowed parameter is missing"
  -- A function that does not borrow returns through `return`, never with a
  -- state, so that no call can mistake it for a borrow.
  | none, _ =>
    unless out.returnedState.isNone do
      reject s "a function that does not borrow a map must end with a return"

/-- The type of the value that a borrowing function returns besides its
maps, if it returns one. -/
def borrowValueType (borrow : Option (List Nat)) (rt : TypeExpr) : TM (Option Ty) :=
  match borrow, rt with
  | some _, .keyword _ "void" => pure none
  | some _, rt => some <$> isolated (translateType rt)
  | none, _ => pure none

/-- A borrowing function that returns a value assigns it to a variable of
its own, which ends up in the state that it returns. -/
def borrowResultLocal (s : Span) (env : Env) (value : Option Ty) (body : Stmt) : TM (Env × Option String) :=
  match value with
  | none => pure (env, none)
  | some v => do
    let some r := body.borrowResult? | reject s "invalid map borrow"
    if env.has r then reject s "invalid map borrow"
    pure (env.add { name := r, binding := .«let», type := v }, some r)

def borrowLocals (locals : List Local) (params : Option (List String)) : List Local :=
  locals.map fun l => if (params.map (·.contains l.name)).getD false then { l with binding := .map } else l

/-- The file and the name that an import of `m`, the module of `file`, binds
as `name` names: the first value import of that binding, as
`Eval.resolveConstant` finds it. -/
def importOf (file : String) (m : Module) (name : String) : Option (String × String) :=
  m.decls.findSome? fun
    | .import _ names source =>
      (names.find? fun n => !n.typeOnly && n.binding == name).bind fun n =>
        (Eval.resolvePath file source).map (·, n.name)
    | _ => none

/-- The declaration that a read of the module constant `name` of `m` names,
as the interfaces `ifaces` offer the constants of other files: its own
constant, or else the constant of the file that it imports `name` from. -/
def moduleConstantRef (ifaces : List (String × ModuleExports)) (file : String) (m : Module)
    (name : String) : Option DeclRef :=
  if (Eval.constantOf m name).isSome then some ⟨file, name⟩
  else (importOf file m name).bind fun (target, other) =>
    (ifaces.lookup target).bind fun i => i.constantOrigin? other

/-- The names that a module constant of `m` can have: its own `const`
declarations and the names that its imports bind. -/
def constantCandidates (m : Module) : List String :=
  m.decls.flatMap fun
    | .import _ names _ => names.map (·.binding)
    | d => Eval.declNames d

/-- The output `l` of an arrow function is what `fnValueCore` gives for one of
the arrow functions in `ctx.fnValueScopes`, in the scope of the function
`env` with only the locals that it copies. -/
def fnValueAgain (ctx : Ctx) (env : Env) (l : IR.FnLam) : Bool :=
  ctx.fnValueScopes.any fun r =>
    decide (r.body = l.body) && l.file == env.file && l.params == r.params.map (·.name) &&
      r.params.all (·.pattern.isNone) && r.types.length == r.params.length &&
      l.names.length == r.params.length && l.captures == r.locals.map (·.name) &&
      match fnValueCore (translateExpr r.fuel) (fnValueEnv env r.locals) r.types r.result r.params r.body ctx with
      | .ok (names, code) _ =>
        names == (List.range l.names.length).zip l.names && decide (code = l.code)
      | .error .. => false

/-- Check that the output of each arrow function in `out`, the body of a
function with the scope `env`, is what the translator gives for its source
again. The IR evaluator runs that output when the program calls the
function value (`IR.findLam`), so `program_sound` needs to know where it
came from. -/
def checkFnValues (s : Span) (env : Env) (out : IR.Body) : TM Unit := do
  let ctx ← get
  unless (out.collectOps IR.lamOf).all (fnValueAgain ctx env) do
    reject s "the translator does not give the same output for a function value twice"

/-- The body of a function, translated, with the check of its function
values (`checkFnValues`). -/
def checkedStatements (s : Span) (fuel : Nat) (env : Env) (tail : Tail) (ss : List Stmt) : TM IR.Body := do
  let out ← translateStatements fuel env tail ss
  checkFnValues s env out
  pure out

/-- The constants `constants` of a function's scope are exactly the module
constants of `m`, each with the declaration that it names, and none of them
hides a global or a string enum of `enums`. The file that an import of a
constant names is a translated file. Each valid program passes; the check
states the fact where the proof of `program_sound` needs it. -/
def constantsAgree (ifaces : List (String × ModuleExports)) (file : String) (m : Module)
    (constants : List ConstantInfo) (enums : List EnumValue) : Bool :=
  (constants.map (·.name) ++ constantCandidates m).all fun name =>
    moduleConstantRef ifaces file m name == (constants.find? (·.name == name)).map ConstantInfo.ref &&
    (importOf file m name).all (fun (t, _) => (ifaces.lookup t).isSome) &&
    ((constants.find? (·.name == name)).isNone ||
      !isGlobalName name && !enums.any (·.name == name))

def translateFunction (m : Module) (thr : String → Bool) (cls : String → Option (Option ErrorCtor))
    (guards : List (String × Eval.GuardTest))
    (classes : List ClassInfo) (s : Span) (exported : Bool) (name : String) (typeParams : List String)
    (params : List Param) (returnType : Option TypeExpr) (body : Stmt) : TM IR.Decl := do
  let some returnType := returnType
    | reject s "functions must be named, typed and synchronous"
  -- Each call that can throw moves out of its statement into a `const` of
  -- its own, as the model runs the body (`Eval.Stmt.hoisted`). So the body
  -- translated here is the body the model runs, and a call of a function
  -- that can throw meets the translator only as the whole value of a
  -- declaration or a `return`, or in a place that JS may not evaluate.
  let sourceBody := body
  let body := Eval.preparedBody thr cls guards params (some returnType) body
  let constants := (← get).constants
  if Eval.moduleTDZ (fun name => constants.any (·.name == name)) body then
    reject s "a local binding hides a module constant before the local is initialized"
  let ctx ← get
  unless constantsAgree ctx.fileExports ctx.file m ctx.constants ctx.enumValues do
    reject s "a module constant does not name the declaration that the program binds it to"
  let name ← checkName s name
  declareTopLevel s name
  checkTypeParams s (fun v => params.any fun p => (p.type.map (typeNames v)).getD false) [] typeParams
  modify fun c => { c with typeParams }
  -- The scope of the body, and the parameters in Lean and as types.
  let ctx ← get
  let start : Env :=
    { functions := ctx.functions, constants := ctx.constants,
      unions := ctx.knownUnions, enums := ctx.enumValues, classes, file := ctx.file }
  let (env, leanParams, types) ← isolated <| params.foldlM
    (init := (start, ([] : List (String × IR.Ty)), ([] : List Ty)))
    fun (env, leanParams, types) p => do
      let type ← orReject p.type p.span "parameters must be plain, typed identifiers"
      let paramName ← checkLocalName p.span p.name
      if env.has paramName then reject p.span s!"'{paramName}' is declared twice"
      let ty ← paramType p.span p.optional type types
      pure (env.add { name := paramName, binding := .param, type := ty },
        leanParams ++ [(paramName, ty.lean)], types ++ [ty])
  let borrow := if typeParams.isEmpty then borrowCandidate? params (some returnType) sourceBody else none
  -- A borrowing function that returns a value returns it first, and then
  -- its maps.
  let borrowValue ← borrowValueType borrow returnType
  let ret ← functionReturnType borrow borrowValue types s returnType env params sourceBody
  let throws := stmtsThrow ctx.functions (blockStatements body)
  modify fun c => { c with currentFunction := name, returnType := ret, throws }
  -- The body may call the function itself. Lean must see that the calls
  -- end, so each must pass a part of one parameter, the same one in every
  -- call.
  let self : FnInfo :=
    { file := ctx.file, name, exported, typeParams, params := types, ret, throws, hoists := thr name, borrow,
      borrowValue }
  let borrowedNames := borrow.bind fun is => is.mapM fun i => (params[i]?).map (·.name)
  let locals := borrowLocals env.locals borrowedNames
  let env : Env := { env with locals }
  -- A borrowing function that returns a value assigns it to a variable of
  -- its own, which ends up in the state that it returns.
  let (env, result) ← borrowResultLocal s env borrowValue body
  let tail := match borrowedNames with
    | some ns => Tail.state (result.toList ++ ns)
    | none => .ret
  let out ← isolated (checkedStatements s (← fuelLimit) { env with functions := env.functions ++ [self] } tail
    (blockStatements body))
  checkBorrowResult s borrow result name ctx.borrows borrowedNames out
    (Stmt.ownsChangesBorrow ctx.borrows (params.map (·.name)) body)
  if out.calls self.ref && (out.decreasingParam? self.ref leanParams).isNone then
    reject s ("a function may call itself only on a part of one of its parameters, the same one in " ++
      "every call: a field of it, a value that a test narrows it to, or an element of an array in it")
  -- The spec gives no value for a function that fails this test, because its
  -- model of a collection as a value would not be the JS meaning.
  if borrow.isNone && !Stmt.ownsChangesBorrow ctx.borrows (params.map (·.name)) body then
    reject s ("a function may change only an array, a map or a set that it makes in a const, under a " ++
      "name that no other variable of it has, and may hand it on only in its return value")
  -- The spec runs a renamed body when a call of a local function would
  -- find a name in another scope than the function's, or a function value
  -- reads a name before its declaration (`Lexical.scopedFn`). A function
  -- value copies the variables it reads, which is exact only when the
  -- function never assigns them (`Lexical.unstable`).
  if Lexical.hazard (params.map (·.name)) body then
    reject s (if Lexical.unstable (params.map (·.name)) body then
        "a function value reads a variable that this function assigns; declare it with const"
      else "a call of a local function would find a name in another scope than the function's, or a function value reads a variable before its declaration")
  modify fun c => { c with typeParams := [], throws := false, functions := c.functions ++ [self] }
  return .function name leanParams (leanResult ctx.errorType throws ret) out

/-! ### The number model -/

mutual

def typeUsesNumber : TypeExpr → Bool
  | .keyword _ name => name == "number"
  | .literal _ (.number _) => true
  | .ref _ name args => isNumberName name || typesUseNumber args
  | .array _ e | .indexed _ e _ | .paren _ e => typeUsesNumber e
  | .union _ members | .tuple _ _ members => typesUseNumber members
  | .object _ fields => typeFieldsUseNumber fields
  | _ => false

def typesUseNumber : List TypeExpr → Bool
  | [] => false
  | t :: ts => typeUsesNumber t || typesUseNumber ts

def typeFieldsUseNumber : List TypeField → Bool
  | [] => false
  | .field _ _ _ _ type :: fields => typeUsesNumber type || typeFieldsUseNumber fields

end

def keyUsesNumber : PropKey → Bool
  | .ident name => isNumberName name
  | .number _ => true
  | .string _ => false

mutual

def exprUsesNumber : Expr → Bool
  | .this _ => false
  | .ident _ name => isNumberName name
  | .number .. => true
  -- `xs.length`, `s.length`, `s.indexOf(p)` and `xs.findIndex(…)` give a
  -- number, and so does `m.size`. The source does not say whether `xs` is an
  -- array, `s` a string or `m` a map, so a field with one of these names
  -- makes the file generic too, which costs nothing.
  | .member _ obj name | .optMember _ obj name =>
    isNumberName name || name == "length" || name == "indexOf" || name == "findIndex" ||
      name == "size" || exprUsesNumber obj
  | .object _ props => propsUseNumber props
  | .array _ es => exprsUseNumber es
  | .call _ f args => exprUsesNumber f || exprsUseNumber args
  | .paren _ e | .unary _ _ e | .prefix _ _ e | .postfix _ _ e => exprUsesNumber e
  | .asConst _ e | .spread _ e => exprUsesNumber e
  | .satisfies _ e t => exprUsesNumber e || typeUsesNumber t
  -- The index of a tuple, `t[0]`, is a position in the output, not a number.
  | .index _ a (.number ..) | .optIndex _ a (.number ..) => exprUsesNumber a
  | .index _ a b | .optIndex _ a b | .binary _ _ a b | .assign _ _ a b =>
    exprUsesNumber a || exprUsesNumber b
  | .cond _ a b c => exprUsesNumber a || exprUsesNumber b || exprUsesNumber c
  -- `new Map<bigint, number>()` names `number` only in its type arguments.
  | .new _ callee typeArgs args => isNumberName callee || typesUseNumber typeArgs || exprsUseNumber args
  -- The index that `map` passes to a second parameter is a number.
  | .arrow _ _ ps body =>
    ps.length ≥ 2 ||
    ps.any (fun p => isNumberName p.name || (p.type.map typeUsesNumber).getD false) ||
      exprUsesNumber body
  -- The translator refuses a body in braces, so the answer only adds an import.
  | .arrowBlock .. => true
  | .regexp .. | .bigint .. | .string .. | .bool .. | .null .. => false

def exprsUseNumber : List Expr → Bool
  | [] => false
  | e :: es => exprUsesNumber e || exprsUseNumber es

def propsUseNumber : List Property → Bool
  | [] => false
  | .shorthand _ name :: ps => isNumberName name || propsUseNumber ps
  | .keyValue _ key value :: ps => (keyUsesNumber key || exprUsesNumber value) || propsUseNumber ps
  | .spread _ value :: ps => exprUsesNumber value || propsUseNumber ps

end

def varUsesNumber (d : VarDecl) : Bool :=
  isNumberName d.name || (d.type.map typeUsesNumber).getD false ||
    (d.init.map exprUsesNumber).getD false

mutual

def stmtUsesNumber : Stmt → Bool
  | .tryCatch _ b n h => isNumberName n || stmtUsesNumber b || stmtUsesNumber h
  | .varDecl _ d => varUsesNumber d
  | .destructure _ _ p type init =>
    p.names.any isNumberName || (type.map typeUsesNumber).getD false || exprUsesNumber init
  | .objectDestructure _ _ p type init =>
    p.objectBindingNames.any isNumberName || (type.map typeUsesNumber).getD false || exprUsesNumber init
  | .exprStmt _ e => exprUsesNumber e
  | .returnStmt _ v => (v.map exprUsesNumber).getD false
  | .throwStmt _ e => exprUsesNumber e
  | .ifStmt _ test t (some e) => exprUsesNumber test || stmtUsesNumber t || stmtUsesNumber e
  | .ifStmt _ test t none => exprUsesNumber test || stmtUsesNumber t
  | .forOfStmt _ _ name iterable body =>
    isNumberName name || exprUsesNumber iterable || stmtUsesNumber body
  | .forOfPattern _ _ p iterable body =>
    p.names.any isNumberName || exprUsesNumber iterable || stmtUsesNumber body
  | .forStmt _ init test update body =>
    (init.map varUsesNumber).getD false || (test.map exprUsesNumber).getD false ||
      (update.map exprUsesNumber).getD false || stmtUsesNumber body
  | .whileStmt _ test body => exprUsesNumber test || stmtUsesNumber body
  | .block _ body => stmtsUseNumber body
  -- The output lifts a local function out, and it needs `N` as the
  -- function around it does.
  | .funDecl _ name _ params ret body =>
    isNumberName name || params.any (fun p => isNumberName p.name || (p.type.map typeUsesNumber).getD false) ||
      (ret.map typeUsesNumber).getD false || stmtUsesNumber body
  | _ => false

def stmtsUseNumber : List Stmt → Bool
  | [] => false
  | s :: rest => stmtUsesNumber s || stmtsUseNumber rest

end

/-- The file uses the number model: a `number` type, a number literal, the
name `Number`, `NaN` or `Infinity`, or a read of `length` or `indexOf`
anywhere. A file can use `Number.isNaN(NaN)` or `a.length === b.length` with
no `number` keyword, and it still needs `N`. -/
def moduleUsesNumber (m : Module) : Bool :=
  m.decls.any fun
    -- An import of one of these names is refused, so an import adds nothing.
    -- An export list names declarations that the other cases see.
    | .import .. | .exports .. => false
    | .function _ _ name _ params ret body =>
      isNumberName name ||
        params.any (fun p => isNumberName p.name || (p.type.map typeUsesNumber).getD false) ||
        (ret.map typeUsesNumber).getD false || stmtUsesNumber body
    | .interface _ _ name _ fields =>
      isNumberName name || fields.any fun f => isNumberName f.name || typeUsesNumber f.type
    | .typeAlias _ _ name _ type => isNumberName name || typeUsesNumber type
    | .enum _ _ name _ => isNumberName name
    | .classDecl _ => true
    | .errorClass _ _ name ctor =>
      isNumberName name || ctor.any fun (ps, m, _) =>
        ps.any (fun p => isNumberName p.param.name || (p.param.type.map typeUsesNumber).getD false) ||
          exprUsesNumber m
    | .exportedVar _ d => varUsesNumber d
    | .stmt st => stmtUsesNumber st

/-! ### The module -/

/-- Declare the name that `n` binds. A constant of `iface` is in `constants`
already outside the first pass, so that entry does not count here. -/
def declareImported (iface : ModuleExports) (n : ImportName) : TM Unit := do
  let ctx ← get
  let constant := if n.typeOnly then none else iface.constant? n.name
  if !ctx.preparingConstants && constant.isSome then
    isolated do
      modify fun c => { c with constants := c.constants.filter fun k =>
        !(k.name == n.binding && constant.any (·.ref == k.ref)) }
      declareTopLevel n.span n.binding
  else
    declareTopLevel n.span n.binding

/-- Import the constant `constant` as the name that `n` binds. The first pass
adds it; outside it, `constants` holds it already. -/
def importConstant (n : ImportName) (constant : ConstantInfo) : TM Unit :=
  modify fun c => { c with
    constants :=
      if c.constants.any (fun k => k.name == n.binding && k.ref == constant.ref) then c.constants
      else c.constants ++ [{ constant.rename n.binding with exported := false }]
    importedConstants := c.importedConstants ++ [n.binding] }

/-- One name of an import from `source`, whose exports are `exports`. -/
def importName (source : String) (exports : ModuleExports) (n : ImportName) : TM Unit := do
  declareImported exports n
  if n.typeOnly && n.alias.isSome then
    reject n.span "renaming a type with 'as' is not supported; import it under its own name"
  if n.typeOnly then
    match exports.resolve .type n.name with
    | some (.alias info) =>
      modify fun c => { c with aliases := c.aliases ++ [{ info with exported := false }] }
    | some (.enum info) =>
      modify fun c => { c with enums := c.enums ++ [{ info with exported := false }] }
    | some (.union info) =>
      modify fun c => { c with unions := c.unions ++ [{ info with exported := false }] }
    | some (.interface info) =>
      modify fun c => { c with structs := c.structs ++ [{ info with exported := false }] }
    -- An error class means a value and a type, but code may use only its
    -- value, in `throw new C(…)`. No annotation may name it.
    | some (.errorClass _) =>
      reject n.span s!"'{n.name}' is an error class, which no annotation may name; import it without 'type' to throw it"
    | _ => reject n.span s!"'{source}' exports no interface or type named '{n.name}'"
  else
    match exports.resolve .value n.name with
    | some (.constant constant) => importConstant n constant
    | found =>
    if (exports.resolve .type n.name).any (· matches .interface _) then
      reject n.span s!"'{n.name}' is an interface; import it with 'type {n.name}'"
    match found with
    -- A string enum is a value too: its object, whose members code reads.
    | some (.enum info) =>
      modify fun c => { c with
        enums := c.enums ++ [{ info.rename n.binding with exported := false }],
        enumValues := c.enumValues ++ [{ name := n.binding, ref := info.ref, members := info.named.getD [] }] }
    -- An error class: when the code names it, `translateDecls` recorded it
    -- in `importedClasses`, under the name that the import binds, so the
    -- file's `Thrown` has a case for its origin.
    | some (.errorClass _) => do
      modify fun c => { c with importedConstants := c.importedConstants ++ [n.binding] }
    | found =>
    if (exports.resolve .type n.name).isSome then
      reject n.span s!"'{n.name}' is a type; import it with 'type {n.name}'"
    match found with
    | some (.function fn) =>
      modify fun c => { c with functions := c.functions ++ [{ fn.rename n.binding with exported := false }] }
    | _ => reject n.span s!"'{source}' exports no function named '{n.name}'"

/-- `import { a, type B } from "./x.ts"`. Each name becomes a function, a
string enum or a type of the file, as the file it names exports it. That file
must be translated first. -/
def translateImport (s : Span) (names : List ImportName) (source : String) : TM Unit := do
  let ctx ← get
  let target ← orReject (Eval.resolvePath ctx.file source) s
    s!"'{source}' is not a relative path to a .ts file, such as './x.ts'"
  let iface ← orReject (ctx.fileExports.lookup target) s
    (s!"'{source}' is not a translated file of the project: an import needs a tolean.json " ++
      "project, and the file it imports from must be among its sources and translate")
  if ctx.target.year < iface.target.year then
    reject s (s!"'{source}' is translated for {iface.target.name}, which is newer than this " ++
      s!"file's {ctx.target.name}")
  names.forM (importName source iface)

/-- The file's own declarations, as a table in the order of `exportEntries`:
what an export list without `from` may name. -/
def Ctx.ownDeclarations (c : Ctx) : List Declaration :=
  exportEntries (c.constants.filter (·.file == c.file)) (c.functions.filter (·.file == c.file))
    (c.structs.filter (·.file == c.file)) (c.aliases.filter (·.file == c.file))
    (c.enums.filter (·.file == c.file)) (c.unions.filter (·.file == c.file))
    (c.errorClasses.filter (·.file == c.file))

/-- Whether the own type `kind` is exported, or none when `kind` is not a
type. -/
def DeclarationKind.typeExported? : DeclarationKind → Option Bool
  | .interface info => some info.exported
  | .alias info => some info.exported
  | .enum info => some info.exported
  | .union info => some info.exported
  | _ => none

/-- Why the export list `names` is wrong in `c`, if it is. Each name must be
a function, an error class, or with `type` an interface or a type, that the
file declares before the list and does not export already. The file's own
table (`Ctx.ownDeclarations`) says what each name is. Node's type stripping
removes a name with `type`, so a function may not have it, and a type must.
A string enum is also a value, so only `export enum` exports it. -/
def exportsError? (c : Ctx) (names : List ImportName) : Option (Span × String) :=
  names.findSome? fun n =>
    let own : Option DeclarationKind := (c.ownDeclarations.find? (·.name == n.name)).map (·.kind)
    if let some (.constant constant) := own then
      if n.typeOnly then some (n.span, s!"'{n.name}' is a constant; export it without 'type'")
      else if n.binding == n.name && constant.exported then
        some (n.span, s!"'{n.name}' is exported already")
      else none
    else
    -- `export { f as g }` exports the function `f` as `g` too, even when `f`
    -- is exported already.
    if n.binding != n.name then
      if n.typeOnly || !(own matches some (.function _)) then
        some (n.span, s!"only a function of this file may be renamed with 'as' in an export list, and '{n.name}' is not one")
      else none
    else if let some (.enum e) := own then
      if e.named.isSome then
        some (n.span, s!"'{n.name}' is a string enum; export it with 'export enum {n.name}'")
      else if n.typeOnly then
        if e.exported then some (n.span, s!"'{n.name}' is exported already") else none
      else some (n.span, s!"'{n.name}' is a type; export it with 'type {n.name}'")
    else
      let ownType := own.bind (·.typeExported?)
      if n.typeOnly then
        match ownType with
        | some true => some (n.span, s!"'{n.name}' is exported already")
        | some false => none
        | none => some (n.span, s!"this file declares no interface or type named '{n.name}' before this export list")
      else
        match own, ownType with
        | some (.function f), _ => if f.exported then some (n.span, s!"'{n.name}' is exported already") else none
        -- An error class is a value as well as a type, so an export list
        -- names it without `type`, as it names a function.
        | some (.errorClass k), _ =>
          if k.exported then some (n.span, s!"'{n.name}' is exported already") else none
        | _, some _ => some (n.span, s!"'{n.name}' is a type; export it with 'type {n.name}'")
        | _, none =>
          some (n.span, s!"this file declares no function named '{n.name}' before this export list")

/-- Check a re-export against the translated source module. A name without
`type` must be a function or a string enum that the source module exports,
directly or through its own re-exports. A name with `type` must be an
interface or a type alias. -/
def reexportsError? (c : Ctx) (s : Span) (names : List ImportName) (source : String) :
    Option (Span × String) :=
  match Eval.resolvePath c.file source with
  | none => some (s, s!"'{source}' is not a relative path to a .ts file, such as './x.ts'")
  | some target =>
    match c.fileExports.lookup target with
    | none => some (s, s!"'{source}' is not a translated file of the project")
    | some iface =>
      if c.target.year < iface.target.year then
        some (s, s!"'{source}' is translated for a newer edition than this file")
      else names.findSome? fun n =>
        if n.typeOnly && n.alias.isSome then
          some (n.span, "renaming a type with 'as' is not supported; re-export it under its own name")
        else if !n.typeOnly then
          if (iface.resolve .value n.name).isSome then none
          else if (iface.resolve .type n.name).isSome then
            some (n.span, s!"'{n.name}' is a type; re-export it with 'type {n.name}'")
          else some (n.span, s!"'{source}' exports no function or string enum named '{n.name}'")
        else
          match iface.resolve .type n.name with
          | some (.alias _) | some (.interface _) => none
          | some kind =>
            some (n.span, s!"'{n.name}' is {kind.article} {kind.word}; re-exporting it with 'type' is not supported")
          | none => some (n.span, s!"'{source}' exports no interface or type alias named '{n.name}'")

def exportListError? (c : Ctx) (s : Span) (names : List ImportName) (source : Option String) :
    Option (Span × String) :=
  match source with
  | some path => reexportsError? c s names path
  | none => exportsError? c names

mutual

/-- Prepare only the anonymous subtypes. Ordinary type names still resolve
when their source declaration translates, in its original scope. -/
def prepareInlineType : TypeExpr → TM Unit
  | .object span fields => discard (translateType (.object span fields))
  | .array _ type | .indexed _ type _ | .paren _ type | .predicate _ _ type => prepareInlineType type
  | .ref _ _ types | .union _ types | .tuple _ _ types => prepareInlineTypes types
  | .function _ params result => do prepareInlineParamTypes params; prepareInlineType result
  | .keyword _ _ | .null _ | .literal _ _ => pure ()

def prepareInlineParamTypes : List TypeParam → TM Unit
  | [] => pure ()
  | .param _ type :: params => do prepareInlineType type; prepareInlineParamTypes params

def prepareInlineTypes : List TypeExpr → TM Unit
  | [] => pure ()
  | type :: types => do prepareInlineType type; prepareInlineTypes types

end

def prepareInlineParams (params : List Param) : TM Unit :=
  params.forM fun p => p.type.forM prepareInlineType

mutual

def prepareInlineExpr : Expr → TM Unit
  | .ident _ _ | .number _ _ | .bigint _ _ | .string _ _ | .regexp _ _ _ _
  | .bool _ _ | .null _ | .this _ => pure ()
  | .array _ exprs => prepareInlineExprs exprs
  | .object _ props => prepareInlineProperties props
  | .paren _ expr | .member _ expr _ | .optMember _ expr _ | .unary _ _ expr
  | .prefix _ _ expr | .postfix _ _ expr | .asConst _ expr | .spread _ expr => prepareInlineExpr expr
  | .index _ a b | .optIndex _ a b | .binary _ _ a b | .assign _ _ a b => do
    prepareInlineExpr a; prepareInlineExpr b
  | .call _ callee args => do prepareInlineExpr callee; prepareInlineExprs args
  | .cond _ a b c => do prepareInlineExpr a; prepareInlineExpr b; prepareInlineExpr c
  | .arrow _ _ params body => do prepareInlineParams params; prepareInlineExpr body
  | .arrowBlock _ _ params body => do prepareInlineParams params; prepareInlineStmt body
  | .satisfies _ expr type => do prepareInlineExpr expr; prepareInlineType type
  | .new _ _ types args => do prepareInlineTypes types; prepareInlineExprs args
termination_by expr => sizeOf expr

def prepareInlineExprs : List Expr → TM Unit
  | [] => pure ()
  | expr :: exprs => do prepareInlineExpr expr; prepareInlineExprs exprs
termination_by exprs => sizeOf exprs

def prepareInlineProperties : List Property → TM Unit
  | [] => pure ()
  | .shorthand _ _ :: props => prepareInlineProperties props
  | .keyValue _ _ expr :: props | .spread _ expr :: props => do
    prepareInlineExpr expr; prepareInlineProperties props
termination_by props => sizeOf props

def prepareInlineVar : VarDecl → TM Unit
  | ⟨_, _, type, none⟩ => type.forM prepareInlineType
  | ⟨_, _, type, some expr⟩ => do
    type.forM prepareInlineType
    prepareInlineExpr expr
termination_by decl => sizeOf decl

def prepareInlineStmt : Stmt → TM Unit
  | .tryCatch _ b _ h => do prepareInlineStmt b; prepareInlineStmt h
  | .varDecl _ decl => prepareInlineVar decl
  | .destructure _ _ _ type expr | .objectDestructure _ _ _ type expr =>
    do type.forM prepareInlineType; prepareInlineExpr expr
  | .exprStmt _ expr | .throwStmt _ expr => prepareInlineExpr expr
  | .returnStmt _ none => pure ()
  | .returnStmt _ (some expr) => prepareInlineExpr expr
  | .ifStmt _ test yes no => do
    prepareInlineExpr test
    prepareInlineStmt yes
    match no with
    | none => pure ()
    | some no => prepareInlineStmt no
  | .forOfStmt _ _ _ expr body | .forOfPattern _ _ _ expr body | .whileStmt _ expr body => do
    prepareInlineExpr expr; prepareInlineStmt body
  | .forStmt _ init test update body => do
    match init with
    | none => pure ()
    | some decl => prepareInlineVar decl
    match test with
    | none => pure ()
    | some expr => prepareInlineExpr expr
    match update with
    | none => pure ()
    | some expr => prepareInlineExpr expr
    prepareInlineStmt body
  | .block _ body => prepareInlineStmts body
  | .switchStmt _ expr clauses => do prepareInlineExpr expr; prepareInlineClauses clauses
  | .funDecl _ _ params args ret body => do
    let outer := (← get).typeParams
    modify fun c => { c with typeParams := params ++ outer.filter (!params.contains ·) }
    prepareInlineParams args
    ret.forM prepareInlineType
    prepareInlineStmt body
    modify fun c => { c with typeParams := outer }
  | .breakStmt _ | .continueStmt _ | .empty _ => pure ()
termination_by stmt => sizeOf stmt

def prepareInlineStmts : List Stmt → TM Unit
  | [] => pure ()
  | stmt :: stmts => do prepareInlineStmt stmt; prepareInlineStmts stmts
termination_by stmts => sizeOf stmts

def prepareInlineClauses : List (Option Expr × List Stmt) → TM Unit
  | [] => pure ()
  | (test, body) :: clauses => do
    match test with
    | none => pure ()
    | some expr => prepareInlineExpr expr
    prepareInlineStmts body
    prepareInlineClauses clauses
termination_by clauses => sizeOf clauses

end

def prepareInlineDecl : Decl → TM Unit
  | .classDecl d => reject d.span "ordinary classes must be elaborated before translation"
  | .function _ _ _ params args ret body => do
    modify fun c => { c with typeParams := params }
    prepareInlineParams args
    ret.forM prepareInlineType
    prepareInlineStmt body
  | .interface _ _ _ params fields => do
    modify fun c => { c with typeParams := params }
    fields.forM fun f => prepareInlineType f.type
  | .typeAlias _ _ _ params type => do
    modify fun c => { c with typeParams := params }
    prepareInlineType type
  | .errorClass _ _ _ ctor => ctor.forM fun (params, expr, _) => do
    prepareInlineParams (params.map (·.param))
    prepareInlineExpr expr
  | .exportedVar _ decl => prepareInlineVar decl
  | .stmt stmt => prepareInlineStmt stmt
  | .import _ _ _ | .exports _ _ _ | .enum _ _ _ _ => pure ()

/-- Publish the prepared shapes, but no speculative type scope or other
translator state. The source tree and all runtime bindings stay unchanged. -/
def prepareInline (decl : Decl) : TM Unit := do
  let shapes ← isolated do
    modify fun c => { c with inlineCollecting := true }
    prepareInlineDecl decl
    return (← get).inlineStructs
  modify fun c => { c with inlineStructs := shapes }

/-- No alias can change a value of the type `t`: a primitive, or a
`ReadonlyArray`, a `readonly` tuple, a `ReadonlySet`, a `ReadonlyMap` or a
`Readonly<Record<K, V>>` whose parts are of such types, or an interface or
object type of the module whose fields are all `readonly` and of such
types. Every caller gets the same answer. `fuel` bounds the aliases and
interfaces that it unfolds. The recursion is on `fuel` alone, so that the
kernel can run the check in a certificate. -/
def readonlyType (m : Module) : Nat → TypeExpr → Bool
  | 0, _ => false
  | _, .keyword _ name => ["number", "bigint", "boolean", "string"].contains name
  | _, .null _ | _, .literal .. => true
  | fuel + 1, .paren _ t => readonlyType m fuel t
  | fuel + 1, .union _ ts => ts.all (readonlyType m fuel)
  | fuel + 1, .tuple _ ro ts => ro && ts.all (readonlyType m fuel)
  | fuel + 1, .ref _ "ReadonlyArray" [t] => readonlyType m fuel t
  | fuel + 1, .ref _ "ReadonlySet" [t] => readonlyType m fuel t
  | fuel + 1, .ref _ "ReadonlyMap" [k, v] => readonlyType m fuel k && readonlyType m fuel v
  | fuel + 1, .ref _ "Readonly" [.ref _ "Record" [k, v]] =>
    readonlyType m fuel k && readonlyType m fuel v
  | fuel + 1, .ref _ name [] =>
    m.decls.any fun
      | .interface _ _ n [] fields => n == name && fields.all fun f =>
        f.readonly && !f.optional && readonlyType m fuel f.type
      | .typeAlias _ _ n [] t => n == name && readonlyType m fuel t
      | .enum _ _ n _ => n == name
      | _ => false
  | fuel + 1, .object _ fields => fields.all fun
    | .field _ ro _ optional t => ro && !optional && readonlyType m fuel t
  | _, _ => false


mutual

/-- The declarations that a type names: interfaces, literal unions and
tagged unions. -/
def Ty.declRefs : Ty → List DeclRef
  | .struct r args => r :: Ty.declRefsList args
  | .enum r | .tagged r _ => [r]
  | .nullable t | .optional t | .array t => t.declRefs
  | .tuple ts => Ty.declRefsList ts
  | .map k v => k.declRefs ++ v.declRefs
  | .set t => t.declRefs
  | _ => []

def Ty.declRefsList : List Ty → List DeclRef
  | [] => []
  | t :: ts => t.declRefs ++ Ty.declRefsList ts

end

/-- The type of a parameter of an error class. A field, which is a readonly
parameter, may hold any type that `fieldTy` allows for a field of an
interface, as long as no alias can change it (`readonlyType`),
so that the error holds the argument unchanged. A plain parameter only
serves the message. -/
def errorParamType (s : Span) (field : Bool) (type : TypeExpr) : TM Ty := do
  let ty ← translateType type
  if ty matches .bigint | .number | .boolean | .string | .enum _ then return ty
  unless field do
    reject s ("a plain parameter of an error class must be a bigint, a number, a boolean, a string " ++
      "or a literal union of strings")
  unless fieldTy 16 ty do
    reject s "an error field may not hold a function or a regular expression"
  unless readonlyType ⟨(← get).errorScope⟩ 16 type do
    reject s ("an error field must have a type that no alias can change: a primitive, a literal union, " ++
      "ReadonlyArray, a readonly tuple, ReadonlySet, ReadonlyMap, Readonly<Record<K, V>>, or an " ++
      "interface whose fields are readonly and required, each of these kinds")
  return ty

/-- Translate the types, literal unions and imports before the error class
`name`, so that its parameters can name them. The caller discards the
state that this changes. -/
def errorFieldScope (name : String) : TM Unit := do
  let scope := (← get).errorScope.takeWhile fun
    | .errorClass _ _ n _ => n != name
    | _ => true
  scope.forM fun d => do
    match d with
    | .import s names source => translateImport s names source
    | .interface s exported n typeParams fields => do
      prepareInline d
      discard (translateInterface s exported n typeParams fields)
    | .typeAlias s exported n typeParams type => do
      prepareInline d
      discard (translateAlias s exported n typeParams type)
    | .enum s exported n members => discard (translateStringEnum s exported n members)
    | _ => pure ()

/-- `errorFieldScope`, when a parameter of `ps` has a type that is not a
primitive keyword. -/
def errorFieldScopeFor (name : String) (ps : List CtorParam) : TM Unit := do
  unless ps.all (fun p => p.param.type matches some (.keyword _ _)) do
    errorFieldScope name

/-- The declarations before the error class `name` that the output gives
code: functions and constants. -/
def codeBeforeClass (scope : List Decl) (name : String) : Bool :=
  (scope.takeWhile fun
    | .errorClass _ _ n _ => n != name
    | _ => true).any fun
    | .function .. | .exportedVar .. | .stmt _ => true
    | _ => false

/-- A parameter of the constructor of an error class: its name, its type and
whether it is `readonly`, so a field of the error. -/
def translateCtorParam (p : CtorParam) : TM (String × Ty × Bool) := do
  if p.param.optional then reject p.param.span "a parameter of a constructor may not be optional"
  let type ← orReject p.param.type p.param.span "parameters must be plain, typed identifiers"
  let pname ← checkLocalName p.param.span p.param.name
  -- JS assigns a parameter property after `super(…)` returns, so one named
  -- `message` would replace the message. `Error` owns the others too.
  -- The inherited `__proto__` setter does not create an own field in
  -- downlevel output. This check also covers normalized declared fields.
  if p.readonly && ["message", "name", "stack", "cause", "__proto__"].contains pname then
    reject p.param.span (if pname == "__proto__" then
      "an error field may not be named __proto__, whose assignment does not create an own field"
    else s!"a parameter of an error class may not be named {pname}, which Error owns")
  let ty ← errorParamType p.param.span p.readonly type
  pure (pname, ty, p.readonly)

/-- `Thrown` comes after the types that the fields of the error class `name`
name. A function or constant before the class could not name `Thrown`. -/
def checkErrorFieldPlace (s : Span) (name : String) (params : List (String × Ty × Bool)) : TM Unit := do
  let ctx ← get
  if (params.flatMap fun (_, t, _) => t.declRefs).any (·.file == ctx.file) &&
      codeBeforeClass ctx.errorScope name then
    reject s ("an error class whose fields name a type of this file must come before the file's " ++
      "functions and constants")

/-- The parameters of the constructor of the error class `name`. A parameter
whose type is not a primitive keyword may name a type that the file declares
before the class. -/
def translateCtorParams (s : Span) (name : String) (ps : List CtorParam) :
    TM (List (String × Ty × Bool)) := do
  errorFieldScopeFor name ps
  let params ← ps.mapM translateCtorParam
  checkErrorFieldPlace s name params
  pure params

/-- An error class: its name is taken, its parameters have the types that
`errorParamType` allows, and its message is a string over its parameters. The class is recorded for
the `throw`s of the file. -/
def translateErrorClass (s : Span) (exported : Bool) (name : String) (ctor : Option ErrorCtor) :
    TM ClassInfo := do
  let name ← checkName s name
  if name == "error" then
    reject s "an error class may not be named error, the constructor of Thrown for new Error(message)"
  declareTopLevel s name
  -- The checks of the constructor read the state and change nothing.
  let params ← isolated <| match ctor with
    | none => pure []
    | some (ps, message, _) => do
      -- A parameter whose type is not a primitive keyword may name a type
      -- that the file declares before the class.
      let params ← translateCtorParams s name ps
      if (params.map (·.1)).eraseDups.length != params.length then
        reject s "a parameter of the constructor is declared twice"
      -- The message is a string over the parameters. A `throw` writes it
      -- over the arguments, which `Eval.Stmt.hoisted` has moved to names.
      -- The classes come before the functions of the file, so it may call
      -- none of them.
      unless (Eval.Expr.callNames message).isEmpty do
        reject message.span ("the message of an error class may not call a function; " ++
          "it is an expression over the parameters of the constructor")
      let ctx ← get
      let env : Env := params.foldl (fun env (n, t, _) => env.add { name := n, binding := .param, type := t })
        { functions := ctx.functions, unions := ctx.knownUnions, enums := ctx.enumValues }
      let code ← isolated (translateExpr (← fuelLimit) env (some .string) message)
      unless code.type == .string do reject message.span "the message of an error must be a string"
      pure params
  let info : ClassInfo :=
    { file := (← get).file, name, exported, hasCtor := ctor.isSome, runtimeName := Eval.ctorName ctor, params,
      ctor }
  modify fun c => { c with errorClasses := c.errorClasses ++ [info] }
  return info

/-- The error class that `d` declares, translated, or none for another
declaration. -/
def translateErrorClass? : Decl → TM (Option ClassInfo)
  | .errorClass s exported name ctor => some <$> translateErrorClass s exported name ctor
  | _ => pure none

/-- The error classes of `m`, before its declarations translate. When `m`
declares one, this returns `Thrown`, the inductive of the errors that the
file's functions can throw: `error` holds a `JSError`, and each class has
a constructor with the message and its fields. `placeErrorTypes` puts it
after the last type that a field names and before the functions that use it. -/
def translateErrorTypes (m : Module) : TM (List IR.Decl) := do
  let classes := (← m.decls.mapM translateErrorClass?).filterMap id
  let st ← get
  let imported := st.importedClasses ++ st.liftedClasses
  if classes.isEmpty && imported.isEmpty then return []
  let span := ((m.decls.find? (· matches .errorClass ..)).orElse (fun _ => m.decls.find? (· matches .import ..))
    |>.map (·.span)).getD default
  declareTopLevel span "Thrown"
  -- Two imports of one class, under two names, share its case.
  let cases := (classes ++ imported).map fun k => (k.caseName st.file, k)
  let cases := cases.foldl (fun acc (n, k) => if acc.any (·.1 == n) then acc else acc ++ [(n, k)]) []
  let members := ("error", [("value", IR.Ty.error)]) :: cases.map fun (n, c) =>
    (n, ("message", IR.Ty.string) :: c.fields.map fun (n, t) => (n, t.lean))
  -- A lift for each file whose functions that can throw this file calls. It
  -- maps each case of that file's `Thrown` to the case of this one for the
  -- same class, or a `JSError` to `error` when that file has no `Thrown`.
  let thrown : IR.Ty := .tagged ⟨st.file, "Thrown"⟩
  let lifts := st.liftSources.map fun source =>
    let callee := (st.fileExports.lookup source).filter (·.errorClasses)
    IR.Decl.lift (if callee.isSome then .tagged ⟨source, "Thrown"⟩ else IR.Ty.error) thrown (st.liftOf source)
  return .errors "Thrown" members :: lifts

/-- Whether `d` declares one of the types `names`. -/
def declaresType (names : List String) : IR.Decl → Bool
  | .struct n .. | .alias n .. | .enum n .. | .tagged n .. => names.contains n
  | _ => false

/-- Insert the error types `types` after the last declaration of a type in
`names`, which their fields name, or at the start when there is none. -/
def placeErrorTypes (names : List String) (types : List IR.Decl) : List IR.Decl → List IR.Decl
  | [] => types
  | d :: ds =>
    if ds.any (declaresType names) then d :: placeErrorTypes names types ds
    else if declaresType names d then d :: (types ++ ds)
    else types ++ d :: ds

/-- Why the initializer of a module constant leaves the subset, or none when
it is a constant expression: literals, the constants that `earlier` names,
and operators on them. A call or `new` has no place there, because the
value would depend on when the module runs, as `Date.now()` and
`Math.random()` do. A read of any other name could see a later constant in
its temporal dead zone, or an import cycle. An array or object literal is
allowed only when `literals` says that no alias can change it. -/
def constantInitError (earlier : List String) (literals : Bool) : Expr → Option (Span × String)
  | .ident s name =>
    if earlier.contains name then none
    else some (s, s!"a top-level const initializer may read only literals and the constants declared before it in the same file, and '{name}' is not one")
  | .number .. | .bigint .. | .string .. | .bool .. | .null _ => none
  | .paren _ e | .asConst _ e | .unary _ .neg e | .unary _ .not e => constantInitError earlier literals e
  | .binary s op l r =>
    if op == .coalesce || op == .instanceof then
      some (s, s!"'{op.symbol}' is not supported in a top-level const initializer")
    else (constantInitError earlier literals l).orElse fun _ => constantInitError earlier literals r
  | .cond _ t a b =>
    ((constantInitError earlier literals t).orElse fun _ => constantInitError earlier literals a).orElse
      fun _ => constantInitError earlier literals b
  | .call s .. =>
    some (s, "a top-level const initializer may not call a function, because the value would depend on when the module runs")
  | .new s c _ args =>
    if c == "Map" || c == "Set" then
      if !literals then some (s, readonlyMessage)
      else match args with
        | [] => none
        | [.array _ elems] => constantElemsError earlier elems
        | _ => some (s, s!"a top-level {c} constant must be built from an array literal of its entries, such as new {c}([...])")
    else
      some (s, "a top-level const initializer may not construct an object with new, such as a Date, because the value would depend on when the module runs")
  | .array s elems =>
    if !literals then some (s, readonlyMessage)
    else constantElemsError earlier elems
  | .object s props =>
    if !literals then some (s, readonlyMessage)
    else constantPropsError earlier props
  | e => some (e.span, "a top-level const initializer must be a constant expression of literals, operators and earlier constants")
where
  readonlyMessage : String :=
    "a top-level array, object, map or set constant must have a readonly type, such as ReadonlyArray<T> of an interface with readonly fields, ReadonlyMap<K, V> or Readonly<Record<K, V>>, or an array must end in 'as const', so that no alias can change it"
  constantElemsError (earlier : List String) : List Expr → Option (Span × String)
    | [] => none
    | .spread s _ :: _ => some (s, "a spread is not supported in a top-level const initializer")
    | e :: es => (constantInitError earlier literals e).orElse fun _ => constantElemsError earlier es
  constantPropsError (earlier : List String) : List Property → Option (Span × String)
    | [] => none
    | .shorthand s name :: ps =>
      if earlier.contains name then constantPropsError earlier ps
      else some (s, s!"a top-level const initializer may read only literals and the constants declared before it in the same file, and '{name}' is not one")
    | .keyValue s (.ident key) v :: ps =>
      if key == "__proto__" then some (s, "__proto__ is not supported as a key")
      else (constantInitError earlier literals v).orElse fun _ => constantPropsError earlier ps
    | .keyValue s _ _ :: _ => some (s, "a key of a top-level constant object must be a name")
    | .spread s _ :: _ => some (s, "a spread is not supported in a top-level const initializer")

/-- `e`, inside any parentheses, is a literal that TypeScript lets
`as const` apply to: an array, an object, a string, a number, a bigint or a
boolean. -/
def constOperand (e : Expr) : Bool :=
  match e.stripParens with
  | .number .. | .bigint .. | .string .. | .bool .. | .array .. | .object ..
  | .unary _ .neg (.number ..) | .unary _ .neg (.bigint ..) => true
  | _ => false

/-- `e` evaluates a table itself, rather than as an element of a literal:
a `new Map` or `new Set`, or a constant that `isTable` names, through
parentheses, a conditional or an operator. -/
def buildsTable (isTable : String → Bool) : Expr → Bool
  | .new _ c _ _ => c == "Map" || c == "Set"
  | .ident _ n => isTable n
  | .paren _ e | .unary _ _ e | .asConst _ e => buildsTable isTable e
  | .binary _ _ l r => buildsTable isTable l || buildsTable isTable r
  | .cond _ _ a b => buildsTable isTable a || buildsTable isTable b
  | _ => false

/-- Why a table or an `as const` in the initializer of a module constant
leaves the subset, or none. A table needs a readonly annotation, such as
`ReadonlyMap<K, V>`, because `as const` does not make a table readonly.
TypeScript refuses `as const` on anything but a literal (TS1355). With
`strict`, for a destructuring constant, this refuses every such operand.
Otherwise it refuses an operand that is a table, as `isTable` says for a
constant. Main accepts some other operands of a plain constant, such as
`(BASE + 1) as const`, and this does not change them. -/
def tableInitError (readonlyAnn strict : Bool) (isTable : String → Bool) : Expr → Option (Span × String)
  | .paren _ e | .unary _ _ e => tableInitError readonlyAnn strict isTable e
  | .asConst s e =>
    if constOperand e then tableInitError readonlyAnn strict isTable e
    else if strict || buildsTable isTable e.stripParens then
      some (s, "'as const' applies only to a literal, such as an array, an object, a string or a number, as TypeScript requires")
    else tableInitError readonlyAnn strict isTable e
  | .binary _ _ l r => (tableInitError readonlyAnn strict isTable l).orElse fun _ =>
      tableInitError readonlyAnn strict isTable r
  | .cond _ t a b => ((tableInitError readonlyAnn strict isTable t).orElse fun _ =>
      tableInitError readonlyAnn strict isTable a).orElse fun _ => tableInitError readonlyAnn strict isTable b
  | .new s c _ args =>
    if (c == "Map" || c == "Set") && !readonlyAnn then
      some (s, s!"a top-level {c} constant must have a readonly declared type, such as ReadonlyMap<K, V> or ReadonlySet<T>, because 'as const' does not stop an alias from changing a table")
    else elemsError args
  | .array _ elems => elemsError elems
  | .object _ props => propsError props
  | .spread _ e => tableInitError readonlyAnn strict isTable e
  | _ => none
where
  elemsError : List Expr → Option (Span × String)
    | [] => none
    | e :: es => (tableInitError readonlyAnn strict isTable e).orElse fun _ => elemsError es
  propsError : List Property → Option (Span × String)
    | [] => none
    | .keyValue _ _ v :: ps => (tableInitError readonlyAnn strict isTable v).orElse fun _ => propsError ps
    | .spread _ v :: ps => (tableInitError readonlyAnn strict isTable v).orElse fun _ => propsError ps
    | _ :: ps => propsError ps

/-- `e` constructs a map or a set somewhere, through the forms that a
constant initializer allows. -/
def newTableIn : Expr → Bool
  | .new _ c _ args => c == "Map" || c == "Set" || elemsIn args
  | .paren _ e | .unary _ _ e | .asConst _ e | .spread _ e => newTableIn e
  | .binary _ _ l r => newTableIn l || newTableIn r
  | .cond _ t a b => newTableIn t || newTableIn a || newTableIn b
  | .array _ elems => elemsIn elems
  | .object _ props => propsIn props
  | _ => false
where
  elemsIn : List Expr → Bool
    | [] => false
    | e :: es => newTableIn e || elemsIn es
  propsIn : List Property → Bool
    | [] => false
    | .keyValue _ _ v :: ps => newTableIn v || propsIn ps
    | .spread _ v :: ps => newTableIn v || propsIn ps
    | _ :: ps => propsIn ps

/-- `readonlyType` as main had it, before `ReadonlySet`, `ReadonlyMap` and
`Readonly<Record<K, V>>` counted as readonly types. -/
def mainReadonlyType (m : Module) : Nat → TypeExpr → Bool
  | 0, _ => false
  | _, .keyword _ name => ["number", "bigint", "boolean", "string"].contains name
  | _, .null _ | _, .literal .. => true
  | fuel + 1, .paren _ t => mainReadonlyType m fuel t
  | fuel + 1, .union _ ts => ts.all (mainReadonlyType m fuel)
  | fuel + 1, .tuple _ ro ts => ro && ts.all (mainReadonlyType m fuel)
  | fuel + 1, .ref _ "ReadonlyArray" [t] => mainReadonlyType m fuel t
  | fuel + 1, .ref _ name [] =>
    m.decls.any fun
      | .interface _ _ n [] fields => n == name && fields.all fun f =>
        f.readonly && !f.optional && mainReadonlyType m fuel f.type
      | .typeAlias _ _ n [] t => n == name && mainReadonlyType m fuel t
      | .enum _ _ n _ => n == name
      | _ => false
  | fuel + 1, .object _ fields => fields.all fun
    | .field _ ro _ optional t => ro && !optional && mainReadonlyType m fuel t
  | _, _ => false

/-- The names of the plain module constants among `decls`. -/
def plainConstNames (decls : List Decl) : List String :=
  decls.filterMap fun
    | .exportedVar _ d | .stmt (.varDecl _ d) => if d.kind == .const then some d.name else none
    | _ => none

/-- Main refused the plain constant `d` of `m`, after the constants that
`earlier` names, only because this change counts its declared type as
readonly: the type uses `ReadonlySet`, `ReadonlyMap` or
`Readonly<Record<K, V>>`, and without that
the initializer is not a constant expression. -/
def newReadonlyConst (m : Module) (earlier : List String) (d : VarDecl) : Bool :=
  match d.type, d.init with
  | some t, some init =>
    !(init matches .asConst ..) && readonlyType m 16 t && !mainReadonlyType m 16 t &&
      (constantInitError earlier false init).isSome
  | _, _ => false

/-- `m` uses a form of module constant that main refused, so main refused
the whole module. The forms are a destructuring constant, a constant that
constructs a map or a set, and a constant that is a constant expression
only because its declared type uses `ReadonlySet`, `ReadonlyMap` or
`Readonly<Record<K, V>>`. In such
a module every constant must refuse `as const` on an operand that is not a
literal, as TypeScript does (TS1355), and the readonly check runs. Any
other module keeps main's behavior. -/
def addsConstForms (m : Module) : Bool :=
  (List.range m.decls.length).any fun i => match m.decls[i]? with
    | some (.stmt (.destructure ..)) | some (.stmt (.objectDestructure ..)) => true
    | some (.exportedVar _ d) | some (.stmt (.varDecl _ d)) =>
      d.init.any newTableIn || (d.kind == .const && newReadonlyConst m (plainConstNames (m.decls.take i)) d)
    | _ => false

/-- What the translator knows of the TypeScript type of a module constant
that another constant reads. It is a declared type, a type that `as const`
made readonly all the way down, a type without collections, either of two
types for a conditional, or nothing. Each check below treats nothing as
the worst case, so that a gap in the analysis refuses rather than
accepts. -/
inductive SourceType where
  | ty (t : TypeExpr)
  | deep
  | scalar
  | either (a b : SourceType)
  | unknown

mutual
/-- `t` with each type parameter that `σ` names replaced by its argument. -/
def substType (σ : List (String × TypeExpr)) : TypeExpr → TypeExpr
  | .ref s n [] => (σ.lookup n).getD (.ref s n [])
  | .ref s n args => .ref s n (substTypes σ args)
  | .array s t => .array s (substType σ t)
  | .indexed s t k => .indexed s (substType σ t) k
  | .union s ts => .union s (substTypes σ ts)
  | .paren s t => .paren s (substType σ t)
  | .tuple s ro ts => .tuple s ro (substTypes σ ts)
  | .object s fs => .object s (substFields σ fs)
  | .predicate s x t => .predicate s x (substType σ t)
  | t => t
/-- `substType` on each type of a list. -/
def substTypes (σ : List (String × TypeExpr)) : List TypeExpr → List TypeExpr
  | [] => []
  | t :: ts => substType σ t :: substTypes σ ts
/-- `substType` on the type of each field. -/
def substFields (σ : List (String × TypeExpr)) : List TypeField → List TypeField
  | [] => []
  | .field s ro n o t :: fs => .field s ro n o (substType σ t) :: substFields σ fs
end

/-- The type that the alias `name` of `m` stands for with the type
arguments `args`, if it is one. -/
def aliasOf (m : Module) (name : String) (args : List TypeExpr) : Option TypeExpr :=
  m.decls.findSome? fun
    | .typeAlias _ _ n ps t =>
      if n == name && ps.length == args.length then some (substType (ps.zip args) t) else none
    | _ => none

/-- The fields of the interface `name` of `m` with the type arguments
`args`, if it declares one. -/
def interfaceFields (m : Module) (name : String) (args : List TypeExpr) : Option (List TypeField) :=
  m.decls.findSome? fun
    | .interface _ _ n ps fs => if n == name && ps.length == args.length then
        some (substFields (ps.zip args) (fs.map fun f => .field f.span f.readonly f.name f.optional f.type))
      else none
    | _ => none

/-- `t` without parentheses and type aliases, or none when `fuel` runs
out. -/
def resolveType (m : Module) : Nat → TypeExpr → Option TypeExpr
  | 0, _ => none
  | fuel + 1, t => match t with
    | .paren _ t => resolveType m fuel t
    | .ref _ name args => match aliasOf m name args with
      | some t => resolveType m fuel t
      | none => some t
    | t => some t

/-- The fields of the object type or interface `t`, or none when the
translator cannot see them. -/
def fieldsOf (m : Module) (fuel : Nat) (t : TypeExpr) : Option (List TypeField) :=
  match resolveType m fuel t with
  | some (.object _ fs) => some fs
  | some (.ref _ name args) => interfaceFields m name args
  | _ => none

/-- The type of the field `key` among `fs`. -/
def fieldType (fs : List TypeField) (key : String) : Option TypeExpr :=
  fs.findSome? fun | .field _ _ n _ t => if n == key then some t else none

/-- The type of the field `key` of a value of type `t`. -/
def fieldOf (m : Module) : Nat → SourceType → String → SourceType
  | 0, _, _ => .unknown
  | fuel + 1, t, key => match t with
    | .deep => .deep
    | .scalar | .unknown => .unknown
    | .either a b => .either (fieldOf m fuel a key) (fieldOf m fuel b key)
    | .ty t => match (fieldsOf m fuel t).bind (fieldType · key) with
      | some ft => .ty ft
      | none => .unknown

/-- The type of the element `j` of a value of type `t`, or of any element
when `j` is none. -/
def elemAt (m : Module) : Nat → SourceType → Option Nat → SourceType
  | 0, _, _ => .unknown
  | fuel + 1, t, j => match t with
    | .deep => .deep
    | .scalar | .unknown => .unknown
    | .either a b => .either (elemAt m fuel a j) (elemAt m fuel b j)
    | .ty t => match resolveType m fuel t with
      | some (.tuple _ _ ts) => match j with
        | some j => (ts[j]?.map .ty).getD .unknown
        | none => ts.foldr (fun t acc => .either (.ty t) acc) .scalar
      | some (.array _ t) | some (.ref _ "ReadonlyArray" [t]) | some (.ref _ "Array" [t]) => .ty t
      | _ => .unknown

/-- The type of the value of `e`, an initializer without a declared type,
where `look` gives the type of a constant. -/
def exprSource (look : String → SourceType) : Expr → SourceType
  | .paren _ e => exprSource look e
  | .asConst _ e =>
    if constOperand e then
      match e.stripParens with
      | .array .. | .object .. => .deep
      | _ => .scalar
    else exprSource look e
  | .ident _ n => look n
  | .cond _ _ a b => .either (exprSource look a) (exprSource look b)
  | .number .. | .bigint .. | .string .. | .bool .. | .null _ | .unary .. | .binary .. => .scalar
  | _ => .unknown

/-- The TypeScript type of the module constant `name` of `m`, as a source
of another constant. A declared type wins. Without one, the initializer
gives it, through `exprSource`. A name of a pattern has its part of the
pattern's type. -/
def sourceOf (m : Module) : Nat → String → SourceType
  | 0, _ => .unknown
  | fuel + 1, name =>
    let initSource := exprSource (sourceOf m fuel)
    (m.decls.findSome? fun
      | .exportedVar _ d | .stmt (.varDecl _ d) =>
        if d.name != name then none
        else some (match d.type, d.init with
          | some t, _ => .ty t
          | none, some e => initSource e
          | none, none => .unknown)
      | .stmt (.destructure _ _ p ty init) =>
        match p.elems.idxOf? (some name) with
        | none => none
        | some j =>
          let whole := match ty with
            | some t => SourceType.ty t
            | none => initSource init
          some (elemAt m fuel whole (some j))
      | .stmt (.objectDestructure _ _ p ty init) =>
        match p.objectBindings.find? (·.2 == name) with
        | none => none
        | some (key, _) =>
          let whole := match ty with
            | some t => SourceType.ty t
            | none => initSource init
          some (fieldOf m fuel whole key)
      | _ => none).getD .unknown

/-- `t` has a mutable array, tuple, map or set at some level, or a part
that the translator cannot see, which counts as mutable. `visited` holds
the aliases and interfaces that enclose `t`. On a cycle, only the type
arguments can bring a collection that the first visit did not see, so a
recursive type without a collection has none. -/
def mayMutable (m : Module) : Nat → List String → TypeExpr → Bool
  | 0, _, _ => true
  | fuel + 1, visited, t => match t with
    | .paren _ t => mayMutable m fuel visited t
    | .tuple _ ro ts => !ro || ts.any (mayMutable m fuel visited)
    | .array .. => true
    | .union _ ts => ts.any (mayMutable m fuel visited)
    | .object _ fs => fs.any fun | .field _ _ _ _ t => mayMutable m fuel visited t
    | .ref _ name args =>
      if visited.contains name then args.any (mayMutable m fuel visited)
      else match aliasOf m name args with
      | some u => mayMutable m fuel (name :: visited) u
      | none => match name, args with
        | "Array", [_] | "Map", [_, _] | "Set", [_] => true
        | "ReadonlyArray", [e] | "ReadonlySet", [e] => mayMutable m fuel visited e
        | "ReadonlyMap", [k, v] => mayMutable m fuel visited k || mayMutable m fuel visited v
        | _, _ => match interfaceFields m name args with
          | some fs => fs.any fun | .field _ _ _ _ t => mayMutable m fuel (name :: visited) t
          | none => !(args.isEmpty && m.decls.any fun
            | .enum _ _ n _ => n == name
            | _ => false)
    | .keyword .. | .null _ | .literal .. => false
    | _ => true

/-- `mayMutable` from the top of a type. -/
def mutableSomewhere (m : Module) (fuel : Nat) (t : TypeExpr) : Bool := mayMutable m fuel [] t

/-- The readonly check does not model `t`, after aliases: an indexed access
type, a predicate, or a name that is not a collection, an alias, an
interface or an enum of the module. -/
def opaqueType (m : Module) : TypeExpr → Bool
  | .indexed .. | .predicate .. => true
  | .ref _ name args =>
    !(["Array", "ReadonlyArray", "Map", "ReadonlyMap", "Set", "ReadonlySet"].contains name) &&
    (aliasOf m name args).isNone && (interfaceFields m name args).isNone &&
    !(args.isEmpty && m.decls.any fun
      | .enum _ _ n _ => n == name
      | _ => false)
  | _ => false

/-- `t` uses an indexed access type, such as `P["value"]`, at some level,
through aliases and interfaces. -/
def hasIndexed (m : Module) : Nat → List String → TypeExpr → Bool
  | 0, _, _ => true
  | fuel + 1, visited, t => match t with
    | .indexed .. => true
    | .paren _ t | .array _ t | .predicate _ _ t => hasIndexed m fuel visited t
    | .union _ ts | .tuple _ _ ts => ts.any (hasIndexed m fuel visited)
    | .object _ fs => fs.any fun | .field _ _ _ _ t => hasIndexed m fuel visited t
    | .ref _ name args =>
      args.any (hasIndexed m fuel visited) || (!visited.contains name &&
        (((aliasOf m name args).map (hasIndexed m fuel (name :: visited))).getD false ||
         ((interfaceFields m name args).map fun fs =>
            fs.any fun | .field _ _ _ _ t => hasIndexed m fuel (name :: visited) t).getD false))
    | _ => false

/-- `t` is a readonly array, tuple, map or set at its top. -/
def readonlyTop : TypeExpr → Bool
  | .tuple _ ro _ => ro
  | .ref _ "ReadonlyArray" [_] | .ref _ "ReadonlyMap" [_, _] | .ref _ "ReadonlySet" [_] => true
  | _ => false

/-- The key and value types of the map or set type `t`. -/
def tableArgs : TypeExpr → Option (List TypeExpr)
  | .ref _ "Map" args | .ref _ "ReadonlyMap" args | .ref _ "Set" args | .ref _ "ReadonlySet" args => some args
  | _ => none

/-- TypeScript may refuse a value of type `src` where `tgt` is expected,
because a readonly collection would fill a mutable one at some level. A
`tgt` of none is a place whose type the translator cannot see. Whatever the
analysis cannot follow counts as a refusal. -/
def readonlyIntoMutable (m : Module) : Nat → SourceType → Option TypeExpr → Bool
  | 0, _, _ => true
  | fuel + 1, src, tgt =>
    -- Field by field, when both sides have fields the translator can see. A
    -- target field that the source lacks counts if it may hold a mutable
    -- collection.
    let fieldsInto (s t : TypeExpr) : Bool :=
      match fieldsOf m fuel s, fieldsOf m fuel t with
      | some sfs, some tfs => tfs.any fun | .field _ _ n _ ft => match fieldType sfs n with
        | some st => readonlyIntoMutable m fuel (.ty st) (some ft)
        | none => mutableSomewhere m fuel ft
      | _, _ => mutableSomewhere m fuel t
    -- The same alias or interface on both sides differs only in its type
    -- arguments, so they alone can bring a readonly collection.
    let sameRef (s t : TypeExpr) : Option Bool :=
      match s, t with
      | .ref _ sn sargs, .ref _ tn targs =>
        if sn == tn && sargs.length == targs.length &&
            ((aliasOf m sn sargs).isSome || (interfaceFields m sn sargs).isSome) then
          some ((sargs.zip targs).any fun (a, b) => readonlyIntoMutable m fuel (.ty a) (some b))
        else none
      | _, _ => none
    match src with
    | .either a b => readonlyIntoMutable m fuel a tgt || readonlyIntoMutable m fuel b tgt
    | .scalar => false
    | .deep | .unknown => tgt.all (mutableSomewhere m fuel)
    | .ty s => match tgt with
      | none => true
      | some tgt =>
        -- A target without a mutable collection takes any source.
        if !mutableSomewhere m fuel tgt then false else
        match sameRef s tgt with
        | some r => r
        | none => match resolveType m fuel s, resolveType m fuel tgt with
        | none, _ | _, none => true
        | some (.union _ ss), _ => ss.any fun s => match s with
          | .null _ => false
          | s => readonlyIntoMutable m fuel (.ty s) (some tgt)
        | some s, some (.union _ ts) =>
          let ts := ts.filter fun | .null _ => false | _ => true
          !ts.isEmpty && ts.all fun t => readonlyIntoMutable m fuel (.ty s) (some t)
        | some s, some t =>
          -- A source form that the check does not model refuses.
          if opaqueType m s then true else
          match sameRef s t with
          | some r => r
          | none => match t with
          | .tuple _ ro ts =>
            (!ro && readonlyTop s) || ts.zipIdx.any fun (t, j) =>
              readonlyIntoMutable m fuel (elemAt m fuel (.ty s) (some j)) (some t)
          | .array _ e | .ref _ "Array" [e] =>
            readonlyTop s || readonlyIntoMutable m fuel (elemAt m fuel (.ty s) none) (some e)
          | .ref _ "ReadonlyArray" [e] => readonlyIntoMutable m fuel (elemAt m fuel (.ty s) none) (some e)
          | .ref _ c targs =>
            if c == "Map" || c == "Set" || c == "ReadonlyMap" || c == "ReadonlySet" then
              ((c == "Map" || c == "Set") && readonlyTop s) || match tableArgs s with
                | some sargs => (sargs.zip targs).any fun (a, b) => readonlyIntoMutable m fuel (.ty a) (some b)
                | none => mutableSomewhere m fuel t
            else fieldsInto s t
          | .keyword .. | .null _ | .literal .. => false
          | t => fieldsInto s t

/-- TypeScript refuses `e` as a value of the declared type `tgt`, or may,
because a constant that `e` reads has a readonly collection type where
`tgt` needs a mutable one. A fresh literal takes its type from `tgt`, even
with `as const`, so only the constants it reads count. A `tgt` of none is
a place whose type the translator cannot see, where any collection
counts. -/
def readonlyFlowError (m : Module) : Nat → Option TypeExpr → Expr → Bool
  | 0, _, _ => true
  | fuel + 1, tgt, e =>
    let target := tgt.bind (resolveType m fuel)
    -- A literal into a union may take any member but `null`.
    let members : Option (List TypeExpr) := match target with
      | some (.union _ ts) => some (ts.filter fun | .null _ => false | _ => true)
      | _ => none
    match e with
    | .paren _ e | .asConst _ e => readonlyFlowError m fuel tgt e
    | .cond _ _ a b => readonlyFlowError m fuel tgt a || readonlyFlowError m fuel tgt b
    | .ident _ n => readonlyIntoMutable m fuel (sourceOf m fuel n) tgt
    | .array _ elems => match members with
      | some ts => !ts.isEmpty && ts.all fun t => readonlyFlowError m fuel (some t) e
      | none => elems.zipIdx.any fun (x, j) =>
        let t := match target with
          | some (.tuple _ _ ts) => ts[j]?
          | some (.array _ t) | some (.ref _ "ReadonlyArray" [t]) | some (.ref _ "Array" [t]) => some t
          | _ => none
        readonlyFlowError m fuel t x
    | .object _ props => match members with
      | some ts => !ts.isEmpty && ts.all fun t => readonlyFlowError m fuel (some t) e
      | none =>
        let fs := tgt.bind (fieldsOf m fuel)
        props.any fun
          | .shorthand s n => readonlyFlowError m fuel (fs.bind (fieldType · n)) (.ident s n)
          | .keyValue _ (.ident k) v => readonlyFlowError m fuel (fs.bind (fieldType · k)) v
          | .keyValue _ _ v | .spread _ v => readonlyFlowError m fuel none v
    | .new s _ _ args =>
      let entries : Option TypeExpr := match target with
        | some (.ref _ "Map" [k, v]) | some (.ref _ "ReadonlyMap" [k, v]) =>
          some (.ref s "ReadonlyArray" [.tuple s true [k, v]])
        | some (.ref _ "Set" [t]) | some (.ref _ "ReadonlySet" [t]) => some (.ref s "ReadonlyArray" [t])
        | _ => none
      args.any (readonlyFlowError m fuel entries)
    | _ => false

/-- The fuel for `readonlyFlowError` on `m`: enough for a chain of aliases
through every declaration, and for deep types at each step. When it runs
out, the check refuses. -/
def flowFuel (m : Module) : Nat := (m.decls.length + 1) * 64

/-- Why the initializer `init` of a module constant with the declared type
`type` leaves the subset, for the table and `as const` rules, or none.
They apply only in a module that `addsConstForms` marks, because main
refused every such module. In any other module the translator behaves as
main does. The readonly check there does not follow an indexed access
type, so such a module refuses one. -/
def constTableError (m : Module) (readonlyAnn : Bool) (type : Option TypeExpr) (s : Span) (init : Expr) :
    Option (Span × String) :=
  if addsConstForms m then
    if type.any (hasIndexed m (flowFuel m) []) then
      some (s, "an indexed access type, such as P[\"value\"], is not supported in a module with a destructuring constant or a map or set constant, because the readonly check cannot follow it")
    else tableInitError readonlyAnn true (fun _ => false) init
  else none

/-- `e` has a `/`, `%` or `**` whose right operand is bigint arithmetic that
`bigintValueOf` can work out, but that is not a literal. -/
def bigintGuardIn (values : String → Option Int) (e : Expr) : Bool :=
  guardIn (fun r => (bigintValueOf values r).isSome) e

/-- A module constant's initializer with a computed divisor or exponent (see
`computedGuard`), where the context expects `expected`. The translator works
out the value of a bigint divisor or exponent from literals and earlier
constants, through `values`, and refuses the initializer when JS would
throw: on a divisor of `0n`, or on a negative exponent. Parentheses, unary
operators, binary operators, `?:` and array and tuple literals around such
an operand translate as `translateExprCore` writes them; the other parts
translate as in a function body. -/
def translateGuarded (fuel : Nat) (env : Env) (values : String → Option Int) (expected : Option Ty)
    (e : Expr) : TM Code := do
  let fuel + 1 := fuel | tooDeep
  if !computedGuard e then return ← translateExpr fuel env expected e
  let code ← match e with
  | .paren _ a => translateGuarded fuel env values expected a
  | .asConst s a =>
    if asConstOperand env a then translateGuarded fuel env values expected a
    else reject s asConstMessage
  | .unary s op a =>
    let x ← translateGuarded fuel env values none a
    match op with
    | .not =>
      unless x.type == .boolean do reject s "'!' needs a boolean"
      pure (if x.prop then ⟨.propNot x.code, true, .boolean⟩ else ⟨.not x.code, false, .boolean⟩)
    | .neg =>
      match x.type with
      | .bigint => pure ⟨.neg x.value, false, .bigint⟩
      | .number => pure ⟨.numberNeg x.value, false, .number⟩
      | _ => reject s "unsupported unary operator"
    | _ => reject s "unsupported unary operator"
  | .binary s op l r =>
    let a ← translateGuarded fuel env values none l
    let b ← translateGuarded fuel env values none r
    -- On other operands, the operator is written as in a function body,
    -- which refuses a `/`, `%` or `**` on bigints without a literal.
    if !(a.type == .bigint && b.type == .bigint) then translateOperator s op r a b
    else
    let value := bigintValueOf values r
    match op with
    | .div | .mod =>
      match value with
      | some 0 => reject r.span s!"the divisor of '{op.symbol}' is 0n, where JS throws a RangeError"
      | some _ =>
        requireFeature s .bigintDivision
        pure ⟨.division (if op == .div then .tdiv else .tmod) a.value b.value, false, .bigint⟩
      | none => reject r.span (s!"the divisor of '{op.symbol}' in a module constant must be bigint " ++
          "arithmetic on literals and earlier bigint constants, so that the translator can check that it is not 0n")
    | .exp =>
      match value with
      | some k =>
        if k < 0 then
          reject r.span "the exponent of '**' is negative, where JS throws a RangeError"
        requireFeature s .bigintBitwise
        pure ⟨.ext .bigintPowInt [a.value, b.value], false, .bigint⟩
      | none => reject r.span ("the exponent of '**' in a module constant must be bigint arithmetic " ++
          "on literals and earlier bigint constants, so that the translator can check that it is not negative")
    | _ => translateOperator s op r a b
  | .cond s test ifTrue ifFalse =>
    let c ← translateGuarded fuel env values none test
    unless c.type == .boolean do reject test.span "a condition must be a boolean"
    let a ← translateGuarded fuel env values expected ifTrue
    let b ← translateGuarded fuel env values expected ifFalse
    let message := match a.type.join b.type with
      | some (.literal _) => "a tag field must be its string literal itself, not the value of '?:'"
      | _ => "the branches of '?:' have different types"
    let type ← orReject ((a.type.join b.type).filter fun t => !(t matches .literal _)) s message
    let code := IR.Expr.ite c.code (a.into env.unions (some type)).value
      (b.into env.unions (some type)).value
    let needsAscription := type.isNullable && a.type != .null && b.type != .null
    pure ⟨if needsAscription then .ascribe code type.lean else code, false, type⟩
  | .array s elems =>
    if elems.any (·.spreadArg?.isSome) then
      reject s "a spread is not supported in a top-level const initializer"
    match expected with
    | some (.tuple tys) =>
      unless elems.length == tys.length do reject s s!"the tuple needs {tys.length} elements"
      let codes ← (elems.zip tys).mapM fun (elem, t) => do
        let a ← translateGuarded fuel env values (some t) elem
        unless a.type.assignableTo t do
          reject elem.span "the element does not have the tuple's element type"
        pure a
      pure ⟨.tuple (codes.map (·.value)), false, .tuple tys⟩
    | _ =>
      let expectedElem := match expected with
        | some (.array t) => some t
        | _ => none
      let codes ← elems.mapM (translateGuarded fuel env values expectedElem)
      let elem ← elementType s expectedElem codes
      for (c, e) in codes.zip elems do
        unless c.type.assignableTo elem do reject e.span "the element does not have the array's element type"
      let unions := (← get).unions
      pure ⟨.list (codes.map fun c => (c.into unions (some elem)).value) elem.lean, false, .array elem⟩
  | .object s _ =>
    if !bigintGuardIn values e then translateExpr fuel env expected e else
    reject s ("a bigint '/', '%' or '**' whose divisor or exponent is not a literal is not " ++
      "supported inside an object literal of a module constant; declare it as a constant of its own")
  | _ => translateExpr fuel env expected e
  return code.into env.unions expected

/-- Why a module constant cannot read a readonly collection constant where
its declared type needs a mutable one. -/
def mutableAnnotationMessage : String :=
  "a readonly array, tuple, map or set constant cannot fill a mutable declared type, such as [number, string] or Map<K, V>; TypeScript refuses this too, so declare the type readonly"

/-- Translate an immutable module declaration whose initializer is a
constant expression. The first pass records the types; the second writes
the named values. -/
def translateConstant (m : Module) (s : Span) (exported : Bool) (d : VarDecl) : TM IR.Decl := do
  unless d.kind == .const do
    reject s "top-level let and var are not supported; a module binding must be const"
  let init ← orReject d.init s "a top-level const must have an initializer"
  let ctx ← get
  let earlier := (ctx.constants.filter (·.file == ctx.file)).takeWhile (·.name != d.name)
  -- An array or object literal must be one that no alias can change.
  let asConst := match init with
    | .asConst .. => true
    | _ => false
  let readonlyAnn := d.type.any (readonlyType m 16)
  let literals := asConst || readonlyAnn
  if let some (sp, message) := constantInitError (earlier.map (·.name)) literals init then reject sp message
  if let some (sp, message) := constTableError m readonlyAnn d.type s init then reject sp message
  if ctx.preparingConstants then
    declareTopLevel s d.name
  else
    isolated do
      modify fun c => { c with constants := [] }
      declareTopLevel s d.name
  let name ← checkName s d.name
  -- The value reads only literals and earlier constants, so its translation
  -- leaves nothing in the state.
  let (type, code) ← isolated do
    let declared ← translateAnnotation d.type
    let env : Env := { constants := earlier }
    let values := fun n => ((bigintTable m.decls).lookup n).join
    let code ← if computedGuard init then translateGuarded (← fuelLimit) env values declared init
      else translateExpr (← fuelLimit) env declared init
    let type ← match declared with
      | some type =>
        if !code.type.assignableTo type then reject s "the constant value does not have the declared type"
        else if addsConstForms m && d.type.any fun ann => readonlyFlowError m (flowFuel m) (some ann) init then
          reject s mutableAnnotationMessage
        else pure type
      | none => pure code.type
    return (type, code)
  if ctx.preparingConstants then
    modify fun c => { c with
      constants := c.constants ++ [{ file := c.file, name, type, exported }] }
  return .const name type.lean (withType code.value type code.type)

/-- The output constants of `const [a, b] = init` or `const { a, b: c } = init
at the top level: one for each name, which reads its part of the value
of `init`. An array pattern needs a tuple, so that each place has an
element, and has no rest. An object pattern needs an interface. `init` is a
constant expression, as for `translateConstant`, and none of the pattern's
names is in scope there. -/
def destructConstantParts (m : Module) (s : Span) (kind : VarKind) (pattern : ArrayPattern ⊕ Expr)
    (type : Option TypeExpr) (init : Expr) : TM (List (String × Ty × IR.Expr)) := do
  unless kind == .const do
    reject s "top-level let and var are not supported; a module binding must be const"
  let names := match pattern with
    | .inl p => p.names
    | .inr p => p.objectBindingNames
  unless names.Nodup do reject s "a name is declared twice in the pattern"
  let ctx ← get
  let earlier := (ctx.constants.filter (·.file == ctx.file)).takeWhile (!names.contains ·.name)
  let asConst := match init with
    | .asConst .. => true
    | _ => false
  let readonlyAnn := type.any (readonlyType m 16)
  let literals := asConst || readonlyAnn
  if let some (sp, message) := constantInitError (earlier.map (·.name)) literals init then reject sp message
  if let some (sp, message) := constTableError m readonlyAnn type s init then reject sp message
  isolated do
    unless ctx.preparingConstants do modify fun c => { c with constants := [] }
    names.forM fun name => declareTopLevel s name
    let declared ← translateAnnotation type
    let env : Env := { constants := earlier }
    let values := fun n => ((bigintTable m.decls).lookup n).join
    let code ← if computedGuard init then translateGuarded (← fuelLimit) env values declared init
      else translateExpr (← fuelLimit) env declared init
    let t ← match declared with
      | some t =>
        if !code.type.assignableTo t then reject s "the constant value does not have the declared type"
        else if type.any fun ann => readonlyFlowError m (flowFuel m) (some ann) init then
          reject s mutableAnnotationMessage
        else pure t
      | none => pure code.type
    let value := withType code.value t code.type
    match pattern with
    | .inl p =>
      if p.rest.isSome then reject s "a rest element is not supported in a top-level pattern"
      let tys ← orReject t.tupleElems? init.span
        "a top-level array pattern must destructure a tuple, such as a constant of type readonly [number, string]"
      p.elems.zipIdx.filterMapM fun (place, j) => do
        let some name := place | return none
        let elem ← orReject tys[j]? s s!"the tuple has no element {j} for '{name}'"
        return some (← checkName s name, elem, IR.Expr.proj value j tys.length)
    | .inr p =>
      unless p.isObjectPattern do reject s "invalid object binding pattern"
      unless t matches .struct .. do
        reject s "a destructured constant's object pattern must read the fields of an interface-typed value"
      p.objectBindings.mapM fun (key, name) => do
        let field ← objectField s ⟨value, false, t⟩ key
        return (← checkName s name, field.type, field.value)

/-- Translate `const [a, b] = init` or `const { a, b: c } = init` at the top
level, by `destructConstantParts`. The pass that gathers the constants
records each name. -/
def translateDestructConstant (m : Module) (s : Span) (kind : VarKind) (pattern : ArrayPattern ⊕ Expr)
    (type : Option TypeExpr) (init : Expr) : TM (List IR.Decl) := do
  let outs ← isolated (destructConstantParts m s kind pattern type init)
  let ctx ← get
  if ctx.preparingConstants then
    modify fun c => { c with
      constants := c.constants ++ outs.map fun (name, type, _) => { file := c.file, name, type, exported := false } }
  return outs.map fun (name, type, value) => .const name type.lean value

/-- One declaration: an output declaration, or none for an import, an
export list or an error class, and one for each name of a destructuring
`const`. -/
def translateDecl (m : Module) (thr : String → Bool) (cls : String → Option (Option ErrorCtor))
    (guards : List (String × Eval.GuardTest))
    (classes : List ClassInfo) : Decl → TM (List IR.Decl)
  | .import s names source => do translateImport s names source; return []
  | .exports s names source => do
    let ctx ← get
    if let some (sp, msg) := exportListError? ctx s names source then reject sp msg
    return []
  | .interface s exported name typeParams fields => List.singleton <$> translateInterface s exported name typeParams fields
  | .typeAlias s exported name typeParams type => List.singleton <$> translateAlias s exported name typeParams type
  | .function s exported name typeParams params ret body =>
    List.singleton <$> translateFunction m thr cls guards classes s exported name typeParams params ret body
  | .enum s exported name members => List.singleton <$> translateStringEnum s exported name members
  | .exportedVar s d => List.singleton <$> translateConstant m s true d
  | .stmt (.varDecl s d) => List.singleton <$> translateConstant m s false d
  | .stmt (.destructure s kind p type init) =>
    translateDestructConstant m s kind (.inl p) type init
  | .stmt (.objectDestructure s kind p type init) =>
    translateDestructConstant m s kind (.inr p) type init
  -- `translateErrorTypes` has checked the class and written its constructor
  -- of `Thrown`. From here on, a `throw` may make an error of it.
  | .errorClass _ _ name _ => do
    modify fun c => { c with declaredClasses := c.declaredClasses ++ [name] }
    return []
  | d => reject d.span "top-level statements other than declarations are not supported"

/-- The new structures precede the declaration that first needs them. Type
preparation does not change the declaration that the semantic proof reads. -/
def translateDeclWithInline (m : Module) (thr : String → Bool) (cls : String → Option (Option
    ErrorCtor)) (guards : List (String × Eval.GuardTest)) (classes : List ClassInfo)
    (decl : Decl) : TM (List IR.Decl) := do
  let before := (← get).inlineStructs.length
  prepareInline decl
  let result ← translateDecl m thr cls guards classes decl
  modify fun c => { c with inlinePrefixes := c.inlinePrefixes ++ [c.inlineStructs.drop before] }
  return result

/-- Gather immutable module bindings before function bodies translate. Types
and imports resolve in source order, but function bodies may read a constant
declared later in the file. The pass does not publish its temporary types or
imports into the real declaration traversal. -/
def prepareConstants (m : Module) (classes : List ClassInfo) : TM Unit := do
  let start ← get
  let hasOwn := m.decls.any fun
      | .exportedVar .. | .stmt (.varDecl ..) | .stmt (.destructure ..) | .stmt (.objectDestructure ..) => true
      | _ => false
  let hasImported := m.decls.any fun
    | .import _ names source =>
      ((Eval.resolvePath start.file source).bind fun file =>
        start.fileExports.lookup file).any fun iface =>
          names.any fun n => !n.typeOnly && (iface.constant? n.name).isSome
    | _ => false
  unless hasOwn || hasImported do return
  modify fun c => { c with preparingConstants := true }
  m.decls.forM fun decl => do
    match decl with
    | .function .. | .exports .. | .errorClass .. => pure ()
    | _ =>
      let _ ← translateDecl m (Eval.hoistThrows m) (Eval.errorClassOf m)
        (Eval.guardTests m) classes decl
      pure ()
  let constants := (← get).constants
  set { start with constants }

def StructInfo.inlineDecl (info : StructInfo) : IR.Decl :=
  .struct info.name info.typeParams (info.fields.map fun (name, type) => (name, type.lean))

/-- Interleave the prepared structures without changing any function. The
empty-prefix case also retains every declaration. -/
def insertInlineDecls : List (List IR.Decl) → List (List StructInfo) → List IR.Decl
  | [], _ => []
  | decl :: decls, [] => decl ++ insertInlineDecls decls []
  | decl :: decls, prefixDecls :: prefixes =>
    prefixDecls.map StructInfo.inlineDecl ++ decl ++ insertInlineDecls decls prefixes

/-- The names of the export lists of `m` that name declarations of the file:
`export { a, type B }`. -/
def exportListed (m : Module) : List ImportName :=
  m.decls.flatMap fun
    | .exports _ names none => names
    | _ => []

/-- What an import of `n` from `source` in `file` names, as the interfaces
`ifaces` offer it: `.inl` of a string enum, `.inr` of a function, or none when
the file or the name is unknown, which `translateImport` refuses. -/
def importTarget (ifaces : List (String × ModuleExports)) (file source : String) (n : ImportName) :
    Option (Unit ⊕ FnInfo) := do
  let target ← Eval.resolvePath file source
  let i ← ifaces.lookup target
  match i.resolve .value n.name with
  | some (.function f) => some (.inr f)
  | some _ => some (.inl ())
  | none => none

/-- The borrowing functions that `m` imports, under the names it binds, as
`Eval.importedBorrows` finds them, read from the interfaces `ifaces`. -/
def importBorrows (ifaces : List (String × ModuleExports)) (file : String) (m : Module) :
    List (String × List Nat) :=
  m.decls.flatMap fun
    | .import _ names source => (names.filter (!·.typeOnly)).filterMap fun n =>
      match importTarget ifaces file source n with
      | some (.inr g) => g.borrow.map (n.binding, ·)
      | _ => none
    | _ => []

/-- Every name that `m` imports without `type` is a string enum or a function
of the file it names. `translateImport` refuses any other import, so this
check refuses nothing more; it states the fact where the borrow list needs it. -/
def importsKnown (ifaces : List (String × ModuleExports)) (file : String) (m : Module) : Bool :=
  m.decls.all fun
    | .import _ names source => (names.filter (!·.typeOnly)).all fun n =>
      (importTarget ifaces file source n).isSome
    | _ => true

/-- The code of `d` may name `n`: a function body, a statement or the value
of an exported constant mentions it. A class declaration counts as naming
every name. -/
def declMentions (n : String) : Decl → Bool
  | .function _ _ _ _ _ _ body | .stmt body => body.mentions n
  | .exportedVar _ v => (v.init.map (·.mayHold (· == n))).getD false
  | .classDecl _ => true
  | _ => false

/-- The error classes that `m`, the module of `file`, imports and may throw,
as the interfaces `ifaces` offer them: for each name of an import without
`type` that names an error class and that the code of `m` names, the class
under that name, with its origin. An import that the code never names adds
no case to the file's `Thrown`, so it does not change what the file may
call. -/
def importedErrorClasses (ifaces : List (String × ModuleExports)) (file : String) (m : Module) :
    List ClassInfo :=
  m.decls.flatMap fun
    | .import _ names source => (names.filter (!·.typeOnly)).filterMap fun n => do
      let target ← Eval.resolvePath file source
      let i ← ifaces.lookup target
      let k ← i.errorClass? n.name
      if m.decls.any (declMentions n.binding) then some { k with name := n.binding } else none
    | _ => []

/-- The files whose functions that can throw `m`, the module of `file`,
imports and names in its code, once each. A function keeps the file that
declares it through a re-export. -/
def throwingImports (ifaces : List (String × ModuleExports)) (file : String) (m : Module) :
    List String :=
  (m.decls.flatMap fun
    | .import _ names source => (names.filter (!·.typeOnly)).filterMap fun n => do
      let target ← Eval.resolvePath file source
      let i ← ifaces.lookup target
      let .function fn ← i.resolve .value n.name | none
      if fn.throws && m.decls.any (declMentions n.binding) then some fn.file else none
    | _ => []).eraseDups

/-- The constructor of the error class that the name `name` means in `m`, the
module of `file`, as `Eval.errorClassAt` finds it, read from the interfaces
`ifaces` of the files that `m` imports from. The translator hoists the
`throw`s of the file with it. -/
def errorClassFrom (ifaces : List (String × ModuleExports)) (file : String) (m : Module) (name : String) :
    Option (DeclRef × Option ErrorCtor) :=
  ((Eval.errorClassOf m name).map (⟨file, name⟩, ·)).orElse fun _ =>
    (Eval.importSource file m name).bind fun (target, other) =>
      (ifaces.lookup target).bind fun i => i.errorClassCtor? other

/-- Each imported error class `k` of `classes` is the class that its name
means in `m`, with the same parameters and runtime name, and no global name
means an error class. `translateImport` and the translation of the declaring
file make this hold; the check states it where the proof needs it. -/
def importedClassesAgree (ifaces : List (String × ModuleExports)) (file : String) (m : Module)
    (classes : List ClassInfo) : Bool :=
  (classes.all fun k =>
    match errorClassFrom ifaces file m k.name with
    | some (cls, ctor) =>
      cls == k.origin && (Eval.ctorParams ctor).map (fun p => (p.param.name, p.readonly)) == k.params.map (fun x => (x.1, x.2.2)) &&
        Eval.ctorName ctor == k.runtimeName && !isGlobalName k.name && Eval.errorCtorSupported ctor
    | none => false) &&
  globalNames.all fun g => (errorClassFrom ifaces file m g).isNone

/-- What the file exports: its own exported functions, interfaces and type
aliases. The interfaces include the private ones that an exported declaration
names, so that a file that imports it can read and build their fields. They
keep `exported := false`, so that no file can import them by name. -/
def reexportListed (m : Module) : List (List ImportName × String) :=
  m.decls.filterMap fun
    | .exports _ names (some source) => some (names, source)
    | _ => none

/-- The names that `m` re-exports as values: `export { a } from "./x.ts"`,
or `b` for `export { a as b } from "./x.ts"`. -/
def reexportValueNames (m : Module) : List String :=
  (reexportListed m).flatMap fun (names, _) => (names.filter (!·.typeOnly)).map (·.binding)

/-- The names that `m` may export a function of its own as: the functions
with `export` before them, and the names of its export lists without `from`. -/
def ownExportNames (m : Module) : List String :=
  m.decls.flatMap fun
    | .function _ true n _ _ _ _ => [n]
    | .exports _ names none => (names.filter (!·.typeOnly)).map (·.binding)
    | _ => []

/-- Constants exported directly or through a local export list keep the
identity of their defining declaration. -/
def Ctx.ownConstantExports (c : Ctx) (m : Module) : List ConstantInfo :=
  let direct := m.decls.filterMap fun
    | .exportedVar _ d => some d.name
    | _ => none
  (direct ++ (exportListed m).filterMap fun n =>
      if n.typeOnly then none else some n.binding).filterMap fun name => do
    let own ← Eval.exportedConstant m name
    let value ← c.constants.find? fun k => k.file == c.file && k.name == own
    return { value.rename name with exported := true }

def Ctx.reexportedConstants (c : Ctx) (m : Module) : List ConstantInfo :=
  (reexportValueNames m).filterMap fun name =>
    if (Eval.exportedConstant m name).isSome then none else do
      let (target, other) ← Eval.reexportSource c.file m name
      let iface ← c.fileExports.lookup target
      let value ← iface.constant? other
      return { value.rename name with exported := true }

/-- Each constant that the interface of `m` offers is not also a function
that `m` exports, and a re-export of its name names a constant of the
interface it comes from. Distinct bound names and `duplicateExport?` already
imply this; the check states it where the borrow proof needs it. -/
def constantExportsFaithful (c : Ctx) (m : Module) : Bool :=
  (c.ownConstantExports m ++ c.reexportedConstants m).all fun k =>
    (Eval.exportedFunction m k.name).isNone &&
    (Eval.reexportSource c.file m k.name).all fun (t, o) =>
      (c.fileExports.lookup t).any fun i => (i.constant? o).isSome

/-- The names that `m` can export a value as: its exported constants and the
bindings of its export lists, with or without `from`. -/
def exportCandidates (m : Module) : List String :=
  m.decls.flatMap fun
    | .exportedVar _ d => [d.name]
    | .exports _ names _ => names.map (·.binding)
    | _ => []

/-- The declaration of the constant that `m` exports as `name`, as
`Eval.resolveExportConstant` finds it, read from the interfaces of the files
that `m` re-exports from. -/
def exportedConstantRef (c : Ctx) (m : Module) (name : String) : Option DeclRef :=
  match Eval.exportedConstant m name with
  | some own => some ⟨c.file, own⟩
  | none => (Eval.reexportSource c.file m name).bind fun (t, o) =>
    (c.fileExports.lookup t).bind fun i => i.constantOrigin? o

/-- The constants that the interface of `m` offers are exactly the ones that
`m` exports, each with the declaration that it names, and a re-export of a
name names a translated file. Each valid program passes; the check states the
fact where the proof needs it. -/
def constantExportsResolve (c : Ctx) (m : Module) : Bool :=
  let offered := c.ownConstantExports m ++ c.reexportedConstants m
  (offered.map (·.name) ++ exportCandidates m).all fun name =>
    exportedConstantRef c m name == (offered.find? (·.name == name)).map ConstantInfo.ref &&
    ((Eval.exportedConstant m name).isSome ||
      (Eval.reexportSource c.file m name).all fun (t, _) => (c.fileExports.lookup t).isSome)

/-- `c` with the file's own declarations that `listed` names marked as
exported: functions by the names without `type`, and types by the names with
it. -/
def Ctx.withExports (c : Ctx) (listed : List ImportName) : Ctx :=
  let fns := (listed.filter (!·.typeOnly)).map (·.name)
  let tys := (listed.filter (·.typeOnly)).map (·.name)
  let mark (file name : String) (names : List String) : Bool := file == c.file && names.contains name
  { c with
    functions := c.functions.map fun f => if mark f.file f.name fns then { f with exported := true } else f
    structs := c.structs.map fun i => if mark i.file i.name tys then { i with exported := true } else i
    aliases := c.aliases.map fun a => if mark a.file a.name tys then { a with exported := true } else a
    enums := c.enums.map fun e =>
      if e.named.isNone && mark e.file e.name tys then { e with exported := true } else e
    unions := c.unions.map fun u => if mark u.file u.name tys then { u with exported := true } else u
    errorClasses := c.errorClasses.map fun k =>
      if mark k.file k.name fns then { k with exported := true } else k }

/-- The error classes that the file re-exports, each under the name that it
re-exports it as, with its origin, so that it keeps its identity. -/
def Ctx.reexportedClasses (c : Ctx) (m : Module) : List ClassInfo :=
  (reexportValueNames m).filterMap fun name =>
    if (Eval.exportedErrorClass m name).isSome then none else do
      let (target, other) ← Eval.reexportSource c.file m name
      let iface ← c.fileExports.lookup target
      let k ← iface.errorClass? other
      some { k with name }

/-- The file's own error classes that it exports. -/
def Ctx.ownClassExports (c : Ctx) : List ClassInfo :=
  c.errorClasses.filter fun k => k.exported && k.file == c.file

/-- The constructor of the error class that `m` exports as `name`, as
`Eval.resolveExportErrorClass` finds it, read from the interfaces of the files
that `m` re-exports from. -/
def exportedClassCtor (c : Ctx) (m : Module) (name : String) : Option (DeclRef × Option ErrorCtor) :=
  match Eval.exportedErrorClass m name with
  | some own => (Eval.errorClassOf m own).map (⟨c.file, own⟩, ·)
  | none => (Eval.reexportSource c.file m name).bind fun (t, o) =>
    (c.fileExports.lookup t).bind fun i => i.errorClassCtor? o

/-- The names that `m` can export an error class as: its classes with
`export`, and the bindings of its export lists, with or without `from`. -/
def classExportNames (m : Module) : List String :=
  (m.decls.flatMap fun
    | .errorClass _ true n _ => [n]
    | _ => []) ++ exportCandidates m

/-- The error classes that the interface of `c`, with the export list of `m`
applied, offers. -/
def Ctx.offeredClasses (c : Ctx) (m : Module) : List ClassInfo :=
  (c.withExports (exportListed m)).ownClassExports ++ c.reexportedClasses m

section
local instance : DecidableEq Expr := fun a b => decidable_of_iff _ (Expr.beq_iff a b)
local instance : DecidableEq CtorParam := fun a b => decidable_of_iff _ (CtorParam.beq_iff a b)

/-- The error classes that the interface of `m` offers are exactly the ones
that `m` exports, each with its constructor, and a re-export of a name names
a translated file. Each class is not also a function that `m` exports, and a
re-export of it names an error class of the file it comes from. Each valid
program passes; the check states the facts where the proof needs them. -/
def classExportsResolve (c : Ctx) (m : Module) : Bool :=
  let offered := c.offeredClasses m
  ((offered.map (·.name) ++ classExportNames m).all fun name =>
    decide (exportedClassCtor c m name = (offered.find? fun k => k.name == name && k.exported).map fun k => (k.origin, k.ctor)) &&
    ((Eval.exportedErrorClass m name).isSome ||
      (Eval.reexportSource c.file m name).all fun (t, _) => (c.fileExports.lookup t).isSome)) &&
  offered.all fun k =>
    (Eval.exportedFunction m k.name).isNone &&
    (Eval.reexportSource c.file m k.name).all fun (t, o) =>
      (c.fileExports.lookup t).any fun i => (i.errorClass? o).isSome

end

/-- Facts that the interface of `m` passes on to the files that import from
it. Each function of the file borrows what `Eval.moduleBorrows` says. A name
that the file exports a function of its own as is not an exported string enum
and is not re-exported, and a re-exported name is not an exported string
enum. `duplicateExport?` and distinct bound names already imply the last two;
the check states them where the proof needs them. -/
def exportsFaithful (c : Ctx) (m : Module) : Bool :=
  (c.functions.all fun f => f.file != c.file || f.borrow == (Eval.moduleBorrows m).lookup f.name) &&
  ((ownExportNames m).all fun n => (Eval.exportedFunction m n).isNone ||
    ((Eval.enumsOf m true).lookup n).isNone && (Eval.reexportSource c.file m n).isNone) &&
  ((reexportValueNames m).all fun n => ((Eval.enumsOf m true).lookup n).isNone) &&
  (constantExportsFaithful c m && constantExportsResolve c m)

/-- The expression under its type ascriptions and the `decide` that turns a
proposition into a boolean. Neither changes the value. -/
def stripAscribe : IR.Expr → IR.Expr
  | .ascribe x _ => stripAscribe x
  | .decide x => stripAscribe x
  | x => x

/-- The number operation that `applyOperator` writes for `op`, and whether it
swaps the operands, as `a > b` is `b < a`. -/
def numberOpOf : BinOp → Option (IR.NumberOp × Bool)
  | .add => some (.add, false) | .sub => some (.sub, false)
  | .mul => some (.mul, false) | .div => some (.div, false)
  | .bitAnd => some (.bitAnd, false) | .bitOr => some (.bitOr, false)
  | .bitXor => some (.bitXor, false) | .shl => some (.shiftLeft, false)
  | .shr => some (.shiftRight, false) | .ushr => some (.unsignedShiftRight, false)
  | .lt => some (.lt, false) | .le => some (.le, false)
  | .gt => some (.lt, true) | .ge => some (.le, true)
  | .strictEq => some (.eq, false)
  | _ => none

/-- `applyOperator` writes the bigint operation `iop` for `op`. -/
def intOpIs : BinOp → IR.IntOp → Bool
  | .add, .add | .sub, .sub | .mul, .mul => true
  | _, _ => false

/-- `applyOperator` writes the bigint order `o` for `op`. -/
def orderIs : BinOp → IR.Order → Bool
  | .lt, .lt | .le, .le | .gt, .gt | .ge, .ge => true
  | _, _ => false

/-- The bitwise bigint operation that `applyOperator` writes for `op`. -/
def bigintOpOf : BinOp → Option IR.BigintOp
  | .bitAnd => some .bitAnd | .bitOr => some .bitOr | .bitXor => some .bitXor
  | .shl => some .shiftLeft | .shr => some .shiftRight
  | _ => none

/-- `applyOperator` writes the bigint division `d` for `op`. -/
def divisionIs : BinOp → IR.Division → Bool
  | .div, .tdiv | .mod, .tmod => true
  | _, _ => false

/-- The string order that `applyOperator` writes for `op`: whether it is
`<=`, and whether it swaps the operands. -/
def stringOrderOf : BinOp → Option (Bool × Bool)
  | .lt => some (false, false) | .le => some (true, false)
  | .gt => some (false, true) | .ge => some (true, true)
  | _ => none

/-- The conversions that `concatParts?` picks for `+` on a string. -/
def concatPair : IR.StringPart → IR.StringPart → Bool
  | .string, _ | _, .string => true
  | _, _ => false

/-- `new Map()` or `new Set()` writes the empty table. -/
def tableEmptyOp : String → IR.ExprExt → Bool
  | "Map", .mapEmpty | "Set", .setEmpty => true
  | _, _ => false

/-- `new Map([...])` or `new Set([...])` writes the table of the list. -/
def tableListOp : String → IR.ExprExt → Bool
  | "Map", .mapOfList | "Set", .setOfList => true
  | _, _ => false

mutual

/-- The output expression is one that `translateConstant` writes for the
initializer `e` of a constant of `file`, where `earlier` names the
constants that the file declares before it, and `big` gives the bigint
values of those constants, so that a computed divisor or exponent can be
checked. The check does not depend on the number model. -/
def constAgrees (file : String) (earlier : List String)
    (big : List (String × Option Int)) (e : Expr) (x : IR.Expr) : Bool :=
  match e, stripAscribe x with
  | .number _ text, .number v => Eval.numberLiteral text == some v
  | .bigint _ text, .int v => Eval.bigintLiteral text == some v
  | .string _ s, .string s' | .string _ s, .enumCase _ s' | .string _ s, .tagValue s' => s == s'
  | .bool _ b, .bool b' => b == b'
  | .null _, .none => true
  | .ident _ name, .const ref => ref == ⟨file, name⟩ && earlier.contains name
  | .paren _ a, _ | .asConst _ a, _ => constAgrees file earlier big a x
  | .unary _ .neg a, .numberNeg y | .unary _ .neg a, .neg y => constAgrees file earlier big a y
  | .unary _ .not a, .not y | .unary _ .not a, .propNot y => constAgrees file earlier big a y
  | .binary _ op l r, .numberOp nop y z =>
    match numberOpOf op with
    | some (nop', false) => decide (nop = nop') && constAgrees file earlier big l y && constAgrees file earlier big r z
    | some (nop', true) => decide (nop = nop') && constAgrees file earlier big l z && constAgrees file earlier big r y
    | none => false
  | .binary _ .strictNe l r, .numberNe y z =>
    constAgrees file earlier big l y && constAgrees file earlier big r z
  | .binary _ op l r, .intOp iop y z =>
    intOpIs op iop && constAgrees file earlier big l y && constAgrees file earlier big r z
  | .binary _ op l r, .order o y z =>
    orderIs op o && constAgrees file earlier big l y && constAgrees file earlier big r z
  | .binary _ op l r, .ext (.bigintOp b) [y, z] =>
    decide (bigintOpOf op = some b) && constAgrees file earlier big l y && constAgrees file earlier big r z
  | .binary _ op l r, .division d y z =>
    divisionIs op d &&
      (isNonzeroBigintLiteral r || (bigintValueOf (fun n => (big.lookup n).join) r).any (· != 0)) &&
      constAgrees file earlier big l y && constAgrees file earlier big r z
  | .binary _ .exp l r, .ext (.bigintPow k) [y] =>
    bigintLiteralNat? r == some k && constAgrees file earlier big l y
  | .binary _ .exp l r, .ext .bigintPowInt [y, z] =>
    (bigintValueOf (fun n => (big.lookup n).join) r).any (0 ≤ ·) &&
      constAgrees file earlier big l y && constAgrees file earlier big r z
  | .binary _ op l r, .ext (.stringOrder le) [y, z] =>
    match stringOrderOf op with
    | some (le', false) => le == le' && constAgrees file earlier big l y && constAgrees file earlier big r z
    | some (le', true) => le == le' && constAgrees file earlier big l z && constAgrees file earlier big r y
    | none => false
  | .binary _ .add l r, .ext (.stringAppend left right) [y, z] =>
    concatPair left right && constAgrees file earlier big l y && constAgrees file earlier big r z
  | .binary _ .strictEq l r, .eq y z =>
    constAgrees file earlier big l y && constAgrees file earlier big r z
  | .binary _ .strictNe l r, .ne y z =>
    constAgrees file earlier big l y && constAgrees file earlier big r z
  | .binary _ .and l r, .and y z | .binary _ .and l r, .propAnd y z =>
    constAgrees file earlier big l y && constAgrees file earlier big r z
  | .binary _ .or l r, .or y z | .binary _ .or l r, .propOr y z =>
    constAgrees file earlier big l y && constAgrees file earlier big r z
  | .cond _ t a b, .ite c y z =>
    constAgrees file earlier big t c && constAgrees file earlier big a y && constAgrees file earlier big b z
  | .array _ elems, .list ys _ | .array _ elems, .tuple ys => constAgreesList file earlier big elems ys
  | .object _ props, .struct fields _ _ => constAgreesProps file earlier big props fields
  | .new _ ctor _ args, .ext op ys =>
    match args, ys with
    | [], [] => tableEmptyOp ctor op
    | [.array _ elems], [y] =>
      tableListOp ctor op && match stripAscribe y with
        | .list zs _ => constAgreesList file earlier big elems zs
        | _ => false
    | _, _ => false
  | _, _ => false

/-- `constAgrees` on each element of an array literal without spreads. -/
def constAgreesList (file : String) (earlier : List String) (big : List (String × Option Int)) : List Expr → List IR.Expr → Bool
  | [], [] => true
  | .spread .. :: _, _ => false
  | e :: es, y :: ys => constAgrees file earlier big e y && constAgreesList file earlier big es ys
  | _, _ => false

/-- `constAgrees` on each property of an object literal, with the field of
the same name in the same place. `{ a }` reads the earlier constant `a`. -/
def constAgreesProps (file : String) (earlier : List String) (big : List (String × Option Int)) : List Property → List (String × IR.Expr) → Bool
  | [], [] => true
  | .shorthand _ name :: ps, (k, y) :: fs =>
    k == name && earlier.contains name &&
      (match stripAscribe y with
        | .const ref => ref == ⟨file, name⟩
        | _ => false) &&
      constAgreesProps file earlier big ps fs
  | .keyValue _ (.ident key) v :: ps, (k, y) :: fs =>
    k == key && key != "__proto__" && constAgrees file earlier big v y && constAgreesProps file earlier big ps fs
  | _, _ => false

end

/-- The value of the first output constant named `name`. -/
def constValue? (ds : List IR.Decl) (name : String) : Option IR.Expr :=
  ds.findSome? fun
    | .const n _ x => if n == name then some x else none
    | _ => none

/-- The names of the constants that `decls` declare, in order. -/
def constantNames (decls : List Decl) : List String :=
  decls.flatMap Eval.declNames

/-- The place of the first binding of `n` in the places of an array
pattern. -/
def placeIndex (n : String) : List (Option String) → Option Nat
  | [] => none
  | x :: xs => if x == some n then some 0 else (placeIndex n xs).map (· + 1)

/-- The output value `x` of the constant `n` that the declaration `d` makes is
the one that `translateConstant` or `translateDestructConstant` writes: the
initializer of a `const`, the element of its place in the value of an array
pattern's initializer, or the field of its key in the value of an object
pattern's initializer. -/
def bindingAgrees (file : String) (earlier : List String) (big : List (String × Option Int)) (n : String)
    (x : IR.Expr) : Decl → Bool
  | .exportedVar _ c | .stmt (.varDecl _ c) =>
    match c.init with
    | some e => constAgrees file earlier big e x
    | none => false
  | .stmt (.destructure _ _ p _ init) =>
    match stripAscribe x with
    | .proj y j _ => placeIndex n p.elems == some j && constAgrees file earlier big init y
    | _ => false
  | .stmt (.objectDestructure _ _ p _ init) =>
    match stripAscribe x with
    | .field y _ key =>
      (p.objectBindings.find? (·.2 == n)).map (·.1) == some key && constAgrees file earlier big init y
    | _ => false
  | _ => false

/-- Each module binding of the file `file` has an output constant of its
name, and the first such constant holds the value of the binding's
initializer, which reads only the constants before it. -/
def constantsFaithful (file : String) (m : Module) (ds : List IR.Decl) : Bool :=
  (List.range m.decls.length).all fun i =>
    match m.decls[i]? with
    | some d => (Eval.declNames d).all fun n =>
      (constantNames (m.decls.take i)).contains n ||
        match constValue? ds n with
        | some x => bindingAgrees file (constantNames (m.decls.take i)) (bigintTable (m.decls.take i)) n x d
        | none => false
    | none => true

/-- Check the facts about error classes that the proof needs: each class of
`classes` is the class its name means in `m`, and `c` offers exactly the
classes that `m` exports. `translateImport` and the translation of the
declaring file make both hold, so the checks refuse no valid program. -/
def checkClasses (m : Module) (s₁ c : Ctx) : TM Unit := do
  unless importedClassesAgree s₁.fileExports s₁.file m (s₁.errorClasses ++ s₁.importedClasses) do
    reject default "an imported error class does not match the class that its file declares"
  unless classExportsResolve c m do
    reject default "an exported error class does not match the class that its file offers"

/-- The declarations of `m`, translated. This is the translator as a function
from one syntax tree to another: `translate` parses the source before it and
prints the result after it. -/
def translateDecls (m : Module) : TM (List IR.Decl) := do
  let file := (← get).file
  let reserved := m.lines.flatMap fun line => line.2.flatten.filterMap fun
    | .ident name => some name
    | _ => none
  modify fun c => { c with
    borrows := Eval.moduleBorrows m ++ importBorrows c.fileExports c.file m,
    inlineReserved := reserved, inlinePrefixes := [], errorScope := m.decls,
    importedClasses := importedErrorClasses c.fileExports c.file m,
    liftedClasses := (throwingImports c.fileExports c.file m).flatMap fun f =>
      ((c.fileExports.lookup f).map (·.thrown)).getD [],
    liftSources := throwingImports c.fileExports c.file m }
  if let some (n, message) := duplicateExport? m then reject n.span message
  m.decls.forM fun decl => do
    if decl matches .errorClass _ _ _ _ then prepareInline decl else pure ()
  let errorShapes := (← get).inlineStructs.map StructInfo.inlineDecl
  let types ← translateErrorTypes m
  let s₁ ← get
  let classes := s₁.errorClasses ++ s₁.importedClasses
  prepareConstants m classes
  let decls ← m.decls.mapM
    (translateDeclWithInline m (Eval.hoistThrows m) (fun n => (errorClassFrom s₁.fileExports s₁.file m n).map (·.2))
      (Eval.guardTests m) classes)
  let c ← get
  -- `translateImport` has refused each import that this check would.
  unless importsKnown c.fileExports c.file m do
    reject default "an import names a file or a name that no translated file offers"
  unless exportsFaithful c m do
    reject default "an exported function borrows other parameters than its file's borrow list says"
  checkClasses m s₁ c
  -- The types that error fields of this file name, by name.
  let named := (c.errorClasses.flatMap fun k => k.fields.flatMap (·.2.declRefs)).filterMap fun r =>
    if r.file == file then some r.name else none
  let out := errorShapes ++ placeErrorTypes named types (insertInlineDecls decls c.inlinePrefixes)
  unless constantsFaithful file m out do
    reject default "a module constant has no output value that matches its initializer"
  -- Each call prints the name of its lift, so the printed lift must have the
  -- cases that the call's meaning uses.
  unless IR.liftsDeclared out do
    reject default "a call lifts its error with cases that the file's lift does not declare"
  return out

/-- The file's own types that a file importing from it needs: the exported
ones, and the private ones that an exported alias, interface, union or
function names, directly or through the fields of an interface or the
members of a union. A type names only the ones before it, so as many rounds
as the file has types find them all. -/
def Ctx.reachable (c : Ctx) : List DeclRef :=
  let own := (c.structs ++ c.inlineStructs).filter (·.file == c.file)
  let ownUnions := c.unions.filter (·.file == c.file)
  let roots := (c.aliases.filter fun a => a.exported && a.file == c.file).flatMap (·.type.declRefs) ++
    (c.constants.filter (·.file == c.file)).flatMap (·.type.declRefs) ++
    (own.filter (·.exported)).map (·.ref) ++
    (c.enums.filter fun e => e.exported && e.file == c.file).map (·.ref) ++
    (ownUnions.filter (·.exported)).map (·.ref) ++
    (c.functions.filter fun f => f.exported && f.file == c.file).flatMap
      fun f => (f.ret :: f.params).flatMap (·.declRefs) ++
    (c.errorClasses.filter fun k => k.exported && k.file == c.file).flatMap
      fun k => k.fields.flatMap (·.2.declRefs)
  let step (seen : List DeclRef) : List DeclRef :=
    seen ++ (own.filter fun i => seen.contains i.ref).flatMap (·.fields.flatMap (·.2.declRefs)) ++
      (ownUnions.filter fun u => seen.contains u.ref).flatMap (·.members.flatMap (·.2.declRefs))
  (List.range (own.length + ownUnions.length)).foldl (fun acc _ => step acc) roots

/-- The file's interfaces that a file importing from it needs the fields of.
The private ones keep `exported := false`, so no file can import them by
name. -/
def Ctx.reachableStructs (c : Ctx) : List StructInfo :=
  let reached := c.reachable
  (c.structs ++ c.inlineStructs).filter fun i => i.file == c.file && (i.exported || reached.contains i.ref)

/-- The file's literal unions that a file importing from it needs the strings
of. -/
def Ctx.reachableEnums (c : Ctx) : List EnumInfo :=
  let reached := c.reachable
  c.enums.filter fun e => e.file == c.file && (e.exported || reached.contains e.ref)

/-- The file's tagged unions that a file importing from it needs the members
of. -/
def Ctx.reachableUnions (c : Ctx) : List UnionInfo :=
  let reached := c.reachable
  c.unions.filter fun u => u.file == c.file && (u.exported || reached.contains u.ref)

/-- Type re-exports retain the defining file's type identity. They do not
bind names in the re-exporting file. -/
def Ctx.reexportSources (c : Ctx) (listed : List (List ImportName × String)) :
    List (List ImportName × ModuleExports) :=
  listed.filterMap fun (names, source) => do
    let file ← Eval.resolvePath c.file source
    let iface ← c.fileExports.lookup file
    return (names, iface)


/-- The file's own functions that it exports, each under the name that it
exports it as, which `Eval.exportedFunction` finds. A function exported as
another name, `export { f as g }`, is offered as `g` and keeps its own
declaration, so a call through `g` names the definition of `f`. -/
def Ctx.ownExports (c : Ctx) (m : Module) : List FnInfo :=
  (ownExportNames m).filterMap fun name => do
    let own ← Eval.exportedFunction m name
    let f ← c.functions.find? fun f => f.file == c.file && f.name == own
    some { f with name, declName := some own, exported := true }

/-- The functions that the file re-exports. Each keeps the file that declares
it, so a call through the re-export names that file's definition. The name
of each is one that the file does not export itself, and the file it comes
from, with the name that file exports it as, is the one that
`Eval.resolveExport` follows. -/
def Ctx.reexportedFunctions (c : Ctx) (m : Module) : List FnInfo :=
  (reexportValueNames m).filterMap fun name =>
    if (Eval.exportedFunction m name).isSome then none else do
      let (target, other) ← Eval.reexportSource c.file m name
      let iface ← c.fileExports.lookup target
      let g ← iface.function? other
      some (g.rename name)

/-- The string enums that the file re-exports, with the enum's own file, in
the same way. -/
def Ctx.reexportedEnums (c : Ctx) (m : Module) : List EnumInfo :=
  (reexportValueNames m).filterMap fun name =>
    if ((Eval.enumsOf m true).lookup name).isSome then none else do
      let (target, other) ← Eval.reexportSource c.file m name
      let iface ← c.fileExports.lookup target
      (iface.stringEnum? other).map fun (e, _) => e.rename name

/-- The declarations that the lists `listed` re-export with `type`, as the
files they name resolve them. `reexportsError?` lets only interfaces and type
aliases through. -/
def Ctx.reexportedTypes (c : Ctx) (listed : List (List ImportName × String)) : List DeclarationKind :=
  (c.reexportSources listed).flatMap fun (names, iface) =>
    names.filterMap fun n => if n.typeOnly then iface.resolve .type n.name else none

def Ctx.moduleExports (c : Ctx) (usesNumber : Bool) (numberVar : String)
    (listed : List (List ImportName × String) := []) (m : Module := ⟨[]⟩) : ModuleExports :=
  { entries := exportEntries
      (c.ownConstantExports m ++ c.reexportedConstants m)
      (c.ownExports m ++ c.reexportedFunctions m)
      (c.reachableStructs ++ (c.reexportedTypes listed).filterMap fun
        | .interface info => some info
        | _ => none)
      ((c.aliases.filter fun a => a.exported && a.file == c.file) ++
        (c.reexportedTypes listed).filterMap fun
          | .alias info => some info
          | _ => none)
      (c.reachableEnums ++ c.reexportedEnums m)
      c.reachableUnions
      (c.ownClassExports ++ c.reexportedClasses m) c.classExports,
    usesNumber, numberVar, target := c.target, errorClasses := !c.noThrown,
    thrown := c.thrownCases,
    sortObligations := c.sortObligations }

section
variable {c : Ctx} {usesNumber : Bool} {numberVar : String} {listed : List (List ImportName × String)}
  {m : Module}

/-- The functions that a file exports: its own, then the ones it re-exports. -/
theorem Ctx.moduleExports_functions :
    (c.moduleExports usesNumber numberVar listed m).functions = c.ownExports m ++ c.reexportedFunctions m :=
  functions_of_entries rfl

/-- The constants that a file exports: its own, then the ones it re-exports. -/
theorem Ctx.moduleExports_constants :
    (c.moduleExports usesNumber numberVar listed m).constants =
      c.ownConstantExports m ++ c.reexportedConstants m :=
  constants_of_entries rfl

/-- The constant that a value import of `name` from a file finds: the first of
its own constants and the ones it re-exports with that name. -/
theorem Ctx.moduleExports_constant? {name : String} :
    (c.moduleExports usesNumber numberVar listed m).constant? name =
      (c.ownConstantExports m ++ c.reexportedConstants m).find? (·.name == name) :=
  constant?_of_entries rfl

/-- The error classes that a file exports: its own, then the ones it re-exports. -/
theorem Ctx.moduleExports_classes :
    (c.moduleExports usesNumber numberVar listed m).classes = c.ownClassExports ++ c.reexportedClasses m :=
  classes_of_entries rfl

/-- The enums that a file exports, with the private ones that its types reach. -/
theorem Ctx.moduleExports_enums :
    (c.moduleExports usesNumber numberVar listed m).enums = c.reachableEnums ++ c.reexportedEnums m :=
  enums_of_entries rfl

end

def lineStarts (src : Array Char) : Array Nat := Id.run do
  let mut starts := #[0]
  let mut i := 0
  while i < src.size do
    let c := src[i]!
    if c == '\r' && src[i + 1]? == some '\n' then
      starts := starts.push (i + 2)
      i := i + 2
    else
      if c == '\n' || c == '\r' || c.toNat == 0x2028 || c.toNat == 0x2029 then
        starts := starts.push (i + 1)
      i := i + 1
  return starts

/-- Another file of the project, as the translation of a file that imports
from it needs it: the Lean module and the namespace of its translation, and
what it exports. -/
structure Dependency where
  module : String
  ns : String
  exports : ModuleExports
  /-- The files that it imports from, and the files that those import from. -/
  imports : List String := []

/-- The files that `m`, the module of `file`, imports from, in the order of its
imports, without repeats. -/
def importedFiles (file : String) (m : Module) : List String :=
  (m.decls.filterMap fun
    | .import _ _ source | .exports _ _ (some source) => Eval.resolvePath file source
    | _ => none).eraseDups

/-- The file that an import or a re-export of `source` in `file` reaches, with
the specifiers that the project resolved, `resolved`, applied first. -/
def importTargetFile (file : String) (resolved : List (String × String)) (source : String) :
    Option String :=
  Eval.resolvePath file ((resolved.lookup source).getD source)

/-- The ordinary classes that the imports and re-exports of `m`, the parsed
module of `file`, name, as the files `deps` offer them. The elaboration of `m`
replaces each with the class's parts. -/
def classImports (deps : List (String × Dependency)) (file : String)
    (resolved : List (String × String)) (m : Module) : List Elaborate.ImportedClass :=
  m.decls.flatMap fun
    | .import _ names source | .exports _ names (some source) => names.filterMap fun n => do
      let dep ← deps.lookup (← importTargetFile file resolved source)
      let info ← dep.exports.classExport? n.name
      pure ⟨source, info⟩
    | _ => []

/-- Refuse an import or a re-export from another file of the project that
names the constructor or a method of a class that the file exports. The file
exports these parts only so that the translation of an import of the class can
use them: the source exports the class, not its parts. -/
def checkClassParts (deps : List (String × Dependency)) (file : String)
    (resolved : List (String × String)) (m : Module) : Except String Unit := do
  for decl in m.decls do
    let (names, source) := match decl with
      | .import _ names source | .exports _ names (some source) => (names, source)
      | _ => ([], "")
    for n in names do
      let some dep := (importTargetFile file resolved source).bind (deps.lookup ·) | continue
      let classes := dep.exports.entries.filterMap fun d => match d.kind with
        | .class info => some info
        | _ => none
      if let some info := classes.find? fun info =>
          (info.parts n.span info.name).any fun p => !p.typeOnly && p.name == n.name then
        throw s!"{file}:{n.span.start.line}:{n.span.start.col}: '{n.name}' is a generated part of the class '{info.name}' that '{source}' exports; import the class '{info.name}' instead"

/-- The ordinary classes that `m`, the parsed module of `file`, offers: its
classes with `export`, the ones that its export lists name, and the ones that
it re-exports from the files `deps`. A rename with `as` keeps the class's
origin, but the class then has no type under the new name. -/
def classExportsOf (deps : List (String × Dependency)) (file : String)
    (resolved : List (String × String)) (m : Module) : List Elaborate.ClassExport :=
  let own := m.decls.filterMap fun | .classDecl d => some d | _ => none
  m.decls.flatMap fun
    | .classDecl d => if d.exported then [Elaborate.ClassExport.ofDecl file d d.name] else []
    | .exports _ names none => (names.filter (!·.typeOnly)).filterMap fun n =>
      (own.find? (·.name == n.name)).map fun d => Elaborate.ClassExport.ofDecl file d n.binding
    | .exports _ names (some source) => (names.filter (!·.typeOnly)).filterMap fun n => do
      let dep ← deps.lookup (← importTargetFile file resolved source)
      let info ← dep.exports.classExport? n.name
      pure { info with name := n.binding, typed := info.typed && n.binding == n.name }
    | _ => []

/-! ### Trust annotations

A trust annotation is a JSDoc comment, `/** @tolean trusted */`, right before
a type alias. It is an assumption that the author declares and Tolean does not
prove. The decision record `2026-11-30-trust-annotations.md` defines what it
means for each kind of type. -/

/-- Whether `c` is a space or a line break. -/
def isTrivia (c : Char) : Bool := c == ' ' || c == '\t' || c == '\n' || c == '\r'

/-- The block comments in `src` from `a` to `b`, a stretch that the lexer
read as trivia, so it holds only spaces, line breaks and comments: where each
starts and where it ends, after its `*/`. -/
def blockCommentsIn (src : Array Char) (a b : Nat) : List (Nat × Nat) := Id.run do
  let mut out := #[]
  let mut i := a
  let mut line := false
  let mut open_ : Option Nat := none
  for _ in [0:b - a] do
    if i < b then
      let c := src[i]!
      let next := src[i + 1]?.getD ' '
      match open_ with
      | some p =>
        if c == '*' && next == '/' then
          out := out.push (p, i + 2)
          open_ := none
          i := i + 2
        else i := i + 1
      | none =>
        if line then
          if c == '\n' || c == '\r' || c == '\u2028' || c == '\u2029' then line := false
          i := i + 1
        else if c == '/' && next == '/' then
          line := true
          i := i + 2
        else if c == '/' && next == '*' then
          open_ := some i
          i := i + 2
        else i := i + 1
  return out.toList

/-- The words of a JSDoc comment, without the `*` that starts each line. -/
def docWords (text : String) : List String :=
  ((text.splitToList isTrivia)).filter fun w => !w.isEmpty && w != "*"

/-- The type aliases that carry `/** @tolean trusted */`: each name and the
span of its type, which `translateType` reads as a trusted Record. Refuse an
annotation that is not `trusted`, `trusted` on a type that has no meaning for
it, and an `@tolean` anywhere else in the source, such as on a function or an
inline type. -/
def trustedAliases (file : String) (target : Edition) (src : Array Char) (starts : Array Nat)
    (m : Module) : Except String (List (String × Span)) := do
  let index (p : Pos) : Nat := (starts[p.line - 1]?.getD 0) + p.col - 1
  -- The comments come from the lexer's tokens: the text between two tokens
  -- is trivia, so a quote or a slash in a string or a regular expression
  -- literal never starts one.
  let tokens := match Syntax.lex (String.ofList src.toList) target with
    | .ok tokens => tokens.toList
    | .error _ => []
  let bounds := tokens.map fun t => (index t.span.start, index t.span.stop)
  let gaps := (0 :: bounds.map (·.2)).zip (bounds.map (·.1) ++ [src.size])
  let comments := gaps.flatMap fun (a, b) => blockCommentsIn src a b
  let mut trusted := #[]
  let mut docs : Array (Nat × Nat) := #[]
  for d in m.decls do
    let .typeAlias s _ name _ type := d | continue
    -- The JSDoc comment of the alias: the last comment before it, with only
    -- trivia and an `export` token between them.
    let start := index s.start
    let before := comments.filter fun (_, q) => q ≤ start
    let some (p, q) := before.getLast? | continue
    let between := tokens.filter fun t => q ≤ index t.span.start && index t.span.start < start
    unless between.all (fun t => String.ofList (src.extract (index t.span.start) (index t.span.stop)).toList == "export") do continue
    unless q - p ≥ 5 && src[p + 2]! == '*' do continue
    let text := String.ofList (src.extract (p + 3) (q - 2)).toList
    let _ :: rest := (docWords text).dropWhile (· != "@tolean") | continue
    let at_ := s!"{file}:{s.start.line}:{s.start.col}"
    match rest.head? with
    | some "trusted" =>
      if (rest.drop 1).contains "@tolean" then
        throw s!"{at_}: a type alias may carry only one @tolean annotation"
      -- For a string-keyed Record, trusted means own keys only. No other
      -- type has a meaning for it yet.
      match type with
      | .ref _ "Record" [.keyword _ "string", _]
        | .ref _ "Readonly" [.ref _ "Record" [.keyword _ "string", _]] => pure ()
      | _ => throw s!"{at_}: @tolean trusted applies only to a type alias of Record<string, V> or Readonly<Record<string, V>>"
      docs := docs.push (p, q)
      trusted := trusted.push (name, type.span)
    | other =>
      throw s!"{at_}: unknown annotation '@tolean {other.getD ""}'; the only one is '@tolean trusted'"
  -- Every other `@tolean` in a block comment is in the wrong place. A line
  -- comment may mention it freely. This check only refuses: which aliases
  -- are trusted is settled above.
  let tag := "@tolean".toList.toArray
  for (p, q) in comments do
    if docs.contains (p, q) then continue
    for i in [p:q] do
      if src.extract i (i + tag.size) == tag then
        let line := ((starts.toList.zipIdx.filter fun (s, _) => s ≤ i).map (·.2)).getLast?.getD 0
        let col := i - (starts[line]?.getD 0) + 1
        throw s!"{file}:{line + 1}:{col}: @tolean must be in a JSDoc comment, /** @tolean trusted */, right before a type alias"
  return trusted.toList

/-- The note that `translate` prints for a trusted alias, and that the
certificate repeats. -/
def trustNote (name : String) : String := s!"assumes trusted {name} (own keys only)"

/-- Parse and translate `source`, the TypeScript file `file`, which may import
from the files `deps`: the parsed module, the names that the printer needs,
the Tolean IR, and what the file exports. -/
def translateFile (file source : String) (target : Edition := .default)
    (deps : List (String × Dependency) := []) (resolved : List (String × String) := [])
    (project : Bool := false) :
    Except String (Module × IR.Names × List IR.Decl × ModuleExports) := do
  let parsed ← (parse source target).mapError (·.render file)
  -- A file with no dependencies imports no class parts.
  unless deps.isEmpty do checkClassParts deps file resolved parsed
  let m ← (Elaborate.run source target parsed (classImports deps file resolved parsed) project).mapError
    (fun message => file ++ ":" ++ message)
  let m := if resolved.isEmpty then m else
    { m with decls := m.decls.map fun
      | .import s names path => .import s names ((resolved.lookup path).getD path)
      | .exports s names (some path) => .exports s names (some ((resolved.lookup path).getD path))
      | d => d }
  let src := source.toList.toArray
  let trusted ← trustedAliases file target src (lineStarts src) m
  -- Every identifier in the source, at any level. A Lean name in this list is
  -- written from the root, and the number type parameter avoids it.
  let idents := match Syntax.lex source target with
    | .ok tokens => tokens.toList.filterMap fun (t : Syntax.Token) => match t.kind with
      | .ident name => some name
      | _ => none
    | .error _ => []
  let numberVar := ("N" :: (List.range 1000).map (s!"N{· + 1}")).find? (!idents.contains ·)
  let imported := (importedFiles file m).filterMap fun f => (deps.lookup f).map (f, ·)
  -- A file that imports from a generic file is generic too, so that it has a
  -- number type to pass.
  let usesNumber := moduleUsesNumber m || imported.any (·.2.exports.usesNumber)
  let names : IR.Names :=
    { clashes := IR.leanNames.map (·.1) |>.filter idents.contains,
      typeParam := numberVar.getD "N", generic := usesNumber, file,
      -- Every file before this one, not only the ones it imports: a type can
      -- reach it through the field types of an imported interface.
      imported := deps.map fun (f, d) =>
        (f, { ns := d.ns, generic := d.exports.usesNumber, typeParam := d.exports.numberVar }) }
  let ctx : Ctx :=
    { file, target, src, lineStarts := lineStarts src, fuel := 4 * src.size + 4,
      trusted := trusted.map (·.2),
      inlineFiles := imported.flatMap fun (f, d) => f :: d.imports,
      fileExports := deps.map fun (f, d) => (f, d.exports),
      classExports := classExportsOf deps file resolved parsed }
  match (translateDecls m).run ctx with
  | .error e _ => .error e
  | .ok decls ctx' =>
    let required := decls.flatMap fun (d : IR.Decl) => match d with
      | .function _ _ _ body => bodySortObligations body
      | _ => []
    let required := required.eraseDupsBy (fun a b => SortObligation.key a.span == SortObligation.key b.span)
    let ctx' := { ctx' with sortObligations := required }
    -- Array entries introduce number indices even when the source never
    -- names a number. Check the IR so map entries stay nongeneric.
    let usesNumber := usesNumber || decls.any (tolean.IR.Decl.anyOp (· == .arrayEntries))
    let names := { names with generic := usesNumber }
    return (m, names, decls,
      (ctx'.withExports (exportListed m)).moduleExports usesNumber names.typeParam (reexportListed m) m)

/-- Parse and translate `source`, the TypeScript file `file`: the parsed
module, the names that the printer needs, and the Tolean IR. -/
def translateTree (file source : String) (target : Edition := .default) :
    Except String (Module × IR.Names × List IR.Decl) := do
  let (m, names, decls, _) ← translateFile file source target
  return (m, names, decls)

/-- A TypeScript file, translated to a Lean file. -/
structure Translated where
  lean : String
  /-- What the file exports. -/
  exports : ModuleExports
  /-- The files that it imports from, and the files that those import from.
  Its meaning depends on them all. -/
  imports : List String
  /-- One note for each trust annotation, such as
  `assumes trusted Counts (own keys only)`. `translate` prints them. -/
  notes : List String := []

/-- Translate `source`, the TypeScript file `file`, to a Lean file whose
definitions are in namespace `ns`, for code that runs on the edition
`target`. `deps` are the files it may import from. -/
def translateWith (file source ns : String) (target : Edition := .default)
    (deps : List (String × Dependency) := []) (resolved : List (String × String) := [])
    (project : Bool := false) :
    Except String Translated := do
  let (m, names, decls, iface) ← translateFile file source target deps resolved project
  let src := source.toList.toArray
  let notes := match trustedAliases file target src (lineStarts src) m with
    | .ok aliases => aliases.map (trustNote ·.1)
    | .error _ => []
  -- Inside `namespace A.B`, Lean finds a plain name in `A.B` and `A` first.
  -- So a file whose namespace is, or holds, another file's would let that
  -- file's declarations capture the plain names that the output writes, such
  -- as `decide`, and two files with one namespace collide outright.
  let inside (a b : String) : Bool := a == b || a.startsWith (b ++ ".")
  if let some (f, d) := deps.find? fun (_, d) => inside ns d.ns || inside d.ns ns then
    throw s!"{file}: its namespace {ns} and the namespace {d.ns} of {f} nest; set namespace for one of them"
  -- The printer writes a declaration of another file with that file's
  -- namespace, so it must know the file. The translator only names files it
  -- sees, and this check keeps a later change from printing a bare name.
  if let some r := (decls.flatMap IR.Decl.refs).find? fun r =>
      !IR.isDictionaryRef r && r.file != file && (deps.lookup r.file).isNone then
    throw s!"{file}: the output names '{r.name}' of '{r.file}', a file that it does not see"
  let imports := (importedFiles file m).filterMap fun f => (deps.lookup f).map (s!"import {·.module}")
  -- A string is a `JSString`, which the output names only in a file that
  -- uses strings, so only such a file imports it.
  let usesString := decls.any (IR.Decl.usesString IR.ExprExt.usesString)
  -- The same for a map, which is a `JSMap`.
  let usesMap := decls.any (IR.Decl.usesMap IR.ExprExt.onMap)
  -- And for the bitwise operators on bigints, which `JSBigInt` defines.
  let usesBigInt := decls.any (IR.Decl.anyOp IR.ExprExt.onBigInt)
  -- And for dates, which `JSDate` models.
  let usesDate := decls.any (IR.Decl.mentions (· == .date) IR.ExprExt.onDate)
  let usesRegExp := decls.any (IR.Decl.mentions (· == .regexp) IR.ExprExt.onRegExp)
  let usesNullish := decls.any fun d => ((d.print names).splitOn "JSNullish").length > 1
  -- A function that can throw returns `Except JSError R`, and `JSError`
  -- holds a string.
  let throws := decls.any fun
    | .function _ _ (.except ..) _ | .errors .. => true
    | _ => false
  let hasReturningLoop := decls.any fun
    | .function _ _ _ body => body.hasReturningLoop
    | _ => false
  let header :=
    (if hasReturningLoop then ["import tolean.Runtime.LoopResult"] else []) ++
    (if iface.sortObligations.isEmpty then [] else ["import tolean.TypeScript.Spec.Eval"]) ++
    (if usesDate then ["import tolean.TypeScript.Spec.Date"]
     else if names.generic then ["import tolean.TypeScript.Spec.Number"] else []) ++
    (if throws then ["import tolean.TypeScript.Spec.Error"]
     else if usesString then ["import tolean.TypeScript.Spec.String"] else []) ++
    (if usesBigInt then ["import tolean.TypeScript.Spec.BigInt"] else []) ++
    (if usesMap then ["import tolean.TypeScript.Map"] else []) ++
    (if decls.any (fun d => d.refs.any IR.isDictionaryRef) then
      ["import tolean.TypeScript.Spec.Record"] else []) ++
    (if usesRegExp then ["import tolean.TypeScript.Spec.RegExp"] else []) ++
    (if usesNullish then ["import tolean.TypeScript.Spec.Nullish"] else []) ++
    (if decls.any (IR.Decl.recursive names.file) then ["import tolean.TypeScript.Decreasing"] else []) ++
    imports ++
    (if names.generic || usesString || throws || usesMap || usesBigInt || usesDate || usesRegExp || usesNullish then
      ["", "open tolean.TypeScript"]
     else if imports.isEmpty then [] else [""])
  let obligations := iface.sortObligations.map fun o =>
    let binders := o.scope.map fun (n, t) => s!"({tolean.IR.identName n} : {t.print names})"
    s!"-- tolean sort obligation: {ns}.{SortObligation.key o.span}\n" ++
    s!"def {SortObligation.name o.span} : Prop :=\n" ++
    s!"  ∀ \{{names.typeParam} : Type} [_root_.tolean.TypeScript.JSNumber {names.typeParam}] [_root_.tolean.TypeScript.SafeIntLaws {names.typeParam}] " ++
    s!"{" ".intercalate binders},\n" ++
    s!"    _root_.tolean.TypeScript.Eval.Consistent (fun ({tolean.IR.identName o.param} {tolean.IR.identName o.other} : {o.elem.print names}) => ({o.body.print names} : {names.typeParam}))"
  let text := "\n".intercalate
    ([s!"-- Generated by tolean {version} for {target.name} from {file}. Do not edit."] ++
      (notes.map (s!"-- tolean: " ++ ·)) ++
      header ++
      [s!"namespace {ns}", "", "\n\n".intercalate
        ((if decls.any (· matches .const ..) then
            decls.filter (fun d => !(d matches .function ..)) ++
              decls.filter (· matches .function ..)
          else decls).map (·.print names) ++ obligations),
        "", s!"end {ns}", ""])
  let chain := (importedFiles file m).flatMap fun f => f :: ((deps.lookup f).map (·.imports)).getD []
  return { lean := text, exports := iface, imports := chain.eraseDups, notes }

/-- Translate `source`, the TypeScript file `file`, to a Lean file whose
definitions are in namespace `ns`, for code that runs on the edition
`target`. -/
def translate (file source ns : String) (target : Edition := .default) :
    Except String String :=
  (·.lean) <$> translateWith file source ns target

end tolean.TypeScript.Translate
