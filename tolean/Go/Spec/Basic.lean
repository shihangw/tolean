/-!
The model of Go values that code generated from Go imports. Proofs assume
only what this file states, so review it with care.

- `int` and `int64` are `Int`, and every arithmetic result passes through
  `wrap64`, which wraps it into the 64-bit range as Go does.
- `error` is `Option GoError`: `none` is `nil`. Tolean models only how an error
  was made (a sentinel from `errors.New`, or `fmt.Errorf` with a leading `%w`)
  and drops the message text of `fmt.Errorf`.
- `context.Context` carries nothing: translated code only passes it along, so
  no theorem can depend on what it holds.
-/
namespace tolean.Go

/-- Go's `int64` wraps around on overflow. -/
def wrap64 (x : Int) : Int := (x + 2 ^ 63) % 2 ^ 64 - 2 ^ 63

theorem wrap64_of_range {x : Int} (lo : -2 ^ 63 ≤ x) (hi : x < 2 ^ 63) : wrap64 x = x := by
  unfold wrap64
  rw [Int.emod_eq_of_lt (by omega) (by omega)]
  omega

/-- The kinds of run-time panics that the model has (Go specification,
"Run-time panics"). The specification says which operations panic and that the
value of the panic is a `runtime.Error`. It defines no text for that error, so
the model has none. -/
inductive Panic where
  | indexOutOfRange
  | sliceOutOfRange
  | makeSliceSize
  | nilDereference
  | nilMapWrite
  | divideByZero
  | negativeShift
  | sliceToArray
deriving DecidableEq, Repr, Inhabited

/-! ### Strings as bytes

A Go string is a sequence of bytes. The translation keeps a Go string as a
Lean `String`, whose bytes are its UTF-8 encoding, and every string that the
proved subset can make is valid UTF-8. The functions below read those bytes,
as Go's `len`, indexing and orders do. -/

/-- The bytes of a string: its UTF-8 encoding. -/
def bytes (s : String) : List UInt8 := s.toUTF8.toList

/-- `len(s)`: the number of bytes of `s`. It is irreducible: otherwise a
unification can encode a literal string while `simp` rewrites around it,
which exhausts the recursion depth (#416). -/
@[irreducible] def byteLen (s : String) : Int := (bytes s).length

theorem byteLen_eq (s : String) : byteLen s = (bytes s).length := by
  unfold byteLen; rfl

/-- `s[i]`: the byte at index `i`, as an integer. An index out of range gives
`0`, and the translation tests the index first (`indexFault`). -/
def byteAt (s : String) (i : Int) : Int := ((bytes s).getD i.toNat 0).toNat

/-- `a < b` on strings: the lexicographic order of their bytes. -/
def strLt (a b : String) : Bool := decide (bytes a < bytes b)

/-- `a <= b` on strings. -/
def strLe (a b : String) : Bool := decide (bytes a ≤ bytes b)

/-- `a > b` on strings. -/
def strGt (a b : String) : Bool := decide (bytes a > bytes b)

/-- `a >= b` on strings. -/
def strGe (a b : String) : Bool := decide (bytes a ≥ bytes b)

/-- The panic that `s[i]` causes, or `none` when `i` is in range. -/
def indexFault (s : String) (i : Int) : Option Panic :=
  if 0 ≤ i ∧ i < byteLen s then none else some .indexOutOfRange

/-- `len(xs)` of a slice: its number of elements. -/
def sliceLen {α : Type _} (xs : List α) : Int := xs.length

/-- `xs[i]` of a slice: the element at index `i`. An index out of range gives
`z`, the zero value of the element type, and the translation tests the index
first (`sliceFault`). -/
def sliceAt {α : Type _} (xs : List α) (i : Int) (z : α) : α := xs.getD i.toNat z

/-- Integer division or remainder (Go specification, "Integer operators").
The caller passes `Int.tdiv` or `Int.tmod`. Go panics for a zero divisor. -/
def checkedDivision {m : Type → Type} [Monad m] [MonadExceptOf Panic m]
    (op : Int → Int → Int) (a b : Int) : m Int :=
  if b == 0 then throw Panic.divideByZero else pure (wrap64 (op a b))

/-- Go specification, "Integer operators". A negative count panics. On a
64-bit signed integer a larger count than 64 changes no more bits. -/
def checkedShift {m : Type → Type} [Monad m] [MonadExceptOf Panic m]
    (left : Bool) (x n : Int) : m Int := do
  if n < 0 then throw Panic.negativeShift
  let k := min 64 n.toNat
  return if left then wrap64 (x * 2 ^ k) else x / 2 ^ k

/-- `s[i]` as a step that can panic (Go specification, "Index expressions"). -/
def checkedByte {m : Type → Type} [Monad m] [MonadExceptOf Panic m]
    (s : String) (i : Int) : m Int :=
  if let some p := indexFault s i then throw p else pure (byteAt s i)

/-- `xs[i] = v` on a slice: the list with `v` at index `i`. An index out of
range leaves the list as it is, and the translation tests the index first
(`sliceFault`). -/
def sliceSet {α : Type _} (xs : List α) (i : Int) (v : α) : List α :=
  if 0 ≤ i then xs.set i.toNat v else xs

/-- The panic that `xs[i]` causes on a slice, or `none` when `i` is in range. -/
def sliceFault {α : Type _} (xs : List α) (i : Int) : Option Panic :=
  if 0 ≤ i ∧ i < sliceLen xs then none else some .indexOutOfRange

/-- `xs[a:]` of a slice: the elements from index `a` on. A low bound out of
range gives the list as it is, and the translation tests the bound first
(`sliceFromFault`). -/
def sliceFrom {α : Type _} (xs : List α) (a : Int) : List α := xs.drop a.toNat

/-- The panic that `xs[a:]` causes on a slice, or `none` when
`0 ≤ a ≤ len(xs)`. -/
def sliceFromFault {α : Type _} (xs : List α) (a : Int) : Option Panic :=
  if 0 ≤ a ∧ a ≤ sliceLen xs then none else some .sliceOutOfRange

/-- Go specification, "Conversions from slice to array or array pointer".
An array value copies the first n elements. The check uses the length,
not the capacity. A conversion to an array pointer would share storage. -/
def checkedArray {m : Type → Type} [Monad m] [MonadExceptOf Panic m] {α : Type}
    (n : Nat) (xs : List α) : m (Vector α n) :=
  if h : n ≤ xs.length then
    pure ⟨(xs.take n).toArray, by simp [Nat.min_eq_left h]⟩
  else throw Panic.sliceToArray

/-- The simple slice expression with no high bound (Go specification,
"Slice expressions"). The default high bound is the length, not the capacity. -/
def checkedSuffix {m : Type → Type} [Monad m] [MonadExceptOf Panic m] {α : Type}
    (xs : List α) (i : Int) : m (List α) :=
  if let some p := sliceFromFault xs i then throw p else pure (sliceFrom xs i)

/-- `xs[i]` of a slice, as a step that panics when `i` is out of range. The
translation uses it outside the proved subset. -/
def index {m : Type _ → Type _} {α : Type _} [Monad m] [MonadExceptOf Panic m]
    (xs : List α) (i : Int) : m α :=
  match if 0 ≤ i then xs[i.toNat]? else none with
  | some x => pure x
  | none => throw Panic.indexOutOfRange

/-- `xs[i] = v` on a slice, as a step that panics when `i` is out of range. -/
def indexSet {m : Type _ → Type _} {α : Type _} [Monad m] [MonadExceptOf Panic m]
    (xs : List α) (i : Int) (v : α) : m (List α) :=
  if 0 ≤ i ∧ i < sliceLen xs then pure (xs.set i.toNat v)
  else throw Panic.indexOutOfRange

/-- `make([]T, n)`, where `z` is the zero value of `T`. Go also panics when
the slice is too large for the memory, which this does not model. -/
def makeSlice {m : Type _ → Type _} {α : Type _} [Monad m] [MonadExceptOf Panic m]
    (n : Int) (z : α) : m (List α) :=
  if 0 ≤ n then pure (List.replicate n.toNat z)
  else throw Panic.makeSliceSize

/-- `make([]T, 0, n)`, where `xs` is the empty slice. As with `makeSlice`, a
capacity too large for the memory is not modeled. -/
def makeEmpty {m : Type _ → Type _} {α : Type _} [Monad m] [MonadExceptOf Panic m]
    (n : Int) (xs : List α) : m (List α) :=
  if 0 ≤ n then pure xs else throw Panic.makeSliceSize

/-- `sort.SliceStable(xs, less)`. Elements that `less` puts in neither order
keep their places. -/
def sortStable {α : Type _} (less : α → α → Bool) (xs : List α) : List α :=
  xs.mergeSort fun a b => !less b a

/-- The values `a`, `a + 1`, and so on, below `b`: the values that the counter
of `for i := a; i < b; i++` takes. The list is empty when `b ≤ a`. -/
def upTo (a b : Int) : List Int := (List.range (b - a).toNat).map fun (k : Nat) => a + k

/-- The values `a`, `a - 1`, and so on, above `b`: the values that the counter
of `for i := a; i > b; i--` takes. The list is empty when `a ≤ b`. -/
def downTo (a b : Int) : List Int := (List.range (a - b).toNat).map fun (k : Nat) => a - k

/-- The value `m`. The output of a failed check writes `Go.after c m` so that
it evaluates `c`, the expression that Go was evaluating, before it panics with
`m`. -/
def after {α β : Sort _} (_ : α) (m : β) : β := m

/-- How an error value was made. -/
inductive GoError where
  /-- `errors.New(text)`. -/
  | sentinel (text : String)
  /-- `fmt.Errorf("%w…", inner, …)`; the rest of the message is not modeled. -/
  | wrapped (inner : Option GoError)
  /-- The one error that the package-level variable `name` holds from its
  initializer `errors.New(text)`. Each call of `errors.New` returns a
  distinct value, even for the same text (package `errors`, `New`), and the
  package calls this one once, so the name identifies the value. -/
  | named (name text : String)
deriving Repr, Inhabited

/-- Equality of the ways two errors were made. -/
def GoError.decEq : (a b : GoError) → Decidable (a = b)
  | .sentinel a, .sentinel b =>
    if h : a = b then isTrue (by rw [h]) else isFalse (by simp [h])
  | .wrapped none, .wrapped none => isTrue rfl
  | .wrapped (some a), .wrapped (some b) =>
    match GoError.decEq a b with
    | isTrue h => isTrue (by rw [h])
    | isFalse h => isFalse (by simp [h])
  | .named a x, .named b y =>
    if h : a = b ∧ x = y then isTrue (by rw [h.1, h.2]) else isFalse (by simpa using h)
  | .wrapped none, .wrapped (some _) | .wrapped (some _), .wrapped none
  | .sentinel _, .wrapped _ | .wrapped _, .sentinel _
  | .named .., .sentinel _ | .named .., .wrapped _
  | .sentinel _, .named .. | .wrapped _, .named .. => isFalse (by simp)

instance : DecidableEq GoError := GoError.decEq

/-- Go's `error`; `none` is `nil`. -/
abbrev error := Option GoError

/-- Calling Error on a nil interface panics (Go specification, "Selectors").
Only for a discarded message in the abstract error model. -/
def checkError {m : Type → Type} [Monad m] [MonadExceptOf Panic m] (e : error) : m Unit :=
  if e.isNone then throw Panic.nilDereference else pure ()

/-- `errors.New(text)`: a new error, which is not `nil`. -/
def errorsNew (text : String) : error := some (.sentinel text)

/-- The error of the package-level variable `name`, which `errors.New(text)`
initializes. It equals no error that another call made. -/
def errorNamed (name text : String) : error := some (.named name text)

/-- `e == nil` for an error `e`. -/
def isNil (e : error) : Bool := e.isNone

/-- `fmt.Errorf` whose format starts with `%w` and whose first argument is
`inner`. -/
def errorf (inner : error) : error := some (.wrapped inner)

/-- Go's `context.Context`. -/
structure Context where
deriving Inhabited

end tolean.Go
