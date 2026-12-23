import tolean.Go.Spec.Basic
import tolean.Core.Except

/-!
The memory of a Go program: the store that slices, pointers and maps share.

The interpreter in `Spec/Eval.lean` keeps a slice as a list of its own, so it
cannot say that two slices share an array. This file models the sharing. No
interpreter uses it yet, so no theorem about a translated program depends on
it. Step 2 of `docs/plans/go-proofs.md` says how the two come together.

Each rule follows the Go specification, and the comments name the section.

- A *variable* is a storage location for a value (Go specification,
  "Variables"). The elements of an array and the fields of a struct are
  locations too, so a `Place` is an address and a path from it.
- An address is never used twice. A Go program cannot observe that memory is
  freed, so the model never frees it.
- A panic is a kind, not a text. The specification says which operations
  panic and does not say what the message is.
- Where the specification leaves a choice open, the operation takes the
  choice as an argument. A claim about the program must hold for all of them.
-/
namespace tolean.Go.Memory

open tolean.Core (Res)

/-- One step from a location to a location inside it. -/
inductive Step where
  | field (name : String)
  | elem (index : Nat)
deriving DecidableEq, Repr

/-- A location: the variable at `addr`, or the part of it that `path`
reaches, outermost step first. `&x.f` is the address of `x` with the path
`[.field "f"]`. -/
structure Place where
  addr : Nat
  path : List Step := []
deriving DecidableEq, Repr

/-- A slice that is not `nil` (Go specification, "Slice types"): a contiguous
segment of the array at `array`. The segment starts at the index `offset`
of the array, and `cap` counts the elements from there on that the slice can
be extended to. -/
structure SliceRef where
  array : Place
  offset : Nat
  len : Nat
  cap : Nat
deriving DecidableEq, Repr

/-- A Go value. A struct and an array contain their parts, so an assignment
copies them. A slice, a pointer and a map refer to the store, so an
assignment shares what they refer to. `none` is `nil`. -/
inductive Val where
  | int (i : Int)
  | bool (b : Bool)
  | str (s : String)
  | strct (fields : List (String × Val))
  | array (elems : List Val)
  | slice (ref : Option SliceRef)
  | ptr (target : Option Place)
  | map (addr : Option Nat)
  | err (e : tolean.Go.error)
deriving Inhabited, Repr

/-- What an address holds: a variable, or the entries of a map, whose
elements have no location of their own (Go specification, "Address
operators"). The order of the entries means nothing. -/
inductive Object where
  | var (v : Val)
  | map (entries : List (Val × Val))
deriving Inhabited, Repr

/-- The objects of a program. The object at address `n` is the one at index
`n`. -/
abbrev Store := List Object

/-- The run-time panics of the store and of integer operators (Go
specification, "Run-time panics"). -/
inductive Panic where
  | indexOutOfRange
  | sliceOutOfRange
  | makeSliceSize
  | nilDereference
  | nilMapWrite
  | divideByZero
  | negativeShift
deriving DecidableEq, Repr

/-! ### Locations -/

/-- Change the first field named `f`. -/
def setField (f : String) (w : Val) : List (String × Val) → Option (List (String × Val))
  | [] => none
  | (g, v) :: rest =>
    if f == g then some ((g, w) :: rest) else (setField f w rest).map ((g, v) :: ·)

/-- The part of a value that one step reaches. -/
def Val.child : Val → Step → Option Val
  | .strct fields, .field f => fields.lookup f
  | .array elems, .elem i => elems[i]?
  | _, _ => none

/-- The value with another part at one step. -/
def Val.setChild : Val → Step → Val → Option Val
  | .strct fields, .field f, w => (setField f w fields).map .strct
  | .array elems, .elem i, w => if i < elems.length then some (.array (elems.set i w)) else none
  | _, _, _ => none

/-- The part of a value at the end of a path. -/
def Val.get : Val → List Step → Option Val
  | v, [] => some v
  | v, s :: path => do (← v.child s).get path

/-- The value with another part at the end of a path. -/
def Val.put : Val → List Step → Val → Option Val
  | _, [], w => some w
  | v, s :: path, w => do v.setChild s (← (← v.child s).put path w)

/-- The value that a location holds. -/
def load (m : Store) (p : Place) : Option Val :=
  match m[p.addr]? with
  | some (.var v) => v.get p.path
  | _ => none

/-- The store after an assignment to a location. -/
def store (m : Store) (p : Place) (w : Val) : Option Store :=
  match m[p.addr]? with
  | some (.var v) => (v.put p.path w).map fun v' => m.set p.addr (.var v')
  | _ => none

/-- A new object, and its address. -/
def alloc (m : Store) (o : Object) : Nat × Store := (m.length, m ++ [o])

/-! ### Pointers -/

/-- `*p` (Go specification, "Address operators"): a `nil` pointer panics. -/
def deref (m : Store) : Option Place → Res Panic Val
  | none => .fail .nilDereference
  | some p => Res.lift (load m p)

/-- `*p = w`. -/
def assignDeref (m : Store) (w : Val) : Option Place → Res Panic Store
  | none => .fail .nilDereference
  | some p => Res.lift (store m p w)

/-! ### Slices -/

/-- `len(s)`, which is 0 for `nil` (Go specification, "Length and
capacity"). -/
def sliceLen : Option SliceRef → Nat
  | none => 0
  | some s => s.len

/-- `cap(s)`, which is 0 for `nil`. -/
def sliceCap : Option SliceRef → Nat
  | none => 0
  | some s => s.cap

/-- The location of the element `i` of a slice. -/
def SliceRef.place (s : SliceRef) (i : Nat) : Place :=
  { s.array with path := s.array.path ++ [.elem (s.offset + i)] }

/-- The location of `s[i]` (Go specification, "Index expressions"): the index
must be at least 0 and below the length. A `nil` slice has length 0. -/
def elemPlace (s : Option SliceRef) (i : Int) : Res Panic Place :=
  match s with
  | none => .fail .indexOutOfRange
  | some r => if 0 ≤ i ∧ i < r.len then .ok (r.place i.toNat) else .fail .indexOutOfRange

/-- `s[i]`. -/
def index (m : Store) (s : Option SliceRef) (i : Int) : Res Panic Val :=
  (elemPlace s i).andThen fun p => Res.lift (load m p)

/-- `s[i] = w`. Every slice that contains this location sees the change. -/
def setIndex (m : Store) (s : Option SliceRef) (i : Int) (w : Val) : Res Panic Store :=
  (elemPlace s i).andThen fun p => Res.lift (store m p w)

/-- The elements of a slice, in order. -/
def elems (m : Store) : Option SliceRef → Option (List Val)
  | none => some []
  | some s => (List.range s.len).mapM fun i => load m (s.place i)

/-- `s[low:high:max]` on a slice (Go specification, "Slice expressions"). A
missing `low` is 0, a missing `high` is the length, and a missing `max` is
the capacity. The indices are in range when `0 <= low <= high <= max <= cap(s)`,
so `high` can exceed the length. The result shares the array, and it is `nil`
when the operand is. -/
def reslice (s : Option SliceRef) (low high max : Option Int) : Res Panic (Option SliceRef) :=
  let lo := low.getD 0
  let hi := high.getD (sliceLen s)
  let mx := max.getD (sliceCap s)
  if 0 ≤ lo ∧ lo ≤ hi ∧ hi ≤ mx ∧ mx ≤ sliceCap s then
    .ok (s.map fun r =>
      { r with offset := r.offset + lo.toNat, len := (hi - lo).toNat, cap := (mx - lo).toNat })
  else .fail .sliceOutOfRange

/-- A slice of a new array with `elems`, of length `len`. -/
def newSlice (m : Store) (elems : List Val) (len : Nat) : SliceRef × Store :=
  let (a, m') := alloc m (.var (.array elems))
  ({ array := { addr := a }, offset := 0, len := len, cap := elems.length }, m')

/-- `make([]T, len, cap)`, where `zero` is the zero value of `T` (Go
specification, "Making slices, maps and channels"). A negative length and a
length above the capacity panic. The limit of the memory is not modeled. -/
def makeSlice (m : Store) (zero : Val) (len cap : Int) : Res Panic (SliceRef × Store) :=
  if 0 ≤ len ∧ len ≤ cap then .ok (newSlice m (List.replicate cap.toNat zero) len.toNat)
  else .fail .makeSliceSize

/-- Assign `ws` to the elements of `s` from the index `i` on, which can go
past the length. -/
def writeFrom (m : Store) (s : SliceRef) (i : Nat) : List Val → Option Store
  | [] => some m
  | w :: ws => do writeFrom (← store m (s.place i) w) s (i + 1) ws

/-- `append(s, ws...)` (Go specification, "Appending to and copying slices").
When the capacity is large enough, the result shares the array of `s`, and
the new values overwrite what the array holds after the length. Otherwise the
result has a new array. The specification says only that the new array is
large enough, so `spare` is the capacity that the implementation adds, and
`zero` fills it. -/
def append (m : Store) (zero : Val) (spare : Nat) (s : Option SliceRef) (ws : List Val) :
    Option (Option SliceRef × Store) :=
  if sliceLen s + ws.length ≤ sliceCap s then
    match s with
    | none => some (none, m)
    | some r => do return (some { r with len := r.len + ws.length }, ← writeFrom m r r.len ws)
  else do
    let old ← elems m s
    let (r, m') := newSlice m (old ++ ws ++ List.replicate spare zero) (sliceLen s + ws.length)
    return (some r, m')

/-- `copy(dst, src)` (Go specification, "Appending to and copying slices"): the
number of elements copied is the smaller length. The two can overlap, so the
values are read before the first write. -/
def copy (m : Store) (dst src : Option SliceRef) : Option (Nat × Store) := do
  let vs := (← elems m src).take (sliceLen dst)
  match dst with
  | none => return (0, m)
  | some d => return (vs.length, ← writeFrom m d 0 vs)

/-! ### Equality -/

mutual

/-- The type of this value has size zero (Go specification, "Size and
alignment guarantees"): a struct or an array whose parts all have. -/
def Val.zeroSize : Val → Bool
  | .strct fields => zeroSizeFields fields
  | .array elems => zeroSizeList elems
  | _ => false

def zeroSizeFields : List (String × Val) → Bool
  | [] => true
  | (_, v) :: rest => v.zeroSize && zeroSizeFields rest

def zeroSizeList : List Val → Bool
  | [] => true
  | v :: rest => v.zeroSize && zeroSizeList rest

end

/-- `p == q` on pointers (Go specification, "Comparison operators"): they are
equal when they point to the same variable or are both `nil`. Pointers to
distinct variables of size zero may or may not be equal, so they have no
answer here. -/
def eqPtr (m : Store) : Option Place → Option Place → Option Bool
  | some p, some q =>
    if p = q then some true
    else do
      let v ← load m p
      if v.zeroSize then none else some false
  | p, q => some (p.isNone && q.isNone)

mutual

/-- `a == b` on two values of the same type (Go specification, "Comparison
operators"). Slices and maps compare only with `nil`, which is a separate test,
so they have no answer. Two errors that are not `nil` compare by an identity
that the model does not hold yet. -/
def eqVal (m : Store) : Val → Val → Option Bool
  | .int a, .int b => some (a == b)
  | .bool a, .bool b => some (a == b)
  | .str a, .str b => some (a == b)
  | .ptr a, .ptr b => eqPtr m a b
  | .strct a, .strct b => eqFields m a b
  | .array a, .array b => eqList m a b
  | .err a, .err b => if a.isNone || b.isNone then some (a.isNone && b.isNone) else none
  | _, _ => none

/-- Structs are equal when their fields are. Blank fields do not count. The
fields are compared in source order, and the comparison stops at the first
two that differ, so a later pair without an answer does not matter. -/
def eqFields (m : Store) : List (String × Val) → List (String × Val) → Option Bool
  | [], [] => some true
  | (f, a) :: as, (g, b) :: bs =>
    if f != g then none
    else if f == "_" then eqFields m as bs
    else do if ← eqVal m a b then eqFields m as bs else return false
  | _, _ => none

/-- Arrays are equal when their elements are, compared in the order of their
indices up to the first two that differ. -/
def eqList (m : Store) : List Val → List Val → Option Bool
  | [], [] => some true
  | a :: as, b :: bs => do if ← eqVal m a b then eqList m as bs else return false
  | _, _ => none

end

/-! ### Maps -/

/-- The element for a key. The outer `none` means that two keys have no
answer to `==`. -/
def lookupKey (m : Store) (k : Val) : List (Val × Val) → Option (Option Val)
  | [] => some none
  | (k', v) :: rest => do if ← eqVal m k k' then return some v else lookupKey m k rest

/-- The entries with `v` for the key `k`. -/
def insertKey (m : Store) (k v : Val) : List (Val × Val) → Option (List (Val × Val))
  | [] => some [(k, v)]
  | (k', v') :: rest => do
    if ← eqVal m k k' then return (k', v) :: rest
    else return (k', v') :: (← insertKey m k v rest)

/-- The entries without the key `k`. -/
def removeKey (m : Store) (k : Val) : List (Val × Val) → Option (List (Val × Val))
  | [] => some []
  | (k', v') :: rest => do
    if ← eqVal m k k' then return rest else return (k', v') :: (← removeKey m k rest)

/-- The entries of a map. A `nil` map has none (Go specification, "Map
types"). -/
def entries (m : Store) : Option Nat → Option (List (Val × Val))
  | none => some []
  | some a =>
    match m[a]? with
    | some (.map es) => some es
    | _ => none

/-- `make(map[K]V)`. -/
def makeMap (m : Store) : Nat × Store := alloc m (.map [])

/-- `v, ok := t[k]` (Go specification, "Index expressions"): `none` inside when
the map has no such key, and then `t[k]` is the zero value. -/
def mapGet (m : Store) (t : Option Nat) (k : Val) : Option (Option Val) := do
  lookupKey m k (← entries m t)

/-- `t[k] = v`: assigning to an element of a `nil` map panics. -/
def mapSet (m : Store) (t : Option Nat) (k v : Val) : Res Panic Store :=
  match t with
  | none => .fail .nilMapWrite
  | some a => Res.lift do
    let es ← entries m t
    return m.set a (.map (← insertKey m k v es))

/-- `delete(t, k)` (Go specification, "Deletion of map elements"): it does
nothing when the map is `nil` or has no such key. -/
def mapDelete (m : Store) (t : Option Nat) (k : Val) : Option Store :=
  match t with
  | none => some m
  | some a => do
    let es ← entries m t
    return m.set a (.map (← removeKey m k es))

/-- `len(t)`. -/
def mapLen (m : Store) (t : Option Nat) : Option Nat := (entries m t).map List.length

/-! ### Laws

These say that the store behaves as memory does. They are proved, so they
need no review. -/

theorem lookup_setField {f : String} {w : Val} : ∀ {fields fields' : List (String × Val)},
    setField f w fields = some fields' → fields'.lookup f = some w
  | [], _, h => by simp [setField] at h
  | (g, v) :: rest, _, h => by
    simp only [setField] at h
    split at h
    · next e => cases h; simp [List.lookup, e]
    · next e =>
      obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp h
      have e' : (f == g) = false := by simpa using e
      simp [List.lookup, e', lookup_setField hr]

theorem Val.child_setChild {v v' w : Val} {s : Step} (h : v.setChild s w = some v') :
    v'.child s = some w := by
  cases v <;> cases s <;> simp only [Val.setChild, reduceCtorEq] at h
  · obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp h
    exact lookup_setField hr
  · split at h
    · next hi => cases h; simp [Val.child, hi]
    · cases h

theorem Val.get_put {w : Val} : ∀ {path : List Step} {v v' : Val},
    v.put path w = some v' → v'.get path = some w
  | [], _, _, h => by simpa [Val.put, Val.get] using h.symm
  | s :: path, v, v', h => by
    simp only [Val.put, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨c, _, c', hc, h⟩ := h
    simp [Val.get, Val.child_setChild h, Val.get_put hc]

theorem Val.get_append (q : List Step) : ∀ (p : List Step) (v : Val),
    v.get (p ++ q) = (v.get p).bind (·.get q)
  | [], v => by simp [Val.get]
  | s :: p, v => by
    cases h : v.child s <;> simp [Val.get, h, Val.get_append q p]

/-- An assignment to an element keeps the other elements of the array. -/
theorem Val.get_put_elem {w : Val} {i j : Nat} (ne : i ≠ j) : ∀ {path : List Step} {v v' : Val},
    v.put (path ++ [.elem i]) w = some v' →
      v'.get (path ++ [.elem j]) = v.get (path ++ [.elem j])
  | [], v, v', h => by
    simp only [List.nil_append, Val.put, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨_, _, _, _, h⟩ := h
    cases v <;> simp only [Val.setChild, reduceCtorEq] at h
    split at h
    · cases h; simp [Val.get, Val.child, List.getElem?_set_ne ne]
    · cases h
  | s :: path, v, v', h => by
    simp only [List.cons_append, Val.put, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨c, hc, c', hp, h⟩ := h
    simp [Val.get, Val.child_setChild h, hc, Val.get_put_elem ne hp]

/-- A location holds the value that was assigned to it last. -/
theorem load_store {m m' : Store} {p : Place} {w : Val} (h : store m p w = some m') :
    load m' p = some w := by
  unfold store at h
  split at h
  · next v hv =>
    obtain ⟨v', hp, rfl⟩ := Option.map_eq_some_iff.mp h
    have hl : p.addr < m.length := (List.getElem?_eq_some_iff.mp hv).1
    simp [load, hl, Val.get_put hp]
  · cases h

/-- An assignment keeps every variable at another address. -/
theorem load_store_of_addr_ne {m m' : Store} {p q : Place} {w : Val}
    (h : store m p w = some m') (ne : p.addr ≠ q.addr) : load m' q = load m q := by
  unfold store at h
  split at h
  · obtain ⟨v', _, rfl⟩ := Option.map_eq_some_iff.mp h
    simp [load, List.getElem?_set_ne ne]
  · cases h

/-- An assignment to an element keeps the other elements of a slice. -/
theorem load_store_elem {m m' : Store} {s : SliceRef} {i j : Nat} {w : Val}
    (h : store m (s.place i) w = some m') (ne : i ≠ j) :
    load m' (s.place j) = load m (s.place j) := by
  unfold store at h
  split at h
  · next v hv =>
    obtain ⟨v', hp, rfl⟩ := Option.map_eq_some_iff.mp h
    have hl : s.array.addr < m.length := (List.getElem?_eq_some_iff.mp hv).1
    have hv : m[s.array.addr]? = some (.var v) := hv
    have old : load m (s.place j) = v.get (s.array.path ++ [.elem (s.offset + j)]) := by
      simp only [load, SliceRef.place, hv]
    rw [old, ← Val.get_put_elem (show s.offset + i ≠ s.offset + j by omega) hp]
    simp [load, SliceRef.place, hl]
  · cases h

/-- A new object changes no location that holds a value. -/
theorem load_alloc {m : Store} {o : Object} {p : Place} {v : Val} (h : load m p = some v) :
    load (alloc m o).2 p = some v := by
  have hl : p.addr < m.length := by
    rcases Nat.lt_or_ge p.addr m.length with hl | hl
    · exact hl
    · simp [load, List.getElem?_eq_none hl] at h
  simpa [load, alloc, List.getElem?_append_left hl] using h

/-- After `s[i] = w`, every slice whose element `j` is the same location reads
`w` there. -/
theorem index_setIndex {m m' : Store} {s t : Option SliceRef} {i j : Int} {p : Place} {w : Val}
    (hs : elemPlace s i = .ok p) (ht : elemPlace t j = .ok p)
    (h : setIndex m s i w = .ok m') : index m' t j = .ok w := by
  simp only [setIndex, hs, Res.andThen_ok, Res.lift_eq_ok] at h
  simp [index, ht, load_store h]

/-- An `append` beyond the capacity changes no location that holds a value. -/
theorem load_append_grow {m m' : Store} {zero : Val} {spare : Nat} {s r : Option SliceRef}
    {ws : List Val} {p : Place} {v : Val} (full : sliceCap s < sliceLen s + ws.length)
    (h : append m zero spare s ws = some (r, m')) (hp : load m p = some v) :
    load m' p = some v := by
  simp only [append, if_neg (Nat.not_le.mpr full), Option.bind_eq_bind,
    Option.bind_eq_some_iff] at h
  obtain ⟨old, _, h⟩ := h
  cases h
  exact load_alloc hp

end tolean.Go.Memory
