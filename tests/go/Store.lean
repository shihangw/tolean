import tolean.Go.Spec.Store

/-! The store follows the Go specification: slices share their array, `append`
writes in place while the capacity allows it, and maps and pointers share what
they refer to. Each example names the Go code that it runs. -/
open tolean.Go.Memory

private def ints (xs : List Int) : List Val := xs.map .int

/-- The elements of a slice, when they are all integers. -/
private def read (m : Store) (s : Option SliceRef) : Option (List Int) := do
  (← elems m s).mapM fun
    | .int i => some i
    | _ => none

/-- `s := []int{1, 2, 3, 4}`. -/
private def start : SliceRef × Store := newSlice [] (ints [1, 2, 3, 4]) 4

/-- The value of a run that does not panic. -/
private def value {α : Type} : tolean.Core.Res Panic α → Option α
  | some (.ok a) => some a
  | _ => none

/-- The panic of a run. -/
private def panicOf {α : Type} : tolean.Core.Res Panic α → Option Panic
  | some (.error e) => some e
  | _ => none

-- `t := s[1:3]; t[0] = 9`: `s` is `[1 9 3 4]`.
#guard (do
  let (s, m) := start
  let t ← value (reslice (some s) (some 1) (some 3) none)
  let m ← value (setIndex m t 0 (.int 9))
  return (← read m (some s), ← read m t)) == some ([1, 9, 3, 4], [9, 3])

-- `t := s[:2]; u := append(t, 9)`: the capacity of `t` is 4, so `s[2]` is 9.
#guard (do
  let (s, m) := start
  let t ← value (reslice (some s) none (some 2) none)
  let (u, m) ← append m (.int 0) 0 t (ints [9])
  return (← read m (some s), ← read m u)) == some ([1, 2, 9, 4], [1, 2, 9])

-- `t := s[:2:2]; u := append(t, 9)`: the capacity of `t` is 2, so `s` keeps its
-- elements, for every capacity that the implementation picks.
#guard [0, 1, 5].all fun spare => (do
  let (s, m) := start
  let t ← value (reslice (some s) none (some 2) (some 2))
  let (u, m) ← append m (.int 0) spare t (ints [9])
  return (← read m (some s), ← read m u, sliceCap u)) == some ([1, 2, 3, 4], [1, 2, 9], 3 + spare)

-- `t := s[:2]; t[:4]`: a high bound can exceed the length up to the capacity.
#guard (do
  let (s, m) := start
  let t ← value (reslice (some s) none (some 2) none)
  read m (← value (reslice t none (some 4) none))) == some [1, 2, 3, 4]

-- `s[:5]`, `s[3:2]` and `s[-1:]` panic.
#guard panicOf (reslice (some start.1) none (some 5) none) == some .sliceOutOfRange
#guard panicOf (reslice (some start.1) (some 3) (some 2) none) == some .sliceOutOfRange
#guard panicOf (reslice (some start.1) (some (-1)) none none) == some .sliceOutOfRange

-- A `nil` slice stays `nil` under `s[:]` and `append(s)`, and `s[0]` panics.
#guard value (reslice none none none none) == some none
#guard (append [] (.int 0) 0 none []).map (·.1) == some none
#guard panicOf (index [] none 0) == some .indexOutOfRange

-- `make([]int, 2, 3)`, and the sizes that panic.
#guard (do
  let (s, m) ← value (makeSlice [] (.int 0) 2 3)
  return (← read m (some s), s.cap)) == some ([0, 0], 3)
#guard panicOf (makeSlice [] (.int 0) (-1) 3) == some .makeSliceSize
#guard panicOf (makeSlice [] (.int 0) 4 3) == some .makeSliceSize

-- `copy(s[1:], s)`: the source and the target overlap.
#guard (do
  let (s, m) := start
  let t ← value (reslice (some s) (some 1) none none)
  let (n, m) ← copy m t (some s)
  return (n, ← read m (some s))) == some (3, [1, 1, 2, 3])

-- `p := &x.f; *p = 7` changes the field `f` of `x`, and a copy of `x` keeps its own.
#guard (do
  let (x, m) := alloc [] (.var (.strct [("e", .int 1), ("f", .int 2)]))
  let (y, m) := alloc m (.var (← load m { addr := x }))
  let m ← value (assignDeref m (.int 7) (some { addr := x, path := [.field "f"] }))
  let field a := load m { addr := a, path := [.field "f"] }
  match field x, field y with
  | some (.int a), some (.int b) => return (a, b)
  | _, _ => none) == some (7, 2)
#guard panicOf (deref [] none) == some .nilDereference

-- `p == q`: the same variable, two variables, and two variables of size zero.
#guard (do
  let (x, m) := alloc [] (.var (.int 1))
  let (y, m) := alloc m (.var (.int 1))
  return (← eqPtr m (some ⟨x, []⟩) (some ⟨x, []⟩), ← eqPtr m (some ⟨x, []⟩) (some ⟨y, []⟩))) ==
  some (true, false)
#guard eqPtr [.var (.strct []), .var (.strct [])] (some ⟨0, []⟩) (some ⟨1, []⟩) == none

-- A comparison of structs or arrays stops at the first difference, so the later
-- pair of pointers, which has no answer, does not matter. It does when the
-- first parts are equal.
private def empties : Store := [.var (.strct []), .var (.strct [])]
private def withPtr (i : Int) (a : Nat) : List Val := [.int i, .ptr (some ⟨a, []⟩)]
#guard eqVal empties (.strct (["a", "p"].zip (withPtr 1 0)))
  (.strct (["a", "p"].zip (withPtr 2 1))) == some false
#guard eqVal empties (.array (withPtr 1 0)) (.array (withPtr 2 1)) == some false
#guard eqVal empties (.array (withPtr 1 0)) (.array (withPtr 1 1)) == none

-- `t := make(map[string]int); u := t; u["a"] = 1; u["a"] = 2`: `t` has one entry.
#guard (do
  let (t, m) := makeMap []
  let m ← value (mapSet m (some t) (.str "a") (.int 1))
  let m ← value (mapSet m (some t) (.str "a") (.int 2))
  let some (.int v) ← mapGet m (some t) (.str "a") | none
  let missing ← mapGet m (some t) (.str "b")
  let gone ← mapDelete m (some t) (.str "a")
  return (v, missing.isNone, ← mapLen m (some t), ← mapLen gone (some t))) ==
  some (2, true, 1, 0)

-- A `nil` map reads as empty, accepts `delete`, and panics on a write.
#guard (mapGet [] none (.str "a")).map (·.isNone) == some true
#guard (mapDelete [] none (.str "a")).isSome
#guard panicOf (mapSet [] none (.str "a") (.int 1)) == some .nilMapWrite
