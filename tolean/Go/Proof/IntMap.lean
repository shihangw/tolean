import tolean.Go.IR.IntMap
import tolean.Go.Spec.Store

/-!
The integer map operations agree with the store on evaluated operands.
An update preserves the relation at the same address. No program theorem
uses it yet.
-/
namespace tolean.Go.IntMap

open IR (MapOp)

def encode (e : Int × Int) : Memory.Val × Memory.Val := (.int e.1, .int e.2)

/-- Nil requires a nil reference. Even an empty live map needs an address. -/
inductive Represents (s : Memory.Store) : Option Nat → IntMap → Prop where
  | nil : Represents s none .nil
  | live {a es} (h : s[a]? = some (.map (es.map encode))) : Represents s (some a) (.live es)

theorem nil_agrees (s : Memory.Store) : Represents s none MapOp.nil.eval := .nil

theorem make_agrees (s : Memory.Store) :
    (Memory.makeMap s).1 = s.length ∧
    Represents (Memory.makeMap s).2 (some (Memory.makeMap s).1) MapOp.make.eval := by
  refine ⟨rfl, .live ?_⟩
  simp [Memory.makeMap, Memory.alloc]

variable {s : Memory.Store} {r : Option Nat} {m : IntMap}

theorem len_agrees (h : Represents s r m) :
    (Memory.mapLen s r).map Int.ofNat = some (MapOp.len.eval m) := by
  cases h with
  | nil => rfl
  | live hs => simp [Memory.mapLen, Memory.entries, hs, MapOp.eval, len]

private theorem get_entries (s : Memory.Store) (k : Int) (es : List (Int × Int)) :
    Memory.lookupKey s (.int k) (es.map encode) = some ((es.lookup k).map Memory.Val.int) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨j, w⟩ := e
    cases he : k == j <;> simp [Memory.lookupKey, Memory.eqVal, encode, List.lookup, he, ih]

theorem get_agrees (h : Represents s r m) (k : Int) :
    Memory.mapGet s r (.int k) = some ((m.find k).map Memory.Val.int) := by
  cases h with
  | nil => rfl
  | live hs => simp [Memory.mapGet, Memory.entries, hs, find, get_entries]

/-- A missing entry reads as zero, with a false second result. -/
theorem lookup_agrees (h : Represents s r m) (k : Int) :
    (Memory.mapGet s r (.int k)).map (fun v => (v.getD (.int 0), v.isSome)) =
      some (.int (MapOp.index.eval m k), (MapOp.lookup.eval m k).2) := by
  rw [get_agrees h]
  simp only [MapOp.eval, lookup]
  cases m.find k <;> rfl

private theorem put_entries (s : Memory.Store) (k v : Int) (es : List (Int × Int)) :
    Memory.insertKey s (.int k) (.int v) (es.map encode) = some ((put k v es).map encode) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨j, w⟩ := e
    cases he : k == j <;> simp [Memory.insertKey, Memory.eqVal, encode, put, he, ih]

/-- A write to nil gives the same panic. A successful write leaves the
store and the new map value in agreement. -/
theorem set_agrees (h : Represents s r m) (k v : Int) :
    match MapOp.set.eval m k v with
    | .error p => Memory.mapSet s r (.int k) (.int v) = some (.error p)
    | .ok m' => ∃ s', Memory.mapSet s r (.int k) (.int v) = some (.ok s') ∧ Represents s' r m' := by
  cases h with
  | nil => rfl
  | @live a es hs =>
    have ha : a < s.length := (List.getElem?_eq_some_iff.mp hs).1
    refine ⟨s.set a (.map ((put k v es).map encode)), ?_, .live ?_⟩
    · simp [Memory.mapSet, Memory.entries, hs, put_entries]
    · simp [ha]

private theorem put_length (k v : Int) (es : List (Int × Int)) (h : (es.lookup k).isSome) :
    (put k v es).length = es.length := by
  induction es with
  | nil => simp [List.lookup] at h
  | cons e es ih =>
    obtain ⟨j, w⟩ := e
    cases he : k == j <;> simp [put, List.lookup, he] at h ⊢
    exact ih (by simpa using h)

theorem replace_len (k v : Int) (h : (MapOp.lookup.eval m k).2) :
    ∃ m', MapOp.set.eval m k v = .ok m' ∧ MapOp.len.eval m' = MapOp.len.eval m := by
  cases m with
  | nil => cases h
  | live es =>
    refine ⟨_, rfl, ?_⟩
    exact congrArg Int.ofNat (put_length k v es h)

private theorem erase_entries (s : Memory.Store) (k : Int) (es : List (Int × Int)) :
    Memory.removeKey s (.int k) (es.map encode) = some ((erase k es).map encode) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨j, w⟩ := e
    cases he : k == j <;> simp [Memory.removeKey, Memory.eqVal, encode, erase, he, ih]

theorem delete_agrees (h : Represents s r m) (k : Int) :
    ∃ s', Memory.mapDelete s r (.int k) = some s' ∧ Represents s' r (MapOp.delete.eval m k) := by
  cases h with
  | nil => exact ⟨s, rfl, .nil⟩
  | @live a es hs =>
    have ha : a < s.length := (List.getElem?_eq_some_iff.mp hs).1
    refine ⟨s.set a (.map ((erase k es).map encode)), ?_, .live ?_⟩
    · simp [Memory.mapDelete, Memory.entries, hs, erase_entries]
    · simp [ha]

/-- Reading the key after a successful write gives the new value, even
when it is zero. -/
theorem lookup_set {k v : Int} {m' : IntMap} (h : MapOp.set.eval m k v = .ok m') :
    MapOp.lookup.eval m' k = (v, true) := by
  cases m with
  | nil => cases h
  | live es =>
    cases h
    have read : (put k v es).lookup k = some v := by
      induction es with
      | nil => simp [put]
      | cons e es ih =>
        obtain ⟨j, w⟩ := e
        cases he : k == j <;> simp [put, List.lookup, he, ih]
    simp [MapOp.eval, lookup, find, read]

end tolean.Go.IntMap
