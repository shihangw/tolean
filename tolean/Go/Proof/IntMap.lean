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

/-- Write back the contents of a live map to its own address. Nil has
no address. The agreement lemmas require a matching reference and map. -/
def writeBack (s : Memory.Store) (r : Option Nat) (m : IntMap) : Memory.Store :=
  match r, m with
  | some a, .live es => s.set a (.map (es.map encode))
  | _, _ => s

theorem writeBack_other {a : Nat} (ha : r ≠ some a) :
    (writeBack s r m)[a]? = s[a]? := by
  cases r with
  | none => rfl
  | some b =>
    cases m with
    | nil => rfl
    | live es => exact List.getElem?_set_ne (fun e => ha (congrArg some e))

/-- A write to nil gives the same panic. A successful write leaves the
store and the new map value in agreement. -/
theorem set_agrees (h : Represents s r m) (k v : Int) :
    match MapOp.set.eval m k v with
    | .error p => Memory.mapSet s r (.int k) (.int v) = some (.error p)
    | .ok m' => Memory.mapSet s r (.int k) (.int v) = some (.ok (writeBack s r m')) ∧
        Represents (writeBack s r m') r m' := by
  cases h with
  | nil => rfl
  | @live a es hs =>
    have ha : a < s.length := (List.getElem?_eq_some_iff.mp hs).1
    refine ⟨?_, .live ?_⟩
    · simp [Memory.mapSet, Memory.entries, hs, put_entries, writeBack]
    · simp [writeBack, ha]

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
    let m' := MapOp.delete.eval m k
    Memory.mapDelete s r (.int k) = some (writeBack s r m') ∧ Represents (writeBack s r m') r m' := by
  cases h with
  | nil => exact ⟨rfl, .nil⟩
  | @live a es hs =>
    have ha : a < s.length := (List.getElem?_eq_some_iff.mp hs).1
    refine ⟨?_, .live ?_⟩
    · simp [Memory.mapDelete, Memory.entries, hs, erase_entries, writeBack, MapOp.eval, delete]
    · simp [writeBack, MapOp.eval, delete, ha]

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

/-- Maps that start at nil or empty and change only by writes and deletions
have at most one entry per key (Go specification, "Map types"). -/
def Distinct : IntMap → Prop
  | .nil => True
  | .live es => (es.map Prod.fst).Nodup

theorem nil_distinct : Distinct MapOp.nil.eval := trivial

theorem make_distinct : Distinct MapOp.make.eval := List.nodup_nil

private theorem mem_put (es : List (Int × Int)) (j k v : Int) :
    j ∈ (put k v es).map Prod.fst ↔ j = k ∨ j ∈ es.map Prod.fst := by
  induction es with
  | nil => simp [put]
  | cons e es ih =>
    obtain ⟨a, w⟩ := e
    by_cases h : k = a
    · subst a; simp [put]
    · simp [put, h, ih, or_left_comm]

theorem put_distinct {es : List (Int × Int)} (h : (es.map Prod.fst).Nodup) (k v : Int) :
    ((put k v es).map Prod.fst).Nodup := by
  induction es with
  | nil => simp [put]
  | cons e es ih =>
    obtain ⟨a, w⟩ := e
    simp only [List.map_cons, List.nodup_cons] at h
    by_cases he : k = a
    · subst a; simpa [put] using h
    · simp [put, he, mem_put, Ne.symm he, h.1, ih h.2]

theorem Distinct.set (hd : Distinct m) {k v : Int} {m' : IntMap}
    (h : MapOp.set.eval m k v = .ok m') : Distinct m' := by
  cases m with
  | nil => cases h
  | live es => cases h; exact put_distinct hd k v

private theorem mem_erase {es : List (Int × Int)} (h : (es.map Prod.fst).Nodup) (j k : Int) :
    j ∈ (erase k es).map Prod.fst ↔ j ≠ k ∧ j ∈ es.map Prod.fst := by
  induction es with
  | nil => simp [erase]
  | cons e es ih =>
    obtain ⟨a, w⟩ := e
    simp only [List.map_cons, List.nodup_cons] at h
    by_cases he : k = a
    · subst a; by_cases hj : j = k <;> simp [erase, hj, h.1]
    · by_cases hj : j = a
      · subst j; simp [erase, he, Ne.symm he]
      · simp [erase, he, hj, ih h.2]

theorem erase_distinct {es : List (Int × Int)} (h : (es.map Prod.fst).Nodup) (k : Int) :
    ((erase k es).map Prod.fst).Nodup := by
  induction es with
  | nil => simp [erase]
  | cons e es ih =>
    obtain ⟨a, w⟩ := e
    simp only [List.map_cons, List.nodup_cons] at h
    by_cases he : k = a
    · subst a; simpa [erase] using h.2
    · simp [erase, he, mem_erase h.2, h.1, ih h.2]

theorem Distinct.delete (h : Distinct m) (k : Int) : Distinct (MapOp.delete.eval m k) := by
  cases m with
  | nil => trivial
  | live es => exact erase_distinct h k

theorem lookup_delete (h : Distinct m) (k : Int) :
    MapOp.lookup.eval (MapOp.delete.eval m k) k = (0, false) := by
  cases m with
  | nil => rfl
  | live es =>
    have hn : (erase k es).lookup k = none := by
      rw [List.lookup_eq_none_iff]
      intro e he
      exact bne_iff_ne.mpr fun eq => (mem_erase h e.1 k |>.mp (List.mem_map_of_mem he)).1 eq.symm
    simp [MapOp.eval, lookup, find, delete, hn]

theorem lookup_set_other {k j v : Int} {m' : IntMap} (h : MapOp.set.eval m k v = .ok m')
    (hne : j ≠ k) : MapOp.lookup.eval m' j = MapOp.lookup.eval m j := by
  cases m with
  | nil => cases h
  | live es =>
    cases h
    have read : (put k v es).lookup j = es.lookup j := by
      induction es with
      | nil => simp [put, List.lookup, hne]
      | cons e es ih =>
        obtain ⟨a, w⟩ := e
        by_cases he : k = a
        · subst a; simp [put, List.lookup, beq_eq_false_iff_ne.mpr hne]
        · simp [put, List.lookup, he, ih]
    simp only [MapOp.eval, lookup, find, read]

theorem lookup_delete_other {k j : Int} (hne : j ≠ k) :
    MapOp.lookup.eval (MapOp.delete.eval m k) j = MapOp.lookup.eval m j := by
  cases m with
  | nil => rfl
  | live es =>
    have read : (erase k es).lookup j = es.lookup j := by
      induction es with
      | nil => rfl
      | cons e es ih =>
        obtain ⟨a, w⟩ := e
        by_cases he : k = a
        · subst a; simp [erase, List.lookup, beq_eq_false_iff_ne.mpr hne]
        · simp [erase, List.lookup, he, ih]
    simp only [MapOp.eval, lookup, find, delete, read]

end tolean.Go.IntMap
