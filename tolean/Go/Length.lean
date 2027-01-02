import tolean.Go.Spec.Basic

/-! Go specification, “Length and capacity”: `len` returns an `int`. A Lean
list can be longer than any Go slice. Give these extra inputs the largest
length the target can represent, rather than wrapping to a negative number. -/

namespace tolean.Go

private def capped (bits n : Nat) : Nat := min n (2 ^ (bits - 1) - 1)

/-- The length of a slice on a target with 64-bit `int`. -/
def len (xs : List α) : Int64 := Int64.ofNat (capped 64 xs.length)

/-- The length of a slice on a target with 32-bit `int`. -/
def len32 (xs : List α) : Int32 := Int32.ofNat (capped 32 xs.length)

/-- String lengths count bytes, not Unicode code points. -/
def stringLen (s : String) : Int64 := len (bytes s)
def stringLen32 (s : String) : Int32 := len32 (bytes s)

theorem len_toInt (xs : List α) : (len xs).toInt = (min xs.length (2^63 - 1) : Nat) := by
  apply Int64.toInt_ofNat_of_lt
  unfold capped; omega

theorem len32_toInt (xs : List α) : (len32 xs).toInt = (min xs.length (2^31 - 1) : Nat) := by
  apply Int32.toInt_ofNat_of_lt
  unfold capped; omega

theorem len_eq_zero (xs : List α) : len xs = 0 ↔ xs = [] := by
  rw [← Int64.toInt_inj, len_toInt, Int64.toInt_zero, ← List.length_eq_zero_iff]
  omega

theorem len32_eq_zero (xs : List α) : len32 xs = 0 ↔ xs = [] := by
  rw [← Int32.toInt_inj, len32_toInt, Int32.toInt_zero, ← List.length_eq_zero_iff]
  omega

theorem len_nonneg (xs : List α) : 0 ≤ len xs := by
  rw [Int64.le_iff_toInt_le, Int64.toInt_zero, len_toInt]; omega

theorem len_le_length (xs : List α) : (len xs).toInt ≤ xs.length := by
  rw [len_toInt]; omega

-- An index below the capped length is safe even when the list is longer.
theorem len_index {xs : List α} {i : Int64} (lo : 0 ≤ i) (hi : i < len xs) :
    i.toInt.toNat < xs.length := by
  rw [Int64.le_iff_toInt_le, Int64.toInt_zero] at lo
  rw [Int64.lt_iff_toInt_lt] at hi
  have := len_le_length xs
  omega

theorem len_of_le {xs : List α} (h : xs.length ≤ 2^63 - 1) : (len xs).toInt = xs.length := by
  rw [len_toInt, Nat.min_eq_left h]

theorem len_map (f : α → β) (xs : List α) : len (xs.map f) = len xs := by
  rw [← Int64.toInt_inj, len_toInt, List.length_map, len_toInt]

theorem len_append (xs ys : List α) (h : xs.length + ys.length ≤ 2^63 - 1) :
    len (xs ++ ys) = len xs + len ys := by
  rw [← Int64.toInt_inj, Int64.toInt_add, len_toInt, len_toInt, len_toInt, List.length_append]
  rw [Int.bmod_eq_of_le] <;> omega

theorem len_append_singleton (xs : List α) (x : α) (h : len xs < Int64.maxValue) :
    len (xs ++ [x]) = len xs + 1 := by
  rw [Int64.lt_iff_toInt_lt, len_toInt, Int64.toInt_maxValue] at h
  rw [len_append xs [x] (by rw [List.length_singleton]; omega)]
  rfl

theorem len_cons (x : α) (xs : List α) (h : len xs < Int64.maxValue) :
    len (x :: xs) = len xs + 1 := by
  rw [← len_append_singleton xs x h, ← Int64.toInt_inj, len_toInt, len_toInt,
    List.length_cons, List.length_append, List.length_singleton]

theorem len32_nonneg (xs : List α) : 0 ≤ len32 xs := by
  rw [Int32.le_iff_toInt_le, Int32.toInt_zero, len32_toInt]; omega

theorem len32_le_length (xs : List α) : (len32 xs).toInt ≤ xs.length := by
  rw [len32_toInt]; omega

theorem len32_index {xs : List α} {i : Int32} (lo : 0 ≤ i) (hi : i < len32 xs) :
    i.toInt.toNat < xs.length := by
  rw [Int32.le_iff_toInt_le, Int32.toInt_zero] at lo
  rw [Int32.lt_iff_toInt_lt] at hi
  have := len32_le_length xs
  omega

theorem len32_of_le {xs : List α} (h : xs.length ≤ 2^31 - 1) : (len32 xs).toInt = xs.length := by
  rw [len32_toInt, Nat.min_eq_left h]

theorem len32_map (f : α → β) (xs : List α) : len32 (xs.map f) = len32 xs := by
  rw [← Int32.toInt_inj, len32_toInt, List.length_map, len32_toInt]

theorem len32_append (xs ys : List α) (h : xs.length + ys.length ≤ 2^31 - 1) :
    len32 (xs ++ ys) = len32 xs + len32 ys := by
  rw [← Int32.toInt_inj, Int32.toInt_add, len32_toInt, len32_toInt, len32_toInt, List.length_append]
  rw [Int.bmod_eq_of_le] <;> omega

theorem len32_append_singleton (xs : List α) (x : α) (h : len32 xs < Int32.maxValue) :
    len32 (xs ++ [x]) = len32 xs + 1 := by
  rw [Int32.lt_iff_toInt_lt, len32_toInt, Int32.toInt_maxValue] at h
  rw [len32_append xs [x] (by rw [List.length_singleton]; omega)]
  rfl

theorem len32_cons (x : α) (xs : List α) (h : len32 xs < Int32.maxValue) :
    len32 (x :: xs) = len32 xs + 1 := by
  rw [← len32_append_singleton xs x h, ← Int32.toInt_inj, len32_toInt, len32_toInt,
    List.length_cons, List.length_append, List.length_singleton]

end tolean.Go
