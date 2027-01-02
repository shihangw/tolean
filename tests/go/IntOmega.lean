import tolean.Go.IntOmega
import Lean.Util.CollectAxioms

namespace IntOmegaTest

-- A loop may count up to the bound, not past it.
theorem inc (i n : Int64) (h : i < n) : i + 1 ≤ n := by int64_omega

theorem strict (i : Int64) (h : i < Int64.maxValue) : i < i + 1 := by int64_omega

theorem overflow : Int64.maxValue + 1 = Int64.minValue := by int64_omega

theorem cancel (x : Int64) : x + 1 - 1 = x := by int64_omega

theorem negMin : -Int64.minValue = Int64.minValue := by int64_omega

theorem twice (x : Int64) (a : 0 ≤ x) (b : x ≤ 100) : x * 2 ≤ 200 := by int64_omega

theorem sum (x y : Int64) (a : 0 ≤ x) (b : x ≤ 500) (c : 0 ≤ y) (d : y ≤ 20) :
    0 ≤ x + y ∧ x + y ≤ 520 := by int64_omega

theorem index (i : Int64) (xs : List Int64) (a : 0 ≤ i) (b : i.toInt < xs.length) :
    i.toNatClampNeg < xs.length := by int64_omega

theorem length (xs : List Int64) (h : xs.length < 2^63) :
    (Int64.ofNat xs.length).toInt = xs.length := by int64_omega

theorem read (i : Int64) (xs : List Int64) (a : 0 ≤ i) (b : i < Int64.ofNat xs.length)
    (c : xs.length < 2^63) : i.toNatClampNeg < xs.length := by int64_omega

theorem step (i n : Int64) (a : 0 ≤ i) (b : i < n) :
    0 ≤ i + 1 ∧ i + 1 ≤ n := by int64_omega

theorem down (x y : Int64) (h : y < x) : y ≤ x - 1 := by int64_omega

theorem half (x : Int64) (h : 0 ≤ x) : 0 ≤ x / 2 ∧ x / 2 ≤ x := by int64_omega

theorem midpoint (x y : Int64) (a : 0 ≤ x) (b : x ≤ y) :
    x ≤ x + (y - x) / 2 ∧ x + (y - x) / 2 ≤ y := by int64_omega

theorem abs (x : Int64) (h : x ≠ Int64.minValue) :
    0 ≤ (if x < 0 then -x else x) := by int64_omega

theorem upper (x y : Int64) : x ≤ max x y := by int64_omega

theorem lower (x y : Int64) : min x y ≤ y := by int64_omega

theorem clamp (x n : Int64) (h : 0 ≤ n) :
    0 ≤ min n (max 0 x) ∧ min n (max 0 x) ≤ n := by int64_omega

theorem branch (x n : Int64) (h : (decide (0 ≤ x) && decide (x < n)) = true) :
    decide (x + 1 ≤ n) = true := by int64_omega

theorem outside (x : Int64) (h : (decide (x < 0) || decide (x > 10)) = false) :
    0 ≤ x ∧ x ≤ 10 := by int64_omega

theorem same (x y : Int64) (h : (x == y) = true) : (x != y) = false := by int64_omega

theorem order (x y : Int64) : ¬(x < y) → (x = y ∨ x > y) := by int64_omega

theorem remainder (x : Int64) : -3 < x % 3 ∧ x % 3 < 3 := by int64_omega

theorem quotient : Int64.minValue / (-1) = Int64.minValue := by int64_omega

theorem nat (x : Int64) (h : 0 ≤ x) : (x.toNatClampNeg : Int) = x.toInt := by int64_omega

theorem cast (z : Int) (a : -100 ≤ z) (b : z < 100) : (Int64.ofInt z).toInt = z := by int64_omega

theorem narrow (x : Int64) (a : -2^31 ≤ x.toInt) (b : x.toInt < 2^31) :
    x.toInt32.toInt = x.toInt := by int64_omega

-- Both names accept a mix of widths. Signed division rounds toward zero.
theorem widen (x : Int32) : x.toInt64.toInt = x.toInt := by int32_omega

theorem inc32 (i n : Int32) (h : i < n) : i + 1 ≤ n := by int32_omega

theorem overflow32 : Int32.maxValue + 1 = Int32.minValue := by int32_omega

theorem sign32 (x : Int32) (h : x < 0) : x % (-3) ≤ 0 := by int32_omega

theorem trunc32 (x : Int32) (h : x = -7) : x / 3 = -2 := by int32_omega

theorem bool32 (x : Int32) : (!(decide (x < 7))) = decide (x ≥ 7) := by int32_omega

theorem call (f : Nat → Int64) (i : Nat) (h : f i < Int64.maxValue) :
    f i + 1 > f i := by int64_omega

-- A length is a signed word even on a list too large for Go.
open tolean.Go

theorem bounds (xs : List α) :
    0 ≤ len xs ∧ len xs ≤ Int64.maxValue ∧ (len xs).toInt ≤ xs.length := by int64_omega

theorem fits (xs : List α) (h : xs.length ≤ 2^63 - 1) :
    (len xs).toInt = xs.length := by int64_omega

theorem fits32 (xs : List α) (h : xs.length ≤ 2^31 - 1) :
    (len32 xs).toInt = xs.length := by int32_omega

theorem valid (xs : List α) (i : Int64) (a : 0 ≤ i) (b : i < len xs) :
    i.toInt.toNat < xs.length := by int64_omega

theorem mapped (xs : List α) (f : α → β) : len (xs.map f) = len xs := by int64_omega

theorem empty (xs : List α) : len xs = 0 ↔ xs = [] := by int64_omega

theorem last (xs : List α) (h : 0 < len xs) :
    (len xs - 1).toNatClampNeg < xs.length := by int64_omega

theorem beyond (xs : List α) (h : xs.length = 2^63) :
    (len xs - 1).toNatClampNeg = xs.length - 2 := by int64_omega

theorem grow (xs : List α) (x : α) (h : len xs < Int64.maxValue) :
    len (xs ++ [x]) = len xs + 1 := by int64_omega

theorem full (xs : List α) (x : α) (h : len xs = Int64.maxValue) :
    len (xs ++ [x]) ≠ len xs + 1 := by int64_omega

theorem make (xs : List α) (z : β) :
    len (List.replicate (len xs).toNatClampNeg z) = len xs := by int64_omega

theorem drop (xs : List α) (h : xs.length = 2^63) :
    len (xs.drop 1) = len xs := by int64_omega

theorem byteCount (s : String) :
    0 ≤ stringLen32 s ∧ (stringLen32 s).toInt ≤ (bytes s).length := by int32_omega

example (x : Int64) : x = x := by
  fail_if_success have : x + 1 > x := by int64_omega
  fail_if_success have : 0 ≤ (if x < 0 then -x else x) := by int64_omega
  rfl

example (x : Int32) : x = x := by
  fail_if_success have : x + 1 > x := by int32_omega
  rfl

/-- error: int64_omega: multiplication needs a constant factor in x * y -/
#guard_msgs in
example (x y : Int64) : x * y = 1 := by int64_omega

/-- error: int32_omega: division and remainder need a constant divisor in x / y -/
#guard_msgs in
example (x y : Int32) : x / y > x := by int32_omega

/-- error: int64_omega: case split limit (6 levels) reached; split the goal first -/
#guard_msgs in
example (x : Int64) (h : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7) :
    x ≤ 7 := by int64_omega

open Lean in
run_cmd do
  for thm in [``inc, ``strict, ``overflow, ``cancel, ``negMin, ``twice, ``sum, ``index,
      ``length, ``read, ``step, ``down, ``half, ``midpoint, ``abs, ``upper, ``lower, ``clamp,
      ``branch, ``outside, ``same, ``order, ``remainder, ``quotient, ``nat, ``cast, ``narrow, ``widen,
      ``inc32, ``overflow32, ``sign32, ``trunc32, ``bool32, ``call, ``bounds, ``fits, ``fits32, ``valid,
      ``mapped, ``empty, ``last, ``beyond, ``grow, ``full, ``make, ``drop, ``byteCount,
      ``len_eq_zero, ``len_nonneg, ``len_le_length, ``len_of_le, ``len_index, ``len_map,
      ``len_append, ``len_append_singleton, ``len_cons, ``len32_eq_zero, ``len32_nonneg,
      ``len32_le_length, ``len32_of_le, ``len32_index, ``len32_map, ``len32_append,
      ``len32_append_singleton, ``len32_cons] do
    for ax in ← collectAxioms thm do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{thm} uses {ax}"

end IntOmegaTest
