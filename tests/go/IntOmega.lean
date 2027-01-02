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

-- The upper bounds do not need a sign split, even on the quotient.
theorem digit (n : Int64) (_h : 0 ≤ n) : n / 10 % 10 ≤ 9 := by int64_omega

theorem digits (n : Int64) (_h : 0 ≤ n) : n % 10 + n / 10 % 10 ≤ 18 := by int64_omega

theorem five (a b c d e : Int64) : a % 10 + b % 10 + c % 10 + d % 10 + e % 10 ≤ 45 := by int64_omega

-- None of the clamps, wraps or literal branches needs a case split.
theorem six (a b c d e f : List Int) (ha : len a ≤ 10) (hb : len b ≤ 10) (hc : len c ≤ 10)
    (hd : len d ≤ 10) (he : len e ≤ 10) (hf : len f ≤ 10) :
    len a + len b + len c + len d + len e + len f ≤ 60 := by int64_omega

theorem eight (a b c d e f g h : List Int) (ha : len a ≤ 10) (hb : len b ≤ 10) (hc : len c ≤ 10)
    (hd : len d ≤ 10) (he : len e ≤ 10) (hf : len f ≤ 10) (hg : len g ≤ 10) (hh : len h ≤ 10) :
    len a + len b + len c + len d + len e + len f + len g + len h ≤ 80 := by int64_omega

theorem threeFour (a b c : List Int) (ha : len a ≤ 10) (hb : len b ≤ 10) (hc : len c ≤ 10)
    (w x y z : Int64) : len a + len b + len c + (if w < 0 then 1 else 0) +
    (if x < 0 then 1 else 0) + (if y < 0 then 1 else 0) + (if z < 0 then 1 else 0) ≤ 34 := by int64_omega

theorem fourThree (a b c d : List Int) (ha : len a ≤ 10) (hb : len b ≤ 10) (hc : len c ≤ 10)
    (hd : len d ≤ 10) (x y z : Int64) : len a + len b + len c + len d +
    (if x < 0 then 1 else 0) + (if y < 0 then 1 else 0) + (if z < 0 then 1 else 0) ≤ 43 := by int64_omega

theorem setLen (xs : List Int) (i : Nat) (v : Int) (h : 0 < len xs) : 0 < len (xs.set i v) := by int64_omega

theorem revLen (xs : List Int) : len xs.reverse = len xs := by int64_omega

theorem rangeLen (n : Nat) (h : n < 2^63) : (len (List.range n)).toInt = n := by int64_omega

theorem power (a b : Int64) (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a < 2^31) (h' : b < 2^31) :
    0 ≤ a + b := by int64_omega

theorem power32 (a : Int32) (h : a < 2^20) : a < 2^21 := by int32_omega

theorem natBound (n : Nat) (h : n < 2^31) : 0 ≤ Int64.ofNat n + 1 := by int64_omega

theorem byteNat (b : UInt8) : b.toNat < 256 := by int64_omega

theorem byteInc (b : UInt8) : (0 : Int64) ≤ Int64.ofNat b.toNat + 1 := by int64_omega

theorem byteInt (b : UInt8) : 0 ≤ Int.ofNat b.toNat ∧ Int.ofNat b.toNat ≤ 255 := by int64_omega

theorem letGoal (x : Int64) (h : x < 10) : let y := x + 1; y ≤ 10 := by int64_omega

theorem letLocal (x : Int64) (h : x < 10) : x + 1 ≤ 10 := by
  let y := x + 1
  change y ≤ 10
  int64_omega

theorem limit32 (x : Int64) (h : x < 2^32) : x < 2^33 := by int64_omega

theorem natWords (a b : Nat) (ha : a < 2^31) (hb : b < 2^31) :
    0 ≤ Int64.ofNat a + Int64.ofNat b := by int64_omega

theorem natLengths (a b : List Int) (ha : a.length < 2^31) (hb : b.length < 2^31) :
    0 ≤ len a + len b := by int64_omega

theorem powWrap : (2^64 : Int64) = 0 := by int64_omega

theorem digitsNonneg (x : Int64) (h : 0 ≤ x) : 0 ≤ x % 10 + x / 10 % 10 := by int64_omega

theorem mapTake (xs : List Int64) (f : Int64 → Int64) :
    len (xs.map f) = len xs ∧ len (xs.take 3) ≤ 3 := by int64_omega

theorem invariant (i n : Int64) (h0 : 0 ≤ i) (h : i < n) :
    0 ≤ i ∧ i ≤ n ∧ 0 < i + 1 ∧ i + 1 ≤ n ∧ n - i > 0 ∧ i < i + 1 ∧ 0 < n ∧ -1 < i := by int64_omega

def days6 (m : Int64) : Int64 :=
  if m == 1 then 31 else if m == 2 then 31 else if m == 3 then 31 else
  if m == 4 then 31 else if m == 5 then 31 else if m == 6 then 31 else 30

theorem switch6 (m : Int64) : 28 ≤ days6 m := by unfold days6; int64_omega

def days7 (m : Int64) : Int64 :=
  if m == 1 then 31 else if m == 2 then 31 else if m == 3 then 31 else
  if m == 4 then 31 else if m == 5 then 31 else if m == 6 then 31 else
  if m == 7 then 31 else 30

theorem switch7 (m : Int64) : 28 ≤ days7 m := by unfold days7; int64_omega

theorem twoValues (a b c d e f : Int64) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (_b : b ≠ 0) (_c : c ≠ 0) (_d : d ≠ 0) (_e : e ≠ 0) (_f : f ≠ 0) :
    a = 0 ∨ a = 1 := by int64_omega

theorem signAndBound (a b c d e f : List Int) (ha : len a ≤ 10) (_hb : len b ≤ 10) (_hc : len c ≤ 10)
    (_hd : len d ≤ 10) (_he : len e ≤ 10) (_hf : len f ≤ 10) (x : Int64) (hx : x ≠ 0) :
    (x < 0 ∨ 0 < x) ∧ len a ≤ 10 := by int64_omega

theorem decode (a b c : Int64) (ha : 0 ≤ a) (ha2 : a ≤ 9)
    (hb : 0 ≤ b) (hb2 : b ≤ 9) (hc : 0 ≤ c) (hc2 : c ≤ 9) :
    (a * 100 + b * 10 + c) / 10 % 10 = b := by int64_omega

theorem decimal (n : Int64) (h : 0 ≤ n) (h2 : n < 1000) :
    n / 100 * 100 + n / 10 % 10 * 10 + n % 10 = n := by int64_omega

theorem clock (t : Int64) (h : 0 ≤ t) (h2 : t < 86400) :
    t / 3600 * 3600 + t / 60 % 60 * 60 + t % 60 = t := by int64_omega

theorem byteLe (c : UInt8) (hc : 48 ≤ c) : 48 ≤ c.toNat := by int64_omega

theorem byteEq (c : UInt8) (hc : c = 48) : 48 ≤ c.toNat := by int64_omega

theorem byteLt (c : UInt8) (hc : c < 48) : c.toNat < 48 := by int64_omega

theorem sliceLength (xs : List Int64) (h : 0 < sliceLen xs) : 0 < xs.length := by int64_omega

theorem shorter (xs : List Int64) : len xs.dropLast ≤ len xs := by int64_omega

theorem truePart (a : Int64) : 0 ≤ a ↔ True ∧ 0 ≤ a := by int64_omega

-- Use the length of replicate, never the elements. All the hypotheses of
-- the length rules hold together one element below the cap. The result of
-- appending one element reaches the cap exactly.
theorem witnesses : ∃ xs : List Unit, xs.length = 2^63 - 2 ∧
    (len xs).toInt = xs.length ∧ (0 : Int64).toInt.toNat < xs.length ∧
    len (xs ++ [()]) = len xs + len [()] ∧ len (xs ++ [()]) = len xs + 1 ∧
    len (() :: xs) = len xs + 1 ∧ (len (() :: xs)).toInt = (xs.length + 1 : Nat) := by
  obtain ⟨xs, h⟩ : ∃ xs : List Unit, xs.length = 2^63 - 2 :=
    ⟨List.replicate _ (), List.length_replicate⟩
  have room : len xs < Int64.maxValue := by int64_omega
  have valid : 0 < len xs := by int64_omega
  refine ⟨xs, h, len_of_le (by omega), len_index (by decide) valid,
    len_append xs [()] (by rw [List.length_singleton]; omega),
    len_append_singleton xs () room, len_cons () xs room, ?_⟩
  rw [len_of_le (by rw [List.length_cons]; omega), List.length_cons]

theorem witnesses32 : ∃ xs : List Unit, xs.length = 2^31 - 2 ∧
    (len32 xs).toInt = xs.length ∧ (0 : Int32).toInt.toNat < xs.length ∧
    len32 (xs ++ [()]) = len32 xs + len32 [()] ∧ len32 (xs ++ [()]) = len32 xs + 1 ∧
    len32 (() :: xs) = len32 xs + 1 ∧ (len32 (() :: xs)).toInt = (xs.length + 1 : Nat) := by
  obtain ⟨xs, h⟩ : ∃ xs : List Unit, xs.length = 2^31 - 2 :=
    ⟨List.replicate _ (), List.length_replicate⟩
  have room : len32 xs < Int32.maxValue := by int32_omega
  have valid : 0 < len32 xs := by int32_omega
  refine ⟨xs, h, len32_of_le (by omega), len32_index (by decide) valid,
    len32_append xs [()] (by rw [List.length_singleton]; omega),
    len32_append_singleton xs () room, len32_cons () xs room, ?_⟩
  rw [len32_of_le (by rw [List.length_cons]; omega), List.length_cons]

-- At length 2^63 the last valid index under the cap is not the last index
-- of the Lean list. This is the input of `beyond` and `drop` above.
theorem oversized : ∃ xs : List Unit, xs.length = 2^63 ∧ len xs = Int64.maxValue ∧
    (len xs - 1).toNatClampNeg = xs.length - 2 ∧ len (xs.drop 1) = len xs ∧
    len (xs ++ [()]) ≠ len xs + 1 := by
  obtain ⟨xs, h⟩ : ∃ xs : List Unit, xs.length = 2^63 :=
    ⟨List.replicate _ (), List.length_replicate⟩
  have atCap : len xs = Int64.maxValue := by int64_omega
  exact ⟨xs, h, atCap, beyond xs h, drop xs h, full xs () atCap⟩

example (a b c d e f : List Int) (_ha : len a ≤ 10) (_hb : len b ≤ 10) (_hc : len c ≤ 10)
    (_hd : len d ≤ 10) (_he : len e ≤ 10) (_hf : len f ≤ 10) : True := by
  fail_if_success have : len a + len b + len c + len d + len e + len f ≤ 59 := by int64_omega
  trivial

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
      ``digit, ``digits, ``five, ``six, ``eight, ``threeFour,
      ``fourThree, ``setLen, ``revLen, ``rangeLen, ``power, ``power32,
      ``natBound, ``byteNat, ``byteInc, ``byteInt, ``letGoal, ``letLocal,
      ``limit32, ``natWords, ``natLengths, ``powWrap, ``digitsNonneg, ``witnesses,
      ``witnesses32, ``oversized,
      ``switch6, ``switch7, ``twoValues,
      ``mapTake, ``invariant, ``signAndBound, ``decode, ``decimal, ``clock, ``byteLe,
      ``byteEq, ``byteLt, ``sliceLength, ``shorter, ``truePart,
      ``len_eq_zero, ``len_nonneg, ``len_le_length, ``len_of_le, ``len_index, ``len_map,
      ``len_append, ``len_append_singleton, ``len_cons, ``len32_eq_zero, ``len32_nonneg,
      ``len32_le_length, ``len32_of_le, ``len32_index, ``len32_map, ``len32_append,
      ``len32_append_singleton, ``len32_cons] do
    for ax in ← collectAxioms thm do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{thm} uses {ax}"

end IntOmegaTest
