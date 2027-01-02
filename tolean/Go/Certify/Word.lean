import tolean.Go.Certify.Join
import tolean.Go.Length
import tolean.Go.Spec.Run

/-! Link a signed 64-bit value in Lean to the mathematical integer that
`Eval` and the evaluator of the intermediate code use. The printer still
writes `Int`. The links here do not change what a certificate claims. -/

namespace tolean.Go.Certify.Word

open Eval (Val)

/-- A decoder need only undo the encoder. Not every `Val` is a machine
integer, even among the values of the form `.int n`. -/
def enc (x : Int64) : Val := .int x.toInt
def dec (v : Val) : Int64 := Int64.ofInt (decInt v)

theorem dec_enc (x : Int64) : dec (enc x) = x := Int64.ofInt_toInt x

def slice (e : α → Val) (xs : List α) : Val := .slice (xs.map e)

theorem dec_slice {d : Val → α} {e : α → Val} (h : ∀ x, d (e x) = x) (xs : List α) :
    decSlice d (slice e xs) = xs := by
  simp [slice, List.map_map, Function.comp_def, h]

/-- A tuple of more than two results nests to the right, as in `Eval.tupleVal`. -/
def pair (e : α → Val) (f : β → Val) (p : α × β) : Val := .pair (e p.1) (f p.2)

def decPair [Inhabited α] [Inhabited β] (d : Val → α) (c : Val → β) : Val → α × β
  | .pair x y => (d x, c y)
  | _ => default

theorem dec_pair [Inhabited α] [Inhabited β] {d : Val → α} {e : α → Val}
    {c : Val → β} {f : β → Val} (h : ∀ x, d (e x) = x) (k : ∀ x, c (f x) = x) (p : α × β) :
    decPair d c (pair e f p) = p := by simp [pair, decPair, h, k]

-- An optional result is not a new Go value. Map the encoder and decoder
-- over the option itself. A Go `error` still uses `Val.err` and `decErr`.
theorem dec_option {d : β → α} {e : α → β} (h : ∀ x, d (e x) = x) (v : Option α) :
    (v.map e).map d = v := by cases v <;> simp [h]

/-- An exceptional result carries the panic itself. Do not invent a panic
for an error that does not encode one. -/
def decExcept (d : Val → α) : Except Val Val → Option (Except Panic α)
  | .ok v => some (.ok (d v))
  | .error (.panic p) => some (.error p)
  | .error _ => none

theorem dec_except {d : Val → α} {e : α → Val} (h : ∀ x, d (e x) = x) (r : Except Panic α) :
    decExcept d (encExcept e r) = some r := by cases r <;> simp [encExcept, decExcept, h]

/-! ### Arithmetic (Go specification, “Integer operators” and “Integer overflow”) -/

theorem bmod_eq (x : Int) : x.bmod (2^64) = wrap64 x := by
  rw [Int.bmod_eq_emod, wrap64]; split <;> omega

theorem add (a b : Int64) : (a + b).toInt = wrap64 (a.toInt + b.toInt) := by
  rw [Int64.toInt_add, bmod_eq]

theorem sub (a b : Int64) : (a - b).toInt = wrap64 (a.toInt - b.toInt) := by
  rw [Int64.toInt_sub, bmod_eq]

theorem mul (a b : Int64) : (a * b).toInt = wrap64 (a.toInt * b.toInt) := by
  rw [Int64.toInt_mul, bmod_eq]

theorem neg (a : Int64) : (-a).toInt = wrap64 (-a.toInt) := by
  rw [Int64.toInt_neg, bmod_eq]

theorem div (a b : Int64) : (a / b).toInt = wrap64 (a.toInt.tdiv b.toInt) := by
  rw [Int64.toInt_div, bmod_eq]

theorem quotient (a b : Int64) :
    Eval.operate .quo (enc a) (enc b) = some (encExcept enc
      (if b = 0 then .error .divideByZero else .ok (a / b))) := by
  simp only [enc, Eval.operate, ← Int64.toInt_inj, Int64.toInt_zero]
  split <;> simp [enc, encExcept, Eval.divideByZero, div, -Int64.toInt_div]

theorem remainder (a b : Int64) :
    Eval.operate .rem (enc a) (enc b) = some (encExcept enc
      (if b = 0 then .error .divideByZero else .ok (a % b))) := by
  simp only [enc, Eval.operate, ← Int64.toInt_inj, Int64.toInt_zero]
  split <;> simp [enc, encExcept, Eval.divideByZero]

theorem compare (a b : Int64) :
    Eval.binary .eq (enc a) (enc b) = some (.bool (decide (a = b))) ∧
    Eval.binary .lt (enc a) (enc b) = some (.bool (decide (a < b))) ∧
    Eval.binary .le (enc a) (enc b) = some (.bool (decide (a ≤ b))) := by
  simp [Eval.binary, Eval.eqVal, enc, ← Int64.toInt_inj, Int64.lt_iff_toInt_lt,
    Int64.le_iff_toInt_le]

-- Go specification, “Conversions between numeric types”. Sign extension
-- keeps the mathematical value. Narrowing keeps the low bits.
theorem widen (x : Int32) : enc x.toInt64 = .int x.toInt := by simp [enc]

theorem narrow (x : Int64) : x.toInt32.toInt = Run.wrap true 32 x.toInt :=
  Int64.toInt_toInt32 x

theorem ofInt (x : Int) : (Int64.ofInt x).toInt = wrap64 x := by
  rw [Int64.toInt_ofInt]; exact bmod_eq x

theorem ofByte (b : UInt8) : (Int64.ofNat b.toNat).toInt = b.toNat :=
  Int64.toInt_ofNat_of_lt (by have := b.toNat_lt; omega)

theorem toByte (x : Int64) : (x.toUInt64.toUInt8.toNat : Int) = x.toInt % 256 := by
  rw [UInt64.toNat_toUInt8, ← Int64.toNat_toBitVec, ← Int64.toInt_toBitVec x,
    BitVec.toInt_eq_toNat_cond]
  split <;> omega

/-- Shift the bits by the full count. Lean's `Int64` shift would mask the
count before shifting. Go rejects a negative count at run time. -/
def shift (left : Bool) (x n : Int64) : Except Panic Int64 :=
  if n < 0 then .error .negativeShift
  else if n.toInt.toNat < 64 then
    .ok (Int64.ofBitVec (if left then x.toBitVec <<< n.toInt.toNat
                        else x.toBitVec.sshiftRight n.toInt.toNat))
  else .ok (if !left && x < 0 then -1 else 0)

private theorem shl (x : Int64) (k : Nat) :
    (x.toBitVec <<< k).toInt = (x.toInt * 2^k).bmod (2^64) := by
  rw [BitVec.toInt_shiftLeft, Nat.shiftLeft_eq, Int.natCast_mul, Int.natCast_pow,
    ← Int64.toInt_toBitVec x, BitVec.toInt_eq_toNat_bmod, Int.bmod_mul_bmod]
  rfl

theorem shift_agrees (left : Bool) (x n : Int64) :
    Run.shift true 64 (if left then "<<" else ">>") x.toInt n.toInt =
      some ((shift left x n).map Int64.toInt) := by
  cases left <;> simp only [shift, Run.shift, Run.wrap, Int64.lt_iff_toInt_lt, Int64.toInt_zero,
    Bool.not_false, Bool.not_true, Bool.false_eq_true, if_true, if_false,
    Bool.true_and, Bool.false_and, decide_eq_true_eq]
  all_goals repeat' split
  all_goals simp_all [Except.map, -BitVec.toInt_shiftLeft, shl, BitVec.toInt_sshiftRight,
    Int.shiftRight_eq_div_pow, Core.Res.ok, Core.Res.fail]

/-! ### Slices and loops -/

-- Index against the actual length, not the capped value of `len`.
theorem index (xs : List α) (i : Int64) (e : α → Val) :
    Eval.indexString (slice e xs) (enc i) = some (encExcept e
      (tolean.Go.index xs i.toInt)) := by
  simp only [Eval.indexString, slice, enc, List.length_map, tolean.Go.index]
  split
  · next h => simp [-Int64.toNat_toInt, h.1, List.getElem?_eq_getElem h.2, encExcept, Core.Res.ok]; rfl
  · next h =>
    by_cases hi : 0 ≤ i.toInt
    · have hn : xs.length ≤ i.toInt.toNat := by omega
      simp [-Int64.toNat_toInt, hi, List.getElem?_eq_none hn, encExcept, Core.Res.fail]
    · simp [hi, encExcept, Core.Res.fail]

theorem byteIndex (s : String) (i : Int64) :
    Eval.indexString (.str s) (enc i) = some (encExcept (fun b : UInt8 => .int b.toNat)
      (tolean.Go.index (bytes s) i.toInt)) := by
  rw [← index]
  simp only [Eval.indexString, enc, slice, bytes, Eval.strBytes, List.length_map]
  split <;> simp

-- These bridges also cover slices of structures and nested slices.
theorem at_map {α : Type} (xs : List α) (i : Int64) (z : α) (e : α → Val) :
    sliceAt (xs.map e) i.toInt (e z) = e (sliceAt xs i.toInt z) := sliceAt_map ..

theorem set_map {α : Type} (xs : List α) (i : Int64) (x : α) (e : α → Val) :
    sliceSet (xs.map e) i.toInt (e x) = (sliceSet xs i.toInt x).map e := sliceSet_map ..

theorem fault_map (xs : List α) (i : Int64) (e : α → Val) :
    sliceFault (xs.map e) i.toInt = sliceFault xs i.toInt := by
  simp [sliceFault, sliceLen]

theorem capped_length (xs : List α) (e : α → Val) :
    min (sliceLen (xs.map e)) (2^63 - 1) = (len xs).toInt := by
  rw [sliceLen, List.length_map, len_toInt]; omega

/-- Today's `sliceLen` is exact, so this equality cannot hold without a
bound until the evaluator also caps its result. -/
theorem length_map (xs : List α) (e : α → Val) (h : xs.length < 2^63) :
    sliceLen (xs.map e) = (len xs).toInt := by
  rw [sliceLen, List.length_map, len_of_le (by omega)]

/-- Encode a left fold by encoding the state and the elements. -/
theorem fold {α σ : Type} (e : α → Val) (s : σ → Val) (f : σ → α → σ) (g : Val → Val → Val)
    (step : ∀ a x, g (s a) (e x) = s (f a x)) (xs : List α) (a : σ) :
    (xs.map e).foldl g (s a) = s (xs.foldl f a) := by
  rw [List.foldl_map]; exact List.foldl_hom s step

/-- Subtract the endpoints as mathematical integers. Even when the counter
fits, the number of iterations can exceed the largest signed word. -/
def count (lo hi : Int64) : List Int64 := (upTo lo.toInt hi.toInt).map Int64.ofInt

theorem count_length (lo hi : Int64) :
    (count lo hi).length = (hi.toInt - lo.toInt).toNat := by
  simp only [count, upTo, List.length_map, List.length_range]

theorem count_map (lo hi : Int64) :
    (upTo lo.toInt hi.toInt).map Val.int = (count lo hi).map enc := by
  rw [count, List.map_map]
  apply List.map_congr_left
  intro i hi'
  obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hi'
  have := List.mem_range.mp hn
  have := lo.le_toInt
  have := hi.toInt_lt
  simp only [Function.comp_apply, enc]
  rw [Int64.toInt_ofInt_of_le (by omega) (by omega)]

/-- Descending loops use the same mathematical count with the bounds reversed. -/
def countDown (hi lo : Int64) : List Int64 := (downTo hi.toInt lo.toInt).map Int64.ofInt

theorem countDown_map (hi lo : Int64) :
    (downTo hi.toInt lo.toInt).map Val.int = (countDown hi lo).map enc := by
  rw [countDown, List.map_map]
  apply List.map_congr_left
  intro i hi'
  obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hi'
  have := List.mem_range.mp hn
  have := lo.le_toInt
  have := hi.toInt_lt
  simp only [Function.comp_apply, enc]
  rw [Int64.toInt_ofInt_of_le (by omega) (by omega)]

end tolean.Go.Certify.Word
