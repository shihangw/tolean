/-
Facts about JS numbers proved from the laws in `tolean.TypeScript.Spec.Number`.

They assume nothing beyond those laws, so they need no audit. Any project that
requires `tolean` can import them, and `simp` uses the ones marked `@[simp]`.
-/
import tolean.TypeScript.Spec.Number

namespace tolean.TypeScript
open JSNumber

variable {N : Type} [JSNumber N]

section SafeIntegers
variable [SafeIntLaws N]

/-- A safe integer is `===` to itself. -/
@[simp] theorem eq_refl_of_safe {a : N} {i : Int} (h : toSafeInt a = some i) :
    eq a a = true := by
  simp [SafeIntLaws.eq h h]

/-- A safe integer is `<=` itself. -/
@[simp] theorem le_refl_of_safe {a : N} {i : Int} (h : toSafeInt a = some i) :
    le a a = true := by
  simp [SafeIntLaws.le h h]

/-- No safe integer is `<` itself. -/
@[simp] theorem lt_irrefl_of_safe {a : N} {i : Int} (h : toSafeInt a = some i) :
    lt a a = false := by
  simp [SafeIntLaws.lt h h]

/-! ### `IsSafeInteger` -/

omit [SafeIntLaws N] in
theorem isSafeInteger_of_toSafeInt {a : N} {i : Int} (h : toSafeInt a = some i) :
    IsSafeInteger a := by
  simp [IsSafeInteger, h]

omit [SafeIntLaws N] in
theorem safeIntegerValue_of_toSafeInt {a : N} {i : Int} (h : toSafeInt a = some i) :
    safeIntegerValue a = i := by
  simp [safeIntegerValue, h]

omit [SafeIntLaws N] in
/-- The form that the laws of `SafeIntLaws` take. -/
theorem JSNumber.IsSafeInteger.toSafeInt_eq {a : N} (h : IsSafeInteger a) :
    toSafeInt a = some (safeIntegerValue a) := by
  obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp h
  simp [safeIntegerValue, hi]

/-- The value of a safe integer is in the safe range. -/
theorem JSNumber.IsSafeInteger.inRange {a : N} (h : IsSafeInteger a) :
    InRange (safeIntegerValue a) :=
  SafeIntLaws.toSafeInt_inRange h.toSafeInt_eq

omit [SafeIntLaws N] in
@[simp] theorem isAbsentOrSafeInteger_none : IsAbsentOrSafeInteger (none : Option N) := by
  simp [IsAbsentOrSafeInteger]

omit [SafeIntLaws N] in
@[simp] theorem isAbsentOrSafeInteger_some {a : N} :
    IsAbsentOrSafeInteger (some a) ↔ IsSafeInteger a := by
  simp [IsAbsentOrSafeInteger]

theorem JSNumber.IsSafeInteger.lessThan_iff {a b : N} (ha : IsSafeInteger a)
    (hb : IsSafeInteger b) : lessThan a b ↔ safeIntegerValue a < safeIntegerValue b := by
  simp [SafeIntLaws.lt ha.toSafeInt_eq hb.toSafeInt_eq]

theorem JSNumber.IsSafeInteger.lessOrEqual_iff {a b : N} (ha : IsSafeInteger a)
    (hb : IsSafeInteger b) : lessOrEqual a b ↔ safeIntegerValue a ≤ safeIntegerValue b := by
  simp [SafeIntLaws.le ha.toSafeInt_eq hb.toSafeInt_eq]

/-- `===` on safe integers compares their values. -/
theorem JSNumber.IsSafeInteger.eq_iff {a b : N} (ha : IsSafeInteger a)
    (hb : IsSafeInteger b) : eq a b = true ↔ safeIntegerValue a = safeIntegerValue b := by
  simp [SafeIntLaws.eq ha.toSafeInt_eq hb.toSafeInt_eq]

/-- `a < b` is false exactly when `b <= a`, as `NaN` is excluded. -/
theorem JSNumber.IsSafeInteger.not_lessThan {a b : N} (ha : IsSafeInteger a)
    (hb : IsSafeInteger b) : lt a b = false ↔ lessOrEqual b a := by
  simp [SafeIntLaws.lt ha.toSafeInt_eq hb.toSafeInt_eq,
    SafeIntLaws.le hb.toSafeInt_eq ha.toSafeInt_eq]

/-- `a <= b` is false exactly when `b < a`, as `NaN` is excluded. -/
theorem JSNumber.IsSafeInteger.not_lessOrEqual {a b : N} (ha : IsSafeInteger a)
    (hb : IsSafeInteger b) : le a b = false ↔ lessThan b a := by
  simp [SafeIntLaws.le ha.toSafeInt_eq hb.toSafeInt_eq,
    SafeIntLaws.lt hb.toSafeInt_eq ha.toSafeInt_eq]

theorem lessThan_trans {a b c : N} (ha : IsSafeInteger a) (hb : IsSafeInteger b)
    (hc : IsSafeInteger c) (hab : lessThan a b) (hbc : lessThan b c) : lessThan a c := by
  rw [ha.lessThan_iff hc]; rw [ha.lessThan_iff hb] at hab; rw [hb.lessThan_iff hc] at hbc; omega

theorem lessOrEqual_trans {a b c : N} (ha : IsSafeInteger a) (hb : IsSafeInteger b)
    (hc : IsSafeInteger c) (hab : lessOrEqual a b) (hbc : lessOrEqual b c) : lessOrEqual a c := by
  rw [ha.lessOrEqual_iff hc]; rw [ha.lessOrEqual_iff hb] at hab
  rw [hb.lessOrEqual_iff hc] at hbc; omega

/-- A sum of safe integers is one when it is in range. -/
theorem JSNumber.IsSafeInteger.add {a b : N} (ha : IsSafeInteger a) (hb : IsSafeInteger b)
    (h : InRange (safeIntegerValue a + safeIntegerValue b)) : IsSafeInteger (add a b) :=
  isSafeInteger_of_toSafeInt (SafeIntLaws.add ha.toSafeInt_eq hb.toSafeInt_eq h)

theorem safeIntegerValue_add {a b : N} (ha : IsSafeInteger a) (hb : IsSafeInteger b)
    (h : InRange (safeIntegerValue a + safeIntegerValue b)) :
    safeIntegerValue (add a b) = safeIntegerValue a + safeIntegerValue b :=
  safeIntegerValue_of_toSafeInt (SafeIntLaws.add ha.toSafeInt_eq hb.toSafeInt_eq h)

theorem JSNumber.IsSafeInteger.sub {a b : N} (ha : IsSafeInteger a) (hb : IsSafeInteger b)
    (h : InRange (safeIntegerValue a - safeIntegerValue b)) : IsSafeInteger (sub a b) :=
  isSafeInteger_of_toSafeInt (SafeIntLaws.sub ha.toSafeInt_eq hb.toSafeInt_eq h)

theorem safeIntegerValue_sub {a b : N} (ha : IsSafeInteger a) (hb : IsSafeInteger b)
    (h : InRange (safeIntegerValue a - safeIntegerValue b)) :
    safeIntegerValue (sub a b) = safeIntegerValue a - safeIntegerValue b :=
  safeIntegerValue_of_toSafeInt (SafeIntLaws.sub ha.toSafeInt_eq hb.toSafeInt_eq h)

theorem JSNumber.IsSafeInteger.mul {a b : N} (ha : IsSafeInteger a) (hb : IsSafeInteger b)
    (h : InRange (safeIntegerValue a * safeIntegerValue b)) : IsSafeInteger (mul a b) :=
  isSafeInteger_of_toSafeInt (SafeIntLaws.mul ha.toSafeInt_eq hb.toSafeInt_eq h)

theorem safeIntegerValue_mul {a b : N} (ha : IsSafeInteger a) (hb : IsSafeInteger b)
    (h : InRange (safeIntegerValue a * safeIntegerValue b)) :
    safeIntegerValue (mul a b) = safeIntegerValue a * safeIntegerValue b :=
  safeIntegerValue_of_toSafeInt (SafeIntLaws.mul ha.toSafeInt_eq hb.toSafeInt_eq h)

/-- `Math.min` and `Math.max` need no range condition. -/
theorem JSNumber.IsSafeInteger.min {a b : N} (ha : IsSafeInteger a) (hb : IsSafeInteger b) :
    IsSafeInteger (min a b) :=
  isSafeInteger_of_toSafeInt (SafeIntLaws.min ha.toSafeInt_eq hb.toSafeInt_eq)

theorem safeIntegerValue_min {a b : N} (ha : IsSafeInteger a) (hb : IsSafeInteger b) :
    safeIntegerValue (min a b) = Min.min (safeIntegerValue a) (safeIntegerValue b) :=
  safeIntegerValue_of_toSafeInt (SafeIntLaws.min ha.toSafeInt_eq hb.toSafeInt_eq)

theorem JSNumber.IsSafeInteger.max {a b : N} (ha : IsSafeInteger a) (hb : IsSafeInteger b) :
    IsSafeInteger (max a b) :=
  isSafeInteger_of_toSafeInt (SafeIntLaws.max ha.toSafeInt_eq hb.toSafeInt_eq)

theorem safeIntegerValue_max {a b : N} (ha : IsSafeInteger a) (hb : IsSafeInteger b) :
    safeIntegerValue (max a b) = Max.max (safeIntegerValue a) (safeIntegerValue b) :=
  safeIntegerValue_of_toSafeInt (SafeIntLaws.max ha.toSafeInt_eq hb.toSafeInt_eq)

/-- ToInt32 of a safe integer that a signed 32-bit integer can hold is that
integer, so `x | 0` leaves it as it is. -/
theorem toInt32_of_safe {a : N} {i : Int} (h : toSafeInt a = some i)
    (hlo : -2147483648 ≤ i) (hhi : i < 2147483648) : JSNumber.toInt32 a = i := by
  simp only [JSNumber.toInt32, SafeIntLaws.toInt h, Option.getD_some, wrapInt32]
  split <;> omega

/-- The sign of `1`, as a sort reads the value of a comparator. -/
theorem compareSign_one : compareSign (ofSafeInt (N := N) 1) = some .gt := by
  have h := SafeIntLaws.ofSafeInt (N := N) (i := 1) (by unfold InRange maxSafe; omega)
  have h0 := SafeIntLaws.ofSafeInt (N := N) (i := 0) (by unfold InRange maxSafe; omega)
  simp [compareSign, SafeIntLaws.lt h h0, SafeIntLaws.lt h0 h]

/-- The sign of `0`. -/
theorem compareSign_zero : compareSign (ofSafeInt (N := N) 0) = some .eq := by
  have h0 := SafeIntLaws.ofSafeInt (N := N) (i := 0) (by unfold InRange maxSafe; omega)
  simp [compareSign, SafeIntLaws.lt h0 h0, SafeIntLaws.eq h0 h0]

/-- The sign of `-0`, which a comparator may give in place of `0`. -/
theorem compareSign_neg_zero : compareSign (neg (ofSafeInt (N := N) 0)) = some .eq := by
  have h0 := SafeIntLaws.ofSafeInt (N := N) (i := 0) (by unfold InRange maxSafe; omega)
  have hn := SafeIntLaws.neg h0
  simp only [Int.neg_zero] at hn
  simp [compareSign, SafeIntLaws.lt hn h0, SafeIntLaws.lt h0 hn, SafeIntLaws.eq hn h0]

/-- The sign of `-1`, which the translation writes as the negation of `1`. -/
theorem compareSign_neg_one : compareSign (neg (ofSafeInt (N := N) 1)) = some .lt := by
  have h := SafeIntLaws.ofSafeInt (N := N) (i := 1) (by unfold InRange maxSafe; omega)
  have h0 := SafeIntLaws.ofSafeInt (N := N) (i := 0) (by unfold InRange maxSafe; omega)
  simp [compareSign, SafeIntLaws.lt (SafeIntLaws.neg h) h0]

end SafeIntegers

section SpecialValues
variable [SpecialValueLaws N]

/-- `x === x` exactly when `x` is not `NaN`, so `x !== x` is a NaN test. -/
theorem eq_self_eq_not_isNaN {a : N} : eq a a = !isNaN a := by
  cases h : isNaN a
  · simp [SpecialValueLaws.eq_refl h]
  · simp [SpecialValueLaws.nan_eq h]

/-- `Infinity === Infinity`. -/
@[simp] theorem eq_posInf_posInf : eq (posInf (N := N)) posInf = true :=
  SpecialValueLaws.eq_refl SpecialValueLaws.isNaN_posInf

/-- `-Infinity === -Infinity`. -/
@[simp] theorem eq_negInf_negInf : eq (negInf (N := N)) negInf = true :=
  SpecialValueLaws.eq_refl SpecialValueLaws.isNaN_negInf

/-- A safe integer is not `NaN`. -/
@[simp] theorem isNaN_eq_false_of_safe {a : N} {i : Int} (h : toSafeInt a = some i) :
    isNaN a = false :=
  SpecialValueLaws.isFinite_not_nan (SpecialValueLaws.safe_finite h)

/-- `Number.isInteger(x)` holds for a safe integer `x`. -/
theorem isInteger_of_safe [SafeIntLaws N] {a : N} {i : Int} (h : toSafeInt a = some i) :
    JSNumber.isInteger a = true := by
  simp [JSNumber.isInteger, SpecialValueLaws.safe_finite h, SafeIntLaws.eq (SafeIntLaws.trunc h) h]

end SpecialValues

end tolean.TypeScript
