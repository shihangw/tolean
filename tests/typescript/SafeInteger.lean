import tolean.TypeScript.Spec.Lemmas.Number

/-!
The claims about safe integers that the TypeScript guide shows, with their
proofs. They keep the guide's examples and the helpers' lemmas working.
-/

namespace SafeInteger
open tolean.TypeScript JSNumber

variable {N : Type} [JSNumber N]

/-- The translation of
`(start, stop, time) => start <= time && (stop === null || time < stop)`. -/
def isOpen {N : Type} [JSNumber N] (start : N) (stop : Option N) (time : N) : Bool :=
  ((JSNumber.le start time) && (match stop with | none => true | some stop => (JSNumber.lt time stop)))

/-- It is closed from `close` onward. -/
def closedFromEnd : Prop :=
  ∀ {N : Type} [JSNumber N] [SafeIntLaws N] {start close time : N},
    IsSafeInteger close → IsSafeInteger time → lessOrEqual close time →
    isOpen start (some close) time = false

theorem closedFromEnd_proof : closedFromEnd := by
  intro N _ _ start close time hclose htime h
  simp [isOpen, (htime.not_lessThan hclose).mpr h]

/-- The translation of `(a, b) => a + b`. -/
def total {N : Type} [JSNumber N] (a : N) (b : N) : N :=
  (JSNumber.add a b)

theorem total_value [SafeIntLaws N] {a b : N} (ha : IsSafeInteger a) (hb : IsSafeInteger b)
    (h : InRange (safeIntegerValue a + safeIntegerValue b)) :
    safeIntegerValue (total a b) = safeIntegerValue a + safeIntegerValue b :=
  safeIntegerValue_add ha hb h

/-- `limit === null ? n : Math.min(n, limit)`. -/
def capped (n : N) (limit : Option N) : N :=
  match limit with
  | none => n
  | some limit => min n limit

theorem capped_le [SafeIntLaws N] {n : N} {limit : Option N} (hn : IsSafeInteger n)
    (hl : IsAbsentOrSafeInteger limit) : lessOrEqual (capped n limit) n := by
  cases limit with
  | none => exact (hn.lessOrEqual_iff hn).mpr (Int.le_refl _)
  | some limit =>
    have hlimit := isAbsentOrSafeInteger_some.mp hl
    rw [capped, (hn.min hlimit).lessOrEqual_iff hn, safeIntegerValue_min hn hlimit]
    exact Int.min_le_left _ _

end SafeInteger
