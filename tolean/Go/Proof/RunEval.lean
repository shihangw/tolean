import tolean.Go.Proof.RunFuel

/-!
The operators of the two interpreters agree.

`Spec/Eval.lean` has a value for each integer of 64 bits and knows no types.
`Spec/Run.lean` has types of every size and exact constants. On two operands
of one 64-bit signed type, and on strings and booleans, both give the same
value, or both panic. This is the first part of the proof that the
interpreters agree on the proved subset (step 2 of `docs/plans/go-proofs.md`).
-/
namespace tolean.Go.Run

open tolean.Go.Memory (Panic Store)
open tolean.Go.Eval (BinOp)

/-! ### Steps of a run -/

@[simp] theorem pure_apply {α : Type} (a : α) (m : Store) : (pure a : M α) m = some (.ok a, m) :=
  rfl
@[simp] theorem throw_apply {α : Type} (e : Panic) (m : Store) :
    (throw e : M α) m = some (.error e, m) := rfl
@[simp] theorem stuck_apply {α : Type} (m : Store) : (stuck : M α) m = none := rfl
@[simp] theorem get_apply (m : Store) : (get : M Store) m = some (.ok m, m) := rfl

theorem bind_apply {α β : Type} (x : M α) (f : α → M β) (m : Store) :
    (x >>= f) m = match x m with
      | none => none
      | some (.error e, m') => some (.error e, m')
      | some (.ok a, m') => f a m' := by
  change (x m).bind _ = _
  rcases x m with _ | ⟨_ | _, _⟩ <;> rfl

theorem map_apply {α β : Type} (x : M α) (f : α → β) (m : Store) :
    (f <$> x) m = match x m with
      | none => none
      | some (.error e, m') => some (.error e, m')
      | some (.ok a, m') => some (.ok (f a), m') := by
  change (x m).bind _ = _
  rcases x m with _ | ⟨_ | _, _⟩ <;> rfl

/-! ### Values -/

/-- The value of the store interpreter for a value of a basic type. -/
def ofBasic : Eval.Val → Option Memory.Val
  | .int i => some (.int i)
  | .bool b => some (.bool b)
  | .str s => some (.str s)
  | _ => none

/-- An integer that a signed type of 64 bits can represent. -/
def InRange (i : Int) : Prop := -2 ^ 63 ≤ i ∧ i < 2 ^ 63

/-- A result of the store interpreter for an outcome of `Spec/Eval.lean`: the
same value, with some type and the same store, or a panic. -/
def Agrees (m : Store) (x : Core.Res Eval.Val Eval.Val) (y : M TVal) : Prop :=
  match x with
  | some (.ok v) => ∃ w t, ofBasic v = some w ∧ y m = some (.ok (w, t), m)
  | some (.error _) => ∃ e, y m = some (.error e, m)
  | none => True

theorem wrap_eq_wrap64 (i : Int) : wrap true 64 i = wrap64 i := by
  simp only [wrap, if_true, wrap64, Int.bmod]
  omega

theorem wrap64_inRange (i : Int) : InRange (wrap64 i) := by
  unfold InRange wrap64
  omega

theorem tmod_inRange {a : Int} (h : InRange a) (b : Int) : InRange (a.tmod b) := by
  have h1 : (a.tmod b).natAbs ≤ a.natAbs := by
    rw [Int.natAbs_tmod]
    exact Nat.mod_le _ _
  have h2 : a < 0 → a.tmod b ≤ 0 := fun ha => by
    have := Int.tmod_nonneg b (show 0 ≤ -a by omega)
    rw [Int.neg_tmod] at this
    omega
  unfold InRange at *
  omega

theorem wrap64_eq {i : Int} (h : InRange i) : wrap64 i = i := wrap64_of_range h.1 h.2

variable {p : Program} {m : Store} {t : Ty}

/-- `t` is `int` or `int64` at 64 bits, or a type over one of them. -/
def IsInt64 (p : Program) (t : Ty) : Prop := ∃ name, under p t = some (.num name true 64)

/-- `t` is `string` or a type over it. -/
def IsString (p : Program) (t : Ty) : Prop := under p t = some .string

/-- `t` is `bool` or a type over it. -/
def IsBool (p : Program) (t : Ty) : Prop := under p t = some .bool

@[simp] theorem under_untypedInt : under p .untypedInt = some .untypedInt := by
  simp [under, under.go, typeFuel]
@[simp] theorem under_untypedBool : under p .untypedBool = some .untypedBool := by
  simp [under, under.go, typeFuel]
@[simp] theorem under_untypedString : under p .untypedString = some .untypedString := by
  simp [under, under.go, typeFuel]
@[simp] theorem under_untypedNil : under p .untypedNil = some .untypedNil := by
  simp [under, under.go, typeFuel]

/-- Two operands of one type that is not an error keep their values. -/
theorem unify_same {u : Ty} (h : under p t = some u) (a b : Memory.Val)
    (hu : match u with
      | .num .. | .string | .bool => True
      | _ => False) : unify p (a, t) (b, t) = some (a, b, t) := by
  have ne : t ≠ .untypedInt ∧ t ≠ .untypedBool ∧ t ≠ .untypedString ∧ t ≠ .untypedNil := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rintro rfl <;> simp at h <;> subst h <;> exact hu
  have ue : u ≠ .error := by rintro rfl; exact hu
  have ha : assignable p t (b, t) = some b := by
    cases t <;> simp_all [assignable] <;> split <;> simp_all
  cases t <;> simp_all [unify]

/-- An operator on two integers. -/
theorem binary_int (ht : IsInt64 p t) {op : String} {o : BinOp}
    (ho : BinOp.ofString? op = some o) {a b : Int} (ha : InRange a) :
    Agrees m (Eval.operate o (.int a) (.int b)) (binary p op (.int a, t) (.int b, t)) := by
  obtain ⟨name, ht⟩ := ht
  have hu := unify_same ht (.int a) (.int b) trivial
  have hr := wrap64_eq (tmod_inRange ha b)
  unfold BinOp.ofString? at ho
  split at ho <;> simp only [Option.some.injEq, reduceCtorEq] at ho <;> subst ho <;>
    rcases Decidable.em (b = 0) with rfl | hb <;>
    simp_all [Agrees, Eval.operate, Eval.binary, Eval.eqVal, Memory.eqVal, binary, ofOption,
      ofRes, arith, wrap_eq_wrap64, ofBasic, reads, order, equal, bind_apply, map_apply,
      Core.Res.lift, Core.Res.ok, Core.Res.fail]
  all_goals
    rw [Bool.eq_iff_iff]
    simp
  all_goals omega

/-- An operator on two strings. -/
theorem binary_string (ht : IsString p t) {op : String} {o : BinOp}
    (ho : BinOp.ofString? op = some o) (a b : String) :
    Agrees m (Eval.operate o (.str a) (.str b)) (binary p op (.str a, t) (.str b, t)) := by
  have hu := unify_same ht (.str a) (.str b) trivial
  unfold IsString at ht
  unfold BinOp.ofString? at ho
  split at ho <;> simp only [Option.some.injEq, reduceCtorEq] at ho <;> subst ho <;>
    simp_all [Agrees, Eval.operate, Eval.binary, Eval.eqVal, Memory.eqVal, binary, ofOption, ofRes,
      ofBasic, reads, order, equal, bind_apply, map_apply, Core.Res.lift,
      Eval.strBytes, bytes]
  all_goals
    rw [Bool.eq_iff_iff]
    simp
  -- `x ≤ y` on lists is `¬ y < x` by definition.
  all_goals exact Decidable.not_not.symm

/-- `==` and `!=` on two booleans. -/
theorem binary_bool (ht : IsBool p t) {op : String} {o : BinOp}
    (ho : BinOp.ofString? op = some o) (hl : o ≠ .land ∧ o ≠ .lor) (a b : Bool) :
    Agrees m (Eval.operate o (.bool a) (.bool b)) (binary p op (.bool a, t) (.bool b, t)) := by
  have hu := unify_same ht (.bool a) (.bool b) trivial
  unfold IsBool at ht
  unfold BinOp.ofString? at ho
  split at ho <;> simp only [Option.some.injEq, reduceCtorEq] at ho <;> subst ho <;>
    simp_all [Agrees, Eval.operate, Eval.binary, Eval.eqVal, Memory.eqVal, binary, ofOption,
      ofBasic, reads, equal, bind_apply, map_apply, Core.Res.lift] <;>
    cases a <;> cases b <;> rfl

end tolean.Go.Run
