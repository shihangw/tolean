import Lean.Elab.Tactic.Omega
import Lean.Elab.Tactic.Simp
import tolean.Go.Length

/-! `int64_omega` and `int32_omega` prove linear arithmetic over signed machine
integers. Only proof files import this module. The translator does not. -/

namespace tolean.Go.IntOmega

open Lean Meta Elab Tactic Elab.Tactic.Omega

-- `omega` understands Euclidean division. Signed division rounds toward zero.
private theorem trunc (a b : Int) :
    a.tdiv b = if 0 ≤ a then a / b else -((-a) / b) := by
  split
  · exact Int.tdiv_eq_ediv_of_nonneg (by omega)
  · rw [← Int.tdiv_eq_ediv_of_nonneg (a := -a) (by omega), Int.neg_tdiv, Int.neg_neg]

-- Move the signed interval to [0, 2^w) so `omega` can introduce a quotient
-- for `%` without a case split on the sign of each intermediate result.
private theorem wrap64 (x : Int) : x.bmod 18446744073709551616 =
    (x + 2^63) % 2^64 - 2^63 := by
  rw [Int.bmod_eq_emod]; split <;> omega

private theorem wrap32 (x : Int) : x.bmod 4294967296 =
    (x + 2^31) % 2^32 - 2^31 := by
  rw [Int.bmod_eq_emod]; split <;> omega

private theorem min64 (a b : Int64) : min a b = if a ≤ b then a else b := rfl
private theorem max64 (a b : Int64) : max a b = if a ≤ b then b else a := rfl
private theorem min32 (a b : Int32) : min a b = if a ≤ b then a else b := rfl
private theorem max32 (a b : Int32) : max a b = if a ≤ b then b else a := rfl

private theorem pow64 (x : Int64) (n : Nat) :
    (x ^ n).toInt = (x.toInt ^ n).bmod (2^64) := by
  induction n with
  | zero => rw [Int64.pow_zero, Int.pow_zero]; rfl
  | succ n ih => rw [Int64.pow_succ, Int64.toInt_mul, ih, Int.bmod_mul_bmod, Int.pow_succ]

private theorem pow32 (x : Int32) (n : Nat) :
    (x ^ n).toInt = (x.toInt ^ n).bmod (2^32) := by
  induction n with
  | zero => rw [Int32.pow_zero, Int.pow_zero]; rfl
  | succ n ih => rw [Int32.pow_succ, Int32.toInt_mul, ih, Int.bmod_mul_bmod, Int.pow_succ]

-- Keep the capped length as one atom. The first three facts below do not
-- branch. Only a proof that needs the exact value uses the last fact.
private def cap (n b : Nat) : Int := (min n b : Nat)

private theorem length64 (xs : List α) : (len xs).toInt = cap xs.length (2^63 - 1) := len_toInt xs
private theorem length32 (xs : List α) : (len32 xs).toInt = cap xs.length (2^31 - 1) := len32_toInt xs

private theorem cap_bounds (n b : Nat) : 0 ≤ cap n b ∧ cap n b ≤ n ∧ cap n b ≤ b ∧
    (cap n b = n ∨ cap n b = b) := by unfold cap; omega

private theorem branches (p : Prop) [Decidable p] (a b : Int) :
    (if a ≤ b then a else b) ≤ (if p then a else b) ∧
    (if p then a else b) ≤ (if a ≤ b then b else a) := by split <;> split <;> omega

private theorem remainder (a b : Int) (h : 0 < b) : -b < a.tmod b ∧ a.tmod b < b :=
  ⟨Int.lt_tmod_of_pos a h, Int.tmod_lt_of_pos a h⟩

-- After projection, a variable, a field or a whole function call can remain
-- under `toInt`. Give `omega` the bounds once for each such expression.
private def ranges (g : MVarId) : MetaM MVarId := g.withContext do
  let atoms ← IO.mkRef ({} : ExprSet)
  let types ← (← getLocalHyps).mapM inferType
  for t in types.push (← g.getType) do
    t.forEach fun x => do
      if !x.hasLooseBVars && [``Int64.toInt, ``Int32.toInt, ``UInt8.toNat, ``Int.tmod,
          ``cap, ``ite].contains (x.getAppFn.constName?.getD .anonymous) then
        atoms.modify (·.insert x)
  let mut goal := g
  for x in ← atoms.get do
    let facts : List Expr ← match x.getAppFnArgs with
      | (``Int64.toInt, #[a]) => pure [mkApp (mkConst ``Int64.le_toInt) a, mkApp (mkConst ``Int64.toInt_lt) a]
      | (``Int32.toInt, #[a]) => pure [mkApp (mkConst ``Int32.le_toInt) a, mkApp (mkConst ``Int32.toInt_lt) a]
      | (``UInt8.toNat, #[a]) => pure [mkApp (mkConst ``UInt8.toNat_lt) a]
      | (``cap, #[a, b]) => pure [mkApp2 (mkConst ``cap_bounds) a b]
      | (``ite, #[α, p, d, a, b]) => do
        if α.isConstOf ``Int && (← getIntValue? a).isSome && (← getIntValue? b).isSome then
          pure [mkApp4 (mkConst ``branches) p d a b]
        else pure []
      | (``Int.tmod, #[a, b]) => do
        if (← getIntValue? b).any (0 < ·) then
          pure [mkApp3 (mkConst ``remainder) a b (← mkDecideProof (← mkLt (toExpr (0 : Int)) b))]
        else pure []
      | _ => pure []
    for f in facts do
      let (_, next) ← goal.note (← mkFreshUserName `bound) f
      goal := next
  return goal

-- A split bound alone cannot stop a single elimination from generating
-- thousands of inequalities. Check the size before multiplying the lower
-- bounds by the upper bounds. Poll Lean between elimination steps too.
private def eliminate (problem : Problem) : OmegaM Problem := do
  let mut p := problem
  for _ in [:problem.numVars + 1] do
    Core.checkSystem "signed integer arithmetic"
    if !p.possible || p.isEmpty then return p
    if p.constraints.size > 256 || p.numVars > 128 ||
        (← Problem.fourierMotzkinSelect p.fourierMotzkinData).size > 512 then
      throwError "too many inequalities; split the goal first"
    p ← (← p.fourierMotzkin).solveEqualities
  throwError "elimination limit reached; split the goal first"

-- Lean 4.30 lets us turn splitting on or off but not limit its depth.
-- Use its own fact extraction and elimination, then spend one level per
-- disjunction. Six levels give at most 64 leaves, even for nested `if`s.
private def solve (depth : Nat) (m : MetaProblem) : OmegaM Expr := do
  let (m, _) ← m.processFacts
  let p ← eliminate m.problem
  if let some proof := p.proveFalse? then return ← instantiateMVars (← proof)
  -- Omega prepends cases from the negated goal. Keep them first, but
  -- delay choices of the exact capped length until after user hypotheses.
  let (caps, cases) ← m.disjunctions.partitionM fun fact => do
    let_expr Or lhs _ := (← inferType fact) | return false
    let_expr Eq _ x _ := lhs | return false
    return x.isAppOf ``cap
  let h :: rest := cases ++ caps
    | throwError "could not prove the goal:\n{← formatErrorMessage m.problem}"
  let depth + 1 := depth | throwError "case split limit (6 levels) reached; split the goal first"
  let_expr Or a b := (← whnfD (← inferType h)) | throwError "expected a disjunction"
  let branch := fun t => withLocalDeclD `case t fun fact => do
    let proof ← solve depth { m with facts := [fact], disjunctions := rest }
    mkLambdaFVars #[fact] proof
  let left ← withoutModifyingState (branch a)
  return mkApp6 (mkConst ``Or.elim) a b (mkConst ``False) h left (← branch b)

-- The simplifier and the final proof use the same solver. The simplifier
-- must not try cases for every intermediate sum.
private def finish (depth : Nat) : TacticM Unit := liftMetaFinishingTactic fun g => do
  let some g ← g.falseOrByContra | return ()
  g.withContext do
    let facts := (← getLocalHyps).toList
    let proof ← OmegaM.run (solve depth { facts }) {}
    g.assign (← mkAuxTheorem (← g.getType) proof (zetaDelta := true))

local elab "word_bound" : tactic => finish 0

-- Point to the original expression rather than the quotient or remainder
-- that appears in the linear constraints. An unused expression need not
-- prevent a proof, so only report it when the proof fails.
private def unsupported (e : Expr) : Bool :=
  !e.hasLooseBVars && match e.getAppFnArgs with
  | (``HMul.hMul, #[_, _, _, _, x, y]) => x.hasFVar && y.hasFVar
  | (``HDiv.hDiv, #[_, _, _, _, _, y]) | (``HMod.hMod, #[_, _, _, _, _, y]) => y.hasFVar
  | (``HShiftLeft.hShiftLeft, _) | (``HShiftRight.hShiftRight, _)
  | (``HAnd.hAnd, _) | (``HOr.hOr, _) | (``HXor.hXor, _) => e.getAppNumArgs == 6
  | _ => false

private def runPart (name : String) : TacticM Unit := do
  let original ← withMainContext do
    return #[← getMainTarget] ++ (← (← getLocalHyps).mapM fun h => do inferType h)
  evalTactic (← `(tactic| (
    simp +zetaDelta -failIfUnchanged only [← decide_not, decide_eq_decide] at *
    all_goals simp -failIfUnchanged only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      Bool.and_eq_false_iff, Bool.or_eq_false_iff, Bool.not_eq_false',
      decide_eq_true_eq, decide_eq_false_iff_not, true_eq_decide_iff, false_eq_decide_iff,
      beq_iff_eq, bne_iff_ne, beq_eq_false_iff_ne, bne_eq_false_iff_eq,
      ne_eq, gt_iff_lt, ge_iff_le, stringLen, stringLen32, sliceLen,
      UInt8.le_iff_toNat_le, UInt8.lt_iff_toNat_lt, ← UInt8.toNat_inj, UInt8.toNat_ofNat,
      ← List.length_eq_zero_iff, length64, length32,
      List.length_map, List.length_append, List.length_nil, List.length_cons, List.length_replicate,
      List.length_set, List.length_reverse, List.length_range, List.length_take, List.length_drop, List.length_dropLast,
      ← Int64.toInt_inj, ← Int32.toInt_inj,
      Int64.lt_iff_toInt_lt, Int64.le_iff_toInt_le, Int32.lt_iff_toInt_lt, Int32.le_iff_toInt_le,
      pow64, pow32, min64, max64, min32, max32, Int.ofNat_eq_natCast, Int64.toNatClampNeg, Int32.toNatClampNeg,
      apply_ite Int64.toInt, apply_ite Int32.toInt,
      Int64.toInt_add, Int64.toInt_sub, Int64.toInt_neg, Int64.toInt_mul, Int64.toInt_div, Int64.toInt_mod,
      Int32.toInt_add, Int32.toInt_sub, Int32.toInt_neg, Int32.toInt_mul, Int32.toInt_div, Int32.toInt_mod,
      Int64.toInt_ofNat', Int64.toInt_ofNat, Int64.toInt_ofInt, Int64.toInt_minValue, Int64.toInt_maxValue,
      Int32.toInt_ofNat', Int32.toInt_ofNat, Int32.toInt_ofInt, Int32.toInt_minValue, Int32.toInt_maxValue,
      Int64.toInt_toInt32, Int32.toInt_toInt64] at *
    all_goals simp -failIfUnchanged only [Int64.size, Int32.size, Nat.reducePow, Int.reducePow, Int.reduceBmod,
      Int.reduceAdd, Int.reduceSub, Int.reduceMul, Int.reduceNeg, Int.reduceNatCast, Int.reduceNatCast',
      Int.reduceTMod, Int.reduceTDiv, Int.tmod_neg] at *)))
  unless (← getGoals).isEmpty do
    -- Derive interval bounds before expanding truncation into branches.
    -- They often suffice to discard every wrap in a sum.
    liftMetaTactic fun g => return [← ranges g]
    evalTactic (← `(tactic| (
      simp -failIfUnchanged only [Int.reduceLE, ↓reduceIte] at *
      -- With a discharger, simp can revisit nested branches exponentially.
      -- Bound that pass too, before the solver gets its six levels.
      all_goals simp -failIfUnchanged (maxSteps := 40000) (disch := word_bound) only [
        Int.bmod_eq_of_le,
        Int.tdiv_eq_ediv_of_nonneg, Int.tmod_eq_emod_of_nonneg] at *
      all_goals simp -failIfUnchanged only [wrap64, wrap32, Int.tmod_def, trunc] at *)))
  unless (← getGoals).isEmpty do
    try finish 6
    catch e =>
      if let some term := original.findSome? (·.find? unsupported) then
        let why := match term.getAppFn.constName? with
          | some ``HMul.hMul => "multiplication needs a constant factor"
          | some ``HDiv.hDiv | some ``HMod.hMod => "division and remainder need a constant divisor"
          | _ => "bitwise operations are not supported"
        throwError "{name}: {why} in {term}"
      throwError "{name}: {e.toMessageData}"

-- Split postconditions before negating them. Each part gets its own case budget.
private def run (name : String) : TacticM Unit := focus do
  evalTactic (← `(tactic| repeat' first | apply And.intro | apply Iff.intro | exact True.intro | intro))
  for g in ← getGoals do
    setGoals [g]
    runPart name

/-- Prove linear arithmetic with exact signed overflow on `Int64` and `Int32`. -/
elab "int64_omega" : tactic => run "int64_omega"

/-- The same tactic as `int64_omega`. Both accept either width. -/
elab "int32_omega" : tactic => run "int32_omega"

end tolean.Go.IntOmega
