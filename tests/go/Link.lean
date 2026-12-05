import tolean.Go.Certify.Tactic

open tolean.Go
open tolean.Go.Certify

private def ir : List IR.Decl := [.function "F" [] .int (.value (.int 1))]
private def correct : Int := 1
private def wrong : Int := 2

example : IR.runIn (IR.functions ir) ⟨"", "F"⟩ [] = some (.ok (.int correct)) := by
  go_link [ir, correct]

-- A wrong printed definition must not acquire a link theorem.
example : True := by
  fail_if_success
    have : IR.runIn (IR.functions ir) ⟨"", "F"⟩ [] = some (.ok (.int wrong)) := by
      go_link [ir, wrong]
  trivial

-- An index lemma must check the zero value, even when every in-range
-- element has the right encoding.
example (xs : List Bool) (i : Int) : (xs, i) = (xs, i) := by
  fail_if_success
    have : sliceAt (xs.map Eval.Val.bool) i (.bool true) =
        .bool (sliceAt xs i false) := by
      go_link []
  rfl

example (xs : List Bool) (i : Int) :
    sliceAt (xs.map Eval.Val.bool) i (.bool false) = .bool (sliceAt xs i false) := by
  simp only [linkSliceAt]
  rfl

-- Branches may not be interchanged by the encoder.
example (b : Bool) : b = b := by
  fail_if_success
    have : encExcept Eval.Val.int (if b then Except.ok 1 else Except.ok 2) =
        (if b then Except.ok (.int 2) else Except.ok (.int 1)) := by
      go_link []
  rfl

#print axioms sliceAt_map
#print axioms sliceAt_map_default
#print axioms sliceAt_eq_zero
#print axioms sliceSet_map
#print axioms bindState_cons
#print axioms encExcept_ite
