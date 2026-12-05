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

private def point (n : Int) : Eval.Val := .strct [("X", .int n)]
private def structIR : List IR.Decl :=
  [.function "F" [("x", .struct ⟨"", "P"⟩), ("y", .struct ⟨"", "P"⟩)] .bool
    (.value (.eq (.var "x") (.var "y")))]
private def wrongCompare (a b : Int) : Bool := decide (a ≠ b)

-- Field comparison must reduce the surrounding operation as well.
example (xs : List Int) (i b : Int) :
    IR.runIn (IR.functions structIR) ⟨"", "F"⟩
        [sliceAt (xs.map point) i (point 0), point b] =
      some (.ok (.bool (decide (sliceAt xs i 0 = b)))) := by
  go_link [structIR, point]

example (a b : Int) :
    IR.runIn (IR.functions structIR) ⟨"", "F"⟩ [point a, point b] =
      some (.ok (.bool (decide (a = b)))) := by
  go_link [structIR, point]

example (xs : List Int) (i b : Int) : (xs, i, b) = (xs, i, b) := by
  fail_if_success
    have : IR.runIn (IR.functions structIR) ⟨"", "F"⟩
        [sliceAt (xs.map point) i (point 0), point b] =
        some (.ok (.bool (wrongCompare (sliceAt xs i 0) b))) := by
      go_link [structIR, point, wrongCompare]
  fail_if_success
    have : IR.runIn (IR.functions structIR) ⟨"", "F"⟩ [point 1, point 2] =
        some (.ok (.bool true)) := by
      go_link [structIR, point]
  fail_if_success
    have : IR.runIn (IR.functions structIR) ⟨"", "F"⟩ [point 1, point 1] =
        some (.ok (.bool false)) := by
      go_link [structIR, point]
  rfl
