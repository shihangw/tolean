import tolean.Go.Certify.Tactic
import tolean.Go.Certify.Word

/-! An entry point for linking a printed definition over `Int64` to the
existing intermediate code. Project the result before `go_join` looks for
a branch: it cannot see an `if` under `Int64.toInt`. -/

namespace tolean.Go.Certify.Word

open Eval (Val)

theorem enc_eq (x : Int64) : enc x = .int x.toInt := rfl

theorem toInt_ite (p : Prop) [Decidable p] (a b : Int64) :
    (if p then a else b).toInt = if p then a.toInt else b.toInt := by split <;> rfl

macro "go_word_link" "[" defs:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    simp -failIfUnchanged only [$defs,*, pair, slice, encExcept_ite, encExcept_ok, encExcept_error,
      enc_eq, toInt_ite, add, sub, mul, neg, div, Int64.toInt_mod, Int64.toInt_zero, Int64.toInt_one,
      Int64.toInt_ofNat, Int64.size, Nat.reducePow, Int.reduceBmod, Int.reduceNatCast,
      gt_iff_lt, ge_iff_le, Int64.lt_iff_toInt_lt, Int64.le_iff_toInt_le, ← Int64.toInt_inj,
      pure, Except.pure, throw, throwThe, MonadExceptOf.throw]
    all_goals go_link [gt_iff_lt, ge_iff_le, enc_eq, add, sub, mul, neg, div, Int64.toInt_mod]))

end tolean.Go.Certify.Word
