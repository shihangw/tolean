import tolean.Go.Proof.PointerPass

namespace tolean.Go.Run.PointerPass
open tolean.Go.Syntax

private theorem call_inOrder (p : Eval.Program) (g : String) (vs : List Eval.Val) (f : Nat) :
    applyFunc p (f + 1) g vs = Eval.runIn p.inOrder g vs f := by
  unfold applyFunc Eval.runIn
  simp only [Eval.inOrder_toProgram]
  cases h : p.funcs.lookup g with
  | none => rfl
  | some pair =>
    rcases pair with ⟨params, body⟩
    simp only [Option.bind_eq_bind, Option.bind_some]
    split
    · rfl
    · cases Eval.execStmt p.inOrder f (params.zip vs).reverse body with
      | none => rfl
      | some flow => cases flow <;> rfl

/-- The signature of a scalar entry point, not a method or a constructor. -/
def entry (source : List Decl) (g : String) : Option (List Kind × Kind) := do
  let d ← infer source
  if g ∉ d.roots then none else
    return (d.params g, d.result g)

/-- The source call returns the encoded result of the Lean function or raises the same panic. -/
def Matches (p : Program) (g : String) (ws : List TVal) (k : Kind) (result : Except Eval.Val Eval.Val) : Prop :=
  ∃ n, match result with
    | .ok v => ∃ us m, run p n g ws = some (.ok us, m) ∧ Returns p (fun _ => False) [k] m v us
    | .error v => ∃ e m, run p n g ws = some (.error e, m) ∧ v = .panic e

/-- The value certificate gives a result at a known fuel. This rules out the
out-of-fuel case of `run_lower_agrees`. -/
theorem source_sound {source : List Decl} {g : String} {ks : List Kind} {k : Kind}
    {vs : List Eval.Val} {ws : List TVal} {result : Except Eval.Val Eval.Val}
    (checked : check source = true) (sig : entry source g = some (ks, k))
    (args : Vals (program {} source) (fun _ => False) [] ks vs ws)
    (cert : Eval.runIn (Eval.program (Pointers.lower source)).inOrder g vs = some result) :
    Matches (program {} source) g ws k result := by
  obtain ⟨d, hd, _⟩ := lower_agrees checked
  by_cases hg : g ∈ d.roots
  · simp [entry, hd, hg] at sig
    obtain ⟨rfl, rfl⟩ := sig
    have h := run_lower_agrees checked hd hg args 65
    rw [call_inOrder _ _ _ 64, cert] at h
    cases result <;> exact h
  · simp [entry, hd, hg] at sig

end tolean.Go.Run.PointerPass
