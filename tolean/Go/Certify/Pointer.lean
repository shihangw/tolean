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

/-- Compute all scalar entry signatures together. A certificate records the
result once so that each call only needs a lookup in the resulting list. -/
def entries (source : List Decl) : List (String × List Kind × Kind) :=
  match infer source with
  | none => []
  | some d => d.roots.map fun g => (g, d.params g, d.result g)

/-- The source call returns the encoded result of the Lean function or raises the same panic. -/
def Matches (p : Program) (g : String) (ws : List TVal) (k : Kind) (result : Except Eval.Val Eval.Val) : Prop :=
  ∃ n, match result with
    | .ok v => ∃ us m, run p n g ws = some (.ok us, m) ∧ Returns p (fun _ => False) [k] m v us
    | .error v => ∃ e m, run p n g ws = some (.error e, m) ∧ v = .panic e

/-- The value certificate gives a result at a known fuel. This rules out the
out-of-fuel case of `run_lower_agrees`. -/
theorem source_sound {source : List Decl} {g : String} {ks : List Kind} {k : Kind}
    {vs : List Eval.Val} {ws : List TVal} {result : Except Eval.Val Eval.Val}
    {table : List (String × List Kind × Kind)}
    (checked : check source = true) (sigs : entries source = table) (sig : table.lookup g = some (ks, k))
    (args : Vals (program {} source) (fun _ => False) [] ks vs ws)
    (cert : Eval.runIn (Eval.program (Pointers.lower source)).inOrder g vs = some result) :
    Matches (program {} source) g ws k result := by
  obtain ⟨d, hd, _⟩ := lower_agrees checked
  have hmem := mem_of_lookup sig
  rw [← sigs, entries, hd] at hmem
  obtain ⟨name, hg, he⟩ := List.mem_map.mp hmem
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl, rfl⟩ := he
  have h := run_lower_agrees checked hd hg args 65
  rw [call_inOrder _ _ _ 64, cert] at h
  cases result <;> exact h

end tolean.Go.Run.PointerPass
