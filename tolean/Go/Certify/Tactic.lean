import Lean.Elab.Tactic
import tolean.Go.Proof.Package
import tolean.IR.Equality

/-!
What a Go certificate imports: the encoding of a result that can panic, and
the `go_link` tactic that proves a link theorem. `tolean/Go/Certify.lean`
writes the certificates. It stays apart from this file, so that the
translator and the playground do not depend on the proofs.
-/
namespace tolean.Go.Certify

open tolean tolean.Go.Syntax

/-- The value that the interpreter gives for a result of a function that can
panic: `.ok` of the encoded value, or `.error` of the panic's message. -/
def encExcept {α : Type} (enc : α → Eval.Val) : Except String α → Except Eval.Val Eval.Val
  | .ok v => .ok (enc v)
  | .error m => .error (.str m)

/-- `xs[i]` on a slice, with the test of the index written as the test that
`Go.sliceFault` makes, so that one split decides both. The output tests the
index first, so the second branch is never taken. -/
theorem sliceAt_eq {α : Type _} (xs : List α) (i : Int) (z : α) :
    tolean.Go.sliceAt xs i z =
      if h : 0 ≤ i ∧ i < xs.length then xs[i.toNat]'(by omega) else xs.getD i.toNat z := by
  unfold tolean.Go.sliceAt
  split
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show i.toNat < xs.length by omega)]
  · rfl

open Lean Elab Tactic Meta in
/-- Split the goal on the condition of an `if` in the goal or a hypothesis
that does not depend on a bound variable. `split` takes only an `if` that the goal matches on at the
top, and the evaluator binds the result of a branch before it matches. -/
elab "go_split" : tactic => withMainContext do
  let target ← instantiateMVars (← getMainTarget)
  -- A condition that a hypothesis decides already is left alone, so that
  -- the split cannot repeat itself.
  let known ← (← getLocalHyps).toList.mapM fun h => do instantiateMVars (← inferType h)
  let decided (c : Lean.Expr) : Bool :=
    known.any fun t => t == c || t == mkNot c
  let undecided (t : Lean.Expr) := t.find? fun e =>
      (e.isAppOfArity ``ite 5 || e.isAppOfArity ``dite 5) && !e.hasLooseBVars &&
        !decided (e.getArg! 1)
  -- An `if` in a hypothesis comes from a match on the printed result that
  -- `split` has turned into an equation.
  let some e := (target :: known).findSome? undecided
    | throwError "go_split: no undecided if in the goal or its hypotheses"
  let stx ← Term.exprToSyntax (e.getArg! 1)
  evalTactic (← `(tactic| by_cases hc : $stx))

/-- `simp_all` with the evaluator of the IR, the lemmas about slices, and
the printed definitions named in `defs`. -/
syntax "go_simp" "[" Lean.Parser.Tactic.simpLemma,* "]" : tactic

macro_rules
  | `(tactic| go_simp [$defs,*]) => `(tactic| simp_all [tolean.Go.IR.runIn, tolean.Go.IR.functions, tolean.Go.IR.Body.exec,
        tolean.Go.IR.Expr.eval, tolean.Go.IR.Expr.evalList, tolean.Go.IR.Expr.evalFields,
        tolean.Go.IR.ExprExt.apply, tolean.Go.IR.bindState, tolean.IR.IntOp.apply,
        tolean.IR.Order.apply, tolean.IR.Division.apply, tolean.Go.Eval.eqVal,
        tolean.Go.Eval.Env.set, tolean.Go.Eval.fieldOf, tolean.Go.Eval.tupleVal,
        tolean.Go.Eval.untuple, tolean.Go.Eval.bindings, tolean.Go.Eval.pushAll,
        tolean.Go.after, encExcept, sliceAt_eq, tolean.Go.indexMessage_ne,
        tolean.Go.sliceLen, tolean.Go.sliceFault, tolean.Go.sliceSet, List.map_set,
        List.lookup, pure, Except.pure, bind, Except.bind, throw, throwThe,
        MonadExceptOf.throw, $defs,*])

/-- The proof of a link theorem: unfold the evaluator of the IR on the IR
and on the printed definitions named in `defs`, then split each branch. -/
syntax "go_link" "[" Lean.Parser.Tactic.simpLemma,* "]" : tactic

macro_rules
  | `(tactic| go_link [$defs,*]) => `(tactic| (
      simp [tolean.Go.IR.runIn, tolean.Go.IR.functions, tolean.Go.IR.Body.exec,
        tolean.Go.IR.Expr.eval, tolean.Go.IR.Expr.evalList, tolean.Go.IR.Expr.evalFields,
        tolean.Go.IR.ExprExt.apply, tolean.Go.IR.bindState, tolean.IR.IntOp.apply,
        tolean.IR.Order.apply, tolean.IR.Division.apply, tolean.Go.Eval.eqVal,
        tolean.Go.Eval.Env.set, tolean.Go.Eval.fieldOf, tolean.Go.Eval.tupleVal,
        tolean.Go.Eval.untuple, tolean.Go.Eval.bindings, tolean.Go.Eval.pushAll,
        tolean.Go.after, encExcept, sliceAt_eq, tolean.Go.indexMessage_ne,
        tolean.Go.sliceLen, tolean.Go.sliceFault, tolean.Go.sliceSet, List.map_set,
        List.lookup, pure, Except.pure, bind, Except.bind, throw, throwThe,
        MonadExceptOf.throw, $defs,*]
      -- A split on a match of a struct names its fields `fs`, with an
      -- equation `[…] = fs` that `simp_all` would rewrite the wrong way, so
      -- the fields are substituted.
      all_goals repeat' ((first | split | go_split) <;> try go_simp [$defs,*] <;>
        try (subst_vars; go_simp [$defs,*]))
      -- Two branches can decide the same order with opposite results.
      all_goals omega))

end tolean.Go.Certify
