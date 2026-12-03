import Lean.Elab.Tactic
import tolean.Go.Proof.Package
import tolean.IR.Equality
import tolean.Go.Certify.Loop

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

/- `simp [ExprExt.apply]` needs the equations of its `match`, and Lean
builds them on first use. This file caches them once so that certificates
import them instead of rebuilding them in each proof. -/
run_meta do
  let _ ← Lean.Meta.Match.getEquationsFor ``tolean.Go.IR.ExprExt.apply.match_1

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

/-- An element of a slice of slices is a slice, also out of range, where it
is the zero value: the outer index of `xss[i][j]` can be out of range while
the output evaluates the expression that panics. -/
theorem getD_map_slice {α : Type _} (o : Option α) (f : α → List Eval.Val) (d : List Eval.Val) :
    (o.map fun x => Eval.Val.slice (f x)).getD (.slice d) = .slice ((o.map f).getD d) := by
  cases o <;> rfl

/-- Both branches of an element of a slice of slices are slices. With the
test inside, the match of the next operation on its arguments sees a
`Val.slice` and reduces, instead of carrying the whole match into each
branch. -/
theorem dite_slice {c : Prop} [Decidable c] (a : c → List Eval.Val) (b : List Eval.Val) :
    (if h : c then Eval.Val.slice (a h) else Eval.Val.slice b) =
      .slice (if h : c then a h else b) := by
  split <;> rfl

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

/-- The evaluator binds the result of an `if` before it matches it: `simp`
binds each branch instead, so that the match sees the branch's value (#410). -/
theorem ite_bind_option {α β : Type} (c : Prop) [Decidable c] (a b : Option α)
    (f : α → Option β) : (if c then a else b).bind f = if c then a.bind f else b.bind f := by
  split <;> rfl

open Lean Meta in
/-- `wrap64` of an integer literal is a literal, so that a condition on
constants alone decides itself instead of splitting the proof (#410). -/
dsimproc reduceWrap64 (tolean.Go.wrap64 _) := fun e => do
  let some n ← getIntValue? e.appArg! | return .continue
  return .done (toExpr (tolean.Go.wrap64 n))

open Lean Elab Tactic in
/-- Turn each hypothesis or condition `x = e`, where `x` occurs in `e`, into
`e = x`. A split on a condition such as `p = 666 - p` gives one, and
`simp_all` would rewrite `x` inside `e` forever (#410). -/
elab "go_orient" : tactic => withMainContext do
  let mut g ← getMainGoal
  for h in ← getLocalHyps do
    let t ← instantiateMVars (← Meta.inferType h)
    if let some (_, a, b) := t.eq? then
      if a != b && (b.find? (· == a)).isSome then
        let proof ← Meta.mkEqSymm h
        let (_, g') ← (← g.assert (← h.fvarId!.getUserName) (← Meta.mkEq b a) proof).intro1P
        g ← g'.clear h.fvarId!
  replaceMainGoal [g]
  -- The condition of an `if` in the goal too: `simp` assumes it in the
  -- branch where it holds.
  let found ← IO.mkRef (#[] : Array (Lean.Expr × Lean.Expr))
  (← instantiateMVars (← getMainTarget)).forEach fun t => do
    if let some (_, a, b) := t.eq? then
      if !t.hasLooseBVars && a != b && (b.find? (· == a)).isSome then
        found.modify (·.push (a, b))
  for (a, b) in ← found.get do
    let sa ← Term.exprToSyntax a
    let sb ← Term.exprToSyntax b
    evalTactic (← `(tactic| try simp only [@eq_comm _ $sa $sb]))

open Lean Elab Tactic in
/-- Split on each `Bool` variable and each condition `decide c` in the goal,
at most four of them. Two branches of the printed function can leave a goal
that `simp_all` cannot decide on the whole but can in each case (#410). -/
elab "go_bools" : tactic => withMainContext do
  let target ← instantiateMVars (← getMainTarget)
  let found ← IO.mkRef (#[] : Array Lean.Expr)
  target.forEach fun e => do
    if e.isAppOfArity ``Decidable.decide 2 && !e.hasLooseBVars then
      found.modify fun a => if a.contains (e.getArg! 0) then a else a.push (e.getArg! 0)
  let conds ← found.get
  let mut vars : Array Lean.Expr := #[]
  for h in ← getLocalHyps do
    if (← instantiateMVars (← Meta.inferType h)).isConstOf ``Bool && target.containsFVar h.fvarId! then
      vars := vars.push h
  if conds.size + vars.size == 0 || conds.size + vars.size > 4 then
    throwError "go_bools: no or too many cases"
  for v in vars do
    let stx ← Term.exprToSyntax v
    evalTactic (← `(tactic| all_goals cases $stx:term))
  for c in conds do
    let stx ← Term.exprToSyntax c
    evalTactic (← `(tactic| all_goals by_cases $stx))

open Lean Elab Tactic in
/-- Replace a loop's `List.foldlM` in the goal by its result, then split on
that result. The evaluator's side and the printed side run the same fold,
with instances that can differ in form only, and a split on each side by
itself leaves the two results unrelated (#405). -/
elab "go_fold" : tactic => withMainContext do
  let target ← instantiateMVars (← getMainTarget)
  let found ← IO.mkRef (#[] : Array Lean.Expr)
  target.forEach fun e => do
    if e.isAppOfArity ``List.foldlM 7 && !e.hasLooseBVars then found.modify (·.push e)
  let folds ← found.get
  let some e := folds[0]?
    | throwError "go_fold: no List.foldlM in the goal"
  -- The other folds that equal `e` by unfolding become `e`.
  let mut same : Array Lean.Expr := #[]
  for f in folds do
    if f != e && (← Meta.withNewMCtxDepth (Meta.isDefEq f e)) then same := same.push f
  let target := target.replace fun t => if same.contains t then some e else none
  replaceMainGoal [← (← getMainGoal).replaceTargetDefEq target]
  let stx ← Term.exprToSyntax e
  evalTactic (← `(tactic| (generalize $stx = r; cases r)))

open Lean Elab Tactic in
/-- Split each hypothesis `a ∧ b` in two, so that `subst_vars` sees the
equations in it. A split on a match of two values gives such a hypothesis. -/
elab "go_and" : tactic => liftMetaTactic fun g => do return [← g.casesAnd]

/-- `simp_all` with the evaluator of the IR, the lemmas about slices, and
the printed definitions named in `defs`. -/
syntax "go_simp" "[" Lean.Parser.Tactic.simpLemma,* "]" : tactic

macro_rules
  | `(tactic| go_simp [$defs,*]) => `(tactic| simp_all [tolean.Go.IR.runIn, tolean.Go.IR.functions,
        tolean.Go.IR.Expr.eval, tolean.Go.IR.Expr.evalList, tolean.Go.IR.Expr.evalFields,
        tolean.Go.IR.ExprExt.apply, tolean.Go.IR.bindState, tolean.IR.IntOp.apply,
        tolean.IR.Order.apply, tolean.IR.Division.apply, tolean.Go.Eval.eqVal,
        tolean.Go.Eval.Env.set, tolean.Go.Eval.fieldOf, tolean.Go.Eval.tupleVal,
        tolean.Go.Eval.untuple, tolean.Go.Eval.bindings, tolean.Go.Eval.pushAll,
        tolean.Go.after, encExcept, sliceAt_eq, getD_map_slice, dite_slice, tolean.Go.indexMessage_ne,
        tolean.Go.sliceLen, tolean.Go.sliceFault, tolean.Go.sliceSet, List.map_set,
        tolean.Go.sliceFrom, tolean.Go.sliceFromFault, tolean.Go.sliceFromMessage_ne, ← List.map_drop,
        List.lookup, pure, Except.pure, bind, Except.bind, throw, throwThe,
        MonadExceptOf.throw, reduceWrap64, ite_bind_option, $defs,*])

/-- The proof of a link theorem, with the equations of `Body.exec` in
`defs`. -/
syntax "go_link_with" "[" Lean.Parser.Tactic.simpLemma,* "]" : tactic

macro_rules
  | `(tactic| go_link_with [$defs,*]) => `(tactic| (
      simp [tolean.Go.IR.runIn, tolean.Go.IR.functions,
        tolean.Go.IR.Expr.eval, tolean.Go.IR.Expr.evalList, tolean.Go.IR.Expr.evalFields,
        tolean.Go.IR.ExprExt.apply, tolean.Go.IR.bindState, tolean.IR.IntOp.apply,
        tolean.IR.Order.apply, tolean.IR.Division.apply, tolean.Go.Eval.eqVal,
        tolean.Go.Eval.Env.set, tolean.Go.Eval.fieldOf, tolean.Go.Eval.tupleVal,
        tolean.Go.Eval.untuple, tolean.Go.Eval.bindings, tolean.Go.Eval.pushAll,
        tolean.Go.after, encExcept, sliceAt_eq, getD_map_slice, dite_slice, tolean.Go.indexMessage_ne,
        tolean.Go.sliceLen, tolean.Go.sliceFault, tolean.Go.sliceSet, List.map_set,
        tolean.Go.sliceFrom, tolean.Go.sliceFromFault, tolean.Go.sliceFromMessage_ne, ← List.map_drop,
        List.lookup, pure, Except.pure, bind, Except.bind, throw, throwThe,
        MonadExceptOf.throw, reduceWrap64, ite_bind_option, $defs,*]
      -- A split on a match of a struct names its fields `fs`, with an
      -- equation `[…] = fs` that `simp_all` would rewrite the wrong way, so
      -- the fields are substituted. A split on a match of a list of values
      -- gives a conjunction of such equations, which `go_and` splits first.
      all_goals repeat' ((first | go_fold | split | go_split) <;> try go_orient <;> try go_simp [$defs,*] <;>
        try (go_and; subst_vars; go_simp [$defs,*]))
      -- Two branches can decide the same order with opposite results. A
      -- fold can be left with two step functions that differ in instances
      -- only, which `rfl` unfolds.
      -- A comparison of two structs compares their fields. A goal over
      -- booleans can need a split on each of them.
      all_goals first
        | omega
        | rfl
        | simp_all [tolean.Go.Eval.eqFields_nil, tolean.Go.Eval.eqFields_cons,
            tolean.Go.Eval.eqBasic]
        | (go_bools <;> simp_all)))

/-- The proof of a link theorem: unfold the evaluator of the IR on the IR
and on the printed definitions named in `defs`, then split each branch. -/
macro "go_link" "[" defs:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| go_link_with [tolean.Go.IR.Body.exec, $defs,*])

/-- `go_link` for a function with loops. It unfolds each equation of
`Body.exec` but the loop's, `eq_11`, so that the loop lemmas in `defs`
rewrite each loop. -/
macro "go_loop_link" "[" defs:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| go_link_with [tolean.Go.IR.Body.exec.eq_1, tolean.Go.IR.Body.exec.eq_2,
    tolean.Go.IR.Body.exec.eq_3, tolean.Go.IR.Body.exec.eq_4, tolean.Go.IR.Body.exec.eq_5,
    tolean.Go.IR.Body.exec.eq_6, tolean.Go.IR.Body.exec.eq_7, tolean.Go.IR.Body.exec.eq_8,
    tolean.Go.IR.Body.exec.eq_9, tolean.Go.IR.Body.exec.eq_10, tolean.Go.IR.Body.exec.eq_12,
    $defs,*])

/-! ### The link proof of deeper indexes (#406, #425)

The tactics above are the link proof that main certifies with, and every
function that main's rules admit keeps them. A function that only the
rules of #425 admit takes the tactics below instead: they name each
element of a list and case on each test of an index, so a chain of
indexes costs one rewrite per level. -/

/-- The test of an index in the interpreter, as the printed function writes
it. -/
theorem imp_le_iff (a n : Int) : (0 ≤ a → n ≤ a) ↔ (a < 0 ∨ n ≤ a) := by omega

/-- An element of a slice of slices, as the interpreter reads it: the
element of the printed list, encoded. The zero value of an element out of
range is the empty slice on both sides. With this lemma, each index of
`xs[i][j]` rewrites the one before it, instead of splitting the proof on
whether the index is in range, so a chain of indexes costs one rewrite per
index (#406, #425). -/
theorem getD_map_slice_map {α : Type _} (o : Option (List α)) (g : α → Eval.Val) :
    (o.map fun x => Eval.Val.slice (x.map g)).getD (.slice []) = .slice ((o.getD []).map g) := by
  cases o <;> rfl


open Lean Elab Tactic in
/-- Split each hypothesis `a ∧ b` in two, so that `subst_vars` sees the
equations in it. A split on a match of two values gives such a hypothesis.
It fails when no hypothesis is an equation of a variable or a conjunction
with an equation. -/
elab "go_and_deep" : tactic => liftMetaTactic fun g => g.withContext do
  -- Only a conjunction with an equation: one of bounds, such as the test
  -- of an index, gives `subst_vars` nothing, and the `simp_all` after it
  -- costs as much as the whole proof again (#406).
  let mut found := false
  for h in ← getLocalHyps do
    let t ← instantiateMVars (← Meta.inferType h)
    if (t.isAppOfArity ``And 2 && (t.find? (·.isEq)).isSome) ||
        (t.isEq && ((t.getArg! 1).isFVar || (t.getArg! 2).isFVar)) then
      found := true
  if !found then throwError "go_and_deep: no equation to substitute"
  return [← g.casesAnd]

open Lean Elab Tactic in
/-- A case on the outermost test of an index in the goal, `i < 0 ∨ n ≤ i`. -/
elab "go_ite" : tactic => withMainContext do
  let target ← instantiateMVars (← getMainTarget)
  let some e := target.find? fun e => e.isAppOfArity ``ite 5 && !(e.getArg! 1).hasLooseBVars &&
      (e.getArg! 1).isAppOfArity ``Or 2 && ((e.getArg! 1).getArg! 0).isAppOfArity ``LT.lt 4
    | throwError "go_ite: no test of an index in the goal"
  let stx ← Term.exprToSyntax (e.getArg! 1)
  evalTactic (← `(tactic| by_cases h : $stx))

open Lean Elab Tactic in
/-- Name an element `xs[i]?.getD d` of a list variable `xs` in the goal.
After the rewrites, both sides read the same element, the printed function
directly and the interpreter under the encoder, so the proof needs nothing
about it. Repeated, it turns an index of any depth into one level at a
time, and a later split sees a variable in place of the chain (#406). -/
elab "go_gen" : tactic => withMainContext do
  let target ← instantiateMVars (← getMainTarget)
  let some e := target.find? fun e =>
      e.isAppOfArity ``Option.getD 3 && !e.hasLooseBVars &&
        (e.getArg! 1).isAppOfArity ``GetElem?.getElem? 7 && ((e.getArg! 1).getArg! 5).isFVar
    | throwError "go_gen: no element of a list variable in the goal"
  let stx ← Term.exprToSyntax e
  evalTactic (← `(tactic| generalize $stx = y))

open Lean Elab Tactic in
/-- Split on an element `xs[i]?` of a list in the goal or a hypothesis: whether the index is
in range. The interpreter encodes the element before it takes the zero value
of an index out of range, and the printed function after, so the two agree
in each case only. -/
elab "go_opt" : tactic => withMainContext do
  let target ← instantiateMVars (← getMainTarget)
  let hyps ← (← getLocalHyps).toList.mapM fun h => do instantiateMVars (← Meta.inferType h)
  -- The equation that an earlier split leaves, `xs[i]? = some x`, is no new
  -- case.
  let isElem (e : Lean.Expr) := e.isAppOfArity ``GetElem?.getElem? 7
  let hyps := hyps.filter fun t => !(t.isEq && isElem (t.getArg! 1))
  let some e := (target :: hyps).findSome? fun t =>
      t.find? fun e => isElem e && !e.hasLooseBVars
    | throwError "go_opt: no element of a list in the goal or its hypotheses"
  let stx ← Term.exprToSyntax e
  evalTactic (← `(tactic| cases _ : $stx))

/-- `simp_all` with the evaluator of the IR, the lemmas about slices, and
the printed definitions named in `defs`. -/
syntax "go_simp_deep" "[" Lean.Parser.Tactic.simpLemma,* "]" : tactic

macro_rules
  | `(tactic| go_simp_deep [$defs,*]) => `(tactic| simp_all [tolean.Go.IR.runIn, tolean.Go.IR.functions,
        tolean.Go.IR.Expr.eval, tolean.Go.IR.Expr.evalList, tolean.Go.IR.Expr.evalFields,
        tolean.Go.IR.ExprExt.apply, tolean.Go.IR.bindState, tolean.IR.IntOp.apply,
        tolean.IR.Order.apply, tolean.IR.Division.apply, tolean.Go.Eval.eqVal,
        tolean.Go.Eval.Env.set, tolean.Go.Eval.fieldOf, tolean.Go.Eval.tupleVal,
        tolean.Go.Eval.untuple, tolean.Go.Eval.bindings, tolean.Go.Eval.pushAll,
        tolean.Go.after, encExcept, tolean.Go.sliceAt, List.getD_eq_getElem?_getD, List.getElem?_map,
        Option.getD_map, getD_map_slice_map, tolean.Go.indexMessage_ne,
        tolean.Go.sliceLen, tolean.Go.sliceFault, tolean.Go.sliceSet, List.map_set,
        tolean.Go.sliceFrom, tolean.Go.sliceFromFault, tolean.Go.sliceFromMessage_ne, ← List.map_drop,
        List.lookup, pure, Except.pure, bind, Except.bind, throw, throwThe,
        MonadExceptOf.throw, reduceWrap64, ite_bind_option, $defs,*])

/-- The proof of a link theorem, with the equations of `Body.exec` in
`defs`. -/
syntax "go_deep_link_with" "[" Lean.Parser.Tactic.simpLemma,* "]" : tactic

macro_rules
  | `(tactic| go_deep_link_with [$defs,*]) => `(tactic| (
      simp [tolean.Go.IR.runIn, tolean.Go.IR.functions,
        tolean.Go.IR.Expr.eval, tolean.Go.IR.Expr.evalList, tolean.Go.IR.Expr.evalFields,
        tolean.Go.IR.ExprExt.apply, tolean.Go.IR.bindState, tolean.IR.IntOp.apply,
        tolean.IR.Order.apply, tolean.IR.Division.apply, tolean.Go.Eval.eqVal,
        tolean.Go.Eval.Env.set, tolean.Go.Eval.fieldOf, tolean.Go.Eval.tupleVal,
        tolean.Go.Eval.untuple, tolean.Go.Eval.bindings, tolean.Go.Eval.pushAll,
        tolean.Go.after, encExcept, tolean.Go.sliceAt, List.getD_eq_getElem?_getD, List.getElem?_map,
        Option.getD_map, getD_map_slice_map, tolean.Go.indexMessage_ne,
        tolean.Go.sliceLen, tolean.Go.sliceFault, tolean.Go.sliceSet, List.map_set,
        tolean.Go.sliceFrom, tolean.Go.sliceFromFault, tolean.Go.sliceFromMessage_ne, ← List.map_drop,
        List.lookup, pure, Except.pure, bind, Except.bind, throw, throwThe,
        MonadExceptOf.throw, reduceWrap64, ite_bind_option, $defs,*]
      -- Name each element of a list variable, so that an index of any depth
      -- leaves one test per level. The interpreter tests `0 ≤ i → n ≤ i`,
      -- the printed function `i < 0 ∨ n ≤ i`. Once the two agree, a case
      -- on each test, outermost first, decides it on both sides by `simp
      -- only`. A `simp_all` at each level would cost twice the one below
      -- it, so it runs once on each leaf (#406).
      -- The goal is left as it was unless this closes it, and it starts only
      -- when the goal reads an element of a list variable.
      all_goals try
        (go_gen; (repeat go_gen); (try simp only [imp_le_iff])
         (repeat' (go_ite <;> (try simp only [*, ↓reduceIte, not_false_eq_true])))
         (all_goals simp_all); done)
      -- A split on a match of a struct names its fields `fs`, with an
      -- equation `[…] = fs` that `simp_all` would rewrite the wrong way, so
      -- the fields are substituted. A split on a match of a list of values
      -- gives a conjunction of such equations, which `go_and` splits first.
      all_goals repeat' ((first | go_fold | split | go_split | go_opt) <;> try go_orient <;> try go_simp_deep [$defs,*] <;>
        try (go_and_deep; subst_vars; go_simp_deep [$defs,*]))
      -- Two branches can decide the same order with opposite results. A
      -- fold can be left with two step functions that differ in instances
      -- only, which `rfl` unfolds.
      -- A comparison of two structs compares their fields. A goal over
      -- booleans can need a split on each of them.
      all_goals first
        | omega
        | rfl
        | simp_all [tolean.Go.Eval.eqFields_nil, tolean.Go.Eval.eqFields_cons,
            tolean.Go.Eval.eqBasic]
        | ((repeat' (go_opt <;> try go_simp_deep [$defs,*])); done)
        -- A read after a write of a list literal: the same index reads the
        -- value written, another one the item of the literal.
        | ((subst_vars; simp only [List.getElem_set, List.getElem_cons]
            repeat' (split <;> (try simp_all) <;> (try omega))); done)
        | (go_bools <;> simp_all)))

/-- The proof of a link theorem: unfold the evaluator of the IR on the IR
and on the printed definitions named in `defs`, then split each branch. -/
macro "go_deep_link" "[" defs:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| go_deep_link_with [tolean.Go.IR.Body.exec, $defs,*])

/-- `go_deep_link` for a function with loops. It unfolds each equation of
`Body.exec` but the loop's, `eq_11`, so that the loop lemmas in `defs`
rewrite each loop. -/
macro "go_deep_loop_link" "[" defs:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| go_deep_link_with [tolean.Go.IR.Body.exec.eq_1, tolean.Go.IR.Body.exec.eq_2,
    tolean.Go.IR.Body.exec.eq_3, tolean.Go.IR.Body.exec.eq_4, tolean.Go.IR.Body.exec.eq_5,
    tolean.Go.IR.Body.exec.eq_6, tolean.Go.IR.Body.exec.eq_7, tolean.Go.IR.Body.exec.eq_8,
    tolean.Go.IR.Body.exec.eq_9, tolean.Go.IR.Body.exec.eq_10, tolean.Go.IR.Body.exec.eq_12,
    $defs,*])

end tolean.Go.Certify
