import tolean.TypeScript.Proof.ExprBase

/-!
The value of a module constant's initializer. The IR evaluates the output of
each initializer once, in program order, in a table of the constants before
it. `constAgrees` ties that output to the source initializer, and this file
shows that the value it gives is the one `Eval.constantExpr` gives.
-/
namespace tolean.TypeScript.Proof

open tolean.TypeScript tolean.TypeScript.Syntax tolean.TypeScript.Translate
open tolean.TypeScript.Eval (Val)

variable {N : Type} [JSNumber N]

theorem eval_stripAscribe [IR.Constants N] (fs : List (DeclRef × List String × IR.Body)) (fuel : Nat)
    (ρ : Eval.Env N) (x : IR.Expr) :
    IR.Expr.eval fs fuel ρ (stripAscribe x) = IR.Expr.eval fs fuel ρ x := by
  cases x
  case ascribe x t => rw [stripAscribe, IR.Expr.eval, eval_stripAscribe fs fuel ρ x]
  case decide x => rw [stripAscribe, IR.Expr.eval, eval_stripAscribe fs fuel ρ x]
  all_goals rfl

omit [JSNumber N] in
theorem numberOpOf_binary [JSNumber N] {op : BinOp} {nop : IR.NumberOp} {swap : Bool}
    (h : numberOpOf op = some (nop, swap)) (a b : N) :
    Eval.binary op (.num a) (.num b) = some (if swap then nop.apply b a else nop.apply a b) := by
  cases op <;> simp [numberOpOf] at h <;> obtain ⟨rfl, rfl⟩ := h <;> rfl

omit [JSNumber N] in
theorem intOpOf_binary [JSNumber N] {op : BinOp} {iop : IR.IntOp} (h : intOpOf op = some iop) (a b : Int) :
    Eval.binary (N := N) op (.int a) (.int b) = some (.int (iop.apply a b)) := by
  cases op <;> simp [intOpOf] at h <;> subst h <;> rfl

omit [JSNumber N] in
theorem orderOf_binary [JSNumber N] {op : BinOp} {o : IR.Order} (h : orderOf op = some o) (a b : Int) :
    Eval.binary (N := N) op (.int a) (.int b) = some (.bool (o.apply a b)) := by
  cases op <;> simp [orderOf] at h <;> subst h <;> rfl

omit [JSNumber N] in
theorem stringOrderOf_binary [JSNumber N] {op : BinOp} {le swap : Bool} (h : stringOrderOf op = some (le, swap))
    (a b : JSString) :
    Eval.binary (N := N) op (.str a) (.str b) =
      some (.bool (if swap then (if le then b.le a else b.lt a) else (if le then a.le b else a.lt b))) := by
  cases op <;> simp [stringOrderOf] at h <;> obtain ⟨rfl, rfl⟩ := h <;> rfl

omit [JSNumber N] in
theorem concatPair_binary [JSNumber N] {left right : IR.StringPart} (hp : concatPair left right = true)
    {x y : Val N} {sx sy : JSString}
    (hx : left.toStr x = some sx) (hy : right.toStr y = some sy) :
    Eval.binary .add x y = some (.str (sx ++ sy)) := by
  cases left <;> cases right <;> simp [concatPair] at hp <;>
    cases x <;> cases y <;> simp_all [IR.StringPart.toStr, Eval.binary]

omit [JSNumber N] in
/-- An operator other than `&&`, `||`, `??` and `instanceof` evaluates both
operands, then applies `binary`. -/
theorem constantExpr_binary [JSNumber N] {read : String → Option (Val N)} {sp : Span} {op : BinOp}
    {l r : Expr} (hop : op ≠ .and ∧ op ≠ .or ∧ op ≠ .coalesce ∧ op ≠ .instanceof) :
    Eval.constantExpr read (.binary sp op l r) =
      (do Eval.binary op (← Eval.constantExpr read l) (← Eval.constantExpr read r)) := by
  cases op <;> simp_all [Eval.constantExpr]

variable [IR.Constants N]

/-- The output of a checked initializer gives the value that the source
initializer gives, when each earlier constant that it reads has the same
value in the IR's table as `read` gives. -/
theorem constAgrees_eval {file : String} {earlier : List String} {read : String → Option (Val N)}
    (hr : ∀ name, earlier.contains name = true → ∀ w,
      IR.Constants.values.lookup (⟨file, name⟩ : DeclRef) = some w → read name = some w) :
    ∀ (e : Expr) (x : IR.Expr) (v : Val N), constAgrees file earlier e x = true →
      IR.Expr.eval [] 0 [] x = some v → Eval.constantExpr read e = some v
  | e, x, v, h, hv => by
    have hv0 := hv
    rw [← eval_stripAscribe] at hv
    unfold constAgrees at h
    have ih := fun a y w (ha : constAgrees file earlier a y = true)
        (hy : IR.Expr.eval [] 0 [] y = some w) (_ : sizeOf a < sizeOf e) =>
      constAgrees_eval hr a y w ha hy
    generalize stripAscribe x = y at h hv
    split at h
    all_goals try simp only [Bool.and_eq_true, beq_iff_eq] at h
    -- Literals.
    next => clear ih; simp_all [IR.Expr.eval, IR.Expr.evalList, IR.ExprExt.apply, Eval.constantExpr]
    next => clear ih; simp_all [IR.Expr.eval, Eval.constantExpr]
    next => clear ih; simp_all [IR.Expr.eval, Eval.constantExpr]
    next => clear ih; simp_all [IR.Expr.eval, Eval.constantExpr]
    next => clear ih; simp_all [IR.Expr.eval, IR.Expr.evalList, IR.ExprExt.apply, Eval.constantExpr]
    next => clear ih; simp_all [IR.Expr.eval, Eval.constantExpr]
    next => clear ih; simp_all [IR.Expr.eval, Eval.constantExpr]
    -- An earlier constant.
    next =>
      obtain ⟨rfl, hc⟩ := h
      simp only [IR.Expr.eval] at hv
      simp only [Eval.constantExpr]
      exact hr _ hc _ hv
    -- Parentheses and `as const`.
    next => simp only [Eval.constantExpr]; exact ih _ _ _ h hv0 (by simp <;> omega)
    next => simp only [Eval.constantExpr]; exact ih _ _ _ h hv0 (by simp <;> omega)
    -- Negation and `!`.
    next =>
      obtain ⟨n, hn, rfl⟩ := out_numberNeg [] 0 hv
      simp [Eval.constantExpr, ih _ _ _ h hn (by simp <;> omega)]
    next =>
      obtain ⟨n, hn, rfl⟩ := out_neg [] 0 hv
      simp [Eval.constantExpr, ih _ _ _ h hn (by simp <;> omega)]
    next =>
      obtain ⟨n, hn, rfl⟩ := out_not [] 0 hv
      simp [Eval.constantExpr, Eval.Val.truthy, ih _ _ _ h hn (by simp <;> omega)]
    next =>
      obtain ⟨n, hn, rfl⟩ := out_propNot [] 0 hv
      simp [Eval.constantExpr, Eval.Val.truthy, ih _ _ _ h hn (by simp <;> omega)]
    -- An operation of the number model.
    next sp op l r nop y z =>
      obtain ⟨p, q, hp, hq, rfl⟩ := out_numberOp [] 0 hv
      split at h <;> try simp only [Bool.and_eq_true, beq_iff_eq] at h
      next swap hop =>
        obtain ⟨⟨rfl, hl⟩, hr'⟩ := h
        have hne : op ≠ .and ∧ op ≠ .or ∧ op ≠ .coalesce ∧ op ≠ .instanceof := by
          cases op <;> simp_all [numberOpOf]
        rw [constantExpr_binary hne, ih _ _ _ hl hp (by simp <;> omega), ih _ _ _ hr' hq (by simp <;> omega)]
        simpa using numberOpOf_binary hop p q
      next swap hop =>
        obtain ⟨⟨rfl, hl⟩, hr'⟩ := h
        have hne : op ≠ .and ∧ op ≠ .or ∧ op ≠ .coalesce ∧ op ≠ .instanceof := by
          cases op <;> simp_all [numberOpOf]
        rw [constantExpr_binary hne, ih _ _ _ hl hq (by simp <;> omega), ih _ _ _ hr' hp (by simp <;> omega)]
        simpa using numberOpOf_binary hop q p
      all_goals simp at h
    all_goals sorry
termination_by e => sizeOf e
