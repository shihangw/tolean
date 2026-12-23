import tolean.Go.Proof.RunEval

/-!
The two interpreters agree on basic expressions.

A basic expression reads variables of the types `int`, `int64`, `string` and
`bool`, or of a type over one of them, and combines them with literals and the
operators of the proved subset. It has no call, index or field. When the
variables have the same values in both interpreters, `Spec/Run.lean` gives the
value that `Spec/Eval.lean` gives, or both panic, and the store stays as it is
(`eval_agrees`).
-/
namespace tolean.Go.Run

open tolean.Go.Syntax
open tolean.Go.Memory (Panic Store load)
open tolean.Go.Eval (BinOp intLit? stringLit?)

/-- `Basic Γ e k`: the expression `e` is basic and has a value of the kind `k`,
where `Γ` gives the kind of each variable. An operator on two integer
constants is left out (`opKind`). -/
inductive Basic (Γ : String → Option Kind) : Expr → Kind → Prop where
  | var {s : Span} {x : String} {k : Kind} : Γ x = some k → Basic Γ (.ident s x) k
  | paren {s : Span} {e : Expr} {k : Kind} : Basic Γ e k → Basic Γ (.paren s e) k
  | int {s : Span} {raw : String} {i : Int} :
    intLit? raw = some i → InRange i → Basic Γ (.lit s .int raw) .const
  | str {s : Span} {raw a : String} :
    stringLit? raw = some a → Basic Γ (.lit s .string raw) .str
  | binary {s : Span} {op : String} {o : BinOp} {l r : Expr} {k₁ k₂ k : Kind} :
    BinOp.ofString? op = some o → opKind o k₁ k₂ = some k → Basic Γ l k₁ → Basic Γ r k₂ →
      Basic Γ (.binary s op l r) k
  | and {s : Span} {l r : Expr} : Basic Γ l .bool → Basic Γ r .bool →
    Basic Γ (.binary s "&&" l r) .bool
  | or {s : Span} {l r : Expr} : Basic Γ l .bool → Basic Γ r .bool →
    Basic Γ (.binary s "||" l r) .bool
  | not {s : Span} {e : Expr} : Basic Γ e .bool → Basic Γ (.unary s "!" e) .bool
  | neg {s : Span} {e : Expr} : Basic Γ e .int → Basic Γ (.unary s "-" e) .int

/-- The variables that `Γ` has are in both environments, with the same values.
`m` is the store that holds those of `Spec/Run.lean`. -/
def EnvAgrees (p : Program) (Γ : String → Option Kind) (m : Store) (E : Eval.Env) (R : Env) :
    Prop :=
  ∀ x k, Γ x = some k → x ≠ "_" ∧ ∃ v w a t, E.lookup x = some v ∧ R.find x = some (a, t) ∧
    load m { addr := a } = some w ∧ Has p k v w t

variable {p : Program} {m : Store}

/-- Run a next step after two that agree. -/
theorem Agrees.bind {k k' : Kind} {x : Core.Res Eval.Val Eval.Val} {y : M TVal}
    (h : Agrees p k m x y) {f : Eval.Val → Core.Res Eval.Val Eval.Val} {g : TVal → M TVal}
    (hf : ∀ v w t, Has p k v w t → Agrees p k' m (f v) (g (w, t))) :
    Agrees p k' m (x.andThen f) (y >>= g) := by
  rcases x with _ | e | v
  · exact h.elim
  · obtain ⟨e, h⟩ := h
    exact ⟨e, by simp [bind_apply, h]⟩
  · obtain ⟨w, t, hv, h⟩ := h
    have := hf v w t hv
    simp only [Core.Res.andThen_ok, Agrees, bind_apply, h] at this ⊢
    exact this

theorem eval_agrees {q : Eval.Program} {Γ : String → Option Kind} {E : Eval.Env} {R : Env}
    (env : EnvAgrees p Γ m E R) {e : Expr} {k : Kind} (h : Basic Γ e k) :
    ∃ N, ∀ n, N ≤ n → ∀ f, Agrees p k m (Eval.eval q f E e) (eval p n R e) := by
  induction h with
  | @var s x k hx =>
    refine ⟨2, fun n hn f => ?_⟩
    obtain ⟨n, rfl⟩ : ∃ i, n = i + 2 := ⟨n - 2, by omega⟩
    obtain ⟨ne, v, w, a, t, hv, ha, hl, hh⟩ := env x k hx
    rw [Eval.eval, eval]
    unfold operand
    simp [Eval.evalIdent, hv, ne, ha, Agrees, bind_apply, Operand.read, Operand.locate, partOf,
      Part.steps, ofRes, reads, ofOption, hl]
    exact hh
  | @paren s e k _ ih =>
    obtain ⟨N, ih⟩ := ih
    refine ⟨N + 2, fun n hn f => ?_⟩
    obtain ⟨n, rfl⟩ : ∃ i, n = i + 2 := ⟨n - 2, by omega⟩
    have := ih (n + 1) (by omega) f
    rw [Eval.eval, eval, operand]
    rwa [eval] at this
  | @int s raw i hi hr =>
    refine ⟨2, fun n hn f => ?_⟩
    obtain ⟨n, rfl⟩ : ∃ i, n = i + 2 := ⟨n - 2, by omega⟩
    rw [Eval.eval, eval, operand]
    simp [hi, Agrees, bind_apply, Operand.read, ofOption]
    exact .const hr
  | @str s raw a ha =>
    refine ⟨2, fun n hn f => ?_⟩
    obtain ⟨n, rfl⟩ : ∃ i, n = i + 2 := ⟨n - 2, by omega⟩
    rw [Eval.eval, eval, operand]
    simp [ha, Agrees, bind_apply, Operand.read, ofOption]
    exact .str (.inr rfl)
  | @binary s op o l r k₁ k₂ k ho hk _ _ ihl ihr =>
    obtain ⟨N₁, ihl⟩ := ihl
    obtain ⟨N₂, ihr⟩ := ihr
    refine ⟨N₁ + N₂ + 2, fun n hn f => ?_⟩
    obtain ⟨n, rfl⟩ : ∃ i, n = i + 2 := ⟨n - 2, by omega⟩
    have hl := ihl n (by omega) f
    have hr := ihr n (by omega) f
    have ne : op ≠ "&&" ∧ op ≠ "||" := by
      constructor <;> rintro rfl <;> cases Option.some.inj ho <;> simp [opKind] at hk
    have hE : Eval.eval q f E (.binary s op l r) = (Eval.eval q f E l).andThen fun x =>
        (Eval.eval q f E r).andThen fun y => Eval.operate o x y := by
      rw [Eval.eval]
      cases o <;> simp_all [opKind]
    have hR : eval p (n + 2) R (.binary s op l r) = eval p n R l >>= fun a =>
        eval p n R r >>= fun b => binary p op a b := by
      rw [eval, operand]
      simp [ne.1, ne.2, Operand.read]
    rw [hE, hR]
    exact hl.bind fun v₁ w₁ s₁ h₁ => hr.bind fun v₂ w₂ s₂ h₂ => binary_agrees ho hk h₁ h₂
  | @and s l r _ _ ihl ihr =>
    obtain ⟨N₁, ihl⟩ := ihl
    obtain ⟨N₂, ihr⟩ := ihr
    refine ⟨N₁ + N₂ + 2, fun n hn f => ?_⟩
    obtain ⟨n, rfl⟩ : ∃ i, n = i + 2 := ⟨n - 2, by omega⟩
    have hl := ihl n (by omega) f
    have hr := ihr n (by omega) f
    rw [Eval.eval, eval, operand]
    simp only [BinOp.ofString?, String.reduceBEq, Bool.or_false, reduceIte, bind_assoc]
    refine hl.bind fun v₁ w₁ s₁ h₁ => ?_
    cases h₁ with | @bool a _ h₁ =>
    cases a
    · simp [Agrees, Operand.read]
      exact .bool h₁
    · simp only [show (true == false) = false from rfl, Bool.false_eq_true, reduceIte, bind_assoc,
        pure_bind]
      refine hr.bind fun v₂ w₂ s₂ h₂ => ?_
      cases h₂ with | bool h₂ =>
      simp [Agrees, Operand.read]
      split
      · exact .bool h₂
      · exact .bool h₁
  | @or s l r _ _ ihl ihr =>
    obtain ⟨N₁, ihl⟩ := ihl
    obtain ⟨N₂, ihr⟩ := ihr
    refine ⟨N₁ + N₂ + 2, fun n hn f => ?_⟩
    obtain ⟨n, rfl⟩ : ∃ i, n = i + 2 := ⟨n - 2, by omega⟩
    have hl := ihl n (by omega) f
    have hr := ihr n (by omega) f
    rw [Eval.eval, eval, operand]
    simp only [BinOp.ofString?, String.reduceBEq, Bool.or_true, reduceIte, bind_assoc]
    refine hl.bind fun v₁ w₁ s₁ h₁ => ?_
    cases h₁ with | @bool a _ h₁ =>
    cases a
    · simp only [show (false == true) = false from rfl, Bool.false_eq_true, reduceIte, bind_assoc,
        pure_bind]
      refine hr.bind fun v₂ w₂ s₂ h₂ => ?_
      cases h₂ with | bool h₂ =>
      simp [Agrees, Operand.read]
      split
      · exact .bool h₂
      · exact .bool h₁
    · simp [Agrees, Operand.read]
      exact .bool h₁
  | @not s e _ ih =>
    obtain ⟨N, ih⟩ := ih
    refine ⟨N + 2, fun n hn f => ?_⟩
    obtain ⟨n, rfl⟩ : ∃ i, n = i + 2 := ⟨n - 2, by omega⟩
    have hE : Eval.eval q f E (.unary s "!" e) = (Eval.eval q f E e).andThen fun x =>
        Core.Res.lift (Eval.unary "!" x) := by rw [Eval.eval]
    have hR : eval p (n + 2) R (.unary s "!" e) = eval p n R e >>= fun a => unary p "!" a := by
      rw [eval, operand]
      · simp [Operand.read]
      · simp
    rw [hE, hR]
    refine (ih n (by omega) f).bind fun v w t h => ?_
    cases h with | bool h =>
    have : ∃ u, under p t = some u := by
      rcases h with h | rfl
      · exact ⟨_, h⟩
      · exact ⟨_, under_untypedBool⟩
    obtain ⟨u, hu⟩ := this
    simp [Eval.unary, unary, Agrees, bind_apply, ofOption, hu]
    exact .bool h
  | @neg s e _ ih =>
    obtain ⟨N, ih⟩ := ih
    refine ⟨N + 2, fun n hn f => ?_⟩
    obtain ⟨n, rfl⟩ : ∃ i, n = i + 2 := ⟨n - 2, by omega⟩
    have hE : Eval.eval q f E (.unary s "-" e) = (Eval.eval q f E e).andThen fun x =>
        Core.Res.lift (Eval.unary "-" x) := by rw [Eval.eval]
    have hR : eval p (n + 2) R (.unary s "-" e) = eval p n R e >>= fun a => unary p "-" a := by
      rw [eval, operand]
      · simp [Operand.read]
      · simp
    rw [hE, hR]
    refine (ih n (by omega) f).bind fun v w t h => ?_
    cases h with | int h _ =>
    obtain ⟨name, hu⟩ := id h
    simp [Eval.unary, unary, Agrees, bind_apply, ofOption, hu, wrap_eq_wrap64]
    exact .int h (wrap64_inRange _)

end tolean.Go.Run
