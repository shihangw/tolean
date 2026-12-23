import tolean.Go.Proof.RunStmt

/-!
The two interpreters agree on calls of basic functions.

A package constant, `true` or `false` has the same value in both (`BasicName`,
`names_agree`). A basic function (`BasicFunc`) has parameters and one result of
basic types, and a body of basic code. When each function that the package calls is basic,
calls of them agree (`calls_agree`), also when they are recursive: a call in
`Spec/Eval.lean` runs its body with less fuel.
-/
namespace tolean.Go.Run

open tolean.Go.Syntax
open tolean.Go.Memory (Panic Store load)

variable {p : Program} {b : Base} {m : Store} {E : Eval.Env} {S : Sigs}

/-- The parameters have names, and types of the kinds `ks`. -/
inductive BasicParams (p : Program) : List Param → List Kind → Prop where
  | nil : BasicParams p [] []
  | cons {x : String} {te : Expr} {t : Ty} {k : Kind} {ps : List Param} {ks : List Kind} :
    x ≠ "_" → x ≠ "" → typeOf p te = some t → Holds p k t → BasicParams p ps ks →
      BasicParams p ((x, te) :: ps) (k :: ks)

/-- The variables at the start of a function: its parameters, in the block
inside that of the package. -/
def paramCtx (Γ : Ctx) : List Param → List Kind → Ctx
  | (x, _) :: ps, k :: ks => paramCtx (Γ.declare x k) ps ks
  | _, _ => Γ

/-- `g` is a function with parameters of the kinds `ks`, one result of the kind
`k` without a name, and a body of basic code. It does not use state, and it
does not hide a predeclared function or a type that `Spec/Eval.lean` calls. -/
def BasicFunc (p : Program) (q : Eval.Program) (S : Sigs) (g : String) (ks : List Kind)
    (k : Kind) : Prop :=
  Eval.builtin q g = none ∧ q.stateful.contains g = false ∧
  ∃ fn te t sp Γ, p.funcs.lookup g = some fn ∧
    q.funcs.lookup g = some (fn.params.map (·.1), .block sp fn.body) ∧
    fn.variadic = false ∧ fn.results = [("_", te)] ∧ typeOf p te = some t ∧ Holds p k t ∧
    BasicParams p fn.params ks ∧
    BasicCode p q S k (paramCtx [[], []] fn.params ks) (.list fn.body) Γ

theorem BasicParams.length {ps : List Param} {ks : List Kind} (h : BasicParams p ps ks) :
    ps.length = ks.length := by
  induction h with
  | nil => rfl
  | cons _ _ _ _ _ ih => simp [ih]

theorem Vals.length {ks : List Kind} {vs : List Eval.Val} {ws : List TVal} (h : Vals p m ks vs ws) :
    vs.length = ks.length ∧ ws.length = ks.length := by
  induction h with
  | nil => exact ⟨rfl, rfl⟩
  | cons _ _ _ ih => simp [ih]

theorem declare_prefix {R R' : Env} {x : String} {w : Memory.Val} {t : Ty} {m' : Store}
    (h : Run.declare R x w t m = some (.ok R', m')) : m <+: m' := by
  unfold Run.declare at h
  split at h
  · simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h
    exact h.2 ▸ List.prefix_refl _
  · rw [bind_apply, pure_apply] at h
    dsimp only at h
    rw [bind_apply] at h
    have ha : allocate (.var w) m = some (.ok m.length, m ++ [.var w]) := rfl
    rw [ha] at h
    cases R <;> simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h <;>
      exact h.2 ▸ List.prefix_append _ _

/-- Each parameter is a new variable with the value of its argument. -/
theorem params_agree {ps : List Param} {ks : List Kind} (h : BasicParams p ps ks) :
    ∀ {vs : List Eval.Val} {ws : List TVal} {m : Store} {Γ : Ctx} {E : Eval.Env} {R : Env},
      Vals p m ks vs ws → State p b m Γ E R →
      ∃ R' m', bindParams p R (ps.zip (ws.map some)) m = some (.ok R', m') ∧
        State p b m' (paramCtx Γ ps ks) (((ps.map (·.1)).zip vs).reverse ++ E) R' := by
  induction h with
  | nil =>
    intro vs ws m Γ E R hv s
    cases hv
    exact ⟨R, m, rfl, s⟩
  | @cons x te t k ps ks h1 h2 hT ht _ ih =>
    intro vs ws m Γ E R hv s
    cases hv with | @cons _ k' v w u _ vs ws hk hv hvs =>
    have ha := hv.assignable hk ht
    obtain ⟨R₁, m₁, hd, s₁, _⟩ := s.declare h1 h2 ha.2 ht
    obtain ⟨R₂, m₂, hb, s₂⟩ := ih (hvs.mono (.of_prefix (declare_prefix hd))) s₁
    refine ⟨R₂, m₂, ?_, by simpa [paramCtx] using s₂⟩
    simp only [List.map_cons, List.zip_cons_cons]
    rw [bindParams]
    simp only [hT, ha.1, ofOption, pure_bind]
    rw [bind_apply, hd]
    exact hb

/-- What a function gives after its body. -/
def results (p : Program) (t : Ty) : Flow × Env → M TVal
  | (.ret [v], _) => return (← ofOption (assignable p t v), t)
  | _ => stuck

theorem invoke_eq {fn : Func} {te : Expr} {t : Ty} {k : Kind} (hg : p.globals = [])
    (h1 : fn.variadic = false) (h2 : fn.results = [("_", te)]) (h3 : typeOf p te = some t)
    (h4 : Holds p k t) {ws : List TVal} (h5 : ws.length = fn.params.length) {R : Env} {m' : Store}
    (hb : bindParams p [[], []] (fn.params.zip (ws.map some)) m = some (.ok R, m')) (n : Nat)
    {r : Except Panic TVal × Store}
    (h : (execList p n R fn.body >>= results p t) m' = some r) :
    invokeOne p (n + 1) fn ws m = some r := by
  obtain ⟨z, hz, hz'⟩ := zero_has (m := m) h4
  have hz' := (hz'.assignable (.inl rfl) h4).1
  unfold invokeOne
  rw [invoke]
  simp only [h1, h2, h5, hg, Bool.false_and, Bool.false_eq_true, if_false, bne_self_eq_false,
    pure_bind, bind_assoc]
  rw [bind_apply, hb]
  simp only [List.map_cons, List.map_nil, bindParams, h3, hz, ofOption, declare, pure_bind,
    List.mapM_cons, List.mapM_nil, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
    beq_self_eq_true, Bool.true_or, if_true]
  rw [bind_apply] at h ⊢
  rcases hx : execList p n R fn.body m' with _ | ⟨e | ⟨fl, R'⟩, m₂⟩ <;> rw [hx] at h
  · cases h
  · exact h
  · rcases fl with _ | _ | _ | vs
    all_goals first | cases h | skip
    rcases vs with _ | ⟨v, _ | _⟩
    · cases h
    · simp only [results] at h ⊢
      rcases ha : assignable p t v with _ | w
      · simp [ha, ofOption, bind_apply] at h
      · simp [ha, ofOption] at h ⊢
        exact h
    · cases h

/-- The constant `x` has the kind `k`, or `x` is `true` or `false` and the
package does not declare it. `Spec/Eval.lean` keeps the values of constants,
and `Spec/Run.lean` evaluates the expression at each use. The rules ask that
the expression has that value. -/
inductive BasicName (p : Program) (q : Eval.Program) (x : String) : Kind → Prop where
  | bool {d : Bool} : x = toString d → p.names.contains x = false → q.names.contains x = false →
    p.consts.lookup x = none → q.consts.lookup x = none → BasicName p q x .bool
  | untyped {e : Expr} {te : Option Expr} {k : Kind} {v : Eval.Val} {w : Memory.Val} {t : Ty}
      {n : Nat} :
    p.consts.lookup x = some (none, e) → q.consts.lookup x = some (te, v) →
      (∀ m, eval p n [[]] e m = some (.ok (w, t), m)) → (∀ m, Has p m k v w t) → BasicName p q x k
  | typed {e te : Expr} {te' : Option Expr} {k k' : Kind} {v : Eval.Val} {w : Memory.Val}
      {t s : Ty} {n : Nat} :
    p.consts.lookup x = some (some te, e) → q.consts.lookup x = some (te', v) →
      (∀ m, eval p n [[]] e m = some (.ok (w, s), m)) → (∀ m, Has p m k' v w s) → typeOf p te = some t →
      Holds p k t → Takes k k' → BasicName p q x k

theorem names_agree (hg : p.globals = []) {q : Eval.Program}
    (names : ∀ x k, S.names x = some k → x ≠ "_" ∧ BasicName p q x k) : NamesAgree p q S := by
  intro x k hx
  obtain ⟨h1, h⟩ := names x k hx
  have run : ∀ {n : Nat} {w : Memory.Val} {t : Ty}, (∀ (s : Span) (R : Env) (m : Store),
      R.find x = none → operand p n R (.ident s x) m = some (.ok (.value w t), m)) →
      ∀ (s : Span) (R : Env) (m : Store), R.find x = none →
        eval p (n + 1) R (.ident s x) m = some (.ok (w, t), m) := by
    intro n w t h s R m hR
    rw [eval, bind_apply, h s R m hR]
    rfl
  cases h with
  | @bool d hd h2 h3 h4 h5 =>
    refine ⟨.bool d, .bool d, .untypedBool, 2, ?_, fun _ => .bool (.inr rfl), run fun s R m hR => ?_⟩
    · simp only [Eval.global, h5, Eval.predeclared, h3]
      cases d <;> subst hd <;> rfl
    · have h2 : ¬x ∈ p.names := by simpa using h2
      cases d
      · obtain rfl : x = "false" := hd
        rw [operand]
        simp [hR, h4, h2]
      · obtain rfl : x = "true" := hd
        rw [operand]
        simp [hR, h4, h2]
  | @untyped e te _ v w t n h2 h3 h4 h5 =>
    refine ⟨v, w, t, n + 2, by simp [Eval.global, h3], h5, run fun s R m hR => ?_⟩
    rw [operand.eq_def]
    simp only [beq_eq_false_iff_ne.mpr h1, Bool.false_eq_true, if_false, hR, h2, hg, pure_bind]
    rw [bind_apply, h4]
    rfl
  | @typed e te te' _ k' v w t s n h2 h3 h4 h5 h6 h7 h8 =>
    have ha := fun m => (h5 m).assignable h8 h7
    refine ⟨v, w, t, n + 2, by simp [Eval.global, h3], fun m => (ha m).2, run fun s R m hR => ?_⟩
    rw [operand.eq_def]
    simp only [beq_eq_false_iff_ne.mpr h1, Bool.false_eq_true, if_false, hR, h2, hg, pure_bind]
    rw [bind_apply, h4]
    simp [h6, ofOption, (ha m).1]

/-- Calls of basic functions agree. `p` has no package variables. -/
theorem calls_agree (hw : p.impl.width = 64) (hg : p.globals = []) {q : Eval.Program}
    (names : ∀ x k, S.names x = some k → x ≠ "_" ∧ BasicName p q x k)
    (structs : StructsAgree p q S) (len : LenAgrees p q S)
    (funcs : ∀ g ks k, S.funcs g = some (ks, k) → BasicFunc p q S g ks k) :
    ∀ f, CallsAgree p q S f := by
  intro f
  have names := names_agree hg names
  induction f with
  | zero =>
    refine ⟨names, structs, len, fun g ks k hS => ?_⟩
    obtain ⟨h1, h2, fn, _, _, _, _, h3, _⟩ := funcs g ks k hS
    exact ⟨h1, h2, fn, h3, fun _ _ _ _ => ⟨0, trivial⟩⟩
  | succ f ih =>
    refine ⟨names, structs, len, fun g ks k hS => ?_⟩
    obtain ⟨h1, h2, fn, te, t, sp, Γ, h3, h4, h5, h6, h7, h8, h9, hb⟩ := funcs g ks k hS
    refine ⟨h1, h2, fn, h3, fun vs ws m hv => ?_⟩
    have hl := hv.length
    have hp := h9.length
    have s : State p ⟨m, []⟩ m [[], []] [] [[], []] :=
      ⟨.nil, rfl, ⟨List.prefix_refl _, by simp [Arrays]⟩, by simp⟩
    obtain ⟨R, m₁, hbind, s⟩ := params_agree h9 hv s
    obtain ⟨n, h⟩ := code_agrees hw ih hb s
    have run := fun {r} => invoke_eq (r := r) hg h5 h6 h7 h8 (by omega) hbind n
    refine ⟨n + 1, ?_⟩
    simp only [applyFunc, h4, List.length_map, bne_iff_ne, ne_eq,
      show fn.params.length = vs.length by omega, not_true_eq_false, if_false, eval_block]
    simp only [List.append_nil, evalCode, runCode] at h
    rcases hx : Eval.exec q f ((fn.params.map (·.1)).zip vs).reverse fn.body with
      _ | ⟨E' | v | v | E' | E'⟩ <;> rw [hx] at h ⊢
    · trivial
    · trivial
    · obtain ⟨R', m₂, w, u, h, hm, k', hk, hv⟩ := h
      have ha := hv.assignable hk h8
      exact ⟨(w, t), m₂, run (by simp [bind_apply, h, results, ha.1, ofOption]), ha.2, hm.1⟩
    · obtain ⟨e, m₂, h⟩ := h
      exact ⟨e, m₂, run (by simp [bind_apply, h])⟩
    · trivial
    · trivial

end tolean.Go.Run
