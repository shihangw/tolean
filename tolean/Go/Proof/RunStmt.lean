import tolean.Go.Proof.RunLoop

/-!
The two interpreters agree on basic statements.

When basic code (`BasicCode`) starts in related states, `Spec/Run.lean` has a
fuel with which it ends as `Spec/Eval.lean` does, in related states and with
the same value returned, or both panic (`code_agrees`). By `grows`, every
larger fuel gives the same end.
-/
namespace tolean.Go.Run

open tolean.Go.Syntax
open tolean.Go.Memory (Panic Store load store alloc)
open tolean.Go.Eval (BinOp AssignKind)

variable {p : Program}

/-- From related states, basic code ends in the store interpreter as it does in
`Spec/Eval.lean`. `int` has 64 bits, as it does there. -/
theorem code_agrees (hw : p.impl.width = 64) {q : Eval.Program} {Γ Γ' : Ctx} {c : Code}
    (h : BasicCode p q Γ c Γ') : ∀ {m : Store} {E : Eval.Env} {R : Env}, State p m Γ E R →
      ∀ f, ∃ n, Ends p Γ Γ' R (evalCode q f E c) (runCode p n R c m) := by
  induction h with
  | nil =>
    intro m E R s f
    exact ⟨1, by rw [evalCode, Eval.exec]; exact ⟨R, m, by simp [runCode, execList], s, .refl _ _⟩⟩
  | @cons Γ Γ₁ Γ₂ st ss _ _ ih₁ ih₂ =>
    intro m E R s f
    obtain ⟨n₁, h₁⟩ := ih₁ s f
    simp only [evalCode] at h₁ ih₂ ⊢
    rw [Eval.exec]
    have run : ∀ n, runCode p (n + 1) R (.list (st :: ss)) = runCode p n R (.stmt st) >>= fun
        | (.normal, R') => runCode p n R' (.list ss)
        | r => pure r := by
      intro n
      simp only [runCode]
      rw [execList]
      refine congrArg _ (funext fun r => ?_)
      obtain ⟨_ | _, _⟩ := r <;> rfl
    rcases hx : Eval.execStmt q f E st with _ | ⟨E' | v | v | E' | E'⟩ <;> rw [hx] at h₁
    · exact h₁.elim
    · obtain ⟨R', m', h₁, s', he⟩ := h₁
      obtain ⟨n₂, h₂⟩ := ih₂ s' f
      refine ⟨max n₁ n₂ + 1, ?_⟩
      have h₁' := runCode_le (Nat.le_max_left n₁ n₂) R (.stmt st) m _ h₁
      have h₂' := h₂.le (runCode_le (Nat.le_max_right n₁ n₂) R' (.list ss))
      rw [run]
      rw [bind_apply, h₁']
      exact h₂'.after he
    · obtain ⟨R', m', k, w, t, h₁, hv⟩ := h₁
      exact ⟨n₁ + 1, R', m', k, w, t, by rw [run]; simp [bind_apply, h₁], hv⟩
    · obtain ⟨e, m', h₁⟩ := h₁
      exact ⟨n₁ + 1, e, m', by rw [run]; simp [bind_apply, h₁]⟩
    · obtain ⟨R', m', h₁, hi⟩ := h₁
      exact ⟨n₁ + 1, R', m', by rw [run]; simp [bind_apply, h₁], hi⟩
    · obtain ⟨R', m', h₁, hi⟩ := h₁
      exact ⟨n₁ + 1, R', m', by rw [run]; simp [bind_apply, h₁], hi⟩
  | none => intro m E R s f; exact ⟨0, R, m, rfl, s, .refl _ _⟩
  | some _ ih => exact ih
  | @block Γ Γ₁ sp ss _ ih =>
    intro m E R s f
    obtain ⟨n, h⟩ := ih (R := [] :: R) ⟨s.vars, by simp [s.names]⟩ f
    refine ⟨n + 1, ?_⟩
    simp only [evalCode, eval_block, runCode] at h ⊢
    rw [exec]
    have := (h.leave (Γ := Γ) (R := R) ⟨[], [], rfl, rfl, rfl⟩ ⟨m, s⟩).ends
    simpa [bind_assoc] using this
  | @ret Γ sp e k hb =>
    intro m E R s f
    obtain ⟨n, hn⟩ := evalMulti_agrees s.vars.env hb q f
    obtain ⟨y, hy, ha⟩ := hn n (Nat.le_refl _)
    refine ⟨n + 2, ?_⟩
    simp only [evalCode, runCode]
    rw [Eval.execStmt, exec, hy, bind_assoc]
    exact .value ha fun v w t hv => ⟨R, m, k, w, t, rfl, hv⟩
  | brk =>
    intro m E R s f
    exact ⟨1, by rw [evalCode, Eval.execStmt]; exact ⟨R, m, by simp [runCode, exec], s.inner⟩⟩
  | cont =>
    intro m E R s f
    exact ⟨1, by rw [evalCode, Eval.execStmt]; exact ⟨R, m, by simp [runCode, exec], s.inner⟩⟩
  | @define Γ sp sx x e k h1 h2 hn hb =>
    intro m E R s f
    obtain ⟨n, hN⟩ := evalMulti_agrees s.vars.env hb q f
    obtain ⟨y, hy, ha⟩ := hN n (Nat.le_refl _)
    refine ⟨n + 2, ?_⟩
    simp only [evalCode, runCode]
    rw [Eval.execStmt, exec]
    simp only [AssignKind.ofString?, beq_self_eq_true, if_true, hy, bind_assoc]
    refine .value ha fun v w t hv => ?_
    obtain ⟨u, hu, ht⟩ := hv.defaultType hw
    obtain ⟨R', m', hd, s', he⟩ := s.declare h1 h2 (hv.assignable (ofVar_takes k) ht).2 ht
    refine ⟨R', m', ?_, s', he⟩
    simp [assignAll, s.head hn, hu, (hv.assignable (ofVar_takes k) ht).1, ofOption, map_apply, hd]
  | @assign Γ sp sx x e k k' hx hb hk =>
    intro m E R s f
    obtain ⟨n, hN⟩ := evalMulti_agrees s.vars.env hb q f
    obtain ⟨y, hy, ha⟩ := hN (n + 1) (Nat.le_succ _)
    refine ⟨n + 3, ?_⟩
    obtain ⟨v₀, w₀, a, t, hE, hR, _, _, ho, _⟩ := s.find hx sx n
    simp only [evalCode, runCode]
    rw [Eval.execStmt, exec]
    have hos : operands p (n + 2) R [.ident sx x] = pure [.place { addr := a } [] t] := by
      simp [operands, ho]
    simp only [AssignKind.ofString?, hos, hy, bind_assoc, pure_bind, String.reduceBEq,
      Bool.false_eq_true, if_false, beq_self_eq_true, if_true]
    refine .value ha fun v w u hv => ?_
    obtain ⟨m', hm, s'⟩ := s.assign hx hv hk hR
    refine Ends.normal ?_ s' hE
    simp [assignAll, map_apply, hm]
  | @compound Γ sp sx op o x e k k' hop hx hb hk =>
    intro m E R s f
    obtain ⟨n, hN⟩ := eval_agrees (q := q) s.vars.env hb
    obtain ⟨v₀, w₀, a, t, hE, hR, h₀, _, ho, hr⟩ := s.find hx sx n
    obtain ⟨n1, n2, hop'⟩ := compound_op hop
    refine ⟨n + 2, ?_⟩
    simp only [evalCode, runCode]
    rw [Eval.execStmt, exec]
    simp only [hop, hE, beq_eq_false_iff_ne.mpr n1, beq_eq_false_iff_ne.mpr n2, ho, pure_bind,
      Bool.false_eq_true, if_false]
    rw [bind_apply, hr]
    refine (congrArg (fun z : M _ => Ends p Γ Γ R _ (z m)) (bind_assoc _ _ _)).mp (Ends.value
      ((hN (n + 1) (Nat.le_succ _) f).bind fun v w u hv => binary_agrees hop' hk h₀ hv)
      fun v w u hv => ?_)
    obtain ⟨m', hm, s'⟩ := s.assign hx hv (.inl rfl) hR
    exact ⟨R, m', by simp [map_apply, hm], s', .refl _ _⟩
  | @incDec Γ sp sx op x hop hx =>
    intro m E R s f
    obtain ⟨v₀, w₀, a, t, hE, hR, h₀, _, ho, hr⟩ := s.find hx sx 0
    refine ⟨2, ?_⟩
    simp only [evalCode, runCode]
    rw [Eval.execStmt, exec]
    simp only [ho, pure_bind]
    rw [bind_apply, hr]
    cases h₀ with | @int i _ ht hi =>
    have one : Has p .const (.int 1) (.int 1) .untypedInt := .const (by simp [InRange])
    have key : ∀ {o : BinOp} {sym : String} {j : Int}, BinOp.ofString? sym = some o →
        opKind o .int .const = some .int → Eval.operate o (.int i) (.int 1) = some (.ok (.int j)) →
        ∃ m', (binary p sym (.int i, t) (.int 1, .untypedInt) >>= fun v =>
          Operand.assign p (.place { addr := a } [] t) v) m = some (.ok (), m') ∧
          State p m' Γ (E.set x (.int j)) R := by
      intro o sym j h1 h2 h3
      have := binary_agrees (m := m) h1 h2 (Has.int ht hi) one
      rw [h3] at this
      obtain ⟨w, u, hv, h⟩ := this
      obtain ⟨m', hm, s'⟩ := s.assign hx hv (.inl rfl) hR
      exact ⟨m', by rw [bind_apply, h]; exact hm, s'⟩
    rcases hop with rfl | rfl
    · obtain ⟨m', hm, s'⟩ := key (o := .add) (sym := "+") rfl rfl rfl
      simp only [Eval.incDecOp?, hE, Eval.binary, Option.bind_eq_bind, Option.bind_some]
      refine ⟨R, m', ?_, s', .refl _ _⟩
      change (binary p "+" _ _ >>= fun v => Operand.assign p _ v >>= fun _ => pure _) m = _
      rw [← bind_assoc, bind_apply, hm]
      rfl
    · obtain ⟨m', hm, s'⟩ := key (o := .sub) (sym := "-") rfl rfl rfl
      simp only [Eval.incDecOp?, hE, Eval.binary, Option.bind_eq_bind, Option.bind_some]
      refine ⟨R, m', ?_, s', .refl _ _⟩
      change (binary p "-" _ _ >>= fun v => Operand.assign p _ v >>= fun _ => pure _) m = _
      rw [← bind_assoc, bind_apply, hm]
      rfl
  | @var Γ sp sg sv x te e t k k' h1 h2 hT ht hb hk =>
    intro m E R s f
    obtain ⟨n, hN⟩ := evalMulti_agrees s.vars.env hb q f
    obtain ⟨y, hy, ha⟩ := hN n (Nat.le_refl _)
    refine ⟨n + 3, ?_⟩
    simp only [evalCode, runCode]
    rw [Eval.execStmt, exec, declareVars]
    simp only [hT, ofOption, map_pure, pure_bind, hy, bind_assoc]
    refine .value ha fun v w u hv => ?_
    obtain ⟨R', m', hd, s', he⟩ := s.declare h1 h2 (hv.assignable hk ht).2 ht
    refine ⟨R', m', ?_, s', he⟩
    simp [(hv.assignable hk ht).1, bind_apply, hd, declareVars]
  | @varZero Γ sp sg sv x te t k h1 h2 hT ht hz =>
    intro m E R s f
    obtain ⟨w, hz', hv⟩ := zero_has ht
    obtain ⟨R', m', hd, s', he⟩ := s.declare h1 h2 hv ht
    refine ⟨3, ?_⟩
    simp only [evalCode, runCode]
    rw [Eval.execStmt, exec, declareVars]
    simp only [hz]
    refine ⟨R', m', ?_, s', he⟩
    have ha : assignable p t (w, t) = some w := (hv.assignable (.inl rfl) ht).1
    simp [hT, hz', ha, ofOption, bind_apply, hd, declareVars]
  | @ite Γ Γ₁ Γ₂ Γ₃ sp i els c body hs hi hc hb he ihi ihb ihe =>
    intro m E R s f
    have s₀ : State p m ([] :: Γ) E ([] :: R) := ⟨s.vars, by simp [s.names]⟩
    have hx : Eval.execStmt q f E (.ifStmt sp i c body els) = match evalCode q f E (.opt i) with
        | some (.normal E₁) => leave E (Eval.execStmt q f E₁ (.ifStmt sp none c body els))
        | x => leave E x := by
      cases i with
      | none => exact (eval_if_leave ..).symm
      | some i => exact eval_if_init ..
    have rest : ∀ {m₁ : Store} {E₁ : Eval.Env} {R₁ : Env}, State p m₁ Γ₁ E₁ R₁ → ∃ n,
        Closed p Γ₁ R₁ (Eval.execStmt q f E₁ (.ifStmt sp none c body els))
          (branch p n R₁ c body els m₁) := by
      intro m₁ E₁ R₁ s₁
      rw [eval_if]
      obtain ⟨n₂, hN⟩ := eval_agrees (q := q) s₁.vars.env hc
      have hN := fun n hn => hN n hn f
      rcases hv : Eval.eval q f E₁ c with _ | v | v <;> rw [hv] at hN
      · exact (hN n₂ (Nat.le_refl _)).elim
      · obtain ⟨e, h⟩ := hN n₂ (Nat.le_refl _)
        exact ⟨n₂, e, m₁, by simp [branch, bind_apply, h]⟩
      · obtain ⟨_, _, hh, _⟩ := hN n₂ (Nat.le_refl _)
        cases hh with | @bool b =>
        have : ∃ n₃ Γ', Ends p Γ₁ Γ' R₁
            (evalCode q f E₁ (if b then .stmt body else .opt els))
            (runCode p n₃ R₁ (if b then .stmt body else .opt els) m₁) := by
          cases b
          · obtain ⟨n₃, h⟩ := ihe s₁ f
            exact ⟨n₃, _, h⟩
          · obtain ⟨n₃, h⟩ := ihb s₁ f
            exact ⟨n₃, _, h⟩
        obtain ⟨n₃, Γ', h₃⟩ := this
        obtain ⟨_, _, hh, h⟩ := hN (max n₂ n₃) (Nat.le_max_left _ _)
        cases hh
        refine ⟨max n₂ n₃, ?_⟩
        have := (h₃.le (runCode_le (Nat.le_max_right n₂ n₃) R₁ _)).leave (.refl _ _) ⟨m₁, s₁⟩
        simp only [Eval.withValue_ok, branch]
        rw [bind_apply, h]
        cases b <;> exact this
    obtain ⟨n, h⟩ := init_agrees s hs hi (ihi s₀ f)
      (X := fun E => Eval.execStmt q f E (.ifStmt sp none c body els))
      (Y := fun n R => branch p n R c body els) (fun le R => branch_le le R c body els) rest
    refine ⟨n + 2, ?_⟩
    change Ends p Γ Γ R (Eval.execStmt q f E (.ifStmt sp i c body els))
      (exec p (n + 2) R (.ifStmt sp i c body els) m)
    rw [hx, exec_if, ← bind_assoc]
    exact h.ends
  | @switch Γ Γ₁ sp bsp i tag k cs hs hi ht _ ihi ihc =>
    intro m E R s f
    have s₀ : State p m ([] :: Γ) E ([] :: R) := ⟨s.vars, by simp [s.names]⟩
    have rest : ∀ {m₁ : Store} {E₁ : Eval.Env} {R₁ : Env}, State p m₁ Γ₁ E₁ R₁ → ∃ n,
        Closed p Γ₁ R₁ (Eval.execStmt q f E₁ (.switchStmt sp none tag bsp cs))
          (choose p n R₁ tag cs m₁) := by
      intro m₁ E₁ R₁ s₁
      rw [eval_switch]
      obtain ⟨n₁, h₁⟩ := tag_agrees hw s₁.vars.env ht q f
      rcases hv : evalTag q f E₁ tag with _ | v | v <;> rw [hv] at h₁
      · exact h₁.elim
      · obtain ⟨e, h₁⟩ := h₁
        exact ⟨n₁, e, m₁, by simp [choose, bind_apply, h₁]⟩
      · obtain ⟨w, t, hv, hu, h₁⟩ := h₁
        obtain ⟨n₂, h₂⟩ := ihc v w t hv hu s₁ f
        refine ⟨max n₁ n₂, ?_⟩
        have h₁' := tagValue_le (Nat.le_max_left n₁ n₂) R₁ tag m₁ _ h₁
        have h₂' := (h₂.le (runCode_le (Nat.le_max_right n₁ n₂) R₁ _)).leave (.refl _ _) ⟨m₁, s₁⟩
        simp only [evalCode, runCode, leave_leave, map_eq_pure_bind, bind_assoc, pure_bind,
          bind_pure] at h₂'
        simp only [Eval.withValue_ok]
        unfold choose
        rw [bind_apply, h₁']
        exact h₂'.catch
    obtain ⟨n, h⟩ := init_agrees s hs hi (ihi s₀ f)
      (X := fun E => Eval.execStmt q f E (.switchStmt sp none tag bsp cs))
      (Y := fun n R => choose p n R tag cs) (fun le R => choose_le le tag cs R) rest
    refine ⟨n + 2, ?_⟩
    change Ends p Γ Γ R (Eval.execStmt q f E (.switchStmt sp i tag bsp cs))
      (exec p (n + 2) R (.switchStmt sp i tag bsp cs) m)
    rw [eval_switch_init, exec_switch]
    exact h.ends
  | @count Γ sp sb init post sc sx x start stop k reads ss hh safe hl _ hb hk _ _ ihi ihp ihb =>
    intro m E R s f
    have s₀ : State p m ([] :: Γ) E ([] :: R) := ⟨s.vars, by simp [s.names]⟩
    obtain ⟨n₁, h₁⟩ := ihi s₀ f
    simp only [evalCode, runCode] at h₁ ihp ihb ⊢
    rw [eval_count hh safe hl]
    obtain ⟨⟨s₁, s₂, rfl⟩, ⟨s₃, s₄, rfl⟩, hr, hx⟩ := countedHead_inv hh
    have hi : Eval.execStmt q f E (.assign s₁ ":=" [.ident s₂ x] [start]) =
        Eval.withValue (Eval.eval q f E start) fun v => some (.normal ((x, v) :: E)) := by
      rw [Eval.execStmt]
      rfl
    rw [hi] at h₁
    rcases hlo : Eval.eval q f E start with _ | v | v <;> rw [hlo] at h₁
    · exact h₁.elim
    · obtain ⟨e, m₁, h₁⟩ := h₁
      refine ⟨n₁ + 2, e, m₁, ?_⟩
      rw [exec_for, execInit_eq]
      simp [bind_apply, runCode, h₁]
    · obtain ⟨R₁, m₁, h₁, s₁, Δ, S, hlen, hΔ, hS⟩ := h₁
      obtain ⟨lo, rfl⟩ : ∃ i, v = .int i := by
        have := s₁.vars
        generalize R₁.flatten = R₂ at this
        cases this with | cons _ _ _ hv => cases hv; exact ⟨_, rfl⟩
      obtain ⟨a, t, rfl⟩ : ∃ a t, R₁ = [(x, a, t)] :: R := by
        have hd : Δ.length = 1 := by
          have := congrArg List.length hΔ
          simp only [List.flatten_cons, List.length_append, List.length_cons, List.length_nil,
            List.nil_append] at this
          omega
        obtain ⟨⟨y, a, t⟩, rfl⟩ := List.length_eq_one_iff.mp (hlen.trans hd)
        have hn := s₁.names
        have hy : y = x := by
          have := s₁.vars
          rw [hS] at this
          cases this
          rfl
        subst hy
        refine ⟨a, t, env_ext ?_ (by simpa using hS)⟩
        rw [hn]
        simp [s.names]
      have hcong : Eval.eval q f E stop = Eval.eval q f ((x, .int lo) :: E) stop := by
        refine bound_congr hb hr fun n hn => ?_
        have : n ≠ x := fun e => hx (e ▸ hn)
        simp [List.lookup_cons, beq_eq_false_iff_ne.mpr this]
      simp only [Eval.withValue_ok]
      rw [hcong]
      obtain ⟨N, hN⟩ := eval_agrees (q := q) s₁.vars.env hb
      have hN := hN N (Nat.le_refl _) f
      rcases hhi : Eval.eval q f ((x, .int lo) :: E) stop with _ | v | v <;> rw [hhi] at hN
      · exact hN.elim
      · -- The bound panics, so the first test panics.
        have hc : Basic (([(x, .int)] :: Γ).flatten.lookup ·)
            (.binary sc "<" (.ident sx x) stop) .bool := .binary rfl hk (.var (by simp)) hb
        obtain ⟨n₂, h₂⟩ := eval_agrees (q := q) s₁.vars.env hc
        have h₂ := h₂ (n₁ + n₂) (by omega) f
        have he : Eval.eval q f ((x, .int lo) :: E) (.binary sc "<" (.ident sx x) stop) =
            some (.error v) := by
          rw [Eval.eval]
          simp only [BinOp.ofString?]
          rw [Eval.eval, hhi]
          simp [Eval.evalIdent]
        rw [he] at h₂
        obtain ⟨e, h₂⟩ := h₂
        have h₁ := runCode_le (show n₁ ≤ n₁ + n₂ by omega) _ (.opt (some _)) m _ h₁
        refine ⟨n₁ + n₂ + 2, e, m₁, ?_⟩
        have hloop : loop p (n₁ + n₂ + 1) ([(x, a, t)] :: R)
            (some (.binary sc "<" (.ident sx x) stop)) (some (.incDec s₃ "++" (.ident s₄ x)))
            (.block sb ss) m₁ = some (.error e, m₁) := by
          rw [loop]
          simp [bind_apply, h₂]
        rw [exec_for, execInit_eq]
        simp [bind_apply, h₁, hloop]
      · obtain ⟨w, u, hw', _⟩ := hN
        obtain ⟨hi, rfl, hhr⟩ : ∃ i, v = .int i ∧ InRange i := by
          cases hw' <;> simp [opKind, opKind.ints] at hk <;> exact ⟨_, rfl, by assumption⟩
        obtain ⟨n₂, h₂⟩ := loop_agrees (sc := sc) (sx := sx) hr hx safe hb hk
          (fun s => ihp s f) (fun s => ihb s f) hhr _ rfl s₁ hhi
        have h₁ := runCode_le (show n₁ ≤ n₁ + n₂ by omega) _ (.opt (some _)) m _ h₁
        have h₂ := h₂.le (Le.of_succ (fun n => (grows p n).loop _ _ _ _)
          (show n₂ ≤ n₁ + n₂ + 1 by omega))
        refine ⟨n₁ + n₂ + 2, ?_⟩
        rw [exec_for]
        refine Closed.ends ?_
        rw [execInit_eq, bind_apply, bind_apply, h₁]
        exact h₂
  | noClause =>
    intro m E R s f
    refine ⟨1, ?_⟩
    simp only [evalCode, runCode]
    rw [Eval.execClauses]
    exact ⟨R, m, by simp [execClauses], by simpa [leave] using s, .refl _ _⟩
  | @runDefault Γ Γ₁ v w body _ ih =>
    intro m E R s f
    obtain ⟨n, h⟩ := ih (R := [] :: R) ⟨s.vars, by simp [s.names]⟩ f
    refine ⟨n + 1, ?_⟩
    simp only [evalCode, runCode] at h ⊢
    rw [Eval.execClauses, execClauses]
    have := (h.leave (Γ := Γ) (R := R) ⟨[], [], rfl, rfl, rfl⟩ ⟨m, s⟩).ends
    simpa using this
  | @default Γ v w sp body cs dflt _ ih =>
    intro m E R s f
    obtain ⟨n, h⟩ := ih s f
    refine ⟨n + 1, ?_⟩
    simp only [evalCode, runCode] at h ⊢
    rw [Eval.execClauses, execClauses]
    exact h
  | @case Γ Γ₁ v w t k sp es body cs dflt hv he _ _ ihb ihc =>
    intro m E R s f
    obtain ⟨N, hN⟩ := matches_agree s.vars.env hv q f he
    obtain ⟨n₁, h₁⟩ := ihb (R := [] :: R) ⟨s.vars, by simp [s.names]⟩ f
    obtain ⟨n₂, h₂⟩ := ihc s f
    refine ⟨N + n₁ + n₂ + 1, ?_⟩
    have hN := hN (N + n₁ + n₂) (by omega)
    have h₁ := h₁.le (runCode_le (show n₁ ≤ N + n₁ + n₂ by omega) _ _)
    have h₂ := h₂.le (runCode_le (show n₂ ≤ N + n₁ + n₂ by omega) _ _)
    simp only [evalCode, runCode] at h₁ h₂ ⊢
    rw [Eval.execClauses, execClauses]
    rcases hm : Eval.matchAny q f E v es with _ | x | b <;> rw [hm] at hN
    · exact hN.elim
    · obtain ⟨e, hN⟩ := hN
      exact ⟨e, m, by simp [bind_apply, map_apply, hN]⟩
    · simp only at hN
      cases b
      · simpa [bind_apply, map_apply, hN] using h₂
      · have := (h₁.leave (Γ := Γ) (R := R) ⟨[], [], rfl, rfl, rfl⟩ ⟨m, s⟩).ends
        simpa [bind_apply, map_apply, hN] using this

end tolean.Go.Run
