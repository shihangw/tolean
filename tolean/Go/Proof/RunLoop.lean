import tolean.Go.Proof.RunCode
import tolean.Go.Proof.Bound

/-!
The two interpreters agree on counted loops.

`Spec/Eval.lean` evaluates the bounds of `for i := a; i < b; i++` once and
runs the body for each value of `upTo`. `Spec/Run.lean` does what Go does: it
tests the condition before each iteration, copies the variable after it, and
runs the post statement. They agree because the body does not change the
variable or what the bound reads (`Proof/Bound.lean`).
-/
namespace tolean.Go.Run

open tolean.Go.Syntax
open tolean.Go.Memory (Panic Store load store alloc)
open tolean.Go.Eval (BinOp AssignKind)

variable {p : Program} {m : Store} {E : Eval.Env}

/-- A bound has the same value in two environments that agree on what it
reads. -/
theorem bound_congr {K : String → Option Kind} {e : Expr} {k : Kind} (h : Basic K e k)
    {q : Eval.Program} {f : Nat} {E E' : Eval.Env} : ∀ {rs : List String},
      Eval.boundReads e = some rs → (∀ x ∈ rs, E.lookup x = E'.lookup x) →
        Eval.eval q f E e = Eval.eval q f E' e := by
  induction h with
  | var hx =>
    intro rs hr hl
    simp only [Eval.boundReads, Option.some.injEq] at hr
    subst hr
    rw [Eval.eval, Eval.eval, Eval.evalIdent, Eval.evalIdent, hl _ List.mem_cons_self]
  | paren _ ih =>
    intro rs hr hl
    rw [Eval.eval, Eval.eval]
    exact ih (by simpa [Eval.boundReads] using hr) hl
  | int => intros; rw [Eval.eval, Eval.eval]
  | @binary _ op o l r _ _ _ ho hk _ _ ihl ihr =>
    intro rs hr hl
    simp only [Eval.boundReads] at hr
    split at hr
    · next hop =>
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hr
      obtain ⟨a, ha, b, hb, hr⟩ := hr
      obtain rfl := Option.some.inj hr
      rw [Eval.eval, Eval.eval, ihl ha fun x hx => hl x (List.mem_append_left _ hx),
        ihr hb fun x hx => hl x (List.mem_append_right _ hx)]
    · cases hr
  | _ => intro rs hr; simp [Eval.boundReads] at hr

theorem env_ext {α : Type} : ∀ {R R' : List (List (String × α))},
    R.map (·.map (·.1)) = R'.map (·.map (·.1)) → R.flatten = R'.flatten → R = R'
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by cases h
  | _ :: _, [], h, _ => by cases h
  | b :: R, b' :: R', h, hf => by
    simp only [List.map_cons, List.cons.injEq] at h
    simp only [List.flatten_cons] at hf
    have ⟨hb, hf⟩ := List.append_inj hf (by simpa using congrArg List.length h.1)
    rw [hb, env_ext h.2 hf]

/-- The copy of the loop variable for the next iteration. -/
theorem State.fresh {Γ : Ctx} {R : Env} {x : String} {k : Kind} {a : Nat} {t : Ty}
    (h : State p m ([(x, k)] :: Γ) E ([(x, a, t)] :: R)) :
    ∃ b m', freshCopies ([(x, a, t)] :: R) m = some (.ok ([(x, b, t)] :: R), m') ∧
      State p m' ([(x, k)] :: Γ) E ([(x, b, t)] :: R) := by
  have hn := h.names
  cases h.vars with
  | cons h1 h2 hl hv ht ha hr =>
    refine ⟨m.length, _, ?_, hr.declare h1 h2 hv ht, by simpa using hn⟩
    simp [freshCopies, reads, bind_apply, map_apply, hl, ofOption, allocate, alloc]
    rfl

theorem upTo_next {i hi : Int} (h : i < hi) : upTo i hi = i :: upTo (i + 1) hi := by
  unfold upTo
  obtain ⟨d, hd⟩ : ∃ d : Nat, (hi - i).toNat = d + 1 := ⟨(hi - i).toNat - 1, by omega⟩
  have : (hi - (i + 1)).toNat = d := by omega
  rw [hd, this, List.range_succ_eq_map]
  simp only [List.map_cons, List.map_map, List.cons.injEq]
  refine ⟨by simp, List.map_congr_left fun k _ => ?_⟩
  simp only [Function.comp]
  omega

theorem upTo_end {i hi : Int} (h : ¬i < hi) : upTo i hi = [] := by
  have : (hi - i).toNat = 0 := by omega
  simp [upTo, this]

theorem countedHead_inv {init post : Stmt} {sc sx : Span} {x : String} {start stop : Expr}
    {reads : List String} (h : Eval.countedHead (some init)
      (some (.binary sc "<" (.ident sx x) stop)) (some post) = some (x, start, stop, reads)) :
    (∃ s₁ s₂, init = .assign s₁ ":=" [.ident s₂ x] [start]) ∧
      (∃ s₁ s₂, post = .incDec s₁ "++" (.ident s₂ x)) ∧
      Eval.boundReads stop = some reads ∧ x ∉ reads := by
  unfold Eval.countedHead at h
  split at h
  · next h₁ h₂ h₃ =>
    simp only [Option.some.injEq] at h₁ h₃
    subst h₁ h₃
    simp only [Option.some.injEq, Expr.binary.injEq, Expr.ident.injEq, true_and] at h₂
    obtain ⟨_, ⟨_, rfl⟩, rfl⟩ := h₂
    split at h
    · cases h
    · next hx =>
      simp only [Option.pure_def, Option.bind_eq_bind, Option.bind_some,
        Option.bind_eq_some_iff] at h
      obtain ⟨_, _, rs, hr, h⟩ := h
      split at h
      · cases h
      · next hc =>
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, _, rfl⟩ := h
        simp only [bne_self_eq_false, Bool.false_or, bne_iff_ne, ne_eq, Decidable.not_not] at hx
        subst hx
        exact ⟨⟨_, _, rfl⟩, ⟨_, _, rfl⟩, hr, by simpa using hc⟩
  · cases h

/-- The variables after the loop variable is gone. -/
theorem State.tail {Γ : Ctx} {R : Env} {x : String} {k : Kind} {r : String × Nat × Ty}
    {b : String × Eval.Val} (h : State p m ([(x, k)] :: Γ) (b :: E) ([r] :: R)) :
    State p m Γ E R := by
  have hn := h.names
  cases h.vars with
  | cons _ _ _ _ _ _ hr => exact ⟨hr, (List.cons.inj hn).2⟩

/-- How a statement ends after a loop. -/
def loopOut : Option (Core.Loop.Outcome Eval.Env (Except Eval.Val Eval.Val)) →
    Option Eval.Outcome
  | some (.normal E) => some (.normal E)
  | some (.ret (.ok v)) => some (.ret v)
  | some (.ret (.error v)) => some (.panic v)
  | _ => none

/-- The iterations of a counted loop in `Spec/Eval.lean`. -/
def countLoop (q : Eval.Program) (f : Nat) (x : String) (ss : List Stmt) (E : Eval.Env)
    (is : List Int) : Option Eval.Outcome :=
  loopOut (Core.Loop.execLoop (fun inner => (Eval.exec q f inner ss).map Eval.Outcome.toLoop)
    (fun v outer => some ((x, v) :: outer))
    (fun outer inner => some (inner.drop (inner.length - outer.length))) E (is.map .int))

theorem countLoop_cons (q : Eval.Program) (f : Nat) (x : String) (ss : List Stmt) (E : Eval.Env)
    (i : Int) (is : List Int) : countLoop q f x ss E (i :: is) =
      match Eval.exec q f ((x, .int i) :: E) ss with
      | none => none
      | some (.ret v) => some (.ret v)
      | some (.panic v) => some (.panic v)
      | some (.brk E') => some (.normal (E'.drop (E'.length - E.length)))
      | some (.normal E') | some (.cont E') =>
        countLoop q f x ss (E'.drop (E'.length - E.length)) is := by
  unfold countLoop
  rw [List.map_cons, Core.Loop.execLoop]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rcases Eval.exec q f ((x, .int i) :: E) ss with _ | ⟨_ | _ | _ | _ | _⟩ <;> rfl

theorem drop_one_more {α : Type} {l tl : List α} {b : α} {n : Nat}
    (h : l.drop (l.length - (n + 1)) = b :: tl) (hn : tl.length = n) : l.drop (l.length - n) = tl := by
  have hl : l.length - (n + 1) + 1 = l.length - n := by
    have := congrArg List.length h
    simp only [List.length_drop, List.length_cons, hn] at this
    omega
  rw [← hl, ← List.drop_drop, h]
  rfl

/-- The test `x < stop` at the start of an iteration. -/
theorem loop_cond {q : Eval.Program} {f : Nat} {Γ : Ctx} {R : Env} {x : String} {stop : Expr}
    {k : Kind} {sc sx : Span} {i hi : Int}
    (hb : Basic (([(x, .int)] :: Γ).flatten.lookup ·) stop k) (hk : opKind .lt .int k = some .bool)
    (s : State p m ([(x, .int)] :: Γ) ((x, .int i) :: E) R)
    (hs : Eval.eval q f ((x, .int i) :: E) stop = some (.ok (.int hi))) :
    ∃ N, ∀ n, N ≤ n → ∃ t, eval p n R (.binary sc "<" (.ident sx x) stop) m =
      some (.ok (.bool (decide (i < hi)), t), m) := by
  have hc : Basic (([(x, .int)] :: Γ).flatten.lookup ·) (.binary sc "<" (.ident sx x) stop)
      .bool := .binary rfl hk (.var (by simp)) hb
  have he : Eval.eval q f ((x, .int i) :: E) (.binary sc "<" (.ident sx x) stop) =
      some (.ok (.bool (decide (i < hi)))) := by
    rw [Eval.eval]
    simp only [BinOp.ofString?]
    rw [Eval.eval, hs]
    simp [Eval.evalIdent, Eval.operate, Eval.binary, Core.Res.lift]
  obtain ⟨N, hN⟩ := eval_agrees (q := q) s.vars.env hc
  refine ⟨N, fun n hn => ?_⟩
  have := hN n hn f
  rw [he] at this
  obtain ⟨_, t, hv, h⟩ := this
  cases hv
  exact ⟨t, h⟩

/-- The iterations of `for x := …; x < stop; x++ { … }` from `x = i`. -/
theorem loop_agrees {q : Eval.Program} {f : Nat} {Γ : Ctx} {R : Env} {x : String} {stop : Expr}
    {k : Kind} {reads : List String} {ss : List Stmt} {sb sc sx sp sy : Span}
    (hr : Eval.boundReads stop = some reads) (hx : x ∉ reads)
    (safe : Eval.countedBodySafe (x :: reads) (.block sb ss))
    (hb : Basic (([(x, .int)] :: Γ).flatten.lookup ·) stop k) (hk : opKind .lt .int k = some .bool)
    (post : ∀ {m : Store} {E : Eval.Env} {R : Env}, State p m ([(x, .int)] :: Γ) E R → ∃ n,
      Ends p ([(x, .int)] :: Γ) ([(x, .int)] :: Γ) R
        (Eval.execStmt q f E (.incDec sp "++" (.ident sy x)))
        (exec p n R (.incDec sp "++" (.ident sy x)) m))
    (body : ∀ {m : Store} {E : Eval.Env} {R : Env}, State p m ([(x, .int)] :: Γ) E R → ∃ n,
      Ends p ([(x, .int)] :: Γ) ([(x, .int)] :: Γ) R (Eval.execStmt q f E (.block sb ss))
        (exec p n R (.block sb ss) m))
    {hi : Int} (hhi : InRange hi) : ∀ (d : Nat) {i : Int} {m : Store} {E : Eval.Env} {a : Nat}
      {t : Ty}, (hi - i).toNat = d →
      State p m ([(x, .int)] :: Γ) ((x, .int i) :: E) ([(x, a, t)] :: R) →
      Eval.eval q f ((x, .int i) :: E) stop = some (.ok (.int hi)) →
      ∃ n, Closed p Γ R (countLoop q f x ss E (upTo i hi))
        (loop p n ([(x, a, t)] :: R) (some (.binary sc "<" (.ident sx x) stop))
          (some (.incDec sp "++" (.ident sy x))) (.block sb ss) m) := by
  intro d
  induction d with
  | zero =>
    intro i m E a t hd s hs
    obtain ⟨N, hN⟩ := loop_cond (sc := sc) (sx := sx) hb hk s hs
    obtain ⟨u, hc⟩ := hN N (Nat.le_refl _)
    have hlt : ¬i < hi := by omega
    refine ⟨N + 1, ?_⟩
    rw [upTo_end hlt]
    change Closed p Γ R (some (.normal E)) _
    refine ⟨m, ?_, s.tail⟩
    rw [loop]
    simp [bind_apply, hc, hlt]
  | succ d ih =>
    intro i m E a t hd s hs
    have hlt : i < hi := by omega
    obtain ⟨N, hN⟩ := loop_cond (sc := sc) (sx := sx) hb hk s hs
    obtain ⟨n₁, h₁⟩ := body s
    have hc := h₁.leave (.refl _ _) ⟨m, s⟩
    rw [upTo_next hlt, countLoop_cons]
    rw [eval_block] at h₁ hc
    rw [leave_leave] at hc
    -- The rest of the loop after a body that ends normally or with `continue`.
    have next : ∀ {E' : Eval.Env} {R' : Env} {fl : Flow} {m₁ : Store} {o : Eval.Outcome},
        fl = .normal ∨ fl = .cont → exec p n₁ ([(x, a, t)] :: R) (.block sb ss) m =
          some (.ok (fl, R'), m₁) →
        State p m₁ ([(x, .int)] :: Γ) (E'.drop (E'.length - (E.length + 1)))
          ([(x, a, t)] :: R) →
        Eval.execStmt q f ((x, .int i) :: E) (.block sb ss) = some o →
        (o = .normal (E'.drop (E'.length - (E.length + 1))) ∨
          o = .cont (E'.drop (E'.length - (E.length + 1)))) →
        ∃ n, Closed p Γ R (countLoop q f x ss (E'.drop (E'.length - E.length)) (upTo (i + 1) hi))
          (loop p n ([(x, a, t)] :: R) (some (.binary sc "<" (.ident sx x) stop))
            (some (.incDec sp "++" (.ident sy x))) (.block sb ss) m) := by
      intro E' R' fl m₁ o hfl h₁ s₁ ho hoe
      -- The body keeps `x` and what `stop` reads.
      have hstep : Proof.Bound.Step (x :: reads) ((x, .int i) :: E) ((x, .int i) :: E)
          (E'.drop (E'.length - (E.length + 1))) := by
        have := Proof.Bound.stmt_ok q f (x :: reads) ((x, .int i) :: E) _ _ _ safe
          (Proof.Bound.keep_refl _ _) ho
        rcases hoe with rfl | rfl <;> exact this
      have hkeep := Proof.Bound.step_keep hstep
      have hl₁ := s₁.vars.length.1
      have hl := s.vars.length.1
      generalize he : E'.drop (E'.length - (E.length + 1)) = E₁ at s₁ hkeep hl₁
      have hv := (hkeep x).1 (by simp)
      cases E₁ with
      | nil => simp at hl₁
      | cons b E₂ =>
      obtain rfl : E'.drop (E'.length - E.length) = E₂ := drop_one_more he (by simp_all)
      obtain ⟨y, v⟩ := b
      obtain rfl : y = x := by cases s₁.vars; rfl
      obtain rfl : v = .int i := by simpa using hv
      generalize E'.drop (E'.length - E.length) = E₂ at *
      have hs₁ : Eval.eval q f ((y, .int i) :: E₂) stop = some (.ok (.int hi)) := by
        rw [← hs]
        exact bound_congr hb hr fun n hn => (hkeep n).1 (by simp [hn])
      obtain ⟨b, m₂, hf, s₂⟩ := s₁.fresh
      obtain ⟨n₂, h₂⟩ := post s₂
      have hir : InRange i := by
        cases s.vars with | cons _ _ _ hv => cases hv; assumption
      have hw : wrap64 (i + 1) = i + 1 := wrap64_eq (by unfold InRange at *; omega)
      have hp : Eval.execStmt q f ((y, .int i) :: E₂) (.incDec sp "++" (.ident sy y)) =
          some (.normal ((y, .int (i + 1)) :: E₂)) := by
        rw [Eval.execStmt]
        simp [Eval.incDecOp?, Eval.binary, Eval.Env.set, hw]
      rw [hp] at h₂
      obtain ⟨R₃, m₃, h₂, s₃, Δ, S, hlen, hΔ, hS⟩ := h₂
      obtain rfl : Δ = [] := by simpa using hΔ
      obtain rfl : S = [] := List.eq_nil_of_length_eq_zero hlen
      obtain rfl : R₃ = [(y, b, t)] :: R := env_ext (s₃.names.trans s₂.names.symm) hS
      have hs₃ : Eval.eval q f ((y, .int (i + 1)) :: E₂) stop = some (.ok (.int hi)) := by
        rw [← hs₁]
        refine bound_congr hb hr fun n hn => ?_
        have : n ≠ y := fun e => hx (e ▸ hn)
        simp [List.lookup_cons, beq_eq_false_iff_ne.mpr this]
      obtain ⟨n₄, h₄⟩ := ih (by omega) s₃ hs₃
      refine ⟨N + n₁ + n₂ + n₄ + 2, ?_⟩
      obtain ⟨u, hc⟩ := hN (N + n₁ + n₂ + n₄ + 1) (by omega)
      have h₁ := runCode_le (show n₁ ≤ N + n₁ + n₂ + n₄ + 1 by omega) _ (.stmt _) m _ h₁
      have h₂ := runCode_le (show n₂ ≤ N + n₁ + n₂ + n₄ by omega) _ (.opt (some _)) m₂ _ h₂
      have h₄ := h₄.le (Le.of_succ (fun n => (grows p n).loop _ _ _ _)
        (show n₄ ≤ N + n₁ + n₂ + n₄ + 1 by omega))
      simp only [runCode] at h₁
      rw [loop]
      have hinit : execInit p (N + n₁ + n₂ + n₄ + 1) ([(y, b, t)] :: R)
          (some (.incDec sp "++" (.ident sy y))) m₂ = some (.ok ([(y, b, t)] :: R), m₃) := by
        rw [execInit_eq, bind_apply, h₂]
        rfl
      rcases hfl with rfl | rfl <;>
        simpa [bind_apply, hc, hlt, h₁, hf, hinit] using h₄
    have ho := eval_block q f ((x, .int i) :: E) sb ss
    rcases hx' : Eval.exec q f ((x, .int i) :: E) ss with _ | ⟨E' | v | v | E' | E'⟩ <;>
      rw [hx'] at h₁ hc ho
    · exact h₁.elim
    · obtain ⟨R', m₁, h₁, _⟩ := h₁
      obtain ⟨m₁', hc, s₁⟩ := hc
      obtain rfl : m₁ = m₁' := by simpa [map_apply, h₁] using hc
      exact next (.inl rfl) h₁ s₁ ho (.inl rfl)
    · obtain ⟨R', m₁, k', w, u, h₁, hv⟩ := h₁
      obtain ⟨u', hc⟩ := hN (N + n₁) (by omega)
      have h₁ := runCode_le (show n₁ ≤ N + n₁ by omega) _ (.stmt _) m _ h₁
      simp only [runCode] at h₁
      refine ⟨N + n₁ + 1, m₁, k', w, u, ?_, hv⟩
      rw [loop]
      simp [bind_apply, hc, hlt, h₁]
    · obtain ⟨e, m₁, h₁⟩ := h₁
      obtain ⟨u', hc⟩ := hN (N + n₁) (by omega)
      have h₁ := runCode_le (show n₁ ≤ N + n₁ by omega) _ (.stmt _) m _ h₁
      simp only [runCode] at h₁
      refine ⟨N + n₁ + 1, e, m₁, ?_⟩
      rw [loop]
      simp [bind_apply, hc, hlt, h₁]
    · obtain ⟨R', m₁, h₁, _⟩ := h₁
      obtain ⟨m₁', hc', s₁⟩ := hc
      obtain rfl : m₁ = m₁' := by simpa [map_apply, h₁] using hc'
      obtain ⟨u', hc⟩ := hN (N + n₁) (by omega)
      have h₁ := runCode_le (show n₁ ≤ N + n₁ by omega) _ (.stmt _) m _ h₁
      simp only [runCode] at h₁
      refine ⟨N + n₁ + 1, m₁, ?_, ?_⟩
      · rw [loop]
        simp [bind_apply, hc, hlt, h₁]
      · have hl₁ := s₁.vars.length.1
        have hl := s.vars.length.1
        generalize he : E'.drop (E'.length - List.length ((x, Eval.Val.int i) :: E)) = E₁ at s₁ hl₁
        cases E₁ with
        | nil => simp at hl₁
        | cons b E₂ =>
        rw [drop_one_more he (by simp_all)]
        exact s₁.tail
    · obtain ⟨R', m₁, h₁, _⟩ := h₁
      obtain ⟨m₁', hc, s₁⟩ := hc
      obtain rfl : m₁ = m₁' := by simpa [map_apply, h₁] using hc
      exact next (.inr rfl) h₁ s₁ ho (.inr rfl)

/-- A counted loop in `Spec/Eval.lean`: the bounds, then the iterations. -/
theorem eval_count {q : Eval.Program} {f : Nat} {init post : Stmt} {sp sb sc sx : Span}
    {x : String} {start stop : Expr} {reads : List String} {ss : List Stmt}
    (hh : Eval.countedHead (some init) (some (.binary sc "<" (.ident sx x) stop)) (some post) =
      some (x, start, stop, reads))
    (safe : Eval.countedBodySafe (x :: reads) (.block sb ss)) (hl : Eval.lenBuiltin q reads) :
    Eval.execStmt q f E (.forStmt sp (some init) (some (.binary sc "<" (.ident sx x) stop))
      (some post) (.block sb ss)) =
      Eval.withValue (Eval.eval q f E start) fun lo =>
        Eval.withValue (Eval.eval q f E stop) fun hi =>
          match lo, hi with
          | .int lo, .int hi => countLoop q f x ss E (upTo lo hi)
          | _, _ => none := by
  obtain ⟨⟨s₁, s₂, rfl⟩, -⟩ := countedHead_inv hh
  rw [Eval.execStmt, hh]
  simp only [safe, hl, Bool.not_true, Bool.or_self, Bool.false_eq_true, if_false,
    Option.bind_eq_bind, Option.bind_some, Option.pure_def]
  refine congrArg _ (funext fun lo => congrArg _ (funext fun hi => ?_))
  cases lo <;> try rfl
  cases hi <;> try rfl
  simp only [countLoop]
  rcases Core.Loop.execLoop _ _ _ _ _ with _ | ⟨_ | (_ | _) | _ | _⟩ <;> rfl

theorem exec_for (n : Nat) (R : Env) (sp : Span) (i : Option Stmt) (c : Option Expr)
    (post : Option Stmt) (body : Stmt) : exec p (n + 1) R (.forStmt sp i c post body) =
      (execInit p n ([] :: R) i >>= fun inner => loop p n inner c post body) >>= fun fl =>
        pure (fl, R) := by
  rw [exec, bind_assoc]

end tolean.Go.Run
