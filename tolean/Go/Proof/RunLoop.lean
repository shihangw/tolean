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
open tolean.Go.Memory (Store load store alloc)
open tolean.Go.Eval (BinOp AssignKind)

variable {p : Program} {O : Nat → Prop} {S : Sigs} {b : Base p S.start} {m : Store} {E : Eval.Env} {κ : List Kind}

/-- In a bound that reads the names `rs`, `len` is the predeclared function. -/
def LenBuiltin (q : Eval.Program) (S : Sigs) (rs : List String) : Prop :=
  ("len" ∈ rs → S.funcs "len" = none ∧ S.convs "len" = none) ∧ (S.len = true → Eval.builtin q "len" = some .len)

/-- A bound has the same value in two environments that agree on what it
reads. A slice in `len` can have other elements. -/
theorem bound_congr {K : String → Option Kind} {e : Expr} {k : Kind} (h : Basic S K e k)
    {q : Eval.Program} {f : Nat} {E E' : Eval.Env} : ∀ {rs : List String},
      Eval.boundReads e = some rs → LenBuiltin q S rs →
        (∀ x ∈ rs, E.lookup x = E'.lookup x) →
        (∀ x kx, K x = some kx → kx.Sized S → Eval.lenKey x ∈ rs →
          Proof.Bound.LenSame (E.lookup x) (E'.lookup x)) → Eval.eval q f E e = Eval.eval q f E' e := by
  induction h with
  | var hx =>
    intro rs hr _ hl _
    simp only [Eval.boundReads, Option.some.injEq] at hr
    subst hr
    rw [Eval.eval, Eval.eval, Eval.evalIdent, Eval.evalIdent, hl _ List.mem_cons_self]
  | name hx =>
    intro rs hr _ hl _
    simp only [Eval.boundReads, Option.some.injEq] at hr
    subst hr
    rw [Eval.eval, Eval.eval, Eval.evalIdent, Eval.evalIdent, hl _ List.mem_cons_self]
  | paren _ ih =>
    intro rs hr hn hl hs
    rw [Eval.eval, Eval.eval]
    exact ih (by simpa [Eval.boundReads] using hr) hn hl hs
  | int => intros; rw [Eval.eval, Eval.eval]
  | @binary _ op o l r _ _ _ ho hk _ _ ihl ihr =>
    intro rs hr hn hl hs
    simp only [Eval.boundReads] at hr
    split at hr
    · next hop =>
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hr
      obtain ⟨a, ha, b, hb, hr⟩ := hr
      obtain rfl := Option.some.inj hr
      rw [Eval.eval, Eval.eval,
        ihl ha ⟨fun h => hn.1 (List.mem_append_left _ h), hn.2⟩
          (fun x hx => hl x (List.mem_append_left _ hx))
          fun x k hk he hx => hs x k hk he (List.mem_append_left _ hx),
        ihr hb ⟨fun h => hn.1 (List.mem_append_right _ h), hn.2⟩
          (fun x hx => hl x (List.mem_append_right _ hx))
          fun x k hk he hx => hs x k hk he (List.mem_append_right _ hx)]
    · cases hr
  | @call _ _ g args ks _ _ hS =>
    intro rs hr hn
    unfold Eval.boundReads at hr
    split at hr <;> simp_all
    subst hr
    exact absurd (hn.1 (by simp)) (by simp [hS])
  | @len _ _ _ x kx hS _ hx he =>
    intro rs hr hn hl hs
    simp only [Eval.boundReads, Option.some.injEq] at hr
    subst hr
    rw [Eval.eval, Eval.eval, hl "len" (by simp)]
    simp only [Eval.inOrder_toProgram, hn.2 hS]
    rw [Eval.eval, Eval.eval, Eval.evalIdent, Eval.evalIdent]
    rcases hs x kx hx he (by simp) with h | ⟨vs, ws, h1, h2, h⟩
    · rw [h]
    · simp [h1, h2, h, Core.Res.ok, Core.Res.andThen, Eval.applyBuiltin]
  | lenOf _ _ hn' _ _ =>
    intro rs hr
    unfold Eval.boundReads at hr
    split at hr <;> simp_all [isName]
  | convert hS =>
    intro rs hr hn
    unfold Eval.boundReads at hr
    split at hr <;> simp_all
    subst hr
    exact absurd (hn.1 (by simp)).2 (by simp [hS])
  | equal hop => intro rs hr; rcases hop with rfl | rfl <;> simp [Eval.boundReads] at hr
  | compareByte ho hk =>
    intro rs hr
    simp only [Eval.boundReads] at hr
    split at hr
    · next h =>
      simp only [Bool.or_eq_true, beq_iff_eq] at h
      rcases h with (rfl | rfl) | rfl <;> cases ho <;> cases hk
    · cases hr
  | _ => intro rs hr; simp [Eval.boundReads] at hr

/-- `len` in a bound is predeclared, because `Spec/Eval.lean` asks for this. -/
theorem len_none {q : Eval.Program} {f : Nat} (calls : CallsAgree p q S f) {rs : List String}
    (h : Eval.lenBuiltin q rs) : LenBuiltin q S rs := by
  refine ⟨fun hl => ?_, fun hS => (calls.2.2.1 hS).2.1⟩
  constructor
  · rcases hS : S.funcs "len" with _ | ⟨ks, k⟩
    · rfl
    · have := (calls.2.2.2.2.2.2.2.2 _ _ _ hS).1
      simp [Eval.lenBuiltin, this, hl] at h
  · rcases hS : S.convs "len" with _ | k
    · rfl
    · obtain ⟨_, _, _, _, b, hb, hbk⟩ := calls.2.2.2.2.2.2.2.1 _ _ hS
      simp only [Eval.lenBuiltin, hb, List.contains_eq_mem, hl, decide_true, Bool.not_true, Bool.false_or] at h
      rcases hbk with rfl | rfl | ⟨_, rfl, _⟩ <;> cases (beq_iff_eq.mp h)

/-- The copy of the loop variable for the next iteration. -/
theorem State.fresh {Γ : Ctx} {R : Env} {x : String} {k : Kind} {a : Nat} {t : Ty} (hc : k.copies)
    (h : State p b O m ([(x, k)] :: Γ) E ([(x, a, t)] :: R)) :
    ∃ a' m', freshCopies ([(x, a, t)] :: R) m = some (.ok ([(x, a', t)] :: R), m') ∧
      State p b O m' ([(x, k)] :: Γ) E ([(x, a', t)] :: R) := by
  have hn := h.names
  have hb := h.base
  have ha' := h.above
  have hk := Kind.copies.ne_nil hc
  have ho := h.own
  obtain ⟨v, w, a, t, E, rfl, he, h1, h2, hl, hv, ht, ha, hr⟩ := h.vars.uncons hk hn.inner
  cases he
  · refine ⟨m.length, _, ?_, hr.declare h1 h2 hv ht, (match hn with
        | .function hs _ => .function hs (.cons .empty hk _)
        | .cons _ hn => .cons (.cons .empty hk _) hn),
      hb.grow (List.prefix_append _ _), ?_, ho.keep (by simp) (by
        simp only [List.flatten_cons, List.cons_append, List.nil_append]
        rw [owners_cons hk, owners_cons hk, ownRef_copies hc, ownRef_copies hc]
        exact owners_congr fun r h => by
          simp [load, List.getElem?_append_left (hr.addr r h)]) (by
        intro r hr'
        rcases List.mem_cons.mp hr' with rfl | hr'
        · exact fun hc => Nat.lt_irrefl _ (ho.fits _ hc).2
        · exact ho.apart r (List.mem_cons_of_mem _ hr'))⟩
    · simp [freshCopies, reads, bind_apply, map_apply, hl, ofOption, allocate, alloc]
      rfl
    · have hne : R ≠ [] := by rintro rfl; have := hn.ne_nil.2; simp at this
      rw [List.dropLast_cons_of_ne_nil hne] at ha' ⊢
      intro d hd r hr
      rcases List.mem_cons.mp hd with rfl | hd
      · obtain rfl := List.mem_singleton.mp hr
        exact ⟨hb.1.length_le, (ha' _ List.mem_cons_self _ List.mem_cons_self).2⟩
      · exact ha' d (List.mem_cons_of_mem _ hd) r hr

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
    {d : String × Eval.Val} (h : State p b O m ([(x, k)] :: Γ) (d :: E) ([r] :: R))
    (hk : k ≠ .nil) (hn : Blocks p S.start Γ R) : State p b O m Γ E R := by
  have ha := h.above
  have hb := h.base
  have ho := h.own
  obtain ⟨_, _, _, _, _, he, rfl, _, _, _, _, _, _, hr⟩ := h.vars.uncons hk hn.globals
  cases he
  · exact ⟨hr, hn, hb, fun d hd => ha d (by
      rw [hn.dropLast]; exact List.mem_cons_of_mem _ hd),
      Own.drop (Δ := [(x, k)]) (S := [_]) ho (by simp [visible_cons hk])⟩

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

/-- An iteration in `Spec/Run.lean` after the test had the value `v`. -/
def iteration (p : Program) (n : Nat) (R : Env) (c : Expr) (post : Option Stmt) (body : Stmt)
    (v : TVal) : M Flow :=
  match v with
  | (.bool false, _) => pure .normal
  | (.bool true, _) => exec p n R body >>= fun r => match r.1 with
    | .brk => pure .normal
    | .ret vs => pure (.ret vs)
    | _ => freshCopies R >>= fun R' => execInit p n R' post >>= fun R' =>
      loop p n R' (some c) post body
  | _ => stuck

theorem loop_eq (n : Nat) (R : Env) (c : Expr) (post : Option Stmt) (body : Stmt) :
    loop p (n + 1) R (some c) post body = eval p n R c >>= iteration p n R c post body := by
  rw [loop]
  refine congrArg _ (funext fun v => ?_)
  obtain ⟨v, t⟩ := v
  cases v with
  | bool v =>
    cases v
    · rfl
    · simp only [iteration, pure_bind, Bool.not_true, Bool.false_eq_true, if_false]
      refine congrArg _ (funext fun r => ?_)
      obtain ⟨_ | _ | _ | _, _⟩ := r <;> rfl
  | _ => rfl

theorem next_mono (R : Env) (c : Expr) (post : Option Stmt) (body : Stmt) :
    Mono fun n => execInit p n R post >>= fun R' => loop p n R' (some c) post body := fun le =>
  .bind (Le.of_succ (fun n => (grows p n).execInit R post) le) fun R' =>
    Le.of_succ (fun n => (grows p n).loop R' (some c) post body) le

theorem exec_mono (R : Env) (st : Stmt) : Mono (exec p · R st) :=
  Le.of_succ fun n => (grows p n).exec R st

/-- What follows the body in an iteration. -/
theorem after_mono (R : Env) (c : Expr) (post : Option Stmt) (body : Stmt) (r : Flow × Env) :
    Mono fun n => (match r.1 with
      | .brk => pure .normal
      | .ret vs => pure (.ret vs)
      | _ => freshCopies R >>= fun R' => execInit p n R' post >>= fun R' =>
        loop p n R' (some c) post body : M Flow) := fun le => by
  dsimp only
  split
  · exact .refl _
  · exact .refl _
  · exact .bind (.refl _) fun R' => next_mono R' c post body le

theorem iteration_mono (R : Env) (c : Expr) (post : Option Stmt) (body : Stmt) (v : TVal) :
    Mono (iteration p · R c post body v) := fun le => by
  dsimp only [iteration]
  split
  · exact .refl _
  · exact .bind (exec_mono R body le) fun r => after_mono R c post body r le
  · exact .refl _

/-- The test `x < stop` at the start of an iteration. -/
theorem loop_cond {q : Eval.Program} {f : Nat} (calls : CallsAgree p q S f) {Γ : Ctx} {R : Env}
    {x : String} {stop : Expr} {k : Kind} {sc sx : Span} {i hi : Int}
    (hb : Basic S (([(x, .int)] :: Γ).flatten.lookup ·) stop k)
    (hk : opKind .lt .int k = some .bool)
    (s : State p b O m ([(x, .int)] :: Γ) ((x, .int i) :: E) R)
    (hs : Eval.eval q f ((x, .int i) :: E) stop = some (.ok (.int hi))) :
    ∃ t m', m <+: m' ∧ ∃ n, eval p n R (.binary sc "<" (.ident sx x) stop) m =
      some (.ok (.bool (decide (i < hi)), t), m') := by
  have hc : Basic S (([(x, .int)] :: Γ).flatten.lookup ·) (.binary sc "<" (.ident sx x) stop)
      .bool := .binary rfl hk (.var (by simp) (by simp)) hb
  have he : Eval.eval q f ((x, .int i) :: E) (.binary sc "<" (.ident sx x) stop) =
      some (.ok (.bool (decide (i < hi)))) := by
    eval_left
    simp only [BinOp.ofString?]
    rw [Eval.eval, hs]
    simp [Eval.evalIdent, Eval.operate, Eval.binary, Core.Res.lift]
  obtain ⟨n, h⟩ := eval_agrees calls hc s.env
  rw [he] at h
  obtain ⟨⟨w, t⟩, m', h, hv, hm⟩ := h
  cases hv
  exact ⟨t, m', hm, n, h⟩

/-- The iterations of `for x := …; x < stop; x++ { … }` from `x = i`. -/
theorem loop_agrees {q : Eval.Program} {f : Nat} (calls : CallsAgree p q S f) {Γ : Ctx} {R : Env}
    {x : String} {stop : Expr} {k : Kind} {reads : List String} {ss : List Stmt} {body' : Stmt}
    {sb sc sx sp sy : Span} (hr : Eval.boundReads stop = some reads) (hx : x ∉ reads)
    (hlen : LenBuiltin q S reads) (blocks : Blocks p S.start Γ R)
    (safe : Eval.countedBodySafe (x :: reads) (.block sb ss))
    (hb : Basic S (([(x, .int)] :: Γ).flatten.lookup ·) stop k)
    (hk : opKind .lt .int k = some .bool)
    (post : ∀ {O : Nat → Prop} {m : Store} {E : Eval.Env} {R : Env}, State p b O m ([(x, .int)] :: Γ) E R → ∃ n,
      Ends p b κ ([(x, .int)] :: Γ) ([(x, .int)] :: Γ) R
        (Eval.execStmt q f E (.incDec sp "++" (.ident sy x)))
        (exec p n R (.incDec sp "++" (.ident sy x)) m))
    (body : ∀ {O : Nat → Prop} {m : Store} {E : Eval.Env} {R : Env}, State p b O m ([(x, .int)] :: Γ) E R → ∃ n,
      Ends p b κ ([(x, .int)] :: Γ) ([(x, .int)] :: Γ) R (Eval.execStmt q f E (.block sb ss))
        (exec p n R body' m))
    {hi : Int} (hhi : InRange hi) : ∀ (d : Nat) {O : Nat → Prop} {i : Int} {m : Store} {E : Eval.Env} {a : Nat}
      {t : Ty}, (hi - i).toNat = d →
      State p b O m ([(x, .int)] :: Γ) ((x, .int i) :: E) ([(x, a, t)] :: R) →
      Eval.eval q f ((x, .int i) :: E) stop = some (.ok (.int hi)) →
      ∃ n, Closed p b κ Γ R (countLoop q f x ss E (upTo i hi))
        (loop p n ([(x, a, t)] :: R) (some (.binary sc "<" (.ident sx x) stop))
          (some (.incDec sp "++" (.ident sy x))) body' m) := by
  intro d
  induction d with
  | zero =>
    intro O i m E a t hd s hs
    have hlt : ¬i < hi := by omega
    obtain ⟨u, m', hm, hc⟩ := loop_cond calls (sc := sc) (sx := sx) hb hk s hs
    simp only [hlt, decide_false] at hc
    refine run_shift ?_ 1 fun n => loop_eq n ..
    refine run_step Closed.stable (eval_mono _ _) (iteration_mono _ _ _ _) hc ⟨0, ?_⟩
    rw [upTo_end hlt]
    exact ⟨m', rfl, _, (s.grow hm).tail (by simp) blocks⟩
  | succ d ih =>
    intro O i m E a t hd s hs
    have hlt : i < hi := by omega
    obtain ⟨u, m₀, hm, hc⟩ := loop_cond calls (sc := sc) (sx := sx) hb hk s hs
    simp only [hlt, decide_true] at hc
    refine run_shift ?_ 1 fun n => loop_eq n ..
    refine run_step Closed.stable (eval_mono _ _) (iteration_mono _ _ _ _) hc ?_
    have s := s.grow hm
    obtain ⟨n₁, h₁⟩ := body s
    have hc := h₁.leave (.refl _ _) ⟨m₀, s⟩
    rw [upTo_next hlt, countLoop_cons]
    rw [eval_block] at h₁ hc
    rw [leave_leave] at hc
    simp only [iteration]
    have hl := s.vars.length
    -- The rest of the loop after a body that ends normally or with `continue`.
    have next : ∀ {O : Nat → Prop} {E' : Eval.Env} {m₁ : Store} {o : Eval.Outcome},
        State p b O m₁ ([(x, .int)] :: Γ) (E'.drop (E'.length - (E.length + 1)))
          ([(x, a, t)] :: R) →
        Eval.execStmt q f ((x, .int i) :: E) (.block sb ss) = some o →
        (o = .normal (E'.drop (E'.length - (E.length + 1))) ∨
          o = .cont (E'.drop (E'.length - (E.length + 1)))) →
        ∃ n, Closed p b κ Γ R
          (countLoop q f x ss (E'.drop (E'.length - E.length)) (upTo (i + 1) hi))
          ((freshCopies ([(x, a, t)] :: R) >>= fun R' =>
            execInit p n R' (some (.incDec sp "++" (.ident sy x))) >>= fun R' =>
              loop p n R' (some (.binary sc "<" (.ident sx x) stop))
                (some (.incDec sp "++" (.ident sy x))) body') m₁) := by
      intro O E' m₁ o s₁ ho hoe
      -- The body keeps `x` and what `stop` reads.
      have hstep : Proof.Bound.Step (x :: reads) ((x, .int i) :: E) ((x, .int i) :: E)
          (E'.drop (E'.length - (E.length + 1))) := by
        have := Proof.Bound.stmt_ok q f (x :: reads) ((x, .int i) :: E) _ _ _ safe
          (Proof.Bound.keep_refl _ _) ho
        rcases hoe with rfl | rfl <;> exact this
      have hkeep := Proof.Bound.step_keep hstep
      have hl₁ := s₁.vars.length
      generalize he : E'.drop (E'.length - (E.length + 1)) = E₁ at s₁ hkeep hl₁
      have hv := (hkeep x).1 (by simp)
      cases E₁ with
      | nil => simp at hl₁
      | cons c E₂ =>
      obtain rfl : E'.drop (E'.length - E.length) = E₂ := drop_one_more he (by simp_all)
      obtain ⟨y, v⟩ := c
      obtain rfl : y = x := by
        obtain ⟨_, _, _, _, _, e, _⟩ := s₁.vars.uncons (by simp) blocks.globals
        exact congrArg Prod.fst (List.cons.inj e).1
      obtain rfl : v = .int i := by simpa using hv
      generalize E'.drop (E'.length - E.length) = E₂ at *
      have hs₁ : Eval.eval q f ((y, .int i) :: E₂) stop = some (.ok (.int hi)) := by
        rw [← hs]
        exact (bound_congr hb hr hlen (fun n hn => ((hkeep n).1 (by simp [hn])).symm)
          fun n _ _ _ hn => (hkeep n).2 (by simp [hn])).symm
      obtain ⟨a', m₂, hf, s₂⟩ := s₁.fresh rfl
      obtain ⟨n₂, h₂⟩ := post s₂
      have hir : InRange i := by
        obtain ⟨_, _, _, _, _, e, _, _, _, _, hv, _⟩ := s.vars.uncons (by simp) blocks.globals
        cases e
        cases hv
        assumption
      have hw : wrap64 (i + 1) = i + 1 := wrap64_eq (by unfold InRange at *; omega)
      have hp : Eval.execStmt q f ((y, .int i) :: E₂) (.incDec sp "++" (.ident sy y)) =
          some (.normal ((y, .int (i + 1)) :: E₂)) := by
        rw [Eval.execStmt]
        simp [Eval.incDecOp?, Eval.binary, Eval.Env.set, hw]
      rw [hp] at h₂
      obtain ⟨R₃, m₃, h₂, ⟨_, s₃⟩, Δ, D, hlen', hΔ, hD⟩ := h₂
      obtain rfl : Δ = [] := by simpa using hΔ
      obtain rfl : D = [] := List.eq_nil_of_length_eq_zero hlen'
      obtain rfl : R₃ = [(y, a', t)] :: R := s₃.names.ext s₂.names hD
      have hs₃ : Eval.eval q f ((y, .int (i + 1)) :: E₂) stop = some (.ok (.int hi)) := by
        rw [← hs₁]
        refine bound_congr hb hr hlen (fun n hn => ?_) fun n k hk he _ => ?_
        · have : n ≠ y := fun e => hx (e ▸ hn)
          simp [List.lookup_cons, beq_eq_false_iff_ne.mpr this]
        · have : n ≠ y := by
            intro e
            obtain rfl : Kind.int = k := by simpa [e] using hk
            exact he.ne_int rfl
          exact .inl (by simp [List.lookup_cons, beq_eq_false_iff_ne.mpr this])
      refine run_step Closed.stable (y := fun _ => freshCopies ([(y, a, t)] :: R))
        (fun _ => .refl _) (fun R' => next_mono R' _ _ _) ⟨0, hf⟩ ?_
      refine run_step Closed.stable (Le.of_succ fun n => (grows p n).execInit _ _)
        (fun R' => Le.of_succ fun n => (grows p n).loop R' _ _ _) ⟨n₂ + 1, ?_⟩
        (ih (by omega) s₃ hs₃)
      rw [execInit_eq, bind_apply]
      simp only [runCode, h₂]
      rfl
    have ho := eval_block q f ((x, .int i) :: E) sb ss
    have go := fun {P : Option (Except Panic Flow × Store) → Prop} (st : Stable P)
      {r : Flow × Env} {m₁ : Store}
      (h : exec p n₁ ([(x, a, t)] :: R) body' m₀ = some (.ok r, m₁)) =>
      run_step st (exec_mono ([(x, a, t)] :: R) body')
        (after_mono (p := p) ([(x, a, t)] :: R) (.binary sc "<" (.ident sx x) stop)
          (some (.incDec sp "++" (.ident sy x))) body') ⟨n₁, h⟩
    rcases hx' : Eval.exec q f ((x, .int i) :: E) ss with _ | ⟨E' | v | v | E' | E'⟩ <;>
      rw [hx'] at h₁ hc ho
    · exact ⟨0, trivial⟩
    · obtain ⟨R', m₁, h₁, _⟩ := h₁
      obtain ⟨m₁', hc, _, s₁⟩ := hc
      obtain rfl : m₁ = m₁' := by simpa [map_apply, h₁] using hc
      exact go Closed.stable h₁ (next s₁ ho (.inl rfl))
    · obtain ⟨R', m₁, ws, h₁, hv⟩ := h₁
      exact go Closed.stable h₁ ⟨0, m₁, ws, rfl, hv⟩
    · obtain ⟨e, m₁, h₁, hp⟩ := h₁
      exact run_error ⟨n₁, h₁⟩ ⟨e, m₁, rfl, hp⟩
    · obtain ⟨R', m₁, h₁, _⟩ := h₁
      obtain ⟨m₁', hc, _, s₁⟩ := hc
      obtain rfl : m₁ = m₁' := by simpa [map_apply, h₁] using hc
      refine go Closed.stable h₁ ⟨0, m₁, rfl, ?_⟩
      have hl₁ := s₁.vars.length
      generalize he : E'.drop (E'.length - List.length ((x, Eval.Val.int i) :: E)) = E₁ at s₁ hl₁
      cases E₁ with
      | nil => simp at hl₁
      | cons c E₂ =>
      rw [drop_one_more he (by simp_all)]
      exact ⟨_, s₁.tail (by simp) blocks⟩
    · obtain ⟨R', m₁, h₁, _⟩ := h₁
      obtain ⟨m₁', hc, _, s₁⟩ := hc
      obtain rfl : m₁ = m₁' := by simpa [map_apply, h₁] using hc
      exact go Closed.stable h₁ (next s₁ ho (.inr rfl))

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
  simp only [Eval.inOrder_toProgram, safe, hl, Bool.not_true, Bool.or_self, Bool.false_eq_true, if_false,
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
