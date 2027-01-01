import tolean.Go.Proof.RunCode

/-!
The two interpreters agree on several values at once.

These are the values of `return a, b`, `a, b := …` and `a, b = …`, where the
right side can be a call with several results. `Spec/Eval.lean` has such
results as one value (`Eval.tupleVal`), and `Spec/Run.lean` has a list.
-/
namespace tolean.Go.Run

open tolean.Go.Syntax
open tolean.Go.Memory (Store load)

variable {p : Program} {O : Nat → Prop} {S : Sigs} {b : Base p S.start} {m : Store} {E : Eval.Env} {κ : List Kind}

theorem untuple_tupleVal : ∀ {vs : List Eval.Val}, vs ≠ [] →
    Eval.untuple vs.length (Eval.tupleVal vs) = some vs
  | [], h => absurd rfl h
  | [v], _ => rfl
  | v :: w :: vs, _ => by
    have := untuple_tupleVal (vs := w :: vs) (by simp)
    simp only [List.length_cons] at this ⊢
    simp [Eval.tupleVal, Eval.untuple, this]

theorem Results.length {rs : List Kind} {vs : List Eval.Val} {ws : List TVal}
    (h : Results p O m rs vs ws) : vs.length = rs.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem evalMulti_call (n : Nat) (R : Env) (s s' : Span) {g : String} (args : List Expr) {fn : Func}
    (hR : R.find g = none) (hg : p.funcs.lookup g = some fn) :
    evalMulti p (n + 2) R [.call s (.ident s' g) args false] =
      evalMulti p n R args >>= fun ws => invoke p n fn ws false := by
  rw [evalMulti]
  simp only [stripParens]
  rw [call]
  simp only [stripParens, hR, hg, Option.isSome_none, Bool.false_eq_true, if_false, pure_bind]

/-- A call with several results. -/
theorem results_agree {q : Eval.Program} {f : Nat} (calls : CallsAgree p q S f)
    {Γ : String → Option Kind} {R : Env} (env : EnvAgrees p O S.start Γ m E R) {s s' : Span} {g : String}
    {args : List Expr} {as as' ks : List Kind} (hS : S.funcs g = some (as, ks)) (hC : S.Callable g) (hΓ : Γ g = none)
    (h1 : args.length = as.length) (h2 : as'.length = as.length)
    (ha : ∀ i (h : i < args.length) (h' : i < as'.length), Basic S Γ args[i] as'[i])
    (ht : ∀ i (h : i < as.length) (h' : i < as'.length), Takes as[i] as'[i]) :
    ∃ n, Runs (Returns p O ks) m (Eval.eval q f E (.call s (.ident s' g) args false))
      (evalMulti p n R [.call s (.ident s' g) args false]) := by
  obtain ⟨hb, hs, hG, _, fn, hfn, hcall⟩ := calls.2.2.2.2.2.2.2.2 g as ks hS
  have hn := env.2.1 g
  rw [hΓ] at hn
  obtain ⟨ss, hss, hsh⟩ := env.passed hC hs
  have hE : Eval.eval q f E (.call s (.ident s' g) args false) =
      (Eval.evalList q f E args).andThen fun vs => applyFunc q f g (ss.map (·.2) ++ vs) := by
    eval_left
    simp only [hn.1, hb, Option.isSome_none, Bool.false_eq_true, if_false]
    exact callFunc_eq q f E g args hss
  rw [hE]
  refine Runs.shift ?_ 2 fun n => evalMulti_call n R s s' args (hn.2.trans hG) hfn
  exact Runs.bind (Runs.multi (args_agree env h1 h2
    (fun i h h' _ env => eval_agrees calls (ha i h h') env) ht))
    (Le.of_succ fun n => (grows p n).evalMulti R args)
    (fun ws _ _ le => Le.of_succ (fun n => (grows p n).invoke fn ws false) le)
    fun vs ws m' hm hv => hcall ss vs ws m' O (env.1.1.grow hm) (env.1.2.grow hm.length_le) (hsh hm) hv

theorem evalMulti_method (n : Nat) (R : Env) (s s' : Span) (x : Expr) (g : String) (args : List Expr) :
    evalMulti p (n + 1) R [.call s (.selector s' x g) args false] =
      call p n R (.call s (.selector s' x g) args false) := by
  rw [evalMulti]
  simp only [stripParens]

/-- A method call with several results. -/
theorem method_results {q : Eval.Program} {f : Nat} (calls : CallsAgree p q S f)
    {Γ : String → Option Kind} {R : Env} (env : EnvAgrees p O S.start Γ m E R) {s s' : Span} {x : Expr}
    {T g : String} {fs : List (String × Kind)} {args : List Expr} {as as' ks : List Kind}
    (hS : S.methods T g = some (.strct T fs :: as, ks)) (hC : S.Callable (Eval.methodName T g))
    (hr : Eval.pkgName x = false) (hx : Basic S Γ x (.strct T fs))
    (h1 : args.length = as.length) (h2 : as'.length = as.length)
    (ha : ∀ i (h : i < args.length) (h' : i < as'.length), Basic S Γ args[i] as'[i])
    (ht : ∀ i (h : i < as.length) (h' : i < as'.length), Takes as[i] as'[i]) :
    ∃ n, Runs (Returns p O ks) m (Eval.eval q f E (.call s (.selector s' x g) args false))
      (evalMulti p n R [.call s (.selector s' x g) args false]) :=
  Runs.shift (method_agrees calls env hS hC hr (eval_located calls hx _ env) fun env =>
    Runs.multi (args_agree env h1 h2 (fun i h h' _ env => eval_agrees calls (ha i h h') env) ht)) 1
    fun n => evalMulti_method n R s s' x g args

/-- The same for a method that reads the struct of `x` through a pointer. -/
theorem reader_results {q : Eval.Program} {f : Nat} (calls : CallsAgree p q S f)
    {Γ : String → Option Kind} {R : Env} (env : EnvAgrees p O S.start Γ m E R) {s s' s'' : Span} {x T g : String}
    {fs : List (String × Kind)} {args : List Expr} {as as' ks : List Kind}
    (hS : S.readers T g = some (fs, as, ks)) (hC : S.Callable (Eval.methodName T g)) (hx : S.Readable Γ x T fs)
    (h1 : args.length = as.length) (h2 : as'.length = as.length)
    (ha : ∀ i (h : i < args.length) (h' : i < as'.length), Basic S Γ args[i] as'[i])
    (ht : ∀ i (h : i < as.length) (h' : i < as'.length), Takes as[i] as'[i]) :
    ∃ n, Runs (Returns p O ks) m (Eval.eval q f E (.call s (.selector s' (.ident s'' x) g) args false))
      (evalMulti p n R [.call s (.selector s' (.ident s'' x) g) args false]) :=
  Runs.shift (reader_agrees calls env hS hC hx
    (Runs.multi (args_agree env h1 h2 (fun i h h' _ env => eval_agrees calls (ha i h h') env) ht))) 1
    fun n => evalMulti_method n R s s' (.ident s'' x) g args

/-- A new pointer. -/
theorem struct_agrees {q : Eval.Program} {f : Nat} (calls : CallsAgree p q S f)
    {Γ : String → Option Kind} {R : Env} (env : EnvAgrees p O S.start Γ m E R) {e e' : Expr} {T : String}
    {fs : List (String × Kind)} (h : MakesStruct S Γ e e' T fs) :
    ∃ n, Runs (NewStruct p O m T fs) m (Eval.eval q f E e) (evalMulti p n R [e']) := by
  cases h with
  | @lit su sc te es _ _ hb =>
    obtain ⟨n, h⟩ := eval_agrees calls hb env
    refine ⟨n + 3, ?_⟩
    have hrun : evalMulti p (n + 3) R [.unary su "&" (.composite sc (some te) es)] =
        (eval p n R (.composite sc (some te) es) >>= fun v => allocate (.var v.1) >>= fun a =>
          pure [(Memory.Val.ptr (some { addr := a }), Ty.ptr v.2)]) := by
      simp [evalMulti, eval, operand, stripParens, Operand.read, bind_assoc]
    rw [hrun]
    rcases hx : Eval.eval q f E (.composite sc (some te) es) with _ | v | v <;> rw [hx] at h
    · trivial
    · obtain ⟨e, m₁, h, hp⟩ := h
      exact ⟨e, m₁, by rw [bind_apply, h], hp⟩
    · obtain ⟨⟨w, t⟩, m₁, h, hv, hm⟩ := h
      cases hv with | strct hT hu hf =>
      subst hT
      exact ⟨_, m₁ ++ [.var _], by rw [bind_apply, h]; simp [allocate, Memory.alloc, bind_apply]; rfl,
        ⟨m₁.length, _, hm.length_le, rfl, rfl, _, _, hu, by simp, hf.any _⟩,
        hm.trans (List.prefix_append _ _)⟩
  | @call s s' g args as as' _ _ hS hC hΓ h1 h2 ha ht =>
    obtain ⟨hb, hs, hG, fn, hfn, hcall⟩ := calls.2.2.2.2.2.2.1.2.2.2 g as T fs hS
    have hn := env.2.1 g
    rw [hΓ] at hn
    obtain ⟨ss, hss, hsh⟩ := env.passed hC hs
    have hE : Eval.eval q f E (.call s (.ident s' g) args false) =
        (Eval.evalList q f E args).andThen fun vs => applyFunc q f g (ss.map (·.2) ++ vs) := by
      eval_left
      simp only [hn.1, hb, Option.isSome_none, Bool.false_eq_true, if_false]
      exact callFunc_eq q f E g args hss
    rw [hE]
    refine Runs.shift ?_ 2 fun n => evalMulti_call n R s s' args (hn.2.trans hG) hfn
    refine Runs.bind (Runs.multi (args_agree env h1 h2
      (fun i h h' _ env => eval_agrees calls (ha i h h') env) ht))
      (Le.of_succ fun n => (grows p n).evalMulti R args)
      (fun ws _ _ le => Le.of_succ (fun n => (grows p n).invoke fn ws false) le)
      fun vs ws m' hm hv => ?_
    obtain ⟨n, h⟩ := hcall ss vs ws m' O (env.1.1.grow hm) (env.1.2.grow hm.length_le) (hsh hm) hv
    exact ⟨n, h.imp fun _ _ _ ⟨c, us, hc, hr⟩ => ⟨c, us, Nat.le_trans hm.length_le hc, hr⟩⟩

/-- The value of a call with several results, as a list. -/
theorem results_several {q : Eval.Program} {f n : Nat} {e : Expr} {R : Env} {ks : List Kind} (h0 : 2 ≤ ks.length)
    (h : Runs (Returns p O ks) m (Eval.eval q f E e) (evalMulti p n R [e])) :
    Runs (fun m => Results p O m ks) m (Eval.assignValues q f E ks.length [e]) (evalMulti p n R [e]) := by
  rw [Eval.assignValues]
  rcases hx : Eval.eval q f E e with _ | e | v <;> rw [hx] at h
  · trivial
  · exact h
  · obtain ⟨ws, m', h, ⟨vs, rfl, hv⟩, hm⟩ := h
    have hl := hv.length
    have := untuple_tupleVal (vs := vs) (by rintro rfl; simp at hl; omega)
    rw [hl] at this
    simp only [Core.Res.andThen, this, Core.Res.lift]
    exact ⟨ws, m', h, hv, hm⟩

/-- The values on the right of an assignment. -/
theorem several_agree {q : Eval.Program} {f : Nat} (calls : CallsAgree p q S f)
    {Γ : String → Option Kind} {R : Env} (env : EnvAgrees p O S.start Γ m E R) {es : List Expr}
    {ks : List Kind} (h : Several S Γ es ks) :
    ∃ n, Runs (fun m => Results p O m ks) m (Eval.assignValues q f E ks.length es)
      (evalMulti p n R es) := by
  cases h with
  | list h0 h1 hb =>
    match es, h0 with
    | e₁ :: e₂ :: es, _ =>
      rw [Eval.assignValues, if_pos h1]
      · exact Runs.multi (list_agrees env h1
          fun i h h' _ env => eval_agrees calls (hb i h h') env)
      · simp
  | call h0 hS hC hΓ h1 h2 ha ht =>
    exact (results_agree calls env hS hC hΓ h1 h2 ha ht).imp fun _ h => results_several h0 h
  | method h0 hS hC hr hx h1 h2 ha ht =>
    exact (method_results calls env hS hC hr hx h1 h2 ha ht).imp fun _ h => results_several h0 h
  | reader h0 hS hC hx h1 h2 ha ht =>
    exact (reader_results calls env hS hC hx h1 h2 ha ht).imp fun _ h => results_several h0 h

/-- Use several values. -/
theorem Ends.values {Γ Γ' : Ctx} {R : Env} {x : Core.Res Eval.Val (List Eval.Val)}
    {α : Type} {Q : Store → List Eval.Val → α → Prop} {y : Nat → M α} (h : ∃ n, Runs Q m x (y n))
    (hy : Mono y) {f : List Eval.Val → Option Eval.Outcome} {g : Nat → α → M (Flow × Env)}
    (hg : ∀ w, Mono (g · w))
    (hf : ∀ v w m', m <+: m' → Q m' v w → ∃ n, Ends p b κ Γ Γ' R (f v) (g n w m')) :
    ∃ n, Ends p b κ Γ Γ' R (Eval.withValues x f) ((y n >>= g n) m) := by
  obtain ⟨n, h⟩ := h
  rcases x with _ | e | v
  · exact ⟨0, trivial⟩
  · obtain ⟨e, m', h, hp⟩ := h
    exact run_error ⟨n, h⟩ ⟨e, m', rfl, hp⟩
  · obtain ⟨w, m', h, hq, hm⟩ := h
    exact run_step Ends.stable hy hg ⟨n, h⟩ (hf v w m' hm hq)

theorem exec_defineAll (n : Nat) (R : Env) (sp : Span) (ls : List Expr) {es : List Expr}
    {Γ : String → Option Kind} {ks : List Kind} (h : Several S Γ es ks) :
    exec p (n + 1) R (.assign sp ":=" ls es) = evalMulti p n R es >>= assignAll p R ":=" ls [] := by
  cases h with
  | list h0 =>
    match es, h0 with
    | e₁ :: e₂ :: es, _ => rw [exec] <;> simp
  | call | method | reader =>
    match ls with
    | [l₁, l₂] => rw [exec]; simp [stripParens]
    | [] | [_] | _ :: _ :: _ :: _ => rw [exec] <;> simp

theorem exec_assignAll (n : Nat) (R : Env) (sp : Span) (ls : List Expr) {es : List Expr}
    {Γ : String → Option Kind} {ks : List Kind} (h : Several S Γ es ks) :
    exec p (n + 1) R (.assign sp "=" ls es) = operands p n R ls >>= fun os =>
      evalMulti p n R es >>= assignAll p R "=" ls os := by
  cases h with
  | list h0 =>
    match es, h0 with
    | e₁ :: e₂ :: es, _ => rw [exec] <;> simp
  | call | method | reader =>
    match ls with
    | [l₁, l₂] => rw [exec]; simp [stripParens]
    | [] | [_] | _ :: _ :: _ :: _ => rw [exec] <;> simp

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

/-- One step of a `:=`, as `assignAll` runs it. -/
def defineOne (p : Program) (env : Env) : Expr × TVal → M Env := fun (l, v) => do
  let .ident _ x := l | stuck
  match env.head?.bind (·.lookup x) with
  | some (a, t) =>
    (Operand.place { addr := a } [] t).assign p v
    return env
  | none =>
    let t ← ofOption (defaultType p v.2)
    declare env x (← ofOption (assignable p t v)) t

theorem head_none {Γ : Ctx} {x : String} (h : Γ.flatten.lookup x = none) :
    Γ.head?.bind (·.lookup x) = none := by
  cases Γ with
  | nil => rfl
  | cons c Γ =>
    simp only [List.flatten_cons, List.lookup_append, Option.or_eq_none_iff] at h
    exact h.1

theorem Ctx.declare_lookup (Γ : Ctx) {x y : String} (k : Kind) (h : y ≠ x) :
    (Γ.declare x k).flatten.lookup y = Γ.flatten.lookup y := by
  cases Γ <;> simp [Ctx.declare, List.lookup_cons, beq_eq_false_iff_ne.mpr h]

/-- Declare the variables of `a, b := …` in both. -/
theorem define_all (hw : p.impl.width = 64) : ∀ {ls : List Expr} {names : List String}
    {ks : List Kind} {vs : List Eval.Val} {ws : List TVal} {Γ : Ctx} {E : Eval.Env} {R : Env}
    {m : Store}, Eval.lhsNames ls = some names → names.length = ks.length → (∀ k ∈ ks, k.copies) →
      (names.filter (· ≠ "_")).Nodup → (∀ x ∈ names, x ≠ "" ∧ Γ.flatten.lookup x = none) →
      Results p O m ks vs ws → State p b O m Γ E R →
      ls.length = ws.length ∧ ∃ R' m', (ls.zip ws).foldlM (defineOne p) R m = some (.ok R', m') ∧
        State p b O m' (Γ.declareAll names ks) (Eval.pushAll (Eval.bindings names vs) E) R' ∧
        Extends Γ (Γ.declareAll names ks) R R'
  | [], names, ks, vs, ws, Γ, E, R, m, hl, hk, _, _, _, hv, s => by
    obtain rfl : [] = names := Option.some.inj hl
    obtain rfl : ks = [] := List.eq_nil_of_length_eq_zero hk.symm
    cases hv
    exact ⟨rfl, R, m, rfl, s, .refl _ _⟩
  | .ident sx x :: ls, names, ks, vs, ws, Γ, E, R, m, hl, hk, hc, hd, hn, hv, s => by
    simp only [Eval.lhsNames, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hl
    obtain ⟨names, hl, rfl⟩ := hl
    cases hv with
    | nil => simp at hk
    | @cons k v w t ks vs ws hh hvs =>
    have hc := And.intro (hc k List.mem_cons_self) fun k' h => hc k' (List.mem_cons_of_mem _ h)
    obtain ⟨hne, hf⟩ := hn x List.mem_cons_self
    obtain ⟨u, hu, hty⟩ := hh.defaultType hw hc.1
    have ha := hh.first (Kind.copies.ne_nil hc.1) hty
    have hR := s.head (head_none hf)
    have hhead : ∀ {R' m'}, Run.declare R x w u m = some (.ok R', m') →
        defineOne p R (.ident sx x, w, t) m = some (.ok R', m') := by
      intro R' m' h
      simp [defineOne, hR, hu, ofOption, ha.1, h]
    by_cases hx : x = "_"
    · subst hx
      obtain ⟨h1, R', m', h2, s', he⟩ := define_all hw (Γ := Γ) hl (by simpa using hk) hc.2
        (by simpa using hd) (fun x h => hn x (List.mem_cons_of_mem _ h)) hvs s
      refine ⟨by simp [h1], R', m', ?_, by simpa [Ctx.declareAll, Eval.bindings] using s',
        by simpa [Ctx.declareAll] using he⟩
      rw [List.zip_cons_cons, List.foldlM_cons, bind_apply, hhead (R' := R) (m' := m) (by
        simp [Run.declare])]
      exact h2
    · have hd' : x ∉ names ∧ (names.filter (· ≠ "_")).Nodup := by
        simpa [hx] using hd
      obtain ⟨R₁, m₁, hdc, s₁, he₁⟩ := s.declare hx ⟨hne, s.names.fresh hf⟩ ha.2 hty
      obtain ⟨h1, R', m', h2, s', he⟩ := define_all hw (Γ := Γ.declare x k.ofVar) hl (by simpa using hk)
        hc.2 hd'.2 (fun y h => by
          obtain ⟨h1, h2⟩ := hn y (List.mem_cons_of_mem _ h)
          exact ⟨h1, by rw [Ctx.declare_lookup Γ k.ofVar (by rintro rfl; exact hd'.1 h)]; exact h2⟩)
        (hvs.mono (.of_prefix (declare_prefix hdc))) s₁
      refine ⟨by simp [h1], R', m', ?_, by simpa [Ctx.declareAll, Eval.bindings, hx, Eval.pushAll]
        using s', by simpa [Ctx.declareAll, hx] using he₁.trans he⟩
      rw [List.zip_cons_cons, List.foldlM_cons, bind_apply, hhead hdc]
      exact h2

/-- The locations of the names on the left of `=`. -/
inductive Places (R : Env) : List String → List Operand → Prop where
  | nil : Places R [] []
  | blank {xs : List String} {os : List Operand} :
    Places R xs os → Places R ("_" :: xs) (.blank :: os)
  | var {x : String} {a : Nat} {t : Ty} {xs : List String} {os : List Operand} :
    x ≠ "_" → R.flatten.lookup x = some (a, t) → Places R xs os →
      Places R (x :: xs) (.place { addr := a } [] t :: os)

/-- Each name is blank or a variable of its kind. -/
inductive Targets (G : Start) (Γ : Ctx) : List String → List Kind → Prop where
  | nil : Targets G Γ [] []
  | cons {x : String} {k : Kind} {xs : List String} {ks : List Kind} :
    x = "_" ∨ Γ.flatten.lookup x = some k ∧ k.copies ∧ G.Writes x → Targets G Γ xs ks → Targets G Γ (x :: xs) (k :: ks)

theorem targets {G : Start} {Γ : Ctx} : ∀ {names : List String} {ks : List Kind}, names.length = ks.length →
    (∀ i (h : i < names.length) (h' : i < ks.length), names[i] = "_" ∨
      Γ.flatten.lookup names[i] = some ks[i] ∧ ks[i].copies ∧ G.Writes names[i]) → Targets G Γ names ks
  | [], [], _, _ => .nil
  | _ :: _, _ :: _, hl, h => .cons (h 0 (by simp) (by simp)) (targets (by simpa using hl)
      fun i h1 h2 => h (i + 1) (by simpa using h1) (by simpa using h2))
  | [], _ :: _, hl, _ => by simp at hl
  | _ :: _, [], hl, _ => by simp at hl

theorem places {Γ : Ctx} {R : Env} (s : State p b O m Γ E R) : ∀ {ls : List Expr}
    {names : List String} {ks : List Kind}, Eval.lhsNames ls = some names → Targets S.start Γ names ks →
      ∃ os, operands p (ls.length + 1) R ls m = some (.ok os, m) ∧ Places R names os
  | [], _, _, hl, _ => by
    obtain rfl := Option.some.inj hl
    exact ⟨[], rfl, .nil⟩
  | .ident sx x :: ls, _, _, hl, ht => by
    simp only [Eval.lhsNames, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hl
    obtain ⟨names, hl, rfl⟩ := hl
    cases ht with | @cons _ k _ ks hx ht =>
    obtain ⟨os, ho, hp⟩ := places s hl ht
    by_cases e : x = "_"
    · subst e
      refine ⟨_, ?_, .blank hp⟩
      have h1 : operand p (ls.length + 1) R (.ident sx "_") = pure .blank := by
        unfold operand
        simp
      rw [List.length_cons, operands, h1, pure_bind, bind_apply, ho]
      rfl
    · obtain ⟨_, _, a, t, _, hR, _, _, h1, _⟩ := s.find (hx.resolve_left e).1 (Kind.copies.ne_nil (hx.resolve_left e).2.1) sx ls.length
      refine ⟨_, ?_, .var e hR hp⟩
      rw [List.length_cons, operands, h1, pure_bind, bind_apply, ho]
      rfl

/-- Assign to the variables of `a, b = …` in both. -/
theorem assign_all {Γ : Ctx} {R : Env} {names : List String} {os : List Operand}
    (h : Places R names os) : ∀ {ks : List Kind} {vs : List Eval.Val} {ws : List TVal} {m : Store}
      {E : Eval.Env}, Targets S.start Γ names ks → Vals p O m ks vs ws → State p b O m Γ E R →
      os.length = ws.length ∧ ∃ m' E', ((os.zip ws).forM (fun (o, v) => o.assign p v) : M Unit) m =
        some (.ok (), m') ∧ Eval.setAll E (Eval.bindings names vs) = some E' ∧ State p b O m' Γ E' R := by
  induction h with
  | nil =>
    intro ks vs ws m E ht hv s
    cases ht
    cases hv
    exact ⟨rfl, m, E, rfl, rfl, s⟩
  | @blank xs os _ ih =>
    intro ks vs ws m E ht hv s
    cases ht with | cons _ ht =>
    cases hv with | cons _ _ hv =>
    obtain ⟨hl, m', E', h1, h2, s'⟩ := ih ht hv s
    refine ⟨by simp [hl], m', E', ?_, by simpa [Eval.bindings] using h2, s'⟩
    rw [List.zip_cons_cons, List.forM_eq_forM, List.forM_cons, bind_apply]
    exact h1
  | @var x a t xs os hx hR _ ih =>
    intro ks vs ws m E ht hv s
    cases ht with | cons hx' ht =>
    cases hv with | @cons _ _ v _ _ _ _ _ hk hh hv =>
    obtain ⟨hΓ, hkn, hwr⟩ := hx'.resolve_left hx
    obtain ⟨_, _, _, _, hE, _⟩ := s.find hΓ (Kind.copies.ne_nil hkn) default 0
    obtain ⟨m₁, ho, s₁, har⟩ := s.assign_arrays hΓ hkn hwr hh hk hR
    obtain ⟨hl, m', E', h1, h2, s'⟩ := ih ht (hv.mono har) s₁
    refine ⟨by simp [hl], m', E', ?_, ?_, s'⟩
    · rw [List.zip_cons_cons, List.forM_eq_forM, List.forM_cons, bind_apply]
      dsimp only
      rw [ho]
      exact h1
    · simpa [Eval.bindings, hx, Eval.setAll, hE] using h2

end tolean.Go.Run
