import tolean.Go.Proof.RunMulti
import tolean.Go.Proof.RunOwned

/-!
The two interpreters agree on calls that change package variables or a receiver.

`Spec/Eval.lean` passes the values of these variables to such a function, and the
function returns them after its results. The caller then assigns them. So
`g(…)` runs as `v₁, …, vₙ = g(…)`, and `a := g(…)` runs as `a, t₁, …, tₙ := g(…)`,
then `v₁ = t₁`, and so on, where `t₁` to `tₙ` are names that no Go code has.
`Spec/Run.lean` runs the call as it is, and the function changes the store.

A method that changes its receiver returns the struct to its caller in the same way.
For `y.f = x.m()` the caller updates `x` before it sets `y.f`. `Steady` keeps the
address in a pointer variable fixed across the call, not the contents at that address.
-/
namespace tolean.Go.Run

open tolean.Go.Syntax
open tolean.Go.Memory (Store load)

variable {p : Program} {O : Nat → Prop} {S : Sigs} {b : Base p S.start} {m m' : Store} {E : Eval.Env} {κ : List Kind}

/-! ### Assignments in `Spec/Eval.lean` -/

theorem lookup_none_of {β : Type} {E : List (String × β)} {x : String} (h : x ∉ E.map (·.1)) :
    E.lookup x = none := by
  rw [List.lookup_eq_none_iff]
  intro r hr
  refine bne_iff_ne.mpr fun e => h ?_
  rw [e]
  exact List.mem_map_of_mem hr

theorem set_append_right {x : String} {v : Eval.Val} : ∀ {T E : Eval.Env}, x ∉ T.map (·.1) →
    Eval.Env.set (T ++ E) x v = T ++ E.set x v
  | [], _, _ => rfl
  | (y, u) :: T, E, h => by
    simp only [List.map_cons, List.mem_cons, not_or] at h
    simp only [List.cons_append, Eval.Env.set, beq_eq_false_iff_ne.mpr (Ne.symm h.1)]
    rw [set_append_right h.2]
    rfl

/-- Assign each of the variables `ss`, which `E` has in the other order. -/
theorem setAll_state : ∀ {ss : Eval.Env} {T E' Z : Eval.Env}, (ss.map (·.1)).Nodup →
    E'.map (·.1) = (ss.map (·.1)).reverse → (∀ x ∈ ss.map (·.1), x ∉ T.map (·.1)) →
      Eval.setAll (T ++ (E' ++ Z)) ss = some (T ++ (ss.reverse ++ Z))
  | [], _, E', _, _, h, _ => by
    obtain rfl : E' = [] := by simpa using h
    rfl
  | (x, v) :: ss, T, E', Z, hd, h, hT => by
    simp only [List.map_cons, List.nodup_cons, List.reverse_cons] at hd h
    obtain ⟨A, B, rfl, hA, hB⟩ := List.map_eq_append_iff.mp h
    obtain ⟨⟨y, u⟩, rfl⟩ : ∃ d, B = [d] := List.length_eq_one_iff.mp (by simpa using congrArg List.length hB)
    obtain rfl : y = x := by simpa using hB
    have h1 : y ∉ T.map (·.1) := hT y (by simp)
    have h2 : y ∉ A.map (·.1) := by rw [hA]; simpa using hd.1
    have hl : (T ++ (A ++ [(y, u)] ++ Z)).lookup y = some u := by
      simp [List.lookup_append, lookup_none_of h1, lookup_none_of h2]
    rw [Eval.setAll, hl]
    have hs : Eval.Env.set (T ++ (A ++ [(y, u)] ++ Z)) y v = T ++ (A ++ (y, v) :: Z) := by
      rw [set_append_right h1, List.append_assoc, set_append_right h2]
      simp [Eval.Env.set]
    simp only [Option.bind_eq_bind, Option.bind_some, hs]
    rw [setAll_state hd.2 hA fun x hx => hT x (by simp [hx])]
    simp

theorem setAll_append_right : ∀ {bs : List (String × Eval.Val)} {T E : Eval.Env},
    (∀ x ∈ bs.map (·.1), x ∉ T.map (·.1)) →
      Eval.setAll (T ++ E) bs = (Eval.setAll E bs).map (T ++ ·)
  | [], _, _, _ => rfl
  | (x, v) :: bs, T, E, h => by
    have h1 : x ∉ T.map (·.1) := h x (by simp)
    rw [Eval.setAll, Eval.setAll, List.lookup_append, lookup_none_of h1, set_append_right h1]
    cases E.lookup x with
    | none => rfl
    | some _ => exact setAll_append_right fun y hy => h y (by simp [hy])

theorem set_comm {x y : String} (h : x ≠ y) (v w : Eval.Val) : ∀ E : Eval.Env,
    (E.set x v).set y w = (E.set y w).set x v
  | [] => rfl
  | (z, u) :: E => by
    by_cases h1 : z = x
    · subst h1
      simp [Eval.Env.set, h]
    · by_cases h2 : z = y
      · subst h2
        simp [Eval.Env.set, h1]
      · simp [Eval.Env.set, h1, h2, set_comm h v w E]

theorem setAll_set {x : String} {v : Eval.Val} : ∀ {bs : List (String × Eval.Val)} {E E' : Eval.Env},
    x ∉ bs.map (·.1) → Eval.setAll E bs = some E' →
      Eval.setAll (E.set x v) bs = some (E'.set x v) ∧ E'.lookup x = E.lookup x
  | [], _, _, _, h => by cases h; exact ⟨rfl, rfl⟩
  | (y, w) :: bs, E, E', hx, h => by
    simp only [List.map_cons, List.mem_cons, not_or] at hx
    rw [Eval.setAll] at h ⊢
    rw [lookup_set_ne (Ne.symm hx.1), set_comm hx.1]
    cases hy : E.lookup y with
    | none => simp [hy] at h
    | some _ =>
      simp only [hy, Option.bind_eq_bind, Option.bind_some] at h ⊢
      have := setAll_set (v := v) hx.2 h
      exact ⟨this.1, this.2.trans (lookup_set_ne hx.1)⟩

/-- The order of the assignments to different variables does not matter. -/
theorem setAll_swap {bs : List (String × Eval.Val)} : ∀ {as : List (String × Eval.Val)}
    {E E₁ E₂ : Eval.Env}, (∀ x ∈ as.map (·.1), x ∉ bs.map (·.1)) → Eval.setAll E bs = some E₁ →
      Eval.setAll E₁ as = some E₂ → Eval.setAll E (as ++ bs) = some E₂
  | [], _, _, _, _, h, h' => by cases h'; exact h
  | (x, v) :: as, E, E₁, E₂, hd, h, h' => by
    obtain ⟨h1, h2⟩ := setAll_set (v := v) (hd x (by simp)) h
    rw [List.cons_append, Eval.setAll]
    rw [Eval.setAll, h2] at h'
    cases hx : E.lookup x with
    | none => simp [hx] at h'
    | some _ =>
      simp only [hx, Option.bind_eq_bind, Option.bind_some] at h' ⊢
      exact setAll_swap (fun y hy => hd y (by simp [hy])) h1 h'

theorem bindings_append {xs ys : List String} {vs ws : List Eval.Val} (h : xs.length = vs.length) :
    Eval.bindings (xs ++ ys) (vs ++ ws) = Eval.bindings xs vs ++ Eval.bindings ys ws := by
  simp [Eval.bindings, List.zip_append h]

/-- The bindings of names that are not blank. -/
theorem bindings_names {ss : Eval.Env} (h : ∀ x ∈ ss.map (·.1), x ≠ "_") :
    Eval.bindings (ss.map (·.1)) (ss.map (·.2)) = ss := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    have h1 := h s.1 (by simp)
    have h2 := ih fun x hx => h x (by simp [hx])
    unfold Eval.bindings at h2 ⊢
    simp [h1, h2]

theorem bindings_blank {vs : List Eval.Val} : ∀ {n : Nat}, Eval.bindings (List.replicate n "_") vs = [] := by
  induction vs with
  | nil => intro n; simp [Eval.bindings]
  | cons v vs ih =>
    intro n
    cases n with
    | zero => rfl
    | succ n =>
      have := ih (n := n)
      simp only [Eval.bindings] at this ⊢
      simp [List.replicate_succ, this]

theorem pushAll_eq : ∀ (bs : List (String × Eval.Val)) (E : Eval.Env), Eval.pushAll bs E = bs.reverse ++ E
  | [], _ => rfl
  | b :: bs, E => by
    show Eval.pushAll bs (b :: E) = _
    rw [pushAll_eq bs]
    simp

/-! ### The variables after a call -/

theorem Vars.names {Γ : List (String × Kind)} {R : List (String × Nat × Ty)} (h : Vars p O m Γ E R) :
    E.map (·.1) = Γ.map (·.1) := by
  induction h with
  | nil _ _ hs => exact hs.names
  | cons _ _ _ _ _ _ _ ih => simp [ih]
  | hidden _ ih => simp [ih]

theorem Vars.distinct {Γ : List (String × Kind)} {R : List (String × Nat × Ty)} (h : Vars p O m Γ E R) :
    Distinct p := by
  induction h with
  | nil _ h _ => exact h
  | cons _ _ _ _ _ _ _ ih => exact ih
  | hidden _ ih => exact ih

/-- A step that changes only the values of the package variables. -/
theorem Vars.change {Γ₀ : List (String × Kind)} {E₀ : Eval.Env} (hs : Shared p O m' Γ₀ E₀)
    (hg : ∀ r ∈ p.globals, (load m' { addr := r.2.1 }).isSome) (ha : Arrays O m m') :
    ∀ {Δ : List (String × Kind)} {L : List (String × Nat × Ty)} {E : Eval.Env},
      Vars p O m (Δ ++ Γ₀) E (L ++ p.globals) → L.length = (visible Δ).length →
      (∀ r ∈ L, load m' { addr := r.2.1 } = load m { addr := r.2.1 }) →
        Vars p O m' (Δ ++ Γ₀) (E.take Δ.length ++ E₀) (L ++ p.globals)
  | [], L, E, h, hl, _ => by
    obtain rfl : L = [] := List.eq_nil_of_length_eq_zero hl
    exact .nil hg h.distinct hs
  | (x, k) :: Δ, L, E, h, hl, hm => by
    by_cases hk : k = .nil
    · subst hk
      rw [visible_hidden] at hl
      generalize he : L ++ p.globals = R' at h
      cases h with
      | nil _ _ hs =>
        obtain ⟨_, _, _, _, _, _, _, _, _, _, ht⟩ := hs.value (x := x) (k := .nil) (by simp)
        exact absurd rfl ht.ne_nil
      | cons _ _ _ _ ht => exact absurd rfl ht.ne_nil
      | hidden h =>
        subst he
        exact .hidden (Vars.change hs hg ha h hl hm)
    · rw [visible_cons hk] at hl
      cases L with
      | nil => cases hl
      | cons r L =>
        obtain ⟨v, w, a, t, E', rfl, rfl, h1, h2, hlo, hv, ht, hn, h⟩ := h.uncons hk (by simp)
        exact .cons h1 h2 (by rw [hm _ List.mem_cons_self]; exact hlo) (hv.mono ha) ht hn
          (Vars.change hs hg ha h (by simpa using hl) fun r hr => hm r (List.mem_cons_of_mem _ hr))

/-- The variables of the function come before those of the package. -/
theorem Blocks.split {G : Start} {Γ : Ctx} {R : Env} (h : Blocks p G Γ R) :
    ∃ Δ L, Γ.flatten = Δ ++ G.shared ∧ R.flatten = L ++ p.globals ∧ SameNames G Δ L ∧
      ∀ r ∈ L, ∃ d ∈ R.dropLast, r ∈ d := by
  induction h with
  | @function c d _ e => exact ⟨c, d, by simp, by simp, e, fun r hr => ⟨d, by simp, hr⟩⟩
  | @cons c d Γ R e h ih =>
    obtain ⟨Δ, L, h1, h2, h3, h4⟩ := ih
    refine ⟨c ++ Δ, d ++ L, by simp [h1], by simp [h2], ⟨by simp [visible_append, e.1, h3.1], ?_⟩, ?_⟩
    · intro r hr
      rcases List.mem_append.mp hr with hr | hr
      · exact e.2 r hr
      · exact h3.2 r hr
    · rw [h.dropLast]
      intro r hr
      rcases List.mem_append.mp hr with hr | hr
      · exact ⟨d, List.mem_cons_self, hr⟩
      · obtain ⟨d', h5, h6⟩ := h4 r hr
        exact ⟨d', List.mem_cons_of_mem _ h5, h6⟩

theorem load_isSome_kept {c : List Nat} (h : Kept c m m') {a : Nat}
    (hl : (load m { addr := a }).isSome) : (load m' { addr := a }).isSome := by
  unfold load at hl
  split at hl
  · next v hv =>
    obtain ⟨o, ho, _, hw⟩ := h _ _ hv
    obtain ⟨w, rfl⟩ := hw v rfl
    simp [load, ho, Memory.Val.get]
  · cases hl

/-- The state after a call that changes variables of the package. -/
theorem State.call {Γ : Ctx} {R : Env} (s : State p b O m Γ E R) (hw : S.Writer) {ss : Eval.Env}
    (hs : Shared p O m' S.state ss) (hk : Kept S.start.changes m m') (ha : Arrays O m m') :
    ∃ E', Eval.setAll E ss = some E' ∧ State p b O m' Γ E' R := by
  obtain ⟨hf, hG, _⟩ := hw
  obtain ⟨Δ, L, h1, h2, h3, h4⟩ := s.names.split
  have hv := s.vars
  rw [h1, h2] at hv
  have hlen : L.length = (visible Δ).length := by simpa using congrArg List.length h3.1
  have hE := hv.length
  have hold : ∀ r ∈ L, load m' { addr := r.2.1 } = load m { addr := r.2.1 } := by
    intro r hr
    obtain ⟨d, hd, hr'⟩ := h4 r hr
    have hge := (s.above d hd r hr').1
    have hlt := hv.addr r (by simp [hr])
    obtain ⟨o, ho, he, _⟩ := hk _ _ (List.getElem?_eq_getElem hlt)
    have hn : r.2.1 ∉ S.start.changes := fun hc => by have := b.bound hf _ hc; omega
    unfold load
    rw [ho, he hn, List.getElem?_eq_getElem hlt]
  have hg : ∀ r ∈ p.globals, (load m' { addr := r.2.1 }).isSome := by
    intro r hr
    have key : ∀ {Γ E R}, Vars p O m Γ E R → ∀ r ∈ p.globals, (load m { addr := r.2.1 }).isSome := by
      intro Γ E R h
      induction h with
      | nil h _ _ => exact h
      | cons _ _ _ _ _ _ _ ih => exact ih
      | hidden _ ih => exact ih
    exact load_isSome_kept hk (key hv r hr)
  have hv' := Vars.change (hG ▸ hs.reverse) hg ha hv hlen hold
  have hnames := hv.names
  refine ⟨E.take Δ.length ++ ss.reverse, ?_, by rw [h1, h2]; exact hv', s.names,
    ⟨s.base.1.trans (hk.mono fun a ha => List.mem_append_right _ (b.all hf a ha)), s.base.2.trans ha.but⟩, s.above,
    s.own.keep hk.length_le (by
      have hc := hs.reverse.copies
      rw [h1, h2, hG, owners_append _ _ _ Δ hlen, owners_append _ _ _ Δ hlen, owners_copies hc,
        owners_copies hc, owners_congr hold]) s.own.apart⟩
  have hsplit : E = E.take Δ.length ++ (E.drop Δ.length ++ []) := by simp
  have hd : (ss.map (·.1)).Nodup := hs.names ▸ hs.nodup
  have := setAll_state (T := E.take Δ.length) (E' := E.drop Δ.length) (Z := []) hd
    (by rw [List.map_drop, hnames, List.map_append, List.drop_left' (by simp), hG, hs.names,
      List.map_reverse]) fun x hx => by
        rw [List.map_take, hnames, List.map_append, List.take_left' (by simp)]
        intro hx'
        rw [hs.names] at hx
        have hsh : (S.start.shared.lookup x).isSome := by
          rw [hG, lookup_reverse hs.nodup]
          cases e : S.state.lookup x with
          | some _ => rfl
          | none =>
            obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
            rw [List.lookup_eq_none_iff] at e
            simpa using e _ hr
        obtain ⟨⟨y, k⟩, hr, rfl⟩ := List.mem_map.mp hx'
        by_cases hk : k = .nil
        · have := h3.2 _ hr hk
          simp only at this
          simp [this] at hsh
        · have hm : y ∈ L.map (·.1) := by
            rw [h3.1]
            exact List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨hr, by simp [Kind.not_hidden hk]⟩, rfl⟩
          obtain ⟨r, hL, rfl⟩ := List.mem_map.mp hm
          obtain ⟨d, hd, hr'⟩ := h4 r hL
          have := (s.above d hd r hr').2
          simp [this] at hsh
  rw [← hsplit] at this
  simpa using this

/-- Variables that only `Spec/Eval.lean` has. -/
theorem State.hide {Γ : Ctx} {R : Env} (s : State p b O m Γ E R) {t : String}
    (ht : S.start.shared.lookup t = none) (v : Eval.Val) :
    State p b O m (Γ.declare t .nil) ((t, v) :: E) R := by
  refine ⟨by rw [Ctx.declare_flatten]; exact .hidden s.vars, ?_, s.base, s.above, by
    rw [Ctx.declare_flatten]
    exact s.own.keep (Nat.le_refl _) rfl s.own.apart⟩
  have key : ∀ {c d}, SameNames S.start c d → SameNames S.start ((t, .nil) :: c) d := fun h => by
    refine ⟨by rw [visible_hidden]; exact h.1, fun r hr => ?_⟩
    rcases List.mem_cons.mp hr with rfl | hr
    · exact fun _ => ht
    · exact h.2 r hr
  cases s.names with
  | function hn e => exact .function hn (key e)
  | cons e h => exact .cons (key e) h

theorem State.hideAll {R : Env} : ∀ {bs : List (String × Eval.Val)} {Γ : Ctx} {E : Eval.Env},
    State p b O m Γ E R → (∀ x ∈ bs.map (·.1), S.start.shared.lookup x = none) →
      State p b O m (Γ.hide (bs.map (·.1))) (Eval.pushAll bs E) R
  | [], _, _, s, _ => s
  | (t, v) :: bs, _, _, s, h => State.hideAll (bs := bs) (s.hide (h t (by simp)) v) fun x hx =>
      h x (List.mem_cons_of_mem _ hx)

theorem hide_extends {R : Env} : ∀ {ts : List String} {Γ : Ctx}, Extends Γ (Γ.hide ts) R R
  | [], Γ => .refl Γ R
  | t :: ts, Γ => .trans ⟨[(t, .nil)], [], by simp [visible_hidden], by rw [Ctx.declare_flatten]; rfl, rfl⟩
      (hide_extends (ts := ts))

/-! ### The call -/

/-- Each variable of `Γ` that is a pointer points to the same struct in the stores `m` and `m'`. -/
def Steady (Γ : Ctx) (R : Env) (m m' : Store) : Prop :=
  ∀ x T fs ac r, Γ.flatten.lookup x = some (.point T fs ac) → R.flatten.lookup x = some r →
    load m' { addr := r.1 } = load m { addr := r.1 }

theorem State.steady {Γ : Ctx} {R : Env} (s : State p b O m Γ E R) (hw : S.start.fixed = false) {m₁ m₂ : Store}
    (hm : m <+: m₁) (hk : Kept S.start.changes m₁ m₂) : Steady Γ R m m₂ := by
  intro x T fs ac r hx hr
  obtain ⟨_, _, _, _, a, _, _, hr', hl, _⟩ := s.vars.find hx (by simp)
  cases hr.symm.trans hr'
  have hge : b.objects.length ≤ a := by
    rcases s.names.mem hx (by simp) hr with ⟨d, h1, h2⟩ | ⟨h1, _⟩
    · exact (s.above d h1 _ h2).1
    · obtain ⟨k', hk'⟩ := Option.isSome_iff_exists.mp h1
      obtain ⟨h2, h3, _⟩ := s.names.shared (fun d hd r hr => (s.above d hd r hr).2) hk'
      rw [hx] at h2
      cases h2
      cases h3
  have hn : a ∉ S.start.changes := fun hc => by have := b.bound hw _ hc; omega
  obtain ⟨o, ho, he, _⟩ := hk _ _ (load_var.mp (load_prefix hm hl))
  rw [hl]
  exact load_var.mpr (he hn ▸ ho)

/-- What a call does in the caller: the results are the same, and `Spec/Eval.lean` still
has to assign the variables `ss`, which have the names `V`. -/
def Called (p : Program) (O : Nat → Prop) (m : Store) {S : Sigs} (b : Base p S.start) (V : List String) (rs : List Kind) (Γ : Ctx) (E : Eval.Env) (R : Env)
    (x : Core.Res Eval.Val Eval.Val) (y : Option (Except Panic (List TVal) × Store)) : Prop :=
  match x with
  | some (.ok v) => ∃ us m' vs ss E', y = some (.ok us, m') ∧ v = Eval.tupleVal (vs ++ ss.map (·.2)) ∧
      Results p O m' rs vs us ∧ ss.map (·.1) = V ∧ (∀ r ∈ ss, Readable r.2) ∧
      Eval.setAll E ss = some E' ∧ State p b O m' Γ E' R ∧ Steady Γ R m m'
  | some (.error v) => ∃ e m', y = some (.error e, m') ∧ v = .panic e
  | none => True

theorem writer_agrees {q : Eval.Program} {f : Nat} (calls : CallsAgree p q S f) {Γ : Ctx} {R : Env}
    (s : State p b O m Γ E R) {e : Expr} {rs : List Kind}
    (h : WriterCall S (Γ.flatten.lookup ·) e rs) :
    ∃ n, Called p O m b (S.state.map (·.1)) rs Γ E R (Eval.eval q f E e) (evalMulti p n R [e] m) := by
  obtain ⟨hW, sp, s', g, args, as, as', rfl, hS, hΓ, h1, h2, hb, ht⟩ := h
  obtain ⟨hbi, hsn, hG, fn, hfn, hcall⟩ := calls.2.2.2.2.2.1 g as rs hS
  have env := s.env
  have hn := env.2.1 g
  rw [hΓ] at hn
  have hnd : (S.state.map (·.1)).Nodup ∧
      ∀ x k, S.state.lookup x = some k → S.start.shared.lookup x = some k := by
    have := hW.2.2.2.2.1
    exact ⟨this, fun x k hx => by rw [hW.2.1, lookup_reverse this]; exact hx⟩
  obtain ⟨ss, hss, hsh⟩ := env.state q hnd.1 hnd.2
  have hE : Eval.eval q f E (.call sp (.ident s' g) args false) =
      (Eval.evalList q f E args).andThen fun vs => applyFunc q f g (ss.map (·.2) ++ vs) := by
    eval_left
    simp only [hn.1, hbi, Option.isSome_none, Bool.false_eq_true, if_false]
    exact callFunc_eq q f E g args (by rw [hsn]; exact hss)
  rw [hE]
  obtain ⟨n₁, h⟩ := Runs.multi (R := R) (args_agree env h1 h2
    (fun i h h' _ env => eval_agrees calls (hb i h h') env) ht)
  refine run_shift (y := fun n => evalMulti p n R args >>= fun ws => invoke p n fn ws false) ?_ 2
    fun n => evalMulti_call n R sp s' args (hn.2.trans hG) hfn
  rcases hx : Eval.evalList q f E args with _ | e | vs <;> rw [hx] at h
  · exact ⟨0, trivial⟩
  · obtain ⟨e, m', h, hp⟩ := h
    exact run_error ⟨n₁, h⟩ ⟨e, m', rfl, hp⟩
  · obtain ⟨ws, m₁, h, hv, hm⟩ := h
    have s₁ := s.grow hm
    obtain ⟨n₂, hc⟩ := hcall ss vs ws m₁ O (env.1.1.grow hm) (env.1.2.grow hm.length_le) (hsh hm) hv
    refine run_step ?_ (Le.of_succ fun n => (grows p n).evalMulti R args)
      (fun ws _ _ le => Le.of_succ (fun n => (grows p n).invoke fn ws false) le) ⟨n₁, h⟩ ⟨n₂, ?_⟩
    · intro r r' h h'
      cases r with
      | some q => rw [h q rfl]; exact h'
      | none =>
        unfold Called at h' ⊢
        split at h' <;> simp at h' ⊢
    · simp only [Core.Res.andThen]
      rcases hy : applyFunc q f g (ss.map (·.2) ++ vs) with _ | e | v <;> rw [hy] at hc
      · trivial
      · exact hc
      · obtain ⟨us, m₂, vs', ss', h, rfl, hr, hs, hk, ha⟩ := hc
        obtain ⟨E', h3, s₂⟩ := s₁.call hW hs hk ha
        exact ⟨us, m₂, vs', ss', E', h, rfl, hr, hs.names, hs.readable, h3, s₂, s.steady hW.1 hm hk⟩

/-- The struct of the variable `x`, at `c`, while a method changes it. The method can treat
the addresses `O'` as those of variables. -/
theorem State.lend {Γ : Ctx} {R : Env} (s : State p b O m Γ E R) {x T : String} {fs : List (String × Kind)}
    (h : S.Lendable (Γ.flatten.lookup ·) x T fs) :
    ∃ (xs : List (String × Eval.Val)) (c : Nat) (O' : Nat → Prop) (r : Nat × Ty), E.lookup x = some (.strct xs) ∧
      R.find x = some r ∧ O' c ∧ (∀ d, O d → O' d) ∧
      (∀ {n s₁ s₂ s₃ g args fn}, errorCall p R (.ident s₃ x) g args = none → p.methods.lookup (T, g) = some (true, fn) →
        evalMulti p (n + 3) R [.call s₁ (.selector s₂ (.ident s₃ x) g) args false] m =
          (evalMulti p (n + 1) R args >>= fun ws =>
            invoke p (n + 1) fn ((.ptr (some { addr := c }), .ptr (.named T)) :: ws) false) m) ∧
      ∀ {m₁}, m <+: m₁ → (∀ d es, m₁[d]? = some (.var (.array es)) → O' d → O d) ∧ S.start.Fits O' m₁ ∧
        Lent p O' m₁ T fs c xs ∧ ∀ {m₂ xs'}, Lent p O' m₂ T fs c xs' → m₁.length ≤ m₂.length →
          (∀ a o, m₁[a]? = some o → a ≠ c → m₂[a]? = some o) → State p b O m₂ Γ (E.set x (.strct xs')) R := by
  rcases h with ⟨ac, hx, hac⟩ | ⟨hx, hsh⟩
  · obtain ⟨xs, ws, ts, a, c, hE, hR, hl, _, hu, hc, hf, hO, _⟩ := s.pointed hx
    refine ⟨xs, c, O, _, hE, (find_eq R x).trans hR, hO, fun _ h => h, fun {n _ _ s₃ _ _ _} h1 h2 => ?_, fun hm => ?_⟩
    · obtain ⟨_, _, a', t', _, hR', _, _, ho, _⟩ := s.find hx (by simp) s₃ n
      obtain ⟨rfl, rfl⟩ : a = a' ∧ .ptr (.named T) = t' := by simpa [hR] using hR'
      rw [evalMulti]
      simp only [stripParens]
      exact call_pointer h1 h2 (by rw [ho]; rfl) hl
    · have env := s.env
      refine ⟨fun _ _ _ h => h, env.1.2.grow hm.length_le, ⟨ws, ts, hu, ?_, hf.any _⟩,
        fun ⟨ws', ts', hu', hc', hf'⟩ hlen same => (s.grow hm).point hx hac hR (load_prefix hm hl) hlen same hu' hc' hf'⟩
      obtain ⟨l, rfl⟩ := hm
      rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hc).1, hc]
  · obtain ⟨_, _, v, w, c, t, hE, hR, hl, hh, ht⟩ := s.vars.find hx (by simp)
    cases hh with | @strct _ _ xs ws ts _ hT hu hf =>
    subst hT
    have hc := load_var.mp hl
    have hlow : S.start.store.length ≤ c := by
      rcases s.names.mem hx (by simp) hR with ⟨d, h1, h2⟩ | ⟨h1, _⟩
      · exact Nat.le_trans (Kept.length_le b.start) (s.above d h1 _ h2).1
      · simp [hsh] at h1
    have hu : under p (.named T) = some (.strct ts) := hu
    refine ⟨xs, c, fun d => O d ∨ d = c, _, hE, (find_eq R x).trans hR, .inr rfl, fun _ h => .inl h,
      fun {n _ _ s₃ _ _ _} h1 h2 => ?_, fun {m₁} hm => ?_⟩
    · obtain ⟨_, _, a', t', _, hR', _, _, ho, _⟩ := s.find hx (by simp) s₃ n
      obtain ⟨rfl, rfl⟩ : c = a' ∧ .named T = t' := by simpa [hR] using hR'
      rw [evalMulti]
      simp only [stripParens]
      exact call_address h1 h2 (by rw [ho]; rfl)
    · have env := s.env
      have hc₁ := load_var.mp (load_prefix hm hl)
      refine ⟨fun d es hd h => h.resolve_right (by rintro rfl; rw [hc₁] at hd; cases hd), fun d hd => ?_,
        ⟨ws, ts, hu, hc₁, hf.any _⟩, fun ⟨ws', ts', hu', hc', hf'⟩ hlen same => ?_⟩
      · rcases hd with hd | rfl
        · exact env.1.2.grow hm.length_le d hd
        · exact ⟨hlow, (List.getElem?_eq_some_iff.mp hc₁).1⟩
      · obtain ⟨m₃, h1, s'⟩ := (s.grow hm).assign hx (by simp) (.inr hsh)
          (Has.strct (O := O) (m := _) rfl hu' (hf'.any _)) (.inl rfl) hR
        have he : m₃ = m₁.set c (.var (.strct ws')) := by
          have h2 := h1.symm
          simp [Operand.assign, Operand.locate, partOf, Part.steps, ofRes, writes, ofOption, bind_apply, assignable,
            hu, Memory.store, hc₁, Memory.Val.put] at h2
          change some (Except.ok (), m₃) = some (Except.ok (), _) at h2
          simpa using h2
        refine s'.grow (List.prefix_iff_getElem?.mpr fun i hi => ?_)
        subst he
        simp only [List.length_set] at hi
        rw [List.getElem_set]
        split
        · next e => exact e ▸ hc'
        · next e => exact same i _ (List.getElem?_eq_getElem hi) (Ne.symm e)

theorem lender_agrees {q : Eval.Program} {f : Nat} (calls : CallsAgree p q S f) {Γ : Ctx} {R : Env}
    (s : State p b O m Γ E R) {e : Expr} {x : String} {rs : List Kind}
    (h : LenderCall S (Γ.flatten.lookup ·) e x rs) :
    ∃ n, Called p O m b [x] rs Γ E R (Eval.eval q f E e) (evalMulti p n R [e] m) := by
  obtain ⟨sp, s', s'', g, T, args, fs, as, as', rfl, hS, hC, hx, _, h1, h2, hb, ht⟩ := h
  obtain ⟨hq, hw, hs, hcop, fn, hfn, hcall⟩ := calls.2.2.2.2.2.2.1.2.1 T g fs as rs hS
  have env := s.env
  obtain ⟨ss, hss, hsh⟩ := env.passed hC hs
  obtain ⟨xs, c, O', _, hE, hfind, hO, hsub, hrun, hlend⟩ := s.lend hx
  have hn : Eval.pkgCall q E (.ident s'' x) g args = none := by simp [Eval.pkgCall, hE]
  have hn' : errorCall p R (.ident s'' x) g args = none := by simp [errorCall, hfind]
  have hev : Eval.eval q f E (.call sp (.selector s' (.ident s'' x) g) args false) =
      (Eval.evalList q f E args).andThen fun vs =>
        applyFunc q f (Eval.methodName T g) (ss.map (·.2) ++ .strct xs :: vs) := by
    eval_left
    simp only [hn, hq, hw, Bool.false_eq_true, if_false]
    rw [callFunc_eq q f E _ _ hss, Eval.evalList]
    eval_left
    simp only [Eval.evalIdent, hE]
    rcases Eval.evalList q f E args with _ | _ | vs <;> rfl
  rw [hev]
  obtain ⟨n₁, h⟩ := Runs.multi (R := R) (args_agree env h1 h2
    (fun i h h' _ env => eval_agrees calls (hb i h h') env) ht)
  have fin : ∀ {n y}, Called p O m b [x] rs Γ E R y ((evalMulti p (n + 1) R args >>= fun ws =>
      invoke p (n + 1) fn ((.ptr (some { addr := c }), .ptr (.named T)) :: ws) false) m) →
      ∃ n, Called p O m b [x] rs Γ E R y
        (evalMulti p n R [.call sp (.selector s' (.ident s'' x) g) args false] m) :=
    fun {n y} h => ⟨n + 3, by rw [hrun hn' hfn]; exact h⟩
  rcases hx' : Eval.evalList q f E args with _ | e | vs <;> rw [hx'] at h
  · exact ⟨0, trivial⟩
  · obtain ⟨e, m', h, hp⟩ := h
    have h := Le.of_succ (fun n => (grows p n).evalMulti R args) (Nat.le_succ n₁) _ _ h
    exact fin (n := n₁) ⟨e, m', by rw [bind_apply, h], hp⟩
  · obtain ⟨ws, m₁, h, hv, hm⟩ := h
    obtain ⟨hback, hfits, hlent, hend⟩ := hlend hm
    obtain ⟨n₂, hc'⟩ := hcall ss xs vs ws m₁ O' c (env.1.1.grow hm) hfits ((hsh hm).widen hsub hback) hO hlent
      (hv.widen hsub hback)
    have h := Le.of_succ (fun n => (grows p n).evalMulti R args)
      (show n₁ ≤ max n₁ n₂ + 1 by omega) _ _ h
    have grow : ∀ {r}, invoke p n₂ fn ((.ptr (some { addr := c }), .ptr (.named T)) :: ws) false m₁ = some r →
        invoke p (max n₁ n₂ + 1) fn ((.ptr (some { addr := c }), .ptr (.named T)) :: ws) false m₁ = some r :=
      fun {r} h => Le.of_succ (fun n => (grows p n).invoke fn _ false) (show n₂ ≤ max n₁ n₂ + 1 by omega) _ _ h
    refine fin (n := max n₁ n₂) ?_
    rw [bind_apply, h]
    simp only [Core.Res.andThen]
    rcases hy : applyFunc q f (Eval.methodName T g) (ss.map (·.2) ++ .strct xs :: vs) with _ | e | v <;> rw [hy] at hc'
    · trivial
    · obtain ⟨e, m', h, hp⟩ := hc'
      exact ⟨e, m', grow h, hp⟩
    · obtain ⟨us, m₂, vs', xs', h, rfl, hr, hlent', hlen, same⟩ := hc'
      have hread : Readable (.strct xs') := by
        obtain ⟨_, _, _, _, hf⟩ := hlent'
        exact .strct hf.readable
      exact ⟨us, m₂, vs', [(x, .strct xs')], E.set x (.strct xs'), grow h, rfl, hr.fewer hcop hsub, rfl,
        by simpa using hread, by simp [Eval.setAll, hE], hend hlent' hlen same,
        fun y T' fs' ac r hy hr => by
          obtain ⟨_, _, _, _, _, _, hr', hl, _⟩ := s.pointed hy
          cases hr.symm.trans hr'
          have hl₁ := load_var.mp (load_prefix hm hl)
          obtain ⟨_, _, _, hc, _⟩ := hlent
          rw [hl]
          exact load_var.mpr (same _ _ hl₁ fun e => by rw [← e] at hc; rw [hl₁] at hc; cases hc)⟩

theorem ChangingCall.nodup {K : String → Option Kind} {e : Expr} {V : List String} {rs : List Kind}
    (h : ChangingCall S K e V rs) : V.Nodup := by
  cases h with
  | writer h => exact h.1.2.2.2.2.1
  | lender => simp

theorem changing_agrees {q : Eval.Program} {f : Nat} (calls : CallsAgree p q S f) {Γ : Ctx} {R : Env}
    (s : State p b O m Γ E R) {e : Expr} {V : List String} {rs : List Kind}
    (h : ChangingCall S (Γ.flatten.lookup ·) e V rs) :
    ∃ n, Called p O m b V rs Γ E R (Eval.eval q f E e) (evalMulti p n R [e] m) := by
  cases h with
  | writer h => exact writer_agrees calls s h
  | lender h => exact lender_agrees calls s h

/-! ### The returns of a function that assigns package variables -/

/-- A `return` with values returns or panics. -/
theorem ret_cases (q : Eval.Program) (f : Nat) (sp : Span) {es : List Expr} (h0 : es ≠ [])
    {o : Eval.Outcome} (h : Eval.execStmt q f E (.ret sp es) = some o) :
    (∃ v, o = .ret v) ∨ ∃ v, o = .panic v := by
  match es, h0 with
  | [e], _ =>
    rw [Eval.execStmt] at h
    generalize Eval.eval q f E e = r at h
    rcases r with _ | v | v
    · cases h
    · exact .inr ⟨v, (Option.some.inj h).symm⟩
    · exact .inl ⟨v, (Option.some.inj h).symm⟩
  | e₁ :: e₂ :: es, _ =>
    rw [Eval.execStmt] at h
    generalize Eval.evalList q f E (e₁ :: e₂ :: es) = r at h
    rcases r with _ | v | vs
    · cases h
    · exact .inr ⟨v, (Option.some.inj h).symm⟩
    · exact .inl ⟨_, (Option.some.inj h).symm⟩

/-- `return es` with the variables `xs` after `es`. -/
theorem eval_ret_state (q : Eval.Program) (f : Nat) (sp s : Span) {xs : List String}
    {ws : List Eval.Val} (h0 : xs ≠ []) (h : Eval.evalIdents q E xs = some (.ok ws)) (es : List Expr) :
    Eval.execStmt q f E (.ret sp (es ++ xs.map (.ident s))) =
      Eval.withValues (Eval.evalList q f E es) fun vs => some (.ret (Eval.tupleVal (vs ++ ws))) := by
  have hcat := evalList_state q f E s h es
  have hw : ∀ x : Core.Res Eval.Val (List Eval.Val),
      Eval.withValues (x.andThen fun vs => some (.ok (vs ++ ws))) (fun vs =>
        some (.ret (Eval.tupleVal vs))) = Eval.withValues x fun vs =>
          some (.ret (Eval.tupleVal (vs ++ ws))) := by
    rintro (_ | _ | _) <;> rfl
  rw [← hw, ← hcat]
  have hne : es ++ xs.map (.ident s) ≠ [] := by simp [h0]
  generalize es ++ xs.map (.ident s) = as at hne
  match as, hne with
  | [e], _ =>
    rw [Eval.execStmt, Eval.evalList, Eval.evalList]
    rcases Eval.eval q f E e with _ | _ | _ <;> rfl
  | e₁ :: e₂ :: es, _ => rw [Eval.execStmt]

/-! ### Statements with a call -/

theorem exec_append (q : Eval.Program) (f : Nat) : ∀ (as bs : List Stmt) (E : Eval.Env),
    Eval.exec q f E (as ++ bs) = match Eval.exec q f E as with
      | some (.normal E') => Eval.exec q f E' bs
      | x => x
  | [], bs, E => by rw [Eval.exec.eq_def q f E []]; rfl
  | a :: as, bs, E => by
    rw [List.cons_append, Eval.exec, Eval.exec]
    rcases Eval.execStmt q f E a with _ | ⟨E' | _ | _ | _ | _⟩ <;> try rfl
    exact exec_append q f as bs E'

/-- The values that the caller gets from a call. -/
theorem assignValues_call {q : Eval.Program} {f : Nat} {e : Expr} {us : List Eval.Val}
    (h : Eval.eval q f E e = some (.ok (Eval.tupleVal us))) (h0 : us ≠ []) :
    Eval.assignValues q f E us.length [e] = some (.ok us) := by
  rw [Eval.assignValues, h]
  simp only [Core.Res.andThen, untuple_tupleVal h0]
  rfl

theorem Shared.blank {ss : Eval.Env} (h : Shared p O m S.state ss) : ∀ x ∈ ss.map (·.1), x ≠ "_" := by
  intro x hx
  rw [h.names] at hx
  cases e : S.state.lookup x with
  | some k => exact (h.value e).1
  | none =>
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
    rw [List.lookup_eq_none_iff] at e
    simpa using e _ hr

theorem exec_callDefine (n : Nat) (R : Env) (sp : Span) (ls : List Expr) (s : Span) (g : Expr)
    (args : List Expr) : exec p (n + 1) R (.assign sp ":=" ls [.call s g args false]) =
      evalMulti p n R [.call s g args false] >>= assignAll p R ":=" ls [] := by
  match ls with
  | [l₁, l₂] => rw [exec]; simp [stripParens]
  | [] | [_] | _ :: _ :: _ :: _ => rw [exec] <;> simp

theorem exec_callAssign (n : Nat) (R : Env) (sp : Span) (ls : List Expr) (s : Span) (g : Expr)
    (args : List Expr) : exec p (n + 1) R (.assign sp "=" ls [.call s g args false]) =
      operands p n R ls >>= fun os => evalMulti p n R [.call s g args false] >>=
        assignAll p R "=" ls os := by
  match ls with
  | [l₁, l₂] => rw [exec]; simp [stripParens]
  | [] | [_] | _ :: _ :: _ :: _ => rw [exec] <;> simp

theorem exec_callExpr (n : Nat) (R : Env) (sp s : Span) (g : Expr) (args : List Expr) :
    exec p (n + 0) R (.expr sp (.call s g args false)) =
      evalMulti p n R [.call s g args false] >>= fun _ => pure (.normal, R) := by
  cases n with
  | zero => rfl
  | succ n =>
    rw [Nat.add_zero, exec, evalMulti]
    simp only [stripParens]

/-- Use what a call does. -/
theorem Called.ends {q : Eval.Program} {f : Nat} {Γ Γ' : Ctx} {R : Env} {e : Expr} {rs : List Kind}
    {xs V : List String} {z : Option Eval.Outcome} {F : List Eval.Val → Option Eval.Outcome}
    {g : Nat → List TVal → M (Flow × Env)} (h : ∃ n, Called p O m b V rs Γ E R (Eval.eval q f E e) (evalMulti p n R [e] m))
    (hx : xs ≠ []) (hl : xs.length = rs.length + V.length)
    (hz : z = Eval.withValues (Eval.assignValues q f E xs.length [e]) F) (hg : ∀ w, Mono (g · w))
    (hf : ∀ us m' vs ss E', Results p O m' rs vs us → ss.map (·.1) = V →
      (∀ r ∈ ss, Readable r.2) → Eval.setAll E ss = some E' →
      State p b O m' Γ E' R → Steady Γ R m m' → ∃ n, Ends p b κ Γ Γ' R (F (vs ++ ss.map (·.2))) (g n us m')) :
    ∃ n, Ends p b κ Γ Γ' R z ((evalMulti p n R [e] >>= g n) m) := by
  subst hz
  obtain ⟨n, h⟩ := h
  rcases he : Eval.eval q f E e with _ | v | v <;> rw [he] at h
  · exact ⟨0, by rw [Eval.assignValues, he]; trivial⟩
  · obtain ⟨e', m', h, hp⟩ := h
    refine run_error ⟨n, h⟩ ?_
    rw [Eval.assignValues, he]
    exact ⟨e', m', rfl, hp⟩
  · obtain ⟨us, m', vs, ss, E', h, rfl, hr, hs, hread, h1, h2, h3⟩ := h
    have hlen : (vs ++ ss.map (·.2)).length = xs.length := by
      have := congrArg List.length hs
      simp only [List.length_map] at this
      simp [hr.length, this, hl]
    rw [← hlen, assignValues_call he (by
      intro e0
      rw [e0] at hlen
      exact hx (List.eq_nil_of_length_eq_zero hlen.symm))]
    exact run_step Ends.stable (Le.of_succ fun n => (grows p n).evalMulti R _) hg ⟨n, h⟩
      (hf us m' vs ss E' hr hs hread h1 h2 h3)

/-- The statement `g(…)`. -/
theorem expr_writer {q : Eval.Program} {f : Nat} (calls : CallsAgree p q S f) {Γ : Ctx} {R : Env}
    (s : State p b O m Γ E R) {e : Expr} {rs : List Kind} {V : List String} (h : ChangingCall S (Γ.flatten.lookup ·) e V rs)
    (sp s₁ : Span) :
    ∃ n, Ends p b κ Γ Γ R (Eval.execStmt q f E (.assign sp "=" ((List.replicate rs.length "_").map
      (.ident s₁) ++ V.map (.ident s₁)) [e])) (exec p n R (.expr sp e) m) := by
  have hc := changing_agrees calls s h
  have hne := h.nonempty
  have hbl := h.blank
  obtain ⟨s₂, g, args, rfl⟩ := h.is_call
  refine run_shift ?_ 0 fun n => exec_callExpr n R sp s₂ g args
  have hlhs := lhsNames_append (lhsNames_idents s₁ (List.replicate rs.length "_"))
    (lhsNames_idents s₁ V)
  refine Called.ends hc (xs := List.replicate rs.length "_" ++ V) (by simp [hne])
    (by simp) (eval_assignCall q f E sp _ hlhs (by simp [hne]) fun h1 x hx => ?_)
    (fun _ => fun _ => .refl _) fun us m' vs ss E' hr hs _ h1 h2 _ => ?_
  · have hp := List.length_pos_iff.mpr hne
    simp only [List.length_append, List.length_replicate] at h1
    have : rs.length = 0 := by omega
    simp only [this, List.replicate_zero, List.nil_append] at hx
    exact hbl x hx
  · refine ⟨0, ?_⟩
    rw [bindings_append (by simp [hr.length]), bindings_blank, List.nil_append, ← hs,
      bindings_names (hs ▸ hbl), h1]
    exact ⟨R, m', rfl, ⟨_, h2⟩, .refl _ _⟩

/-- `a, b = g(…)`. -/
theorem assign_writer {q : Eval.Program} {f : Nat} (calls : CallsAgree p q S f) {Γ : Ctx} {R : Env}
    (s : State p b O m Γ E R) {ls : List Expr} {e : Expr} {names : List String} {ks ks' : List Kind}
    (hl : Eval.lhsNames ls = some names) (h0 : names ≠ []) (hk : names.length = ks.length)
    (ht : Targets S.start Γ names ks) {V : List String} (hd : ∀ x ∈ names, x ∉ V)
    (h : ChangingCall S (Γ.flatten.lookup ·) e V ks') (hT : TakesAll ks ks') (sp s₁ : Span) :
    ∃ n, Ends p b κ Γ Γ R (Eval.execStmt q f E (.assign sp "=" (ls ++ V.map
      (.ident s₁)) [e])) (exec p n R (.assign sp "=" ls [e]) m) := by
  have hc := changing_agrees calls s h
  have hne := h.nonempty
  have hbl := h.blank
  obtain ⟨s₂, g, args, rfl⟩ := h.is_call
  obtain ⟨os, ho, hp⟩ := places s hl ht
  refine run_shift ?_ 1 fun n => exec_callAssign n R sp ls s₂ g args
  refine run_step Ends.stable (Le.of_succ fun n => (grows p n).operands R _)
    (fun _ _ _ le => .bind (Le.of_succ (fun n => (grows p n).evalMulti R _) le) fun _ => .refl _) ⟨_, ho⟩ ?_
  have hpos := List.length_pos_iff.mpr h0
  have hpos' := List.length_pos_iff.mpr hne
  have h2 : 2 ≤ (names ++ V).length := by rw [List.length_append]; omega
  refine Called.ends hc (xs := names ++ V) (by simp [hne])
    (by simp [hk, hT.1]) (eval_assignAll q f E sp _ (lhsNames_append hl (lhsNames_idents s₁ _)) h2)
    (fun _ => fun _ => .refl _) fun us m' vs ss E' hr hs _ h1 h2 _ => ?_
  obtain ⟨hlen, m₂, E₂, h3, h4, s'⟩ := assign_all hp ht (hr.take hT.1 hT.2) h2
  refine ⟨0, ?_⟩
  rw [bindings_append (by rw [hr.length, hk, hT.1]), ← hs, bindings_names (hs ▸ hbl),
    setAll_swap (fun x hx => ?_) h1 h4]
  · refine ⟨R, m₂, ?_, ⟨_, s'⟩, .refl _ _⟩
    have hop : ("=" == ":=") = false := by decide
    simp only [assignAll, hop, hlen, bne_self_eq_false, Bool.false_eq_true, if_false, pure_bind]
    rw [bind_apply, h3]
    rfl
  · obtain ⟨r, hr', rfl⟩ := List.mem_map.mp hx
    rw [hs]
    exact hd _ (List.of_mem_zip (List.mem_filter.mp hr').1).1

/-- Assign the variables `ss` from the names `ts`, which have their values. -/
theorem exec_backs (q : Eval.Program) (f : Nat) (s : Span) : ∀ {ss : Eval.Env} {ts : List String}
    {E E' : Eval.Env}, (∀ r ∈ ss, Readable r.2) → ts.length = ss.length → (∀ t ∈ ts, t ∉ ss.map (·.1)) →
      (∀ r ∈ ts.zip (ss.map (·.2)), E.lookup r.1 = some r.2) → Eval.setAll E ss = some E' →
        Eval.exec q f E (backs s (ss.map (·.1)) ts) = some (.normal E')
  | [], [], E, E', _, _, _, _, h => by
    cases h
    simp only [List.map_nil, backs]
    rw [Eval.exec]
  | (x, v) :: ss, t :: ts, E, E', hread, hl, hn, hv, h => by
    rw [List.map_cons, backs, Eval.exec, Eval.execStmt]
    simp only [Eval.AssignKind.ofString?]
    eval_left
    have h1 : E.lookup t = some v := hv (t, v) (by simp)
    rw [Eval.setAll] at h
    cases hx : E.lookup x with
    | none => simp [hx] at h
    | some u =>
      simp only [hx, Option.bind_eq_bind, Option.bind_some] at h
      simp only [(hread _ List.mem_cons_self).evalIdent q h1, Eval.withValue, Option.bind_eq_bind,
        Option.bind_some, Option.pure_def]
      refine exec_backs q f s (fun r hr => hread r (List.mem_cons_of_mem _ hr))
        (by simpa using hl) (fun t' ht hm => hn t' (by simp [ht]) (by simp [hm]))
        (fun r hr => ?_) h
      rw [lookup_set_ne]
      · exact hv r (by simp only [List.map_cons, List.zip_cons_cons]; exact List.mem_cons_of_mem _ hr)
      · rintro e
        exact hn r.1 (List.mem_cons_of_mem _ (List.of_mem_zip hr).1) (by simp [e])

/-- `a, b := g(…)` in `Spec/Eval.lean`, after the call. -/
theorem define_backs (q : Eval.Program) (f : Nat) (s : Span) {names ts : List String} {vs : List Eval.Val}
    {ss : Eval.Env} {E' : Eval.Env} {V : List String} (hs : ss.map (·.1) = V) (hread : ∀ r ∈ ss, Readable r.2)
    (hh : S.Hides V names ts)
    (hl : names.length = vs.length) (h : Eval.setAll E ss = some E') :
    Eval.exec q f (Eval.pushAll (Eval.bindings (names ++ ts) (vs ++ ss.map (·.2))) E)
      (backs s V ts) =
        some (.normal (Eval.pushAll (ts.zip (ss.map (·.2))) (Eval.pushAll (Eval.bindings names vs) E'))) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hh
  have hlen : ts.length = ss.length := by
    have := congrArg List.length hs
    simp only [List.length_map] at this
    omega
  have hz : Eval.bindings ts (ss.map (·.2)) = ts.zip (ss.map (·.2)) := by
    refine List.filter_eq_self.mpr fun r hr => bne_iff_ne.mpr fun e => h3 ?_
    rw [← e]
    exact (List.of_mem_zip hr).1
  have hfst : (ts.zip (ss.map (·.2))).map (·.1) = ts := List.map_fst_zip (by simp [hlen])
  rw [bindings_append hl, hz, ← hs]
  refine exec_backs q f s hread hlen (fun t ht => hs ▸ (h4 t ht).2.1) (fun r hr => ?_) ?_
  · rw [pushAll_eq, List.reverse_append, List.append_assoc, List.lookup_append,
      lookup_reverse (by rw [hfst]; exact h2), lookup_mem (by rw [hfst]; exact h2) hr]
    rfl
  · have : ∀ x ∈ ss.map (·.1), x ∉ ((Eval.bindings names vs ++ ts.zip (ss.map (·.2))).reverse).map (·.1) := by
      intro x hx hm
      rw [hs] at hx
      simp only [List.map_reverse, List.mem_reverse, List.map_append, List.mem_append, hfst] at hm
      rcases hm with hm | hm
      · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hm
        exact h5 _ (List.of_mem_zip (List.mem_filter.mp hr).1).1 hx
      · exact (h4 x hm).2.1 hx
    rw [pushAll_eq, setAll_append_right this, h, pushAll_eq, pushAll_eq]
    simp

/-- `a, b := g(…)`. -/
theorem define_writer (hw : p.impl.width = 64) {q : Eval.Program} {f : Nat} (calls : CallsAgree p q S f)
    {Γ : Ctx} {R : Env} (s : State p b O m Γ E R) {ls : List Expr} {e : Expr} {names ts : List String}
    {ks : List Kind} (hl : Eval.lhsNames ls = some names) (h0 : names ≠ []) (hk : names.length = ks.length)
    (hc : (∀ k ∈ ks, k.copies)) (hd : (names.filter (· ≠ "_")).Nodup)
    (hn : ∀ x ∈ names, x ≠ "" ∧ Γ.flatten.lookup x = none) {V : List String} (hh : S.Hides V names ts)
    (h : ChangingCall S (Γ.flatten.lookup ·) e V ks) (sp s₁ : Span) :
    ∃ n, Ends p b κ Γ ((Γ.declareAll names ks).hide ts) R
      (Eval.exec q f E (.assign sp ":=" (ls ++ ts.map (.ident s₁)) [e] :: backs s₁ V ts))
      (exec p n R (.assign sp ":=" ls [e]) m) := by
  have hshared : ∀ t ∈ ts, S.start.shared.lookup t = none := fun t ht => (hh.2.2.2.1 t ht).2.2
  have hcall := changing_agrees calls s h
  have hne := h.nonempty
  obtain ⟨s₂, g, args, rfl⟩ := h.is_call
  refine run_shift ?_ 1 fun n => exec_callDefine n R sp ls s₂ g args
  have hpos := List.length_pos_iff.mpr h0
  have hpos' := List.length_pos_iff.mpr hne
  have h2 : 2 ≤ (names ++ ts).length := by
    rw [List.length_append, hh.1]
    omega
  refine Called.ends hcall (xs := names ++ ts) (F := fun vs =>
      if (names ++ ts).any (fun x => x != "_" && (E.lookup x).isSome) then none
      else Eval.exec q f (Eval.pushAll (Eval.bindings (names ++ ts) vs) E) (backs s₁ V ts))
    (by simp [h0]) (by simp [hk, hh.1]) ?_ (fun _ => fun _ => .refl _)
    fun us m' vs ss E' hr hs hread h1 h2 _ => ?_
  · rw [Eval.exec, eval_defineAll q f E sp _ (lhsNames_append hl (lhsNames_idents s₁ _)) h2]
    rcases Eval.assignValues q f E _ _ with _ | _ | vs
    · rfl
    · rfl
    · simp only [Eval.withValues]
      split <;> rfl
  · dsimp only
    split
    · exact ⟨0, trivial⟩
    · rw [define_backs q f s₁ hs hread hh (by rw [hr.length, hk]) h1]
      obtain ⟨h3, R', m₂, h4, s', he⟩ := define_all hw hl hk hc hd hn hr h2
      have hlen : ts.length = (ss.map (·.2)).length := by
        have := congrArg List.length hs
        simp only [List.length_map] at this ⊢
        rw [hh.1, this]
      have hfst : (ts.zip (ss.map (·.2))).map (·.1) = ts := List.map_fst_zip (by omega)
      have s'' := s'.hideAll (bs := ts.zip (ss.map (·.2))) (by rw [hfst]; exact hshared)
      rw [hfst] at s''
      refine ⟨0, R', m₂, ?_, ⟨_, s''⟩, he.trans hide_extends⟩
      have h4 : List.foldlM (defineOne p) R (ls.zip us) m' = _ := h4
      simp only [assignAll, beq_self_eq_true, if_true, h3, bne_self_eq_false, Bool.false_eq_true,
        if_false, pure_bind]
      rw [bind_apply]
      erw [h4]
      rfl

/-- The code before the rest of the block ends normally or panics. -/
theorem define_ends (q : Eval.Program) (f : Nat) (sp s : Span) {ls : List Expr} {names : List String}
    (e : Expr) (hl : Eval.lhsNames ls = some names) (h2 : 2 ≤ names.length) (xs ts : List String)
    {o : Eval.Outcome} (h : Eval.exec q f E (.assign sp ":=" ls [e] :: backs s xs ts) = some o) :
    (∃ E', o = .normal E') ∨ ∃ v, o = .panic v := by
  have rest : ∀ {xs ts : List String} {E : Eval.Env}, Eval.exec q f E (backs s xs ts) = some o →
      (∃ E', o = .normal E') ∨ ∃ v, o = .panic v := by
    intro xs
    induction xs with
    | nil =>
      intro ts E h
      simp only [backs] at h
      rw [Eval.exec] at h
      exact .inl ⟨_, (Option.some.inj h).symm⟩
    | cons x xs ih =>
      intro ts E h
      cases ts with
      | nil =>
        simp only [backs] at h
        rw [Eval.exec] at h
        exact .inl ⟨_, (Option.some.inj h).symm⟩
      | cons t ts =>
        rw [backs, Eval.exec, Eval.execStmt] at h
        simp only [Eval.AssignKind.ofString?] at h
        generalize Eval.eval q f E (.ident s t) = r at h
        rcases r with _ | v | v
        · simp [Eval.withValue] at h
        · simp only [Eval.withValue, Option.bind_eq_bind, Option.bind_some, Option.some.injEq] at h
          exact .inr ⟨v, h.symm⟩
        · cases hx : E.lookup x with
          | none => simp [Eval.withValue, hx] at h
          | some _ =>
            simp only [Eval.withValue, hx, Option.bind_eq_bind, Option.bind_some, Option.pure_def] at h
            exact ih h
  rw [Eval.exec, eval_defineAll q f E sp _ hl h2] at h
  generalize Eval.assignValues q f E names.length [e] = r at h
  rcases r with _ | v | vs
  · simp [Eval.withValues] at h
  · simp only [Eval.withValues, Option.bind_eq_bind, Option.bind_some, Option.some.injEq] at h
    exact .inr ⟨v, h.symm⟩
  · simp only [Eval.withValues] at h
    split at h
    · simp at h
    · simp only [Option.bind_eq_bind, Option.bind_some] at h
      exact rest h

theorem append_one {α : Type} (as : List α) (b : α) (cs : List α) : (as ++ [b]) ++ cs = as ++ b :: cs := by simp

/-- `x.f = r` in `Spec/Eval.lean`, for a variable `r`. -/
theorem exec_setField (q : Eval.Program) (f : Nat) (sp sl sx s : Span) {x g r : String} {v : Eval.Val}
    (hr : E.lookup r = some v) (hv : Readable v) :
    Eval.exec q f E [.assign sp "=" [.selector sl (.ident sx x) g] [.ident s r]] =
      (E.lookup x >>= fun old => Eval.setField old g v).map fun u => .normal (E.set x u) := by
  rw [Eval.exec, Eval.execStmt]
  eval_left
  rw [hv.evalIdent q hr]
  cases E.lookup x with
  | none => rfl
  | some old => cases h : Eval.setField old g v <;> simp [Eval.withValue, h, Eval.exec]

/-- The code of `x.f = g(…)` in `Spec/Eval.lean` ends normally or panics. -/
theorem field_ends (q : Eval.Program) (fuel : Nat) (sp s₁ sl sx : Span) {x f r : String} {e : Expr}
    {ts V : List String} (h2 : 2 ≤ ([r] ++ ts).length) {o : Eval.Outcome}
    (h : Eval.exec q fuel E (.assign sp ":=" ([r].map (.ident s₁) ++ ts.map (.ident s₁)) [e] ::
        (backs s₁ V ts ++ [.assign sp "=" [.selector sl (.ident sx x) f] [.ident s₁ r]])) = some o) :
    (∃ E', o = .normal E') ∨ ∃ v, o = .panic v := by
  rw [← List.cons_append, exec_append] at h
  rcases hx : Eval.exec q fuel E (.assign sp ":=" ([r].map (.ident s₁) ++ ts.map (.ident s₁)) [e] ::
    backs s₁ V ts) with _ | o' <;> rw [hx] at h
  · cases h
  rcases define_ends q fuel sp s₁ e (lhsNames_append (lhsNames_idents s₁ [r]) (lhsNames_idents s₁ ts)) h2 V ts hx
    with ⟨E', rfl⟩ | ⟨v, rfl⟩
  · dsimp only at h
    rw [Eval.exec, Eval.execStmt] at h
    generalize Eval.eval q fuel E' (.ident s₁ r) = z at h
    rcases z with _ | v | v
    · simp [Eval.withValue] at h
    · simp only [Eval.withValue, Option.bind_eq_bind, Option.bind_some, Option.some.injEq] at h
      exact .inr ⟨v, h.symm⟩
    · cases hE : E'.lookup x with
      | none => simp [Eval.withValue, hE] at h
      | some old =>
        cases hz : Eval.setField old f v <;> simp [Eval.withValue, hE, hz, Eval.exec] at h
        exact .inl ⟨_, h.symm⟩
  · exact .inr ⟨v, (Option.some.inj h).symm⟩

theorem ret_ends (q : Eval.Program) (f : Nat) (sp : Span) {es : List Expr} (h0 : es ≠ [])
    (ss : List Stmt) {o : Eval.Outcome} (h : Eval.exec q f E (.ret sp es :: ss) = some o) :
    (∃ v, o = .ret v) ∨ ∃ v, o = .panic v := by
  rw [Eval.exec] at h
  rcases hx : Eval.execStmt q f E (.ret sp es) with _ | o' <;> rw [hx] at h
  · cases h
  · rcases ret_cases q f sp h0 hx with ⟨v, rfl⟩ | ⟨v, rfl⟩ <;> cases h
    · exact .inl ⟨v, rfl⟩
    · exact .inr ⟨v, rfl⟩

theorem two_names {K : String → Option Kind} {e : Expr} {ks : List Kind} {names ts V : List String}
    (h0 : names ≠ []) (h : ChangingCall S K e V ks) (hl : ts.length = V.length) :
    2 ≤ (names ++ ts).length := by
  have := List.length_pos_iff.mpr h0
  have := List.length_pos_iff.mpr h.nonempty
  rw [List.length_append]
  omega

/-- The variables that the function returns after its results. -/
theorem State.given {Γ : Ctx} {R : Env} (s : State p b O m Γ E R) {W : List String} (h : S.start.Gives Γ W) :
    ∃ ss : Eval.Env, ss.map (·.1) = W ∧ (∀ r ∈ ss, E.lookup r.1 = some r.2) ∧
      (∀ r ∈ ss, Readable r.2) ∧ ∀ {κ us}, b.Given O m κ us ss := by
  rcases h with ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨r, T, fs, h, hn, hx, rfl⟩
  · exact ⟨[], rfl, by simp, by simp, fun {_ _} => Base.given_empty h⟩
  · obtain ⟨ss, h1, h2⟩ := s.env.lookups h.1 h.2.1
    have h2 := h2 (List.prefix_refl m)
    exact ⟨ss, h2.names, h1, h2.readable, fun {_ _} => (Base.given h.2.2).mpr h2⟩
  · obtain ⟨us, ws, ts, a, c, hE, _, _, _, hu, hc, hf, _, hm⟩ := s.pointed hx
    refine ⟨[(r, .strct us)], rfl, by simpa using hE,
      by simpa using (Readable.strct hf.readable), fun {_ _} => ?_⟩
    rw [Base.Given, hn, h]
    exact ⟨c, r, us, hm, rfl, ws, ts, hu, hc, hf⟩

/-- `return g(…)` returns or panics. -/
theorem retCall_ends (q : Eval.Program) (f : Nat) (sp s : Span) {ls es : List Expr} {names : List String}
    (e : Expr) (hl : Eval.lhsNames ls = some names) (h2 : 2 ≤ names.length) (xs ts : List String)
    (h2' : es ≠ []) (ss : List Stmt) {o : Eval.Outcome}
    (h : Eval.exec q f E (.assign sp ":=" ls [e] :: (backs s xs ts ++ .ret sp es :: ss)) = some o) :
    (∃ v, o = .ret v) ∨ ∃ v, o = .panic v := by
  rw [← List.cons_append, exec_append] at h
  rcases hd : Eval.exec q f E (.assign sp ":=" ls [e] :: backs s xs ts) with _ | o' <;> rw [hd] at h
  · cases h
  · rcases define_ends q f sp s e hl h2 xs ts hd with ⟨E', rfl⟩ | ⟨v, rfl⟩
    · exact ret_ends q f sp h2' ss h
    · exact .inr ⟨v, (Option.some.inj h).symm⟩

theorem setAll_lookup : ∀ {ss : Eval.Env} {E E' : Eval.Env}, (ss.map (·.1)).Nodup →
    Eval.setAll E ss = some E' → ∀ r ∈ ss, E'.lookup r.1 = some r.2
  | (x, v) :: ss, E, E', hd, h, r, hr => by
    simp only [List.map_cons, List.nodup_cons] at hd
    rw [Eval.setAll] at h
    cases hx : E.lookup x with
    | none => simp [hx] at h
    | some u =>
      simp only [hx, Option.bind_eq_bind, Option.bind_some] at h
      rcases List.mem_cons.mp hr with rfl | hr
      · rw [(setAll_set (v := v) hd.1 h).2]
        exact lookup_set_self hx
      · exact setAll_lookup hd.2 h r hr

/-- `return g(…)`. -/
theorem ret_writer {q : Eval.Program} {f : Nat} (calls : CallsAgree p q S f)
    {Γ : Ctx} {R : Env} (s : State p b O m Γ E R) {e : Expr} {rs ts : List String}
    {ks : List Kind} (h0 : rs ≠ []) (hk : rs.length = ks.length) (hd : rs.Nodup) (hbl : "_" ∉ rs)
    {V : List String} (hh : S.Hides V rs ts) (h : ChangingCall S (Γ.flatten.lookup ·) e V ks) (hT : TakesAll κ ks) {W : List String}
    (hW : S.start.Gives Γ W) (hfree : ∀ x ∈ W, x ∉ rs ∧ x ∉ ts) (sp s₁ : Span)
    (rest : List Stmt) :
    ∃ n, Ends p b κ Γ Γ R
      (Eval.exec q f E (.assign sp ":=" (rs.map (.ident s₁) ++ ts.map (.ident s₁)) [e] ::
        (backs s₁ V ts ++
          .ret sp (rs.map (.ident s₁) ++ W.map (.ident s₁)) :: rest)))
      (exec p n R (.ret sp [e]) m) := by
  have hcall := changing_agrees calls s h
  have hne := h.nonempty
  refine run_shift (y := fun n => evalMulti p n R [e] >>= fun vs => pure (.ret vs, R)) ?_ 1
    fun n => by rw [exec]
  have hpos := List.length_pos_iff.mpr h0
  have hpos' := List.length_pos_iff.mpr hne
  have h2 : 2 ≤ (rs ++ ts).length := by
    rw [List.length_append, hh.1]
    omega
  refine Called.ends hcall (xs := rs ++ ts) (F := fun vs =>
      if (rs ++ ts).any (fun x => x != "_" && (E.lookup x).isSome) then none
      else match Eval.exec q f (Eval.pushAll (Eval.bindings (rs ++ ts) vs) E)
          (backs s₁ V ts) with
        | some (.normal E') => Eval.exec q f E'
          (.ret sp (rs.map (.ident s₁) ++ W.map (.ident s₁)) :: rest)
        | x => x)
    (by simp [h0]) (by simp [hk, hh.1]) ?_ (fun _ => fun _ => .refl _)
    fun us m' vs ss E' hr hs hread h1 s' _ => ?_
  · rw [Eval.exec, eval_defineAll q f E sp _
      (lhsNames_append (lhsNames_idents s₁ _) (lhsNames_idents s₁ _)) h2]
    rcases Eval.assignValues q f E _ _ with _ | _ | vs
    · rfl
    · rfl
    · simp only [Eval.withValues]
      split
      · rfl
      · exact exec_append ..
  · dsimp only
    split
    · exact ⟨0, trivial⟩
    · have hlv : rs.length = vs.length := by rw [hr.length, hk]
      rw [define_backs q f s₁ hs hread hh hlv h1]
      obtain ⟨h3, h4, h5, h6, h7⟩ := hh
      have hlen : ts.length = (ss.map (·.2)).length := by
        have := congrArg List.length hs
        simp only [List.length_map] at this ⊢
        rw [h3, this]
      have hz : Eval.bindings rs vs = rs.zip vs := by
        refine List.filter_eq_self.mpr fun r hr => bne_iff_ne.mpr fun e => hbl ?_
        rw [← e]
        exact (List.of_mem_zip hr).1
      have hf₁ : (ts.zip (ss.map (·.2))).map (·.1) = ts := List.map_fst_zip (by omega)
      have hf₂ : (rs.zip vs).map (·.1) = rs := List.map_fst_zip (by omega)
      have hs₂ : (rs.zip vs).map (·.2) = vs := List.map_snd_zip (by omega)
      obtain ⟨gs, hg, hgE, hgread, hgiven⟩ := s'.given hW
      have hreads : ∀ r ∈ rs.zip vs ++ gs, Readable r.2 := by
        intro r hm
        rcases List.mem_append.mp hm with hm | hm
        · exact hr.readable _ (List.of_mem_zip hm).2
        · exact hgread r hm
      have hids := evalIdents_lookup q (E := Eval.pushAll (ts.zip (ss.map (·.2)))
          (Eval.pushAll (Eval.bindings rs vs) E')) (ss := rs.zip vs ++ gs) hreads fun r hr => by
        rw [pushAll_eq, pushAll_eq, hz, List.lookup_append, List.lookup_append]
        have skip : ∀ {bs : List (String × Eval.Val)}, r.1 ∉ bs.map (·.1) → bs.reverse.lookup r.1 = none :=
          fun h => lookup_none_of (by simpa using h)
        rcases List.mem_append.mp hr with hr | hr
        · have hm := (List.of_mem_zip hr).1
          rw [skip (by rw [hf₁]; exact fun h => (h6 _ h).1 hm),
            lookup_reverse (by rw [hf₂]; exact hd), lookup_mem (by rw [hf₂]; exact hd) hr]
          rfl
        · have hm := hfree r.1 (hg ▸ List.mem_map_of_mem hr)
          rw [skip (by rw [hf₁]; exact hm.2), skip (by rw [hf₂]; exact hm.1), hgE r hr]
          rfl
      rw [List.map_append, List.map_append, hf₂, hs₂, hg] at hids
      have hl := eval_ret_state q f sp s₁ (by simp [h0]) hids []
      rw [List.nil_append, Eval.evalList, List.map_append] at hl
      dsimp only
      rw [Eval.exec, hl]
      exact ⟨0, R, m', us, rfl, s'.base, _, vs, gs, s'.own.outer, rfl, hr.take hT.1 hT.2, hgiven⟩

end tolean.Go.Run
