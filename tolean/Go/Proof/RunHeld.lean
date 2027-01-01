import tolean.Go.Proof.RunRange

/-!
A slice that belongs to one variable, during a loop over it.

The loop reads the elements of the slice in each iteration, so the code in it must not
change them. For the time of the loop, the variable has the kind `Kind.held`, which
names its slice. The code can read such a variable, but it cannot assign it,
change its elements or copy it. So the variable has the same slice after the loop, and
still no other variable has its array.
-/

namespace tolean.Go.Run

open tolean tolean.Go tolean.Go.Syntax
open tolean.Go.Memory (Store load store alloc)

variable {p : Program} {O : Nat → Prop} {m m' : Store} {E : Eval.Env}

/-! ### The kind of one variable -/

theorem setKind_back {x : String} {k k' : Kind} : ∀ {Γ : List (String × Kind)}, Γ.lookup x = some k →
    setKind x k (setKind x k' Γ) = Γ
  | [], h => by cases h
  | (y, k₀) :: Γ, h => by
    simp only [List.lookup_cons] at h
    by_cases e : x = y
    · subst e
      simp only [beq_self_eq_true, Option.some.injEq] at h
      simp [setKind, h]
    · simp only [beq_eq_false_iff_ne.mpr e] at h
      simp [setKind, e, setKind_back h]

theorem setKind_lookup {x : String} {k k' : Kind} : ∀ {Γ : List (String × Kind)}, Γ.lookup x = some k →
    (setKind x k' Γ).lookup x = some k'
  | [], h => by cases h
  | (y, k₀) :: Γ, h => by
    simp only [List.lookup_cons] at h
    by_cases e : x = y
    · subst e
      simp [setKind]
    · simp only [beq_eq_false_iff_ne.mpr e] at h
      simp [setKind, e, List.lookup_cons, beq_eq_false_iff_ne.mpr e, setKind_lookup h]

theorem setKind_append {x : String} {k' : Kind} (Δ : List (String × Kind)) : ∀ (Γ : List (String × Kind)),
    setKind x k' (Γ ++ Δ) = if (Γ.lookup x).isSome then setKind x k' Γ ++ Δ else Γ ++ setKind x k' Δ
  | [] => by simp
  | (y, k₀) :: Γ => by
    by_cases e : x = y
    · subst e
      simp [setKind]
    · simp only [List.cons_append, setKind, e, if_false, setKind_append Δ Γ, List.lookup_cons,
        beq_eq_false_iff_ne.mpr e]
      split <;> rfl

theorem Ctx.hold_flatten (x : String) (k' : Kind) : ∀ Γ : Ctx, (Γ.hold x k').flatten = setKind x k' Γ.flatten
  | [] => rfl
  | c :: Γ => by
    rw [Ctx.hold, List.flatten_cons, setKind_append]
    split
    · rfl
    · rw [List.flatten_cons, Ctx.hold_flatten x k' Γ]

theorem Ctx.hold_back {x : String} {k k' : Kind} : ∀ {Γ : Ctx}, Γ.flatten.lookup x = some k →
    (Γ.hold x k').hold x k = Γ
  | [], h => by cases h
  | c :: Γ, h => by
    simp only [List.flatten_cons, List.lookup_append] at h
    cases hc : c.lookup x with
    | some k₀ =>
      obtain rfl : k₀ = k := by simpa [hc] using h
      simp [Ctx.hold, hc, setKind_lookup hc, setKind_back hc]
    | none =>
      simp [Ctx.hold, hc, Ctx.hold_back (k' := k') (Γ := Γ) (by simpa [hc] using h)]

theorem visible_setKind {x : String} {k k' : Kind} (hk : k ≠ .nil) (hk' : k' ≠ .nil) :
    ∀ {Γ : List (String × Kind)}, Γ.lookup x = some k →
      (visible (setKind x k' Γ)).map (·.1) = (visible Γ).map (·.1)
  | [], h => by cases h
  | (y, k₀) :: Γ, h => by
    simp only [List.lookup_cons] at h
    by_cases e : x = y
    · subst e
      simp only [beq_self_eq_true, Option.some.injEq] at h
      subst h
      simp [setKind, visible_cons hk, visible_cons hk']
    · simp only [beq_eq_false_iff_ne.mpr e] at h
      have ih := visible_setKind hk hk' h
      simp only [setKind, e, if_false]
      by_cases h₀ : k₀ = .nil
      · subst h₀
        simpa [visible_hidden] using ih
      · simp [visible_cons h₀, ih]

theorem mem_setKind {x : String} {k' : Kind} {r : String × Kind} : ∀ {Γ : List (String × Kind)},
    r ∈ setKind x k' Γ → r ∈ Γ ∨ r = (x, k')
  | [], h => by cases h
  | (y, k₀) :: Γ, h => by
    unfold setKind at h
    split at h
    · next e =>
      subst e
      rcases List.mem_cons.mp h with h | h
      · exact .inr h
      · exact .inl (List.mem_cons_of_mem _ h)
    · rcases List.mem_cons.mp h with h | h
      · exact .inl (h ▸ List.mem_cons_self)
      · exact (mem_setKind h).imp_left (List.mem_cons_of_mem _)

variable {G : Start} {b : Base p G}

theorem SameNames.hold {c : List (String × Kind)} {d : List (String × Nat × Ty)} (h : SameNames G c d)
    {x : String} {k k' : Kind} (hk : k ≠ .nil) (hk' : k' ≠ .nil) (hx : c.lookup x = some k) :
    SameNames G (setKind x k' c) d :=
  ⟨h.1.trans (visible_setKind hk hk' hx).symm, fun r hr => (mem_setKind hr).elim (h.2 r) fun e => by
    subst e; exact fun e => absurd e hk'⟩

theorem Blocks.hold {Γ : Ctx} {R : Env} (h : Blocks p G Γ R) {x : String} {k k' : Kind}
    (hc : k.copies = false) (hk : k ≠ .nil) (hk' : k' ≠ .nil) (hx : Γ.flatten.lookup x = some k) :
    Blocks p G (Γ.hold x k') R := by
  induction h with
  | @function c d hn e =>
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.lookup_append] at hx
    cases hl : c.lookup x with
    | some k₀ =>
      obtain rfl : k₀ = k := by simpa [hl] using hx
      simp only [Ctx.hold, hl, Option.isSome_some, if_true]
      exact .function hn (e.hold hk hk' hl)
    | none =>
      have := hn x k (by simpa [hl] using hx)
      rw [hc] at this
      cases this
  | @cons c d Γ R e h ih =>
    simp only [List.flatten_cons, List.lookup_append] at hx
    cases hl : c.lookup x with
    | some k₀ =>
      obtain rfl : k₀ = k := by simpa [hl] using hx
      simp only [Ctx.hold, hl, Option.isSome_some, if_true]
      exact .cons (e.hold hk hk' hl) h
    | none =>
      simp only [Ctx.hold, hl, Option.isSome_none, Bool.false_eq_true, if_false]
      exact .cons e (ih (by simpa [hl] using hx))

theorem Vars.hold {Γ : List (String × Kind)} {R : List (String × Nat × Ty)} (h : Vars p O m Γ E R)
    {x : String} {k k' : Kind} (hc : k.copies = false) (hk : k ≠ .nil) (hk' : k' ≠ .nil)
    (hx : Γ.lookup x = some k)
    (hv : ∀ v w a t, R.lookup x = some (a, t) → load m { addr := a } = some w → Has p O m k v w t →
      Keeps p k t → Has p O m k' v w t ∧ Keeps p k' t) :
    Vars p O m (setKind x k' Γ) E R ∧ ∃ L₁ L₂ w a t, R.lookup x = some (a, t) ∧
      load m { addr := a } = some w ∧
      owners m Γ R = L₁ ++ (ownRef k (some w) ++ L₂) ∧
      owners m (setKind x k' Γ) R = L₁ ++ (ownRef k' (some w) ++ L₂) := by
  induction h with
  | nil _ _ hs =>
    have := hs.copies _ (mem_of_lookup hx)
    rw [hc] at this
    cases this
  | @cons y k₀ v w a t Γ _ R h1 h2 hl hh ht ha h ih =>
    simp only [List.lookup_cons] at hx hv ⊢
    by_cases e : x = y
    · subst e
      simp only [beq_self_eq_true, Option.some.injEq] at hx hv
      subst hx
      obtain ⟨hh', ht'⟩ := hv v w a t rfl hl hh ht
      simp only [setKind, if_true]
      exact ⟨.cons h1 h2 hl hh' ht' ha h, [], owners m Γ R, w, a, t, by simp, hl,
        by rw [owners_cons hk, hl]; rfl, by rw [owners_cons hk', hl]; rfl⟩
    · simp only [beq_eq_false_iff_ne.mpr e] at hx hv
      obtain ⟨h', L₁, L₂, w', a', t', hr, hl', ho, ho'⟩ := ih hx hv
      simp only [setKind, e, if_false]
      exact ⟨.cons h1 h2 hl hh ht ha h', ownRef k₀ (some w) ++ L₁, L₂, w', a', t', by
        simpa [beq_eq_false_iff_ne.mpr e] using hr, hl',
        by rw [owners_cons ht.ne_nil, hl, ho, List.append_assoc],
        by rw [owners_cons ht.ne_nil, hl, ho', List.append_assoc]⟩
  | @hidden y _ Γ _ R h ih =>
    simp only [List.lookup_cons] at hx
    by_cases e : x = y
    · subst e
      simp only [beq_self_eq_true, Option.some.injEq] at hx
      exact absurd hx.symm hk
    · simp only [beq_eq_false_iff_ne.mpr e] at hx
      obtain ⟨h', hr⟩ := ih hx hv
      simp only [setKind, e, if_false]
      exact ⟨.hidden h', hr⟩

/-- Give a variable another kind that has the same array. -/
theorem State.hold {Γ : Ctx} {R : Env} (h : State p b O m Γ E R) {x : String} {k k' : Kind}
    (hc : k.copies = false) (hk : k ≠ .nil) (hk' : k' ≠ .nil) (hp : ∀ T ks ac, k ≠ .point T ks ac)
    (hp' : ∀ T ks ac, k' ≠ .point T ks ac)
    (hx : Γ.flatten.lookup x = some k)
    (hv : ∀ v w a t, R.flatten.lookup x = some (a, t) → load m { addr := a } = some w →
      Has p O m k v w t → Keeps p k t → Has p O m k' v w t ∧ Keeps p k' t)
    (hr : ∀ w a t, R.flatten.lookup x = some (a, t) → load m { addr := a } = some w →
      (ownRef k' (some w)).map (·.1) = (ownRef k (some w)).map (·.1) ∧
      ∀ c, (c, .slice) ∈ ownRef k' (some w) → c < b.arrays.length → b.loose c) :
    State p b O m (Γ.hold x k') E R := by
  obtain ⟨hvs, L₁, L₂, w, a, t, hR, hl, ho, ho'⟩ := h.vars.hold hc hk hk' hx hv
  obtain ⟨h1, h2⟩ := hr w a t hR hl
  have hm : (owners m (setKind x k' Γ.flatten) R.flatten).map (·.1) =
      (owners m Γ.flatten R.flatten).map (·.1) := by simp [ho, ho', h1]
  refine ⟨by rw [Ctx.hold_flatten]; exact hvs, h.names.hold hc hk hk' hx, h.base, h.above, ?_⟩
  rw [Ctx.hold_flatten]
  refine ⟨h.own.outer, h.own.fits, fun c hc hlt => ?_, h.own.grown, by rw [hm]; exact h.own.nodup,
    fun c hc => ?_, h.own.older, h.own.apart⟩
  · rw [ho'] at hc
    have hlo := h.own.loose
    rw [ho] at hlo
    rcases List.mem_append.mp hc with hc | hc
    · exact hlo c (List.mem_append_left _ hc) hlt
    rcases List.mem_append.mp hc with hc | hc
    · exact h2 c hc hlt
    · exact hlo c (by simp [hc]) hlt
  · have hmi := h.own.mine
    rw [ho] at hmi
    rw [ho'] at hc
    rcases List.mem_append.mp hc with hc | hc
    · exact hmi c (List.mem_append_left _ hc)
    rcases List.mem_append.mp hc with hc | hc
    · obtain ⟨d, hd, e⟩ := List.mem_map.mp (h1 ▸ List.mem_map.mpr ⟨c, hc, rfl⟩)
      obtain ⟨h3, h4⟩ := hmi d (by simp [hd])
      refine ⟨e ▸ h3, ?_⟩
      have hd' : b.objects.length ≤ d.1 := by
        unfold ownRef at hd
        split at hd
        · obtain rfl := List.mem_singleton.mp hd; exact h4
        · obtain rfl := List.mem_singleton.mp hd; exact h4
        · exact absurd rfl (hp _ _ _)
        · cases hd
      unfold ownRef at hc
      split at hc
      · obtain rfl := List.mem_singleton.mp hc; exact show b.objects.length ≤ _ from e ▸ hd'
      · obtain rfl := List.mem_singleton.mp hc; exact show b.objects.length ≤ _ from e ▸ hd'
      · exact absurd rfl (hp' _ _ _)
      · cases hc
    · exact hmi c (by simp [hc])

/-! ### The loop -/

variable {S : Sigs} {κ : List Kind}

/-- A loop ends normally, returns or panics. -/
theorem range_ends {q : Eval.Program} {f : Nat} {Γ Γ' : Ctx} {c c' : Code}
    (h : BasicCode p q S κ Γ c c' Γ') : ∀ {s : Stmt}, c = .stmt s → isRange s → ∀ {E : Eval.Env} {o : Eval.Outcome},
      Eval.execStmt q f E s = some o → (∃ E', o = .normal E') ∨ (∃ v, o = .ret v) ∨ ∃ v, o = .panic v := by
  have loop : ∀ {x : Core.Res Eval.Val Eval.Val} {F : List Eval.Val → Option (Core.Loop.Outcome Eval.Env (Except Eval.Val Eval.Val))}
      {o : Eval.Outcome}, Eval.withValue x (fun
        | .slice vs => loopOut (F vs)
        | _ => none) = some o → (∃ E', o = .normal E') ∨ (∃ v, o = .ret v) ∨ ∃ v, o = .panic v := by
    intro x F o h
    rcases x with _ | v | v
    · cases h
    · exact .inr (.inr ⟨v, (Option.some.inj h).symm⟩)
    · cases v <;> try cases h
      next vs =>
      simp only [Eval.withValue] at h
      rcases hx : F vs with _ | ⟨E' | (v | v) | _ | _⟩ <;> simp [hx, loopOut] at h <;> simp [← h]
  induction h with
  | rangeElem h1 _ h2 safe =>
    intro s e _ E o h
    cases e
    rw [eval_rangeElem q f _ _ _ _ _ h1 h2 safe] at h
    exact loop h
  | rangeIndex h1 _ h2 safe =>
    intro s e _ E o h
    cases e
    rw [eval_rangeIndex q f _ _ _ _ _ h1 h2 safe] at h
    exact loop h
  | rangeBoth h1 _ h2 _ h3 h4 h5 safe =>
    intro s e _ E o h
    cases e
    rw [eval_rangeBoth q f _ _ _ _ _ _ h1 h2 h3 h4 h5 safe] at h
    exact loop h
  | hold _ _ _ ih => exact fun e hs _ _ h => ih none e hs h
  | _ => intro s e hs; cases e <;> cases hs

/-- A loop that does not change `x` agrees when it does with the kind `Kind.held` for `x`. -/
theorem hold_agrees {b : Base p S.start} {q : Eval.Program} {f : Nat} {Γ : Ctx} {R : Env} {s s' : Stmt} {x : String} {k : Kind}
    (hx : Γ.flatten.lookup x = some (.owned k)) (hs : isRange s)
    (hb : ∀ r, BasicCode p q S κ (Γ.hold x (.held k r)) (.stmt s) (.stmt s') (Γ.hold x (.held k r)))
    (ih : ∀ r {b : Base p S.start}, State p b O m (Γ.hold x (.held k r)) E R → ∃ n,
      Ends p b κ (Γ.hold x (.held k r)) (Γ.hold x (.held k r)) R (Eval.execStmt q f E s) (exec p n R s' m))
    (st : State p b O m Γ E R) :
    ∃ n, Ends p b κ Γ Γ R (Eval.execStmt q f E s) (exec p n R s' m) := by
  obtain ⟨_, _, r, a, t, _, _, hR, hl, _, _, _, _, _, _, _, _, hmem⟩ := st.owned hx
  have hx' : (Γ.hold x (.held k r)).flatten.lookup x = some (.held k r) := by
    rw [Ctx.hold_flatten]; exact setKind_lookup hx
  -- The slice `x` has now is `r`, and its array is one that the code could change.
  have hr : ∀ c, r = some c → c.array.addr < b.arrays.length → b.loose c.array.addr :=
    fun c hc => st.own.loose _ (hmem c hc)
  have s₁ : State p b O m (Γ.hold x (.held k r)) E R := by
    refine st.hold rfl (by simp) (by simp) (by simp) (by simp) hx (fun v w a' t' hR' hl' hh ht => ⟨?_, ht⟩) fun w a' t' hR' hl' => ?_
    all_goals
      obtain ⟨rfl, rfl⟩ : a = a' ∧ t = t' := by simpa [hR] using hR'
      obtain rfl : .slice r = w := Option.some.inj (hl.symm.trans hl')
    · cases hh with | owned h1 h2 h3 h4 h5 h6 => exact .held h1 h2 h3 h4 h5 h6
    · cases r <;> simp [ownRef]
  -- After the loop, `x` still has `r`.
  have back : ∀ {m' E'}, Reaches p b m' (Γ.hold x (.held k r)) E' R → Reaches p b m' Γ E' R := by
    rintro m' E' ⟨O', s⟩
    refine ⟨O', ?_⟩
    have := s.hold (k' := .owned k) rfl (by simp) (by simp) (by simp) (by simp) hx'
      (fun v w a t _ _ hh ht => ⟨by cases hh with | held h1 h2 h3 h4 h5 h6 => exact .owned h1 h2 h3 h4 h5 h6, ht⟩)
      fun w a t hR hl => by
        obtain ⟨_, _, _, _, _, _, _, hR', hl', hh, _⟩ := s.vars.find hx' (by simp)
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hR.symm.trans hR'))
        obtain rfl := Option.some.inj (hl.symm.trans hl')
        cases hh
        cases r with
        | none => simp [ownRef]
        | some c =>
          refine ⟨rfl, fun a ha => ?_⟩
          obtain rfl : a = c.array.addr := by simpa [ownRef] using ha
          exact hr c rfl
    rwa [Ctx.hold_back hx] at this
  obtain ⟨n, h⟩ := ih r s₁.at
  refine ⟨n, ?_⟩
  have weak : Closed p (b.at (State.Loose m (Γ.hold x (.held k r)) R) O m) κ (Γ.hold x (.held k r)) R
      (Eval.execStmt q f E s) ((exec p n R s' >>= fun r => pure r.1) m) → _ :=
    Closed.weaken s₁.base s₁.own.loose s₁.own.older s₁.own.grown
  rcases ho : Eval.execStmt q f E s with _ | o
  · trivial
  rw [ho] at h weak
  rcases range_ends (hb r) rfl hs ho with ⟨E', rfl⟩ | ⟨v, rfl⟩ | ⟨v, rfl⟩
  · obtain ⟨R', m', h, ⟨O', s'⟩, he⟩ := h
    obtain rfl : R' = R := s'.names.ext s₁.names (by
      obtain ⟨Δ, D, h1, h2, h3⟩ := he
      obtain rfl : Δ = [] := by simpa using h2
      obtain rfl : D = [] := List.eq_nil_of_length_eq_zero h1
      exact h3)
    obtain ⟨m₂, h₂, s₂⟩ := weak ⟨m', by simp [bind_apply, h], O', s'⟩
    obtain rfl : m' = m₂ := by simpa [bind_apply, h] using h₂
    exact ⟨_, m', h, back s₂, .refl _ _⟩
  · obtain ⟨R', m', ws, h, hv⟩ := h
    obtain ⟨m₂, ws₂, h₂, hv₂⟩ := weak ⟨m', ws, by simp [bind_apply, h], hv⟩
    obtain ⟨rfl, rfl⟩ : ws = ws₂ ∧ m' = m₂ := by simpa [bind_apply, h] using h₂
    exact ⟨R', m', ws, h, hv₂⟩
  · exact h

end tolean.Go.Run
