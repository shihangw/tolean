import tolean.Go.Proof.RunCode

/-!
Owned slices and pointers, in the proof that `Spec/Run.lean` agrees with `Spec/Eval.lean`.

`x[i] = e` changes an array, and `append` can write into one. `Spec/Eval.lean`
keeps a list for each slice, so the two agree only when no other slice sees the
change. The kind `Kind.owned` is that of a variable whose array no other variable
has, and `Own` in `Proof/RunCode.lean` says so for all of them. This file changes
such an array, or gives the variable another one, and shows that every other
variable keeps its value. A pointer variable holds a struct in `Spec/Eval.lean`
and its address in `Spec/Run.lean`. A function can change a field through a
pointer it made or borrowed for writing, but not through a read-only receiver.
-/

namespace tolean.Go.Run

open tolean tolean.Go tolean.Go.Syntax
open tolean.Go.Memory (Store load store alloc)
open tolean.Go.Eval (BinOp AssignKind)

variable {p : Program} {O : Nat → Prop} {m m' : Store} {G : Start} {b : Base p G} {E : Eval.Env}

/-- The array of the variable `x` is one of those that belong to variables. -/
theorem owners_mem {Γ : List (String × Kind)} {R : List (String × Nat × Ty)} (h : Vars p O m Γ E R)
    {x : String} {k : Kind} (hx : Γ.lookup x = some k) {a : Nat} {t : Ty}
    (hr : R.lookup x = some (a, t)) {c : Nat × Hold} (hc : c ∈ ownRef k (load m { addr := a })) :
    c ∈ owners m Γ R := by
  have hk : k ≠ .nil := by rintro rfl; cases hc
  induction h with
  | nil _ _ hs =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, ht⟩ := hs.value hx
    rw [ownRef_copies ht.copies] at hc
    cases hc
  | @cons y k' v w a' t' _ _ _ _ _ hl' _ ht _ _ ih =>
    rw [owners_cons ht.ne_nil]
    simp only [List.lookup_cons] at hx hr
    by_cases e : x = y
    · subst e
      simp only [beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hx hr
      obtain ⟨rfl, rfl⟩ := hr
      subst hx
      exact List.mem_append_left _ hc
    · simp only [beq_eq_false_iff_ne.mpr e] at hx hr
      exact List.mem_append_right _ (ih hx hr)
  | @hidden y _ _ _ _ _ ih =>
    simp only [List.lookup_cons] at hx
    by_cases e : x = y
    · subst e
      simp only [beq_self_eq_true, Option.some.injEq] at hx
      exact absurd hx.symm hk
    · simp only [beq_eq_false_iff_ne.mpr e] at hx
      exact ih hx hr

/-- The step from `m` to `m'` keeps the arrays that no variable owns, and what the
addresses `own` of `O` have. -/
def KeepsOwn (O : Nat → Prop) (own : List Nat) (m m' : Store) : Prop :=
  ∀ c v, (¬ O c → ∃ es, v = .array es) → (O c → c ∈ own) → m[c]? = some (.var v) → m'[c]? = some (.var v)

theorem KeepsOwn.array {own : List Nat} (h : KeepsOwn O own m m') (c : Nat) (es : List Memory.Val)
    (ho : O c → c ∈ own) (hc : m[c]? = some (.var (.array es))) : m'[c]? = some (.var (.array es)) :=
  h c _ (fun _ => ⟨es, rfl⟩) ho hc

/-- A value stays the same while what belongs to it and the arrays of no variable do. -/
theorem Has.transfer {k : Kind} {v : Eval.Val} {w : Memory.Val} {t : Ty} (h : Has p O m k v w t)
    (hK : KeepsOwn O ((ownRef k (some w)).map (·.1)) m m') : Has p O m' k v w t := by
  have hA := hK.array
  have fields : ∀ {ks vs ws ts}, HasFields p O m ks vs ws ts → HasFields p O m' ks vs ws ts := by
    intro ks
    induction ks with
    | nil => intro _ _ _ h; cases h; exact .nil
    | cons _ _ ih =>
      intro _ _ _ h
      cases h with | cons ht hv h => exact .cons ht (hv.any ht.scalar m') (ih h)
  have hs : Shares O m O m' := fun c es hc ha => ⟨hc, hA c es (fun h => absurd h hc) ha⟩
  cases h with
  | int h1 h2 => exact .int h1 h2
  | const h => exact .const h
  | bool h => exact .bool h
  | str h => exact .str h
  | byte h => exact .byte h
  | err => exact .err
  | nil => exact .nil
  | strct hT hu h => exact .strct hT hu (fields h)
  | slice hu ht hb hr h ha =>
    exact .slice hu ht (hb.but ha fun c es hc => hA c es fun h => absurd h hc) hr (h.share ht hs) ha
  | @owned _ _ _ r _ _ hu ht hb hr h hw =>
    refine .owned hu ht ?_ hr (h.share ht hs) fun s hs => ?_
    · cases r with
      | none => exact hb
      | some r =>
        obtain ⟨h1, h2, h2', as, h3, h4⟩ := hb
        exact ⟨h1, h2, h2', as, hA _ _ (fun _ => by simp [ownRef]) h3, h4⟩
    · subst hs
      obtain ⟨h1, h2, as, h3, h4⟩ := hw s rfl
      exact ⟨h1, h2, as, hA _ _ (fun _ => by simp [ownRef]) h3, h4⟩
  | @held _ _ _ r _ _ hu ht hb hr h hw =>
    refine .held hu ht ?_ hr (h.share ht hs) fun s hs => ?_
    · cases r with
      | none => exact hb
      | some r =>
        obtain ⟨h1, h2, h2', as, h3, h4⟩ := hb
        exact ⟨h1, h2, h2', as, hA _ _ (fun _ => by simp [ownRef]) h3, h4⟩
    · subst hs
      obtain ⟨h1, h2, as, h3, h4⟩ := hw s rfl
      exact ⟨h1, h2, as, hA _ _ (fun _ => by simp [ownRef]) h3, h4⟩
  | point ht hu hc h hO => exact .point ht hu (hK _ _ (absurd hO) (fun _ => by simp [ownRef]) hc) (fields h) hO

/-- Variables keep their values in a step that changes other variables and other arrays. -/
theorem Vars.other {Γ : List (String × Kind)} {R : List (String × Nat × Ty)} (h : Vars p O m Γ E R)
    (hs : ∀ r ∈ R, (load m { addr := r.2.1 }).isSome → (load m' { addr := r.2.1 }).isSome)
    (hm : ∀ r ∈ R, ∀ w, load m { addr := r.2.1 } = some w → (∀ es, w ≠ .array es) →
      load m' { addr := r.2.1 } = some w)
    (hA : KeepsOwn O ((owners m Γ R).map (·.1)) m m') : Vars p O m' Γ E R ∧ owners m' Γ R = owners m Γ R := by
  induction h with
  | nil hG hd hsh =>
    refine ⟨.nil (fun r hr => hs r hr (hG r hr)) hd ⟨hsh.names, hsh.nodup, fun hx => ?_⟩, by
      rw [owners_copies hsh.copies, owners_copies hsh.copies]⟩
    obtain ⟨h1, h2, v, w, a, t, hv, hr, hl, hh, ht⟩ := hsh.value hx
    exact ⟨h1, h2, v, w, a, t, hv, hr, hm _ (mem_of_lookup hr) _ hl hh.not_array,
      hh.transfer (fun c es ha hc => hA c es ha fun h => absurd (hc h) (by simp [ownRef_copies ht.copies])), ht⟩
  | cons h1 h2 hl hv ht ha _ ih =>
    have hl' := hm _ List.mem_cons_self _ hl hv.not_array
    rw [owners_cons ht.ne_nil, hl, List.map_append] at hA
    obtain ⟨h', ho⟩ := ih (fun r hr => hs r (List.mem_cons_of_mem _ hr))
      (fun r hr => hm r (List.mem_cons_of_mem _ hr))
      fun c es ha' hc => hA c es ha' fun h => List.mem_append_right _ (hc h)
    exact ⟨.cons h1 h2 hl' (hv.transfer fun c es ha' hc => hA c es ha' fun h => List.mem_append_left _ (hc h))
      ht ha h', by rw [owners_cons ht.ne_nil, owners_cons ht.ne_nil, hl, hl', ho]⟩
  | hidden _ ih =>
    obtain ⟨h', ho⟩ := ih hs hm hA
    exact ⟨.hidden h', ho⟩

/-- Change the array of a variable that owns it, or its slice. -/
theorem Vars.own {Γ : List (String × Kind)} {R : List (String × Nat × Ty)} (h : Vars p O m Γ E R)
    {x : String} {k : Kind} (hx : Γ.lookup x = some (.owned k)) {a : Nat} {t : Ty}
    (hr : R.lookup x = some (a, t)) {s s' : Option Memory.SliceRef}
    (hl : load m { addr := a } = some (.slice s)) (hn : ((owners m Γ R).map (·.1)).Nodup)
    (hOa : ¬ O a)
    (same : ∀ c o, m[c]? = some o → c ≠ a → (∀ r, s = some r → c ≠ r.array.addr) → m'[c]? = some o)
    (arr : ∀ r, s = some r → (load m' { addr := r.array.addr }).isSome)
    (hl' : load m' { addr := a } = some (.slice s')) {v' : Eval.Val}
    (hv' : Has p O m' (.owned k) v' (.slice s') t) :
    Vars p O m' Γ (E.set x v') R ∧ ∃ L₁ L₂,
      owners m Γ R = L₁ ++ (ownRef (.owned k) (some (.slice s)) ++ L₂) ∧
      owners m' Γ R = L₁ ++ (ownRef (.owned k) (some (.slice s')) ++ L₂) := by
  have some' : ∀ c, (load m { addr := c }).isSome → (load m' { addr := c }).isSome := by
    intro c hc
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hc
    by_cases e : c = a
    · subst e; simp [hl']
    · by_cases e' : ∃ r, s = some r ∧ c = r.array.addr
      · obtain ⟨r, hs, rfl⟩ := e'
        exact arr r hs
      · rw [load_var.mpr (same c _ (load_var.mp hw) e fun r hs h => e' ⟨r, hs, h⟩)]
        rfl
  have array : ∀ c v, (¬ O c → ∃ es, v = .array es) → m[c]? = some (.var v) → c ≠ a := by
    rintro c v h hc rfl
    obtain ⟨es, rfl⟩ := h hOa
    have := load_var.mpr hc
    rw [hl] at this
    cases this
  -- A variable that does not have the array of `x` stays as it is.
  have keep : ∀ c w, c ≠ a → load m { addr := c } = some w → (∀ es, w ≠ .array es) →
      (∀ r, s = some r → ∃ as, m[r.array.addr]? = some (.var (.array as))) →
      load m' { addr := c } = some w := by
    intro c w hc hw hna hs
    refine load_var.mpr (same c _ (load_var.mp hw) hc fun r hr e => ?_)
    obtain ⟨as, ha⟩ := hs r hr
    rw [← e, load_var.mp hw] at ha
    exact hna as (by simpa using ha)
  induction h with
  | nil _ _ hs =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, ht⟩ := hs.value hx
    exact ht.elim
  | @cons y k' u w₀ a' t' Γ E R h1 h2 hl₀ hu ht ha h ih =>
    rw [owners_cons ht.ne_nil, hl₀, List.map_append] at hn
    have hx' := hx
    have hr' := hr
    simp only [List.lookup_cons] at hx hr
    by_cases e : x = y
    · subst e
      simp only [beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hx hr
      obtain ⟨rfl, rfl⟩ := hr
      subst hx
      obtain rfl : w₀ = .slice s := Option.some.inj (hl₀.symm.trans hl)
      cases hu with | owned _ _ _ _ _ hw =>
      obtain ⟨h', ho⟩ := h.other (m' := m') (fun r _ => some' _)
        (fun r hr w hw' hna => keep _ w (ha r hr) hw' hna fun r hr => ⟨_, (hw r hr).2.2.choose_spec.1⟩)
        fun c es h hc hce => same c _ hce (array c es h hce) fun r hr e => by
          subst hr e
          exact (List.nodup_append.mp hn).2.2 _ (by simp [ownRef]) _ (hc (hw r rfl).1) rfl
      refine ⟨?_, [], owners m Γ R, by rw [owners_cons ht.ne_nil, hl]; rfl, by
        rw [owners_cons ht.ne_nil, hl', ho]; rfl⟩
      simp only [Eval.Env.set, beq_self_eq_true, if_true]
      exact .cons h1 h2 hl' hv' ht ha h'
    · simp only [beq_eq_false_iff_ne.mpr e] at hx hr
      have hne : a' ≠ a := fun e => ha _ (mem_of_lookup hr) e.symm
      obtain ⟨_, _, _, w₁, a₁, t₁, _, hr₁, hl₁, hh₁, _⟩ := h.find hx (by simp)
      obtain ⟨rfl, rfl⟩ : a = a₁ ∧ t = t₁ := by simpa [hr] using hr₁
      obtain rfl : w₁ = .slice s := Option.some.inj (hl₁.symm.trans hl)
      cases hh₁ with | owned _ _ _ _ _ hw =>
      obtain ⟨h', L₁, L₂, ho, ho'⟩ := ih hx hr (List.nodup_append.mp hn).2.1
      have hl₀' := keep _ _ hne hl₀ hu.not_array fun r hr => ⟨_, (hw r hr).2.2.choose_spec.1⟩
      refine ⟨?_, ownRef k' (some w₀) ++ L₁, L₂, by
        rw [owners_cons ht.ne_nil, hl₀, ho, List.append_assoc], by
        rw [owners_cons ht.ne_nil, hl₀', ho', List.append_assoc]⟩
      simp only [Eval.Env.set, beq_eq_false_iff_ne.mpr (Ne.symm e)]
      refine .cons h1 h2 hl₀' (hu.transfer fun c es h' hc hce => ?_) ht ha h'
      refine same c _ hce (array c es h' hce) fun r hs e => ?_
      subst hs e
      exact (List.nodup_append.mp hn).2.2 _ (hc (hw r rfl).1) _
        (List.mem_map.mpr ⟨(r.array.addr, .slice), owners_mem h hx hr (by simp [hl, ownRef]), rfl⟩) rfl
  | @hidden y _ _ _ _ h ih =>
    simp only [List.lookup_cons] at hx
    by_cases e : x = y
    · subst e; simp at hx
    · simp only [beq_eq_false_iff_ne.mpr e] at hx
      obtain ⟨h', L₁, L₂, ho, ho'⟩ := ih hx hr hn
      refine ⟨?_, L₁, L₂, ho, ho'⟩
      simp only [Eval.Env.set, beq_eq_false_iff_ne.mpr (Ne.symm e)]
      exact .hidden h'

/-- What `State` says about a variable that owns its array. -/
theorem State.owned {Γ : Ctx} {R : Env} (h : State p b O m Γ E R) {x : String} {k : Kind}
    (hx : Γ.flatten.lookup x = some (.owned k)) : ∃ vs ws s a t u, E.lookup x = some (.slice vs) ∧
      R.flatten.lookup x = some (a, t) ∧ load m { addr := a } = some (.slice s) ∧ x ≠ "_" ∧
      under p t = some (.slice u) ∧ HoldsElem p k u ∧ Backing m s ws ∧ InRange vs.length ∧
      HasElems p O m k u vs ws ∧ Whole O m s ∧ b.objects.length ≤ a ∧
      ∀ r, s = some r → (r.array.addr, .slice) ∈ owners m Γ.flatten R.flatten := by
  obtain ⟨h1, _, v, w, a, t, hE, hR, hl, hh, _⟩ := h.vars.find hx (by simp)
  cases hh with | @owned _ vs ws s _ u hu hk hb hr hes hw =>
  refine ⟨vs, ws, s, a, t, u, hE, hR, hl, h1, hu, hk, hb, hr, hes, hw, ?_, fun r hr => by
    subst hr; exact owners_mem h.vars hx hR (by simp [hl, ownRef])⟩
  rcases h.names.mem hx (by simp) hR with ⟨d, h1, h2⟩ | ⟨h1, _⟩
  · exact (h.above d h1 _ h2).1
  · obtain ⟨k', hk'⟩ := Option.isSome_iff_exists.mp h1
    obtain ⟨h2, h3, _⟩ := h.names.shared (fun d hd r hr => (h.above d hd r hr).2) hk'
    rw [hx] at h2
    cases h2
    cases h3

/-- `Vars.own` for the state. A new slice of the variable has an array that no variable has. -/
theorem State.change {Γ : Ctx} {R : Env} (h : State p b O m Γ E R) {x : String} {k : Kind}
    (hx : Γ.flatten.lookup x = some (.owned k)) {a : Nat} {t : Ty}
    (hr : R.flatten.lookup x = some (a, t)) {s s' : Option Memory.SliceRef}
    (hl : load m { addr := a } = some (.slice s)) (hlen : m.length ≤ m'.length)
    (same : ∀ c o, m[c]? = some o → c ≠ a → (∀ r, s = some r → c ≠ r.array.addr) → m'[c]? = some o)
    (arr : ∀ r, s = some r → (load m' { addr := r.array.addr }).isSome)
    (hl' : load m' { addr := a } = some (.slice s')) {v' : Eval.Val}
    (hv' : Has p O m' (.owned k) v' (.slice s') t)
    (hs' : ownRef (.owned k) (some (.slice s')) = ownRef (.owned k) (some (.slice s)) ∨
      ∀ r, s' = some r → r.array.addr ∉ (owners m Γ.flatten R.flatten).map (·.1) ∧
        b.objects.length ≤ r.array.addr ∧ b.arrays.length ≤ r.array.addr) :
    State p b O m' Γ (E.set x v') R := by
  obtain ⟨_, _, s₀, a₀, t₀, _, _, hr₀, hl₀, _, _, _, _, _, _, hw, ha, hmem⟩ := h.owned hx
  obtain ⟨rfl, rfl⟩ : a = a₀ ∧ t = t₀ := by simpa [hr] using hr₀
  obtain rfl : s = s₀ := by simpa [hl] using hl₀
  obtain ⟨hv, L₁, L₂, ho, ho'⟩ := h.vars.own hx hr hl h.own.nodup (h.own.apart _ (mem_of_lookup hr)) same arr hl' hv'
  refine ⟨hv, h.names, ⟨fun c o hc => ?_, fun c es hc hce => ?_⟩, h.above, ?_⟩
  · obtain ⟨o', h1, h2, h3⟩ := h.base.1 c o hc
    have lt := (List.getElem?_eq_some_iff.mp hc).1
    refine ⟨o', same c o' h1 (by omega) (fun r hs e => ?_), h2, h3⟩
    have : b.objects.length ≤ r.array.addr := (h.own.mine _ (hmem r hs)).2
    omega
  · have h1 := h.base.2 c es hc hce
    refine same c _ h1 ?_ fun r hs e => hc (h.own.loose c (by rw [e]; exact hmem r hs)
      (List.getElem?_eq_some_iff.mp hce).1)
    rintro rfl
    rw [load_var.mp hl] at h1
    cases h1
  · have hn := h.own.nodup
    have hm := h.own.mine
    have hlo := h.own.loose
    rw [ho] at hn hm hlo hs'
    simp only [List.map_append] at hn hs'
    have fresh : ((ownRef (.owned k) (some (.slice s'))).map (·.1)).Nodup := by
      cases s' <;> simp [ownRef]
    -- Each array is one from before, or the new one.
    have mem : ∀ c ∈ owners m' Γ.flatten R.flatten, c ∈ L₁ ++ (ownRef (.owned k) (some (.slice s)) ++ L₂) ∨
        ∃ r, s' = some r ∧ c = (r.array.addr, .slice) ∧
          b.objects.length ≤ r.array.addr ∧ b.arrays.length ≤ r.array.addr := by
      intro c hc
      rw [ho'] at hc
      rcases List.mem_append.mp hc with hc | hc
      · exact .inl (List.mem_append_left _ hc)
      rcases List.mem_append.mp hc with hc | hc
      · rcases hs' with e | hs'
        · exact .inl (by rw [e] at hc; simp [hc])
        · cases s' with
          | none => cases hc
          | some r =>
            obtain rfl : c = (r.array.addr, .slice) := by simpa [ownRef] using hc
            exact .inr ⟨r, rfl, rfl, (hs' r rfl).2⟩
      · exact .inl (by simp [hc])
    refine ⟨h.own.outer, fun c hc => ⟨(h.own.fits c hc).1, Nat.lt_of_lt_of_le (h.own.fits c hc).2 hlen⟩,
      fun c hc hlt => ?_, Nat.le_trans h.own.grown hlen, ?_, fun c hc => ?_, h.own.older, h.own.apart⟩
    · rcases mem _ hc with hc | ⟨r, _, e, _, h2⟩
      · exact hlo c hc hlt
      · obtain rfl : c = r.array.addr := (Prod.mk.inj e).1
        omega
    · rw [ho']
      simp only [List.map_append]
      rcases hs' with e | hs'
      · rw [e]; exact hn
      · obtain ⟨n1, n2, n3⟩ := List.nodup_append.mp hn
        obtain ⟨_, n4, _⟩ := List.nodup_append.mp n2
        refine List.nodup_append.mpr ⟨n1, List.nodup_append.mpr ⟨fresh, n4, ?_⟩, ?_⟩
        · intro c hc c' hc' e
          cases s' with
          | none => cases hc
          | some r =>
            obtain rfl : c = r.array.addr := by simpa [ownRef] using hc
            exact (hs' r rfl).1 (List.mem_append_right _ (List.mem_append_right _ (e ▸ hc')))
        · intro c hc c' hc' e
          rcases List.mem_append.mp hc' with hc' | hc'
          · cases s' with
            | none => cases hc'
            | some r =>
              obtain rfl : c' = r.array.addr := by simpa [ownRef] using hc'
              exact (hs' r rfl).1 (List.mem_append_left _ (e ▸ hc))
          · exact n3 c hc c' (List.mem_append_right _ hc') e
    · rcases mem _ hc with hc | ⟨r, hr, rfl, h1, _⟩
      · exact hm c hc
      · subst hr
        cases hv' with | owned _ _ _ _ _ hw' => exact ⟨(hw' r rfl).1, h1⟩

/-- A new array can belong to a variable. No variable from before has it. -/
theorem State.adopt {Γ : Ctx} {R : Env} (h : State p b O m Γ E R) (hm : m <+: m') {c : Nat}
    (h1 : m.length ≤ c) (h2 : c < m'.length) : State p b (fun a => O a ∨ a = c) m' Γ E R := by
  have re : ∀ {k v w t}, Has p O m k v w t → Has p (fun a => O a ∨ a = c) m k v w t := fun h =>
    h.reown fun a ha => ⟨fun h => h.elim id fun e => by omega, .inl⟩
  have hv : ∀ {Γ E R}, Vars p O m Γ E R → Vars p (fun a => O a ∨ a = c) m Γ E R := by
    intro Γ E R h
    induction h with
    | nil hG hd hs =>
      refine .nil hG hd ⟨hs.names, hs.nodup, fun hx => ?_⟩
      obtain ⟨h1, h2, v, w, a, t, hv, hr, hl, hh, ht⟩ := hs.value hx
      exact ⟨h1, h2, v, w, a, t, hv, hr, hl, re hh, ht⟩
    | cons h1 h2 hl hv ht ha _ ih => exact .cons h1 h2 hl (re hv) ht ha ih
    | hidden _ ih => exact .hidden ih
  have hg := h.grow hm
  have hl : ∀ r ∈ R.flatten, load m' { addr := r.2.1 } = load m { addr := r.2.1 } := fun r hr => by
    obtain ⟨l, rfl⟩ := hm
    simp [load, List.getElem?_append_left (h.vars.addr r hr)]
  have hfit := (Kept.length_le b.start)
  have hbase := h.base.1.length_le
  refine ⟨(hv h.vars).mono (.of_prefix hm) hl, h.names, hg.base, h.above, fun a ha => .inl (h.own.outer a ha),
    fun a ha => ?_, hg.own.loose, hg.own.grown, hg.own.nodup, fun a ha =>
      ⟨.inl (hg.own.mine a ha).1, (hg.own.mine a ha).2⟩, fun a ha hlt => ?_, fun r hr => ?_⟩
  · rcases ha with ha | rfl
    · exact hg.own.fits a ha
    · exact ⟨by omega, h2⟩
  · rcases ha with ha | rfl
    · exact h.own.older a ha hlt
    · have := h.own.grown; omega
  · rintro (h' | h')
    · exact h.own.apart r hr h'
    · have := h.vars.addr r hr; omega

/-- A new slice can be that of a variable that owns its array. -/
theorem Made.owned {m₀ : Store} {k : Kind} {v : Eval.Val} {w : Memory.Val} {s : Ty}
    (h : Made p O m₀ k m v (w, s)) : ∃ r : Memory.SliceRef, w = .slice (some r) ∧ m₀.length ≤ r.array.addr ∧
      r.array.addr < m.length ∧ ∀ {t}, Holds p (.slice k) t → defaultType p s = some s ∧
        assignable p t (w, s) = some w ∧
        Has p (fun a => O a ∨ a = r.array.addr) m (.owned k) v w t := by
  obtain ⟨hv, r, hw, h1, h2⟩ := h
  dsimp only at hw hv h2
  subst hw
  have h3 : r.array.addr < m.length := by
    cases h2 with | owned _ _ _ _ _ hw =>
    obtain ⟨_, _, _, h, _⟩ := hw r rfl
    exact (List.getElem?_eq_some_iff.mp h).1
  refine ⟨r, rfl, h1, h3, fun {t} ht => ?_⟩
  obtain ⟨ha, _⟩ := hv.same ht
  refine ⟨?_, ha, ?_⟩
  · cases hv with | slice hu => cases s <;> simp_all [Run.defaultType]
  · cases h2 with | owned _ _ hb hr hes hw =>
    obtain ⟨u, hu, hk⟩ := ht
    exact .owned hu hk hb hr (hes.retype hk) hw

/-- No variable has an array that is newer than the state. -/
theorem State.unused {Γ : Ctx} {R : Env} (h : State p b O m Γ E R) (hm : m <+: m') {c : Nat}
    (hc : m.length ≤ c) : c ∉ (owners m' Γ.flatten R.flatten).map (·.1) ∧
      b.objects.length ≤ c ∧ b.arrays.length ≤ c := by
  have hl : ∀ r ∈ R.flatten, load m' { addr := r.2.1 } = load m { addr := r.2.1 } := fun r hr => by
    obtain ⟨l, rfl⟩ := hm
    simp [load, List.getElem?_append_left (h.vars.addr r hr)]
  refine ⟨fun hn => ?_, by have := h.base.1.length_le; omega, by have := h.own.grown; omega⟩
  rw [owners_congr hl] at hn
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hn
  have := (h.own.fits _ (h.own.mine _ hd).1).2
  omega

/-- Give a variable that owns its array a new slice. -/
theorem State.replace {Γ : Ctx} {R : Env} (h : State p b O m Γ E R) (hm : m <+: m') {x : String} {k : Kind}
    (hx : Γ.flatten.lookup x = some (.owned k)) {a : Nat} {t : Ty}
    (hr : R.flatten.lookup x = some (a, t)) {r : Memory.SliceRef} (h1 : m.length ≤ r.array.addr)
    (h2 : r.array.addr < m'.length) {v : Eval.Val}
    (hv : Has p (fun a => O a ∨ a = r.array.addr) m' (.owned k) v (.slice (some r)) t) :
    ∃ m₂, store m' { addr := a } (.slice (some r)) = some m₂ ∧ Reaches p b m₂ Γ (E.set x v) R := by
  have s := h.adopt hm h1 h2
  obtain ⟨_, _, s₀, a₀, t₀, _, _, hr₀, hl, _, _, _, _, _, _, hw, ha, hmem⟩ := s.owned hx
  obtain ⟨rfl, rfl⟩ : a = a₀ ∧ t = t₀ := by simpa [hr] using hr₀
  have hla := load_var.mp hl
  have lt := (List.getElem?_eq_some_iff.mp hla).1
  have hna : ∀ c es, m'[c]? = some (.var (.array es)) → c ≠ a := by
    rintro c es hc rfl
    rw [hla] at hc; cases hc
  have hA : Arrays (fun a => O a ∨ a = r.array.addr) m' (m'.set a (.var (.slice (some r)))) := by
    intro c v hv hc
    have : c ≠ a := by
      rcases hv with hv | ⟨es, rfl⟩
      · rintro rfl
        exact s.own.apart _ (mem_of_lookup hr) hv
      · exact hna c es hc
    rw [List.getElem?_set_ne (Ne.symm this)]; exact hc
  refine ⟨m'.set a (.var (.slice (some r))), by simp [store, hla, Memory.Val.put], _,
    s.change hx hr hl (by simp) (fun c o hc hne _ => by
      rw [List.getElem?_set_ne (Ne.symm hne)]; exact hc) (fun r' hr' => ?_)
      (load_var.mpr (by simp [lt])) (hv.mono hA) (.inr fun r' hr' => ?_)⟩
  · obtain ⟨_, _, as, h3, _⟩ := hw r' hr'
    rw [load_var.mpr (hA.array h3)]; rfl
  · cases hr'
    exact h.unused hm h1

/-! ### A struct behind a pointer -/

/-- Change the struct that a variable points to. No other variable reaches it. -/
theorem Vars.point {Γ : List (String × Kind)} {R : List (String × Nat × Ty)} (h : Vars p O m Γ E R)
    {x T : String} {ks : List (String × Kind)} {ac : Access} (hx : Γ.lookup x = some (.point T ks ac)) {a c : Nat} {t : Ty}
    (hr : R.lookup x = some (a, t)) (hl : load m { addr := a } = some (.ptr (some { addr := c })))
    (hn : ((owners m Γ R).map (·.1)).Nodup) (hO : ∀ r ∈ R, ¬ O r.2.1) (hc : O c)
    (same : ∀ d o, m[d]? = some o → d ≠ c → m'[d]? = some o) {v' : Eval.Val}
    (hv' : Has p O m' (.point T ks ac) v' (.ptr (some { addr := c })) t) :
    Vars p O m' Γ (E.set x v') R ∧ owners m' Γ R = owners m Γ R := by
  have keep : ∀ d w, ¬ O d → load m { addr := d } = some w → load m' { addr := d } = some w :=
    fun d w hd hw => load_var.mpr (same d _ (load_var.mp hw) (by rintro rfl; exact hd hc))
  have apart : ∀ {own : List Nat}, c ∉ own → KeepsOwn O own m m' := fun ho d v _ hd hv =>
    same d _ hv (by rintro rfl; exact ho (hd hc))
  induction h with
  | nil _ _ hs =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, ht⟩ := hs.value hx
    cases ht.copies
  | @cons y k' u w₀ a' t' Γ E R h1 h2 hl₀ hu ht ha h ih =>
    rw [owners_cons ht.ne_nil, hl₀, List.map_append] at hn
    obtain ⟨_, hn₂, hn₃⟩ := List.nodup_append.mp hn
    have hl₀' := keep _ _ (hO _ List.mem_cons_self) hl₀
    have hO' := fun r hr => hO r (List.mem_cons_of_mem _ hr)
    simp only [List.lookup_cons] at hx hr
    by_cases e : x = y
    · subst e
      simp only [beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at hx hr
      obtain ⟨rfl, rfl⟩ := hr
      subst hx
      obtain rfl : w₀ = .ptr (some { addr := c }) := Option.some.inj (hl₀.symm.trans hl)
      obtain ⟨h', ho⟩ := h.other (m' := m')
        (fun r hr hs => by
          obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hs
          rw [keep _ _ (hO' r hr) hw]; rfl)
        (fun r hr w hw _ => keep _ _ (hO' r hr) hw)
        (apart fun hc' => hn₃ c (by simp [ownRef]) c hc' rfl)
      refine ⟨?_, by rw [owners_cons ht.ne_nil, owners_cons ht.ne_nil, hl₀, hl₀', ho]⟩
      simp only [Eval.Env.set, beq_self_eq_true, if_true]
      exact .cons h1 h2 hl₀' hv' ht ha h'
    · simp only [beq_eq_false_iff_ne.mpr e] at hx hr
      obtain ⟨h', ho⟩ := ih hx hr hn₂ hO'
      refine ⟨?_, by rw [owners_cons ht.ne_nil, owners_cons ht.ne_nil, hl₀, hl₀', ho]⟩
      simp only [Eval.Env.set, beq_eq_false_iff_ne.mpr (Ne.symm e)]
      refine .cons h1 h2 hl₀' (hu.transfer (apart fun hc' => ?_)) ht ha h'
      exact hn₃ c hc' c (List.mem_map.mpr ⟨(c, .struct ac), owners_mem h hx hr (by simp [hl, ownRef]), rfl⟩) rfl
  | @hidden y _ _ _ _ h ih =>
    simp only [List.lookup_cons] at hx
    by_cases e : x = y
    · subst e; simp at hx
    · simp only [beq_eq_false_iff_ne.mpr e] at hx
      obtain ⟨h', ho⟩ := ih hx hr hn hO
      refine ⟨?_, ho⟩
      simp only [Eval.Env.set, beq_eq_false_iff_ne.mpr (Ne.symm e)]
      exact .hidden h'

/-- What `State` says about a variable that points to its struct. -/
theorem State.pointed {Γ : Ctx} {R : Env} (h : State p b O m Γ E R) {x T : String} {ks : List (String × Kind)}
    {ac : Access} (hx : Γ.flatten.lookup x = some (.point T ks ac)) : ∃ vs ws ts a c, E.lookup x = some (.strct vs) ∧
      R.flatten.lookup x = some (a, .ptr (.named T)) ∧ load m { addr := a } = some (.ptr (some { addr := c })) ∧
      x ≠ "_" ∧ under p (.named T) = some (.strct ts) ∧ m[c]? = some (.var (.strct ws)) ∧
      HasFields p O m ks vs ws ts ∧ O c ∧ b.Mine (c, .struct ac) := by
  obtain ⟨h1, _, v, w, a, t, hE, hR, hl, hh, _⟩ := h.vars.find hx (by simp)
  cases hh with | point ht hu hc hf hO =>
  subst ht
  exact ⟨_, _, _, _, _, hE, hR, hl, h1, hu, hc, hf, hO,
    (h.own.mine (_, .struct ac) (owners_mem h.vars hx hR (by simp [hl, ownRef]))).2⟩

/-- `Vars.point` for the state. -/
theorem State.point {Γ : Ctx} {R : Env} (h : State p b O m Γ E R) {x T : String} {ks : List (String × Kind)}
    (hx : Γ.flatten.lookup x = some (.point T ks ac)) (hac : ac ≠ .read) {a c : Nat} {t : Ty} (hr : R.flatten.lookup x = some (a, t))
    (hl : load m { addr := a } = some (.ptr (some { addr := c }))) (hlen : m.length ≤ m'.length)
    (same : ∀ d o, m[d]? = some o → d ≠ c → m'[d]? = some o) {vs : List (String × Eval.Val)}
    {ws : List (String × Memory.Val)} {ts : List (String × Ty)} (hu : under p (.named T) = some (.strct ts))
    (hc : m'[c]? = some (.var (.strct ws))) (hf : HasFields p O m' ks vs ws ts) :
    State p b O m' Γ (E.set x (.strct vs)) R := by
  obtain ⟨_, _, _, a', c', _, hr', hl', _, _, hc', _, hO, hge⟩ := h.pointed hx
  obtain ⟨rfl, rfl⟩ : a = a' ∧ t = .ptr (.named T) := by simpa [hr] using hr'
  obtain rfl : c = c' := by simpa [hl] using hl'
  obtain ⟨hv, ho⟩ := h.vars.point hx hr hl h.own.nodup h.own.apart hO same (.point rfl hu hc hf hO)
  refine ⟨hv, h.names, ⟨fun d o hd => ?_, fun d es hd he => ?_⟩, h.above, h.own.keep hlen ho h.own.apart⟩
  · obtain ⟨o', h1, h2, h3⟩ := h.base.1 d o hd
    have := (List.getElem?_eq_some_iff.mp hd).1
    by_cases e : d = c
    · subst e
      exact ⟨_, hc, fun hn => (hn (List.mem_append_left _ (by
        cases ac with
        | made => exact absurd hge (by simp [Base.Mine]; omega)
        | lent => simpa [Base.Mine] using hge
        | read => exact absurd rfl hac))).elim,
        fun _ _ => ⟨_, rfl⟩⟩
    · exact ⟨o', same d o' h1 e, h2, h3⟩
  · have h1 := h.base.2 d es hd he
    refine same d _ h1 ?_
    rintro rfl
    rw [hc'] at h1
    cases h1

/-- Assign to a field of the struct that a variable points to. -/
theorem State.assignPoint {Γ : Ctx} {R : Env} (h : State p b O m Γ E R) {x f T : String}
    {ks : List (String × Kind)} {k k' : Kind} (hx : Γ.flatten.lookup x = some (.point T ks ac))
    (hac : ac ≠ .read) (hd : (ks.map (·.1)).Nodup) (hf : ks.lookup f = some k) {a c : Nat} {t : Ty}
    (hr : R.flatten.lookup x = some (a, t)) (hl : load m { addr := a } = some (.ptr (some { addr := c })))
    {v : Eval.Val} {w : Memory.Val} {s : Ty} (hv : Has p O m k' v w s) (hk : Takes k k') :
    ∃ vs ts u m', E.lookup x = some (.strct vs) ∧ (vs.lookup f).isSome ∧
      under p (.named T) = some (.strct ts) ∧ ts.lookup f = some u ∧
      Operand.assign p (.target (some { addr := c }) [.field f] u) (w, s) m = some (.ok (), m') ∧
      State p b O m' Γ (E.set x (.strct (vs.map fun (g, u) => (g, if g == f then v else u)))) R := by
  obtain ⟨vs, ws, ts, a', c', hE, hr', hl', _, hu, hc, hfs, hO, _⟩ := h.pointed hx
  obtain ⟨rfl, rfl⟩ : a = a' ∧ t = .ptr (.named T) := by simpa [hr] using hr'
  obtain rfl : c = c' := by simpa [hl] using hl'
  obtain ⟨v₁, w₁, u, hv₁, hw₁, hT, hTs, _⟩ := hfs.lookup hf
  obtain ⟨ws', hw, hfs'⟩ := hfs.set hd hf (v := v) (w := stored (w, s)) fun t ht => (hv.assignable hk ht.holds).2
  have lt := (List.getElem?_eq_some_iff.mp hc).1
  refine ⟨vs, ts, u, m.set c (.var (.strct ws')), hE, by simp [hv₁], hu, hT, ?_,
    h.point hx hac hr hl (by simp) (fun d o hd' hne => by rw [List.getElem?_set_ne (Ne.symm hne)]; exact hd') hu
      (by simp [lt]) (hfs'.any _)⟩
  have hs : store m { addr := c, path := [.field f] } (stored (w, s)) = some (m.set c (.var (.strct ws'))) := by
    simp [store, hc, Memory.Val.put, Memory.Val.child, hw₁, Memory.Val.setChild, hw]
  simp [Operand.assign, Operand.locate, partOf, Part.steps, ofRes, writes, ofOption, bind_apply,
    (hv.assignable hk hTs.holds).1, hs, Core.Res.andThen]
  rfl

/-! ### `append` and `x[i] = e` -/

theorem set_eq_self {α : Type} {l : List α} {i : Nat} {a : α} (h : l[i]? = some a) : l.set i a = l := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp h
  exact List.set_getElem_self hi

theorem place_whole {s : Memory.SliceRef} (hp : s.array.path = []) (h0 : s.offset = 0) (i : Nat) :
    s.place i = { s.array with path := [.elem i] } := by
  simp [Memory.SliceRef.place, hp, h0]

theorem store_elem {s : Memory.SliceRef} (hp : s.array.path = []) (h0 : s.offset = 0) {i : Nat}
    {as : List Memory.Val} (ha : m[s.array.addr]? = some (.var (.array as))) (hi : i < as.length)
    (w : Memory.Val) : store m (s.place i) w = some (m.set s.array.addr (.var (.array (as.set i w)))) := by
  simp [place_whole hp h0, store, ha, Memory.Val.put, Memory.Val.child, Memory.Val.setChild, hi]

/-- `append` with enough capacity. -/
theorem writeFrom_whole {s : Memory.SliceRef} (hp : s.array.path = []) (h0 : s.offset = 0) :
    ∀ {us : List Memory.Val} {i : Nat} {as : List Memory.Val} {m : Store},
      m[s.array.addr]? = some (.var (.array as)) → i + us.length ≤ as.length →
      ∃ as', Memory.writeFrom m s i us = some (m.set s.array.addr (.var (.array as'))) ∧
        as'.length = as.length ∧ as'.take (i + us.length) = as.take i ++ us
  | [], i, as, m, ha, _ => ⟨as, by rw [Memory.writeFrom, set_eq_self ha], rfl, by simp⟩
  | u :: us, i, as, m, ha, hi => by
    simp only [List.length_cons] at hi
    have lt := (List.getElem?_eq_some_iff.mp ha).1
    obtain ⟨as', h1, h2, h3⟩ := writeFrom_whole hp h0 (us := us) (i := i + 1) (as := as.set i u)
      (m := m.set s.array.addr (.var (.array (as.set i u)))) (by simp [lt]) (by simp; omega)
    refine ⟨as', ?_, by simpa using h2, ?_⟩
    · rw [Memory.writeFrom, store_elem hp h0 ha (by omega)]
      simp only [Option.bind_eq_bind, Option.bind_some, h1, List.set_set]
    · rw [show i + (u :: us).length = i + 1 + us.length by simp; omega, h3, List.take_add_one]
      simp [List.take_set_of_le, List.getElem?_set_self (show i < as.length by omega)]

theorem Backing.elems {s : Option Memory.SliceRef} {ws : List Memory.Val} (h : Backing m s ws) :
    Memory.elems m s = some ws := by
  cases s with
  | none => obtain rfl : ws = [] := h; rfl
  | some s =>
    have hi := h.index
    obtain ⟨_, hl, _⟩ := h
    simp only [Memory.elems]
    have key : ∀ n ≤ ws.length, (List.range n).mapM (fun i => load m (s.place i)) = some (ws.take n) := by
      intro n
      induction n with
      | zero => intro _; rfl
      | succ n ih =>
        intro hn
        obtain ⟨l, h1, h2⟩ := (hi n).1 (by omega)
        have : l = s.place n := by
          simp only [Memory.elemPlace] at h1
          rw [if_pos (by omega)] at h1
          simpa [Core.Res.ok] using h1.symm
        subst this
        rw [List.range_succ, List.mapM_append, ih (by omega)]
        have hg : ws[n]? = some ws[n] := List.getElem?_eq_getElem (by omega)
        have hl : load m (s.place n) = some ws[n] := by simpa [hg] using h2
        simp only [List.mapM_cons, List.mapM_nil, hl, List.take_add_one, hg]
        rfl
    rw [hl, key _ (Nat.le_refl _), List.take_length]

theorem HasElems.set {k : Kind} {t : Ty} {v : Eval.Val} {w : Memory.Val} (hv : Has p O m k v w t) :
    ∀ {vs : List Eval.Val} {ws : List Memory.Val} (i : Nat), HasElems p O m k t vs ws →
      HasElems p O m k t (vs.set i v) (ws.set i w)
  | [], _, _, .nil => .nil
  | _ :: _, _, 0, .cons _ h => .cons hv h
  | _ :: _, _, i + 1, .cons h₀ h => .cons h₀ (h.set hv i)

/-- `x = append(x, …)`, when the values are there. -/
theorem State.append {Γ : Ctx} {R : Env} (h : State p b O m Γ E R) {x : String} {k : Kind}
    (hx : Γ.flatten.lookup x = some (.owned k)) {vs vs' : List Eval.Val} {a : Nat} {t u : Ty}
    {s : Option Memory.SliceRef} (hE : E.lookup x = some (.slice vs))
    (hr : R.flatten.lookup x = some (a, t)) (hl : load m { addr := a } = some (.slice s))
    (hu : under p t = some (.slice u)) {us : List Memory.Val} (hes : HasElems p O m k u vs' us)
    (hrange : InRange (vs ++ vs').length) (z : Memory.Val) (spare : Nat) :
    ∃ s' m₁ m₂, Memory.append m z spare s us = some (s', m₁) ∧
      store m₁ { addr := a } (.slice s') = some m₂ ∧
      Reaches p b m₂ Γ (E.set x (.slice (vs ++ vs'))) R := by
  obtain ⟨vs₀, ws, s₀, a₀, t₀, u₀, hE₀, hr₀, hl₀, _, hu₀, hk, hb, _, hes₀, hw, ha, _⟩ := h.owned hx
  obtain ⟨rfl, rfl⟩ : a = a₀ ∧ t = t₀ := by simpa [hr] using hr₀
  obtain rfl : s = s₀ := by simpa [hl] using hl₀
  obtain rfl : vs = vs₀ := by simpa [hE] using hE₀
  obtain rfl : u = u₀ := by simpa [hu] using hu₀
  have hall := hes₀.append hes
  have hlen := hb.length
  have hla := load_var.mp hl
  have lt := (List.getElem?_eq_some_iff.mp hla).1
  unfold Memory.append
  by_cases hc : Memory.sliceLen s + us.length ≤ Memory.sliceCap s
  · rw [if_pos hc]
    cases s with
    | none =>
      obtain rfl : us = [] := by
        cases us with
        | nil => rfl
        | cons => simp [Memory.sliceCap] at hc
      obtain rfl : ws = [] := hb
      have e : m.set a (.var (.slice none)) = m := set_eq_self hla
      refine ⟨none, m, m, rfl, by simp [store, hla, Memory.Val.put, e], O,
        h.change hx hr hl (Nat.le_refl _) (fun _ _ h _ _ => h) (fun _ h => by cases h) hl ?_ (.inl rfl)⟩
      exact .owned hu hk rfl hrange (by simpa using hall) (fun _ h => by cases h)
    | some r =>
      obtain ⟨hO, h0, as, has, hcap⟩ := hw r rfl
      obtain ⟨hp, hrl, _, as₁, has₁, htake⟩ := hb
      obtain rfl : as = as₁ := by simpa [has] using has₁
      obtain ⟨as', h1, h2, h3⟩ := writeFrom_whole (us := us) (i := r.len) hp h0 has (by
        simp only [Memory.sliceLen, Memory.sliceCap] at hc; omega)
      have hne : a ≠ r.array.addr := by
        rintro rfl
        rw [hla] at has; cases has
      have hna := (List.getElem?_eq_some_iff.mp has).1
      simp only [h1, Option.bind_eq_bind, Option.bind_some]
      refine ⟨_, _, (m.set r.array.addr (.var (.array as'))).set a
          (.var (.slice (some { r with len := r.len + us.length }))), rfl, by
        simp [store, List.getElem?_set_ne (Ne.symm hne), hla, Memory.Val.put], O, ?_⟩
      have harr : ((m.set r.array.addr (.var (.array as'))).set a
          (.var (.slice (some { r with len := r.len + us.length }))))[r.array.addr]? =
            some (.var (.array as')) := by
        rw [List.getElem?_set_ne hne]; simp [hna]
      have share : Shares O m O ((m.set r.array.addr (.var (.array as'))).set a
          (.var (.slice (some { r with len := r.len + us.length })))) := fun c es hn hc => ⟨hn, by
        rw [List.getElem?_set_ne (by rintro rfl; rw [hla] at hc; cases hc),
          List.getElem?_set_ne (by rintro rfl; exact hn hO)]
        exact hc⟩
      refine h.change (s' := some { r with len := r.len + us.length }) hx hr hl (by simp) (fun c o hc h1 h2 => ?_) (fun r' hr' => ?_)
        (load_var.mpr (by simp [lt])) ?_ (.inl rfl)
      · rw [List.getElem?_set_ne (Ne.symm h1), List.getElem?_set_ne (Ne.symm (h2 r rfl))]
        exact hc
      · cases hr'
        rw [load_var.mpr harr]; rfl
      · refine .owned hu hk ⟨hp, by simp [hrl], ?_, as', harr, ?_⟩ hrange (hall.share hk share) fun s hs => ?_
        · simpa [Memory.sliceLen, Memory.sliceCap] using hc
        · rw [h0, List.drop_zero] at htake
          simp only [h0, List.drop_zero, h3, htake]
        · cases hs
          exact ⟨hO, h0, as', harr, by simp [hcap, h2]⟩
  · rw [if_neg hc, hb.elems]
    simp only [Option.bind_eq_bind, Option.bind_some]
    have hle : Memory.sliceLen s + us.length ≤ (ws ++ us ++ List.replicate spare z).length := by
      simp; omega
    obtain ⟨hm, hb'⟩ := newSlice_backing m _ hle
    have hfst : (Memory.newSlice m (ws ++ us ++ List.replicate spare z) (Memory.sliceLen s + us.length)).1.array.addr
      = m.length := rfl
    obtain ⟨m₂, h1, h2⟩ := h.replace hm hx hr (r := (Memory.newSlice m (ws ++ us ++ List.replicate spare z)
        (Memory.sliceLen s + us.length)).1) (v := .slice (vs ++ vs')) (by rw [hfst]; exact Nat.le_refl _)
      (by rw [hfst]; simp [Memory.newSlice, Memory.alloc]) (by
        refine .owned hu hk hb' hrange ?_ fun s hs => ?_
        · rw [List.take_left' (by simp [hlen])]
          refine hall.share hk fun c es hn hc => ⟨?_, (Arrays.of_prefix (O := O) hm).array hc⟩
          rintro (h | h)
          · exact hn h
          · exact absurd (List.getElem?_eq_some_iff.mp hc).1 (by rw [h]; exact Nat.lt_irrefl _)
        · cases hs
          exact ⟨.inr rfl, rfl, _, by simp [Memory.newSlice, Memory.alloc], rfl⟩)
    exact ⟨_, _, m₂, rfl, h1, h2⟩

/-- `x[i] = e`, when the index and the value are there. -/
theorem State.setElem {Γ : Ctx} {R : Env} (h : State p b O m Γ E R) {x : String} {k : Kind}
    (hx : Γ.flatten.lookup x = some (.owned k)) {vs : List Eval.Val} {a : Nat} {t u : Ty}
    {s : Option Memory.SliceRef} (hE : E.lookup x = some (.slice vs))
    (hr : R.flatten.lookup x = some (a, t)) (hl : load m { addr := a } = some (.slice s))
    (hu : under p t = some (.slice u)) {v : Eval.Val} {w : Memory.Val} (hv : Has p O m k v w u) (i : Int) :
    (0 ≤ i ∧ i.toNat < vs.length → ∃ l m₂, Memory.elemPlace s i = .ok l ∧ store m l w = some m₂ ∧
      State p b O m₂ Γ (E.set x (.slice (vs.set i.toNat v))) R) ∧
    (¬ (0 ≤ i ∧ i.toNat < vs.length) → Memory.elemPlace s i = .fail .indexOutOfRange) := by
  obtain ⟨vs₀, ws, s₀, a₀, t₀, u₀, hE₀, hr₀, hl₀, _, hu₀, hk, hb, hrange, hes, hw, ha, _⟩ := h.owned hx
  obtain ⟨rfl, rfl⟩ : a = a₀ ∧ t = t₀ := by simpa [hr] using hr₀
  obtain rfl : s = s₀ := by simpa [hl] using hl₀
  obtain rfl : vs = vs₀ := by simpa [hE] using hE₀
  obtain rfl : u = u₀ := by simpa [hu] using hu₀
  have hlen := hes.get.1
  refine ⟨fun hi => ?_, fun hi => (hb.index i).2 (by omega)⟩
  cases s with
  | none =>
    obtain rfl : ws = [] := hb
    simp at hlen
    simp [hlen] at hi
  | some r =>
    obtain ⟨hO, h0, as, has, hcap⟩ := hw r rfl
    obtain ⟨hp, hrl, hle, as₁, has₁, htake⟩ := hb
    obtain rfl : as = as₁ := by simpa [has] using has₁
    have hla := load_var.mp hl
    have hna := (List.getElem?_eq_some_iff.mp has).1
    have hne : a ≠ r.array.addr := by
      rintro rfl
      rw [hla] at has; cases has
    refine ⟨r.place i.toNat, _, by simp only [Memory.elemPlace]; rw [if_pos (by omega)],
      store_elem hp h0 has (by omega) w, ?_⟩
    have harr : (m.set r.array.addr (.var (.array (as.set i.toNat w))))[r.array.addr]? =
        some (.var (.array (as.set i.toNat w))) := by simp [hna]
    refine h.change hx hr hl (by simp) (fun c o hc _ h2 => ?_) (fun r' hr' => ?_)
      (load_var.mpr (by rw [List.getElem?_set_ne (Ne.symm hne)]; exact hla)) ?_ (.inl rfl)
    · rw [List.getElem?_set_ne (Ne.symm (h2 r rfl))]; exact hc
    · cases hr'
      rw [load_var.mpr harr]; rfl
    · refine .owned hu hk ⟨hp, by simpa using hrl, hle, _, harr, ?_⟩ (by simpa using hrange)
        ((hes.set hv i.toNat).share hk fun c es hn hc => ⟨hn, by
          rw [List.getElem?_set_ne (by rintro rfl; exact hn hO)]; exact hc⟩) fun s hs => ?_
      · rw [h0, List.drop_zero] at htake ⊢
        rw [List.take_set, htake]
      · cases hs
        exact ⟨hO, h0, _, harr, by simp [hcap]⟩

/-! ### The statements -/

variable {S : Sigs} {κ : List Kind}

/-- What still belongs to one variable in a `return`: the structs, and what belongs to
the callers. -/
def Base.kept (b : Base p G) (O : Nat → Prop) (m : Store) (a : Nat) : Prop :=
  b.outer a ∨ O a ∧ ∀ es, m[a]? ≠ some (.var (.array es))

theorem State.kept_fewer {Γ : Ctx} {R : Env} (h : State p b O m Γ E R) (a : Nat) (ha : b.kept O m a) : O a :=
  ha.elim (h.own.outer a) (·.1)

/-- In a `return`, no variable of the function owns an array. -/
theorem State.frozen {Γ : Ctx} {R : Env} (h : State p b O m Γ E R) :
    EnvAgrees p (b.kept O m) G Γ.frozen m E R := by
  have env := h.env
  have fewer := h.kept_fewer
  refine ⟨⟨env.1.1, fun a ha => env.1.2 a (fewer a ha)⟩, fun x => ?_, fun x k hx => ?_, fun x k r hs hx hk => ?_⟩
  · have := env.2.1 x
    unfold Ctx.frozen
    cases hx : Γ.flatten.lookup x with
    | none => simpa [hx] using this
    | some k =>
      simp only [hx, Option.map_some] at this ⊢
      intro hk
      obtain ⟨h1, v, w, a, t, hE, hR, hl, hh⟩ := this (by rintro rfl; exact hk rfl)
      refine ⟨h1, v, w, a, t, hE, hR, hl, ?_⟩
      cases k with
      | owned k =>
        cases hh with | @owned _ _ _ r _ _ hu ht hb hr hes hw =>
        refine .slice hu ht hb hr (hes.share ht (.fewer fewer)) fun s hs hn => ?_
        subst hs
        rw [find_eq] at hR
        have h1 : b.objects.length ≤ s.array.addr := (h.own.mine (s.array.addr, .slice) (owners_mem h.vars hx hR (by simp [hl, ownRef]))).2
        rcases hn with hn | ⟨_, hn⟩
        · have h2 := (b.fits _ hn).2
          omega
        · obtain ⟨_, _, _, _, h3, _⟩ := hb
          exact hn _ h3
      | held k r =>
        cases hh with | held hu ht hb hr hes hw =>
        refine .slice hu ht hb hr (hes.share ht (.fewer fewer)) fun s hs hn => ?_
        subst hs
        rw [find_eq] at hR
        have h1 : b.objects.length ≤ s.array.addr := (h.own.mine (s.array.addr, .held) (owners_mem h.vars hx hR (by simp [hl, ownRef]))).2
        rcases hn with hn | ⟨_, hn⟩
        · have h2 := (b.fits _ hn).2
          omega
        · obtain ⟨_, _, _, _, h3, _⟩ := hb
          exact hn _ h3
      | point T ks =>
        cases hh with | point ht hu hc h' hO =>
        exact .point ht hu hc (h'.any m) (.inr ⟨hO, fun es he => by simp [hc] at he⟩)
      | nil => exact absurd rfl hk
      | _ => exact hh.fewer rfl fewer
  · obtain ⟨h1, h2, h3, h4, h5⟩ := env.2.2.1 x k hx
    obtain ⟨_, hk, _⟩ := h.names.shared (fun d hd r hr => (h.above d hd r hr).2) hx
    refine ⟨?_, h2, h3, h4, h5⟩
    simp only [Ctx.frozen, h1, Option.map_some]
    cases k <;> first | rfl | cases hk
  · obtain ⟨k', hx', rfl⟩ := Option.map_eq_some_iff.mp hx
    exact env.2.2.2 x k' r hs hx' (by rintro rfl; exact hk rfl)

/-- An expression whose value the code uses. -/
theorem State.uses {q : Eval.Program} {f : Nat} {b : Base p S.start} (calls : CallsAgree p q S f) {Γ : Ctx} {R : Env}
    (s : State p b O m Γ E R) {e : Expr} {k : Kind} (h : Uses S Γ e k) :
    ∃ n, Evals p O k m (Eval.eval q f E e) (eval p n R e) := by
  rcases h with h | ⟨hk, h⟩
  · exact eval_agrees calls h s.env
  · obtain ⟨n, h⟩ := eval_agrees calls h s.frozen
    refine ⟨n, ?_⟩
    rcases hx : Eval.eval q f E e with _ | v | v <;> rw [hx] at h
    · trivial
    · exact h
    · obtain ⟨w, m', h, hv, hm⟩ := h
      exact ⟨w, m', h, hv.any hk m', hm⟩

theorem State.uses_multi {q : Eval.Program} {f : Nat} {b : Base p S.start} (calls : CallsAgree p q S f) {Γ : Ctx} {R : Env}
    (s : State p b O m Γ E R) {e : Expr} {k : Kind} (h : Uses S Γ e k) :
    ∃ n, Runs (fun m v ws => ∃ w t, ws = [(w, t)] ∧ Has p O m k v w t) m (Eval.eval q f E e)
      (evalMulti p n R [e]) := by
  rcases h with h | ⟨hk, h⟩
  · exact evalMulti_agrees calls s.env h
  · obtain ⟨n, h⟩ := evalMulti_agrees calls s.frozen h
    refine ⟨n, ?_⟩
    rcases hx : Eval.eval q f E e with _ | v | v <;> rw [hx] at h
    · trivial
    · exact h
    · obtain ⟨ws, m', h, ⟨w, t, e, hv⟩, hm⟩ := h
      exact ⟨ws, m', h, ⟨w, t, e, hv.any hk m'⟩, hm⟩

/-- A literal or a call of `make` gives a new array. -/
theorem made_agrees {S : Sigs} {q : Eval.Program} {f : Nat} (calls : CallsAgree p q S f)
    {Γ : String → Option Kind} {R : Env} (env : EnvAgrees p O S.start Γ m E R) {e : Expr} {k : Kind}
    (hn : makesArray e) (h : Basic S Γ e (.slice k)) :
    ∃ n, Runs (fun m' v ws => ∃ w, ws = [w] ∧ Made p O m k m' v w) m (Eval.eval q f E e) (evalMulti p n R [e]) := by
  have key : ∃ n, Runs (Made p O m k) m (Eval.eval q f E e) (eval p n R e) := by
    cases h with
    | slice h1 h2 h3 h4 h5 =>
      exact literal_agrees calls env h1 h2 h3 h4 (fun i h h' _ env => eval_agrees calls (h4 i h h') env) h5
    | sliceKeyed h1 h2 h3 h4 h5 h6 h7 =>
      exact keyed_literal_agrees calls env h1 h2 h3 h4 h5 h6 (fun i h h' _ env => eval_agrees calls (h6 i h h') env) h7
    | make h1 h2 h3 h4 h5 h6 h7 h8 =>
      exact make_agrees calls env h1 h2 h3 h4 h5 h6 (fun i h h' _ env => eval_agrees calls (h7 i h h') env) h8
    | call _ _ _ h1 h2 hb =>
      -- A function of the package does not take a type.
      unfold makesArray at hn
      split at hn
      · next h => cases h
      · next h =>
        cases h
        cases hb 0 (by simp) (by simp only [List.length_cons] at h1; omega)
      · cases hn
    | convert _ _ he =>
      unfold makesArray at hn
      split at hn
      · next h => cases h
      · next h =>
        cases h
        cases he
      · cases hn
    | _ => cases hn
  obtain ⟨n, h⟩ := key
  rcases hx : Eval.eval q f E e with _ | e | v <;> rw [hx] at h
  · exact ⟨0, trivial⟩
  · obtain ⟨e, m', h, hp⟩ := h
    obtain ⟨n', h⟩ := multi_of_eval R _ _ _ _ h
    exact ⟨n', e, m', h, hp⟩
  · obtain ⟨w, m', h, hv, hm⟩ := h
    obtain ⟨n', h⟩ := multi_of_eval R _ _ _ _ h
    exact ⟨n', _, m', h, ⟨w, rfl, hv⟩, hm⟩

/-- The arguments of `append` take the type of the elements. -/
theorem Vals.elems {k : Kind} {u : Ty} (hk : HoldsElem p k u) : ∀ {n : Nat} {vs : List Eval.Val} {ws : List TVal},
    Vals p O m (List.replicate n k) vs ws →
      ∃ us, ws.mapM (Run.assignable p u) = some us ∧ HasElems p O m k u vs us
  | 0, _, _, h => by cases h; exact ⟨[], rfl, .nil⟩
  | n + 1, _, _, h => by
    rw [List.replicate_succ] at h
    cases h with | cons ht hv h =>
    obtain ⟨us, h1, h2⟩ := h.elems hk
    obtain ⟨ha, hh⟩ := hv.assignable ht hk.holds
    exact ⟨_, by simp only [List.mapM_cons, ha, h1]; rfl, .cons hh h2⟩

end tolean.Go.Run
