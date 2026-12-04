import tolean.TypeScript.Syntax.ScanObs

namespace tolean.TypeScript.Syntax

/-- Prefix tokens stay outside both source boundaries. Only their follow
tests and arrow heads can distinguish the two continuations. -/
theorem scopedCloseObs_context {initial final : List Nat} {a b : Nat}
    {src print : List (TokenKind × Bool)} (ha : a ≤ src.length) (hb : b ≤ print.length)
    (ht : ∀ depth, scopedCloseObs initial a depth src = false →
      scopedCloseObs final b depth print = false)
    (hf : ∀ before, followObs (before ++ src) = false → followObs (before ++ print) = false)
    (hk : Parse.blockArrowProbeHead (print.map Prod.fst).head? = true →
      Parse.blockArrowProbeHead (src.map Prod.fst).head? = true) :
    ∀ before depth, scopedCloseObs initial a depth (before ++ src) = false →
      scopedCloseObs final b depth (before ++ print) = false
  | [], depth, h => ht depth h
  | (kind, nl) :: before, depth, h => by
    have ih := fun d => scopedCloseObs_context ha hb ht hf hk before d
    have hsa : ¬(before ++ src).length < a := by simp only [List.length_append]; omega
    have hpb : ¬(before ++ print).length < b := by simp only [List.length_append]; omega
    have hf' := hf before
    simp only [List.cons_append, scopedCloseObs, if_neg hsa, if_neg hpb] at h ⊢
    split at h <;> simp_all
    all_goals cases before <;> simp_all

theorem scopedCloseObs_insertSemiBefore {pending : List Nat} {boundary : Nat}
    {x : TokenKind × Bool} {rest : List (TokenKind × Bool)}
    (hb : boundary ≤ (x :: rest).length)
    (hx : ∀ r, followObs (x :: r) = true)
    (hi : Parse.typeArgumentFollowStartsExpression (.keyword "import") (some x.1) = false) :
    ∀ before depth,
      scopedCloseObs pending boundary depth (before ++ x :: rest) = false →
      scopedCloseObs pending boundary depth (before ++ (.punct ";", false) :: x :: rest) = false := by
  apply scopedCloseObs_context hb (by simp only [List.length_cons] at hb ⊢; omega)
  · intro depth h
    change (if depth == 0 then false else scopedCloseObs pending boundary depth (x :: rest)) = false
    split <;> simp_all
  · intro before h
    exact followObs_replace hx hi (.punct ";", false) (x :: rest) before rest h
  · simp [Parse.blockArrowProbeHead]

theorem scopedCloseObs_drop {pending : List Nat} {a b : Nat}
    {x y : TokenKind × Bool} {rest : List (TokenKind × Bool)}
    (ha : a ≤ (x :: y :: rest).length) (hb : b ≤ (y :: rest).length)
    (ht : ∀ depth, scopedCloseObs pending a depth (x :: y :: rest) = false →
      scopedCloseObs pending b depth (y :: rest) = false)
    (hx : ∀ r, followObs (x :: r) = true)
    (hi : Parse.typeArgumentFollowStartsExpression (.keyword "import") (some x.1) = false)
    (hk : Parse.blockArrowProbeHead (some y.1) = true →
      Parse.blockArrowProbeHead (some x.1) = true) :
    ∀ before depth, scopedCloseObs pending a depth (before ++ x :: y :: rest) = false →
      scopedCloseObs pending b depth (before ++ y :: rest) = false := by
  apply scopedCloseObs_context ha hb ht
  · intro before h
    exact followObs_replace hx hi y rest before (y :: rest) h
  · simpa using hk

theorem scopedCloseObs_insertEnd {last : TokenKind} {pending : List Nat} {boundary : Nat}
    {x : TokenKind × Bool} {r : List (TokenKind × Bool)}
    (hb : boundary ≤ (x :: r).length)
    (hgt : last = .punct ">" → followObs (x :: r) = true) :
    ∀ (before : List (TokenKind × Bool)) (d : Nat),
      ((before.map Prod.fst).getLast? = some last ∧ NoGtImport (before.map Prod.fst)) ∨ before = [] →
      scopedCloseObs pending boundary d (before ++ x :: r) = false →
      scopedCloseObs pending boundary d (before ++ (.punct ";", false) :: x :: r) = false
  | [], d, _, h => by
    change (if d == 0 then false else scopedCloseObs pending boundary d (x :: r)) = false
    split <;> simp_all
  | (k, nl) :: bs, d, hl, h => by
    obtain ⟨hl, hni⟩ := hl.resolve_right (by simp)
    have hl' : ((bs.map Prod.fst).getLast? = some last ∧ NoGtImport (bs.map Prod.fst)) ∨ bs = [] := by
      cases bs with
      | nil => exact .inr rfl
      | cons b bs => exact .inl ⟨by simpa using hl, hni.tail⟩
    have hgk : k = .punct ">" → last = .punct ">" ∨ bs ≠ [] := by
      intro hk
      cases bs with
      | nil => left; simpa using (show k = last by simpa using hl).symm.trans hk
      | cons _ _ => exact .inr (by simp)
    have hgb : k = .punct ">" →
        ((bs.map Prod.fst).getLast? = some last ∧ NoGtImport (.punct ">" :: bs.map Prod.fst)) ∨ bs = [] := by
      intro hk
      cases bs with
      | nil => exact .inr rfl
      | cons b bs =>
        left
        refine ⟨by simpa [List.getLast?_cons_cons] using hl, ?_⟩
        subst hk
        simpa using hni
    have ih := fun d' => scopedCloseObs_insertEnd (pending := pending) hb hgt bs d' hl'
    have hf := fun hk => followObs_insertEnd hgt bs (hgb hk) (hgk hk)
    have hbound : ¬(bs ++ x :: r).length < boundary := by
      simp only [List.length_append] at *; omega
    have hbound' : ¬(bs ++ (.punct ";", false) :: x :: r).length < boundary := by
      simp only [List.length_append, List.length_cons] at *; omega
    simp only [List.cons_append, scopedCloseObs, if_neg hbound, if_neg hbound'] at h ⊢
    split <;> simp_all
    all_goals cases bs <;> simp_all [Parse.blockArrowProbeHead]

/-- A consumed source fragment prints before the remaining source boundary.
Its entry and exit marker lists may differ. -/
def PendingStep (initial final : List Nat) (a b rest : List (TokenKind × Bool)) : Prop :=
  ∀ before depth,
    scopedCloseObs initial (a ++ rest).length depth (before ++ a ++ rest) = false →
      scopedCloseObs final rest.length depth (before ++ b ++ rest) = false

theorem PendingStep.append {initial middle final : List Nat}
    {a b c d rest : List (TokenKind × Bool)}
    (hab : PendingStep initial middle a b (c ++ rest))
    (hcd : PendingStep middle final c d rest) :
    PendingStep initial final (a ++ c) (b ++ d) rest := by
  intro before depth h
  have h' := hab before depth (by simpa only [List.append_assoc] using h)
  simpa only [List.append_assoc] using
    hcd (before ++ b) depth (by simpa only [List.append_assoc] using h')

theorem PendingStep.mono_final {initial middle final : List Nat}
    {a b rest : List (TokenKind × Bool)} (h : PendingStep initial middle a b rest)
    (hp : ∀ p ∈ middle, p ∈ final) : PendingStep initial final a b rest :=
  fun before depth hs => scopedCloseObs_pending_mono hp _ _ _ (h before depth hs)

theorem scopedCloseObs_prefix_boundary_congr {pending : List Nat} {a b : Nat}
    {ts : List (TokenKind × Bool)} (ha : a ≤ ts.length) (hb : b ≤ ts.length)
    (h : ∀ d, scopedCloseObs pending a d ts = scopedCloseObs pending b d ts) :
    ∀ before d, scopedCloseObs pending a d (before ++ ts) =
      scopedCloseObs pending b d (before ++ ts)
  | [], d => h d
  | _ :: before, d => by
    have ih := fun d' => scopedCloseObs_prefix_boundary_congr ha hb h before d'
    have hba : ¬(before ++ ts).length < a := by simp only [List.length_append]; omega
    have hbb : ¬(before ++ ts).length < b := by simp only [List.length_append]; omega
    simp only [List.cons_append, scopedCloseObs, if_neg hba, if_neg hbb]
    split <;> simp_all

theorem scopedCloseObs_noArrow {pending : List Nat} {rest : List (TokenKind × Bool)} :
    ∀ a : List (TokenKind × Bool), (∀ t ∈ a, t.1 ≠ .punct "=>") →
      ∀ d, scopedCloseObs pending (a ++ rest).length d (a ++ rest) =
        scopedCloseObs pending rest.length d (a ++ rest)
  | [], _, _ => rfl
  | t :: a, h, d => by
    have ht := h t (by simp)
    have ih := fun d' => scopedCloseObs_noArrow (pending := pending) (rest := rest)
      a (fun t ht => h t (by simp [ht])) d'
    have hboundary : ∀ d', scopedCloseObs pending (t :: a ++ rest).length d' (a ++ rest) =
        scopedCloseObs pending (a ++ rest).length d' (a ++ rest) := by
      intro d'
      rw [scopedCloseObs_source pending (a ++ rest) d' (by simp),
        scopedCloseObs_source pending (a ++ rest) d' (by omega)]
    simp only [List.cons_append, scopedCloseObs]
    split <;> simp_all

theorem PendingStep.noArrow {initial final : List Nat}
    {a rest : List (TokenKind × Bool)} (hp : ∀ p ∈ initial, p ∈ final)
    (ha : ∀ t ∈ a, t.1 ≠ .punct "=>") : PendingStep initial final a a rest := by
  intro before d h
  have heq := scopedCloseObs_prefix_boundary_congr
    (pending := initial) (ts := a ++ rest) (Nat.le_refl _) (by simp)
    (scopedCloseObs_noArrow a ha) before d
  rw [List.append_assoc] at h ⊢
  exact scopedCloseObs_pending_mono hp _ _ _ (heq ▸ h)

theorem PendingObsFollowsAt.prefix_step {last : Option TokenKind} {initial final : List Nat}
    {a b rest after : List (TokenKind × Bool)} (h : PendingObsFollowsAt last final rest after)
    (hab : PendingStep initial final a b rest)
    (hl : last = none ∨ ((b.map Prod.fst).getLast? = last ∧ EndsOK (b.map Prod.fst)))
    (last' : Option TokenKind) :
    PendingObsFollowsAt last' initial (a ++ rest) (b ++ after) := by
  intro before _ hb
  have h' := hab before 0 (by simpa only [List.append_assoc] using hb)
  have hl' : last = none ∨ (((before ++ b).map Prod.fst).getLast? = last ∧
      EndsOK ((before ++ b).map Prod.fst)) := by
    rcases hl with hl | ⟨hl, he⟩
    · exact .inl hl
    · cases hb' : b.map Prod.fst with
      | nil => rw [hb'] at hl; exact .inl (by simpa using hl.symm)
      | cons k ks =>
        right; rw [List.map_append, hb', List.getLast?_append]; rw [hb'] at hl he
        exact ⟨by simpa using hl, he.append _ (by simp)⟩
  simpa only [List.append_assoc] using h (before ++ b) hl' (by simpa only [List.append_assoc] using h')

theorem PendingStep.sameLine {initial final : List Nat}
    {a rest : List (TokenKind × Bool)} (hp : ∀ p ∈ initial, p ∈ final)
    (ha : ∀ t ∈ a, t.1 ≠ .punct "=>") :
    PendingStep initial final a (sameLine (a.map Prod.fst)) rest := by
  intro before d h
  have h' := PendingStep.noArrow hp ha before d h
  have hflags := ((FlagLE.refl before).append (flagLE_sameLine a)).append (FlagLE.refl rest)
  cases hb : scopedCloseObs final rest.length d
      (before ++ Syntax.sameLine (a.map Prod.fst) ++ rest)
  · rfl
  · have := scopedCloseObs_flagLE hflags rest.length d hb
    rw [h'] at this
    contradiction

theorem PendingStep.dropSeparator {pending : List Nat} {x y : TokenKind × Bool}
    {rest : List (TokenKind × Bool)} (hx : x.1 = .punct "," ∨ x.1 = .punct "|") :
    PendingStep pending pending [x] [] (y :: rest) := by
  intro before depth h
  simp only [List.append_assoc, List.singleton_append, List.nil_append] at h ⊢
  apply scopedCloseObs_drop (x := x) (Nat.le_refl _) (Nat.le_refl _) ?_ ?_ ?_ ?_ before depth h
  · intro d ht
    rcases hx with hx | hx
    all_goals
      obtain ⟨kind, nl⟩ := x
      simp only at hx
      subst kind
      change scopedCloseObs pending _ d (y :: rest) = false at ht
      rw [scopedCloseObs_source _ _ _ (by simp)] at ht
      rw [scopedCloseObs_source _ _ _ (Nat.le_refl _)]
      exact ht
  · intro r
    rcases hx with hx | hx <;> cases x <;>
      simp_all [followObs, Parse.typeArgumentFollowBinary, Parse.typeArgumentFollowStartsExpression]
  · rcases hx with hx | hx <;> simp [hx, Parse.typeArgumentFollowStartsExpression]
  · rcases hx with hx | hx <;> simp [hx, Parse.blockArrowProbeHead]

theorem PendingStep.expressionArrow {initial final : List Nat}
    {rest : List (TokenKind × Bool)} (hp : ∀ p ∈ initial, p ∈ final) (nl : Bool)
    (hh : Parse.blockArrowProbeHead (rest.map Prod.fst).head? = false) :
    PendingStep initial final [(.punct "=>", nl)] [(.punct "=>", false)] rest := by
  apply PendingStep.mono_final (middle := initial) ?_ hp
  intro before d h
  have hbrace : ((rest.map Prod.fst).head? == some (.punct "{")) = false := by
    simp only [Parse.blockArrowProbeHead, Bool.or_eq_false_iff] at hh
    exact hh.1.1
  have heq : ∀ d',
      scopedCloseObs initial ([(TokenKind.punct "=>", nl)] ++ rest).length d'
          ([((.punct "=>"), nl)] ++ rest) =
        scopedCloseObs initial rest.length d' ([((.punct "=>"), nl)] ++ rest) := by
    intro d'
    have hr := fun boundary (hb : rest.length ≤ boundary) =>
      scopedCloseObs_source initial rest d' hb
    simp only [List.singleton_append, scopedCloseObs, hbrace, hh, Bool.false_and, ite_self, Bool.false_or]
    rw [hr _ (by simp), hr _ (Nat.le_refl _)]
  have heq' := scopedCloseObs_prefix_boundary_congr
    (pending := initial) (ts := [(.punct "=>", nl)] ++ rest) (Nat.le_refl _) (by simp) heq before d
  have hflags : FlagLE (before ++ [(.punct "=>", nl)] ++ rest)
      (before ++ [(.punct "=>", false)] ++ rest) :=
    ((FlagLE.refl before).append
      (FlagLE.cons (x := (.punct "=>", nl)) (y := (.punct "=>", false))
        ⟨rfl, by simp⟩ .nil)).append (FlagLE.refl rest)
  have h' : scopedCloseObs initial rest.length d (before ++ [(.punct "=>", nl)] ++ rest) = false := by
    simpa only [List.append_assoc] using heq' ▸ (by simpa only [List.append_assoc] using h)
  cases hb : scopedCloseObs initial rest.length d (before ++ [(.punct "=>", false)] ++ rest)
  · rfl
  · have := scopedCloseObs_flagLE hflags rest.length d hb
    rw [h'] at this
    contradiction

/-- A parser consumes a source fragment and prints it outside the source boundary. -/
def PendingPast (s s' : ParseState) (print : List TokenKind) : Prop :=
  ∃ src, s.rest = src ++ s'.rest ∧
    PendingStep s.blockArrowProbes s'.blockArrowProbes (src.map Token.seen)
      (sameLine print) (s'.rest.map Token.seen)

theorem PendingPast.refl (s : ParseState) : PendingPast s s [] :=
  ⟨[], rfl, PendingStep.noArrow (fun _ hp => hp) (by simp)⟩

theorem PendingPast.trans {s₁ s₂ s₃ : ParseState} {a b : List TokenKind}
    (h₁ : PendingPast s₁ s₂ a) (h₂ : PendingPast s₂ s₃ b) :
    PendingPast s₁ s₃ (a ++ b) := by
  obtain ⟨x, hx, ho₁⟩ := h₁
  obtain ⟨y, hy, ho₂⟩ := h₂
  refine ⟨x ++ y, by rw [hx, hy, List.append_assoc], ?_⟩
  rw [hy, List.map_append] at ho₁
  simpa only [List.map_append, sameLine_append] using ho₁.append ho₂

theorem PendingPast.of_eq {s s' : ParseState} {a b : List TokenKind}
    (h : PendingPast s s' a) (he : a = b) : PendingPast s s' b := he ▸ h

theorem PendingPast.step {s s' : ParseState} {print : List TokenKind} {src : List Token}
    (h : PendingPast s s' print) (hr : s.rest = src ++ s'.rest) :
    PendingStep s.blockArrowProbes s'.blockArrowProbes (src.map Token.seen)
      (sameLine print) (s'.rest.map Token.seen) := by
  obtain ⟨src', hr', hp⟩ := h
  have he : src' = src := List.append_cancel_right (hr'.symm.trans hr)
  subst src'
  exact hp

theorem PendingPast.record {s s' : ParseState}
    (hrest : s.rest = s'.rest) (hp : ∀ p ∈ s.blockArrowProbes, p ∈ s'.blockArrowProbes) :
    PendingPast s s' [] :=
  ⟨[], hrest, PendingStep.noArrow hp (by simp)⟩

theorem PendingPast.of_rest_noArrow {s s' : ParseState} {src : List Token}
    (hrest : s.rest = src ++ s'.rest)
    (hp : ∀ p ∈ s.blockArrowProbes, p ∈ s'.blockArrowProbes)
    (ha : ∀ t ∈ src, t.kind ≠ .punct "=>") : PendingPast s s' (src.map (·.kind)) := by
  refine ⟨src, hrest, ?_⟩
  have h := PendingStep.sameLine (a := src.map Token.seen) (rest := s'.rest.map Token.seen)
    hp (by simpa only [List.forall_mem_map, Token.seen] using ha)
  simpa only [seen_fst] using h

theorem PendingPast.tok {s : ParseState} {x : Token} {r : List Token}
    (hs : s.rest = x :: r) (ha : x.kind ≠ .punct "=>") :
    PendingPast s (past s x r) [x.kind] :=
  PendingPast.of_rest_noArrow (src := [x]) (by simpa [past] using hs)
    (fun _ hp => hp) (by simpa using ha)

theorem PendingPast.refuseTypeArgumentLookalike {s s' : ParseState} {lt : Token}
    (h : Parse.refuseTypeArgumentLookalike lt s = .ok () s') :
    PendingPast s s' [] := by
  obtain ⟨_, rfl⟩ := Parse.refuseTypeArgumentLookalike_ok_iff.mp h
  exact PendingPast.record rfl (fun _ hp => List.mem_append_right _ hp)

theorem PendingPast.blockArrow {s s' : ParseState} {ar br : Token}
    {src tail : List Token} {print : List TokenKind}
    (hs : s.rest = ar :: br :: tail) (hr : s.rest = src ++ s'.rest)
    (har : ar.kind = .punct "=>") (hbr : br.kind = .punct "{")
    (hm : (br :: tail).length ∉ s.blockArrowProbes) :
    PendingPast s s' (.punct "=>" :: .punct "{" :: print) := by
  refine ⟨src, hr, ?_⟩
  intro before depth ht
  have hsrc : src.map Token.seen ++ s'.rest.map Token.seen =
      ar.seen :: br.seen :: tail.map Token.seen := by
    rw [← List.map_append, ← hr, hs]
    rfl
  have ha : ar.seen = (.punct "=>", ar.newlineBefore) := by
    simp only [Token.seen, har, show (TokenKind.punct "=>" != .punct "(") = true from rfl,
      Bool.and_true]
  have hb : br.seen = (.punct "{", br.newlineBefore) := by
    simp only [Token.seen, hbr, show (TokenKind.punct "{" != .punct "(") = true from rfl,
      Bool.and_true]
  have hm' : (br.seen :: tail.map Token.seen).length ∉ s.blockArrowProbes := by
    simpa only [List.length_cons, List.length_map] using hm
  have hsource := scopedCloseObs_blockArrow (pending := s.blockArrowProbes)
    (boundary := (ar.seen :: br.seen :: tail.map Token.seen).length)
    (tail.map Token.seen) (sameLine print ++ s'.rest.map Token.seen)
    ar.newlineBefore br.newlineBefore (Nat.le_refl _) (fun _ => hm') before depth
  have htarget := scopedCloseObs_blockArrow (pending := s'.blockArrowProbes)
    (boundary := (s'.rest.map Token.seen).length)
    (sameLine print ++ s'.rest.map Token.seen) (sameLine print ++ s'.rest.map Token.seen)
    false false (by simp only [List.length_cons, List.length_append]; omega)
    (by simp only [List.length_cons, List.length_append]; omega) before depth
  rw [List.append_assoc, hsrc] at ht
  simp only [ha, hb] at ht hsource
  rw [hsource] at ht
  simp only [sameLine_cons, List.append_assoc, List.cons_append]
  rw [htarget]
  exact ht

theorem PendingObsFollowsAt.past {last : Option TokenKind} {s s' : ParseState}
    {print : List TokenKind} {after : List (TokenKind × Bool)}
    (h : PendingObsFollowsAt last s'.blockArrowProbes (s'.rest.map Token.seen) after)
    (ho : PendingPast s s' print)
    (hl : last = none ∨ (print.getLast? = last ∧ EndsOK print))
    (last' : Option TokenKind) :
    PendingObsFollowsAt last' s.blockArrowProbes (s.rest.map Token.seen) (sameLine print ++ after) := by
  obtain ⟨src, hrest, hstep⟩ := ho
  rw [hrest, List.map_append]
  exact PendingObsFollowsAt.prefix_step h hstep (by simpa only [sameLine_fst] using hl) last'

end tolean.TypeScript.Syntax
