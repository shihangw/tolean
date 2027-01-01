import tolean.Go.Spec.Eval

/-!
The bound of a counted loop keeps its value.

Go evaluates the condition `i < b` of `for i := a; i < b; i++` before each
iteration. The interpreter evaluates `b` once, before the loop
(`Eval.execStmt`), because `Eval.countedBodySafe` keeps the body from
changing what `b` reads. This file proves that it does. A body that the check
accepts gives the names that `b` reads the same values, and gives a slice
whose length alone `b` reads (`len(xs)`) the same length. Then `b` has the
same value after each iteration as before the loop
(`counted_bound_fixed`).
-/
namespace tolean.Go.Proof.Bound

open tolean.Go tolean.Go.Syntax

/-- Two lookups that give the same value, or two slices of the same length. -/
def LenSame (a b : Option Eval.Val) : Prop :=
  a = b ∨ ∃ vs ws, a = some (.slice vs) ∧ b = some (.slice ws) ∧ ws.length = vs.length

theorem LenSame.trans {a b c : Option Eval.Val} (h1 : LenSame a b) (h2 : LenSame b c) :
    LenSame a c := by
  rcases h1 with rfl | ⟨vs, ws, rfl, rfl, h⟩
  · exact h2
  · rcases h2 with rfl | ⟨vs', us, h', rfl, h''⟩
    · exact .inr ⟨vs, ws, rfl, rfl, h⟩
    · simp only [Option.some.injEq, Eval.Val.slice.injEq] at h'
      subst h'
      exact .inr ⟨vs, us, rfl, rfl, by omega⟩

/-- `ρ` gives the names of `K` the values that `ρ0` gives them, and each
slice whose length `K` reads (`Eval.lenKey`) the same length. -/
def Keep (K : List String) (ρ0 ρ : Eval.Env) : Prop :=
  ∀ n, (K.contains n = true → ρ.lookup n = ρ0.lookup n) ∧
    (K.contains (Eval.lenKey n) = true → LenSame (ρ0.lookup n) (ρ.lookup n))

theorem keep_refl (K : List String) (ρ : Eval.Env) : Keep K ρ ρ :=
  fun _ => ⟨fun _ => rfl, fun _ => .inl rfl⟩

theorem lookup_append_of_not_mem {n : String} :
    ∀ (A B : Eval.Env), (∀ b ∈ A, b.1 ≠ n) → (A ++ B).lookup n = B.lookup n
  | [], _, _ => rfl
  | (k, v) :: A, B, h => by
    have hk : k ≠ n := h (k, v) (by simp)
    have : (n == k) = false := beq_eq_false_iff_ne.mpr (fun h => hk h.symm)
    simp only [List.cons_append, List.lookup, this]
    exact lookup_append_of_not_mem A B (fun b hb => h b (by simp [hb]))

/-- A binding whose name the body may change or declare. -/
def Free (K : List String) (b : String × Eval.Val) : Prop := Eval.fixedName K b.1 = false

theorem ne_of_free {K : List String} {b : String × Eval.Val} {n : String} (hb : Free K b)
    (hn : K.contains n = true ∨ K.contains (Eval.lenKey n) = true) : b.1 ≠ n := by
  intro h
  subst h
  unfold Free Eval.fixedName at hb
  rcases hn with hn | hn <;> simp_all

theorem keep_append {K : List String} {ρ0 B : Eval.Env} (A : Eval.Env)
    (hA : ∀ b ∈ A, Free K b) : Keep K ρ0 (A ++ B) ↔ Keep K ρ0 B := by
  have key : ∀ n, (K.contains n = true ∨ K.contains (Eval.lenKey n) = true) →
      (A ++ B).lookup n = B.lookup n := fun n hn =>
    lookup_append_of_not_mem A B (fun b hb => ne_of_free (hA b hb) hn)
  constructor
  · intro h n
    refine ⟨fun hn => ?_, fun hn => ?_⟩
    · rw [← key n (.inl hn)]; exact (h n).1 hn
    · rw [← key n (.inr hn)]; exact (h n).2 hn
  · intro h n
    refine ⟨fun hn => ?_, fun hn => ?_⟩
    · rw [key n (.inl hn)]; exact (h n).1 hn
    · rw [key n (.inr hn)]; exact (h n).2 hn

/-- A statement run from `ρ` ends in `ρ'`: new bindings whose names the body
may declare, in front of `ρ` with the same names in the same places, which
still gives `K` what `ρ0` gives. -/
def Step (K : List String) (ρ0 ρ ρ' : Eval.Env) : Prop :=
  ∃ new mid, ρ' = new ++ mid ∧ mid.map Prod.fst = ρ.map Prod.fst ∧
    (∀ b ∈ new, Free K b) ∧ Keep K ρ0 mid

theorem step_keep {K : List String} {ρ0 ρ ρ' : Eval.Env} (h : Step K ρ0 ρ ρ') : Keep K ρ0 ρ' := by
  obtain ⟨new, mid, rfl, -, hn, hk⟩ := h
  exact (keep_append new hn).2 hk

theorem step_refl {K : List String} {ρ0 ρ : Eval.Env} (h : Keep K ρ0 ρ) : Step K ρ0 ρ ρ :=
  ⟨[], ρ, rfl, rfl, by simp, h⟩

theorem step_push {K : List String} {ρ0 ρ : Eval.Env} (h : Keep K ρ0 ρ) {x : String}
    (hx : Eval.fixedName K x = false) (v : Eval.Val) : Step K ρ0 ρ ((x, v) :: ρ) :=
  ⟨[(x, v)], ρ, rfl, rfl, by simpa [Free] using hx, h⟩

theorem map_fst_set (x : String) (v : Eval.Val) :
    ∀ ρ : Eval.Env, (ρ.set x v).map Prod.fst = ρ.map Prod.fst
  | [] => rfl
  | (k, w) :: ρ => by
    unfold Eval.Env.set
    split <;> simp [map_fst_set x v ρ]

theorem lookup_set_ne {x n : String} (v : Eval.Val) (h : n ≠ x) :
    ∀ ρ : Eval.Env, (ρ.set x v).lookup n = ρ.lookup n
  | [] => rfl
  | (k, w) :: ρ => by
    unfold Eval.Env.set
    split
    · next hk =>
      have hk : k = x := by simpa using hk
      subst hk
      have : (n == k) = false := by simpa using h
      simp [List.lookup, this]
    · simp only [List.lookup]
      split
      · rfl
      · exact lookup_set_ne v h ρ

theorem lookup_set_self {x : String} (v : Eval.Val) :
    ∀ ρ : Eval.Env, (ρ.lookup x).isSome → (ρ.set x v).lookup x = some v
  | [], h => by simp at h
  | (k, w) :: ρ, h => by
    unfold Eval.Env.set
    split
    · next hk =>
      have hk : k = x := by simpa using hk
      subst hk
      simp [List.lookup]
    · next hk =>
      have hk' : (x == k) = false := beq_eq_false_iff_ne.mpr (fun h => hk (by simp [h]))
      simp only [List.lookup, hk'] at h ⊢
      exact lookup_set_self v ρ h

theorem step_set {K : List String} {ρ0 ρ : Eval.Env} (h : Keep K ρ0 ρ) {x : String}
    (hx : Eval.fixedName K x = false) (v : Eval.Val) : Step K ρ0 ρ (ρ.set x v) := by
  refine ⟨[], ρ.set x v, rfl, map_fst_set x v ρ, by simp, fun n => ?_⟩
  have hne : ∀ hn : K.contains n = true ∨ K.contains (Eval.lenKey n) = true, n ≠ x := by
    intro hn hnx
    subst hnx
    unfold Eval.fixedName at hx
    rcases hn with hn | hn <;> simp_all
  refine ⟨fun hn => ?_, fun hn => ?_⟩
  · rw [lookup_set_ne v (hne (.inl hn))]; exact (h n).1 hn
  · rw [lookup_set_ne v (hne (.inr hn))]; exact (h n).2 hn

/-- Setting an element of a slice keeps its length. -/
theorem step_setIndex {K : List String} {ρ0 ρ : Eval.Env} (h : Keep K ρ0 ρ) {x : String}
    (hx : K.contains x = false) {vs ws : List Eval.Val} (hold : ρ.lookup x = some (.slice vs))
    (hlen : ws.length = vs.length) : Step K ρ0 ρ (ρ.set x (.slice ws)) := by
  refine ⟨[], ρ.set x (.slice ws), rfl, map_fst_set x _ ρ, by simp, fun n => ?_⟩
  by_cases hnx : n = x
  · subst hnx
    refine ⟨fun hn => by simp_all, fun hn => ?_⟩
    rw [lookup_set_self _ ρ (by simp [hold])]
    exact ((h n).2 hn).trans (.inr ⟨vs, ws, hold, rfl, hlen⟩)
  · refine ⟨fun hn => ?_, fun hn => ?_⟩
    · rw [lookup_set_ne _ hnx]; exact (h n).1 hn
    · rw [lookup_set_ne _ hnx]; exact (h n).2 hn

theorem step_trans {K : List String} {ρ0 ρ ρ1 ρ2 : Eval.Env} (h1 : Step K ρ0 ρ ρ1)
    (h2 : Step K ρ0 ρ1 ρ2) : Step K ρ0 ρ ρ2 := by
  obtain ⟨new1, mid1, rfl, hm1, hn1, hk1⟩ := h1
  obtain ⟨new2, mid2, rfl, hm2, hn2, hk2⟩ := h2
  have hsplit : mid2 = mid2.take new1.length ++ mid2.drop new1.length := (List.take_append_drop _ _).symm
  have hA : (mid2.take new1.length).map Prod.fst = new1.map Prod.fst := by
    rw [List.map_take, hm2, List.map_append, List.take_left' (by simp)]
  have hB : (mid2.drop new1.length).map Prod.fst = mid1.map Prod.fst := by
    rw [List.map_drop, hm2, List.map_append, List.drop_left' (by simp)]
  have hfreeA : ∀ b ∈ mid2.take new1.length, Free K b := by
    intro b hb
    have : b.1 ∈ new1.map Prod.fst := by rw [← hA]; exact List.mem_map_of_mem hb
    obtain ⟨c, hc, hcb⟩ := List.mem_map.mp this
    have := hn1 c hc
    unfold Free at this ⊢
    rw [← hcb]; exact this
  refine ⟨new2 ++ mid2.take new1.length, mid2.drop new1.length, ?_, hB.trans hm1, ?_, ?_⟩
  · rw [List.append_assoc, ← hsplit]
  · intro b hb
    rcases List.mem_append.mp hb with hb | hb
    · exact hn2 b hb
    · exact hfreeA b hb
  · rw [hsplit] at hk2
    exact (keep_append _ hfreeA).1 hk2

/-- Leaving a block drops what it declared. -/
theorem step_drop {K : List String} {ρ0 ρ ρ' : Eval.Env} (h : Step K ρ0 ρ ρ') :
    Step K ρ0 ρ (ρ'.drop (ρ'.length - ρ.length)) := by
  obtain ⟨new, mid, rfl, hm, -, hk⟩ := h
  have hl : mid.length = ρ.length := by
    have := congrArg List.length hm
    simpa using this
  have : (new ++ mid).length - ρ.length = new.length := by simp [hl]
  rw [this, List.drop_left]
  exact ⟨[], mid, rfl, hm, by simp, hk⟩

/-- What a statement may end in: the environment of a normal end, a `break`
or a `continue` is a step from where it started. -/
def OK (K : List String) (ρ0 ρ : Eval.Env) : Eval.Outcome → Prop
  | .normal e => Step K ρ0 ρ e
  | .brk e => Step K ρ0 ρ e
  | .cont e => Step K ρ0 ρ e
  | _ => True

theorem ok_drop {K : List String} {ρ0 ρ : Eval.Env} {o : Eval.Outcome} (h : OK K ρ0 ρ o) :
    ∀ o', (match o with
      | .ret v => some (.ret v)
      | .panic x => some (.panic x)
      | .normal env' => some (.normal (env'.drop (env'.length - ρ.length)))
      | .brk env' => some (.brk (env'.drop (env'.length - ρ.length)))
      | .cont env' => some (.cont (env'.drop (env'.length - ρ.length)))) = some o' →
      OK K ρ0 ρ o' := by
  intro o' ho
  cases o <;> simp only [Option.some.injEq] at ho <;> subst ho <;> simp only [OK] at h ⊢
  all_goals first | trivial | exact step_drop h

theorem ok_withValue {K : List String} {ρ0 ρ : Eval.Env} {r : tolean.Core.Res Eval.Val Eval.Val}
    {k : Eval.Val → Option Eval.Outcome} {o : Eval.Outcome}
    (hk : ∀ v o, k v = some o → OK K ρ0 ρ o) (h : Eval.withValue r k = some o) : OK K ρ0 ρ o := by
  unfold Eval.withValue at h
  split at h
  · simp at h
  · simp only [Option.some.injEq] at h; subst h; trivial
  · exact hk _ _ h

theorem ok_withValues {K : List String} {ρ0 ρ : Eval.Env} {r : tolean.Core.Res Eval.Val (List Eval.Val)}
    {k : List Eval.Val → Option Eval.Outcome} {o : Eval.Outcome}
    (hk : ∀ v o, k v = some o → OK K ρ0 ρ o) (h : Eval.withValues r k = some o) : OK K ρ0 ρ o := by
  unfold Eval.withValues at h
  split at h
  · simp at h
  · simp only [Option.some.injEq] at h; subst h; trivial
  · exact hk _ _ h

theorem mem_bindings {names : List String} {vs : List Eval.Val} {b : String × Eval.Val}
    (h : b ∈ Eval.bindings names vs) : b.1 ∈ names := by
  unfold Eval.bindings at h
  have := (List.mem_filter.mp h).1
  exact (List.of_mem_zip this).1

theorem step_pushAll {K : List String} {ρ0 : Eval.Env} :
    ∀ (bs : List (String × Eval.Val)) (ρ : Eval.Env), Keep K ρ0 ρ → (∀ b ∈ bs, Free K b) →
      Step K ρ0 ρ (Eval.pushAll bs ρ)
  | [], ρ, h, _ => step_refl h
  | b :: bs, ρ, h, hb => by
    have h1 := step_push h (hb b (by simp)) b.2
    have h2 := step_pushAll bs (b :: ρ) (step_keep h1) (fun c hc => hb c (by simp [hc]))
    simp only [Eval.pushAll, List.foldl] at h2 ⊢
    exact step_trans h1 h2

theorem step_setAll {K : List String} {ρ0 : Eval.Env} :
    ∀ (bs : List (String × Eval.Val)) (ρ ρ' : Eval.Env), Keep K ρ0 ρ → (∀ b ∈ bs, Free K b) →
      Eval.setAll ρ bs = some ρ' → Step K ρ0 ρ ρ'
  | [], ρ, ρ', h, _, hs => by
    simp only [Eval.setAll, Option.some.injEq] at hs; subst hs; exact step_refl h
  | (x, v) :: bs, ρ, ρ', h, hb, hs => by
    simp only [Eval.setAll, bind, Option.bind] at hs
    split at hs
    · simp at hs
    · have h1 := step_set h (hb (x, v) (by simp)) v
      exact step_trans h1 (step_setAll bs _ ρ' (step_keep h1) (fun c hc => hb c (by simp [hc])) hs)

theorem free_of_names {K : List String} {names : List String}
    (h : (names.any (Eval.fixedName K)) = false) (vs : List Eval.Val) :
    ∀ b ∈ Eval.bindings names vs, Free K b := by
  intro b hb
  have hm := mem_bindings hb
  unfold Free
  simp only [List.any_eq_false] at h
  simpa using h _ hm

theorem setIndex_slice {old vi ve w : Eval.Val} (h : Eval.setIndex old vi ve = some (.ok w)) :
    ∃ vs ws, old = .slice vs ∧ w = .slice ws ∧ ws.length = vs.length := by
  unfold Eval.setIndex at h
  split at h
  · split at h
    · simp only [Option.some.injEq, Except.ok.injEq] at h
      subst h
      exact ⟨_, _, rfl, rfl, by simp⟩
    · simp at h
  · simp at h

variable (p : Eval.Ordered) (fuel : Nat) (K : List String) (ρ0 : Eval.Env)

theorem ret_one (sp : Span) (e : Expr) (ρ : Eval.Env) (o : Eval.Outcome)
    (_safe : Eval.countedBodySafe K (.ret sp [e]) = true) (_hk : Keep K ρ0 ρ)
    (h : Eval.execStmt p fuel ρ (.ret sp [e]) = some o) : OK K ρ0 ρ o := by
    rw [Eval.execStmt.eq_def] at h; simp only at h
    exact ok_withValue (fun v o h => by simp only [Option.some.injEq] at h; subst h; trivial) h

theorem ret_many (sp : Span) (a b : Expr) (rest : List Expr) (ρ : Eval.Env) (o : Eval.Outcome)
    (_safe : Eval.countedBodySafe K (.ret sp (a :: b :: rest)) = true) (_hk : Keep K ρ0 ρ)
    (h : Eval.execStmt p fuel ρ (.ret sp (a :: b :: rest)) = some o) : OK K ρ0 ρ o := by
    rw [Eval.execStmt.eq_def] at h; simp only at h
    exact ok_withValues (fun v o h => by simp only [Option.some.injEq] at h; subst h; trivial) h

theorem ret_nil (sp : Span) (ρ : Eval.Env) (o : Eval.Outcome)
    (_safe : Eval.countedBodySafe K (.ret sp []) = true) (_hk : Keep K ρ0 ρ)
    (h : Eval.execStmt p fuel ρ (.ret sp []) = some o) : OK K ρ0 ρ o := by
    simp [Eval.execStmt] at h

theorem brk_ok (sp : Span) (ρ : Eval.Env) (o : Eval.Outcome)
    (_safe : Eval.countedBodySafe K (.brk sp) = true) (hk : Keep K ρ0 ρ)
    (h : Eval.execStmt p fuel ρ (.brk sp) = some o) : OK K ρ0 ρ o := by
    rw [Eval.execStmt.eq_def] at h; simp only at h; simp only [Option.some.injEq] at h; subst h; exact step_refl hk

theorem cont_ok (sp : Span) (ρ : Eval.Env) (o : Eval.Outcome)
    (_safe : Eval.countedBodySafe K (.cont sp) = true) (hk : Keep K ρ0 ρ)
    (h : Eval.execStmt p fuel ρ (.cont sp) = some o) : OK K ρ0 ρ o := by
    rw [Eval.execStmt.eq_def] at h; simp only at h; simp only [Option.some.injEq] at h; subst h; exact step_refl hk

theorem assign_ident (sp : Span) (op : String) (sx : Span) (x : String) (e : Expr) (ρ : Eval.Env) (o : Eval.Outcome)
    (safe : Eval.countedBodySafe K (.assign sp op [.ident sx x] [e]) = true) (hk : Keep K ρ0 ρ)
    (h : Eval.execStmt p fuel ρ (.assign sp op [.ident sx x] [e]) = some o) : OK K ρ0 ρ o := by
    simp only [Eval.countedBodySafe, Bool.not_eq_true'] at safe
    rw [Eval.execStmt.eq_def] at h; simp only at h
    split at h
    · exact ok_withValue (fun v o h => by
        simp only [Option.some.injEq] at h; subst h; exact step_push hk safe v) h
    · refine ok_withValue (fun v o h => ?_) h
      simp only [bind, Option.bind] at h
      split at h
      · simp at h
      · simp only [pure, Option.some.injEq] at h; subst h; exact step_set hk safe v
    · split at h
      · simp at h
      · refine ok_withValue (fun v o h => ?_) h
        simp only [Option.some.injEq] at h; subst h; exact step_set hk safe v
    · simp at h

theorem assign_multi (sp : Span) (op : String) (a b : Expr) (ls rhs : List Expr) (ρ : Eval.Env) (o : Eval.Outcome)
    (safe : Eval.countedBodySafe K (.assign sp op (a :: b :: ls) rhs) = true) (hk : Keep K ρ0 ρ)
    (h : Eval.execStmt p fuel ρ (.assign sp op (a :: b :: ls) rhs) = some o) : OK K ρ0 ρ o := by
    cases rhs with
    | nil => simp [Eval.countedBodySafe] at safe
    | cons r rs =>
      cases rs with
      | cons => simp [Eval.countedBodySafe] at safe
      | nil =>
        simp only [Eval.countedBodySafe] at safe
        rw [Eval.execStmt.eq_def] at h; simp only at h
        simp only [bind, Option.bind] at h
        split at safe
        · next names hnames =>
          simp only [Bool.not_eq_true'] at safe
          rw [hnames] at h
          dsimp only at h
          split at h
          · simp at h
          · dsimp only at h
            refine ok_withValues (fun vs o h => ?_) h
            split at h
            · split at h
              · simp at h
              · simp only [Option.some.injEq] at h; subst h
                exact step_pushAll _ ρ hk (free_of_names safe vs)
            · simp only [pure] at h
              cases hs : Eval.setAll ρ (Eval.bindings names vs) with
              | none => simp [hs] at h
              | some ρ' =>
                simp only [hs, Option.some.injEq] at h; subst h
                exact step_setAll _ ρ ρ' hk (free_of_names safe vs) hs
            · simp at h
        · simp at safe

-- A field update replaces the whole struct in the environment. The guard
-- protects its name in exactly the same way as for a local assignment.
theorem assign_field (sp sf sx : Span) (x f : String) (e : Expr) (ρ : Eval.Env) (o : Eval.Outcome)
    (safe : Eval.countedBodySafe K (.assign sp "=" [.selector sf (.ident sx x) f] [e]) = true)
    (hk : Keep K ρ0 ρ)
    (h : Eval.execStmt p fuel ρ (.assign sp "=" [.selector sf (.ident sx x) f] [e]) = some o) :
    OK K ρ0 ρ o := by
  simp only [Eval.countedBodySafe, Bool.not_eq_true'] at safe
  rw [Eval.execStmt.eq_def] at h
  simp only at h
  refine ok_withValue (fun v o h => ?_) h
  simp only [bind, Option.bind] at h
  split at h
  · simp at h
  · dsimp only at h
    split at h
    · simp at h
    · simp only [pure, Option.some.injEq] at h
      subst h
      exact step_set hk safe _

theorem assign_index (sp si sx : Span) (x : String) (i e : Expr) (ρ : Eval.Env) (o : Eval.Outcome)
    (safe : Eval.countedBodySafe K (.assign sp "=" [.index si (.ident sx x) i] [e]) = true) (hk : Keep K ρ0 ρ)
    (h : Eval.execStmt p fuel ρ (.assign sp "=" [.index si (.ident sx x) i] [e]) = some o) : OK K ρ0 ρ o := by
    simp only [Eval.countedBodySafe, Bool.not_eq_true'] at safe
    rw [Eval.execStmt.eq_def] at h; simp only at h
    split at h
    · simp at h
    · next old hold =>
      (
        unfold Eval.withValue at h
        split at h
        · simp at h
        · simp only [Option.some.injEq] at h; subst h; trivial
        · next w hr =>
          simp only [Option.some.injEq] at h; subst h
          unfold tolean.Core.Res.andThen at hr
          dsimp only at hr
          split at hr
          · simp at hr
          · simp at hr
          · next vs _ =>
            split at hr
            · obtain ⟨xs, ws, rfl, rfl, hlen⟩ := setIndex_slice hr
              exact step_setIndex hk safe hold hlen
            · simp at hr)

theorem incdec_ok (sp : Span) (op : String) (sx : Span) (x : String) (ρ : Eval.Env) (o : Eval.Outcome)
    (safe : Eval.countedBodySafe K (.incDec sp op (.ident sx x)) = true) (hk : Keep K ρ0 ρ)
    (h : Eval.execStmt p fuel ρ (.incDec sp op (.ident sx x)) = some o) : OK K ρ0 ρ o := by
    simp only [Eval.countedBodySafe, Bool.not_eq_true'] at safe
    rw [Eval.execStmt.eq_def] at h; simp only at h
    cases h1 : Eval.incDecOp? op with
    | none => simp [h1, bind, Option.bind] at h
    | some o1 =>
      cases h2 : ρ.lookup x with
      | none => simp [h1, h2, bind, Option.bind] at h
      | some old =>
        cases h3 : Eval.binary o1 old (.int 1) with
        | none => simp [h1, h2, h3, bind, Option.bind] at h
        | some w =>
          simp only [h1, h2, h3, bind, Option.bind, pure, Option.some.injEq] at h
          subst h; exact step_set hk safe _

theorem decl_ok (sp sg sv : Span) (x : String) (type : Option Expr) (values : List Expr) (ρ : Eval.Env) (o : Eval.Outcome)
    (safe : Eval.countedBodySafe K (.decl sp (.mk sg "var" [.value sv [x] type values])) = true) (hk : Keep K ρ0 ρ)
    (h : Eval.execStmt p fuel ρ (.decl sp (.mk sg "var" [.value sv [x] type values])) = some o) : OK K ρ0 ρ o := by
    simp only [Eval.countedBodySafe, Bool.not_eq_true'] at safe
    cases type with
    | none => rw [Eval.execStmt.eq_def] at h; simp only at h; simp at h
    | some type =>
      rw [Eval.execStmt.eq_def] at h; simp only at h
      split at h
      · exact ok_withValue (fun v o h => by
          simp only [Option.some.injEq] at h; subst h; exact step_push hk safe v) h
      · simp only [bind, Option.bind] at h
        split at h
        · simp at h
        · simp only [pure, Option.some.injEq] at h; subst h; exact step_push hk safe _
      · simp at h

/-- Statements whose proof needs no recursion. -/
def isFlat : Stmt → Bool
  | .ret .. | .brk .. | .cont .. | .assign .. | .incDec .. | .decl .. => true
  | _ => false

theorem flat_ok (s : Stmt) (hf : isFlat s = true) (ρ : Eval.Env) (o : Eval.Outcome)
    (safe : Eval.countedBodySafe K s = true) (hk : Keep K ρ0 ρ)
    (h : Eval.execStmt p fuel ρ s = some o) : OK K ρ0 ρ o := by
  unfold Eval.countedBodySafe at safe
  split at safe
  · exact assign_ident p fuel K ρ0 _ _ _ _ _ ρ o (by simpa [Eval.countedBodySafe] using safe) hk h
  · exact assign_field p fuel K ρ0 _ _ _ _ _ _ ρ o (by simpa [Eval.countedBodySafe] using safe) hk h
  · exact assign_index p fuel K ρ0 _ _ _ _ _ _ ρ o (by simpa [Eval.countedBodySafe] using safe) hk h
  · exact assign_multi p fuel K ρ0 _ _ _ _ _ _ ρ o (by simpa [Eval.countedBodySafe] using safe) hk h
  · exact incdec_ok p fuel K ρ0 _ _ _ _ ρ o (by simpa [Eval.countedBodySafe] using safe) hk h
  · next rs =>
    match rs, h with
    | [], h => exact ret_nil p fuel K ρ0 _ ρ o (by simp [Eval.countedBodySafe]) hk h
    | [_], h => exact ret_one p fuel K ρ0 _ _ ρ o (by simp [Eval.countedBodySafe]) hk h
    | _ :: _ :: _, h => exact ret_many p fuel K ρ0 _ _ _ _ ρ o (by simp [Eval.countedBodySafe]) hk h
  · exact brk_ok p fuel K ρ0 _ ρ o (by simp [Eval.countedBodySafe]) hk h
  · exact cont_ok p fuel K ρ0 _ ρ o (by simp [Eval.countedBodySafe]) hk h
  all_goals first
    | exact decl_ok p fuel K ρ0 _ _ _ _ _ _ ρ o (by simpa [Eval.countedBodySafe] using safe) hk h
    | (simp at safe; done)
    | (simp [isFlat] at hf; done)

mutual

theorem stmt_ok : ∀ (s : Stmt) (ρ : Eval.Env) (o : Eval.Outcome),
    Eval.countedBodySafe K s = true → Keep K ρ0 ρ → Eval.execStmt p fuel ρ s = some o → OK K ρ0 ρ o
  | .block _ ss, ρ, o, safe, hk, h => by
    rw [Eval.execStmt.eq_def] at h; simp only at h
    simp only [Eval.countedBodySafe] at safe
    cases hX : Eval.exec p fuel ρ ss with
    | none => simp [hX, bind, Option.bind] at h
    | some out =>
      simp only [hX, bind, Option.bind] at h
      exact ok_drop (stmts_ok ss ρ out safe hk hX) o h
  | .ifStmt _ none c t els, ρ, o, safe, hk, h => by
    rw [Eval.execStmt.eq_def] at h; simp only at h
    refine ok_withValue (fun v o h => ?_) h
    cases v
    case bool b =>
      dsimp only at h
      cases els with
      | none =>
        simp only [Eval.countedBodySafe] at safe
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte, Nat.sub_self, List.drop_zero, bind,
            Option.bind, Option.some.injEq] at h
          subst h; exact step_refl hk
        · simp only [↓reduceIte] at h
          cases hX : Eval.execStmt p fuel ρ t with
          | none => simp [hX, bind, Option.bind] at h
          | some out =>
            simp only [hX, bind, Option.bind] at h
            exact ok_drop (stmt_ok t ρ out safe hk hX) o h
      | some f =>
        simp only [Eval.countedBodySafe, Bool.and_eq_true] at safe
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte] at h
          cases hX : Eval.execStmt p fuel ρ f with
          | none => simp [hX, bind, Option.bind] at h
          | some out =>
            simp only [hX, bind, Option.bind] at h
            exact ok_drop (stmt_ok f ρ out safe.2 hk hX) o h
        · simp only [↓reduceIte] at h
          cases hX : Eval.execStmt p fuel ρ t with
          | none => simp [hX, bind, Option.bind] at h
          | some out =>
            simp only [hX, bind, Option.bind] at h
            exact ok_drop (stmt_ok t ρ out safe.1 hk hX) o h
    all_goals simp at h
  | .switchStmt _ none tag _ cs, ρ, o, safe, hk, h => by
    rw [Eval.execStmt.eq_def] at h; simp only at h
    simp only [Eval.countedBodySafe] at safe
    refine ok_withValue (fun v o h => ?_) h
    cases hX : Eval.execClauses p fuel ρ v cs none with
    | none => simp [hX, bind, Option.bind] at h
    | some out =>
      simp only [hX, bind, Option.bind] at h
      have := clauses_ok cs none ρ v out safe (fun _ hb => by simp at hb) hk hX
      cases out <;> simp only [Option.some.injEq] at h <;> subst h <;> simp only [OK] at this ⊢
      all_goals first | trivial | exact step_drop this
  | .ret .., ρ, o, safe, hk, h | .brk .., ρ, o, safe, hk, h | .cont .., ρ, o, safe, hk, h
  | .assign .., ρ, o, safe, hk, h | .incDec .., ρ, o, safe, hk, h | .decl .., ρ, o, safe, hk, h =>
    flat_ok p fuel K ρ0 _ rfl ρ o safe hk h
  | .expr .., _, _, safe, _, _ | .forStmt .., _, _, safe, _, _ | .range .., _, _, safe, _, _
  | .typeSwitch .., _, _, safe, _, _ | .deferStmt .., _, _, safe, _, _
  | .ifStmt _ (some _) .., _, _, safe, _, _ | .switchStmt _ (some _) .., _, _, safe, _, _ => by
    simp [Eval.countedBodySafe] at safe

theorem stmts_ok : ∀ (ss : List Stmt) (ρ : Eval.Env) (o : Eval.Outcome),
    Eval.countedStatementsSafe K ss = true → Keep K ρ0 ρ → Eval.exec p fuel ρ ss = some o → OK K ρ0 ρ o
  | [], ρ, o, _, hk, h => by
    rw [Eval.exec] at h; simp only [Option.some.injEq] at h; subst h; exact step_refl hk
  | s :: ss, ρ, o, safe, hk, h => by
    simp only [Eval.countedStatementsSafe, Bool.and_eq_true] at safe
    rw [Eval.exec] at h
    simp only [bind, Option.bind] at h
    split at h
    · simp at h
    · next out hout =>
      have h1 := stmt_ok s ρ out safe.1 hk hout
      cases out with
      | normal e =>
        simp only at h
        simp only [OK] at h1
        have h2 := stmts_ok ss e o safe.2 (step_keep h1) h
        cases o <;> simp only [OK] at h2 ⊢ <;> first | trivial | exact step_trans h1 h2
      | _ => simp only [Option.some.injEq] at h; subst h; exact h1

theorem clauses_ok : ∀ (cs : List CaseClause) (dflt : Option (List Stmt)) (ρ : Eval.Env) (v : Eval.Val)
    (o : Eval.Outcome), Eval.countedClausesSafe K cs = true →
    (∀ body, dflt = some body → ∀ o, Keep K ρ0 ρ → Eval.exec p fuel ρ body = some o → OK K ρ0 ρ o) →
    Keep K ρ0 ρ → Eval.execClauses p fuel ρ v cs dflt = some o → OK K ρ0 ρ o
  | [], none, ρ, v, o, _, _, hk, h => by
    rw [Eval.execClauses] at h; simp only [Option.some.injEq] at h; subst h; exact step_refl hk
  | [], some body, ρ, v, o, _, hd, hk, h => by
    rw [Eval.execClauses] at h; exact hd body rfl o hk h
  | .mk _ none body :: rest, dflt, ρ, v, o, safe, _, hk, h => by
    simp only [Eval.countedClausesSafe, Bool.and_eq_true] at safe
    rw [Eval.execClauses] at h
    exact clauses_ok rest (some body) ρ v o safe.2
      (fun b hb o hk' hx => by
        simp only [Option.some.injEq] at hb; subst hb; exact stmts_ok _ ρ o safe.1 hk' hx) hk h
  | .mk _ (some es) body :: rest, dflt, ρ, v, o, safe, hd, hk, h => by
    simp only [Eval.countedClausesSafe, Bool.and_eq_true] at safe
    rw [Eval.execClauses] at h
    split at h
    · simp at h
    · simp only [Option.some.injEq] at h; subst h; trivial
    · exact stmts_ok body ρ o safe.1 hk h
    · exact clauses_ok rest dflt ρ v o safe.2 hd hk h

end

/-- Two results of the bound: the same, or slices of the same length. -/
def RelR (a b : tolean.Core.Res Eval.Val Eval.Val) : Prop :=
  a = b ∨ ∃ vs ws, a = some (.ok (.slice vs)) ∧ b = some (.ok (.slice ws)) ∧ ws.length = vs.length

theorem rel_operate (o : Eval.BinOp) (ho : o = .add ∨ o = .sub ∨ o = .mul) (late : Bool)
    {a0 a1 b0 b1 : tolean.Core.Res Eval.Val Eval.Val} (ha : RelR a0 a1) (hb : RelR b0 b1) :
    RelR ((Eval.both late a0 b0).andThen fun v => Eval.operate o v.1 v.2)
      ((Eval.both late a1 b1).andThen fun v => Eval.operate o v.1 v.2) := by
  left
  rcases ha with rfl | ⟨vs, ws, rfl, rfl, -⟩ <;> rcases hb with rfl | ⟨vs', ws', rfl, rfl, -⟩
  · rfl
  · rcases a0 with _ | _ | x <;> cases late <;> try rfl
    all_goals rcases ho with rfl | rfl | rfl <;> cases x <;> rfl
  · rcases b0 with _ | _ | y <;> cases late <;> try rfl
    all_goals rcases ho with rfl | rfl | rfl <;> cases y <;> rfl
  · cases late <;> rcases ho with rfl | rfl | rfl <;> rfl

/-- The bound `e`, whose names `reads` the body keeps (`Keep`), has the same
value in `ρ` as in `ρ0`, up to the contents of a slice whose length it reads. -/
theorem bound_rel (ρ : Eval.Env) (hk : Keep K ρ0 ρ) (e : Expr) (reads : List String)
    (hb : Eval.boundReads e = some reads) (hlenB : Eval.lenBuiltin p reads = true)
    (hsub : ∀ n ∈ reads, K.contains n = true) :
    RelR (Eval.eval p fuel ρ0 e) (Eval.eval p fuel ρ e) := by
  unfold Eval.boundReads at hb
  split at hb
  · rename_i name
    simp only [Option.some.injEq] at hb; subst hb
    have := (hk name).1 (hsub name (by simp))
    left; simp only [Eval.eval, Eval.evalIdent, this]
  · left; simp only [Eval.eval]
  · simp only [Eval.eval]; exact bound_rel ρ hk _ reads hb hlenB hsub
  · rename_i s
    simp only [Option.some.injEq] at hb; subst hb
    have hl := (hk "len").1 (hsub _ (by simp))
    have hs := (hk s).2 (hsub _ (by simp))
    have hbl : Eval.builtin p "len" = some .len := by
      simpa [Eval.lenBuiltin] using hlenB
    simp only [Eval.eval, hl, hbl]
    split
    · left; rfl
    · simp only [Eval.evalIdent]
      rcases hs with h | ⟨vs, ws, h0, h1, hlen⟩
      · left; rw [h]
      · left; simp only [h0, h1, tolean.Core.Res.andThen, Eval.applyBuiltin, hlen,
          tolean.Core.Res.lift]
  · rename_i op a b
    split at hb
    · rename_i hop
      simp only [bind, Option.bind] at hb
      cases ha : Eval.boundReads a with
      | none => simp [ha] at hb
      | some ra =>
        cases hb' : Eval.boundReads b with
        | none => simp [ha, hb'] at hb
        | some rb =>
          simp only [ha, hb', pure, Option.some.injEq] at hb; subst hb
          have hlA : Eval.lenBuiltin p ra = true := by
            simp only [Eval.lenBuiltin, Bool.or_eq_true, Bool.not_eq_true', List.contains_append,
              Bool.or_eq_false_iff] at hlenB ⊢
            rcases hlenB with h | h
            · exact .inl h.1
            · exact .inr h
          have hlB : Eval.lenBuiltin p rb = true := by
            simp only [Eval.lenBuiltin, Bool.or_eq_true, Bool.not_eq_true', List.contains_append,
              Bool.or_eq_false_iff] at hlenB ⊢
            rcases hlenB with h | h
            · exact .inl h.2
            · exact .inr h
          have iha := bound_rel ρ hk a ra ha hlA (fun n hn => hsub n (by simp [hn]))
          have ihb := bound_rel ρ hk b rb hb' hlB (fun n hn => hsub n (by simp [hn]))
          simp only [Bool.or_eq_true, beq_iff_eq] at hop
          simp only [Eval.eval]
          rcases hop with (rfl | rfl) | rfl
          · exact rel_operate .add (by simp) _ iha ihb
          · exact rel_operate .sub (by simp) _ iha ihb
          · exact rel_operate .mul (by simp) _ iha ihb
    · simp at hb
  · simp at hb
termination_by sizeOf e
decreasing_by all_goals (subst_vars; simp_wf; omega)

/-- An integer bound keeps its value where the body keeps what it reads. -/
theorem bound_fixed {stop : Expr} {reads : List String} {hi : Int} {ρ : Eval.Env}
    (hb : Eval.boundReads stop = some reads) (hlenB : Eval.lenBuiltin p reads = true)
    (hsub : ∀ n ∈ reads, K.contains n = true) (hk : Keep K ρ0 ρ)
    (hhi : Eval.eval p fuel ρ0 stop = some (.ok (.int hi))) :
    Eval.eval p fuel ρ stop = some (.ok (.int hi)) := by
  rcases bound_rel p fuel K ρ0 ρ hk stop reads hb hlenB hsub with h | ⟨vs, ws, h0, -, -⟩
  · rw [← h, hhi]
  · rw [hhi] at h0; cases h0

/-- The bound of a counted loop has the same value after each iteration of a
body that `countedBodySafe` accepts: Go's test `i < b` before the next
iteration sees the value of `b` that the interpreter computes once. -/
theorem counted_bound_fixed {init : Option Stmt} {cond : Option Expr} {post : Option Stmt}
    {index : String} {start stop : Expr} {reads : List String} {bsp : Span} {body : List Stmt}
    {hi : Int} {ρ : Eval.Env} {o : Eval.Outcome}
    (head : Eval.countedHead init cond post = some (index, start, stop, reads))
    (safe : Eval.countedBodySafe (index :: reads) (.block bsp body) = true)
    (hlenB : Eval.lenBuiltin p reads = true)
    (hhi : Eval.eval p fuel ρ stop = some (.ok (.int hi)))
    (hx : Eval.execStmt p fuel ρ (.block bsp body) = some o) :
    ∀ ρ', (o = .normal ρ' ∨ o = .brk ρ' ∨ o = .cont ρ') →
      Eval.eval p fuel ρ' stop = some (.ok (.int hi)) := by
  have hb : Eval.boundReads stop = some reads := by
    unfold Eval.countedHead at head
    split at head
    · simp only [bind, Option.bind] at head
      split at head
      · simp at head
      · split at head
        · simp at head
        · dsimp only at head
          split at head
          · simp at head
          · rename_i hr
            dsimp only at head
            split at head
            · simp at head
            · simp only [pure, Option.some.injEq, Prod.mk.injEq] at head
              obtain ⟨-, -, rfl, rfl⟩ := head
              exact hr
    · simp at head
  have hok := stmt_ok p fuel (index :: reads) ρ (.block bsp body) ρ o safe (keep_refl _ ρ) hx
  intro ρ' ho
  have hk : Keep (index :: reads) ρ ρ' := by
    rcases ho with rfl | rfl | rfl <;> exact step_keep hok
  exact bound_fixed p fuel (index :: reads) ρ hb hlenB (fun n hn => by simp [hn]) hk hhi

end tolean.Go.Proof.Bound
