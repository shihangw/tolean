import tolean.Go.Proof.RunExpr
import tolean.Go.Proof.Unused

/-!
Basic statements, and the states in which both interpreters run them.

Basic code (`BasicCode`) declares and assigns variables of the types `int`,
`int64`, `string` and `bool`, or of a type over one of them, errors, and
structs and slices of such values. It makes slices with
literals, `make` and `x[a:]`. It changes a slice with `x = append(x, …)` and
`x[i] = e` only when no other variable has the array of `x` (`Kind.owned`). A loop
over such a slice can read it (`Kind.held`), and an expression without a slice as its
value can pass it to a function (`Uses`). Basic code assigns
to a field, or to several variables at once, tests with `if` and `switch`,
calls functions and methods, and returns one or more values. Of the loops it has
`for i := a; i < b; i++ { … }`, `for i < b { …; i++ }` and `range` over a
slice. The environment of
`Spec/Eval.lean` holds values, and that of `Spec/Run.lean` holds addresses in
a store. `State` relates the two: each variable has its own object, with the
same value. `Ends` says that a run ends in the same way in both. This file also
has the steps of blocks, `if` and `switch`. `Proof/RunLoop.lean`,
`Proof/RunRange.lean` and `Proof/RunWhile.lean` have those of loops,
`Proof/RunMulti.lean` has several values at once, `Proof/RunWriter.lean` has calls
that change package variables or a receiver,
`Proof/RunOwned.lean` has changes to slices and to fields through pointers, `Proof/RunHeld.lean` has loops over a
slice that changes elsewhere,
`Proof/RunStmt.lean` has the theorem for code, and `Proof/RunCall.lean` has
that for calls.
-/
namespace tolean.Go.Run

open tolean.Go.Syntax
open tolean.Go.Memory (Store load store alloc)
open tolean.Go.Eval (BinOp AssignKind)

/-! ### Variables -/

/-- No two variables of the package have the same address. -/
def Distinct (p : Program) : Prop :=
  ∀ {x y r r'}, p.globals.lookup x = some r → p.globals.lookup y = some r' → x ≠ y → r.1 ≠ r'.1

/-- `Spec/Eval.lean` keeps results of some calls in variables that the Go code does
not have (`Eval.stateName`), and `Spec/Run.lean` has no such variables. Their kind
in a context is that of `nil`, which no variable of the code has. -/
def Kind.hidden : Kind → Bool
  | .nil => true
  | _ => false

/-- The variables of the code. -/
def visible (Γ : List (String × Kind)) : List (String × Kind) := Γ.filter (!·.2.hidden)

theorem Kind.not_hidden {k : Kind} (h : k ≠ .nil) : k.hidden = false := by
  cases k <;> first | rfl | exact absurd rfl h

theorem Holds.ne_nil {p : Program} {k : Kind} {t : Ty} (h : Holds p k t) : k ≠ .nil := by
  rintro rfl
  exact h

@[simp] theorem visible_nil : visible [] = [] := rfl

theorem visible_append (Γ Δ : List (String × Kind)) :
    visible (Γ ++ Δ) = visible Γ ++ visible Δ := List.filter_append ..

theorem visible_cons {x : String} {k : Kind} (h : k ≠ .nil) (Γ : List (String × Kind)) :
    visible ((x, k) :: Γ) = (x, k) :: visible Γ := by
  simp [visible, Kind.not_hidden h]

theorem visible_hidden (x : String) (Γ : List (String × Kind)) :
    visible ((x, .nil) :: Γ) = visible Γ := by
  simp [visible, Kind.hidden]

/-- A variable of the type `t` can have the kind `k`. -/
def Keeps (p : Program) : Kind → Ty → Prop
  | .owned k, t | .held k _, t => Holds p (.slice k) t
  | .point T ks _, t => t = .ptr (.named T) ∧ Holds p (.strct T ks) (.named T)
  | k, t => Holds p k t

theorem Holds.keeps {p : Program} {k : Kind} {t : Ty} (h : Holds p k t) : Keeps p k t := by
  cases k <;> first | exact h | exact h.elim

theorem Holds.copies {p : Program} {k : Kind} {t : Ty} (h : Holds p k t) : k.copies := by
  cases k <;> first | rfl | exact h.elim

theorem Keeps.holds {p : Program} {k : Kind} {t : Ty} (h : Keeps p k t) (hk : k.copies) :
    Holds p k t := by
  cases k <;> first | exact h | cases hk

theorem Keeps.ne_nil {p : Program} {k : Kind} {t : Ty} (h : Keeps p k t) : k ≠ .nil := by
  rintro rfl
  exact h

/-- `Vars p O m Γ E R`: the variables `R` of the store interpreter have in the
store `m` the values that `E` has, in the same order, and the kinds of `Γ`.
The variables of the package come after them in `R`, and `Γ` and `E` have those
that code changes. No two have the same address, so an assignment changes one
of them. `R` does not have the hidden variables of `Γ`. -/
inductive Vars (p : Program) (O : Nat → Prop) (m : Store) :
    List (String × Kind) → Eval.Env → List (String × Nat × Ty) → Prop where
  | nil {Γ : List (String × Kind)} {E : Eval.Env} :
    (∀ r ∈ p.globals, (load m { addr := r.2.1 }).isSome) → Distinct p → Shared p O m Γ E → Vars p O m Γ E p.globals
  | cons {x : String} {k : Kind} {v : Eval.Val} {w : Memory.Val} {a : Nat} {t : Ty}
    {Γ : List (String × Kind)} {E : Eval.Env} {R : List (String × Nat × Ty)} :
    x ≠ "_" → x ≠ "" → load m { addr := a } = some w → Has p O m k v w t → Keeps p k t →
      (∀ r ∈ R, r.2.1 ≠ a) → Vars p O m Γ E R → Vars p O m ((x, k) :: Γ) ((x, v) :: E) ((x, a, t) :: R)
  | hidden {x : String} {v : Eval.Val} {Γ : List (String × Kind)} {E : Eval.Env}
    {R : List (String × Nat × Ty)} :
    Vars p O m Γ E R → Vars p O m ((x, .nil) :: Γ) ((x, v) :: E) R

variable {p : Program} {O : Nat → Prop} {m m' : Store} {S : Sigs} {κ : List Kind} {Γ : List (String × Kind)} {E : Eval.Env}
  {R : List (String × Nat × Ty)}

theorem lookup_names {α β : Type} : ∀ {as : List (String × α)} {bs : List (String × β)},
    as.map (·.1) = bs.map (·.1) → ∀ x, bs.lookup x = none → as.lookup x = none
  | [], [], _, _, _ => rfl
  | (y, a) :: as, (z, b) :: bs, h, x, hx => by
    simp only [List.map_cons, List.cons.injEq] at h
    obtain ⟨rfl, h⟩ := h
    simp only [List.lookup_cons] at hx ⊢
    split at hx
    · cases hx
    · exact lookup_names h x hx
  | [], _ :: _, h, _, _ => by simp at h
  | _ :: _, [], h, _, _ => by simp at h

theorem Shared.empty : Shared p O m [] [] := ⟨rfl, by simp, by simp⟩

theorem lookup_reverse {β : Type} {as : List (String × β)} (hd : (as.map (·.1)).Nodup) (x : String) :
    as.reverse.lookup x = as.lookup x := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    obtain ⟨y, b⟩ := a
    simp only [List.map_cons, List.nodup_cons] at hd
    rw [List.reverse_cons, List.lookup_append, ih hd.2]
    by_cases e : x = y
    · subst e
      have : as.lookup x = none := by
        cases h : as.lookup x with
        | none => rfl
        | some b' => exact absurd (List.mem_map.mpr ⟨_, mem_of_lookup h, rfl⟩) hd.1
      simp [this]
    · simp [List.lookup_cons, beq_eq_false_iff_ne.mpr e]

theorem Shared.reverse (h : Shared p O m Γ E) : Shared p O m Γ.reverse E.reverse := by
  have hE : (E.map (·.1)).Nodup := h.names ▸ h.nodup
  refine ⟨by simp [h.names], by
    rw [List.map_reverse]
    exact List.pairwise_reverse.mpr (h.nodup.imp Ne.symm), fun {x k} hx => ?_⟩
  rw [lookup_reverse h.nodup] at hx
  rw [lookup_reverse hE]
  exact h.value hx

theorem Shared.mono (h : Shared p O m Γ E) (ha : Arrays O m m')
    (hm : ∀ r ∈ p.globals, load m' { addr := r.2.1 } = load m { addr := r.2.1 }) :
    Shared p O m' Γ E := by
  refine ⟨h.names, h.nodup, fun hx => ?_⟩
  obtain ⟨h1, h2, v, w, a, t, hv, hr, hl, hh, ht⟩ := h.value hx
  exact ⟨h1, h2, v, w, a, t, hv, hr, by rw [hm _ (mem_of_lookup hr)]; exact hl, hh.mono ha, ht⟩

theorem find_eq (R : Env) (x : String) : R.find x = R.flatten.lookup x := by
  unfold Env.find
  induction R with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.findSome?_cons, List.flatten_cons, List.lookup_append, ih]
    cases b.lookup x <;> rfl

theorem Vars.length (h : Vars p O m Γ E R) : E.length = Γ.length := by
  induction h with
  | nil _ _ hs => simpa using congrArg List.length hs.names
  | cons _ _ _ _ _ _ _ ih => simp [ih]
  | hidden _ ih => simp [ih]

/-- What `Vars` says about one variable. -/
theorem Vars.find (h : Vars p O m Γ E R) {x : String} {k : Kind} (hx : Γ.lookup x = some k)
    (hk : k ≠ .nil) : x ≠ "_" ∧ x ≠ "" ∧ ∃ v w a t, E.lookup x = some v ∧ R.lookup x = some (a, t) ∧
      load m { addr := a } = some w ∧ Has p O m k v w t ∧ Keeps p k t := by
  induction h with
  | nil _ _ hs =>
    obtain ⟨h1, h2, v, w, a, t, h3, h4, h5, h6, h7⟩ := hs.value hx
    exact ⟨h1, h2, v, w, a, t, h3, h4, h5, h6, h7.keeps⟩
  | @cons y k' v w a t _ _ _ h1 h2 hl hv ht _ _ ih =>
    simp only [List.lookup_cons] at hx ⊢
    by_cases e : x = y
    · subst e
      simp only [beq_self_eq_true, Option.some.injEq] at hx ⊢
      subst hx
      exact ⟨h1, h2, _, _, _, _, rfl, rfl, hl, hv, ht⟩
    · simp only [beq_eq_false_iff_ne.mpr e] at hx ⊢
      exact ih hx
  | @hidden y _ _ _ _ _ ih =>
    simp only [List.lookup_cons] at hx ⊢
    by_cases e : x = y
    · subst e
      simp at hx
      exact absurd hx.symm hk
    · simp only [beq_eq_false_iff_ne.mpr e] at hx ⊢
      exact ih hx

theorem Vars.none (h : Vars p O m Γ E R) {x : String} (hx : Γ.lookup x = none) :
    E.lookup x = none ∧ R.lookup x = p.globals.lookup x := by
  induction h with
  | nil _ _ hs => exact ⟨lookup_names hs.names x hx, rfl⟩
  | @cons y k' v w a t _ _ _ _ _ _ _ _ _ _ ih =>
    simp only [List.lookup_cons] at hx ⊢
    by_cases e : x = y
    · subst e
      simp at hx
    · simp only [beq_eq_false_iff_ne.mpr e] at hx ⊢
      exact ih hx
  | @hidden y _ _ _ _ _ ih =>
    simp only [List.lookup_cons] at hx ⊢
    by_cases e : x = y
    · subst e
      simp at hx
    · simp only [beq_eq_false_iff_ne.mpr e] at hx ⊢
      exact ih hx

theorem Vars.env {R : Env} (h : Vars p O m Γ E R.flatten) {G : Start} (hG : G.In m)
    (hf : G.Fits O m)
    (hs : ∀ x k, G.shared.lookup x = some k → Γ.lookup x = some k ∧ k.copies ∧
      R.find x = p.globals.lookup x)
    (hlow : ∀ x k r, G.shared.lookup x = Option.none → Γ.lookup x = some k → k ≠ .nil → R.find x = some r →
      G.store.length ≤ r.1) :
    EnvAgrees p O G (Γ.lookup ·) m E R := by
  refine ⟨⟨hG, hf⟩, fun x => ?_, fun x k hx => ?_, hlow⟩
  · dsimp only
    split
    · next k hx =>
      intro hk
      obtain ⟨h1, _, v, w, a, t, hv, ha, hl, hh, _⟩ := h.find hx hk
      exact ⟨h1, v, w, a, t, hv, by rw [find_eq, ha], hl, hh⟩
    · next hx => rw [find_eq]; exact h.none hx
  · obtain ⟨h1, hk, h2⟩ := hs x k hx
    obtain ⟨_, h3, _, _, _, _, _, hr, _, _, ht⟩ := h.find h1 (Kind.copies.ne_nil hk)
    rw [← find_eq, h2] at hr
    exact ⟨h1, Kind.copies.ne_nil hk, h3, h2, fun r hr' => by
      obtain rfl := Option.some.inj (hr.symm.trans hr')
      exact ht.holds hk⟩

/-- A step that leaves the objects of the variables as they are. -/
theorem Vars.mono (h : Vars p O m Γ E R) (ha' : Arrays O m m')
    (hm : ∀ r ∈ R, load m' { addr := r.2.1 } = load m { addr := r.2.1 }) : Vars p O m' Γ E R := by
  induction h with
  | nil hG hd hs => exact .nil (fun r hr => by rw [hm r hr]; exact hG r hr) hd (hs.mono ha' hm)
  | cons h1 h2 hl hv ht ha _ ih =>
    refine .cons h1 h2 ?_ (hv.mono ha') ht ha (ih fun r hr => hm r (List.mem_cons_of_mem _ hr))
    rw [hm _ List.mem_cons_self]
    exact hl
  | hidden _ ih => exact .hidden (ih hm)

theorem Vars.addr (h : Vars p O m Γ E R) : ∀ r ∈ R, r.2.1 < m.length := by
  have key : ∀ {a : Nat}, (load m { addr := a }).isSome → a < m.length := by
    intro a hl
    unfold load at hl
    split at hl
    · next h => exact (List.getElem?_eq_some_iff.mp h).1
    · cases hl
  induction h with
  | nil hG _ _ => exact fun r hr => key (hG r hr)
  | cons _ _ hl _ _ _ _ ih =>
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact key (by simp [hl])
    · exact ih r hr
  | hidden _ ih => exact ih

/-- The innermost variable, when `R` has more than those of the package. -/
theorem Vars.uncons {x : String} {k : Kind} {r : String × Nat × Ty}
    (h : Vars p O m ((x, k) :: Γ) E (r :: R)) (hk : k ≠ .nil) (hg : p.globals.length ≤ R.length) :
    ∃ v w a t E', E = (x, v) :: E' ∧ r = (x, a, t) ∧ x ≠ "_" ∧ x ≠ "" ∧
      load m { addr := a } = some w ∧ Has p O m k v w t ∧ Keeps p k t ∧ (∀ r ∈ R, r.2.1 ≠ a) ∧
      Vars p O m Γ E' R := by
  generalize he : r :: R = R' at h
  cases h with
  | nil => have := congrArg List.length he; simp at this; omega
  | cons h1 h2 hl hv ht ha h =>
    simp only [List.cons.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨_, _, _, _, _, rfl, rfl, h1, h2, hl, hv, ht, ha, h⟩
  | hidden => exact absurd rfl hk

/-- How a variable has what it owns: a slice whose array the code can change, one that a
loop holds, or a pointer to a struct. -/
inductive Hold where
  | slice
  | held
  | struct (access : Access)

/-- The array or the struct of a variable that owns it, and how the variable has it. -/
def ownRef : Kind → Option Memory.Val → List (Nat × Hold)
  | .owned _, some (.slice (some s)) => [(s.array.addr, .slice)]
  | .held .., some (.slice (some s)) => [(s.array.addr, .held)]
  | .point _ _ ac, some (.ptr (some l)) => [(l.addr, .struct ac)]
  | _, _ => []

theorem ownRef_copies {k : Kind} (h : k.copies) (w : Option Memory.Val) : ownRef k w = [] := by
  cases k <;> first | rfl | cases h

/-- The arrays that belong to the variables of `Γ` and `R`. -/
def owners (m : Store) : List (String × Kind) → List (String × Nat × Ty) → List (Nat × Hold)
  | [], _ => []
  | (_, .nil) :: Γ, R => owners m Γ R
  | (_, _) :: _, [] => []
  | (_, k) :: Γ, r :: R => ownRef k (load m { addr := r.2.1 }) ++ owners m Γ R

theorem owners_cons {k : Kind} (h : k ≠ .nil) (m : Store) (x : String) (Γ : List (String × Kind))
    (r : String × Nat × Ty) (R : List (String × Nat × Ty)) :
    owners m ((x, k) :: Γ) (r :: R) = ownRef k (load m { addr := r.2.1 }) ++ owners m Γ R := by
  cases k <;> first | rfl | exact absurd rfl h

theorem owners_congr : ∀ {Γ : List (String × Kind)} {R : List (String × Nat × Ty)},
    (∀ r ∈ R, load m' { addr := r.2.1 } = load m { addr := r.2.1 }) → owners m' Γ R = owners m Γ R
  | [], _, _ => by simp [owners]
  | (x, k) :: Γ, R, h => by
    by_cases hk : k = .nil
    · subst hk
      simp only [owners]
      exact owners_congr h
    · cases R with
      | nil => cases k <;> first | rfl | exact absurd rfl hk
      | cons r R =>
        rw [owners_cons hk, owners_cons hk, h r List.mem_cons_self,
          owners_congr fun r hr => h r (List.mem_cons_of_mem _ hr)]

/-- No variable of the package owns an array. -/
theorem owners_copies : ∀ {Γ : List (String × Kind)} {R : List (String × Nat × Ty)},
    (∀ d ∈ Γ, d.2.copies) → owners m Γ R = []
  | [], _, _ => by simp [owners]
  | (x, k) :: Γ, R, h => by
    have hk := h _ List.mem_cons_self
    cases R with
    | nil => cases k <;> first | rfl | cases hk
    | cons r R =>
      rw [owners_cons (Kind.copies.ne_nil hk), ownRef_copies hk,
        owners_copies fun d hd => h d (List.mem_cons_of_mem _ hd)]
      rfl

theorem owners_append (m : Store) (Γ : List (String × Kind)) (R : List (String × Nat × Ty)) :
    ∀ (Δ : List (String × Kind)) {S : List (String × Nat × Ty)}, S.length = (visible Δ).length →
      owners m (Δ ++ Γ) (S ++ R) = owners m Δ S ++ owners m Γ R
  | [], S, h => by
    obtain rfl : S = [] := List.eq_nil_of_length_eq_zero h
    simp [owners]
  | (x, k) :: Δ, S, h => by
    by_cases hk : k = .nil
    · subst hk
      rw [visible_hidden] at h
      exact owners_append m Γ R Δ h
    · rw [visible_cons hk] at h
      cases S with
      | nil => cases h
      | cons s S =>
        rw [List.cons_append, List.cons_append, owners_cons hk, owners_cons hk,
          owners_append m Γ R Δ (by simpa using h), List.append_assoc]

theorem lookup_of_mem {β : Type} {as : List (String × β)} (hd : (as.map (·.1)).Nodup) {x : String}
    {b : β} (h : (x, b) ∈ as) : as.lookup x = some b := by
  induction as with
  | nil => cases h
  | cons a as ih =>
    obtain ⟨y, c⟩ := a
    simp only [List.map_cons, List.nodup_cons] at hd
    rcases List.mem_cons.mp h with h' | h'
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h'
      simp
    · have : x ≠ y := by
        rintro rfl
        exact hd.1 (List.mem_map.mpr ⟨(x, b), h', rfl⟩)
      simpa [List.lookup_cons, beq_eq_false_iff_ne.mpr this] using ih hd.2 h'

/-- A value that no variable owns, when fewer arrays are in `O`. -/
theorem Shared.fewer {O' : Nat → Prop} (h : Shared p O' m Γ E) (ho : ∀ a, O a → O' a) :
    Shared p O m Γ E := by
  refine ⟨h.names, h.nodup, fun hx => ?_⟩
  obtain ⟨h1, h2, v, w, a, t, hv, hr, hl, hh, ht⟩ := h.value hx
  exact ⟨h1, h2, v, w, a, t, hv, hr, hl, hh.fewer ht.copies ho, ht⟩

theorem Shared.copies (h : Shared p O m Γ E) : ∀ d ∈ Γ, d.2.copies := fun ⟨_, _⟩ hd =>
  have ⟨_, _, _, _, _, _, _, _, _, _, ht⟩ := h.value (lookup_of_mem h.nodup hd)
  ht.copies

/-- Declare a variable. -/
theorem Vars.declare (h : Vars p O m Γ E R) {x : String} {k : Kind} {v : Eval.Val} {w : Memory.Val}
    {t : Ty} (h1 : x ≠ "_") (h2 : x ≠ "") (hv : Has p O m k v w t) (ht : Keeps p k t) :
    Vars p O (m ++ [.var w]) ((x, k) :: Γ) ((x, v) :: E) ((x, m.length, t) :: R) := by
  have ha := h.addr
  have hm : Arrays O m (m ++ [.var w]) := .of_prefix (List.prefix_append _ _)
  refine .cons h1 h2 (by simp [load, Memory.Val.get]) (hv.mono hm) ht (fun r hr => Nat.ne_of_lt (ha r hr))
    (h.mono hm fun r hr => ?_)
  simp [load, List.getElem?_append_left (ha r hr)]

theorem set_names {x : String} {v : Eval.Val} : ∀ E : Eval.Env, (E.set x v).map (·.1) = E.map (·.1)
  | [] => rfl
  | (y, u) :: E => by
    simp only [Eval.Env.set]
    split <;> simp [set_names E]

theorem lookup_set_self {x : String} {v u : Eval.Val} : ∀ {E : Eval.Env}, E.lookup x = some u →
    (E.set x v).lookup x = some v
  | (y, u') :: E, h => by
    simp only [Eval.Env.set]
    by_cases e : x = y
    · subst e; simp
    · simp only [List.lookup_cons, beq_eq_false_iff_ne.mpr e] at h
      simp [beq_eq_false_iff_ne.mpr (Ne.symm e), List.lookup_cons, beq_eq_false_iff_ne.mpr e,
        lookup_set_self h]

theorem lookup_set_ne {x y : String} {v : Eval.Val} (h : y ≠ x) : ∀ {E : Eval.Env},
    (E.set x v).lookup y = E.lookup y
  | [] => rfl
  | (z, u) :: E => by
    simp only [Eval.Env.set]
    by_cases e : z = x
    · subst e
      simp [List.lookup_cons, beq_eq_false_iff_ne.mpr h]
    · simp [beq_eq_false_iff_ne.mpr e, List.lookup_cons, lookup_set_ne h]

/-- Assign to a variable. -/
theorem Vars.assign (h : Vars p O m Γ E R) {x : String} {k : Kind} (hx : Γ.lookup x = some k)
    (hk : k.copies) (hO : ∀ r ∈ R, ¬ O r.2.1) {v : Eval.Val} {w : Memory.Val}
    (hv : ∀ t, Holds p k t → Has p O m k v w t) :
    ∃ a t m', Arrays O m m' ∧ R.lookup x = some (a, t) ∧ Holds p k t ∧ store m { addr := a } w = some m' ∧
      Vars p O m' Γ (E.set x v) R ∧ owners m' Γ R = owners m Γ R := by
  have key : ∀ {a : Nat} {w₀ : Memory.Val}, load m { addr := a } = some w₀ →
      (∀ es, w₀ ≠ .array es) → ¬ O a → Arrays O m (m.set a (.var w)) ∧
      store m { addr := a } w = some (m.set a (.var w)) ∧
        load (m.set a (.var w)) { addr := a } = some w ∧
        ∀ b, b ≠ a → load (m.set a (.var w)) { addr := b } = load m { addr := b } := by
    intro a w₀ hl hna hOa
    unfold load at hl
    split at hl
    · next u hu =>
      have lt := (List.getElem?_eq_some_iff.mp hu).1
      refine ⟨fun b v' hv' hb => ?_, by simp [store, hu, Memory.Val.put], by simp [load, lt, Memory.Val.get], ?_⟩
      · have : a ≠ b := by
          rintro rfl
          rcases hv' with h | ⟨es, rfl⟩
          · exact hOa h
          obtain rfl : u = .array es := by simpa [hu] using hb
          exact hna es (by simpa [Memory.Val.get] using hl.symm)
        rw [List.getElem?_set_ne this]
        exact hb
      · intro b hb
        simp [load, List.getElem?_set_ne (Ne.symm hb)]
    · cases hl
  induction h with
  | @nil Γ E hG hd hs =>
    obtain ⟨h1, h2, v₀, w₀, a, t, hE, hr, hl, hh, ht⟩ := hs.value hx
    obtain ⟨har, hst, hl', other⟩ := key hl hh.not_array (hO _ (mem_of_lookup hr))
    refine ⟨a, t, _, har, hr, ht, hst, .nil (fun r hr' => ?_) hd ⟨?_, hs.nodup, fun {y k'} hy => ?_⟩, by
      rw [owners_copies hs.copies, owners_copies hs.copies]⟩
    · by_cases e : r.2.1 = a
      · rw [e, hl']; rfl
      · rw [other _ e]; exact hG r hr'
    · rw [set_names]; exact hs.names
    · by_cases e : y = x
      · subst e
        obtain rfl : k = k' := by simpa [hx] using hy
        exact ⟨h1, h2, v, w, a, t, lookup_set_self hE, hr, hl', (hv t ht).mono har, ht⟩
      · obtain ⟨h1', h2', v', w', a', t', hE', hr'', hl'', hh', ht'⟩ := hs.value hy
        exact ⟨h1', h2', v', w', a', t', by rw [lookup_set_ne e]; exact hE', hr'',
          by rw [other _ (hd hr'' hr e)]; exact hl'', hh'.mono har, ht'⟩
  | @cons y k' u w₀ a t _ E R h1 h2 hl hu ht ha h ih =>
    simp only [List.lookup_cons] at hx ⊢
    by_cases e : x = y
    · subst e
      simp only [beq_self_eq_true, Option.some.injEq] at hx ⊢
      subst hx
      obtain ⟨har, hs, hl', other⟩ := key hl hu.not_array (hO _ List.mem_cons_self)
      have hot := fun r hr => other _ (ha r hr)
      refine ⟨a, t, _, har, rfl, ht.holds hk, hs, ?_, by
        rw [owners_cons (Kind.copies.ne_nil hk), owners_cons (Kind.copies.ne_nil hk), ownRef_copies hk, ownRef_copies hk,
          owners_congr hot]⟩
      simp only [Eval.Env.set, beq_self_eq_true, if_true]
      exact .cons h1 h2 hl' ((hv t (ht.holds hk)).mono har) ht ha (h.mono har hot)
    · simp only [beq_eq_false_iff_ne.mpr e] at hx ⊢
      obtain ⟨b, s, m', har, hb, hs, hm, h', ho⟩ := ih hx fun r hr => hO r (List.mem_cons_of_mem _ hr)
      have hne : a ≠ b := fun e => ha _ (mem_of_lookup hb) e.symm
      obtain ⟨_, _, _, w₁, b', s', _, hb', hw₁, hv₁, _⟩ := h.find hx (Kind.copies.ne_nil hk)
      obtain ⟨rfl, rfl⟩ : b = b' ∧ s = s' := by simpa [hb] using hb'
      obtain ⟨_, hs', _, other⟩ := key hw₁ hv₁.not_array (hO _ (List.mem_cons_of_mem _ (mem_of_lookup hb)))
      have : m' = m.set b (.var w) := by rw [hs'] at hm; exact (Option.some.inj hm).symm
      subst this
      have hla := other a hne
      refine ⟨b, s, _, har, hb, hs, hm, ?_, by
        rw [owners_cons ht.ne_nil, owners_cons ht.ne_nil, hla, ho]⟩
      simp only [Eval.Env.set, beq_eq_false_iff_ne.mpr (Ne.symm e)]
      exact .cons h1 h2 (by rw [hla]; exact hl) (hu.mono har) ht ha h'
  | @hidden y _ _ _ _ _ ih =>
    simp only [List.lookup_cons] at hx
    by_cases e : x = y
    · subst e
      simp at hx
      exact absurd hx.symm (Kind.copies.ne_nil hk)
    · simp only [beq_eq_false_iff_ne.mpr e] at hx
      obtain ⟨b, s, m', har, hb, hs, hm, h', ho⟩ := ih hx hO
      refine ⟨b, s, m', har, hb, hs, hm, ?_, ho⟩
      simp only [Eval.Env.set, beq_eq_false_iff_ne.mpr (Ne.symm e)]
      exact .hidden h'

/-- Leave the innermost variables. -/
theorem Vars.drop {Δ : List (String × Kind)} {S : List (String × Nat × Ty)}
    (h : Vars p O m (Δ ++ Γ) E (S ++ R)) (hl : S.length = (visible Δ).length)
    (hg : p.globals.length ≤ R.length) :
    Vars p O m Γ (E.drop Δ.length) R := by
  induction Δ generalizing E S with
  | nil =>
    obtain rfl : S = [] := List.eq_nil_of_length_eq_zero hl
    exact h
  | cons d Δ ih =>
    obtain ⟨x, k⟩ := d
    by_cases hk : k = .nil
    · subst hk
      rw [visible_hidden] at hl
      generalize he : S ++ R = R' at h
      cases h with
      | nil _ _ hs =>
        obtain ⟨_, _, _, _, _, _, _, _, _, _, ht⟩ := hs.value (x := x) (k := .nil) (by simp)
        exact absurd rfl ht.ne_nil
      | cons _ _ _ _ ht => exact absurd rfl ht.ne_nil
      | hidden h => exact ih (S := S) (he ▸ h) hl
    · rw [visible_cons hk] at hl
      cases S with
      | nil => cases hl
      | cons s S =>
        obtain ⟨_, _, _, _, E', rfl, _, _, _, _, _, _, _, h⟩ := h.uncons hk (by simp; omega)
        exact ih h (by simpa using hl)

/-! ### Values of variables -/

/-- The kind of a variable that gets its type from its first value. -/
def Kind.ofVar : Kind → Kind
  | .const => .int
  | .nil => .err
  | k => k

theorem ofVar_takes (k : Kind) : Takes k.ofVar k := by
  cases k <;> simp [Takes, Kind.ofVar]

/-- A variable that gets its type from its first value, which is not `nil`. -/
theorem Has.first {k : Kind} {v : Eval.Val} {w : Memory.Val} {s t : Ty} (h : Has p O m k v w s)
    (hk : k ≠ .nil) (ht : Holds p k.ofVar t) :
    Run.assignable p t (w, s) = some w ∧ Has p O m k.ofVar v w t := by
  have := h.assignable (ofVar_takes k) ht
  rwa [h.stored hk] at this

theorem Has.defaultType {k : Kind} {v : Eval.Val} {w : Memory.Val} {s : Ty}
    (hw : p.impl.width = 64) (h : Has p O m k v w s) (hk : k.copies) :
    ∃ t, defaultType p s = some t ∧ Holds p k.ofVar t := by
  cases h with
  | int h =>
    refine ⟨s, ?_, h⟩
    obtain ⟨_, h⟩ := h
    cases s <;> simp_all [Run.defaultType]
  | byte h =>
    refine ⟨s, ?_, h⟩
    obtain ⟨_, h⟩ := h
    cases s <;> simp_all [Run.defaultType]
  | const =>
    exact ⟨.num "int" true 64, by simp [Run.defaultType, basicType, hw], "int",
      by simp [under, under.go, typeFuel]⟩
  | bool h =>
    rcases h with h | rfl
    · refine ⟨s, ?_, h⟩
      cases s <;> simp_all [Run.defaultType, IsBool]
    · exact ⟨.bool, rfl, by simp [Kind.ofVar, Holds, HoldsScalar, IsBool, under, under.go, typeFuel]⟩
  | str h =>
    rcases h with h | rfl
    · refine ⟨s, ?_, h⟩
      cases s <;> simp_all [Run.defaultType, IsString]
    · exact ⟨.string, rfl, by simp [Kind.ofVar, Holds, HoldsScalar, IsString, under, under.go, typeFuel]⟩
  | err => exact ⟨.error, rfl, rfl⟩
  | nil | owned | held | point => cases hk
  | strct hT h hf =>
    refine ⟨s, ?_, hT, _, h, hf.typed⟩
    cases s <;> simp_all [Run.defaultType]
  | slice h ht =>
    refine ⟨s, ?_, _, h, ht⟩
    cases s <;> simp_all [Run.defaultType]

/-! ### Basic statements -/

/-- The kinds of the variables in each block, innermost first. -/
abbrev Ctx := List (List (String × Kind))

def Ctx.declare (Γ : Ctx) (x : String) (k : Kind) : Ctx :=
  match Γ with
  | [] => [[(x, k)]]
  | b :: bs => ((x, k) :: b) :: bs

theorem Ctx.declare_flatten (Γ : Ctx) (x : String) (k : Kind) :
    (Γ.declare x k).flatten = (x, k) :: Γ.flatten := by
  cases Γ <;> rfl

/-- A statement, a list of statements, a part of an `if` that can be missing,
or the clauses of a `switch`. -/
inductive Code where
  | stmt (s : Stmt)
  | list (ss : List Stmt)
  | opt (s : Option Stmt)
  /-- The clauses `cs` on the value of the switch expression, `v` in
  `Spec/Eval.lean` and `w` in `Spec/Run.lean`. `dflt` is the body of a
  `default` clause before them. -/
  | clauses (v : Eval.Val) (w : TVal) (cs : List CaseClause) (dflt : Option (List Stmt))

/-- Each case expression is basic, and `==` compares it with a value of the
kind `k`. -/
def BasicCases (S : Sigs) (K : String → Option Kind) (k : Kind) (es : List Expr) : Prop :=
  ∀ e ∈ es, ∃ k', Basic S K e k' ∧ (opKind .eq k k' = some .bool ∨ k = .byte ∧ Bytes S K e k' ∨
    ∃ T ks, k = .strct T ks ∧ k' = k ∧ "_" ∉ ks.map (·.1))

/-- A value of this kind does not refer to the store. -/
def Kind.flat : Kind → Bool
  | .strct .. => true
  | k => k.scalar

theorem Has.flat {k : Kind} {v : Eval.Val} {w : Memory.Val} {t : Ty} (h : Has p O m k v w t) (hk : k.flat)
    (O' : Nat → Prop) (m' : Store) : Has p O' m' k v w t := by
  cases h with
  | strct hT hu h => exact .strct hT hu (h.any m')
  | slice | owned | held | point => cases hk
  | int h1 h2 => exact .int h1 h2
  | const h => exact .const h
  | bool h => exact .bool h
  | str h => exact .str h
  | byte h => exact .byte h
  | err => exact .err
  | nil => exact .nil

theorem flat_ofVar {k : Kind} (h : k.scalar ∨ k.flat ∧ ∃ t, Holds p k t) : k.ofVar.flat := by
  cases k <;> first | rfl | exact absurd h (by simp [Kind.scalar, Kind.flat])

/-- The switch expression has the kind `k`, and it is not `nil`. The type of a struct must
exist. A missing expression is `true`. -/
def BasicTag (p : Program) (S : Sigs) (K : String → Option Kind) : Option Expr → Kind → Prop
  | none, k => k = .bool
  | some e, k => Basic S K e k ∧ k.copies ∧ (k.scalar ∨ k.flat ∧ ∃ t, Holds p k t)

/-- An assignment to a variable or a declaration: a statement that can start an
`if`, and that ends normally or panics. -/
def simple : Option Stmt → Bool
  | none | some (.assign ..) | some (.incDec ..) => true
  | _ => false

/-- `es` gives two or more values, of the kinds `ks`: they are as many
expressions, or one call of a function or a method with as many results. -/
inductive Several (S : Sigs) (Γ : String → Option Kind) : List Expr → List Kind → Prop where
  | list {es : List Expr} {ks : List Kind} :
    2 ≤ es.length → es.length = ks.length →
      (∀ i (h : i < es.length) (h' : i < ks.length), Basic S Γ es[i] ks[i]) → Several S Γ es ks
  | call {s s' : Span} {g : String} {args : List Expr} {as as' ks : List Kind} :
    2 ≤ ks.length → S.funcs g = some (as, ks) → S.Callable g → Γ g = none → args.length = as.length →
      as'.length = as.length →
      (∀ i (h : i < args.length) (h' : i < as'.length), Basic S Γ args[i] as'[i]) →
      (∀ i (h : i < as.length) (h' : i < as'.length), Takes as[i] as'[i]) →
      Several S Γ [.call s (.ident s' g) args false] ks
  | method {s s' : Span} {x : Expr} {T g : String} {fs : List (String × Kind)} {args : List Expr}
      {as as' ks : List Kind} :
    2 ≤ ks.length → S.methods T g = some (.strct T fs :: as, ks) → S.Callable (Eval.methodName T g) →
      Eval.pkgName x = false → Basic S Γ x (.strct T fs) → args.length = as.length → as'.length = as.length →
      (∀ i (h : i < args.length) (h' : i < as'.length), Basic S Γ args[i] as'[i]) →
      (∀ i (h : i < as.length) (h' : i < as'.length), Takes as[i] as'[i]) →
      Several S Γ [.call s (.selector s' x g) args false] ks
  | reader {s s' s'' : Span} {x T g : String} {fs : List (String × Kind)} {args : List Expr}
      {as as' ks : List Kind} :
    2 ≤ ks.length → S.readers T g = some (fs, as, ks) → S.Callable (Eval.methodName T g) → S.Readable Γ x T fs →
      args.length = as.length → as'.length = as.length →
      (∀ i (h : i < args.length) (h' : i < as'.length), Basic S Γ args[i] as'[i]) →
      (∀ i (h : i < as.length) (h' : i < as'.length), Takes as[i] as'[i]) →
      Several S Γ [.call s (.selector s' (.ident s'' x) g) args false] ks

/-- The value of `e'` is a new pointer to a struct of the type `T`, and `e` is the struct for
`Spec/Eval.lean`. -/
inductive MakesStruct (S : Sigs) (Γ : String → Option Kind) : Expr → Expr → String → List (String × Kind) → Prop where
  | lit {su sc : Span} {te : Expr} {es : List Expr} {T : String} {fs : List (String × Kind)} :
    Basic S Γ (.composite sc (some te) es) (.strct T fs) →
      MakesStruct S Γ (.composite sc (some te) es) (.unary su "&" (.composite sc (some te) es)) T fs
  | call {s s' : Span} {g : String} {args : List Expr} {as as' : List Kind} {T : String}
      {fs : List (String × Kind)} :
    S.makers g = some (as, T, fs) → S.Callable g → Γ g = none → args.length = as.length →
      as'.length = as.length →
      (∀ i (h : i < args.length) (h' : i < as'.length), Basic S Γ args[i] as'[i]) →
      (∀ i (h : i < as.length) (h' : i < as'.length), Takes as[i] as'[i]) →
      MakesStruct S Γ (.call s (.ident s' g) args false) (.call s (.ident s' g) args false) T fs

/-- Variables or results of the kinds `ks` take values of the kinds `ks'`. -/
def TakesAll (ks ks' : List Kind) : Prop :=
  ks'.length = ks.length ∧ ∀ i (h : i < ks.length) (h' : i < ks'.length), Takes ks[i] ks'[i]

/-- The variables after `names := …` with values of the kinds `ks`. The blank
identifier declares nothing. -/
def Ctx.declareAll (Γ : Ctx) : List String → List Kind → Ctx
  | x :: xs, k :: ks => declareAll (if x = "_" then Γ else Γ.declare x k.ofVar) xs ks
  | _, _ => Γ

/-- The code can assign the variables that code changes: `Spec/Eval.lean` passes them
to it, and it returns them. -/
def Sigs.Writer (S : Sigs) : Prop :=
  S.start.fixed = false ∧ S.start.shared = S.state.reverse ∧ S.start.returned = S.state ∧ S.state ≠ [] ∧
    (S.state.map (·.1)).Nodup ∧ "_" ∉ S.state.map (·.1) ∧ S.start.lends = none

/-- `e` is a call of a function that assigns variables of the package, with results
of the kinds `rs`. -/
def WriterCall (S : Sigs) (K : String → Option Kind) (e : Expr) (rs : List Kind) : Prop :=
  S.Writer ∧ ∃ (s s' : Span) (g : String) (args : List Expr) (as as' : List Kind),
    e = .call s (.ident s' g) args false ∧ S.writers g = some (as, rs) ∧ K g = none ∧
    args.length = as.length ∧ as'.length = as.length ∧
    (∀ i (h : i < args.length) (h' : i < as'.length), Basic S K args[i] as'[i]) ∧
    ∀ i (h : i < as.length) (h' : i < as'.length), Takes as[i] as'[i]

/-- `Γ` with hidden variables `ts`. -/
def Ctx.hide (Γ : Ctx) : List String → Ctx
  | [] => Γ
  | t :: ts => (Γ.declare t .nil).hide ts

/-- `x = t` for each `x` of `xs`, with the `t` of `ts` at the same place. -/
def backs (s : Span) : List String → List String → List Stmt
  | x :: xs, t :: ts => .assign s "=" [.ident s x] [.ident s t] :: backs s xs ts
  | _, _ => []

/-- The names `ts`, one for each variable of `V`, are new, and `names` has none of them and
none of these variables. -/
def Sigs.Hides (S : Sigs) (V names ts : List String) : Prop :=
  ts.length = V.length ∧ ts.Nodup ∧ "_" ∉ ts ∧
    (∀ t ∈ ts, t ∉ names ∧ t ∉ V ∧ S.start.shared.lookup t = none) ∧ ∀ x ∈ names, x ∉ V

/-- A method can change the struct of the variable `x`: `x` points to it, or it is a variable
of the function that holds it. -/
def Sigs.Lendable (S : Sigs) (K : String → Option Kind) (x T : String) (fs : List (String × Kind)) : Prop :=
  (∃ ac, K x = some (.point T fs ac) ∧ ac ≠ .read) ∨ K x = some (.strct T fs) ∧ S.start.shared.lookup x = none

/-- The code can assign the fields `fs` of the struct of `x`, which holds the struct or points to it. -/
def Sigs.Settable (S : Sigs) (K : String → Option Kind) (x T : String) (fs : List (String × Kind)) : Prop :=
  (∃ ac, K x = some (.point T fs ac) ∧ ac ≠ .read) ∨ K x = some (.strct T fs) ∧ S.start.Writes x

/-- `e` is a call `x.g(…)` of a method that changes the struct of `x`. -/
def LenderCall (S : Sigs) (K : String → Option Kind) (e : Expr) (x : String) (rs : List Kind) : Prop :=
  ∃ (s s' s'' : Span) (g T : String) (args : List Expr) (fs : List (String × Kind)) (as as' : List Kind),
    e = .call s (.selector s' (.ident s'' x) g) args false ∧ S.lenders T g = some (fs, as, rs) ∧
    S.Callable (Eval.methodName T g) ∧ S.Lendable K x T fs ∧ x ≠ "_" ∧
    args.length = as.length ∧ as'.length = as.length ∧
    (∀ i (h : i < args.length) (h' : i < as'.length), Basic S K args[i] as'[i]) ∧
    ∀ i (h : i < as.length) (h' : i < as'.length), Takes as[i] as'[i]

/-- `e` is a call after which the variables `V` have new values, with results of the kinds
`rs`. In `Spec/Eval.lean` the call returns the new values after the results. -/
inductive ChangingCall (S : Sigs) (K : String → Option Kind) (e : Expr) : List String → List Kind → Prop where
  | writer {rs : List Kind} : WriterCall S K e rs → ChangingCall S K e (S.state.map (·.1)) rs
  | lender {x : String} {rs : List Kind} : LenderCall S K e x rs → ChangingCall S K e [x] rs

theorem ChangingCall.nonempty {K : String → Option Kind} {e : Expr} {V : List String} {rs : List Kind}
    {S : Sigs} (h : ChangingCall S K e V rs) : V ≠ [] := by
  cases h with
  | writer h => simpa using h.1.2.2.2.1
  | lender => simp

theorem ChangingCall.is_call {K : String → Option Kind} {e : Expr} {V : List String} {rs : List Kind}
    {S : Sigs} (h : ChangingCall S K e V rs) : ∃ s f args, e = .call s f args false := by
  cases h with
  | writer h => obtain ⟨_, s, s', g, args, _, _, rfl, _⟩ := h; exact ⟨_, _, _, rfl⟩
  | lender h => obtain ⟨s, s', s'', g, T, args, _, _, _, rfl, _⟩ := h; exact ⟨_, _, _, rfl⟩

/-- No variable that a call changes is blank. -/
theorem ChangingCall.blank {K : String → Option Kind} {e : Expr} {V : List String} {rs : List Kind}
    (h : ChangingCall S K e V rs) : ∀ x ∈ V, x ≠ "_" := by
  cases h with
  | writer h => exact fun x hx e => h.1.2.2.2.2.2.1 (e ▸ hx)
  | lender h =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hne, _⟩ := h
    simpa using hne

/-- The function returns the variables `W` after its results in `Spec/Eval.lean`. -/
def Start.Gives (G : Start) (Γ : Ctx) (W : List String) : Prop :=
  G.Plain ∧ W = [] ∨ G.Returns ∧ W = G.returned.map (·.1) ∨
    ∃ r T fs, G.lends = some (T, fs) ∧ G.makes = none ∧ Γ.flatten.lookup r = some (.point T fs .lent) ∧ W = [r]

/-- The kind of a variable in a `return`. No code of the function runs after it, so a
slice that belonged to one variable is like any other. -/
def Kind.frozen : Kind → Kind
  | .owned k | .held k _ => .slice k
  | k => k

/-- The kinds of the variables in a `return`. -/
def Ctx.frozen (Γ : Ctx) (x : String) : Option Kind := (Γ.flatten.lookup x).map Kind.frozen

/-- The code can use the value of `e`. When `e` has a value without a slice, it can read
or pass on the slices that belong to one variable: when it ends, nothing else has them. -/
def Uses (S : Sigs) (Γ : Ctx) (e : Expr) (k : Kind) : Prop :=
  Basic S (Γ.flatten.lookup ·) e k ∨ k.scalar ∧ Basic S Γ.frozen e k

theorem Basic.uses {S : Sigs} {Γ : Ctx} {e : Expr} {k : Kind} (h : Basic S (Γ.flatten.lookup ·) e k) :
    Uses S Γ e k := .inl h

/-- `e` makes an array: it is a literal or a call of `make`. -/
def makesArray : Expr → Bool
  | .composite .. | .call _ (.ident _ "make") (.sliceType .. :: _) _ => true
  | _ => false

/-- `Γ` with the kind `k'` for the variable `x`. -/
def setKind (x : String) (k' : Kind) : List (String × Kind) → List (String × Kind)
  | [] => []
  | (y, k) :: Γ => if x = y then (y, k') :: Γ else (y, k) :: setKind x k' Γ

/-- The same for the innermost variable `x` of some blocks. -/
def Ctx.hold (x : String) (k' : Kind) : Ctx → Ctx
  | [] => []
  | c :: Γ => if (c.lookup x).isSome then setKind x k' c :: Γ else c :: hold x k' Γ

/-- A variable of the kind `s` holds a slice of elements of the kind `k`, and a loop over
it cannot change them. -/
def Kind.Fixed (s k : Kind) : Prop := s = .slice k ∨ ∃ r, s = .held k r

/-- A loop can go over the slice `e`. It can be a part of a slice that the loop cannot change. -/
def Over (S : Sigs) (K : String → Option Kind) (e : Expr) (k : Kind) : Prop :=
  Basic S K e (.slice k) ∨ ∃ s x r, K x = some (.held k r) ∧ (e = .ident s x ∨
    ∃ s' low, e = .sliceExpr s' (.ident s x) low none ∧ ∀ i, low = some i → ∃ ki, Takes .int ki ∧ Basic S K i ki)

theorem Kind.Fixed.over {s k : Kind} (h : s.Fixed k) {K : String → Option Kind} {x : String}
    (hx : K x = some s) (sp : Span) : Over S K (.ident sp x) k := by
  rcases h with rfl | ⟨r, rfl⟩
  · exact .inl (.var hx rfl)
  · exact .inr ⟨sp, x, r, hx, .inl rfl⟩

theorem Kind.Fixed.elems {s k : Kind} (h : s.Fixed k) : s.Elems k :=
  h.imp_right .inr

/-- `s` is a `range` loop. -/
def isRange : Stmt → Bool
  | .range .. => true
  | _ => false

/-- Both programs resolve the name to the built-in append. -/
def AppendBuiltin (p : Program) (q : Eval.Program) : Prop :=
  p.impl.width = 64 ∧ Eval.builtin q "append" = some .append ∧
    p.funcs.lookup "append" = none ∧ p.types.lookup "append" = none ∧
    p.names.contains "append" = false ∧ p.globals.lookup "append" = none

/-- `BasicCode p q S κ Γ c c' Γ'`: the code `c` declares, assigns and tests variables
of basic types, and it returns values that results of the kinds `κ` take. It
calls the functions of `S`. The variables are those of `Γ`
before it and those of `Γ'` after it. `p` and `q` are the declarations for
`Spec/Run.lean` and for `Spec/Eval.lean`. `Spec/Eval.lean` runs `c`, and
`Spec/Run.lean` runs `c'`. The two differ when `Spec/Eval.lean` rewrites the body
of a function. -/
inductive BasicCode (p : Program) (q : Eval.Program) (S : Sigs) (κ : List Kind) : Ctx → Code → Code → Ctx → Prop where
  | nil {Γ : Ctx} : BasicCode p q S κ Γ (.list []) (.list []) Γ
  | cons {Γ Γ₁ Γ₂ : Ctx} {s s' : Stmt} {ss ss' : List Stmt} :
    BasicCode p q S κ Γ (.stmt s) (.stmt s') Γ₁ → BasicCode p q S κ Γ₁ (.list ss)
        (.list ss') Γ₂ →
      BasicCode p q S κ Γ (.list (s :: ss)) (.list (s' :: ss')) Γ₂
  /-- The preceding statement establishes a length bound for this append.
  Unlike the general append rule, this does not need a limit in the value interpreter. -/
  | boundedAppend {Γ Δ Γ₂ : Ctx} {st st' : Stmt} {sp sx sc sf sy : Span} {x : String}
      {es : List Expr} {k : Kind} {ks : List Kind} {ss ss' : List Stmt} :
    BasicCode p q S κ Γ (.stmt st) (.stmt st') Δ →
    (∀ f E E' vs, Eval.execStmt q f E st = some (.normal E') → E'.lookup x = some (.slice vs) →
      vs.length + es.length ≤ 2 ^ 63 - 1) →
    AppendBuiltin p q → Δ.flatten.lookup x = some (.owned k) → Δ.flatten.lookup "append" = none →
    ks.length = es.length →
    (∀ i (h : i < es.length) (h' : i < ks.length), Basic S (Δ.flatten.lookup ·) es[i] ks[i]) →
    (∀ i (h' : i < ks.length), Takes k ks[i]) →
    BasicCode p q S κ Δ (.list ss) (.list ss') Γ₂ →
    BasicCode p q S κ Γ
      (.list (st :: .assign sp "=" [.ident sx x] [.call sc (.ident sf "append") (.ident sy x :: es) false] :: ss))
      (.list (st' :: .assign sp "=" [.ident sx x] [.call sc (.ident sf "append") (.ident sy x :: es) false] :: ss')) Γ₂
  /-- `a, b := g(…)` for a function `g` that assigns package variables. `ts` are the
  names for their new values. -/
  | defineCall {Γ Γ₂ : Ctx} {sp s : Span} {ls : List Expr} {e : Expr} {names ts V : List String}
      {ks : List Kind} {ss ss' : List Stmt} :
    Eval.lhsNames ls = some names → names ≠ [] → names.length = ks.length → (∀ k ∈ ks, k.copies) →
      (names.filter (· ≠ "_")).Nodup → (∀ x ∈ names, x ≠ "" ∧ Γ.flatten.lookup x = none) →
      S.Hides V names ts → ChangingCall S (Γ.flatten.lookup ·) e V ks →
      BasicCode p q S κ ((Γ.declareAll names ks).hide ts) (.list ss) (.list ss') Γ₂ →
      BasicCode p q S κ Γ
        (.list (.assign sp ":=" (ls ++ ts.map (.ident s)) [e] :: (backs s V ts ++ ss)))
        (.list (.assign sp ":=" ls [e] :: ss')) Γ₂
  /-- `x.f = g(…)`. `Spec/Eval.lean` sets the field from the new variable `r`, after it assigns
  the variables that the call changes. -/
  | fieldCall {Γ Γ₂ : Ctx} {sp s sl sx : Span} {x f T r : String} {e : Expr} {fs : List (String × Kind)}
      {k k' : Kind} {ts V : List String} {ss ss' : List Stmt} :
    S.Settable (Γ.flatten.lookup ·) x T fs → (fs.map (·.1)).Nodup → fs.lookup f = some k → Takes k k' →
      r ≠ "_" → S.start.shared.lookup r = none → x ∉ r :: ts →
      S.Hides V [r] ts → ChangingCall S (Γ.flatten.lookup ·) e V [k'] →
      BasicCode p q S κ (Γ.hide (r :: ts)) (.list ss) (.list ss') Γ₂ →
      BasicCode p q S κ Γ
        (.list (.assign sp ":=" ([r].map (.ident s) ++ ts.map (.ident s)) [e] ::
          (backs s V ts ++ .assign sp "=" [.selector sl (.ident sx x) f] [.ident s r] :: ss)))
        (.list (.assign sp "=" [.selector sl (.ident sx x) f] [e] :: ss')) Γ₂
  /-- `return g(…)`. `rs` are names for the results. The code after it does not run. -/
  | retCall {Γ : Ctx} {sp s : Span} {e : Expr} {rs ts V W : List String} {ks : List Kind}
      {ss ss' : List Stmt} :
    rs ≠ [] → rs.length = ks.length → rs.Nodup → "_" ∉ rs → S.Hides V rs ts →
      ChangingCall S (Γ.flatten.lookup ·) e V ks → TakesAll κ ks →
      S.start.Gives Γ W → (∀ x ∈ W, x ∉ rs ∧ x ∉ ts) →
      BasicCode p q S κ Γ
        (.list (.assign sp ":=" (rs.map (.ident s) ++ ts.map (.ident s)) [e] ::
          (backs s V ts ++ .ret sp (rs.map (.ident s) ++ W.map (.ident s)) :: ss)))
        (.list (.ret sp [e] :: ss')) Γ
  | none {Γ : Ctx} : BasicCode p q S κ Γ (.opt none) (.opt none) Γ
  | some {Γ Γ₁ : Ctx} {s s' : Stmt} :
    BasicCode p q S κ Γ (.stmt s) (.stmt s') Γ₁ → BasicCode p q S κ Γ (.opt (some s))
        (.opt (some s')) Γ₁
  | block {Γ Γ₁ : Ctx} {sp : Span} {ss ss' : List Stmt} :
    BasicCode p q S κ ([] :: Γ) (.list ss) (.list ss') Γ₁ → BasicCode p q S κ Γ (.stmt (.block sp ss))
        (.stmt (.block sp ss')) Γ
  | ret {Γ : Ctx} {sp : Span} {e : Expr} {k k' : Kind} :
    S.start.Plain → κ = [k'] → Basic S Γ.frozen e k → Takes k' k → BasicCode p q S κ Γ (.stmt (.ret sp [e]))
        (.stmt (.ret sp [e])) Γ
  /-- `return a, b`, or `return f(…)` with several results. -/
  | rets {Γ : Ctx} {sp : Span} {es : List Expr} {ks : List Kind} :
    S.start.Plain → Several S Γ.frozen es ks → TakesAll κ ks → BasicCode p q S κ Γ (.stmt (.ret sp es))
        (.stmt (.ret sp es)) Γ
  /-- `return es` in a function that assigns a variable of the package.
  `Spec/Eval.lean` returns the values of these variables too. -/
  | retState {Γ : Ctx} {sp s : Span} {es : List Expr} {ks : List Kind} :
    S.start.returned ≠ [] → S.start.Returns → es.length = ks.length →
      (∀ i (h : i < es.length) (h' : i < ks.length), Basic S Γ.frozen es[i] ks[i]) →
      TakesAll κ ks →
      BasicCode p q S κ Γ (.stmt (.ret sp (es ++ (S.start.returned.map (·.1)).map (.ident s))))
        (.stmt (.ret sp es)) Γ
  /-- `return es` in a method that changes its receiver, which is the pointer `r`. In the
  owner form, it returns the struct too. -/
  | retLent {Γ : Ctx} {sp s : Span} {es : List Expr} {ks : List Kind} {r T : String}
      {fs : List (String × Kind)} :
    S.start.lends = some (T, fs) → S.start.makes = none → Γ.flatten.lookup r = some (.point T fs .lent) → es.length = ks.length →
      (∀ i (h : i < es.length) (h' : i < ks.length), Basic S Γ.frozen es[i] ks[i]) →
      TakesAll κ ks →
      BasicCode p q S κ Γ (.stmt (.ret sp (es ++ [.ident s r]))) (.stmt (.ret sp es)) Γ
  /-- `return x` for a pointer that the function made. `Spec/Eval.lean` returns the struct. -/
  | retPoint {Γ : Ctx} {sp s : Span} {x T : String} {fs : List (String × Kind)} :
    S.start.makes = some (T, fs) → κ = [.point T fs .made] → Γ.flatten.lookup x = some (.point T fs .made) →
      BasicCode p q S κ Γ (.stmt (.ret sp [.ident s x])) (.stmt (.ret sp [.ident s x])) Γ
  /-- `return &T{…}`, or `return g(…)` for a function that returns a new pointer. -/
  | retNew {Γ : Ctx} {sp : Span} {e e' : Expr} {T : String} {fs : List (String × Kind)} :
    S.start.makes = some (T, fs) → κ = [.point T fs .made] → MakesStruct S Γ.frozen e e' T fs →
      BasicCode p q S κ Γ (.stmt (.ret sp [e])) (.stmt (.ret sp [e'])) Γ
  | brk {Γ : Ctx} {sp : Span} : BasicCode p q S κ Γ (.stmt (.brk sp)) (.stmt (.brk sp)) Γ
  | cont {Γ : Ctx} {sp : Span} : BasicCode p q S κ Γ (.stmt (.cont sp)) (.stmt (.cont sp)) Γ
  /-- `x := e`. The innermost block does not have `x` yet: Go refuses the
  statement when it declares nothing. -/
  | define {Γ : Ctx} {sp sx : Span} {x : String} {e : Expr} {k : Kind} :
    x ≠ "_" → S.start.Fresh x → Γ.head?.bind (·.lookup x) = none → Uses S Γ e k →
      k.copies →
      BasicCode p q S κ Γ (.stmt (.assign sp ":=" [.ident sx x] [e]))
        (.stmt (.assign sp ":=" [.ident sx x] [e])) (Γ.declare x k.ofVar)
  | assign {Γ : Ctx} {sp sx : Span} {x : String} {e : Expr} {k k' : Kind} :
    Γ.flatten.lookup x = some k → k.copies → Uses S Γ e k' → Takes k k' →
      S.start.Writes x →
      BasicCode p q S κ Γ (.stmt (.assign sp "=" [.ident sx x] [e]))
        (.stmt (.assign sp "=" [.ident sx x] [e])) Γ
  /-- `a, b := …`. All names are new, or blank. -/
  | defineAll {Γ : Ctx} {sp : Span} {ls es : List Expr} {names : List String} {ks : List Kind} :
    Eval.lhsNames ls = some names → names.length = ks.length → (∀ k ∈ ks, k.copies) →
      (names.filter (· ≠ "_")).Nodup → (∀ x ∈ names, x ≠ "" ∧ Γ.flatten.lookup x = none) →
      Several S (Γ.flatten.lookup ·) es ks →
      BasicCode p q S κ Γ (.stmt (.assign sp ":=" ls es)) (.stmt (.assign sp ":=" ls es)) (Γ.declareAll names ks)
  /-- `a, b = …`. A name can be blank. -/
  | assignAll {Γ : Ctx} {sp : Span} {ls es : List Expr} {names : List String}
      {ks ks' : List Kind} :
    Eval.lhsNames ls = some names → names.length = ks.length →
      (∀ i (h : i < names.length) (h' : i < ks.length), names[i] = "_" ∨
        Γ.flatten.lookup names[i] = some ks[i] ∧ ks[i].copies ∧ S.start.Writes names[i]) →
      Several S (Γ.flatten.lookup ·) es ks' → TakesAll ks ks' →
      BasicCode p q S κ Γ (.stmt (.assign sp "=" ls es)) (.stmt (.assign sp "=" ls es)) Γ
  /-- `a, b = g(…)` for a function `g` that assigns package variables. The names are not
  among these variables: `Spec/Eval.lean` assigns the variables after the names, and
  Go assigns the names after the call. -/
  | assignCall {Γ : Ctx} {sp s : Span} {ls : List Expr} {e : Expr} {names V : List String}
      {ks ks' : List Kind} :
    Eval.lhsNames ls = some names → names ≠ [] → names.length = ks.length →
      (∀ i (h : i < names.length) (h' : i < ks.length), names[i] = "_" ∨
        Γ.flatten.lookup names[i] = some ks[i] ∧ ks[i].copies ∧ S.start.Writes names[i]) →
      (∀ x ∈ names, x ∉ V) → ChangingCall S (Γ.flatten.lookup ·) e V ks' → TakesAll ks ks' →
      BasicCode p q S κ Γ (.stmt (.assign sp "=" (ls ++ V.map (.ident s)) [e]))
        (.stmt (.assign sp "=" ls [e])) Γ
  /-- The statement `g(…)`. -/
  | exprCall {Γ : Ctx} {sp s : Span} {e : Expr} {V : List String} {ks : List Kind} :
    ChangingCall S (Γ.flatten.lookup ·) e V ks →
      BasicCode p q S κ Γ (.stmt (.assign sp "=" ((List.replicate ks.length "_").map (.ident s) ++
        V.map (.ident s)) [e])) (.stmt (.expr sp e)) Γ
  /-- `x.f = e`. -/
  | assignField {Γ : Ctx} {sp sl sx : Span} {x f T : String} {e : Expr} {ks : List (String × Kind)}
      {k k' : Kind} :
    Γ.flatten.lookup x = some (.strct T ks) → (ks.map (·.1)).Nodup → ks.lookup f = some k →
      Uses S Γ e k' → Takes k k' → S.start.Writes x →
      BasicCode p q S κ Γ (.stmt (.assign sp "=" [.selector sl (.ident sx x) f] [e]))
        (.stmt (.assign sp "=" [.selector sl (.ident sx x) f] [e])) Γ
  /-- `x.f = e` for a variable `x` that points to its struct. -/
  | assignPoint {Γ : Ctx} {ac : Access} {sp sl sx : Span} {x f T : String} {e : Expr} {ks : List (String × Kind)}
      {k k' : Kind} :
    Γ.flatten.lookup x = some (.point T ks ac) → ac ≠ .read → (ks.map (·.1)).Nodup → ks.lookup f = some k →
      Uses S Γ e k' → Takes k k' →
      BasicCode p q S κ Γ (.stmt (.assign sp "=" [.selector sl (.ident sx x) f] [e]))
        (.stmt (.assign sp "=" [.selector sl (.ident sx x) f] [e])) Γ
  /-- `x.f += e`, which `Spec/Eval.lean` runs as `x.f = x.f + e`. -/
  | compoundPoint {Γ : Ctx} {ac : Access} {sp sb sl sx : Span} {op x f T : String} {o : BinOp} {e : Expr}
      {ks : List (String × Kind)} {k k' : Kind} :
    AssignKind.ofString? op = some (.compound o) → Γ.flatten.lookup x = some (.point T ks ac) → ac ≠ .read →
      (ks.map (·.1)).Nodup → ks.lookup f = some k → Uses S Γ e k' → opKind o k k' = some k →
      BasicCode p q S κ Γ (.stmt (.assign sp "=" [.selector sl (.ident sx x) f]
          [.binary sb (op.dropEnd 1).toString (.selector sl (.ident sx x) f) e]))
        (.stmt (.assign sp op [.selector sl (.ident sx x) f] [e])) Γ
  /-- `x.f++`, which `Spec/Eval.lean` runs as `x.f = x.f + 1`. -/
  | incDecPoint {Γ : Ctx} {ac : Access} {sp sb sn sl sx : Span} {op x f T raw : String} {ks : List (String × Kind)} :
    op = "++" ∨ op = "--" → Eval.intLit? raw = some 1 → Γ.flatten.lookup x = some (.point T ks ac) → ac ≠ .read →
      (ks.map (·.1)).Nodup → ks.lookup f = some .int →
      BasicCode p q S κ Γ (.stmt (.assign sp "=" [.selector sl (.ident sx x) f]
          [.binary sb (op.dropEnd 1).toString (.selector sl (.ident sx x) f) (.lit sn .int raw)]))
        (.stmt (.incDec sp op (.selector sl (.ident sx x) f))) Γ
  /-- `x := &T{…}`, or `x := g(…)` for a function that returns a new pointer.
  `Spec/Eval.lean` gives `x` the struct. -/
  | definePoint {Γ : Ctx} {sp sx : Span} {x T : String} {e e' : Expr} {ks : List (String × Kind)} :
    x ≠ "_" → S.start.Fresh x → Γ.head?.bind (·.lookup x) = none →
      MakesStruct S (Γ.flatten.lookup ·) e e' T ks →
      BasicCode p q S κ Γ (.stmt (.assign sp ":=" [.ident sx x] [e]))
        (.stmt (.assign sp ":=" [.ident sx x] [e'])) (Γ.declare x (.point T ks .made))
  /-- `x := e` for a new slice that the code changes later. -/
  | defineNew {Γ : Ctx} {sp sx : Span} {x : String} {e : Expr} {k : Kind} :
    x ≠ "_" → S.start.Fresh x → Γ.head?.bind (·.lookup x) = none → makesArray e →
      Basic S (Γ.flatten.lookup ·) e (.slice k) →
      BasicCode p q S κ Γ (.stmt (.assign sp ":=" [.ident sx x] [e]))
        (.stmt (.assign sp ":=" [.ident sx x] [e])) (Γ.declare x (.owned k))
  /-- `x = e` for a new slice. -/
  | assignNew {Γ : Ctx} {sp sx : Span} {x : String} {e : Expr} {k : Kind} :
    Γ.flatten.lookup x = some (.owned k) → makesArray e → Basic S (Γ.flatten.lookup ·) e (.slice k) →
      BasicCode p q S κ Γ (.stmt (.assign sp "=" [.ident sx x] [e]))
        (.stmt (.assign sp "=" [.ident sx x] [e])) Γ
  /-- `x = append(x, e, …)`. -/
  | append {Γ : Ctx} {sp sx sc sf sx' : Span} {x : String} {es : List Expr} {k : Kind} {ks' : List Kind} :
    Γ.flatten.lookup x = some (.owned k) → S.append = true → Γ.flatten.lookup "append" = none →
      ks'.length = es.length →
      (∀ i (h : i < es.length) (h' : i < ks'.length), Basic S (Γ.flatten.lookup ·) es[i] ks'[i]) →
      (∀ i (h' : i < ks'.length), Takes k ks'[i]) →
      BasicCode p q S κ Γ
        (.stmt (.assign sp "=" [.ident sx x] [.call sc (.ident sf "append") (.ident sx' x :: es) false]))
        (.stmt (.assign sp "=" [.ident sx x] [.call sc (.ident sf "append") (.ident sx' x :: es) false])) Γ
  /-- `x[i] = e`. -/
  | assignElem {Γ : Ctx} {sp sl sx : Span} {x : String} {i e : Expr} {k ki k' : Kind} :
    Γ.flatten.lookup x = some (.owned k) → Basic S (Γ.flatten.lookup ·) i ki → Takes .int ki →
      Uses S Γ e k' → Takes k k' →
      BasicCode p q S κ Γ (.stmt (.assign sp "=" [.index sl (.ident sx x) i] [e]))
        (.stmt (.assign sp "=" [.index sl (.ident sx x) i] [e])) Γ
  | compound {Γ : Ctx} {sp sx : Span} {op : String} {o : BinOp} {x : String} {e : Expr}
      {k k' : Kind} :
    AssignKind.ofString? op = some (.compound o) → S.start.Writes x → Γ.flatten.lookup x = some k →
      Uses S Γ e k' → opKind o k k' = some k →
      BasicCode p q S κ Γ (.stmt (.assign sp op [.ident sx x] [e]))
        (.stmt (.assign sp op [.ident sx x] [e])) Γ
  | incDec {Γ : Ctx} {sp sx : Span} {op : String} {x : String} :
    op = "++" ∨ op = "--" → Γ.flatten.lookup x = some .int → S.start.Writes x →
      BasicCode p q S κ Γ (.stmt (.incDec sp op (.ident sx x)))
        (.stmt (.incDec sp op (.ident sx x))) Γ
  | var {Γ : Ctx} {sp sg sv : Span} {x : String} {te e : Expr} {t : Ty} {k k' : Kind} :
    x ≠ "_" → S.start.Fresh x → typeOf p te = some t → Holds p k t → Uses S Γ e k' →
      Takes k k' →
      BasicCode p q S κ Γ (.stmt (.decl sp (.mk sg "var" [.value sv [x] (some te) [e]])))
        (.stmt (.decl sp (.mk sg "var" [.value sv [x] (some te) [e]]))) (Γ.declare x k)
  | varZero {Γ : Ctx} {sp sg sv : Span} {x : String} {te : Expr} {t : Ty} {k : Kind} :
    x ≠ "_" → S.start.Fresh x → typeOf p te = some t → Holds p k t → Eval.zeroOf q te = some k.zero →
      BasicCode p q S κ Γ (.stmt (.decl sp (.mk sg "var" [.value sv [x] (some te) []])))
        (.stmt (.decl sp (.mk sg "var" [.value sv [x] (some te) []]))) (Γ.declare x k)
  /-- `var x []T` for a slice that the code changes later. -/
  | varOwned {Γ : Ctx} {sp sg sv : Span} {x : String} {te : Expr} {t : Ty} {k : Kind} :
    x ≠ "_" → S.start.Fresh x → typeOf p te = some t → Holds p (.slice k) t →
      Eval.zeroOf q te = some (.slice []) →
      BasicCode p q S κ Γ (.stmt (.decl sp (.mk sg "var" [.value sv [x] (some te) []])))
        (.stmt (.decl sp (.mk sg "var" [.value sv [x] (some te) []]))) (Γ.declare x (.owned k))
  | ite {Γ Γ₁ Γ₂ Γ₃ : Ctx} {sp : Span} {i els els' : Option Stmt} {c : Expr} {body body' : Stmt} :
    simple i → BasicCode p q S κ ([] :: Γ) (.opt i) (.opt i) Γ₁ → Uses S Γ₁ c .bool →
      BasicCode p q S κ Γ₁ (.stmt body) (.stmt body') Γ₂ → BasicCode p q S κ Γ₁ (.opt els)
        (.opt els') Γ₃ →
      BasicCode p q S κ Γ (.stmt (.ifStmt sp i c body els))
        (.stmt (.ifStmt sp i c body' els')) Γ
  /-- The clauses are basic whatever the value of the switch expression is. -/
  | switch {Γ Γ₁ : Ctx} {sp bsp : Span} {i : Option Stmt} {tag : Option Expr} {k : Kind}
      {cs cs' : List CaseClause} :
    simple i → BasicCode p q S κ ([] :: Γ) (.opt i) (.opt i) Γ₁ → BasicTag p S (Γ₁.flatten.lookup ·) tag k →
      (∀ v w t, (∀ O m, Has p O m k.ofVar v w t) → Holds p k.ofVar t →
        BasicCode p q S κ Γ₁ (.clauses v (w, t) cs none) (.clauses v (w, t) cs' none) Γ₁) →
      BasicCode p q S κ Γ (.stmt (.switchStmt sp i tag bsp cs))
        (.stmt (.switchStmt sp i tag bsp cs')) Γ
  /-- `for x := start; x < stop; x++ { … }`, with the conditions that
  `Spec/Eval.lean` puts on the body: it does not change `x` or what `stop`
  reads. -/
  | count {Γ : Ctx} {sp sb : Span} {init post : Stmt} {sc sx : Span} {x : String}
      {start stop : Expr} {k : Kind} {reads : List String} {ss ss' : List Stmt} :
    Eval.countedHead (some init) (some (.binary sc "<" (.ident sx x) stop)) (some post) =
        some (x, start, stop, reads) →
      Eval.countedBodySafe (x :: reads) (.block sb ss) → Eval.lenBuiltin q reads →
      BasicCode p q S κ ([] :: Γ) (.stmt init) (.stmt init) ([(x, .int)] :: Γ) →
      Basic S (([(x, .int)] :: Γ).flatten.lookup ·) stop k → opKind .lt .int k = some .bool →
      BasicCode p q S κ ([(x, .int)] :: Γ) (.stmt post) (.stmt post) ([(x, .int)] :: Γ) →
      BasicCode p q S κ ([(x, .int)] :: Γ) (.stmt (.block sb ss)) (.stmt (.block sb ss')) ([(x, .int)] :: Γ) →
      BasicCode p q S κ Γ (.stmt (.forStmt sp (some init) (some (.binary sc "<" (.ident sx x) stop))
        (some post) (.block sb ss)))
        (.stmt (.forStmt sp (some init) (some (.binary sc "<" (.ident sx x) stop)) (some post) (.block sb ss'))) Γ
  /-- `for x < stop { …; x++ }`, with the conditions of `Spec/Eval.lean`, which
  runs it as a counted loop over a new variable `whileIndex x`. The code does
  not use that name, which no Go name can be. -/
  | while {Γ : Ctx} {sp sb sc sx : Span} {x : String} {stop : Expr} {k : Kind}
      {reads : List String} {ss ss' : List Stmt} :
    (Eval.whileForm sp none (some (.binary sc "<" (.ident sx x) stop)) none sb ss).isSome →
      Eval.boundReads stop = some reads → Eval.whileIndex x ∉ reads →
      Eval.countedBodySafe (Eval.whileIndex x :: reads)
        (.block sb (.assign sp "=" [.ident sx x] [.ident sx (Eval.whileIndex x)] :: ss)) →
      Eval.lenBuiltin q reads → Proof.Unused.NoState q (Eval.whileIndex x) →
      Eval.whileIndex x ∉ Eval.stmtsIdents ss → Γ.flatten.lookup x = some .int →
      Basic S (Γ.flatten.lookup ·) stop k → opKind .lt .int k = some .bool →
      BasicCode p q S κ ([] :: Γ) (.stmt (.block sb ss)) (.stmt (.block sb ss')) ([] :: Γ) →
      BasicCode p q S κ Γ (.stmt (.forStmt sp none (some (.binary sc "<" (.ident sx x) stop)) none
        (.block sb ss)))
        (.stmt (.forStmt sp none (some (.binary sc "<" (.ident sx x) stop)) none (.block sb ss'))) Γ
  /-- `for _, x := range e { … }` over a slice, with the conditions of
  `Spec/Eval.lean`. -/
  | rangeElem {Γ : Ctx} {sp s₁ sx sb : Span} {x : String} {e : Expr} {k : Kind} {ss ss' : List Stmt} :
    x ≠ "_" → S.start.Fresh x → (Eval.Expr.idents e).contains x = false →
      Eval.countedBodySafe (x :: Eval.Expr.idents e) (.block sb ss) →
      Over S (Γ.flatten.lookup ·) e k →
      BasicCode p q S κ ([(x, k)] :: Γ) (.stmt (.block sb ss)) (.stmt (.block sb ss')) ([(x, k)] :: Γ) →
      BasicCode p q S κ Γ (.stmt (.range sp (some ":=") (some (.ident s₁ "_"))
        (some (.ident sx x)) e (.block sb ss)))
        (.stmt (.range sp (some ":=") (some (.ident s₁ "_")) (some (.ident sx x)) e (.block sb ss'))) Γ
  /-- `for i := range s { … }` over a slice variable `s`. -/
  | rangeIndex {Γ : Ctx} {sp s₁ sy sb : Span} {y s : String} {ks k : Kind} {ss ss' : List Stmt} :
    y ≠ "_" → S.start.Fresh y → y ≠ s → Eval.countedBodySafe [y, s] (.block sb ss) →
      Γ.flatten.lookup s = some ks → ks.Fixed k →
      BasicCode p q S κ ([(y, .int)] :: Γ) (.stmt (.block sb ss)) (.stmt (.block sb ss')) ([(y, .int)] :: Γ) →
      BasicCode p q S κ Γ (.stmt (.range sp (some ":=") (some (.ident sy y)) none (.ident s₁ s)
        (.block sb ss)))
        (.stmt (.range sp (some ":=") (some (.ident sy y)) none (.ident s₁ s) (.block sb ss'))) Γ
  /-- `for i, x := range s { … }` over a slice variable `s`. -/
  | rangeBoth {Γ : Ctx} {sp s₁ sy sx sb : Span} {y x s : String} {ks k : Kind} {st : Stmt}
      {ss ss' : List Stmt} :
    y ≠ "_" → S.start.Fresh y → x ≠ "_" → S.start.Fresh x → y ≠ s → x ≠ s → y ≠ x →
      Eval.countedBodySafe [y, s] (.block sb (st :: ss)) → Γ.flatten.lookup s = some ks → ks.Fixed k →
      BasicCode p q S κ ([(x, k), (y, .int)] :: Γ) (.stmt (.block sb (st :: ss)))
        (.stmt (.block sb ss'))
        ([(x, k), (y, .int)] :: Γ) →
      BasicCode p q S κ Γ (.stmt (.range sp (some ":=") (some (.ident sy y)) (some (.ident sx x))
        (.ident s₁ s) (.block sb (st :: ss))))
        (.stmt (.range sp (some ":=") (some (.ident sy y)) (some (.ident sx x)) (.ident s₁ s) (.block sb ss'))) Γ
  /-- A loop that does not change the slice `x`. After it, `x` still owns its array: the
  code in the loop can read `x`, but it cannot copy it. -/
  | hold {Γ : Ctx} {s s' : Stmt} {x : String} {k : Kind} :
    Γ.flatten.lookup x = some (.owned k) → isRange s →
      (∀ r, BasicCode p q S κ (Γ.hold x (.held k r)) (.stmt s) (.stmt s') (Γ.hold x (.held k r))) →
      BasicCode p q S κ Γ (.stmt s) (.stmt s') Γ
  | noClause {Γ : Ctx} {v : Eval.Val} {w : TVal} : BasicCode p q S κ Γ (.clauses v w [] none)
        (.clauses v w [] none) Γ
  | runDefault {Γ Γ₁ : Ctx} {v : Eval.Val} {w : TVal} {body body' : List Stmt} :
    BasicCode p q S κ ([] :: Γ) (.list body) (.list body') Γ₁ → BasicCode p q S κ Γ (.clauses v w [] (some body))
        (.clauses v w [] (some body')) Γ
  | default {Γ : Ctx} {v : Eval.Val} {w : TVal} {sp : Span} {body body' : List Stmt}
      {cs cs' : List CaseClause} {dflt dflt' : Option (List Stmt)} :
    BasicCode p q S κ Γ (.clauses v w cs (some body)) (.clauses v w cs' (some body')) Γ →
      BasicCode p q S κ Γ (.clauses v w (.mk sp none body :: cs) dflt)
        (.clauses v w (.mk sp none body' :: cs') dflt') Γ
  | case {Γ Γ₁ : Ctx} {v : Eval.Val} {w : Memory.Val} {t : Ty} {k : Kind} {sp : Span}
      {es : List Expr} {body body' : List Stmt} {cs cs' : List CaseClause} {dflt dflt' : Option (List Stmt)} :
    (∀ O m, Has p O m k v w t) → BasicCases S (Γ.flatten.lookup ·) k es → BasicCode p q S κ ([] :: Γ) (.list body)
        (.list body') Γ₁ →
      BasicCode p q S κ Γ (.clauses v (w, t) cs dflt) (.clauses v (w, t) cs' dflt') Γ →
      BasicCode p q S κ Γ (.clauses v (w, t) (.mk sp (some es) body :: cs) dflt)
        (.clauses v (w, t) (.mk sp (some es) body' :: cs') dflt') Γ

/-- The outcome after a block that starts with the variables `E`: those of the
block are gone. -/
def leave (E : Eval.Env) : Option Eval.Outcome → Option Eval.Outcome
  | some (.normal E') => some (.normal (E'.drop (E'.length - E.length)))
  | some (.brk E') => some (.brk (E'.drop (E'.length - E.length)))
  | some (.cont E') => some (.cont (E'.drop (E'.length - E.length)))
  | x => x

/-- A run of code in `Spec/Eval.lean`. -/
def evalCode (q : Eval.Program) (f : Nat) (E : Eval.Env) : Code → Option Eval.Outcome
  | .stmt s | .opt (some s) => Eval.execStmt q f E s
  | .list ss => Eval.exec q f E ss
  | .opt none => some (.normal E)
  | .clauses v _ cs dflt => leave E (Eval.execClauses q f E v cs dflt)

/-- A run of code in `Spec/Run.lean`. -/
def runCode (p : Program) (n : Nat) (R : Env) : Code → M (Flow × Env)
  | .stmt s | .opt (some s) => exec p n R s
  | .list ss => execList p n R ss
  | .opt none => pure (.normal, R)
  | .clauses _ w cs dflt => (·, R) <$> execClauses p n R w cs dflt

/-! ### Agreement -/

/-- What code keeps in the store: the objects that were there when the function
started, except the variables of the package that the function may change, and
the arrays that were there at a later point. -/
structure Base (p : Program) (G : Start) where
  objects : Store
  arrays : Store
  start : G.In objects
  /-- The struct of a caller that the function can change through a pointer. -/
  lent : Option Nat := none
  far : ∀ a, lent = some a → G.store.length ≤ a := by simp
  /-- The addresses of the variables of the package that the function may change. -/
  changes : List Nat
  sub : ∀ a ∈ changes, a ∈ G.changes
  write : G.fixed = false → ∀ x r, (G.shared.lookup x).isSome → p.globals.lookup x = some r → r.1 ∈ changes
  all : G.fixed = false → ∀ a ∈ G.changes, a ∈ changes
  bound : G.fixed = false → ∀ a ∈ G.changes, a < objects.length
  /-- The arrays that belong to variables of the callers. -/
  outer : Nat → Prop
  fits : ∀ a, outer a → G.store.length ≤ a ∧ a < objects.length
  /-- The arrays of `arrays` that can change, because they belong to a variable. -/
  loose : Nat → Prop
  /-- The arrays of `arrays` that belong to a variable. -/
  owned : Nat → Prop

/-- The store `m` has what `b` keeps. -/
def Base.In {G : Start} (b : Base p G) (m : Store) : Prop :=
  Kept (b.lent.toList ++ b.changes) b.objects m ∧ ArraysBut b.loose b.arrays m

/-- A variable of the function can own `a`: the function made it, or a caller lent it. -/
def Base.Mine {G : Start} (b : Base p G) (a : Nat × Hold) : Prop :=
  match a.2 with
  | .slice | .held | .struct .made => b.objects.length ≤ a.1
  | .struct .lent => b.lent = some a.1
  | .struct .read => True

/-- What `Spec/Eval.lean` returns after the results: the variables of the package that the
function changes, or the struct that a caller lends to it. When the function returns a new
pointer, no caller has its struct. -/
def Base.Given {G : Start} (b : Base p G) (O : Nat → Prop) (m : Store) (κ : List Kind) (ws : List TVal)
    (ss : Eval.Env) : Prop :=
  match G.makes, G.lends with
  | some (T, ks), _ => ss = [] ∧ κ = [.point T ks .made] ∧
    ∃ c, b.objects.length ≤ c ∧ ws = [(.ptr (some { addr := c }), .ptr (.named T))]
  | none, none => Shared p O m G.returned ss
  | none, some (T, ks) => ∃ c x vs, b.lent = some c ∧ ss = [(x, .strct vs)] ∧ Lent p O m T ks c vs

variable {G : Start} {b : Base p G} {κ : List Kind} {us : List TVal}

theorem Base.given (h : G.lends = none ∧ G.makes = none) {ss : Eval.Env} :
    b.Given O m κ us ss ↔ Shared p O m G.returned ss := by
  simp [Base.Given, h.1, h.2]

theorem Base.given_empty (h : G.Plain) : b.Given O m κ us [] := by
  rw [Base.given h.2, h.1]
  exact .empty

theorem Base.In.start {m : Store} (h : b.In m) : G.In m := by
  intro a o ha
  obtain ⟨o₁, h₁, e₁, v₁⟩ := b.start a o ha
  obtain ⟨o₂, h₂, e₂, v₂⟩ := h.1 a o₁ h₁
  refine ⟨o₂, h₂, fun hn => (e₂ fun hc => ?_).trans (e₁ hn), fun w hw => ?_⟩
  · rcases List.mem_append.mp hc with hc | hc
    · exact absurd (List.getElem?_eq_some_iff.mp ha).1 (Nat.not_lt.mpr (b.far a (by simpa using hc)))
    · exact hn (b.sub a hc)
  · obtain ⟨w₁, hw₁⟩ := v₁ w hw
    exact v₂ w₁ hw₁

/-- A block has the same variables in both, except for the hidden ones. These do not
hide a variable of the package that code changes. -/
def SameNames (G : Start) (c : List (String × Kind)) (d : List (String × Nat × Ty)) : Prop :=
  d.map (·.1) = (visible c).map (·.1) ∧ ∀ r ∈ c, r.2 = .nil → G.shared.lookup r.1 = none

theorem SameNames.empty : SameNames G [] [] := ⟨rfl, by simp⟩

theorem SameNames.cons {c : List (String × Kind)} {d : List (String × Nat × Ty)} (h : SameNames G c d)
    {x : String} {k : Kind} (hk : k ≠ .nil) (r : Nat × Ty) :
    SameNames G ((x, k) :: c) ((x, r) :: d) := by
  refine ⟨by simp [visible_cons hk, h.1], fun r hr => ?_⟩
  rcases List.mem_cons.mp hr with rfl | hr
  · exact fun e => absurd e hk
  · exact h.2 r hr

theorem SameNames.none {c : List (String × Kind)} {d : List (String × Nat × Ty)} (h : SameNames G c d)
    {x : String} (hd : d.lookup x = none) {k : Kind} (hk : c.lookup x = some k) : k = .nil := by
  refine Classical.byContradiction fun hn => ?_
  have hm : x ∈ (visible c).map (·.1) :=
    List.mem_map.mpr ⟨(x, k), List.mem_filter.mpr ⟨mem_of_lookup hk, by simp [Kind.not_hidden hn]⟩, rfl⟩
  rw [← h.1] at hm
  obtain ⟨⟨y, r⟩, hr, rfl⟩ := List.mem_map.mp hm
  rw [List.lookup_eq_none_iff] at hd
  simpa using hd _ hr

/-- The blocks of both have the same names. The outermost block of `R` has the
variables of the package. That of `Γ` has only those that code changes and that
the function uses. A function has a block of its own inside it. -/
inductive Blocks (p : Program) (G : Start) : Ctx → Env → Prop where
  | function {c : List (String × Kind)} {d : List (String × Nat × Ty)} :
    (∀ x k, G.shared.lookup x = some k → k.copies) → SameNames G c d →
      Blocks p G [c, G.shared] [d, p.globals]
  | cons {c : List (String × Kind)} {d : List (String × Nat × Ty)} {Γ : Ctx} {R : Env} :
    SameNames G c d → Blocks p G Γ R → Blocks p G (c :: Γ) (d :: R)

theorem Blocks.ne_nil {Γ : Ctx} {R : Env} (h : Blocks p G Γ R) : 2 ≤ Γ.length ∧ 2 ≤ R.length := by
  induction h with
  | function => simp
  | cons _ _ ih => simp only [List.length_cons]; omega

theorem Blocks.ext {Γ : Ctx} {R R' : Env} (h : Blocks p G Γ R) (h' : Blocks p G Γ R')
    (e : R.flatten = R'.flatten) : R = R' := by
  induction h generalizing R' with
  | function _ hd =>
    cases h' with
    | function _ hd' =>
      simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.append_cancel_right_eq] at e
      rw [e]
    | cons _ h => have := h.ne_nil.1; simp at this
  | cons hd h ih =>
    cases h' with
    | function => have := h.ne_nil.1; simp at this
    | cons hd' h' =>
      simp only [List.flatten_cons] at e
      have ⟨h1, h2⟩ := List.append_inj e
        (by simpa using congrArg List.length (hd.1.trans hd'.1.symm))
      rw [h1, ih h' h2]

theorem Blocks.globals {Γ : Ctx} {R : Env} (h : Blocks p G Γ R) :
    p.globals.length ≤ R.flatten.length := by
  induction h with
  | function => simp
  | cons _ _ ih => simp only [List.flatten_cons, List.length_append]; omega

theorem Blocks.inner {c : List (String × Kind)} {d : List (String × Nat × Ty)} {Γ : Ctx} {R : Env}
    (h : Blocks p G (c :: Γ) (d :: R)) : p.globals.length ≤ R.flatten.length := by
  cases h with
  | function => simp
  | cons _ h => exact h.globals

/-- A variable of the function is in one of its blocks, or it is one of the package. -/
theorem Blocks.mem {Γ : Ctx} {R : Env} (h : Blocks p G Γ R) {x : String} {k : Kind}
    (hx : Γ.flatten.lookup x = some k) (hk : k ≠ .nil) {r : Nat × Ty}
    (hr : R.flatten.lookup x = some r) : (∃ d ∈ R.dropLast, (x, r) ∈ d) ∨ (G.shared.lookup x).isSome ∧ p.globals.lookup x = some r := by
  induction h with
  | @function c d hn e =>
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.lookup_append] at hx hr
    cases hd : d.lookup x with
    | some r' =>
      obtain rfl : r' = r := by simpa [hd] using hr
      exact .inl ⟨d, by simp, mem_of_lookup hd⟩
    | none =>
      have hc : c.lookup x = none := by
        cases hc : c.lookup x with
        | none => rfl
        | some k' =>
          obtain rfl : k' = k := by simpa [hc] using hx
          exact absurd (e.none hd hc) hk
      exact .inr ⟨by simp_all, by simpa [hd] using hr⟩
  | @cons c d Γ R e h ih =>
    simp only [List.flatten_cons, List.lookup_append] at hx hr
    have hne : R ≠ [] := by rintro rfl; have := h.ne_nil.2; simp at this
    rw [List.dropLast_cons_of_ne_nil hne]
    cases hd : d.lookup x with
    | some r' =>
      obtain rfl : r' = r := by simpa [hd] using hr
      exact .inl ⟨d, by simp, mem_of_lookup hd⟩
    | none =>
      have hc : c.lookup x = none := by
        cases hc : c.lookup x with
        | none => rfl
        | some k' =>
          obtain rfl : k' = k := by simpa [hc] using hx
          exact absurd (e.none hd hc) hk
      rcases ih (by simpa [hc] using hx) (by simpa [hd] using hr) with ⟨d', h1, h2⟩ | h
      · exact .inl ⟨d', List.mem_cons_of_mem _ h1, h2⟩
      · exact .inr h

/-- No variable of the function hides one of the package that code changes. -/
theorem Blocks.shared {Γ : Ctx} {R : Env} (h : Blocks p G Γ R)
    (ha : ∀ d ∈ R.dropLast, ∀ r ∈ d, G.shared.lookup r.1 = none) {x : String} {k : Kind}
    (hx : G.shared.lookup x = some k) :
    Γ.flatten.lookup x = some k ∧ k.copies ∧ R.flatten.lookup x = p.globals.lookup x := by
  have key : ∀ {d : List (String × Nat × Ty)}, (∀ r ∈ d, G.shared.lookup r.1 = none) →
      d.lookup x = none := by
    intro d hd
    cases e : d.lookup x with
    | none => rfl
    | some r => have := hd _ (mem_of_lookup e); simp [hx] at this
  have out : ∀ {c : List (String × Kind)} {d : List (String × Nat × Ty)}, SameNames G c d →
      d.lookup x = none → c.lookup x = none := by
    intro c d e hd
    cases hc : c.lookup x with
    | none => rfl
    | some k' =>
      have := e.2 _ (mem_of_lookup hc) (e.none hd hc)
      simp [hx] at this
  induction h with
  | @function c d hn e =>
    have hd := key (ha d (by simp))
    have hc := out e hd
    exact ⟨by simp [List.lookup_append, hc, hx], hn x k hx, by simp [List.lookup_append, hd]⟩
  | @cons c d Γ R e h ih =>
    have hne : R ≠ [] := by rintro rfl; have := h.ne_nil.2; simp at this
    rw [List.dropLast_cons_of_ne_nil hne] at ha
    have hd := key (ha d List.mem_cons_self)
    have hc := out e hd
    obtain ⟨h1, hk, h2⟩ := ih fun d' h' => ha d' (List.mem_cons_of_mem _ h')
    exact ⟨by simp [List.lookup_append, hc, h1], hk, by simp [List.lookup_append, hd, h2]⟩

/-- A name that is not in use is not one of the package that code changes. -/
theorem Blocks.fresh {Γ : Ctx} {R : Env} (h : Blocks p G Γ R) {x : String}
    (hx : Γ.flatten.lookup x = none) : G.shared.lookup x = none := by
  induction h with
  | function =>
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.lookup_append,
      Option.or_eq_none_iff] at hx
    exact hx.2
  | cons _ _ ih => simp only [List.flatten_cons, List.lookup_append, Option.or_eq_none_iff] at hx; exact ih hx.2

theorem Blocks.dropLast {Γ : Ctx} {R : Env} (h : Blocks p G Γ R) (d : List (String × Nat × Ty)) :
    (d :: R).dropLast = d :: R.dropLast :=
  List.dropLast_cons_of_ne_nil (by rintro rfl; have := h.ne_nil.2; simp at this)

/-- Each array of `O` belongs to one variable of the function or of its callers. No two
variables have the same one, and the function has made its own. -/
structure Own {G : Start} (b : Base p G) (O : Nat → Prop) (m : Store) (Γ : List (String × Kind))
    (R : List (String × Nat × Ty)) : Prop where
  outer : ∀ a, b.outer a → O a
  fits : ∀ a, O a → G.store.length ≤ a ∧ a < m.length
  loose : ∀ a, (a, .slice) ∈ owners m Γ R → a < b.arrays.length → b.loose a
  grown : b.arrays.length ≤ m.length
  nodup : ((owners m Γ R).map (·.1)).Nodup
  mine : ∀ a ∈ owners m Γ R, O a.1 ∧ b.Mine a
  older : ∀ a, O a → a < b.arrays.length → b.owned a
  apart : ∀ r ∈ R, ¬ O r.2.1

/-- A step that keeps the arrays of the variables. -/
theorem Own.keep {Γ Γ' : List (String × Kind)} {R R' : List (String × Nat × Ty)} (h : Own b O m Γ R)
    (hl : m.length ≤ m'.length) (he : owners m' Γ' R' = owners m Γ R)
    (hr : ∀ r ∈ R', ¬ O r.2.1) : Own b O m' Γ' R' :=
  ⟨h.outer, fun a ha => ⟨(h.fits a ha).1, Nat.lt_of_lt_of_le (h.fits a ha).2 hl⟩, he ▸ h.loose,
    Nat.le_trans h.grown hl, he ▸ h.nodup, he ▸ h.mine, h.older, hr⟩

theorem Own.drop {Δ Γ : List (String × Kind)} {S R : List (String × Nat × Ty)}
    (h : Own b O m (Δ ++ Γ) (S ++ R)) (hs : S.length = (visible Δ).length) : Own b O m Γ R := by
  have hl := owners_append m Γ R Δ hs
  have hn := h.nodup
  have hm := h.mine
  have ho := h.loose
  rw [hl] at hn hm ho
  rw [List.map_append] at hn
  exact ⟨h.outer, h.fits, fun a ha => ho a (List.mem_append_right _ ha), h.grown, (List.nodup_append.mp hn).2.1,
    fun a ha => hm a (List.mem_append_right _ ha), h.older,
    fun r hr => h.apart r (List.mem_append_right _ hr)⟩

/-- What belongs to variables at the start of a function: only what belongs to callers. -/
theorem Own.start (b : Base p G) {Γ : List (String × Kind)} {R : List (String × Nat × Ty)}
    (ho : b.outer = O) (hs : b.arrays.length ≤ m.length)
    (hb : b.objects.length ≤ m.length) (hc : ∀ d ∈ Γ, d.2.copies) (hw : ∀ a, b.outer a → b.owned a)
    (hr : ∀ r ∈ R, ¬ O r.2.1) :
    Own b O m Γ R :=
  ⟨fun a h => ho ▸ h, fun a h => have h := b.fits a (ho ▸ h); ⟨h.1, Nat.lt_of_lt_of_le h.2 hb⟩,
    by rw [owners_copies hc]; simp, hs, by rw [owners_copies hc]; exact .nil, by rw [owners_copies hc]; simp,
    fun a h _ => hw a (ho ▸ h), hr⟩

/-- The variables of both interpreters at one point of the code. `b` is the
store at the start of the function. The variables of the function have later
addresses, so the code changes only those variables of the package that `b`
names. -/
structure State (p : Program) {G : Start} (b : Base p G) (O : Nat → Prop) (m : Store) (Γ : Ctx) (E : Eval.Env) (R : Env) : Prop where
  vars : Vars p O m Γ.flatten E R.flatten
  names : Blocks p G Γ R
  base : b.In m
  above : ∀ d ∈ R.dropLast, ∀ r ∈ d, b.objects.length ≤ r.2.1 ∧ G.shared.lookup r.1 = none
  own : Own b O m Γ.flatten R.flatten

/-- `State` for some arrays that belong to one variable. -/
def Reaches (p : Program) {G : Start} (b : Base p G) (m : Store) (Γ : Ctx) (E : Eval.Env) (R : Env) : Prop :=
  ∃ O, State p b O m Γ E R

/-- The address of a variable that the function may assign. -/
theorem State.place {Γ : Ctx} {R : Env} (h : State p b O m Γ E R) {x : String} {k : Kind}
    (hx : Γ.flatten.lookup x = some k) (hk : k ≠ .nil) (hw : G.Writes x) {r : Nat × Ty}
    (hr : R.flatten.lookup x = some r) : b.objects.length ≤ r.1 ∨ r.1 ∈ b.changes := by
  rcases h.names.mem hx hk hr with ⟨d, h1, h2⟩ | ⟨h1, h2⟩
  · exact .inl (h.above d h1 _ h2).1
  · rcases hw with hw | hw
    · exact .inr (b.write hw x r h1 h2)
    · simp [hw] at h1

theorem State.env {Γ : Ctx} {R : Env} (h : State p b O m Γ E R) :
    EnvAgrees p O G (Γ.flatten.lookup ·) m E R :=
  h.vars.env h.base.start h.own.fits (fun x k hx => by
    rw [find_eq]
    exact h.names.shared (fun d hd r hr => (h.above d hd r hr).2) hx) fun x k r hs hx hk hr => by
    rw [find_eq] at hr
    rcases h.names.mem hx hk hr with ⟨d, h1, h2⟩ | ⟨h1, _⟩
    · exact Nat.le_trans (Kept.length_le b.start) (h.above d h1 _ h2).1
    · simp [hs] at h1

/-- The variables `E` have those of `R` at the end, after some of inner
blocks. -/
def Inner (p : Program) {G : Start} (b : Base p G) (m : Store) (Γ : Ctx) (E : Eval.Env) (R : Env) : Prop :=
  b.In m ∧ ∃ O Δ S, S.length = (visible Δ).length ∧ Vars p O m (Δ ++ Γ.flatten) E (S ++ R.flatten) ∧
    Own b O m (Δ ++ Γ.flatten) (S ++ R.flatten)

/-- `Γ'` and `R'` add variables to `Γ` and `R`. -/
def Extends (Γ Γ' : Ctx) (R R' : Env) : Prop :=
  ∃ Δ S, S.length = (visible Δ).length ∧ Γ'.flatten = Δ ++ Γ.flatten ∧ R'.flatten = S ++ R.flatten

theorem Extends.refl (Γ : Ctx) (R : Env) : Extends Γ Γ R R := ⟨[], [], rfl, rfl, rfl⟩

theorem Extends.trans {Γ Γ₁ Γ₂ : Ctx} {R R₁ R₂ : Env} (h : Extends Γ Γ₁ R R₁)
    (k : Extends Γ₁ Γ₂ R₁ R₂) : Extends Γ Γ₂ R R₂ := by
  obtain ⟨Δ, S, h1, h2, h3⟩ := h
  obtain ⟨Δ', S', k1, k2, k3⟩ := k
  exact ⟨Δ' ++ Δ, S' ++ S, by simp [h1, k1, visible_append], by rw [k2, h2, List.append_assoc],
    by rw [k3, h3, List.append_assoc]⟩

theorem Inner.trans {Γ Γ₁ : Ctx} {R R₁ : Env} (h : Extends Γ Γ₁ R R₁)
    (k : Inner p b m Γ₁ E R₁) : Inner p b m Γ E R := by
  obtain ⟨Δ, S, h1, h2, h3⟩ := h
  obtain ⟨hb, O, Δ', S', k1, k2, k3⟩ := k
  exact ⟨hb, O, Δ' ++ Δ, S' ++ S, by simp [h1, k1, visible_append],
    by simpa [h2, h3, List.append_assoc] using k2, by simpa [h2, h3, List.append_assoc] using k3⟩

/-- A run from the variables `Γ` and `R` ends in the store interpreter as it
does in `Spec/Eval.lean`: in the same way, with the same values in the
variables and the same value returned, or the same panic. When `Spec/Eval.lean`
has no result, because of its fuel, this says nothing. -/
def Ends (p : Program) {G : Start} (b : Base p G) (κ : List Kind) (Γ Γ' : Ctx) (R : Env) (x : Option Eval.Outcome)
    (y : Option (Except Panic (Flow × Env) × Store)) : Prop :=
  match x with
  | some (.normal E) => ∃ R' m, y = some (.ok (.normal, R'), m) ∧ Reaches p b m Γ' E R' ∧
      Extends Γ Γ' R R'
  | some (.brk E) => ∃ R' m, y = some (.ok (.brk, R'), m) ∧ Inner p b m Γ E R
  | some (.cont E) => ∃ R' m, y = some (.ok (.cont, R'), m) ∧ Inner p b m Γ E R
  | some (.ret v) => ∃ R' m ws, y = some (.ok (.ret ws, R'), m) ∧ b.In m ∧
      ∃ O vs ss, (∀ a, b.outer a → O a) ∧ v = Eval.tupleVal (vs ++ ss.map (·.2)) ∧ Vals p O m κ vs ws ∧
        b.Given O m κ ws ss
  | some (.panic v) => ∃ e m, y = some (.error e, m) ∧ v = .panic e
  | none => True

theorem runCode_le {n k : Nat} (le : n ≤ k) (R : Env) (c : Code) :
    Le (runCode p n R c) (runCode p k R c) := by
  cases c with
  | stmt s => exact Le.of_succ (fun n => (grows p n).exec R s) le
  | list ss => exact Le.of_succ (fun n => (grows p n).execList R ss) le
  | opt s =>
    cases s with
    | none => exact .refl _
    | some s => exact Le.of_succ (fun n => (grows p n).exec R s) le
  | clauses _ w cs dflt =>
    exact .bind (Le.of_succ (fun n => (grows p n).execClauses R w cs dflt) le) fun _ => .refl _

/-- `P` of a result still holds when more fuel gives a result. -/
def Stable {β : Type} (P : Option (Except Panic β × Store) → Prop) : Prop :=
  ∀ {r r'}, (∀ q, r = some q → r' = some q) → P r → P r'

theorem Ends.stable {Γ Γ' : Ctx} {R : Env} {x : Option Eval.Outcome} :
    Stable (Ends p b κ Γ Γ' R x) := by
  intro r r' h h'
  cases r with
  | some q => rw [h q rfl]; exact h'
  | none =>
    unfold Ends at h' ⊢
    split at h' <;> simp at h' ⊢

/-- Run `y`, which gives `a`, then `g`. -/
theorem run_step {α β : Type} {P : Option (Except Panic β × Store) → Prop} (st : Stable P)
    {y : Nat → M α} {g : Nat → α → M β} (hy : Mono y) (hg : ∀ a, Mono (g · a)) {a : α}
    (h : ∃ n, y n m = some (.ok a, m')) (k : ∃ n, P (g n a m')) :
    ∃ n, P ((y n >>= g n) m) := by
  obtain ⟨n, h⟩ := h
  obtain ⟨n', k⟩ := k
  refine ⟨max n n', ?_⟩
  rw [bind_apply, hy (Nat.le_max_left n n') _ _ h]
  exact st (fun q => hg a (Nat.le_max_right n n') m' q) k

/-- A run whose first step panics. -/
theorem run_error {α β : Type} {P : Option (Except Panic β × Store) → Prop} {y : Nat → M α}
    {g : Nat → α → M β} {e : Panic} (h : ∃ n, y n m = some (.error e, m'))
    (k : P (some (.error e, m'))) : ∃ n, P ((y n >>= g n) m) := by
  obtain ⟨n, h⟩ := h
  exact ⟨n, by rw [bind_apply, h]; exact k⟩

/-- A run with its own fuel gives a run with a larger one. -/
theorem run_shift {β : Type} {P : Option (Except Panic β × Store) → Prop} {y z : Nat → M β}
    (h : ∃ n, P (y n m)) (d : Nat) (e : ∀ n, z (n + d) = y n) : ∃ n, P (z n m) := by
  obtain ⟨n, h⟩ := h
  exact ⟨n + d, by rw [e]; exact h⟩

/-- Use the value of an expression. -/
theorem Ends.value {Γ Γ' : Ctx} {R : Env} {x : Core.Res Eval.Val Eval.Val}
    {α : Type} {Q : Store → Eval.Val → α → Prop} {y : Nat → M α} (h : ∃ n, Runs Q m x (y n))
    (hy : Mono y) {f : Eval.Val → Option Eval.Outcome} {g : Nat → α → M (Flow × Env)}
    (hg : ∀ w, Mono (g · w))
    (hf : ∀ v w m', m <+: m' → Q m' v w → ∃ n, Ends p b κ Γ Γ' R (f v) (g n w m')) :
    ∃ n, Ends p b κ Γ Γ' R (Eval.withValue x f) ((y n >>= g n) m) := by
  obtain ⟨n, h⟩ := h
  rcases x with _ | e | v
  · exact ⟨0, trivial⟩
  · obtain ⟨e, m', h, hp⟩ := h
    exact run_error ⟨n, h⟩ ⟨e, m', rfl, hp⟩
  · obtain ⟨w, m', h, hv, hm⟩ := h
    exact run_step Ends.stable hy hg ⟨n, h⟩ (hf v w m' hm hv)

/-- The value on the right of an assignment or a `return`. -/
theorem evalMulti_agrees {q : Eval.Program} {f : Nat} (calls : CallsAgree p q S f)
    {K : String → Option Kind} {R : Env} (env : EnvAgrees p O S.start K m E R) {e : Expr} {k : Kind}
    (h : Basic S K e k) :
    ∃ n, Runs (fun m v ws => ∃ w t, ws = [(w, t)] ∧ Has p O m k v w t) m (Eval.eval q f E e)
      (evalMulti p n R [e]) := by
  obtain ⟨n, h⟩ := eval_agrees calls h env
  rcases hx : Eval.eval q f E e with _ | e | v <;> rw [hx] at h
  · exact ⟨0, trivial⟩
  · obtain ⟨e, m', h, hp⟩ := h
    obtain ⟨n', h⟩ := multi_of_eval R _ _ _ _ h
    exact ⟨n', e, m', h, hp⟩
  · obtain ⟨⟨w, t⟩, m', h, hv, hm⟩ := h
    obtain ⟨n', h⟩ := multi_of_eval R _ _ _ _ h
    exact ⟨n', _, m', h, ⟨w, t, rfl, hv⟩, hm⟩

/-- The state after an expression, which adds objects to the store. -/
theorem Base.In.grow (h : b.In m) (hm : m <+: m') : b.In m' :=
  ⟨h.1.trans (.of_prefix hm), h.2.trans (Arrays.of_prefix (O := fun _ => False) hm).but⟩

theorem State.grow {Γ : Ctx} {R : Env} (h : State p b O m Γ E R) (hm : m <+: m') :
    State p b O m' Γ E R := by
  have hl : ∀ r ∈ R.flatten, load m' { addr := r.2.1 } = load m { addr := r.2.1 } := fun r hr => by
    obtain ⟨l, rfl⟩ := hm
    simp [load, List.getElem?_append_left (h.vars.addr r hr)]
  exact ⟨h.vars.mono (.of_prefix hm) hl, h.names, h.base.grow hm, h.above,
    h.own.keep hm.length_le (owners_congr hl) h.own.apart⟩

theorem State.find {Γ : Ctx} {R : Env} (h : State p b O m Γ E R) {x : String} {k : Kind}
    (hx : Γ.flatten.lookup x = some k) (hk : k ≠ .nil) (s : Span) (n : Nat) :
    ∃ v w a t, E.lookup x = some v ∧ R.flatten.lookup x = some (a, t) ∧ Has p O m k v w t ∧ Keeps p k t ∧
      operand p (n + 1) R (.ident s x) = pure (.place { addr := a } [] t) ∧
      Operand.read p (.place { addr := a } [] t) m = some (.ok (w, t), m) := by
  obtain ⟨h1, _, v, w, a, t, hv, ha, hl, hh, ht⟩ := h.vars.find hx hk
  refine ⟨v, w, a, t, hv, ha, hh, ht, ?_, ?_⟩
  · unfold operand
    simp [h1, find_eq, ha]
  · simp [Operand.read, Operand.locate, partOf, Part.steps, ofRes, reads, ofOption, bind_apply, hl]

theorem store_base {a : Nat} {w : Memory.Val} (h : store m { addr := a } w = some m')
    (har : Arrays O m m') (ha : b.objects.length ≤ a ∨ a ∈ b.changes) (hb : b.In m) : b.In m' := by
  refine ⟨?_, hb.2.trans har.but⟩
  unfold store at h
  split at h
  · simp only [Memory.Val.put, Option.map_some, Option.some.injEq] at h
    subst h
    intro c o hc
    obtain ⟨o', ho', he, hv⟩ := hb.1 c o hc
    by_cases e : a = c
    · subst e
      have hl := (List.getElem?_eq_some_iff.mp ho').1
      refine ⟨.var w, by simp [hl], fun hn => ?_, fun _ _ => ⟨w, rfl⟩⟩
      have := (List.getElem?_eq_some_iff.mp hc).1
      rcases ha with ha | ha
      · omega
      · exact absurd (List.mem_append_right _ ha) hn
    · exact ⟨o', by rw [List.getElem?_set_ne e]; exact ho', he, hv⟩
  · cases h

theorem store_length {l : Memory.Place} {w : Memory.Val} (h : store m l w = some m') :
    m'.length = m.length := by
  unfold store at h
  split at h
  · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h
    simp
  · cases h

/-- Assign to a variable in both interpreters. The arrays stay. -/
theorem State.assign_arrays {Γ : Ctx} {R : Env} (h : State p b O m Γ E R) {x : String} {k k' : Kind}
    (hx : Γ.flatten.lookup x = some k) (hn : k.copies) (hw : G.Writes x) {v : Eval.Val} {w : Memory.Val} {s : Ty}
    (hv : Has p O m k' v w s) (hk : Takes k k') {a : Nat} {t : Ty}
    (ha : R.flatten.lookup x = some (a, t)) :
    ∃ m', Operand.assign p (.place { addr := a } [] t) (w, s) m = some (.ok (), m') ∧
      State p b O m' Γ (E.set x v) R ∧ Arrays O m m' := by
  obtain ⟨c, u, m', har, hb, hu, hm, h', ho⟩ := h.vars.assign hx hn h.own.apart (v := v) (w := stored (w, s))
    fun t ht => (hv.assignable hk ht).2
  obtain ⟨rfl, rfl⟩ : a = c ∧ t = u := by simpa [ha] using hb
  refine ⟨m', ?_, ⟨h', h.names, store_base hm har (h.place hx (Kind.copies.ne_nil hn) hw ha) h.base, h.above,
    h.own.keep (Nat.le_of_eq (store_length hm).symm) ho h.own.apart⟩, har⟩
  simp [Operand.assign, Operand.locate, partOf, Part.steps, ofRes, writes, ofOption, bind_apply,
    (hv.assignable hk hu).1, hm]
  rfl

theorem State.assign {Γ : Ctx} {R : Env} (h : State p b O m Γ E R) {x : String} {k k' : Kind}
    (hx : Γ.flatten.lookup x = some k) (hn : k.copies) (hw : G.Writes x) {v : Eval.Val} {w : Memory.Val} {s : Ty}
    (hv : Has p O m k' v w s) (hk : Takes k k') {a : Nat} {t : Ty}
    (ha : R.flatten.lookup x = some (a, t)) :
    ∃ m', Operand.assign p (.place { addr := a } [] t) (w, s) m = some (.ok (), m') ∧
      State p b O m' Γ (E.set x v) R :=
  (h.assign_arrays hx hn hw hv hk ha).imp fun _ h => ⟨h.1, h.2.1⟩

/-- Assign to a field of a variable in both interpreters. -/
theorem State.assignField {Γ : Ctx} {R : Env} (h : State p b O m Γ E R) {x f T : String}
    {ks : List (String × Kind)} {k k' : Kind} (hx : Γ.flatten.lookup x = some (.strct T ks)) (hwr : G.Writes x)
    (hd : (ks.map (·.1)).Nodup) (hf : ks.lookup f = some k) :
    ∃ vs a ts t, E.lookup x = some (.strct vs) ∧ (vs.lookup f).isSome ∧
      R.flatten.lookup x = some (a, t) ∧ ∃ T, under p t = some (.strct ts) ∧ ts.lookup f = some T ∧
      ∀ {v : Eval.Val} {w : Memory.Val} {s : Ty}, Has p O m k' v w s → Takes k k' →
        ∃ m', Operand.assign p (.place { addr := a } [.field f] T) (w, s) m = some (.ok (), m') ∧
          State p b O m' Γ (E.set x (.strct (vs.map fun (g, u) => (g, if g == f then v else u)))) R := by
  obtain ⟨h1, _, v₀, w₀, a, t, hE, hR, hl, hh, ht⟩ := h.vars.find hx (by simp)
  cases hh with | @strct _ _ vs ws ts _ hT₀ hu hfs =>
  obtain ⟨v₁, w₁, T, hv₁, hw₁, hT, hTs, _⟩ := hfs.lookup hf
  refine ⟨vs, a, ts, t, hE, by simp [hv₁], hR, T, hu, hT, ?_⟩
  intro v w s hv hk
  have hset : ∀ t, HoldsScalar p k t → Has p O m k v (stored (w, s)) t := fun t ht =>
    (hv.assignable hk ht.holds).2
  obtain ⟨ws', hw, hfs'⟩ := hfs.set hd hf hset
  obtain ⟨c, u, m', har, hb, _, hm, h', ho⟩ := h.vars.assign hx (by simp) h.own.apart (w := .strct ws')
    (v := .strct (vs.map fun (g, u) => (g, if g == f then v else u)))
    fun t' ht' => (Has.strct hT₀ hu hfs').typed ht'
  obtain ⟨rfl, rfl⟩ : a = c ∧ t = u := by simpa [hR] using hb
  refine ⟨m', ?_, h', h.names, store_base hm har (h.place hx (by simp) hwr hR) h.base, h.above,
    h.own.keep (Nat.le_of_eq (store_length hm).symm) ho h.own.apart⟩
  have hs : store m { addr := a, path := [.field f] } (stored (w, s)) = some m' := by
    unfold load at hl
    unfold store at hm ⊢
    dsimp only at hl hm ⊢
    split at hl
    · next z hz =>
      obtain rfl : z = .strct ws := by simpa [Memory.Val.get] using hl
      simp only [hz, Memory.Val.put, Option.map_some] at hm
      simp only [Memory.Val.put, Memory.Val.child, hw₁, Memory.Val.setChild, hw,
        Option.bind_eq_bind, Option.bind_some, Option.map_some]
      exact hm
    · cases hl
  simp [Operand.assign, Operand.locate, partOf, Part.steps, ofRes, writes, ofOption, bind_apply,
    (hv.assignable hk hTs.holds).1, hs, Core.Res.andThen]
  rfl

/-- Declare a variable in both interpreters. When it owns an array, no other variable has
that array. -/
theorem State.declareAny {Γ : Ctx} {R : Env} (h : State p b O m Γ E R) {x : String} {k : Kind}
    (h1 : x ≠ "_") (h2' : G.Fresh x) {v : Eval.Val} {w : Memory.Val} {t : Ty} (hv : Has p O m k v w t)
    (ht : Keeps p k t)
    (hown : ∀ c ∈ ownRef k (some w), O c.1 ∧ b.Mine c ∧ (c.2 = .slice → b.arrays.length ≤ c.1) ∧
      c.1 ∉ (owners m Γ.flatten R.flatten).map (·.1)) :
    ∃ R' m', Run.declare R x w t m = some (.ok R', m') ∧
      State p b O m' (Γ.declare x k) ((x, v) :: E) R' ∧ Extends Γ (Γ.declare x k) R R' := by
  have h2 := h2'.1
  have hd := h.vars.declare h1 h2 hv ht
  have hb : b.In (m ++ [.var w]) := h.base.grow (List.prefix_append _ _)
  have hl := h.base.1.length_le
  have ha := h.above
  have hn := h.names
  have top : ∀ {c : List (String × Kind)} {d : List (String × Nat × Ty)} {Γ₀ : Ctx} {R₀ : Env},
      Γ = c :: Γ₀ → R = d :: R₀ → Blocks p G (((x, k) :: c) :: Γ₀) (((x, m.length, t) :: d) :: R₀) →
      ∃ R' m', Run.declare R x w t m = some (.ok R', m') ∧
        State p b O m' (Γ.declare x k) ((x, v) :: E) R' ∧ Extends Γ (Γ.declare x k) R R' := by
    rintro c d Γ₀ R₀ rfl rfl hn
    exact ⟨((x, m.length, t) :: d) :: R₀, _,
      by simp [Run.declare, h1, h2, allocate, alloc, bind_apply]; rfl,
      ⟨hd, hn, hb, by
        have hne : R₀ ≠ [] := by rintro rfl; have := hn.ne_nil.2; simp at this
        rw [List.dropLast_cons_of_ne_nil hne] at ha ⊢
        intro d' hd' r hr
        rcases List.mem_cons.mp hd' with rfl | hd'
        · rcases List.mem_cons.mp hr with rfl | hr
          · exact ⟨hl, h2'.2⟩
          · exact ha d List.mem_cons_self r hr
        · exact ha d' (List.mem_cons_of_mem _ hd') r hr,
        by
          have hl := h.vars.addr
          have hk := h.own
          rw [Ctx.declare_flatten]
          simp only [List.flatten_cons, List.cons_append] at hl hk hown ⊢
          have hr : owners (m ++ [.var w]) (c ++ Γ₀.flatten) (d ++ R₀.flatten) =
              owners m (c ++ Γ₀.flatten) (d ++ R₀.flatten) :=
            owners_congr fun r hr => by simp [load, List.getElem?_append_left (hl r hr)]
          have hw : load (m ++ [.var w]) { addr := m.length } = some w := by simp [load, Memory.Val.get]
          have hn : ((ownRef k (some w)).map (·.1)).Nodup := by
            unfold ownRef
            split <;> simp
          refine ⟨hk.outer, fun a ha => ⟨(hk.fits a ha).1, by have := (hk.fits a ha).2; simp; omega⟩,
            ?_, by have := hk.grown; simp; omega, ?_, ?_, hk.older, fun r hr => by
              rcases List.mem_cons.mp hr with rfl | hr
              · exact fun hc => Nat.lt_irrefl _ (hk.fits _ hc).2
              · exact hk.apart r hr⟩ <;>
            rw [owners_cons ht.ne_nil, hw, hr]
          · intro a ha hlt
            rcases List.mem_append.mp ha with ha | ha
            · exact absurd ((hown _ ha).2.2.1 rfl) (Nat.not_le.mpr hlt)
            · exact hk.loose a ha hlt
          · rw [List.map_append]
            refine List.nodup_append.mpr ⟨hn, hk.nodup, fun a ha a' ha' e => ?_⟩
            obtain ⟨c, hc, rfl⟩ := List.mem_map.mp ha
            exact (hown c hc).2.2.2 (e ▸ ha')
          · intro a ha
            rcases List.mem_append.mp ha with ha | ha
            · exact ⟨(hown a ha).1, (hown a ha).2.1⟩
            · exact hk.mine a ha⟩, [(x, k)], [(x, m.length, t)],
        by simp [visible_cons ht.ne_nil], rfl, rfl⟩
  cases hn with
  | function hs e => exact top rfl rfl (.function hs (e.cons ht.ne_nil _))
  | cons e hn => exact top rfl rfl (.cons (e.cons ht.ne_nil _) hn)

theorem State.declare {Γ : Ctx} {R : Env} (h : State p b O m Γ E R) {x : String} {k : Kind}
    (h1 : x ≠ "_") (h2 : G.Fresh x) {v : Eval.Val} {w : Memory.Val} {t : Ty} (hv : Has p O m k v w t)
    (ht : Holds p k t) :
    ∃ R' m', Run.declare R x w t m = some (.ok R', m') ∧
      State p b O m' (Γ.declare x k) ((x, v) :: E) R' ∧ Extends Γ (Γ.declare x k) R R' :=
  h.declareAny h1 h2 hv ht.keeps (by simp [ownRef_copies ht.copies])

/-- The innermost block of both has the same names. -/
theorem State.head {Γ : Ctx} {R : Env} (h : State p b O m Γ E R) {x : String}
    (hx : Γ.head?.bind (·.lookup x) = none) : R.head?.bind (·.lookup x) = none := by
  have key : ∀ {c : List (String × Kind)} {d : List (String × Nat × Ty)}, SameNames G c d →
      c.lookup x = none → d.lookup x = none := by
    intro c d e hc
    refine lookup_names e.1 x ?_
    rw [List.lookup_eq_none_iff] at hc ⊢
    exact fun r hr => hc r (List.mem_filter.mp hr).1
  have hn := h.names
  cases hn with
  | function _ e => exact key e hx
  | cons e => exact key e hx

theorem State.inner {Γ : Ctx} {R : Env} (h : State p b O m Γ E R) : Inner p b m Γ E R :=
  ⟨h.base, O, [], [], rfl, h.vars, h.own⟩

theorem Reaches.inner {Γ : Ctx} {R : Env} (h : Reaches p b m Γ E R) : Inner p b m Γ E R :=
  h.elim fun _ h => h.inner

/-- Leave a block, after which its variables are gone. -/
theorem Inner.leave {Γ : Ctx} {R : Env} {E' : Eval.Env} (h : Inner p b m' Γ E' R)
    (s : State p b O m Γ E R) : Reaches p b m' Γ (E'.drop (E'.length - E.length)) R := by
  obtain ⟨hb, O', Δ, S, hs, hv, ho⟩ := h
  have : E'.length - E.length = Δ.length := by
    have := hv.length
    have := s.vars.length
    simp only [List.length_append] at *
    omega
  rw [this]
  exact ⟨O', hv.drop hs s.names.globals, s.names, hb, s.above, ho.drop hs⟩

/-! ### Blocks -/

/-- `Ends` for a run after which the variables are those before it. -/
def Closed (p : Program) {G : Start} (b : Base p G) (κ : List Kind) (Γ : Ctx) (R : Env) (x : Option Eval.Outcome)
    (y : Option (Except Panic Flow × Store)) : Prop :=
  match x with
  | some (.normal E) => ∃ m, y = some (.ok .normal, m) ∧ Reaches p b m Γ E R
  | some (.brk E) => ∃ m, y = some (.ok .brk, m) ∧ Reaches p b m Γ E R
  | some (.cont E) => ∃ m, y = some (.ok .cont, m) ∧ Reaches p b m Γ E R
  | some (.ret v) => ∃ m ws, y = some (.ok (.ret ws), m) ∧ b.In m ∧
      ∃ O vs ss, (∀ a, b.outer a → O a) ∧ v = Eval.tupleVal (vs ++ ss.map (·.2)) ∧ Vals p O m κ vs ws ∧
        b.Given O m κ ws ss
  | some (.panic v) => ∃ e m, y = some (.error e, m) ∧ v = .panic e
  | none => True

theorem Closed.stable {Γ : Ctx} {R : Env} {x : Option Eval.Outcome} :
    Stable (Closed p b κ Γ R x) := by
  intro r r' h h'
  cases r with
  | some q => rw [h q rfl]; exact h'
  | none =>
    unfold Closed at h' ⊢
    split at h' <;> simp at h' ⊢

/-- Use the value of an expression. -/
theorem Closed.value {Γ : Ctx} {R : Env} {x : Core.Res Eval.Val Eval.Val} {α : Type}
    {Q : Store → Eval.Val → α → Prop} {y : Nat → M α} (h : ∃ n, Runs Q m x (y n)) (hy : Mono y)
    {f : Eval.Val → Option Eval.Outcome} {g : Nat → α → M Flow} (hg : ∀ w, Mono (g · w))
    (hf : ∀ v w m', m <+: m' → Q m' v w → ∃ n, Closed p b κ Γ R (f v) (g n w m')) :
    ∃ n, Closed p b κ Γ R (Eval.withValue x f) ((y n >>= g n) m) := by
  obtain ⟨n, h⟩ := h
  rcases x with _ | e | v
  · exact ⟨0, trivial⟩
  · obtain ⟨e, m', h, hp⟩ := h
    exact run_error ⟨n, h⟩ ⟨e, m', rfl, hp⟩
  · obtain ⟨w, m', h, hv, hm⟩ := h
    exact run_step Closed.stable hy hg ⟨n, h⟩ (hf v w m' hm hv)

/-- Leave a block. -/
theorem Ends.leave {Γ Γ₁ Γ' : Ctx} {R R₁ : Env} {x : Option Eval.Outcome} {y : M (Flow × Env)}
    (h : Ends p b κ Γ₁ Γ' R₁ x (y m)) (he : Extends Γ Γ₁ R R₁) (s : ∃ m, State p b O m Γ E R) :
    Closed p b κ Γ R (Run.leave E x) ((y >>= fun r => pure r.1) m) := by
  obtain ⟨m₀, s⟩ := s
  rcases x with _ | ⟨E' | v | v | E' | E'⟩
  · trivial
  · obtain ⟨R', m', h, hs, hx⟩ := h
    exact ⟨m', by simp [bind_apply, h], (hs.inner.trans (he.trans hx)).leave s⟩
  · obtain ⟨R', m', ws, h, hv⟩ := h
    exact ⟨m', ws, by simp [bind_apply, h], hv⟩
  · obtain ⟨e, m', h⟩ := h
    exact ⟨e, m', by simp [bind_apply, h]⟩
  · obtain ⟨R', m', h, hi⟩ := h
    exact ⟨m', by simp [bind_apply, h], (hi.trans he).leave s⟩
  · obtain ⟨R', m', h, hi⟩ := h
    exact ⟨m', by simp [bind_apply, h], (hi.trans he).leave s⟩

theorem Closed.ends {Γ : Ctx} {R : Env} {x : Option Eval.Outcome} {y : M Flow}
    (h : Closed p b κ Γ R x (y m)) : Ends p b κ Γ Γ R x ((y >>= fun fl => pure (fl, R)) m) := by
  rcases x with _ | ⟨E' | v | v | E' | E'⟩
  · trivial
  · obtain ⟨m', h, hs⟩ := h
    exact ⟨R, m', by simp [bind_apply, h], hs, .refl _ _⟩
  · obtain ⟨m', ws, h, hv⟩ := h
    exact ⟨R, m', ws, by simp [bind_apply, h], hv⟩
  · obtain ⟨e, m', h⟩ := h
    exact ⟨e, m', by simp [bind_apply, h]⟩
  · obtain ⟨m', h, hs⟩ := h
    exact ⟨R, m', by simp [bind_apply, h], hs.inner⟩
  · obtain ⟨m', h, hs⟩ := h
    exact ⟨R, m', by simp [bind_apply, h], hs.inner⟩

/-- Leave a second block around the first. -/
theorem Closed.leave {Γ Γ₁ : Ctx} {R R₁ : Env} {x : Option Eval.Outcome} {y : M Flow}
    (h : Closed p b κ Γ₁ R₁ x (y m)) (he : Extends Γ Γ₁ R R₁) (s : ∃ m, State p b O m Γ E R) :
    Closed p b κ Γ R (Run.leave E x) (y m) := by
  have := h.ends.leave he s
  simpa [bind_assoc] using this

/-- An `if` after its init statement. -/
def branch (p : Program) (n : Nat) (R : Env) (c : Expr) (body : Stmt) (els : Option Stmt) :
    M Flow := do
  let (.bool b, _) ← eval p n R c | stuck
  if b then return (← runCode p n R (.stmt body)).1
  else return (← runCode p n R (.opt els)).1

theorem exec_if (n : Nat) (R : Env) (sp : Span) (i : Option Stmt) (c : Expr) (body : Stmt)
    (els : Option Stmt) : exec p (n + 1) R (.ifStmt sp i c body els) =
      execInit p n ([] :: R) i >>= fun inner => branch p n inner c body els >>= fun fl =>
        pure (fl, R) := by
  rw [exec]
  refine congrArg _ (funext fun inner => ?_)
  unfold branch
  rw [bind_assoc]
  refine congrArg _ (funext fun v => ?_)
  obtain ⟨v, t⟩ := v
  cases v with
  | bool b => cases b <;> cases els <;> simp [runCode]
  | _ => rfl

theorem execInit_eq (n : Nat) (R : Env) (i : Option Stmt) :
    execInit p (n + 1) R i = runCode p n R (.opt i) >>= fun r => pure r.2 := by
  cases i <;> simp [execInit, runCode]

theorem eval_block (q : Eval.Program) (f : Nat) (E : Eval.Env) (sp : Span) (ss : List Stmt) :
    Eval.execStmt q f E (.block sp ss) = leave E (Eval.exec q f E ss) := by
  rw [Eval.execStmt]
  rcases Eval.exec q f E ss with _ | ⟨_ | _ | _ | _ | _⟩ <;> rfl

theorem eval_if (q : Eval.Program) (f : Nat) (E : Eval.Env) (sp : Span) (c : Expr) (body : Stmt)
    (els : Option Stmt) : Eval.execStmt q f E (.ifStmt sp none c body els) =
      Eval.withValue (Eval.eval q f E c) fun
        | .bool b => leave E (evalCode q f E (if b then .stmt body else .opt els))
        | _ => none := by
  rw [Eval.execStmt]
  refine congrArg _ (funext fun v => ?_)
  cases v with
  | bool b =>
    cases b
    · cases els with
      | none => rfl
      | some s =>
        simp only [evalCode, Bool.false_eq_true, if_false]
        rcases Eval.execStmt q f E s with _ | ⟨_ | _ | _ | _ | _⟩ <;> rfl
    · simp only [evalCode, if_true]
      rcases Eval.execStmt q f E body with _ | ⟨_ | _ | _ | _ | _⟩ <;> rfl
  | _ => rfl

theorem eval_if_init (q : Eval.Program) (f : Nat) (E : Eval.Env) (sp : Span) (i : Stmt) (c : Expr)
    (body : Stmt) (els : Option Stmt) : Eval.execStmt q f E (.ifStmt sp (some i) c body els) =
      match Eval.execStmt q f E i with
      | some (.normal E₁) => leave E (Eval.execStmt q f E₁ (.ifStmt sp none c body els))
      | x => leave E x := by
  rw [Eval.execStmt]
  rcases Eval.execStmt q f E i with _ | ⟨E₁ | _ | _ | _ | _⟩ <;> try rfl
  dsimp only [Option.bind_eq_bind, Option.bind_some]
  rcases Eval.execStmt q f E₁ (.ifStmt sp none c body els) with _ | ⟨_ | _ | _ | _ | _⟩ <;> rfl

theorem leave_leave (E : Eval.Env) (x : Option Eval.Outcome) : leave E (leave E x) = leave E x := by
  rcases x with _ | ⟨_ | _ | _ | _ | _⟩ <;> simp [leave] <;> omega

theorem eval_if_leave (q : Eval.Program) (f : Nat) (E : Eval.Env) (sp : Span) (c : Expr)
    (body : Stmt) (els : Option Stmt) :
    leave E (Eval.execStmt q f E (.ifStmt sp none c body els)) =
      Eval.execStmt q f E (.ifStmt sp none c body els) := by
  rw [eval_if]
  rcases Eval.eval q f E c with _ | v | v
  · rfl
  · rfl
  · cases v with
    | bool b => exact leave_leave _ _
    | _ => rfl

theorem branch_mono (R : Env) (c : Expr) (body : Stmt) (els : Option Stmt) :
    Mono (branch p · R c body els) := by
  intro n k le
  unfold branch
  refine .bind (eval_mono R c le) fun v => ?_
  split
  · split
    · exact .bind (runCode_le le _ _) fun _ => .refl _
    · exact .bind (runCode_le le _ _) fun _ => .refl _
  · exact .refl _

theorem Ends.normal {Γ Γ' : Ctx} {R : Env} {x : String} {v₀ v : Eval.Val}
    {y : Option (Except Panic (Flow × Env) × Store)} {m' : Store}
    (h : y = some (.ok (.normal, R), m')) (s : State p b O m' Γ (E.set x v) R)
    (hE : E.lookup x = some v₀) (hΓ : Γ = Γ' := by rfl) :
    Ends p b κ Γ Γ' R (do let _ ← E.lookup x; return .normal (E.set x v)) y := by
  subst hΓ
  rw [hE]
  exact ⟨R, m', h, ⟨_, s⟩, .refl _ _⟩

/-- Code after other code. -/
theorem Ends.after {Γ Γ₁ Γ₂ : Ctx} {R R₁ : Env} {x : Option Eval.Outcome}
    {y : Option (Except Panic (Flow × Env) × Store)} (he : Extends Γ Γ₁ R R₁)
    (h : Ends p b κ Γ₁ Γ₂ R₁ x y) : Ends p b κ Γ Γ₂ R x y := by
  rcases x with _ | ⟨E' | v | v | E' | E'⟩
  · exact h
  · obtain ⟨R', m', h, hs, hx⟩ := h
    exact ⟨R', m', h, hs, he.trans hx⟩
  · exact h
  · exact h
  · obtain ⟨R', m', h, hi⟩ := h
    exact ⟨R', m', h, hi.trans he⟩
  · obtain ⟨R', m', h, hi⟩ := h
    exact ⟨R', m', h, hi.trans he⟩

theorem drop_one {a b : String} (h : a.toList.take (a.length - 1) = b.toList) :
    (a.dropEnd 1).toString = b :=
  String.toList_inj.mp (String.toList_copy_dropEnd.trans h)

/-- `op` without its `=` is the operator of `op`. -/
theorem compound_op {op : String} {o : BinOp} (h : AssignKind.ofString? op = some (.compound o)) :
    op ≠ ":=" ∧ op ≠ "=" ∧ BinOp.ofString? (op.dropEnd 1).toString = some o := by
  unfold AssignKind.ofString? at h
  split at h <;> simp at h <;> subst h <;> refine ⟨by decide, by decide, ?_⟩
  · rw [drop_one (b := "+") (by decide)]; rfl
  · rw [drop_one (b := "-") (by decide)]; rfl
  · rw [drop_one (b := "*") (by decide)]; rfl
  · rw [drop_one (b := "/") (by decide)]; rfl
  · rw [drop_one (b := "%") (by decide)]; rfl

theorem Several.two {Γ : String → Option Kind} {es : List Expr} {ks : List Kind}
    (h : Several S Γ es ks) : 2 ≤ ks.length := by
  cases h with
  | list h1 h2 => omega
  | call h | method h | reader h => exact h

theorem lhsNames_two {ls : List Expr} {names : List String} (h : Eval.lhsNames ls = some names)
    (hn : 2 ≤ names.length) : ∃ l₁ l₂ ls', ls = l₁ :: l₂ :: ls' := by
  match ls with
  | [] => cases h; simp at hn
  | [l] =>
    cases l <;> simp [Eval.lhsNames] at h
    subst h
    simp at hn
  | l₁ :: l₂ :: ls => exact ⟨l₁, l₂, ls, rfl⟩

theorem eval_defineAll (q : Eval.Program) (f : Nat) (E : Eval.Env) (sp : Span) {ls : List Expr}
    (es : List Expr) {names : List String} (h : Eval.lhsNames ls = some names)
    (hn : 2 ≤ names.length) : Eval.execStmt q f E (.assign sp ":=" ls es) =
      Eval.withValues (Eval.assignValues q f E names.length es) fun vs =>
        if names.any (fun x => x != "_" && (E.lookup x).isSome) then none
        else some (.normal (Eval.pushAll (Eval.bindings names vs) E)) := by
  obtain ⟨l₁, l₂, ls, rfl⟩ := lhsNames_two h hn
  rw [Eval.execStmt]
  simp only [h, AssignKind.ofString?]
  rfl

theorem eval_assignAll (q : Eval.Program) (f : Nat) (E : Eval.Env) (sp : Span) {ls : List Expr}
    (es : List Expr) {names : List String} (h : Eval.lhsNames ls = some names)
    (hn : 2 ≤ names.length) : Eval.execStmt q f E (.assign sp "=" ls es) =
      Eval.withValues (Eval.assignValues q f E names.length es) fun vs =>
        Eval.Outcome.normal <$> Eval.setAll E (Eval.bindings names vs) := by
  obtain ⟨l₁, l₂, ls, rfl⟩ := lhsNames_two h hn
  rw [Eval.execStmt]
  simp only [h, AssignKind.ofString?]
  refine congrArg (Eval.withValues _) (funext fun vs => ?_)
  cases Eval.setAll E (Eval.bindings names vs) <;> rfl

theorem lhsNames_append : ∀ {ls ls' : List Expr} {xs ys : List String}, Eval.lhsNames ls = some xs →
    Eval.lhsNames ls' = some ys → Eval.lhsNames (ls ++ ls') = some (xs ++ ys)
  | [], _, _, _, h, h' => by cases h; exact h'
  | .ident _ x :: ls, ls', _, ys, h, h' => by
    simp only [Eval.lhsNames, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨xs, h, rfl⟩ := h
    simp [Eval.lhsNames, lhsNames_append h h']

theorem lhsNames_idents (s : Span) : ∀ xs : List String, Eval.lhsNames (xs.map (.ident s)) = some xs
  | [] => rfl
  | x :: xs => by simp [Eval.lhsNames, lhsNames_idents s xs]

theorem eval_assignCall (q : Eval.Program) (f : Nat) (E : Eval.Env) (sp : Span) {ls : List Expr}
    (e : Expr) {names : List String} (h : Eval.lhsNames ls = some names) (h0 : names ≠ [])
    (hb : names.length = 1 → ∀ x ∈ names, x ≠ "_") :
    Eval.execStmt q f E (.assign sp "=" ls [e]) =
      Eval.withValues (Eval.assignValues q f E names.length [e]) fun vs =>
        Eval.Outcome.normal <$> Eval.setAll E (Eval.bindings names vs) := by
  by_cases hn : 2 ≤ names.length
  · exact eval_assignAll q f E sp [e] h hn
  obtain ⟨x, rfl⟩ : ∃ x, names = [x] := List.length_eq_one_iff.mp (by
    have := List.length_pos_iff.mpr h0
    omega)
  have hx := hb rfl x (by simp)
  obtain ⟨s, rfl⟩ : ∃ s, ls = [.ident s x] := by
    match ls, h with
    | [], h => cases h
    | .ident s y :: ls, h =>
      simp only [Eval.lhsNames, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq, List.cons.injEq] at h
      obtain ⟨xs, h, rfl, rfl⟩ := h
      match ls, h with
      | [], _ => exact ⟨s, rfl⟩
      | .ident _ _ :: tl, h =>
        simp only [Eval.lhsNames] at h
        cases ht : Eval.lhsNames tl <;> simp [ht] at h
  rw [Eval.execStmt, Eval.assignValues]
  simp only [AssignKind.ofString?]
  rcases Eval.eval q f E e with _ | v | v
  · rfl
  · rfl
  · simp only [Eval.withValue, Core.Res.andThen, Eval.untuple, Core.Res.lift,
      Eval.withValues, Eval.bindings, List.zip_cons_cons, List.zip_nil_right]
    simp only [List.filter_cons, bne_iff_ne, ne_eq, hx, not_false_eq_true, if_true,
      List.filter_nil, Eval.setAll]
    cases E.lookup x <;> rfl

/-- The init statement of an `if` ends normally or panics. -/
theorem simple_ends {q : Eval.Program} {Γ Γ' : Ctx} {i : Option Stmt} (hs : simple i)
    {i' : Option Stmt} (h : BasicCode p q S κ Γ (.opt i) (.opt i') Γ') (f : Nat) (E : Eval.Env) {o : Eval.Outcome}
    (ho : evalCode q f E (.opt i) = some o) : (∃ E', o = .normal E') ∨ ∃ v, o = .panic v := by
  have value : ∀ {x : Core.Res Eval.Val Eval.Val} {K : Eval.Val → Option Eval.Outcome},
      (∀ v o, K v = some o → ∃ E', o = .normal E') → Eval.withValue x K = some o →
        (∃ E', o = .normal E') ∨ ∃ v, o = .panic v := by
    intro x K hK hx
    rcases x with _ | v | v
    · cases hx
    · exact .inr ⟨v, (Option.some.inj hx).symm⟩
    · exact .inl (hK v o hx)
  cases h with
  | none => exact .inl ⟨E, (Option.some.inj ho).symm⟩
  | some h =>
    simp only [evalCode] at ho
    have values : ∀ {x : Core.Res Eval.Val (List Eval.Val)} {K : List Eval.Val → Option Eval.Outcome},
        (∀ v o, K v = some o → ∃ E', o = .normal E') → Eval.withValues x K = some o →
          (∃ E', o = .normal E') ∨ ∃ v, o = .panic v := by
      intro x K hK hx
      rcases x with _ | v | v
      · cases hx
      · exact .inr ⟨v, (Option.some.inj hx).symm⟩
      · exact .inl (hK v o hx)
    have assigned : ∀ {o : Option Eval.Env} {o' : Eval.Outcome}, Eval.Outcome.normal <$> o = some o' →
        ∃ E', o' = .normal E' := by
      intro o o' h
      cases o with
      | none => cases h
      | some E' => exact ⟨E', (Option.some.inj h).symm⟩
    cases h with
    | @assignCall _ _ s _ e _ _ _ _ h1 h0 _ _ _ h2 =>
      have hs := h2.nonempty
      have hp := List.length_pos_iff.mpr h0
      have hp' := List.length_pos_iff.mpr hs
      rw [eval_assignAll q f E _ [e] (lhsNames_append h1 (lhsNames_idents s _)) (by
        simp only [List.length_append]; omega)] at ho
      exact values (fun _ _ h => assigned h) ho
    | @exprCall _ _ s e V ks h =>
      have hs := h.nonempty
      have hp := List.length_pos_iff.mpr hs
      rw [eval_assignCall q f E _ e (lhsNames_append (lhsNames_idents s (List.replicate ks.length "_"))
        (lhsNames_idents s V)) (by simp [hs]) fun h1 x hx => ?_] at ho
      · exact values (fun _ _ h => assigned h) ho
      · simp only [List.length_append, List.length_replicate] at h1
        have : ks.length = 0 := by omega
        simp only [this, List.replicate_zero, List.nil_append] at hx
        exact h.blank x hx
    | defineAll h1 h2 _ _ _ h3 =>
      rw [eval_defineAll q f E _ _ h1 (h2 ▸ h3.two)] at ho
      refine values (fun v o h => ?_) ho
      split at h
      · cases h
      · exact ⟨_, (Option.some.inj h).symm⟩
    | assignAll h1 h2 _ h3 h4 =>
      rw [eval_assignAll q f E _ _ h1 (h2 ▸ h4.1 ▸ h3.two)] at ho
      refine values (fun v o h => ?_) ho
      obtain ⟨_, _, h⟩ := Option.map_eq_some_iff.mp h
      exact ⟨_, h.symm⟩
    | define | defineNew | definePoint =>
      rw [Eval.execStmt] at ho
      exact value (fun v o h => ⟨_, (Option.some.inj h).symm⟩) ho
    | @assign _ _ _ x | @assignNew _ _ _ x | @append _ _ _ _ _ _ x =>
      rw [Eval.execStmt] at ho
      refine value (fun v o h => ?_) ho
      cases hE : E.lookup x <;> simp [hE] at h
      exact ⟨_, h.symm⟩
    | @assignElem _ _ _ _ x i e =>
      rw [Eval.execStmt] at ho
      cases hE : E.lookup x <;> simp only [hE, reduceCtorEq] at ho
      exact value (fun v o h => ⟨_, (Option.some.inj h).symm⟩) ho
    | @assignField _ _ _ _ x | @assignPoint _ _ _ _ x | compoundPoint | incDecPoint =>
      rw [Eval.execStmt] at ho
      refine value (fun v o h => ?_) ho
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨_, _, _, _, h⟩ := h
      exact ⟨_, (Option.some.inj h).symm⟩
    | @compound _ _ _ _ _ x _ _ _ hop =>
      rw [Eval.execStmt] at ho
      · simp only [hop] at ho
        cases hE : E.lookup x <;> simp only [hE, reduceCtorEq] at ho
        exact value (fun v o h => ⟨_, (Option.some.inj h).symm⟩) ho
    | @incDec _ _ _ op x =>
      rw [Eval.execStmt] at ho
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at ho
      obtain ⟨_, _, _, _, _, _, h⟩ := ho
      exact .inl ⟨_, (Option.some.inj h).symm⟩
    | hold _ hr => unfold isRange at hr; split at hr <;> first | (cases hr; done) | (cases hs; done)
    | _ => cases hs

/-- Run the init statement of an `if` or a `switch`, then the rest `Y`, which
does what `X` does in `Spec/Eval.lean`. -/
theorem init_agrees {q : Eval.Program} {Γ Γ₁ : Ctx} {i : Option Stmt} {f : Nat} {R : Env}
    (s : State p b O m Γ E R) (hs : simple i) {i' : Option Stmt} (hi : BasicCode p q S κ ([] :: Γ) (.opt i) (.opt i') Γ₁)
    (h : ∃ n, Ends p b κ ([] :: Γ) Γ₁ ([] :: R) (evalCode q f E (.opt i))
      (runCode p n ([] :: R) (.opt i) m))
    {X : Eval.Env → Option Eval.Outcome} {Y : Nat → Env → M Flow} (hY : ∀ R, Mono (Y · R))
    (rest : ∀ {O : Nat → Prop} {m E R}, State p b O m Γ₁ E R → ∃ n, Closed p b κ Γ₁ R (X E) (Y n R m)) :
    ∃ n, Closed p b κ Γ R
      (match evalCode q f E (.opt i) with
        | some (.normal E₁) => leave E (X E₁)
        | x => leave E x)
      ((execInit p n ([] :: R) i >>= fun R' => Y n R') m) := by
  have hmono : Mono (execInit p · ([] :: R) i) := Le.of_succ fun n => (grows p n).execInit _ i
  obtain ⟨n₁, h₁⟩ := h
  have hs := fun o => simple_ends (o := o) hs hi f E
  rcases ho : evalCode q f E (.opt i) with _ | o <;> rw [ho] at h₁
  · exact ⟨0, trivial⟩
  rcases hs _ ho with ⟨E₁, rfl⟩ | ⟨v, rfl⟩
  · obtain ⟨R₁, m₁, h₁, ⟨_, s₁⟩, he⟩ := h₁
    have he : Extends Γ Γ₁ R R₁ := he
    refine run_step Closed.stable hmono hY (a := R₁) (m' := m₁) ⟨n₁ + 1, ?_⟩ ?_
    · rw [execInit_eq, bind_apply, h₁]
      rfl
    · obtain ⟨n₂, h₂⟩ := rest s₁
      exact ⟨n₂, h₂.leave he ⟨m, s⟩⟩
  · obtain ⟨e, m₁, h₁, hp⟩ := h₁
    refine run_error ⟨n₁ + 1, ?_⟩ ⟨e, m₁, rfl, hp⟩
    rw [execInit_eq, bind_apply, h₁]

/-! ### `switch` -/

/-- The type and the value that the clauses compare with. -/
def tagValue (p : Program) (n : Nat) (R : Env) : Option Expr → M TVal
  | some e => do
    let (v, t) ← eval p n R e
    let t ← ofOption (Run.defaultType p t)
    pure (← ofOption (Run.assignable p t (v, t)), t)
  | none => pure (.bool true, .bool)

/-- The value of a switch expression in `Spec/Eval.lean`. -/
def evalTag (q : Eval.Program) (f : Nat) (E : Eval.Env) : Option Expr → Core.Res Eval.Val Eval.Val
  | none => Core.Res.ok (.bool true)
  | some e => Eval.eval q f E e

/-- `break` ends a `switch`. -/
def catchBrk : Option Eval.Outcome → Option Eval.Outcome
  | some (.brk E) => some (.normal E)
  | x => x

/-- A `switch` after its init statement. -/
def choose (p : Program) (n : Nat) (R : Env) (tag : Option Expr) (cs : List CaseClause) :
    M Flow := do
  let v ← tagValue p n R tag
  match ← execClauses p n R v cs none with
  | .brk => return .normal
  | f => return f

theorem exec_switch (n : Nat) (R : Env) (sp bsp : Span) (i : Option Stmt) (tag : Option Expr)
    (cs : List CaseClause) : exec p (n + 1) R (.switchStmt sp i tag bsp cs) =
      (execInit p n ([] :: R) i >>= fun inner => choose p n inner tag cs) >>= fun fl =>
        pure (fl, R) := by
  rw [exec, bind_assoc]
  refine congrArg _ (funext fun inner => ?_)
  cases tag <;> simp only [choose, tagValue, bind_assoc, pure_bind]
  · refine congrArg _ (funext fun r => ?_)
    cases r <;> rfl
  · refine congrArg _ (funext fun _ => congrArg _ (funext fun _ => congrArg _ (funext fun _ =>
      congrArg _ (funext fun r => ?_))))
    cases r <;> rfl

theorem eval_switch (q : Eval.Program) (f : Nat) (E : Eval.Env) (sp bsp : Span)
    (tag : Option Expr) (cs : List CaseClause) :
    Eval.execStmt q f E (.switchStmt sp none tag bsp cs) =
      Eval.withValue (evalTag q f E tag) fun v =>
          catchBrk (leave E (Eval.execClauses q f E v cs none)) := by
  rw [Eval.execStmt.eq_def]
  change Eval.withValue (evalTag q f E tag) _ = _
  refine congrArg _ (funext fun v => ?_)
  rcases Eval.execClauses q f E v cs none with _ | ⟨_ | _ | _ | _ | _⟩ <;> rfl

theorem eval_switch_leave (q : Eval.Program) (f : Nat) (E : Eval.Env) (sp bsp : Span)
    (tag : Option Expr) (cs : List CaseClause) :
    leave E (Eval.execStmt q f E (.switchStmt sp none tag bsp cs)) =
      Eval.execStmt q f E (.switchStmt sp none tag bsp cs) := by
  rw [eval_switch]
  rcases evalTag q f E tag with _ | v | v
  · rfl
  · rfl
  · have : ∀ x, leave E (catchBrk x) = catchBrk (leave E x) := by
      rintro (_ | ⟨_ | _ | _ | _ | _⟩) <;> rfl
    simp only [Eval.withValue_ok, this, leave_leave]

theorem eval_switch_init (q : Eval.Program) (f : Nat) (E : Eval.Env) (sp bsp : Span)
    (i : Option Stmt) (tag : Option Expr) (cs : List CaseClause) :
    Eval.execStmt q f E (.switchStmt sp i tag bsp cs) =
      match evalCode q f E (.opt i) with
      | some (.normal E₁) => leave E (Eval.execStmt q f E₁ (.switchStmt sp none tag bsp cs))
      | x => leave E x := by
  cases i with
  | none => exact (eval_switch_leave ..).symm
  | some i =>
    simp only [evalCode]
    rw [Eval.execStmt]
    rcases Eval.execStmt q f E i with _ | ⟨E₁ | _ | _ | _ | _⟩ <;> try rfl
    dsimp only [Option.bind_eq_bind, Option.bind_some]
    rcases Eval.execStmt q f E₁ (.switchStmt sp none tag bsp cs) with
      _ | ⟨_ | _ | _ | _ | _⟩ <;> rfl

theorem tagValue_mono (R : Env) (tag : Option Expr) : Mono (tagValue p · R tag) := by
  intro n k le
  cases tag with
  | none => exact .refl _
  | some e => exact .bind (eval_mono R e le) fun _ => .refl _

/-- The value of a switch expression, which has its default type. -/
theorem tag_agrees (hw : p.impl.width = 64) {q : Eval.Program} {f : Nat}
    (calls : CallsAgree p q S f) {K : String → Option Kind} {R : Env} (env : EnvAgrees p O S.start K m E R)
    {k : Kind} {tag : Option Expr} (h : BasicTag p S K tag k) :
    ∃ n, Runs (fun m v w => Has p O m k.ofVar v w.1 w.2 ∧ Holds p k.ofVar w.2) m (evalTag q f E tag)
      (tagValue p n R tag) := by
  cases tag with
  | none =>
    obtain rfl : k = .bool := h
    have ht : IsBool p .bool := by simp [IsBool, under, under.go, typeFuel]
    exact ⟨0, (.bool true, .bool), m, rfl, ⟨.bool (.inl ht), ht⟩, List.prefix_refl _⟩
  | some e =>
    obtain ⟨n, hn⟩ := eval_agrees calls h.1 env
    refine ⟨n, ?_⟩
    simp only [evalTag, tagValue]
    rcases hx : Eval.eval q f E e with _ | x | x <;> rw [hx] at hn
    · trivial
    · obtain ⟨e, m', hn⟩ := hn
      exact ⟨e, m', by simp [bind_apply, hn]⟩
    · obtain ⟨⟨w, t⟩, m', hn, hv, hm⟩ := hn
      obtain ⟨u, hd, hu⟩ := hv.defaultType hw h.2.1
      have hv := (hv.first (Kind.copies.ne_nil h.2.1) hu).2
      refine ⟨(w, u), m', ?_, ⟨hv, hu⟩, hm⟩
      simp [bind_apply, hn, hd, ofOption, (hv.same hu).1]

theorem Closed.catch {Γ : Ctx} {R : Env} {x : Option Eval.Outcome} {y : M Flow}
    (h : Closed p b κ Γ R x (y m)) : Closed p b κ Γ R (catchBrk x) ((y >>= fun
      | .brk => return .normal
      | f => return f) m) := by
  rcases x with _ | ⟨E' | v | v | E' | E'⟩
  · trivial
  · obtain ⟨m', h, hs⟩ := h
    exact ⟨m', by simp [bind_apply, h], hs⟩
  · obtain ⟨m', ws, h, hv⟩ := h
    exact ⟨m', ws, by simp [bind_apply, h], hv⟩
  · obtain ⟨e, m', h⟩ := h
    exact ⟨e, m', by simp [bind_apply, h]⟩
  · obtain ⟨m', h, hs⟩ := h
    exact ⟨m', by simp [bind_apply, h], hs⟩
  · obtain ⟨m', h, hs⟩ := h
    exact ⟨m', by simp [bind_apply, h], hs⟩

theorem choose_mono (tag : Option Expr) (cs : List CaseClause) (R : Env) :
    Mono (choose p · R tag cs) := fun le =>
  .bind (tagValue_mono R tag le) fun v =>
    .bind (Le.of_succ (fun n => (grows p n).execClauses R v cs none) le) fun _ => .refl _

/-- The comparison of a switch expression with a case expression. -/
theorem equal_agrees {v v' : Eval.Val} {w w' : Memory.Val} {t t' : Ty} {b : Bool}
    (h : Evals p O .bool m (Eval.operate .eq v v') (binary p "==" (w, t) (w', t'))) (hb : Eval.eqVal v v' = some b) :
    reads (equal p · (w, t) (w', t')) m = some (.ok b, m) := by
  simp only [Eval.operate, Eval.binary, hb, Option.map_some, Core.Res.lift] at h
  obtain ⟨⟨w₁, t₁⟩, m', h, hw, _⟩ := h
  cases hw
  have hq : binary p "==" (w, t) (w', t') =
      reads (equal p · (w, t) (w', t')) >>= fun b => pure (.bool b, .untypedBool) := rfl
  rw [hq] at h
  have hr : reads (equal p · (w, t) (w', t')) m = (ofOption (equal p m (w, t) (w', t'))) m := rfl
  rw [bind_apply, hr] at h
  rw [hr]
  rcases he : equal p m (w, t) (w', t') with _ | c <;> rw [he] at h
  · cases h
  · cases h; rfl

/-- A switch compares the value of its expression with that of a case. -/
theorem case_agrees {q : Eval.Program} {f : Nat} (calls : CallsAgree p q S f)
    {K : String → Option Kind} {R : Env} (env : EnvAgrees p O S.start K m E R) {k k' : Kind} {v : Eval.Val}
    {w : Memory.Val} {t : Ty} (hv : ∀ O m, Has p O m k v w t) {e : Expr} (hb : Basic S K e k')
    (hk : opKind .eq k k' = some .bool ∨ k = .byte ∧ Bytes S K e k' ∨ ∃ T ks, k = .strct T ks ∧ k' = k ∧ "_" ∉ ks.map (·.1)) :
    ∃ n, Runs (fun m v' w' => Evals p O .bool m (Eval.operate .eq v v') (binary p "==" (w, t) w')) m
      (Eval.eval q f E e) (eval p n R e) := by
  rcases hk with hk | ⟨rfl, hk⟩ | ⟨T, ks, rfl, rfl, hn⟩
  · exact (eval_agrees calls hb env).imp fun _ h => h.imp fun m _ _ h => (binary_agrees rfl hk (hv O m) h).evals
  · refine (hk.agrees calls env (eval_agrees calls hb env)).imp fun _ h => h.imp fun m v' w' ⟨b, hb, h⟩ => ?_
    cases hv O m with | @byte a _ ht =>
    have := a.toNat_lt
    exact (compare_bytes (k₁ := .byte) rfl rfl (a := a.toNat) (by omega) hb ⟨rfl, rfl, .inr ht, fun _ => ht⟩ h (.inl rfl)).evals
  · exact (eval_agrees calls hb env).imp fun _ h => h.imp fun m _ _ h => compare_structs (.inl ⟨rfl, rfl⟩) hn (hv O m) h

theorem matches_agree {q : Eval.Program} {f : Nat} (calls : CallsAgree p q S f)
    {K : String → Option Kind} {R : Env} {k : Kind} {v : Eval.Val} {w : Memory.Val} {t : Ty}
    (hv : ∀ O m, Has p O m k v w t) : ∀ {es : List Expr} {m : Store}, EnvAgrees p O S.start K m E R →
      BasicCases S K k es →
      ∃ n, Runs (fun _ => Eq) m (Eval.matchAny q f E v es) (matches? p n R (w, t) es)
  | [], m, _, _ => ⟨1, by
      rw [Eval.matchAny]
      exact ⟨false, m, rfl, rfl, List.prefix_refl _⟩⟩
  | e :: es, m, env, h => by
    obtain ⟨k', hb, hk⟩ := h e List.mem_cons_self
    rw [Eval.matchAny]
    refine Runs.shift (y := fun n => eval p n R e >>= fun x =>
      reads (equal p · (w, t) x) >>= fun b =>
        if b then pure true else matches? p n R (w, t) es) ?_ 1 fun n => by rw [matches?]
    refine Runs.bind (case_agrees calls env hv hb hk) (eval_mono R e) (fun _ _ _ le => ?_)
      fun v' x m' hm hx => ?_
    · refine .bind (.refl _) fun b => ?_
      cases b
      · exact Le.of_succ (fun n => (grows p n).matchesAny R (w, t) es) le
      · exact .refl _
    · rcases he : Eval.eqVal v v' with _ | b
      · exact ⟨0, trivial⟩
      have hr := equal_agrees hx he
      cases b
      · obtain ⟨n, h⟩ := matches_agree calls hv (env.mono hm)
          fun e he => h e (List.mem_cons_of_mem _ he)
        refine ⟨n, ?_⟩
        dsimp only
        rcases hx : Eval.matchAny q f E v es with _ | e | b <;> rw [hx] at h
        · trivial
        · obtain ⟨e, m₂, h⟩ := h
          exact ⟨e, m₂, by rw [bind_apply, hr]; exact h⟩
        · obtain ⟨b', m₂, h, h'⟩ := h
          exact ⟨b', m₂, by rw [bind_apply, hr]; exact h, h'⟩
      · exact ⟨0, true, m', by rw [bind_apply, hr]; rfl, rfl, List.prefix_refl _⟩

end tolean.Go.Run
