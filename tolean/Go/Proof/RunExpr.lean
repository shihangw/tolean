import tolean.Go.Proof.RunEval

/-!
The two interpreters agree on basic expressions.

A basic expression (`Basic`) reads variables and package constants of the
types `int`, `int64`, `string` and `bool`, or of a type over one of them, and
constants without a type. It combines them with literals, the operators of the
proved subset and calls of functions, and of methods whose receiver is a
struct. It can read a field through a pointer and call a method that only reads
its pointer receiver. It also has literals of struct types whose fields have these types, and
reads a field of a struct. For a slice `x` whose elements have these types or
are slices like that, it has `x[i]`, `len(x)`, `x[a:]` and `x[:]`. It converts
between types over the same basic type, and compares structs. It makes new
slices with `[]T{e, …}` and `make`. When the variables have related values in
both interpreters and calls agree (`CallsAgree`), each result or panic of
`Spec/Eval.lean` has a match in `Spec/Run.lean` (`eval_agrees`). A call puts
the variables of the function in the store, after the objects that are there,
and a new slice puts its array there.
-/
namespace tolean.Go.Run

open tolean.Go.Syntax
open tolean.Go.Memory (Store load)
open tolean.Go.Eval (BinOp intLit? stringLit?)

variable {p : Program} {O : Nat → Prop} {m : Store}

/-! ### Runs with enough fuel -/

theorem Le.of_succ {α : Type} {x : Nat → M α} (h : ∀ n, Le (x n) (x (n + 1))) {n k : Nat}
    (le : n ≤ k) : Le (x n) (x k) := by
  induction le with
  | refl => exact .refl _
  | step _ ih => exact ih.trans (h _)

/-- More fuel keeps the results of `y`. -/
def Mono {α : Type} (y : Nat → M α) : Prop := ∀ {n k}, n ≤ k → Le (y n) (y k)

theorem eval_mono (R : Env) (e : Expr) : Mono (eval p · R e) :=
  Le.of_succ fun n => (grows p n).eval R e

/-- The step `y` ends as `x` does in `Spec/Eval.lean`: with values that `P`
relates in the store at the end, or with the same panic. It keeps the objects of the store `m` and can add
others. When `x` has no result, because of its fuel, this says nothing. -/
def Runs {α β : Type} (P : Store → α → β → Prop) (m : Store) (x : Core.Res Eval.Val α) (y : M β) :
    Prop :=
  match x with
  | some (.ok a) => ∃ b m', y m = some (.ok b, m') ∧ P m' a b ∧ m <+: m'
  | some (.error v) => ∃ e m', y m = some (.error e, m') ∧ v = .panic e
  | none => True

/-- `Runs` for expressions: the values are the same value of the kind `k`. -/
abbrev Evals (p : Program) (O : Nat → Prop) (k : Kind) : Store → Core.Res Eval.Val Eval.Val → M TVal → Prop :=
  Runs fun m v w => Has p O m k v w.1 w.2

theorem Agrees.evals {k : Kind} {x : Core.Res Eval.Val Eval.Val} {y : M TVal}
    (h : Agrees p O k m x y) : Evals p O k m x y := by
  rcases x with _ | e | v
  · trivial
  · obtain ⟨e, h⟩ := h
    exact ⟨e, m, h⟩
  · obtain ⟨w, t, hv, h⟩ := h
    exact ⟨(w, t), m, h, hv, List.prefix_refl _⟩

/-- Run a next step after two that agree. -/
theorem Runs.bind {α β γ δ : Type} {P : Store → α → β → Prop} {Q : Store → γ → δ → Prop}
    {x : Core.Res Eval.Val α} {y : Nat → M β} (h : ∃ n, Runs P m x (y n)) (hy : Mono y)
    {f : α → Core.Res Eval.Val γ} {g : Nat → β → M δ} (hg : ∀ b, Mono (g · b))
    (hf : ∀ a b m', m <+: m' → P m' a b → ∃ n, Runs Q m' (f a) (g n b)) :
    ∃ n, Runs Q m (x.andThen f) (y n >>= g n) := by
  obtain ⟨n, h⟩ := h
  rcases x with _ | e | a
  · exact ⟨0, trivial⟩
  · obtain ⟨e, m', h, he⟩ := h
    exact ⟨n, e, m', by simp [bind_apply, h], he⟩
  · obtain ⟨b, m', h, hv, hm⟩ := h
    obtain ⟨n', h'⟩ := hf a b m' hm hv
    have h := hy (Nat.le_max_left n n') _ _ h
    have hg := hg b (Nat.le_max_right n n')
    refine ⟨max n n', ?_⟩
    simp only [Core.Res.andThen_ok]
    rcases hx : f a with _ | e | c <;> rw [hx] at h'
    · trivial
    · obtain ⟨e, m₂, h', he⟩ := h'
      exact ⟨e, m₂, by rw [bind_apply, h]; exact hg _ _ h', he⟩
    · obtain ⟨d, m₂, h', hv', hm'⟩ := h'
      exact ⟨d, m₂, by rw [bind_apply, h]; exact hg _ _ h', hv', hm.trans hm'⟩

/-- A run with its own fuel gives a run with a larger one. -/
theorem Runs.shift {α β : Type} {P : Store → α → β → Prop} {x : Core.Res Eval.Val α} {y z : Nat → M β}
    (h : ∃ n, Runs P m x (y n)) (d : Nat) (e : ∀ n, z (n + d) = y n) :
    ∃ n, Runs P m x (z n) := by
  obtain ⟨n, h⟩ := h
  exact ⟨n + d, by rw [e]; exact h⟩

/-- `Runs.shift` when the runs are equal in the store at the start. -/
theorem Runs.shift_at {α β : Type} {P : Store → α → β → Prop} {x : Core.Res Eval.Val α}
    {y z : Nat → M β} (h : ∃ n, Runs P m x (y n)) (d : Nat) (e : ∀ n, z (n + d) m = y n m) :
    ∃ n, Runs P m x (z n) := by
  obtain ⟨n, h⟩ := h
  refine ⟨n + d, ?_⟩
  unfold Runs at h ⊢
  rw [e]
  exact h

/-- A run with its own fuel gives a run with one more. -/
theorem Runs.up {α β : Type} {P : Store → α → β → Prop} {x : Core.Res Eval.Val α} {y : Nat → M β}
    (h : ∃ n, Runs P m x (y n)) (hy : Mono y) : ∃ n, Runs P m x (y (n + 1)) := by
  obtain ⟨n, h⟩ := h
  refine ⟨n, ?_⟩
  rcases x with _ | e | a
  · trivial
  · obtain ⟨e, m', h, he⟩ := h
    exact ⟨e, m', hy (Nat.le_succ n) _ _ h, he⟩
  · obtain ⟨b, m', h, h'⟩ := h
    exact ⟨b, m', hy (Nat.le_succ n) _ _ h, h'⟩

/-! ### Types of a kind -/

/-- A variable of the type `t` holds values of the kind `k`. No variable has
an untyped constant. -/
def Holds (p : Program) : Kind → Ty → Prop
  | .strct T ks, t => t = .named T ∧ ∃ ts, under p t = some (.strct ts) ∧
    FieldTypes p ks ts
  | .slice k, t => ∃ u, under p t = some (.slice u) ∧ HoldsElem p k u
  | k, t => HoldsScalar p k t

/-- A variable of the kind `k` takes a value of the kind `k'`: one of its own
kind, a constant when it is an integer, or `nil` when it is an error. -/
def Takes (k k' : Kind) : Prop := k' = k ∨ k = .int ∧ k' = .const ∨ k = .err ∧ k' = .nil

theorem HasFields.typed {ks : List (String × Kind)} {vs : List (String × Eval.Val)}
    {ws : List (String × Memory.Val)} {ts : List (String × Ty)} (h : HasFields p O m ks vs ws ts) :
    FieldTypes p ks ts := by
  match h with
  | .nil => exact .nil
  | .cons h1 _ h => exact .cons h1 h.typed

theorem HoldsScalar.holds {k : Kind} {t : Ty} (h : HoldsScalar p k t) : Holds p k t := by
  cases k <;> first | exact h | exact h.elim

theorem HoldsElem.holds {k : Kind} {t : Ty} (h : HoldsElem p k t) : Holds p k t := by
  cases k <;> first | exact h | exact h.elim

/-- A value takes another type of its kind. -/
theorem Has.typed_scalar {k : Kind} {v : Eval.Val} {w : Memory.Val} {t s : Ty}
    (h : Has p O m k v w s) (ht : HoldsScalar p k t) : Has p O m k v w t := by
  cases h with
  | int _ hr => exact .int ht hr
  | const => exact ht.elim
  | bool => exact .bool (.inl ht)
  | str => exact .str (.inl ht)
  | byte => exact .byte ht
  | err => obtain rfl : t = .error := ht; exact .err
  | nil | strct | slice | owned | held | point => exact ht.elim

theorem HasFields.retype {ks : List (String × Kind)} {vs : List (String × Eval.Val)}
    {ws : List (String × Memory.Val)} {ts ts' : List (String × Ty)} (h : HasFields p O m ks vs ws ts)
    (h' : FieldTypes p ks ts') :
    HasFields p O m ks vs ws ts' := by
  match h, h' with
  | .nil, .nil => exact .nil
  | .cons _ hv h, .cons ht h' =>
    exact .cons ht (hv.typed_scalar ht) (h.retype h')

mutual

theorem Has.typed_elem {k : Kind} {v : Eval.Val} {w : Memory.Val} {t s : Ty}
    (h : Has p O m k v w s) (ht : HoldsElem p k t) : Has p O m k v w t := by
  match h with
  | .strct _ _ h =>
    obtain ⟨hT, _, hu, ht⟩ := ht
    exact .strct hT hu (h.retype ht)
  | .slice _ _ hb hr h ha =>
    obtain ⟨_, hu, ht⟩ := ht
    exact .slice hu ht hb hr (h.retype ht) ha
  | .owned .. | .held .. | .const _ | .nil => exact ht.elim
  | .int _ hr => exact .int ht hr
  | .byte _ => exact .byte ht
  | .bool h => exact Has.typed_scalar (O := O) (m := m) (.bool h) ht
  | .str h => exact Has.typed_scalar (O := O) (m := m) (.str h) ht
  | .err => exact Has.typed_scalar (O := O) (m := m) .err ht

theorem HasElems.retype {k : Kind} {t t' : Ty} {vs : List Eval.Val} {ws : List Memory.Val}
    (h : HasElems p O m k t vs ws) (ht : HoldsElem p k t') : HasElems p O m k t' vs ws := by
  match h with
  | .nil => exact .nil
  | .cons hv h => exact .cons (hv.typed_elem ht) (h.retype ht)

end

theorem Has.typed {k : Kind} {v : Eval.Val} {w : Memory.Val} {t s : Ty}
    (h : Has p O m k v w s) (ht : Holds p k t) : Has p O m k v w t := by
  cases h with
  | int _ hr => exact .int ht hr
  | const => exact ht.elim
  | bool => exact .bool (.inl ht)
  | str => exact .str (.inl ht)
  | byte => exact .byte ht
  | err => obtain rfl : t = .error := ht; exact .err
  | nil => exact ht.elim
  | strct _ _ h =>
    obtain ⟨hT, ts, hu, ht⟩ := ht
    exact .strct hT hu (h.retype ht)
  | slice _ _ hb hr h ha =>
    obtain ⟨u, hu, ht⟩ := ht
    exact .slice hu ht hb hr (h.retype ht) ha
  | owned | held | point => exact ht.elim

/-- A value keeps its form in another type of its kind. -/
theorem Has.same {k : Kind} {v : Eval.Val} {w : Memory.Val} {t s : Ty}
    (h : Has p O m k v w s) (ht : Holds p k t) :
    Run.assignable p t (w, s) = some w ∧ Has p O m k v w t := by
  refine ⟨?_, h.typed ht⟩
  cases h with
  | const | nil => exact ht.elim
  | err => obtain rfl : t = .error := ht; simp [Run.assignable]
  | int h =>
    obtain ⟨_, h⟩ := h
    obtain ⟨_, ht⟩ := ht
    exact assignable_typed ht (by simp) (by rintro rfl; simp at h) (by rintro rfl; simp at h)
  | bool h =>
    refine assignable_typed (u := .bool) ht (by simp) ?_ ?_ <;> rintro rfl <;> simp [IsBool] at h
  | str h =>
    refine assignable_typed (u := .string) ht (by simp) ?_ ?_ <;> rintro rfl <;>
      simp [IsString] at h
  | byte h =>
    obtain ⟨_, h⟩ := h
    obtain ⟨_, ht⟩ := ht
    exact assignable_typed ht (by simp) (by rintro rfl; simp at h) (by rintro rfl; simp at h)
  | strct _ h =>
    obtain ⟨_, ts, ht, _⟩ := ht
    exact assignable_typed ht (by simp) (by rintro rfl; simp at h) (by rintro rfl; simp at h)
  | owned | held | point => exact ht.elim
  | slice h =>
    obtain ⟨u, ht, _⟩ := ht
    exact assignable_typed ht (by simp) (by rintro rfl; simp at h) (by rintro rfl; simp at h)

/-- What a variable stores for a value. `nil` becomes a nil error. -/
def stored : TVal → Memory.Val
  | (_, .untypedNil) => .err none
  | (w, _) => w

theorem Has.stored {k : Kind} {v : Eval.Val} {w : Memory.Val} {s : Ty} (h : Has p O m k v w s)
    (hk : k ≠ .nil) : Run.stored (w, s) = w := by
  unfold Run.stored
  split
  · next e =>
    obtain ⟨_, rfl⟩ := Prod.mk.inj e
    cases h with
    | int h | byte h | strct _ h | slice h | owned h | held h => first | (obtain ⟨_, h⟩ := h; simp at h) | simp at h
    | bool h | str h => simp [IsBool, IsString] at h
    | nil => exact absurd rfl hk
    | point h => cases h
  · next e => exact (Prod.mk.inj e).1.symm

theorem Has.assignable {k k' : Kind} {v : Eval.Val} {w : Memory.Val} {t s : Ty}
    (h : Has p O m k' v w s) (hk : Takes k k') (ht : Holds p k t) :
    assignable p t (w, s) = some (Run.stored (w, s)) ∧ Has p O m k v (Run.stored (w, s)) t := by
  rcases hk with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [h.stored (by rintro rfl; exact ht.elim)]
    exact h.same ht
  · cases h with | const hr => exact ⟨assignable_int ht hr, .int ht hr⟩
  · obtain rfl : t = .error := ht
    cases h
    have hz : Run.zero p .error = some (.err none) := by
      show zeroAt p 64 .error = _
      rw [zeroAt]
      simp
    exact ⟨by simp [Run.assignable, hz, Run.stored], .err⟩

theorem HasFields.other {ks : List (String × Kind)} {vs : List (String × Eval.Val)}
    {ws : List (String × Memory.Val)} {ts : List (String × Ty)} (h : HasFields p O m ks vs ws ts)
    {f : String} (hf : f ∉ ks.map (·.1)) (v : Eval.Val) :
    vs.map (fun (g, u) => (g, if g == f then v else u)) = vs := by
  match h with
  | .nil => rfl
  | .cons (f := g) _ _ h =>
    simp only [List.map_cons, List.mem_cons, not_or] at hf ⊢
    rw [h.other hf.2, beq_eq_false_iff_ne.mpr (Ne.symm hf.1)]
    rfl

/-- Assign to a field in both. -/
theorem HasFields.set {ks : List (String × Kind)} {vs : List (String × Eval.Val)}
    {ws : List (String × Memory.Val)} {ts : List (String × Ty)} (h : HasFields p O m ks vs ws ts)
    {f : String} {k : Kind} (hd : (ks.map (·.1)).Nodup) (hf : ks.lookup f = some k) {v : Eval.Val}
    {w : Memory.Val} (hv : ∀ t, HoldsScalar p k t → Has p O m k v w t) :
    ∃ ws', Memory.setField f w ws = some ws' ∧
      HasFields p O m ks (vs.map fun (g, u) => (g, if g == f then v else u)) ws' ts := by
  match h with
  | .nil => cases hf
  | .cons (f := g) (k := k') (ws := ws) ht hu h =>
    simp only [List.map_cons, List.nodup_cons, List.lookup_cons] at hd hf ⊢
    by_cases e : f = g
    · subst e
      simp only [beq_self_eq_true, Option.some.injEq] at hf
      subst hf
      exact ⟨(f, w) :: ws, by simp [Memory.setField],
        by rw [h.other hd.1]; simpa using .cons ht (hv _ ht) h⟩
    · simp only [beq_eq_false_iff_ne.mpr e] at hf
      obtain ⟨ws', hw, h'⟩ := h.set hd.2 hf hv
      exact ⟨_, by simp [Memory.setField, e, hw]; rfl,
        by rw [beq_eq_false_iff_ne.mpr (Ne.symm e)]; exact .cons ht hu h'⟩

/-- The zero value of a kind that is not a struct, in `Spec/Eval.lean`. -/
def Kind.zeroScalar : Kind → Eval.Val
  | .bool => .bool false
  | .str => .str ""
  | .err => .err none
  | _ => .int 0

/-- The zero value of a kind, in `Spec/Eval.lean`. -/
def Kind.zero : Kind → Eval.Val
  | .strct _ ks => .strct (ks.map fun (f, k) => (f, k.zeroScalar))
  | .slice _ | .owned _ | .held .. => .slice []
  | k => k.zeroScalar

theorem zeroAt_scalar {k : Kind} {t : Ty} (h : HoldsScalar p k t) (n : Nat) :
    ∃ w, zeroAt p (n + 1) t = some w ∧ Has p O m k k.zeroScalar w t := by
  cases k with
  | const | nil | strct | slice | owned | held | point => exact h.elim
  | err => obtain rfl : t = .error := h; exact ⟨.err none, by rw [zeroAt]; simp, .err⟩
  | int =>
    obtain ⟨name, hu⟩ := id h
    exact ⟨.int 0, by rw [zeroAt]; simp [hu], .int h (by simp [InRange])⟩
  | bool =>
    have hu : under p t = some .bool := h
    exact ⟨.bool false, by rw [zeroAt]; simp [hu], .bool (.inl h)⟩
  | byte =>
    obtain ⟨name, hu⟩ := id h
    exact ⟨.int 0, by rw [zeroAt]; simp [hu], .byte (b := 0) h⟩
  | str =>
    have hu : under p t = some .string := h
    exact ⟨.str "", by rw [zeroAt]; simp [hu], .str (.inl h)⟩

theorem zero_fields {ks : List (String × Kind)} {ts : List (String × Ty)} (h : FieldTypes p ks ts)
    (n : Nat) : ∃ ws, ts.mapM (fun (f, t) => (f, ·) <$> zeroAt p (n + 1) t) = some ws ∧
      HasFields p O m ks (ks.map fun (f, k) => (f, k.zeroScalar)) ws ts := by
  induction h with
  | nil => exact ⟨[], rfl, .nil⟩
  | @cons f k t ks ts ht _ ih =>
    obtain ⟨w, hw, hv⟩ := zeroAt_scalar ht n
    obtain ⟨ws, hws, h⟩ := ih
    exact ⟨(f, w) :: ws, by rw [List.mapM_cons, hws]; simp [hw], .cons ht hv h⟩

theorem zero_has {k : Kind} {t : Ty} (h : Holds p k t) :
    ∃ w, zero p t = some w ∧ Has p O m k k.zero w t := by
  cases k with
  | const | nil | owned | held | point => exact h.elim
  | err =>
    obtain rfl : t = .error := h
    exact ⟨.err none, by show zeroAt p 64 .error = _; rw [zeroAt]; simp, .err⟩
  | int =>
    obtain ⟨name, hu⟩ := id h
    exact ⟨.int 0, by show zeroAt p 64 t = _; rw [zeroAt]; simp [hu], .int h (by simp [InRange])⟩
  | bool =>
    have hu : under p t = some .bool := h
    exact ⟨.bool false, by show zeroAt p 64 t = _; rw [zeroAt]; simp [hu], .bool (.inl h)⟩
  | byte =>
    obtain ⟨name, hu⟩ := id h
    exact ⟨.int 0, by show zeroAt p 64 t = _; rw [zeroAt]; simp [hu], .byte (b := 0) h⟩
  | str =>
    have hu : under p t = some .string := h
    exact ⟨.str "", by show zeroAt p 64 t = _; rw [zeroAt]; simp [hu], .str (.inl h)⟩
  | strct T ks =>
    obtain ⟨hT, ts, hu, ht⟩ := h
    obtain ⟨ws, hws, h⟩ := zero_fields ht 62
    refine ⟨.strct ws, ?_, .strct hT hu h⟩
    show zeroAt p 64 t = _
    rw [zeroAt]
    simp only [hu, Option.bind_eq_bind, Option.bind_some, hws]
    rfl
  | slice k =>
    obtain ⟨u, hu, ht⟩ := h
    exact ⟨.slice none, by show zeroAt p 64 t = _; rw [zeroAt]; simp [hu],
      .slice hu ht rfl (by simp [InRange]) .nil (by simp [Apart])⟩

/-! ### Functions -/

/-- A value of this kind can be copied to another variable. -/
@[simp] def Kind.copies : Kind → Bool
  | .nil | .owned _ | .held .. | .point .. => false
  | _ => true

/-- The package after it has started: its store, and the addresses of the variables
that the code changes later. -/
structure Start where
  store : Store := []
  changes : List Nat := []
  /-- The variables of the package that code changes, when the function at hand uses
  them, and whether it only reads them. -/
  shared : List (String × Kind) := []
  fixed : Bool := false
  /-- The variables whose values the function returns after its results: those of
  `shared`, in the order of `Spec/Eval.lean`, when the function assigns one. -/
  returned : List (String × Kind) := []
  /-- The type and the fields of the struct that a caller lends to the function. The
  function in the owner form returns it after its results. -/
  lends : Option (String × List (String × Kind)) := none
  /-- The type and the fields of the struct to which the only result, a new pointer, points. -/
  makes : Option (String × List (String × Kind)) := none

/-- The store `m` has the objects of the start, up to the values of the variables that the
code changes. -/
def Start.In (G : Start) (m : Store) : Prop := Kept G.changes G.store m

/-- The function at hand may assign `x`. -/
def Start.Writes (G : Start) (x : String) : Prop := G.fixed = false ∨ G.shared.lookup x = none

/-- `x` can be the name of a new variable. `Spec/Eval.lean` refuses a function that hides
a variable of the package that it uses. -/
def Start.Fresh (G : Start) (x : String) : Prop := x ≠ "" ∧ G.shared.lookup x = none

/-- The function has the variables that it returns. -/
def Start.Returns (G : Start) : Prop :=
  (G.returned.map (·.1)).Nodup ∧ (∀ x k, G.returned.lookup x = some k → G.shared.lookup x = some k) ∧
    G.lends = none ∧ G.makes = none

/-- The function returns only its results. -/
def Start.Plain (G : Start) : Prop := G.returned = [] ∧ G.lends = none ∧ G.makes = none

/-- No variable that the code changes is an array. -/
def Start.NoArray (G : Start) : Prop :=
  ∀ a ∈ G.changes, ∀ es, G.store[a]? ≠ some (.var (.array es))

theorem Start.In.arrays {G : Start} {m : Store} (h : G.In m) (hn : G.NoArray)
    (hO : ∀ a, O a → G.store.length ≤ a) : Arrays O G.store m := by
  rintro a _ (ha | ⟨es, rfl⟩) ha'
  · exact absurd (List.getElem?_eq_some_iff.mp ha').1 (Nat.not_lt.mpr (hO a ha))
  obtain ⟨o, ho, he, _⟩ := h a _ ha'
  rw [ho, he fun hc => hn a hc es ha']

/-- The arrays that belong to one variable are newer than the start, and in the store. -/
def Start.Fits (G : Start) (O : Nat → Prop) (m : Store) : Prop :=
  ∀ a, O a → G.store.length ≤ a ∧ a < m.length

theorem Start.Fits.grow {G : Start} {m m' : Store} (h : G.Fits O m) (hm : m.length ≤ m'.length) :
    G.Fits O m' := fun a ha => ⟨(h a ha).1, Nat.lt_of_lt_of_le (h a ha).2 hm⟩

theorem Start.In.grow {G : Start} {m m' : Store} (h : G.In m) (hm : m <+: m') : G.In m' :=
  Kept.trans h (.of_prefix hm)

/-- What code can use of the package. -/
structure Sigs where
  /-- The kinds of the parameters and of the results of each function. -/
  funcs : String → Option (List Kind × List Kind)
  /-- The kinds of the constants, of the package variables that no code changes, and
  of `true`, `false` and `nil`. -/
  names : String → Option Kind := fun _ => none
  /-- The values of the untyped integer constants that the code negates or compares with a byte. -/
  ints : String → Option Int := fun _ => none
  /-- The kinds of the parameters and of the results of each method with a value receiver, for
  the name of its type and its own. The receiver is the first parameter. -/
  methods : String → String → Option (List Kind × List Kind) := fun _ _ => none
  /-- For each method that changes the struct that its receiver points to: the fields of the
  struct, and the kinds of the other parameters and of the results. -/
  lenders : String → String → Option (List (String × Kind) × List Kind × List Kind) := fun _ _ => none
  /-- The same for each method that only reads the struct that its receiver points to. -/
  readers : String → String → Option (List (String × Kind) × List Kind × List Kind) := fun _ _ => none
  /-- For each function whose only result is a new pointer to a struct: the kinds of its
  parameters, and the type and the fields of the struct. -/
  makers : String → Option (List Kind × String × List (String × Kind)) := fun _ => none
  /-- The fields of the struct types. -/
  structs : String → Option (List (String × Kind)) := fun _ => none
  /-- The code can call the predeclared `len`. -/
  len : Bool := false
  /-- The code can call `len` on a string. -/
  strLen : Bool := false
  /-- The kind of each type of integers, strings or booleans to which the code converts. -/
  convs : String → Option Kind := fun _ => none
  /-- The kind of each type whose slices the code can make. -/
  elems : Expr → Option Kind := fun _ => none
  /-- The code can call the predeclared `make`. -/
  make : Bool := false
  /-- The code can call the predeclared `append`. -/
  append : Bool := false
  /-- The packages with functions that the code can call: `errors` and `fmt`. -/
  imports : List String := []
  /-- The package after it has started. -/
  start : Start := {}
  /-- The variables of the package that code changes, in the order in which
  `Spec/Eval.lean` passes them. -/
  state : List (String × Kind) := []
  /-- The function uses a variable of `state`, itself or through a call. -/
  uses : String → Bool := fun _ => false
  /-- The kinds of the parameters and of the results of each function that assigns a
  variable of `state`, itself or through a call. -/
  writers : String → Option (List Kind × List Kind) := fun _ => none

/-- The values `vs` in `Spec/Eval.lean` and `ws` in `Spec/Run.lean` are the
same, and parameters of the kinds `ks` take them. -/
inductive Vals (p : Program) (O : Nat → Prop) (m : Store) : List Kind → List Eval.Val → List TVal → Prop where
  | nil : Vals p O m [] [] []
  | cons {k k' : Kind} {v : Eval.Val} {w : Memory.Val} {t : Ty} {ks : List Kind}
      {vs : List Eval.Val} {ws : List TVal} :
    Takes k k' → Has p O m k' v w t → Vals p O m ks vs ws → Vals p O m (k :: ks) (v :: vs) ((w, t) :: ws)

theorem Vals.mono {m m' : Store} (hm : Arrays O m m') {ks : List Kind} {vs : List Eval.Val}
    {ws : List TVal} (h : Vals p O m ks vs ws) : Vals p O m' ks vs ws := by
  induction h with
  | nil => exact .nil
  | cons hk hv _ ih => exact .cons hk (hv.mono hm) ih

/-- A call in `Spec/Eval.lean` of the function `g` with the values `vs`. -/
def applyFunc (q : Eval.Program) (f : Nat) (g : String) (vs : List Eval.Val) :
    Core.Res Eval.Val Eval.Val :=
  match f with
  | 0 => none
  | f + 1 =>
    match q.funcs.lookup g with
    | none => none
    | some (params, body) =>
      if params.length != vs.length then none
      else match Eval.execStmt q f (params.zip vs).reverse body with
        | some (.ret v) => .ok v
        | some (.panic x) => .fail x
        | _ => none

/-- A call in `Spec/Run.lean`. -/
def invokeOne (p : Program) (n : Nat) (fn : Func) (ws : List TVal) : M TVal := do
  match ← invoke p n fn ws false with
  | [v] => return v
  | _ => stuck

/-- The results `vs` and `ws` of a function, with the types of its results. -/
inductive Results (p : Program) (O : Nat → Prop) (m : Store) : List Kind → List Eval.Val → List TVal → Prop where
  | nil : Results p O m [] [] []
  | cons {k : Kind} {v : Eval.Val} {w : Memory.Val} {t : Ty} {ks : List Kind}
      {vs : List Eval.Val} {ws : List TVal} :
    Has p O m k v w t → Results p O m ks vs ws → Results p O m (k :: ks) (v :: vs) ((w, t) :: ws)

/-- `Spec/Eval.lean` has several results as one value. -/
def Returns (p : Program) (O : Nat → Prop) (rs : List Kind) (m : Store) (v : Eval.Val) (ws : List TVal) : Prop :=
  ∃ vs, v = Eval.tupleVal vs ∧ Results p O m rs vs ws

/-- A call with one result. -/
theorem Runs.one {k : Kind} {x : Core.Res Eval.Val Eval.Val} {n : Nat} {fn : Func} {ws : List TVal}
    (h : Runs (Returns p O [k]) m x (invoke p n fn ws false)) : Evals p O k m x (invokeOne p n fn ws) := by
  rcases x with _ | e | v
  · trivial
  · obtain ⟨e, m', h⟩ := h
    exact ⟨e, m', by simp [invokeOne, bind_apply, h]⟩
  · obtain ⟨us, m', h, ⟨vs, rfl, hv⟩, hm⟩ := h
    cases hv with | @cons _ v w t _ _ _ hv h' =>
    cases h'
    exact ⟨(w, t), m', by simp [invokeOne, bind_apply, h], hv, hm⟩

/-- The variables that `Spec/Eval.lean` passes to `g` before its arguments. -/
def Sigs.passed (S : Sigs) (g : String) : List (String × Kind) := if S.uses g then S.state else []

/-- `S` for the body of `g`, which only reads the variables that code changes. The last
parameter is the innermost variable. -/
def Sigs.within (S : Sigs) (g : String) : Sigs :=
  { S with start := { S.start with
    shared := (S.passed g).reverse, fixed := true, returned := [], lends := none, makes := none } }

/-- `S` for the body of the function `g`, whose only result is a new pointer to a `T`. -/
def Sigs.making (S : Sigs) (g T : String) (ks : List (String × Kind)) : Sigs :=
  { S with start := { S.start with
    shared := (S.passed g).reverse, fixed := true, returned := [], lends := none, makes := some (T, ks) } }

/-- `S` for the body of the method `g`, to which a caller lends a struct of the type `T`. -/
def Sigs.lend (S : Sigs) (g T : String) (ks : List (String × Kind)) : Sigs :=
  { S with start := { S.start with
    shared := (S.passed g).reverse, fixed := true, returned := [], lends := some (T, ks), makes := none } }

/-- `S` for the body of a function that assigns variables of the package. -/
def Sigs.inside (S : Sigs) : Sigs :=
  { S with start := { S.start with
    shared := S.state.reverse, fixed := false, returned := S.state, lends := none, makes := none } }

/-- `Shared p O m Γ E`: `Γ` has variables of the package that code changes, and `E` has
the values that they have in the store `m`. `Spec/Eval.lean` passes them to each
function that uses them. -/
structure Shared (p : Program) (O : Nat → Prop) (m : Store) (Γ : List (String × Kind)) (E : Eval.Env) : Prop where
  names : E.map (·.1) = Γ.map (·.1)
  nodup : (Γ.map (·.1)).Nodup
  value : ∀ {x k}, Γ.lookup x = some k → x ≠ "_" ∧ x ≠ "" ∧ ∃ v w a t, E.lookup x = some v ∧
    p.globals.lookup x = some (a, t) ∧ load m { addr := a } = some w ∧ Has p O m k v w t ∧ Holds p k t

/-- Each name of `S` has the same value in both, unless a variable of the
function hides it. Evaluating it changes nothing in the store. -/
def NamesAgree (p : Program) (q : Eval.Program) (S : Sigs) : Prop :=
  (∀ x k, S.names x = some k → ∃ v w t n, Eval.global q x = some v ∧
    ∀ m O, S.start.In m → S.start.Fits O m → Has p O m k v w t ∧
      ∀ (s : Span) (R : Env), R.find x = p.globals.lookup x →
        eval p n R (.ident s x) m = some (.ok (w, t), m)) ∧
  ∀ x i, S.ints x = some i → S.names x = some .const ∧ Eval.global q x = some (.int i)

/-- Each struct type of `S` has fields with these names and kinds in both. -/
def StructsAgree (p : Program) (q : Eval.Program) (S : Sigs) : Prop :=
  ∀ T ks, S.structs T = some ks → (ks.map (·.1)).Nodup ∧
    (∃ fs, q.structs.lookup T = some fs ∧ fs.map (·.1) = ks.map (·.1) ∧
      fs.map (fun f => Eval.basicZeroOf q f.2) = ks.map fun f => some f.2.zeroScalar) ∧
    ∀ s, ∃ t, typeOf p (.ident s T) = some t ∧ Holds p (.strct T ks) t

/-- When the code calls `len`, the package does not declare that name. Then `len` in
`Spec/Eval.lean` has no result for a string with more bytes than an `int` counts, if the
code calls it on a string. -/
def LenAgrees (p : Program) (q : Eval.Program) (S : Sigs) : Prop :=
  S.len = true → p.impl.width = 64 ∧ Eval.builtin q "len" = some .len ∧
    p.funcs.lookup "len" = none ∧ p.types.lookup "len" = none ∧ p.names.contains "len" = false ∧
    p.globals.lookup "len" = none ∧ (S.strLen = true → q.lengthLimit = some (2 ^ 63 - 1))

/-- Each type of `S` to which the code converts has values of this kind in both. A
conversion in `Spec/Eval.lean` keeps the value. -/
def ConvertsAgree (p : Program) (q : Eval.Program) (S : Sigs) : Prop :=
  ∀ T k, S.convs T = some k → p.globals.lookup T = none ∧ p.funcs.lookup T = none ∧
    (∀ s, ∃ t, typeOf p (.ident s T) = some t ∧ HoldsScalar p k t) ∧ k ≠ .err ∧
    ∃ b, Eval.builtin q T = some b ∧
      (b = .toInt ∨ b = .toInt64 ∨ ∃ u, b = .convert u ∧ (u = "string" → k = .str))

/-- Both declarations import the packages of `S` under their own names. -/
def ImportsAgree (p : Program) (q : Eval.Program) (S : Sigs) : Prop :=
  ∀ x ∈ S.imports, p.imports.contains x = true ∧ q.imports.contains x = true ∧
    p.globals.lookup x = none

/-- The slice types of `S` have elements of these kinds, with these zero values. When
the code calls `make` or `append`, the package does not declare that name. Then `append`
in `Spec/Eval.lean` makes no slice that is longer than an `int` counts. -/
def SlicesAgree (p : Program) (q : Eval.Program) (S : Sigs) : Prop :=
  (∀ te k, S.elems te = some k → Eval.zeroOf q te = some k.zero ∧
    ∀ s, ∃ u, typeOf p (.sliceType s te) = some (.slice u) ∧ HoldsElem p k u) ∧
  (S.make = true → p.impl.width = 64 ∧ Eval.builtin q "make" = some .make ∧
    p.funcs.lookup "make" = none ∧ p.types.lookup "make" = none ∧
    p.names.contains "make" = false ∧ p.globals.lookup "make" = none) ∧
  (S.append = true → p.impl.width = 64 ∧ Eval.builtin q "append" = some .append ∧
    p.funcs.lookup "append" = none ∧ p.types.lookup "append" = none ∧
    p.names.contains "append" = false ∧ p.globals.lookup "append" = none ∧
    q.lengthLimit = some (2 ^ 63 - 1))

/-- A call that can change the variables `S.state` of the package. `Spec/Eval.lean`
returns their values after the results, and `Spec/Run.lean` changes them in the store. -/
def Changes (p : Program) (O : Nat → Prop) (S : Sigs) (rs : List Kind) (m : Store) (x : Core.Res Eval.Val Eval.Val)
    (y : Option (Except Panic (List TVal) × Store)) : Prop :=
  match x with
  | some (.ok v) => ∃ us m' vs ss, y = some (.ok us, m') ∧ v = Eval.tupleVal (vs ++ ss.map (·.2)) ∧
      Results p O m' rs vs us ∧ Shared p O m' S.state ss ∧ Kept S.start.changes m m' ∧ Arrays O m m'
  | some (.error v) => ∃ e m', y = some (.error e, m') ∧ v = .panic e
  | none => True

/-- Calls of the functions that assign variables of the package agree. -/
def WritersAgree (p : Program) (q : Eval.Program) (S : Sigs) (f : Nat) : Prop :=
  ∀ g ks rs, S.writers g = some (ks, rs) →
    Eval.builtin q g = none ∧ Eval.stateNames q g = S.state.map (·.1) ∧ p.globals.lookup g = none ∧
    ∃ fn, p.funcs.lookup g = some fn ∧ ∀ ss vs ws m O, S.start.In m →
      S.start.Fits O m → Shared p O m S.state ss →
      Vals p O m ks vs ws → ∃ n, Changes p O S rs m (applyFunc q f g (ss.map (·.2) ++ vs))
        (invoke p n fn ws false m)

/-- A call of the function `fn` in `Spec/Run.lean` agrees with one of `g` in
`Spec/Eval.lean`, which has the fuel `f` and passes the variables that code changes first. -/
def CallAgrees (p : Program) (q : Eval.Program) (S : Sigs) (f : Nat) (g : String) (fn : Func)
    (ks rs : List Kind) : Prop :=
  ∀ ss vs ws m O, S.start.In m → S.start.Fits O m → Shared p O m (S.passed g) ss → Vals p O m ks vs ws →
    ∃ n, Runs (Returns p O rs) m (applyFunc q f g (ss.map (·.2) ++ vs)) (invoke p n fn ws false)

/-- The store has a struct of the type `T` at `c`, with the values `vs`. -/
def Lent (p : Program) (O : Nat → Prop) (m : Store) (T : String) (ks : List (String × Kind)) (c : Nat)
    (vs : List (String × Eval.Val)) : Prop :=
  ∃ ws ts, under p (.named T) = some (.strct ts) ∧ m[c]? = some (.var (.strct ws)) ∧ HasFields p O m ks vs ws ts

/-- `Lends p O m T ks c rs m x y`: a call that can change the struct at `c`, and nothing else
that is in `m`, ends in `Spec/Run.lean` with `y` as in `Spec/Eval.lean` with `x`, which
returns the struct after the results. -/
def Lends (p : Program) (O : Nat → Prop) (T : String) (ks : List (String × Kind)) (c : Nat) (rs : List Kind)
    (m : Store) (x : Core.Res Eval.Val Eval.Val) (y : Option (Except Panic (List TVal) × Store)) : Prop :=
  match x with
  | some (.ok v) => ∃ us m' vs ss, y = some (.ok us, m') ∧ v = Eval.tupleVal (vs ++ [.strct ss]) ∧
      Results p O m' rs vs us ∧ Lent p O m' T ks c ss ∧ m.length ≤ m'.length ∧
      ∀ a o, m[a]? = some o → a ≠ c → m'[a]? = some o
  | some (.error v) => ∃ e m', y = some (.error e, m') ∧ v = .panic e
  | none => True

/-- Calls of the methods of `S` that change their receiver agree, when a variable owns the
struct that the receiver points to. -/
def LendersAgree (p : Program) (q : Eval.Program) (S : Sigs) (f : Nat) : Prop :=
  ∀ T g ks as rs, S.lenders T g = some (ks, as, rs) →
    q.methods.lookup g = some (Eval.methodName T g) ∧ q.writers.contains (Eval.methodName T g) = false ∧
    Eval.stateNames q (Eval.methodName T g) = (S.passed (Eval.methodName T g)).map (·.1) ∧ (∀ k ∈ rs, k.copies) ∧
    ∃ fn, p.methods.lookup (T, g) = some (true, fn) ∧ ∀ ss us vs ws m O c, S.start.In m → S.start.Fits O m →
      Shared p O m (S.passed (Eval.methodName T g)) ss → O c → Lent p O m T ks c us → Vals p O m as vs ws →
      ∃ n, Lends p O T ks c rs m (applyFunc q f (Eval.methodName T g) (ss.map (·.2) ++ .strct us :: vs))
        (invoke p n fn ((.ptr (some { addr := c }), .ptr (.named T)) :: ws) false m)

/-- Calls of the methods of `S` agree. `Spec/Run.lean` finds a method by the type of the
receiver, and `Spec/Eval.lean` by the name alone, which no other type then declares. -/
def MethodsAgree (p : Program) (q : Eval.Program) (S : Sigs) (f : Nat) : Prop :=
  ∀ T g ks rs, S.methods T g = some (ks, rs) →
    q.methods.lookup g = some (Eval.methodName T g) ∧ q.writers.contains (Eval.methodName T g) = false ∧
    Eval.stateNames q (Eval.methodName T g) = (S.passed (Eval.methodName T g)).map (·.1) ∧
    ∃ fn, p.methods.lookup (T, g) = some (false, fn) ∧ CallAgrees p q S f (Eval.methodName T g) fn ks rs

/-- A method without results can fall through. Observe that normal exit as the
empty tuple, not as a value that a Go expression can use. -/
def applyReader (rs : List Kind) (q : Eval.Program) (f : Nat) (g : String) (vs : List Eval.Val) :
    Core.Res Eval.Val Eval.Val :=
  match f with
  | 0 => none
  | f + 1 =>
    match q.funcs.lookup g with
    | none => none
    | some (params, body) =>
      if params.length != vs.length then none
      else match Eval.execStmt q f (params.zip vs).reverse body with
        | some (.ret v) => .ok v
        | some (.panic x) => .fail x
        | some (.normal _) => if rs.isEmpty then .ok (Eval.tupleVal []) else none
        | _ => none

/-- This extra observation leaves all outcomes of an expression call intact. -/
theorem Runs.ofReader {q : Eval.Program} {rs : List Kind} {f : Nat} {g : String}
    {vs : List Eval.Val} {y : M (List TVal)} (h : Runs (Returns p O rs) m (applyReader rs q f g vs) y) :
    Runs (Returns p O rs) m (applyFunc q f g vs) y := by
  cases f with
  | zero => trivial
  | succ f =>
    simp only [applyFunc, applyReader] at h ⊢
    rcases hq : q.funcs.lookup g with _ | ⟨xs, body⟩ <;> rw [hq] at h
    · trivial
    dsimp only at h ⊢
    by_cases hn : (xs.length != vs.length) = true
    · rw [if_pos hn]; trivial
    rw [if_neg hn] at h ⊢
    rcases he : Eval.execStmt q f (xs.zip vs).reverse body with _ | ⟨_ | _ | _ | _ | _⟩ <;>
      rw [he] at h <;> first | exact h | trivial

/-- Calls of the methods of `S` that only read the struct behind their receiver agree. -/
def ReadersAgree (p : Program) (q : Eval.Program) (S : Sigs) (f : Nat) : Prop :=
  ∀ T g ks as rs, S.readers T g = some (ks, as, rs) →
    q.methods.lookup g = some (Eval.methodName T g) ∧ q.writers.contains (Eval.methodName T g) = false ∧
    Eval.stateNames q (Eval.methodName T g) = (S.passed (Eval.methodName T g)).map (·.1) ∧ (∀ k ∈ rs, k.copies) ∧
    ∃ fn, p.methods.lookup (T, g) = some (true, fn) ∧ ∀ ss us vs ws m O c, S.start.In m → S.start.Fits O m →
      Shared p O m (S.passed (Eval.methodName T g)) ss → O c → Lent p O m T ks c us → Vals p O m as vs ws →
      ∃ n, Runs (Returns p O rs) m (applyReader rs q f (Eval.methodName T g) (ss.map (·.2) ++ .strct us :: vs))
        (invoke p n fn ((.ptr (some { addr := c }), .ptr (.named T)) :: ws) false)

/-- A pointer to a struct that is not in the store `m₀`. `Spec/Eval.lean` has the struct. -/
def NewStruct (p : Program) (O : Nat → Prop) (m₀ : Store) (T : String) (ks : List (String × Kind)) (m : Store)
    (v : Eval.Val) (ws : List TVal) : Prop :=
  ∃ c us, m₀.length ≤ c ∧ v = .strct us ∧ ws = [(.ptr (some { addr := c }), .ptr (.named T))] ∧ Lent p O m T ks c us

/-- Calls of the functions of `S` that return a new pointer agree. -/
def MakersAgree (p : Program) (q : Eval.Program) (S : Sigs) (f : Nat) : Prop :=
  ∀ g as T ks, S.makers g = some (as, T, ks) →
    Eval.builtin q g = none ∧ Eval.stateNames q g = (S.passed g).map (·.1) ∧ p.globals.lookup g = none ∧
    ∃ fn, p.funcs.lookup g = some fn ∧ ∀ ss vs ws m O, S.start.In m → S.start.Fits O m →
      Shared p O m (S.passed g) ss → Vals p O m as vs ws →
      ∃ n, Runs (NewStruct p O m T ks) m (applyFunc q f g (ss.map (·.2) ++ vs)) (invoke p n fn ws false)

/-- The names and the struct types of `S` agree, and its functions are functions of the package in
both. Calls of them agree when `Spec/Eval.lean` has the fuel
`f`. -/
def CallsAgree (p : Program) (q : Eval.Program) (S : Sigs) (f : Nat) : Prop :=
  NamesAgree p q S ∧ StructsAgree p q S ∧ LenAgrees p q S ∧ ImportsAgree p q S ∧ SlicesAgree p q S ∧
  WritersAgree p q S f ∧ (MethodsAgree p q S f ∧ LendersAgree p q S f ∧ ReadersAgree p q S f ∧ MakersAgree p q S f) ∧ ConvertsAgree p q S ∧
  ∀ g ks rs, S.funcs g = some (ks, rs) →
    Eval.builtin q g = none ∧ Eval.stateNames q g = (S.passed g).map (·.1) ∧ p.globals.lookup g = none ∧
    (∀ s, typeOf p (.ident s g) = none) ∧
    ∃ fn, p.funcs.lookup g = some fn ∧ CallAgrees p q S f g fn ks rs

/-- The function at hand has the variables that a call of `g` passes. -/
def Sigs.Callable (S : Sigs) (g : String) : Prop :=
  (S.state.map (·.1)).Nodup ∧ ∀ x k, (S.passed g).lookup x = some k → S.start.shared.lookup x = some k

/-- A method can read the struct of the variable `x` through a pointer: `x` points to it, or it
is a variable of the function that holds it. -/
def Sigs.Readable (S : Sigs) (Γ : String → Option Kind) (x T : String) (fs : List (String × Kind)) : Prop :=
  (∃ ac, Γ x = some (.point T fs ac)) ∨ Γ x = some (.strct T fs) ∧ S.start.shared.lookup x = none

/-- Reading the operand of `e` cannot panic: `e` is not an element or a field, which could be
one of an element. -/
def settled : Expr → Bool
  | .ident .. | .lit .. | .call .. | .composite .. | .sliceExpr .. | .unary .. | .binary .. => true
  | _ => false

/-- `e` is a name. -/
def isName : Expr → Bool
  | .ident .. => true
  | _ => false

/-- `Keyed fs es elts`: the elements `elts` of a struct literal are `f: e` for the
names `fs` and the expressions `es`. -/
inductive Keyed : List String → List Expr → List Expr → Prop where
  | nil : Keyed [] [] []
  | cons {s s' : Span} {f : String} {e : Expr} {fs : List String} {es elts : List Expr} :
    Keyed fs es elts → Keyed (f :: fs) (e :: es) (.keyValue s (.ident s' f) e :: elts)

theorem Kind.copies.ne_nil {k : Kind} (h : k.copies) : k ≠ .nil := by
  rintro rfl
  cases h

/-- A variable of the kind `s` holds a slice of elements of the kind `k`. -/
def Kind.Elems (s k : Kind) : Prop := s = .slice k ∨ s = .owned k ∨ ∃ r, s = .held k r

/-- The code can call `len` on a value of the kind `s`, a string or a slice. -/
def Kind.Sized (S : Sigs) (s : Kind) : Prop := s = .str ∧ S.strLen = true ∨ ∃ k, s.Elems k

theorem Kind.Elems.ne_nil {s k : Kind} (h : s.Elems k) : s ≠ .nil := by
  rcases h with rfl | rfl | ⟨_, rfl⟩ <;> simp

theorem Kind.Sized.ne_nil {s : Kind} (h : s.Sized S) : s ≠ .nil := by
  rcases h with ⟨rfl, _⟩ | ⟨_, h⟩
  · simp
  · exact h.ne_nil

theorem Kind.Sized.ne_int {s : Kind} (h : s.Sized S) : s ≠ .int := by
  rintro rfl
  simp [Kind.Sized, Kind.Elems] at h

theorem Has.elems {s k : Kind} {v : Eval.Val} {w : Memory.Val} {t : Ty} (h : Has p O m s v w t)
    (hs : s.Elems k) : ∃ vs ws r u, v = .slice vs ∧ w = .slice r ∧ under p t = some (.slice u) ∧
      HoldsElem p k u ∧ Backing m r ws ∧ InRange vs.length ∧ HasElems p O m k u vs ws := by
  rcases hs with rfl | rfl | ⟨_, rfl⟩
  · cases h with | slice h1 h2 h3 h4 h5 => exact ⟨_, _, _, _, rfl, rfl, h1, h2, h3, h4, h5⟩
  · cases h with | owned h1 h2 h3 h4 h5 => exact ⟨_, _, _, _, rfl, rfl, h1, h2, h3, h4, h5⟩
  · cases h with | held h1 h2 h3 h4 h5 => exact ⟨_, _, _, _, rfl, rfl, h1, h2, h3, h4, h5⟩

/-- The number of elements of a slice literal whose elements are at the positions `ps`, which
grow from `n`. -/
def literalLen : Nat → List Nat → Nat
  | n, [] => n
  | _, i :: ps => literalLen (i + 1) ps

/-- `e` is an untyped integer constant with the value `i`. -/
inductive Const (S : Sigs) (Γ : String → Option Kind) : Expr → Int → Prop where
  | lit {s : Span} {raw : String} {i : Int} : intLit? raw = some i → InRange i → Const S Γ (.lit s .int raw) i
  | name {s : Span} {x : String} {i : Int} : S.ints x = some i → Γ x = none → Const S Γ (.ident s x) i
  | paren {s : Span} {e : Expr} {i : Int} : Const S Γ e i → Const S Γ (.paren s e) i
  | neg {s : Span} {e : Expr} {i : Int} : Const S Γ e i → InRange (-i) → Const S Γ (.unary s "-" e) (-i)

/-- `e` is a byte, or a constant with the value of one. Go refuses a comparison of a byte with
another constant. -/
def Bytes (S : Sigs) (Γ : String → Option Kind) (e : Expr) (k : Kind) : Prop :=
  k = .byte ∨ k = .const ∧ ∃ i, Const S Γ e i ∧ 0 ≤ i ∧ i < 256

/-- `Basic S Γ e k`: the expression `e` is basic and has a value of the kind `k`,
where `Γ` gives the kind of each variable and `S` the functions and constants. An operator on
two integer constants is left out (`opKind`). -/
inductive Basic (S : Sigs) (Γ : String → Option Kind) : Expr → Kind → Prop where
  | var {s : Span} {x : String} {k : Kind} : Γ x = some k → k.copies →
    Basic S Γ (.ident s x) k
  | name {s : Span} {x : String} {k : Kind} : S.names x = some k → Γ x = none →
    Basic S Γ (.ident s x) k
  /-- `e.f` for a struct `e`. -/
  | field {s : Span} {e : Expr} {f T : String} {ks : List (String × Kind)} {k : Kind} :
    Basic S Γ e (.strct T ks) → ks.lookup f = some k → Basic S Γ (.selector s e f) k
  /-- `x.f` for a variable `x` that points to its struct. -/
  | pointField {s s' : Span} {x f T : String} {ks : List (String × Kind)} {ac : Access} {k : Kind} :
    Γ x = some (.point T ks ac) → ks.lookup f = some k → Basic S Γ (.selector s (.ident s' x) f) k
  /-- `x[i]` for a slice variable `x`. -/
  | index {s s' : Span} {x : String} {i : Expr} {kx k ki : Kind} :
    Γ x = some kx → kx.Elems k → Takes .int ki → Basic S Γ i ki →
      Basic S Γ (.index s (.ident s' x) i) k
  /-- `e[i]` for a slice `e`. -/
  | indexOf {s : Span} {e i : Expr} {k ki : Kind} :
    Basic S Γ e (.slice k) → Takes .int ki → Basic S Γ i ki → Basic S Γ (.index s e i) k
  /-- `x[a:][i]` for a slice variable `x`. It does not keep the slice `x[a:]`. -/
  | indexFrom {s s' s'' : Span} {x : String} {a i : Expr} {kx k ka ki : Kind} :
    Γ x = some kx → kx.Elems k → Takes .int ka → Basic S Γ a ka → Takes .int ki → Basic S Γ i ki →
      Basic S Γ (.index s (.sliceExpr s' (.ident s'' x) (some a) none) i) k
  /-- `x[:][i]` for a slice variable `x`. -/
  | indexAll {s s' s'' : Span} {x : String} {i : Expr} {kx k ki : Kind} :
    Γ x = some kx → kx.Elems k → Takes .int ki → Basic S Γ i ki →
      Basic S Γ (.index s (.sliceExpr s' (.ident s'' x) none none) i) k
  /-- `e[i:]` for a slice `e`. -/
  | sliceFrom {s : Span} {e i : Expr} {k ki : Kind} :
    Basic S Γ e (.slice k) → Takes .int ki → Basic S Γ i ki →
      Basic S Γ (.sliceExpr s e (some i) none) (.slice k)
  /-- `e[:]` for a slice `e`. -/
  | sliceAll {s : Span} {e : Expr} {k : Kind} :
    Basic S Γ e (.slice k) → Basic S Γ (.sliceExpr s e none none) (.slice k)
  /-- `len(x)` for a string or slice variable `x`. -/
  | len {s s' s'' : Span} {x : String} {kx : Kind} :
    S.len = true → Γ "len" = none → Γ x = some kx → kx.Sized S →
      Basic S Γ (.call s (.ident s' "len") [.ident s'' x] false) .int
  /-- `len(e)` for a string or slice `e` that is not a variable. -/
  | lenOf {s s' : Span} {e : Expr} {k : Kind} :
    S.len = true → Γ "len" = none → isName e = false → Basic S Γ e k → k.Sized S →
      Basic S Γ (.call s (.ident s' "len") [e] false) .int
  /-- `T(e)` for a type `T` of integers, strings or booleans. -/
  | convert {s s' : Span} {T : String} {e : Expr} {k k' : Kind} :
    S.convs T = some k → Γ T = none → Basic S Γ e k' → Takes k k' ∨ k = .int ∧ k' = .byte →
      Basic S Γ (.call s (.ident s' T) [e] false) k
  /-- `[]T{e, …}`, without keys. -/
  | slice {s s' : Span} {te : Expr} {es : List Expr} {k : Kind} {ks' : List Kind} :
    S.elems te = some k → InRange es.length → ks'.length = es.length →
      (∀ i (h : i < es.length) (h' : i < ks'.length), Basic S Γ es[i] ks'[i]) →
      (∀ i (h' : i < ks'.length), Takes k ks'[i]) →
      Basic S Γ (.composite s (some (.sliceType s' te)) es) (.slice k)
  /-- `[]T{i: e, …}`, with a key for at least one element. -/
  | sliceKeyed {s s' : Span} {te : Expr} {es : List Expr} {ps : List Nat} {k : Kind} {ks' : List Kind} :
    S.elems te = some k → es.any Eval.isKeyed = true → Eval.slicePositions 0 es = some ps →
      InRange (literalLen 0 ps) → ks'.length = es.length →
      (∀ i (h : i < es.length) (h' : i < ks'.length), Basic S Γ (Eval.elemValue es[i]) ks'[i]) →
      (∀ i (h' : i < ks'.length), Takes k ks'[i]) →
      Basic S Γ (.composite s (some (.sliceType s' te)) es) (.slice k)
  /-- `make([]T, n)` and `make([]T, n, c)`. -/
  | make {s s' s'' : Span} {te : Expr} {sizes : List Expr} {k : Kind} {ks ks' : List Kind} :
    S.make = true → Γ "make" = none → S.elems te = some k → ks = [.int] ∨ ks = [.int, .int] →
      sizes.length = ks.length → ks'.length = ks.length →
      (∀ i (h : i < sizes.length) (h' : i < ks'.length), Basic S Γ sizes[i] ks'[i]) →
      (∀ i (h : i < ks.length) (h' : i < ks'.length), Takes ks[i] ks'[i]) →
      Basic S Γ (.call s (.ident s' "make") (.sliceType s'' te :: sizes) false) (.slice k)
  | paren {s : Span} {e : Expr} {k : Kind} : Basic S Γ e k → Basic S Γ (.paren s e) k
  | int {s : Span} {raw : String} {i : Int} :
    intLit? raw = some i → InRange i → Basic S Γ (.lit s .int raw) .const
  | str {s : Span} {raw a : String} :
    stringLit? raw = some a → Basic S Γ (.lit s .string raw) .str
  | binary {s : Span} {op : String} {o : BinOp} {l r : Expr} {k₁ k₂ k : Kind} :
    BinOp.ofString? op = some o → opKind o k₁ k₂ = some k → Basic S Γ l k₁ → Basic S Γ r k₂ →
      Basic S Γ (.binary s op l r) k
  /-- `l == r` and `l != r` for structs of one type. No field has the name `_`, because
  `Spec/Eval.lean` would compare it. -/
  | equal {s : Span} {op T : String} {l r : Expr} {ks : List (String × Kind)} :
    op = "==" ∨ op = "!=" → "_" ∉ ks.map (·.1) → Basic S Γ l (.strct T ks) → Basic S Γ r (.strct T ks) →
      Basic S Γ (.binary s op l r) .bool
  /-- `e[i]` for a string `e`. -/
  | byteAt {s : Span} {e i : Expr} {ki : Kind} :
    Basic S Γ e .str → Takes .int ki → Basic S Γ i ki → Basic S Γ (.index s e i) .byte
  /-- A comparison of a byte with a byte or a constant. -/
  | compareByte {s : Span} {op : String} {o : BinOp} {l r : Expr} {k₁ k₂ : Kind} :
    BinOp.ofString? op = some o → opKind o .int .int = some .bool → Basic S Γ l k₁ → Basic S Γ r k₂ →
      Bytes S Γ l k₁ → Bytes S Γ r k₂ → k₁ = .byte ∨ k₂ = .byte →
      Basic S Γ (.binary s op l r) .bool
  | and {s : Span} {l r : Expr} : Basic S Γ l .bool → Basic S Γ r .bool →
    Basic S Γ (.binary s "&&" l r) .bool
  | or {s : Span} {l r : Expr} : Basic S Γ l .bool → Basic S Γ r .bool →
    Basic S Γ (.binary s "||" l r) .bool
  | not {s : Span} {e : Expr} : Basic S Γ e .bool → Basic S Γ (.unary s "!" e) .bool
  | neg {s : Span} {e : Expr} : Basic S Γ e .int → Basic S Γ (.unary s "-" e) .int
  /-- A negative constant, as in `-2`. -/
  | negConst {s : Span} {e : Expr} {i : Int} : Const S Γ e i → InRange (-i) → Basic S Γ (.unary s "-" e) .const
  | call {s s' : Span} {g : String} {args : List Expr} {ks ks' : List Kind} {k : Kind} :
    S.funcs g = some (ks, [k]) → S.Callable g → Γ g = none → args.length = ks.length → ks'.length = ks.length →
      (∀ i (h : i < args.length) (h' : i < ks'.length), Basic S Γ args[i] ks'[i]) →
      (∀ i (h : i < ks.length) (h' : i < ks'.length), Takes ks[i] ks'[i]) →
      Basic S Γ (.call s (.ident s' g) args false) k
  /-- `x.g(e, …)` for a struct `x`. -/
  | method {s s' : Span} {x : Expr} {T g : String} {fs : List (String × Kind)} {args : List Expr}
      {ks ks' : List Kind} {k : Kind} :
    S.methods T g = some (.strct T fs :: ks, [k]) → S.Callable (Eval.methodName T g) → Eval.pkgName x = false →
      Basic S Γ x (.strct T fs) → args.length = ks.length → ks'.length = ks.length →
      (∀ i (h : i < args.length) (h' : i < ks'.length), Basic S Γ args[i] ks'[i]) →
      (∀ i (h : i < ks.length) (h' : i < ks'.length), Takes ks[i] ks'[i]) →
      Basic S Γ (.call s (.selector s' x g) args false) k
  /-- `x.g(…)` for a method that reads the struct of `x` through a pointer. -/
  | reader {s s' s'' : Span} {x T g : String} {fs : List (String × Kind)} {args : List Expr}
      {ks ks' : List Kind} {k : Kind} :
    S.readers T g = some (fs, ks, [k]) → S.Callable (Eval.methodName T g) → S.Readable Γ x T fs →
      args.length = ks.length → ks'.length = ks.length →
      (∀ i (h : i < args.length) (h' : i < ks'.length), Basic S Γ args[i] ks'[i]) →
      (∀ i (h : i < ks.length) (h' : i < ks'.length), Takes ks[i] ks'[i]) →
      Basic S Γ (.call s (.selector s' (.ident s'' x) g) args false) k
  /-- `errors.New(e)`. -/
  | errorsNew {s s' s'' : Span} {e : Expr} :
    "errors" ∈ S.imports → Γ "errors" = none → Basic S Γ e .str →
      Basic S Γ (.call s (.selector s' (.ident s'' "errors") "New") [e] false) .err
  /-- `fmt.Errorf("%w…", e)`. -/
  | errorf {s s' s'' : Span} {format e : Expr} {k : Kind} :
    "fmt" ∈ S.imports → Γ "fmt" = none → Eval.errorfFormat format → Basic S Γ format .str →
      Basic S Γ e k → Takes .err k →
      Basic S Γ (.call s (.selector s' (.ident s'' "fmt") "Errorf") [format, e] false) .err
  /-- `T{f: e, …}`, which names each field at most once. -/
  | keyed {s s' : Span} {T : String} {ks : List (String × Kind)} {fs : List String}
      {es elts : List Expr} {ks' : List Kind} :
    S.structs T = some ks → Keyed fs es elts → fs.Nodup → es.length = fs.length →
      ks'.length = fs.length →
      (∀ i (h : i < es.length) (h' : i < ks'.length), Basic S Γ es[i] ks'[i]) →
      (∀ i (h : i < fs.length) (h' : i < ks'.length),
        ∃ k, ks.lookup fs[i] = some k ∧ Takes k ks'[i]) →
      Basic S Γ (.composite s (some (.ident s' T)) elts) (.strct T ks)
  /-- `T{e, …}`, with a value for each field. -/
  | listed {s s' : Span} {T : String} {ks : List (String × Kind)} {es : List Expr}
      {ks' : List Kind} :
    S.structs T = some ks → es ≠ [] → es.length = ks.length → ks'.length = ks.length →
      (∀ i (h : i < es.length) (h' : i < ks'.length), Basic S Γ es[i] ks'[i]) →
      (∀ i (h : i < ks.length) (h' : i < ks'.length), Takes ks[i].2 ks'[i]) →
      Basic S Γ (.composite s (some (.ident s' T)) es) (.strct T ks)

/-- The variables that `Γ` has are in both environments, with the same values,
and the only others are the variables of the package, in `R`. `m` is the store
that holds those of `Spec/Run.lean`, and it has the objects of the start `G`. `O` has
the arrays that belong to one variable. No
variable of the function hides one of the package that code changes. -/
def EnvAgrees (p : Program) (O : Nat → Prop) (G : Start) (Γ : String → Option Kind) (m : Store) (E : Eval.Env)
    (R : Env) : Prop :=
  (G.In m ∧ G.Fits O m) ∧ (∀ x, match Γ x with
    | some k => k ≠ .nil → x ≠ "_" ∧ ∃ v w a t, E.lookup x = some v ∧ R.find x = some (a, t) ∧
        load m { addr := a } = some w ∧ Has p O m k v w t
    | none => E.lookup x = none ∧ R.find x = p.globals.lookup x) ∧
  (∀ x k, G.shared.lookup x = some k → Γ x = some k ∧ k ≠ .nil ∧ x ≠ "" ∧ R.find x = p.globals.lookup x ∧
    ∀ r, p.globals.lookup x = some r → Holds p k r.2) ∧
  ∀ x k r, G.shared.lookup x = none → Γ x = some k → k ≠ .nil → R.find x = some r → G.store.length ≤ r.1

theorem load_prefix {m m' : Store} (h : m <+: m') {a : Nat} {w : Memory.Val}
    (hl : load m { addr := a } = some w) : load m' { addr := a } = some w := by
  obtain ⟨l, rfl⟩ := h
  unfold load at hl ⊢
  dsimp only at hl ⊢
  rcases ho : m[a]? with _ | o
  · simp [ho] at hl
  · rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp ho).1]
    exact hl

theorem load_kept {c : List Nat} {m m' : Store} (h : Kept c m m') {a : Nat} (ha : a ∉ c)
    {w : Memory.Val} (hl : load m { addr := a } = some w) : load m' { addr := a } = some w := by
  unfold load at hl ⊢
  dsimp only at hl ⊢
  rcases ho : m[a]? with _ | o
  · simp [ho] at hl
  · obtain ⟨o', ho', e, _⟩ := h a o ho
    rw [ho', e ha, ← ho]
    exact hl

theorem load_isSome {c : List Nat} {m m' : Store} (h : Kept c m m') {a : Nat}
    (hl : (load m { addr := a }).isSome) : (load m' { addr := a }).isSome := by
  unfold load at hl ⊢
  dsimp only at hl ⊢
  rcases ho : m[a]? with _ | o
  · simp [ho] at hl
  · obtain ⟨o', ho', _, hv⟩ := h a o ho
    cases o with
    | var w =>
      obtain ⟨w', rfl⟩ := hv w rfl
      simp [ho', Memory.Val.get]
    | _ => simp [ho] at hl

theorem EnvAgrees.mono {G : Start} {Γ : String → Option Kind} {m m' : Store} {E : Eval.Env} {R : Env}
    (h : EnvAgrees p O G Γ m E R) (hm : m <+: m') : EnvAgrees p O G Γ m' E R := by
  refine ⟨⟨h.1.1.grow hm, h.1.2.grow hm.length_le⟩, fun x => ?_, h.2.2⟩
  have := h.2.1 x
  split at this
  · intro hk
    obtain ⟨h1, v, w, a, t, h2, h3, h4, h5⟩ := this hk
    exact ⟨h1, v, w, a, t, h2, h3, load_prefix hm h4, h5.mono (.of_prefix hm)⟩
  · exact this

theorem eval_binary (n : Nat) (R : Env) (s : Span) {op : String} (l r : Expr)
    (h : op ≠ "&&" ∧ op ≠ "||") : eval p (n + 2) R (.binary s op l r) =
      eval p n R l >>= fun a => eval p n R r >>= fun b => binary p op a b := by
  rw [eval, operand]
  simp [h.1, h.2, Operand.read]

/-- The value of `&&` and `||` when the second operand decides it, for a first
operand of the type `t`. -/
def second (t : Ty) : TVal → M TVal
  | (.bool b, s) => pure (.bool b, match t with | .untypedBool => s | _ => t)
  | _ => stuck

theorem second_bool {b : Bool} {t s : Ty} (ht : IsBool p t ∨ t = .untypedBool)
    (hs : IsBool p s ∨ s = .untypedBool) :
    ∃ u, second t (.bool b, s) m = some (.ok (.bool b, u), m) ∧
      Has p O m .bool (.bool b) (.bool b) u := by
  refine ⟨_, rfl, ?_⟩
  split
  · exact .bool hs
  · exact .bool ht

theorem eval_logic (n : Nat) (R : Env) (s : Span) {op : String} (l r : Expr)
    (h : op = "&&" ∨ op = "||") : eval p (n + 2) R (.binary s op l r) =
      eval p n R l >>= fun a => match a with
        | (.bool a, t) => if a == (op == "||") then pure (.bool a, t) else
          eval p n R r >>= second t
        | _ => stuck := by
  have h : (op == "&&" || op == "||") = true := by rcases h with rfl | rfl <;> rfl
  rw [eval, operand]
  simp only [h, if_true, bind_assoc]
  refine congrArg _ (funext fun a => ?_)
  obtain ⟨a, t⟩ := a
  cases a <;> try rfl
  dsimp only
  split
  · rfl
  · simp only [pure_bind, bind_assoc]
    refine congrArg _ (funext fun b => ?_)
    obtain ⟨b, s⟩ := b
    cases b <;> cases t <;> rfl

theorem mem_of_lookup {β : Type} {R : List (String × β)} {x : String} {q : β}
    (h : R.lookup x = some q) : (x, q) ∈ R := by
  induction R with
  | nil => cases h
  | cons r R ih =>
    obtain ⟨y, q'⟩ := r
    simp only [List.lookup_cons] at h
    by_cases e : x = y
    · subst e
      simp only [beq_self_eq_true, Option.some.injEq] at h
      exact h ▸ List.mem_cons_self
    · simp only [beq_eq_false_iff_ne.mpr e] at h
      exact List.mem_cons_of_mem _ (ih h)

theorem callFunc_eq (q : Eval.Program) (f : Nat) (E : Eval.Env) (g : String) (args : List Expr)
    {ss : List Eval.Val} (h : Eval.evalIdents q E (Eval.stateNames q g) = some (.ok ss)) :
    Eval.callFunc q f E g args = (Eval.evalList q f E args).andThen fun vs =>
      applyFunc q f g (ss ++ vs) := by
  cases f <;> rw [Eval.callFunc, Eval.inOrder_toProgram, h] <;> rfl

theorem lookup_mem {β : Type} : ∀ {E : List (String × β)} {r : String × β}, (E.map (·.1)).Nodup →
    r ∈ E → E.lookup r.1 = some r.2
  | (y, u) :: E, r, hd, hr => by
    simp only [List.map_cons, List.nodup_cons] at hd
    rcases List.mem_cons.mp hr with rfl | hr'
    · simp
    · have : r.1 ≠ y := fun e => hd.1 (e ▸ List.mem_map_of_mem hr')
      simp [List.lookup_cons, beq_eq_false_iff_ne.mpr this, lookup_mem hd.2 hr']

/-- An ordinary identifier may return a value only if every part is readable.
A future map value will have no constructor here. That excludes a map even
inside a struct, slice or tuple, because a copy would share the entries. -/
inductive Readable : Eval.Val → Prop where
  | int {i : Int} : Readable (.int i)
  | bool {b : Bool} : Readable (.bool b)
  | str {s : String} : Readable (.str s)
  | strct {fs : List (String × Eval.Val)} : (∀ f ∈ fs, Readable f.2) → Readable (.strct fs)
  | pair {v w : Eval.Val} : Readable v → Readable w → Readable (.pair v w)
  | slice {vs : List Eval.Val} : (∀ v ∈ vs, Readable v) → Readable (.slice vs)
  | err {e : error} : Readable (.err e)
  | fault {p : Option Panic} : Readable (.fault p)

theorem Readable.evalIdent {E : Eval.Env} {x : String} {v : Eval.Val}
    (h : Readable v) (q : Eval.Program) (hx : E.lookup x = some v) :
    Eval.evalIdent q E x = some (.ok v) := by
  cases h <;> rw [Eval.evalIdent, hx]

mutual

theorem Has.readable {k : Kind} {v : Eval.Val} {w : Memory.Val} {t : Ty}
    (h : Has p O m k v w t) : Readable v := by
  match h with
  | .int .. | .const .. | .byte .. => exact .int
  | .bool .. => exact .bool
  | .str .. => exact .str
  | .err | .nil => exact .err
  | .strct _ _ hf | .point _ _ _ hf _ => exact .strct hf.readable
  | .slice _ _ _ _ hs _ | .owned _ _ _ _ hs _ | .held _ _ _ _ hs _ => exact .slice hs.readable

theorem HasFields.readable {ks vs ws ts} (h : HasFields p O m ks vs ws ts) :
    ∀ r ∈ vs, Readable r.2 := by
  match h with
  | .nil => simp
  | .cons _ hv hs =>
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact hv.readable
    · exact hs.readable r hr

theorem HasElems.readable {k t vs ws} (h : HasElems p O m k t vs ws) :
    ∀ v ∈ vs, Readable v := by
  match h with
  | .nil => simp
  | .cons hv hs =>
    intro v h
    rcases List.mem_cons.mp h with rfl | h
    · exact hv.readable
    · exact hs.readable v h

end

theorem Results.readable {ks vs ws} (h : Results p O m ks vs ws) : ∀ v ∈ vs, Readable v := by
  induction h with
  | nil => simp
  | cons hv _ ih =>
    intro v h
    rcases List.mem_cons.mp h with rfl | h
    · exact hv.readable
    · exact ih v h

theorem Shared.readable {Γ E} (h : Shared p O m Γ E) : ∀ r ∈ E, Readable r.2 := by
  intro r hr
  have he := lookup_mem (E := E) (by rw [h.names]; exact h.nodup) hr
  cases hk : Γ.lookup r.1 with
  | none =>
    rw [List.lookup_eq_none_iff] at hk
    have hm : r.1 ∈ Γ.map (·.1) := h.names ▸ List.mem_map_of_mem hr
    obtain ⟨d, hd, heq⟩ := List.mem_map.mp hm
    exact False.elim (bne_iff_ne.mp (hk d hd) heq.symm)
  | some k =>
    obtain ⟨_, _, v, _, _, _, hv, _, _, hh, _⟩ := h.value hk
    cases hv.symm.trans he
    exact hh.readable

theorem evalIdents_lookup (q : Eval.Program) {E ss : Eval.Env}
    (hr : ∀ s ∈ ss, Readable s.2) (h : ∀ s ∈ ss, E.lookup s.1 = some s.2) :
    Eval.evalIdents q E (ss.map (·.1)) = some (.ok (ss.map (·.2))) := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    rw [List.map_cons, Eval.evalIdents, ih
      (fun s h' => hr s (List.mem_cons_of_mem _ h')) (fun s h' => h s (List.mem_cons_of_mem _ h'))]
    rw [(hr s List.mem_cons_self).evalIdent q (h s List.mem_cons_self)]
    rfl

/-- The values of the variables `V` of the package, which code changes. -/
theorem EnvAgrees.lookups {G : Start} {Γ : String → Option Kind} {m : Store}
    {E : Eval.Env} {R : Env} (env : EnvAgrees p O G Γ m E R) {V : List (String × Kind)}
    (hd : (V.map (·.1)).Nodup) (hc : ∀ x k, V.lookup x = some k → G.shared.lookup x = some k) :
    ∃ ss : Eval.Env, (∀ s ∈ ss, E.lookup s.1 = some s.2) ∧ ∀ {m'}, m <+: m' → Shared p O m' V ss := by
  have key : ∀ V : List (String × Kind), (V.map (·.1)).Nodup →
      (∀ x k, V.lookup x = some k → G.shared.lookup x = some k) →
      ∃ ss : Eval.Env, ss.map (·.1) = V.map (·.1) ∧ (∀ s ∈ ss, E.lookup s.1 = some s.2) ∧
        ∀ x, (V.lookup x).isSome → ss.lookup x = E.lookup x := by
    intro V
    induction V with
    | nil => exact fun _ _ => ⟨[], rfl, by simp, by simp⟩
    | cons d V ih =>
      obtain ⟨y, k⟩ := d
      intro hd hc
      simp only [List.map_cons, List.nodup_cons] at hd
      obtain ⟨ss, h1, h2, h3⟩ := ih hd.2 fun x k' hx => hc x k' (by
        have : x ≠ y := by
          rintro rfl
          exact hd.1 (List.mem_map.mpr ⟨_, mem_of_lookup hx, rfl⟩)
        simpa [List.lookup_cons, beq_eq_false_iff_ne.mpr this] using hx)
      have hy := env.2.2.1 y k (hc y k (by simp))
      have hv := env.2.1 y
      rw [hy.1] at hv
      obtain ⟨_, v, _, _, _, hv, _⟩ := hv hy.2.1
      refine ⟨(y, v) :: ss, by simp [h1], ?_, fun x hx => ?_⟩
      · intro s hs
        rcases List.mem_cons.mp hs with rfl | hs
        · exact hv
        · exact h2 s hs
      · by_cases e : x = y
        · subst e; simp [hv]
        · simp only [List.lookup_cons, beq_eq_false_iff_ne.mpr e] at hx ⊢
          exact h3 x hx
  obtain ⟨ss, h1, h2, h3⟩ := key _ hd hc
  refine ⟨ss, h2, fun hm => ⟨h1, hd, fun {x k} hx => ?_⟩⟩
  obtain ⟨hy, hkn, hne, hR, ht⟩ := env.2.2.1 x k (hc x k hx)
  have hv := env.2.1 x
  rw [hy] at hv
  obtain ⟨h0, v, w, a, t, hv, hr, hl, hh⟩ := hv hkn
  rw [hR] at hr
  exact ⟨h0, hne, v, w, a, t, by rw [h3 x (by simp [hx]), hv], hr, load_prefix hm hl,
    hh.mono (.of_prefix hm), ht _ hr⟩

theorem EnvAgrees.state {G : Start} (q : Eval.Program) {Γ : String → Option Kind} {m : Store}
    {E : Eval.Env} {R : Env} (env : EnvAgrees p O G Γ m E R) {V : List (String × Kind)}
    (hd : (V.map (·.1)).Nodup) (hc : ∀ x k, V.lookup x = some k → G.shared.lookup x = some k) :
    ∃ ss, Eval.evalIdents q E (V.map (·.1)) = some (.ok (ss.map (·.2))) ∧
      ∀ {m'}, m <+: m' → Shared p O m' V ss := by
  obtain ⟨ss, h1, h2⟩ := env.lookups hd hc
  have hs := h2 (List.prefix_refl m)
  exact ⟨ss, by rw [← hs.names]; exact evalIdents_lookup q hs.readable h1, h2⟩

/-- The values that a call of `g` passes before its arguments. -/
theorem EnvAgrees.passed {q : Eval.Program} {S : Sigs} {Γ : String → Option Kind} {m : Store}
    {E : Eval.Env} {R : Env} (env : EnvAgrees p O S.start Γ m E R) {g : String} (hc : S.Callable g)
    (hs : Eval.stateNames q g = (S.passed g).map (·.1)) :
    ∃ ss, Eval.evalIdents q E (Eval.stateNames q g) = some (.ok (ss.map (·.2))) ∧
      ∀ {m'}, m <+: m' → Shared p O m' (S.passed g) ss := by
  obtain ⟨hd, hc⟩ := hc
  rw [hs]
  refine env.state q ?_ hc
  unfold Sigs.passed
  split
  · exact hd
  · simp

/-- The values of `es`, and then those of variables. -/
theorem evalList_state (q : Eval.Program) (f : Nat) (E : Eval.Env) (s : Span) {xs : List String}
    {ws : List Eval.Val} (h : Eval.evalIdents q E xs = some (.ok ws)) :
    ∀ es : List Expr, Eval.evalList q f E (es ++ xs.map (.ident s)) =
      (Eval.evalList q f E es).andThen fun vs => some (.ok (vs ++ ws))
  | [] => by
    rw [List.nil_append, show Eval.evalList q f E [] = some (.ok []) by rw [Eval.evalList]]
    show _ = (some (.ok ws) : Core.Res Eval.Val (List Eval.Val))
    rw [← h]
    clear h
    induction xs with
    | nil => rw [List.map_nil, Eval.evalList, Eval.evalIdents]
    | cons x xs ih =>
      rw [List.map_cons, Eval.evalList_cons, Eval.evalIdents, ih, Eval.eval, Eval.inOrder_toProgram]
  | e :: es => by
    rw [List.cons_append, Eval.evalList_cons, Eval.evalList_cons, evalList_state q f E s h es]
    rcases Eval.eval q f E e with _ | _ | v
    · rfl
    · rfl
    · rcases Eval.evalList q f E es with _ | _ | vs <;> rfl

theorem eval_call (n : Nat) (R : Env) (s s' : Span) {g : String} (args : List Expr) {fn : Func}
    (hR : R.find g = none) (hg : p.funcs.lookup g = some fn) :
    eval p (n + 3) R (.call s (.ident s' g) args false) =
      evalMulti p n R args >>= fun ws => invokeOne p n fn ws := by
  rw [eval, operand, call]
  simp only [stripParens, hR, hg, Option.isSome_none, Bool.false_eq_true, if_false, invokeOne,
    bind_assoc, pure_bind]
  refine congrArg _ (funext fun ws => congrArg _ (funext fun r => ?_))
  rcases r with _ | ⟨_, _ | _⟩ <;> rfl

theorem eval_error (n : Nat) (R : Env) (s s' s'' : Span) {x g : String} (args : List Expr)
    {fn : Eval.PkgFn} (h : errorCall p R (.ident s'' x) g args = some fn) :
    eval p (n + 3) R (.call s (.selector s' (.ident s'' x) g) args false) =
      evalMulti p n R args >>= fun ws => ofOption (makeError p fn ws) >>= fun e =>
        pure (e, .error) := by
  rw [eval, operand, call]
  simp only [stripParens, h, bind_assoc, pure_bind]
  rfl

theorem eval_paren (n : Nat) (R : Env) (s : Span) (e : Expr) :
    eval p (n + 2) R (.paren s e) = eval p (n + 1) R e := by
  simp only [eval, operand]

/-- The value of an expression is the one value on the right of an assignment,
also when the expression is a call. -/
theorem multi_of_eval (R : Env) : ∀ (e : Expr) (n : Nat) (m : Store) (r : Except Panic TVal × Store),
    eval p n R e m = some r → ∃ n', evalMulti p n' R [e] m = some (r.1.map ([·]), r.2)
  | .paren s e, n, m, r, h => by
    match n with
    | 0 => cases h
    | 1 => cases h
    | n + 2 =>
      rw [eval_paren] at h
      obtain ⟨n', h'⟩ := multi_of_eval R e _ m r h
      refine ⟨n', ?_⟩
      cases n' with
      | zero => cases h'
      | succ n' =>
        rw [evalMulti] at h' ⊢
        exact h'
  | .call s g args dots, n, m, r, h => by
    match n with
    | 0 => cases h
    | 1 => cases h
    | n + 2 =>
      rw [eval, operand] at h
      refine ⟨n + 1, ?_⟩
      rw [evalMulti]
      simp only [stripParens]
      rw [bind_apply, bind_apply] at h
      rcases hc : call p n R (.call s g args dots) m with _ | ⟨e | vs, m'⟩ <;> rw [hc] at h
      · cases h
      · simp only [Option.some.injEq] at h
        subst h
        rfl
      · rcases vs with _ | ⟨⟨v, t⟩, _ | _⟩
        · cases h
        · simp only [pure_apply, Operand.read, Option.some.injEq] at h
          subst h
          rfl
        · cases h
  | .ident .., n, m, r, h | .lit .., n, m, r, h | .composite .., n, m, r, h
  | .keyValue .., n, m, r, h | .selector .., n, m, r, h | .index .., n, m, r, h
  | .sliceExpr .., n, m, r, h | .star .., n, m, r, h | .unary .., n, m, r, h
  | .binary .., n, m, r, h | .sliceType .., n, m, r, h | .arrayType .., n, m, r, h
  | .mapType .., n, m, r, h | .structType .., n, m, r, h | .interfaceType .., n, m, r, h
  | .funcType .., n, m, r, h | .ellipsis .., n, m, r, h | .typeAssert .., n, m, r, h
  | .funcLit .., n, m, r, h => by
    refine ⟨n + 1, ?_⟩
    rw [evalMulti]
    simp only [stripParens, bind_apply, h]
    obtain ⟨_ | _, _⟩ := r <;> rfl

theorem multi_of_list {R : Env} : ∀ {args : List Expr} {n : Nat} {m : Store}
    {r : Except Panic (List TVal) × Store}, evalList p n R args m = some r →
      ∃ n', evalMulti p n' R args m = some r
  | [], n, _, _, h => ⟨n + 1, by rw [evalMulti]; exact h; simp⟩
  | _ :: _ :: _, n, _, _, h => ⟨n + 1, by rw [evalMulti]; exact h; simp⟩
  | [e], n, m, r, h => by
    cases n with
    | zero => cases h
    | succ n =>
      rw [evalList, bind_apply] at h
      rcases he : eval p n R e m with _ | ⟨x | v, m'⟩ <;> rw [he] at h
      · cases h
      · obtain ⟨n', h'⟩ := multi_of_eval R e n m _ he
        exact ⟨n', h'.trans h⟩
      · obtain ⟨n', h'⟩ := multi_of_eval R e n m _ he
        cases n with
        | zero => cases he
        | succ n => exact ⟨n', h'.trans (by rw [← h, evalList]; rfl)⟩

theorem Results.mono {m m' : Store} (hm : Arrays O m m') {ks : List Kind} {vs : List Eval.Val}
    {ws : List TVal} (h : Results p O m ks vs ws) : Results p O m' ks vs ws := by
  induction h with
  | nil => exact .nil
  | cons hv _ ih => exact .cons (hv.mono hm) ih

/-- Variables of the kinds `ks` take values of the kinds `ks'`. -/
theorem Results.take : ∀ {ks ks' : List Kind} {vs : List Eval.Val} {ws : List TVal},
    Results p O m ks' vs ws → ks'.length = ks.length →
      (∀ i (h : i < ks.length) (h' : i < ks'.length), Takes ks[i] ks'[i]) → Vals p O m ks vs ws
  | [], _, _, _, .nil, _, _ => .nil
  | _ :: _, _, _, _, .nil, hl, _ => by simp at hl
  | [], _, _, _, .cons _ _, hl, _ => by simp at hl
  | _ :: _, _, _, _, .cons hv h, hl, ht => .cons (ht 0 (by simp) (by simp)) hv
      (h.take (by simpa using hl) fun i h h' => ht (i + 1) (by simpa using h) (by simpa using h'))

theorem Runs.imp {α β : Type} {P Q : Store → α → β → Prop} {x : Core.Res Eval.Val α} {y : M β}
    (h : Runs P m x y) (hq : ∀ m a b, P m a b → Q m a b) : Runs Q m x y := by
  rcases x with _ | e | a
  · trivial
  · exact h
  · obtain ⟨b, m', h, hp, hm⟩ := h
    exact ⟨b, m', h, hq _ _ _ hp, hm⟩

/-- A list of expressions. -/
theorem list_agrees {q : Eval.Program} {G : Start} {Γ : String → Option Kind} {f : Nat} {E : Eval.Env}
    {R : Env} : ∀ {args : List Expr} {ks : List Kind} {m : Store}, EnvAgrees p O G Γ m E R →
      args.length = ks.length →
      (∀ i (h : i < args.length) (h' : i < ks.length), ∀ {m : Store}, EnvAgrees p O G Γ m E R →
        ∃ n, Evals p O ks[i] m (Eval.eval q f E args[i]) (eval p n R args[i])) →
      ∃ n, Runs (fun m => Results p O m ks) m (Eval.evalList q f E args) (evalList p n R args)
  | [], [], m, _, _, _ => ⟨1, by
      rw [Eval.evalList, evalList]
      exact ⟨[], m, rfl, .nil, List.prefix_refl _⟩⟩
  | e :: es, k :: ks, m, env, h1, ih => by
    rw [Eval.evalList_cons]
    refine Runs.shift (y := fun n => eval p n R e >>= fun v => evalList p n R es >>= fun vs =>
      pure (v :: vs)) ?_ 1 fun n => by rw [evalList]
    refine Runs.bind (ih 0 (by simp) (by simp) env) (eval_mono R e)
      (fun _ _ _ le => .bind (Le.of_succ (fun n => (grows p n).evalList R es) le) fun _ =>
        .refl _) fun v w m' hm hv => ?_
    refine Runs.bind (list_agrees (ks := ks) (env.mono hm) (by simpa using h1)
      (fun i h h' => ih (i + 1) (by simpa using h) (by simpa using h')))
      (Le.of_succ fun n => (grows p n).evalList R es) (fun _ _ _ _ => .refl _)
      fun vs ws m₂ hm₂ hvs => ⟨0, w :: ws, m₂, rfl, ?_, List.prefix_refl _⟩
    exact .cons (hv.mono (.of_prefix hm₂)) hvs

/-- The arguments of a call. -/
theorem args_agree {q : Eval.Program} {G : Start} {Γ : String → Option Kind} {f : Nat} {E : Eval.Env}
    {R : Env} {args : List Expr} {ks ks' : List Kind} (env : EnvAgrees p O G Γ m E R)
    (h1 : args.length = ks.length) (h2 : ks'.length = ks.length)
    (ih : ∀ i (h : i < args.length) (h' : i < ks'.length), ∀ {m : Store}, EnvAgrees p O G Γ m E R →
      ∃ n, Evals p O ks'[i] m (Eval.eval q f E args[i]) (eval p n R args[i]))
    (ht : ∀ i (h : i < ks.length) (h' : i < ks'.length), Takes ks[i] ks'[i]) :
    ∃ n, Runs (fun m => Vals p O m ks) m (Eval.evalList q f E args) (evalList p n R args) :=
  (list_agrees env (h1.trans h2.symm) ih).imp fun _ h => h.imp fun _ _ _ h => h.take h2 ht

theorem Runs.multi {α : Type} {P : Store → α → List TVal → Prop} {x : Core.Res Eval.Val α} {R : Env}
    {args : List Expr} (h : ∃ n, Runs P m x (evalList p n R args)) :
    ∃ n, Runs P m x (evalMulti p n R args) := by
  obtain ⟨n, h⟩ := h
  rcases x with _ | e | a
  · exact ⟨0, trivial⟩
  · obtain ⟨e, m', h, he⟩ := h
    obtain ⟨n', h⟩ := multi_of_list h
    exact ⟨n', e, m', h, he⟩
  · obtain ⟨b, m', h, h'⟩ := h
    obtain ⟨n', h⟩ := multi_of_list h
    exact ⟨n', b, m', h, h'⟩

/-! ### Struct literals -/

/-- The fields `vs` after the assignments of `us` to the fields `fs`. -/
def setAll (vs : List (String × Eval.Val)) : List String → List Eval.Val → List (String × Eval.Val)
  | f :: fs, u :: us => setAll (vs.map fun (g, w) => (g, if g == f then u else w)) fs us
  | _, _ => vs

theorem lookup_none {α : Type} {f : String} : ∀ {fs : List String} {us : List α}, f ∉ fs →
    (fs.zip us).lookup f = none
  | [], _, _ => by simp
  | _ :: _, [], _ => by simp
  | g :: fs, u :: us, h => by
    simp only [List.mem_cons, not_or] at h
    rw [List.zip_cons_cons, List.lookup_cons, beq_eq_false_iff_ne.mpr h.1]
    exact lookup_none h.2

/-- When no field repeats, the order of the assignments does not matter. -/
theorem setAll_eq : ∀ {fs : List String} {us : List Eval.Val} (vs : List (String × Eval.Val)),
    fs.Nodup → setAll vs fs us = vs.map fun (g, w) => (g, ((fs.zip us).lookup g).getD w)
  | [], _, vs, _ => by simp [setAll]
  | _ :: _, [], vs, _ => by simp [setAll]
  | f :: fs, u :: us, vs, h => by
    rw [List.nodup_cons] at h
    rw [setAll, setAll_eq _ h.2, List.map_map]
    refine List.map_congr_left fun ⟨g, w⟩ _ => ?_
    simp only [Function.comp, List.zip_cons_cons, List.lookup_cons]
    by_cases e : g = f
    · subst e
      simp [lookup_none h.1]
    · simp [beq_eq_false_iff_ne.mpr e]

/-- An element of a literal in `Spec/Run.lean` whose expression is basic. -/
theorem element_eq {S : Sigs} {Γ : String → Option Kind} {e : Expr} {k : Kind} (h : Basic S Γ e k)
    (n : Nat) (R : Env) (t : Ty) : element p (n + 1) R t e =
      eval p n R e >>= fun w => ofOption (assignable p t w) := by
  cases h <;> rfl

theorem literalFields_eq (n : Nat) (R : Env) (ts : List (String × Ty)) (w : Memory.Val)
    (s s' : Span) (f : String) (e : Expr) (elts : List Expr) :
    literalFields p (n + 1) R ts w (.keyValue s (.ident s' f) e :: elts) =
      (ofOption (ts.lookup f) >>= fun t => element p n R t e) >>= fun u =>
        ofOption (w.setChild (.field f) u) >>= fun w => literalFields p n R ts w elts := by
  rw [literalFields, bind_assoc]

theorem literalFields_mono (R : Env) (ts : List (String × Ty)) (w : Memory.Val)
    (elts : List Expr) : Mono (literalFields p · R ts w elts) :=
  Le.of_succ fun n => (grows p n).literalFields R ts w elts

/-- The elements of a struct literal, from left to right. -/
theorem fields_agree {q : Eval.Program} {G : Start} {S : Sigs} {Γ : String → Option Kind} {f : Nat}
    {E : Eval.Env} {R : Env} {ks : List (String × Kind)} {ts : List (String × Ty)}
    (hd : (ks.map (·.1)).Nodup) :
    ∀ {fs : List String} {es elts : List Expr}, Keyed fs es elts → ∀ {ks' : List Kind}
      {vs : List (String × Eval.Val)} {ws : List (String × Memory.Val)} {m : Store},
      EnvAgrees p O G Γ m E R → HasFields p O m ks vs ws ts → ks'.length = fs.length →
      (∀ i (h : i < es.length) (h' : i < ks'.length), Basic S Γ es[i] ks'[i]) →
      (∀ i (h : i < es.length) (h' : i < ks'.length), ∀ {m : Store}, EnvAgrees p O G Γ m E R →
        ∃ n, Evals p O ks'[i] m (Eval.eval q f E es[i]) (eval p n R es[i])) →
      (∀ i (h : i < fs.length) (h' : i < ks'.length),
        ∃ k, ks.lookup fs[i] = some k ∧ Takes k ks'[i]) →
      ∃ n, Runs (fun m us w => us.length = es.length ∧ ∃ ws', w = .strct ws' ∧
          HasFields p O m ks (setAll vs fs us) ws' ts) m
        (Eval.evalList q f E es) (literalFields p n R ts (.strct ws) elts) := by
  intro fs es elts h
  induction h with
  | nil =>
    intro ks' vs ws m _ hv _ _ _ _
    refine ⟨1, ?_⟩
    rw [Eval.evalList, literalFields]
    exact ⟨_, m, rfl, ⟨rfl, ws, rfl, by simpa [setAll] using hv⟩, List.prefix_refl _⟩
  | @cons s s' g e fs es elts _ ihk =>
    intro ks' vs ws m env hv hl hb ih ht
    match ks', hl with
    | k' :: ks', hl =>
      obtain ⟨k, hk, htk⟩ := ht 0 (by simp) (by simp)
      simp only [List.getElem_cons_zero] at hk htk
      obtain ⟨_, _, t, _, _, hT, hTs, _⟩ := hv.lookup hk
      rw [Eval.evalList_cons]
      refine Runs.shift (y := fun n => eval p n R e >>= fun w => ofOption (assignable p t w) >>=
        fun u => ofOption ((Memory.Val.strct ws).setChild (.field g) u) >>= fun w =>
          literalFields p (n + 1) R ts w elts) ?_ 2 fun n => ?_
      · refine Runs.bind (ih 0 (by simp) (by simp) env) (eval_mono R e)
          (fun _ _ _ le => .bind (.refl _) fun _ => .bind (.refl _) fun _ =>
            literalFields_mono R ts _ elts (Nat.succ_le_succ le)) fun v w m' hm hw => ?_
        have hset : ∀ t, HoldsScalar p k t → Has p O m' k v (stored w) t := fun t ht' =>
          (hw.assignable htk ht'.holds).2
        obtain ⟨ws', hws, hv'⟩ := (hv.mono (.of_prefix hm)).set hd hk hset
        obtain ⟨n, h⟩ := ihk (vs := vs.map fun (g', u) => (g', if g' == g then v else u))
          (env.mono hm) hv' (by simpa using hl)
          (fun i h h' => hb (i + 1) (by simpa using h) (by simpa using h'))
          (fun i h h' => ih (i + 1) (by simpa using h) (by simpa using h'))
          (fun i h h' => ht (i + 1) (by simpa using h) (by simpa using h'))
        refine ⟨n, ?_⟩
        simp only [(hw.assignable htk hTs.holds).1, ofOption, Memory.Val.setChild, hws,
          Option.map_some, pure_bind]
        rcases hx : Eval.evalList q f E es with _ | x | us <;> rw [hx] at h
        · trivial
        · obtain ⟨x, m₂, h, he⟩ := h
          exact ⟨x, m₂, literalFields_mono R ts _ elts (Nat.le_succ n) _ _ h, he⟩
        · obtain ⟨r, m₂, h, ⟨hlen, ws₂, rfl, h'⟩, hm₂⟩ := h
          exact ⟨_, m₂, literalFields_mono R ts _ elts (Nat.le_succ n) _ _ h,
            ⟨by simp [hlen], ws₂, rfl, by simpa [setAll] using h'⟩, hm₂⟩
      · have := element_eq (p := p) (hb 0 (by simp) (by simp)) n R t
        simp only [List.getElem_cons_zero] at this
        rw [literalFields_eq]
        simp only [hT, ofOption, pure_bind]
        rw [this, bind_assoc]
        rfl

theorem evalElems_keyed (q : Eval.Program) (f : Nat) (E : Eval.Env) {fs : List String}
    {es elts : List Expr} (h : Keyed fs es elts) :
    Eval.evalElems q f E elts = Eval.evalList q f E es := by
  induction h with
  | nil => rw [Eval.evalElems, Eval.evalList]
  | cons _ ih => rw [Eval.evalElems, Eval.evalList, ih]

theorem evalElems_listed {S : Sigs} {Γ : String → Option Kind} (q : Eval.Program) (f : Nat)
    (E : Eval.Env) : ∀ {es : List Expr}, (∀ e ∈ es, ∃ k, Basic S Γ e k) →
      Eval.evalElems q f E es = Eval.evalList q f E es ∧ ∀ e ∈ es, Eval.keyName? e = none
  | [], _ => ⟨by rw [Eval.evalElems, Eval.evalList], by simp⟩
  | e :: es, h => by
    obtain ⟨k, he⟩ := h e List.mem_cons_self
    obtain ⟨h1, h2⟩ := evalElems_listed q f E fun e h' => h e (List.mem_cons_of_mem _ h')
    refine ⟨?_, fun e' h' => ?_⟩
    · rw [Eval.evalElems, Eval.evalList, h1]
      cases he <;> simp
    · rcases List.mem_cons.mp h' with rfl | h'
      · cases he <;> rfl
      · exact h2 e' h'

/-- The zero values of the fields `ks`. -/
def zeros (ks : List (String × Kind)) : List (String × Eval.Val) :=
  ks.map fun (f, k) => (f, k.zeroScalar)

theorem keyed_names {fs : List String} {es elts : List Expr} (h : Keyed fs es elts) :
    elts.all (fun e => (Eval.keyName? e).isSome) = true ∧ elts.mapM Eval.keyName? = some fs := by
  induction h with
  | nil => exact ⟨rfl, rfl⟩
  | cons _ ih => exact ⟨by rw [List.all_cons, ih.1]; rfl, by rw [List.mapM_cons, ih.2]; rfl⟩

theorem fields_mapM {q : Eval.Program} (given : List (String × Eval.Val)) :
    ∀ {fields : List (String × Expr)} {ks : List (String × Kind)},
      fields.map (·.1) = ks.map (·.1) →
      fields.map (fun f => Eval.basicZeroOf q f.2) = ks.map (fun f => some f.2.zeroScalar) →
      fields.mapM (fun (f, t) => match given.lookup f with
        | some v => some (f, v)
        | none => (f, ·) <$> Eval.fieldZero q Eval.structDepth t) =
        some ((zeros ks).map fun (g, w) => (g, (given.lookup g).getD w))
  | [], [], _, _ => rfl
  | (f, t) :: fields, (g, k) :: ks, h1, h2 => by
    simp only [List.map_cons, List.cons.injEq] at h1 h2
    obtain ⟨rfl, h1⟩ := h1
    rw [List.mapM_cons, fields_mapM given h1 h2.2]
    cases h : given.lookup f <;> simp [zeros, h, Eval.fieldZero_basic h2.1]
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h

theorem fields_isSome : ∀ {fields : List (String × Expr)} {f : String},
    f ∈ fields.map (·.1) → (fields.lookup f).isSome
  | (g, t) :: fields, f, h => by
    simp only [List.map_cons, List.mem_cons, List.lookup_cons] at h ⊢
    by_cases e : f = g
    · simp [e]
    · simp only [beq_eq_false_iff_ne.mpr e]
      exact fields_isSome (h.resolve_left e)

theorem mem_of_kind {ks : List (String × Kind)} {f : String} {k : Kind}
    (h : ks.lookup f = some k) : f ∈ ks.map (·.1) := by
  induction ks with
  | nil => cases h
  | cons r ks ih =>
    obtain ⟨g, k'⟩ := r
    simp only [List.lookup_cons, List.map_cons, List.mem_cons] at h ⊢
    by_cases e : f = g
    · exact .inl e
    · simp only [beq_eq_false_iff_ne.mpr e] at h
      exact .inr (ih h)

theorem structLit_keyed {q : Eval.Program} {fields : List (String × Expr)}
    {ks : List (String × Kind)} (h1 : fields.map (·.1) = ks.map (·.1))
    (h2 : fields.map (fun f => Eval.basicZeroOf q f.2) = ks.map (fun f => some f.2.zeroScalar))
    {fs : List String} {es elts : List Expr} (h : Keyed fs es elts) (hd : fs.Nodup)
    (hf : ∀ f ∈ fs, f ∈ ks.map (·.1)) (us : List Eval.Val) :
    Eval.structLit q fields elts us = some (.strct (setAll (zeros ks) fs us)) := by
  obtain ⟨ha, hn⟩ := keyed_names h
  have hall : fs.all (fun f => (fields.lookup f).isSome) = true := by
    rw [List.all_eq_true]
    exact fun f h => fields_isSome (h1 ▸ hf f h)
  unfold Eval.structLit
  rw [if_pos ha, setAll_eq _ hd]
  have := fields_mapM (fs.zip us) h1 h2
  simp only [hn, Option.bind_eq_bind, Option.bind_some, hd, hall, decide_true, Bool.and_self,
    if_true, Option.pure_def]
  exact congrArg (fun o => Option.bind o fun l => some (Eval.Val.strct l)) this

theorem zip_lookup : ∀ {ks : List (String × Kind)} {us : List Eval.Val},
    (ks.map (·.1)).Nodup → us.length = ks.length →
      (zeros ks).map (fun (g, w) => (g, (((ks.map (·.1)).zip us).lookup g).getD w)) =
        (ks.map (·.1)).zip us
  | [], us, _, _ => by simp [zeros]
  | (f, k) :: ks, u :: us, hd, hl => by
    simp only [List.map_cons, List.nodup_cons] at hd
    have ih := zip_lookup (us := us) hd.2 (by simpa using hl)
    simp only [zeros, List.map_cons, List.map_map, List.zip_cons_cons, List.lookup_cons,
      beq_self_eq_true, Option.getD_some] at ih ⊢
    rw [← ih]
    refine congrArg _ (List.map_congr_left fun ⟨g, w⟩ hg => ?_)
    have : g ≠ f := fun e => hd.1 (e ▸ List.mem_map_of_mem (f := (·.1)) hg)
    simp [Function.comp, beq_eq_false_iff_ne.mpr this, ih]
  | _ :: _, [], _, hl => by simp at hl

theorem structLit_listed {q : Eval.Program} {fields : List (String × Expr)}
    {ks : List (String × Kind)} (h1 : fields.map (·.1) = ks.map (·.1))
    (hd : (ks.map (·.1)).Nodup) {es : List Expr} (hne : es ≠ [])
    (hk : ∀ e ∈ es, Eval.keyName? e = none) {us : List Eval.Val} (hl : us.length = ks.length) :
    Eval.structLit q fields es us = some (.strct (setAll (zeros ks) (ks.map (·.1)) us)) := by
  have hlf : fields.length = ks.length := by simpa using congrArg List.length h1
  have ha : es.all (fun e => (Eval.keyName? e).isSome) = false := by
    cases es with
    | nil => exact absurd rfl hne
    | cons e es => simp [hk e List.mem_cons_self]
  have hany : es.any (fun e => (Eval.keyName? e).isSome) = false := by
    rw [List.any_eq_false]
    intro e he
    simp [hk e he]
  unfold Eval.structLit
  rw [setAll_eq _ hd, zip_lookup hd hl]
  simp [ha, hany, hl, hlf, h1]

theorem eval_literal (n : Nat) (R : Env) (s : Span) {te : Expr} (elts : List Expr) {t : Ty}
    (h : typeOf p te = some t) : eval p (n + 2) R (.composite s (some te) elts) =
      literal p n R t elts >>= fun w => pure (w, t) := by
  rw [eval, operand]
  simp [h, ofOption, Operand.read]

theorem literal_keyed (n : Nat) (R : Env) {fs : List String} {es elts : List Expr}
    (h : Keyed fs es elts) {t : Ty} {ts : List (String × Ty)} {z : Memory.Val}
    (hu : under p t = some (.strct ts)) (hz : zero p t = some z) :
    literal p (n + 2) R t elts = literalFields p (n + 1) R ts z elts := by
  rw [literal]
  simp only [hu, hz, ofOption, pure_bind]
  cases h with
  | nil => rw [literalFields]
  | cons => rfl

/-- The elements of `T{e, …}` with the names of the fields. -/
def withNames (ts : List (String × Ty)) (es : List Expr) : List Expr :=
  (ts.zip es).map fun (f, e) => .keyValue e.span (.ident e.span f.1) e

theorem withNames_keyed : ∀ {ts : List (String × Ty)} {es : List Expr}, es.length = ts.length →
    Keyed (ts.map (·.1)) es (withNames ts es)
  | [], [], _ => .nil
  | _ :: _, _ :: _, h => .cons (withNames_keyed (by simpa using h))
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

theorem literal_listed (n : Nat) (R : Env) {es : List Expr} (hne : es ≠ [])
    (hk : ∀ e ∈ es, ∀ s k v, e ≠ .keyValue s k v) {t : Ty} {ts : List (String × Ty)}
    {z : Memory.Val} (hu : under p t = some (.strct ts)) (hz : zero p t = some z)
    (hl : es.length = ts.length) :
    literal p (n + 1) R t es = literalFields p n R ts z (withNames ts es) := by
  rw [literal]
  simp only [hu, hz, ofOption, pure_bind]
  cases es with
  | nil => exact absurd rfl hne
  | cons e es =>
    have := hk e List.mem_cons_self
    cases e <;> first | exact absurd rfl (this _ _ _) | simp [hl, withNames]

theorem FieldTypes.names {ks : List (String × Kind)} {ts : List (String × Ty)}
    (h : FieldTypes p ks ts) : ts.map (·.1) = ks.map (·.1) := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem lookup_at : ∀ {ks : List (String × Kind)}, (ks.map (·.1)).Nodup →
    ∀ i (h : i < ks.length), ks.lookup ks[i].1 = some ks[i].2
  | (f, k) :: ks, hd, 0, _ => by simp
  | (f, k) :: ks, hd, i + 1, h => by
    simp only [List.map_cons, List.nodup_cons] at hd
    have h : i < ks.length := by simpa using h
    have : ks[i].1 ≠ f := fun e =>
      hd.1 (e ▸ List.mem_map_of_mem (f := (·.1)) (List.getElem_mem h))
    simp only [List.getElem_cons_succ, List.lookup_cons, beq_eq_false_iff_ne.mpr this]
    exact lookup_at hd.2 i h

/-! ### Slices -/

/-- An element of a slice is the same in both. -/
theorem HasElems.get {k : Kind} {t : Ty} {vs : List Eval.Val} {ws : List Memory.Val}
    (h : HasElems p O m k t vs ws) : vs.length = ws.length ∧
      ∀ i (h : i < vs.length), ∃ w, ws[i]? = some w ∧ Has p O m k vs[i] w t := by
  match h with
  | .nil => exact ⟨rfl, fun _ h => absurd h (by simp)⟩
  | .cons hv h =>
    obtain ⟨hl, h⟩ := h.get
    refine ⟨by simp [hl], fun i hi => ?_⟩
    cases i with
    | zero => exact ⟨_, rfl, hv⟩
    | succ i => exact h i (by simpa using hi)

theorem Backing.length {r : Option Memory.SliceRef} {ws : List Memory.Val} (h : Backing m r ws) :
    Memory.sliceLen r = ws.length := by
  cases r with
  | none => obtain rfl : ws = [] := h; rfl
  | some r => exact h.2.1

/-- `s[i]` in `Spec/Run.lean` for a slice with the elements `ws`. -/
theorem Backing.index {r : Option Memory.SliceRef} {ws : List Memory.Val} (h : Backing m r ws)
    (i : Int) : (0 ≤ i ∧ i < ws.length → ∃ l, Memory.elemPlace r i = .ok l ∧ load m l = ws[i.toNat]?) ∧
      (¬ (0 ≤ i ∧ i < ws.length) → Memory.elemPlace r i = .fail .indexOutOfRange) := by
  cases r with
  | none =>
    obtain rfl : ws = [] := h
    exact ⟨fun h => absurd h (by simp), fun _ => rfl⟩
  | some r =>
    obtain ⟨hp, hl, _, as, ha, has⟩ := h
    constructor
    · intro hi
      refine ⟨r.place i.toNat, by simp [Memory.elemPlace, hl, hi], ?_⟩
      have hi' : i.toNat < r.len := by omega
      rw [← has, List.getElem?_take_of_lt hi', List.getElem?_drop]
      simp [load, Memory.SliceRef.place, hp, ha, Memory.Val.get, Memory.Val.child]
    · intro hi
      simp only [Memory.elemPlace, hl]
      rw [if_neg hi]

/-- `s[a:]` in `Spec/Run.lean` for a slice with the elements `ws`. -/
theorem Backing.from {r : Option Memory.SliceRef} {ws : List Memory.Val} (h : Backing m r ws)
    (a : Int) : (0 ≤ a ∧ a.toNat ≤ ws.length → ∃ r', Memory.reslice r (some a) none none = .ok r' ∧
        Backing m r' (ws.drop a.toNat)) ∧
      (¬ (0 ≤ a ∧ a.toNat ≤ ws.length) →
        Memory.reslice r (some a) none none = .fail .sliceOutOfRange) := by
  cases r with
  | none =>
    obtain rfl : ws = [] := h
    refine ⟨fun h => ⟨none, ?_, by simp [Backing]⟩, fun h => ?_⟩
    · obtain rfl : a = 0 := by simp at h; omega
      rfl
    · simp only [List.length_nil] at h
      rw [Memory.reslice, if_neg (by simp [Memory.sliceLen, Memory.sliceCap]; omega)]
  | some r =>
    obtain ⟨hp, hl, hc, as, ha, has⟩ := h
    refine ⟨fun h => ⟨_, if_pos (by simp [Memory.sliceLen, Memory.sliceCap]; omega), hp, ?_, ?_, as,
      ha, ?_⟩, fun h => if_neg (by simp [Memory.sliceLen, Memory.sliceCap]; omega)⟩
    · simp [Memory.sliceLen]; omega
    · simp [Memory.sliceLen, Memory.sliceCap]; omega
    · rw [← has, List.drop_take, List.drop_drop]
      congr 1
      simp [Memory.sliceLen]; omega

theorem Apart.reslice {r r' : Option Memory.SliceRef} {a b c : Option Int} (h : Apart O r)
    (hr : Memory.reslice r a b c = .ok r') : Apart O r' := by
  unfold Memory.reslice at hr
  dsimp only at hr
  split at hr
  · obtain rfl : r.map _ = r' := by simpa [Core.Res.ok] using hr
    intro s hs
    obtain ⟨s', rfl, rfl⟩ := Option.map_eq_some_iff.mp hs
    exact h s' rfl
  · simp [Core.Res.fail] at hr

theorem HasElems.drop {k : Kind} {t : Ty} : ∀ {vs : List Eval.Val} {ws : List Memory.Val} (n : Nat),
    HasElems p O m k t vs ws → HasElems p O m k t (vs.drop n) (ws.drop n)
  | _, _, 0, h => h
  | _, _, _ + 1, .nil => .nil
  | _, _, n + 1, .cons _ h => h.drop n

theorem HasElems.replicate {k : Kind} {t : Ty} {v : Eval.Val} {w : Memory.Val} (h : Has p O m k v w t) :
    ∀ n, HasElems p O m k t (List.replicate n v) (List.replicate n w)
  | 0 => .nil
  | n + 1 => .cons h (replicate h n)

/-- A new array in the store, and a slice of its first `n` elements. -/
theorem newSlice_backing (m : Store) (ws : List Memory.Val) {n : Nat} (h : n ≤ ws.length) :
    m <+: (Memory.newSlice m ws n).2 ∧
      Backing (Memory.newSlice m ws n).2 (some (Memory.newSlice m ws n).1) (ws.take n) := by
  refine ⟨⟨_, rfl⟩, rfl, by simp [Memory.newSlice, h], h, ws, ?_, by simp [Memory.newSlice]⟩
  simp [Memory.newSlice, Memory.alloc]

/-- The indices of the elements of a literal without keys. -/
def indexed : Nat → List Expr → List (Nat × Expr)
  | _, [] => []
  | n, e :: es => (n, e) :: indexed (n + 1) es

theorem literalIndexes_eq : ∀ {es : List Expr} (n : Nat), (∀ e ∈ es, ∀ s k v, e ≠ .keyValue s k v) →
    literalIndexes n es = some (indexed n es)
  | [], n, _ => by rw [literalIndexes, indexed]
  | e :: es, n, h => by
    have ih := literalIndexes_eq (n + 1) fun e he => h e (List.mem_cons_of_mem _ he)
    have he := h e List.mem_cons_self
    rw [literalIndexes, ih, indexed]
    · rfl
    · exact fun _ _ _ _ => he _ _ _
    · exact fun _ _ _ => he _ _ _

theorem indexed_length : ∀ (es : List Expr) (n k : Nat), k ≤ n →
    (indexed n es).foldl (fun n (i, _) => max n (i + 1)) k = if es = [] then k else n + es.length
  | [], _, _, _ => rfl
  | e :: es, n, k, h => by
    simp only [indexed, List.foldl_cons, indexed_length es (n + 1) (max k (n + 1)) (by omega)]
    split
    · next h => subst h; simp; omega
    · simp; omega

theorem literalElems_mono (R : Env) (t : Ty) (vs : List Memory.Val) (es : List (Nat × Expr)) :
    Mono (literalElems p · R t vs es) :=
  Le.of_succ fun n => (grows p n).literalElems R t vs es

/-- The elements of a slice literal, from left to right, when `ws` has those before. -/
theorem elems_agree {q : Eval.Program} {G : Start} {S : Sigs} {Γ : String → Option Kind} {f : Nat}
    {E : Eval.Env} {R : Env} {k : Kind} {t : Ty} (hk : HoldsElem p k t) (z : Memory.Val) :
    ∀ {es : List Expr} {ks' : List Kind} {m : Store} (ws : List Memory.Val), EnvAgrees p O G Γ m E R →
      ks'.length = es.length →
      (∀ i (h : i < es.length) (h' : i < ks'.length), Basic S Γ es[i] ks'[i]) →
      (∀ i (h : i < es.length) (h' : i < ks'.length), ∀ {m : Store}, EnvAgrees p O G Γ m E R →
        ∃ n, Evals p O ks'[i] m (Eval.eval q f E es[i]) (eval p n R es[i])) →
      (∀ i (h' : i < ks'.length), Takes k ks'[i]) →
      ∃ n, Runs (fun m vs us => vs.length = es.length ∧ ∃ us', us = ws ++ us' ∧ HasElems p O m k t vs us') m
        (Eval.evalList q f E es)
        (literalElems p n R t (ws ++ List.replicate es.length z) (indexed ws.length es))
  | [], _, m, ws, _, _, _, _, _ => by
    refine ⟨1, ?_⟩
    rw [Eval.evalList, indexed, literalElems]
    exact ⟨_, m, rfl, ⟨rfl, [], by simp, .nil⟩, List.prefix_refl _⟩
  | e :: es, k' :: ks', m, ws, env, hl, hb, ih, ht => by
    rw [Eval.evalList_cons]
    refine Runs.shift (y := fun n => eval p n R e >>= fun w => ofOption (assignable p t w) >>=
      fun u => literalElems p (n + 1) R t (ws ++ u :: List.replicate es.length z)
        (indexed (ws.length + 1) es)) ?_ 2 fun n => ?_
    · refine Runs.bind (ih 0 (by simp) (by simp) env) (eval_mono R e)
        (fun _ _ _ le => .bind (.refl _) fun _ =>
          literalElems_mono R t _ _ (Nat.succ_le_succ le)) fun v w m' hm hw => ?_
      obtain ⟨ha, hv⟩ := hw.assignable (ht 0 (by simp)) hk.holds
      have := elems_agree hk z (es := es) (ks' := ks') (ws ++ [stored w]) (env.mono hm)
        (by simpa using hl)
        (fun i h h' => hb (i + 1) (by simpa using h) (by simpa using h'))
        (fun i h h' => ih (i + 1) (by simpa using h) (by simpa using h'))
        (fun i h' => ht (i + 1) (by simpa using h'))
      simp only [List.append_assoc, List.singleton_append, List.length_append, List.length_singleton] at this
      obtain ⟨n, h⟩ := Runs.up this (literalElems_mono R t _ _)
      refine ⟨n, ?_⟩
      simp only [ha, ofOption, pure_bind]
      rcases hx : Eval.evalList q f E es with _ | x | us <;> rw [hx] at h
      · trivial
      · exact h
      · obtain ⟨r, m₂, h, ⟨hlen, us', rfl, h'⟩, hm₂⟩ := h
        exact ⟨_, m₂, h, ⟨by simp [hlen], stored w :: us', by simp,
          .cons (hv.mono (.of_prefix hm₂)) h'⟩, hm₂⟩
    · have := element_eq (p := p) (hb 0 (by simp) (by simp)) n R t
      simp only [List.getElem_cons_zero] at this
      rw [indexed, literalElems]
      simp only [this, bind_assoc, List.length_append, List.length_replicate, List.length_cons]
      rw [if_neg (by omega)]
      simp [List.replicate_succ]
  | _ :: _, [], _, _, _, hl, _, _, _ => by simp at hl

/-- The length of a slice variable is not constant. -/
theorem constLen_slice {R : Env} {x : String} {a : Nat} {t u : Ty} (s : Span)
    (ha : R.find x = some (a, t)) (hu : under p t = some (.slice u)) :
    constLen p R (.ident s x) = pure none := by
  simp [constLen, staticType, ha, hu]

/-- A new slice of the kind `k`: its array was not in the store `m₀`. -/
def Made (p : Program) (O : Nat → Prop) (m₀ : Store) (k : Kind) (m : Store) (v : Eval.Val) (w : TVal) :
    Prop :=
  Has p O m (.slice k) v w.1 w.2 ∧ ∃ s, w.1 = .slice (some s) ∧ m₀.length ≤ s.array.addr ∧
    Has p (fun a => O a ∨ a = s.array.addr) m (.owned k) v w.1 w.2

/-- The slice of a new array in the store. -/
theorem Made.new {m₀ m : Store} (env : ∀ a, O a → a < m.length) (h₀ : m₀.length ≤ m.length) {k : Kind}
    {u : Ty} (hk : HoldsElem p k u) {vs : List Eval.Val} {ws : List Memory.Val} {n : Nat}
    (hn : n ≤ ws.length) (hr : InRange vs.length)
    (hv : HasElems p O m k u vs (ws.take n)) :
    Made p O m₀ k (Memory.newSlice m ws n).2 (.slice vs)
      (.slice (some (Memory.newSlice m ws n).1), .slice u) := by
  obtain ⟨h1, hb⟩ := newSlice_backing m ws hn
  refine ⟨.slice rfl hk hb hr (hv.mono (.of_prefix h1)) ?_, _, rfl, h₀,
    .owned rfl hk hb hr (hv.share hk fun a es hn ha => ⟨?_, (Arrays.of_prefix (O := O) h1).array ha⟩) ?_⟩
  · rintro _ h ho
    obtain rfl := Option.some.inj h
    exact Nat.lt_irrefl _ (env _ ho)
  · rintro (h | h)
    · exact hn h
    · exact absurd (List.getElem?_eq_some_iff.mp ha).1 (by rw [h]; exact Nat.lt_irrefl _)
  · rintro _ h
    obtain rfl := Option.some.inj h
    exact ⟨.inr rfl, rfl, ws, by simp [Memory.newSlice, Memory.alloc], rfl⟩

theorem literal_agrees {q : Eval.Program} {S : Sigs} {f : Nat} (calls : CallsAgree p q S f)
    {Γ : String → Option Kind} {E : Eval.Env} {R : Env} (env : EnvAgrees p O S.start Γ m E R)
    {s s' : Span} {te : Expr} {es : List Expr} {k : Kind} {ks' : List Kind}
    (hS : S.elems te = some k) (hr : InRange es.length) (hl : ks'.length = es.length)
    (hb : ∀ i (h : i < es.length) (h' : i < ks'.length), Basic S Γ es[i] ks'[i])
    (ih : ∀ i (h : i < es.length) (h' : i < ks'.length), ∀ {m : Store}, EnvAgrees p O S.start Γ m E R →
      ∃ n, Evals p O ks'[i] m (Eval.eval q f E es[i]) (eval p n R es[i]))
    (ht : ∀ i (h' : i < ks'.length), Takes k ks'[i]) :
    ∃ n, Runs (Made p O m k) m (Eval.eval q f E (.composite s (some (.sliceType s' te)) es))
      (eval p n R (.composite s (some (.sliceType s' te)) es)) := by
  obtain ⟨_, hty⟩ := calls.2.2.2.2.1.1 te k hS
  obtain ⟨u, hT, hk⟩ := hty s'
  obtain ⟨z, hz, _⟩ := zero_has (O := O) (m := m) hk.holds
  have hbs : ∀ e ∈ es, ∃ k, Basic S Γ e k := by
    intro e he
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
    exact ⟨_, hb i hi (by omega)⟩
  have hkv : ∀ e ∈ es, ∀ s k v, e ≠ .keyValue s k v := by
    rintro e he s k v rfl
    obtain ⟨_, h⟩ := hbs _ he
    cases h
  have hkd : es.any Eval.isKeyed = false := by
    rw [List.any_eq_false]
    intro e he
    have := hkv e he
    cases e <;> first | exact absurd rfl (this _ _ _) | simp [Eval.isKeyed]
  have hu : under p (.slice u) = some (.slice u) := rfl
  have hlen : (indexed 0 es).foldl (fun n (i, _) => max n (i + 1)) 0 = es.length := by
    rw [indexed_length es 0 0 (Nat.le_refl _)]
    split
    · next h => simp [h]
    · simp
  eval_left
  simp only [hkd, Bool.false_eq_true, if_false]
  refine Runs.shift (y := fun n => literalElems p n R u ([] ++ List.replicate es.length z)
    (indexed ([] : List Memory.Val).length es) >>= fun ws => get >>= fun m =>
      set (Memory.newSlice m ws es.length).2 >>= fun _ =>
        pure (.slice (some (Memory.newSlice m ws es.length).1), .slice u)) ?_ 3 fun n => ?_
  · refine Runs.bind (elems_agree hk z [] env hl hb (fun i h h' => ih i h h') ht)
      (literalElems_mono R u _ _) (fun _ _ _ _ => .refl _) fun vs ws m' hm hw => ?_
    obtain ⟨hlv, ws', hws, hv⟩ := hw
    obtain rfl : ws = ws' := hws
    have hlw : ws.length = es.length := hv.get.1 ▸ hlv
    have h1 := (newSlice_backing m' ws (n := es.length) (by omega)).1
    refine ⟨0, _, _, rfl, .new (fun a h => (env.1.2.grow hm.length_le a h).2) hm.length_le hk
      (by omega) (hlv ▸ hr) ?_, h1⟩
    rw [List.take_of_length_le (by omega)]
    exact hv
  · rw [eval_literal _ _ _ _ hT, literal]
    simp only [hu, ofOption, pure_bind, literalIndexes_eq 0 hkv, hlen, hz, bind_assoc]
    rfl

theorem HasElems.append {k : Kind} {t : Ty} : ∀ {vs vs' : List Eval.Val} {ws ws' : List Memory.Val},
    HasElems p O m k t vs ws → HasElems p O m k t vs' ws' → HasElems p O m k t (vs ++ vs') (ws ++ ws')
  | _, _, _, _, .nil, h' => h'
  | _, _, _, _, .cons h h₁, h' => .cons h (h₁.append h')

/-- `slicePositions` on the first element: its position is at least `n`. -/
theorem slicePositions_cons {n : Nat} {e : Expr} {es : List Expr} {ps : List Nat}
    (h : Eval.slicePositions n (e :: es) = some ps) :
    ∃ i ps', ps = i :: ps' ∧ n ≤ i ∧ Eval.slicePositions (i + 1) es = some ps' ∧
      ∀ qs, literalIndexes (i + 1) es = some qs → literalIndexes n (e :: es) = some ((i, Eval.elemValue e) :: qs) := by
  unfold Eval.slicePositions at h
  split at h
  · cases ‹_ :: _ = []›
  · next heq =>
    cases heq
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨j, hj, h⟩ := h
    split at h
    · cases h
    · next hr =>
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Int.not_lt, Eval.maxSliceKey] at hr
      obtain ⟨ps', h', rfl⟩ := Option.map_eq_some_iff.mp h
      refine ⟨_, _, rfl, by omega, h', fun qs hq => ?_⟩
      rw [literalIndexes]
      have hj' : ¬ j.toNat > literalIndexes.maxLiteralIndex := by
        simp only [literalIndexes.maxLiteralIndex]
        omega
      simp only [hj, hj', hq, Eval.elemValue, Option.bind_eq_bind, Option.bind_some, if_false]
      rfl
  · cases h
  · next hk₁ hk₂ heq =>
    cases heq
    obtain ⟨ps', h', rfl⟩ := Option.map_eq_some_iff.mp h
    refine ⟨_, _, rfl, Nat.le_refl _, h', fun qs hq => ?_⟩
    have hv : Eval.elemValue e = e := by
      cases e <;> first | rfl | exact (hk₂ _ _ _ rfl).elim
    rw [literalIndexes, hq, hv]
    · rfl
    · exact fun _ _ _ _ h => hk₂ _ _ _ h
    · exact fun _ _ _ h => hk₂ _ _ _ h

theorem literalLen_le : ∀ {es : List Expr} {n : Nat} {ps : List Nat}, Eval.slicePositions n es = some ps →
    n ≤ literalLen n ps
  | [], _, _, h => by
    obtain rfl : [] = _ := by simpa [Eval.slicePositions] using h
    exact Nat.le_refl _
  | _ :: _, _, _, h => by
    obtain ⟨_, _, rfl, hi, h, _⟩ := slicePositions_cons h
    have := literalLen_le h
    simp only [literalLen]
    omega

/-- Both interpreters find the same positions. -/
theorem literalIndexes_keyed : ∀ {es : List Expr} {n : Nat} {ps : List Nat}, Eval.slicePositions n es = some ps →
    ∃ qs, literalIndexes n es = some qs ∧ qs.foldl (fun n (i, _) => max n (i + 1)) n = literalLen n ps
  | [], _, _, h => by
    obtain rfl : [] = _ := by simpa [Eval.slicePositions] using h
    exact ⟨[], by rw [literalIndexes], rfl⟩
  | _ :: _, n, _, h => by
    obtain ⟨i, _, rfl, hi, h, hq⟩ := slicePositions_cons h
    obtain ⟨qs, h1, h2⟩ := literalIndexes_keyed h
    refine ⟨_, hq qs h1, ?_⟩
    rw [List.foldl_cons, literalLen, ← h2]
    congr 1
    dsimp only
    omega

theorem evalElems_cons (q : Eval.Program) (f : Nat) (E : Eval.Env) (e : Expr) (es : List Expr) :
    Eval.evalElems q f E (e :: es) = (Eval.eval q f E (Eval.elemValue e)).andThen fun x =>
      (Eval.evalElems q f E es).andThen fun xs => .ok (x :: xs) := by
  cases e <;> rw [Eval.evalElems] <;> first | (rw [Eval.inOrder_late, Eval.both_then]; rfl) | (intros; simp_all)

/-- The elements of a slice literal with keys, from left to right, when `ws` has those before. -/
theorem keyed_agree {q : Eval.Program} {G : Start} {S : Sigs} {Γ : String → Option Kind} {f : Nat}
    {E : Eval.Env} {R : Env} {k : Kind} {t : Ty} (hk : HoldsElem p k t) {zv : Eval.Val} {z : Memory.Val}
    (hz : ∀ m, Has p O m k zv z t) :
    ∀ {es : List Expr} {ks' : List Kind} {ps : List Nat} {qs : List (Nat × Expr)} {m : Store} (ws : List Memory.Val),
      EnvAgrees p O G Γ m E R → Eval.slicePositions ws.length es = some ps →
      literalIndexes ws.length es = some qs → ks'.length = es.length →
      (∀ i (h : i < es.length) (h' : i < ks'.length), Basic S Γ (Eval.elemValue es[i]) ks'[i]) →
      (∀ i (h : i < es.length) (h' : i < ks'.length), ∀ {m : Store}, EnvAgrees p O G Γ m E R →
        ∃ n, Evals p O ks'[i] m (Eval.eval q f E (Eval.elemValue es[i])) (eval p n R (Eval.elemValue es[i]))) →
      (∀ i (h' : i < ks'.length), Takes k ks'[i]) →
      ∃ n, Runs (fun m vs us => ∃ us', us = ws ++ us' ∧ us'.length = literalLen ws.length ps - ws.length ∧
          HasElems p O m k t (Eval.placeAt zv ws.length ps vs) us') m
        (Eval.evalElems q f E es)
        (literalElems p n R t (ws ++ List.replicate (literalLen ws.length ps - ws.length) z) qs)
  | [], _, ps, qs, m, ws, _, hp, hq, _, _, _, _ => by
    obtain rfl : [] = ps := by simpa [Eval.slicePositions] using hp
    obtain rfl : [] = qs := by simpa [literalIndexes] using hq
    refine ⟨1, ?_⟩
    rw [Eval.evalElems, literalElems]
    exact ⟨_, m, rfl, ⟨[], by simp [literalLen], by simp [literalLen], .nil⟩, List.prefix_refl _⟩
  | e :: es, k' :: ks', ps, qs, m, ws, env, hp, hq, hl, hb, ih, ht => by
    obtain ⟨i, ps, rfl, hi, hp, hqs⟩ := slicePositions_cons hp
    obtain ⟨qs', hq', _⟩ := literalIndexes_keyed hp
    obtain rfl : _ = qs := Option.some.inj ((hqs qs' hq').symm.trans hq)
    have hle := literalLen_le hp
    simp only [literalLen]
    -- The variables that the literal has before and after it sets this element.
    have hsplit : ∀ u, (ws ++ List.replicate (literalLen (i + 1) ps - ws.length) z).set i u =
        (ws ++ List.replicate (i - ws.length) z ++ [u]) ++ List.replicate (literalLen (i + 1) ps - (i + 1)) z := by
      intro u
      have : literalLen (i + 1) ps - ws.length = (i - ws.length) + ((literalLen (i + 1) ps - (i + 1)) + 1) := by omega
      rw [this, ← List.replicate_append_replicate, List.replicate_succ, ← List.append_assoc,
        List.set_append_right _ _ (by simp; omega)]
      have : i - (ws ++ List.replicate (i - ws.length) z).length = 0 := by simp; omega
      rw [this]
      simp
    have hlen : ∀ u : Memory.Val, (ws ++ List.replicate (i - ws.length) z ++ [u]).length = i + 1 := by
      intro u; simp; omega
    rw [evalElems_cons]
    refine Runs.shift (y := fun n => eval p n R (Eval.elemValue e) >>= fun w => ofOption (assignable p t w) >>=
      fun u => literalElems p (n + 1) R t
        ((ws ++ List.replicate (i - ws.length) z ++ [u]) ++ List.replicate (literalLen (i + 1) ps - (i + 1)) z) qs')
      ?_ 2 fun n => ?_
    · refine Runs.bind (ih 0 (by simp) (by simp) env) (eval_mono R _)
        (fun _ _ _ le => .bind (.refl _) fun _ =>
          literalElems_mono R t _ _ (Nat.succ_le_succ le)) fun v w m' hm hw => ?_
      obtain ⟨ha, hv⟩ := hw.assignable (ht 0 (by simp)) hk.holds
      have := keyed_agree hk hz (es := es) (ks' := ks') (ps := ps) (qs := qs')
        (ws ++ List.replicate (i - ws.length) z ++ [stored w]) (env.mono hm)
        (by rw [hlen]; exact hp) (by rw [hlen]; exact hq') (by simpa using hl)
        (fun i h h' => hb (i + 1) (by simpa using h) (by simpa using h'))
        (fun i h h' => ih (i + 1) (by simpa using h) (by simpa using h'))
        (fun i h' => ht (i + 1) (by simpa using h'))
      rw [hlen] at this
      obtain ⟨n, h⟩ := Runs.up this (literalElems_mono R t _ _)
      refine ⟨n, ?_⟩
      simp only [ha, ofOption, pure_bind]
      rcases hx : Eval.evalElems q f E es with _ | x | us <;> rw [hx] at h
      · trivial
      · exact h
      · obtain ⟨r, m₂, h, ⟨us', rfl, hlen', h'⟩, hm₂⟩ := h
        refine ⟨_, m₂, h, ⟨List.replicate (i - ws.length) z ++ stored w :: us', by simp, by simp [hlen']; omega, ?_⟩, hm₂⟩
        rw [Eval.placeAt]
        exact (HasElems.replicate (hz m₂) _).append (.cons (hv.mono (.of_prefix hm₂)) h')
    · have := element_eq (p := p) (hb 0 (by simp) (by simp)) n R t
      simp only [List.getElem_cons_zero] at this
      rw [literalElems]
      simp only [this, bind_assoc, List.length_append, List.length_replicate]
      rw [if_neg (by omega)]
      simp only [hsplit]
      rfl
  | _ :: _, [], _, _, _, _, _, _, _, hl, _, _, _ => by simp at hl

/-- A slice literal with keys. -/
theorem keyed_literal_agrees {q : Eval.Program} {S : Sigs} {f : Nat} (calls : CallsAgree p q S f)
    {Γ : String → Option Kind} {E : Eval.Env} {R : Env} (env : EnvAgrees p O S.start Γ m E R)
    {s s' : Span} {te : Expr} {es : List Expr} {ps : List Nat} {k : Kind} {ks' : List Kind}
    (hS : S.elems te = some k) (hkd : es.any Eval.isKeyed = true) (hp : Eval.slicePositions 0 es = some ps)
    (hr : InRange (literalLen 0 ps)) (hl : ks'.length = es.length)
    (hb : ∀ i (h : i < es.length) (h' : i < ks'.length), Basic S Γ (Eval.elemValue es[i]) ks'[i])
    (ih : ∀ i (h : i < es.length) (h' : i < ks'.length), ∀ {m : Store}, EnvAgrees p O S.start Γ m E R →
      ∃ n, Evals p O ks'[i] m (Eval.eval q f E (Eval.elemValue es[i])) (eval p n R (Eval.elemValue es[i])))
    (ht : ∀ i (h' : i < ks'.length), Takes k ks'[i]) :
    ∃ n, Runs (Made p O m k) m (Eval.eval q f E (.composite s (some (.sliceType s' te)) es))
      (eval p n R (.composite s (some (.sliceType s' te)) es)) := by
  obtain ⟨hzv, hty⟩ := calls.2.2.2.2.1.1 te k hS
  obtain ⟨u, hT, hk⟩ := hty s'
  obtain ⟨z, hz, _⟩ := zero_has (O := O) (m := m) hk.holds
  have hzs : ∀ m, Has p O m k k.zero z u := fun m => by
    obtain ⟨z', hz', h⟩ := zero_has (O := O) (m := m) hk.holds
    obtain rfl : z = z' := Option.some.inj (hz.symm.trans hz')
    exact h
  have hu : under p (.slice u) = some (.slice u) := rfl
  obtain ⟨qs, hq, hlen⟩ := literalIndexes_keyed hp
  eval_left
  simp only [hkd, if_true, hp, hzv]
  refine Runs.shift (y := fun n => literalElems p n R u
    (([] : List Memory.Val) ++ List.replicate (literalLen ([] : List Memory.Val).length ps - ([] : List Memory.Val).length) z)
    qs >>= fun ws => get >>= fun m =>
      set (Memory.newSlice m ws (literalLen 0 ps)).2 >>= fun _ =>
        pure (.slice (some (Memory.newSlice m ws (literalLen 0 ps)).1), .slice u)) ?_ 3 fun n => ?_
  · refine Runs.bind (keyed_agree hk hzs [] env hp hq hl hb (fun i h h' => ih i h h') ht)
      (literalElems_mono R u _ _) (fun _ _ _ _ => .refl _) fun vs ws m' hm hw => ?_
    obtain ⟨ws', hws, hlw, hv⟩ := hw
    obtain rfl : ws = ws' := hws
    have hlw : ws.length = literalLen 0 ps := hlw
    have h1 := (newSlice_backing m' ws (n := literalLen 0 ps) (by omega)).1
    refine ⟨0, _, _, rfl, .new (fun a h => (env.1.2.grow hm.length_le a h).2) hm.length_le hk
      (by omega) (by have := hv.get.1; exact (this.trans hlw) ▸ hr) ?_, h1⟩
    rw [List.take_of_length_le (by omega)]
    exact hv
  · rw [eval_literal _ _ _ _ hT, literal]
    simp only [hu, ofOption, pure_bind, hq, hlen, hz, bind_assoc]
    rfl

theorem make_agrees {q : Eval.Program} {S : Sigs} {f : Nat} (calls : CallsAgree p q S f)
    {Γ : String → Option Kind} {E : Eval.Env} {R : Env} (env : EnvAgrees p O S.start Γ m E R)
    {s s' s'' : Span} {te : Expr} {sizes : List Expr} {k : Kind} {ks ks' : List Kind}
    (hS : S.make = true) (hΓ : Γ "make" = none) (hE : S.elems te = some k)
    (hks : ks = [.int] ∨ ks = [.int, .int]) (h1 : sizes.length = ks.length)
    (h2 : ks'.length = ks.length)
    (ih : ∀ i (h : i < sizes.length) (h' : i < ks'.length), ∀ {m : Store}, EnvAgrees p O S.start Γ m E R →
      ∃ n, Evals p O ks'[i] m (Eval.eval q f E sizes[i]) (eval p n R sizes[i]))
    (ht : ∀ i (h : i < ks.length) (h' : i < ks'.length), Takes ks[i] ks'[i]) :
    ∃ n, Runs (Made p O m k) m
      (Eval.eval q f E (.call s (.ident s' "make") (.sliceType s'' te :: sizes) false))
      (eval p n R (.call s (.ident s' "make") (.sliceType s'' te :: sizes) false)) := by
  obtain ⟨hw, hb, hf, hT, hN, hG⟩ := calls.2.2.2.2.1.2.1 hS
  obtain ⟨hz, hty⟩ := calls.2.2.2.2.1.1 te k hE
  obtain ⟨u, hsT, hk⟩ := hty s''
  have hn := env.2.1 "make"
  rw [hΓ] at hn
  have hty : typeOf p (.ident s' "make") = none := by
    simp only [typeOf, typeFuel, typeAt, hT, hN]; rfl
  have hu : under p (.slice u) = some (.slice u) := rfl
  eval_left
  simp only [hn.1, hb, Option.isSome_none, Bool.false_eq_true, if_false]
  obtain ⟨z, hzr, _⟩ := zero_has (O := O) (m := m) hk.holds
  refine Runs.shift (y := fun n => evalList p n R sizes >>= fun ws => ws.mapM asInt >>= fun ns =>
    match ns with
    | [len] => get >>= fun m => ofRes (Memory.makeSlice m z len len) >>= fun (s, m) =>
      set m >>= fun _ => pure (.slice (some s), .slice u)
    | [len, cap] => get >>= fun m => ofRes (Memory.makeSlice m z len cap) >>= fun (s, m) =>
      set m >>= fun _ => pure (.slice (some s), .slice u)
    | _ => stuck) ?_ 4 fun n => ?_
  · refine Runs.bind (args_agree env h1 h2 (fun i h h' => ih i h h') ht)
      (Le.of_succ fun n => (grows p n).evalList R sizes) (fun _ _ _ _ => .refl _)
      fun vs ws m' hm hv => ⟨0, ?_⟩
    have made (n c : Int) (hn : InRange n) : Runs (Made p O m k) m'
        (if n < 0 ∨ c < n then .fail Eval.makeSliceSize
          else if n = 0 then .ok (.slice []) else match Eval.zeroOf q te with
            | some z => .ok (.slice (List.replicate n.toNat z))
            | none => none)
        ((get >>= fun m => ofRes (Memory.makeSlice m z n c) >>= fun (s, m) =>
          set m >>= fun _ => pure (.slice (some s), .slice u)) : M TVal) := by
      by_cases h0 : 0 ≤ n ∧ n ≤ c
      · obtain ⟨b1, _⟩ := newSlice_backing m' (List.replicate c.toNat z) (n := n.toNat)
          (by simp; omega)
        rw [if_neg (by omega)]
        have hv : (if n = 0 then .ok (.slice []) else match Eval.zeroOf q te with
            | some z => .ok (.slice (List.replicate n.toNat z))
            | none => none) = (Core.Res.ok (.slice (List.replicate n.toNat k.zero)) :
              Core.Res Eval.Val Eval.Val) := by
          split
          · next h => subst h; rfl
          · rw [hz]
        rw [hv]
        obtain ⟨z', hz', hzv⟩ := zero_has (O := O) (m := m') hk.holds
        obtain rfl : z' = z := Option.some.inj (hz'.symm.trans hzr)
        refine ⟨(.slice (some (Memory.newSlice m' (List.replicate c.toNat z') n.toNat).1), .slice u),
          (Memory.newSlice m' (List.replicate c.toNat z') n.toNat).2, ?_,
          .new (fun a h => (env.1.2.grow hm.length_le a h).2) hm.length_le hk (by simp; omega) ?_ ?_, b1⟩
        · simp only [Memory.makeSlice, if_pos h0]
          rfl
        · simp only [InRange, List.length_replicate] at hn ⊢
          omega
        · rw [List.take_replicate, Nat.min_eq_left (by omega)]
          exact .replicate hzv _
      · rw [if_pos (by omega)]
        refine ⟨.makeSliceSize, m', ?_, rfl⟩
        simp only [Memory.makeSlice, if_neg h0]
        rfl
    have int {k' : Kind} {v : Eval.Val} {w : Memory.Val} {t : Ty} (hk : Takes .int k')
        (h : Has p O m' k' v w t) : ∃ j, v = .int j ∧ w = .int j ∧ InRange j := by
      rcases hk with rfl | ⟨_, rfl⟩ | ⟨h', _⟩
      · cases h with | int _ h => exact ⟨_, rfl, rfl, h⟩
      · cases h with | const h => exact ⟨_, rfl, rfl, h⟩
      · cases h'
    rcases hks with rfl | rfl
    · cases hv with | cons hk₁ hv₁ hv =>
      cases hv
      obtain ⟨j, rfl, rfl, hj⟩ := int hk₁ hv₁
      exact made j j hj
    · cases hv with | cons hk₁ hv₁ hv =>
      cases hv with | cons hk₂ hv₂ hv =>
      cases hv
      obtain ⟨j, rfl, rfl, hj⟩ := int hk₁ hv₁
      obtain ⟨c, rfl, rfl, _⟩ := int hk₂ hv₂
      exact made j c hj
  · rw [eval, operand, call]
    simp only [stripParens, hn.2, hG, hf, hty, hN, Option.isSome_none, Bool.false_eq_true, if_false]
    rw [builtin]
    simp only [hw, basicType, ofOption, pure_bind, hsT, hu, bind_assoc]
    congr 1; funext ws
    congr 1; funext ns
    rcases ns with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;>
      simp [Operand.read, hzr] <;> (funext m; rfl)

/-- The operand that `y` gives is a value. -/
def OnlyValue (y : M Operand) : Prop := ∀ m o m', y m = some (.ok o, m') → ∃ v t, o = .value v t

theorem OnlyValue.pure (v : Memory.Val) (t : Ty) : OnlyValue (Pure.pure (.value v t)) := by
  intro m o m' h
  cases h
  exact ⟨_, _, rfl⟩

theorem OnlyValue.bind {α : Type} {x : M α} {f : α → M Operand} (h : ∀ a, OnlyValue (f a)) :
    OnlyValue (x >>= f) := by
  intro m o m' hr
  rw [bind_apply] at hr
  split at hr
  · cases hr
  · cases hr
  · exact h _ _ _ _ hr

/-- The operand of such an expression is a value or a whole variable, so reading it does not panic. -/
theorem operand_settled {R : Env} : ∀ (x : Expr) (n : Nat) {m m' : Store} {o : Operand}, settled x = true →
    operand p n R x m = some (.ok o, m') → (∃ v t, o = .value v t) ∨ (∃ a t, o = .place { addr := a } [] t) ∨
      o = .blank
  | _, 0, _, _, _, _, h => by cases h
  | .lit _ k raw, n + 1, m, m', o, _, h => by
    refine .inl ((?_ : OnlyValue _) _ _ _ h)
    unfold operand
    cases k <;> first
      | exact OnlyValue.bind fun _ => OnlyValue.pure _ _
      | (intro _ _ _ h; cases h)
  | .unary _ op e, n + 1, m, m', o, _, h => by
    refine .inl ((?_ : OnlyValue _) _ _ _ h)
    unfold operand
    repeat' first
      | contradiction
      | (intro _ _ _ h; cases h; done)
      | exact OnlyValue.pure _ _
      | refine OnlyValue.bind fun _ => ?_
      | split
      | dsimp only
  | .binary _ op l r, n + 1, m, m', o, _, h => by
    refine .inl ((?_ : OnlyValue _) _ _ _ h)
    unfold operand
    repeat' first
      | contradiction
      | (intro _ _ _ h; cases h; done)
      | exact OnlyValue.pure _ _
      | (intro _ _ _ h; cases h; done)
      | refine OnlyValue.bind fun _ => ?_
      | split
      | dsimp only
  | .ident s x, n + 1, m, m', o, _, h => by
    unfold operand at h
    dsimp only at h
    split at h
    · cases h; exact .inr (.inr rfl)
    · split at h
      · cases h; exact .inr (.inl ⟨_, _, rfl⟩)
      · split at h
        · rw [pure_bind, bind_apply] at h
          rcases he : eval p n [p.globals] _ _ with _ | ⟨_ | _, _⟩ <;> rw [he] at h
          · cases h
          · cases h
          · dsimp only at h
            split at h
            · cases h; exact .inl ⟨_, _, rfl⟩
            · rw [bind_apply] at h
              rcases ht : typeOf p _ with _ | t <;> rw [ht] at h
              · cases h
              · simp only [ofOption, pure_apply] at h
                rw [bind_apply] at h
                split at h
                · cases h
                · cases h
                · cases h; exact .inl ⟨_, _, rfl⟩
        · split at h
          · cases h
          · split at h <;> first | (cases h; exact .inl ⟨_, _, rfl⟩) | cases h
  | .call .., n + 1, m, m', o, _, h => by
    rw [operand, bind_apply] at h
    split at h
    · cases h
    · cases h
    · split at h
      · cases h; exact .inl ⟨_, _, rfl⟩
      · cases h
  | .composite _ none _, n + 1, m, m', o, _, h => by
    unfold operand at h; cases h
  | .composite _ (some _) _, n + 1, m, m', o, _, h => by
    rw [operand, bind_apply] at h
    split at h
    · cases h
    · cases h
    · rw [bind_apply] at h
      split at h
      · cases h
      · cases h
      · cases h; exact .inl ⟨_, _, rfl⟩
  | .sliceExpr .., n + 1, m, m', o, _, h => by
    refine .inl ((?_ : OnlyValue _) _ _ _ h)
    unfold operand
    repeat' first
      | contradiction
      | (intro _ _ _ h; cases h; done)
      | exact OnlyValue.pure _ _
      | refine OnlyValue.bind fun _ => ?_
      | split
      | (dsimp only; split)
      | dsimp only

/-- `Runs` for a step that ends as another one does. -/
theorem Runs.le {α β : Type} {P : Store → α → β → Prop} {x : Core.Res Eval.Val α} {y z : M β} (h : Runs P m x y)
    (hl : Le y z) : Runs P m x z := by
  rcases x with _ | e | a
  · trivial
  · obtain ⟨e, m', h, he⟩ := h
    exact ⟨e, m', hl _ _ h, he⟩
  · obtain ⟨b, m', h, h'⟩ := h
    exact ⟨b, m', hl _ _ h, h'⟩

/-- The element `i` of a slice. -/
theorem elem_agrees {q : Eval.Program} {f : Nat} {E : Eval.Env} {R : Env} {i : Expr} {k ki : Kind}
    (hki : Takes .int ki) {vs : List Eval.Val} {ws : List Memory.Val} {r : Option Memory.SliceRef} {u : Ty}
    (hb : Backing m r ws) (hes : HasElems p O m k u vs ws)
    (hi : ∃ n, Evals p O ki m (Eval.eval q f E i) (eval p n R i)) :
    ∃ n, Evals p O k m ((Eval.eval q f E i).andThen fun y => Eval.indexString (.slice vs) y)
      (eval p n R i >>= fun v => asInt v >>= fun i => (Operand.elem r i [] u).read p) := by
  refine Runs.bind hi (eval_mono R i) (fun _ _ _ _ => .refl _) fun v ⟨w', t'⟩ m' hm hw => ?_
  obtain ⟨j, rfl, hw'⟩ : ∃ j, v = .int j ∧ w' = .int j := by
    rcases hki with rfl | ⟨_, rfl⟩ | ⟨h, _⟩ <;> first | cases h | skip
    all_goals cases hw <;> exact ⟨_, rfl, rfl⟩
  have hb := hb.grow hm
  obtain ⟨hlen, hget⟩ := (hes.mono (.of_prefix hm)).get
  obtain ⟨h1, h2⟩ := hb.index j
  refine ⟨0, ?_⟩
  simp only [asInt, hw', pure_bind, Eval.indexString]
  by_cases hj : 0 ≤ j ∧ j < ws.length
  · obtain ⟨l, hl, hload⟩ := h1 hj
    have hj' : 0 ≤ j ∧ j.toNat < vs.length := by omega
    obtain ⟨w₁, hw₁, hh⟩ := hget j.toNat hj'.2
    rw [dif_pos hj']
    refine ⟨(w₁, u), m', ?_, hh, List.prefix_refl _⟩
    simp [Operand.read, Operand.locate, hl, ofRes, partOf, Part.steps, reads, ofOption,
      bind_apply, hload, hw₁]
  · have hj' : ¬ (0 ≤ j ∧ j.toNat < vs.length) := by omega
    rw [dif_neg hj']
    exact ⟨.indexOutOfRange, m', by
      simp [Operand.read, Operand.locate, h2 hj, ofRes, bind_apply]⟩

/-- The type `t` has the form that the code after a value of the kind `k` needs. -/
def Kind.fits (p : Program) : Kind → Ty → Prop
  | .slice _, t => ∃ u, under p t = some (.slice u)
  | .str, t => under p t = some .string ∨ under p t = some .untypedString
  | .strct T ks, t => HoldsElem p (.strct T ks) t
  | _, _ => True

open scoped Classical in
/-- The value of `e`, when its operand has a type of the kind `k`. `Spec/Run.lean` tests that
type before it reads the operand, and reading an element can panic. -/
noncomputable def typed (p : Program) (k : Kind) (n : Nat) (R : Env) (e : Expr) : M TVal :=
  operand p n R e >>= fun o => ofOption o.type >>= fun t => if k.fits p t then o.read p else stuck

theorem typed_mono (k : Kind) (R : Env) (e : Expr) : Mono (typed p k · R e) :=
  fun le => .bind (Le.of_succ (fun n => (grows p n).operand R e) le) fun _ => .refl _

/-- A byte needs no test of its type. -/
theorem typed_byte (n : Nat) (R : Env) (e : Expr) : Le (eval p (n + 1) R e) (typed p .byte n R e) := by
  rw [eval]
  refine .bind (.refl _) fun o => ?_
  rcases ht : o.type with _ | t
  · cases o <;> first | (cases ht; done) | exact Le.stuck _
  · simp only [ofOption, pure_bind, Kind.fits, if_true]
    exact .refl _

theorem Has.fits {k : Kind} {v : Eval.Val} {w : Memory.Val} {t : Ty} (h : Has p O m k v w t) : k.fits p t := by
  cases h with
  | slice hu => exact ⟨_, hu⟩
  | str h =>
    rcases h with h | rfl
    · exact .inl h
    · exact .inr (by simp)
  | strct hT hu h => exact ⟨hT, _, hu, h.typed⟩
  | _ => trivial

theorem HoldsElem.fits {k : Kind} {t : Ty} (h : HoldsElem p k t) : k.fits p t := by
  cases k with
  | slice => exact ⟨_, h.choose_spec.1⟩
  | str => exact .inl h
  | strct => exact h
  | _ => trivial

theorem HoldsScalar.fits {k : Kind} {t : Ty} (h : HoldsScalar p k t) : k.fits p t := by
  cases k with
  | str => exact .inl h
  | slice | strct => cases h
  | _ => trivial

/-- The type of a field of a struct. -/
theorem FieldTypes.lookup {ks : List (String × Kind)} {ts : List (String × Ty)} (h : FieldTypes p ks ts)
    {g : String} {k : Kind} (hf : ks.lookup g = some k) : ∃ t, ts.lookup g = some t ∧ HoldsScalar p k t := by
  obtain ⟨_, _, h⟩ := zero_fields (O := fun _ => False) (m := []) h 0
  obtain ⟨_, _, t, _, _, ht, hk, _⟩ := h.lookup hf
  exact ⟨t, ht, hk⟩

/-- A value with the right type is a value. -/
theorem typed_eval (k : Kind) (n : Nat) (R : Env) (e : Expr) : Le (typed p k n R e) (eval p (n + 1) R e) := by
  rw [eval]
  refine .bind (.refl _) fun o => ?_
  rcases o.type with _ | t
  · exact Le.stuck _
  · simp only [ofOption, pure_bind]
    split
    · exact .refl _
    · exact Le.stuck _

theorem Operand.locate_type {o : Operand} {l : Memory.Place} {t : Ty} {m m' : Store}
    (h : o.locate m = some (.ok (l, t), m')) : o.type = some t := by
  unfold Operand.locate at h
  split at h
  · rw [bind_apply] at h
    split at h <;> cases h
    rfl
  · rw [bind_apply] at h
    split at h
    · cases h
    · cases h
    · rw [bind_apply] at h
      split at h <;> cases h
      rfl
  · cases h
  · rw [bind_apply] at h
    split at h <;> cases h
    rfl
  · cases h

/-- The value of an operand has its type. -/
theorem Operand.read_type {o : Operand} {v : Memory.Val} {t : Ty} {m m' : Store}
    (h : o.read p m = some (.ok (v, t), m')) : o.type = some t := by
  unfold Operand.read at h
  split at h
  · cases h; rfl
  · rw [bind_apply] at h
    split at h
    · cases h
    · cases h
    · split at h
      · cases h; rfl
      · rw [bind_apply] at h
        split at h <;> cases h
        rfl
  · cases h
  · rw [bind_apply] at h
    split at h
    · cases h
    · cases h
    · next hl =>
      dsimp only at h
      rw [bind_apply] at h
      split at h <;> cases h
      exact Operand.locate_type hl

/-- Reading an operand of the kind `k` and going on is like going on with its value. -/
theorem typed_then {k : Kind} {R : Env} {n : Nat} {x : Expr} {α : Type} {g : Operand → M α} {h : TVal → M α}
    (hg : ∀ o t m, o.type = some t → k.fits p t → ∀ r,
      (∃ e m', o.read p m = some (.error e, m') ∧ r = (.error e, m')) ∨
      (∃ v m', o.read p m = some (.ok (v, t), m') ∧ h (v, t) m' = some r) → g o m = some r) :
    Le (typed p k n R x >>= h) (operand p n R x >>= g) := by
  rw [typed, bind_assoc]
  refine .bind (.refl _) fun o m r hr => ?_
  rcases ht : o.type with _ | t <;> simp only [ht, ofOption, pure_bind] at hr
  · cases hr
  split at hr
  · next hk =>
    rw [bind_apply] at hr
    rcases ho : o.read p m with _ | ⟨e | ⟨v, t'⟩, m'⟩ <;> rw [ho] at hr
    · cases hr
    · cases hr; exact hg o t m ht hk _ (.inl ⟨_, _, ho, rfl⟩)
    · obtain rfl : t = t' := Option.some.inj (ht.symm.trans (Operand.read_type ho))
      exact hg o t m ht hk _ (.inr ⟨_, _, ho, hr⟩)
  · cases hr

/-- An expression whose operand is a value or a whole variable agrees also with `typed`. -/
theorem typed_agrees {x : Expr} {k : Kind} {R : Env} {v : Core.Res Eval.Val Eval.Val}
    {P : Store → Eval.Val → TVal → Prop}
    (hr : settled x = true) (hx : ∃ n, Runs P m v (eval p n R x)) (hP : ∀ {m v w}, P m v w → k.fits p w.2) :
    ∃ n, Runs P m v (typed p k n R x) := by
  obtain ⟨n, h⟩ := Runs.up hx (eval_mono R x)
  refine ⟨n, ?_⟩
  rcases v with _ | e | v
  · trivial
  · obtain ⟨e, m', h, he⟩ := h
    refine ⟨e, m', ?_, he⟩
    rw [eval, bind_apply] at h
    rcases ho : operand p n R x m with _ | ⟨e | o, m₁⟩ <;> rw [ho] at h
    · cases h
    · cases h; rw [typed, bind_apply, ho]
    · dsimp only at h
      rcases operand_settled x n hr ho with ⟨v, t, rfl⟩ | ⟨a, t, rfl⟩ | rfl
      · cases h
      · have e : Operand.read p (.place { addr := a } [] t) m₁ =
            (ofOption (load m₁ { addr := a }) >>= fun v => pure (v, t)) m₁ := by
          simp [Operand.read, Operand.locate, partOf, Part.steps, ofRes, bind_apply, Run.reads]
          rcases load m₁ { addr := a } with _ | _ <;> rfl
        rw [e, bind_apply] at h
        rcases hl : load m₁ { addr := a } with _ | v <;> rw [hl] at h <;> cases h
      · cases h
  · obtain ⟨⟨w, t⟩, m', h, hh, hm⟩ := h
    refine ⟨_, m', ?_, hh, hm⟩
    rw [eval, bind_apply] at h
    rcases ho : operand p n R x m with _ | ⟨e | o, m₁⟩ <;> rw [ho] at h
    · cases h
    · cases h
    · rw [typed, bind_apply, ho]
      simp only [Operand.read_type h, ofOption, pure_bind, (hP hh), if_true]
      exact h

/-- Going on with the element `e[i]` is like going on with the values of `e` and `i`. -/
theorem operand_index {R : Env} {n : Nat} {s : Span} {e i : Expr} {k : Kind} {α : Type} {g : Operand → M α} :
    Le (typed p (.slice k) n R e >>= fun w => ofOption (under p w.2) >>= fun u => match u, w.1 with
        | .slice u, .slice r => eval p n R i >>= fun v => asInt v >>= fun i => g (.elem r i [] u)
        | _, _ => stuck)
      (operand p (n + 1) R (.index s e i) >>= g) := by
  rw [operand, bind_assoc]
  refine typed_then fun o t m ht hk r h => ?_
  obtain ⟨u, hu⟩ := hk
  · simp only [ht, hu, ofOption, pure_bind, bind_assoc] at h ⊢
    rw [bind_apply]
    rcases h with ⟨e, m', ho, rfl⟩ | ⟨v, m', ho, h⟩ <;> rw [ho]
    cases v with
    | slice r => simpa only [bind_assoc, pure_bind] using h
    | _ => cases h

theorem steps_field (g : String) : ∀ path : List Part, Part.steps (path ++ [.field g]) =
    (Part.steps path).andThen fun ss => .ok (ss ++ [.field g])
  | [] => rfl
  | .field f :: path => by
    rw [List.cons_append, Part.steps, Part.steps, steps_field g path]
    rcases Part.steps path with _ | _ | _ <;> rfl
  | .at i len :: path => by
    rw [List.cons_append, Part.steps, Part.steps, steps_field g path]
    split
    · rcases Part.steps path with _ | _ | _ <;> rfl
    · rfl

/-- The run `y` gives the field `g`, of the type `t`, of the value that `r` gives, or it has the same panic. -/
def FieldRun (g : String) (t : Ty) (r : Except Panic TVal × Store) (y : Option (Except Panic TVal × Store)) : Prop :=
  match r with
  | (.ok w, m) => ∀ v, w.1.child (.field g) = some v → y = some (.ok (v, t), m)
  | (.error e, m) => y = some (.error e, m)

/-- Reading the field `g` of what is at a location is like reading what is there and taking its field. -/
theorem partOf_field {l : Memory.Place} {path : List Part} {g : String} {t t₁ : Ty} {r : Except Panic TVal × Store}
    (h : (partOf l path >>= fun l => reads (load · l) >>= fun v => pure (v, t)) m = some r) :
    FieldRun g t₁ r ((partOf l (path ++ [.field g]) >>= fun l => reads (load · l) >>= fun v => pure (v, t₁)) m) := by
  unfold partOf at h ⊢
  rw [steps_field]
  rcases hs : Part.steps path with _ | e | ss <;> rw [hs] at h
  · cases h
  · cases h; rfl
  · simp only [ofRes, pure_bind, Core.Res.andThen, Core.Res.ok] at h ⊢
    have read (l : Memory.Place) (t : Ty) : (reads (load · l) >>= fun v => pure (v, t)) m =
        (ofOption (load m l) >>= fun v => pure (v, t)) m := by
      rw [Run.reads, bind_assoc]
      rfl
    rw [read] at h ⊢
    rcases hl : load m { l with path := l.path ++ ss } with _ | v <;> rw [hl] at h
    · cases h
    · cases h
      intro v₁ hc
      have : load m { l with path := l.path ++ (ss ++ [.field g]) } = some v₁ := by
        unfold load at hl ⊢
        dsimp only at hl ⊢
        split at hl
        · rw [← List.append_assoc, Memory.Val.get_append, hl]
          simp [Memory.Val.get, hc]
        · cases hl
      rw [this]
      rfl

/-- The field `g` of an operand is the field of its value, or the same panic. -/
theorem Operand.read_field {o : Operand} {g : String} {t₁ : Ty} {r : Except Panic TVal × Store}
    (h : o.read p m = some r) :
    FieldRun g t₁ r ((o.part p (.field g) t₁ >>= (Operand.read p)) m) := by
  -- An operand that is read before its field is taken.
  have value (hp : o.part p (.field g) t₁ = o.read p >>= fun w =>
      ofOption (w.1.child (.field g)) >>= fun v => pure (.value v t₁)) :
      FieldRun g t₁ r ((o.part p (.field g) t₁ >>= (Operand.read p)) m) := by
    rw [hp, bind_assoc, bind_apply, h]
    obtain ⟨_ | w, m'⟩ := r
    · rfl
    · intro v₁ hc
      simp only [hc, ofOption, pure_bind]
      rfl
  cases o with
  | value v t =>
    refine value ?_
    simp [Operand.part, Operand.read, Part.steps, ofRes, Core.Res.andThen, Core.Res.ok, Memory.Val.get]
  | entry a key t =>
    refine value ?_
    simp [Operand.part, Part.steps, ofRes, Core.Res.andThen, Core.Res.ok, Memory.Val.get]
  | blank => cases h
  | place l path t =>
    simp only [Operand.read, Operand.locate, bind_assoc, pure_bind, Operand.part] at h ⊢
    exact partOf_field h
  | elem a i path t =>
    simp only [Operand.read, Operand.locate, bind_assoc, pure_bind, Operand.part] at h ⊢
    rcases he : Memory.elemPlace a i with _ | e | l <;> rw [he] at h
    · cases h
    · cases h; rfl
    · exact partOf_field h
  | target a path t =>
    cases a with
    | none => cases h; rfl
    | some l =>
      simp only [Operand.read, Operand.locate, bind_assoc, pure_bind, Operand.part] at h ⊢
      exact partOf_field h

/-- The field of an operand has the type of the field. -/
theorem Operand.part_type {o : Operand} {g : String} {t₁ : Ty} {α : Type} {G G' : Operand → M α}
    (h : ∀ o', o'.type = some t₁ → G o' = G' o') :
    (o.part p (.field g) t₁ >>= G) = (o.part p (.field g) t₁ >>= G') := by
  unfold Operand.part
  split <;> simp only [pure_bind, bind_assoc]
  · exact h _ rfl
  · exact h _ rfl
  · exact h _ rfl
  · simp only [h (.value _ t₁) rfl]

/-- `e.g`, when `e` agrees. -/
theorem field_agrees {q : Eval.Program} {f : Nat} {E : Eval.Env} {R : Env} {s : Span} {e : Expr} {g T : String}
    {ks : List (String × Kind)} {k : Kind} (hf : ks.lookup g = some k)
    (h : ∃ n, Evals p O (.strct T ks) m (Eval.eval q f E e) (typed p (.strct T ks) n R e)) :
    ∃ n, Evals p O k m (Eval.eval q f E (.selector s e g)) (typed p k n R (.selector s e g)) := by
  eval_left
  obtain ⟨n, h⟩ := Runs.bind (Q := fun m v w => Has p O m k v w.1 w.2) h (typed_mono _ R e)
    (f := fun v => Core.Res.lift (Eval.fieldOf v g))
    (g := fun _ (w : TVal) => ofOption (under p w.2) >>= fun u => match u with
      | .strct ts => ofOption (ts.lookup g) >>= fun t => ofOption (w.1.child (.field g)) >>= fun v => pure (v, t)
      | _ => stuck) (fun _ _ _ _ => .refl _) fun v ⟨w, t⟩ m' _ hh => by
      cases hh with | @strct _ _ vs ws ts _ _ hu hfs =>
      obtain ⟨v₁, w₁, t₁, hv₁, hw₁, ht₁, _, hh⟩ := hfs.lookup hf
      refine ⟨0, ?_⟩
      simp only [Eval.fieldOf, hv₁, Core.Res.lift]
      exact ⟨(w₁, t₁), m', by simp [hu, ht₁, ofOption, Memory.Val.child, hw₁], hh, List.prefix_refl _⟩
  refine ⟨n + 1, h.le ?_⟩
  conv => arg 2; rw [typed, operand, bind_assoc]
  refine typed_then fun o t m ht hk r h => ?_
  obtain ⟨_, ts, hu, hts⟩ := hk
  obtain ⟨t₁, ht₁, hk₁⟩ := hts.lookup hf
  simp only [ht, hu, ht₁, ofOption, pure_bind] at h ⊢
  rw [Operand.part_type (G' := Operand.read p) fun o' h => by simp only [h, pure_bind, if_pos hk₁.fits]]
  rcases h with ⟨e, m', ho, rfl⟩ | ⟨v, m', ho, h⟩
  · exact Operand.read_field ho
  · rcases hc : v.child (.field g) with _ | v₁ <;> rw [hc] at h
    · cases h
    · rw [← h]
      exact Operand.read_field ho v₁ hc

/-- The byte `i` of the string `w`. -/
def byteOf (p : Program) (n : Nat) (R : Env) (i : Expr) : Memory.Val → M TVal
  | .str a => eval p n R i >>= fun v => asInt v >>= fun i =>
    match if 0 ≤ i then (bytes a)[i.toNat]? else none with
    | some b => pure (.int b.toNat, .num "uint8" false 8)
    | none => throw .indexOutOfRange
  | _ => stuck

/-- `e[i]` for a string `e`, when `e` and `i` agree. -/
theorem byte_agrees {q : Eval.Program} {f : Nat} {E : Eval.Env} {R : Env} {s : Span} {e i : Expr}
    {ki : Kind} (hki : Takes .int ki)
    (h : ∃ n, Evals p O .str m (Eval.eval q f E e) (typed p .str n R e))
    (hi : ∀ {m'}, m <+: m' → ∃ n, Evals p O ki m' (Eval.eval q f E i) (eval p n R i)) :
    ∃ n, Evals p O .byte m (Eval.eval q f E (.index s e i)) (eval p n R (.index s e i)) := by
  eval_left
  obtain ⟨n, h⟩ := Runs.bind (Q := fun m v w => Has p O m .byte v w.1 w.2) h (typed_mono _ R e)
    (f := fun x => (Eval.eval q f E i).andThen fun y => Eval.indexString x y)
    (g := fun n (w : TVal) => ofOption (under p w.2) >>= fun u => match u with
      | .string | .untypedString => byteOf p n R i w.1
      | _ => stuck) (fun w n₁ n₂ le => .bind (.refl _) fun u => by
        have : Le (byteOf p n₁ R i w.1) (byteOf p n₂ R i w.1) := by
          unfold byteOf
          split
          · exact .bind (eval_mono R i le) fun _ => .refl _
          · exact .refl _
        split
        · exact this
        · exact this
        · exact .refl _) fun v ⟨w, t⟩ m' hm hh => by
      cases hh with | @str a _ ht =>
      have run : ∃ n, Evals p O .byte m' ((Eval.eval q f E i).andThen fun y => Eval.indexString (.str a) y)
          (byteOf p n R i (.str a)) := by
        refine Runs.bind (hi hm) (eval_mono R i) (fun _ _ _ _ => .refl _) fun v ⟨w', t'⟩ m'' _ hw => ⟨0, ?_⟩
        obtain ⟨j, rfl, hw'⟩ : ∃ j, v = .int j ∧ w' = .int j := by
          rcases hki with rfl | ⟨_, rfl⟩ | ⟨h, _⟩ <;> first | cases h | skip
          all_goals cases hw <;> exact ⟨_, rfl, rfl⟩
        simp only [asInt, hw', pure_bind, Eval.indexString, show Eval.strBytes a = bytes a from rfl]
        by_cases hj : 0 ≤ j ∧ j.toNat < (bytes a).length
        · rw [dif_pos hj, if_pos hj.1, List.getElem?_eq_getElem hj.2]
          exact ⟨_, m'', rfl, .byte ⟨"uint8", rfl⟩, List.prefix_refl _⟩
        · rw [dif_neg hj]
          have : (if 0 ≤ j then (bytes a)[j.toNat]? else none) = none := by
            split
            · exact List.getElem?_eq_none (by omega)
            · rfl
          rw [this]
          exact ⟨_, m'', rfl, rfl⟩
      rcases ht with ht | rfl
      · have ht : under p t = some .string := ht
        simp only [ht, ofOption, pure_bind]
        exact run
      · simp only [under_untypedString, ofOption, pure_bind]
        exact run
  refine ⟨n + 2, h.le ?_⟩
  conv => arg 2; rw [eval, operand, bind_assoc]
  refine typed_then fun o t m ht hk r h => ?_
  have key : ∀ {v m r}, byteOf p n R i v m = some r → ∃ b, v = .str b ∧
      (eval p n R i >>= fun v => asInt v >>= fun i =>
        (match if 0 ≤ i then (bytes b)[i.toNat]? else none with
          | some b => pure (.value (.int b.toNat) (.num "uint8" false 8))
          | none => throw .indexOutOfRange : M Operand) >>= fun o => o.read p) m = some r := by
    intro v m r h
    cases v with
    | str b =>
      refine ⟨b, rfl, ?_⟩
      refine (?_ : Le (byteOf p n R i (.str b)) _) _ _ h
      refine .bind (.refl _) fun v => .bind (.refl _) fun i => ?_
      split <;> exact .refl _
    | _ => cases h
  rcases hk with hu | hu
  all_goals
    simp only [ht, hu, ofOption, pure_bind, bind_assoc] at h ⊢
    rw [bind_apply]
    rcases h with ⟨e, m', ho, rfl⟩ | ⟨v, m', ho, h⟩ <;> rw [ho]
    obtain ⟨b, rfl, h'⟩ := key h
    simpa only [bind_assoc] using h'

/-- An integer index. -/
theorem Has.index {k : Kind} {v : Eval.Val} {w : Memory.Val} {t : Ty} (hk : Takes .int k)
    (h : Has p O m k v w t) : ∃ j, v = .int j ∧ w = .int j := by
  rcases hk with rfl | ⟨_, rfl⟩ | ⟨h', _⟩
  · cases h; exact ⟨_, rfl, rfl⟩
  · cases h; exact ⟨_, rfl, rfl⟩
  · cases h'

/-- `v` and `w` are a slice of elements of the kind `k`, and its array is that of a slice that `P`
has when they have one. -/
def IsSlice (p : Program) (O : Nat → Prop) (k : Kind) (P : Option Memory.SliceRef → Prop) (m : Store) (v : Eval.Val)
    (w : TVal) : Prop :=
  ∃ vs ws r u t, v = .slice vs ∧ w = (.slice r, t) ∧ under p t = some (.slice u) ∧ HoldsElem p k u ∧ Backing m r ws ∧
    InRange vs.length ∧ HasElems p O m k u vs ws ∧ ∃ r₀, P r₀ ∧ ∀ L, Apart L r₀ → Apart L r

/-- The slice `r[j:]`, in the store of `r`. -/
theorem from_agrees {k : Kind} {P : Option Memory.SliceRef → Prop} {v : Eval.Val} {r : Option Memory.SliceRef} {t : Ty}
    (h : IsSlice p O k P m v (.slice r, t)) (j : Int) :
    Runs (IsSlice p O k P) m (Eval.sliceFromVal v (.int j))
      (ofRes (Memory.reslice r (some j) none none) >>= fun r => pure (.slice r, t)) := by
  obtain ⟨vs, ws, r, u, t, rfl, e, hu, hk, hb, hr, hes, r₀, hr₀, hap⟩ := h
  cases e
  obtain ⟨h1, h2⟩ := hb.from j
  rw [← hes.get.1] at h1 h2
  simp only [Eval.sliceFromVal]
  by_cases hj : 0 ≤ j ∧ j.toNat ≤ vs.length
  · obtain ⟨r', hr', hb'⟩ := h1 hj
    rw [if_pos hj]
    refine ⟨(.slice r', t), m, by simp [hr', ofRes, Core.Res.ok], ⟨_, _, r', u, t, rfl, rfl, hu, hk, hb', ?_,
      hes.drop _, r₀, hr₀, fun L h => (hap L h).reslice hr'⟩, List.prefix_refl _⟩
    simp only [InRange, List.length_drop] at hr ⊢
    omega
  · rw [if_neg hj]
    exact ⟨.sliceOutOfRange, m, by simp [h2 hj, ofRes, Core.Res.fail, bind_apply]⟩

/-- The bound of a slice expression. -/
theorem Runs.up_opt {R : Env} {i : Expr} {x : Core.Res Eval.Val Eval.Val}
    (h : ∃ n, Runs (fun _ v w => ∃ j, v = .int j ∧ w.1 = .int j) m x (eval p n R i)) :
    ∃ n, Runs (fun _ v j => v = .int (j.getD 0)) m x (evalOpt p n R (some i)) := by
  obtain ⟨n, h⟩ := h
  refine ⟨n + 1, ?_⟩
  rw [evalOpt]
  rcases x with _ | e | v
  · trivial
  · obtain ⟨e, m', h⟩ := h
    exact ⟨e, m', by simp [bind_apply, h]⟩
  · obtain ⟨⟨w, t⟩, m', h, ⟨j, rfl, hj⟩, hm⟩ := h
    obtain rfl : w = .int j := hj
    exact ⟨some j, m', by simp [bind_apply, h, asInt], rfl, hm⟩

theorem IsSlice.mono {k : Kind} {P : Option Memory.SliceRef → Prop} {m' : Store} {v : Eval.Val} {w : TVal}
    (h : IsSlice p O k P m v w) (hm : m <+: m') : IsSlice p O k P m' v w := by
  obtain ⟨vs, ws, r, u, t, h1, h2, h3, h4, hb, h5, hes, h⟩ := h
  exact ⟨vs, ws, r, u, t, h1, h2, h3, h4, hb.grow hm, h5, hes.mono (.of_prefix hm), h⟩

/-- `e[i:]` and `e[:]`, when `e` and `i` agree. -/
theorem slice_agrees {q : Eval.Program} {f : Nat} {E : Eval.Env} {R : Env} {s : Span} {e : Expr} {low : Option Expr}
    {k : Kind} {P : Option Memory.SliceRef → Prop} {x : Core.Res Eval.Val Eval.Val}
    (h : ∃ n, Runs (IsSlice p O k P) m (Eval.eval q f E e) (typed p (.slice k) n R e))
    (hi : ∀ {m'}, m <+: m' → ∃ n, Runs (fun _ v j => v = .int (j.getD 0)) m' x (evalOpt p n R low)) :
    ∃ n, Runs (IsSlice p O k P) m ((Eval.eval q f E e).andThen fun v => x.andThen fun y => Eval.sliceFromVal v y)
      (eval p n R (.sliceExpr s e low none)) := by
  obtain ⟨n, h⟩ := Runs.bind (Q := IsSlice p O k P) h (typed_mono _ R e)
    (f := fun v => x.andThen fun y => Eval.sliceFromVal v y)
    (g := fun n (w : TVal) => ofOption (under p w.2) >>= fun u => match u, w.1 with
      | .slice _, .slice r => evalOpt p n R low >>= fun j => evalOpt p (n + 1) R none >>= fun h =>
        ofRes (Memory.reslice r j h none) >>= fun r => pure (.slice r, w.2)
      | _, _ => stuck) (fun w _ _ le => .bind (.refl _) fun u => by
        split
        · exact .bind (Le.of_succ (fun n => (grows p n).evalOpt R low) le) fun _ => by
            simp only [evalOpt]
            exact .refl _
        · exact .refl _) fun v w m' hm hh => by
      obtain ⟨vs, ws, r, u, t, rfl, rfl, hu, _⟩ := id hh
      simp only [hu, ofOption, pure_bind]
      refine Runs.bind (hi hm) (Le.of_succ fun n => (grows p n).evalOpt R low)
        (fun _ _ _ _ => by simp only [evalOpt]; exact .refl _) fun v j m₂ hm₂ e => ⟨0, ?_⟩
      subst e
      simp only [evalOpt, pure_bind]
      have := from_agrees (hh.mono hm₂) (j.getD 0)
      cases j <;> exact this
  refine ⟨n + 3, ?_⟩
  have h := h.le (z := typed p (.slice k) (n + 1) R e >>= fun (w : TVal) => ofOption (under p w.2) >>= fun u => match u, w.1 with
      | .slice _, .slice r => evalOpt p (n + 1) R low >>= fun j => evalOpt p (n + 1) R none >>= fun h =>
        ofRes (Memory.reslice r j h none) >>= fun r => pure (.slice r, w.2)
      | _, _ => stuck) (.bind (typed_mono _ R e (Nat.le_succ _)) fun w => .bind (.refl _) fun u => by
        split
        · exact .bind (Le.of_succ (fun n => (grows p n).evalOpt R low) (Nat.le_succ n)) fun _ => .refl _
        · exact .refl _)
  rw [eval, operand, bind_assoc]
  refine h.le (typed_then fun o t m ht hk r h => ?_)
  obtain ⟨u, hu⟩ := hk
  · simp only [ht, hu, ofOption, pure_bind, bind_assoc] at h ⊢
    rw [bind_apply]
    rcases h with ⟨e, m', ho, rfl⟩ | ⟨v, m', ho, h⟩ <;> rw [ho]
    cases v with
    | slice r => simpa only [bind_assoc, pure_bind, Operand.read] using h
    | _ => cases h

theorem Has.isSlice {k k' : Kind} {v : Eval.Val} {w : Memory.Val} {t : Ty} (h : Has p O m k v w t) (hk : k.Elems k') :
    IsSlice p O k' (fun r => w = .slice r) m v (w, t) :=
  let ⟨vs, ws, r, u, h1, h2, h3, h4, h5, h6, h7⟩ := h.elems hk
  ⟨vs, ws, r, u, t, h1, by rw [h2], h3, h4, h5, h6, h7, r, h2, fun _ h => h⟩

theorem IsSlice.fits {k : Kind} {P : Option Memory.SliceRef → Prop} {v : Eval.Val} {w : TVal} (h : IsSlice p O k P m v w) :
    (Kind.slice k).fits p w.2 :=
  let ⟨_, _, _, u, _, _, h2, hu, _⟩ := h
  h2 ▸ ⟨u, hu⟩

/-- A slice whose array belongs to no variable. -/
theorem IsSlice.has {k : Kind} {v : Eval.Val} {w : TVal} (h : IsSlice p O k (Apart O) m v w) :
    Has p O m (.slice k) v w.1 w.2 :=
  let ⟨_, _, _, _, _, h1, h2, h3, h4, h5, h6, h7, _, h8, h9⟩ := h
  h1 ▸ h2 ▸ .slice h3 h4 h5 h6 h7 (h9 O h8)

/-- An expression with such a value. -/
theorem Evals.isSlice {k : Kind} {v : Core.Res Eval.Val Eval.Val} {y : Nat → M TVal}
    (h : ∃ n, Evals p O (.slice k) m v (y n)) : ∃ n, Runs (IsSlice p O k (Apart O)) m v (y n) :=
  h.imp fun _ h => h.imp fun _ _ ⟨_, _⟩ h => by
    cases h with | slice h1 h2 h3 h4 h5 h6 => exact ⟨_, _, _, _, _, rfl, rfl, h1, h2, h3, h4, h5, _, h6, fun _ h => h⟩

/-- `e[i:]` and `e[:]` for a slice `e` whose array belongs to no variable. -/
theorem slice_has {q : Eval.Program} {f : Nat} {E : Eval.Env} {R : Env} {s : Span} {e : Expr} {low : Option Expr}
    {k : Kind} {x : Core.Res Eval.Val Eval.Val}
    (h : ∃ n, Evals p O (.slice k) m (Eval.eval q f E e) (typed p (.slice k) n R e))
    (hi : ∀ {m'}, m <+: m' → ∃ n, Runs (fun _ v j => v = .int (j.getD 0)) m' x (evalOpt p n R low)) :
    ∃ n, Evals p O (.slice k) m ((Eval.eval q f E e).andThen fun v => x.andThen fun y => Eval.sliceFromVal v y)
      (eval p n R (.sliceExpr s e low none)) :=
  (slice_agrees (Evals.isSlice h) hi).imp fun _ h => h.imp fun _ _ _ h => h.has

open scoped Classical in
/-- `e[i]`, when `e` and `i` agree. -/
theorem index_agrees {q : Eval.Program} {f : Nat} {E : Eval.Env} {R : Env} {s : Span} {e i : Expr}
    {k ki : Kind} {P : Option Memory.SliceRef → Prop} (hki : Takes .int ki)
    (h : ∃ n, Runs (IsSlice p O k P) m (Eval.eval q f E e) (typed p (.slice k) n R e))
    (hi : ∀ {m'}, m <+: m' → ∃ n, Evals p O ki m' (Eval.eval q f E i) (eval p n R i)) :
    ∃ n, Evals p O k m (Eval.eval q f E (.index s e i)) (typed p k n R (.index s e i)) := by
  eval_left
  obtain ⟨n, h⟩ := Runs.bind (Q := fun m v w => Has p O m k v w.1 w.2) h (typed_mono _ R e)
    (f := fun x => (Eval.eval q f E i).andThen fun y => Eval.indexString x y)
    (g := fun n (w : TVal) => ofOption (under p w.2) >>= fun u => match u, w.1 with
      | .slice u, .slice r => eval p n R i >>= fun v => asInt v >>= fun i =>
        ofOption (Operand.elem r i [] u).type >>= fun t => if k.fits p t then (Operand.elem r i [] u).read p else stuck
      | _, _ => stuck) (fun w _ _ le => .bind (.refl _) fun u => by
        split
        · exact .bind (eval_mono R i le) fun _ => .refl _
        · exact .refl _) fun v w m' hm hh => by
      obtain ⟨vs, ws, r, u, t, rfl, rfl, hu, hk, hb, _, hes, _⟩ := hh
      simp only [hu, ofOption, pure_bind, Operand.type, if_pos hk.fits]
      exact elem_agrees hki hb hes (hi hm)
  refine ⟨n + 1, h.le ?_⟩
  refine .trans (.bind (.refl _) fun w => .bind (.refl _) fun u => ?_) (operand_index (s := s))
  split
  · exact .refl _
  · exact .refl _

/-- The type of a slice. -/
theorem Has.under_slice {k k' : Kind} {v : Eval.Val} {w : Memory.Val} {t : Ty} (h : Has p O m k v w t)
    (hk : k.Elems k') : ∃ u, under p t = some (.slice u) :=
  let ⟨_, _, _, u, _, _, hu, _⟩ := h.elems hk
  ⟨u, hu⟩

/-- A string or slice has no type of an array or of a pointer. -/
theorem Has.under_sized {k : Kind} {v : Eval.Val} {w : Memory.Val} {t : Ty} (h : Has p O m k v w t)
    (hk : k.Sized S) : ∃ u, under p t = some u ∧ (∀ n e, u ≠ .array n e) ∧ ∀ e, u ≠ .ptr e := by
  rcases hk with ⟨rfl, _⟩ | ⟨_, hk⟩
  · cases h with | str h =>
    rcases h with h | rfl
    · exact ⟨_, h, by simp, by simp⟩
    · exact ⟨.untypedString, by simp, by simp, by simp⟩
  · obtain ⟨_, h⟩ := h.under_slice hk
    exact ⟨_, h, by simp, by simp⟩

/-- The length of a string or slice is not constant here. -/
theorem constLen_none {R : Env} {x : Expr} (h : ∀ t, staticType p R x = some t → 
      ∃ u, under p t = some u ∧ (∀ n e, u ≠ .array n e) ∧ ∀ e, u ≠ .ptr e) :
    constLen p R x = pure none := by
  unfold constLen
  rcases hs : staticType p R x with _ | t
  · rfl
  · obtain ⟨u, h, h1, h2⟩ := h t hs
    cases u <;> simp_all

/-- Such a call is a conversion. -/
theorem static_call {R : Env} {s : Span} {f : Expr} {args : List Expr} {d : Bool} {t : Ty}
    (h : staticType p R (.call s f args d) = some t) : (∃ a, args = [a]) ∧ calledType p R f = some t := by
  match args with
  | [a] => exact ⟨⟨a, rfl⟩, h⟩
  | [] => cases h
  | _ :: _ :: _ => cases h

theorem calledType_selector (R : Env) (s : Span) (x : Expr) (g : String) : calledType p R (.selector s x g) = none := rfl

theorem calledType_none {R : Env} {s : Span} {g : String} (h : typeOf p (.ident s g) = none) :
    calledType p R (.ident s g) = none := by
  simp [calledType, stripParens, h]

/-- The type of an expression that `Spec/Run.lean` finds without a run is one of its kind. -/
theorem static_kind {q : Eval.Program} {S : Sigs} {f : Nat} (calls : CallsAgree p q S f)
    {Γ : String → Option Kind} {E : Eval.Env} {R : Env} (env : EnvAgrees p O S.start Γ m E R) {e : Expr} {k : Kind}
    (h : Basic S Γ e k) : ∀ {t : Ty}, staticType p R e = some t → ∃ O m v w, Has p O m k v w t := by
  have give : ∀ {k : Kind} {t : Ty}, Holds p k t → ∃ O m v w, Has p O m k v w t := fun h =>
    let ⟨w, _, h⟩ := zero_has (O := O) (m := m) h
    ⟨O, m, _, w, h⟩
  induction h with
  | @var s x k hx hkn =>
    intro t ht
    have := env.2.1 x
    rw [hx] at this
    obtain ⟨_, v, w, a, t', _, ha, _, hh⟩ := this (Kind.copies.ne_nil hkn)
    obtain rfl : t' = t := by simpa [staticType, ha] using ht
    exact ⟨_, _, _, _, hh⟩
  | @name s x k hx hΓ =>
    intro t ht
    have hn := env.2.1 x
    rw [hΓ] at hn
    obtain ⟨v, w, t', n, _, h⟩ := calls.1.1 x k hx
    obtain ⟨hh, h⟩ := h m O env.1.1 env.1.2
    have h := h s R hn.2
    obtain ⟨a, ha⟩ : ∃ a, R.find x = some (a, t) := by
      simpa [staticType] using ht
    have : t' = t := by
      match n with
      | 0 => cases h
      | 1 => cases h
      | n + 2 =>
        rw [eval] at h
        unfold operand at h
        by_cases hx : x = "_"
        · simp [hx, Operand.read, bind_apply] at h
        · rcases hl : load m { addr := a } with _ | v'
          · simp [hx, ha, bind_apply, Operand.read, Operand.locate, partOf, Part.steps, ofRes, reads, ofOption, hl] at h
            cases (show (none : Option (Except Panic TVal × Store)) = _ from h)
          · simp [hx, ha, bind_apply, Operand.read, Operand.locate, partOf, Part.steps, ofRes, reads, ofOption, hl] at h
            exact h.2.symm
    exact ⟨_, _, _, _, this ▸ hh⟩
  | paren _ ih => exact fun ht => ih (by simpa [staticType] using ht)
  | @field s e f T ks k _ hf ih =>
    intro t ht
    simp only [staticType] at ht
    rcases hs : staticType p R e with _ | t' <;> simp only [hs, Option.bind_eq_bind, Option.bind_none, Option.bind_some, reduceCtorEq] at ht
    obtain ⟨_, _, _, _, hh⟩ := ih hs
    cases hh with | @strct _ _ _ _ ts _ _ hu hfs =>
    obtain ⟨_, _, t₁, _, _, ht₁, _, hh⟩ := hfs.lookup hf
    obtain rfl : t₁ = t := by simpa [hu, ht₁] using ht
    exact ⟨_, _, _, _, hh⟩
  | @pointField s s' x f T ks _ k hx hf =>
    intro t ht
    have := env.2.1 x
    rw [hx] at this
    obtain ⟨_, _, _, a, t', _, ha, _, hh⟩ := this (by simp)
    cases hh with | point h hu _ hfs =>
    subst h
    obtain ⟨_, _, t₁, _, _, ht₁, _, hh⟩ := hfs.lookup hf
    obtain rfl : t₁ = t := by simpa [staticType, ha, under_ptr, hu, ht₁] using ht
    exact ⟨_, _, _, _, hh⟩
  | @index s s' x i kx k ki hx hkx =>
    intro t ht
    have := env.2.1 x
    rw [hx] at this
    obtain ⟨_, _, _, a, t', _, ha, _, hh⟩ := this hkx.ne_nil
    obtain ⟨_, _, _, u, _, _, hu, hk, _⟩ := hh.elems hkx
    obtain rfl : u = t := by simpa [staticType, ha, hu] using ht
    exact give hk.holds
  | @indexFrom | @indexAll => intro t ht; simp [staticType] at ht
  | @indexOf s e i k ki _ _ _ ih =>
    intro t ht
    simp only [staticType] at ht
    rcases hs : staticType p R e with _ | t' <;> simp only [hs, Option.bind_eq_bind, Option.bind_none, Option.bind_some, reduceCtorEq] at ht
    obtain ⟨_, _, _, _, hh⟩ := ih hs
    obtain ⟨_, _, _, u, _, _, hu, hk, _⟩ := hh.elems (.inl rfl)
    obtain rfl : u = t := by simpa [hu] using ht
    exact give hk.holds
  | @byteAt s e i ki _ _ _ ih =>
    intro t ht
    simp only [staticType] at ht
    rcases hs : staticType p R e with _ | t' <;> simp only [hs, Option.bind_eq_bind, Option.bind_none, Option.bind_some, reduceCtorEq] at ht
    obtain ⟨_, _, _, _, hh⟩ := ih hs
    cases hh with | str h =>
    rcases h with h | rfl
    · have h : under p t' = some .string := h
      simp [h] at ht
    · simp at ht
  | @len _ s' _ _ _ hS =>
    intro t ht
    obtain ⟨_, _, _, hT, hN, _⟩ := calls.2.2.1 hS
    have hty : typeOf p (.ident s' "len") = none := by
      simp only [typeOf, typeFuel, typeAt, hT, hN]; rfl
    cases (calledType_none hty).symm.trans (static_call ht).2
  | @lenOf _ s' _ _ hS =>
    intro t ht
    obtain ⟨_, _, _, hT, hN, _⟩ := calls.2.2.1 hS
    have hty : typeOf p (.ident s' "len") = none := by
      simp only [typeOf, typeFuel, typeAt, hT, hN]; rfl
    cases (calledType_none hty).symm.trans (static_call ht).2
  | @convert s s' T e k k' hS hΓ =>
    intro t ht
    obtain ⟨_, _, hT, _⟩ := calls.2.2.2.2.2.2.2.1 T k hS
    obtain ⟨t', hT, hk⟩ := hT s'
    simp only [staticType, calledType, stripParens, hT] at ht
    split at ht
    · cases ht
    · obtain rfl := Option.some.inj ht
      exact give hk.holds
  | @call s s' g args ks ks' k hS =>
    intro t ht
    obtain ⟨_, _, _, hT, _⟩ := calls.2.2.2.2.2.2.2.2 g ks [k] hS
    cases (calledType_none (hT s')).symm.trans (static_call ht).2
  | @method | @reader =>
    intro t ht
    cases (calledType_selector ..).symm.trans (static_call ht).2
  | @errorsNew =>
    intro t ht
    cases (calledType_selector ..).symm.trans (static_call ht).2
  | @keyed s s' T _ _ _ _ _ hS =>
    intro t ht
    obtain ⟨t', hT, hh⟩ := (calls.2.1 T _ hS).2.2 s'
    obtain rfl : t' = t := by simpa [staticType, hT] using ht
    exact give hh
  | @listed s s' T _ _ _ hS =>
    intro t ht
    obtain ⟨t', hT, hh⟩ := (calls.2.1 T _ hS).2.2 s'
    obtain rfl : t' = t := by simpa [staticType, hT] using ht
    exact give hh
  | @slice s s' te es k ks' hS =>
    intro t ht
    obtain ⟨u, hT, hk⟩ := (calls.2.2.2.2.1.1 te k hS).2 s'
    obtain rfl : .slice u = t := by simpa [staticType, hT] using ht
    exact give ⟨u, by simp [under, under.go, typeFuel], hk⟩
  | @sliceKeyed s s' te es ps k ks' hS =>
    intro t ht
    obtain ⟨u, hT, hk⟩ := (calls.2.2.2.2.1.1 te k hS).2 s'
    obtain rfl : .slice u = t := by simpa [staticType, hT] using ht
    exact give ⟨u, by simp [under, under.go, typeFuel], hk⟩
  | make _ _ _ hks h1 =>
    intro t ht
    obtain ⟨_, h⟩ := (static_call ht).1
    obtain rfl := (List.cons.inj h).2
    rcases hks with rfl | rfl <;> simp at h1
  | errorf => intro t ht; cases ht
  | _ => intro t ht; simp [staticType] at ht

/-- `len(e)`, when `e` agrees. -/
theorem len_agrees {q : Eval.Program} {S : Sigs} {f : Nat} (calls : CallsAgree p q S f) {E : Eval.Env} {R : Env}
    {s s' : Span} {e : Expr} {k : Kind} (hS : S.len = true) (hE : E.lookup "len" = none)
    (hR : R.find "len" = p.globals.lookup "len") (hc : constLen p R e = pure none)
    (h : ∃ n, Evals p O k m (Eval.eval q f E e) (eval p n R e)) (hk : k.Sized S) :
    ∃ n, Evals p O .int m (Eval.eval q f E (.call s (.ident s' "len") [e] false))
      (eval p n R (.call s (.ident s' "len") [e] false)) := by
  obtain ⟨hw, hb, hf, hT, hN, hG, hlim⟩ := calls.2.2.1 hS
  eval_left
  simp only [hE, hb, Option.isSome_none, Bool.false_eq_true, if_false]
  have hty : typeOf p (.ident s' "len") = none := by
    simp only [typeOf, typeFuel, typeAt, hT, hN]; rfl
  refine Runs.shift (y := fun n => eval p n R e >>= fun w => ofOption (under p w.2) >>= fun u =>
    (match w.1, u with
      | .str s, _ => pure [(.int (tolean.Go.bytes s).length, .num "int" true 64)]
      | .slice s, _ => pure [(.int (Memory.sliceLen s), .num "int" true 64)]
      | .array vs, _ => pure [(.int vs.length, .num "int" true 64)]
      | .map a, _ => reads (Memory.mapLen · a) >>= fun n => pure [(.int n, .num "int" true 64)]
      | _, _ => stuck) >>= fun vs => (match vs with
      | [(v, t)] => pure (.value v t)
      | _ => stuck) >>= fun o : Operand => o.read p) ?_ 4 fun n => ?_
  · refine Runs.bind h (eval_mono R e) (fun _ _ _ _ => .refl _) fun v ⟨w, t⟩ m' _ hh => ⟨0, ?_⟩
    rcases hk with ⟨rfl, hk⟩ | ⟨_, hk⟩
    · cases hh with | @str a _ hu =>
      have hu : ∃ u, under p t = some u := by
        rcases hu with h | rfl
        · exact ⟨_, h⟩
        · exact ⟨.untypedString, by simp⟩
      obtain ⟨u, hu⟩ := hu
      simp only [Eval.applyBuiltin, hlim hk, Option.all_some, decide_eq_true_eq]
      split
      · next hr =>
        refine ⟨(.int (bytes a).length, .num "int" true 64), m', by simp [hu, ofOption, Operand.read], ?_, List.prefix_refl _⟩
        have hr : (bytes a).length ≤ 2 ^ 63 - 1 := hr
        exact .int ⟨"int", rfl⟩ (by unfold InRange; omega)
      · trivial
    obtain ⟨vs, ws, r, u, rfl, rfl, hu, _, hbk, hr, hes⟩ := hh.elems hk
    refine ⟨(.int ws.length, .num "int" true 64), m', by simp [hu, ofOption, hbk.length, Operand.read], ?_, List.prefix_refl _⟩
    rw [← hes.get.1]
    exact .int ⟨"int", rfl⟩ hr
  · rw [eval, operand, call]
    simp only [stripParens, hR, hG, hf, hty, hN, Option.isSome_none, Bool.false_eq_true, if_false]
    rw [builtin]
    simp only [hw, basicType, ofOption, hc, pure_bind, bind_assoc]
    refine congrArg _ (funext fun w => congrArg _ (funext fun u => ?_))
    rcases w with ⟨_ | _ | _ | _ | _ | _ | _ | _ | _, _⟩ <;> rfl

/-- A conversion in `Spec/Eval.lean` keeps the value. -/
theorem apply_convert {b : Eval.Builtin} {k k' : Kind} {lim : Option Nat} {v : Eval.Val} {w : Memory.Val} {t : Ty}
    (hb : b = .toInt ∨ b = .toInt64 ∨ ∃ u, b = .convert u ∧ (u = "string" → k = .str))
    (hk : Takes k k' ∨ k = .int ∧ k' = .byte) (h : Has p O m k' v w t) : Eval.applyBuiltin lim b v = some v := by
  rcases hb with rfl | rfl | ⟨u, rfl, hu⟩
  · rfl
  · rfl
  · simp only [Eval.applyBuiltin]
    split
    · next e =>
      obtain rfl := hu (by simpa using e)
      obtain rfl : k' = .str := by simpa [Takes] using hk
      cases h
      rfl
    · rfl

/-- `T(e)`, when `e` agrees. -/
theorem convert_agrees {q : Eval.Program} {S : Sigs} {f : Nat} (calls : CallsAgree p q S f)
    {Γ : String → Option Kind} {E : Eval.Env} {R : Env} (env : EnvAgrees p O S.start Γ m E R) {s s' : Span}
    {T : String} {e : Expr} {k k' : Kind} (hS : S.convs T = some k) (hΓ : Γ T = none)
    (hk : Takes k k' ∨ k = .int ∧ k' = .byte) (h : ∃ n, Evals p O k' m (Eval.eval q f E e) (eval p n R e)) :
    ∃ n, Evals p O k m (Eval.eval q f E (.call s (.ident s' T) [e] false))
      (eval p n R (.call s (.ident s' T) [e] false)) := by
  obtain ⟨hG, hF, hT, hke, b, hb, hbk⟩ := calls.2.2.2.2.2.2.2.1 T k hS
  obtain ⟨t, hT, ht⟩ := hT s'
  have hn := env.2.1 T
  rw [hΓ] at hn
  eval_left
  simp only [hn.1, hb, Option.isSome_none, Bool.false_eq_true, if_false]
  have hE : ∀ {v w t' m}, Has p O m k' v w t' → Eval.applyBuiltin q.lengthLimit b v = some v := apply_convert hbk hk
  have hC : ∀ {v w t' m}, Has p O m k' v w t' → convert p t (w, t') = some (w, t) ∧ Has p O m k v w t := by
    intro v w t' m h
    rcases hk with (rfl | ⟨rfl, rfl⟩ | ⟨rfl, _⟩) | ⟨rfl, rfl⟩
    · refine ⟨?_, h.typed_scalar ht⟩
      cases h with
      | int h hr =>
        obtain ⟨_, h⟩ := h
        obtain ⟨_, ht⟩ := id ht
        simp [convert, h, ht, wrap_eq_wrap64, wrap64_eq hr]
      | bool h =>
        have ht : under p t = some .bool := ht
        rcases h with h | rfl
        · have h : under p t' = some .bool := h
          simp [convert, h, ht]
        · simp [convert, ht]
      | str h =>
        have ht : under p t = some .string := ht
        rcases h with h | rfl
        · have h : under p t' = some .string := h
          simp [convert, h, ht]
        · simp [convert, ht]
      | @byte b _ h =>
        obtain ⟨_, h⟩ := h
        obtain ⟨_, ht⟩ := id ht
        have := b.toNat_lt
        have : (b.toNat : Int) % 256 = b.toNat := by omega
        simp [convert, h, ht, wrap, this]
      | err => exact absurd rfl hke
      | _ => exact ht.elim
    · cases h with | const hr =>
      obtain ⟨_, hu⟩ := id ht
      exact ⟨by simp [convert, hu, assignable_int ht hr], .int ht hr⟩
    · exact absurd rfl hke
    · cases h with | @byte b _ h =>
      obtain ⟨_, h⟩ := h
      obtain ⟨_, hu⟩ := id ht
      have := b.toNat_lt
      have hr : InRange b.toNat := by unfold InRange; omega
      exact ⟨by simp [convert, h, hu, wrap_eq_wrap64, wrap64_eq hr], .int ht hr⟩
  refine Runs.shift (y := fun n => eval p n R e >>= fun v => ofOption (convert p t v)) ?_ 3 fun n => ?_
  · have run : ∃ n, Evals p O k m ((Eval.eval q f E e).andThen fun x => Core.Res.lift (Eval.applyBuiltin q.lengthLimit b x))
        (eval p n R e >>= fun v => ofOption (convert p t v)) :=
      Runs.bind h (eval_mono R e) (fun _ _ _ _ => .refl _) fun v ⟨w, t'⟩ m' _ hh => by
        obtain ⟨h1, h2⟩ := hC hh
        refine ⟨0, ?_⟩
        rw [hE hh]
        exact ⟨(w, t), m', by simp [h1, ofOption], h2, List.prefix_refl _⟩
    rcases hbk with rfl | rfl | ⟨u, rfl, _⟩ <;> exact run
  · rw [eval, operand, call]
    simp only [stripParens, hn.2, hG, hF, hT, Option.isSome_none, Bool.false_eq_true, if_false, bind_assoc, pure_bind]
    refine congrArg _ (funext fun v => ?_)
    rcases convert p t v with _ | _ <;> rfl

/-- A method call evaluates the receiver first, and then the arguments. -/
theorem call_method {R : Env} {n : Nat} {s s' : Span} {x : Expr} {T g : String} {fs : List (String × Kind)}
    {args : List Expr} {fn : Func} (hn : errorCall p R x g args = none) (hg : p.methods.lookup (T, g) = some (false, fn)) :
    Le (typed p (.strct T fs) n R x >>= fun w => evalMulti p n R args >>= fun ws => invoke p n fn (w :: ws) false)
      (call p (n + 1) R (.call s (.selector s' x g) args false)) := by
  rw [call]
  simp only [stripParens, hn]
  refine typed_then fun o t m ht hk r h => ?_
  obtain hk : methodBase t = some (T, false) := by obtain ⟨rfl, _⟩ := hk; rfl
  simp only [ht, hk, hg, Option.bind_eq_bind, Option.bind_some, ofOption, pure_bind]
  rw [bind_apply]
  rcases h with ⟨e, m', ho, rfl⟩ | ⟨v, m', ho, h⟩ <;> rw [ho]
  exact h

/-- A method call, when the receiver and the arguments agree. -/
theorem method_agrees {q : Eval.Program} {S : Sigs} {f : Nat} (calls : CallsAgree p q S f)
    {Γ : String → Option Kind} {E : Eval.Env} {R : Env} (env : EnvAgrees p O S.start Γ m E R) {s s' : Span}
    {x : Expr} {T g : String} {fs : List (String × Kind)} {args : List Expr} {as rs : List Kind}
    (hS : S.methods T g = some (.strct T fs :: as, rs)) (hC : S.Callable (Eval.methodName T g))
    (hr : Eval.pkgName x = false)
    (hx : ∃ n, Evals p O (.strct T fs) m (Eval.eval q f E x) (typed p (.strct T fs) n R x))
    (ha : ∀ {m'}, EnvAgrees p O S.start Γ m' E R →
      ∃ n, Runs (fun m => Vals p O m as) m' (Eval.evalList q f E args) (evalMulti p n R args)) :
    ∃ n, Runs (Returns p O rs) m (Eval.eval q f E (.call s (.selector s' x g) args false))
      (call p n R (.call s (.selector s' x g) args false)) := by
  obtain ⟨hq, hw, hs, fn, hfn, hcall⟩ := calls.2.2.2.2.2.2.1.1 T g _ rs hS
  obtain ⟨ss, hss, hsh⟩ := env.passed hC hs
  have hn : Eval.pkgCall q E x g args = none := by
    unfold Eval.pkgCall
    split
    · simp_all [Eval.pkgName]
    · rfl
  have hn' : errorCall p R x g args = none := by
    unfold errorCall
    split
    · split
      · rfl
      · split <;> simp_all [Eval.pkgName]
    · rfl
  have hE : Eval.eval q f E (.call s (.selector s' x g) args false) =
      (Eval.eval q f E x).andThen fun v => (Eval.evalList q f E args).andThen fun vs =>
        applyFunc q f (Eval.methodName T g) (ss.map (·.2) ++ v :: vs) := by
    eval_left
    simp only [hn, hq, hw, Bool.false_eq_true, if_false]
    rw [callFunc_eq q f E _ _ hss, Eval.evalList]
    rcases Eval.eval q f E x with _ | _ | v
    · rfl
    · rfl
    · rcases Eval.evalList q f E args with _ | _ | vs <;> rfl
  rw [hE]
  have mono : ∀ w, Mono fun n => evalMulti p n R args >>= fun ws => invoke p n fn (w :: ws) false :=
    fun w _ _ le => .bind (Le.of_succ (fun n => (grows p n).evalMulti R args) le)
      fun ws => Le.of_succ (fun n => (grows p n).invoke fn _ false) le
  obtain ⟨n, h⟩ := Runs.bind hx (typed_mono _ R x) (Q := Returns p O rs)
    (g := fun n w => evalMulti p n R args >>= fun ws => invoke p n fn (w :: ws) false) mono
    fun v w m' hm hh => Runs.bind (ha (env.mono hm)) (Le.of_succ fun n => (grows p n).evalMulti R args)
      (g := fun n ws => invoke p n fn (w :: ws) false)
      (fun ws _ _ le => Le.of_succ (fun n => (grows p n).invoke fn _ false) le)
      fun vs ws m₂ hm₂ hvs => hcall ss (v :: vs) (w :: ws) m₂ O (env.1.1.grow (hm.trans hm₂))
        (env.1.2.grow (hm.trans hm₂).length_le) (hsh (hm.trans hm₂)) (.cons (.inl rfl) (hh.mono (.of_prefix hm₂)) hvs)
  exact ⟨n + 1, h.le (call_method hn' hfn)⟩

theorem load_var {a : Nat} {w : Memory.Val} : load m { addr := a } = some w ↔ m[a]? = some (.var w) := by
  unfold load
  dsimp only
  split
  · next v h => simp [h, Memory.Val.get]
  · next h =>
    constructor
    · intro h; cases h
    · intro h'; exact absurd h' (h w)

theorem Has.fewer {k : Kind} {v : Eval.Val} {w : Memory.Val} {t : Ty} {O' : Nat → Prop}
    (h : Has p O' m k v w t) (hk : k.copies) (ho : ∀ a, O a → O' a) : Has p O m k v w t := by
  have fields : ∀ {ks vs ws ts}, HasFields p O' m ks vs ws ts → HasFields p O m ks vs ws ts := by
    intro ks
    induction ks with
    | nil => intro _ _ _ h; cases h; exact .nil
    | cons _ _ ih =>
      intro _ _ _ h
      cases h with | cons ht hv h => exact .cons ht (hv.any ht.scalar m) (ih h)
  cases h with
  | int h1 h2 => exact .int h1 h2
  | const h => exact .const h
  | bool h => exact .bool h
  | str h => exact .str h
  | byte h => exact .byte h
  | err => exact .err
  | nil => exact .nil
  | strct hT hu h => exact .strct hT hu (fields h)
  | slice hu ht hb hr h ha => exact .slice hu ht hb hr (h.share ht (.fewer ho)) fun s hs hn => ha s hs (ho _ hn)
  | owned | held | point => cases hk

theorem Results.fewer {O' : Nat → Prop} {ks : List Kind} {vs : List Eval.Val} {ws : List TVal}
    (h : Results p O' m ks vs ws) (hk : ∀ k ∈ ks, k.copies) (ho : ∀ a, O a → O' a) :
    Results p O m ks vs ws := by
  induction h with
  | nil => exact .nil
  | cons hv _ ih =>
    exact .cons (hv.fewer (hk _ List.mem_cons_self) ho) (ih fun k h => hk k (List.mem_cons_of_mem _ h))

/-- More addresses can belong to variables, when none of the new ones is an array. -/
theorem Has.widen {O' : Nat → Prop} {k : Kind} {v : Eval.Val} {w : Memory.Val} {t : Ty} (h : Has p O m k v w t)
    (h1 : ∀ d, O d → O' d) (h2 : ∀ d es, m[d]? = some (.var (.array es)) → O' d → O d) : Has p O' m k v w t := by
  have hs : Shares O m O' m := fun a es hn ha => ⟨fun h => hn (h2 a es ha h), ha⟩
  have back : ∀ {r : Memory.SliceRef} {ws}, Backing m (some r) ws → O' r.array.addr → O r.array.addr :=
    fun ⟨_, _, _, _, h, _⟩ => h2 _ _ h
  cases h with
  | int h1 h2 => exact .int h1 h2
  | const h => exact .const h
  | bool h => exact .bool h
  | str h => exact .str h
  | byte h => exact .byte h
  | err => exact .err
  | nil => exact .nil
  | strct hT hu h => exact .strct hT hu (h.any m)
  | slice hu ht hb hr h ha =>
    exact .slice hu ht hb hr (h.share ht hs) fun s hs hn => ha s hs (back (hs ▸ hb) hn)
  | owned hu ht hb hr h hw =>
    exact .owned hu ht hb hr (h.share ht hs) fun s hs => let ⟨h3, h4⟩ := hw s hs; ⟨h1 _ h3, h4⟩
  | held hu ht hb hr h hw =>
    exact .held hu ht hb hr (h.share ht hs) fun s hs => let ⟨h3, h4⟩ := hw s hs; ⟨h1 _ h3, h4⟩
  | point ht hu hc h hO => exact .point ht hu hc (h.any m) (h1 _ hO)

theorem Vals.widen {O' : Nat → Prop} {ks : List Kind} {vs : List Eval.Val} {ws : List TVal} (h : Vals p O m ks vs ws)
    (h1 : ∀ d, O d → O' d) (h2 : ∀ d es, m[d]? = some (.var (.array es)) → O' d → O d) : Vals p O' m ks vs ws := by
  induction h with
  | nil => exact .nil
  | cons hk hv _ ih => exact .cons hk (hv.widen h1 h2) ih

theorem Shared.widen {O' : Nat → Prop} {Γ : List (String × Kind)} (h : Shared p O m Γ E)
    (h1 : ∀ d, O d → O' d) (h2 : ∀ d es, m[d]? = some (.var (.array es)) → O' d → O d) : Shared p O' m Γ E :=
  ⟨h.names, h.nodup, fun hx =>
    let ⟨a1, a2, v, w, a, t, a3, a4, a5, a6, a7⟩ := h.value hx
    ⟨a1, a2, v, w, a, t, a3, a4, a5, a6.widen h1 h2, a7⟩⟩

/-- `x.g(…)` for a method that `Spec/Run.lean` calls with the pointer in `x`. -/
theorem call_pointer {R : Env} {n : Nat} {s s' s'' : Span} {x T g : String} {a c : Nat} {args : List Expr} {fn : Func}
    (hn : errorCall p R (.ident s'' x) g args = none) (hg : p.methods.lookup (T, g) = some (true, fn))
    (hx : operand p (n + 1) R (.ident s'' x) m = some (.ok (.place { addr := a } [] (.ptr (.named T))), m))
    (hl : load m { addr := a } = some (.ptr (some { addr := c }))) :
    call p (n + 2) R (.call s (.selector s' (.ident s'' x) g) args false) m =
      (evalMulti p (n + 1) R args >>= fun ws => invoke p (n + 1) fn ((.ptr (some { addr := c }), .ptr (.named T)) :: ws) false) m := by
  rw [call]
  simp only [stripParens, hn]
  rw [bind_apply, hx]
  simp [Operand.type, methodBase, hg, ofOption, bind_apply, Operand.read, Operand.locate, partOf, Part.steps, ofRes,
    reads, hl]

/-- The same for a variable that holds the struct: the call passes a pointer to it. -/
theorem call_address {R : Env} {n : Nat} {s s' s'' : Span} {x T g : String} {c : Nat} {args : List Expr} {fn : Func}
    (hn : errorCall p R (.ident s'' x) g args = none) (hg : p.methods.lookup (T, g) = some (true, fn))
    (hx : operand p (n + 1) R (.ident s'' x) m = some (.ok (.place { addr := c } [] (.named T)), m)) :
    call p (n + 2) R (.call s (.selector s' (.ident s'' x) g) args false) m =
      (evalMulti p (n + 1) R args >>= fun ws => invoke p (n + 1) fn ((.ptr (some { addr := c }), .ptr (.named T)) :: ws) false) m := by
  rw [call]
  simp only [stripParens, hn]
  rw [bind_apply, hx]
  simp [Operand.type, methodBase, hg, ofOption, bind_apply, Operand.locate, partOf, Part.steps, ofRes]

/-- The struct of the variable `x`, at `c`, while a method reads it through a pointer. The
method can treat the addresses `O'` as those of variables. -/
theorem EnvAgrees.lent {S : Sigs} {Γ : String → Option Kind} {E : Eval.Env} {R : Env}
    (env : EnvAgrees p O S.start Γ m E R) {x T : String} {fs : List (String × Kind)} (h : S.Readable Γ x T fs) :
    ∃ (xs : List (String × Eval.Val)) (c : Nat) (O' : Nat → Prop) (r : Nat × Ty), E.lookup x = some (.strct xs) ∧
      R.find x = some r ∧ O' c ∧ (∀ d, O d → O' d) ∧
      (∀ {n s₁ s₂ s₃ g args fn}, errorCall p R (.ident s₃ x) g args = none → p.methods.lookup (T, g) = some (true, fn) →
        call p (n + 2) R (.call s₁ (.selector s₂ (.ident s₃ x) g) args false) m =
          (evalMulti p (n + 1) R args >>= fun ws =>
            invoke p (n + 1) fn ((.ptr (some { addr := c }), .ptr (.named T)) :: ws) false) m) ∧
      ∀ {m₁}, m <+: m₁ → (∀ d es, m₁[d]? = some (.var (.array es)) → O' d → O d) ∧ S.start.Fits O' m₁ ∧
        Lent p O' m₁ T fs c xs := by
  have hv := env.2.1 x
  rcases h with ⟨ac, hx⟩ | ⟨hx, hsh⟩
  · rw [hx] at hv
    obtain ⟨hne, v, w, a, t, hE, hR, hl, hh⟩ := hv (by simp)
    cases hh with | @point _ _ _ xs ws ts _ c ht hu hc hf hO =>
    subst ht
    refine ⟨xs, c, O, _, hE, hR, hO, fun _ h => h, fun {n _ _ s₃ _ _ _} h1 h2 => ?_, fun hm => ?_⟩
    · exact call_pointer h1 h2 (by unfold operand; simp [hne, hR]) hl
    · refine ⟨fun _ _ _ h => h, env.1.2.grow hm.length_le, ws, ts, hu, ?_, hf.any _⟩
      obtain ⟨l, rfl⟩ := hm
      rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hc).1, hc]
  · rw [hx] at hv
    obtain ⟨hne, v, w, c, t, hE, hR, hl, hh⟩ := hv (by simp)
    cases hh with | @strct _ _ xs ws ts _ hT hu hf =>
    subst hT
    refine ⟨xs, c, fun d => O d ∨ d = c, _, hE, hR, .inr rfl, fun _ h => .inl h,
      fun {n _ _ s₃ _ _ _} h1 h2 => ?_, fun hm => ?_⟩
    · exact call_address h1 h2 (by unfold operand; simp [hne, hR])
    · have hc₁ := load_var.mp (load_prefix hm hl)
      refine ⟨fun d es hd h => h.resolve_right (by rintro rfl; rw [hc₁] at hd; cases hd), fun d hd => ?_,
        ws, ts, hu, hc₁, hf.any _⟩
      rcases hd with hd | rfl
      · exact env.1.2.grow hm.length_le d hd
      · exact ⟨env.2.2.2 x _ _ hsh hx (by simp) hR, (List.getElem?_eq_some_iff.mp hc₁).1⟩

/-- A call of a method that only reads the struct behind its receiver. -/
theorem reader_agrees {q : Eval.Program} {S : Sigs} {f : Nat} (calls : CallsAgree p q S f)
    {Γ : String → Option Kind} {E : Eval.Env} {R : Env} (env : EnvAgrees p O S.start Γ m E R) {s s' s'' : Span}
    {x T g : String} {fs : List (String × Kind)} {args : List Expr} {as rs : List Kind}
    (hS : S.readers T g = some (fs, as, rs)) (hC : S.Callable (Eval.methodName T g)) (hx : S.Readable Γ x T fs)
    (ha : ∃ n, Runs (fun m => Vals p O m as) m (Eval.evalList q f E args) (evalMulti p n R args)) :
    ∃ n, Runs (Returns p O rs) m (Eval.eval q f E (.call s (.selector s' (.ident s'' x) g) args false))
      (call p n R (.call s (.selector s' (.ident s'' x) g) args false)) := by
  obtain ⟨hq, hw, hs, hcop, fn, hfn, hcall⟩ := calls.2.2.2.2.2.2.1.2.2.1 T g fs as rs hS
  obtain ⟨ss, hss, hsh⟩ := env.passed hC hs
  obtain ⟨xs, c, O', _, hE, hfind, hO, hsub, hrun, hlent⟩ := env.lent hx
  have hn : Eval.pkgCall q E (.ident s'' x) g args = none := by simp [Eval.pkgCall, hE]
  have hn' : errorCall p R (.ident s'' x) g args = none := by simp [errorCall, hfind]
  have hev : Eval.eval q f E (.call s (.selector s' (.ident s'' x) g) args false) =
      (Eval.evalList q f E args).andThen fun vs =>
        applyFunc q f (Eval.methodName T g) (ss.map (·.2) ++ .strct xs :: vs) := by
    eval_left
    simp only [hn, hq, hw, Bool.false_eq_true, if_false]
    rw [callFunc_eq q f E _ _ hss, Eval.evalList]
    eval_left
    simp only [Eval.evalIdent, hE]
    rcases Eval.evalList q f E args with _ | _ | vs <;> rfl
  rw [hev]
  obtain ⟨n, h⟩ := Runs.bind (Q := Returns p O rs) ha (Le.of_succ fun n => (grows p n).evalMulti R args)
    (g := fun n ws => invoke p n fn ((.ptr (some { addr := c }), .ptr (.named T)) :: ws) false)
    (fun ws _ _ le => Le.of_succ (fun n => (grows p n).invoke fn _ false) le)
    (f := fun vs => applyFunc q f (Eval.methodName T g) (ss.map (·.2) ++ .strct xs :: vs))
    fun vs ws m₁ hm hv => by
      obtain ⟨hback, hfits, hl⟩ := hlent hm
      obtain ⟨n, h⟩ := hcall ss xs vs ws m₁ O' c (env.1.1.grow hm) hfits ((hsh hm).widen hsub hback) hO hl
        (hv.widen hsub hback)
      exact ⟨n, h.ofReader.imp fun _ _ _ ⟨vs, hv, hr⟩ => ⟨vs, hv, hr.fewer hcop hsub⟩⟩
  refine ⟨n + 2, ?_⟩
  have h := h.le (z := fun m => (evalMulti p (n + 1) R args >>= fun ws =>
      invoke p (n + 1) fn ((.ptr (some { addr := c }), .ptr (.named T)) :: ws) false) m)
    (.bind (Le.of_succ (fun n => (grows p n).evalMulti R args) (Nat.le_succ n))
      fun ws => Le.of_succ (fun n => (grows p n).invoke fn _ false) (Nat.le_succ n))
  unfold Runs at h ⊢
  rw [hrun hn' hfn]
  exact h

/-- A call with one result that agrees is an expression that agrees. -/
theorem call_one {R : Env} {s : Span} {f : Expr} {args : List Expr} {k : Kind} {v : Core.Res Eval.Val Eval.Val}
    (h : ∃ n, Runs (Returns p O [k]) m v (call p n R (.call s f args false))) :
    ∃ n, Evals p O k m v (eval p n R (.call s f args false)) := by
  obtain ⟨n, h⟩ := h
  refine ⟨n + 2, ?_⟩
  rcases v with _ | _ | _
  · trivial
  · obtain ⟨e, m', h⟩ := h
    exact ⟨e, m', by simp [eval, operand, bind_apply, h]⟩
  · obtain ⟨us, m', h, ⟨vs, rfl, hw⟩, hm⟩ := h
    cases hw with | @cons _ v w t _ _ _ hw h' =>
    cases h'
    exact ⟨(w, t), m', by simp [eval, operand, bind_apply, h, Operand.read], hw, hm⟩

theorem eq_basic {k : Kind} {v v' : Eval.Val} {w w' : Memory.Val} {t t' : Ty} {m₁ m₂ m : Store} {O₁ O₂ : Nat → Prop}
    (h : Has p O₁ m₁ k v w t) (h' : Has p O₂ m₂ k v' w' t') {b : Bool} (hb : Eval.eqBasic v v' = some b) :
    Memory.eqVal m w w' = some b := by
  cases h <;> cases h' <;> simp_all [Eval.eqBasic, Memory.eqVal] <;> simp [← hb, Bool.beq_eq_decide_eq]

theorem eqField_scalar {k : Kind} {v v' : Eval.Val} {w : Memory.Val} {t : Ty} {m : Store} {O : Nat → Prop}
    (hk : HoldsScalar p k t) (h : Has p O m k v w t) : Eval.eqField v v' = Eval.eqBasic v v' := by
  cases h <;> first | exact hk.elim | (cases v' <;> simp [Eval.eqField])

/-- When `Spec/Eval.lean` compares two structs, `Spec/Run.lean` has the same answer. -/
theorem eq_fields {m₁ m₂ m : Store} {O₁ O₂ : Nat → Prop} : ∀ {ks : List (String × Kind)}
    {vs vs' : List (String × Eval.Val)} {ws ws' : List (String × Memory.Val)} {ts ts' : List (String × Ty)},
    HasFields p O₁ m₁ ks vs ws ts → HasFields p O₂ m₂ ks vs' ws' ts' → "_" ∉ ks.map (·.1) →
      ∀ {b : Bool}, Eval.eqFields vs vs' = some b → Memory.eqFields m ws ws' = some b
  | _, _, _, _, _, _, _, .nil, .nil, _, _, hb => by simpa [Eval.eqFields, Memory.eqFields] using hb
  | _, _, _, _, _, _, _, .cons (f := f) ht hv h, .cons _ hv' h', hn, b, hb => by
    simp only [List.map_cons, List.mem_cons, not_or] at hn
    rw [Eval.eqFields_cons, if_pos rfl] at hb
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hb
    obtain ⟨x, hx, y, hy, hb⟩ := hb
    obtain rfl : (x && y) = b := by simpa using hb
    rw [Memory.eqFields]
    -- The fields have basic types.
    rw [eqField_scalar ht hv] at hx
    simp only [bne_self_eq_false, Bool.false_eq_true, if_false, beq_eq_false_iff_ne.mpr (Ne.symm hn.1),
      eq_basic (m := m) hv hv' hx, Option.bind_eq_bind, Option.bind_some]
    cases x
    · rfl
    · simpa using eq_fields h h' hn.2 hy

/-- The expression `e` agrees when the variables do, also when the code goes on from its operand. -/
def Located (p : Program) (O : Nat → Prop) (S : Sigs) (Γ : String → Option Kind) (q : Eval.Program) (f : Nat)
    (E : Eval.Env) (R : Env) (e : Expr) (k : Kind) : Prop :=
  ∀ m : Store, EnvAgrees p O S.start Γ m E R → ∃ n, Evals p O k m (Eval.eval q f E e) (typed p k n R e)

theorem Located.eval {S : Sigs} {Γ : String → Option Kind} {q : Eval.Program} {f : Nat} {E : Eval.Env} {R : Env}
    {e : Expr} {k : Kind} (h : Located p O S Γ q f E R e k) (env : EnvAgrees p O S.start Γ m E R) :
    ∃ n, Evals p O k m (Eval.eval q f E e) (Run.eval p n R e) :=
  (h _ env).elim fun n h => ⟨n + 1, h.le (typed_eval _ n R _)⟩

/-- For an operand that can be read, the value is enough. -/
theorem Located.rest {S : Sigs} {Γ : String → Option Kind} {q : Eval.Program} {f : Nat} {E : Eval.Env} {R : Env}
    {e : Expr} {k : Kind} (hs : settled e = true)
    (h : ∀ {m : Store}, EnvAgrees p O S.start Γ m E R → ∃ n, Evals p O k m (Eval.eval q f E e) (Run.eval p n R e)) :
    Located p O S Γ q f E R e k :=
  fun _ env => typed_agrees hs (h env) fun h => h.fits

/-- Two structs of one type, when no field has the name `_`. -/
theorem compare_structs {o : BinOp} {op T : String} {ks : List (String × Kind)} {v₁ v₂ : Eval.Val} {w₁ w₂ : Memory.Val}
    {t₁ t₂ : Ty} {m₁ : Store} {O₁ : Nat → Prop} (ho : o = .eq ∧ op = "==" ∨ o = .ne ∧ op = "!=") (hn : "_" ∉ ks.map (·.1))
    (h₁ : Has p O₁ m₁ (.strct T ks) v₁ w₁ t₁) (h₂ : Has p O m (.strct T ks) v₂ w₂ t₂) :
    Evals p O .bool m (Eval.operate o v₁ v₂) (binary p op (w₁, t₁) (w₂, t₂)) := by
  cases h₁ with | @strct _ _ vs ws ts _ hT hu hfs =>
  cases h₂ with | @strct _ _ vs' ws' ts' _ hT' hu' hfs' =>
  subst hT hT'
  have hq : ∀ {b}, Eval.eqFields vs vs' = some b →
      equal p m (.strct ws, .named T) (.strct ws', .named T) = some b := fun hb => by
    have ha : assignable p (.named T) (.strct ws', .named T) = some (.strct ws') :=
      assignable_typed hu (by simp) (by simp) (by simp)
    simp [equal, unify, ha, Memory.eqVal, eq_fields (m := m) hfs hfs' hn hb]
  rcases ho with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp only [Eval.operate, Eval.binary, Eval.eqVal] <;>
    rcases hb : Eval.eqFields vs vs' with _ | b <;> try trivial
  · exact ⟨(.bool b, .untypedBool), m, by simp [binary, reads, hq hb, ofOption, bind_apply], .bool (.inr rfl), List.prefix_refl _⟩
  · exact ⟨(.bool !b, .untypedBool), m, by simp [binary, reads, hq hb, ofOption, bind_apply], .bool (.inr rfl), List.prefix_refl _⟩

/-- The value of an untyped integer constant. -/
theorem Const.value {q : Eval.Program} {S : Sigs} {f : Nat} (calls : CallsAgree p q S f)
    {Γ : String → Option Kind} {E : Eval.Env} {R : Env} (env : EnvAgrees p O S.start Γ m E R) {e : Expr} {i : Int}
    (h : Const S Γ e i) : InRange i ∧ Eval.eval q f E e = some (.ok (.int i)) ∧
      ∃ n, eval p n R e m = some (.ok (.int i, .untypedInt), m) := by
  induction h with
  | @lit s raw i hi hr =>
    refine ⟨hr, by eval_left; simp only [hi]; rfl, 2, ?_⟩
    rw [eval, operand]
    simp [hi, Operand.read, ofOption]
  | @name s x i hx hΓ =>
    obtain ⟨hk, hg⟩ := calls.1.2 x i hx
    have hn := env.2.1 x
    rw [hΓ] at hn
    obtain ⟨v, w, t, n, hv, h⟩ := calls.1.1 x _ hk
    obtain ⟨hh, hev⟩ := h m O env.1.1 env.1.2
    obtain rfl := Option.some.inj (hv.symm.trans hg)
    cases hh with | @const _ hr =>
    refine ⟨hr, ?_, n, hev s R hn.2⟩
    eval_left
    simp only [Eval.evalIdent, hn.1, hg, Core.Res.lift]
  | @paren s e i _ ih =>
    obtain ⟨hr, hE, n, h⟩ := ih
    refine ⟨hr, by rw [Eval.eval, hE], n + 2, eval_paren n R s e ▸ eval_mono R e (Nat.le_succ n) _ _ h⟩
  | @neg s e i _ hr ih =>
    obtain ⟨_, hE, n, h⟩ := ih
    refine ⟨hr, ?_, n + 2, ?_⟩
    · rw [Eval.eval, hE]
      simp only [Core.Res.andThen, Eval.unary, wrap64_eq hr]
      rfl
    · rw [eval, operand]
      · simp [bind_apply, h, unary, Operand.read, ofOption]
      · simp

theorem Const.agrees {q : Eval.Program} {S : Sigs} {f : Nat} (calls : CallsAgree p q S f)
    {Γ : String → Option Kind} {E : Eval.Env} {R : Env} (env : EnvAgrees p O S.start Γ m E R) {e : Expr} {i : Int}
    (h : Const S Γ e i) : ∃ n, Evals p O .const m (Eval.eval q f E e) (eval p n R e) := by
  obtain ⟨hr, hE, n, h⟩ := h.value calls env
  rw [hE]
  exact ⟨n, _, m, h, .const hr, List.prefix_refl _⟩

/-- `v` and `w` are the byte `b`, as a byte or as a constant. -/
def IsByteVal (p : Program) (k : Kind) (b : Int) (v : Eval.Val) (w : TVal) : Prop :=
  v = .int b ∧ w.1 = .int b ∧ (w.2 = .untypedInt ∨ IsByte p w.2) ∧ (k = .byte → IsByte p w.2)

theorem Bytes.agrees {q : Eval.Program} {S : Sigs} {f : Nat} (calls : CallsAgree p q S f)
    {Γ : String → Option Kind} {E : Eval.Env} {R : Env} (env : EnvAgrees p O S.start Γ m E R) {e : Expr} {k : Kind}
    (h : Bytes S Γ e k) (he : ∃ n, Evals p O k m (Eval.eval q f E e) (eval p n R e)) :
    ∃ n, Runs (fun _ v w => ∃ b : Int, (0 ≤ b ∧ b < 256) ∧ IsByteVal p k b v w) m (Eval.eval q f E e) (eval p n R e) := by
  rcases h with rfl | ⟨rfl, i, hc, hi⟩
  · exact he.imp fun _ h => h.imp fun _ v w h => by
      obtain ⟨w, t⟩ := w
      cases h with | @byte b _ h =>
      have := b.toNat_lt
      exact ⟨b.toNat, by omega, rfl, rfl, .inr h, fun _ => h⟩
  · obtain ⟨_, hE, n, h⟩ := hc.value calls env
    rw [hE]
    exact ⟨n, _, m, h, ⟨i, hi, rfl, rfl, .inl rfl, fun h => by cases h⟩, List.prefix_refl _⟩

/-- A comparison of two bytes. One of them can be a constant. -/
theorem compare_bytes {op : String} {o : BinOp} (ho : BinOp.ofString? op = some o) (hk : opKind o .int .int = some .bool)
    {k₁ k₂ : Kind} {a b : Int} {v₁ v₂ : Eval.Val} {w₁ w₂ : TVal} (ha : 0 ≤ a ∧ a < 256) (hb : 0 ≤ b ∧ b < 256)
    (h₁ : IsByteVal p k₁ a v₁ w₁) (h₂ : IsByteVal p k₂ b v₂ w₂) (h : k₁ = .byte ∨ k₂ = .byte) :
    Agrees p O .bool m (Eval.operate o v₁ v₂) (binary p op w₁ w₂) := by
  obtain ⟨w₁, t₁⟩ := w₁
  obtain ⟨w₂, t₂⟩ := w₂
  obtain ⟨rfl, rfl, h₁, g₁⟩ := h₁
  obtain ⟨rfl, rfl, h₂, g₂⟩ := h₂
  obtain ⟨t, hu⟩ := unify_byte h₁ h₂ (h.imp g₁ g₂) ha hb
  have typed : ∀ {t : Ty}, t = .untypedInt ∨ IsByte p t → t ≠ .untypedNil := by
    rintro t (rfl | ⟨_, h⟩)
    · simp
    · rintro rfl; simp at h
  exact compare_ints ho hk hu (typed h₁) (typed h₂)

/-- The value of a slice variable, which the code does not copy. -/
theorem slice_var {q : Eval.Program} {f : Nat} {S : Sigs} {Γ : String → Option Kind} {E : Eval.Env} {R : Env}
    (env : EnvAgrees p O S.start Γ m E R) {s : Span} {x : String} {kx k : Kind} (hx : Γ x = some kx) (hk : kx.Elems k) :
    ∃ n, Runs (IsSlice p O k fun _ => True) m (Eval.eval q f E (.ident s x)) (typed p (.slice k) n R (.ident s x)) := by
  have := env.2.1 x
  rw [hx] at this
  obtain ⟨ne, v, w, a, t, hv, ha, hl, hh⟩ := this hk.ne_nil
  obtain ⟨vs, ws, r, u, t', h1, h2, hu, h⟩ := hh.isSlice hk
  have hx : operand p 1 R (.ident s x) = pure (.place { addr := a } [] t) := by
    unfold operand
    simp [ne, ha]
  cases h2
  eval_left
  simp only [Eval.evalIdent, hv]
  refine ⟨1, (.slice r, t), m, ?_, ⟨vs, ws, r, u, t, h1, rfl, hu, h.1, h.2.1, h.2.2.1, h.2.2.2.1, r, trivial, fun _ h => h⟩,
    List.prefix_refl _⟩
  rw [typed, hx]
  simp only [Operand.type, pure_bind, ofOption, if_pos (show (Kind.slice k).fits p t from ⟨u, hu⟩)]
  simp [Operand.read, Operand.locate, partOf, Part.steps, ofRes, reads, ofOption, bind_apply, hl]

theorem eval_located {q : Eval.Program} {S : Sigs} {f : Nat} (calls : CallsAgree p q S f)
    {Γ : String → Option Kind} {E : Eval.Env} {R : Env} {e : Expr} {k : Kind}
    (h : Basic S Γ e k) : Located p O S Γ q f E R e k := by
  induction h with
  | @var s x k hx hkn =>
    refine .rest rfl ?_
    intro m env
    have := env.2.1 x
    rw [hx] at this
    obtain ⟨ne, v, w, a, t, hv, ha, hl, hh⟩ := this (Kind.copies.ne_nil hkn)
    eval_left
    simp only [Eval.evalIdent, hv, Core.Res.ok]
    refine ⟨2, (w, t), m, ?_, hh, List.prefix_refl _⟩
    rw [eval]
    unfold operand
    simp [ne, ha, bind_apply, Operand.read, Operand.locate, partOf, Part.steps, ofRes, reads,
      ofOption, hl]
  | @index s s' x i kx k ki hx hkx hki hi ih =>
    intro m env
    have := env.2.1 x
    rw [hx] at this
    obtain ⟨ne, v, w, a, t, hv, ha, hl, hh⟩ := this hkx.ne_nil
    obtain ⟨vs, ws, r, u, rfl, rfl, hu, hk, hb, _, hes⟩ := hh.elems hkx
    rw [Eval.eval, Eval.inOrder_late, Eval.both_then, Eval.eval]
    simp only [Eval.evalIdent, hv, Core.Res.ok, Core.Res.andThen]
    have hx (n : Nat) : operand p (n + 1) R (.ident s' x) = pure (.place { addr := a } [] t) := by
      unfold operand
      simp [ne, ha]
    refine Runs.shift_at (y := fun n => eval p (n + 1) R i >>= fun v => asInt v >>= fun i =>
      (Operand.elem r i [] u).read p) ?_ 2 fun n => ?_
    · exact Runs.up (elem_agrees hki hb hes (ih.eval env)) fun le => .bind (eval_mono R i le) fun _ => .refl _
    · have hr : (Operand.place { addr := a } [] t).read p m = some (.ok (.slice r, t), m) := by
        simp [Operand.read, Operand.locate, partOf, Part.steps, ofRes, reads, ofOption, bind_apply, hl]
      rw [typed, operand, hx]
      simp only [Operand.type, pure_bind, ofOption, hu, bind_assoc]
      rw [bind_apply, hr]
      simp only [bind_assoc, pure_bind, if_pos hk.fits]
  | slice hS hr hl hb ht ih =>
    refine .rest rfl ?_
    exact fun env => (literal_agrees calls env hS hr hl hb (fun i h h' => (ih i h h').eval) ht).imp
      fun _ h => h.imp fun _ _ _ h => h.1
  | sliceKeyed hS hkd hp hr hl hb ht ih =>
    refine .rest rfl ?_
    exact fun env => (keyed_literal_agrees calls env hS hkd hp hr hl hb (fun i h h' => (ih i h h').eval) ht).imp
      fun _ h => h.imp fun _ _ _ h => h.1
  | make hS hΓ hE hks h1 h2 _ ht ih =>
    refine .rest rfl ?_
    exact fun env => (make_agrees calls env hS hΓ hE hks h1 h2 (fun i h h' => (ih i h h').eval) ht).imp
      fun _ h => h.imp fun _ _ _ h => h.1
  | @len s s' s'' x kx hS hΓ hx hkx =>
    refine .rest rfl ?_
    intro m env
    obtain ⟨hw, hb, hf, hT, hN, hG, _⟩ := calls.2.2.1 hS
    have hn := env.2.1 "len"
    rw [hΓ] at hn
    have := env.2.1 x
    rw [hx] at this
    obtain ⟨ne, v, w, a, t, hv, ha, hl, hh⟩ := this hkx.ne_nil
    have hx (n : Nat) : eval p (n + 2) R (.ident s'' x) m = some (.ok (w, t), m) := by
      rw [eval]
      unfold operand
      simp [ne, ha, Operand.read, Operand.locate, partOf, Part.steps, ofRes, reads, ofOption,
        bind_apply, hl]
    exact len_agrees calls hS hn.1 hn.2 (constLen_none (x := .ident s'' x) (fun t' ht' => by
      obtain rfl : t = t' := by simpa [staticType, ha] using ht'
      exact hh.under_sized hkx))
      ⟨2, by eval_left; simp only [Eval.evalIdent, hv]; exact ⟨_, m, hx 0, hh, List.prefix_refl _⟩⟩ hkx
  | @lenOf s s' e k hS hΓ _ he hk ih =>
    refine .rest rfl ?_
    intro m env
    have hn := env.2.1 "len"
    rw [hΓ] at hn
    refine len_agrees calls hS hn.1 hn.2 (constLen_none fun t ht => ?_) (ih.eval env) hk
    obtain ⟨_, _, _, _, hv⟩ := static_kind calls env he ht
    exact hv.under_sized hk
  | @convert s s' T e k k' hS hΓ he hk ih =>
    refine .rest rfl ?_
    intro m env
    exact convert_agrees calls env hS hΓ hk (ih.eval env)
  | @field s e f T ks k he hf ih =>
    intro m env
    exact field_agrees hf (ih _ env)
  | @pointField s s' x g T ks _ k hx hf =>
    intro m env
    have := env.2.1 x
    rw [hx] at this
    obtain ⟨ne, _, _, a, _, hE, ha, hl, hh⟩ := this (by simp)
    cases hh with | @point _ _ _ vs _ _ _ c ht hu hc h =>
    subst ht
    obtain ⟨v, w, t, hv, hw, ht, hk, hh⟩ := h.lookup hf
    eval_left
    have : Eval.eval q f E (.ident s' x) = some (.ok (.strct vs)) := by
      eval_left
      simp only [Eval.evalIdent, hE]
    simp only [this, Core.Res.andThen, Eval.fieldOf, hv, Core.Res.lift]
    have hr : load m { addr := c, path := [.field g] } = some w := by
      simp [load, hc, Memory.Val.get, Memory.Val.child, hw]
    refine ⟨2, (w, t), m, ?_, hh, List.prefix_refl _⟩
    rw [typed, operand]
    unfold operand
    simp [ne, ha, Operand.read, Operand.locate, Operand.type, partOf, Part.steps, ofRes, reads, ofOption,
      bind_apply, hl, hu, ht, hk.fits, hr, under_ptr]
  | @sliceFrom s e i k ki he hki hi ih ihi =>
    refine .rest rfl ?_
    intro m env
    eval_left
    refine slice_has (ih _ env) fun hm => Runs.up_opt ?_
    exact ihi.eval (env.mono hm) |>.imp fun _ h => h.imp fun _ _ _ h => h.index hki
  | @sliceAll s e k he ih =>
    refine .rest rfl ?_
    intro m env
    eval_left
    have := slice_has (s := s) (low := none) (x := some (.ok (.int 0))) (ih _ env) fun {m'} _ =>
      ⟨1, none, m', by rw [evalOpt]; rfl, rfl, List.prefix_refl _⟩
    exact this
  | @indexFrom s s' s'' x a i kx k ka ki hx hkx hka _ hki _ iha ihi =>
    intro m env
    refine index_agrees (P := fun _ => True) hki ?_ fun hm => ihi.eval (env.mono hm)
    eval_left
    exact typed_agrees rfl (slice_agrees (slice_var env hx hkx) fun hm => Runs.up_opt ((iha.eval (env.mono hm)).imp
      fun _ h => h.imp fun _ _ _ h => h.index hka)) fun h => h.fits
  | @indexAll s s' s'' x i kx k ki hx hkx hki _ ihi =>
    intro m env
    refine index_agrees (P := fun _ => True) hki ?_ fun hm => ihi.eval (env.mono hm)
    eval_left
    exact typed_agrees rfl (slice_agrees (x := some (.ok (.int 0))) (slice_var env hx hkx) fun {m'} _ =>
      ⟨1, none, m', by rw [evalOpt]; rfl, rfl, List.prefix_refl _⟩) fun h => h.fits
  | @indexOf s e i k ki he hki hi ih ihi =>
    intro m env
    exact index_agrees hki (Evals.isSlice (ih _ env)) fun hm => ihi.eval (env.mono hm)
  | @name s x k hx hΓ =>
    refine .rest rfl ?_
    intro m env
    have hn := env.2.1 x
    rw [hΓ] at hn
    obtain ⟨v, w, t, n, hv, h⟩ := calls.1.1 x k hx
    obtain ⟨hh, h⟩ := h m O env.1.1 env.1.2
    eval_left
    simp only [Eval.evalIdent, hn.1, hv, Core.Res.lift]
    exact ⟨n, (w, t), m, h s R hn.2, hh, List.prefix_refl _⟩
  | @paren s e k _ ih =>
    intro m env
    eval_left
    obtain ⟨n, h⟩ := ih _ env
    refine ⟨n + 1, h.le ?_⟩
    conv => arg 2; rw [typed, operand]
    exact .refl _
  | @int s raw i hi hr =>
    refine .rest rfl ?_
    intro m env
    eval_left
    simp only [hi, Core.Res.lift]
    refine ⟨2, (.int i, .untypedInt), m, ?_, .const hr, List.prefix_refl _⟩
    rw [eval, operand]
    simp [hi, Operand.read, ofOption]
  | @str s raw a ha =>
    refine .rest rfl ?_
    intro m env
    eval_left
    simp only [ha, Core.Res.lift]
    refine ⟨2, (.str a, .untypedString), m, ?_, .str (.inr rfl), List.prefix_refl _⟩
    rw [eval, operand]
    simp [ha, Operand.read, ofOption]
  | @binary s op o l r k₁ k₂ k ho hk _ _ ihl ihr =>
    refine .rest rfl ?_
    intro m env
    have ne : op ≠ "&&" ∧ op ≠ "||" := by
      constructor <;> rintro rfl <;> cases Option.some.inj ho <;> simp [opKind] at hk
    have hE : Eval.eval q f E (.binary s op l r) = (Eval.eval q f E l).andThen fun x =>
        (Eval.eval q f E r).andThen fun y => Eval.operate o x y :=
      Eval.eval_strict q f E s ho (by rintro rfl; simp [opKind] at hk) (by rintro rfl; simp [opKind] at hk) l r
    rw [hE]
    refine Runs.shift ?_ 2 fun n => eval_binary n R s l r ne
    refine Runs.bind (ihl.eval env) (eval_mono R l)
      (fun _ _ _ le => .bind (eval_mono R r le) fun _ => .refl _) fun v₁ w₁ m₁ hm h₁ => ?_
    exact Runs.bind (ihr.eval (env.mono hm)) (eval_mono R r) (fun _ _ _ _ => .refl _)
      fun v₂ w₂ m₂ hm₂ h₂ => ⟨0, (binary_agrees ho hk (h₁.mono (.of_prefix hm₂)) h₂).evals⟩
  | @equal s op T l r ks hop hn _ _ ihl ihr =>
    refine .rest rfl ?_
    intro m env
    refine Runs.shift ?_ 2 fun n => eval_binary n R s l r (by rcases hop with rfl | rfl <;> decide)
    have hE : ∃ o, (o = .eq ∧ op = "==" ∨ o = .ne ∧ op = "!=") ∧ Eval.eval q f E (.binary s op l r) =
        (Eval.eval q f E l).andThen fun x => (Eval.eval q f E r).andThen fun y => Eval.operate o x y := by
      rcases hop with rfl | rfl
      · exact ⟨.eq, .inl ⟨rfl, rfl⟩, by eval_left; rfl⟩
      · exact ⟨.ne, .inr ⟨rfl, rfl⟩, by eval_left; rfl⟩
    obtain ⟨o, ho, hE⟩ := hE
    rw [hE]
    refine Runs.bind (ihl.eval env) (eval_mono R l)
      (fun _ _ _ le => .bind (eval_mono R r le) fun _ => .refl _) fun v₁ ⟨w₁, t₁⟩ m₁ hm h₁ => ?_
    refine Runs.bind (ihr.eval (env.mono hm)) (eval_mono R r) (fun _ _ _ _ => .refl _)
      fun v₂ ⟨w₂, t₂⟩ m₂ _ h₂ => ⟨0, ?_⟩
    exact compare_structs ho hn h₁ h₂
  | @byteAt s e i ki he hki hi ih ihi =>
    intro m env
    obtain ⟨n, h⟩ := Runs.up (byte_agrees (s := s) hki (ih _ env) fun hm => ihi.eval (env.mono hm)) (eval_mono R _)
    exact ⟨n, h.le (typed_byte n R _)⟩
  | @compareByte s op o l r k₁ k₂ ho hk hl hr hb₁ hb₂ hb ihl ihr =>
    refine .rest rfl ?_
    intro m env
    have hne : op ≠ "&&" ∧ op ≠ "||" := by
      constructor <;> rintro rfl <;> cases ho <;> cases hk
    refine Runs.shift ?_ 2 fun n => eval_binary n R s l r hne
    have hE : Eval.eval q f E (.binary s op l r) =
        (Eval.eval q f E l).andThen fun x => (Eval.eval q f E r).andThen fun y => Eval.operate o x y :=
      Eval.eval_strict q f E s ho (by rintro rfl; simp [opKind] at hk) (by rintro rfl; simp [opKind] at hk) l r
    rw [hE]
    refine Runs.bind (hb₁.agrees calls env (ihl.eval env)) (eval_mono R l)
      (fun _ _ _ le => .bind (eval_mono R r le) fun _ => .refl _) fun v₁ ⟨w₁, t₁⟩ m₁ hm ⟨a, ha, h₁⟩ => ?_
    refine Runs.bind (hb₂.agrees calls (env.mono hm) (ihr.eval (env.mono hm))) (eval_mono R r) (fun _ _ _ _ => .refl _)
      fun v₂ ⟨w₂, t₂⟩ m₂ _ ⟨b, hb', h₂⟩ => ⟨0, (compare_bytes ho hk ha hb' h₁ h₂ hb).evals⟩
  | @and s l r _ _ ihl ihr =>
    refine .rest rfl ?_
    intro m env
    eval_left
    simp only [BinOp.ofString?]
    refine Runs.shift ?_ 2 fun n => eval_logic n R s l r (.inl rfl)
    refine Runs.bind (ihl.eval env) (eval_mono R l) (fun a _ _ le => ?_) fun v₁ w₁ m₁ hm h₁ => ?_
    · dsimp only
      split
      · split
        · exact .refl _
        · exact .bind (eval_mono R r le) fun _ => .refl _
      · exact .refl _
    · obtain ⟨w₁, t₁⟩ := w₁
      cases h₁ with | @bool a _ h₁ =>
      cases a
      · exact ⟨0, (.bool false, t₁), m₁, by simp, .bool h₁, List.prefix_refl _⟩
      · refine Runs.shift (y := fun n => eval p n R r >>= second t₁) ?_ 0 fun n => by simp
        refine Runs.bind (ihr.eval (env.mono hm)) (eval_mono R r) (fun _ _ _ _ => .refl _)
          fun v₂ w₂ m₂ _ h₂ => ?_
        obtain ⟨w₂, t₂⟩ := w₂
        cases h₂ with | @bool b _ h₂ =>
        obtain ⟨u, hu, hv⟩ := second_bool (m := m₂) (b := b) h₁ h₂
        exact ⟨0, _, m₂, hu, hv, List.prefix_refl _⟩
  | @or s l r _ _ ihl ihr =>
    refine .rest rfl ?_
    intro m env
    eval_left
    simp only [BinOp.ofString?]
    refine Runs.shift ?_ 2 fun n => eval_logic n R s l r (.inr rfl)
    refine Runs.bind (ihl.eval env) (eval_mono R l) (fun a _ _ le => ?_) fun v₁ w₁ m₁ hm h₁ => ?_
    · dsimp only
      split
      · split
        · exact .refl _
        · exact .bind (eval_mono R r le) fun _ => .refl _
      · exact .refl _
    · obtain ⟨w₁, t₁⟩ := w₁
      cases h₁ with | @bool a _ h₁ =>
      cases a
      · refine Runs.shift (y := fun n => eval p n R r >>= second t₁) ?_ 0 fun n => by simp
        refine Runs.bind (ihr.eval (env.mono hm)) (eval_mono R r) (fun _ _ _ _ => .refl _)
          fun v₂ w₂ m₂ _ h₂ => ?_
        obtain ⟨w₂, t₂⟩ := w₂
        cases h₂ with | @bool b _ h₂ =>
        obtain ⟨u, hu, hv⟩ := second_bool (m := m₂) (b := b) h₁ h₂
        exact ⟨0, _, m₂, hu, hv, List.prefix_refl _⟩
      · exact ⟨0, (.bool true, t₁), m₁, by simp, .bool h₁, List.prefix_refl _⟩
  | @not s e _ ih =>
    refine .rest rfl ?_
    intro m env
    have hE : Eval.eval q f E (.unary s "!" e) = (Eval.eval q f E e).andThen fun x =>
        Core.Res.lift (Eval.unary "!" x) := by eval_left
    rw [hE]
    refine Runs.shift (y := fun n => eval p n R e >>= fun a => unary p "!" a) ?_ 2 fun n => ?_
    · refine Runs.bind (ih.eval env) (eval_mono R e) (fun _ _ _ _ => .refl _) fun v w m' _ h => ?_
      obtain ⟨w, t⟩ := w
      cases h with | @bool b _ h =>
      have : ∃ u, under p t = some u := by
        rcases h with h | rfl
        · exact ⟨_, h⟩
        · exact ⟨_, under_untypedBool⟩
      obtain ⟨u, hu⟩ := this
      exact ⟨0, (.bool !b, t), m', by simp [unary, ofOption, hu], .bool h, List.prefix_refl _⟩
    · rw [eval, operand]
      · simp [Operand.read]
      · simp
  | @neg s e _ ih =>
    refine .rest rfl ?_
    intro m env
    have hE : Eval.eval q f E (.unary s "-" e) = (Eval.eval q f E e).andThen fun x =>
        Core.Res.lift (Eval.unary "-" x) := by eval_left
    rw [hE]
    refine Runs.shift (y := fun n => eval p n R e >>= fun a => unary p "-" a) ?_ 2 fun n => ?_
    · refine Runs.bind (ih.eval env) (eval_mono R e) (fun _ _ _ _ => .refl _) fun v w m' _ h => ?_
      obtain ⟨w, t⟩ := w
      cases h with | @int i _ h _ =>
      obtain ⟨name, hu⟩ := id h
      exact ⟨0, (.int (wrap64 (-i)), t), m', by simp [unary, ofOption, hu, wrap_eq_wrap64],
        .int h (wrap64_inRange _), List.prefix_refl _⟩
    · rw [eval, operand]
      · simp [Operand.read]
      · simp
  | @negConst s e i hi hr =>
    refine .rest rfl ?_
    intro m env
    exact (hi.neg hr).agrees calls env
  | @errorsNew s s' s'' e hS hΓ _ ih =>
    refine .rest rfl ?_
    intro m env
    obtain ⟨hp, hq, hG⟩ := calls.2.2.2.1 _ hS
    have hn := env.2.1 "errors"
    rw [hΓ] at hn
    have hE : Eval.eval q f E (.call s (.selector s' (.ident s'' "errors") "New") [e] false) =
        (Eval.evalList q f E [e]).andThen fun
          | [.str s] => .ok (.err (tolean.Go.errorsNew s))
          | _ => none := by
      eval_left
      simp only [Eval.pkgCall, hn.1, hq]
      rfl
    rw [hE]
    refine Runs.shift ?_ 3 fun n => eval_error n R s s' s'' [e]
      (by simp only [errorCall, hn.2, hG, hp]; rfl)
    refine Runs.bind (Runs.multi (list_agrees (ks := [.str]) env rfl fun i h h' m env => by
      obtain rfl : i = 0 := by simpa using h
      exact ih.eval env)) (Le.of_succ fun n => (grows p n).evalMulti R _) (fun _ _ _ _ => .refl _)
      fun vs ws m' _ hv => ?_
    cases hv with | @cons _ v w t _ _ _ hv h' =>
    cases h'
    have ha := (hv.same (t := .string) (by simp [Holds, HoldsScalar, IsString, under, under.go,
      typeFuel])).1
    cases hv with | @str a =>
    exact ⟨0, (.err (tolean.Go.errorsNew a), .error), m', by simp [makeError, ha, ofOption], .err,
      List.prefix_refl _⟩
  | @errorf s s' s'' format e k hS hΓ hf _ _ hk ih₁ ih₂ =>
    refine .rest rfl ?_
    intro m env
    obtain ⟨hp, hq, hG⟩ := calls.2.2.2.1 _ hS
    have hn := env.2.1 "fmt"
    rw [hΓ] at hn
    have hE : Eval.eval q f E (.call s (.selector s' (.ident s'' "fmt") "Errorf") [format, e]
        false) = (Eval.evalList q f E [format, e]).andThen fun
          | [_, .err e] => .ok (.err (tolean.Go.errorf e))
          | _ => none := by
      eval_left
      simp only [Eval.pkgCall, hn.1, hq, hf]
      rfl
    rw [hE]
    refine Runs.shift ?_ 3 fun n => eval_error n R s s' s'' [format, e]
      (by simp only [errorCall, hn.2, hG, hp, hf]; rfl)
    refine Runs.bind (Runs.multi (list_agrees (ks := [.str, k]) env rfl fun i h h' m env => by
      match i with
      | 0 => exact ih₁.eval env
      | 1 => exact ih₂.eval env)) (Le.of_succ fun n => (grows p n).evalMulti R _)
      (fun _ _ _ _ => .refl _) fun vs ws m' _ hv => ?_
    cases hv with | @cons _ v₁ w₁ t₁ _ _ _ hv₁ h' =>
    cases h' with | @cons _ v w t _ _ _ hv h' =>
    cases h'
    obtain ⟨ha, hv⟩ := hv.assignable hk (t := .error) rfl
    generalize stored (w, t) = u at ha hv
    cases hv with | @err a =>
    exact ⟨0, (.err (tolean.Go.errorf a), .error), m', by simp [makeError, ha, ofOption], .err,
      List.prefix_refl _⟩
  | @keyed s s' T ks fs es elts ks' hS hkd hnd hl hl' hb ht ih =>
    refine .rest rfl ?_
    intro m env
    obtain ⟨hd, ⟨fields, hq, h1, h2⟩, hty⟩ := calls.2.1 T ks hS
    obtain ⟨t, hT, hh⟩ := hty s'
    obtain ⟨z, hz, hv⟩ := zero_has (m := m) hh
    cases hv with | @strct _ _ _ ws ts _ hN hu hfs =>
    have hmem : ∀ g ∈ fs, g ∈ ks.map (·.1) := by
      intro g hg
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hg
      obtain ⟨k, hk, _⟩ := ht i hi (by omega)
      exact mem_of_kind hk
    eval_left
    simp only [hq, evalElems_keyed q f E hkd]
    refine Runs.shift (y := fun n => literalFields p (n + 1) R ts (.strct ws) elts >>= fun w =>
      pure (w, t)) ?_ 4 fun n => by rw [eval_literal _ _ _ _ hT, literal_keyed n R hkd hu hz]
    refine Runs.bind (Runs.up (fields_agree hd hkd env hfs hl' hb (fun i h h' => (ih i h h').eval) ht)
      (literalFields_mono R ts _ elts))
      (fun le => literalFields_mono R ts _ elts (Nat.succ_le_succ le)) (fun _ _ _ _ => .refl _)
      fun us w m' _ hw => ?_
    obtain ⟨_, ws', rfl, hv⟩ := hw
    rw [structLit_keyed h1 h2 hkd hnd hmem us]
    exact ⟨0, _, m', rfl, .strct hN hu hv, List.prefix_refl _⟩
  | @listed s s' T ks es ks' hS hne hl hl' hb ht ih =>
    refine .rest rfl ?_
    intro m env
    obtain ⟨hd, ⟨fields, hq, h1, h2⟩, hty⟩ := calls.2.1 T ks hS
    obtain ⟨t, hT, hh⟩ := hty s'
    obtain ⟨z, hz, hv⟩ := zero_has (O := O) (m := m) hh
    cases hv with | @strct _ _ _ ws ts _ hN hu hfs =>
    have hn := hfs.typed.names
    have hlt : es.length = ts.length := by
      have := congrArg List.length hn
      simp only [List.length_map] at this
      omega
    have hbs : ∀ e ∈ es, ∃ k, Basic S Γ e k := by
      intro e he
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
      exact ⟨_, hb i hi (by omega)⟩
    obtain ⟨hel, hkn⟩ := evalElems_listed q f E hbs
    have hkv : ∀ e ∈ es, ∀ s k v, e ≠ .keyValue s k v := by
      rintro e he s k v rfl
      obtain ⟨_, h⟩ := hbs _ he
      cases h
    have hkd : Keyed (ks.map (·.1)) es (withNames ts es) := hn ▸ withNames_keyed hlt
    eval_left
    simp only [hq, hel]
    refine Runs.shift (y := fun n => literalFields p n R ts (.strct ws) (withNames ts es) >>=
      fun w => pure (w, t)) ?_ 3 fun n => by
        rw [eval_literal _ _ _ _ hT, literal_listed n R hne hkv hu hz hlt]
    refine Runs.bind (fields_agree hd hkd env hfs (by simpa using hl') hb
      (fun i h h' => (ih i h h').eval) fun i h h' => ?_)
      (literalFields_mono R ts _ _) (fun _ _ _ _ => .refl _) fun us w m' _ hw => ?_
    · simp only [List.length_map] at h
      exact ⟨ks[i].2, by simpa using lookup_at hd i h, ht i h h'⟩
    · obtain ⟨hlu, ws', rfl, hv⟩ := hw
      rw [structLit_listed h1 hd hne hkn (by omega)]
      exact ⟨0, _, m', rfl, .strct hN hu hv, List.prefix_refl _⟩
  | @call s s' g args ks ks' k hS hC hΓ h1 h2 _ ht ih =>
    refine .rest rfl ?_
    intro m env
    obtain ⟨hb, hs, hG, _, fn, hfn, hcall⟩ := calls.2.2.2.2.2.2.2.2 g ks [k] hS
    have hn := env.2.1 g
    rw [hΓ] at hn
    obtain ⟨ss, hss, hsh⟩ := env.passed hC hs
    have hE : Eval.eval q f E (.call s (.ident s' g) args false) =
        (Eval.evalList q f E args).andThen fun vs => applyFunc q f g (ss.map (·.2) ++ vs) := by
      eval_left
      simp only [hn.1, hb, Option.isSome_none, Bool.false_eq_true, if_false]
      exact callFunc_eq q f E g args hss
    rw [hE]
    refine Runs.shift ?_ 3 fun n => eval_call n R s s' args (hn.2.trans hG) hfn
    exact Runs.bind (Runs.multi (args_agree env h1 h2 (fun i h h' => (ih i h h').eval) ht))
      (Le.of_succ fun n => (grows p n).evalMulti R args)
      (fun ws _ _ le => .bind (Le.of_succ (fun n => (grows p n).invoke fn ws false) le)
        fun _ => .refl _)
      fun vs ws m' hm hv => (hcall ss vs ws m' O (env.1.1.grow hm) (env.1.2.grow hm.length_le) (hsh hm) hv).imp fun _ h => h.one
  | @method s s' x T g fs args ks ks' k hS hC hr _ h1 h2 _ ht ihx ih =>
    refine .rest rfl ?_
    intro m env
    exact call_one (method_agrees calls env hS hC hr (ihx _ env) fun env =>
      Runs.multi (args_agree env h1 h2 (fun i h h' => (ih i h h').eval) ht))
  | @reader s s' s'' x T g fs args ks ks' k hS hC hx h1 h2 _ ht ih =>
    refine .rest rfl ?_
    intro m env
    exact call_one (reader_agrees calls env hS hC hx
      (Runs.multi (args_agree env h1 h2 (fun i h h' => (ih i h h').eval) ht)))

theorem eval_agrees {q : Eval.Program} {S : Sigs} {f : Nat} (calls : CallsAgree p q S f)
    {Γ : String → Option Kind} {E : Eval.Env} {R : Env} {e : Expr} {k : Kind}
    (h : Basic S Γ e k) : ∀ {m : Store}, EnvAgrees p O S.start Γ m E R →
      ∃ n, Evals p O k m (Eval.eval q f E e) (eval p n R e) :=
  fun env => (eval_located calls h).eval env

end tolean.Go.Run
