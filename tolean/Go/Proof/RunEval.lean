import tolean.Go.Proof.RunFuel

/-!
The operators of the two interpreters agree.

`Spec/Eval.lean` has a value for each integer of 64 bits and knows no types.
`Spec/Run.lean` has types of every size and exact constants. On two operands
of one 64-bit signed type, and on strings and booleans, both give the same
value, or both have the same panic. This is the first part of the proof that the
interpreters agree on the proved subset (step 2 of `docs/plans/go-proofs.md`).
-/
namespace tolean.Go.Run

open tolean.Go.Memory (Store)
open tolean.Go.Eval (BinOp)

/-! ### Steps of a run -/

@[simp] theorem pure_apply {α : Type} (a : α) (m : Store) : (pure a : M α) m = some (.ok a, m) :=
  rfl
@[simp] theorem throw_apply {α : Type} (e : Panic) (m : Store) :
    (throw e : M α) m = some (.error e, m) := rfl
@[simp] theorem stuck_apply {α : Type} (m : Store) : (stuck : M α) m = none := rfl
@[simp] theorem get_apply (m : Store) : (get : M Store) m = some (.ok m, m) := rfl

theorem bind_apply {α β : Type} (x : M α) (f : α → M β) (m : Store) :
    (x >>= f) m = match x m with
      | none => none
      | some (.error e, m') => some (.error e, m')
      | some (.ok a, m') => f a m' := by
  change (x m).bind _ = _
  rcases x m with _ | ⟨_ | _, _⟩ <;> rfl

theorem map_apply {α β : Type} (x : M α) (f : α → β) (m : Store) :
    (f <$> x) m = match x m with
      | none => none
      | some (.error e, m') => some (.error e, m')
      | some (.ok a, m') => some (.ok (f a), m') := by
  change (x m).bind _ = _
  rcases x m with _ | ⟨_ | _, _⟩ <;> rfl

/-! ### Values -/

/-- An integer that a signed type of 64 bits can represent. -/
def InRange (i : Int) : Prop := -2 ^ 63 ≤ i ∧ i < 2 ^ 63

theorem wrap_eq_wrap64 (i : Int) : wrap true 64 i = wrap64 i := by
  simp only [wrap, if_true, wrap64, Int.bmod]
  omega

theorem wrap64_inRange (i : Int) : InRange (wrap64 i) := by
  unfold InRange wrap64
  omega

theorem tmod_inRange {a : Int} (h : InRange a) (b : Int) : InRange (a.tmod b) := by
  have h1 : (a.tmod b).natAbs ≤ a.natAbs := by
    rw [Int.natAbs_tmod]
    exact Nat.mod_le _ _
  have h2 : a < 0 → a.tmod b ≤ 0 := fun ha => by
    have := Int.tmod_nonneg b (show 0 ≤ -a by omega)
    rw [Int.neg_tmod] at this
    omega
  unfold InRange at *
  omega

theorem wrap64_eq {i : Int} (h : InRange i) : wrap64 i = i := wrap64_of_range h.1 h.2

variable {p : Program} {O : Nat → Prop} {m : Store} {t : Ty}

/-- `t` is `int` or `int64` at 64 bits, or a type over one of them. -/
def IsInt64 (p : Program) (t : Ty) : Prop := ∃ name, under p t = some (.num name true 64)

/-- `t` is `byte` or a type over it. -/
def IsByte (p : Program) (t : Ty) : Prop := ∃ name, under p t = some (.num name false 8)

/-- `t` is `string` or a type over it. -/
def IsString (p : Program) (t : Ty) : Prop := under p t = some .string

/-- `t` is `bool` or a type over it. -/
def IsBool (p : Program) (t : Ty) : Prop := under p t = some .bool

@[simp] theorem under_untypedInt : under p .untypedInt = some .untypedInt := by
  simp [under, under.go, typeFuel]
@[simp] theorem under_untypedBool : under p .untypedBool = some .untypedBool := by
  simp [under, under.go, typeFuel]
@[simp] theorem under_untypedString : under p .untypedString = some .untypedString := by
  simp [under, under.go, typeFuel]
@[simp] theorem under_error : under p .error = some .error := by
  simp [under, under.go, typeFuel]
@[simp] theorem under_untypedNil : under p .untypedNil = some .untypedNil := by
  simp [under, under.go, typeFuel]

/-- An untyped constant that a 64-bit type can represent takes that type. -/
theorem assignable_int (ht : IsInt64 p t) {i : Int} (h : InRange i) :
    assignable p t (.int i, .untypedInt) = some (.int i) := by
  obtain ⟨name, ht⟩ := ht
  simp [assignable, ht, fits, wrap_eq_wrap64, wrap64_eq h]

/-- A value with a type keeps its form in a type that is not `error`. -/
theorem assignable_typed {u : Ty} (ht : under p t = some u) (hu : u ≠ .error) {s : Ty} {v : Memory.Val}
    (h1 : s ≠ .untypedInt) (h2 : s ≠ .untypedNil) : assignable p t (v, s) = some v := by
  cases s <;> simp_all [assignable] <;> split <;> simp_all

/-- How a variable has the struct that it points to: the function made it, or a caller
lends it, or a caller has it and the function only reads it. -/
inductive Access where
  | made
  | lent
  | read

/-- What a value is, as far as the operators need to know. The interpreter of
`Spec/Eval.lean` keeps no type, so this is what the two have in common. -/
inductive Kind where
  /-- A value of a signed 64-bit type. -/
  | int
  /-- An untyped integer constant. -/
  | const
  | bool
  | str
  /-- A value of an unsigned 8-bit type. -/
  | byte
  /-- A value of type `error`. -/
  | err
  /-- The predeclared `nil`, as an error. -/
  | nil
  /-- A struct of the type with this name and with these fields, none of which is a struct. -/
  | strct (type : String) (fields : List (String × Kind))
  /-- A slice whose elements have this kind. -/
  | slice (elem : Kind)
  /-- A variable with a slice like that whose array no other variable has. The code
  can change the elements and append to it. -/
  | owned (elem : Kind)
  /-- A variable like that during a loop over it, when it has the slice `ref`. The code
  can only read it. -/
  | held (elem : Kind) (ref : Option Memory.SliceRef)
  /-- A variable with a pointer to a struct like that of `strct`, which no other name
  reaches. `Spec/Eval.lean` has the struct itself. `access` says
  who made it and whether the code can change it. -/
  | point (type : String) (fields : List (String × Kind)) (access : Access)

/-- A value of this kind has no parts and does not refer to the store. -/
def Kind.scalar : Kind → Bool
  | .strct .. | .slice _ | .owned _ | .held .. | .point .. => false
  | _ => true

/-- `t` is a type of the kind `k`, which is a scalar. -/
def HoldsScalar (p : Program) : Kind → Ty → Prop
  | .int, t => IsInt64 p t
  | .bool, t => IsBool p t
  | .str, t => IsString p t
  | .byte, t => IsByte p t
  | .err, t => t = .error
  | .const, _ | .nil, _ | .strct .., _ | .slice _, _ | .owned _, _ | .held .., _ | .point .., _ => False

/-- The fields of a struct type have the names and the kinds of `ks`. -/
inductive FieldTypes (p : Program) : List (String × Kind) → List (String × Ty) → Prop where
  | nil : FieldTypes p [] []
  | cons {f : String} {k : Kind} {t : Ty} {ks : List (String × Kind)} {ts : List (String × Ty)} :
    HoldsScalar p k t → FieldTypes p ks ts → FieldTypes p ((f, k) :: ks) ((f, t) :: ts)

/-- `t` is a type of the kind `k`, which the elements of a slice can have. -/
def HoldsElem (p : Program) : Kind → Ty → Prop
  | .strct T ks, t => t = .named T ∧ ∃ ts, under p t = some (.strct ts) ∧ FieldTypes p ks ts
  | .slice k, t => ∃ u, under p t = some (.slice u) ∧ HoldsElem p k u
  | k, t => HoldsScalar p k t

/-- The slice `r` has the elements `ws` in the store. Its array is an object of
its own. A `nil` slice has none. -/
def Backing (m : Store) (r : Option Memory.SliceRef) (ws : List Memory.Val) : Prop :=
  match r with
  | none => ws = []
  | some r => r.array.path = [] ∧ r.len = ws.length ∧ r.len ≤ r.cap ∧ ∃ as,
    m[r.array.addr]? = some (.var (.array as)) ∧ (as.drop r.offset).take r.len = ws

/-- `r` is the whole of an array of `O`, up to the capacity. A `nil` slice has no array. -/
def Whole (O : Nat → Prop) (m : Store) (r : Option Memory.SliceRef) : Prop :=
  ∀ s, r = some s → O s.array.addr ∧ s.offset = 0 ∧
    ∃ as, m[s.array.addr]? = some (.var (.array as)) ∧ s.cap = as.length

/-- The array of `r` is not in `O`. -/
def Apart (O : Nat → Prop) (r : Option Memory.SliceRef) : Prop :=
  ∀ s, r = some s → ¬ O s.array.addr

mutual

/-- `v` in `Spec/Eval.lean` and `w` with the type `t` in `Spec/Run.lean` are the
same value of a kind. `O` has the addresses of the arrays and structs that belong to one
variable. -/
inductive Has (p : Program) (O : Nat → Prop) (m : Store) : Kind → Eval.Val → Memory.Val → Ty → Prop where
  | int {i : Int} {t : Ty} : IsInt64 p t → InRange i → Has p O m .int (.int i) (.int i) t
  | const {i : Int} : InRange i → Has p O m .const (.int i) (.int i) .untypedInt
  | bool {b : Bool} {t : Ty} : IsBool p t ∨ t = .untypedBool → Has p O m .bool (.bool b) (.bool b) t
  | str {s : String} {t : Ty} :
    IsString p t ∨ t = .untypedString → Has p O m .str (.str s) (.str s) t
  | byte {b : UInt8} {t : Ty} : IsByte p t → Has p O m .byte (.int b.toNat) (.int b.toNat) t
  | err {e : error} : Has p O m .err (.err e) (.err e) .error
  | nil : Has p O m .nil (.err none) (.ptr none) .untypedNil
  | strct {T : String} {ks : List (String × Kind)} {vs : List (String × Eval.Val)}
      {ws : List (String × Memory.Val)} {ts : List (String × Ty)} {t : Ty} :
    t = .named T → under p t = some (.strct ts) → HasFields p O m ks vs ws ts → Has p O m (.strct T ks) (.strct vs) (.strct ws) t
  /-- The length is an `int`. -/
  | slice {k : Kind} {vs : List Eval.Val} {ws : List Memory.Val} {r : Option Memory.SliceRef}
      {t u : Ty} :
    under p t = some (.slice u) → HoldsElem p k u → Backing m r ws → InRange vs.length →
      HasElems p O m k u vs ws → Apart O r → Has p O m (.slice k) (.slice vs) (.slice r) t
  | owned {k : Kind} {vs : List Eval.Val} {ws : List Memory.Val} {r : Option Memory.SliceRef}
      {t u : Ty} :
    under p t = some (.slice u) → HoldsElem p k u → Backing m r ws → InRange vs.length →
      HasElems p O m k u vs ws → Whole O m r → Has p O m (.owned k) (.slice vs) (.slice r) t
  | held {k : Kind} {vs : List Eval.Val} {ws : List Memory.Val} {r : Option Memory.SliceRef}
      {t u : Ty} :
    under p t = some (.slice u) → HoldsElem p k u → Backing m r ws → InRange vs.length →
      HasElems p O m k u vs ws → Whole O m r → Has p O m (.held k r) (.slice vs) (.slice r) t
  | point {T : String} {ks : List (String × Kind)} {ac : Access} {vs : List (String × Eval.Val)}
      {ws : List (String × Memory.Val)} {ts : List (String × Ty)} {t : Ty} {c : Nat} :
    t = .ptr (.named T) → under p (.named T) = some (.strct ts) → m[c]? = some (.var (.strct ws)) →
      HasFields p O m ks vs ws ts → O c → Has p O m (.point T ks ac) (.strct vs) (.ptr (some { addr := c })) t

/-- `Has` for the fields of a struct, in the order of its type. -/
inductive HasFields (p : Program) (O : Nat → Prop) (m : Store) : List (String × Kind) → List (String × Eval.Val) →
    List (String × Memory.Val) → List (String × Ty) → Prop where
  | nil : HasFields p O m [] [] [] []
  | cons {f : String} {k : Kind} {v : Eval.Val} {w : Memory.Val} {t : Ty} {ks : List (String × Kind)}
      {vs : List (String × Eval.Val)} {ws : List (String × Memory.Val)} {ts : List (String × Ty)} :
    HoldsScalar p k t → Has p O m k v w t → HasFields p O m ks vs ws ts →
      HasFields p O m ((f, k) :: ks) ((f, v) :: vs) ((f, w) :: ws) ((f, t) :: ts)

/-- `Has` for the elements of a slice. -/
inductive HasElems (p : Program) (O : Nat → Prop) (m : Store) : Kind → Ty → List Eval.Val → List Memory.Val →
    Prop where
  | nil {k : Kind} {t : Ty} : HasElems p O m k t [] []
  | cons {k : Kind} {t : Ty} {v : Eval.Val} {w : Memory.Val} {vs : List Eval.Val}
      {ws : List Memory.Val} :
    Has p O m k v w t → HasElems p O m k t vs ws → HasElems p O m k t (v :: vs) (w :: ws)

end

/-- The arrays of the store `m`, and the objects of `O`, are in `m'` too. -/
def Arrays (O : Nat → Prop) (m m' : Store) : Prop :=
  ∀ (a : Nat) (v : Memory.Val), (O a ∨ ∃ es, v = .array es) → m[a]? = some (.var v) →
    m'[a]? = some (.var v)

/-- `Arrays` without the arrays in `O`. -/
def ArraysBut (O : Nat → Prop) (m m' : Store) : Prop :=
  ∀ (a : Nat) (es : List Memory.Val), ¬ O a → m[a]? = some (.var (.array es)) →
    m'[a]? = some (.var (.array es))

theorem Arrays.array {m m' : Store} (h : Arrays O m m') {a : Nat} {es : List Memory.Val} :
    m[a]? = some (.var (.array es)) → m'[a]? = some (.var (.array es)) := h a _ (.inr ⟨es, rfl⟩)

theorem Arrays.but {m m' : Store} (h : Arrays O m m') {O' : Nat → Prop} : ArraysBut O' m m' :=
  fun _ _ _ => h.array

theorem ArraysBut.trans {m₁ m₂ m₃ : Store} (h : ArraysBut O m₁ m₂) (h' : ArraysBut O m₂ m₃) :
    ArraysBut O m₁ m₃ := fun a es ho ha => h' a es ho (h a es ho ha)

theorem Arrays.of_prefix {m m' : Store} (h : m <+: m') : Arrays O m m' := by
  obtain ⟨l, rfl⟩ := h
  intro a v _ ha
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp ha).1]
  exact ha

theorem Arrays.trans {m₁ m₂ m₃ : Store} (h : Arrays O m₁ m₂) (h' : Arrays O m₂ m₃) :
    Arrays O m₁ m₃ := fun a v hv ha => h' a v hv (h a v hv ha)

/-- The objects of the store `m` are in `m'` too, except that the variables at
the addresses `c` may have other values. -/
def Kept (c : List Nat) (m m' : Store) : Prop :=
  ∀ (a : Nat) (o : Memory.Object), m[a]? = some o → ∃ o', m'[a]? = some o' ∧ (a ∉ c → o' = o) ∧
    ∀ w, o = .var w → ∃ w', o' = .var w'

theorem Kept.of_prefix {c : List Nat} {m m' : Store} (h : m <+: m') : Kept c m m' := by
  obtain ⟨l, rfl⟩ := h
  intro a o ha
  exact ⟨o, by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp ha).1]; exact ha,
    fun _ => rfl, fun w h => ⟨w, h⟩⟩

theorem Kept.trans {c : List Nat} {m₁ m₂ m₃ : Store} (h : Kept c m₁ m₂) (h' : Kept c m₂ m₃) :
    Kept c m₁ m₃ := by
  intro a o ha
  obtain ⟨o₂, h₂, e₂, v₂⟩ := h a o ha
  obtain ⟨o₃, h₃, e₃, v₃⟩ := h' a o₂ h₂
  exact ⟨o₃, h₃, fun hc => (e₃ hc).trans (e₂ hc), fun w hw =>
    let ⟨w₂, hw₂⟩ := v₂ w hw
    v₃ w₂ hw₂⟩

theorem Kept.length_le {c : List Nat} {m m' : Store} (h : Kept c m m') : m.length ≤ m'.length := by
  refine Nat.le_of_not_lt fun hl => ?_
  obtain ⟨o, ho, _⟩ := h _ _ (List.getElem?_eq_getElem hl)
  simp at ho

theorem Kept.mono {c c' : List Nat} {m m' : Store} (h : Kept c m m') (hc : ∀ a ∈ c, a ∈ c') :
    Kept c' m m' := fun a o ha =>
  let ⟨o', h1, h2, h3⟩ := h a o ha
  ⟨o', h1, fun hn => h2 fun h => hn (hc a h), h3⟩

theorem Kept.prefix {m m' : Store} (h : Kept [] m m') : m <+: m' := by
  refine List.prefix_iff_getElem?.mpr fun a ha => ?_
  obtain ⟨o, ho, he, _⟩ := h a _ (List.getElem?_eq_getElem ha)
  rw [ho, he (by simp)]

/-- A scalar has the same value in every store, whatever the variables own. -/
theorem Has.any {k : Kind} {v : Eval.Val} {w : Memory.Val} {t : Ty} (h : Has p O m k v w t)
    (hk : k.scalar) (m' : Store) {O' : Nat → Prop} : Has p O' m' k v w t := by
  cases h with
  | int h1 h2 => exact .int h1 h2
  | const h => exact .const h
  | bool h => exact .bool h
  | str h => exact .str h
  | byte h => exact .byte h
  | err => exact .err
  | nil => exact .nil
  | strct | slice | owned | held | point => cases hk

theorem HoldsScalar.scalar {k : Kind} {t : Ty} (h : HoldsScalar p k t) : k.scalar := by
  cases k <;> first | rfl | exact h.elim

theorem HasFields.any {ks : List (String × Kind)} {vs : List (String × Eval.Val)}
    {ws : List (String × Memory.Val)} {ts : List (String × Ty)} {O' : Nat → Prop}
    (h : HasFields p O m ks vs ws ts) (m' : Store) : HasFields p O' m' ks vs ws ts := by
  match h with
  | .nil => exact .nil
  | .cons ht hv h => exact .cons ht (hv.any ht.scalar m') (h.any m')

/-- The arrays of `m` that are not in `O` are in `m'` too, and they are not in `O'`. -/
def Shares (O : Nat → Prop) (m : Store) (O' : Nat → Prop) (m' : Store) : Prop :=
  ∀ (a : Nat) (es : List Memory.Val), ¬ O a → m[a]? = some (.var (.array es)) →
    ¬ O' a ∧ m'[a]? = some (.var (.array es))

theorem Shares.fewer {O' : Nat → Prop} (h : ∀ a, O' a → O a) : Shares O m O' m :=
  fun a _ hn ha => ⟨fun h' => hn (h a h'), ha⟩

theorem ArraysBut.shares {m m' : Store} (h : ArraysBut O m m') : Shares O m O m' :=
  fun a es hn ha => ⟨hn, h a es hn ha⟩

mutual

/-- An element of a slice keeps its value while the arrays do that belong to no variable. -/
theorem Has.share {k : Kind} {v : Eval.Val} {w : Memory.Val} {t u : Ty} {m' : Store} {O' : Nat → Prop}
    (h : Has p O m k v w t) (hk : HoldsElem p k u) (hm : Shares O m O' m') : Has p O' m' k v w t := by
  match h with
  | .strct hT hu h => exact .strct hT hu (h.any m')
  | .int h1 h2 => exact .int h1 h2
  | .const h => exact .const h
  | .bool h => exact .bool h
  | .str h => exact .str h
  | .byte h => exact .byte h
  | .err => exact .err
  | .nil => exact .nil
  | .slice (r := r) hu ht hb hr h ha =>
    refine .slice hu ht ?_ hr (h.share ht hm) ?_
    · cases r with
      | none => exact hb
      | some r =>
        obtain ⟨h1, h2, h3, as, h4, h5⟩ := hb
        exact ⟨h1, h2, h3, as, (hm _ _ (ha r rfl) h4).2, h5⟩
    · rintro s rfl
      obtain ⟨_, _, _, as, h4, _⟩ := hb
      exact (hm _ _ (ha s rfl) h4).1
  | .owned .. | .held .. | .point .. => exact hk.elim

theorem HasElems.share {k : Kind} {t u : Ty} {vs : List Eval.Val} {ws : List Memory.Val} {m' : Store}
    {O' : Nat → Prop} (h : HasElems p O m k t vs ws) (hk : HoldsElem p k u) (hm : Shares O m O' m') :
    HasElems p O' m' k t vs ws := by
  match h with
  | .nil => exact .nil
  | .cons hv h => exact .cons (hv.share hk hm) (h.share hk hm)

end

/-- Which variables own the arrays that a value does not reach does not matter. -/
theorem Has.reown {k : Kind} {v : Eval.Val} {w : Memory.Val} {O' : Nat → Prop} (h : Has p O m k v w t)
    (ho : ∀ a, a < m.length → (O' a ↔ O a)) : Has p O' m k v w t := by
  have lt : ∀ {r : Memory.SliceRef} {ws}, Backing m (some r) ws → r.array.addr < m.length :=
    fun ⟨_, _, _, _, h, _⟩ => (List.getElem?_eq_some_iff.mp h).1
  have hs : Shares O m O' m := fun a _ hn ha =>
    ⟨fun h => hn ((ho a (List.getElem?_eq_some_iff.mp ha).1).mp h), ha⟩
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
    exact .slice hu ht hb hr (h.share ht hs) fun s hs hn =>
      ha s hs ((ho _ (lt (hs ▸ hb))).mp hn)
  | owned hu ht hb hr h hw =>
    exact .owned hu ht hb hr (h.share ht hs) fun s hs =>
      let ⟨h1, h2⟩ := hw s hs
      ⟨(ho _ (lt (hs ▸ hb))).mpr h1, h2⟩
  | held hu ht hb hr h hw =>
    exact .held hu ht hb hr (h.share ht hs) fun s hs =>
      let ⟨h1, h2⟩ := hw s hs
      ⟨(ho _ (lt (hs ▸ hb))).mpr h1, h2⟩
  | point ht hu hc h hO =>
    exact .point ht hu hc (h.any m) ((ho _ (List.getElem?_eq_some_iff.mp hc).1).mpr hO)

theorem under_ptr (t : Ty) : under p (.ptr t) = some (.ptr t) := by
  simp [under, under.go, typeFuel]

/-- A variable does not hold an array. -/
theorem Has.not_array {k : Kind} {v : Eval.Val} {w : Memory.Val} {t : Ty} (h : Has p O m k v w t) :
    ∀ es, w ≠ .array es := by
  cases h <;> simp

theorem Backing.mono {m m' : Store} (hm : Arrays O m m') {r : Option Memory.SliceRef}
    {ws : List Memory.Val} (h : Backing m r ws) : Backing m' r ws := by
  cases r with
  | none => exact h
  | some r =>
    obtain ⟨h1, h2, h2', as, h3, h4⟩ := h
    exact ⟨h1, h2, h2', as, hm.array h3, h4⟩

theorem Backing.grow {m m' : Store} (hm : m <+: m') {r : Option Memory.SliceRef}
    {ws : List Memory.Val} (h : Backing m r ws) : Backing m' r ws :=
  h.mono (O := fun _ => False) (.of_prefix hm)

/-- A slice keeps its elements while the arrays do that belong to no variable. -/
theorem Backing.but {m m' : Store} {r : Option Memory.SliceRef} {ws : List Memory.Val}
    (h : Backing m r ws) (ha : Apart O r) (hm : ArraysBut O m m') : Backing m' r ws := by
  cases r with
  | none => exact h
  | some r =>
    obtain ⟨h1, h2, h2', as, h3, h4⟩ := h
    exact ⟨h1, h2, h2', as, hm _ _ (ha r rfl) h3, h4⟩

mutual

/-- A value stays the same while the arrays do. -/
theorem Has.mono {m m' : Store} (hm : Arrays O m m') {k : Kind} {v : Eval.Val} {w : Memory.Val}
    {t : Ty} (h : Has p O m k v w t) : Has p O m' k v w t := by
  match h with
  | .int h1 h2 => exact .int h1 h2
  | .const h => exact .const h
  | .bool h => exact .bool h
  | .str h => exact .str h
  | .byte h => exact .byte h
  | .err => exact .err
  | .nil => exact .nil
  | .strct hT hu h => exact .strct hT hu (h.mono hm)
  | .slice hu ht hb hr h ha => exact .slice hu ht (hb.mono hm) hr (h.mono hm) ha
  | .owned hu ht hb hr h hw =>
    exact .owned hu ht (hb.mono hm) hr (h.mono hm) fun s hs =>
      let ⟨h1, h2, as, h3, h4⟩ := hw s hs
      ⟨h1, h2, as, hm.array h3, h4⟩
  | .held hu ht hb hr h hw =>
    exact .held hu ht (hb.mono hm) hr (h.mono hm) fun s hs =>
      let ⟨h1, h2, as, h3, h4⟩ := hw s hs
      ⟨h1, h2, as, hm.array h3, h4⟩
  | .point ht hu hc h hO => exact .point ht hu (hm _ _ (.inl hO) hc) (h.mono hm) hO

theorem HasFields.mono {m m' : Store} (hm : Arrays O m m') {ks : List (String × Kind)}
    {vs : List (String × Eval.Val)} {ws : List (String × Memory.Val)} {ts : List (String × Ty)}
    (h : HasFields p O m ks vs ws ts) : HasFields p O m' ks vs ws ts := by
  match h with
  | .nil => exact .nil
  | .cons ht hv h => exact .cons ht (hv.mono hm) (h.mono hm)

theorem HasElems.mono {m m' : Store} (hm : Arrays O m m') {k : Kind} {t : Ty} {vs : List Eval.Val}
    {ws : List Memory.Val} (h : HasElems p O m k t vs ws) : HasElems p O m' k t vs ws := by
  match h with
  | .nil => exact .nil
  | .cons hv h => exact .cons (hv.mono hm) (h.mono hm)

end

/-- A field has the same value in both. -/
theorem HasFields.lookup {ks : List (String × Kind)} {vs : List (String × Eval.Val)}
    {ws : List (String × Memory.Val)} {ts : List (String × Ty)} (h : HasFields p O m ks vs ws ts)
    {f : String} {k : Kind} (hf : ks.lookup f = some k) :
    ∃ v w t, vs.lookup f = some v ∧ ws.lookup f = some w ∧ ts.lookup f = some t ∧
      HoldsScalar p k t ∧ Has p O m k v w t := by
  match h with
  | .nil => cases hf
  | .cons (f := g) (k := k') ht hv h =>
    simp only [List.lookup_cons] at hf ⊢
    by_cases e : f = g
    · subst e
      simp only [beq_self_eq_true, Option.some.injEq] at hf ⊢
      subst hf
      exact ⟨_, _, _, rfl, rfl, rfl, ht, hv⟩
    · simp only [beq_eq_false_iff_ne.mpr e] at hf ⊢
      exact h.lookup hf

/-- The step `y` of the store interpreter ends as `x` does: with the same value
of the kind `k`, or with a panic. It keeps the store. -/
def Agrees (p : Program) (O : Nat → Prop) (k : Kind) (m : Store) (x : Core.Res Eval.Val Eval.Val) (y : M TVal) :
    Prop :=
  match x with
  | some (.ok v) => ∃ w t, Has p O m k v w t ∧ y m = some (.ok (w, t), m)
  | some (.error v) => ∃ e, y m = some (.error e, m) ∧ v = .panic e
  | none => False

/-- The kind of the result of an operator other than `&&` and `||`. An operator
on two constants is left out, because `Spec/Eval.lean` wraps its result and Go
does not. -/
def opKind : BinOp → Kind → Kind → Option Kind
  | .add, .str, .str => some .str
  | .add, a, b | .sub, a, b | .mul, a, b | .quo, a, b | .rem, a, b => ints a b .int
  | .eq, .bool, .bool | .ne, .bool, .bool => some .bool
  | .eq, .str, .str | .ne, .str, .str | .lt, .str, .str | .le, .str, .str | .gt, .str, .str
  | .ge, .str, .str => some .bool
  | .eq, .err, .nil | .eq, .nil, .err | .ne, .err, .nil | .ne, .nil, .err => some .bool
  | .eq, a, b | .ne, a, b | .lt, a, b | .le, a, b | .gt, a, b | .ge, a, b => ints a b .bool
  | .land, _, _ | .lor, _, _ => none
where
  ints : Kind → Kind → Kind → Option Kind
    | .int, .int, k | .int, .const, k | .const, .int, k => some k
    | _, _, _ => none

/-- Two integers that are not both constants. -/
theorem unify_ints {v₁ v₂ : Eval.Val} {w₁ w₂ : Memory.Val} {s₁ s₂ : Ty} {k₁ k₂ k r : Kind}
    (h : opKind.ints k₁ k₂ k = some r) (h₁ : Has p O m k₁ v₁ w₁ s₁) (h₂ : Has p O m k₂ v₂ w₂ s₂) :
    r = k ∧ ∃ a b t, IsInt64 p t ∧ InRange a ∧ InRange b ∧ v₁ = .int a ∧ w₁ = .int a ∧
      v₂ = .int b ∧ w₂ = .int b ∧ unify p (w₁, s₁) (w₂, s₂) = some (.int a, .int b, t) := by
  have typed : ∀ {t : Ty}, IsInt64 p t → t ≠ .untypedInt ∧ t ≠ .untypedBool ∧
      t ≠ .untypedString ∧ t ≠ .untypedNil := by
    rintro t ⟨name, ht⟩
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rintro rfl <;> simp at ht
  cases h₁ <;> cases h₂ <;> simp only [opKind.ints, Option.some.injEq, reduceCtorEq] at h <;>
    subst h
  · next a r₁ i₁ b r₂ i₂ =>
    refine ⟨rfl, a, b, s₁, i₁, r₁, r₂, rfl, rfl, rfl, rfl, ?_⟩
    obtain ⟨n₁, n₂, n₃, n₄⟩ := typed i₁
    obtain ⟨m₁, m₂, m₃, m₄⟩ := typed i₂
    obtain ⟨name, ht⟩ := i₁
    have := assignable_typed (v := .int b) ht (by simp) m₁ m₄
    cases s₁ <;> simp_all [unify]
  · next a r₁ i₁ b r₂ =>
    refine ⟨rfl, a, b, s₁, i₁, r₁, r₂, rfl, rfl, rfl, rfl, ?_⟩
    obtain ⟨n₁, n₂, n₃, n₄⟩ := typed i₁
    have := assignable_int i₁ r₂
    cases s₁ <;> simp_all [unify]
  · next a r₁ b r₂ i₂ =>
    refine ⟨rfl, a, b, s₂, i₂, r₁, r₂, rfl, rfl, rfl, rfl, ?_⟩
    obtain ⟨n₁, n₂, n₃, n₄⟩ := typed i₂
    have := assignable_int i₂ r₁
    cases s₂ <;> simp_all [unify]

/-- Unfold `Eval.eval` of an expression, with its operands from left to right. -/
macro "eval_left" : tactic => `(tactic|
  (rw [Eval.eval]
   try simp only [Eval.inOrder_toProgram, Eval.inOrder_late, Eval.both_then, Bool.and_false,
    Eval.BinOp.of, Eval.caseEq, String.reduceEq, ↓reduceIte, reduceCtorEq]))

theorem has_bool {b c : Bool} (h : b = c) :
    Has p O m .bool (.bool b) (.bool c) .untypedBool := h ▸ .bool (.inr rfl)

theorem binary_ints (ht : IsInt64 p t) {op : String} {o : BinOp}
    (ho : BinOp.ofString? op = some o) {a b : Int} (ha : InRange a) {s₁ s₂ : Ty} {k : Kind}
    (hk : opKind o .int .int = some k)
    (hu : unify p (.int a, s₁) (.int b, s₂) = some (.int a, .int b, t)) :
    Agrees p O k m (Eval.operate o (.int a) (.int b)) (binary p op (.int a, s₁) (.int b, s₂)) := by
  have hr := wrap64_eq (tmod_inRange ha b)
  have ht' := ht
  obtain ⟨name, ht'⟩ := ht'
  unfold BinOp.ofString? at ho
  split at ho <;> simp only [Option.some.injEq, reduceCtorEq] at ho <;> subst ho <;>
    simp only [opKind, opKind.ints, Option.some.injEq, reduceCtorEq] at hk <;> subst hk <;>
    rcases Decidable.em (b = 0) with rfl | hb <;>
    simp_all [Agrees, Eval.operate, Eval.binary, Eval.eqVal, Memory.eqVal, binary, ofOption,
      ofRes, arith, wrap_eq_wrap64, reads, order, equal, bind_apply, map_apply,
      Core.Res.lift, Core.Res.ok, Core.Res.fail]
  all_goals first
    | exact rfl
    | exact .int ht (wrap64_inRange _)
    | exact .int ht (tmod_inRange ha _)
    | exact .int ht ha
    | (refine has_bool ?_
       rw [Bool.eq_iff_iff]
       try simp
       try omega)

/-- A comparison of two integers gives the same result in every type. -/
theorem compare_ints {op : String} {o : BinOp} (ho : BinOp.ofString? op = some o)
    (hk : opKind o .int .int = some .bool) {a b : Int} {s₁ s₂ : Ty}
    (hu : unify p (.int a, s₁) (.int b, s₂) = some (.int a, .int b, t)) (h₁ : s₁ ≠ .untypedNil) (h₂ : s₂ ≠ .untypedNil) :
    Agrees p O .bool m (Eval.operate o (.int a) (.int b)) (binary p op (.int a, s₁) (.int b, s₂)) := by
  unfold BinOp.ofString? at ho
  split at ho <;> simp only [Option.some.injEq, reduceCtorEq] at ho <;> subst ho <;>
    simp only [opKind, opKind.ints, Option.some.injEq, reduceCtorEq] at hk <;>
    simp_all [Agrees, Eval.operate, Eval.binary, Eval.eqVal, Memory.eqVal, binary, ofOption,
      reads, order, equal, bind_apply, map_apply, Core.Res.lift]
  all_goals
    refine has_bool ?_
    rw [Bool.eq_iff_iff]
    try simp
    try omega

/-- A byte has the same value in each type of bytes. -/
theorem assignable_byte (ht : IsByte p t) {i : Int} (h : 0 ≤ i ∧ i < 256) {s : Ty}
    (hs : s = .untypedInt ∨ IsByte p s) : assignable p t (.int i, s) = some (.int i) := by
  obtain ⟨name, ht⟩ := ht
  rcases hs with rfl | ⟨_, hs⟩
  · have : i % 256 = i := by omega
    simp [assignable, ht, fits, wrap, this]
  · exact assignable_typed ht (by simp) (by rintro rfl; simp at hs) (by rintro rfl; simp at hs)

theorem unify_bytes {a b : Int} {s₁ s₂ : Ty} (h₁ : IsByte p s₁) (h₂ : s₂ = .untypedInt ∨ IsByte p s₂)
    (hb : 0 ≤ b ∧ b < 256) : unify p (.int a, s₁) (.int b, s₂) = some (.int a, .int b, s₁) := by
  have ha := assignable_byte h₁ hb h₂
  obtain ⟨_, h₁⟩ := h₁
  rcases h₂ with rfl | ⟨_, h₂⟩
  · cases s₁ <;> simp_all [unify]
  · cases s₁ <;> cases s₂ <;> simp_all [unify]

/-- A byte and an untyped constant or a byte, in any order. -/
theorem unify_byte {a b : Int} {s₁ s₂ : Ty} (h₁ : s₁ = .untypedInt ∨ IsByte p s₁) (h₂ : s₂ = .untypedInt ∨ IsByte p s₂)
    (h : IsByte p s₁ ∨ IsByte p s₂) (ha : 0 ≤ a ∧ a < 256) (hb : 0 ≤ b ∧ b < 256) :
    ∃ t, unify p (.int a, s₁) (.int b, s₂) = some (.int a, .int b, t) := by
  by_cases h' : IsByte p s₁
  · exact ⟨_, unify_bytes h' h₂ hb⟩
  · obtain rfl : s₁ = .untypedInt := h₁.resolve_right h'
    have h := h.resolve_left h'
    have := assignable_byte h ha (.inl rfl)
    obtain ⟨_, h⟩ := h
    exact ⟨s₂, by cases s₂ <;> simp_all [unify]⟩

/-- Two strings, or two booleans, keep their values. -/
theorem unify_same {v₁ v₂ : Eval.Val} {w₁ w₂ : Memory.Val} {s₁ s₂ : Ty} {k : Kind}
    (hk : k = .bool ∨ k = .str) (h₁ : Has p O m k v₁ w₁ s₁) (h₂ : Has p O m k v₂ w₂ s₂) :
    ∃ t, Has p O m k v₁ w₁ t ∧ unify p (w₁, s₁) (w₂, s₂) = some (w₁, w₂, t) := by
  have typed : ∀ {t : Ty}, IsBool p t ∨ IsString p t → t ≠ .untypedInt ∧ t ≠ .untypedBool ∧
      t ≠ .untypedString ∧ t ≠ .untypedNil := by
    rintro t ht
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rintro rfl <;> simp [IsBool, IsString] at ht
  cases h₁ <;> cases h₂ <;> simp only [reduceCtorEq, or_self, or_true, true_or] at hk
  · next b₁ t₁ b₂ t₂ =>
    rcases t₁ with t₁ | rfl
    · obtain ⟨n₁, n₂, n₃, n₄⟩ := typed (.inl t₁)
      refine ⟨s₁, .bool (.inl t₁), ?_⟩
      have other : s₂ ≠ .untypedInt ∧ s₂ ≠ .untypedNil := by
        rcases t₂ with h | h
        · exact ⟨(typed (.inl h)).1, (typed (.inl h)).2.2.2⟩
        · simp [h]
      have := assignable_typed (s := s₂) (v := .bool b₂) t₁ (by simp)
        other.1 other.2
      cases s₁ <;> simp_all [unify]
    · rcases t₂ with t₂ | rfl
      · obtain ⟨n₁, n₂, n₃, n₄⟩ := typed (.inl t₂)
        refine ⟨s₂, .bool (.inl t₂), ?_⟩
        have := assignable_typed (s := .untypedBool) (v := .bool b₁) t₂ (by simp) (by simp) (by simp)
        cases s₂ <;> simp_all [unify]
      · exact ⟨_, .bool (.inr rfl), by simp [unify]⟩
  · next b₁ t₁ b₂ t₂ =>
    rcases t₁ with t₁ | rfl
    · obtain ⟨n₁, n₂, n₃, n₄⟩ := typed (.inr t₁)
      refine ⟨s₁, .str (.inl t₁), ?_⟩
      have other : s₂ ≠ .untypedInt ∧ s₂ ≠ .untypedNil := by
        rcases t₂ with h | h
        · exact ⟨(typed (.inr h)).1, (typed (.inr h)).2.2.2⟩
        · simp [h]
      have := assignable_typed (s := s₂) (v := .str b₂) t₁ (by simp)
        other.1 other.2
      cases s₁ <;> simp_all [unify]
    · rcases t₂ with t₂ | rfl
      · obtain ⟨n₁, n₂, n₃, n₄⟩ := typed (.inr t₂)
        refine ⟨s₂, .str (.inl t₂), ?_⟩
        have := assignable_typed (s := .untypedString) (v := .str b₁) t₂ (by simp) (by simp) (by simp)
        cases s₂ <;> simp_all [unify]
      · exact ⟨_, .str (.inr rfl), by simp [unify]⟩

/-- An operator on two strings. -/
theorem binary_strings {op : String} {o : BinOp} (ho : BinOp.ofString? op = some o) {k : Kind}
    (hk : opKind o .str .str = some k) {a b : String} {s₁ s₂ : Ty} (ht : IsString p t ∨ t = .untypedString)
    (hu : unify p (.str a, s₁) (.str b, s₂) = some (.str a, .str b, t)) :
    Agrees p O k m (Eval.operate o (.str a) (.str b)) (binary p op (.str a, s₁) (.str b, s₂)) := by
  have hs : Has p O m .str (.str (a ++ b)) (.str (a ++ b)) t := .str ht
  obtain ⟨u, hu'⟩ : ∃ u, under p t = some u := by
    rcases ht with ht | rfl
    · exact ⟨_, ht⟩
    · exact ⟨_, under_untypedString⟩
  unfold BinOp.ofString? at ho
  split at ho <;> simp only [Option.some.injEq, reduceCtorEq] at ho <;> subst ho <;>
    simp only [opKind, opKind.ints, Option.some.injEq, reduceCtorEq] at hk <;> subst hk <;>
    simp_all [Agrees, Eval.operate, Eval.binary, Eval.eqVal, Memory.eqVal, binary, ofOption,
      reads, order, equal, bind_apply, map_apply, Core.Res.lift, Eval.strBytes, bytes]
  all_goals
    refine has_bool ?_
    rw [Bool.eq_iff_iff]
    try simp
  -- `x ≤ y` on lists is `¬ y < x` by definition.
  all_goals exact Decidable.not_not.symm

/-- `==` and `!=` on two booleans. -/
theorem binary_bools {op : String} {o : BinOp} (ho : BinOp.ofString? op = some o) {k : Kind}
    (hk : opKind o .bool .bool = some k) {a b : Bool} {s₁ s₂ : Ty}
    (hu : unify p (.bool a, s₁) (.bool b, s₂) = some (.bool a, .bool b, t)) :
    Agrees p O k m (Eval.operate o (.bool a) (.bool b)) (binary p op (.bool a, s₁) (.bool b, s₂)) := by
  unfold BinOp.ofString? at ho
  split at ho <;> simp only [Option.some.injEq, reduceCtorEq] at ho <;> subst ho <;>
    simp only [opKind, opKind.ints, Option.some.injEq, reduceCtorEq] at hk <;> subst hk <;>
    simp_all [Agrees, Eval.operate, Eval.binary, Eval.eqVal, Memory.eqVal, binary, ofOption,
      reads, equal, bind_apply, map_apply, Core.Res.lift] <;>
    refine has_bool ?_ <;> cases a <;> cases b <;> rfl

/-- An error compared with `nil`. -/
theorem binary_errors {op : String} {o : BinOp} (ho : BinOp.ofString? op = some o) {k₁ k₂ k : Kind}
    (he : k₁ = .err ∧ k₂ = .nil ∨ k₁ = .nil ∧ k₂ = .err) (hk : opKind o k₁ k₂ = some k)
    {v₁ v₂ : Eval.Val} {w₁ w₂ : Memory.Val} {s₁ s₂ : Ty} (h₁ : Has p O m k₁ v₁ w₁ s₁)
    (h₂ : Has p O m k₂ v₂ w₂ s₂) :
    Agrees p O k m (Eval.operate o v₁ v₂) (binary p op (w₁, s₁) (w₂, s₂)) := by
  have hz : zero p .error = some (.err none) := by
    show zeroAt p 64 .error = _
    rw [zeroAt]
    simp
  have ha : assignable p .error (.ptr none, .untypedNil) = some (.err none) := by
    simp [assignable, hz]
  unfold BinOp.ofString? at ho
  rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases h₁ <;> cases h₂ <;>
    split at ho <;> simp only [Option.some.injEq, reduceCtorEq] at ho <;> subst ho <;>
    simp only [opKind, opKind.ints, Option.some.injEq, reduceCtorEq] at hk <;> subst hk <;>
    simp [Agrees, Eval.operate, Eval.binary, Eval.eqVal, Memory.eqVal, binary, ofOption,
      reads, equal, unify, ha, bind_apply, map_apply, Core.Res.lift] <;>
    exact has_bool rfl

/-- The operators other than `&&` and `||` agree. -/
theorem binary_agrees {op : String} {o : BinOp} (ho : BinOp.ofString? op = some o)
    {k₁ k₂ k : Kind} (hk : opKind o k₁ k₂ = some k) {v₁ v₂ : Eval.Val} {w₁ w₂ : Memory.Val}
    {s₁ s₂ : Ty} (h₁ : Has p O m k₁ v₁ w₁ s₁) (h₂ : Has p O m k₂ v₂ w₂ s₂) :
    Agrees p O k m (Eval.operate o v₁ v₂) (binary p op (w₁, s₁) (w₂, s₂)) := by
  by_cases he : k₁ = .err ∧ k₂ = .nil ∨ k₁ = .nil ∧ k₂ = .err
  · exact binary_errors ho he hk h₁ h₂
  by_cases hb : k₁ = .bool ∧ k₂ = .bool
  · obtain ⟨rfl, rfl⟩ := hb
    obtain ⟨t, _, hu⟩ := unify_same (.inl rfl) h₁ h₂
    cases h₁; cases h₂
    exact binary_bools ho hk hu
  by_cases hs : k₁ = .str ∧ k₂ = .str
  · obtain ⟨rfl, rfl⟩ := hs
    obtain ⟨t, ht, hu⟩ := unify_same (.inr rfl) h₁ h₂
    cases h₁; cases h₂; cases ht with | str ht => exact binary_strings ho hk ht hu
  · have : ∃ r, opKind.ints k₁ k₂ r = some k ∧ opKind o .int .int = some r := by
      cases o <;> cases k₁ <;> cases k₂ <;> simp_all [opKind, opKind.ints]
    obtain ⟨r, hr, ho'⟩ := this
    obtain ⟨rfl, a, b, t, ht, ha, _, rfl, rfl, rfl, rfl, hu⟩ := unify_ints hr h₁ h₂
    exact binary_ints ht ho ha ho' hu

end tolean.Go.Run
