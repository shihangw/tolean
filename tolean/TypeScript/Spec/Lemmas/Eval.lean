/-
Facts about the interpreter in `tolean.TypeScript.Spec.Eval`, for certificates.

They are proved from the interpreter's definitions, so they need no audit. A
certificate writes each value as a `Val` with the encoders, and its loop
lemmas read the values of a loop's variables back out of an environment with
the decoders at the end of this file.
-/
import tolean.TypeScript.Spec.Eval
import tolean.TypeScript.Spec.Record

namespace tolean.TypeScript.Eval

variable {N : Type}

/-- A record keeps its own properties in literal insertion order. -/
def encRecord {V : Type} (enc : V → Val N) (record : JSRecord V) : Val N :=
  .obj (record.fields.map fun (key, value) => (key, enc value))

/-- Decode a record's fields without changing their order. -/
def decRecord {V : Type} (dec : Option (Val N) → V) : Option (Val N) → JSRecord V
  | some (.obj fields) => ⟨fields.map fun (key, value) => (key, dec (some value))⟩
  | _ => ⟨[]⟩

/-- A record of a trusted type is an object without a prototype, as
`Object.create(null)` makes one. This is how a certificate states the
assumption that `/** @tolean trusted */` declares. -/
def encTrustedRecord {V : Type} (enc : V → Val N) (record : JSRecord V) : Val N :=
  .dict (record.fields.map fun (key, value) => (key, enc value))

/-- Decode the fields of an object without a prototype. -/
def decTrustedRecord {V : Type} (dec : Option (Val N) → V) : Option (Val N) → JSRecord V
  | some (.dict fields) => ⟨fields.map fun (key, value) => (key, dec (some value))⟩
  | _ => ⟨[]⟩

/-! ### String-keyed record lookup -/

/-- Lookup succeeds exactly when the key is own or is not a name on
Object.prototype. A conditional record certificate assumes that its IR run
returns a result; this is the local condition at each record lookup. -/
theorem getKey_success_iff (fields : List (String × Val N)) (key : JSString) :
    (getKey fields key).isSome = true ↔
      (fields.find? fun p => JSString.ofString p.1 == key).isSome = true ∨
      objectPrototypeNames.any (fun n => JSString.ofString n == key) = false := by
  unfold getKey
  cases h : fields.find? (fun p => JSString.ofString p.1 == key) with
  | none =>
    simp only [Option.map_none, Option.isSome_none, Bool.false_eq_true, false_or]
    split <;> simp_all
  | some entry => simp

/-- On a successful lookup, an absent own property gives undefined. This
equation lets a conditional printer link use a total Option lookup without
treating an absent inherited property as undefined. -/
theorem getKey_eq_of_success (fields : List (String × Val N)) (key : JSString)
    (h : (getKey fields key).isSome = true) :
    getKey fields key =
      some (((fields.find? fun p => JSString.ofString p.1 == key).map (·.2)).getD .undefined) := by
  unfold getKey at *
  cases hf : fields.find? (fun p => JSString.ofString p.1 == key) with
  | none =>
    simp only [hf, Option.map_none, Option.getD_none] at *
    split at h <;> simp_all
  | some entry => rfl

/-! ### Calls -/

/-- A call with an argument for each parameter binds each parameter to its
argument. -/
@[simp] theorem bindArgs_of_length {params : List String} {vs : List (Val N)}
    (h : params.length = vs.length) : bindArgs params vs = some (params.zip vs).reverse := by
  simp [bindArgs, h]

/-- A call that passes `undefined` for its last parameters binds what a call
that leaves them out binds. -/
theorem bindArgs_append_undefined {params : List String} {vs : List (Val N)} {k : Nat} {env : Env N}
    (h : bindArgs params (vs ++ List.replicate k .undefined) = some env) : bindArgs params vs = some env := by
  unfold bindArgs at h ⊢
  simp only [List.length_append, List.length_replicate] at h
  split at h
  · simp at h
  · rename_i hle
    rw [if_neg (by omega)]
    simp only [Option.some.injEq] at h ⊢
    rw [← h, List.append_assoc, List.replicate_append_replicate]
    congr 4
    omega

/-! ### Equality with `null` -/

section
variable [JSNumber N]

/-- `null == b` is `null === b` when `b` is not `undefined`. `null` is
loosely equal only to `null` and `undefined` (ECMA-262 §7.2.14). -/
theorem looseEq_null_left (b : Val N) (hb : b ≠ .undefined) : looseEq .null b = strictEq .null b := by
  cases b <;> first | rfl | exact absurd rfl hb

/-- `a == null` is `a === null` when `a` is not `undefined`, for the same
reason. -/
theorem looseEq_null_right (a : Val N) (ha : a ≠ .undefined) : looseEq a .null = strictEq a .null := by
  cases a <;> first | rfl | exact absurd rfl ha

/-- Finding the first entry with a key gives the value that `lookup` gives. -/
theorem find?_fst_lookup {β : Type} : ∀ (l : List (String × β)) (a : String),
    (l.find? fun p => p.1 == a).map (·.2) = l.lookup a
  | [], _ => rfl
  | (k, b) :: es, a => by
    by_cases h : k = a
    · subst h
      simp [List.find?, List.lookup]
    · have h₁ : (k == a) = false := by simpa using h
      have h₂ : (a == k) = false := by simpa using Ne.symm h
      simp only [List.find?, List.lookup, h₁, h₂]
      exact find?_fst_lookup es a

omit [JSNumber N] in
/-- A key that is the code units of a name reads the property of that name. -/
theorem getKey_ofString (fields : List (String × Val N)) (name : String) :
    getKey fields (JSString.ofString name) = getProp fields name := by
  have hf : (fun p : String × Val N => JSString.ofString p.1 == JSString.ofString name) =
      fun p => p.1 == name := by
    funext p
    exact Bool.eq_iff_iff.mpr (by simp)
  have hn : objectPrototypeNames.any (fun n => JSString.ofString n == JSString.ofString name) =
      objectPrototypeNames.contains name := by
    rw [List.contains_eq_any_beq]
    congr 1
    funext n
    refine Bool.eq_iff_iff.mpr ⟨fun h => ?_, fun h => ?_⟩
    · simp only [beq_iff_eq, JSString.ofString_inj] at h
      simp [h]
    · simp only [beq_iff_eq] at h
      simp [h]
  simp only [getKey, getProp, hf, hn, find?_fst_lookup]

/-- `obj[key]` with a string key reads the property that the string names, as
`obj.name` does, because `ToPropertyKey` of a string is the string itself
(ECMA-262 §13.3.2.1). -/
theorem eval_index_str {m : Scope} {fuel : Nat} {env : Env N} {sp obj key}
    {fields : List (String × Val N)} {name : String}
    (ho : eval m fuel env obj = some (.obj fields)) (hk : eval m fuel env key = some (.str name)) :
    eval m fuel env (.index sp obj key) = getProp fields name := by
  rw [eval.eq_def]
  simp only [ho, hk, Option.bind_eq_bind, Option.bind_some, getKey_ofString]

end

/-! ### Environments -/

theorem Env.set_cons (k n : String) (w v : Val N) (rest : Env N) :
    Env.set ((k, w) :: rest) n v = if k = n then (k, v) :: rest else (k, w) :: Env.set rest n v := by
  by_cases h : k = n <;> simp [Env.set, h]

theorem Env.lookup_cons (k n : String) (w : Val N) (rest : Env N) :
    List.lookup n ((k, w) :: rest) = if n = k then some w else List.lookup n rest := by
  by_cases h : n = k
  · subst h; simp [List.lookup]
  · have hb : (n == k) = false := by simpa using h
    simp only [List.lookup, hb, h, if_false]

theorem Env.length_set (ρ : Env N) (n : String) (v : Val N) : (ρ.set n v).length = ρ.length := by
  induction ρ with
  | nil => rfl
  | cons p rest ih => obtain ⟨k, w⟩ := p; rw [Env.set_cons]; split <;> simp [ih]

theorem Env.set_set (ρ : Env N) (n : String) (a b : Val N) : (ρ.set n a).set n b = ρ.set n b := by
  induction ρ with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨k, w⟩ := p
    by_cases h : k = n <;> simp [Env.set_cons, h, ih]

theorem Env.set_of_lookup (ρ : Env N) (n : String) (v : Val N) (h : ρ.lookup n = some v) : ρ.set n v = ρ := by
  induction ρ with
  | nil => simp [List.lookup] at h
  | cons p rest ih =>
    obtain ⟨k, w⟩ := p
    rw [Env.lookup_cons] at h
    by_cases hk : k = n
    · subst hk; simp at h; simp [Env.set_cons, h]
    · have : ¬ n = k := fun e => hk e.symm
      simp [this] at h; simp [Env.set_cons, hk, ih h]

theorem Env.lookup_set_same (ρ : Env N) (n : String) (v : Val N) (h : (ρ.lookup n).isSome) :
    (ρ.set n v).lookup n = some v := by
  induction ρ with
  | nil => simp [List.lookup] at h
  | cons p rest ih =>
    obtain ⟨k, w⟩ := p
    rw [Env.lookup_cons] at h
    by_cases hk : k = n
    · subst hk; simp [Env.set_cons]
    · have : ¬ n = k := fun e => hk e.symm
      simp only [this, if_false] at h
      simp [Env.set_cons, hk, Env.lookup_cons, this, ih h]

theorem Env.lookup_set_ne (ρ : Env N) (n k : String) (v : Val N) (h : n ≠ k) :
    (ρ.set n v).lookup k = ρ.lookup k := by
  induction ρ with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨j, w⟩ := p
    by_cases hj : j = n
    · subst hj; simp [Env.set_cons, Env.lookup_cons, Ne.symm h]
    · simp [Env.set_cons, hj, Env.lookup_cons, ih]

theorem Env.set_comm (ρ : Env N) (a b : String) (x y : Val N) (h : a ≠ b) :
    (ρ.set a x).set b y = (ρ.set b y).set a x := by
  induction ρ with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨k, w⟩ := p
    by_cases ha : k = a
    · subst ha; simp [Env.set_cons, h]
    · by_cases hb : k = b
      · subst hb; simp [Env.set_cons, ha]
      · simp [Env.set_cons, ha, hb, ih]

/-! A later `set` of a name moves into the earlier `set` of the same name,
past the `set`s of other names in between. The environment keeps the order
of its names, so the result does not depend on the order of the writes. -/

@[simp] theorem Env.set_merge1 (ρ : Env N) (a b1 : String) (x z y1 : Val N) (h1 : a ≠ b1) :
    ((ρ.set a x).set b1 y1).set a z = ((ρ.set a z).set b1 y1) := by
  simp only [Env.set_comm _ a _ _ _ h1, Env.set_set]

@[simp] theorem Env.set_merge2 (ρ : Env N) (a b1 b2 : String) (x z y1 y2 : Val N) (h1 : a ≠ b1) (h2 : a ≠ b2) :
    (((ρ.set a x).set b1 y1).set b2 y2).set a z = (((ρ.set a z).set b1 y1).set b2 y2) := by
  simp only [Env.set_comm _ a _ _ _ h2, Env.set_comm _ a _ _ _ h1, Env.set_set]

@[simp] theorem Env.set_merge3 (ρ : Env N) (a b1 b2 b3 : String) (x z y1 y2 y3 : Val N) (h1 : a ≠ b1) (h2 : a ≠ b2) (h3 : a ≠ b3) :
    ((((ρ.set a x).set b1 y1).set b2 y2).set b3 y3).set a z = ((((ρ.set a z).set b1 y1).set b2 y2).set b3 y3) := by
  simp only [Env.set_comm _ a _ _ _ h3, Env.set_comm _ a _ _ _ h2, Env.set_comm _ a _ _ _ h1, Env.set_set]

@[simp] theorem Env.set_merge4 (ρ : Env N) (a b1 b2 b3 b4 : String) (x z y1 y2 y3 y4 : Val N) (h1 : a ≠ b1) (h2 : a ≠ b2) (h3 : a ≠ b3) (h4 : a ≠ b4) :
    (((((ρ.set a x).set b1 y1).set b2 y2).set b3 y3).set b4 y4).set a z = (((((ρ.set a z).set b1 y1).set b2 y2).set b3 y3).set b4 y4) := by
  simp only [Env.set_comm _ a _ _ _ h4, Env.set_comm _ a _ _ _ h3, Env.set_comm _ a _ _ _ h2, Env.set_comm _ a _ _ _ h1, Env.set_set]

@[simp] theorem Env.set_merge5 (ρ : Env N) (a b1 b2 b3 b4 b5 : String) (x z y1 y2 y3 y4 y5 : Val N) (h1 : a ≠ b1) (h2 : a ≠ b2) (h3 : a ≠ b3) (h4 : a ≠ b4) (h5 : a ≠ b5) :
    ((((((ρ.set a x).set b1 y1).set b2 y2).set b3 y3).set b4 y4).set b5 y5).set a z = ((((((ρ.set a z).set b1 y1).set b2 y2).set b3 y3).set b4 y4).set b5 y5) := by
  simp only [Env.set_comm _ a _ _ _ h5, Env.set_comm _ a _ _ _ h4, Env.set_comm _ a _ _ _ h3, Env.set_comm _ a _ _ _ h2, Env.set_comm _ a _ _ _ h1, Env.set_set]

@[simp] theorem Env.set_merge6 (ρ : Env N) (a b1 b2 b3 b4 b5 b6 : String) (x z y1 y2 y3 y4 y5 y6 : Val N) (h1 : a ≠ b1) (h2 : a ≠ b2) (h3 : a ≠ b3) (h4 : a ≠ b4) (h5 : a ≠ b5) (h6 : a ≠ b6) :
    (((((((ρ.set a x).set b1 y1).set b2 y2).set b3 y3).set b4 y4).set b5 y5).set b6 y6).set a z = (((((((ρ.set a z).set b1 y1).set b2 y2).set b3 y3).set b4 y4).set b5 y5).set b6 y6) := by
  simp only [Env.set_comm _ a _ _ _ h6, Env.set_comm _ a _ _ _ h5, Env.set_comm _ a _ _ _ h4, Env.set_comm _ a _ _ _ h3, Env.set_comm _ a _ _ _ h2, Env.set_comm _ a _ _ _ h1, Env.set_set]

@[simp] theorem Env.set_merge7 (ρ : Env N) (a b1 b2 b3 b4 b5 b6 b7 : String) (x z y1 y2 y3 y4 y5 y6 y7 : Val N) (h1 : a ≠ b1) (h2 : a ≠ b2) (h3 : a ≠ b3) (h4 : a ≠ b4) (h5 : a ≠ b5) (h6 : a ≠ b6) (h7 : a ≠ b7) :
    ((((((((ρ.set a x).set b1 y1).set b2 y2).set b3 y3).set b4 y4).set b5 y5).set b6 y6).set b7 y7).set a z = ((((((((ρ.set a z).set b1 y1).set b2 y2).set b3 y3).set b4 y4).set b5 y5).set b6 y6).set b7 y7) := by
  simp only [Env.set_comm _ a _ _ _ h7, Env.set_comm _ a _ _ _ h6, Env.set_comm _ a _ _ _ h5, Env.set_comm _ a _ _ _ h4, Env.set_comm _ a _ _ _ h3, Env.set_comm _ a _ _ _ h2, Env.set_comm _ a _ _ _ h1, Env.set_set]

@[simp] theorem Env.set_merge8 (ρ : Env N) (a b1 b2 b3 b4 b5 b6 b7 b8 : String) (x z y1 y2 y3 y4 y5 y6 y7 y8 : Val N) (h1 : a ≠ b1) (h2 : a ≠ b2) (h3 : a ≠ b3) (h4 : a ≠ b4) (h5 : a ≠ b5) (h6 : a ≠ b6) (h7 : a ≠ b7) (h8 : a ≠ b8) :
    (((((((((ρ.set a x).set b1 y1).set b2 y2).set b3 y3).set b4 y4).set b5 y5).set b6 y6).set b7 y7).set b8 y8).set a z = (((((((((ρ.set a z).set b1 y1).set b2 y2).set b3 y3).set b4 y4).set b5 y5).set b6 y6).set b7 y7).set b8 y8) := by
  simp only [Env.set_comm _ a _ _ _ h8, Env.set_comm _ a _ _ _ h7, Env.set_comm _ a _ _ _ h6, Env.set_comm _ a _ _ _ h5, Env.set_comm _ a _ _ _ h4, Env.set_comm _ a _ _ _ h3, Env.set_comm _ a _ _ _ h2, Env.set_comm _ a _ _ _ h1, Env.set_set]

/-! ### Encoders

A certificate writes each Lean value as a `Val` with these, so that a lemma
can name the encoding of a list or a nullable value. -/

/-- A list as a JS array. -/
def encList {α : Type} (enc : α → Val N) (xs : List α) : Val N := .list (xs.map enc)

/-- A `T | null` value: `none` is `null`. -/
def encNull {α : Type} (enc : α → Val N) : Option α → Val N
  | some v => enc v
  | none => .null

@[simp] theorem encNull_some {α : Type} (enc : α → Val N) (v : α) : encNull enc (some v) = enc v := rfl
@[simp] theorem encNull_none {α : Type} (enc : α → Val N) : encNull enc none = .null := rfl

/-- An optional value: `none` is `undefined`. -/
def encUndef {α : Type} (enc : α → Val N) : Option α → Val N
  | some v => enc v
  | none => .undefined

@[simp] theorem encUndef_some {α : Type} (enc : α → Val N) (v : α) : encUndef enc (some v) = enc v := rfl
@[simp] theorem encUndef_none {α : Type} (enc : α → Val N) : encUndef enc none = .undefined := rfl

@[simp] theorem encUndef_join {α : Type} (enc : α → Val N) (x : Option (Option α)) :
    encUndef (encUndef enc) x = encUndef enc x.join := by
  cases x with
  | none => rfl
  | some value => cases value <;> rfl

/-- `s.match(r)` gives the encoding of `Regex.stringMatch` at the type
`Array<string | undefined> | null`, the type the translator gives it. -/
@[simp] theorem regexpMatch_regexp (s : JSString) (r : JSRegExp.Regex) :
    regexpMatch (N := N) s [.regexp r] =
      some (encNull (encList (encUndef Val.str)) (r.stringMatch s)) := by
  simp only [regexpMatch]
  cases r.stringMatch s with
  | none => rfl
  | some items =>
    simp only [encNull, encList, Option.some.injEq, Val.list.injEq]
    exact List.map_congr_left fun x _ => by cases x <;> rfl

/-- A successful property read agrees with the total lookup in the printed
record model. The success premise excludes absent inherited properties. -/
theorem getKey_encRecord_of_success {V : Type} (enc : V → Val N)
    (record : JSRecord V) (key : JSString)
    (h : (getKey (record.fields.map fun (k, v) => (k, enc v)) key).isSome = true) :
    getKey (record.fields.map fun (k, v) => (k, enc v)) key =
      some (encUndef enc (record.get? key)) := by
  rw [getKey_eq_of_success _ _ h]
  simp only [JSRecord.get?, List.find?_map, Function.comp_def]
  cases record.fields.find? (fun p => JSString.ofString p.1 == key) <;> rfl

/-- An own-property test makes the corresponding evaluator lookup succeed. -/
theorem getKey_encRecord_of_own {V : Type} (enc : V → Val N)
    (record : JSRecord V) (key : JSString)
    (h : recordOwn (record.fields.map fun (k, v) => (k, enc v)) key = true) :
    getKey (record.fields.map fun (k, v) => (k, enc v)) key =
      some (encUndef enc (record.get? key)) := by
  apply getKey_encRecord_of_success
  apply (getKey_success_iff _ _).2
  apply Or.inl
  simpa [recordOwn, List.find?_map, Function.comp_def] using h

/-- An own-property read of optional values agrees with the record model's
flattened lookup. -/
theorem getKey_encRecord_join_of_own {V : Type} (enc : V → Val N)
    (record : JSRecord (Option V)) (key : JSString)
    (h : recordOwn (record.fields.map fun (k, v) => (k, encUndef enc v)) key = true) :
    getKey (record.fields.map fun (k, v) => (k, encUndef enc v)) key =
      some (encUndef enc (record.get? key).join) := by
  rw [getKey_encRecord_of_own (enc := encUndef enc) record key h, encUndef_join]

/-- A key that starts with a safe prefix names no `Object.prototype`
property, so its lookup succeeds whether or not the record owns it. -/
theorem getKey_prefix_success (fields : List (String × Val N)) (p : String)
    (hp : safeKeyPrefix p = true) (s : JSString) :
    (getKey fields (JSString.ofString p ++ s)).isSome = true := by
  apply (getKey_success_iff _ _).2
  apply Or.inr
  rw [List.any_eq_false]
  intro n hn heq
  have hn' := List.all_eq_true.1 hp n hn
  have hunits : (JSString.ofString n).units = (JSString.ofString p).units ++ s.units := by
    have := beq_iff_eq.1 heq
    rw [this]
    rfl
  rw [hunits] at hn'
  have hpre : (JSString.ofString p).units.isPrefixOf ((JSString.ofString p).units ++ s.units) = true :=
    List.isPrefixOf_iff_prefix.2 (List.prefix_append _ _)
  simp_all

/-- The record lookup of a key with a safe prefix, with no guard. -/
theorem getKey_encRecord_of_prefix (p : String) (hp : safeKeyPrefix p = true) {V : Type}
    (enc : V → Val N) (record : JSRecord V) (s : JSString) :
    getKey (record.fields.map fun (k, v) => (k, enc v)) (JSString.ofString p ++ s) =
      some (encUndef enc (record.get? (JSString.ofString p ++ s))) :=
  getKey_encRecord_of_success enc record _ (getKey_prefix_success _ p hp s)

/-- The same for a record of optional values, flattened. -/
theorem getKey_encRecord_join_of_prefix (p : String) (hp : safeKeyPrefix p = true) {V : Type}
    (enc : V → Val N) (record : JSRecord (Option V)) (s : JSString) :
    getKey (record.fields.map fun (k, v) => (k, encUndef enc v)) (JSString.ofString p ++ s) =
      some (encUndef enc (record.get? (JSString.ofString p ++ s)).join) := by
  rw [getKey_encRecord_of_prefix p hp (encUndef enc) record s, encUndef_join]

/-- The record lookup of a literal key that names no `Object.prototype`
property, with no guard. -/
theorem getKey_encRecord_of_literal (p : String) (hp : safeKeyLiteral p = true) {V : Type}
    (enc : V → Val N) (record : JSRecord V) :
    getKey (record.fields.map fun (k, v) => (k, enc v)) (JSString.ofString p) =
      some (encUndef enc (record.get? (JSString.ofString p))) := by
  apply getKey_encRecord_of_success
  apply (getKey_success_iff _ _).2
  apply Or.inr
  simpa [safeKeyLiteral] using hp

/-- The same for a record of optional values, flattened. -/
theorem getKey_encRecord_join_of_literal (p : String) (hp : safeKeyLiteral p = true) {V : Type}
    (enc : V → Val N) (record : JSRecord (Option V)) :
    getKey (record.fields.map fun (k, v) => (k, encUndef enc v)) (JSString.ofString p) =
      some (encUndef enc (record.get? (JSString.ofString p)).join) := by
  rw [getKey_encRecord_of_literal p hp (encUndef enc) record, encUndef_join]

/-- A read of a trusted record gives its own property or `undefined`, as the
record model's lookup does. No premise is needed, because the object has no
prototype. -/
@[simp] theorem getOwnKey_encRecord {V : Type} (enc : V → Val N)
    (record : JSRecord V) (key : JSString) :
    getOwnKey (record.fields.map fun (k, v) => (k, enc v)) key = encUndef enc (record.get? key) := by
  simp only [getOwnKey, JSRecord.get?, List.find?_map, Function.comp_def]
  cases record.fields.find? (fun p => JSString.ofString p.1 == key) <;> rfl

/-- An encoded optional value is `undefined` exactly when it is absent, when
the encoder never gives `undefined`. -/
theorem encUndef_eq_undefined {α : Type} {enc : α → Val N} (h : ∀ v, enc v ≠ .undefined)
    (x : Option α) : encUndef enc x = .undefined ↔ x = none := by
  cases x <;> simp [encUndef, h]

/-- An encoded optional value is never `null`, when the encoder never gives
`null`. -/
theorem encUndef_ne_null {α : Type} {enc : α → Val N} (h : ∀ v, enc v ≠ .null)
    (x : Option α) : encUndef enc x ≠ .null := by
  cases x <;> simp [encUndef, h]

/-- A present optional value encodes as its value, whatever the default. -/
theorem encUndef_of_ne_none {α : Type} {enc : α → Val N} {x : Option α} (hx : x ≠ none)
    (d : α) : encUndef enc x = enc (x.getD d) := by
  cases x <;> simp_all [encUndef]

/-- The same read on a trusted record of optional values, flattened. -/
theorem getOwnKey_encRecord_join {V : Type} (enc : V → Val N)
    (record : JSRecord (Option V)) (key : JSString) :
    getOwnKey (record.fields.map fun (k, v) => (k, encUndef enc v)) key =
      encUndef enc (record.get? key).join := by
  rw [getOwnKey_encRecord (enc := encUndef enc), encUndef_join]

@[simp] theorem recordOwn_encRecord {V : Type} (enc : V → Val N)
    (record : JSRecord V) (key : JSString) :
    recordOwn (record.fields.map fun (k, v) => (k, enc v)) key = record.hasOwn key := by
  simp [recordOwn, JSRecord.hasOwn, JSRecord.get?, List.find?_map, Function.comp_def]

/-- The same, with ownership stated as a present lookup, the form that
`simp` gives a negated guard such as `!Object.hasOwn(r, k)` on its other
branch. -/
theorem getKey_encRecord_of_get {V : Type} (enc : V → Val N)
    (record : JSRecord V) (key : JSString) (h : ¬record.get? key = none) :
    getKey (record.fields.map fun (k, v) => (k, enc v)) key =
      some (encUndef enc (record.get? key)) := by
  apply getKey_encRecord_of_own
  rw [recordOwn_encRecord, JSRecord.hasOwn, Option.isSome_iff_ne_none]
  exact h

/-- The same for a record of optional values, flattened. -/
theorem getKey_encRecord_join_of_get {V : Type} (enc : V → Val N)
    (record : JSRecord (Option V)) (key : JSString) (h : ¬record.get? key = none) :
    getKey (record.fields.map fun (k, v) => (k, encUndef enc v)) key =
      some (encUndef enc (record.get? key).join) := by
  rw [getKey_encRecord_of_get (enc := encUndef enc) record key h, encUndef_join]

/-- If the encoded record does not own a key, its total lookup is absent. -/
theorem recordOwn_encRecord_none {V : Type} (enc : V → Val N)
    (record : JSRecord V) (key : JSString)
    (h : recordOwn (record.fields.map fun (k, v) => (k, enc v)) key = false) :
    record.get? key = none := by
  have hown : record.hasOwn key = false := by
    rw [← recordOwn_encRecord enc record key]
    exact h
  cases hget : record.get? key with
  | none => rfl
  | some value => simp [JSRecord.hasOwn, hget] at hown

theorem recordFind_isSome_of_mem {V : Type} (fields : List (String × V))
    (key : JSString)
    (h : ∃ k, (∃ v, (k, v) ∈ fields) ∧ JSString.ofString k = key) :
    (fields.find? fun p => JSString.ofString p.1 == key).isSome = true := by
  obtain ⟨k, ⟨v, hmem⟩, hkey⟩ := h
  exact List.find?_isSome.mpr ⟨(k, v), hmem, by simp [hkey]⟩

@[simp] theorem findMap_snd_getD_of_some {V : Type} (fields : List (String × V))
    (key : JSString) (fallback value : V)
    (h : ∃ k, fields.find? (fun p => JSString.ofString p.1 == key) = some (k, value)) :
    (((fields.find? (fun p => JSString.ofString p.1 == key)).map (·.2)).getD fallback) = value := by
  obtain ⟨k, hfind⟩ := h
  simp [hfind]

theorem recordFind_num_ne_null {N : Type} (fields : List (String × N))
    (key : JSString)
    (h : ∃ k, (∃ v, (k, v) ∈ fields) ∧ JSString.ofString k = key) :
    ((fields.find? fun p => JSString.ofString p.1 == key).map (fun p => Val.num p.2)).getD
        Val.undefined ≠ Val.null := by
  cases hf : fields.find? (fun p => JSString.ofString p.1 == key) with
  | none =>
    obtain ⟨k, ⟨v, hmem⟩, hkey⟩ := h
    have hnot := (List.find?_eq_none.mp hf) (k, v) hmem
    have hpred : JSString.ofString k == key := by simp [hkey]
    exact False.elim (hnot hpred)
  | some entry => cases entry <;> simp

theorem recordFind_num_ne_undefined {N : Type} (fields : List (String × N))
    (key : JSString)
    (h : ∃ k, (∃ v, (k, v) ∈ fields) ∧ JSString.ofString k = key) :
    ((fields.find? fun p => JSString.ofString p.1 == key).map (fun p => Val.num p.2)).getD
        Val.undefined ≠ Val.undefined := by
  cases hf : fields.find? (fun p => JSString.ofString p.1 == key) with
  | none =>
    obtain ⟨k, ⟨v, hmem⟩, hkey⟩ := h
    have hnot := (List.find?_eq_none.mp hf) (k, v) hmem
    have hpred : JSString.ofString k == key := by simp [hkey]
    exact False.elim (hnot hpred)
  | some entry => cases entry <;> simp

theorem recordFind_num_ne_null_of_found {N : Type} (fields : List (String × N))
    (key : JSString)
    (h : ∃ value keyName,
      fields.find? (fun p => JSString.ofString p.1 == key) = some (keyName, value)) :
    (((fields.find? (fun p => JSString.ofString p.1 == key)).map
      (fun p : String × N => Val.num p.2)).getD Val.undefined) ≠ Val.null := by
  obtain ⟨value, keyName, hfind⟩ := h
  simp only [hfind, Option.map_some, Option.getD_some]
  simp

theorem recordFind_num_ne_undefined_of_found {N : Type} (fields : List (String × N))
    (key : JSString)
    (h : ∃ value keyName,
      fields.find? (fun p => JSString.ofString p.1 == key) = some (keyName, value)) :
    (((fields.find? (fun p => JSString.ofString p.1 == key)).map
      (fun p : String × N => Val.num p.2)).getD Val.undefined) ≠ Val.undefined := by
  obtain ⟨value, keyName, hfind⟩ := h
  simp only [hfind, Option.map_some, Option.getD_some]
  simp

/-- The entry of an optional field in an object: none for `none`, as an
object literal that leaves the field out has no such key. -/
def encField {α : Type} (key : String) (enc : α → Val N) : Option α → List (String × Val N)
  | some v => [(key, enc v)]
  | none => []

@[simp] theorem encField_some {α : Type} (key : String) (enc : α → Val N) (v : α) :
    encField key enc (some v) = [(key, enc v)] := rfl
@[simp] theorem encField_none {α : Type} (key : String) (enc : α → Val N) :
    encField key enc none = [] := rfl

/-- A tuple as a JS array, from the list of its elements. Lean nests a tuple
to the right, so `encCons` writes an element and the elements after it, and
`encLast` writes the last one. -/
def encTuple {α : Type} (enc : α → List (Val N)) (x : α) : Val N := .list (enc x)

def encLast {α : Type} (enc : α → Val N) (x : α) : List (Val N) := [enc x]

def encCons {α β : Type} (enc : α → Val N) (rest : β → List (Val N)) (x : α × β) : List (Val N) :=
  enc x.1 :: rest x.2

@[simp] theorem encTuple_def {α : Type} (enc : α → List (Val N)) (x : α) : encTuple enc x = .list (enc x) := rfl
@[simp] theorem encLast_def {α : Type} (enc : α → Val N) (x : α) : encLast enc x = [enc x] := rfl
@[simp] theorem encCons_def {α β : Type} (enc : α → Val N) (rest : β → List (Val N)) (x : α × β) :
    encCons enc rest x = enc x.1 :: rest x.2 := rfl

/-! ### Decoders

A decoder reads a Lean value back out of a variable's value. It gives a
default for a value of the wrong shape, and `dec (some (enc v)) = v` for the
encoder that a certificate uses. -/

def decInt : Option (Val N) → Int
  | some (.int i) => i
  | _ => 0

def decBool : Option (Val N) → Bool
  | some (.bool b) => b
  | _ => false

def decNum [JSNumber N] : Option (Val N) → N
  | some (.num n) => n
  | _ => JSNumber.ofSafeInt 0

def decStr : Option (Val N) → JSString
  | some (.str s) => s
  | _ => JSString.ofString ""

def decList {α : Type} (dec : Option (Val N) → α) : Option (Val N) → List α
  | some (.list vs) => vs.map (fun v => dec (some v))
  | _ => []

/-- A `T | null` value: `null` is `none`, and anything else is decoded. -/
def decNull {α : Type} (dec : Option (Val N) → α) : Option (Val N) → Option α
  | some .null => none
  | o => some (dec o)

/-- An optional value, or an optional field: a missing key and `undefined`
are `none`. -/
def decUndef {α : Type} (dec : Option (Val N) → α) : Option (Val N) → Option α
  | none | some .undefined => none
  | o => some (dec o)

@[simp] theorem decUndef_none {α : Type} (dec : Option (Val N) → α) : decUndef dec none = none := rfl
@[simp] theorem decUndef_undefined {α : Type} (dec : Option (Val N) → α) :
    decUndef dec (some .undefined) = none := rfl

@[simp] theorem decUndef_some {α : Type} (dec : Option (Val N) → α) (v : Val N) (h : v ≠ .undefined) :
    decUndef dec (some v) = some (dec (some v)) := by
  cases v <;> simp_all [decUndef]

@[simp] theorem decUndef_encUndef {α : Type} (dec : Option (Val N) → α) (enc : α → Val N)
    (h : ∀ x, dec (some (enc x)) = x) (hn : ∀ x, enc x ≠ .undefined) (o : Option α) :
    decUndef dec (some (encUndef enc o)) = o := by
  cases o with
  | none => rfl
  | some v => simp [decUndef_some dec (enc v) (hn v), h]

/-- A tuple, from a JS array: its elements in order, as `encTuple` writes
them. -/
def decTuple {α : Type} (dec : List (Val N) → α) : Option (Val N) → α
  | some (.list vs) => dec vs
  | _ => dec []

def decLast {α : Type} (dec : Option (Val N) → α) (vs : List (Val N)) : α := dec vs.head?

def decCons {α β : Type} (dec : Option (Val N) → α) (rest : List (Val N) → β) (vs : List (Val N)) :
    α × β :=
  (dec vs.head?, rest vs.tail)

@[simp] theorem decTuple_list {α : Type} (dec : List (Val N) → α) (vs : List (Val N)) :
    decTuple dec (some (.list vs)) = dec vs := rfl
@[simp] theorem decLast_cons {α : Type} (dec : Option (Val N) → α) (v : Val N) (vs : List (Val N)) :
    decLast dec (v :: vs) = dec (some v) := rfl
@[simp] theorem decCons_cons {α β : Type} (dec : Option (Val N) → α) (rest : List (Val N) → β) (v : Val N)
    (vs : List (Val N)) : decCons dec rest (v :: vs) = (dec (some v), rest vs) := rfl

@[simp] theorem decInt_int (i : Int) : decInt (some (Val.int (N := N) i)) = i := rfl
@[simp] theorem decBool_bool (b : Bool) : decBool (some (Val.bool (N := N) b)) = b := rfl
@[simp] theorem decNum_num [JSNumber N] (n : N) : decNum (some (Val.num n)) = n := rfl
@[simp] theorem decStr_str (s : JSString) : decStr (some (Val.str (N := N) s)) = s := rfl

@[simp] theorem decList_list {α : Type} (dec : Option (Val N) → α) (enc : α → Val N)
    (h : ∀ x, dec (some (enc x)) = x) (xs : List α) :
    decList dec (some (.list (xs.map enc))) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp_all [decList]

@[simp] theorem decNull_some {α : Type} (dec : Option (Val N) → α) (v : Val N) (h : v ≠ .null) :
    decNull dec (some v) = some (dec (some v)) := by
  cases v <;> simp_all [decNull]

/-- `decList` on an array that the program wrote out, such as `[0n]`. -/
@[simp] theorem decList_nil {α : Type} (dec : Option (Val N) → α) : decList dec (some (.list [])) = [] := rfl

@[simp] theorem decList_cons {α : Type} (dec : Option (Val N) → α) (v : Val N) (vs : List (Val N)) :
    decList dec (some (.list (v :: vs))) = dec (some v) :: decList dec (some (.list vs)) := rfl

@[simp] theorem decList_encList {α : Type} (dec : Option (Val N) → α) (enc : α → Val N)
    (h : ∀ x, dec (some (enc x)) = x) (xs : List α) :
    decList dec (some (encList enc xs)) = xs :=
  decList_list dec enc h xs

@[simp] theorem decNull_encNull {α : Type} (dec : Option (Val N) → α) (enc : α → Val N)
    (h : ∀ x, dec (some (enc x)) = x) (hn : ∀ x, enc x ≠ .null) (o : Option α) :
    decNull dec (some (encNull enc o)) = o := by
  cases o with
  | none => rfl
  | some v => simp [decNull_some dec (enc v) (hn v), h]

/-- A present optional nullable value retains its inner null case. -/
@[simp] theorem decUndef_decNull_encNull {α : Type}
    (dec : Option (Val N) → α) (enc : α → Val N)
    (h : ∀ x, dec (some (enc x)) = x) (hn : ∀ x, enc x ≠ .null)
    (hu : ∀ x, enc x ≠ .undefined) (o : Option α) :
    decUndef (decNull dec) (some (encNull enc o)) = some o := by
  cases o with
  | none => rfl
  | some v => simp [decUndef_some _ (enc v) (hu v), decNull_some dec (enc v) (hn v), h]

/-- `decList_list` on a list of nullable values, in one step. Its side
conditions are about `enc` alone, so `simp` can discharge them when it uses
this lemma for a side condition itself, as in a loop's invariant. -/
@[simp] theorem decList_list_null {α : Type} (dec : Option (Val N) → α) (enc : α → Val N)
    (h : ∀ x, dec (some (enc x)) = x) (hn : ∀ x, enc x ≠ .null) (xs : List (Option α)) :
    decList (decNull dec) (some (.list (xs.map (encNull enc)))) = xs :=
  decList_list _ _ (decNull_encNull dec enc h hn) xs

@[simp] theorem decList_encList_null {α : Type} (dec : Option (Val N) → α) (enc : α → Val N)
    (h : ∀ x, dec (some (enc x)) = x) (hn : ∀ x, enc x ≠ .null) (xs : List (Option α)) :
    decList (decNull dec) (some (encList (encNull enc) xs)) = xs :=
  decList_list_null dec enc h hn xs

/-! ### Round trips of nested codecs

`decList_list`, `decUndef_encUndef` and `decNull_encNull` state their side
conditions for each layer, and `simp` discharges them only to a fixed depth.
So an array of optional arrays of optional strings, or a nullable array of
optional strings such as a `match` result, would not decode. These classes
carry the side conditions instead, and instance search builds them for any
nesting. -/

/-- `dec` decodes what `enc` encodes. -/
class RoundTrip {α : Type} (dec : Option (Val N) → α) (enc : α → Val N) : Prop where
  roundTrip : ∀ x, dec (some (enc x)) = x

/-- `enc` never gives `undefined`. -/
class NeverUndefined {α : Type} (enc : α → Val N) : Prop where
  ne : ∀ x, enc x ≠ .undefined

/-- `enc` never gives `null`. -/
class NeverNull {α : Type} (enc : α → Val N) : Prop where
  ne : ∀ x, enc x ≠ .null

instance : RoundTrip (N := N) decInt Val.int := ⟨fun _ => rfl⟩
instance : RoundTrip (N := N) decBool Val.bool := ⟨fun _ => rfl⟩
instance : RoundTrip (N := N) decStr Val.str := ⟨fun _ => rfl⟩
instance [JSNumber N] : RoundTrip (N := N) decNum Val.num := ⟨fun _ => rfl⟩
instance : NeverUndefined (N := N) Val.int := ⟨fun _ => by simp⟩
instance : NeverUndefined (N := N) Val.bool := ⟨fun _ => by simp⟩
instance : NeverUndefined (N := N) Val.str := ⟨fun _ => by simp⟩
instance : NeverUndefined (N := N) Val.num := ⟨fun _ => by simp⟩
instance : NeverNull (N := N) Val.int := ⟨fun _ => by simp⟩
instance : NeverNull (N := N) Val.bool := ⟨fun _ => by simp⟩
instance : NeverNull (N := N) Val.str := ⟨fun _ => by simp⟩
instance : NeverNull (N := N) Val.num := ⟨fun _ => by simp⟩
instance {α : Type} (enc : α → Val N) : NeverUndefined (encList enc) := ⟨fun _ => by simp [encList]⟩
instance {α : Type} (enc : α → Val N) : NeverNull (encList enc) := ⟨fun _ => by simp [encList]⟩
instance {α : Type} (enc : α → Val N) [NeverNull enc] : NeverNull (encUndef enc) :=
  ⟨fun o => by cases o <;> simp [encUndef, NeverNull.ne]⟩
instance {α : Type} (enc : α → Val N) [NeverUndefined enc] : NeverUndefined (encNull enc) :=
  ⟨fun o => by cases o <;> simp [encNull, NeverUndefined.ne]⟩

instance {α : Type} (dec : Option (Val N) → α) (enc : α → Val N) [RoundTrip dec enc] :
    RoundTrip (decList dec) (encList enc) :=
  ⟨decList_encList dec enc RoundTrip.roundTrip⟩
instance {α : Type} (dec : Option (Val N) → α) (enc : α → Val N) [RoundTrip dec enc] [NeverUndefined enc] :
    RoundTrip (decUndef dec) (encUndef enc) :=
  ⟨decUndef_encUndef dec enc RoundTrip.roundTrip NeverUndefined.ne⟩
instance {α : Type} (dec : Option (Val N) → α) (enc : α → Val N) [RoundTrip dec enc] [NeverNull enc] :
    RoundTrip (decNull dec) (encNull enc) :=
  ⟨decNull_encNull dec enc RoundTrip.roundTrip NeverNull.ne⟩

@[simp] theorem decList_list_roundTrip {α : Type} (dec : Option (Val N) → α) (enc : α → Val N)
    [RoundTrip dec enc] (xs : List α) : decList dec (some (.list (xs.map enc))) = xs :=
  decList_list dec enc RoundTrip.roundTrip xs

@[simp] theorem roundTrip_encList {α : Type} (dec : Option (Val N) → α) (enc : α → Val N)
    [RoundTrip dec enc] (xs : List α) : decList dec (some (encList enc xs)) = xs :=
  RoundTrip.roundTrip xs

@[simp] theorem roundTrip_encUndef {α : Type} (dec : Option (Val N) → α) (enc : α → Val N)
    [RoundTrip dec enc] [NeverUndefined enc] (o : Option α) : decUndef dec (some (encUndef enc o)) = o :=
  RoundTrip.roundTrip o

@[simp] theorem roundTrip_encNull {α : Type} (dec : Option (Val N) → α) (enc : α → Val N)
    [RoundTrip dec enc] [NeverNull enc] (o : Option α) : decNull dec (some (encNull enc o)) = o :=
  RoundTrip.roundTrip o

@[simp] theorem decNull_null {α : Type} (dec : Option (Val N) → α) : decNull dec (some .null) = none := rfl

theorem placeBindings_names (places : List (Option String)) (values : List (Val N)) :
    (placeBindings places values).map Prod.fst = places.filterMap id := by
  induction places generalizing values with
  | nil => rfl
  | cons place places ih =>
    cases place <;> simp [placeBindings, ih]

theorem patternBindings_names (pattern : Syntax.ArrayPattern) (values : List (Val N)) :
    (patternBindings pattern values).map Prod.fst = pattern.names := by
  obtain ⟨places, rest⟩ := pattern
  cases rest <;> simp [patternBindings, Syntax.ArrayPattern.names, placeBindings_names]

theorem callbackBindings_names {p : Syntax.Param} {argument : Val N} {bindings : Env N}
    (h : callbackBindings p argument = some bindings) :
    bindings.map Prod.fst = p.boundNames := by
  cases hp : p.pattern with
  | none =>
    simp [callbackBindings, hp] at h
    subst bindings
    simp [Syntax.Param.boundNames, hp]
  | some pattern =>
    cases hv : iterValues argument with
    | none => simp [callbackBindings, hp, hv] at h
    | some values =>
      simp [callbackBindings, hp, hv] at h
      subst bindings
      simpa [Syntax.Param.boundNames, hp] using patternBindings_names pattern values

theorem callbackEnv_of_bindings {p : Syntax.Param} {argument : Val N} {bindings : Env N}
    (h : callbackBindings p argument = some bindings) (env : Env N) :
    callbackEnv env p argument = some (bindings.reverse ++ env) := by
  simp [callbackEnv, h]

end tolean.TypeScript.Eval
