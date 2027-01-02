import tolean.Go.IR.Eval

/-!
The lemmas that a Go certificate proves its loop lemmas from. A loop of the
output is an `IR.Body.fold`, which the evaluator runs with `runFold`, and the
printed definition runs it with `List.foldl`. `exec_fold` says that the two
agree when one run of the body and one step of the fold agree.

The state of the loop is the locals that it changes. In the environment they
are values of the interpreter, and in the printed definition they are Lean
values, which `encS` encodes and `dec` reads back from the environment.
-/
namespace tolean.Go.Certify

open tolean.Go.Eval (Val Env)

/-- `ρ` with each of `names` set to its value in `vals`, in order. -/
def setNames (ρ : Env) (names : List String) (vals : List Val) : Env :=
  (names.zip vals).foldl (fun ρ p => ρ.set p.1 p.2) ρ

/-- The Lean value of an `int` in the interpreter, or `0` for another value. -/
def decInt : Val → Int
  | .int n => n
  | _ => 0

/-- The Lean value of a `bool` in the interpreter. -/
def decBool : Val → Bool
  | .bool b => b
  | _ => false

/-- The Lean value of a `string` in the interpreter. -/
def decStr : Val → String
  | .str s => s
  | _ => ""

/-- The Lean value of an `error` in the interpreter. -/
def decErr : Val → tolean.Go.error
  | .err e => e
  | _ => none

/-- The Lean value of a slice in the interpreter, with `d` for its elements. -/
def decSlice {α : Type} (d : Val → α) : Val → List α
  | .slice vs => vs.map d
  | _ => []

/-- The value of the local `n` of `ρ`, read with `d`. -/
def decAt {α : Type} [Inhabited α] (d : Val → α) (ρ : Env) (n : String) : α :=
  match ρ.lookup n with
  | some v => d v
  | none => default

@[simp] theorem decInt_int (n : Int) : decInt (.int n) = n := rfl
@[simp] theorem decBool_bool (b : Bool) : decBool (.bool b) = b := rfl
@[simp] theorem decStr_str (s : String) : decStr (.str s) = s := rfl
@[simp] theorem decErr_err (e : tolean.Go.error) : decErr (.err e) = e := rfl
@[simp] theorem decSlice_slice {α : Type} (d : Val → α) (vs : List Val) :
    decSlice d (.slice vs) = vs.map d := rfl

/-- Each element of a list that `enc` encodes decodes back with `dec`.
A loop lemma needs this of the list it ranges over. It eliminates the
membership in the mapped list before `simp` rewrites it, because `simp`
turns membership in a list of `Bool`s into a disjunction over `false` and
`true` that it cannot close. -/
@[simp↓] theorem forall_mem_map_dec {α : Type} (enc : α → Val) (dec : Val → α) (xs : List α)
    (h : ∀ a, dec (enc a) = a) : (∀ v ∈ xs.map enc, enc (dec v) = v) = True := by
  refine eq_true fun v hv => ?_
  obtain ⟨a, -, rfl⟩ := List.mem_map.mp hv
  rw [h]

theorem set_comm {n m : String} (h : n ≠ m) (a b : Val) :
    ∀ ρ : Env, (ρ.set n a).set m b = (ρ.set m b).set n a
  | [] => rfl
  | (k, v) :: ρ => by
    by_cases hn : k = n
    · subst hn
      have : (k == m) = false := by simpa using h
      simp [Eval.Env.set, this]
    · by_cases hm : k = m
      · subst hm
        have : (k == n) = false := by simpa using hn
        simp [Eval.Env.set, this]
      · have h1 : (k == n) = false := by simpa using hn
        have h2 : (k == m) = false := by simpa using hm
        simp [Eval.Env.set, h1, h2, set_comm h a b ρ]

theorem set_set_self (n : String) (a b : Val) :
    ∀ ρ : Env, (ρ.set n a).set n b = ρ.set n b
  | [] => rfl
  | (k, v) :: ρ => by
    by_cases hk : k = n
    · subst hk; simp [Eval.Env.set]
    · have h1 : (k == n) = false := by simpa using hk
      simp [Eval.Env.set, h1, set_set_self n a b ρ]

theorem lookup_set_ne {n m : String} (v : Val) (h : n ≠ m) :
    ∀ ρ : Env, (ρ.set m v).lookup n = ρ.lookup n
  | [] => rfl
  | (k, w) :: ρ => by
    by_cases hk : k = m
    · subst hk
      have : (n == k) = false := beq_eq_false_iff_ne.mpr h
      simp [Eval.Env.set, List.lookup, this]
    · have h1 : (k == m) = false := by simpa using hk
      simp only [Eval.Env.set, h1, Bool.false_eq_true, if_false, List.lookup]
      split
      · rfl
      · exact lookup_set_ne v h ρ

theorem lookup_set_self {n : String} (v : Val) :
    ∀ ρ : Env, (ρ.lookup n).isSome → (ρ.set n v).lookup n = some v
  | [], h => by simp at h
  | (k, w) :: ρ, h => by
    by_cases hk : k = n
    · subst hk; simp [Eval.Env.set]
    · have h1 : (k == n) = false := by simpa using hk
      have h2 : (n == k) = false := beq_eq_false_iff_ne.mpr (Ne.symm hk)
      simp only [List.lookup, h2] at h
      simp only [Eval.Env.set, h1, Bool.false_eq_true, if_false, List.lookup, h2]
      exact lookup_set_self v ρ h

theorem set_of_lookup {n : String} {v : Val} :
    ∀ {ρ : Env}, ρ.lookup n = some v → ρ.set n v = ρ
  | [], h => by simp at h
  | (k, w) :: ρ, h => by
    by_cases hk : k = n
    · subst hk
      simp [List.lookup] at h
      subst h
      simp [Eval.Env.set]
    · have h1 : (k == n) = false := by simpa using hk
      have h2 : (n == k) = false := beq_eq_false_iff_ne.mpr (Ne.symm hk)
      simp only [List.lookup, h2] at h
      simp [Eval.Env.set, h1, set_of_lookup h]

theorem isSome_lookup_set (m n : String) (v : Val) :
    ∀ ρ : Env, ((ρ.set m v).lookup n).isSome = (ρ.lookup n).isSome
  | [] => rfl
  | (k, w) :: ρ => by
    by_cases hk : k = m
    · subst hk
      simp only [Eval.Env.set, beq_self_eq_true, if_true, List.lookup]
      split <;> rfl
    · have h1 : (k == m) = false := by simpa using hk
      simp only [Eval.Env.set, h1, Bool.false_eq_true, if_false, List.lookup]
      split
      · rfl
      · exact isSome_lookup_set m n v ρ

theorem isSome_lookup_setNames (n : String) :
    ∀ (names : List String) (vals : List Val) (ρ : Env),
      ((setNames ρ names vals).lookup n).isSome = (ρ.lookup n).isSome
  | [], _, ρ => rfl
  | _ :: _, [], ρ => rfl
  | m :: ms, v :: vs, ρ => by
    simp only [setNames, List.zip_cons_cons, List.foldl_cons] at *
    rw [show List.foldl _ (ρ.set m v) (ms.zip vs) = setNames (ρ.set m v) ms vs from rfl,
      isSome_lookup_setNames n ms vs, isSome_lookup_set]

theorem set_setNames {n : String} (w : Val) :
    ∀ (names : List String) (vals : List Val) (ρ : Env), n ∉ names →
      (setNames ρ names vals).set n w = setNames (ρ.set n w) names vals
  | [], _, ρ, _ => rfl
  | _ :: _, [], ρ, _ => rfl
  | m :: ms, v :: vs, ρ, h => by
    have hm : m ≠ n := fun e => h (by simp [e])
    have hms : n ∉ ms := fun e => h (by simp [e])
    show (setNames (ρ.set m v) ms vs).set n w = setNames ((ρ.set n w).set m v) ms vs
    rw [set_setNames w ms vs _ hms, set_comm hm]

theorem setNames_setNames :
    ∀ (names : List String) (vs ws : List Val) (ρ : Env), names.Nodup →
      vs.length = names.length → ws.length = names.length →
      setNames (setNames ρ names vs) names ws = setNames ρ names ws
  | [], _, _, ρ, _, _, _ => rfl
  | _ :: _, [], _, _, _, h, _ => by simp at h
  | _ :: _, _ :: _, [], _, _, _, h => by simp at h
  | n :: ns, v :: vs, w :: ws, ρ, hnd, hv, hw => by
    have hn : n ∉ ns := (List.nodup_cons.mp hnd).1
    show setNames ((setNames (ρ.set n v) ns vs).set n w) ns ws = setNames (ρ.set n w) ns ws
    rw [set_setNames w ns vs _ hn, set_set_self,
      setNames_setNames ns vs ws _ (List.nodup_cons.mp hnd).2 (by simpa using hv)
        (by simpa using hw)]

theorem bindState_eq :
    ∀ (names : List String) (inner E : Env) (ws : List Val),
      (∀ n ∈ names, (E.lookup n).isSome) → names.mapM (fun n => inner.lookup n) = some ws →
      IR.bindState names inner E = some (setNames E names ws)
  | [], inner, E, ws, _, h => by
    simp at h; subst h; rfl
  | n :: ns, inner, E, ws, hs, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind] at h
    cases hn : inner.lookup n with
    | none => simp [hn] at h
    | some w =>
      cases hr : ns.mapM (fun n => inner.lookup n) with
      | none => simp [hn, hr] at h
      | some ws' =>
        simp [hn, hr] at h
        subst h
        have hE : (E.lookup n).isSome = true := hs n (by simp)
        have hs' : ∀ m ∈ ns, ((E.set n w).lookup m).isSome := by
          intro m hm
          rw [isSome_lookup_set]
          exact hs m (by simp [hm])
        have := bindState_eq ns inner (E.set n w) ws' hs' hr
        simp only [IR.bindState, List.foldlM_cons, hn, hE, if_true, Option.bind_eq_bind,
          Option.bind_some] at this ⊢
        simpa [pure] using this

/-- A loop of the output and `List.foldl` agree when one run of the body and
one step of the fold agree. `I` holds of the environments that the lemma
covers: its locals have values of the right types. The elements of the slice
are values that `decX` reads back. A certificate proves a rewrite rule for
each loop from this one. -/
theorem exec_fold {α σ : Type} (fs : List (DeclRef × List String × IR.Body)) (fuel : Nat)
    (names : List String) (element : String) (body : IR.Body) (items : IR.Expr)
    (rest : IR.Body) (info : tolean.IR.LoopInfo IR.TyExt)
    (encX : α → Val) (decX : Val → α) (encS : σ → List Val) (dec : Env → σ)
    (step : Env → σ → α → σ) (I : Env → Prop)
    (hnodup : names.Nodup) (hlen : ∀ s, (encS s).length = names.length)
    (hsome : ∀ ρ, I ρ → ∀ n ∈ names, (ρ.lookup n).isSome)
    (hbody : ∀ ρ s x, I ρ → ∃ inner,
      IR.Body.exec fs fuel ((element, encX x) :: setNames ρ names (encS s)) body =
        some (.normal inner) ∧ names.mapM (fun n => inner.lookup n) = some (encS (step ρ s x)))
    (hdec : ∀ ρ, I ρ → setNames ρ names (encS (dec ρ)) = ρ)
    (ρ : Env) (hI : I ρ)
    (hv : ∀ vs, IR.Expr.items fs fuel ρ items = some vs → ∀ v ∈ vs, encX (decX v) = v) :
    IR.Body.exec fs fuel ρ (.fold names element body items rest info) =
      (IR.Expr.items fs fuel ρ items).bind fun vs =>
        IR.Body.exec fs fuel
          (setNames ρ names (encS (vs.foldl (fun s v => step ρ s (decX v)) (dec ρ)))) rest := by
  have key : ∀ (vs : List Val), (∀ v ∈ vs, encX (decX v) = v) → ∀ s,
      tolean.Core.Loop.runFold
        (fun inner => (IR.Body.exec fs fuel inner body).map IR.loopOutcome)
        (fun value outer => some ((element, value) :: outer))
        (fun outer inner => IR.bindState names inner outer) (setNames ρ names (encS s)) vs =
      some (.normal (setNames ρ names (encS (vs.foldl (fun s v => step ρ s (decX v)) s)))) := by
    intro vs
    induction vs with
    | nil => intro _ s; rfl
    | cons v vs ih =>
      intro hvs s
      obtain ⟨inner, hex, hmap⟩ := hbody ρ s (decX v) hI
      have hve : encX (decX v) = v := hvs v (by simp)
      rw [hve] at hex
      have hs : ∀ n ∈ names, ((setNames ρ names (encS s)).lookup n).isSome := by
        intro n hn
        rw [isSome_lookup_setNames]
        exact hsome ρ hI n hn
      have hb := bindState_eq names inner _ _ hs hmap
      rw [setNames_setNames _ _ _ _ hnodup (hlen _) (hlen _)] at hb
      simp only [tolean.Core.Loop.runFold, hex, Option.map_some, IR.loopOutcome,
        Option.bind_eq_bind, Option.bind_some, hb, List.foldl_cons]
      exact ih (fun w hw => hvs w (by simp [hw])) _
  simp only [IR.Body.exec]
  cases hit : IR.Expr.items fs fuel ρ items with
  | none => rfl
  | some vs =>
    have := key vs (hv vs hit) (dec ρ)
    rw [hdec ρ hI] at this
    simp [this]

/-- What the evaluator does after a loop whose body can panic: it goes on
with `k` of the state, or panics with it. A definition, not a
`match`, so that the loop lemma of a certificate states the same term. -/
def afterFold {σ : Type} (k : σ → Option Eval.Outcome) : Except tolean.Go.Panic σ → Option Eval.Outcome
  | .ok t => k t
  | .error m => some (.panic (.panic m))

@[simp] theorem afterFold_ok {σ : Type} (k : σ → Option Eval.Outcome) (t : σ) :
    afterFold k (.ok t) = k t := rfl
@[simp] theorem afterFold_error {σ : Type} (k : σ → Option Eval.Outcome) (m : tolean.Go.Panic) :
    afterFold k (.error m) = some (.panic (.panic m)) := rfl

/-- What one run of a loop body must give for the printed step `r`: a
`.yield t` is a run that ends normally, and a `.done t` one that breaks, both
with the locals `names` set to `encS t`. A definition, not a `match` in the
lemmas, so that `simp` rewrites it once the step is a constructor, and a
proof splits each `if` of the step first. -/
def ForInRan {σ : Type} (names : List String) (encS : σ → List Val)
    (out : Option Eval.Outcome) : ForInStep σ → Prop
  | .yield t => ∃ inner, out = some (.normal inner) ∧ names.mapM (fun n => inner.lookup n) = some (encS t)
  | .done t => ∃ inner, out = some (.brk inner) ∧ names.mapM (fun n => inner.lookup n) = some (encS t)

/-- `ForInRan` for a step that can panic: an `.error m` is a run that panics
with the kind `m`. -/
def ForInRanM {σ : Type} (names : List String) (encS : σ → List Val)
    (out : Option Eval.Outcome) : Except tolean.Go.Panic (ForInStep σ) → Prop
  | .ok r => ForInRan names encS out r
  | .error m => out = some (.panic (.panic m))

/-- `ForInRanM` for a loop that no `break` can end. -/
def FoldRanM {σ : Type} (names : List String) (encS : σ → List Val)
    (out : Option Eval.Outcome) : Except tolean.Go.Panic σ → Prop
  | .ok t => ∃ inner, out = some (.normal inner) ∧ names.mapM (fun n => inner.lookup n) = some (encS t)
  | .error m => out = some (.panic (.panic m))

@[simp] theorem forInRan_yield {σ : Type} (names : List String) (encS : σ → List Val)
    (out : Option Eval.Outcome) (t : σ) : ForInRan names encS out (.yield t) =
      ∃ inner, out = some (.normal inner) ∧ names.mapM (fun n => inner.lookup n) = some (encS t) := rfl
@[simp] theorem forInRan_done {σ : Type} (names : List String) (encS : σ → List Val)
    (out : Option Eval.Outcome) (t : σ) : ForInRan names encS out (.done t) =
      ∃ inner, out = some (.brk inner) ∧ names.mapM (fun n => inner.lookup n) = some (encS t) := rfl
@[simp] theorem forInRanM_ok {σ : Type} (names : List String) (encS : σ → List Val)
    (out : Option Eval.Outcome) (r : ForInStep σ) :
    ForInRanM names encS out (.ok r) = ForInRan names encS out r := rfl
@[simp] theorem forInRanM_error {σ : Type} (names : List String) (encS : σ → List Val)
    (out : Option Eval.Outcome) (m : tolean.Go.Panic) :
    ForInRanM names encS out (.error m) = (out = some (.panic (.panic m))) := rfl
@[simp] theorem foldRanM_ok {σ : Type} (names : List String) (encS : σ → List Val)
    (out : Option Eval.Outcome) (t : σ) : FoldRanM names encS out (.ok t) =
      ∃ inner, out = some (.normal inner) ∧ names.mapM (fun n => inner.lookup n) = some (encS t) := rfl
@[simp] theorem foldRanM_error {σ : Type} (names : List String) (encS : σ → List Val)
    (out : Option Eval.Outcome) (m : tolean.Go.Panic) :
    FoldRanM names encS out (.error m) = (out = some (.panic (.panic m))) := rfl

/-- `exec_fold` for a loop whose body can panic. The printed definition runs
it with `List.foldlM` in `Except tolean.Go.Panic`, and a step that throws `m` is a run
of the body that panics with the kind `m`. -/
theorem exec_foldM {α σ : Type} (fs : List (DeclRef × List String × IR.Body)) (fuel : Nat)
    (names : List String) (element : String) (body : IR.Body) (items : IR.Expr)
    (rest : IR.Body) (info : tolean.IR.LoopInfo IR.TyExt)
    (encX : α → Val) (decX : Val → α) (encS : σ → List Val) (dec : Env → σ)
    (step : Env → σ → α → Except tolean.Go.Panic σ) (I : Env → Prop)
    (hnodup : names.Nodup) (hlen : ∀ s, (encS s).length = names.length)
    (hsome : ∀ ρ, I ρ → ∀ n ∈ names, (ρ.lookup n).isSome)
    (hbody : ∀ ρ s x, I ρ → FoldRanM names encS
      (IR.Body.exec fs fuel ((element, encX x) :: setNames ρ names (encS s)) body) (step ρ s x))
    (hdec : ∀ ρ, I ρ → setNames ρ names (encS (dec ρ)) = ρ)
    (ρ : Env) (hI : I ρ)
    (hv : ∀ vs, IR.Expr.items fs fuel ρ items = some vs → ∀ v ∈ vs, encX (decX v) = v) :
    IR.Body.exec fs fuel ρ (.fold names element body items rest info) =
      (IR.Expr.items fs fuel ρ items).bind fun vs =>
        afterFold (fun t => IR.Body.exec fs fuel (setNames ρ names (encS t)) rest)
          (vs.foldlM (fun s v => step ρ s (decX v)) (dec ρ)) := by
  have key : ∀ (vs : List Val), (∀ v ∈ vs, encX (decX v) = v) → ∀ s,
      tolean.Core.Loop.runFold
        (fun inner => (IR.Body.exec fs fuel inner body).map IR.loopOutcome)
        (fun value outer => some ((element, value) :: outer))
        (fun outer inner => IR.bindState names inner outer) (setNames ρ names (encS s)) vs =
      some (match vs.foldlM (fun s v => step ρ s (decX v)) s with
        | .ok t => .normal (setNames ρ names (encS t))
        | .error m => .ret (.error (.panic m))) := by
    intro vs
    induction vs with
    | nil => intro _ s; rfl
    | cons v vs ih =>
      intro hvs s
      have hb0 := hbody ρ s (decX v) hI
      have hve : encX (decX v) = v := hvs v (by simp)
      rw [hve] at hb0
      simp only [List.foldlM_cons]
      cases hst : step ρ s (decX v) with
      | error m =>
        rw [hst] at hb0
        simp only [FoldRanM] at hb0
        simp only [tolean.Core.Loop.runFold, hb0, Option.map_some, IR.loopOutcome,
          Option.bind_eq_bind, Option.bind_some]
        rfl
      | ok t =>
        rw [hst] at hb0
        simp only [FoldRanM] at hb0
        obtain ⟨inner, hex, hmap⟩ := hb0
        have hs : ∀ n ∈ names, ((setNames ρ names (encS s)).lookup n).isSome := by
          intro n hn
          rw [isSome_lookup_setNames]
          exact hsome ρ hI n hn
        have hb := bindState_eq names inner _ _ hs hmap
        rw [setNames_setNames _ _ _ _ hnodup (hlen _) (hlen _)] at hb
        simp only [tolean.Core.Loop.runFold, hex, Option.map_some, IR.loopOutcome,
          Option.bind_eq_bind, Option.bind_some, hb]
        exact ih (fun w hw => hvs w (by simp [hw])) t
  simp only [IR.Body.exec]
  cases hit : IR.Expr.items fs fuel ρ items with
  | none => rfl
  | some vs =>
    have := key vs (hv vs hit) (dec ρ)
    rw [hdec ρ hI] at this
    simp only [Option.bind_eq_bind, Option.bind_some, this]
    cases List.foldlM (fun s v => step ρ s (decX v)) (dec ρ) vs <;> rfl

/-- `exec_fold` for a loop that a `break` can end. The printed definition
runs it with `forIn`, whose step gives `.done` at a `break`. The step takes
the element first, as `forIn` passes it. -/
theorem exec_forIn {α σ : Type} (fs : List (DeclRef × List String × IR.Body)) (fuel : Nat)
    (names : List String) (element : String) (body : IR.Body) (items : IR.Expr)
    (rest : IR.Body) (info : tolean.IR.LoopInfo IR.TyExt)
    (encX : α → Val) (decX : Val → α) (encS : σ → List Val) (dec : Env → σ)
    (step : Env → α → σ → Id (ForInStep σ)) (I : Env → Prop)
    (hnodup : names.Nodup) (hlen : ∀ s, (encS s).length = names.length)
    (hsome : ∀ ρ, I ρ → ∀ n ∈ names, (ρ.lookup n).isSome)
    (hbody : ∀ ρ s x, I ρ → ForInRan names encS
      (IR.Body.exec fs fuel ((element, encX x) :: setNames ρ names (encS s)) body) (step ρ x s))
    (hdec : ∀ ρ, I ρ → setNames ρ names (encS (dec ρ)) = ρ)
    (ρ : Env) (hI : I ρ)
    (hv : ∀ vs, IR.Expr.items fs fuel ρ items = some vs → ∀ v ∈ vs, encX (decX v) = v) :
    IR.Body.exec fs fuel ρ (.fold names element body items rest info) =
      (IR.Expr.items fs fuel ρ items).bind fun vs =>
        IR.Body.exec fs fuel
          (setNames ρ names (encS (Id.run (forIn vs (dec ρ) fun v s => step ρ (decX v) s)))) rest := by
  have hs : ∀ s, ∀ n ∈ names, ((setNames ρ names (encS s)).lookup n).isSome := by
    intro s n hn
    rw [isSome_lookup_setNames]
    exact hsome ρ hI n hn
  have key : ∀ (vs : List Val), (∀ v ∈ vs, encX (decX v) = v) → ∀ s,
      tolean.Core.Loop.runFold
        (fun inner => (IR.Body.exec fs fuel inner body).map IR.loopOutcome)
        (fun value outer => some ((element, value) :: outer))
        (fun outer inner => IR.bindState names inner outer) (setNames ρ names (encS s)) vs =
      some (.normal (setNames ρ names (encS (Id.run (forIn vs s fun v s => step ρ (decX v) s))))) := by
    intro vs
    induction vs with
    | nil => intro _ s; rfl
    | cons v vs ih =>
      intro hvs s
      have hb0 := hbody ρ s (decX v) hI
      have hve : encX (decX v) = v := hvs v (by simp)
      rw [hve] at hb0
      simp only [List.forIn_cons]
      cases hst : (step ρ (decX v) s : ForInStep σ) with
      | done t =>
        rw [hst] at hb0
        simp only [ForInRan] at hb0
        obtain ⟨inner, hex, hmap⟩ := hb0
        have hb := bindState_eq names inner _ _ (hs s) hmap
        rw [setNames_setNames _ _ _ _ hnodup (hlen _) (hlen _)] at hb
        simp only [tolean.Core.Loop.runFold, hex, Option.map_some, IR.loopOutcome,
          Option.bind_eq_bind, Option.bind_some, hb]
        rfl
      | yield t =>
        rw [hst] at hb0
        simp only [ForInRan] at hb0
        obtain ⟨inner, hex, hmap⟩ := hb0
        have hb := bindState_eq names inner _ _ (hs s) hmap
        rw [setNames_setNames _ _ _ _ hnodup (hlen _) (hlen _)] at hb
        simp only [tolean.Core.Loop.runFold, hex, Option.map_some, IR.loopOutcome,
          Option.bind_eq_bind, Option.bind_some, hb]
        rw [ih (fun w hw => hvs w (by simp [hw])) t]
        rfl
  simp only [IR.Body.exec]
  cases hit : IR.Expr.items fs fuel ρ items with
  | none => rfl
  | some vs =>
    have := key vs (hv vs hit) (dec ρ)
    rw [hdec ρ hI] at this
    simp [this]

/-- `exec_forIn` for a loop whose body can also panic. The printed definition
runs it with `forIn` in `Except tolean.Go.Panic`. -/
theorem exec_forInM {α σ : Type} (fs : List (DeclRef × List String × IR.Body)) (fuel : Nat)
    (names : List String) (element : String) (body : IR.Body) (items : IR.Expr)
    (rest : IR.Body) (info : tolean.IR.LoopInfo IR.TyExt)
    (encX : α → Val) (decX : Val → α) (encS : σ → List Val) (dec : Env → σ)
    (step : Env → α → σ → Except tolean.Go.Panic (ForInStep σ)) (I : Env → Prop)
    (hnodup : names.Nodup) (hlen : ∀ s, (encS s).length = names.length)
    (hsome : ∀ ρ, I ρ → ∀ n ∈ names, (ρ.lookup n).isSome)
    (hbody : ∀ ρ s x, I ρ → ForInRanM names encS
      (IR.Body.exec fs fuel ((element, encX x) :: setNames ρ names (encS s)) body) (step ρ x s))
    (hdec : ∀ ρ, I ρ → setNames ρ names (encS (dec ρ)) = ρ)
    (ρ : Env) (hI : I ρ)
    (hv : ∀ vs, IR.Expr.items fs fuel ρ items = some vs → ∀ v ∈ vs, encX (decX v) = v) :
    IR.Body.exec fs fuel ρ (.fold names element body items rest info) =
      (IR.Expr.items fs fuel ρ items).bind fun vs =>
        afterFold (fun t => IR.Body.exec fs fuel (setNames ρ names (encS t)) rest)
          (forIn vs (dec ρ) fun v s => step ρ (decX v) s) := by
  have hs : ∀ s, ∀ n ∈ names, ((setNames ρ names (encS s)).lookup n).isSome := by
    intro s n hn
    rw [isSome_lookup_setNames]
    exact hsome ρ hI n hn
  have key : ∀ (vs : List Val), (∀ v ∈ vs, encX (decX v) = v) → ∀ s,
      tolean.Core.Loop.runFold
        (fun inner => (IR.Body.exec fs fuel inner body).map IR.loopOutcome)
        (fun value outer => some ((element, value) :: outer))
        (fun outer inner => IR.bindState names inner outer) (setNames ρ names (encS s)) vs =
      some (match (forIn vs s fun v s => step ρ (decX v) s : Except tolean.Go.Panic σ) with
        | .ok t => .normal (setNames ρ names (encS t))
        | .error m => .ret (.error (.panic m))) := by
    intro vs
    induction vs with
    | nil => intro _ s; rfl
    | cons v vs ih =>
      intro hvs s
      have hb0 := hbody ρ s (decX v) hI
      have hve : encX (decX v) = v := hvs v (by simp)
      rw [hve] at hb0
      simp only [List.forIn_cons]
      cases hst : step ρ (decX v) s with
      | error m =>
        rw [hst] at hb0
        simp only [ForInRanM] at hb0
        simp only [tolean.Core.Loop.runFold, hb0, Option.map_some, IR.loopOutcome,
          Option.bind_eq_bind, Option.bind_some]
        rfl
      | ok r =>
        cases r with
        | done t =>
          rw [hst] at hb0
          simp only [ForInRanM, ForInRan] at hb0
          obtain ⟨inner, hex, hmap⟩ := hb0
          have hb := bindState_eq names inner _ _ (hs s) hmap
          rw [setNames_setNames _ _ _ _ hnodup (hlen _) (hlen _)] at hb
          simp only [tolean.Core.Loop.runFold, hex, Option.map_some, IR.loopOutcome,
            Option.bind_eq_bind, Option.bind_some, hb]
          rfl
        | yield t =>
          rw [hst] at hb0
          simp only [ForInRanM, ForInRan] at hb0
          obtain ⟨inner, hex, hmap⟩ := hb0
          have hb := bindState_eq names inner _ _ (hs s) hmap
          rw [setNames_setNames _ _ _ _ hnodup (hlen _) (hlen _)] at hb
          simp only [tolean.Core.Loop.runFold, hex, Option.map_some, IR.loopOutcome,
            Option.bind_eq_bind, Option.bind_some, hb]
          rw [ih (fun w hw => hvs w (by simp [hw])) t]
          rfl
  simp only [IR.Body.exec]
  cases hit : IR.Expr.items fs fuel ρ items with
  | none => rfl
  | some vs =>
    have := key vs (hv vs hit) (dec ρ)
    rw [hdec ρ hI] at this
    simp only [Option.bind_eq_bind, Option.bind_some, this]
    cases (forIn vs (dec ρ) fun v s => step ρ (decX v) s : Except tolean.Go.Panic σ) <;> rfl

end tolean.Go.Certify
