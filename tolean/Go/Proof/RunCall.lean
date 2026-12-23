import tolean.Go.Proof.RunStmt

/-!
The two interpreters agree on calls of basic functions.

A package constant, a package variable that no code changes, `true`, `false` or
`nil` has the same value in both (`BasicName`, `names_agree`). A basic function
(`BasicFunc`) has parameters and one or more results of basic types, and a body
of basic code. When each function that the package calls is basic, calls of
them agree (`calls_agree`), also when they are recursive: a call in
`Spec/Eval.lean` runs its body with less fuel.
-/
namespace tolean.Go.Run

open tolean.Go.Syntax
open tolean.Go.Memory (Panic Store load)

variable {p : Program} {S : Sigs} {b : Base S.start} {m : Store} {E : Eval.Env}

/-- The parameters have names, and types of the kinds `ks`. -/
inductive BasicParams (p : Program) : List Param → List Kind → Prop where
  | nil : BasicParams p [] []
  | cons {x : String} {te : Expr} {t : Ty} {k : Kind} {ps : List Param} {ks : List Kind} :
    x ≠ "_" → x ≠ "" → typeOf p te = some t → Holds p k t → BasicParams p ps ks →
      BasicParams p ((x, te) :: ps) (k :: ks)

/-- The variables at the start of a function: its parameters, in the block
inside that of the package. -/
def paramCtx (Γ : Ctx) : List Param → List Kind → Ctx
  | (x, _) :: ps, k :: ks => paramCtx (Γ.declare x k) ps ks
  | _, _ => Γ

/-- The results have no names, and types `ts` of the kinds `ks`. -/
inductive BasicResults (p : Program) : List Param → List Kind → List Ty → Prop where
  | nil : BasicResults p [] [] []
  | cons {te : Expr} {t : Ty} {k : Kind} {rs : List Param} {ks : List Kind} {ts : List Ty} :
    typeOf p te = some t → Holds p k t → BasicResults p rs ks ts →
      BasicResults p (("_", te) :: rs) (k :: ks) (t :: ts)

/-- `g` is a function with parameters of the kinds `ks`, at least one result, of
the kinds `rs` and without names, and a body of basic code. It does not use
state, and it does not hide a predeclared function or a type that
`Spec/Eval.lean` calls. -/
def BasicFunc (p : Program) (q : Eval.Program) (S : Sigs) (g : String) (ks rs : List Kind) : Prop :=
  Eval.builtin q g = none ∧ q.stateful.contains g = false ∧ p.globals.lookup g = none ∧
  ∃ fn ts sp Γ, p.funcs.lookup g = some fn ∧
    q.funcs.lookup g = some (fn.params.map (·.1), .block sp fn.body) ∧
    fn.variadic = false ∧ BasicResults p fn.results rs ts ∧ rs ≠ [] ∧
    BasicParams p fn.params ks ∧
    BasicCode p q S rs (paramCtx [[], []] fn.params ks) (.list fn.body) Γ

theorem BasicParams.length {ps : List Param} {ks : List Kind} (h : BasicParams p ps ks) :
    ps.length = ks.length := by
  induction h with
  | nil => rfl
  | cons _ _ _ _ _ ih => simp [ih]

theorem Vals.length {ks : List Kind} {vs : List Eval.Val} {ws : List TVal} (h : Vals p m ks vs ws) :
    vs.length = ks.length ∧ ws.length = ks.length := by
  induction h with
  | nil => exact ⟨rfl, rfl⟩
  | cons _ _ _ ih => simp [ih]

/-- Each parameter is a new variable with the value of its argument. -/
theorem params_agree {ps : List Param} {ks : List Kind} (h : BasicParams p ps ks) :
    ∀ {vs : List Eval.Val} {ws : List TVal} {m : Store} {Γ : Ctx} {E : Eval.Env} {R : Env},
      Vals p m ks vs ws → State p b m Γ E R →
      ∃ R' m', bindParams p R (ps.zip (ws.map some)) m = some (.ok R', m') ∧
        State p b m' (paramCtx Γ ps ks) (((ps.map (·.1)).zip vs).reverse ++ E) R' := by
  induction h with
  | nil =>
    intro vs ws m Γ E R hv s
    cases hv
    exact ⟨R, m, rfl, s⟩
  | @cons x te t k ps ks h1 h2 hT ht _ ih =>
    intro vs ws m Γ E R hv s
    cases hv with | @cons _ k' v w u _ vs ws hk hv hvs =>
    have ha := hv.assignable hk ht
    obtain ⟨R₁, m₁, hd, s₁, _⟩ := s.declare h1 h2 ha.2 ht
    obtain ⟨R₂, m₂, hb, s₂⟩ := ih (hvs.mono (.of_prefix (declare_prefix hd))) s₁
    refine ⟨R₂, m₂, ?_, by simpa [paramCtx] using s₂⟩
    simp only [List.map_cons, List.zip_cons_cons]
    rw [bindParams]
    simp only [hT, ha.1, ofOption, pure_bind]
    rw [bind_apply, hd]
    exact hb

/-- The declared results of a function do not change the environment: they have
no names. -/
theorem BasicResults.bind {rs : List Param} {ks : List Kind} {ts : List Ty}
    (h : BasicResults p rs ks ts) (R : Env) (m : Store) :
    bindParams p R (rs.map (·, none)) m = some (.ok R, m) ∧
      rs.mapM (fun r => typeOf p r.2) = some ts := by
  induction h with
  | nil => exact ⟨rfl, rfl⟩
  | @cons te t k rs ks ts h1 h2 _ ih =>
    obtain ⟨z, hz, _⟩ := zero_has (m := m) h2
    refine ⟨?_, by simp [List.mapM_cons, h1, ih.2]⟩
    rw [List.map_cons, bindParams]
    simp only [h1, hz, ofOption, pure_bind, declare, beq_self_eq_true, Bool.true_or, if_true]
    exact ih.1

/-- The values of a `return` take the types of the results. -/
theorem BasicResults.convert {rs : List Param} {ks : List Kind} {ts : List Ty}
    (h : BasicResults p rs ks ts) : ∀ {vs : List Eval.Val} {ws : List TVal}, Vals p m ks vs ws →
      ws.length = ts.length ∧ ∃ us, (ws.zip ts).mapM (fun (v, t) => do
        return (← ofOption (assignable p t v), t) : TVal × Ty → M TVal) m = some (.ok us, m) ∧
          Results p m ks vs us := by
  induction h with
  | nil => intro vs ws hv; cases hv; exact ⟨rfl, [], rfl, .nil⟩
  | @cons te t k rs ks ts _ h2 _ ih =>
    intro vs ws hv
    cases hv with | @cons _ k' v w u _ vs ws hk hv hvs =>
    obtain ⟨hl, us, hus, h⟩ := ih hvs
    have ha := hv.assignable hk h2
    refine ⟨by simp [hl], (stored (w, u), t) :: us, ?_, .cons ha.2 h⟩
    rw [List.zip_cons_cons, List.mapM_cons]
    have head : ofOption (assignable p t (w, u)) = pure (stored (w, u)) := by rw [ha.1]; rfl
    dsimp only
    rw [head, pure_bind, pure_bind, bind_apply, hus]
    rfl

/-- What a call does with the end of the body. -/
theorem invoke_eq {fn : Func} {rs : List Kind} {ts : List Ty}
    (h1 : fn.variadic = false) (h2 : BasicResults p fn.results rs ts) {ws : List TVal}
    (h3 : ws.length = fn.params.length) {R : Env} {m' m₂ : Store}
    (hb : bindParams p [[], p.globals] (fn.params.zip (ws.map some)) m = some (.ok R, m')) {n : Nat} :
    (∀ {e}, execList p n R fn.body m' = some (.error e, m₂) →
      invoke p (n + 1) fn ws false m = some (.error e, m₂)) ∧
    ∀ {us vs R'}, execList p n R fn.body m' = some (.ok (.ret us, R'), m₂) →
      Vals p m₂ rs vs us → rs ≠ [] → ∃ us', invoke p (n + 1) fn ws false m = some (.ok us', m₂) ∧
        Results p m₂ rs vs us' := by
  have start : invoke p (n + 1) fn ws false m = ((execList p n R fn.body) >>= fun
      | (.normal, _) => if ts.isEmpty then return [] else stuck
      | (.ret [], _) =>
        (fn.results.zip ts).mapM fun ((x, _), t) => do
          if x == "_" then return (← ofOption (zero p t), t)
          let (a, t) ← ofOption (R.find x)
          return (← reads (load · { addr := a }), t)
      | (.ret vs, _) => do
        if vs.length != ts.length then stuck
        (vs.zip ts).mapM fun (v, t) => return (← ofOption (assignable p t v), t)
      | _ => stuck) m' := by
    rw [invoke]
    simp only [h1, h3, Bool.false_and, Bool.false_eq_true, if_false, bne_self_eq_false,
      pure_bind]
    rw [bind_apply, hb]
    dsimp only
    rw [bind_apply, (h2.bind R m').1]
    simp only [(h2.bind R m').2, ofOption, pure_bind]
    rfl
  constructor
  · intro e h
    rw [start, bind_apply, h]
  · intro us vs R' h hv hne
    obtain ⟨hl, us', hu, hr⟩ := h2.convert hv
    refine ⟨us', ?_, hr⟩
    rw [start, bind_apply, h]
    cases us with
    | nil => cases hv; exact absurd rfl hne
    | cons u us =>
      simp only [hl, bne_self_eq_false, Bool.false_eq_true, if_false, pure_bind]
      exact hu

/-- `x` is a name of the package or a predeclared one, and it has the kind `k`:

- `true`, `false` or `nil`, which the package does not declare.
- A constant. `Spec/Eval.lean` keeps the values of constants, and
  `Spec/Run.lean` evaluates the expression at each use. The rules ask that the
  expression has that value.
- A variable that no code changes. `Spec/Eval.lean` keeps its value as it does
  for a constant, and `Spec/Run.lean` reads it from the store. The rule asks
  that the store `G` has that value after the package has started. -/
inductive BasicName (p : Program) (q : Eval.Program) (G : Store) (x : String) : Kind → Prop where
  | bool {d : Bool} : x = toString d → p.names.contains x = false → q.names.contains x = false →
    p.consts.lookup x = none → q.consts.lookup x = none → p.globals.lookup x = none →
    BasicName p q G x .bool
  | nil : x = "nil" → p.names.contains x = false → q.names.contains x = false →
    p.consts.lookup x = none → q.consts.lookup x = none → p.globals.lookup x = none →
    BasicName p q G x .nil
  | untyped {e : Expr} {te : Option Expr} {k : Kind} {v : Eval.Val} {w : Memory.Val} {t : Ty}
      {n : Nat} :
    p.consts.lookup x = some (none, e) → q.consts.lookup x = some (te, v) →
      p.globals.lookup x = none → (∀ m, G <+: m → eval p n [p.globals] e m = some (.ok (w, t), m)) →
      (∀ m, Has p m k v w t) → BasicName p q G x k
  | typed {e te : Expr} {te' : Option Expr} {k k' : Kind} {v : Eval.Val} {w : Memory.Val}
      {t s : Ty} {n : Nat} :
    p.consts.lookup x = some (some te, e) → q.consts.lookup x = some (te', v) →
      p.globals.lookup x = none → (∀ m, G <+: m → eval p n [p.globals] e m = some (.ok (w, s), m)) →
      (∀ m, Has p m k' v w s) → typeOf p te = some t → Holds p k t → Takes k k' →
      BasicName p q G x k
  | var {te : Option Expr} {k : Kind} {v : Eval.Val} {w : Memory.Val} {a : Nat} {t : Ty} :
    q.consts.lookup x = some (te, v) → p.globals.lookup x = some (a, t) →
      load G { addr := a } = some w → Has p G k v w t → BasicName p q G x k

theorem names_agree {q : Eval.Program}
    (names : ∀ x k, S.names x = some k → x ≠ "_" ∧ BasicName p q S.start x k) :
    NamesAgree p q S := by
  intro x k hx
  obtain ⟨h1, h⟩ := names x k hx
  have run : ∀ {n : Nat} {R : Env} {w : Memory.Val} {t : Ty} {m : Store} {s : Span},
      operand p n R (.ident s x) m = some (.ok (.value w t), m) →
        eval p (n + 1) R (.ident s x) m = some (.ok (w, t), m) := by
    intro n R w t m s h
    rw [eval, bind_apply, h]
    rfl
  cases h with
  | @bool d hd h2 h3 h4 h5 hg =>
    refine ⟨.bool d, .bool d, .untypedBool, 2, ?_, fun m _ => ⟨.bool (.inr rfl), fun s R hR => run ?_⟩⟩
    · simp only [Eval.global, h5, Eval.predeclared, h3]
      cases d <;> subst hd <;> rfl
    · have h2 : ¬x ∈ p.names := by simpa using h2
      rw [hg] at hR
      cases d
      · obtain rfl : x = "false" := hd
        rw [operand]
        simp [hR, h4, h2]
      · obtain rfl : x = "true" := hd
        rw [operand]
        simp [hR, h4, h2]
  | nil hd h2 h3 h4 h5 hg =>
    subst hd
    refine ⟨.err none, .ptr none, .untypedNil, 2, ?_, fun m _ => ⟨.nil, fun s R hR => run ?_⟩⟩
    · simp only [Eval.global, h5, Eval.predeclared, h3]
      rfl
    · have h2 : ¬"nil" ∈ p.names := by simpa using h2
      rw [hg] at hR
      rw [operand]
      simp [hR, h4, h2]
  | @untyped e te _ v w t n h2 h3 hg h4 h5 =>
    refine ⟨v, w, t, n + 2, by simp [Eval.global, h3], fun m hm => ⟨h5 m, fun s R hR => run ?_⟩⟩
    rw [hg] at hR
    rw [operand.eq_def]
    simp only [beq_eq_false_iff_ne.mpr h1, Bool.false_eq_true, if_false, hR, h2, pure_bind]
    rw [bind_apply, h4 m hm]
    rfl
  | @typed e te te' _ k' v w t s n h2 h3 hg h4 h5 h6 h7 h8 =>
    have ha := fun m => (h5 m).assignable h8 h7
    refine ⟨v, stored (w, s), t, n + 2, by simp [Eval.global, h3], fun m hm =>
      ⟨(ha m).2, fun s R hR => run ?_⟩⟩
    rw [hg] at hR
    rw [operand.eq_def]
    simp only [beq_eq_false_iff_ne.mpr h1, Bool.false_eq_true, if_false, hR, h2, pure_bind]
    rw [bind_apply, h4 m hm]
    simp [h6, ofOption, (ha m).1]
  | @var te _ v w a t h2 h3 h4 h5 =>
    refine ⟨v, w, t, 2, by simp [Eval.global, h2], fun m hm =>
      ⟨h5.mono (.of_prefix hm), fun s R hR => ?_⟩⟩
    rw [h3] at hR
    rw [eval]
    unfold operand
    simp [h1, hR, bind_apply, Operand.read, Operand.locate, partOf, Part.steps, ofRes, reads,
      ofOption, load_prefix hm h4]

/-- Calls of basic functions agree, when the store has what the package has
after it started. The code does not change the variables of the package. -/
theorem calls_agree (hw : p.impl.width = 64) {q : Eval.Program}
    (globals : ∀ r ∈ p.globals, (load S.start { addr := r.2.1 }).isSome)
    (names : ∀ x k, S.names x = some k → x ≠ "_" ∧ BasicName p q S.start x k)
    (structs : StructsAgree p q S) (len : LenAgrees p q S) (imports : ImportsAgree p q S)
    (funcs : ∀ g ks rs, S.funcs g = some (ks, rs) → BasicFunc p q S g ks rs) :
    ∀ f, CallsAgree p q S f := by
  intro f
  have names := names_agree names
  induction f with
  | zero =>
    refine ⟨names, structs, len, imports, fun g ks k hS => ?_⟩
    obtain ⟨h1, h2, h2', fn, _, _, _, h3, _⟩ := funcs g ks k hS
    exact ⟨h1, h2, h2', fn, h3, fun _ _ _ _ _ => ⟨0, trivial⟩⟩
  | succ f ih =>
    refine ⟨names, structs, len, imports, fun g ks k hS => ?_⟩
    obtain ⟨h1, h2, h2', fn, ts, sp, Γ, h3, h4, h5, h6, h7, h9, hb⟩ := funcs g ks k hS
    refine ⟨h1, h2, h2', fn, h3, fun vs ws m hm hv => ?_⟩
    have hl := hv.length
    have hp := h9.length
    have start : Vars p m [] [] p.globals := .nil fun r hr => by
      obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (globals r hr)
      exact Option.isSome_iff_exists.mpr ⟨w, load_prefix hm hw⟩
    have s : State p ⟨m, [], hm⟩ m [[], []] [] [[], p.globals] :=
      ⟨by simpa using start, .function rfl,
        ⟨List.prefix_refl _, by simp [Arrays]⟩, by simp⟩
    obtain ⟨R, m₁, hbind, s⟩ := params_agree h9 hv s
    obtain ⟨n, h⟩ := code_agrees hw ih hb s
    refine ⟨n + 1, ?_⟩
    simp only [applyFunc, h4, List.length_map, bne_iff_ne, ne_eq,
      show fn.params.length = vs.length by omega, not_true_eq_false, if_false, eval_block]
    simp only [List.append_nil, evalCode, runCode] at h
    rcases hx : Eval.exec q f ((fn.params.map (·.1)).zip vs).reverse fn.body with
      _ | ⟨E' | v | v | E' | E'⟩ <;> rw [hx] at h ⊢
    · trivial
    · trivial
    · obtain ⟨R', m₂, us, h, hm, vs', rfl, hv⟩ := h
      obtain ⟨us', h, hr⟩ := (invoke_eq h5 h6 (by omega) hbind).2 h hv h7
      exact ⟨us', m₂, h, ⟨vs', rfl, hr⟩, hm.1⟩
    · obtain ⟨e, m₂, h⟩ := h
      exact ⟨e, m₂, (invoke_eq h5 h6 (by omega) hbind).1 h⟩
    · trivial
    · trivial

end tolean.Go.Run
