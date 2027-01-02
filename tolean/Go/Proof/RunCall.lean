import tolean.Go.Proof.RunStmt

/-!
The two interpreters agree on calls of basic functions.

A package constant, a package variable that no code changes, `true`, `false` or
`nil` has the same value in both (`BasicName`, `names_agree`). A basic function
(`BasicFunc`) has parameters and one or more results of basic types, and a body
of basic code. Named results are variables at the start of the body (`ResultVars`). The value interpreter leaves out a bare `return`. The pointer pass turns a bare
`return` in a changing method into a return of the receiver. A function can read
package variables that other functions change, which
`Spec/Eval.lean` passes as its first arguments. A function that changes such
variables (`BasicWriter`) also returns their new values in `Spec/Eval.lean`, after
its results. It can have no results. A method with a value receiver (`BasicMethod`) is a
basic function whose first parameter is the receiver.

Three more kinds of functions have pointers. `Spec/Run.lean` runs them as they are in the
source, and `Spec/Eval.lean` runs their owner form. A method that changes the struct behind its
receiver (`BasicLender`) returns the struct after its results. A method that only reads it
(`BasicReader`) takes the struct as a value. A function whose result is a new pointer
(`BasicMaker`) returns the struct. When each function and method that
the package calls is one of these, calls of
them agree (`calls_agree`), also when they are recursive: a call in
`Spec/Eval.lean` runs its body with less fuel. `run_agrees` says the same of
`Run.run`, which starts the package first, and `run_writer_agrees` says it for a
function that changes package variables. These two entry points are ordinary functions,
not pointer methods or constructors.

For 64-bit `int`, each result or panic from the value interpreter has a matching run
of the store interpreter with some fuel. No claim follows when the value interpreter
returns `none`. The hypotheses relate two given programs. `Proof/PointerPass.lean`
checks them for a subset of the output of `Pointers.lower`. The certificate command
uses that check to prove a theorem about the original program.

`append` in `Spec/Eval.lean` can make a slice that is longer than an `int` counts,
and a string can have more bytes than that, which is not possible in Go.
`BasicCode.boundedAppend` proves a bound from the preceding statement. The general
append rule and `len` on a string need `Eval.Program.lengthLimit` here (`SlicesAgree`,
`LenAgrees`). They say nothing about a run that would exceed that limit.
-/
namespace tolean.Go.Run

open tolean.Go.Syntax
open tolean.Go.Memory (Store load)

variable {p : Program} {O : Nat → Prop} {S : Sigs} {b : Base p S.start} {m : Store} {E : Eval.Env}

/-- The parameters have types of the kinds `ks`. A parameter can have the name `_`. -/
inductive BasicParams (p : Program) : List Param → List Kind → Prop where
  | nil : BasicParams p [] []
  | cons {x : String} {te : Expr} {t : Ty} {k : Kind} {ps : List Param} {ks : List Kind} :
    x ≠ "_" → x ≠ "" → typeOf p te = some t → Holds p k t → BasicParams p ps ks →
      BasicParams p ((x, te) :: ps) (k :: ks)
  | blank {te : Expr} {t : Ty} {k : Kind} {ps : List Param} {ks : List Kind} :
    typeOf p te = some t → Holds p k t → BasicParams p ps ks → BasicParams p (("_", te) :: ps) (k :: ks)

/-- The variables at the start of a function: its parameters, in the block
inside that of the package. Only `Spec/Eval.lean` has a variable `_`, and no code reads it. -/
def paramCtx (Γ : Ctx) : List Param → List Kind → Ctx
  | (x, _) :: ps, k :: ks => paramCtx (Γ.declare x (if x = "_" then .nil else k)) ps ks
  | _, _ => Γ

/-- The results have types `ts` of the kinds `ks`. -/
inductive BasicResults (p : Program) : List Param → List Kind → List Ty → Prop where
  | nil : BasicResults p [] [] []
  | cons {x : String} {te : Expr} {t : Ty} {k : Kind} {rs : List Param} {ks : List Kind} {ts : List Ty} :
    typeOf p te = some t → Holds p k t → BasicResults p rs ks ts →
      BasicResults p ((x, te) :: rs) (k :: ks) (t :: ts)

/-- `ds` declares a variable `var x T` for each named result. `Spec/Eval.lean` puts these
statements before the body. -/
inductive ResultVars : List Param → List Stmt → Prop where
  | nil : ResultVars [] []
  | blank {te : Expr} {rs : List Param} {ds : List Stmt} : ResultVars rs ds → ResultVars (("_", te) :: rs) ds
  | named {x : String} {te : Expr} {rs : List Param} {ds : List Stmt} {sp sg sv : Span} :
    ResultVars rs ds →
      ResultVars ((x, te) :: rs) (.decl sp (.mk sg "var" [.value sv [x] (some te) []]) :: ds)

/-- `fn` is a function with parameters of the kinds `ks`, at least one result, of
the kinds `rs`, and a body of basic code. `Spec/Eval.lean` has it as `g`.
It only reads the variables of the package that code changes, which `Spec/Eval.lean`
passes to it before its arguments. -/
def BasicBody (p : Program) (q : Eval.Program) (S : Sigs) (g : String) (fn : Func) (ks rs : List Kind) : Prop :=
  ∃ body ds ts sp Γ, ResultVars fn.results ds ∧
    q.funcs.lookup g = some ((S.passed g).map (·.1) ++ fn.params.map (·.1), .block sp body) ∧
    fn.variadic = false ∧ BasicResults p fn.results rs ts ∧ rs ≠ [] ∧
    BasicParams p fn.params ks ∧ (∀ x ∈ fn.params, (S.passed g).lookup x.1 = none) ∧
    BasicCode p q (S.within g) rs (paramCtx [[], (S.passed g).reverse] fn.params ks) (.list body)
      (.list (ds ++ fn.body)) Γ

/-- `g` is a function of the package with such a body. It does not hide a predeclared
function or a type that `Spec/Eval.lean` calls. -/
def BasicFunc (p : Program) (q : Eval.Program) (S : Sigs) (g : String) (ks rs : List Kind) : Prop :=
  Eval.builtin q g = none ∧ Eval.stateNames q g = (S.passed g).map (·.1) ∧ p.globals.lookup g = none ∧
  (∀ s, typeOf p (.ident s g) = none) ∧ ∃ fn, p.funcs.lookup g = some fn ∧ BasicBody p q S g fn ks rs

/-- `g` is a method of the type `T` with a value receiver and such a body, and no other type
has a method with this name. The receiver is the first parameter. -/
def BasicMethod (p : Program) (q : Eval.Program) (S : Sigs) (T g : String) (ks rs : List Kind) : Prop :=
  q.methods.lookup g = some (Eval.methodName T g) ∧ q.writers.contains (Eval.methodName T g) = false ∧
  Eval.stateNames q (Eval.methodName T g) = (S.passed (Eval.methodName T g)).map (·.1) ∧
  ∃ fn, p.methods.lookup (T, g) = some (false, fn) ∧ BasicBody p q S (Eval.methodName T g) fn ks rs

/-- `g` is a function like those of `BasicFunc` that assigns a variable of the package
that code changes, itself or through a call. It can have no results.
`Spec/Eval.lean` passes all these variables to it, and it returns them, also at the end
of a body without a `return`. -/
def BasicWriter (p : Program) (q : Eval.Program) (S : Sigs) (g : String) (ks rs : List Kind) : Prop :=
  Eval.builtin q g = none ∧ Eval.stateNames q g = S.state.map (·.1) ∧ p.globals.lookup g = none ∧
  (S.state ≠ [] ∧ (S.state.map (·.1)).Nodup) ∧
  ∃ fn body last ds ts sp Γ, p.funcs.lookup g = some fn ∧ ResultVars fn.results ds ∧
    q.funcs.lookup g = some (S.state.map (·.1) ++ fn.params.map (·.1), .block sp (body ++ last)) ∧
    (rs ≠ [] ∧ last = [] ∨
      rs = [] ∧ ∃ s s', last = [.ret s ((S.state.map (·.1)).map (.ident s'))]) ∧
    fn.variadic = false ∧ BasicResults p fn.results rs ts ∧ BasicParams p fn.params ks ∧
    (∀ x ∈ fn.params, S.state.lookup x.1 = none) ∧
    BasicCode p q S.inside rs (paramCtx [[], S.state.reverse] fn.params ks) (.list body)
      (.list (ds ++ fn.body)) Γ

/-- `g` is a method of `T` that changes the struct that its receiver, the pointer `r`, points
to, itself or through a call. The fields of the struct have the kinds `fs`. The function in
the owner form takes the struct, and it returns the struct after its results, also at the end
of a body without a `return`. A final explicit `return` already returns the struct
through `BasicCode.retLent`, so it needs no extra statement. -/
def BasicLender (p : Program) (q : Eval.Program) (S : Sigs) (T g : String) (fs : List (String × Kind))
    (ks rs : List Kind) : Prop :=
  q.methods.lookup g = some (Eval.methodName T g) ∧ q.writers.contains (Eval.methodName T g) = false ∧
  Eval.stateNames q (Eval.methodName T g) = (S.passed (Eval.methodName T g)).map (·.1) ∧
  ∃ fn r te ps body last ds ts sp Γ, p.methods.lookup (T, g) = some (true, fn) ∧
    fn.params = (r, te) :: ps ∧ typeOf p te = some (.ptr (.named T)) ∧ r ≠ "_" ∧ r ≠ "" ∧
    ResultVars fn.results ds ∧
    q.funcs.lookup (Eval.methodName T g) =
      some ((S.passed (Eval.methodName T g)).map (·.1) ++ fn.params.map (·.1), .block sp (body ++ last)) ∧
    ((rs ≠ [] ∨ ∃ pre s, fn.body = pre ++ [.ret s []]) ∧ last = [] ∨
      rs = [] ∧ (∃ s s', last = [.ret s [.ident s' r]]) ∧ Γ.flatten.lookup r = some (.point T fs .lent)) ∧
    fn.variadic = false ∧ BasicResults p fn.results rs ts ∧ BasicParams p ps ks ∧
    (∀ x ∈ fn.params, (S.passed (Eval.methodName T g)).lookup x.1 = none) ∧
    BasicCode p q (S.lend (Eval.methodName T g) T fs) rs
      (paramCtx [[(r, .point T fs .lent)], (S.passed (Eval.methodName T g)).reverse] ps ks) (.list body)
      (.list (ds ++ fn.body)) Γ

/-- `g` is a method of `T` that only reads the struct that its receiver, the pointer `r`,
points to. The fields of the struct have the kinds `fs`. The function in the owner form takes
the struct as a value. With no result, `applyReader` observes normal exit. -/
def BasicReader (p : Program) (q : Eval.Program) (S : Sigs) (T g : String) (fs : List (String × Kind))
    (ks rs : List Kind) : Prop :=
  q.methods.lookup g = some (Eval.methodName T g) ∧ q.writers.contains (Eval.methodName T g) = false ∧
  Eval.stateNames q (Eval.methodName T g) = (S.passed (Eval.methodName T g)).map (·.1) ∧
  ∃ fn r te ps body ds ts sp Γ, p.methods.lookup (T, g) = some (true, fn) ∧
    fn.params = (r, te) :: ps ∧ typeOf p te = some (.ptr (.named T)) ∧ r ≠ "_" ∧ r ≠ "" ∧
    ResultVars fn.results ds ∧
    q.funcs.lookup (Eval.methodName T g) =
      some ((S.passed (Eval.methodName T g)).map (·.1) ++ fn.params.map (·.1), .block sp body) ∧
    fn.variadic = false ∧ BasicResults p fn.results rs ts ∧ BasicParams p ps ks ∧
    (∀ x ∈ fn.params, (S.passed (Eval.methodName T g)).lookup x.1 = none) ∧
    BasicCode p q (S.within (Eval.methodName T g)) rs
      (paramCtx [[(r, .point T fs .read)], (S.passed (Eval.methodName T g)).reverse] ps ks) (.list body)
      (.list (ds ++ fn.body)) Γ

/-- `g` is a function whose only result is a new pointer to a struct of the type `T`. The
fields of the struct have the kinds `fs`. The function in the owner form returns the struct. -/
def BasicMaker (p : Program) (q : Eval.Program) (S : Sigs) (g : String) (ks : List Kind) (T : String)
    (fs : List (String × Kind)) : Prop :=
  Eval.builtin q g = none ∧ Eval.stateNames q g = (S.passed g).map (·.1) ∧ p.globals.lookup g = none ∧
  ∃ fn te body sp Γ, p.funcs.lookup g = some fn ∧ fn.results = [("_", te)] ∧
    typeOf p te = some (.ptr (.named T)) ∧
    q.funcs.lookup g = some ((S.passed g).map (·.1) ++ fn.params.map (·.1), .block sp body) ∧
    fn.variadic = false ∧ BasicParams p fn.params ks ∧ (∀ x ∈ fn.params, (S.passed g).lookup x.1 = none) ∧
    BasicCode p q (S.making g T fs) [.point T fs .made] (paramCtx [[], (S.passed g).reverse] fn.params ks)
      (.list body) (.list fn.body) Γ

theorem BasicParams.length {ps : List Param} {ks : List Kind} (h : BasicParams p ps ks) :
    ps.length = ks.length := by
  induction h with
  | nil => rfl
  | cons _ _ _ _ _ ih | blank _ _ _ ih => simp [ih]

theorem Vals.length {ks : List Kind} {vs : List Eval.Val} {ws : List TVal} (h : Vals p O m ks vs ws) :
    vs.length = ks.length ∧ ws.length = ks.length := by
  induction h with
  | nil => exact ⟨rfl, rfl⟩
  | cons _ _ _ ih => simp [ih]

/-- Each parameter is a new variable with the value of its argument. -/
theorem params_agree {ps : List Param} {ks : List Kind} (h : BasicParams p ps ks) :
    ∀ {vs : List Eval.Val} {ws : List TVal} {m : Store} {Γ : Ctx} {E : Eval.Env} {R : Env},
      (∀ x ∈ ps, S.start.shared.lookup x.1 = none) → Vals p O m ks vs ws → State p b O m Γ E R →
      ∃ R' m', bindParams p R (ps.zip (ws.map some)) m = some (.ok R', m') ∧
        State p b O m' (paramCtx Γ ps ks) (((ps.map (·.1)).zip vs).reverse ++ E) R' := by
  induction h with
  | nil =>
    intro vs ws m Γ E R _ hv s
    cases hv
    exact ⟨R, m, rfl, s⟩
  | @cons x te t k ps ks h1 h2 hT ht _ ih =>
    intro vs ws m Γ E R hf hv s
    cases hv with | @cons _ k' v w u _ vs ws hk hv hvs =>
    have ha := hv.assignable hk ht
    obtain ⟨R₁, m₁, hd, s₁, _⟩ := s.declare h1 ⟨h2, hf _ List.mem_cons_self⟩ ha.2 ht
    obtain ⟨R₂, m₂, hb, s₂⟩ := ih (fun x h => hf x (List.mem_cons_of_mem _ h)) (hvs.mono (.of_prefix (declare_prefix hd))) s₁
    refine ⟨R₂, m₂, ?_, by simpa [paramCtx, h1] using s₂⟩
    simp only [List.map_cons, List.zip_cons_cons]
    rw [bindParams]
    simp only [hT, ha.1, ofOption, pure_bind]
    rw [bind_apply, hd]
    exact hb
  | @blank te t k ps ks hT ht _ ih =>
    intro vs ws m Γ E R hf hv s
    cases hv with | @cons _ k' v w u _ vs ws hk hv hvs =>
    obtain ⟨R₂, m₂, hb, s₂⟩ := ih (fun x h => hf x (List.mem_cons_of_mem _ h)) hvs (s.hide (hf _ List.mem_cons_self) v)
    refine ⟨R₂, m₂, ?_, by simpa [paramCtx] using s₂⟩
    simp only [List.map_cons, List.zip_cons_cons]
    rw [bindParams]
    simp only [hT, (hv.assignable hk ht).1, ofOption, pure_bind, declare, beq_self_eq_true, Bool.true_or, if_true]
    exact hb

theorem BasicResults.types {rs : List Param} {ks : List Kind} {ts : List Ty} (h : BasicResults p rs ks ts) :
    rs.mapM (fun r => typeOf p r.2) = some ts := by
  induction h with
  | nil => rfl
  | cons h1 _ _ ih => simp [List.mapM_cons, h1, ih]

/-- Declaring the named results as a call does is like running `var x T` for each. -/
theorem ResultVars.bind {rs : List Param} {ds : List Stmt} (h : ResultVars rs ds) :
    ∀ {ks : List Kind} {ts : List Ty}, BasicResults p rs ks ts → ∀ (n : Nat) (R : Env) (body : List Stmt),
      Le (execList p n R (ds ++ body)) (bindParams p R (rs.map (·, none)) >>= fun R' => execList p n R' body) := by
  induction h with
  | nil => intro _ _ _ n R body; exact .refl _
  | blank _ ih =>
    intro _ _ h n R body
    cases h with | @cons _ te t k rs ks ts h1 h2 h =>
    obtain ⟨z, hz, _⟩ := zero_has (O := fun _ => False) (m := []) h2
    rw [List.map_cons, bindParams]
    simp only [h1, hz, ofOption, pure_bind, declare, beq_self_eq_true, Bool.true_or, if_true]
    exact ih h n R body
  | @named x te rs ds sp sg sv _ ih =>
    intro _ _ h n R body
    cases h with | @cons _ _ t k _ ks ts h1 h2 h =>
    obtain ⟨z, hz, hv⟩ := zero_has (O := fun _ => False) (m := []) h2
    have ha := (hv.same h2).1
    rw [List.map_cons, bindParams]
    simp only [h1, hz, ofOption, pure_bind, bind_assoc]
    match n with
    | 0 => intro m r h; cases h
    | 1 => intro m r h; rw [List.cons_append, execList, exec] at h; cases h
    | 2 => intro m r h; rw [List.cons_append, execList, exec, declareVars] at h; cases h
    | 3 =>
      intro m r h
      rw [List.cons_append, execList, exec, declareVars] at h
      simp only [h1, hz, ha, ofOption, pure_bind, bind_assoc, List.map_cons, List.map_nil, List.length_cons,
        List.length_nil, List.zip_cons_cons, List.zip_nil_right, List.foldlM_cons, List.foldlM_nil, bne_self_eq_false,
        Bool.false_eq_true, if_false, map_eq_pure_bind, declareVars] at h
      rw [bind_apply] at h ⊢
      rcases hd : declare R x z t m with _ | ⟨_ | _, _⟩ <;> rw [hd] at h
      · cases h
      · exact h
      · cases h
    | n + 4 =>
      rw [List.cons_append, execList, exec, declareVars]
      simp only [h1, hz, ha, ofOption, pure_bind, bind_assoc, List.map_cons, List.map_nil, List.length_cons,
        List.length_nil, List.zip_cons_cons, List.zip_nil_right, List.foldlM_cons, List.foldlM_nil, bne_self_eq_false,
        Bool.false_eq_true, if_false, map_eq_pure_bind, declareVars]
      exact .bind (.refl _) fun R₁ => ((grows p (n + 3)).execList R₁ (ds ++ body)).trans (ih h (n + 4) R₁ body)

/-- The values of a `return` take the types of the results. -/
theorem BasicResults.convert {rs : List Param} {ks : List Kind} {ts : List Ty}
    (h : BasicResults p rs ks ts) : ∀ {vs : List Eval.Val} {ws : List TVal}, Vals p O m ks vs ws →
      ws.length = ts.length ∧ ∃ us, (ws.zip ts).mapM (fun (v, t) => do
        return (← ofOption (assignable p t v), t) : TVal × Ty → M TVal) m = some (.ok us, m) ∧
          Results p O m ks vs us := by
  induction h with
  | nil => intro vs ws hv; cases hv; exact ⟨rfl, [], rfl, .nil⟩
  | @cons _ te t k rs ks ts _ h2 _ ih =>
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

theorem BasicResults.copies {rs : List Param} {ks : List Kind} {ts : List Ty}
    (h : BasicResults p rs ks ts) : ∀ k ∈ ks, k.copies := by
  induction h with
  | nil => simp
  | cons _ ht _ ih =>
    intro k hk
    rcases List.mem_cons.mp hk with rfl | hk
    · exact ht.copies
    · exact ih k hk

/-- A run that has ended with `r`. -/
def ended {α : Type} (r : Except Panic α × Store) : M α := (fun _ => some r : StateT Store Option (Except Panic α))

theorem ended_ok {α β : Type} (a : α) (m m' : Store) (f : α → M β) :
    (ended (.ok a, m') >>= f) m = f a m' := rfl

/-- What a call does with the end of the body. -/
theorem invoke_eq {fn : Func} {rs : List Kind} {ts : List Ty} {ds : List Stmt}
    (h1 : fn.variadic = false) (hd : ResultVars fn.results ds) (h2 : BasicResults p fn.results rs ts) {ws : List TVal}
    (h3 : ws.length = fn.params.length) {R : Env} {m' m₂ : Store}
    (hb : bindParams p [[], p.globals] (fn.params.zip (ws.map some)) m = some (.ok R, m')) {n : Nat} :
    (∀ {e}, execList p n R (ds ++ fn.body) m' = some (.error e, m₂) →
      invoke p (n + 1) fn ws false m = some (.error e, m₂)) ∧
    (rs = [] → ∀ {R'}, execList p n R (ds ++ fn.body) m' = some (.ok (.normal, R'), m₂) →
      invoke p (n + 1) fn ws false m = some (.ok [], m₂)) ∧
    ∀ {us vs R'}, execList p n R (ds ++ fn.body) m' = some (.ok (.ret us, R'), m₂) →
      Vals p O m₂ rs vs us → ∃ us', invoke p (n + 1) fn ws false m = some (.ok us', m₂) ∧
        Results p O m₂ rs vs us' := by
  have start : ∀ {r}, execList p n R (ds ++ fn.body) m' = some r → ∃ R₂ : Env, invoke p (n + 1) fn ws false m =
      (ended r >>= fun
      | (.normal, _) => if ts.isEmpty then return [] else stuck
      | (.ret [], _) =>
        (fn.results.zip ts).mapM fun ((x, _), t) => do
          if x == "_" then return (← ofOption (zero p t), t)
          let (a, t) ← ofOption (R₂.find x)
          return (← reads (load · { addr := a }), t)
      | (.ret vs, _) => do
        if vs.length != ts.length then stuck
        (vs.zip ts).mapM fun (v, t) => return (← ofOption (assignable p t v), t)
      | _ => stuck) m' := by
    intro r h
    have h := hd.bind h2 n R fn.body _ _ h
    rw [bind_apply] at h
    rw [invoke]
    simp only [h1, h3, Bool.false_and, Bool.false_eq_true, if_false, bne_self_eq_false,
      pure_bind]
    rw [bind_apply, hb]
    dsimp only
    rw [bind_apply]
    rcases hr : bindParams p R (fn.results.map (·, none)) m' with _ | ⟨e | R₂, m₃⟩ <;> rw [hr] at h
    · cases h
    · cases h
      exact ⟨[], rfl⟩
    · refine ⟨R₂, ?_⟩
      dsimp only at h ⊢
      simp only [h2.types, ofOption, pure_bind]
      rw [bind_apply, h, bind_apply, show ended r m' = some r from rfl]
      rcases r with ⟨_ | ⟨_ | _ | _ | _ | _, _⟩, _⟩ <;> rfl
  have empty : rs = [] → fn.results = [] ∧ ts = [] := by
    rintro rfl
    generalize fn.results = as at h2
    cases h2
    exact ⟨rfl, rfl⟩
  refine ⟨?_, ?_, ?_⟩
  · intro e h
    obtain ⟨_, h⟩ := start h
    rw [h]
    rfl
  · intro e R' h
    obtain ⟨_, h⟩ := start h
    rw [h, ended_ok]
    simp [(empty e).2]
  · intro us vs R' h hv
    obtain ⟨hl, us', hu, hr⟩ := h2.convert hv
    refine ⟨us', ?_, hr⟩
    obtain ⟨_, h⟩ := start h
    rw [h, ended_ok]
    cases us with
    | nil =>
      cases hv
      obtain rfl : us' = [] := by cases hr; rfl
      simp [(empty rfl).1]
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
inductive BasicName (p : Program) (q : Eval.Program) (G : Start) (x : String) : Kind → Prop where
  | bool {d : Bool} : x = toString d → p.names.contains x = false → q.names.contains x = false →
    p.consts.lookup x = none → q.consts.lookup x = none → p.globals.lookup x = none →
    BasicName p q G x .bool
  | nil : x = "nil" → p.names.contains x = false → q.names.contains x = false →
    p.consts.lookup x = none → q.consts.lookup x = none → p.globals.lookup x = none →
    BasicName p q G x .nil
  | untyped {e : Expr} {te : Option Expr} {k : Kind} {v : Eval.Val} {w : Memory.Val} {t : Ty}
      {n : Nat} :
    p.consts.lookup x = some (none, e) → q.consts.lookup x = some (te, v) →
      p.globals.lookup x = none → (∀ m, G.In m → eval p n [p.globals] e m = some (.ok (w, t), m)) →
      (∀ O m, Has p O m k v w t) → BasicName p q G x k
  | typed {e te : Expr} {te' : Option Expr} {k k' : Kind} {v : Eval.Val} {w : Memory.Val}
      {t s : Ty} {n : Nat} :
    p.consts.lookup x = some (some te, e) → q.consts.lookup x = some (te', v) →
      p.globals.lookup x = none → (∀ m, G.In m → eval p n [p.globals] e m = some (.ok (w, s), m)) →
      (∀ O m, Has p O m k' v w s) → typeOf p te = some t → Holds p k t → Takes k k' →
      BasicName p q G x k
  | var {te : Option Expr} {k : Kind} {v : Eval.Val} {w : Memory.Val} {a : Nat} {t : Ty} :
    q.consts.lookup x = some (te, v) → p.globals.lookup x = some (a, t) →
      a ∉ G.changes → load G.store { addr := a } = some w → Has p (fun _ => False) G.store k v w t →
        BasicName p q G x k

theorem names_agree {q : Eval.Program} (arrays : S.start.NoArray)
    (names : ∀ x k, S.names x = some k → x ≠ "_" ∧ BasicName p q S.start x k)
    (ints : ∀ x i, S.ints x = some i → S.names x = some .const ∧ Eval.global q x = some (.int i)) :
    NamesAgree p q S := by
  refine ⟨?_, ints⟩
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
    refine ⟨.bool d, .bool d, .untypedBool, 2, ?_, fun m _ _ _ => ⟨.bool (.inr rfl), fun s R hR => run ?_⟩⟩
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
    refine ⟨.err none, .ptr none, .untypedNil, 2, ?_, fun m _ _ _ => ⟨.nil, fun s R hR => run ?_⟩⟩
    · simp only [Eval.global, h5, Eval.predeclared, h3]
      rfl
    · have h2 : ¬"nil" ∈ p.names := by simpa using h2
      rw [hg] at hR
      rw [operand]
      simp [hR, h4, h2]
  | @untyped e te _ v w t n h2 h3 hg h4 h5 =>
    refine ⟨v, w, t, n + 2, by simp [Eval.global, h3], fun m O hm hf => ⟨h5 O m, fun s R hR => run ?_⟩⟩
    rw [hg] at hR
    rw [operand.eq_def]
    simp only [beq_eq_false_iff_ne.mpr h1, Bool.false_eq_true, if_false, hR, h2, pure_bind]
    rw [bind_apply, h4 m hm]
    rfl
  | @typed e te te' _ k' v w t s n h2 h3 hg h4 h5 h6 h7 h8 =>
    have ha := fun O m => (h5 O m).assignable h8 h7
    refine ⟨v, stored (w, s), t, n + 2, by simp [Eval.global, h3], fun m O hm hf =>
      ⟨(ha O m).2, fun s R hR => run ?_⟩⟩
    rw [hg] at hR
    rw [operand.eq_def]
    simp only [beq_eq_false_iff_ne.mpr h1, Bool.false_eq_true, if_false, hR, h2, pure_bind]
    rw [bind_apply, h4 m hm]
    simp [h6, ofOption, (ha O m).1]
  | @var te _ v w a t h2 h3 hc h4 h5 =>
    refine ⟨v, w, t, 2, by simp [Eval.global, h2], fun m O hm hf =>
      ⟨(h5.reown fun a ha => ⟨fun h => absurd (hf a h).1 (Nat.not_le.mpr ha), False.elim⟩).mono (hm.arrays arrays fun a ha => (hf a ha).1), fun s R hR => ?_⟩⟩
    rw [h3] at hR
    rw [eval]
    unfold operand
    simp [h1, hR, bind_apply, Operand.read, Operand.locate, partOf, Part.steps, ofRes, reads,
      ofOption, load_kept hm hc h4]

theorem zip_params {V : List (String × Kind)} {ss : Eval.Env} (h : ss.map (·.1) = V.map (·.1))
    (xs : List String) (vs : List Eval.Val) :
    ((V.map (·.1) ++ xs).zip (ss.map (·.2) ++ vs)).reverse = (xs.zip vs).reverse ++ ss.reverse := by
  rw [← h, List.zip_append (by simp), List.reverse_append]
  congr 2
  clear h
  induction ss with
  | nil => rfl
  | cons s ss ih => simp_all [List.zip_map']

/-- No variable owns a variable of the package. -/
theorem globals_apart {G : Start} (h : ∀ r ∈ p.globals, (load G.store { addr := r.2.1 }).isSome)
    (hf : G.Fits O m) : ∀ r ∈ List.flatten [[], p.globals], ¬ O r.2.1 := by
  intro r hr hO
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (h r (by simpa using hr))
  exact Nat.not_lt.mpr (hf _ hO).1 (List.getElem?_eq_some_iff.mp (load_var.mp hw)).1

/-- Calls of the functions that assign package variables agree, when calls with less
fuel do. -/
theorem writer_calls (hw : p.impl.width = 64) {q : Eval.Program} (distinct : Distinct p)
    (globals : ∀ r ∈ p.globals, (load S.start.store { addr := r.2.1 }).isSome)
    (valid : ∀ a ∈ S.start.changes, a < S.start.store.length)
    (state : ∀ x r, (S.state.lookup x).isSome → p.globals.lookup x = some r → r.1 ∈ S.start.changes)
    (writers : ∀ g ks rs, S.writers g = some (ks, rs) → BasicWriter p q S g ks rs) {f : Nat}
    (ih : CallsAgree p q S f) : WritersAgree p q S (f + 1) := by
  intro g ks rs hS
  obtain ⟨h1, h2, h2', ⟨hne, hnd⟩, fn, body, last, ds, ts, sp, Γ, h3, hds, h4, hlast, h5, h6, h9, hps, hb⟩ :=
    writers g ks rs hS
  refine ⟨h1, h2, h2', fn, h3, fun ss vs ws m O hm hf hsh hv => ?_⟩
  have hl := hv.length
  have hp := h9.length
  have start : Vars p O m S.state.reverse ss.reverse p.globals :=
    .nil (fun r hr => load_isSome hm (globals r hr)) distinct hsh.reverse
  let b : Base p S.inside.start := ⟨m, m, hm, none, by simp, S.start.changes, fun _ h => h, fun _ x r hx hr =>
    state x r (by
      have hx : (S.state.reverse.lookup x).isSome := hx
      rwa [lookup_reverse hnd] at hx) hr, fun _ _ h => h, fun _ a ha =>
        Nat.lt_of_lt_of_le (valid a ha) (Kept.length_le hm), O, hf, O, O⟩
  have s : State p b O m [[], S.state.reverse] ss.reverse [[], p.globals] :=
    ⟨by simpa using start, .function (c := []) (fun x k hx =>
        have ⟨_, _, _, _, _, _, _, _, _, _, ht⟩ := hsh.reverse.value hx
        ht.copies) .empty,
      ⟨.of_prefix (List.prefix_refl _), fun _ _ _ h => h⟩, by simp,
      .start b rfl (Nat.le_refl _) (Nat.le_refl _) (by simpa using hsh.copies) (fun _ h => h)
        (globals_apart globals hf)⟩
  -- A callee changes no array that is there, because those that it owns are new.
  have arrays : ∀ {m₂}, b.In m₂ → Arrays O m m₂ := fun h a v hv ha => by
    by_cases ho : O a
    · obtain ⟨o, h1, h2, _⟩ := h.1 a _ ha
      rw [h1, h2 fun hc => Nat.not_le.mpr (valid a hc) (hf a ho).1]
    · obtain ⟨es, rfl⟩ := hv.resolve_left ho
      exact h.2 a es ho ha
  have hpr : ∀ x ∈ fn.params, S.inside.start.shared.lookup x.1 = none := fun x hx => by
    show S.state.reverse.lookup x.1 = none
    rw [lookup_reverse hnd]
    exact hps x hx
  obtain ⟨R, m₁, hbind, s⟩ := params_agree (S := S.inside) h9 hpr hv s
  obtain ⟨n, h⟩ := code_agrees (S := S.inside) hw ih hb s
  refine ⟨n + 1, ?_⟩
  have hls : ss.length = S.state.length := by simpa using congrArg List.length hsh.names
  simp only [applyFunc, h4, List.length_map, List.length_append, hls, bne_iff_ne, ne_eq,
    show fn.params.length = vs.length by omega, not_true_eq_false, if_false, eval_block,
    zip_params hsh.names, exec_append]
  simp only [evalCode, runCode] at h
  have inv := fun O' m₂ => invoke_eq (O := O') (m₂ := m₂) h5 hds h6 (by omega) hbind (n := n)
  rcases hx : Eval.exec q f (((fn.params.map (·.1)).zip vs).reverse ++ ss.reverse) body with
    _ | ⟨E' | v | v | E' | E'⟩ <;> rw [hx] at h
  · trivial
  · rcases hlast with ⟨_, rfl⟩ | ⟨rfl, s₁, s₂, rfl⟩
    · dsimp only
      rw [Eval.exec]
      trivial
    · obtain ⟨R', m₂, h, ⟨_, s'⟩, _⟩ := h
      obtain ⟨ss', hss, hsh'⟩ := s'.env.state q hnd fun x k hx => by
        show S.state.reverse.lookup x = some k
        rw [lookup_reverse hnd]
        exact hx
      have hret := eval_ret_state q f s₁ s₂ (by simpa using hne) hss []
      rw [Eval.evalList, List.nil_append] at hret
      dsimp only
      rw [Eval.exec, hret]
      exact ⟨[], m₂, [], ss', (inv O m₂).2.1 rfl h, rfl, .nil, (hsh' (List.prefix_refl _)).fewer s'.own.outer, s'.base.1,
        arrays s'.base⟩
  · obtain ⟨R', m₂, us, h, hm', _, vs', ss', ho, rfl, hv, hs'⟩ := h
    obtain ⟨us', h, hr⟩ := (inv _ m₂).2.2 h hv
    exact ⟨us', m₂, vs', ss', h, rfl, hr.fewer h6.copies ho, hs'.fewer ho, hm'.1, arrays hm'⟩
  · obtain ⟨e, m₂, h, hp⟩ := h
    exact ⟨e, m₂, (inv O m₂).1 h, hp⟩
  · trivial
  · trivial

/-- A call of a function with a basic body agrees, when the calls in it do. -/
theorem body_agrees (hw : p.impl.width = 64) {q : Eval.Program} (distinct : Distinct p)
    (globals : ∀ r ∈ p.globals, (load S.start.store { addr := r.2.1 }).isSome) {f : Nat} (ih : CallsAgree p q S f)
    {g : String} {fn : Func} {ks rs : List Kind} (h : BasicBody p q S g fn ks rs) :
    CallAgrees p q S (f + 1) g fn ks rs := by
  obtain ⟨body, ds, ts, sp, Γ, hds, h4, h5, h6, h7, h9, hps, hb⟩ := h
  intro ss vs ws m O hm hf hsh hv
  have hl := hv.length
  have hp := h9.length
  have start : Vars p O m (S.passed g).reverse ss.reverse p.globals :=
    .nil (fun r hr => load_isSome hm (globals r hr)) distinct hsh.reverse
  let b : Base p (S.within g).start := ⟨m, [], hm, none, by simp, [], by simp, by simp [Sigs.within],
    by simp [Sigs.within], by simp [Sigs.within], O, hf, O, O⟩
  have s : State p b O m [[], (S.passed g).reverse] ss.reverse [[], p.globals] :=
    ⟨by simpa using start, .function (c := []) (fun x k hx =>
        have ⟨_, _, _, _, _, _, _, _, _, _, ht⟩ := hsh.reverse.value hx
        ht.copies) .empty,
      ⟨.of_prefix (List.prefix_refl _), by simp [ArraysBut, b]⟩, by simp,
      .start b rfl (by simp [b]) (Nat.le_refl _) (by simpa using hsh.copies) (fun _ h => h)
        (globals_apart globals hf)⟩
  have hpr : ∀ x ∈ fn.params, (S.within g).start.shared.lookup x.1 = none := fun x hx => by
    rw [Sigs.within, lookup_reverse hsh.nodup]
    exact hps x hx
  obtain ⟨R, m₁, hbind, s⟩ := params_agree h9 hpr hv s
  obtain ⟨n, h⟩ := code_agrees (S := S.within g) hw ih hb s
  refine ⟨n + 1, ?_⟩
  have hls : ss.length = (S.passed g).length := by simpa using congrArg List.length hsh.names
  simp only [applyFunc, h4, List.length_map, List.length_append, hls, bne_iff_ne, ne_eq,
    show fn.params.length = vs.length by omega, not_true_eq_false, if_false, eval_block, zip_params hsh.names]
  simp only [evalCode, runCode] at h
  rcases hx : Eval.exec q f (((fn.params.map (·.1)).zip vs).reverse ++ ss.reverse) body with
    _ | ⟨E' | v | v | E' | E'⟩ <;> rw [hx] at h
  · trivial
  · trivial
  · obtain ⟨R', m₂, us, h, hm, _, vs', ss', ho, rfl, hv, hs'⟩ := h
    obtain rfl : ss' = [] := by simpa [Sigs.within] using hs'.names
    rw [List.map_nil, List.append_nil]
    obtain ⟨us', h, hr⟩ := (invoke_eq h5 hds h6 (by omega) hbind).2.2 h hv
    exact ⟨us', m₂, h, ⟨vs', rfl, hr.fewer h6.copies ho⟩, hm.1.prefix⟩
  · obtain ⟨e, m₂, h, hp⟩ := h
    exact ⟨e, m₂, (invoke_eq (O := O) h5 hds h6 (by omega) hbind).1 h, hp⟩
  · trivial
  · trivial

/-- Calls of the functions that return a new pointer agree, when calls with less fuel do. -/
theorem maker_calls (hw : p.impl.width = 64) {q : Eval.Program} (distinct : Distinct p)
    (globals : ∀ r ∈ p.globals, (load S.start.store { addr := r.2.1 }).isSome)
    (makers : ∀ g ks T fs, S.makers g = some (ks, T, fs) → BasicMaker p q S g ks T fs) {f : Nat}
    (ih : CallsAgree p q S f) : MakersAgree p q S (f + 1) := by
  intro g ks T fs hS
  obtain ⟨h1, h2, h3, fn, te, body, sp, Γ, hfn, hres, hte, h4, h5, h9, hps, hb⟩ := makers g ks T fs hS
  refine ⟨h1, h2, h3, fn, hfn, ?_⟩
  intro ss vs ws m O hm hf hsh hv
  have hl := hv.length
  have hp := h9.length
  have start : Vars p O m (S.passed g).reverse ss.reverse p.globals :=
    .nil (fun r hr => load_isSome hm (globals r hr)) distinct hsh.reverse
  let b : Base p (S.making g T fs).start := ⟨m, [], hm, none, by simp, [], by simp, by simp [Sigs.making],
    by simp [Sigs.making], by simp [Sigs.making], O, hf, O, O⟩
  have s : State p b O m [[], (S.passed g).reverse] ss.reverse [[], p.globals] :=
    ⟨by simpa using start, .function (c := []) (fun x k hx =>
        have ⟨_, _, _, _, _, _, _, _, _, _, ht⟩ := hsh.reverse.value hx
        ht.copies) .empty,
      ⟨.of_prefix (List.prefix_refl _), by simp [ArraysBut, b]⟩, by simp,
      .start b rfl (by simp [b]) (Nat.le_refl _) (by simpa using hsh.copies) (fun _ h => h)
        (globals_apart globals hf)⟩
  have hpr : ∀ x ∈ fn.params, (S.making g T fs).start.shared.lookup x.1 = none := fun x hx => by
    rw [Sigs.making, lookup_reverse hsh.nodup]
    exact hps x hx
  obtain ⟨R, m₁, hbind, s⟩ := params_agree h9 hpr hv s
  obtain ⟨n, h⟩ := code_agrees (S := S.making g T fs) hw ih hb s
  refine ⟨n + 1, ?_⟩
  have hls : ss.length = (S.passed g).length := by simpa using congrArg List.length hsh.names
  simp only [applyFunc, h4, List.length_map, List.length_append, hls, bne_iff_ne, ne_eq,
    show fn.params.length = vs.length by omega, not_true_eq_false, if_false, eval_block, zip_params hsh.names]
  simp only [evalCode, runCode] at h
  have hlen : ws.length = fn.params.length := by omega
  have hz : zero p (.ptr (.named T)) = some (.ptr none) := by
    unfold zero typeFuel
    rw [zeroAt]
    simp [under_ptr]
  have panics : ∀ {e m₂}, execList p n R fn.body m₁ = some (.error e, m₂) →
      invoke p (n + 1) fn ws false m = some (.error e, m₂) := fun h => by
    rw [invoke]
    simp [h5, hlen, bind_apply, hbind, hres, bindParams, hte, hz, declare, ofOption, h]
  have returns : ∀ {c R' m₂}, execList p n R fn.body m₁ =
      some (.ok (.ret [(.ptr (some { addr := c }), .ptr (.named T))], R'), m₂) →
      invoke p (n + 1) fn ws false m = some (.ok [(.ptr (some { addr := c }), .ptr (.named T))], m₂) := fun h => by
    rw [invoke]
    simp [h5, hlen, bind_apply, hbind, hres, bindParams, hte, hz, declare, ofOption, h, assignable, under_ptr]
  rcases hx : Eval.exec q f (((fn.params.map (·.1)).zip vs).reverse ++ ss.reverse) body with
    _ | ⟨E' | v | v | E' | E'⟩ <;> rw [hx] at h
  · trivial
  · trivial
  · obtain ⟨R', m₂, us, h, hm, _, vs', ss', ho, rfl, hv, hs'⟩ := h
    obtain ⟨rfl, _, c, hc, rfl⟩ := hs'
    cases hv with | cons hk hv hn =>
    cases hn
    obtain rfl : _ = Kind.point T fs .made := by simpa [Takes] using hk
    cases hv with | point _ hu hx hf _ =>
    exact ⟨_, m₂, returns h, ⟨c, _, hc, rfl, rfl, _, _, hu, hx, hf.any _⟩, hm.1.prefix⟩
  · obtain ⟨e, m₂, h, hp⟩ := h
    exact ⟨e, m₂, panics h, hp⟩
  · trivial
  · trivial

/-- Calls of the methods that change their receiver agree, when calls with less fuel do. -/
theorem lender_calls (hw : p.impl.width = 64) {q : Eval.Program} (distinct : Distinct p)
    (globals : ∀ r ∈ p.globals, (load S.start.store { addr := r.2.1 }).isSome)
    (lenders : ∀ T g fs ks rs, S.lenders T g = some (fs, ks, rs) → BasicLender p q S T g fs ks rs) {f : Nat}
    (ih : CallsAgree p q S f) : LendersAgree p q S (f + 1) := by
  intro T g fs ks rs hS
  obtain ⟨h1, h2, h2', fn, r, te, ps, body, last, ds, ts, sp, Γ, h3, hfp, hte, hr1, hr2, hds, h4, hlast, h5, h6,
    h9, hps, hb⟩ := lenders T g fs ks rs hS
  refine ⟨h1, h2, h2', h6.copies, fn, h3, ?_⟩
  generalize Eval.methodName T g = g at *
  intro ss us vs ws m O c hm hf hsh hO hc hv
  obtain ⟨xs, us', hu, hx, hfs⟩ := hc
  have hl := hv.length
  have hp := h9.length
  have start : Vars p O m (S.passed g).reverse ss.reverse p.globals :=
    .nil (fun r hr => load_isSome hm (globals r hr)) distinct hsh.reverse
  let b : Base p (S.lend g T fs).start := ⟨m, [], hm, some c, fun a h => Option.some.inj h ▸ (hf c hO).1, [], by simp,
    by simp [Sigs.lend], by simp [Sigs.lend], by simp [Sigs.lend], O, hf, O, O⟩
  have s : State p b O m [[], (S.passed g).reverse] ss.reverse [[], p.globals] :=
    ⟨by simpa using start, .function (c := []) (fun x k hx =>
        have ⟨_, _, _, _, _, _, _, _, _, _, ht⟩ := hsh.reverse.value hx
        ht.copies) .empty,
      ⟨.of_prefix (List.prefix_refl _), by simp [ArraysBut, b]⟩, by simp,
      .start b rfl (by simp [b]) (Nat.le_refl _) (by simpa using hsh.copies) (fun _ h => h)
        (globals_apart globals hf)⟩
  have hpr : ∀ x ∈ fn.params, (S.lend g T fs).start.shared.lookup x.1 = none := fun x hx => by
    rw [Sigs.lend, lookup_reverse hsh.nodup]
    exact hps x hx
  rw [hfp] at hpr
  obtain ⟨R₁, m₁, hd, s, _⟩ := s.declareAny (k := .point T fs .lent) hr1 ⟨hr2, hpr _ List.mem_cons_self⟩
    (.point (t := .ptr (.named T)) rfl hu hx hfs hO) ⟨rfl, rfl, _, hu, hfs.typed⟩ (by
      intro d hd
      obtain rfl : d = (c, .struct .lent) := by simpa [ownRef] using hd
      exact ⟨hO, rfl, nofun, by rw [owners_copies (by simpa using hsh.copies)]; simp⟩)
  obtain ⟨R, m₂, hbind, s⟩ := params_agree (S := S.lend g T fs) h9 (fun x hx => hpr x (List.mem_cons_of_mem _ hx))
    (hv.mono (.of_prefix (declare_prefix hd))) s
  have hbind : bindParams p [[], p.globals] (fn.params.zip
      (((.ptr (some { addr := c }), .ptr (.named T)) :: ws).map some)) m = some (.ok R, m₂) := by
    rw [hfp, List.map_cons, List.zip_cons_cons, bindParams]
    simp only [hte, show assignable p (.ptr (.named T)) (.ptr (some { addr := c }), .ptr (.named T)) =
      some (.ptr (some { addr := c })) by simp [assignable, under_ptr], ofOption, pure_bind]
    rw [bind_apply, hd]
    exact hbind
  obtain ⟨n, h⟩ := code_agrees (S := S.lend g T fs) hw ih hb s
  refine ⟨n + 1, ?_⟩
  have hls : ss.length = (S.passed g).length := by simpa using congrArg List.length hsh.names
  have hzip : (((S.passed g).map (·.1) ++ fn.params.map (·.1)).zip (ss.map (·.2) ++ .strct us :: vs)).reverse =
      ((ps.map (·.1)).zip vs).reverse ++ (r, .strct us) :: ss.reverse := by
    rw [zip_params hsh.names, hfp]
    simp
  have hlen : fn.params.length = vs.length + 1 := by rw [hfp]; simp; omega
  simp only [applyFunc, h4, List.length_map, List.length_append, hls, bne_iff_ne, ne_eq, List.length_cons,
    hlen, not_true_eq_false, if_false, eval_block, hzip, exec_append]
  simp only [evalCode, runCode] at h
  have inv := fun O' m₃ => invoke_eq (O := O') (m₂ := m₃) h5 hds h6 (by simp; omega) hbind (n := n)
  have same : ∀ {m₃}, b.In m₃ → ∀ a o, m[a]? = some o → a ≠ c → m₃[a]? = some o := fun h a o ha hn => by
    obtain ⟨o', h1, h2, _⟩ := h.1 a o ha
    rw [h1, h2 (by simpa [b] using hn)]
  rcases hx : Eval.exec q f (((ps.map (·.1)).zip vs).reverse ++ (r, .strct us) :: ss.reverse) body with
    _ | ⟨E' | v | v | E' | E'⟩ <;> rw [hx] at h
  · trivial
  · rcases hlast with ⟨_, rfl⟩ | ⟨rfl, ⟨s₁, s₂, rfl⟩, hΓ⟩
    · dsimp only
      rw [Eval.exec]
      trivial
    · obtain ⟨R', m₃, h, ⟨_, s'⟩, _⟩ := h
      obtain ⟨us₂, ws₂, ts₂, a, c', hE, _, _, _, hu', hc', hf', _, hm'⟩ := s'.pointed hΓ
      obtain rfl : c = c' := Option.some.inj hm'
      have hss : Eval.evalIdents q E' [r] = some (.ok (([(r, .strct us₂)] : Eval.Env).map (·.2))) := by
        simp [Eval.evalIdents, Eval.evalIdent, hE, Core.Res.andThen]
      have hret := eval_ret_state q f s₁ s₂ (by simp) hss []
      rw [Eval.evalList, List.nil_append] at hret
      dsimp only
      rw [Eval.exec, show [Expr.ident s₂ r] = [r].map (.ident s₂) from rfl, hret]
      exact ⟨[], m₃, [], us₂, (inv O m₃).2.1 rfl h, rfl, .nil, ⟨ws₂, ts₂, hu', hc', hf'.any _⟩,
        s'.base.1.length_le, same s'.base⟩
  · obtain ⟨R', m₃, us₁, h, hm', _, vs', ss', ho, rfl, hv, hs'⟩ := h
    obtain ⟨us₂, h, hr⟩ := (inv _ m₃).2.2 h hv
    obtain ⟨c', x, us₃, hc', rfl, ws₃, ts₃, hu', hx', hf'⟩ := hs'
    obtain rfl : c = c' := Option.some.inj hc'
    exact ⟨us₂, m₃, vs', us₃, h, rfl, hr.fewer h6.copies ho, ⟨ws₃, ts₃, hu', hx', hf'.any _⟩, hm'.1.length_le, same hm'⟩
  · obtain ⟨e, m₃, h, hp⟩ := h
    exact ⟨e, m₃, (inv O m₃).1 h, hp⟩
  · trivial
  · trivial

/-- Calls of the methods that only read the struct behind their receiver agree, when calls with
less fuel do. -/
theorem reader_calls (hw : p.impl.width = 64) {q : Eval.Program} (distinct : Distinct p)
    (globals : ∀ r ∈ p.globals, (load S.start.store { addr := r.2.1 }).isSome)
    (readers : ∀ T g fs ks rs, S.readers T g = some (fs, ks, rs) → BasicReader p q S T g fs ks rs) {f : Nat}
    (ih : CallsAgree p q S f) : ReadersAgree p q S (f + 1) := by
  intro T g fs ks rs hS
  obtain ⟨h1, h2, h2', fn, r, te, ps, body, ds, ts, sp, Γ, h3, hfp, hte, hr1, hr2, hds, h4, h5, h6,
    h9, hps, hb⟩ := readers T g fs ks rs hS
  refine ⟨h1, h2, h2', h6.copies, fn, h3, ?_⟩
  generalize Eval.methodName T g = g at *
  intro ss us vs ws m O c hm hf hsh hO hc hv
  obtain ⟨xs, us', hu, hx, hfs⟩ := hc
  have hl := hv.length
  have hp := h9.length
  have start : Vars p O m (S.passed g).reverse ss.reverse p.globals :=
    .nil (fun r hr => load_isSome hm (globals r hr)) distinct hsh.reverse
  let b : Base p (S.within g).start := ⟨m, [], hm, none, by simp, [], by simp,
    by simp [Sigs.within], by simp [Sigs.within], by simp [Sigs.within], O, hf, O, O⟩
  have s : State p b O m [[], (S.passed g).reverse] ss.reverse [[], p.globals] :=
    ⟨by simpa using start, .function (c := []) (fun x k hx =>
        have ⟨_, _, _, _, _, _, _, _, _, _, ht⟩ := hsh.reverse.value hx
        ht.copies) .empty,
      ⟨.of_prefix (List.prefix_refl _), by simp [ArraysBut, b]⟩, by simp,
      .start b rfl (by simp [b]) (Nat.le_refl _) (by simpa using hsh.copies) (fun _ h => h)
        (globals_apart globals hf)⟩
  have hpr : ∀ x ∈ fn.params, (S.within g).start.shared.lookup x.1 = none := fun x hx => by
    rw [Sigs.within, lookup_reverse hsh.nodup]
    exact hps x hx
  rw [hfp] at hpr
  obtain ⟨R₁, m₁, hd, s, _⟩ := s.declareAny (k := .point T fs .read) hr1 ⟨hr2, hpr _ List.mem_cons_self⟩
    (.point (t := .ptr (.named T)) rfl hu hx hfs hO) ⟨rfl, rfl, _, hu, hfs.typed⟩ (by
      intro d hd
      obtain rfl : d = (c, .struct .read) := by simpa [ownRef] using hd
      exact ⟨hO, trivial, nofun, by rw [owners_copies (by simpa using hsh.copies)]; simp⟩)
  obtain ⟨R, m₂, hbind, s⟩ := params_agree (S := S.within g) h9 (fun x hx => hpr x (List.mem_cons_of_mem _ hx))
    (hv.mono (.of_prefix (declare_prefix hd))) s
  have hbind : bindParams p [[], p.globals] (fn.params.zip
      (((.ptr (some { addr := c }), .ptr (.named T)) :: ws).map some)) m = some (.ok R, m₂) := by
    rw [hfp, List.map_cons, List.zip_cons_cons, bindParams]
    simp only [hte, show assignable p (.ptr (.named T)) (.ptr (some { addr := c }), .ptr (.named T)) =
      some (.ptr (some { addr := c })) by simp [assignable, under_ptr], ofOption, pure_bind]
    rw [bind_apply, hd]
    exact hbind
  obtain ⟨n, h⟩ := code_agrees (S := S.within g) hw ih hb s
  refine ⟨n + 1, ?_⟩
  have hls : ss.length = (S.passed g).length := by simpa using congrArg List.length hsh.names
  have hzip : (((S.passed g).map (·.1) ++ fn.params.map (·.1)).zip (ss.map (·.2) ++ .strct us :: vs)).reverse =
      ((ps.map (·.1)).zip vs).reverse ++ (r, .strct us) :: ss.reverse := by
    rw [zip_params hsh.names, hfp]
    simp
  have hlen : fn.params.length = vs.length + 1 := by rw [hfp]; simp; omega
  simp only [applyReader, h4, List.length_map, List.length_append, hls, bne_iff_ne, ne_eq, List.length_cons,
    hlen, not_true_eq_false, if_false, eval_block, hzip]
  simp only [evalCode, runCode] at h
  have inv := fun O' m₃ => invoke_eq (O := O') (m₂ := m₃) h5 hds h6 (by simp; omega) hbind (n := n)
  rcases hx : Eval.exec q f (((ps.map (·.1)).zip vs).reverse ++ (r, .strct us) :: ss.reverse) body with
    _ | ⟨E' | v | v | E' | E'⟩ <;> rw [hx] at h
  · trivial
  · obtain ⟨R', m₃, h, ⟨_, s'⟩, _⟩ := h
    cases rs with
    | nil => exact ⟨[], m₃, (inv O m₃).2.1 rfl h, ⟨[], rfl, .nil⟩, s'.base.1.prefix⟩
    | cons => trivial
  · obtain ⟨R', m₃, us₁, h, hm', _, vs', ss', ho, rfl, hv, hs'⟩ := h
    obtain rfl : ss' = [] := by simpa [Sigs.within] using ((Base.given ⟨rfl, rfl⟩).mp hs').names
    rw [List.map_nil, List.append_nil]
    obtain ⟨us₂, h, hr⟩ := (inv _ m₃).2.2 h hv
    exact ⟨us₂, m₃, h, ⟨vs', rfl, hr.fewer h6.copies ho⟩, hm'.1.prefix⟩
  · obtain ⟨e, m₃, h, hp⟩ := h
    exact ⟨e, m₃, (inv O m₃).1 h, hp⟩
  · trivial
  · trivial

/-- Calls of basic functions and methods agree, in each store that has what the package has
after it started, up to the values of the variables that code changes. The functions
of `S.writers` change these variables, and those of `S.funcs` do not. -/
theorem calls_agree (hw : p.impl.width = 64) {q : Eval.Program} (arrays : S.start.NoArray)
    (distinct : Distinct p)
    (globals : ∀ r ∈ p.globals, (load S.start.store { addr := r.2.1 }).isSome)
    (names : ∀ x k, S.names x = some k → x ≠ "_" ∧ BasicName p q S.start x k)
    (ints : ∀ x i, S.ints x = some i → S.names x = some .const ∧ Eval.global q x = some (.int i))
    (structs : StructsAgree p q S) (len : LenAgrees p q S) (imports : ImportsAgree p q S)
    (slices : SlicesAgree p q S) (converts : ConvertsAgree p q S)
    (funcs : ∀ g ks rs, S.funcs g = some (ks, rs) → BasicFunc p q S g ks rs)
    (methods : ∀ T g ks rs, S.methods T g = some (ks, rs) → BasicMethod p q S T g ks rs)
    (valid : ∀ a ∈ S.start.changes, a < S.start.store.length)
    (state : ∀ x r, (S.state.lookup x).isSome → p.globals.lookup x = some r → r.1 ∈ S.start.changes)
    (writers : ∀ g ks rs, S.writers g = some (ks, rs) → BasicWriter p q S g ks rs)
    (lenders : ∀ T g fs ks rs, S.lenders T g = some (fs, ks, rs) → BasicLender p q S T g fs ks rs)
    (readers : ∀ T g fs ks rs, S.readers T g = some (fs, ks, rs) → BasicReader p q S T g fs ks rs)
    (makers : ∀ g ks T fs, S.makers g = some (ks, T, fs) → BasicMaker p q S g ks T fs) :
    ∀ f, CallsAgree p q S f := by
  intro f
  have names := names_agree arrays names ints
  induction f with
  | zero =>
    refine ⟨names, structs, len, imports, slices, fun g ks k hS => ?_, ⟨fun T g ks k hS => ?_, fun T g fs ks rs hS => ?_, fun T g fs ks rs hS => ?_,
        fun g ks T fs hS => ?_⟩, converts, fun g ks k hS => ?_⟩
    · obtain ⟨h1, h2, h2', _, fn, _, _, _, _, _, _, h3, _⟩ := writers g ks k hS
      exact ⟨h1, h2, h2', fn, h3, fun _ _ _ _ _ _ _ _ _ => ⟨0, trivial⟩⟩
    · obtain ⟨h1, h2, h2', fn, h3, _⟩ := methods T g ks k hS
      exact ⟨h1, h2, h2', fn, h3, fun _ _ _ _ _ _ _ _ _ => ⟨0, trivial⟩⟩
    · obtain ⟨h1, h2, h2', fn, _, _, _, _, _, _, _, _, _, h3, _, _, _, _, _, _, _, _, h6, _⟩ := lenders T g fs ks rs hS
      exact ⟨h1, h2, h2', h6.copies, fn, h3, fun _ _ _ _ _ _ _ _ _ _ _ _ _ => ⟨0, trivial⟩⟩
    · obtain ⟨h1, h2, h2', fn, _, _, _, _, _, _, _, _, h3, _, _, _, _, _, _, _, h6, _⟩ := readers T g fs ks rs hS
      exact ⟨h1, h2, h2', h6.copies, fn, h3, fun _ _ _ _ _ _ _ _ _ _ _ _ _ => ⟨0, trivial⟩⟩
    · obtain ⟨h1, h2, h3, fn, _, _, _, _, hfn, _⟩ := makers g ks T fs hS
      exact ⟨h1, h2, h3, fn, hfn, fun _ _ _ _ _ _ _ _ _ => ⟨0, trivial⟩⟩
    obtain ⟨h1, h2, h2', h2'', fn, h3, _⟩ := funcs g ks k hS
    exact ⟨h1, h2, h2', h2'', fn, h3, fun _ _ _ _ _ _ _ _ _ => ⟨0, trivial⟩⟩
  | succ f ih =>
    refine ⟨names, structs, len, imports, slices,
      writer_calls hw distinct globals valid state writers ih, ⟨fun T g ks k hS => ?_, lender_calls hw distinct globals lenders ih,
        reader_calls hw distinct globals readers ih, maker_calls hw distinct globals makers ih⟩, converts, fun g ks k hS => ?_⟩
    · obtain ⟨h1, h2, h2', fn, h3, hb⟩ := methods T g ks k hS
      exact ⟨h1, h2, h2', fn, h3, body_agrees hw distinct globals ih hb⟩
    · obtain ⟨h1, h2, h2', h2'', fn, h3, hb⟩ := funcs g ks k hS
      exact ⟨h1, h2, h2', h2'', fn, h3, body_agrees hw distinct globals ih hb⟩

/-! ### The start of the package -/

/-- The step `y` gives a package that differs from `p` only in its variables. -/
def SetsGlobals (p : Program) (y : M Program) : Prop :=
  ∀ m p' m', y m = some (.ok p', m') → ∃ gs, p' = { p with globals := gs }

theorem SetsGlobals.pure (p : Program) : SetsGlobals p (Pure.pure p) := by
  intro m p' m' h
  simp only [pure_apply, Option.some.injEq, Prod.mk.injEq, Except.ok.injEq] at h
  exact ⟨p.globals, h.1.symm⟩

theorem SetsGlobals.bind {α : Type} {x : M α} {f : α → M Program} (h : ∀ a, SetsGlobals p (f a)) :
    SetsGlobals p (x >>= f) := by
  intro m p' m' hx
  rw [bind_apply] at hx
  split at hx
  · cases hx
  · cases hx
  · exact h _ _ _ _ hx

theorem SetsGlobals.trans {x : M Program} {f : Program → M Program} (hx : SetsGlobals p x)
    (h : ∀ p, SetsGlobals p (f p)) : SetsGlobals p (x >>= f) := by
  intro m p' m' hb
  rw [bind_apply] at hb
  split at hb
  · cases hb
  · cases hb
  · next q m₁ e =>
    obtain ⟨gs, rfl⟩ := hx _ _ _ e
    obtain ⟨gs', rfl⟩ := h _ _ _ _ hb
    exact ⟨gs', rfl⟩

theorem SetsGlobals.foldlM {α : Type} {f : Program → α → M Program}
    (h : ∀ p a, SetsGlobals p (f p a)) : ∀ (as : List α) (p : Program),
      SetsGlobals p (as.foldlM f p)
  | [], p => .pure p
  | a :: as, p => by
    rw [List.foldlM_cons]
    exact (h p a).trans fun p => foldlM h as p

theorem start_bind (p : Program) (x : String) (t : Ty) (w : Memory.Val) :
    SetsGlobals p (start.bind p x t w) := by
  unfold start.bind
  refine .bind fun env => ?_
  split
  · next gs =>
    intro m p' m' h
    simp only [pure_apply, Option.some.injEq, Prod.mk.injEq, Except.ok.injEq] at h
    exact ⟨gs, h.1.symm⟩
  · intro m p' m' h
    cases h

/-- The start of a package changes only its variables. -/
theorem start_globals (p : Program) (n : Nat) : SetsGlobals p (start p n) := by
  unfold start
  apply SetsGlobals.trans
  · apply SetsGlobals.foldlM
    intro p v
    apply SetsGlobals.bind
    intro t
    apply SetsGlobals.bind
    intro z
    apply SetsGlobals.foldlM
    intro p x
    exact start_bind p x t z
  intro p
  apply SetsGlobals.bind
  intro vs
  apply SetsGlobals.trans
  · apply SetsGlobals.foldlM
    intro p v
    apply SetsGlobals.bind
    intro ws
    dsimp only
    split
    · apply SetsGlobals.bind
      intro _
      apply SetsGlobals.foldlM
      intro p r
      apply SetsGlobals.bind
      intro t
      apply SetsGlobals.bind
      intro w
      exact start_bind p r.1 t w
    · try apply SetsGlobals.bind
      try intro _
      apply SetsGlobals.foldlM
      intro p r
      apply SetsGlobals.bind
      intro t
      apply SetsGlobals.bind
      intro w
      exact start_bind p r.1 t w
  intro p
  apply SetsGlobals.bind
  intro _
  exact .pure p

/-- A run of `g` starts the package `p₀`, which gives `p`, and then calls `g`. -/
theorem run_invoke {p₀ : Program} {n₀ n : Nat} {m₀ : Store} (hs : start p₀ n₀ [] = some (.ok p, m₀))
    {g : String} {fn : Func} (hfn : p.funcs.lookup g = some fn) (hd : fn.variadic = false)
    {ws : List TVal} {r : Except Panic (List TVal) × Store}
    (hr : invoke p n fn ws false m₀ = some r) : run p₀ (max n₀ n) g ws = some r := by
  have hlook : p₀.funcs.lookup g = some fn := by
    obtain ⟨gs, rfl⟩ := start_globals p₀ n₀ _ _ _ hs
    exact hfn
  have h1 := Le.of_succ (start_succ p₀) (Nat.le_max_left n₀ n) _ _ hs
  have h2 := Le.of_succ (fun n => (grows p n).invoke fn ws false) (Nat.le_max_right n₀ n) _ _ hr
  simp only [run, hlook, Option.bind_eq_bind, Option.bind_some, hd]
  show (start p₀ (max n₀ n) >>= fun p => invoke p (max n₀ n) fn ws false) [] = some r
  rw [bind_apply, h1]
  exact h2

/-- A run from the source agrees too: `p₀` is the package before it starts, and
`p` and `S.start` are the package and the store after that. `ss` has the first
values of the variables that code changes. -/
theorem run_agrees {q : Eval.Program} (calls : ∀ f, CallsAgree p q S f) {p₀ : Program} {n₀ : Nat}
    (hs : start p₀ n₀ [] = some (.ok p, S.start.store)) {g : String} {ks rs : List Kind}
    (hS : S.funcs g = some (ks, rs)) (hb : BasicFunc p q S g ks rs) {ss : Eval.Env}
    (hsh : Shared p (fun _ => False) S.start.store (S.passed g) ss) {vs : List Eval.Val}
    {ws : List TVal} (hv : Vals p (fun _ => False) S.start.store ks vs ws) (f : Nat) :
    ∃ n, match applyFunc q f g (ss.map (·.2) ++ vs) with
      | some (.ok v) => ∃ us m, run p₀ n g ws = some (.ok us, m) ∧ Returns p (fun _ => False) rs m v us
      | some (.error v) => ∃ e m, run p₀ n g ws = some (.error e, m) ∧ v = .panic e
      | none => True := by
  obtain ⟨_, _, _, _, fn, hfn, hcall⟩ := (calls f).2.2.2.2.2.2.2.2 g ks rs hS
  obtain ⟨_, _, _, _, fn', hfn', _, _, _, _, _, _, _, hd, _⟩ := hb
  obtain rfl : fn = fn' := Option.some.inj (hfn.symm.trans hfn')
  obtain ⟨n, h⟩ := hcall ss vs ws S.start.store (fun _ => False) (.of_prefix (List.prefix_refl _)) (fun _ h => h.elim)
    hsh hv
  refine ⟨max n₀ n, ?_⟩
  rcases hx : applyFunc q f g (ss.map (·.2) ++ vs) with _ | e | v <;> rw [hx] at h
  · trivial
  · obtain ⟨e, m, h, hp⟩ := h
    exact ⟨e, m, run_invoke hs hfn hd h, hp⟩
  · obtain ⟨us, m, h, hr, _⟩ := h
    exact ⟨us, m, run_invoke hs hfn hd h, hr⟩

/-- `run_agrees` for a function that assigns variables of the package. Both also end
with the same values in these variables. -/
theorem run_writer_agrees {q : Eval.Program} (calls : ∀ f, CallsAgree p q S f) {p₀ : Program} {n₀ : Nat}
    (hs : start p₀ n₀ [] = some (.ok p, S.start.store)) {g : String} {ks rs : List Kind}
    (hS : S.writers g = some (ks, rs)) (hb : BasicWriter p q S g ks rs) {ss : Eval.Env}
    (hsh : Shared p (fun _ => False) S.start.store S.state ss) {vs : List Eval.Val}
    {ws : List TVal} (hv : Vals p (fun _ => False) S.start.store ks vs ws) (f : Nat) :
    ∃ n, match applyFunc q f g (ss.map (·.2) ++ vs) with
      | some (.ok v) => ∃ us m vs ss, run p₀ n g ws = some (.ok us, m) ∧
          v = Eval.tupleVal (vs ++ ss.map (·.2)) ∧ Results p (fun _ => False) m rs vs us ∧ Shared p (fun _ => False) m S.state ss
      | some (.error v) => ∃ e m, run p₀ n g ws = some (.error e, m) ∧ v = .panic e
      | none => True := by
  obtain ⟨_, _, _, fn, hfn, hcall⟩ := (calls f).2.2.2.2.2.1 g ks rs hS
  obtain ⟨_, _, _, _, fn', _, _, _, _, _, _, hfn', _, _, _, hd, _⟩ := hb
  obtain rfl : fn = fn' := Option.some.inj (hfn.symm.trans hfn')
  obtain ⟨n, h⟩ := hcall ss vs ws S.start.store (fun _ => False) (.of_prefix (List.prefix_refl _)) (fun _ h => h.elim)
    hsh hv
  refine ⟨max n₀ n, ?_⟩
  rcases hx : applyFunc q f g (ss.map (·.2) ++ vs) with _ | e | v <;> rw [hx] at h
  · trivial
  · obtain ⟨e, m, h, hp⟩ := h
    exact ⟨e, m, run_invoke hs hfn hd h, hp⟩
  · obtain ⟨us, m, vs', ss', h, hv', hr, hs', _⟩ := h
    exact ⟨us, m, vs', ss', run_invoke hs hfn hd h, hv', hr, hs'⟩

end tolean.Go.Run
