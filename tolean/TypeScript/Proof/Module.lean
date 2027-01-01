import tolean.TypeScript.Proof.Stmt
import tolean.TypeScript.Proof.ConstantInit
import tolean.TypeScript.Proof.FnValue

/-!
The translator is sound: a translated program computes only what the
TypeScript program computes.

`program_sound` states it for a program of several files, and
`translate_sound` for one file. When the translator translates every file of
a program, each file after the files it imports from, and a function of the
Tolean IR gives a value for some arguments in the IR's evaluator, then the
interpreter gives the same value for the same call of the program. The
theorem holds for every model of numbers, every argument list and every fuel.

Three facts make it work.

- A call in the output names its function by its file and its name, and the
  interpreter resolves a call to the same pair. `module_resolves` shows that
  each function the translator lets a call name is the one the interpreter
  calls: the file's own function, or the exported function of the file it is
  imported from. It needs the interfaces of the earlier files to be
  `Faithful`: they offer only functions that those files export.
- The functions of the output are the translations of the program's
  functions, in the same order and under the same keys, so a lookup by key
  finds the matching pair.
- `calls_agree` discharges the hypothesis `CallsAgree` of the expression and
  statement proofs by induction on the fuel. A call with fuel `f + 1` runs
  the body with fuel `f`, so the statement theorem for the body needs only
  the calls with fuel `f`.

The theorem is about the Tolean IR. The printer link is trusted: that the
printed Lean computes what the IR's evaluator gives. A certificate proves
the link for its file, with `Proof/Link.lean`.
-/
namespace tolean.TypeScript.Proof

open tolean.TypeScript tolean.TypeScript.Syntax tolean.TypeScript.Translate
open tolean.TypeScript.Eval (Val Outcome)

/-! ### What a declaration does to the state -/

/-- The translator's lexical-range check sees the same module bindings as
the interpreter's name resolution. -/
theorem ConstantNames.bound {m : Eval.Scope} {env : Translate.Env}
    (h : ConstantNames m env) (name : String) :
    (Eval.resolveConstant m name).isSome = env.constants.any (·.name == name) := by
  rw [h.lookup, Option.isSome_map, List.isSome_find?]

theorem ConstantNames.moduleTDZ {m : Eval.Scope} {env : Translate.Env} {body : Stmt}
    (h : ConstantNames m env)
    (hsafe : Eval.moduleTDZ (fun name => env.constants.any (·.name == name)) body = false) :
    Eval.moduleTDZ (fun name => (Eval.resolveConstant m name).isSome) body = false := by
  simpa only [h.bound] using hsafe

section State

variable {α : Type}
variable {guards : List (String × Eval.GuardTest)}

@[simp] theorem set_ok {c s s' : Ctx} {u : PUnit} : (set c : TM PUnit) s = .ok u s' ↔ s' = c := by
  simp [set, MonadStateOf.set, EStateM.set]
  exact eq_comm

theorem isolated_ok {x : TM α} {s s' : Ctx} {a : α} (h : isolated x s = .ok a s') :
    s' = s ∧ ∃ s₁, x s = .ok a s₁ := by
  simp only [isolated, bind_ok, get_ok, set_ok, pure_ok] at h
  obtain ⟨c, s₁, ⟨rfl, rfl⟩, r, s₂, hx, u, s₃, rfl, rfl, rfl⟩ := h
  exact ⟨rfl, s₂, hx⟩

/-- Preparing an annotation changes only the anonymous-structure registry. -/
theorem prepareInline_ok {decl : Decl} {s s' : Ctx} {u : Unit}
    (h : prepareInline decl s = .ok u s') :
    ∃ shapes, s' = { s with inlineStructs := shapes } := by
  simp only [prepareInline, bind_ok] at h
  obtain ⟨shapes, c, hcollect, hpublish⟩ := h
  obtain ⟨rfl, -⟩ := isolated_ok hcollect
  simp only [modify_ok] at hpublish
  exact ⟨shapes, hpublish⟩

/-- The early constructor-annotation pass also leaves runtime bindings and
the source declarations alone. -/
theorem prepareInlineErrors_ok (decls : List Decl) {s s' : Ctx}
    (h : (decls.forM fun decl =>
      if decl matches .errorClass _ _ _ _ then prepareInline decl else pure ()) s = .ok () s') :
    ∃ shapes, s' = { s with inlineStructs := shapes } := by
  induction decls generalizing s s' with
  | nil =>
    simp only [List.forM, pure_ok] at h
    obtain ⟨-, rfl⟩ := h
    exact ⟨s.inlineStructs, rfl⟩
  | cons decl decls ih =>
    simp only [List.forM, bind_ok] at h
    obtain ⟨u, c, hfirst, hrest⟩ := h
    have hc : ∃ shapes, c = { s with inlineStructs := shapes } := by
      cases decl <;> simp only [↓reduceIte] at hfirst
      all_goals first
        | exact prepareInline_ok hfirst
        | obtain ⟨-, rfl⟩ := pure_ok.mp hfirst
          exact ⟨s.inlineStructs, rfl⟩
    obtain ⟨shapes, rfl⟩ := hc
    obtain ⟨more, rfl⟩ := ih hrest
    exact ⟨more, rfl⟩

theorem declareTopLevel_ok {sp : Span} {name : String} {s s' : Ctx} {u : Unit}
    (h : declareTopLevel sp name s = .ok u s') : s' = s ∧ ∀ f ∈ s.functions, f.name ≠ name := by
  simp only [declareTopLevel, bind_ok, get_ok, ite_state] at h
  obtain ⟨c, s₁, ⟨rfl, rfl⟩, h⟩ := h
  split at h
  · simp at h
  · rename_i hn
    simp only [pure_bind, ite_state] at h
    split at h
    · simp at h
    · simp only [pure_ok] at h
      refine ⟨h.2.symm, fun f hf heq => hn ?_⟩
      simp only [Ctx.taken, Bool.or_eq_true, List.any_eq_true, beq_iff_eq]
      exact Or.inl (Or.inl (Or.inl (Or.inr ⟨f, hf, heq⟩)))

/-- A name that the file declares at its top is one that it has not declared. -/
theorem declareTopLevel_fresh {sp : Span} {name : String} {s s' : Ctx} {u : Unit}
    (h : declareTopLevel sp name s = .ok u s') : s.taken name = false := by
  simp only [declareTopLevel, bind_ok, get_ok, ite_state] at h
  obtain ⟨c, s₁, ⟨rfl, rfl⟩, h⟩ := h
  split at h
  · simp at h
  · rename_i hn
    simp only [Bool.or_eq_true, not_or] at hn
    exact Bool.eq_false_iff.mpr hn.1.1

/-- A name that the file declares at its top is not an error class's. -/
theorem declareTopLevel_classes {sp : Span} {name : String} {s s' : Ctx} {u : Unit}
    (h : declareTopLevel sp name s = .ok u s') : ∀ c ∈ s.errorClasses, c.name ≠ name := by
  simp only [declareTopLevel, bind_ok, get_ok, ite_state] at h
  obtain ⟨c, s₁, ⟨rfl, rfl⟩, h⟩ := h
  split at h
  · simp at h
  · rename_i hn
    simp only [Bool.or_eq_true, not_or, List.any_eq_true, beq_iff_eq, not_exists, not_and] at hn
    exact hn.2

/-- Declaring an imported name keeps the state, and the name was not declared
before. A constant that the first pass added under that name does not count. -/
theorem declareImported_ok {iface : ModuleExports} {n : ImportName} {s s' : Ctx} {u : Unit}
    (h : declareImported iface n s = .ok u s') :
    s' = s ∧ s.taken n.binding = false ∧ ∀ f ∈ s.functions, f.name ≠ n.binding := by
  unfold declareImported at h
  simp only [bind_ok, get_ok] at h
  obtain ⟨c, s₁, ⟨rfl, rfl⟩, h⟩ := h
  simp only [ite_state] at h
  split at h <;> split at h <;>
    first
    | exact ⟨(declareTopLevel_ok h).1, declareTopLevel_fresh h, (declareTopLevel_ok h).2⟩
    | (obtain ⟨rfl, s₂, hx⟩ := isolated_ok h
       simp only [bind_ok, modify_ok] at hx
       obtain ⟨_, _, rfl, hx⟩ := hx
       have h1 := declareTopLevel_fresh hx
       have h2 := (declareTopLevel_ok hx).2
       exact ⟨rfl, h1, h2⟩)

/-- Importing a constant adds at most the constant, and records its name. -/
theorem importConstant_ok {n : ImportName} {k₀ : ConstantInfo} {s s' : Ctx} {u : Unit}
    (h : importConstant n k₀ s = .ok u s') :
    ∃ ks, s' =
      { s with constants := s.constants ++ ks, importedConstants := s.importedConstants ++ [n.binding] } := by
  unfold importConstant at h
  rw [modify_ok] at h
  subst h
  split
  · exact ⟨[], by simp⟩
  · exact ⟨_, rfl⟩

/-- A name that the file declares at its top is not a global's. -/
theorem declareTopLevel_global {sp : Span} {name : String} {s s' : Ctx} {u : Unit}
    (h : declareTopLevel sp name s = .ok u s') : isGlobalName name = false := by
  simp only [declareTopLevel, bind_ok, get_ok, ite_state] at h
  obtain ⟨c, s₁, ⟨rfl, rfl⟩, h⟩ := h
  split at h
  · simp at h
  · simp only [pure_bind, ite_state] at h
    split at h
    · simp at h
    · rename_i hg
      exact (Bool.or_eq_false_iff.mp (Bool.eq_false_iff.mpr hg)).1

end State

/-- The functions that a declaration adds, each with the name that it binds
and a reference: a function adds itself, and an import adds each name that it
imports as a value, with the name that the file it names exports it as. -/
def declRefs (file : String) : Decl → List (String × DeclRef)
  | .function _ _ name _ _ _ _ => [(name, ⟨file, name⟩)]
  | .import _ names source =>
    match Eval.resolvePath file source with
    | some target => (names.filter (!·.typeOnly)).map fun n => (n.binding, ⟨target, n.name⟩)
    | none => []
  | _ => []

/-- The names that a declaration binds in its module: the name that it
declares, or each name that an import names. -/
def boundNames : Decl → List String
  | .function _ _ name _ _ _ _ | .interface _ _ name _ _ | .typeAlias _ _ name _ _ | .enum _ _ name _ => [name]
  | .import _ names _ => names.map (·.binding)
  | _ => []

/-- A declaration that binds a name to an enum, or to what an import names,
binds that name. -/
theorem enumBinding_bound {P : Eval.Program} {file x : String} {d : Decl}
    (h : (Eval.enumBinding P file x d).isSome) : x ∈ boundNames d := by
  cases d with
  | enum sp ex n ms =>
    simp only [Eval.enumBinding] at h
    split at h
    · rename_i hn; simp only [beq_iff_eq] at hn; simp [boundNames, hn]
    · simp at h
  | «import» sp names source =>
    simp only [Eval.enumBinding, Option.isSome_map] at h
    obtain ⟨n, hfind⟩ := Option.isSome_iff_exists.mp h
    have hn := List.mem_of_find?_eq_some hfind
    have hx := List.find?_some hfind
    simp only [Bool.and_eq_true, beq_iff_eq] at hx
    simp only [boundNames, List.mem_map]
    exact ⟨n, hn, hx.2⟩
  | _ => simp [Eval.enumBinding] at h

/-- Two declarations of a module that bind one name are one declaration, when
the module binds each name once. -/
theorem bound_unique {ds : List Decl} (h : (ds.flatMap boundNames).Nodup) {a b : Decl} (ha : a ∈ ds)
    (hb : b ∈ ds) {x : String} (hxa : x ∈ boundNames a) (hxb : x ∈ boundNames b) : a = b := by
  induction ds with
  | nil => simp at ha
  | cons d ds ih =>
    simp only [List.flatMap_cons, List.nodup_append] at h
    obtain ⟨_, h2, h3⟩ := h
    rcases List.mem_cons.mp ha with ha₁ | ha₁ <;> rcases List.mem_cons.mp hb with hb₁ | hb₁
    · rw [ha₁, hb₁]
    · subst ha₁; exact absurd rfl (h3 _ hxa _ (List.mem_flatMap.mpr ⟨b, hb₁, hxb⟩))
    · subst hb₁; exact absurd rfl (h3 _ hxb _ (List.mem_flatMap.mpr ⟨a, ha₁, hxa⟩))
    · exact ih h2 ha₁ hb₁

/-- Each function that an interface offers comes from one of the files of the
interfaces: the file itself, or a file before it that it re-exports from. -/
def IfacesKnown (ifaces : List (String × ModuleExports)) : Prop :=
  ∀ t i, ifaces.lookup t = some i → ∀ g ∈ i.functions, g.file ∈ ifaces.map (·.1)

theorem params_fold {α : Type}
    {g : Env × List (String × α) × List Ty → Param → TM (Env × List (String × α) × List Ty)}
    (hstep : ∀ env lp ts p ctx r ctx', g (env, lp, ts) p ctx = .ok r ctx' →
      (∀ x, r.1.has x = (env.has x || x == p.name)) ∧ globals r.1 = globals env ∧
        ∃ t, r.2.1 = lp ++ [(p.name, t)]) :
    ∀ (ps : List Param) (env : Env) lp ts ctx r ctx', ps.foldlM g (env, lp, ts) ctx = .ok r ctx' →
      (∀ x, r.1.has x = (env.has x || decide (x ∈ ps.map (·.name)))) ∧ globals r.1 = globals env ∧
        r.2.1.map (·.1) = lp.map (·.1) ++ ps.map (·.name) := by
  intro ps
  induction ps with
  | nil =>
    intro env lp ts ctx r ctx' h
    simp [List.foldlM_nil] at h
    obtain ⟨rfl, -⟩ := h
    simp
  | cons p ps ih =>
    intro env lp ts ctx r ctx' h
    simp only [List.foldlM_cons, bind_ok] at h
    obtain ⟨⟨env₁, lp₁, ts₁⟩, s₁, h₁, h⟩ := h
    obtain ⟨hhas, hfns, t, hlp⟩ := hstep _ _ _ _ _ _ _ h₁
    simp only at hhas hfns hlp
    subst hlp
    obtain ⟨hhas', hfns', hlp'⟩ := ih _ _ _ _ _ _ h
    refine ⟨fun x => ?_, hfns'.trans hfns, by simp [hlp']⟩
    rw [hhas', hhas]
    by_cases hx : x = p.name
    · subst hx; simp
    · have : (x == p.name) = false := by simpa using hx
      simp [this, hx]

theorem params_fold_nodup {α : Type}
    {g : Env × List (String × α) × List Ty → Param → TM (Env × List (String × α) × List Ty)}
    (hstep : ∀ env lp ts p ctx r ctx', g (env, lp, ts) p ctx = .ok r ctx' →
      env.has p.name = false ∧ ∀ x, r.1.has x = (env.has x || x == p.name)) :
    ∀ (ps : List Param) (env : Env) lp ts ctx r ctx',
      ps.foldlM g (env, lp, ts) ctx = .ok r ctx' →
      (ps.map (·.name)).Nodup ∧ ∀ x ∈ ps.map (·.name), env.has x = false := by
  intro ps
  induction ps with
  | nil => intros; simp
  | cons p ps ih =>
    intro env lp ts ctx r ctx' h
    simp only [List.foldlM_cons, bind_ok] at h
    obtain ⟨⟨env₁, lp₁, ts₁⟩, s₁, h₁, h⟩ := h
    obtain ⟨hfresh, hhas⟩ := hstep _ _ _ _ _ _ _ h₁
    obtain ⟨hnd, hf⟩ := ih _ _ _ _ _ _ h
    refine ⟨List.nodup_cons.mpr ⟨?_, hnd⟩, ?_⟩
    · intro hm
      have hx := hf p.name hm
      simp [hhas] at hx
    · intro x hx
      simp only [List.map_cons, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact hfresh
      · have hh := hf x hx
        rw [hhas] at hh
        exact (Bool.or_eq_false_iff.mp hh).1

/-- The checks of a function's type parameters change nothing. -/
theorem checkTypeParams_ok {sp : Span} {named : String → Bool} :
    ∀ {seen vs : List String} {s s' : Ctx} {u : Unit}, checkTypeParams sp named seen vs s = .ok u s' → s' = s
  | _, [], _, _, _, h => by
    simp only [checkTypeParams, pure_ok] at h
    exact h.2.symm
  | _, v :: vs, _, _, _, h => by
    simp only [checkTypeParams, bind_ok] at h
    obtain ⟨_, s₁, hn, h⟩ := h
    obtain ⟨-, rfl⟩ := checkName_ok hn
    simp only [ite_state] at h
    split at h
    · simp at h
    simp only [pure_bind, ite_state] at h
    split at h
    · simp at h
    · simp only [bind_ok, get_ok] at h
      obtain ⟨c, s₂, ⟨rfl, rfl⟩, h⟩ := h
      obtain ⟨c', s₂', ⟨rfl, rfl⟩, h⟩ := h
      simp only [ite_state] at h
      split at h
      · simp at h
      · split at h
        · try simp only [pure_bind] at h
          exact checkTypeParams_ok h
        · simp at h

/-- What a function declaration does: it adds itself to the functions, and its
body is the translation of the source body, in a scope of its parameters and
of the functions declared before it. -/
theorem functionReturnType_ok {b : Option (List Nat)} {v : Option Ty} {ts : List Ty} {sp : Span}
    {rt : TypeExpr} {env : Env} {params : List Param} {body : Stmt}
    {s s' : Ctx} {t : Ty} (h : functionReturnType b v ts sp rt env params body s = .ok t s') : s' = s := by
  unfold functionReturnType at h
  split at h
  · simp only [orReject_ok] at h
    exact h.2.symm
  · simp only [bind_ok, orReject_ok, pure_ok] at h
    obtain ⟨_, _, ⟨_, rfl⟩, -, rfl⟩ := h; rfl
  · simp only [bind_ok, orReject_ok, pure_ok] at h
    obtain ⟨_, _, ⟨_, rfl⟩, -, rfl⟩ := h; rfl
  · exact (isolated_ok h).1

/-- The type of a borrowing function's value leaves the state as it is, and
only a borrowing function has one. -/
theorem borrowValueType_ok {b : Option (List Nat)} {rt : TypeExpr} {s s' : Ctx} {v : Option Ty}
    (h : borrowValueType b rt s = .ok v s') : s' = s ∧ (v.isSome = true → b.isSome = true) := by
  unfold borrowValueType at h
  split at h
  · simp only [pure_ok] at h
    obtain ⟨rfl, rfl⟩ := h
    simp
  · simp only [map_ok] at h
    obtain ⟨t, ht, rfl⟩ := h
    exact ⟨(isolated_ok ht).1, by simp⟩
  · simp only [pure_ok] at h
    obtain ⟨rfl, rfl⟩ := h
    simp

/-- The variable of a borrowing function's value is the target of its last
assignment, and no local has its name before. -/
theorem borrowResultLocal_ok {sp : Span} {env : Env} {value : Option Ty} {body : Stmt} {s s' : Ctx}
    {r : Env × Option String} (h : borrowResultLocal sp env value body s = .ok r s') :
    s' = s ∧ ((value = none ∧ r = (env, none)) ∨
      ∃ v x, value = some v ∧ body.borrowResult? = some x ∧ env.has x = false ∧
        r = (env.add { name := x, binding := .«let», type := v }, some x)) := by
  unfold borrowResultLocal at h
  cases value with
  | none =>
    simp only [pure_ok] at h
    exact ⟨h.2.symm, .inl ⟨rfl, h.1.symm⟩⟩
  | some v =>
    simp only at h
    cases hb : body.borrowResult? with
    | none =>
      simp only [hb] at h
      exact absurd h (reject_ne_ok _ _ _ _ _)
    | some x =>
      simp only [hb, ite_state] at h
      split at h
      · rw [bind_ok] at h; obtain ⟨_, _, h, -⟩ := h; exact absurd h (reject_ne_ok _ _ _ _ _)
      · rename_i hx
        simp only [pure_bind, pure_ok] at h
        exact ⟨h.2.symm, .inr ⟨v, x, rfl, rfl, by simpa using hx, h.1.symm⟩⟩

theorem borrowLocals_has (env : Env) (param : Option (List String)) (x : String) :
    ({ env with locals := borrowLocals env.locals param } : Env).has x = env.has x := by
  simp only [Env.has, Env.lookup, find_name_isSome, borrowLocals, List.map_map]
  congr 2
  funext l
  simp only [Function.comp_apply]
  split <;> rfl

theorem checkBorrowResult_ok {sp : Span} {b : Option (List Nat)} {result : Option String} {name : String}
    {bs : List (String × List Nat)} {param : Option (List String)} {out : IR.Body} {owns : Bool}
    {s s' : Ctx} {u : Unit}
    (h : checkBorrowResult sp b result name bs param out owns s = .ok u s') :
    s' = s ∧ ((b = none ∧ out.returnedState = none) ∨ ∃ i n, b = some i ∧ param = some n ∧
      bs.lookup name = some i ∧ out.returnedState = some (result.toList ++ n) ∧ owns = false) := by
  cases b with
  | none =>
    simp only [checkBorrowResult, ite_state] at h
    split at h
    · simp only [pure_ok] at h
      rename_i hc
      exact ⟨h.2.symm, .inl ⟨rfl, by simpa using hc⟩⟩
    · exact absurd h (reject_ne_ok _ _ _ _ _)
  | some i =>
    cases param with
    | none => simp [checkBorrowResult] at h
    | some n =>
      simp only [checkBorrowResult, ite_state] at h
      split at h
      · rename_i hc
        simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hc
        simp only [pure_ok] at h
        exact ⟨h.2.symm, .inr ⟨i, n, rfl, rfl, hc.1.1, hc.1.2, hc.2⟩⟩
      · simp at h

/-- Each arrow function in the output `out` of a function's body, whose
scope is `env`, is what `fnValueCore` gives for one that the translator
recorded (`checkFnValues`). -/
def FnValuesOk (env : Translate.Env) (out : IR.Body) : Prop :=
  ∀ l ∈ out.collectOps IR.lamOf, ∃ ctx, fnValueAgain ctx env l = true

theorem checkedStatements_ok {sp : Span} {F : Nat} {env : Translate.Env} {tail : Tail} {ss : List Stmt}
    {s s' : Ctx} {out : IR.Body} (h : checkedStatements sp F env tail ss s = .ok out s') :
    (∃ c', translateStatements F env tail ss s = .ok out c') ∧ FnValuesOk env out := by
  simp only [checkedStatements, checkFnValues, bind_ok, get_ok, pure_ok] at h
  obtain ⟨o, _, ht, _, _, ⟨_, _, ⟨rfl, rfl⟩, h⟩, rfl, -⟩ := h
  simp only [ite_state] at h
  split at h
  · rename_i hall
    exact ⟨⟨_, ht⟩, fun l hl => ⟨_, List.all_eq_true.mp hall l hl⟩⟩
  · exact absurd h (reject_ne_ok _ _ _ _ _)

theorem translateFunction_ok {thr : String → Bool} {cls : String → Option (Option ErrorCtor)}
    {classes : List ClassInfo} {sp : Span} {ex : Bool} {name : String} {tps : List String}
    {params : List Param} {ret : Option TypeExpr} {body : Stmt} {s s' : Ctx} {o : IR.Decl}
    (h : translateFunction md thr cls guards classes sp ex name tps params ret body s = .ok o s') :
    (s'.structs, s'.aliases, s'.enums, s'.unions, s'.enumValues, s'.borrows, s'.importedConstants) =
      (s.structs, s.aliases, s.enums, s.unions, s.enumValues, s.borrows, s.importedConstants) ∧ s.taken name = false ∧
    s'.file = s.file ∧ s'.fileExports = s.fileExports ∧
      (∀ g ∈ s.functions, g.name ≠ name) ∧
      ∃ f, s'.functions = s.functions ++ [f] ∧ (f.file = s.file ∧ f.declName = none) ∧ f.name = name ∧ f.exported = ex ∧
      ∃ lp r out, o = .function name lp r out ∧ lp.map (·.1) = params.map (·.name) ∧
        (params.map (·.name)).Nodup ∧
        ∃ tail F env c c', translateStatements F env tail
          (blockStatements (Eval.preparedBody thr cls guards params ret body)) c = .ok out c' ∧
          FnValuesOk env out ∧
          env.functions = s.functions ++ [f] ∧ env.enums = s.enumValues ∧ env.classes = classes ∧
          env.constants = s.constants ∧ env.file = s.file ∧
          (Eval.moduleTDZ (fun name => s.constants.any (·.name == name))
            (Eval.preparedBody thr cls guards params ret body) = false ∧
            Lexical.hazard (params.map (·.name)) (Eval.preparedBody thr cls guards params ret body) = false) ∧
          constantsAgree s.fileExports s.file md s.constants s.enumValues = true ∧
          (((∀ x, env.has x = decide (x ∈ params.map (·.name))) ∧
            ((tail = .ret ∧
              Stmt.ownsChangesBorrow s.borrows (params.map (·.name))
                (Eval.preparedBody thr cls guards params ret body) = true ∧ out.returnedState = none) ∨
              ∃ indices ps, tail = .state ps ∧ s.borrows.lookup name = some indices ∧
                indices.mapM ((params.map (·.name))[·]?) = some ps ∧ out.returnedState = some ps)) ∨
            ∃ x indices ps, (∀ y, env.has y = decide (y ∈ x :: params.map (·.name))) ∧
              x ∉ params.map (·.name) ∧ tail = .state (x :: ps) ∧ s.borrows.lookup name = some indices ∧
              indices.mapM ((params.map (·.name))[·]?) = some ps ∧ out.returnedState = some (x :: ps) ∧
              (Eval.preparedBody thr cls guards params ret body).borrowResult? = some x ∧
              Stmt.ownsChangesBorrow s.borrows (params.map (·.name))
                (Eval.preparedBody thr cls guards params ret body) = false) := by
  unfold translateFunction at h
  cases ret with
  | none => simp at h
  | some returnType =>
    simp only [bind_ok, get_ok] at h
    obtain ⟨_, _, ⟨rfl, rfl⟩, h⟩ := h
    simp only [ite_state] at h
    split at h
    · rw [bind_ok] at h
      obtain ⟨_, _, h, -⟩ := h
      exact absurd h (reject_ne_ok _ _ _ _ _)
    rename_i htdz
    simp only [pure_bind] at h
    simp only [bind_ok, get_ok] at h
    obtain ⟨_, _, ⟨rfl, rfl⟩, h⟩ := h
    simp only [ite_state] at h
    split at h
    rotate_left
    · rw [bind_ok] at h
      obtain ⟨_, _, h, -⟩ := h
      exact absurd h (reject_ne_ok _ _ _ _ _)
    rename_i hagree
    try simp only [pure_bind] at h
    simp only [bind_ok] at h
    obtain ⟨name', s₁, hname, u, s₂, htop, u₁, s₂', hcheck, u₂, s₂'', hscope, c, s₃, hget, ⟨env, lp, ts⟩, s₄,
      hfold, h⟩ := h
    obtain ⟨rfl, rfl⟩ := checkName_ok hname
    have htaken := declareTopLevel_fresh htop
    obtain ⟨rfl, hfresh⟩ := declareTopLevel_ok htop
    obtain rfl := checkTypeParams_ok hcheck
    simp only [modify_ok] at hscope
    subst hscope
    simp only [get_ok] at hget
    obtain ⟨rfl, rfl⟩ := hget
    obtain ⟨rfl, s₅, hfold⟩ := isolated_ok hfold
    have hnd := (params_fold_nodup (hstep := fun env lp ts p ctx r ctx' hg => by
        simp only [bind_ok, orReject_ok, ite_state] at hg
        obtain ⟨type, s₁, ⟨-, rfl⟩, pn, s₂, hpn, hg⟩ := hg
        obtain ⟨rfl, -⟩ := checkLocalName_ok hpn
        split at hg
        · simp at hg
        · rename_i hfresh
          simp only [bind_ok, pure_ok] at hg
          obtain ⟨ty, s₃, -, rfl, -⟩ := hg
          refine ⟨by simpa using hfresh, fun x => ?_⟩
          rw [has_add]
          by_cases hx : x = p.name
          · subst hx; simp
          · have h1 : (p.name == x) = false := by simpa using Ne.symm hx
            have h2 : (x == p.name) = false := by simpa using hx
            simp [h1, h2]) params _ _ _ _ _ _ hfold).1
    have hps := params_fold (hstep := fun env lp ts p ctx r ctx' hg => by
        simp only [bind_ok, orReject_ok, ite_state] at hg
        obtain ⟨type, s₁, ⟨-, rfl⟩, pn, s₂, hpn, hg⟩ := hg
        obtain ⟨rfl, -⟩ := checkLocalName_ok hpn
        split at hg
        · simp at hg
        · simp only [bind_ok, pure_ok] at hg
          obtain ⟨ty, s₃, -, rfl, -⟩ := hg
          refine ⟨fun x => ?_, rfl, _, rfl⟩
          rw [has_add]
          by_cases hx : x = p.name
          · subst hx; simp
          · have h1 : (p.name == x) = false := by simpa using Ne.symm hx
            have h2 : (x == p.name) = false := by simpa using hx
            simp [h1, h2]) params _ _ _ _ _ _ hfold
    obtain ⟨bv, s₅', hbv, h⟩ := h
    obtain ⟨rfl, hbvb⟩ := borrowValueType_ok hbv
    simp only [modify_ok] at h
    obtain ⟨r, s₆, hr, _, s₇, rfl, er, s₇', hloc, h⟩ := h
    obtain ⟨rfl, hloc'⟩ := borrowResultLocal_ok hloc
    clear hloc
    simp only [fuelLimit_ok] at h
    obtain ⟨_, _, ⟨rfl, rfl⟩, out, s₈, hbody, _, s₈', hborrow, h⟩ := h
    obtain ⟨rfl, hmode⟩ := checkBorrowResult_ok hborrow
    generalize hb : (if tps.isEmpty then borrowCandidate? params (some returnType) body else none) = borrow
      at h hbody hmode hr hbvb hbv hloc' 
    generalize hp : (borrow.bind fun is => is.mapM fun i => (params[i]?).map (·.name)) = param at h hbody hmode hloc'
    -- The check that a call of the function itself passes a part of a
    -- parameter only refuses.
    split at h
    · rw [bind_ok] at h; obtain ⟨_, _, h, -⟩ := h; exact absurd h (reject_ne_ok _ _ _ _ _)
    -- So does the check that the function changes only collections it owns.
    split at h
    · rw [bind_ok] at h; obtain ⟨_, _, h, -⟩ := h; exact absurd h (reject_ne_ok _ _ _ _ _)
    rename_i hown
    -- So does the check that each call of a local function finds its names
    -- in the function's scope.
    split at h
    · rw [bind_ok] at h; obtain ⟨_, _, h, -⟩ := h; exact absurd h (reject_ne_ok _ _ _ _ _)
    rename_i hlex
    simp only [bind_ok, modify_ok, pure_ok] at h
    obtain ⟨_, s₉, rfl, rfl, rfl⟩ := h
    obtain rfl := functionReturnType_ok hr
    obtain ⟨rfl, s₁₀, hbody⟩ := isolated_ok hbody
    obtain ⟨⟨_, hbody⟩, hfv⟩ := checkedStatements_ok hbody
    have hg := hps.2.1
    simp only [globals, Prod.mk.injEq] at hg
    have hpx : ∀ x, ({ env with locals := borrowLocals env.locals param } : Env).has x =
        decide (x ∈ params.map (·.name)) := by
      intro x
      have hx := hps.1 x
      have hbhas := borrowLocals_has env param x
      rw [hbhas]
      simp only [Env.has, Env.lookup] at hx ⊢
      rw [hx]; simp
    rcases hloc' with ⟨rfl, rfl⟩ | ⟨v, x, rfl, hx, hfx, rfl⟩
    · refine ⟨rfl, htaken, rfl, rfl, hfresh, _, rfl, ⟨rfl, rfl⟩, rfl, rfl, lp, _, out, rfl, ?_, hnd, _, _, _, _, _, hbody, hfv,
        by simp [hg.1], hg.2.1, hg.2.2.1, hg.2.2.2.2.1, hg.2.2.2.2.2, ⟨by simpa using htdz, by simpa using hlex⟩, by simpa using hagree,
        .inl ⟨fun x => hpx x, ?_⟩⟩
      · simpa using hps.2.2
      · rcases hmode with ⟨hnone, hrs⟩ | ⟨i, n, hi, hn, hsig, hstate, -⟩
        · rw [hnone] at hp
          simp only [Option.bind_none] at hp
          refine .inl ⟨by simp [← hp], by simpa [hnone] using hown, hrs⟩
        · refine .inr ⟨i, n, by simp [hn], hsig, ?_, by simpa using hstate⟩
          rw [hi] at hp
          simpa [hn, List.getElem?_map] using hp
    · rcases hmode with hnone | ⟨i, n, hi, hn, hsig, hstate, hownf⟩
      · simp [hnone.1] at hbvb
      refine ⟨rfl, htaken, rfl, rfl, hfresh, _, rfl, ⟨rfl, rfl⟩, rfl, rfl, lp, _, out, rfl, ?_, hnd, _, _, _, _, _, hbody, hfv,
        by simp [Env.add, hg.1], hg.2.1, hg.2.2.1, hg.2.2.2.2.1, hg.2.2.2.2.2, ⟨by simpa using htdz, by simpa using hlex⟩, by simpa using hagree,
        .inr ⟨x, i, n, fun y => ?_, ?_, by simp [hn], hsig, ?_, by simpa using hstate, hx, hownf⟩⟩
      · simpa using hps.2.2
      · show ((({ env with locals := borrowLocals env.locals param } : Env).add
            { name := x, binding := .«let», type := v }).has y) = _
        rw [has_add, hpx y]
        by_cases hy : y = x
        · subst hy; simp
        · have h1 : (x == y) = false := by simpa using Ne.symm hy
          simp [h1, hy]
      · have := hpx x
        rw [hfx] at this
        simpa using this.symm
      · rw [hi] at hp
        simpa [hn, List.getElem?_map] using hp

/-- What a lookup in a namespace finds is an entry of the table, with the
name it asks for, which another file may import, and which has a meaning in
that namespace. -/
theorem resolve_mem {e : ModuleExports} {space : Namespace} {name : String} {k : DeclarationKind}
    (hs : space ≠ .both) (h : e.resolve space name = some k) :
    (⟨k⟩ : Declaration) ∈ e.entries ∧ k.name = name ∧ k.importable = true ∧
      k.«namespace».serves space = true := by
  cases space with
  | both => exact absurd rfl hs
  | value | type =>
    obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.mp h
    exact ModuleExports.find?_some hd

/-- The constant that a value import names is a constant of the table with
that name. -/
theorem constant?_some {e : ModuleExports} {name : String} {c : ConstantInfo}
    (h : e.constant? name = some c) : c ∈ e.constants ∧ c.name = name := by
  unfold ModuleExports.constant? at h
  split at h
  · rename_i info hr
    cases h
    obtain ⟨hm, hn, -⟩ := resolve_mem (by decide) hr
    exact ⟨List.mem_filterMap.mpr ⟨_, hm, rfl⟩, hn⟩
  · cases h

/-- The function that a value import names is a function of the table with
that name. -/
theorem function?_some {e : ModuleExports} {name : String} {g : FnInfo}
    (h : e.function? name = some g) : g ∈ e.functions ∧ g.name = name := by
  unfold ModuleExports.function? at h
  split at h
  · rename_i info hr
    cases h
    obtain ⟨hm, hn, -⟩ := resolve_mem (by decide) hr
    exact ⟨List.mem_filterMap.mpr ⟨_, hm, rfl⟩, hn⟩
  · cases h

/-- The origin of the constant that a value import names is the reference
of that constant. -/
theorem constantOrigin?_eq {e : ModuleExports} {name : String} :
    e.constantOrigin? name = (e.constant? name).map ConstantInfo.ref := by
  simp only [ModuleExports.constantOrigin?, ModuleExports.constant?, ModuleExports.resolve]
  cases e.find? .value name with
  | none => rfl
  | some d =>
    obtain ⟨k⟩ := d
    cases k <;> rfl

/-- The string enum that an interface exports under a name. -/
theorem stringEnum_some {iface : ModuleExports} {name : String} {info : EnumInfo}
    {pairs : List (String × String)} (h : iface.stringEnum? name = some (info, pairs)) :
    info ∈ iface.enums ∧ info.name = name ∧ info.exported = true ∧ info.named = some pairs := by
  unfold ModuleExports.stringEnum? at h
  split at h
  · rename_i i hr
    obtain ⟨hm, hn, himp, -⟩ := resolve_mem (by decide) hr
    cases hnm : i.named with
    | none => simp [hnm] at h
    | some ps =>
      simp only [hnm, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨List.mem_filterMap.mpr ⟨_, hm, rfl⟩, hn, by simpa [DeclarationKind.importable] using himp, hnm⟩
  · cases h

/-- A type that an import names has the name that the import asks for. -/
theorem resolve_type_name {e : ModuleExports} {name : String} {k : DeclarationKind}
    (h : e.resolve .type name = some k) : k.name = name :=
  (resolve_mem (by decide) h).2.1

/-- A value that an import names is a constant, a string enum or a function
that the exports offer under that name. -/
theorem resolve_value_some {e : ModuleExports} {name : String} {k : DeclarationKind}
    (h : e.resolve .value name = some k) :
    (∃ c, k = .constant c ∧ c ∈ e.constants ∧ c.name = name) ∨
    (∃ info pairs, k = .enum info ∧ e.stringEnum? name = some (info, pairs)) ∨
    (∃ fn, k = .function fn ∧ fn ∈ e.functions ∧ fn.name = name) ∨
    (∃ k', k = .errorClass k' ∧ k' ∈ e.classes ∧ k'.name = name) := by
  obtain ⟨hm, hn, -, hns⟩ := resolve_mem (by decide) h
  cases k with
  | errorClass k' => exact .inr (.inr (.inr ⟨k', rfl, List.mem_filterMap.mpr ⟨_, hm, rfl⟩, hn⟩))
  | constant c => exact .inl ⟨c, rfl, List.mem_filterMap.mpr ⟨_, hm, rfl⟩, hn⟩
  | function fn => exact .inr (.inr (.inl ⟨fn, rfl, List.mem_filterMap.mpr ⟨_, hm, rfl⟩, hn⟩))
  | enum info =>
    cases hnm : info.named with
    | none => simp [DeclarationKind.namespace, hnm, Namespace.serves] at hns
    | some pairs =>
      exact .inr (.inl ⟨info, pairs, rfl, by simp [ModuleExports.stringEnum?, h, hnm]⟩)
  | «interface» _ | alias _ | union _ => simp [DeclarationKind.namespace, Namespace.serves] at hns
  | «class» _ => exact absurd (resolve_mem (by decide) h).2.2.1 (by simp [DeclarationKind.importable])

/-- A value name of an import stays one when the import names one more. -/
theorem import_via_cons {n : ImportName} {ns : List ImportName} {q : ImportName → Prop}
    (h : ∃ a ∈ ns.filter (!·.typeOnly), q a) : ∃ a ∈ (n :: ns).filter (!·.typeOnly), q a := by
  obtain ⟨a, ha, hq⟩ := h
  obtain ⟨ha₁, ha₂⟩ := List.mem_filter.mp ha
  exact ⟨a, List.mem_filter.mpr ⟨List.mem_cons_of_mem _ ha₁, ha₂⟩, hq⟩

/-- What an import does: it adds functions for names that it imports as
values, as the interface of the file it names offers them, and keeps the
function names distinct. A name that it imports as a value may also be a
string enum, which adds no function. -/
theorem translateImport_ok {sp : Span} {names : List ImportName} {source : String} {s s' : Ctx}
    {u : Unit} (h : translateImport sp names source s = .ok u s') :
    (s'.file = s.file ∧ s'.borrows = s.borrows) ∧ s'.fileExports = s.fileExports ∧
      ∃ more, s'.functions = s.functions ++ more ∧
        (∀ f ∈ more, ∃ r ∈ declRefs s.file (.import sp names source), r.1 = f.name ∧
          ∃ i, s.fileExports.lookup r.2.file = some i ∧ ∃ g ∈ i.functions, g.name = r.2.name ∧ g.ref = f.ref) ∧
        (∀ f ∈ more, f.exported = false) ∧
        ((s.functions.map (·.name)).Nodup → (s'.functions.map (·.name)).Nodup) := by
  unfold translateImport at h
  simp only [bind_ok, get_ok, orReject_ok] at h
  obtain ⟨c, s₁, ⟨rfl, rfl⟩, target, s₂, ⟨htarget, rfl⟩, iface, s₃, ⟨hiface, rfl⟩, hloop⟩ := h
  simp only [ite_state] at hloop
  split at hloop
  · simp at hloop
  rename_i hyear
  clear hyear
  simp only [pure_bind] at hloop
  simp only [declRefs, htarget]
  suffices key : (s'.file = s₁.file ∧ s'.borrows = s₁.borrows) ∧ s'.fileExports = s₁.fileExports ∧
      ∃ more, s'.functions = s₁.functions ++ more ∧
        (∀ f ∈ more, ∃ a ∈ names.filter (!·.typeOnly), a.binding = f.name ∧
          ∃ g ∈ iface.functions, g.name = a.name ∧ g.ref = f.ref) ∧
        (∀ f ∈ more, f.exported = false) ∧
        ((s₁.functions.map (·.name)).Nodup → (s'.functions.map (·.name)).Nodup) by
    obtain ⟨hf, hi, more, hfns, hvia, hex, hnd⟩ := key
    refine ⟨hf, hi, more, hfns, fun f hf' => ?_, hex, hnd⟩
    obtain ⟨a, ha, han, g, hg, hgn, hgr⟩ := hvia f hf'
    exact ⟨(a.binding, ⟨target, a.name⟩), List.mem_map.mpr ⟨a, ha, rfl⟩, han, iface, hiface, g, hg, hgn, hgr⟩
  clear hiface htarget
  induction names generalizing s₁ with
  | nil =>
    simp only [List.forM, pure_ok] at hloop
    obtain ⟨-, rfl⟩ := hloop
    exact ⟨⟨rfl, rfl⟩, rfl, [], by simp, by simp, by simp, id⟩
  | cons n ns ih =>
    simp only [List.forM, bind_ok] at hloop
    obtain ⟨u₁, s₄, hstep, hloop⟩ := hloop
    unfold importName at hstep
    simp only [bind_ok] at hstep
    obtain ⟨u₂, s₅, htop, hstep⟩ := hstep
    obtain ⟨rfl, -, hfresh⟩ := declareImported_ok htop
    try simp only [ite_state] at hstep
    split at hstep
    · simp at hstep
    try simp only [pure_bind] at hstep
    split at hstep
    · -- A type: the functions do not change.
      rename_i htype
      cases hr : iface.resolve .type n.name with
      | none => simp [hr] at hstep
      | some k =>
        cases k <;> simp only [hr] at hstep <;>
          first
          | (simp only [modify_ok] at hstep
             subst hstep
             obtain ⟨hf, hi, more, hfns, hvia, hex, hnd⟩ := ih _ hloop
             exact ⟨hf, hi, more, hfns, fun f hf' => import_via_cons (hvia f hf'), hex, hnd⟩)
          | simp at hstep
    · rename_i htype
      cases hr : iface.resolve .value n.name with
      | none =>
        simp only [hr] at hstep
        try simp only [ite_state] at hstep
        split at hstep
        · simp at hstep
        try simp only [pure_bind] at hstep
        split at hstep
        · simp at hstep
        · simp at hstep
      | some k =>
      rcases resolve_value_some hr with ⟨c, rfl, -, -⟩ | ⟨info, pairs, rfl, hse⟩ | ⟨fn, rfl, hmem, hname⟩ | ⟨k', rfl, -, -⟩
      · -- A constant: the functions do not change.
        simp only [hr] at hstep
        obtain ⟨ks, rfl⟩ := importConstant_ok hstep
        obtain ⟨hf, hi, more, hfns, hvia, hex, hnd⟩ := ih _ hloop
        exact ⟨hf, hi, more, hfns, fun f hf' => import_via_cons (hvia f hf'), hex, hnd⟩
      · -- A string enum: the functions do not change.
        simp only [hr] at hstep
        try simp only [ite_state] at hstep
        split at hstep
        · simp at hstep
        try simp only [pure_bind] at hstep
        simp only [modify_ok] at hstep
        subst hstep
        obtain ⟨hf, hi, more, hfns, hvia, hex, hnd⟩ := ih _ hloop
        exact ⟨hf, hi, more, hfns, fun f hf' => import_via_cons (hvia f hf'), hex, hnd⟩
      · simp only [hr] at hstep
        try simp only [ite_state] at hstep
        split at hstep
        · simp at hstep
        try simp only [pure_bind] at hstep
        split at hstep
        · simp at hstep
        try simp only [pure_bind] at hstep
        simp only [modify_ok] at hstep
        subst hstep
        obtain ⟨hf, hi, more, hfns, hvia, hex, hnd⟩ := ih _ hloop
        refine ⟨hf, hi, { fn.rename n.binding with exported := false } :: more, by simpa using hfns, ?_, ?_, ?_⟩
        · intro f hf'
          rcases List.mem_cons.mp hf' with rfl | hf'
          · exact ⟨n, List.mem_filter.mpr ⟨List.mem_cons_self .., by simpa using htype⟩, rfl,
              fn, hmem, hname, rfl⟩
          · exact import_via_cons (hvia f hf')
        · intro f hf'
          rcases List.mem_cons.mp hf' with rfl | hf'
          · rfl
          · exact hex f hf'
        · intro hnd₀
          have := hnd (by
            simp only [List.map_append, List.map_cons, List.map_nil]
            rw [List.nodup_append]
            refine ⟨hnd₀, by simp, ?_⟩
            intro a ha b hb
            simp only [List.mem_singleton] at hb
            subst hb
            obtain ⟨g, hg, rfl⟩ := List.mem_map.mp ha
            simpa [FnInfo.rename] using hfresh g hg)
          simpa [FnInfo.rename] using this
      · -- An error class: the functions do not change.
        simp only [hr] at hstep
        try simp only [ite_state] at hstep
        split at hstep
        · simp at hstep
        try simp only [pure_bind] at hstep
        simp only [modify_ok] at hstep
        subst hstep
        obtain ⟨hf, hi, more, hfns, hvia, hex, hnd⟩ := ih _ hloop
        exact ⟨hf, hi, more, hfns, fun f hf' => import_via_cons (hvia f hf'), hex, hnd⟩

theorem translateEnum_ok {sp : Span} {ex : Bool} {name : String} {members : List String}
    {s s' : Ctx} {o : IR.Decl} (h : translateEnum sp ex name members s = .ok o s') :
    (s'.file = s.file ∧ s'.borrows = s.borrows) ∧ s'.fileExports = s.fileExports ∧ s'.functions = s.functions ∧
      o = .enum name members := by
  unfold translateEnum at h
  cases hb : badMember members with
  | some r => simp [hb] at h
  | none =>
    simp only [hb, bind_ok, modify_ok, pure_ok] at h
    obtain ⟨_, _, rfl, rfl, rfl⟩ := h
    exact ⟨⟨rfl, rfl⟩, rfl, rfl, rfl⟩

theorem declareUnion_ok {sp : Span} {ex : Bool} {name : String} {field : Option String}
    {members : List (String × Ty)} {s s' : Ctx} {o : IR.Decl}
    (h : declareUnion sp ex name field members s = .ok o s') :
    (s'.file = s.file ∧ s'.borrows = s.borrows) ∧ s'.fileExports = s.fileExports ∧ s'.functions = s.functions ∧
      ∃ f ps, o = .tagged name f ps := by
  unfold declareUnion at h
  cases hb : badMember (members.map (·.1)) with
  | some r => simp [hb] at h
  | none =>
    simp only [hb, bind_ok, modify_ok, pure_ok] at h
    obtain ⟨_, _, rfl, rfl, rfl⟩ := h
    exact ⟨⟨rfl, rfl⟩, rfl, rfl, _, _, rfl⟩

theorem translateUnion_ok {sp : Span} {ex : Bool} {name : String} {members : List StructInfo}
    {s s' : Ctx} {o : IR.Decl} (h : translateUnion sp ex name members s = .ok o s') :
    (s'.file = s.file ∧ s'.borrows = s.borrows) ∧ s'.fileExports = s.fileExports ∧ s'.functions = s.functions ∧
      ∃ f ps, o = .tagged name f ps := by
  unfold translateUnion at h
  cases ht : tagFieldOf members with
  | none => simp [ht] at h
  | some p => simp only [ht] at h; exact declareUnion_ok h

theorem translatePrimitiveUnion_ok {sp : Span} {ex : Bool} {name : String} {members : List String}
    {s s' : Ctx} {o : IR.Decl} (h : translatePrimitiveUnion sp ex name members s = .ok o s') :
    (s'.file = s.file ∧ s'.borrows = s.borrows) ∧ s'.fileExports = s.fileExports ∧ s'.functions = s.functions ∧
      ∃ f ps, o = .tagged name f ps := by
  unfold translatePrimitiveUnion at h
  simp only [ite_state] at h
  split at h
  · simp only [bind_ok, requireFeature_ok] at h
    obtain ⟨_, _, ⟨-, rfl⟩, h⟩ := h
    exact declareUnion_ok h
  · simp only [pure_bind] at h
    exact declareUnion_ok h

theorem translateRecord_ok {ex : Bool} {name : String} {key value : TypeExpr} {s s' : Ctx}
    {o : IR.Decl} (h : translateRecord ex name key value s = .ok o s') :
    (s'.file = s.file ∧ s'.borrows = s.borrows) ∧ s'.fileExports = s.fileExports ∧ s'.functions = s.functions ∧
      ∃ n tps fs, o = .struct n tps fs := by
  unfold translateRecord at h
  simp only [bind_ok, get_ok, orReject_ok] at h
  obtain ⟨_, s₁, hk, _, _, ⟨rfl, rfl⟩, info, s₂, ⟨-, rfl⟩, ty, s₃, hty, h⟩ := h
  obtain ⟨rfl, -⟩ := isolated_ok hk
  obtain ⟨rfl, -⟩ := isolated_ok hty
  cases hm : info.members.find? leanReserved.contains with
  | some _ => simp [hm] at h
  | none =>
    cases hs : info.members.find? IR.structureNames.contains with
    | some _ => simp [hm, hs] at h
    | none =>
    simp only [hm, hs, pure_bind, bind_ok, modify_ok, pure_ok] at h
    obtain ⟨_, _, rfl, rfl, rfl⟩ := h
    exact ⟨⟨rfl, rfl⟩, rfl, rfl, _, _, _, rfl⟩

theorem translateAlias_ok {sp : Span} {ex : Bool} {name : String} {tps : List String} {type : TypeExpr}
    {s s' : Ctx} {o : IR.Decl} (h : translateAlias sp ex name tps type s = .ok o s') :
    (s'.file = s.file ∧ s'.borrows = s.borrows) ∧ s'.fileExports = s.fileExports ∧ s'.functions = s.functions ∧
      ((∃ n tps t, o = .alias n tps t) ∨ (∃ n ms, o = .enum n ms) ∨ (∃ n f ps, o = .tagged n f ps) ∨
        ∃ n tps fs, o = .struct n tps fs) := by
  unfold translateAlias at h
  simp only [bind_ok] at h
  obtain ⟨name', s₁, hname, u, s₂, htop, h⟩ := h
  obtain ⟨rfl, rfl⟩ := checkName_ok hname
  obtain ⟨rfl, -⟩ := declareTopLevel_ok htop
  simp only [ite_state] at h
  split at h
  · simp at h
  simp only [pure_bind] at h
  cases hl : stringLiterals type with
  | some ms =>
    simp only [hl, bind_ok, pure_ok] at h
    obtain ⟨d, s₃, he, rfl, rfl⟩ := h
    obtain ⟨h1, h2, h3, rfl⟩ := translateEnum_ok he
    exact ⟨h1, h2, h3, .inr (.inl ⟨_, _, rfl⟩)⟩
  | none =>
    simp only [hl, bind_ok, get_ok] at h
    obtain ⟨c, s₄, ⟨hc, hc4⟩, h⟩ := h
    cases hu : unionMembers c type with
    | some ms =>
      simp only [hu, bind_ok, pure_ok] at h
      obtain ⟨d, s₅, hd, rfl, rfl⟩ := h
      obtain ⟨h1, h2, h3, f, ps, rfl⟩ := translateUnion_ok hd
      subst_vars
      exact ⟨h1, h2, h3, .inr (.inr (.inl ⟨_, _, _, rfl⟩))⟩
    | none =>
    cases hp : primitiveMembers type with
    | some ms =>
      simp only [hu, hp, bind_ok, pure_ok] at h
      obtain ⟨d, s₅, hd, rfl, rfl⟩ := h
      obtain ⟨h1, h2, h3, f, ps, rfl⟩ := translatePrimitiveUnion_ok hd
      subst_vars
      exact ⟨h1, h2, h3, .inr (.inr (.inl ⟨_, _, _, rfl⟩))⟩
    | none =>
    cases hr : recordArgs type with
    | some kv =>
      simp only [hu, hp, hr, bind_ok, pure_ok] at h
      obtain ⟨d, s₅, hd, rfl, rfl⟩ := h
      obtain ⟨h1, h2, h3, n, tps', fs, rfl⟩ := translateRecord_ok hd
      subst_vars
      exact ⟨h1, h2, h3, .inr (.inr (.inr ⟨_, _, _, rfl⟩))⟩
    | none =>
      simp only [hu, hp, hr, bind_ok, modify_ok, pure_ok] at h
      obtain ⟨_, s₅, hcheck, _, s₅', rfl, ty, s₆, hty, _, s₇, rfl, rfl, rfl⟩ := h
      obtain rfl := checkTypeParams_ok hcheck
      obtain ⟨rfl, -⟩ := isolated_ok hty
      subst_vars
      exact ⟨⟨rfl, rfl⟩, rfl, rfl, .inl ⟨_, _, _, rfl⟩⟩

theorem translateInterface_ok {sp : Span} {ex : Bool} {name : String} {tps : List String} {fields : List Field}
    {s s' : Ctx} {o : IR.Decl} (h : translateInterface sp ex name tps fields s = .ok o s') :
    (s'.file = s.file ∧ s'.borrows = s.borrows) ∧ s'.fileExports = s.fileExports ∧ s'.functions = s.functions ∧
      ∃ n tps fs, o = .struct n tps fs := by
  unfold translateInterface at h
  simp only [bind_ok, modify_ok, pure_ok] at h
  obtain ⟨name', s₁, hname, u, s₂, htop, _, s₂', hcheck, _, s₂'', rfl, infos, s₃, hinfos, _, s₄, rfl, rfl, rfl⟩ := h
  obtain ⟨rfl, rfl⟩ := checkName_ok hname
  obtain ⟨rfl, -⟩ := declareTopLevel_ok htop
  obtain rfl := checkTypeParams_ok hcheck
  obtain ⟨rfl, -⟩ := isolated_ok hinfos
  exact ⟨⟨rfl, rfl⟩, rfl, rfl, _, _, _, rfl⟩

/-! ### The names a file declares, and its string enums -/

/-- What `taken` gives after the lists of the state grow. -/
theorem taken_of_lists {s s' : Ctx} {a : List StructInfo} {b : List AliasInfo} {c : List EnumInfo}
    {d : List UnionInfo} {e : List FnInfo}
    (h1 : s'.structs = s.structs ++ a) (h2 : s'.aliases = s.aliases ++ b) (h3 : s'.enums = s.enums ++ c)
    (h4 : s'.unions = s.unions ++ d) (h5 : s'.functions = s.functions ++ e)
    (h6 : s'.importedConstants = s.importedConstants) (x : String) :
    s'.taken x = (s.taken x || a.any (·.name == x) || b.any (·.name == x) || c.any (·.name == x) ||
      d.any (·.name == x) || e.any (·.name == x)) := by
  simp only [Ctx.taken, h1, h2, h3, h4, h5, h6, List.any_append]
  cases s.structs.any (·.name == x) <;> cases s.aliases.any (·.name == x) <;>
    cases s.enums.any (·.name == x) <;> cases s.unions.any (·.name == x) <;>
    cases s.functions.any (·.name == x) <;> cases s.importedConstants.contains x <;> simp

/-- The interfaces offer only string enums that the program's files export,
directly or through re-exports, with the same members. Re-exports pass
through files of the interfaces only, so as many steps as there are
interfaces resolve each of them. -/
def FaithfulE (p : Eval.Program) (ifaces : List (String × ModuleExports)) : Prop :=
  ∀ t i, ifaces.lookup t = some i → ∀ name info pairs, i.stringEnum? name = some (info, pairs) →
    ∀ k, ifaces.length ≤ k → Eval.exportedEnum p k t name = some pairs

/-- The same, with the number of steps that the interpreter takes: one for
each file of the program. -/
def EnumsResolve (p : Eval.Program) (ifaces : List (String × ModuleExports)) : Prop :=
  ∀ t i, ifaces.lookup t = some i → ∀ name info pairs, i.stringEnum? name = some (info, pairs) →
    Eval.exportedEnum p p.length t name = some pairs

/-- What one declaration does to the names that the file declares and to its
string enums, in the program `P`: the names that the state declared stay
declared, the declaration binds names that were not declared and declares
them, each enum value that it adds is what it binds the enum's name to, and
each exported string enum that it adds is an exported `enum` of the file. -/
structure DeclNames (P : Eval.Program) (d : Decl) (s s' : Ctx) : Prop where
  file : s'.file = s.file
  mono : ∀ x, s.taken x = true → s'.taken x = true
  bound : ∀ x ∈ boundNames d, s'.taken x = true
  nodup : (boundNames d).Nodup
  fresh : ∀ x ∈ boundNames d, s.taken x = false
  values : ∃ more, s'.enumValues = s.enumValues ++ more ∧
    ∀ e ∈ more, Eval.enumBinding P s.file e.name d = some (some e.members)
  exports : ∃ more, s'.enums = s.enums ++ more ∧ ∀ i ∈ more, i.exported = true → ∀ pairs, i.named = some pairs →
    ∃ sp ms, d = .enum sp true i.name ms ∧ ms.map (fun x => (x.name, x.value)) = pairs

/-- The same for a list of declarations. -/
structure DeclsNames (P : Eval.Program) (ds : List Decl) (s s' : Ctx) : Prop where
  file : s'.file = s.file
  mono : ∀ x, s.taken x = true → s'.taken x = true
  bound : ∀ x ∈ ds.flatMap boundNames, s'.taken x = true
  nodup : (ds.flatMap boundNames).Nodup
  fresh : ∀ x ∈ ds.flatMap boundNames, s.taken x = false
  values : ∃ more, s'.enumValues = s.enumValues ++ more ∧
    ∀ e ∈ more, ∃ d ∈ ds, Eval.enumBinding P s.file e.name d = some (some e.members)
  exports : ∃ more, s'.enums = s.enums ++ more ∧ ∀ i ∈ more, i.exported = true → ∀ pairs, i.named = some pairs →
    ∃ sp ms, Decl.enum sp true i.name ms ∈ ds ∧ ms.map (fun x => (x.name, x.value)) = pairs

theorem DeclsNames.nil (P : Eval.Program) (s : Ctx) : DeclsNames P [] s s :=
  ⟨rfl, fun _ h => h, by simp, by simp, by simp, ⟨[], by simp, by simp⟩, ⟨[], by simp, by simp⟩⟩

theorem DeclsNames.cons {P : Eval.Program} {d : Decl} {ds : List Decl} {s s₁ s₂ : Ctx}
    (h₁ : DeclNames P d s s₁) (h₂ : DeclsNames P ds s₁ s₂) : DeclsNames P (d :: ds) s s₂ where
  file := h₂.file.trans h₁.file
  mono x hx := h₂.mono x (h₁.mono x hx)
  bound x hx := by
    rw [List.flatMap_cons, List.mem_append] at hx
    rcases hx with hx | hx
    · exact h₂.mono x (h₁.bound x hx)
    · exact h₂.bound x hx
  nodup := by
    rw [List.flatMap_cons, List.nodup_append]
    refine ⟨h₁.nodup, h₂.nodup, fun a ha b hb hab => ?_⟩
    subst hab
    have := h₂.fresh a hb
    rw [h₁.bound a ha] at this
    cases this
  fresh x hx := by
    rw [List.flatMap_cons, List.mem_append] at hx
    rcases hx with hx | hx
    · exact h₁.fresh x hx
    · cases h : s.taken x
      · rfl
      · have := h₂.fresh x hx
        rw [h₁.mono x h] at this
        cases this
  values := by
    obtain ⟨m₁, e₁, hv₁⟩ := h₁.values
    obtain ⟨m₂, e₂, hv₂⟩ := h₂.values
    refine ⟨m₁ ++ m₂, by rw [e₂, e₁, List.append_assoc], fun e he => ?_⟩
    rcases List.mem_append.mp he with he | he
    · exact ⟨d, List.mem_cons_self .., hv₁ e he⟩
    · obtain ⟨d', hd', hb⟩ := hv₂ e he
      exact ⟨d', List.mem_cons_of_mem _ hd', by rw [← h₁.file]; exact hb⟩
  exports := by
    obtain ⟨m₁, e₁, hx₁⟩ := h₁.exports
    obtain ⟨m₂, e₂, hx₂⟩ := h₂.exports
    refine ⟨m₁ ++ m₂, by rw [e₂, e₁, List.append_assoc], fun i hi hex pairs hn => ?_⟩
    rcases List.mem_append.mp hi with hi | hi
    · obtain ⟨sp, ms, hd, hms⟩ := hx₁ i hi hex pairs hn
      exact ⟨sp, ms, by rw [← hd]; exact List.mem_cons_self .., hms⟩
    · obtain ⟨sp, ms, hd, hms⟩ := hx₂ i hi hex pairs hn
      exact ⟨sp, ms, List.mem_cons_of_mem _ hd, hms⟩

/-- An interface adds one structure with its name. -/
theorem translateInterface_shape {sp : Span} {ex : Bool} {name : String} {tps : List String}
    {fields : List Field} {s s' : Ctx} {o : IR.Decl} (h : translateInterface sp ex name tps fields s = .ok o s') :
    s.taken name = false ∧ ∃ i : StructInfo, i.name = name ∧
      s' = { s with typeParams := [], structs := s.structs ++ [i] } := by
  unfold translateInterface at h
  simp only [bind_ok, modify_ok, pure_ok] at h
  obtain ⟨name', s₁, hname, u, s₂, htop, _, s₂', hcheck, _, s₂'', rfl, infos, s₃, hinfos, _, s₄, rfl, rfl, rfl⟩ := h
  obtain ⟨rfl, rfl⟩ := checkName_ok hname
  have hfresh := declareTopLevel_fresh htop
  obtain ⟨rfl, -⟩ := declareTopLevel_ok htop
  obtain rfl := checkTypeParams_ok hcheck
  obtain ⟨rfl, -⟩ := isolated_ok hinfos
  exact ⟨hfresh, _, rfl, rfl⟩

/-- `Record<K, V>` adds one structure with its name, as an interface does. -/
theorem translateRecord_shape {ex : Bool} {name : String} {key value : TypeExpr} {s s' : Ctx}
    {o : IR.Decl} (h : translateRecord ex name key value s = .ok o s') :
    ∃ i : StructInfo, i.name = name ∧ s' = { s with structs := s.structs ++ [i] } := by
  unfold translateRecord at h
  simp only [bind_ok, get_ok, orReject_ok] at h
  obtain ⟨_, s₁, hk, _, _, ⟨rfl, rfl⟩, info, s₂, ⟨-, rfl⟩, ty, s₃, hty, h⟩ := h
  obtain ⟨rfl, -⟩ := isolated_ok hk
  obtain ⟨rfl, -⟩ := isolated_ok hty
  cases hm : info.members.find? leanReserved.contains with
  | some _ => simp [hm] at h
  | none =>
    cases hs : info.members.find? IR.structureNames.contains with
    | some _ => simp [hm, hs] at h
    | none =>
    simp only [hm, hs, pure_bind, bind_ok, modify_ok, pure_ok] at h
    obtain ⟨_, _, rfl, rfl, rfl⟩ := h
    exact ⟨_, rfl, rfl⟩

/-- An interface: it declares its name in the structures. -/
theorem translateInterface_names {P : Eval.Program} {sp : Span} {ex : Bool} {name : String} {tps : List String}
    {fields : List Field} {s s' : Ctx} {o : IR.Decl} (h : translateInterface sp ex name tps fields s = .ok o s') :
    DeclNames P (.interface sp ex name tps fields) s s' := by
  obtain ⟨hfresh, i, hi, rfl⟩ := translateInterface_shape h
  have ht := taken_of_lists (s := s) (s' := { s with typeParams := [], structs := s.structs ++ [i] }) (b := []) (c := [])
    (d := []) (e := []) rfl (by simp) (by simp) (by simp) (by simp) rfl
  refine ⟨rfl, fun x hx => by simp [ht, hx], fun x hx => ?_, by simp [boundNames], fun x hx => ?_,
    ⟨[], by simp, by simp⟩, ⟨[], by simp, by simp⟩⟩
  · simp only [boundNames, List.mem_singleton] at hx; subst hx; simp [ht, hi]
  · simp only [boundNames, List.mem_singleton] at hx; subst hx; exact hfresh

/-- A function: it declares its name in the functions. -/
theorem translateFunction_names {P : Eval.Program} {thr : String → Bool}
    {cls : String → Option (Option ErrorCtor)} {classes : List ClassInfo} {sp : Span} {ex : Bool}
    {name : String} {tps : List String} {params : List Param} {ret : Option TypeExpr} {body : Stmt} {s s' : Ctx}
    {o : IR.Decl} (h : translateFunction md thr cls guards classes sp ex name tps params ret body s = .ok o s') :
    DeclNames P (.function sp ex name tps params ret body) s s' := by
  obtain ⟨hl, hfresh, hf, -, -, f, hfns, -, hname, -⟩ := translateFunction_ok h
  simp only [Prod.mk.injEq] at hl
  obtain ⟨h1, h2, h3, h4, h5, -, h7⟩ := hl
  have ht := taken_of_lists (a := []) (b := []) (c := []) (d := []) (by simp [h1]) (by simp [h2])
    (by simp [h3]) (by simp [h4]) hfns h7
  refine ⟨hf, fun x hx => by simp [ht, hx], fun x hx => ?_, by simp [boundNames], fun x hx => ?_,
    ⟨[], by simp [h5], by simp⟩, ⟨[], by simp [h3], by simp⟩⟩
  · simp only [boundNames, List.mem_singleton] at hx; subst hx; simp [ht, hname]
  · simp only [boundNames, List.mem_singleton] at hx; subst hx; exact hfresh

/-- `enum T { … }` adds one literal union and one enum value, both with its
name and its members. -/
theorem translateStringEnum_shape {sp : Span} {ex : Bool} {name : String} {members : List EnumMember}
    {s s' : Ctx} {o : IR.Decl} (h : translateStringEnum sp ex name members s = .ok o s') :
    s.taken name = false ∧ o = .enum name (members.map (·.value)) ∧
      ∃ (i : EnumInfo) (v : EnumValue), i.name = name ∧ i.exported = ex ∧
        i.named = some (members.map fun m => (m.name, m.value)) ∧ v.name = name ∧
        v.members = members.map (fun m => (m.name, m.value)) ∧
        s' = { s with enums := s.enums ++ [i], enumValues := s.enumValues ++ [v] } := by
  unfold translateStringEnum at h
  simp only [bind_ok] at h
  obtain ⟨name', s₁, hname, u, s₂, htop, h⟩ := h
  obtain ⟨rfl, rfl⟩ := checkName_ok hname
  have hfresh := declareTopLevel_fresh htop
  obtain ⟨rfl, -⟩ := declareTopLevel_ok htop
  cases hr : enumRefusal sp members with
  | some r => obtain ⟨sp', reason⟩ := r; simp [hr] at h
  | none =>
    simp only [hr, bind_ok, modify_ok, pure_ok] at h
    obtain ⟨_, _, rfl, rfl, rfl⟩ := h
    exact ⟨hfresh, by simp, _, _, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `enum T { … }`: it declares its name in the literal unions, and it is the
value of its name. -/
theorem translateStringEnum_names {P : Eval.Program} {sp : Span} {ex : Bool} {name : String}
    {members : List EnumMember} {s s' : Ctx} {o : IR.Decl} (h : translateStringEnum sp ex name members s = .ok o s') :
    DeclNames P (.enum sp ex name members) s s' := by
  obtain ⟨hfresh, -, i, v, hin, hie, hinamed, hvn, hvm, rfl⟩ := translateStringEnum_shape h
  have ht := taken_of_lists (s := s) (s' := { s with enums := s.enums ++ [i], enumValues := s.enumValues ++ [v] })
    (a := []) (b := []) (d := []) (e := []) (by simp) (by simp) rfl (by simp) (by simp) rfl
  refine ⟨rfl, fun x hx => by simp [ht, hx], fun x hx => ?_, by simp [boundNames], fun x hx => ?_,
    ⟨[v], rfl, fun e he => ?_⟩, ⟨[i], rfl, fun i' hi' hex ps hn => ?_⟩⟩
  · simp only [boundNames, List.mem_singleton] at hx; subst hx; simp [ht, hin]
  · simp only [boundNames, List.mem_singleton] at hx; subst hx; exact hfresh
  · simp only [List.mem_singleton] at he; subst he; simp [Eval.enumBinding, hvn, hvm]
  · simp only [List.mem_singleton] at hi'; subst hi'
    rw [hinamed, Option.some.injEq] at hn
    rw [hie] at hex
    subst hex
    exact ⟨sp, members, by rw [hin], hn⟩

/-- A step that grows the lists of the state keeps every name declared, and
declares a name that one of the new entries has. -/
theorem taken_grow {s s' : Ctx} {name : String} {a : List StructInfo} {b : List AliasInfo}
    {c : List EnumInfo} {d : List UnionInfo} {e : List FnInfo}
    (h1 : s'.structs = s.structs ++ a) (h2 : s'.aliases = s.aliases ++ b) (h3 : s'.enums = s.enums ++ c)
    (h4 : s'.unions = s.unions ++ d) (h5 : s'.functions = s.functions ++ e)
    (hname : (a.any (·.name == name) || b.any (·.name == name) || c.any (·.name == name) ||
      d.any (·.name == name) || e.any (·.name == name)) = true)
    (h6 : s'.importedConstants = s.importedConstants := by first | rfl | simp) :
    (∀ x, s.taken x = true → s'.taken x = true) ∧ s'.taken name = true := by
  have ht := taken_of_lists h1 h2 h3 h4 h5 h6
  refine ⟨fun x hx => by simp [ht, hx], ?_⟩
  rw [ht]
  simp only [Bool.or_assoc] at hname ⊢
  rw [hname, Bool.or_true]

/-- A declaration that binds one name, declares it in one of the lists of the
state, and adds no enum value and no string enum. -/
theorem DeclNames.one {P : Eval.Program} {d : Decl} {s s' : Ctx} {name : String}
    (hb : boundNames d = [name]) (hfresh : s.taken name = false) (hfile : s'.file = s.file)
    {a : List StructInfo} {b : List AliasInfo} {c : List EnumInfo} {dd : List UnionInfo} {e : List FnInfo}
    (h1 : s'.structs = s.structs ++ a) (h2 : s'.aliases = s.aliases ++ b) (h3 : s'.enums = s.enums ++ c)
    (h4 : s'.unions = s.unions ++ dd) (h5 : s'.functions = s.functions ++ e) (h6 : s'.enumValues = s.enumValues)
    (hnamed : ∀ i ∈ c, i.named = none)
    (hname : (a.any (·.name == name) || b.any (·.name == name) || c.any (·.name == name) ||
      dd.any (·.name == name) || e.any (·.name == name)) = true)
    (h7 : s'.importedConstants = s.importedConstants := by first | rfl | simp) :
    DeclNames P d s s' := by
  have ht := taken_of_lists h1 h2 h3 h4 h5 h7
  refine ⟨hfile, fun x hx => by simp [ht, hx], fun x hx => ?_, by simp [hb], fun x hx => ?_,
    ⟨[], by simp [h6], by simp⟩, ⟨c, h3, fun i hi _ ps hn => by rw [hnamed i hi] at hn; cases hn⟩⟩
  · rw [hb, List.mem_singleton] at hx
    subst hx
    rw [ht]
    simp only [Bool.or_assoc] at hname ⊢
    rw [hname, Bool.or_true]
  · rw [hb, List.mem_singleton] at hx
    subst hx
    exact hfresh

theorem translateEnum_shape {sp : Span} {ex : Bool} {name : String} {members : List String}
    {s s' : Ctx} {o : IR.Decl} (h : translateEnum sp ex name members s = .ok o s') :
    ∃ i : EnumInfo, i.name = name ∧ i.named = none ∧ s' = { s with enums := s.enums ++ [i] } := by
  unfold translateEnum at h
  cases hb : badMember members with
  | some r => simp [hb] at h
  | none =>
    simp only [hb, bind_ok, modify_ok, pure_ok] at h
    obtain ⟨_, _, rfl, rfl, rfl⟩ := h
    exact ⟨_, rfl, rfl, rfl⟩

theorem declareUnion_shape {sp : Span} {ex : Bool} {name : String} {field : Option String}
    {members : List (String × Ty)} {s s' : Ctx} {o : IR.Decl}
    (h : declareUnion sp ex name field members s = .ok o s') :
    ∃ u : UnionInfo, u.name = name ∧ s' = { s with unions := s.unions ++ [u] } := by
  unfold declareUnion at h
  cases hb : badMember (members.map (·.1)) with
  | some r => simp [hb] at h
  | none =>
    simp only [hb, bind_ok, modify_ok, pure_ok] at h
    obtain ⟨_, _, rfl, rfl, rfl⟩ := h
    exact ⟨_, rfl, rfl⟩

theorem translateUnion_shape {sp : Span} {ex : Bool} {name : String} {members : List StructInfo}
    {s s' : Ctx} {o : IR.Decl} (h : translateUnion sp ex name members s = .ok o s') :
    ∃ u : UnionInfo, u.name = name ∧ s' = { s with unions := s.unions ++ [u] } := by
  unfold translateUnion at h
  cases ht : tagFieldOf members with
  | none => simp [ht] at h
  | some p => simp only [ht] at h; exact declareUnion_shape h

theorem translatePrimitiveUnion_shape {sp : Span} {ex : Bool} {name : String} {members : List String}
    {s s' : Ctx} {o : IR.Decl} (h : translatePrimitiveUnion sp ex name members s = .ok o s') :
    ∃ u : UnionInfo, u.name = name ∧ s' = { s with unions := s.unions ++ [u] } := by
  unfold translatePrimitiveUnion at h
  simp only [ite_state] at h
  split at h
  · simp only [bind_ok, requireFeature_ok] at h
    obtain ⟨_, _, ⟨-, rfl⟩, h⟩ := h
    exact declareUnion_shape h
  · simp only [pure_bind] at h
    exact declareUnion_shape h

/-- A type alias: it declares its name in the aliases, the literal unions or
the tagged unions. -/
theorem translateAlias_names {P : Eval.Program} {sp : Span} {ex : Bool} {name : String} {tps : List String}
    {type : TypeExpr} {s s' : Ctx} {o : IR.Decl} (h : translateAlias sp ex name tps type s = .ok o s') :
    DeclNames P (.typeAlias sp ex name tps type) s s' := by
  unfold translateAlias at h
  simp only [bind_ok] at h
  obtain ⟨name', s₁, hname, u, s₂, htop, h⟩ := h
  obtain ⟨rfl, rfl⟩ := checkName_ok hname
  have hfresh := declareTopLevel_fresh htop
  obtain ⟨rfl, -⟩ := declareTopLevel_ok htop
  simp only [ite_state] at h
  split at h
  · simp at h
  simp only [pure_bind] at h
  cases hl : stringLiterals type with
  | some ms =>
    simp only [hl, bind_ok, pure_ok] at h
    obtain ⟨d, s₃, he, rfl, rfl⟩ := h
    obtain ⟨i, hi, hin, rfl⟩ := translateEnum_shape he
    exact DeclNames.one rfl hfresh rfl (a := []) (b := []) (dd := []) (e := []) (by simp) (by simp) rfl
      (by simp) (by simp) rfl (by simp [hin]) (by simp [hi])
  | none =>
    simp only [hl, bind_ok, get_ok] at h
    obtain ⟨c, s₄, ⟨hc, hc4⟩, h⟩ := h
    cases hu : unionMembers c type with
    | some ms =>
      simp only [hu, bind_ok, pure_ok] at h
      obtain ⟨d, s₅, hd, rfl, rfl⟩ := h
      obtain ⟨u', hu', rfl⟩ := translateUnion_shape hd
      subst_vars
      exact DeclNames.one rfl hfresh rfl (a := []) (b := []) (c := []) (e := []) (by simp) (by simp) (by simp)
        rfl (by simp) rfl (by simp) (by simp)
    | none =>
    cases hp : primitiveMembers type with
    | some ms =>
      simp only [hu, hp, bind_ok, pure_ok] at h
      obtain ⟨d, s₅, hd, rfl, rfl⟩ := h
      obtain ⟨u', hu', rfl⟩ := translatePrimitiveUnion_shape hd
      subst_vars
      exact DeclNames.one rfl hfresh rfl (a := []) (b := []) (c := []) (e := []) (by simp) (by simp) (by simp)
        rfl (by simp) rfl (by simp) (by simp)
    | none =>
    cases hr : recordArgs type with
    | some kv =>
      simp only [hu, hp, hr, bind_ok, pure_ok] at h
      obtain ⟨d, s₅, hd, rfl, rfl⟩ := h
      obtain ⟨i, hi, rfl⟩ := translateRecord_shape hd
      subst_vars
      exact DeclNames.one rfl hfresh rfl (b := []) (c := []) (dd := []) (e := []) rfl (by simp) (by simp)
        (by simp) (by simp) rfl (by simp) (by simp)
    | none =>
      simp only [hu, hp, hr, bind_ok, modify_ok, pure_ok] at h
      obtain ⟨_, s₅, hcheck, _, s₅', rfl, ty, s₆, hty, _, s₇, rfl, rfl, rfl⟩ := h
      obtain rfl := checkTypeParams_ok hcheck
      obtain ⟨rfl, -⟩ := isolated_ok hty
      subst_vars
      exact DeclNames.one rfl hfresh rfl (a := []) (c := []) (dd := []) (e := []) (by simp) rfl (by simp)
        (by simp) (by simp) rfl (by simp) (by simp)

/-- An import that names one more name binds what the shorter import binds,
when the new name is another one. -/
theorem enumBinding_import_cons {P : Eval.Program} {file x source : String} {sp : Span} {n : ImportName}
    {ns : List ImportName} {v : Option (List (String × String))} (hx : n.binding ≠ x)
    (h : Eval.enumBinding P file x (.import sp ns source) = some v) :
    Eval.enumBinding P file x (.import sp (n :: ns) source) = some v := by
  simp only [Eval.enumBinding] at h ⊢
  rw [List.find?_cons_of_neg (by simp [hx])]
  exact h

/-- One more name of an import: it was not declared, and it is declared after. -/
theorem importNames_cons {P : Eval.Program} {sp : Span} {n : ImportName} {ns : List ImportName}
    {source : String} {s s₄ s' : Ctx} (hfresh : s.taken n.binding = false)
    (hmono : ∀ x, s.taken x = true → s₄.taken x = true) (hbound : s₄.taken n.binding = true)
    (hfile : s₄.file = s.file)
    (hv : ∃ more, s₄.enumValues = s.enumValues ++ more ∧
      ∀ e ∈ more, Eval.enumBinding P s.file e.name (.import sp (n :: ns) source) = some (some e.members))
    (hx : ∃ more, s₄.enums = s.enums ++ more ∧ ∀ i ∈ more, i.exported = false)
    (ih : DeclNames P (.import sp ns source) s₄ s') : DeclNames P (.import sp (n :: ns) source) s s' where
  file := ih.file.trans hfile
  mono x hx := ih.mono x (hmono x hx)
  bound x hx := by
    simp only [boundNames, List.map_cons, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact ih.mono _ hbound
    · exact ih.bound x hx
  nodup := by
    simp only [boundNames, List.map_cons, List.nodup_cons]
    refine ⟨fun hm => ?_, ih.nodup⟩
    have := ih.fresh _ hm
    rw [hbound] at this
    cases this
  fresh x hx := by
    simp only [boundNames, List.map_cons, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact hfresh
    · cases h : s.taken x
      · rfl
      · have := ih.fresh x hx
        rw [hmono x h] at this
        cases this
  values := by
    obtain ⟨m₁, e₁, hv₁⟩ := hv
    obtain ⟨m₂, e₂, hv₂⟩ := ih.values
    refine ⟨m₁ ++ m₂, by rw [e₂, e₁, List.append_assoc], fun e he => ?_⟩
    rcases List.mem_append.mp he with he | he
    · exact hv₁ e he
    · have := hv₂ e he
      rw [hfile] at this
      have hne : n.binding ≠ e.name := by
        intro heq
        have hf := ih.fresh e.name (enumBinding_bound (by rw [this]; rfl))
        rw [← heq, hbound] at hf
        cases hf
      exact enumBinding_import_cons hne this
  exports := by
    obtain ⟨m₁, e₁, hx₁⟩ := hx
    obtain ⟨m₂, e₂, hx₂⟩ := ih.exports
    refine ⟨m₁ ++ m₂, by rw [e₂, e₁, List.append_assoc], fun i hi hex pairs hn => ?_⟩
    rcases List.mem_append.mp hi with hi | hi
    · rw [hx₁ i hi] at hex; cases hex
    · obtain ⟨_, _, hd, _⟩ := hx₂ i hi hex pairs hn
      cases hd

/-- An import: it declares each name that it names, and a string enum that it
imports without `type` is the value of its name. -/
theorem translateImport_names {P : Eval.Program} {sp : Span} {names : List ImportName} {source : String}
    {s s' : Ctx} {u : Unit} (hfe : EnumsResolve P s.fileExports) (h : translateImport sp names source s = .ok u s') :
    DeclNames P (.import sp names source) s s' := by
  unfold translateImport at h
  simp only [bind_ok, get_ok, orReject_ok] at h
  obtain ⟨c, s₁, ⟨rfl, rfl⟩, target, s₂, ⟨htarget, rfl⟩, iface, s₃, ⟨hiface, rfl⟩, hloop⟩ := h
  simp only [ite_state] at hloop
  split at hloop
  · simp at hloop
  rename_i hyear
  clear hyear
  simp only [pure_bind] at hloop
  induction names generalizing s₁ with
  | nil =>
    simp only [List.forM, pure_ok] at hloop
    obtain ⟨-, rfl⟩ := hloop
    exact ⟨rfl, fun _ h => h, by simp [boundNames], by simp [boundNames], by simp [boundNames],
      ⟨[], by simp, by simp⟩, ⟨[], by simp, by simp⟩⟩
  | cons n ns ih =>
    simp only [List.forM, bind_ok] at hloop
    obtain ⟨u₁, s₄, hstep, hloop⟩ := hloop
    unfold importName at hstep
    simp only [bind_ok] at hstep
    obtain ⟨u₂, s₅, htop, hstep⟩ := hstep
    obtain ⟨rfl, hfresh, -⟩ := declareImported_ok htop
    try simp only [ite_state] at hstep
    split at hstep
    · simp at hstep
    rename_i hal
    try simp only [pure_bind] at hstep
    split at hstep
    · -- A type: the functions and the enum values do not change.
      rename_i htype
      -- A type is not renamed, so it binds its own name.
      have hb : n.binding = n.name := by
        cases ha : n.alias with
        | none => simp [ImportName.binding, ha]
        | some a => simp [ha, htype] at hal
      cases hr : iface.resolve .type n.name with
      | none => simp [hr] at hstep
      | some k =>
      have hn := resolve_type_name hr
      cases k with
      | alias info =>
        simp only [hr, modify_ok] at hstep
        subst hstep
        have hn : info.name = n.name := hn
        have hrest := ih _ (by exact hfe) (by exact htarget) (by exact hiface) hloop
        refine importNames_cons hfresh ?_ ?_ (by rfl) ⟨[], by simp, by simp⟩ ⟨[], by simp, by simp⟩ hrest
        · exact (taken_grow (name := n.binding) (a := []) (c := []) (d := []) (e := []) (by simp) rfl (by simp) (by simp) (by simp) (by simp [hn, hb])).1
        · exact (taken_grow (name := n.binding) (a := []) (c := []) (d := []) (e := []) (by simp) rfl (by simp) (by simp) (by simp) (by simp [hn, hb])).2
      | enum info =>
        simp only [hr, modify_ok] at hstep
        subst hstep
        have hn : info.name = n.name := hn
        have hrest := ih _ (by exact hfe) (by exact htarget) (by exact hiface) hloop
        refine importNames_cons hfresh ?_ ?_ (by rfl) ⟨[], by simp, by simp⟩ ⟨_, rfl, by simp⟩ hrest
        · exact (taken_grow (name := n.binding) (a := []) (b := []) (d := []) (e := []) (by simp) (by simp) rfl (by simp) (by simp) (by simp [hn, hb])).1
        · exact (taken_grow (name := n.binding) (a := []) (b := []) (d := []) (e := []) (by simp) (by simp) rfl (by simp) (by simp) (by simp [hn, hb])).2
      | union info =>
        simp only [hr, modify_ok] at hstep
        subst hstep
        have hn : info.name = n.name := hn
        have hrest := ih _ (by exact hfe) (by exact htarget) (by exact hiface) hloop
        refine importNames_cons hfresh ?_ ?_ (by rfl) ⟨[], by simp, by simp⟩ ⟨[], by simp, by simp⟩ hrest
        · exact (taken_grow (name := n.binding) (a := []) (b := []) (c := []) (e := []) (by simp) (by simp) (by simp) rfl (by simp) (by simp [hn, hb])).1
        · exact (taken_grow (name := n.binding) (a := []) (b := []) (c := []) (e := []) (by simp) (by simp) (by simp) rfl (by simp) (by simp [hn, hb])).2
      | «interface» info =>
        simp only [hr, modify_ok] at hstep
        subst hstep
        have hn : info.name = n.name := hn
        have hrest := ih _ (by exact hfe) (by exact htarget) (by exact hiface) hloop
        refine importNames_cons hfresh ?_ ?_ (by rfl) ⟨[], by simp, by simp⟩ ⟨[], by simp, by simp⟩ hrest
        · exact (taken_grow (name := n.binding) (b := []) (c := []) (d := []) (e := []) rfl (by simp) (by simp) (by simp) (by simp) (by simp [hn, hb])).1
        · exact (taken_grow (name := n.binding) (b := []) (c := []) (d := []) (e := []) rfl (by simp) (by simp) (by simp) (by simp) (by simp [hn, hb])).2
      | function info => simp [hr] at hstep
      | constant info => simp [hr] at hstep
      | errorClass info => simp [hr] at hstep
      | «class» _ => exact absurd (resolve_mem (by decide) hr).2.2.1 (by simp [DeclarationKind.importable])
    · rename_i htype
      cases hr : iface.resolve .value n.name with
      | none =>
        simp only [hr] at hstep
        try simp only [ite_state] at hstep
        split at hstep
        · simp at hstep
        try simp only [pure_bind] at hstep
        split at hstep
        · simp at hstep
        · simp at hstep
      | some k =>
      rcases resolve_value_some hr with ⟨c, rfl, -, -⟩ | ⟨info, pairs, rfl, hse⟩ | ⟨fn, rfl, -, hn⟩ | ⟨k', rfl, -, -⟩
      · -- A constant: it records its name, and adds no enum value.
        simp only [hr] at hstep
        obtain ⟨ks, rfl⟩ := importConstant_ok hstep
        have hrest := ih _ (by exact hfe) (by exact htarget) (by exact hiface) hloop
        refine importNames_cons hfresh ?_ ?_ (by rfl) ⟨[], by simp, by simp⟩ ⟨[], by simp, by simp⟩ hrest
        · intro x hx
          simp only [Ctx.taken, List.contains_append, Bool.or_eq_true] at hx ⊢
          rcases hx with hx | hx
          · exact .inl hx
          · exact .inr (.inl hx)
        · simp [Ctx.taken]
      · -- A string enum: its value is the enum that the file exports.
        simp only [hr] at hstep
        try simp only [ite_state] at hstep
        split at hstep
        · simp at hstep
        try simp only [pure_bind] at hstep
        simp only [modify_ok] at hstep
        subst hstep
        obtain ⟨-, hn, -, hnamed⟩ := stringEnum_some hse
        have hl := hfe target iface hiface n.name info pairs hse
        have hrest := ih _ (by exact hfe) (by exact htarget) (by exact hiface) hloop
        refine importNames_cons hfresh ?_ ?_ (by rfl) ⟨_, rfl, fun e he => ?_⟩ ⟨_, rfl, by simp⟩ hrest
        · exact (taken_grow (name := n.binding) (a := []) (b := []) (d := []) (e := []) (by simp) (by simp) rfl (by simp) (by simp) (by simp [EnumInfo.rename])).1
        · exact (taken_grow (name := n.binding) (a := []) (b := []) (d := []) (e := []) (by simp) (by simp) rfl (by simp) (by simp) (by simp [EnumInfo.rename])).2
        simp only [List.mem_singleton] at he
        subst he
        have hnt : n.typeOnly = false := by simpa using htype
        simp [Eval.enumBinding, hnt, htarget, hl, hnamed]
      · simp only [hr] at hstep
        try simp only [ite_state] at hstep
        split at hstep
        · simp at hstep
        try simp only [pure_bind] at hstep
        split at hstep
        · simp at hstep
        try simp only [pure_bind] at hstep
        simp only [modify_ok] at hstep
        subst hstep
        have hrest := ih _ (by exact hfe) (by exact htarget) (by exact hiface) hloop
        refine importNames_cons hfresh ?_ ?_ (by rfl) ⟨[], by simp, by simp⟩ ⟨[], by simp, by simp⟩ hrest
        · exact (taken_grow (name := n.binding) (a := []) (b := []) (c := []) (d := []) (by simp) (by simp) (by simp)
            (by simp) rfl (by simp [FnInfo.rename])).1
        · exact (taken_grow (name := n.binding) (a := []) (b := []) (c := []) (d := []) (by simp) (by simp) (by simp)
            (by simp) rfl (by simp [FnInfo.rename])).2
      · -- An error class: it records its name, and adds no enum value.
        simp only [hr] at hstep
        try simp only [ite_state] at hstep
        split at hstep
        · simp at hstep
        try simp only [pure_bind] at hstep
        simp only [modify_ok] at hstep
        subst hstep
        have hrest := ih _ (by exact hfe) (by exact htarget) (by exact hiface) hloop
        refine importNames_cons hfresh ?_ ?_ (by rfl) ⟨[], by simp, by simp⟩ ⟨[], by simp, by simp⟩ hrest
        · intro x hx
          simp only [Ctx.taken, List.contains_append, Bool.or_eq_true] at hx ⊢
          rcases hx with hx | hx
          · exact .inl hx
          · exact .inr (.inl hx)
        · simp [Ctx.taken]

/-- An export list only checks the state: it adds no declaration and keeps the
state. -/
theorem translateExports_ok {thr : String → Bool} {cls : String → Option (Option ErrorCtor)}
    {classes : List ClassInfo} {sp : Span} {names : List ImportName} {source : Option String} {s s' : Ctx}
    {o : List IR.Decl} (h : translateDecl md thr cls guards classes (.exports sp names source) s = .ok o s') :
    o = [] ∧ s' = s := by
  simp only [translateDecl] at h
  simp only [bind_ok] at h
  obtain ⟨c, s₁, hg, h⟩ := h
  simp only [get, getThe, MonadStateOf.get, EStateM.get, EStateM.Result.ok.injEq] at hg
  obtain ⟨rfl, rfl⟩ := hg
  cases he : exportListError? s sp names source with
  | some pm => simp [he] at h
  | none =>
    simp only [he, pure_bind, pure_ok] at h
    exact ⟨h.1.symm, h.2.symm⟩

/-- Generated structure declarations introduce no IR function. -/
theorem functions_inlineStructs (infos : List StructInfo) :
    IR.functions (infos.map StructInfo.inlineDecl) = [] := by
  induction infos with
  | nil => rfl
  | cons info infos ih =>
    simpa only [List.map_cons, StructInfo.inlineDecl, IR.functions, List.filterMap_cons] using ih

/-- Interleaving generated structures preserves the original functions and
their order, even for an empty or shorter prefix schedule. -/
theorem functions_insertInlineDecls (decls : List (List IR.Decl)) (prefixes : List (List StructInfo)) :
    IR.functions (insertInlineDecls decls prefixes) = IR.functions decls.flatten := by
  induction decls generalizing prefixes with
  | nil => rfl
  | cons decl decls ih =>
    cases prefixes with
    | nil =>
      have htail := ih []
      simp only [IR.functions] at htail
      simp only [insertInlineDecls, IR.functions, List.filterMap_append, List.flatten_cons]
      rw [htail]
    | cons prefixDecls prefixes =>
      simp only [insertInlineDecls, IR.functions, List.filterMap_append, List.flatten_cons] at ih ⊢
      have hprefix := functions_inlineStructs prefixDecls
      simp only [IR.functions] at hprefix
      rw [hprefix, List.nil_append, ih]

/-- The first pass over the constants keeps the state, except for the list of
constants. -/
theorem prepareConstants_ok {m : Module} {classes : List ClassInfo} {s s' : Ctx} {u : Unit}
    (h : prepareConstants m classes s = .ok u s') : ∃ ks, s' = { s with constants := ks } := by
  unfold prepareConstants at h
  simp only [bind_ok, get_ok] at h
  obtain ⟨start, s₁, ⟨rfl, rfl⟩, h⟩ := h
  simp only [ite_state] at h
  split at h <;>
    first
    | (simp only [pure_ok] at h
       obtain ⟨-, rfl⟩ := h
       exact ⟨s₁.constants, rfl⟩)
    | (simp only [pure_bind, bind_ok, modify_ok, get_ok, set_ok] at h
       obtain ⟨_, _, rfl, _, _, -, _, _, ⟨rfl, rfl⟩, rfl⟩ := h
       exact ⟨_, rfl⟩)

def inlineStart (m : Module) (s : Ctx) : Ctx :=
  { s with
    borrows := Eval.moduleBorrows m ++ importBorrows s.fileExports s.file m
    inlinePrefixes := []
    inlineReserved := m.lines.flatMap fun line => line.2.flatten.filterMap fun
      | .ident name => some name
      | _ => none
    errorScope := m.decls
    importedClasses := importedErrorClasses s.fileExports s.file m
    liftedClasses := (throwingImports s.fileExports s.file m).flatMap fun f =>
      ((s.fileExports.lookup f).map (·.thrown)).getD []
    liftSources := throwingImports s.fileExports s.file m }

/-- Each parameter of a constructor translates to its name and its type,
with its `readonly` mark. -/
theorem translateCtorParam_ok {p : CtorParam} {s s' : Ctx} {x : String × Ty × Bool}
    (h : translateCtorParam p s = .ok x s') :
    x.1 = p.param.name ∧ x.2.2 = p.readonly ∧
      (p.readonly && ["message", "stack", "__proto__"].contains p.param.name) = false := by
  unfold translateCtorParam at h
  simp only [ite_state] at h
  split at h
  · simp at h
  · simp only [pure_bind, bind_ok, orReject_ok] at h
    obtain ⟨type, s₁, ⟨-, rfl⟩, pn, s₂, hpn, h⟩ := h
    obtain ⟨rfl, -⟩ := checkLocalName_ok hpn
    simp only [ite_state] at h
    split at h
    · simp at h
    · simp only [bind_ok] at h
      obtain ⟨ty, s₃, -, h⟩ := h
      simp only [pure_ok] at h
      obtain ⟨rfl, -⟩ := h
      refine ⟨rfl, rfl, ?_⟩
      simp_all

/-- The parameters of an error class, as translated, are the parameters of
its constructor: the same names, with the same `readonly` marks. -/
theorem ctorParams_shape : ∀ (ps : List CtorParam) (s s' : Ctx) (params : List (String × Ty × Bool)),
    ps.mapM translateCtorParam s = .ok params s' →
    params.map (fun x => (x.1, x.2.2)) = ps.map (fun p => (p.param.name, p.readonly)) ∧
      ps.all (fun p => !(p.readonly && ["message", "stack", "__proto__"].contains p.param.name)) = true
  | [], _, _, _, h => by
    simp only [List.mapM_nil, pure_ok] at h
    obtain ⟨rfl, -⟩ := h
    exact ⟨rfl, rfl⟩
  | p :: ps, s, s', params, h => by
    simp only [List.mapM_cons, bind_ok, pure_ok] at h
    obtain ⟨x, s₁, hx, xs, s₂, hxs, rfl, -⟩ := h
    obtain ⟨h1, h2, hsafe⟩ := translateCtorParam_ok hx
    obtain ⟨hshape, hrest⟩ := ctorParams_shape ps _ _ _ hxs
    constructor
    · simp [hshape, h1, h2]
    · simp only [List.all_cons, hsafe, Bool.not_false, hrest, Bool.and_self]

/-- `translateCtorParams` translates each parameter with `translateCtorParam`;
its other steps only check. -/
theorem translateCtorParams_shape {sp : Span} {name : String} {ps : List CtorParam} {s s' : Ctx}
    {params : List (String × Ty × Bool)} (h : translateCtorParams sp name ps s = .ok params s') :
    params.map (fun x => (x.1, x.2.2)) = ps.map (fun p => (p.param.name, p.readonly)) ∧
      ps.all (fun p => !(p.readonly && ["message", "stack", "__proto__"].contains p.param.name)) = true := by
  unfold translateCtorParams at h
  simp only [bind_ok, pure_ok] at h
  obtain ⟨_, _, -, params', _, hps, _, _, -, rfl, -⟩ := h
  exact ctorParams_shape ps _ _ _ hps

/-- What an error class does to the state: it adds itself to the error
classes and changes nothing else. Its name is new among them and is not a
global's, and its parameters are the constructor's. -/
theorem translateErrorClass_ok {sp : Span} {ex : Bool} {name : String} {ctor : Option ErrorCtor}
    {s s' : Ctx} {info : ClassInfo} (h : translateErrorClass sp ex name ctor s = .ok info s') :
    s' = { s with errorClasses := s.errorClasses ++ [info] } ∧ info.name = name ∧
      (∀ c ∈ s.errorClasses, c.name ≠ name) ∧ isGlobalName name = false ∧
      (Eval.ctorParams ctor).map (fun p => (p.param.name, p.readonly)) = info.params.map (fun x => (x.1, x.2.2)) ∧
      Eval.ctorName ctor = info.runtimeName ∧ Eval.errorCtorSupported ctor = true := by
  unfold translateErrorClass at h
  simp only [bind_ok, ite_state] at h
  obtain ⟨name', s₁, hname, h⟩ := h
  obtain ⟨rfl, rfl⟩ := checkName_ok hname
  split at h
  · simp only [bind_ok, reject_ne_ok, false_and, exists_false] at h
  simp only [pure_bind, bind_ok, get_ok, modify_ok, pure_ok] at h
  obtain ⟨u, s₂, htop, params, s₃, hparams, c, s₄, ⟨rfl, rfl⟩, u', s₅, rfl, rfl, rfl⟩ := h
  obtain ⟨rfl, -⟩ := declareTopLevel_ok htop
  obtain ⟨rfl, s₆, hparams⟩ := isolated_ok hparams
  refine ⟨rfl, rfl, declareTopLevel_classes htop, declareTopLevel_global htop, ?_⟩
  cases ctor with
  | none =>
    simp only [pure_ok] at hparams
    obtain ⟨rfl, -⟩ := hparams
    exact ⟨rfl, rfl, rfl⟩
  | some pm =>
    obtain ⟨ps, message, runtimeName⟩ := pm
    simp only [bind_ok, ite_state] at hparams
    obtain ⟨params', s₇, hps, hparams⟩ := hparams
    split at hparams
    · simp only [bind_ok, reject_ne_ok, false_and, exists_false] at hparams
    · split at hparams
      · simp only [bind_ok, get_ok, fuelLimit_ok] at hparams
        obtain ⟨_, _, ⟨rfl, rfl⟩, _, _, ⟨rfl, rfl⟩, code, s₈, -, hparams⟩ := hparams
        simp only [ite_state] at hparams
        split at hparams
        · simp only [pure_ok] at hparams
          obtain ⟨rfl, -⟩ := hparams
          obtain ⟨hshape, hsafe⟩ := translateCtorParams_shape hps
          exact ⟨hshape.symm, rfl, hsafe⟩
        · simp at hparams
      · simp only [bind_ok, reject_ne_ok, false_and, exists_false] at hparams

/-- What the error classes among `ds` do to the state: they add themselves to
the error classes, in order, and change nothing else. Each has a name that no
class before it has and that is not a global's, and its parameters are those
of its constructor, the first of its name among `ds`. -/
theorem errorClasses_ok : ∀ (ds : List Decl) (s s' : Ctx) (os : List (Option ClassInfo)),
    ds.mapM translateErrorClass? s = .ok os s' →
    s' = { s with errorClasses := s.errorClasses ++ os.filterMap id } ∧
      ∀ c ∈ os.filterMap id, c.name ∉ s.errorClasses.map (·.name) ∧ isGlobalName c.name = false ∧
        ∃ ctor, Eval.errorClassOfDecls c.name ds = some ctor ∧
          (Eval.ctorParams ctor).map (fun p => (p.param.name, p.readonly)) =
            (c.params.map fun x => (x.1, x.2.2)) ∧
          Eval.ctorName ctor = c.runtimeName ∧ Eval.errorCtorSupported ctor = true
  | [], s, s', os, h => by
    simp only [List.mapM_nil, pure_ok] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨by simp, by simp⟩
  | d :: ds, s, s', os, h => by
    simp only [List.mapM_cons, bind_ok, pure_ok] at h
    obtain ⟨o, s₁, ho, os', s₂, hos, rfl, rfl⟩ := h
    obtain ⟨rfl, hrest⟩ := errorClasses_ok ds s₁ s₂ os' hos
    cases d
    case errorClass sp ex n ctor =>
      simp only [translateErrorClass?, map_ok] at ho
      obtain ⟨info, hinfo, rfl⟩ := ho
      obtain ⟨rfl, hn, hnew, hglob, hshape, hruntime, hsafe⟩ := translateErrorClass_ok hinfo
      refine ⟨by simp, fun c hc => ?_⟩
      simp only [List.filterMap_cons, id_eq, List.mem_cons] at hc
      rcases hc with rfl | hc
      · refine ⟨fun hm => ?_, hn ▸ hglob, ctor, ?_, hshape, hruntime, ?_⟩
        · obtain ⟨c', hc', he⟩ := List.mem_map.mp hm
          exact hnew c' hc' (he.trans hn)
        · simp [Eval.errorClassOfDecls, hn]
        · exact hsafe
      · obtain ⟨hm, hg, ctor', hfind, hshape', hruntime', hsafe'⟩ := hrest c hc
        simp only [List.map_append, List.map_cons, List.map_nil, List.mem_append, List.mem_singleton,
          not_or] at hm
        refine ⟨hm.1, hg, ctor', ?_, hshape', hruntime', hsafe'⟩
        have hne : n ≠ c.name := by rw [← hn]; exact fun h => hm.2 h.symm
        simp [Eval.errorClassOfDecls, hne, hfind]
    all_goals
      simp only [translateErrorClass?, pure_ok] at ho
      obtain ⟨rfl, rfl⟩ := ho
      refine ⟨by simp, fun c hc => ?_⟩
      simp only [List.filterMap_cons, id_eq] at hc
      obtain ⟨hm, hg, ctor', hfind, hshape', hruntime', hsafe'⟩ := hrest c hc
      exact ⟨hm, hg, ctor', by simpa [Eval.errorClassOfDecls] using hfind, hshape', hruntime', hsafe'⟩

/-- Every error class in the declarations has a translated class record. -/
theorem errorClasses_complete : ∀ (ds : List Decl) (s s' : Ctx) (os : List (Option ClassInfo)),
    ds.mapM translateErrorClass? s = .ok os s' →
    ∀ name, (Eval.errorClassOfDecls name ds).isSome = true →
      ∃ c, some c ∈ os ∧ c.name = name
  | [], s, s', os, h => by
    simp only [List.mapM_nil, pure_ok] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [Eval.errorClassOfDecls]
  | d :: ds, s, s', os, h => by
    simp only [List.mapM_cons, bind_ok, pure_ok] at h
    obtain ⟨o, s₁, ho, os', s₂, hos, rfl, rfl⟩ := h
    intro name hsource
    cases d with
    | errorClass sp exported declared ctor =>
      simp only [Eval.errorClassOfDecls] at hsource
      by_cases hname : declared = name
      · simp [hname] at hsource
        simp only [translateErrorClass?, map_ok] at ho
        obtain ⟨info, hinfo, rfl⟩ := ho
        rcases translateErrorClass_ok hinfo with ⟨_, hinfoName, _, _, _, _, _⟩
        exact ⟨info, by simp, hinfoName.trans hname⟩
      · have htail : (Eval.errorClassOfDecls name ds).isSome = true := by
          simpa [hname] using hsource
        obtain ⟨c, hc, hcn⟩ := errorClasses_complete ds s₁ s₂ os' hos name htail
        exact ⟨c, List.mem_cons_of_mem _ hc, hcn⟩
    | _ =>
      simp only [Eval.errorClassOfDecls] at hsource
      obtain ⟨c, hc, hcn⟩ := errorClasses_complete ds s₁ s₂ os' hos name hsource
      exact ⟨c, List.mem_cons_of_mem _ hc, hcn⟩

/-- `translateErrorTypes` records the error classes of `m` and changes
nothing else; its output has no function. When no class was recorded before,
each class recorded is one that `m` declares, with the constructor's
parameters, and no two have one name. -/
theorem translateErrorTypes_ok {m : Module} {s s' : Ctx} {pre : List IR.Decl}
    (h : translateErrorTypes m s = .ok pre s') :
    s'.file = s.file ∧ s'.fileExports = s.fileExports ∧ s'.functions = s.functions ∧ s'.enums = s.enums ∧
      s'.enumValues = s.enumValues ∧ s'.borrows = s.borrows ∧ IR.functions pre = [] ∧
      (s.errorClasses = [] → ∀ c ∈ s'.errorClasses, isGlobalName c.name = false ∧
        ∃ ctor, Eval.errorClassOf m c.name = some ctor ∧
          (Eval.ctorParams ctor).map (fun p => (p.param.name, p.readonly)) =
            (c.params.map fun x => (x.1, x.2.2)) ∧
          Eval.ctorName ctor = c.runtimeName ∧ Eval.errorCtorSupported ctor = true) ∧
      (s.errorClasses = [] → ∀ name, isGlobalName name = true → Eval.errorClassOf m name = none) := by
  unfold translateErrorTypes at h
  simp only [bind_ok] at h
  obtain ⟨os, s₁, hos, h⟩ := h
  have hcomplete := errorClasses_complete m.decls s s₁ os hos
  obtain ⟨rfl, hcls⟩ := errorClasses_ok m.decls s s₁ os hos
  have hc : ∀ c ∈ ({ s with errorClasses := s.errorClasses ++ os.filterMap id } : Ctx).errorClasses,
      s.errorClasses = [] → isGlobalName c.name = false ∧
        ∃ ctor, Eval.errorClassOf m c.name = some ctor ∧
            (Eval.ctorParams ctor).map (fun p => (p.param.name, p.readonly)) =
              (c.params.map fun x => (x.1, x.2.2)) ∧
            Eval.ctorName ctor = c.runtimeName ∧ Eval.errorCtorSupported ctor = true := by
    intro c hc h0
    simp only [h0, List.nil_append] at hc
    exact (hcls c hc).2
  have hNoGlobal : s.errorClasses = [] → ∀ name, isGlobalName name = true →
      Eval.errorClassOf m name = none := by
    intro h0 name hg
    by_cases hsome : Eval.errorClassOf m name = none
    · exact hsome
    · have hdecl : (Eval.errorClassOf m name).isSome = true := Option.isSome_iff_ne_none.mpr hsome
      obtain ⟨c, hmem, hcn⟩ := hcomplete name (by simpa [Eval.errorClassOf] using hdecl)
      have hmem' : c ∈ List.filterMap id os := by
        exact List.mem_filterMap.mpr ⟨some c, hmem, rfl⟩
      have hglobal := (hcls c hmem').2
      rw [hcn] at hglobal
      simp [hg] at hglobal
  simp only [get_ok] at h
  obtain ⟨_, _, ⟨rfl, rfl⟩, h⟩ := h
  simp only [ite_state] at h
  split at h
  · simp only [pure_ok] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun h0 c hc' => hc c hc' h0, hNoGlobal⟩
  · simp only [bind_ok, pure_ok] at h
    obtain ⟨_, _, ⟨-, rfl⟩, u, s₂, htop, rfl, rfl⟩ := h
    obtain ⟨rfl, -⟩ := declareTopLevel_ok htop
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, by simp [IR.functions], fun h0 c hc' => hc c hc' h0, hNoGlobal⟩

/-- Placing the error types moves no function, because they have none. -/
theorem functions_placeErrorTypes (names : List String) {types : List IR.Decl}
    (h : IR.functions types = []) (ds : List IR.Decl) :
    IR.functions (placeErrorTypes names types ds) = IR.functions ds := by
  simp only [IR.functions] at h ⊢
  induction ds with
  | nil => simpa [placeErrorTypes] using h
  | cons d ds ih =>
    simp only [placeErrorTypes]
    split
    · simp only [List.filterMap_cons, ih]
    · split
      · simp [List.filterMap_cons, List.filterMap_append, h]
      · simp [List.filterMap_cons, List.filterMap_append, h]

/-- The check of the error classes keeps the state, and passes only when
both of its facts hold. -/
theorem checkClasses_ok {m : Module} {s₁ c s s' : Ctx} {u : Unit} (h : checkClasses m s₁ c s = .ok u s') :
    s' = s ∧ importedClassesAgree s₁.fileExports s₁.file m (s₁.errorClasses ++ s₁.importedClasses) = true ∧
      classExportsResolve c m = true := by
  unfold checkClasses at h
  split at h
  · rename_i ha
    rw [bind_ok] at h
    obtain ⟨_, s₂, h1, h2⟩ := h
    simp only [pure_ok] at h1
    obtain ⟨-, rfl⟩ := h1
    split at h2
    · rename_i hc
      simp only [pure_ok] at h2
      obtain ⟨-, rfl⟩ := h2
      exact ⟨rfl, ha, hc⟩
    · exact absurd h2 (reject_ne_ok _ _ _ _ _)
  · rw [bind_ok] at h
    obtain ⟨_, _, h1, -⟩ := h
    exact absurd h1 (reject_ne_ok _ _ _ _ _)

/-- Anonymous structures can change the output's type declarations, but not
its functions. Each runtime declaration still translates from the original
source tree. -/
theorem translateDecls_ok {m : Module} {s s' : Ctx} {ds : List IR.Decl}
    (h : translateDecls m s = .ok ds s') :
    importsKnown s'.fileExports s'.file m = true ∧ exportsFaithful s' m = true ∧
      classExportsResolve s' m = true ∧ ∃ shapes pre s₁ ks os,
      translateErrorTypes m { inlineStart m s with inlineStructs := shapes } = .ok pre s₁ ∧
      importedClassesAgree s₁.fileExports s₁.file m (s₁.errorClasses ++ s₁.importedClasses) = true ∧
      m.decls.mapM
        (translateDeclWithInline m (Eval.hoistThrows m) (fun n => (errorClassFrom s₁.fileExports s₁.file m n).map (·.2))
          (Eval.guardTests m) (s₁.errorClasses ++ s₁.importedClasses))
        { s₁ with constants := ks } = .ok os s' ∧
      IR.functions ds = IR.functions (pre ++ os.flatten) := by
  simp only [translateDecls, bind_ok, get_ok, modify_ok] at h
  obtain ⟨_, _, ⟨rfl, rfl⟩, _, _, rfl, h⟩ := h
  cases hd : duplicateExport? m with
  | some n => simp [hd] at h
  | none =>
    simp only [hd, pure_bind, bind_ok, get_ok] at h
    obtain ⟨_, c, herrors, _, _, ⟨rfl, rfl⟩, pre, s₁, hpre,
      _, _, ⟨rfl, rfl⟩, _, s₃, hprep, os, s₂, hos, _, _, ⟨rfl, rfl⟩, h⟩ := h
    obtain ⟨ks, rfl⟩ := prepareConstants_ok hprep
    split at h
    rotate_left
    · rw [bind_ok] at h
      obtain ⟨_, _, h, -⟩ := h
      exact absurd h (reject_ne_ok _ _ _ _ _)
    rename_i hk
    split at h
    rotate_left
    · rw [bind_ok] at h
      obtain ⟨_, _, h, -⟩ := h
      exact absurd h (reject_ne_ok _ _ _ _ _)
    rename_i hx
    rw [bind_ok] at h
    obtain ⟨_, _, hcheck, h⟩ := h
    obtain ⟨rfl, hagree, hcx⟩ := checkClasses_ok hcheck
    split at h
    rotate_left
    · rw [bind_ok] at h
      obtain ⟨_, _, h, -⟩ := h
      exact absurd h (reject_ne_ok _ _ _ _ _)
    split at h
    rotate_left
    · rw [bind_ok] at h
      obtain ⟨_, _, h, -⟩ := h
      exact absurd h (reject_ne_ok _ _ _ _ _)
    simp only [pure_ok] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨shapes, hshapes⟩ := prepareInlineErrors_ok m.decls herrors
    have hnone := (translateErrorTypes_ok hpre).2.2.2.2.2.2.1
    refine ⟨by simpa using hk, by simpa using hx, by simpa using hcx, shapes, pre, _, ks, os, ?_,
      by simpa using hagree, hos, ?_⟩
    · simpa only [hshapes, inlineStart] using hpre
    · simp only [hshapes, IR.functions, List.filterMap_append]
      have htypes := functions_inlineStructs shapes
      have hdecls := functions_insertInlineDecls os
      have hplace := fun names ds => functions_placeErrorTypes names hnone ds
      simp only [IR.functions] at htypes hdecls hplace hnone
      rw [htypes, List.nil_append, hplace, hdecls, hnone, List.nil_append]

/-- A translated file passed the check of its module constants. -/
theorem translateDecls_constants {m : Module} {s s' : Ctx} {ds : List IR.Decl}
    (h : translateDecls m s = .ok ds s') : constantsFaithful s.file m ds = true := by
  simp only [translateDecls, bind_ok, get_ok, modify_ok] at h
  obtain ⟨_, _, ⟨rfl, rfl⟩, _, _, rfl, h⟩ := h
  cases hd : duplicateExport? m with
  | some n => simp [hd] at h
  | none =>
    simp only [hd, pure_bind, bind_ok, get_ok] at h
    obtain ⟨_, c, -, _, _, ⟨rfl, rfl⟩, pre, s₁, -,
      _, _, ⟨rfl, rfl⟩, _, _, -, os, s₂, -, _, _, ⟨rfl, rfl⟩, h⟩ := h
    split at h
    rotate_left
    · rw [bind_ok] at h
      obtain ⟨_, _, h, -⟩ := h
      exact absurd h (reject_ne_ok _ _ _ _ _)
    split at h
    rotate_left
    · rw [bind_ok] at h
      obtain ⟨_, _, h, -⟩ := h
      exact absurd h (reject_ne_ok _ _ _ _ _)
    rw [bind_ok] at h
    obtain ⟨_, _, hcheck, h⟩ := h
    obtain ⟨rfl, -, -⟩ := checkClasses_ok hcheck
    split at h
    rotate_left
    · rw [bind_ok] at h
      obtain ⟨_, _, h, -⟩ := h
      exact absurd h (reject_ne_ok _ _ _ _ _)
    rename_i hcf
    split at h
    rotate_left
    · rw [bind_ok] at h
      obtain ⟨_, _, h, -⟩ := h
      exact absurd h (reject_ne_ok _ _ _ _ _)
    simp only [pure_ok] at h
    obtain ⟨rfl, rfl⟩ := h
    simpa using hcf

/-- A function of `c.withExports L` is one of `c`, exported there or named by
`L` without `type`. -/
theorem mem_withExports_functions {c : Ctx} {L : List ImportName} {g : FnInfo}
    (h : g ∈ (c.withExports L).functions) :
    ∃ f ∈ c.functions, g.name = f.name ∧ g.file = f.file ∧
      (g.exported = true → f.exported = true ∨ f.name ∈ (L.filter (!·.typeOnly)).map (·.name)) := by
  simp only [Ctx.withExports, List.mem_map] at h
  obtain ⟨f, hf, rfl⟩ := h
  refine ⟨f, hf, ?_⟩
  split
  · rename_i hm
    simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at hm
    exact ⟨rfl, rfl, fun _ => .inr hm.2⟩
  · exact ⟨rfl, rfl, .inl⟩

/-- A string enum of `c.withExports L` is one of `c`: an export list does not
export a string enum. -/
theorem mem_withExports_enums {c : Ctx} {L : List ImportName} {e : EnumInfo}
    (h : e ∈ (c.withExports L).enums) (hn : e.named.isSome = true) : e ∈ c.enums := by
  simp only [Ctx.withExports, List.mem_map] at h
  obtain ⟨f, hf, rfl⟩ := h
  by_cases hm : f.named.isNone = true
  · have hnone : f.named = none := Option.isNone_iff_eq_none.mp hm
    split at hn <;> simp [hnone] at hn
  · simp [hm, hf]

/-- A module constant adds at most itself to the constants, and writes one
constant of the output. -/
theorem translateConstant_ok {md : Module} {sp : Span} {ex : Bool} {d : VarDecl} {s s' : Ctx} {o : IR.Decl}
    (h : translateConstant md sp ex d s = .ok o s') :
    (∃ ks, s' = { s with constants := s.constants ++ ks }) ∧ ∃ n t v, o = .const n t v := by
  unfold translateConstant at h
  try simp only [ite_state] at h
  split at h <;> try (rw [bind_ok] at h; obtain ⟨_, _, h, -⟩ := h; exact absurd h (reject_ne_ok _ _ _ _ _))
  simp only [pure_bind, bind_ok, orReject_ok] at h
  obtain ⟨init, s₂, ⟨-, rfl⟩, h⟩ := h
  simp only [get_ok] at h
  obtain ⟨c, s₄, ⟨rfl, rfl⟩, h⟩ := h
  generalize constantInitError _ _ _ = r at h
  rcases r with _ | ⟨sp', msg'⟩
  rotate_left
  · simp only [bind_ok] at h
    obtain ⟨_, _, h, -⟩ := h
    exact absurd h (reject_ne_ok _ _ _ _ _)
  simp only at h
  generalize constTableError _ _ _ _ _ = r at h
  rcases r with _ | ⟨sp', msg'⟩
  rotate_left
  · simp only [bind_ok] at h
    obtain ⟨_, _, h, -⟩ := h
    exact absurd h (reject_ne_ok _ _ _ _ _)
  simp only at h
  split at h <;>
  · simp only [bind_ok] at h
    obtain ⟨_, s₅, h₅, name, s₆, hname, ⟨type, code⟩, s₇, hty, h⟩ := h
    first
    | obtain ⟨rfl, -⟩ := declareTopLevel_ok h₅
    | obtain ⟨rfl, -⟩ := isolated_ok h₅
    obtain ⟨rfl, rfl⟩ := checkName_ok hname
    obtain ⟨rfl, -⟩ := isolated_ok hty
    try split at h
    all_goals first
      | (simp only [modify_ok, pure_ok] at h
         obtain ⟨_, _, rfl, rfl, rfl⟩ := h
         exact ⟨⟨_, rfl⟩, _, _, _, rfl⟩)
      | (simp only [pure_ok] at h
         obtain ⟨rfl, rfl⟩ := h
         exact ⟨⟨[], by simp⟩, _, _, _, rfl⟩)

/-- Output constants have no functions. -/
theorem functions_consts (outs : List (String × Ty × IR.Expr)) :
    IR.functions (outs.map fun (name, type, value) => IR.Decl.const name type.lean value) = [] := by
  induction outs with
  | nil => rfl
  | cons a l ih => simp [IR.functions] at ih ⊢

/-- A destructuring module constant adds at most its names to the constants,
and writes only constants. -/
theorem translateDestructConstant_ok {md : Module} {sp : Span} {kind : VarKind} {pat : ArrayPattern ⊕ Expr}
    {type : Option TypeExpr} {init : Expr} {s s' : Ctx} {o : List IR.Decl}
    (h : translateDestructConstant md sp kind pat type init s = .ok o s') :
    (∃ ks, s' = { s with constants := s.constants ++ ks }) ∧ IR.functions o = [] := by
  unfold translateDestructConstant at h
  simp only [bind_ok] at h
  obtain ⟨outs, s₁, h₁, h⟩ := h
  obtain ⟨rfl, -⟩ := isolated_ok h₁
  simp only [get_ok] at h
  obtain ⟨c, s₂, ⟨rfl, rfl⟩, h⟩ := h
  split at h
  · simp only [bind_ok, modify_ok, pure_ok] at h
    obtain ⟨_, _, rfl, rfl, rfl⟩ := h
    exact ⟨⟨_, rfl⟩, functions_consts outs⟩
  · simp only [pure_bind, pure_ok] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨⟨[], by simp⟩, functions_consts outs⟩

/-- A top-level `const` or statement: it adds at most constants, and its
output has no functions. -/
theorem translateDecl_var {thr : String → Bool} {cls : String → Option (Option ErrorCtor)}
    {classes : List ClassInfo} {d : Decl} {s s' : Ctx} {o : List IR.Decl}
    (hd : (∃ sp v, d = .exportedVar sp v) ∨ ∃ st, d = .stmt st)
    (h : translateDecl md thr cls guards classes d s = .ok o s') :
    (∃ ks, s' = { s with constants := s.constants ++ ks }) ∧ IR.functions o = [] := by
  rcases hd with ⟨sp, v, rfl⟩ | ⟨st, rfl⟩
  · simp only [translateDecl, map_ok] at h
    obtain ⟨o', h₁, rfl⟩ := h
    obtain ⟨hk, n, t, v, rfl⟩ := translateConstant_ok h₁
    exact ⟨hk, rfl⟩
  · cases st
    all_goals try (simp [translateDecl] at h; done)
    · simp only [translateDecl, map_ok] at h
      obtain ⟨o', h₁, rfl⟩ := h
      obtain ⟨hk, n, t, v, rfl⟩ := translateConstant_ok h₁
      exact ⟨hk, rfl⟩
    · simp only [translateDecl] at h; exact translateDestructConstant_ok h
    · simp only [translateDecl] at h; exact translateDestructConstant_ok h

/-- What one declaration does to the state: it keeps the file and the
interfaces, adds its functions at the end, and keeps their names distinct. A
function that it adds as exported is one that it declares as exported. -/
theorem translateDecl_ok {thr : String → Bool} {cls : String → Option (Option ErrorCtor)}
    {classes : List ClassInfo} {d : Decl} {s s' : Ctx} {o : List IR.Decl}
    (h : translateDecl md thr cls guards classes d s = .ok o s') :
    s'.file = s.file ∧ s'.fileExports = s.fileExports ∧
      ∃ more, s'.functions = s.functions ++ more ∧
        ((s.functions.map (·.name)).Nodup → (s'.functions.map (·.name)).Nodup) ∧
        (∀ f ∈ more, f.exported = true → ∃ sp tps ps r b, d = .function sp true f.name tps ps r b) ∧
        (∀ f ∈ more, ((f.file = s.file ∧ f.declName = none) ∧ ∃ sp ex tps ps r b, d = .function sp ex f.name tps ps r b) ∨
          ∃ r ∈ declRefs s.file d, r.1 = f.name ∧
            ∃ i, s.fileExports.lookup r.2.file = some i ∧ ∃ g ∈ i.functions, g.name = r.2.name ∧ g.ref = f.ref) := by
  cases d with
  | «import» sp names source =>
    simp only [translateDecl, bind_ok, pure_ok] at h
    obtain ⟨u, s₁, h₁, rfl, rfl⟩ := h
    obtain ⟨⟨hf, -⟩, hi, more, hfns, hvia, hex, hnd⟩ := translateImport_ok h₁
    exact ⟨hf, hi, more, hfns, hnd, fun f hf' he => by simp [hex f hf'] at he,
      fun f hf' => .inr (hvia f hf')⟩
  | interface sp ex name tps fields =>
    simp only [translateDecl, map_ok] at h
    obtain ⟨o', h₁, rfl⟩ := h
    obtain ⟨⟨hf, -⟩, hi, hfns, -⟩ := translateInterface_ok h₁
    exact ⟨hf, hi, [], by simp [hfns], by simp [hfns], by simp, by simp⟩
  | typeAlias sp ex name tps type =>
    simp only [translateDecl, map_ok] at h
    obtain ⟨o', h₁, rfl⟩ := h
    obtain ⟨⟨hf, -⟩, hi, hfns, -⟩ := translateAlias_ok h₁
    exact ⟨hf, hi, [], by simp [hfns], by simp [hfns], by simp, by simp⟩
  | enum sp ex name members =>
    simp only [translateDecl, map_ok] at h
    obtain ⟨o', h₁, rfl⟩ := h
    obtain ⟨-, -, i, v, -, -, -, -, -, rfl⟩ := translateStringEnum_shape h₁
    exact ⟨rfl, rfl, [], by simp, by simp, by simp, by simp⟩
  | function sp ex name tps params ret body =>
    simp only [translateDecl, map_ok] at h
    obtain ⟨o', h₁, rfl⟩ := h
    obtain ⟨-, -, hf, hi, hfresh, f, hfns, hfile, hname, hex, -⟩ := translateFunction_ok h₁
    refine ⟨hf, hi, [f], hfns, fun hnd => ?_, ?_, ?_⟩
    · rw [hfns, List.map_append, List.nodup_append]
      refine ⟨hnd, by simp, ?_⟩
      intro a ha b hb
      simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
      subst hb
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp ha
      simpa [hname] using hfresh g hg
    · intro g hg he
      simp only [List.mem_singleton] at hg
      subst hg
      rw [hex] at he
      subst he
      exact ⟨sp, tps, params, ret, body, by rw [hname]⟩
    · intro g hg
      simp only [List.mem_singleton] at hg
      subst hg
      exact .inl ⟨hfile, sp, ex, tps, params, ret, body, by rw [hname]⟩
  | exports sp names source =>
    obtain ⟨rfl, rfl⟩ := translateExports_ok h
    exact ⟨rfl, rfl, [], by simp, id, by simp, by simp⟩
  | exportedVar sp decl =>
    obtain ⟨⟨ks, rfl⟩, -⟩ := translateDecl_var (.inl ⟨_, _, rfl⟩) h
    exact ⟨rfl, rfl, [], by simp, id, by simp, by simp⟩
  | errorClass _ _ _ _ =>
    simp only [translateDecl, bind_ok, modify_ok, pure_ok] at h
    obtain ⟨_, _, rfl, rfl, rfl⟩ := h
    exact ⟨rfl, rfl, [], by simp, id, by simp, by simp⟩
  | classDecl d => simp [translateDecl] at h
  | stmt st =>
    obtain ⟨⟨ks, rfl⟩, -⟩ := translateDecl_var (.inr ⟨_, rfl⟩) h
    exact ⟨rfl, rfl, [], by simp, id, by simp, by simp⟩

theorem translateDecl_borrows {thr : String → Bool}
    {cls : String → Option (Option ErrorCtor)}
    {classes : List ClassInfo} {d : Decl} {s s' : Ctx} {o : List IR.Decl}
    (h : translateDecl md thr cls guards classes d s = .ok o s') :
    s'.borrows = s.borrows := by
  cases d with
  | «import» sp names source =>
    simp only [translateDecl, bind_ok, pure_ok] at h
    obtain ⟨_, _, h, rfl, rfl⟩ := h
    exact (translateImport_ok h).1.2
  | interface sp ex name tps fields =>
    simp only [translateDecl, map_ok] at h
    obtain ⟨_, h, -⟩ := h
    exact (translateInterface_ok h).1.2
  | typeAlias sp ex name tps type =>
    simp only [translateDecl, map_ok] at h
    obtain ⟨_, h, -⟩ := h
    exact (translateAlias_ok h).1.2
  | function sp ex name tps params ret body =>
    simp only [translateDecl, map_ok] at h
    obtain ⟨_, h, -⟩ := h
    have he := (translateFunction_ok h).1
    exact congrArg (fun x => x.2.2.2.2.2.1) he
  | enum sp ex name members =>
    simp only [translateDecl, map_ok] at h
    obtain ⟨_, h, -⟩ := h
    obtain ⟨-, -, _, _, -, -, -, -, -, rfl⟩ := translateStringEnum_shape h
    rfl
  | exports sp names source =>
    obtain ⟨-, rfl⟩ := translateExports_ok h
    rfl
  | errorClass _ _ _ _ =>
    simp only [translateDecl, bind_ok, modify_ok, pure_ok] at h
    obtain ⟨_, _, rfl, rfl, rfl⟩ := h
    rfl
  | classDecl d => simp [translateDecl] at h
  | exportedVar sp decl =>
    obtain ⟨⟨ks, rfl⟩, -⟩ := translateDecl_var (.inl ⟨_, _, rfl⟩) h
    rfl
  | stmt st =>
    obtain ⟨⟨ks, rfl⟩, -⟩ := translateDecl_var (.inr ⟨_, rfl⟩) h
    rfl

/-- What one declaration does to the names and the string enums of the file. -/
theorem translateDecl_names {P : Eval.Program} {thr : String → Bool}
    {cls : String → Option (Option ErrorCtor)} {classes : List ClassInfo} {d : Decl} {s s' : Ctx}
    {o : List IR.Decl} (hfe : EnumsResolve P s.fileExports) (h : translateDecl md thr cls guards classes d s = .ok o s') :
    DeclNames P d s s' := by
  cases d with
  | «import» sp names source =>
    simp only [translateDecl, bind_ok, pure_ok] at h
    obtain ⟨u, s₁, h₁, rfl, rfl⟩ := h
    exact translateImport_names hfe h₁
  | interface sp ex name tps fields =>
    simp only [translateDecl, map_ok] at h
    obtain ⟨o', h₁, rfl⟩ := h
    exact translateInterface_names h₁
  | typeAlias sp ex name tps type =>
    simp only [translateDecl, map_ok] at h
    obtain ⟨o', h₁, rfl⟩ := h
    exact translateAlias_names h₁
  | enum sp ex name members =>
    simp only [translateDecl, map_ok] at h
    obtain ⟨o', h₁, rfl⟩ := h
    exact translateStringEnum_names h₁
  | exports sp names source =>
    obtain ⟨-, rfl⟩ := translateExports_ok h
    exact ⟨rfl, fun _ h => h, by simp [boundNames], by simp [boundNames], by simp [boundNames],
      ⟨[], by simp, by simp⟩, ⟨[], by simp, by simp⟩⟩
  | function sp ex name tps params ret body =>
    simp only [translateDecl, map_ok] at h
    obtain ⟨o', h₁, rfl⟩ := h
    exact translateFunction_names h₁
  | exportedVar sp decl =>
    obtain ⟨⟨ks, rfl⟩, -⟩ := translateDecl_var (.inl ⟨_, _, rfl⟩) h
    exact ⟨rfl, fun _ h => h, by simp [boundNames], by simp [boundNames], by simp [boundNames],
      ⟨[], by simp, by simp⟩, ⟨[], by simp, by simp⟩⟩
  | errorClass _ _ _ _ =>
    simp only [translateDecl, bind_ok, modify_ok, pure_ok] at h
    obtain ⟨_, _, rfl, rfl, rfl⟩ := h
    exact ⟨rfl, fun _ h => h, by simp [boundNames], by simp [boundNames], by simp [boundNames],
      ⟨[], by simp, by simp⟩, ⟨[], by simp, by simp⟩⟩
  | classDecl d => simp [translateDecl] at h
  | stmt st =>
    obtain ⟨⟨ks, rfl⟩, -⟩ := translateDecl_var (.inr ⟨_, rfl⟩) h
    exact ⟨rfl, fun _ h => h, by simp [boundNames], by simp [boundNames], by simp [boundNames],
      ⟨[], by simp, by simp⟩, ⟨[], by simp, by simp⟩⟩

/-- `R` holds for each pair of elements in the same place. -/
def Forall₂ {α β : Type} (R : α → β → Prop) : List α → List β → Prop
  | [], [] => True
  | a :: as, b :: bs => R a b ∧ Forall₂ R as bs
  | _, _ => False

/-- The output function `out` is the translation of the source function
`src`: the same name, the same parameters, and a body that the translator made
from the source body, in a scope of exactly the parameters, of functions of
`F` and of enum values of `E`. -/
def FnRelIn (F : List FnInfo) (E : List EnumValue) (C : List ClassInfo) (B : List (String × List Nat))
    (A : List ConstantInfo → List EnumValue → Bool) (file : String)
    (src : String × List String × Stmt)
    (out : String × List String × IR.Body) : Prop :=
  src.1 = out.1 ∧ src.2.1 = out.2.1 ∧ src.2.1.Nodup ∧
    (∃ tail Fu env c c', translateStatements Fu env tail (blockStatements src.2.2) c = .ok out.2.2 c' ∧
      FnValuesOk env out.2.2 ∧ (∀ g ∈ env.functions, g ∈ F) ∧ (∀ e ∈ env.enums, e ∈ E) ∧ (∀ k ∈ env.classes, k ∈ C) ∧
      (Eval.moduleTDZ (fun name => env.constants.any (·.name == name)) src.2.2 = false ∧
        Lexical.hazard src.2.1 src.2.2 = false) ∧
      A env.constants env.enums = true ∧ env.file = file ∧
      (((∀ x, env.has x = decide (x ∈ src.2.1)) ∧
        ((tail = .ret ∧ Stmt.ownsChangesBorrow B src.2.1 src.2.2 = true ∧ out.2.2.returnedState = none) ∨
          ∃ indices ps, tail = .state ps ∧ B.lookup src.1 = some indices ∧
            indices.mapM (src.2.1[·]?) = some ps ∧ out.2.2.returnedState = some ps)) ∨
        ∃ x indices ps, (∀ y, env.has y = decide (y ∈ x :: src.2.1)) ∧ x ∉ src.2.1 ∧ tail = .state (x :: ps) ∧
          B.lookup src.1 = some indices ∧ indices.mapM (src.2.1[·]?) = some ps ∧
          out.2.2.returnedState = some (x :: ps) ∧ src.2.2.borrowResult? = some x ∧
          Stmt.ownsChangesBorrow B src.2.1 src.2.2 = false))

theorem functions_append (a b : List IR.Decl) : IR.functions (a ++ b) = IR.functions a ++ IR.functions b :=
  List.filterMap_append

theorem Forall₂.mono {α β : Type} {R S : α → β → Prop} (h : ∀ a b, R a b → S a b) :
    ∀ {l₁ : List α} {l₂ : List β}, Forall₂ R l₁ l₂ → Forall₂ S l₁ l₂
  | [], [], _ => trivial
  | _ :: _, _ :: _, ⟨hab, hr⟩ => ⟨h _ _ hab, Forall₂.mono h hr⟩
  | [], _ :: _, h' | _ :: _, [], h' => h'.elim

/-- What a list of declarations does to the state, and how its functions
translate. -/
theorem decls_ok (P : Eval.Program) (thr : String → Bool) (cls : String → Option (Option ErrorCtor))
    (classes : List ClassInfo) :
    ∀ (ds : List Decl) (s s' : Ctx) (os : List (List IR.Decl)),
    EnumsResolve P s.fileExports →
    ds.mapM (translateDeclWithInline md thr cls guards classes) s = .ok os s' →
    s'.file = s.file ∧ s'.fileExports = s.fileExports ∧
      (∃ more, s'.functions = s.functions ++ more ∧
        (∀ f ∈ more, f.exported = true → ∃ sp tps ps r b, Decl.function sp true f.name tps ps r b ∈ ds) ∧
        ∀ f ∈ more, ((f.file = s.file ∧ f.declName = none) ∧ ∃ sp ex tps ps r b, Decl.function sp ex f.name tps ps r b ∈ ds) ∨
          ∃ r ∈ ds.flatMap (declRefs s.file), r.1 = f.name ∧
            ∃ i, s.fileExports.lookup r.2.file = some i ∧ ∃ g ∈ i.functions, g.name = r.2.name ∧ g.ref = f.ref) ∧
      ((s.functions.map (·.name)).Nodup → (s'.functions.map (·.name)).Nodup) ∧
      DeclsNames P ds s s' ∧
      Forall₂ (FnRelIn s'.functions s'.enumValues classes s.borrows
        (constantsAgree s.fileExports s.file md) s.file) (Eval.functionsIn thr cls guards ds)
        (IR.functions os.flatten)
  | [], s, s', os, _, h => by
    simp only [List.mapM_nil, pure_ok] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, rfl, ⟨[], by simp, by simp, by simp⟩, id, DeclsNames.nil P s,
      by simp [Eval.functionsIn, IR.functions]; trivial⟩
  | d :: ds, s, s', os, hfe, h => by
    simp only [List.mapM_cons, bind_ok, pure_ok] at h
    obtain ⟨o, s₁, h₁, os', s₂, h₂, rfl, rfl⟩ := h
    unfold translateDeclWithInline at h₁
    rw [EStateM.bind_eq (show (get : TM Ctx) s = .ok s s from rfl)] at h₁
    simp only [bind_ok, modify_ok, pure_ok] at h₁
    obtain ⟨_, prepared, hprepare, _, state, h₁, _, _, rfl, rfl, rfl⟩ := h₁
    obtain ⟨shapes, rfl⟩ := prepareInline_ok hprepare
    have hb₁ := translateDecl_borrows (s := { s with inlineStructs := shapes }) h₁
    obtain ⟨hf₁, hi₁, more₁, hfns₁, hnd₁, hex₁, hor₁⟩ :=
      translateDecl_ok (s := { s with inlineStructs := shapes }) h₁
    have hn := translateDecl_names (s := { s with inlineStructs := shapes }) hfe h₁
    let s₁ : Ctx :=
      { state with inlinePrefixes := state.inlinePrefixes ++ [state.inlineStructs.drop s.inlineStructs.length] }
    have hn₁ : DeclNames P d s s₁ :=
      ⟨hn.file, hn.mono, hn.bound, hn.nodup, hn.fresh, hn.values, hn.exports⟩
    obtain ⟨hf₂, hi₂, ⟨more₂, hfns₂, hex₂, hor₂⟩, hnd₂, hn₂, hrel⟩ :=
      decls_ok P thr cls classes ds s₁ s₂ os' (by rw [hi₁]; exact hfe) h₂
    rw [hb₁] at hrel
    have hA : constantsAgree s₁.fileExports s₁.file md = constantsAgree s.fileExports s.file md := by
      show constantsAgree state.fileExports state.file md = _
      rw [hi₁, hf₁]
    rw [hA, show s₁.file = s.file from hf₁] at hrel
    refine ⟨hf₂.trans hf₁, hi₂.trans hi₁, ⟨more₁ ++ more₂, by rw [hfns₂, hfns₁, List.append_assoc],
      ?_, ?_⟩, fun h => hnd₂ (hnd₁ h), DeclsNames.cons hn₁ hn₂, ?_⟩
    · intro f hf he
      rcases List.mem_append.mp hf with hf | hf
      · obtain ⟨sp, tps, ps, r, b, hd⟩ := hex₁ f hf he
        exact ⟨sp, tps, ps, r, b, by rw [hd]; exact List.mem_cons_self ..⟩
      · obtain ⟨sp, tps, ps, r, b, hd⟩ := hex₂ f hf he
        exact ⟨sp, tps, ps, r, b, List.mem_cons_of_mem _ hd⟩
    · intro f hf
      rcases List.mem_append.mp hf with hf | hf
      · rcases hor₁ f hf with ⟨hfl, sp, ex, tps, ps, r, b, hd⟩ | ⟨r, hr, hrest⟩
        · exact .inl ⟨hfl, sp, ex, tps, ps, r, b, by rw [hd]; exact List.mem_cons_self ..⟩
        · exact .inr ⟨r, by rw [List.flatMap_cons]; exact List.mem_append_left _ hr, hrest⟩
      · rcases hor₂ f hf with ⟨hfl, sp, ex, tps, ps, r, b, hd⟩ | ⟨r, hr, hrest⟩
        · exact .inl ⟨⟨hfl.1.trans hf₁, hfl.2⟩, sp, ex, tps, ps, r, b, List.mem_cons_of_mem _ hd⟩
        · refine .inr ⟨r, ?_, by rw [← hi₁]; exact hrest⟩
          rw [List.flatMap_cons, ← hf₁]
          exact List.mem_append_right _ hr
    · -- The functions of the head, then the rest.
      have hsub : ∀ g ∈ s₁.functions, g ∈ s₂.functions := fun g hg => by
        rw [hfns₂]; exact List.mem_append_left _ hg
      have hsubE : ∀ e ∈ s.enumValues, e ∈ s₂.enumValues := fun e he => by
        obtain ⟨m₁, e₁, -⟩ := hn₁.values
        obtain ⟨m₂, e₂, -⟩ := hn₂.values
        rw [e₂, e₁]; exact List.mem_append_left _ (List.mem_append_left _ he)
      cases d with
      | function sp ex name tps params ret body =>
        simp only [translateDecl, map_ok] at h₁
        obtain ⟨o', h₁, rfl⟩ := h₁
        obtain ⟨-, -, -, -, -, f, hfns, -, -, -, lp, r, out, rfl, hlp, hnd, tail, Fu, env, c, c', ht, hfvf, henv, henvE, henvC,
          henvK, henvF, htdz, hagr, hmode⟩ := translateFunction_ok h₁
        simp only [Eval.functionsIn, IR.functions, List.filterMap_cons, List.flatten_cons,
          List.singleton, List.cons_append, List.nil_append] at hrel ⊢
        refine ⟨⟨rfl, hlp.symm, hnd, ⟨tail, Fu, env, c, c', ht, hfvf, fun g hg => ?_, fun e he => ?_,
          fun k hk => by rwa [henvC] at hk, by rw [henvK]; exact htdz, by rw [henvK, henvE]; exact hagr, henvF, hmode⟩⟩, ?_⟩
        · rw [henv] at hg
          exact hsub g (by rw [hfns]; exact hg)
        · rw [henvE] at he
          exact hsubE e he
        · exact hrel
      | «import» sp names source =>
        simp only [translateDecl, bind_ok, pure_ok] at h₁
        obtain ⟨u, s₃, -, rfl, -⟩ := h₁
        simpa [Eval.functionsIn, IR.functions, List.filterMap_cons, List.flatten_cons, List.filterMap_append, List.singleton] using hrel
      | interface sp ex name tps fields =>
        simp only [translateDecl, map_ok] at h₁
        obtain ⟨o', h₁, rfl⟩ := h₁
        obtain ⟨-, -, -, n, tps', fs, rfl⟩ := translateInterface_ok h₁
        simpa [Eval.functionsIn, IR.functions, List.filterMap_cons, List.flatten_cons, List.filterMap_append, List.singleton] using hrel
      | typeAlias sp ex name tps type =>
        simp only [translateDecl, map_ok] at h₁
        obtain ⟨o', h₁, rfl⟩ := h₁
        obtain ⟨-, -, -, ⟨n, tps', t, rfl⟩ | ⟨n, ms, rfl⟩ | ⟨n, f, ps, rfl⟩ | ⟨n, tps', fs, rfl⟩⟩ :=
            translateAlias_ok h₁ <;>
          simpa [Eval.functionsIn, IR.functions, List.filterMap_cons, List.flatten_cons, List.filterMap_append, List.singleton] using hrel
      | exports sp names source =>
        obtain ⟨rfl, rfl⟩ := translateExports_ok h₁
        simpa [Eval.functionsIn, IR.functions, List.filterMap_cons, List.flatten_cons, List.filterMap_append, List.singleton] using hrel
      | enum sp ex name members =>
        simp only [translateDecl, map_ok] at h₁
        obtain ⟨o', h₁, rfl⟩ := h₁
        obtain ⟨-, rfl, -⟩ := translateStringEnum_shape h₁
        simpa [Eval.functionsIn, IR.functions, List.filterMap_cons, List.flatten_cons, List.filterMap_append, List.singleton] using hrel
      | exportedVar sp decl =>
        obtain ⟨-, hfo⟩ := translateDecl_var (.inl ⟨_, _, rfl⟩) h₁
        simp only [IR.functions] at hfo
        simpa [Eval.functionsIn, IR.functions, List.filterMap_cons, List.flatten_cons, List.filterMap_append, hfo] using hrel
      | errorClass _ _ _ _ =>
        simp only [translateDecl, bind_ok, modify_ok, pure_ok] at h₁
        obtain ⟨_, _, rfl, rfl, rfl⟩ := h₁
        simpa [Eval.functionsIn, IR.functions, List.filterMap_cons, List.flatten_cons, List.filterMap_append, List.singleton] using hrel
      | classDecl d => simp [translateDecl] at h₁
      | stmt st =>
        obtain ⟨-, hfo⟩ := translateDecl_var (.inr ⟨_, rfl⟩) h₁
        simp only [IR.functions] at hfo
        simpa [Eval.functionsIn, IR.functions, List.filterMap_cons, List.flatten_cons, List.filterMap_append, hfo] using hrel

theorem findSome_eq {α β : Type} {f : α → Option β} {x : β} :
    ∀ {l : List α}, (∃ a ∈ l, (f a).isSome) → (∀ a ∈ l, ∀ y, f a = some y → y = x) →
      l.findSome? f = some x
  | [], ⟨a, ha, _⟩, _ => by simp at ha
  | a :: l, hex, huniq => by
    simp only [List.findSome?_cons]
    cases hfa : f a with
    | some y => simp [huniq a (List.mem_cons_self ..) y hfa]
    | none =>
      simp only
      refine findSome_eq ?_ fun b hb y hy => huniq b (List.mem_cons_of_mem _ hb) y hy
      obtain ⟨b, hb, hsome⟩ := hex
      rcases List.mem_cons.mp hb with rfl | hb
      · rw [hfa] at hsome; simp at hsome
      · exact ⟨b, hb, hsome⟩

/-- The interfaces offer only functions that the program's files export,
directly or through re-exports. Re-exports pass through files of the
interfaces only, so as many steps as there are interfaces resolve each of
them. -/
def Faithful (p : Eval.Program) (ifaces : List (String × ModuleExports)) : Prop :=
  ∀ t i, ifaces.lookup t = some i → ∀ g ∈ i.functions, ∀ k, ifaces.length ≤ k →
    Eval.resolveExport p k t g.name = some g.ref

/-- The interfaces pass on what the borrow lists of the program's files say:
each function that an interface offers borrows what its own file's list says
for it, and its name is no string enum that the file exports. -/
def FaithfulB (p : Eval.Program) (ifaces : List (String × ModuleExports)) : Prop :=
  ∀ t i, ifaces.lookup t = some i → ∀ g ∈ i.functions,
    Eval.borrowAt p g.ref = g.borrow ∧ ∀ k, ifaces.length ≤ k → Eval.exportedEnum p k t g.name = none

/-- No constant that an interface offers resolves as a function of the
program, so an import of it borrows nothing. -/
def FaithfulK (p : Eval.Program) (ifaces : List (String × ModuleExports)) : Prop :=
  ∀ t i, ifaces.lookup t = some i → ∀ c ∈ i.constants, ∀ k, ifaces.length ≤ k →
    Eval.resolveExport p k t c.name = none

/-- No error class that an interface offers resolves as a function of the
program, so an import of it borrows nothing. -/
def FaithfulKX (p : Eval.Program) (ifaces : List (String × ModuleExports)) : Prop :=
  ∀ t i, ifaces.lookup t = some i → ∀ c ∈ i.classes, ∀ k, ifaces.length ≤ k →
    Eval.resolveExport p k t c.name = none

/-- The interfaces offer each error class as the interpreter resolves it: the
constructor that an import of a name finds is the one that the program's
export of that name reaches. -/
def FaithfulX (p : Eval.Program) (ifaces : List (String × ModuleExports)) : Prop :=
  ∀ t i, ifaces.lookup t = some i → ∀ name k, ifaces.length ≤ k →
    Eval.resolveExportErrorClass p k t name = i.errorClassCtor? name

def FaithfulC (p : Eval.Program) (ifaces : List (String × ModuleExports)) : Prop :=
  ∀ t i, ifaces.lookup t = some i → ∀ name k, ifaces.length ≤ k →
    Eval.resolveExportConstant p k t name = i.constantOrigin? name

theorem find?_constant_none {l : List ConstantInfo} {name : String} (h : name ∉ l.map (·.name)) :
    l.find? (·.name == name) = none := by
  rw [List.find?_eq_none]
  intro a ha he
  exact h (List.mem_map.mpr ⟨a, ha, by simpa using he⟩)

theorem constantOf_mem {m : Module} {name : String} {u : Unit}
    (h : Eval.constantOf m name = some u) : name ∈ constantCandidates m := by
  unfold Eval.constantOf at h
  split at h
  · rename_i hany
    obtain ⟨x, hx, hc⟩ := List.any_eq_true.mp hany
    simp only [constantCandidates, List.mem_flatMap]
    refine ⟨x, hx, ?_⟩
    have hn : name ∈ Eval.declNames x := by simpa using hc
    split
    · simp [Eval.declNames] at hn
    · exact hn
  · cases h

theorem importOf_mem {file : String} {m : Module} {name : String} {q : String × String}
    (h : importOf file m name = some q) : name ∈ constantCandidates m := by
  obtain ⟨x, hx, hf⟩ := List.exists_of_findSome?_eq_some h
  simp only [constantCandidates, List.mem_flatMap]
  refine ⟨x, hx, ?_⟩
  split at hf
  · obtain ⟨n, hn, -⟩ := Option.bind_eq_some_iff.mp hf
    have hn' := List.find?_some hn
    have hmem := List.mem_of_find?_eq_some hn
    simp only [Bool.and_eq_true, beq_iff_eq] at hn'
    simp only [List.mem_map]
    exact ⟨n, hmem, hn'.2⟩
  · simp at hf

theorem exportedConstant_mem {m : Module} {name o : String}
    (h : Eval.exportedConstant m name = some o) : name ∈ exportCandidates m := by
  simp only [exportCandidates, List.mem_flatMap]
  unfold Eval.exportedConstant at h
  split at h
  · rename_i hany
    obtain ⟨x, hx, hf⟩ := List.any_eq_true.mp hany
    refine ⟨x, hx, ?_⟩
    split at hf <;> simp_all
  · obtain ⟨x, hx, hf⟩ := List.exists_of_findSome?_eq_some h
    refine ⟨x, hx, ?_⟩
    split at hf
    · obtain ⟨n, hn, hf⟩ := List.exists_of_findSome?_eq_some hf
      split at hf
      · rename_i hc
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        exact List.mem_map.mpr ⟨n, hn, hc.1.2⟩
      · simp at hf
    · simp at hf

theorem reexportSource_mem {file : String} {m : Module} {name : String} {q : String × String}
    (h : Eval.reexportSource file m name = some q) : name ∈ exportCandidates m := by
  obtain ⟨x, hx, hf⟩ := List.exists_of_findSome?_eq_some h
  simp only [exportCandidates, List.mem_flatMap]
  refine ⟨x, hx, ?_⟩
  split at hf
  · obtain ⟨n, hn, -⟩ := Option.bind_eq_some_iff.mp hf
    have hn' := List.find?_some hn
    have hmem := List.mem_of_find?_eq_some hn
    simp only [Bool.and_eq_true, beq_iff_eq] at hn'
    exact List.mem_map.mpr ⟨n, hmem, hn'.2⟩
  · simp at hf

theorem resolveConstant_eq {P : Eval.Program} {ifaces : List (String × ModuleExports)} {file : String}
    {m : Module} {name : String} (hPm : P.lookup file = some m) (hC : FaithfulC P ifaces)
    (hlen : ifaces.length ≤ P.length)
    (hk : (importOf file m name).all (fun (t, _) => (ifaces.lookup t).isSome) = true) :
    Eval.resolveConstant ⟨P, file⟩ name = moduleConstantRef ifaces file m name := by
  unfold Eval.resolveConstant moduleConstantRef
  simp only [hPm, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
  split
  · rfl
  · show Option.bind (importOf file m name) _ = Option.bind (importOf file m name) _
    cases hq : importOf file m name with
    | none => rfl
    | some q =>
      obtain ⟨t, o⟩ := q
      rw [hq] at hk
      simp only [Option.all_some, Option.isSome_iff_exists] at hk
      obtain ⟨i, hi⟩ := hk
      simp only [Option.bind_some, hi]
      exact hC t i hi o _ hlen

theorem constantNames_of_agree {P : Eval.Program} {ifaces : List (String × ModuleExports)} {file : String}
    {m : Module} {env : Translate.Env} (hPm : P.lookup file = some m) (hC : FaithfulC P ifaces)
    (hlen : ifaces.length ≤ P.length)
    (h : constantsAgree ifaces file m env.constants env.enums = true) (hf : env.file = file) :
    ConstantNames ⟨P, file⟩ env := by
  simp only [constantsAgree, List.all_eq_true, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true,
    Option.isNone_iff_eq_none, Bool.not_eq_true'] at h
  have hlookup : ∀ name, Eval.resolveConstant ⟨P, file⟩ name =
      (env.constants.find? (·.name == name)).map ConstantInfo.ref := by
    intro name
    by_cases hn : name ∈ env.constants.map (·.name) ++ constantCandidates m
    · obtain ⟨⟨heq, hk⟩, -⟩ := h name hn
      rw [resolveConstant_eq hPm hC hlen hk, heq]
    · simp only [List.mem_append, not_or] at hn
      rw [find?_constant_none hn.1]
      unfold Eval.resolveConstant
      simp only [hPm, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
      cases hc : Eval.constantOf m name with
      | some d => exact absurd (constantOf_mem hc) hn.2
      | none =>
        simp only [Option.isSome_none, Bool.false_eq_true, ite_false]
        show Option.bind (importOf file m name) _ = none
        cases hq : importOf file m name with
        | none => rfl
        | some q => exact absurd (importOf_mem hq) hn.2
  refine ⟨hlookup, fun name hg => ?_, fun e he => ?_, hf⟩
  · rw [hlookup]
    cases hf : env.constants.find? (·.name == name) with
    | none => rfl
    | some k =>
      have hmem : name ∈ env.constants.map (·.name) ++ constantCandidates m := by
        have := List.find?_some hf
        exact List.mem_append_left _ (List.mem_map.mpr ⟨k, List.mem_of_find?_eq_some hf, by simpa using this⟩)
      obtain ⟨-, hor⟩ := h name hmem
      rw [hf] at hor
      simp_all
  · rw [hlookup]
    cases hf : env.constants.find? (·.name == e.name) with
    | none => rfl
    | some k =>
      have hmem : e.name ∈ env.constants.map (·.name) ++ constantCandidates m := by
        have := List.find?_some hf
        exact List.mem_append_left _ (List.mem_map.mpr ⟨k, List.mem_of_find?_eq_some hf, by simpa using this⟩)
      obtain ⟨-, hor⟩ := h e.name hmem
      rw [hf] at hor
      simp only [reduceCtorEq, false_or] at hor
      have := hor.2
      simp only [List.any_eq_false, beq_iff_eq] at this
      exact absurd rfl (this e he)

theorem faithfulC_new {P : Eval.Program} {ifaces : List (String × ModuleExports)} {file : String}
    {m : Module} {c : Ctx} (hPm : P.lookup file = some m) (hfile : c.file = file)
    (hifs : c.fileExports = ifaces) (hC : FaithfulC P ifaces) (h : constantExportsResolve c m = true)
    (k : Nat) (hk : ifaces.length ≤ k) (name : String) :
    Eval.resolveExportConstant P (k + 1) file name =
      ((c.ownConstantExports m ++ c.reexportedConstants m).find? (·.name == name)).map ConstantInfo.ref := by
  simp only [constantExportsResolve, List.all_eq_true, Bool.and_eq_true, beq_iff_eq,
    Bool.or_eq_true] at h
  by_cases hn : name ∈ (c.ownConstantExports m ++ c.reexportedConstants m).map (·.name) ++ exportCandidates m
  · obtain ⟨heq, hk'⟩ := h name hn
    rw [← heq]
    unfold exportedConstantRef
    simp only [Eval.resolveExportConstant, hPm, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
    cases ho : Eval.exportedConstant m name with
    | some own => simp [hfile]
    | none =>
      simp only [ho, Option.isSome_none, Bool.false_eq_true, false_or] at hk'
      simp only [hfile] at hk' ⊢
      cases hs : Eval.reexportSource file m name with
      | none => rfl
      | some q =>
        obtain ⟨t, o⟩ := q
        rw [hs] at hk'
        simp only [Option.all_some, Option.isSome_iff_exists, hifs] at hk'
        obtain ⟨i, hi⟩ := hk'
        simp only [Option.bind_some, hifs, hi]
        exact hC t i hi o k hk
  · simp only [List.mem_append, not_or] at hn
    rw [find?_constant_none hn.1]
    simp only [Eval.resolveExportConstant, hPm, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
    cases ho : Eval.exportedConstant m name with
    | some own => exact absurd (exportedConstant_mem ho) hn.2
    | none =>
      cases hs : Eval.reexportSource file m name with
      | none => simp
      | some q => exact absurd (reexportSource_mem hs) hn.2

theorem flatMap_congr' {α β : Type} {f g : α → List β} :
    ∀ {l : List α}, (∀ a ∈ l, f a = g a) → l.flatMap f = l.flatMap g
  | [], _ => rfl
  | a :: l, h => by
    simp only [List.flatMap_cons]
    rw [h a List.mem_cons_self, flatMap_congr' fun b hb => h b (List.mem_cons_of_mem _ hb)]

theorem filterMap_congr' {α β : Type} {f g : α → Option β} :
    ∀ {l : List α}, (∀ a ∈ l, f a = g a) → l.filterMap f = l.filterMap g
  | [], _ => rfl
  | a :: l, h => by
    simp only [List.filterMap_cons]
    rw [h a List.mem_cons_self, filterMap_congr' fun b hb => h b (List.mem_cons_of_mem _ hb)]

/-- The borrow list that the translator builds from the interfaces for the
imports of a file is the one that the spec reads from the program. -/
theorem importBorrows_eq {P : Eval.Program} {ifaces : List (String × ModuleExports)} {file : String}
    {m : Module} (hknown : importsKnown ifaces file m = true) (hfaith : Faithful P ifaces)
    (hB : FaithfulB P ifaces) (hE : FaithfulE P ifaces) (hK : FaithfulK P ifaces)
    (hKX : FaithfulKX P ifaces) (hlen : ifaces.length ≤ P.length) :
    Eval.importedBorrows P file m = importBorrows ifaces file m := by
  unfold Eval.importedBorrows importBorrows
  unfold importsKnown at hknown
  rw [List.all_eq_true] at hknown
  refine flatMap_congr' fun d hd => ?_
  have hk := hknown d hd
  cases d with
  | «import» sp names source =>
    simp only [List.all_eq_true] at hk
    refine filterMap_congr' fun n hn => ?_
    have hn' := hk n hn
    cases ht : importTarget ifaces file source n with
    | none => simp [ht] at hn'
    | some x =>
      unfold importTarget at ht
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at ht
      obtain ⟨target, htarget, i, hi, ht⟩ := ht
      cases hr : i.resolve .value n.name with
      | none => simp [hr] at ht
      | some k =>
      rcases resolve_value_some hr with ⟨c, rfl, hc, hcn⟩ | ⟨info, pairs, rfl, hse⟩ | ⟨g, rfl, hg, hgn⟩ | ⟨k', rfl, hk', hkn⟩
      · simp only [hr] at ht
        cases ht
        have hr := hK target i hi c hc P.length hlen
        rw [hcn] at hr
        simp [htarget, hr]
      · have he := hE target i hi n.name info pairs hse P.length hlen
        simp only [hr] at ht
        cases ht
        simp [htarget, he]
      · simp only [hr] at ht
        cases ht
        obtain ⟨hb, hne⟩ := hB target i hi g hg
        have hne := hne P.length hlen
        have hr := hfaith target i hi g hg P.length hlen
        rw [hgn] at hne hr
        cases hgb : g.borrow <;>
          simp [htarget, hne, hr, hb, hgb]
      · simp only [hr] at ht
        cases ht
        have hr := hKX target i hi k' hk' P.length hlen
        rw [hkn] at hr
        simp [htarget, hr]
  | _ => rfl

/-- A function that a declaration adds is named by a name that it binds. -/
theorem declRefs_bound {file : String} {d : Decl} {r : String × DeclRef} (h : r ∈ declRefs file d) :
    r.1 ∈ boundNames d := by
  cases d with
  | function sp ex name tps ps rt b =>
    simp only [declRefs, List.mem_singleton] at h
    subst h
    simp [boundNames]
  | «import» sp names source =>
    simp only [declRefs] at h
    split at h
    · obtain ⟨n, hn, rfl⟩ := List.mem_map.mp h
      simp only [boundNames, List.mem_map]
      exact ⟨n, (List.mem_filter.mp hn).1, rfl⟩
    · simp at h
  | _ => simp [declRefs] at h

/-- Each list that a list of lists joins has distinct elements when the join
does. -/
theorem nodup_of_mem_flatMap {α β : Type} {f : α → List β} :
    ∀ {l : List α}, (l.flatMap f).Nodup → ∀ a ∈ l, (f a).Nodup
  | [], _, a, ha => by simp at ha
  | b :: l, h, a, ha => by
    simp only [List.flatMap_cons, List.nodup_append] at h
    rcases List.mem_cons.mp ha with rfl | ha
    · exact h.1
    · exact nodup_of_mem_flatMap h.2.1 a ha

/-- A map with distinct results maps distinct elements apart. -/
theorem eq_of_nodup_map {α β : Type} {f : α → β} :
    ∀ {l : List α}, (l.map f).Nodup → ∀ {a b}, a ∈ l → b ∈ l → f a = f b → a = b
  | [], _, _, _, ha, _, _ => by simp at ha
  | c :: l, h, a, b, ha, hb, he => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at h
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · rfl
    · exact absurd he.symm (h.1 b hb')
    · exact absurd he (h.1 a ha')
    · exact eq_of_nodup_map h.2 ha' hb' he

/-- Every function that a file's translation knows is the one that a call of its
name runs in that file. The module binds each name once, so the declaration
that a function comes from is the only one that binds its name. -/
theorem module_resolves {p : Eval.Program} {file : String} {m : Module} (hp : p.lookup file = some m)
    {ifaces : List (String × ModuleExports)} (hfaith : Faithful p ifaces) (hlen : ifaces.length ≤ p.length)
    (hself : ifaces.lookup file = none) {F : List FnInfo} (hbn : (m.decls.flatMap boundNames).Nodup)
    (horig : ∀ f ∈ F, ((f.file = file ∧ f.declName = none) ∧ ∃ sp ex tps ps r b, Decl.function sp ex f.name tps ps r b ∈ m.decls) ∨
      ∃ r ∈ m.decls.flatMap (declRefs file), r.1 = f.name ∧
        ∃ i, ifaces.lookup r.2.file = some i ∧ ∃ g ∈ i.functions, g.name = r.2.name ∧ g.ref = f.ref) :
    ∀ f ∈ F, Eval.resolve ⟨p, file⟩ f.name = some f.ref := by
  intro f hf
  have hown_iff : ((Eval.functions m).any fun x => x.fst == f.name) = true ↔
      ∃ sp ex tps ps r b, Decl.function sp ex f.name tps ps r b ∈ m.decls := by
    simp only [List.any_eq_true, beq_iff_eq, Eval.functions, Eval.functionsIn, List.mem_filterMap]
    constructor
    · rintro ⟨⟨n, ps, b⟩, ⟨d, hd, hsel⟩, rfl⟩
      cases d <;> simp at hsel
      obtain ⟨rfl, -, rfl⟩ := hsel
      exact ⟨_, _, _, _, _, _, hd⟩
    · rintro ⟨sp, ex, tps, ps, r, b, hd⟩
      exact ⟨(f.name, ps.map (·.name), Eval.preparedBody (Eval.hoistThrows m) (Eval.errorClassOf m)
        (Eval.guardTests m) ps r b), ⟨_, hd, rfl⟩, rfl⟩
  unfold Eval.resolve
  simp only [hp, Option.bind_eq_bind, Option.bind_some]
  rcases horig f hf with ⟨hfl, hd⟩ | ⟨r, hr, hrn, i, hi, g, hg, hgn, hgr⟩
  · rw [if_pos (hown_iff.mpr hd)]
    simp [FnInfo.ref, hfl.1, hfl.2]
  obtain ⟨df, hdf, hrdf⟩ := List.mem_flatMap.mp hr
  have hbf : f.name ∈ boundNames df := hrn ▸ declRefs_bound hrdf
  have hres := hfaith _ _ hi g hg p.length hlen
  rw [hgn, hgr] at hres
  by_cases hown : ((Eval.functions m).any fun x => x.fst == f.name) = true
  · obtain ⟨sp, ex, tps, ps, r', b, hd⟩ := hown_iff.mp hown
    have := bound_unique hbn hdf hd hbf (by simp [boundNames])
    subst this
    simp only [declRefs, List.mem_singleton] at hrdf
    rw [hrdf] at hi
    rw [hself] at hi
    cases hi
  · rw [if_neg hown]
    -- The import that binds `f.name` is `df`, and in it the name is `r`'s.
    cases df with
    | function sp ex name tps ps r' b =>
      simp only [boundNames, List.mem_singleton] at hbf
      subst hbf
      exact absurd (hown_iff.mpr ⟨sp, ex, tps, ps, r', b, hdf⟩) hown
    | «import» sp names source =>
      simp only [declRefs] at hrdf
      split at hrdf
      · rename_i target htarget
        obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hrdf
        simp only [List.mem_filter, Bool.not_eq_eq_eq_not, Bool.not_true] at hn
        simp only at hrn hi hres ⊢
        have hnd : (names.map (·.binding)).Nodup := nodup_of_mem_flatMap hbn _ hdf
        -- The first value name of the import that binds `f.name` is `n`.
        have hfind : names.find? (fun n => !n.typeOnly && n.binding == f.name) = some n := by
          have hsome : (names.find? (fun n => !n.typeOnly && n.binding == f.name)).isSome :=
            List.find?_isSome.mpr ⟨n, hn.1, by simp at hn ⊢; exact ⟨hn.2, hrn⟩⟩
          obtain ⟨n', hn'⟩ := Option.isSome_iff_exists.mp hsome
          have hm := List.mem_of_find?_eq_some hn'
          have hp' := List.find?_some hn'
          simp at hp'
          rw [hn']
          congr 1
          exact eq_of_nodup_map hnd hm hn.1 (hp'.2.trans hrn.symm)
        rw [findSome_eq (l := m.decls) (x := (target, n.name)) ?ex ?uniq]
        · simpa using hres
        case ex =>
          exact ⟨_, hdf, by simp [hfind, htarget]⟩
        case uniq =>
          intro d hd y hy
          cases d with
          | «import» sp' names' source' =>
            simp only at hy
            obtain ⟨n', hn', hy⟩ := Option.bind_eq_some_iff.mp hy
            have hm := List.mem_of_find?_eq_some hn'
            have hp' := List.find?_some hn'
            simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, beq_iff_eq] at hp'
            have hbd : f.name ∈ boundNames (.import sp' names' source') := by
              simp only [boundNames, List.mem_map]
              exact ⟨n', hm, hp'.2⟩
            have := bound_unique hbn hd hdf hbd hbf
            cases this
            rw [hfind] at hn'
            cases hn'
            rw [htarget] at hy
            simp only [Option.map_some, Option.some.injEq] at hy
            exact hy.symm
          | _ => simp at hy
      · simp at hrdf
    | _ => simp [declRefs] at hrdf

/-- Every string enum whose members a file's code may read is the one that its
name reads in that file: the only declaration that binds the name binds it to
the enum. -/
theorem module_resolvesE {p : Eval.Program} {file : String} {m : Module} (hp : p.lookup file = some m)
    (hbn : (m.decls.flatMap boundNames).Nodup) {E : List EnumValue}
    (hE : ∀ e ∈ E, ∃ d ∈ m.decls, Eval.enumBinding p file e.name d = some (some e.members)) :
    ∀ e ∈ E, Eval.resolveEnum ⟨p, file⟩ e.name = some e.members := by
  intro e he
  obtain ⟨d, hd, hb⟩ := hE e he
  unfold Eval.resolveEnum
  simp only [hp, Option.bind_eq_bind, Option.bind_some]
  rw [findSome_eq (x := some e.members) ⟨d, hd, by rw [hb]; rfl⟩ ?_]
  · rfl
  · intro d' hd' y hy
    have := bound_unique hbn hd' hd (enumBinding_bound (by rw [hy]; rfl)) (enumBinding_bound (by rw [hb]; rfl))
    subst this
    rw [hb] at hy
    cases hy
    rfl

/-- The exported enum of a module, by its name, when the module binds each name
once. -/
theorem enumsOf_lookup {sp : Span} {name : String} {ms : List EnumMember} :
    ∀ {ds : List Decl}, (ds.flatMap boundNames).Nodup → Decl.enum sp true name ms ∈ ds →
      (Eval.enumsOf ⟨ds⟩ true).lookup name = some (ms.map fun x => (x.name, x.value))
  | [], _, h => by simp at h
  | d :: ds, hn, h => by
    simp only [List.flatMap_cons, List.nodup_append] at hn
    obtain ⟨-, hn₂, hdis⟩ := hn
    rcases List.mem_cons.mp h with rfl | h
    · simp [Eval.enumsOf]
    · have ih := enumsOf_lookup hn₂ h
      have hname : name ∉ boundNames d := fun hd =>
        hdis _ hd _ (List.mem_flatMap.mpr ⟨_, h, by simp [boundNames]⟩) rfl
      simp only [Eval.enumsOf] at ih ⊢
      cases d with
      | enum sp' ex' name' ms' =>
        have hne : (name == name') = false := by
          have : name ≠ name' := fun e => hname (by simp [boundNames, e])
          simpa using this
        cases ex'
        · simpa [List.filterMap_cons] using ih
        · simp only [List.filterMap_cons, Bool.true_or, ↓reduceIte, List.lookup, hne]
          exact ih
      | _ => simpa [List.filterMap_cons] using ih

/-! ### Programs -/

/-- The output function `out` is the translation of the source function `src`
of a program: the same key, the same parameters, and a body that the
translator made from the source body. Its scope binds exactly the parameters,
and each function it may call is the one that a call of that name runs in its
file. -/
def FnRelP (p : Eval.Program) (src : DeclRef × List String × Stmt)
    (out : DeclRef × List String × IR.Body) : Prop :=
  src.1 = out.1 ∧ src.2.1 = out.2.1 ∧ src.2.1.Nodup ∧
    (∃ tail Fu env c c', translateStatements Fu env tail (blockStatements src.2.2) c = .ok out.2.2 c' ∧
      (env.file = src.1.file ∧ FnValuesOk env out.2.2) ∧ Resolves ⟨p, src.1.file⟩ env ∧
      (Eval.moduleTDZ (fun name => env.constants.any (·.name == name)) src.2.2 = false ∧
        Lexical.hazard src.2.1 src.2.2 = false) ∧
      (((∀ x, env.has x = decide (x ∈ src.2.1)) ∧
        ((tail = .ret ∧
            Stmt.ownsChangesBorrow (Eval.borrowsOf ⟨p, src.1.file⟩) src.2.1 src.2.2 = true ∧
            out.2.2.returnedState = none) ∨
          ∃ indices ps, tail = .state ps ∧
            (Eval.borrowsOf ⟨p, src.1.file⟩).lookup src.1.name = some indices ∧
            indices.mapM (src.2.1[·]?) = some ps ∧ out.2.2.returnedState = some ps)) ∨
        ∃ x indices ps, (∀ y, env.has y = decide (y ∈ x :: src.2.1)) ∧ x ∉ src.2.1 ∧ tail = .state (x :: ps) ∧
          (Eval.borrowsOf ⟨p, src.1.file⟩).lookup src.1.name = some indices ∧
          indices.mapM (src.2.1[·]?) = some ps ∧ out.2.2.returnedState = some (x :: ps) ∧
          src.2.2.borrowResult? = some x ∧
          Stmt.ownsChangesBorrow (Eval.borrowsOf ⟨p, src.1.file⟩) src.2.1 src.2.2 = false))

theorem Forall₂.append {α β : Type} {R : α → β → Prop} :
    ∀ {a : List α} {b : List β} {c : List α} {d : List β},
      Forall₂ R a b → Forall₂ R c d → Forall₂ R (a ++ c) (b ++ d)
  | [], [], _, _, _, h => h
  | _ :: _, _ :: _, _, _, ⟨hab, h⟩, hcd => ⟨hab, Forall₂.append h hcd⟩
  | [], _ :: _, _, _, h, _ | _ :: _, [], _, _, h, _ => h.elim

theorem Forall₂.map {α β γ δ : Type} {R : α → β → Prop} {S : γ → δ → Prop} {f : α → γ} {g : β → δ}
    (h : ∀ x y, R x y → S (f x) (g y)) :
    ∀ {a : List α} {b : List β}, Forall₂ R a b → Forall₂ S (a.map f) (b.map g)
  | [], [], _ => trivial
  | _ :: _, _ :: _, ⟨hab, hr⟩ => ⟨h _ _ hab, Forall₂.map h hr⟩
  | [], _ :: _, h' | _ :: _, [], h' => h'.elim

theorem lookup_rel {p : Eval.Program} :
    ∀ {srcs : List (DeclRef × List String × Stmt)} {outs : List (DeclRef × List String × IR.Body)},
      Forall₂ (FnRelP p) srcs outs → ∀ {key : DeclRef} {ps : List String} {b : IR.Body},
        outs.lookup key = some (ps, b) →
        ∃ bS, srcs.lookup key = some (ps, bS) ∧ FnRelP p (key, ps, bS) (key, ps, b)
  | [], [], _, _, _, _, h => by simp at h
  | (n, ps', bS) :: srcs, (n', ps'', b') :: outs, ⟨⟨hn, hps, hrel⟩, hrest⟩, key, ps, b, h => by
    simp only at hn hps
    subst hn hps
    by_cases hk : key = n
    · subst hk
      simp only [List.lookup, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq] at h ⊢
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨bS, ⟨rfl, rfl⟩, rfl, rfl, hrel⟩
    · have : (key == n) = false := beq_eq_false_iff_ne.mpr hk
      simp only [List.lookup, this] at h ⊢
      exact lookup_rel hrest h
  | [], _ :: _, h, _, _, _, _ | _ :: _, [], h, _, _, _, _ => h.elim

theorem lookup_isSome {β : Type} (x : String) (l : List (String × β)) :
    (l.lookup x).isSome = decide (x ∈ l.map Prod.fst) := by
  rw [Bool.eq_iff_iff, List.lookup_isSome_iff]
  simp only [decide_eq_true_eq, List.mem_map, beq_iff_eq]
  exact ⟨fun ⟨p, hp, h⟩ => ⟨p, hp, h.symm⟩, fun ⟨p, hp, h⟩ => ⟨p, hp, h.symm⟩⟩

section Calls

variable {N : Type} [JSNumber N] [IR.Constants N]

/-- Every constant that a scope of the program resolves has, in the IR
table, the value that the interpreter reads for it. -/
def ProgramConstants (p : Eval.Program) : Prop :=
  ∀ file name ref, Eval.resolveConstant ⟨p, file⟩ name = some ref →
    Eval.constantValue (N := N) ⟨p, file⟩ ref = IR.Constants.values.lookup ref

theorem ProgramConstants.values {p : Eval.Program} (h : ProgramConstants (N := N) p)
    (file : String) (env : Translate.Env) : ConstantValues (N := N) ⟨p, file⟩ env :=
  fun _ _ hr => h _ _ _ hr

theorem scoped_params {m : Eval.Scope} {env : Translate.Env} {ps : List String} {vs : List (Val N)}
    (henv : ∀ x, env.has x = decide (x ∈ ps)) (hres : Resolves m env)
    (hcv : ConstantValues (N := N) m env) (hlen : ps.length = vs.length) :
    Scoped m env ((ps.zip vs).reverse) :=
  ⟨fun x => by
    rw [lookup_isSome, henv, List.map_reverse, List.map_fst_zip (by omega)]
    simp, hres, hcv⟩

variable (p : Eval.Program) (fs : List (DeclRef × List String × IR.Body))

mutual
theorem Forall₂.mem_right {α β : Type} {R : α → β → Prop} :
    ∀ {as : List α} {bs : List β}, Forall₂ R as bs → ∀ {b : β}, b ∈ bs → ∃ a ∈ as, R a b
  | [], [], _, _, hb => by simp at hb
  | a :: as, b' :: bs, ⟨hab, hr⟩, b, hb => by
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ⟨a, List.mem_cons_self .., hab⟩
    · obtain ⟨a', ha', hr'⟩ := Forall₂.mem_right hr hb
      exact ⟨a', List.mem_cons_of_mem _ ha', hr'⟩
  | [], _ :: _, h, _, _ | _ :: _, [], h, _, _ => h.elim

/-- A call of a function value of the program gives what the source's call
gives: the arrow function is in the body of a function of the program, whose
translation checked its output (`FnValuesOk`). -/
theorem calls_agree_apply (hrel : Forall₂ (FnRelP p) (Eval.functionsOf p) fs)
    (hpc : ProgramConstants (N := N) p) {fuel : Nat} (hc : CallsAgree (N := N) p fs fuel)
    {l : IR.FnLam} (hl : l ∈ IR.lamsOf fs) {captured : Eval.Env N} {vs : List (Val N)}
    {ρ : Eval.Env N} {v : Val N} (he : l.env captured vs = some ρ)
    (hv : IR.Expr.eval fs fuel ρ l.code = some v) :
    Eval.applyCallback ⟨p, l.file⟩ fuel captured (Eval.bindArgs l.params) l.body vs = some v := by
  obtain ⟨f, hf, hlf⟩ := List.mem_flatMap.mp hl
  obtain ⟨src, -, hR⟩ := Forall₂.mem_right hrel hf
  obtain ⟨-, -, -, tail, Fu, env, c, c', -, ⟨hfile, hok⟩, hres, -⟩ := hR
  obtain ⟨ctx, hag⟩ := hok l hlf
  have hlfile : l.file = src.1.file := (fnValueAgain_file hag).trans hfile
  rw [← hlfile] at hres
  exact fnValue_apply hc hres (ProgramConstants.values hpc _ _) hag he hv

/-- Every call of the output gives what the same call of the source gives,
for every fuel. -/
theorem calls_agree (hrel : Forall₂ (FnRelP p) (Eval.functionsOf p) fs)
    (hpc : ProgramConstants (N := N) p) :
    ∀ fuel, CallsAgree (N := N) p fs fuel
  | 0 => ⟨fun key vs v h => by simp [callO] at h, fun k hk => by omega, fun k hk => by omega, fun k hk => by omega,
    fun k hk => by omega, fun k hk => by omega⟩
  | fuel + 1 => by
    have hc : ∀ k ≤ fuel, CallsAgree (N := N) p fs k := fun k hk => calls_agree hrel hpc k
    constructor
    · intro key vs v h
      exact calls_agree_ordinary hrel hpc fuel hc key vs v h
    · intro k hk key ps b indices params vs after hl hp hstate hlen hex
      have hsame : k = fuel := by omega
      subst k
      obtain ⟨bS, hlS, -, -, hnd, tail, F, env, ctx, ctx', htr, -, hres, -, hmode⟩ := lookup_rel hrel hl
      have hsim := (stmts_sound ⟨p, key.file⟩ fs F fuel hc).1 _ _ _ _ _ _ htr
      rcases hmode with ⟨henv, hmode⟩ | ⟨x, is, qs, -, hx, -, -, -, hreturned, -⟩
      rotate_left
      · have heq : params = x :: qs := by simpa [hstate] using hreturned
        exact absurd (mapM_getElem?_mem hp x (by simp [heq])) hx
      obtain ⟨htail, new, out, mod, hend, ha, hn, ho, hf, hkp⟩ :=
        (hsim _ _ (fun _ => rfl) (scoped_params henv hres (ProgramConstants.values hpc _ _) hlen)).2 false after hex
      rcases hmode with ⟨rfl, hown, -⟩ | ⟨is, qs, rfl, hsig, hparams, hreturned⟩
      · simp [Tail.isRet] at htail
      · have heq : params = qs := by simpa [hstate] using hreturned
        subst qs
        have hi : is = indices := mapM_getElem?_inj hnd hparams hp
        subst is
        have hmod : ∀ q ∈ params, mod.lookup q = after.lookup q := by
          intro q hq
          have hhas : env.has q = true := by
            rw [henv]
            exact decide_eq_true (mapM_getElem?_mem hp q hq)
          rw [← ha q, lookup_append_fresh mod (fun r hr => ?_)]
          intro he
          have := ho r hr
          rw [he, hhas] at this
          contradiction
        have hnew : ∀ q ∈ params, ∀ r ∈ new, r.1 ≠ q := by
          intro q hq r hr he
          have hhas : env.has q = true := by
            rw [henv]
            exact decide_eq_true (mapM_getElem?_mem hp q hq)
          have hx := hn r hr
          rw [he, hhas] at hx
          contradiction
        have hrun : Eval.exec ⟨p, key.file⟩ fuel (ps.zip vs).reverse (blockStatements bS) =
            some (.normal (new ++ mod)) := hend
        rcases blockStatements_eq bS with hb | ⟨sp, ss, rfl, hb⟩
        · rw [hb, exec_single] at hrun
          exact ⟨bS, new ++ mod, hlS, hsig, hrun, fun q hq => by
            rw [lookup_append_fresh mod (hnew q hq)]; exact hmod q hq⟩
        · rw [hb] at hrun
          refine ⟨.block sp ss, mod, hlS, hsig, ?_, hmod⟩
          rw [execStmt_block, hrun]
          simp [hf.length]
    · intro k hk key ps b indices params vs t hl hp hstate hlen hex
      have hsame : k = fuel := by omega
      subst k
      obtain ⟨bS, hlS, -, -, hnd, tail, F, env, ctx, ctx', htr, -, hres, -, hmode⟩ := lookup_rel hrel hl
      have hsim := (stmts_sound ⟨p, key.file⟩ fs F fuel hc).1 _ _ _ _ _ _ htr
      rcases hmode with ⟨henv, ⟨rfl, hown, hnone⟩ | ⟨is, qs, rfl, hsig, hparams, hreturned⟩⟩ |
          ⟨x, is, qs, -, hx, -, -, -, hreturned, -⟩
      · simp [hnone] at hstate
      · have hrun := (hsim _ _ (fun _ => rfl) (scoped_params henv hres (ProgramConstants.values hpc _ _) hlen)).1 _ hex
        have heq : params = qs := by simpa [hstate] using hreturned
        subst qs
        have hi : is = indices := mapM_getElem?_inj hnd hparams hp
        subst is
        exact ⟨bS, hlS, hsig, block_ret ⟨p, key.file⟩ fuel bS hrun⟩
      · have heq : params = x :: qs := by simpa [hstate] using hreturned
        exact absurd (mapM_getElem?_mem hp x (by simp [heq])) hx
    · intro k hk key ps b indices params r vs after hl hp hstate hr hlen hex
      have hsame : k = fuel := by omega
      subst k
      obtain ⟨bS, hlS, -, -, hnd, tail, F, env, ctx, ctx', htr, -, hres, -, hmode⟩ := lookup_rel hrel hl
      have hsim := (stmts_sound ⟨p, key.file⟩ fs F fuel hc).1 _ _ _ _ _ _ htr
      rcases hmode with ⟨-, ⟨rfl, -, hrs⟩ | ⟨is, qs, rfl, -, hparams, hreturned⟩⟩ |
          ⟨x, is, qs, henv, -, rfl, hsig, hparams, hreturned, hresult, hown⟩
      · simp [hrs] at hstate
      · have heq : qs = r :: params := by simpa [hstate] using hreturned.symm
        exact absurd (mapM_getElem?_mem hparams r (by simp [heq])) hr
      have heq : r = x ∧ params = qs := by simpa [hstate] using hreturned
      obtain ⟨rfl, rfl⟩ := heq
      have hi : is = indices := mapM_getElem?_inj hnd hparams hp
      subst is
      have hz : (ps.zip vs).map Prod.fst = ps := List.map_fst_zip (by omega)
      have hsc : Scoped ⟨p, key.file⟩ env ((r, (.undefined : Val N)) :: (ps.zip vs).reverse) :=
        ⟨fun n => by
          rw [lookup_isSome, henv]
          simp [List.map_reverse, hz], hres, ProgramConstants.values hpc _ _⟩
      obtain ⟨htail, new, out, mod, hend, ha, hn, ho, hf, hkp⟩ :=
        (hsim _ _ (fun _ => rfl) hsc).2 false after hex
      have hmod : ∀ q ∈ r :: params, mod.lookup q = after.lookup q := by
        intro q hq
        have hhas : env.has q = true := by
          rw [henv]
          simp only [List.mem_cons] at hq ⊢
          rcases hq with rfl | hq
          · simp
          · exact decide_eq_true (.inr (mapM_getElem?_mem hp q hq))
        rw [← ha q, lookup_append_fresh mod (fun r hr => ?_)]
        intro he
        have := ho r hr
        rw [he, hhas] at this
        contradiction
      have hnew : ∀ q ∈ r :: params, ∀ r ∈ new, r.1 ≠ q := by
        intro q hq r hr he
        have hhas : env.has q = true := by
          rw [henv]
          simp only [List.mem_cons] at hq ⊢
          rcases hq with rfl | hq
          · simp
          · exact decide_eq_true (.inr (mapM_getElem?_mem hp q hq))
        have hx := hn r hr
        rw [he, hhas] at hx
        contradiction
      have hrun : Eval.exec ⟨p, key.file⟩ fuel ((r, .undefined) :: (ps.zip vs).reverse) (blockStatements bS) =
          some (.normal (new ++ mod)) := hend
      rcases blockStatements_eq bS with hb | ⟨sp, ss, rfl, hb⟩
      · rw [hb, exec_single] at hrun
        exact ⟨bS, new ++ mod, hlS, hsig, hresult, hown, hrun, fun q hq => by
          rw [lookup_append_fresh mod (hnew q hq)]; exact hmod q hq⟩
      · rw [hb] at hrun
        refine ⟨.block sp ss, mod, hlS, hsig, hresult, hown, ?_, hmod⟩
        rw [execStmt_block, hrun]
        simp [hf.length]
    · intro k hk key ps b indices params r vs t hl hp hstate hr hlen hex
      have hsame : k = fuel := by omega
      subst k
      obtain ⟨bS, hlS, -, -, hnd, tail, F, env, ctx, ctx', htr, -, hres, -, hmode⟩ := lookup_rel hrel hl
      have hsim := (stmts_sound ⟨p, key.file⟩ fs F fuel hc).1 _ _ _ _ _ _ htr
      rcases hmode with ⟨-, ⟨rfl, -, hrs⟩ | ⟨is, qs, rfl, -, hparams, hreturned⟩⟩ |
          ⟨x, is, qs, henv, -, rfl, hsig, hparams, hreturned, hresult, hown⟩
      · simp [hrs] at hstate
      · have heq : qs = r :: params := by simpa [hstate] using hreturned.symm
        exact absurd (mapM_getElem?_mem hparams r (by simp [heq])) hr
      have heq : r = x ∧ params = qs := by simpa [hstate] using hreturned
      obtain ⟨rfl, rfl⟩ := heq
      have hi : is = indices := mapM_getElem?_inj hnd hparams hp
      subst is
      have hz : (ps.zip vs).map Prod.fst = ps := List.map_fst_zip (by omega)
      have hsc : Scoped ⟨p, key.file⟩ env ((r, (.undefined : Val N)) :: (ps.zip vs).reverse) :=
        ⟨fun n => by
          rw [lookup_isSome, henv]
          simp [List.map_reverse, hz], hres, ProgramConstants.values hpc _ _⟩
      have hrun := (hsim _ _ (fun _ => rfl) hsc).1 _ hex
      exact ⟨bS, hlS, hsig, hresult, hown, block_ret ⟨p, key.file⟩ fuel bS hrun⟩
    · intro k hk l hl captured vs ρ v he hv
      have hsame : k = fuel := by omega
      subst k
      exact calls_agree_apply hrel hpc (hc fuel (Nat.le_refl _)) hl he hv

theorem calls_agree_ordinary
    (hrel : Forall₂ (FnRelP p) (Eval.functionsOf p) fs) (hpc : ProgramConstants (N := N) p) (fuel : Nat)
    (hc : ∀ k ≤ fuel, CallsAgree (N := N) p fs k) :
    ∀ key vs v, callO (N := N) fs (fuel + 1) key vs = some v → callS p (fuel + 1) key vs = some v := by
    intro key vs v h
    simp only [callO] at h
    cases hl : fs.lookup key with
    | none => simp [hl] at h
    | some pb =>
      obtain ⟨ps, b⟩ := pb
      simp only [hl, Option.bind_eq_bind, Option.bind_some] at h
      split at h
      · simp at h
      · rename_i hlen
        split at h
        · simp at h
        rename_i hnostate
        cases hb : IR.Body.exec fs fuel (ps.zip vs).reverse b with
        | none => simp [hb] at h
        | some o =>
          cases o with
          | normal _ | brk _ | cont _ => simp [hb] at h
          | ret w =>
            simp [hb] at h
            subst h
            obtain ⟨bS, hlS, -, -, -, tail, F, env, ctx, ctx', htr, -, hres, htdz, hmode⟩ := lookup_rel hrel hl
            have hlen' : ps.length = vs.length := by simpa using hlen
            have hsim := (stmts_sound ⟨p, key.file⟩ fs F fuel hc).1 _ _ _ _ _ _ htr
            rcases hmode with ⟨henv, ⟨rfl, hown, -⟩ | ⟨i, n, rfl, hsig, hp, hstate⟩⟩ |
                ⟨x, i, n, -, -, -, -, -, hstate, -⟩
            · have hex := (hsim _ _ (fun _ => rfl) (scoped_params henv hres (ProgramConstants.values hpc _ _) hlen')).1 w hb
              have hst := block_ret ⟨p, key.file⟩ fuel bS hex
              simp [callS, hlS, hlen', hst, hown, ConstantNames.moduleTDZ hres.2.2.2.2 htdz.1, Lexical.scopedFn, htdz.2]
            · simp [hstate] at hnostate
            · simp [hstate] at hnostate
end

end Calls

/-- The translation of a program, file by file. Each file's translation starts
with no functions, no literal unions, no enum values and no error classes,
and with the interfaces of the files before it. -/
inductive ProgramTranslation :
    Eval.Program → List (String × List IR.Decl) → List (String × ModuleExports) → Prop
  | nil : ProgramTranslation [] [] []
  | snoc {p : Eval.Program} {outs : List (String × List IR.Decl)} {ifaces : List (String × ModuleExports)}
      {file : String} {m : Module} {decls : List IR.Decl} {start finish : Ctx}
      (usesNumber : Bool) (numberVar : String) :
      ProgramTranslation p outs ifaces → start.file = file →
      (start.functions, start.enums, start.enumValues, start.errorClasses) = ([], [], [], []) →
      start.fileExports = ifaces → translateDecls m start = .ok decls finish →
      ProgramTranslation (p ++ [(file, m)]) (outs ++ [(file, decls)])
        (ifaces ++ [(file, (finish.withExports (exportListed m)).moduleExports usesNumber numberVar (reexportListed m) m)])

theorem lookup_append_some {β : Type} {k : String} {b : β} {l l' : List (String × β)}
    (h : l.lookup k = some b) : (l ++ l').lookup k = some b := by
  rw [List.lookup_append, h]; rfl

theorem lookup_none_of_not_mem {β : Type} {k : String} {l : List (String × β)}
    (h : k ∉ l.map Prod.fst) : l.lookup k = none := by
  rw [List.lookup_eq_none_iff]
  intro p hp
  simp only [bne_iff_ne, ne_eq]
  rintro rfl
  exact h (List.mem_map_of_mem hp)

theorem lookup_append_none {β : Type} {k : String} {l l' : List (String × β)}
    (h : k ∉ l.map Prod.fst) : (l ++ l').lookup k = l'.lookup k := by
  rw [List.lookup_append, lookup_none_of_not_mem h]; rfl

theorem lookup_append_mem {β : Type} {k : String} {l l' : List (String × β)}
    (h : k ∈ l.map Prod.fst) : (l ++ l').lookup k = l.lookup k := by
  rw [List.lookup_append]
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (by rw [lookup_isSome]; simpa using h)
  rw [hb]; rfl

/-- A function that a file exports itself: the function that it exports
under its name, declared in the file. -/
theorem mem_ownExports {c : Ctx} {m : Module} {g : FnInfo} (h : g ∈ c.ownExports m) :
    ∃ own, Eval.exportedFunction m g.name = some own ∧ g.file = c.file ∧ g.ref = ⟨c.file, own⟩ := by
  simp only [Ctx.ownExports, List.mem_filterMap, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨name, -, own, hown, f, hf, hg⟩ := h
  simp only [Option.some.injEq] at hg
  subst hg
  have hp := List.find?_some hf
  simp only [Bool.and_eq_true, beq_iff_eq] at hp
  exact ⟨own, hown, hp.1, by simp [FnInfo.ref, hp.1]⟩

/-- A function that a file re-exports: the file does not export a function
of that name itself, and the interface of the file that it re-exports the
name from offers the function under the name before `as`. -/
theorem mem_reexportedFunctions {c : Ctx} {m : Module} {g : FnInfo} (h : g ∈ c.reexportedFunctions m) :
    ∃ t other i g', Eval.exportedFunction m g.name = none ∧
      Eval.reexportSource c.file m g.name = some (t, other) ∧
      c.fileExports.lookup t = some i ∧ g' ∈ i.functions ∧ g'.name = other ∧ g.ref = g'.ref ∧
      g.file = g'.file := by
  simp only [Ctx.reexportedFunctions, List.mem_filterMap] at h
  obtain ⟨name, -, hg⟩ := h
  split at hg
  · cases hg
  · rename_i hex
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hg
    obtain ⟨⟨t, other⟩, ht, i, hi, g', hfind, hg⟩ := hg
    simp only [Option.some.injEq] at hg
    subst hg
    obtain ⟨hmem, hn⟩ := function?_some hfind
    exact ⟨t, other, i, g', by simpa [FnInfo.rename] using hex, by simpa [FnInfo.rename] using ht, hi,
      hmem, hn, by simp, rfl⟩

/-- A function that a file exports itself borrows what a function of the
file's own borrows, under a name of `ownExportNames`. -/
theorem mem_ownExports_borrow {c : Ctx} {m : Module} {g : FnInfo} (h : g ∈ c.ownExports m) :
    g.name ∈ ownExportNames m ∧ ∃ f ∈ c.functions, f.file = c.file ∧ f.name = g.ref.name ∧ f.borrow = g.borrow := by
  simp only [Ctx.ownExports, List.mem_filterMap, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨name, hname, own, hown, f, hf, hg⟩ := h
  simp only [Option.some.injEq] at hg
  subst hg
  have hp := List.find?_some hf
  simp only [Bool.and_eq_true, beq_iff_eq] at hp
  exact ⟨hname, f, List.mem_of_find?_eq_some hf, hp.1, by simp [FnInfo.ref, hp.2], rfl⟩

/-- A function that a file re-exports borrows what the function it names
borrows, under a name of `reexportValueNames`. -/
theorem mem_reexportedFunctions_borrow {c : Ctx} {m : Module} {g : FnInfo}
    (h : g ∈ c.reexportedFunctions m) :
    g.name ∈ reexportValueNames m ∧ ∃ t other i g', Eval.reexportSource c.file m g.name = some (t, other) ∧
      c.fileExports.lookup t = some i ∧ g' ∈ i.functions ∧ g'.name = other ∧ g.borrow = g'.borrow ∧
      g.ref = g'.ref := by
  simp only [Ctx.reexportedFunctions, List.mem_filterMap] at h
  obtain ⟨name, hname, hg⟩ := h
  split at hg
  · cases hg
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hg
    obtain ⟨⟨t, other⟩, ht, i, hi, g', hfind, hg⟩ := hg
    simp only [Option.some.injEq] at hg
    subst hg
    obtain ⟨hmem, hn⟩ := function?_some hfind
    exact ⟨by simpa [FnInfo.rename] using hname, t, other, i, g', by simpa [FnInfo.rename] using ht, hi,
      hmem, hn, rfl, by simp⟩

/-- `withExports` marks functions exported and changes nothing else of them. -/
theorem mem_withExports_borrow {c : Ctx} {L : List ImportName} {f : FnInfo}
    (h : f ∈ (c.withExports L).functions) :
    ∃ f₀ ∈ c.functions, f₀.file = f.file ∧ f₀.name = f.name ∧ f₀.borrow = f.borrow := by
  simp only [Ctx.withExports, List.mem_map] at h
  obtain ⟨f₀, hf₀, rfl⟩ := h
  refine ⟨f₀, hf₀, ?_⟩
  split <;> simp

/-- A string enum that a file re-exports, in the same way. -/
theorem mem_reexportedEnums {c : Ctx} {m : Module} {e : EnumInfo} (h : e ∈ c.reexportedEnums m) :
    ∃ name t other i e' pairs, (Eval.enumsOf m true).lookup name = none ∧
      Eval.reexportSource c.file m name = some (t, other) ∧
      c.fileExports.lookup t = some i ∧ i.stringEnum? other = some (e', pairs) ∧ e = e'.rename name := by
  simp only [Ctx.reexportedEnums, List.mem_filterMap] at h
  obtain ⟨name, -, he⟩ := h
  split at he
  · cases he
  · rename_i hown
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.map_eq_some_iff] at he
    obtain ⟨⟨t, other⟩, ht, i, hi, ⟨e', pairs⟩, hse, rfl⟩ := he
    have hnone : (Eval.enumsOf m true).lookup name = none := by
      cases hl : (Eval.enumsOf m true).lookup name
      · rfl
      · simp [hl] at hown
    exact ⟨name, t, other, i, e', pairs, hnone, ht, hi, hse, rfl⟩

/-- The error class that a table offers under a name is one of its classes,
with that name. -/
theorem errorClass?_some {e : ModuleExports} {name : String} {k : ClassInfo}
    (h : e.errorClass? name = some k) : k ∈ e.classes ∧ k.name = name := by
  unfold ModuleExports.errorClass? at h
  have hk := List.find?_some h
  simp only [Bool.and_eq_true, beq_iff_eq] at hk
  exact ⟨List.mem_of_find?_eq_some h, hk.1⟩

/-- A name that a file exports as an error class is one of its export names. -/
theorem exportedErrorClass_mem {m : Module} {name o : String}
    (h : Eval.exportedErrorClass m name = some o) : name ∈ classExportNames m := by
  unfold Eval.exportedErrorClass at h
  simp only [classExportNames, List.mem_append, List.mem_flatMap]
  split at h
  · rename_i hany
    obtain ⟨x, hx, hf⟩ := List.any_eq_true.mp hany
    refine .inl ⟨x, hx, ?_⟩
    split at hf <;> simp_all
  · obtain ⟨x, hx, hf⟩ := List.exists_of_findSome?_eq_some h
    refine .inr ?_
    simp only [exportCandidates, List.mem_flatMap]
    refine ⟨x, hx, ?_⟩
    split at hf
    · obtain ⟨n, hn, hf⟩ := List.exists_of_findSome?_eq_some hf
      split at hf
      · rename_i hc
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        exact List.mem_map.mpr ⟨n, hn, hc.1.1.2⟩
      · simp at hf
    · simp at hf

/-- The file that an import names a name from is a translated file. -/
theorem importSource_known {ifaces : List (String × ModuleExports)} {file : String} {m : Module}
    {name t o : String} (hknown : importsKnown ifaces file m = true)
    (h : Eval.importSource file m name = some (t, o)) : ∃ i, ifaces.lookup t = some i := by
  obtain ⟨d, hd, hf⟩ := List.exists_of_findSome?_eq_some h
  cases d with
  | «import» sp names source =>
    obtain ⟨n, hn, hf⟩ := Option.bind_eq_some_iff.mp hf
    have hmem := List.mem_of_find?_eq_some hn
    have hn' := List.find?_some hn
    simp only [Bool.and_eq_true] at hn'
    obtain ⟨t', ht', heq⟩ := Option.map_eq_some_iff.mp hf
    simp only [Prod.mk.injEq] at heq
    obtain ⟨rfl, -⟩ := heq
    unfold importsKnown at hknown
    have hk := List.all_eq_true.mp hknown _ hd
    simp only [List.all_eq_true] at hk
    have hs := hk n (List.mem_filter.mpr ⟨hmem, hn'.1⟩)
    cases hl : ifaces.lookup t' with
    | none => simp [importTarget, ht', hl] at hs
    | some i => exact ⟨i, rfl⟩
  | _ => simp at hf

/-- The translator finds the error class that a name means as the interpreter
does. -/
theorem errorClassFrom_eq {P : Eval.Program} {ifaces : List (String × ModuleExports)} {file : String}
    {m : Module} (hknown : importsKnown ifaces file m = true) (hX : FaithfulX P ifaces)
    (hlen : ifaces.length ≤ P.length) : errorClassFrom ifaces file m = Eval.errorClassAt P file m := by
  funext name
  unfold errorClassFrom Eval.errorClassAt
  cases Eval.errorClassOf m name with
  | some _ => rfl
  | none =>
    simp only [Option.orElse]
    cases hs : Eval.importSource file m name with
    | none => rfl
    | some q =>
      obtain ⟨t, o⟩ := q
      obtain ⟨i, hi⟩ := importSource_known hknown hs
      simp only [Option.bind_some, hi, hX t i hi o P.length hlen]

/-- The classes that pass the check are the ones the interpreter makes, and
no global name means an error class. -/
theorem classes_agree {P : Eval.Program} {ifaces : List (String × ModuleExports)} {file : String}
    {m : Module} (hPm : P.lookup file = some m)
    (hfrom : errorClassFrom ifaces file m = Eval.errorClassAt P file m) {classes : List ClassInfo}
    (h : importedClassesAgree ifaces file m classes = true) :
    (∀ c ∈ classes, ClassAgrees ⟨P, file⟩ c) ∧
      ∀ name, isGlobalName name = true → Eval.errorClassIn ⟨P, file⟩ name = none := by
  unfold importedClassesAgree at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨hc, hg⟩ := h
  refine ⟨fun c hcm => ?_, fun name hname => ?_⟩
  · have hcc := hc c hcm
    split at hcc
    · rename_i cls ctor hctor
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hcc
      obtain ⟨⟨⟨⟨hcls, hshape⟩, hrt⟩, hng⟩, hsafe⟩ := hcc
      subst hcls
      refine ⟨ctor, ?_, hshape, hrt, hng, hsafe⟩
      simp [Eval.errorClassIn, hPm, ← congrFun hfrom c.name, hctor]
    · cases hcc
  · have hn := hg name (mem_globalNames hname)
    simp only [Option.isNone_iff_eq_none] at hn
    simp [Eval.errorClassIn, hPm, ← congrFun hfrom name, hn]

/-- The interface of a new file offers each error class as the interpreter
resolves an export of its name. -/
theorem faithfulX_new {P : Eval.Program} {ifaces : List (String × ModuleExports)} {file : String}
    {m : Module} {c : Ctx} {e : ModuleExports}
    (hPm : P.lookup file = some m) (hfile : c.file = file) (hifs : c.fileExports = ifaces)
    (hX : FaithfulX P ifaces) (hR : classExportsResolve c m = true) (k : Nat) (hk : ifaces.length ≤ k)
    (he : e.classes = c.offeredClasses m) (name : String) :
    Eval.resolveExportErrorClass P (k + 1) file name = e.errorClassCtor? name := by
  simp only [classExportsResolve, Bool.and_eq_true, List.all_eq_true] at hR
  obtain ⟨hR, -⟩ := hR
  simp only [ModuleExports.errorClassCtor?, ModuleExports.errorClass?, he]
  by_cases hn : name ∈ (c.offeredClasses m).map (·.name) ++ classExportNames m
  · have h := hR name hn
    simp only [decide_eq_true_eq, Bool.or_eq_true] at h
    obtain ⟨hctor, hsrc⟩ := h
    rw [← hctor]
    unfold exportedClassCtor
    cases ho : Eval.exportedErrorClass m name with
    | some own => simp [Eval.resolveExportErrorClass, hPm, ho, hfile]
    | none =>
      simp only [ho, Option.isSome_none, Bool.false_eq_true, false_or] at hsrc
      rw [hfile] at hsrc ⊢
      cases hs : Eval.reexportSource file m name with
      | none => simp [Eval.resolveExportErrorClass, hPm, ho, hs]
      | some q =>
        obtain ⟨t, o⟩ := q
        rw [hs] at hsrc
        simp only [Option.all_some] at hsrc
        obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp hsrc
        rw [hifs] at hi
        simp [Eval.resolveExportErrorClass, hPm, ho, hs, hifs, hi, hX t i hi o k hk]
  · simp only [List.mem_append, not_or] at hn
    have hfind : (c.offeredClasses m).find? (fun k => k.name == name && k.exported) = none := by
      rw [List.find?_eq_none]
      intro a ha hh
      simp only [Bool.and_eq_true, beq_iff_eq] at hh
      exact hn.1 (List.mem_map.mpr ⟨a, ha, hh.1⟩)
    rw [hfind]
    cases ho : Eval.exportedErrorClass m name with
    | some own => exact absurd (exportedErrorClass_mem ho) hn.2
    | none =>
      cases hs : Eval.reexportSource file m name with
      | none => simp [Eval.resolveExportErrorClass, hPm, ho, hs]
      | some q =>
        exact absurd (List.mem_append_right _ (reexportSource_mem hs)) hn.2

/-- What a program's translation gives: interfaces whose functions come from
the program's files and that the program's files export, and output
functions that are the translations of the program's functions. -/
theorem programTranslation_rel {p : Eval.Program} {outs : List (String × List IR.Decl)}
    {ifaces : List (String × ModuleExports)} (h : ProgramTranslation p outs ifaces) :
    ∀ (P : Eval.Program), (p.map (·.1)).Nodup → p.length ≤ P.length →
      (∀ t tm, p.lookup t = some tm → P.lookup t = some tm) →
      ifaces.map (·.1) = p.map (·.1) ∧ outs.map (·.1) = p.map (·.1) ∧ IfacesKnown ifaces ∧ Faithful P ifaces ∧
        FaithfulB P ifaces ∧ FaithfulE P ifaces ∧ FaithfulK P ifaces ∧ FaithfulC P ifaces ∧ FaithfulKX P ifaces ∧
        FaithfulX P ifaces ∧ Forall₂ (FnRelP P) (Eval.functionsWith P p) (IR.functionsOf outs) := by
  induction h with
  | nil =>
    intro P _ _ _
    exact ⟨rfl, rfl, fun _ _ h => by simp at h, fun _ _ h => by simp at h, fun _ _ h => by simp at h,
      fun _ _ h => by simp at h, fun _ _ h => by simp at h, fun _ _ h => by simp at h,
      fun _ _ h => by simp at h, fun _ _ h => by simp at h, trivial⟩
  | @snoc p outs ifaces file m decls start finish u nv hrest hfile hfns hifaces htr ih =>
    intro P hnd hlenP hP
    simp only [List.map_append, List.map_cons, List.map_nil, List.nodup_append, List.mem_singleton] at hnd
    have hnotin : file ∉ p.map (·.1) := fun h => hnd.2.2 _ h _ rfl rfl
    have hP' : ∀ t tm, p.lookup t = some tm → P.lookup t = some tm := fun t tm h =>
      hP t tm (lookup_append_some h)
    simp only [List.length_append, List.length_cons, List.length_nil] at hlenP
    obtain ⟨hik, hok, hknown, hfaith, hfaithB, hfaithE, hfaithK, hfaithC, hfaithKX, hfaithXC, hrel⟩ :=
      ih P hnd.1 (by omega) hP'
    have hlenI : ifaces.length = p.length := by simpa using congrArg List.length hik
    have hPm : P.lookup file = some m := hP file m (by rw [lookup_append_none hnotin]; simp)
    have hkeys : file ∉ ifaces.map (·.1) := by rw [hik]; exact hnotin
    have hEnums : EnumsResolve P ifaces := fun t i hti name info pairs hse =>
      hfaithE t i hti name info pairs hse P.length (by omega)
    simp only [Prod.mk.injEq] at hfns
    obtain ⟨hfns, hen0, hev0, hcls0⟩ := hfns
    -- The file's error classes, then its own translation.
    obtain ⟨hknownI, hfaithX, hcxr, shapes, pre, s₁, ks, os, hpre, hagree, hos, hfuncs⟩ := translateDecls_ok htr
    generalize hs₃ : ({ s₁ with constants := ks } : Ctx) = s₃ at hos
    have hsI : start.fileExports = ifaces := hifaces
    have hsF : start.file = file := hfile
    obtain ⟨hf₁, hi₁, hfn₁, hen₁, hev₁, hb₁, hpre0, -, -⟩ := translateErrorTypes_ok hpre
    have hfile : s₁.file = file := hf₁.trans hfile
    have hfns : s₁.functions = [] := hfn₁.trans hfns
    have hen0 : s₁.enums = [] := hen₁.trans hen0
    have hev0 : s₁.enumValues = [] := hev₁.trans hev0
    have hifaces : s₁.fileExports = ifaces := hi₁.trans hifaces
    have hs₁ : s₁.fileExports = ifaces ∧ s₁.file = file := ⟨hifaces, hfile⟩
    have hfile : s₃.file = file := by rw [← hs₃]; exact hfile
    have hfns : s₃.functions = [] := by rw [← hs₃]; exact hfns
    have hen0 : s₃.enums = [] := by rw [← hs₃]; exact hen0
    have hev0 : s₃.enumValues = [] := by rw [← hs₃]; exact hev0
    have hifaces : s₃.fileExports = ifaces := by rw [← hs₃]; exact hifaces
    obtain ⟨hf, hi, ⟨more, hfns', hex, horig⟩, -, hnames, hrelm⟩ :=
      decls_ok P (Eval.hoistThrows m) (fun n => (errorClassFrom s₁.fileExports s₁.file m n).map (·.2))
        (s₁.errorClasses ++ s₁.importedClasses) m.decls s₃ finish os
        (by rw [hifaces]; exact hEnums) hos
    rw [hfns, List.nil_append] at hfns'
    have hbn := hnames.nodup
    have hres : ∀ f ∈ finish.functions, Eval.resolve ⟨P, file⟩ f.name = some f.ref := by
      rw [hfns']
      refine module_resolves hPm (ifaces := ifaces) hfaith (by omega) (lookup_none_of_not_mem hkeys) hbn ?_
      intro f hf'
      rcases horig f hf' with ⟨hfl, hd⟩ | ⟨r, hr, hrn, i, hi', hg⟩
      · exact .inl ⟨⟨hfl.1.trans hfile, hfl.2⟩, hd⟩
      · exact .inr ⟨r, by rw [← hfile]; exact hr, hrn, i, by rw [← hifaces]; exact hi', hg⟩
    have hresE : ∀ e ∈ finish.enumValues, Eval.resolveEnum ⟨P, file⟩ e.name = some e.members := by
      obtain ⟨moreE, hmoreE, hv⟩ := hnames.values
      rw [hmoreE, hev0, List.nil_append]
      refine module_resolvesE hPm hbn fun e he => ?_
      rw [← hfile]
      exact hv e he
    have hfinishFile : finish.file = file := by rw [hf, hfile]
    have hfinishIfaces : finish.fileExports = ifaces := by rw [hi, hifaces]
    have hknownI : importsKnown ifaces file m = true := by rw [← hfinishFile, ← hfinishIfaces]; exact hknownI
    have hfrom : errorClassFrom s₁.fileExports s₁.file m = Eval.errorClassAt P file m := by
      rw [hs₁.1, hs₁.2]
      exact errorClassFrom_eq hknownI hfaithXC (by omega)
    have hfrom₂ : errorClassFrom s₁.fileExports file m = Eval.errorClassAt P file m := by
      have h := hfrom
      rw [hs₁.2] at h
      exact h
    rw [hs₁.2] at hagree
    obtain ⟨hresC, hglobal⟩ := classes_agree hPm hfrom₂ hagree
    refine ⟨by simp [hik], by simp [hok], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro t i hti g hg
      have hsub : ∀ x, x ∈ ifaces.map (·.1) →
          x ∈ (ifaces ++ [(file, (finish.withExports (exportListed m)).moduleExports u nv (reexportListed m) m)]).map
            (·.1) := fun x hx => by
        simp only [List.map_append, List.mem_append]; exact .inl hx
      by_cases ht : t ∈ ifaces.map (·.1)
      · exact hsub _ (hknown t i (by rwa [lookup_append_mem ht] at hti) g hg)
      · rw [lookup_append_none ht] at hti
        simp only [List.lookup] at hti
        split at hti
        · simp only [Option.some.injEq] at hti
          subst hti
          simp only [Ctx.moduleExports_functions, List.mem_append] at hg
          rcases hg with hg | hg
          · obtain ⟨-, -, hgf, -⟩ := mem_ownExports hg
            have hgf : g.file = file := by rw [hgf]; exact hfinishFile
            simp [hgf]
          · obtain ⟨t', -, i', g', -, -, hi', hg', -, -, hgf⟩ := mem_reexportedFunctions hg
            have hi' : ifaces.lookup t' = some i' := by rw [← hfinishIfaces]; exact hi'
            rw [hgf]
            exact hsub _ (hknown t' i' hi' g' hg')
        · simp at hti
    · intro t i hti g hg k hk
      simp only [List.length_append, List.length_cons, List.length_nil] at hk
      by_cases ht : t ∈ ifaces.map (·.1)
      · exact hfaith t i (by rwa [lookup_append_mem ht] at hti) g hg k (by omega)
      · rw [lookup_append_none ht] at hti
        simp only [List.lookup] at hti
        split at hti
        · rename_i hte
          have hte : t = file := by simpa using hte
          subst hte
          simp only [Option.some.injEq] at hti
          subst hti
          obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
          simp only [Ctx.moduleExports_functions, List.mem_append] at hg
          rcases hg with hg | hg
          · obtain ⟨own, hown, -, hgr⟩ := mem_ownExports hg
            rw [show (finish.withExports (exportListed m)).file = t from hfinishFile] at hgr
            simp [Eval.resolveExport, hPm, hown, hgr]
          · obtain ⟨t', other, i', g', hnot, hsrc, hi', hg', hgn, hgr, -⟩ := mem_reexportedFunctions hg
            have hi' : ifaces.lookup t' = some i' := by rw [← hfinishIfaces]; exact hi'
            rw [show (finish.withExports (exportListed m)).file = t from hfinishFile] at hsrc
            have := hfaith t' i' hi' g' hg' k (by omega)
            rw [hgn] at this
            simp [Eval.resolveExport, hPm, hnot, hsrc, this, hgr]
        · simp at hti
    · intro t i hti g hg
      by_cases ht : t ∈ ifaces.map (·.1)
      · obtain ⟨hb, he⟩ := hfaithB t i (by rwa [lookup_append_mem ht] at hti) g hg
        refine ⟨hb, fun k hk => he k ?_⟩
        simp only [List.length_append, List.length_cons, List.length_nil] at hk
        omega
      · rw [lookup_append_none ht] at hti
        simp only [List.lookup] at hti
        split at hti
        · rename_i hte
          have hte : t = file := by simpa using hte
          subst hte
          simp only [Option.some.injEq] at hti
          subst hti
          have hX := hfaithX
          simp only [exportsFaithful, Bool.and_eq_true, List.all_eq_true] at hX
          obtain ⟨⟨⟨hXf, hXo⟩, hXr⟩, -⟩ := hX
          have hcf : (finish.withExports (exportListed m)).file = t := hfinishFile
          simp only [Ctx.moduleExports_functions, List.mem_append] at hg
          rcases hg with hg | hg
          · obtain ⟨own, hown, -, hgr⟩ := mem_ownExports hg
            obtain ⟨hon, f, hf, hff, hfn, hfb⟩ := mem_ownExports_borrow hg
            obtain ⟨f₀, hf₀, hf0f, hf0n, hf0b⟩ := mem_withExports_borrow hf
            rw [hcf] at hgr hff
            have hf0file : f₀.file = finish.file := by rw [hf0f, hff, hfinishFile]
            have h1 := hXf f₀ hf₀
            simp only [hf0file, bne_self_eq_false, Bool.false_or, beq_iff_eq] at h1
            have ho := hXo g.name hon
            simp only [hown, Option.isNone_some, Bool.false_or, Bool.and_eq_true,
              Option.isNone_iff_eq_none] at ho
            rw [hfinishFile] at ho
            refine ⟨?_, fun k hk => ?_⟩
            · have hgn : g.ref.name = own := by rw [hgr]
              rw [hgn, ← hf0n] at hfn
              rw [hgr, ← hfb, ← hf0b, h1, hfn]
              simp [Eval.borrowAt, hPm]
            · obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by
                simp only [List.length_append, List.length_cons, List.length_nil] at hk; omega⟩
              simp [Eval.exportedEnum, hPm, ho.1, ho.2]
          · obtain ⟨hrn, t', other, i', g', hsrc, hi', hg', hgn, hgb, hgr⟩ := mem_reexportedFunctions_borrow hg
            have hi' : ifaces.lookup t' = some i' := by rw [← hfinishIfaces]; exact hi'
            obtain ⟨hb', he'⟩ := hfaithB t' i' hi' g' hg'
            refine ⟨by rw [hgr, hgb]; exact hb', fun k hk => ?_⟩
            simp only [List.length_append, List.length_cons, List.length_nil] at hk
            obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
            rw [hcf] at hsrc
            have := he' k (by omega)
            rw [hgn] at this
            have hr := Option.isNone_iff_eq_none.mp (hXr g.name hrn)
            simp [Eval.exportedEnum, hPm, hsrc, this, hr]
        · simp at hti
    · intro t i hti name info pairs hse k hk
      simp only [List.length_append, List.length_cons, List.length_nil] at hk
      by_cases ht : t ∈ ifaces.map (·.1)
      · exact hfaithE t i (by rwa [lookup_append_mem ht] at hti) name info pairs hse k (by omega)
      · rw [lookup_append_none ht] at hti
        simp only [List.lookup] at hti
        split at hti
        · rename_i hte
          have hte : t = file := by simpa using hte
          subst hte
          simp only [Option.some.injEq] at hti
          subst hti
          obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
          obtain ⟨hmem, hn, hex', hnamed⟩ := stringEnum_some hse
          simp only [Ctx.moduleExports_enums, List.mem_append] at hmem
          rcases hmem with hmem | hmem
          · simp only [Ctx.reachableEnums, List.mem_filter] at hmem
            obtain ⟨moreI, hmoreI, hx⟩ := hnames.exports
            have hmem' := mem_withExports_enums hmem.1 (by simp [hnamed])
            rw [hmoreI, hen0, List.nil_append] at hmem'
            obtain ⟨sp, ms, hd, hms⟩ := hx info hmem' hex' pairs hnamed
            have hl : (Eval.enumsOf m true).lookup name = some pairs := by
              rw [← hn, ← hms]
              exact enumsOf_lookup hbn hd
            simp [Eval.exportedEnum, hPm, hl]
          · obtain ⟨name', t', other, i', e', pairs', hnone, hsrc, hi', hse', rfl⟩ := mem_reexportedEnums hmem
            obtain ⟨-, -, -, hnamed'⟩ := stringEnum_some hse'
            have hname : name' = name := by simpa [EnumInfo.rename] using hn
            subst hname
            have hpairs : pairs' = pairs := by
              simp only [EnumInfo.rename] at hnamed
              rw [hnamed] at hnamed'; exact (Option.some.inj hnamed').symm
            subst hpairs
            have hi' : ifaces.lookup t' = some i' := by rw [← hfinishIfaces]; exact hi'
            rw [show (finish.withExports (exportListed m)).file = t from hfinishFile] at hsrc
            have := hfaithE t' i' hi' other e' pairs' hse' k (by omega)
            simp [Eval.exportedEnum, hPm, hnone, hsrc, this]
        · simp at hti
    · intro t i hti c hc k hk
      simp only [List.length_append, List.length_cons, List.length_nil] at hk
      by_cases ht : t ∈ ifaces.map (·.1)
      · exact hfaithK t i (by rwa [lookup_append_mem ht] at hti) c hc k (by omega)
      · rw [lookup_append_none ht] at hti
        simp only [List.lookup] at hti
        split at hti
        · rename_i hte
          have hte : t = file := by simpa using hte
          subst hte
          simp only [Option.some.injEq] at hti
          subst hti
          have hX := hfaithX
          simp only [exportsFaithful, Bool.and_eq_true] at hX
          have hK := hX.2.1
          simp only [constantExportsFaithful, List.all_eq_true] at hK
          have hck := hK c (by simpa [Ctx.moduleExports_constants] using hc)
          simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hck
          obtain ⟨hcf, hcr⟩ := hck
          obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
          rw [hfinishFile] at hcr
          cases hsrc : Eval.reexportSource t m c.name with
          | none => simp [Eval.resolveExport, hPm, hcf, hsrc]
          | some q =>
            obtain ⟨t', o⟩ := q
            rw [hsrc] at hcr
            simp only [Option.all_some, Option.any_eq_true] at hcr
            obtain ⟨i', hi', hany⟩ := hcr
            rw [hfinishIfaces] at hi'
            obtain ⟨c', hc'⟩ := Option.isSome_iff_exists.mp hany
            obtain ⟨hc', hcn⟩ := constant?_some hc'
            have := hfaithK t' i' hi' c' hc' k (by omega)
            rw [hcn] at this
            simp [Eval.resolveExport, hPm, hcf, hsrc, this]
        · simp at hti
    · intro t i hti name k hk
      simp only [List.length_append, List.length_cons, List.length_nil] at hk
      by_cases ht : t ∈ ifaces.map (·.1)
      · exact hfaithC t i (by rwa [lookup_append_mem ht] at hti) name k (by omega)
      · rw [lookup_append_none ht] at hti
        simp only [List.lookup] at hti
        split at hti
        · rename_i hte
          have hte : t = file := by simpa using hte
          subst hte
          simp only [Option.some.injEq] at hti
          subst hti
          have hX := hfaithX
          simp only [exportsFaithful, Bool.and_eq_true] at hX
          obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
          rw [constantOrigin?_eq, Ctx.moduleExports_constant?]
          exact faithfulC_new (c := finish.withExports (exportListed m)) hPm hfinishFile hfinishIfaces
            hfaithC hX.2.2 k (by omega) name
        · simp at hti
    · intro t i hti c hc k hk
      simp only [List.length_append, List.length_cons, List.length_nil] at hk
      by_cases ht : t ∈ ifaces.map (·.1)
      · exact hfaithKX t i (by rwa [lookup_append_mem ht] at hti) c hc k (by omega)
      · rw [lookup_append_none ht] at hti
        simp only [List.lookup] at hti
        split at hti
        · rename_i hte
          have hte : t = file := by simpa using hte
          subst hte
          simp only [Option.some.injEq] at hti
          subst hti
          have hoff : c ∈ finish.offeredClasses m := by
            rw [Ctx.moduleExports_classes] at hc
            exact hc
          have hR := hcxr
          simp only [classExportsResolve, Bool.and_eq_true, List.all_eq_true] at hR
          have hcc := hR.2 c hoff
          simp only [Option.isNone_iff_eq_none] at hcc
          obtain ⟨hcf, hcr⟩ := hcc
          obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
          rw [hfinishFile] at hcr
          cases hsrc : Eval.reexportSource t m c.name with
          | none => simp [Eval.resolveExport, hPm, hcf, hsrc]
          | some q =>
            obtain ⟨t', o⟩ := q
            rw [hsrc] at hcr
            simp only [Option.all_some, Option.any_eq_true] at hcr
            obtain ⟨i', hi', hany⟩ := hcr
            rw [hfinishIfaces] at hi'
            obtain ⟨c', hc'⟩ := Option.isSome_iff_exists.mp hany
            obtain ⟨hc', hcn⟩ := errorClass?_some hc'
            have := hfaithKX t' i' hi' c' hc' k (by omega)
            rw [hcn] at this
            simp [Eval.resolveExport, hPm, hcf, hsrc, this]
        · simp at hti
    · intro t i hti name k hk
      simp only [List.length_append, List.length_cons, List.length_nil] at hk
      by_cases ht : t ∈ ifaces.map (·.1)
      · exact hfaithXC t i (by rwa [lookup_append_mem ht] at hti) name k (by omega)
      · rw [lookup_append_none ht] at hti
        simp only [List.lookup] at hti
        split at hti
        · rename_i hte
          have hte : t = file := by simpa using hte
          subst hte
          simp only [Option.some.injEq] at hti
          subst hti
          obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
          exact faithfulX_new hPm hfinishFile hfinishIfaces hfaithXC hcxr k (by omega)
            (by rw [Ctx.moduleExports_classes]; rfl) name
        · simp at hti
    · simp only [Eval.functionsWith, IR.functionsOf, List.flatMap_append, List.flatMap_cons,
        List.flatMap_nil, List.append_nil]
      rw [hfuncs, functions_append, hpre0, List.nil_append]
      rw [hfrom] at hrelm
      refine hrel.append (Forall₂.map ?_ hrelm)
      intro x y hxy
      obtain ⟨hn, hps, hnd, tail, Fu, env, c, c', ht, hfv, hsub, hsubE, hsubC, htdz, hagr, hfl, hmode⟩ := hxy
      refine ⟨by simp [hn], hps, hnd, tail, Fu, env, c, c', ht, ⟨by simpa using hfl.trans hfile, hfv⟩,
        ⟨fun g hg => hres g (hsub g hg), fun e he => hresE e (hsubE e he),
          fun k hk => hresC k (hsubC k hk), hglobal, ?_⟩, htdz, ?_⟩
      · -- The constants that the function body reads resolve as the interpreter resolves them.
        exact constantNames_of_agree hPm hfaithC (by omega) (by rwa [hifaces, hfile] at hagr) (hfl.trans hfile)
      · have hbs : Eval.borrowsOf ⟨P, file⟩ = s₃.borrows := by
          rw [← hs₃]
          show _ = s₁.borrows
          rw [hb₁]
          simp only [Eval.borrowsOf, hPm, inlineStart, hsI, hsF,
            importBorrows_eq hknownI hfaith hfaithB hfaithE hfaithK hfaithKX (by omega)]
        simpa [hbs] using hmode

variable {N : Type} [JSNumber N]

/-! ### The constant table -/

theorem findSome?_isSome_of_mem {α β : Type} {f : α → Option β} :
    ∀ {l : List α} {a : α}, a ∈ l → (f a).isSome → (l.findSome? f).isSome
  | b :: l, a, hm, hf => by
    rw [List.findSome?_cons]
    cases hb : f b with
    | some _ => rfl
    | none =>
      simp only
      rcases List.mem_cons.mp hm with rfl | hm
      · rw [hb] at hf; cases hf
      · exact findSome?_isSome_of_mem hm hf

/-- A name that a file exports as a constant is a constant of the file. -/
theorem exportedConstant_isSome {m : Module} {name own : String}
    (h : Eval.exportedConstant m name = some own) : (Eval.constantOf m own).isSome := by
  unfold Eval.exportedConstant at h
  split at h
  · rename_i hany
    cases h
    obtain ⟨decl, hmem, hd⟩ := List.any_eq_true.mp hany
    have hall : (m.decls.any fun d => (Eval.declNames d).contains name) = true := by
      refine List.any_eq_true.mpr ⟨decl, hmem, ?_⟩
      split at hd <;> simp_all [Eval.declNames]
    rw [Eval.constantOf, if_pos hall]; rfl
  · obtain ⟨decl, -, hd⟩ := List.exists_of_findSome?_eq_some h
    split at hd
    · obtain ⟨n, -, hn⟩ := List.exists_of_findSome?_eq_some hd
      split at hn
      · rename_i hc
        cases hn
        simp only [Bool.and_eq_true] at hc
        exact hc.2
      · cases hn
    · cases hd

theorem resolveExportConstant_isSome {p : Eval.Program} :
    ∀ {k : Nat} {file name : String} {ref : DeclRef}, Eval.resolveExportConstant p k file name = some ref →
      ∃ m, p.lookup ref.file = some m ∧ (Eval.constantOf m ref.name).isSome
  | 0, _, _, _, h => by simp [Eval.resolveExportConstant] at h
  | k + 1, file, name, ref, h => by
    simp only [Eval.resolveExportConstant, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨m, hm, h⟩ := h
    split at h
    · rename_i own hown
      simp only [pure, Option.some.injEq] at h
      subst h
      exact ⟨m, hm, exportedConstant_isSome hown⟩
    · simp only [Option.bind_eq_some_iff] at h
      obtain ⟨_, -, h⟩ := h
      first
      | exact resolveExportConstant_isSome h
      | (obtain ⟨_, -, h⟩ := h; exact resolveExportConstant_isSome h)

/-- A constant that a scope resolves is a declaration of a file of the
program. -/
theorem resolveConstant_isSome {s : Eval.Scope} {name : String} {ref : DeclRef}
    (h : Eval.resolveConstant s name = some ref) :
    ∃ m, s.program.lookup ref.file = some m ∧ (Eval.constantOf m ref.name).isSome := by
  simp only [Eval.resolveConstant, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨m, hm, h⟩ := h
  split at h
  · rename_i hc
    simp only [pure, Option.some.injEq] at h
    subst h
    exact ⟨m, hm, hc⟩
  · simp only [Option.bind_eq_some_iff] at h
    obtain ⟨_, -, h⟩ := h
    first
    | exact resolveExportConstant_isSome h
    | (obtain ⟨_, -, h⟩ := h; exact resolveExportConstant_isSome h)

theorem constantTable_append (l : List Decl) (d : Decl) :
    Eval.constantTable (N := N) (l ++ [d]) =
      Eval.constantTable l ++ Eval.declValues (fun n => ((Eval.constantTable (N := N) l).lookup n).join) d := by
  simp only [Eval.constantTable, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem constantNames_append (l : List Decl) (d : Decl) :
    constantNames (l ++ [d]) = constantNames l ++ Eval.declNames d := by
  simp [constantNames]

omit [JSNumber N] in
/-- A declaration gives its constants in the order of its names. -/
theorem declValues_keys [JSNumber N] (read : String → Option (Val N)) (d : Decl) :
    (Eval.declValues read d).map Prod.fst = Eval.declNames d := by
  unfold Eval.declValues Eval.declNames
  split <;> (try split) <;> simp [Function.comp_def]

/-- What the check of a file's constants says of one name of a declaration
that no earlier constant has. -/
theorem constantsFaithful_at {file : String} {m : Module} {ds : List IR.Decl} {i : Nat} {d : Decl}
    {n : String} (h : constantsFaithful file m ds = true) (hi : m.decls[i]? = some d)
    (hn : n ∈ Eval.declNames d)
    (hold : (constantNames (m.decls.take i)).contains n = false) :
    ∃ x, constValue? ds n = some x ∧
      bindingAgrees file (constantNames (m.decls.take i)) (bigintTable (m.decls.take i)) n x d = true := by
  have hlt : i < m.decls.length := by
    rcases Nat.lt_or_ge i m.decls.length with hl | hl
    · exact hl
    · rw [List.getElem?_eq_none hl] at hi; cases hi
  have hc := List.all_eq_true.mp h i (List.mem_range.mpr hlt)
  rw [hi] at hc
  have hc' := List.all_eq_true.mp hc n hn
  rw [hold, Bool.false_or] at hc'
  split at hc'
  · rename_i x hx
    exact ⟨x, hx, hc'⟩
  · cases hc'

/-- A constant of a file is one of the names that its constants have. -/
theorem constantOf_names {m : Module} {name : String} {u : Unit}
    (h : Eval.constantOf m name = some u) : (constantNames m.decls).contains name = true := by
  unfold Eval.constantOf at h
  split at h
  · rename_i hany
    obtain ⟨d, hd, hc⟩ := List.any_eq_true.mp hany
    simp only [constantNames, List.contains_iff_mem, List.mem_flatMap]
    exact ⟨d, hd, by simpa using hc⟩
  · cases h

/-- Each file of a translated program has its output, which passed the check
of its constants. -/
theorem programTranslation_faithful {p : Eval.Program} {outs : List (String × List IR.Decl)}
    {ifaces : List (String × ModuleExports)} (h : ProgramTranslation p outs ifaces) :
    (∀ f, (p.lookup f).isNone = (outs.lookup f).isNone) ∧
      ∀ f m, p.lookup f = some m → ∃ ds, outs.lookup f = some ds ∧ constantsFaithful f m ds = true := by
  induction h with
  | nil => exact ⟨fun _ => rfl, fun _ _ h => by simp at h⟩
  | @snoc p outs ifaces file m decls start finish u nv hrest hfile hfns hifaces htr ih =>
    obtain ⟨hsome, hfa⟩ := ih
    refine ⟨fun f => ?_, fun f m' hl => ?_⟩
    · have hf := hsome f
      rw [List.lookup_append, List.lookup_append]
      cases hp : p.lookup f <;> cases ho : outs.lookup f <;> simp_all [List.lookup]
      all_goals split <;> rfl
    · rw [List.lookup_append] at hl ⊢
      cases hp : p.lookup f with
      | some mm =>
        rw [hp] at hl
        simp only [Option.some_or, Option.some.injEq] at hl
        subst hl
        obtain ⟨ds, hds, hc⟩ := hfa f mm hp
        exact ⟨ds, by rw [hds]; rfl, hc⟩
      | none =>
        have ho : outs.lookup f = none := by
          have := hsome f
          rw [hp] at this
          simpa using this.symm
        rw [hp] at hl
        rw [ho]
        simp only [Option.none_or, List.lookup] at hl ⊢
        split at hl
        · rename_i hk
          simp only [Option.some.injEq] at hl
          subst hl
          rename_i hk
          have hf : f = file := by simpa using hk
          subst hf
          exact ⟨decls, by simp_all, hfile ▸ translateDecls_constants htr⟩
        · cases hl

theorem initializers_cons (f : String) (ds : List IR.Decl) (outs : List (String × List IR.Decl)) :
    (IR.functionsOf ((f, ds) :: outs)).initializers =
      (IR.functionsOf [(f, ds)]).initializers ++ (IR.functionsOf outs).initializers := by
  simp [IR.functionsOf]

theorem initializers_decls_cons (f : String) (d : IR.Decl) (ds : List IR.Decl) :
    (IR.functionsOf [(f, d :: ds)]).initializers =
      (IR.functionsOf [(f, [d])]).initializers ++ (IR.functionsOf [(f, ds)]).initializers := by
  simp only [IR.functionsOf, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  cases d <;> rfl

theorem find?_constInits (f name : String) (ds : List IR.Decl) :
    (IR.functionsOf [(f, ds)]).initializers.find? (·.1 == ⟨f, name⟩) =
      (constValue? ds name).map (⟨f, name⟩, ·) := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    rw [initializers_decls_cons, List.find?_append]
    cases d
    case const n t v =>
      by_cases hn : n = name
      · subst hn
        simp [IR.functionsOf, constValue?]
      · have hb : (n == name) = false := by simp [hn]
        have hl : (IR.functionsOf [(f, [IR.Decl.const n t v])]).initializers.find? (·.1 == ⟨f, name⟩) = none := by
          simp [IR.functionsOf, hn]
        rw [hl, Option.none_or, ih]
        simp only [constValue?, List.findSome?_cons, hb, Bool.false_eq_true, if_false]
    all_goals
      rw [ih]
      rfl

theorem find?_constInits_other (f f' name : String) (hf : f ≠ f') (ds : List IR.Decl) :
    (IR.functionsOf [(f, ds)]).initializers.find? (·.1 == ⟨f', name⟩) = none := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    rw [initializers_decls_cons, List.find?_append, ih]
    cases d
    case const n t v => simp [IR.functionsOf, hf]
    all_goals rfl

/-- The first initializer of a constant is the first output constant of its
name in its file. -/
theorem initializers_find {file name : String} {ds : List IR.Decl} {x : IR.Expr}
    (hx : constValue? ds name = some x) :
    ∀ {outs : List (String × List IR.Decl)}, (outs.map (·.1)).Nodup → outs.lookup file = some ds →
      (IR.functionsOf outs).initializers.find? (·.1 == ⟨file, name⟩) = some (⟨file, name⟩, x)
  | [], _, h => by simp at h
  | (f, ds') :: outs, hnd, h => by
    rw [initializers_cons, List.find?_append]
    simp only [List.map_cons, List.nodup_cons] at hnd
    by_cases hf : file = f
    · subst hf
      simp only [List.lookup, beq_self_eq_true, Option.some.injEq] at h
      subst h
      rw [find?_constInits, hx]
      rfl
    · have hne : (file == f) = false := beq_eq_false_iff_ne.mpr hf
      simp only [List.lookup, hne] at h
      rw [find?_constInits_other f file name (Ne.symm hf), Option.none_or]
      exact initializers_find hx hnd.2 h

/-- Initialization gives the first initializer of a reference its value,
which an earlier table computed. That table keeps its values in the final
table. -/
theorem initialize_lookup (ref : DeclRef) (x : IR.Expr) :
    ∀ (inits : List (DeclRef × IR.Expr)) (T T' : IR.Constants N),
      inits.foldlM (fun table (r, value) =>
        letI : IR.Constants N := table
        (IR.Expr.eval [] 0 [] value).map fun v => (⟨table.values ++ [(r, v)]⟩ : IR.Constants N)) T = some T' →
      (T.values.lookup ref = none → inits.find? (·.1 == ref) = some (ref, x) →
        ∃ (T₀ : IR.Constants N) (v : Val N), (letI : IR.Constants N := T₀; IR.Expr.eval [] 0 [] x) = some v ∧
          T'.values.lookup ref = some v ∧
          ∀ r u, T₀.values.lookup r = some u → T'.values.lookup r = some u) ∧
      ∀ r v, T.values.lookup r = some v → T'.values.lookup r = some v
  | [], T, T', h => by
    simp only [List.foldlM_nil, pure, Option.some.injEq] at h
    subst h
    exact ⟨fun _ h => by simp at h, fun _ _ h => h⟩
  | (r, e) :: inits, T, T', h => by
    simp only [List.foldlM_cons, bind, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨T₁, ⟨w, hw, rfl⟩, h⟩ := h
    obtain ⟨ih₁, ih₂⟩ := initialize_lookup ref x inits _ _ h
    have hkeep : ∀ r' u, T.values.lookup r' = some u → T'.values.lookup r' = some u :=
      fun r' u hu => ih₂ r' u (by simp [List.lookup_append, hu])
    refine ⟨fun hn hfind => ?_, hkeep⟩
    by_cases hr : r = ref
    · subst hr
      simp only [List.find?_cons, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq, true_and] at hfind
      subst hfind
      exact ⟨T, w, hw, ih₂ r w (by simp [List.lookup_append, hn]), hkeep⟩
    · have hne : (r == ref) = false := beq_eq_false_iff_ne.mpr hr
      simp only [List.find?_cons, hne] at hfind
      exact ih₁ (by simp [List.lookup_append, hn, List.lookup, beq_eq_false_iff_ne.mpr (Ne.symm hr)]) hfind

/-- The interpreter's table of a file's constants, built one declaration at a
time, gives each constant the value that the IR's final table gives it, when
each output constant of the file has its value in that table, computed in a
table that the final one extends. -/
theorem constantTable_agrees [inst : IR.Constants N] {file : String} {m : Module} {ds : List IR.Decl}
    (hcf : constantsFaithful file m ds = true)
    (hfind : ∀ name x, constValue? ds name = some x → ∃ (T₀ : IR.Constants N) (v : Val N),
      (letI : IR.Constants N := T₀; IR.Expr.eval [] 0 [] x) = some v ∧
      inst.values.lookup ⟨file, name⟩ = some v ∧
      ∀ r u, T₀.values.lookup r = some u → inst.values.lookup r = some u) :
    ∀ i, i ≤ m.decls.length →
      (Eval.constantTable (N := N) (m.decls.take i)).map Prod.fst = constantNames (m.decls.take i) ∧
      ∀ n, (constantNames (m.decls.take i)).contains n = true → ∃ w,
        inst.values.lookup ⟨file, n⟩ = some w ∧
        ((Eval.constantTable (N := N) (m.decls.take i)).lookup n).join = some w := by
  intro i
  induction i with
  | zero => intro _; simp [Eval.constantTable, constantNames]
  | succ i ih =>
    intro hi
    obtain ⟨hkeys, hvals⟩ := ih (by omega)
    have hget : m.decls[i]? = some m.decls[i] := List.getElem?_eq_getElem (by omega)
    rw [List.take_add_one, hget, Option.toList_some, constantTable_append, constantNames_append]
    generalize hd : m.decls[i] = d at hget
    have hk' := declValues_keys (N := N) (fun n => ((Eval.constantTable (N := N) (m.decls.take i)).lookup n).join) d
    refine ⟨by rw [List.map_append, hkeys, hk'], fun n hn => ?_⟩
    by_cases hold : (constantNames (m.decls.take i)).contains n = true
    · obtain ⟨w, hw, hl⟩ := hvals n hold
      refine ⟨w, hw, ?_⟩
      cases hlk : (Eval.constantTable (N := N) (m.decls.take i)).lookup n with
      | none => rw [hlk] at hl; cases hl
      | some o => rw [lookup_append_some hlk]; rwa [hlk] at hl
    · have hcn : (constantNames (m.decls.take i)).contains n = false := by simpa using hold
      have hnd : n ∈ Eval.declNames d := by
        simp only [List.contains_append, Bool.or_eq_true, hcn, Bool.false_eq_true, false_or,
          List.contains_iff_mem] at hn
        exact hn
      obtain ⟨x, hx, hagree⟩ := constantsFaithful_at hcf hget hnd hcn
      obtain ⟨T₀, v, hv, hlook, hsub⟩ := hfind _ _ hx
      refine ⟨v, hlook, ?_⟩
      have hnone : (Eval.constantTable (N := N) (m.decls.take i)).lookup n = none := by
        apply lookup_none_of_not_mem
        rw [hkeys]
        simpa using hcn
      rw [List.lookup_append, hnone, Option.none_or]
      have hr : ∀ name, (constantNames (m.decls.take i)).contains name = true → ∀ w,
          T₀.values.lookup (⟨file, name⟩ : DeclRef) = some w →
          ((Eval.constantTable (N := N) (m.decls.take i)).lookup name).join = some w := by
        intro name hname w hw
        obtain ⟨w', hw', hl⟩ := hvals name hname
        rw [hsub _ _ hw, Option.some.injEq] at hw'
        subst hw'
        exact hl
      letI : IR.Constants N := T₀
      exact bindingAgrees_eval hr (bigintTable_agrees _) hnd hagree hv

/-- The table that initialization builds for a translated program gives each
constant that a scope of the program resolves its value in the interpreter. -/
theorem programTranslation_constants [inst : IR.Constants N] {p : Eval.Program}
    {outs : List (String × List IR.Decl)} {ifaces : List (String × ModuleExports)}
    (h : ProgramTranslation p outs ifaces) (hnd : (outs.map (·.1)).Nodup)
    (ht : IR.initializeConstants (N := N) (IR.functionsOf outs).initializers = some inst) :
    ProgramConstants (N := N) p := by
  intro file name ref hr
  obtain ⟨m, hm, hd⟩ := resolveConstant_isSome hr
  obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp hd
  obtain ⟨ds, hds, hcf⟩ := (programTranslation_faithful h).2 _ _ hm
  have hfind : ∀ name x, constValue? ds name = some x → ∃ (T₀ : IR.Constants N) (v : Val N),
      (letI : IR.Constants N := T₀; IR.Expr.eval [] 0 [] x) = some v ∧
      inst.values.lookup ⟨ref.file, name⟩ = some v ∧
      ∀ r u, T₀.values.lookup r = some u → inst.values.lookup r = some u := fun name x hx =>
    (initialize_lookup _ x _ _ _ ht).1 rfl (initializers_find hx hnd hds)
  obtain ⟨-, hvals⟩ := constantTable_agrees hcf hfind m.decls.length (Nat.le_refl _)
  rw [List.take_length] at hvals
  obtain ⟨w, hw, hl⟩ := hvals ref.name (constantOf_names hd)
  simp only at hm
  simp only [Eval.constantValue, hm, Option.bind_eq_bind, Option.bind_some, hl]
  exact hw.symm

/-- The translator is sound for a program. When it translates every file of a
program, a call of a function of the output returns or throws a value only
when the same call of the program returns or throws the same value in the
interpreter, for all arguments and all fuel. -/
theorem program_sound_call {p : Eval.Program} {outs : List (String × List IR.Decl)}
    {ifaces : List (String × ModuleExports)} (h : ProgramTranslation p outs ifaces)
    (hnd : (p.map (·.1)).Nodup) (key : DeclRef) (args : List (Val N)) (fuel : Nat)
    (r : Except (Val N) (Val N)) (hr : IR.callIn (IR.functionsOf outs) key args fuel = some r) :
    Eval.callIn p key args fuel = some r := by
  simp only [IR.callIn, Option.bind_eq_some_iff] at hr
  obtain ⟨table, ht, hr⟩ := hr
  letI : IR.Constants N := table
  have hrel := programTranslation_rel h p hnd (Nat.le_refl _) fun _ _ h => h
  have hkeys : (outs.map (·.1)).Nodup := by rw [hrel.2.1]; exact hnd
  exact calls_agree p (IR.functionsOf outs) hrel.2.2.2.2.2.2.2.2.2.2
    (programTranslation_constants h hkeys ht) (fuel + 1) key args r hr

/-- The same, for a call that returns: a call of a function of the output
gives a value only when the interpreter gives the same value for the same
call of the program. It applies unchanged to generic declarations because the
IR evaluator and interpreter do not inspect Lean type parameters. Certificate
codecs state the value relation needed by the printed Lean definitions. -/
theorem program_sound {p : Eval.Program} {outs : List (String × List IR.Decl)}
    {ifaces : List (String × ModuleExports)} (h : ProgramTranslation p outs ifaces)
    (hnd : (p.map (·.1)).Nodup) (key : DeclRef) (args : List (Val N)) (fuel : Nat) (v : Val N)
    (hv : IR.runIn (IR.functionsOf outs) key args fuel = some v) :
    Eval.runIn p key args fuel = some v := by
  simp only [IR.runIn, Eval.runIn, bind_toOption] at hv ⊢
  exact program_sound_call h hnd key args fuel _ hv

/-- The same, for one file: when `translateTree` parses the file to the module
`m` and translates it to `decls`, a call of a function of `decls` returns or
throws a value only when the same call of `m` returns or throws the same value
in the interpreter. -/
theorem translate_sound_call {file source : String} {target : Edition} {m : Module} {names : IR.Names}
    {decls : List IR.Decl} (h : translateTree file source target = .ok (m, names, decls))
    (name : String) (args : List (Val N)) (fuel : Nat) (v : Except (Val N) (Val N))
    (hv : IR.callIn (IR.functionsOf [(file, decls)]) ⟨file, name⟩ args fuel = some v) :
    Eval.callIn [(file, m)] ⟨file, name⟩ args fuel = some v := by
  unfold translateTree translateFile at h
  cases hp : parse source target with
  | error e => simp [hp, Except.mapError] at h; cases h
  | ok parsed =>
    cases helab : Elaborate.run source target parsed (classImports [] file [] parsed) false with
    | error message => simp [hp, helab, Except.mapError, bind, Except.bind, pure, Except.pure] at h
    | ok m =>
      simp only [hp, helab, Except.mapError, bind, Except.bind, List.isEmpty_nil, if_true] at h
      simp only [show (pure () : Except String Unit) = .ok () from rfl] at h
      -- `trustedAliases` either refuses the file or gives the spans of the
      -- trusted aliases, which only the translator's start holds.
      split at h
      · cases h
      · rename_i r heq
        split at heq
        · cases heq
        · split at heq
          · cases heq
          · rename_i decls' ctx' hrun
            simp only [pure, Except.pure, Except.ok.injEq] at heq
            cases heq
            simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, -, rfl⟩ := h
            exact program_sound_call (.snoc false "N" .nil rfl rfl rfl hrun) (by simp) _ args fuel v hv

/-- The same, for one file and a call that returns: a call of a function of
`decls` gives a value only when the interpreter gives the same value for the
same call of `m`. -/
theorem translate_sound {file source : String} {target : Edition} {m : Module} {names : IR.Names}
    {decls : List IR.Decl} (h : translateTree file source target = .ok (m, names, decls))
    (name : String) (args : List (Val N)) (fuel : Nat) (v : Val N)
    (hv : IR.runIn (IR.functionsOf [(file, decls)]) ⟨file, name⟩ args fuel = some v) :
    Eval.runIn [(file, m)] ⟨file, name⟩ args fuel = some v := by
  simp only [IR.runIn, Eval.runIn, bind_toOption] at hv ⊢
  exact translate_sound_call h name args fuel _ hv

end tolean.TypeScript.Proof
