import Lean
import tolean.TypeScript.Proof.Module
import tolean.TypeScript.Proof.Array
import tolean.TypeScript.Spec.Lemmas.Number
import tolean.Runtime.LoopResult
import tolean.TypeScript.IR.Equality
import tolean.TypeScript.Map
import Lean.Elab.Tactic.Basic
import Lean.Meta.AppBuilder
import Lean.Meta.Tactic.Assert

/-!
The printer link for one file.

`translate_sound` is about the Tolean IR, so it trusts the printer: that the
printed Lean computes what `IR/Eval.lean` gives for the IR. A certificate
closes that gap for its file. It holds the IR as a Lean term, and the kernel
checks with `translatesTo` that the translator gives that IR for the parsed
program. Then one theorem for each function states that the printed
definition computes what the evaluator gives for the IR, and
`decls_sound` carries it to the interpreter. So the file is proved with no
trust in the translator or in the printer.
-/
namespace tolean.TypeScript.Proof

open tolean.TypeScript tolean.TypeScript.Syntax tolean.TypeScript.Translate
open tolean.TypeScript.Eval (Val)

variable {N : Type} [JSNumber N]

/-- Keep bounded universal decisions in the same Boolean form as callbacks. -/
@[simp] theorem list_all_decide {α : Type} (xs : List α) (p : α → Prop) [DecidablePred p] :
    decide (∀ x ∈ xs, p x) = xs.all (fun x => decide (p x)) := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true, decide_eq_true_eq]

omit [JSNumber N] in
/-- A field codec that reads its own encoding also reads a whole record. -/
theorem decRecord_encRecord {V : Type} (enc : V → Val N)
    (dec : Option (Val N) → V) (h : ∀ value, dec (some (enc value)) = value)
    (record : JSRecord V) :
    Eval.decRecord dec (some (.obj (record.fields.map fun (key, value) => (key, enc value)))) =
      record := by
  cases record
  simp [Eval.decRecord, List.map_map, Function.comp_def, h]

omit [JSNumber N] in
/-- Reading a name distributes over the choice of an environment. A local
call may bind its result by updating an old slot or adding a fresh one. -/
theorem lookup_ite (p : Prop) [Decidable p] (yes no : Eval.Env N) (name : String) :
    (if p then yes else no).lookup name =
      (if p then yes.lookup name else no.lookup name) := by
  split <;> rfl

/-- The translator gives `decls` for `m`, from the state `start`. The kernel
can decide this, and a certificate does. -/
def translatesTo (m : Module) (start : Ctx) (decls : List IR.Decl) : Bool :=
  match translateDecls m start with
  | .ok d _ => decide (d = decls)
  | .error _ _ => false

theorem translatesTo_ok {m : Module} {start : Ctx} {decls : List IR.Decl}
    (h : translatesTo m start decls = true) : ∃ finish, translateDecls m start = .ok decls finish := by
  unfold translatesTo at h
  split at h
  · next d finish hd =>
    rw [decide_eq_true_iff] at h
    exact ⟨finish, h ▸ hd⟩
  · simp at h

/-- The translator is sound for one file that imports nothing. When it gives
`decls` for `m`, from a state with the file's name and no functions, enums or
error classes, a call of the output gives a value only when the interpreter
gives the same value for the same call of `m`. -/
theorem decls_sound {file : String} {m : Module} {decls : List IR.Decl} {start : Ctx}
    (hfile : start.file = file)
    (hfns : (start.functions, start.enums, start.enumValues, start.errorClasses) = ([], [], [], []))
    (hifaces : start.fileExports = [])
    (h : translatesTo m start decls = true) (name : String) (args : List (Val N)) (fuel : Nat) (v : Val N)
    (hv : IR.runIn (IR.functionsOf [(file, decls)]) ⟨file, name⟩ args fuel = some v) :
    Eval.runIn [(file, m)] ⟨file, name⟩ args fuel = some v := by
  obtain ⟨finish, hrun⟩ := translatesTo_ok h
  exact program_sound (.snoc false "N" .nil hfile hfns hifaces hrun) (by simp) _ args fuel v hv

/-- A certificate can retain both returned and thrown values, rather than
forgetting the thrown completion through `runIn`. -/
theorem decls_sound_call {file : String} {m : Module} {decls : List IR.Decl} {start : Ctx}
    (hfile : start.file = file)
    (hfns : (start.functions, start.enums, start.enumValues, start.errorClasses) = ([], [], [], []))
    (hifaces : start.fileExports = [])
    (h : translatesTo m start decls = true) (name : String) (args : List (Val N)) (fuel : Nat)
    (v : Except (Val N) (Val N))
    (hv : IR.callIn (IR.functionsOf [(file, decls)]) ⟨file, name⟩ args fuel = some v) :
    Eval.callIn [(file, m)] ⟨file, name⟩ args fuel = some v := by
  obtain ⟨finish, hrun⟩ := translatesTo_ok h
  exact program_sound_call (.snoc false "N" .nil hfile hfns hifaces hrun) (by simp) _ args fuel v hv

/-- One file of a certified program: its name, its module, the state that the
translator starts from without the exports of the files before it, and the
two facts about its numbers that its export table records. -/
structure FileStart where
  file : String
  module : Module
  start : Ctx
  usesNumber : Bool
  numberVar : String

/-- The translator gives `outs` for `files`, in order. Each file starts from
its state with the export tables `ifaces` of the files before it, as a
project translates them. The kernel can decide this, and the certificate of a
file with imports does. -/
def translatesFiles : List FileStart → List (String × ModuleExports) → List (String × List IR.Decl) → Bool
  | [], _, [] => true
  | f :: rest, ifaces, (file, decls) :: outs =>
    file == f.file && f.start.file == f.file && f.start.functions.isEmpty && f.start.enums.isEmpty &&
      f.start.enumValues.isEmpty && f.start.errorClasses.isEmpty &&
      match translateDecls f.module { f.start with fileExports := ifaces } with
      | .ok d finish => decide (d = decls) &&
        translatesFiles rest (ifaces ++ [(f.file, (finish.withExports (exportListed f.module)).moduleExports
          f.usesNumber f.numberVar (reexportListed f.module) f.module)]) outs
      | .error _ _ => false
  | _, _, _ => false

theorem translatesFiles_translation : ∀ (files : List FileStart) (outs : List (String × List IR.Decl))
    {p : Eval.Program} {outs₀ : List (String × List IR.Decl)} {ifaces : List (String × ModuleExports)},
    ProgramTranslation p outs₀ ifaces → translatesFiles files ifaces outs = true →
    ∃ ifaces', ProgramTranslation (p ++ files.map fun f => (f.file, f.module)) (outs₀ ++ outs) ifaces'
  | [], [], _, _, _, h, _ => ⟨_, by simpa using h⟩
  | [], _ :: _, _, _, _, _, hf => by simp [translatesFiles] at hf
  | _ :: _, [], _, _, _, _, hf => by simp [translatesFiles] at hf
  | f :: rest, (file, decls) :: outs, p, outs₀, ifaces, h, hf => by
    simp only [translatesFiles, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at hf
    obtain ⟨⟨⟨⟨⟨⟨hfile, hstart⟩, hfns⟩, henums⟩, hvalues⟩, hclasses⟩, hrest⟩ := hf
    split at hrest
    · next d finish hrun =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hrest
      obtain ⟨rfl, hrest⟩ := hrest
      subst hfile
      have hstep := ProgramTranslation.snoc f.usesNumber f.numberVar h (start := { f.start with fileExports := ifaces })
        hstart (by simp [hfns, henums, hvalues, hclasses]) rfl hrun
      obtain ⟨ifaces', h'⟩ := translatesFiles_translation rest outs hstep hrest
      exact ⟨ifaces', by simpa using h'⟩
    · simp at hrest

/-- The translator is sound for a program of several files. When it gives
`outs` for `files`, a call of a function of the output gives a value only when
the interpreter gives the same value for the same call of the program. -/
theorem files_sound {files : List FileStart} {outs : List (String × List IR.Decl)}
    (h : translatesFiles files [] outs = true) (hnd : (files.map (·.file)).Nodup)
    (key : DeclRef) (args : List (Val N)) (fuel : Nat) (v : Val N)
    (hv : IR.runIn (IR.functionsOf outs) key args fuel = some v) :
    Eval.runIn (files.map fun f => (f.file, f.module)) key args fuel = some v := by
  obtain ⟨ifaces, ht⟩ := translatesFiles_translation files outs .nil h
  simp only [List.nil_append] at ht
  exact program_sound ht (by simpa [List.map_map, Function.comp_def] using hnd) key args fuel v hv

/-- The same, for a call that returns or throws. -/
theorem files_sound_call {files : List FileStart} {outs : List (String × List IR.Decl)}
    (h : translatesFiles files [] outs = true) (hnd : (files.map (·.file)).Nodup)
    (key : DeclRef) (args : List (Val N)) (fuel : Nat) (v : Except (Val N) (Val N))
    (hv : IR.callIn (IR.functionsOf outs) key args fuel = some v) :
    Eval.callIn (files.map fun f => (f.file, f.module)) key args fuel = some v := by
  obtain ⟨ifaces, ht⟩ := translatesFiles_translation files outs .nil h
  simp only [List.nil_append] at ht
  exact program_sound_call ht (by simpa [List.map_map, Function.comp_def] using hnd) key args fuel v hv

/-- A fold of the output and `List.foldl` agree when one run of the body and
one step of the fold agree. A certificate proves a lemma for each loop from
this one. -/
theorem runFold_foldl {α σ : Type} (fs : List (DeclRef × List String × IR.Body)) (fuel : Nat)
    (names : List String) (element : String) (body : IR.Body) (encX : α → Val N)
    (upd : σ → Eval.Env N → Eval.Env N) (dec : Eval.Env N → σ) (step : Eval.Env N → σ → α → σ)
    (I : Eval.Env N → Prop)
    (hbody : ∀ ρ s x, I ρ → ∃ inner,
      IR.Body.exec fs fuel ((element, encX x) :: upd s ρ) body = some (.normal inner) ∧
        IR.bindState names inner (upd s ρ) = some (upd (step ρ s x) ρ))
    (hdec : ∀ ρ, I ρ → upd (dec ρ) ρ = ρ) (xs : List α) (ρ : Eval.Env N) (hI : I ρ) :
    IR.Body.runFold fs fuel names element body ρ (xs.map encX) =
      some (.normal (upd (xs.foldl (step ρ) (dec ρ)) ρ)) := by
  have key : ∀ (xs : List α) (s : σ), IR.Body.runFold fs fuel names element body (upd s ρ) (xs.map encX) =
      some (.normal (upd (xs.foldl (step ρ) s) ρ)) := by
    intro xs
    induction xs with
    | nil => intro s; simp [IR.Body.runFold]
    | cons x xs ih =>
      intro s
      obtain ⟨inner, hex, hb⟩ := hbody ρ s x hI
      simp only [List.map_cons, IR.Body.runFold, hex, hb, Option.bind_eq_bind, Option.bind_some,
        List.foldl_cons]
      exact ih (step ρ s x)
  have := key xs (dec ρ)
  rwa [hdec ρ hI] at this

/-- A loop body needs agreement only for elements of the input. The
environment invariant may carry conditions on captured number keys. -/
theorem runFold_foldl_on {α σ : Type} (fs : List (DeclRef × List String × IR.Body)) (fuel : Nat)
    (names : List String) (element : String) (body : IR.Body) (encX : α → Val N)
    (upd : σ → Eval.Env N → Eval.Env N) (dec : Eval.Env N → σ) (step : Eval.Env N → σ → α → σ)
    (I : Eval.Env N → Prop) (xs : List α)
    (hbody : ∀ ρ s x, I ρ → x ∈ xs → ∃ inner,
      IR.Body.exec fs fuel ((element, encX x) :: upd s ρ) body = some (.normal inner) ∧
        IR.bindState names inner (upd s ρ) = some (upd (step ρ s x) ρ))
    (hdec : ∀ ρ, I ρ → upd (dec ρ) ρ = ρ) (ρ : Eval.Env N) (hI : I ρ) :
    IR.Body.runFold fs fuel names element body ρ (xs.map encX) =
      some (.normal (upd (xs.foldl (step ρ) (dec ρ)) ρ)) := by
  have key : ∀ (ys : List α), (∀ x ∈ ys, x ∈ xs) → ∀ (s : σ),
      IR.Body.runFold fs fuel names element body (upd s ρ) (ys.map encX) =
        some (.normal (upd (ys.foldl (step ρ) s) ρ)) := by
    intro ys
    induction ys with
    | nil => intro _ s; simp [IR.Body.runFold]
    | cons x ys ih =>
      intro hmem s
      obtain ⟨inner, hex, hb⟩ := hbody ρ s x hI (hmem x (by simp))
      simp only [List.map_cons, IR.Body.runFold, hex, hb, Option.bind_eq_bind, Option.bind_some,
        List.foldl_cons]
      exact ih (fun y hy => hmem y (by simp [hy])) (step ρ s x)
  have := key xs (fun _ h => h) (dec ρ)
  rwa [hdec ρ hI] at this

/-- How one step of `forIn` ends, as the evaluator gives it: a `done` is a
`break`. -/
def stepOutcome {σ : Type} : ForInStep σ → Eval.Env N → Eval.Outcome N
  | .done _, ρ => .brk ρ
  | .yield _, ρ => .normal ρ

/-- A fold of the output whose body can `break`, and `forIn`, agree when one
run of the body and one step of `forIn` agree. A certificate proves a lemma
for each such loop from this one. -/
theorem runFold_forIn {α σ : Type} (fs : List (DeclRef × List String × IR.Body)) (fuel : Nat)
    (names : List String) (element : String) (body : IR.Body) (encX : α → Val N)
    (upd : σ → Eval.Env N → Eval.Env N) (dec : Eval.Env N → σ)
    (step : Eval.Env N → α → σ → ForInStep σ) (I : Eval.Env N → Prop)
    (hbody : ∀ ρ s x, I ρ → ∃ inner,
      IR.Body.exec fs fuel ((element, encX x) :: upd s ρ) body = some (stepOutcome (step ρ x s) inner) ∧
        IR.bindState names inner (upd s ρ) = some (upd (step ρ x s).value ρ))
    (hdec : ∀ ρ, I ρ → upd (dec ρ) ρ = ρ) (xs : List α) (ρ : Eval.Env N) (hI : I ρ) :
    IR.Body.runFold fs fuel names element body ρ (xs.map encX) =
      some (.normal (upd (Id.run (forIn xs (dec ρ) (step ρ))) ρ)) := by
  have key : ∀ (xs : List α) (s : σ), IR.Body.runFold fs fuel names element body (upd s ρ) (xs.map encX) =
      some (.normal (upd (Id.run (forIn xs s (step ρ))) ρ)) := by
    intro xs
    induction xs with
    | nil => intro s; simp [IR.Body.runFold]
    | cons x xs ih =>
      intro s
      obtain ⟨inner, hex, hb⟩ := hbody ρ s x hI
      cases hst : step ρ x s with
      | done s' =>
        rw [hst] at hex hb
        simp only [List.map_cons, IR.Body.runFold, hex, stepOutcome, hb, ForInStep.value,
          Option.bind_eq_bind, Option.bind_some, List.forIn_cons, hst]
        rfl
      | yield s' =>
        rw [hst] at hex hb
        simp only [List.map_cons, IR.Body.runFold, hex, stepOutcome, hb, ForInStep.value,
          Option.bind_eq_bind, Option.bind_some, List.forIn_cons, hst]
        exact ih s'
  have := key xs (dec ρ)
  rwa [hdec ρ hI] at this
/-- A loop with `break` needs agreement only on its input elements. -/
theorem runFold_forIn_on {α σ : Type} (fs : List (DeclRef × List String × IR.Body)) (fuel : Nat)
    (names : List String) (element : String) (body : IR.Body) (encX : α → Val N)
    (upd : σ → Eval.Env N → Eval.Env N) (dec : Eval.Env N → σ)
    (step : Eval.Env N → α → σ → ForInStep σ) (I : Eval.Env N → Prop) (xs : List α)
    (hbody : ∀ ρ s x, I ρ → x ∈ xs → ∃ inner,
      IR.Body.exec fs fuel ((element, encX x) :: upd s ρ) body = some (stepOutcome (step ρ x s) inner) ∧
        IR.bindState names inner (upd s ρ) = some (upd (step ρ x s).value ρ))
    (hdec : ∀ ρ, I ρ → upd (dec ρ) ρ = ρ) (ρ : Eval.Env N) (hI : I ρ) :
    IR.Body.runFold fs fuel names element body ρ (xs.map encX) =
      some (.normal (upd (Id.run (forIn xs (dec ρ) (step ρ))) ρ)) := by
  have key : ∀ (ys : List α), (∀ x ∈ ys, x ∈ xs) → ∀ (s : σ),
      IR.Body.runFold fs fuel names element body (upd s ρ) (ys.map encX) =
        some (.normal (upd (Id.run (forIn ys s (step ρ))) ρ)) := by
    intro ys
    induction ys with
    | nil => intro _ s; simp [IR.Body.runFold]
    | cons x ys ih =>
      intro hmem s
      obtain ⟨inner, hex, hb⟩ := hbody ρ s x hI (hmem x (by simp))
      cases hst : step ρ x s with
      | done s' =>
        rw [hst] at hex hb
        simp only [List.map_cons, IR.Body.runFold, hex, stepOutcome, hb, ForInStep.value,
          Option.bind_eq_bind, Option.bind_some, List.forIn_cons, hst]
        rfl
      | yield s' =>
        rw [hst] at hex hb
        simp only [List.map_cons, IR.Body.runFold, hex, stepOutcome, hb, ForInStep.value,
          Option.bind_eq_bind, Option.bind_some, List.forIn_cons, hst]
        exact ih (fun y hy => hmem y (by simp [hy])) s'
  have := key xs (fun _ h => h) (dec ρ)
  rwa [hdec ρ hI] at this

@[simp] theorem truthy_bool (b : Bool) : (Val.bool b : Val N).truthy = b := rfl

/-- Erase callable annotations before simplifying its body. In particular,
the printer link must not evaluate a body in an as-yet unbound environment. -/
theorem applyBound_erase [IR.Constants N] (fs : List (DeclRef × List String × IR.Body))
    (fuel : Nat) (ρ : Eval.Env N) (fn : tolean.IR.Lambda IR.Ty IR.Expr) :
    fn.applyBound .undefined (fun inner => IR.Expr.eval fs fuel inner fn.body) ρ =
      IR.Expr.evalCallback fs fuel ρ (fn.params.map (fun p => (p.1, p.2.1))) fn.body := by
  funext args
  exact evalLambda_erase fs fuel ρ fn args

/-- Erase the method's unused implicit arguments for certificate matching.
This is a projection of the generic evaluator, not another method evaluator. -/
theorem run_erasedCallback [IR.Constants N] (method : IR.ListMethod) (fs : List (DeclRef × List String × IR.Body))
    (fuel : Nat) (ρ : Eval.Env N) (param : String) (body : IR.Expr) (xs : List (Val N)) :
    ArrayCallback.run Eval.arrayCallbackModel (IR.callbackOperation method)
      (IR.Expr.evalCallback fs fuel ρ (IR.callbackParameters param method) body) xs =
      (let index : Nat → Val N := fun i => Val.num (JSNumber.ofSafeInt i)
       let unary := IR.Expr.evalCallback fs fuel ρ [(0, param)] body
       match method with
       | .map => Val.list <$> ArrayCallback.map index unary 0 xs
       | .mapIdx other => Val.list <$> ArrayCallback.map index
           (IR.Expr.evalCallback fs fuel ρ [(1, other), (0, param)] body) 0 xs
       | .filter => Val.list <$> ArrayCallback.filter Val.truthy index unary xs
       | .any => (fun found => Val.bool found.isSome) <$> ArrayCallback.find Val.truthy index unary true xs
       | .all => (fun found => Val.bool found.isNone) <$> ArrayCallback.find Val.truthy index unary false xs
       | .find => (fun found => found.getD .undefined) <$> ArrayCallback.find Val.truthy index unary true xs
       | .findIndex => (fun found => Val.num (JSNumber.ofSafeInt
           ((found.map Int.ofNat).getD (-1)))) <$> ArrayCallback.findIndex Val.truthy index unary xs
       | .findLast => (fun found => found.getD .undefined) <$> ArrayCallback.find Val.truthy index unary true xs.reverse
       | .sortWith other => Val.list <$> Eval.sortValues
           (ArrayCallback.compare Eval.arrayCallbackModel.isUndefined Eval.arrayCallbackModel.sign
             (IR.Expr.evalCallback fs fuel ρ [(1, other), (0, param)] body)) xs) := by
  cases method <;>
    simp [ArrayCallback.run, IR.callbackOperation, IR.callbackParameters,
      ArrayCallback.map, ArrayCallback.filter, ArrayCallback.any, ArrayCallback.every,
      ArrayCallback.find, ArrayCallback.findPair, ArrayCallback.findIndex,
      ArrayCallback.findLast, ArrayCallback.sort, Eval.arrayCallbackModel,
      IR.Expr.evalCallback, Option.map_map, Function.comp_def]
  all_goals rfl

/-- A saturated application rewrites without unfolding callback functions
that symbolic-input certificate lemmas still need to match. -/
theorem evalCallback_args [IR.Constants N] (fs : List (DeclRef × List String × IR.Body))
    (fuel : Nat) (ρ : Eval.Env N) (params : List (Nat × String)) (body : IR.Expr)
    (args : List (Val N)) :
    IR.Expr.evalCallback fs fuel ρ params body args =
      IR.Expr.eval fs fuel
        ((params.map fun (i, name) => (name, args[i]?.getD .undefined)).reverse ++ ρ) body := rfl

/-- Mapping needs agreement only on the input elements. -/
theorem evalMap_map_on {α β : Type} (fs : List (DeclRef × List String × IR.Body)) (fuel : Nat)
    (ρ : Eval.Env N) (param : String) (body : IR.Expr) (encX : α → Val N) (encY : β → Val N)
    (f : α → β) (xs : List α)
    (hb : ∀ x ∈ xs, IR.Expr.eval fs fuel ((param, encX x) :: ρ) body = some (encY (f x))) :
    ArrayCallback.map (fun i => .num (JSNumber.ofSafeInt i))
      (IR.Expr.evalCallback fs fuel ρ [(0, param)] body) 0 (xs.map encX) =
      some ((xs.map f).map encY) := by
  let step := fun (i : Nat) x => some <$> IR.Expr.evalCallback fs fuel ρ [(0, param)] body
    [x, .num (JSNumber.ofSafeInt i)]
  have h := ArrayCallback.collect_mapIdx_on step encX encY (fun _ x => f x) xs 0
    (by intro i x hx; simp [step, IR.Expr.evalCallback, hb x hx])
  have hk : xs.mapIdx (fun _ x => f x) = xs.map f := by
    apply List.ext_getElem?
    intro i
    simp
  simpa only [ArrayCallback.map, step, hk] using h

/-- Ordinary mapping is the index-ignoring instance of the shared collection
proof. -/
theorem evalMap_map {α β : Type} (fs : List (DeclRef × List String × IR.Body)) (fuel : Nat)
    (ρ : Eval.Env N) (param : String) (body : IR.Expr) (encX : α → Val N) (encY : β → Val N)
    (f : α → β) (hb : ∀ x, IR.Expr.eval fs fuel ((param, encX x) :: ρ) body = some (encY (f x))) :
    ∀ xs : List α, ArrayCallback.map (fun i => .num (JSNumber.ofSafeInt i))
      (IR.Expr.evalCallback fs fuel ρ [(0, param)] body) 0 (xs.map encX) =
      some ((xs.map f).map encY) :=
  fun xs => evalMap_map_on fs fuel ρ param body encX encY f xs (fun x _ => hb x)

/-- The same for `List.mapIdx`, whose function also takes the index, where the
first element is at `start`. -/
theorem evalMapIdx_from {α β : Type} (fs : List (DeclRef × List String × IR.Body)) (fuel : Nat)
    (ρ : Eval.Env N) (param index : String) (body : IR.Expr) (encX : α → Val N) (encY : β → Val N)
    (f : Nat → α → β)
    (hb : ∀ (n : Nat) x, IR.Expr.eval fs fuel ((param, encX x) :: (index, .num (JSNumber.ofSafeInt n)) :: ρ) body =
      some (encY (f n x))) :
    ∀ (xs : List α) (start : Nat), ArrayCallback.map (fun i => .num (JSNumber.ofSafeInt i))
      (IR.Expr.evalCallback fs fuel ρ [(1, index), (0, param)] body) start (xs.map encX) =
      some ((xs.mapIdx fun k => f (start + k)).map encY) := by
  intro xs start
  apply ArrayCallback.collect_mapIdx_on
  intro i x _
  simp [IR.Expr.evalCallback, hb i x]

/-- A callback of `map` that reads the index and a Lean function agree on the
elements of a list when they agree on each element at each index. -/
theorem evalMapIdx_mapIdx {α β : Type} (fs : List (DeclRef × List String × IR.Body)) (fuel : Nat)
    (ρ : Eval.Env N) (param index : String) (body : IR.Expr) (encX : α → Val N) (encY : β → Val N)
    (f : Nat → α → β)
    (hb : ∀ (n : Nat) x, IR.Expr.eval fs fuel ((param, encX x) :: (index, .num (JSNumber.ofSafeInt n)) :: ρ) body =
      some (encY (f n x)))
    (xs : List α) :
    ArrayCallback.map (fun i => .num (JSNumber.ofSafeInt i))
      (IR.Expr.evalCallback fs fuel ρ [(1, index), (0, param)] body) 0 (xs.map encX) =
      some ((xs.mapIdx f).map encY) := by
  simpa using evalMapIdx_from fs fuel ρ param index body encX encY f hb xs 0

/-- The position of the first element for which `body` is true, as
`List.findIdx?` finds it, where the first element is at `start`. -/
theorem evalFindIdx_from {α : Type} (fs : List (DeclRef × List String × IR.Body)) (fuel : Nat)
    (ρ : Eval.Env N) (param : String) (body : IR.Expr) (encX : α → Val N) (p : α → Bool)
    (hb : ∀ x, IR.Expr.eval fs fuel ((param, encX x) :: ρ) body = some (.bool (p x))) :
    ∀ (xs : List α) (start : Nat),
      (fun found => found.map Prod.fst) <$>
        ArrayCallback.search (fun i x => Val.truthy <$>
          IR.Expr.evalCallback fs fuel ρ [(0, param)] body [x, .num (JSNumber.ofSafeInt i)])
          start (xs.map encX) =
      some ((xs.findIdx? p).map (· + start)) := by
  simp [IR.Expr.evalCallback, -Option.map_eq_some_iff]
  intro xs
  induction xs with
  | nil => intro start; rfl
  | cons x xs ih =>
    intro start
    simp only [List.map_cons, ArrayCallback.search, hb x, Option.map_some, truthy_bool,
      Option.bind_eq_bind, Option.bind_some, List.findIdx?_cons]
    cases p x
    · simp only [Bool.false_eq_true, if_false, Option.pure_def, Option.bind_some]
      rw [ih (start + 1)]
      have key : (fun k => k + (start + 1)) = ((fun k => k + start) ∘ fun i => i + 1) := by
        funext k; simp only [Function.comp_apply]; omega
      simp [key]
    · simp

/-- The same from the first element: `findIndex` is `List.findIdx?`. -/
theorem evalFindIdx_findIdx {α : Type} (fs : List (DeclRef × List String × IR.Body)) (fuel : Nat)
    (ρ : Eval.Env N) (param : String) (body : IR.Expr) (encX : α → Val N) (p : α → Bool)
    (hb : ∀ x, IR.Expr.eval fs fuel ((param, encX x) :: ρ) body = some (.bool (p x))) (xs : List α) :
    ArrayCallback.findIndex Val.truthy (fun i => .num (JSNumber.ofSafeInt i))
      (IR.Expr.evalCallback fs fuel ρ [(0, param)] body) (xs.map encX) = some (xs.findIdx? p) := by
  simpa [ArrayCallback.findIndex, ArrayCallback.findPair] using evalFindIdx_from fs fuel ρ param body encX p hb xs 0

/-- A callback of `reduce` and a Lean function agree on a list when they agree
on each value so far and each element. A certificate proves a lemma for each
call of `reduce` from this one. -/
theorem evalReduce_foldl {α β : Type} (fs : List (DeclRef × List String × IR.Body)) (fuel : Nat)
    (ρ : Eval.Env N) (acc param : String) (body : IR.Expr) (encA : β → Val N) (encX : α → Val N)
    (f : β → α → β)
    (hb : ∀ a x, IR.Expr.eval fs fuel ((param, encX x) :: (acc, encA a) :: ρ) body = some (encA (f a x))) :
    ∀ (xs : List α) (a : β), ArrayCallback.reduce (fun i => .num (JSNumber.ofSafeInt i))
      (IR.Expr.evalCallback fs fuel ρ [(0, acc), (1, param)] body) (encA a) (xs.map encX) =
      some (encA (xs.foldl f a)) := by
  simp [ArrayCallback.reduce, IR.Expr.evalCallback]
  intro xs
  induction xs with
  | nil => intro a; rfl
  | cons x xs ih =>
    intro a
    simp [hb a x, ArrayCallback.fold_const_index (j := 0), ih]

/-- The same, for any initial value `v` that encodes what `dec` reads back from
it. A certificate states its lemma for a callback of `reduce` this way: the
proof that links a function unfolds the encoding of the initial value, such
as `encList Val.int init` to `Val.list (List.map Val.int init)`, so the lemma
must match the unfolded value too. -/
theorem evalReduce_foldl_val {α β : Type} (fs : List (DeclRef × List String × IR.Body)) (fuel : Nat)
    (ρ : Eval.Env N) (acc param : String) (body : IR.Expr) (encA : β → Val N) (encX : α → Val N)
    (f : β → α → β) (dec : Option (Val N) → β)
    (hb : ∀ a x, IR.Expr.eval fs fuel ((param, encX x) :: (acc, encA a) :: ρ) body = some (encA (f a x)))
    (xs : List α) (v : Val N) (hv : encA (dec (some v)) = v) :
    ArrayCallback.reduce (fun i => .num (JSNumber.ofSafeInt i))
      (IR.Expr.evalCallback fs fuel ρ [(0, acc), (1, param)] body) v (xs.map encX) =
      some (encA (xs.foldl f (dec (some v)))) := by
  have := evalReduce_foldl fs fuel ρ acc param body encA encX f hb xs (dec (some v))
  rwa [hv] at this

/-- The named certificate interface is an instance of generic method
application; the method's implicit array argument is not a declared binder. -/
theorem run_reduce_out [IR.Constants N] (fs : List (DeclRef × List String × IR.Body))
    (fuel : Nat) (ρ : Eval.Env N) (acc param : String) (body : IR.Expr)
    (init : Val N) (xs : List (Val N)) :
    ArrayCallback.run Eval.arrayCallbackModel .reduce
      (IR.Expr.evalCallback fs fuel ρ [(0, acc), (1, param)] body) xs (some init) =
      ArrayCallback.reduce (fun i => .num (JSNumber.ofSafeInt i))
        (IR.Expr.evalCallback fs fuel ρ [(0, acc), (1, param)] body) init xs := by
  simp [ArrayCallback.run, ArrayCallback.reduce, IR.Expr.evalCallback,
    Eval.arrayCallbackModel]

/-- Filtering needs agreement only on the input elements. -/
theorem evalFilter_filter_on {α : Type} (fs : List (DeclRef × List String × IR.Body)) (fuel : Nat)
    (ρ : Eval.Env N) (param : String) (body : IR.Expr) (encX : α → Val N) (p : α → Bool)
    (xs : List α)
    (hb : ∀ x ∈ xs, IR.Expr.eval fs fuel ((param, encX x) :: ρ) body = some (.bool (p x))) :
    ArrayCallback.filter Val.truthy (fun i => .num (JSNumber.ofSafeInt i))
      (IR.Expr.evalCallback fs fuel ρ [(0, param)] body) (xs.map encX) =
      some ((xs.filter p).map encX) := by
  simp [ArrayCallback.filter, IR.Expr.evalCallback]
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at hb
    cases hp : p x <;> simp [ArrayCallback.collect, hb.1, ih hb.2, hp,
      ArrayCallback.collect_const_index (j := 0)]

/-- The same for `filter`. -/
theorem evalFilter_filter {α : Type} (fs : List (DeclRef × List String × IR.Body)) (fuel : Nat)
    (ρ : Eval.Env N) (param : String) (body : IR.Expr) (encX : α → Val N) (p : α → Bool)
    (hb : ∀ x, IR.Expr.eval fs fuel ((param, encX x) :: ρ) body = some (.bool (p x))) :
    ∀ xs : List α, ArrayCallback.filter Val.truthy (fun i => .num (JSNumber.ofSafeInt i))
      (IR.Expr.evalCallback fs fuel ρ [(0, param)] body) (xs.map encX) =
      some ((xs.filter p).map encX) := by
  intro xs
  exact evalFilter_filter_on fs fuel ρ param body encX p xs (fun x _ => hb x)

/-- The first element for which `body` is `want`, as `List.find?` finds it. -/
theorem evalFind_find {α : Type} (fs : List (DeclRef × List String × IR.Body)) (fuel : Nat)
    (ρ : Eval.Env N) (param : String) (body : IR.Expr) (encX : α → Val N) (p : α → Bool) (want : Bool)
    (hb : ∀ x, IR.Expr.eval fs fuel ((param, encX x) :: ρ) body = some (.bool (p x))) :
    ∀ xs : List α, ArrayCallback.find Val.truthy (fun i => .num (JSNumber.ofSafeInt i))
      (IR.Expr.evalCallback fs fuel ρ [(0, param)] body) want (xs.map encX) =
      some ((xs.find? fun x => p x == want).map encX) := by
  simp [ArrayCallback.find, ArrayCallback.findPair, IR.Expr.evalCallback,
    -Option.map_eq_some_iff]
  intro xs
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, ArrayCallback.search, hb x, Option.map_some, truthy_bool,
      Option.bind_eq_bind, Option.bind_some, List.find?_cons]
    cases p x == want <;>
      simp [ArrayCallback.search_value_const_index (j := 0), ih, -Option.map_eq_some_iff]

/-- The same for `find` and `some`, which stop at the first element that passes. -/
theorem evalFind_true {α : Type} (fs : List (DeclRef × List String × IR.Body)) (fuel : Nat)
    (ρ : Eval.Env N) (param : String) (body : IR.Expr) (encX : α → Val N) (p : α → Bool)
    (hb : ∀ x, IR.Expr.eval fs fuel ((param, encX x) :: ρ) body = some (.bool (p x))) (xs : List α) :
    ArrayCallback.find Val.truthy (fun i => .num (JSNumber.ofSafeInt i))
      (IR.Expr.evalCallback fs fuel ρ [(0, param)] body) true (xs.map encX) =
      some ((xs.find? p).map encX) := by
  simpa using evalFind_find fs fuel ρ param body encX p true hb xs

/-- The same for `every`, which stops at the first element that fails. -/
theorem evalFind_false {α : Type} (fs : List (DeclRef × List String × IR.Body)) (fuel : Nat)
    (ρ : Eval.Env N) (param : String) (body : IR.Expr) (encX : α → Val N) (p : α → Bool)
    (hb : ∀ x, IR.Expr.eval fs fuel ((param, encX x) :: ρ) body = some (.bool (p x))) (xs : List α) :
    ArrayCallback.find Val.truthy (fun i => .num (JSNumber.ofSafeInt i))
      (IR.Expr.evalCallback fs fuel ρ [(0, param)] body) false (xs.map encX) =
      some ((xs.find? fun x => !p x).map encX) := by
  simpa using evalFind_find fs fuel ρ param body encX p false hb xs

/-- Finding needs agreement only on the input elements. -/
theorem evalFind_find_on {α : Type} (fs : List (DeclRef × List String × IR.Body)) (fuel : Nat)
    (ρ : Eval.Env N) (param : String) (body : IR.Expr) (encX : α → Val N) (p : α → Bool) (want : Bool)
    (xs : List α)
    (hb : ∀ x ∈ xs, IR.Expr.eval fs fuel ((param, encX x) :: ρ) body = some (.bool (p x))) :
    ArrayCallback.find Val.truthy (fun i => .num (JSNumber.ofSafeInt i))
      (IR.Expr.evalCallback fs fuel ρ [(0, param)] body) want (xs.map encX) =
      some ((xs.find? fun x => p x == want).map encX) := by
  simp [ArrayCallback.find, ArrayCallback.findPair, IR.Expr.evalCallback,
    -Option.map_eq_some_iff]
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at hb
    simp only [List.map_cons, ArrayCallback.search, hb.1, Option.map_some, truthy_bool,
      Option.bind_eq_bind, Option.bind_some, List.find?_cons]
    cases p x == want
    · simp [ArrayCallback.search_value_const_index (j := 0), ih hb.2, -Option.map_eq_some_iff]
    · simp

/-- `find` and `some` need agreement only on the input elements. -/
theorem evalFind_true_on {α : Type} (fs : List (DeclRef × List String × IR.Body)) (fuel : Nat)
    (ρ : Eval.Env N) (param : String) (body : IR.Expr) (encX : α → Val N) (p : α → Bool)
    (xs : List α)
    (hb : ∀ x ∈ xs, IR.Expr.eval fs fuel ((param, encX x) :: ρ) body = some (.bool (p x))) :
    ArrayCallback.find Val.truthy (fun i => .num (JSNumber.ofSafeInt i))
      (IR.Expr.evalCallback fs fuel ρ [(0, param)] body) true (xs.map encX) =
      some ((xs.find? p).map encX) := by
  simpa using evalFind_find_on fs fuel ρ param body encX p true xs hb

/-- `every` needs agreement only on the input elements. -/
theorem evalFind_false_on {α : Type} (fs : List (DeclRef × List String × IR.Body)) (fuel : Nat)
    (ρ : Eval.Env N) (param : String) (body : IR.Expr) (encX : α → Val N) (p : α → Bool)
    (xs : List α)
    (hb : ∀ x ∈ xs, IR.Expr.eval fs fuel ((param, encX x) :: ρ) body = some (.bool (p x))) :
    ArrayCallback.find Val.truthy (fun i => .num (JSNumber.ofSafeInt i))
      (IR.Expr.evalCallback fs fuel ρ [(0, param)] body) false (xs.map encX) =
      some ((xs.find? fun x => !p x).map encX) := by
  simpa using evalFind_find_on fs fuel ρ param body encX p false xs hb

/-- `findIndex` needs agreement only on the input elements. -/
theorem evalFindIdx_from_on {α : Type} (fs : List (DeclRef × List String × IR.Body)) (fuel : Nat)
    (ρ : Eval.Env N) (param : String) (body : IR.Expr) (encX : α → Val N) (p : α → Bool)
    (xs : List α)
    (hb : ∀ x ∈ xs, IR.Expr.eval fs fuel ((param, encX x) :: ρ) body = some (.bool (p x))) :
    ∀ start : Nat,
      (fun found => found.map Prod.fst) <$>
        ArrayCallback.search (fun i x => Val.truthy <$>
          IR.Expr.evalCallback fs fuel ρ [(0, param)] body [x, .num (JSNumber.ofSafeInt i)])
          start (xs.map encX) =
      some ((xs.findIdx? p).map (· + start)) := by
  simp [IR.Expr.evalCallback, -Option.map_eq_some_iff]
  induction xs with
  | nil => intro start; rfl
  | cons x xs ih =>
    intro start
    simp only [List.mem_cons, forall_eq_or_imp] at hb
    simp only [List.map_cons, ArrayCallback.search, hb.1, Option.map_some, truthy_bool,
      Option.bind_eq_bind, Option.bind_some, List.findIdx?_cons]
    cases p x
    · simp only [Bool.false_eq_true, if_false, Option.pure_def, Option.bind_some]
      rw [ih hb.2 (start + 1)]
      have key : (fun k => k + (start + 1)) = ((fun k => k + start) ∘ fun i => i + 1) := by
        funext k; simp only [Function.comp_apply]; omega
      simp [key]
    · simp

/-- The same from the first element. -/
theorem evalFindIdx_findIdx_on {α : Type} (fs : List (DeclRef × List String × IR.Body)) (fuel : Nat)
    (ρ : Eval.Env N) (param : String) (body : IR.Expr) (encX : α → Val N) (p : α → Bool)
    (xs : List α)
    (hb : ∀ x ∈ xs, IR.Expr.eval fs fuel ((param, encX x) :: ρ) body = some (.bool (p x))) :
    ArrayCallback.findIndex Val.truthy (fun i => .num (JSNumber.ofSafeInt i))
      (IR.Expr.evalCallback fs fuel ρ [(0, param)] body) (xs.map encX) = some (xs.findIdx? p) := by
  simpa [ArrayCallback.findIndex, ArrayCallback.findPair] using evalFindIdx_from_on fs fuel ρ param body encX p xs hb 0

/-- `some` is `List.any`. -/
@[simp] theorem find?_isSome {α : Type} (p : α → Bool) (xs : List α) :
    (xs.find? p).isSome = xs.any p := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : p x <;> simp_all

/-- `every` is `List.all`. -/
@[simp] theorem find?_not_isNone {α : Type} (p : α → Bool) (xs : List α) :
    (xs.find? fun x => !p x).isNone = xs.all p := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : p x <;> simp_all

omit [JSNumber N] in
/-- `find` gives `undefined` when no element passes, as an optional value does. -/
@[simp] theorem getD_map_undefined {α : Type} (enc : α → Val N) (o : Option α) :
    (o.map enc).getD .undefined = Eval.encUndef enc o := by
  cases o <;> rfl

/-- How one step of `forIn` ends in a loop that a `return` can end, where
`getRet` reads the value to return from the state: with one, a `done` is a
`return`, and without one it is a `break`. -/
def retOutcome {R τ : Type} (encR : R → Val N) (getRet : τ → Option R) :
    ForInStep τ → Eval.Env N → Eval.Outcome N
  | .done t, ρ => match getRet t with
    | some r => .ret (.ok (encR r))
    | none => .brk ρ
  | .yield _, ρ => .normal ρ

/-- What a loop that a `return` can end gives for its final state `t`: the
value to return, or the locals at its end. -/
def retResult {R σ τ : Type} (encR : R → Val N) (getRet : τ → Option R) (getS : τ → σ)
    (upd : σ → Eval.Env N → Eval.Env N) (ρ : Eval.Env N) (t : τ) : Eval.Outcome N :=
  tolean.Runtime.LoopResult.run (tolean.Runtime.LoopResult.ofParts (getRet t) (getS t))
    (fun r => .ret (.ok (encR r)))
    (fun s => .normal (upd s ρ))

omit [JSNumber N] in
/-- The result of a returning loop whose state keeps its return value and
accumulator separately. A completed loop updates the environment from the
accumulator; an early return ignores that final accumulator. -/
theorem retResult_pair {R σ : Type} (encR : R → Val N)
    (upd : σ → Eval.Env N → Eval.Env N) (ρ : Eval.Env N) (t : Option R × σ) :
    retResult encR Prod.fst Prod.snd upd ρ t =
      match t.1 with
      | some r => .ret (.ok (encR r))
      | none => .normal (upd t.2 ρ) := by
  cases t with
  | mk r s => cases r <;> rfl

omit [JSNumber N] in
/-- Equality of loop states carries through their return slots. -/
theorem fst_eq_of_eq {α β : Type} {x y : α × β} (h : x = y) : x.1 = y.1 :=
  congrArg Prod.fst h

/-- A fold of the output whose body can `return`, and `forIn`, agree when one
run of the body and one step of `forIn` agree. The state of `forIn` holds
the value to return, which `getRet` reads, and the locals, which `getS`
reads; `init` starts it with no value. A certificate proves a lemma for each
such loop from this one. -/
theorem runFold_forInRet {α σ τ R : Type} (fs : List (DeclRef × List String × IR.Body)) (fuel : Nat)
    (names : List String) (element : String) (body : IR.Body) (encX : α → Val N) (encR : R → Val N)
    (getRet : τ → Option R) (getS : τ → σ) (init : σ → τ)
    (upd : σ → Eval.Env N → Eval.Env N) (dec : Eval.Env N → σ)
    (step : Eval.Env N → α → τ → ForInStep τ) (I : Eval.Env N → Prop)
    (hinit : ∀ s, getRet (init s) = none ∧ getS (init s) = s)
    (hbody : ∀ ρ s x, I ρ → ∃ inner,
      IR.Body.exec fs fuel ((element, encX x) :: upd s ρ) body =
        some (retOutcome encR getRet (step ρ x (init s)) inner) ∧
      (getRet (step ρ x (init s)).value = none →
        IR.bindState names inner (upd s ρ) = some (upd (getS (step ρ x (init s)).value) ρ)) ∧
      ∀ t, step ρ x (init s) = .yield t → t = init (getS t) ∧ getRet t = none)
    (hdec : ∀ ρ, I ρ → upd (dec ρ) ρ = ρ) (xs : List α) (ρ : Eval.Env N) (hI : I ρ) :
    IR.Body.runFold fs fuel names element body ρ (xs.map encX) =
      some (retResult encR getRet getS upd ρ (Id.run (forIn xs (init (dec ρ)) (step ρ)))) := by
  have key : ∀ (xs : List α) (s : σ), IR.Body.runFold fs fuel names element body (upd s ρ) (xs.map encX) =
      some (retResult encR getRet getS upd ρ (Id.run (forIn xs (init s) (step ρ)))) := by
    intro xs
    induction xs with
    | nil => intro s; simp [IR.Body.runFold, retResult, tolean.Runtime.LoopResult.run,
      tolean.Runtime.LoopResult.ofParts, (hinit s).1, (hinit s).2]
    | cons x xs ih =>
      intro s
      obtain ⟨inner, hex, hb, hy⟩ := hbody ρ s x hI
      cases hst : step ρ x (init s) with
      | done t =>
        rw [hst] at hex hb
        cases hr : getRet t with
        | some r =>
          simp only [List.map_cons, IR.Body.runFold, hex, retOutcome, hr, Option.bind_eq_bind,
            Option.bind_some, List.forIn_cons, hst]
          simp [retResult, tolean.Runtime.LoopResult.run, tolean.Runtime.LoopResult.ofParts, hr]
        | none =>
          simp only [ForInStep.value] at hb
          simp only [List.map_cons, IR.Body.runFold, hex, retOutcome, hr, hb hr, Option.bind_eq_bind,
            Option.bind_some, List.forIn_cons, hst]
          simp [retResult, tolean.Runtime.LoopResult.run, tolean.Runtime.LoopResult.ofParts, hr]
      | yield t =>
        obtain ⟨ht, hr⟩ := hy t hst
        rw [hst] at hex hb
        simp only [ForInStep.value] at hb
        have hstep : Id.run (forIn (x :: xs) (init s) (step ρ)) = Id.run (forIn xs t (step ρ)) := by
          simp [List.forIn_cons, hst]
        rw [hstep]
        simp only [List.map_cons, IR.Body.runFold, hex, retOutcome, hb hr, Option.bind_eq_bind,
          Option.bind_some]
        have := ih (getS t)
        rwa [← ht] at this
  have := key xs (dec ρ)
  rwa [hdec ρ hI] at this

/-- A loop with `return` needs agreement only on its input elements. -/
theorem runFold_forInRet_on {α σ τ R : Type} (fs : List (DeclRef × List String × IR.Body)) (fuel : Nat)
    (names : List String) (element : String) (body : IR.Body) (encX : α → Val N) (encR : R → Val N)
    (getRet : τ → Option R) (getS : τ → σ) (init : σ → τ)
    (upd : σ → Eval.Env N → Eval.Env N) (dec : Eval.Env N → σ)
    (step : Eval.Env N → α → τ → ForInStep τ) (I : Eval.Env N → Prop)
    (hinit : ∀ s, getRet (init s) = none ∧ getS (init s) = s) (xs : List α)
    (hbody : ∀ ρ s x, I ρ → x ∈ xs → ∃ inner,
      IR.Body.exec fs fuel ((element, encX x) :: upd s ρ) body =
        some (retOutcome encR getRet (step ρ x (init s)) inner) ∧
      (getRet (step ρ x (init s)).value = none →
        IR.bindState names inner (upd s ρ) = some (upd (getS (step ρ x (init s)).value) ρ)) ∧
      ∀ t, step ρ x (init s) = .yield t → t = init (getS t) ∧ getRet t = none)
    (hdec : ∀ ρ, I ρ → upd (dec ρ) ρ = ρ) (ρ : Eval.Env N) (hI : I ρ) :
    IR.Body.runFold fs fuel names element body ρ (xs.map encX) =
      some (retResult encR getRet getS upd ρ (Id.run (forIn xs (init (dec ρ)) (step ρ)))) := by
  have key : ∀ (ys : List α), (∀ x ∈ ys, x ∈ xs) → ∀ (s : σ),
      IR.Body.runFold fs fuel names element body (upd s ρ) (ys.map encX) =
        some (retResult encR getRet getS upd ρ (Id.run (forIn ys (init s) (step ρ)))) := by
    intro ys
    induction ys with
    | nil => intro _ s; simp [IR.Body.runFold, retResult, tolean.Runtime.LoopResult.run,
      tolean.Runtime.LoopResult.ofParts, (hinit s).1, (hinit s).2]
    | cons x ys ih =>
      intro hmem s
      obtain ⟨inner, hex, hb, hy⟩ := hbody ρ s x hI (hmem x (by simp))
      cases hst : step ρ x (init s) with
      | done t =>
        rw [hst] at hex hb
        cases hr : getRet t with
        | some r =>
          simp only [List.map_cons, IR.Body.runFold, hex, retOutcome, hr, Option.bind_eq_bind,
            Option.bind_some, List.forIn_cons, hst]
          simp [retResult, tolean.Runtime.LoopResult.run, tolean.Runtime.LoopResult.ofParts, hr]
        | none =>
          simp only [ForInStep.value] at hb
          simp only [List.map_cons, IR.Body.runFold, hex, retOutcome, hr, hb hr, Option.bind_eq_bind,
            Option.bind_some, List.forIn_cons, hst]
          simp [retResult, tolean.Runtime.LoopResult.run, tolean.Runtime.LoopResult.ofParts, hr]
      | yield t =>
        obtain ⟨ht, hr⟩ := hy t hst
        rw [hst] at hex hb
        simp only [ForInStep.value] at hb
        have hstep : Id.run (forIn (x :: ys) (init s) (step ρ)) = Id.run (forIn ys t (step ρ)) := by
          simp [List.forIn_cons, hst]
        rw [hstep]
        simp only [List.map_cons, IR.Body.runFold, hex, retOutcome, hb hr, Option.bind_eq_bind,
          Option.bind_some]
        have := ih (fun y hy => hmem y (by simp [hy])) (getS t)
        rwa [← ht] at this
  have := key xs (fun _ h => h) (dec ρ)
  rwa [hdec ρ hI] at this

/-- A returning fold runs its rest only after completion. Keep the rest as a
continuation of the shared loop result, so a proof can rewrite one loop before
it opens the next one. -/
theorem bodyExec_fold_compose
    (fs : List (DeclRef × List String × IR.Body)) (fuel : Nat)
    (names : List String) (element : String) (body : IR.Body)
    (items : IR.Expr) (rest : IR.Body)
    (info : tolean.IR.LoopInfo tolean.TypeScript.IR.TyExt) (ρ : Eval.Env N) :
    IR.Body.exec fs fuel ρ (.fold names element body items rest info) =
      match IR.Expr.eval fs fuel ρ items with
      | some (.list vs) =>
        match IR.Body.runFold fs fuel names element body ρ vs with
        | some (.normal state) =>
          tolean.Runtime.LoopResult.run (.completed state)
            (fun value => some (Eval.Outcome.ret value))
            (fun state => IR.Body.exec fs fuel state rest)
        | some (.ret value) =>
          tolean.Runtime.LoopResult.run (.returned value)
            (fun value => some (Eval.Outcome.ret value))
            (fun state => IR.Body.exec fs fuel state rest)
        | some (.brk _) | some (.cont _) | none => none
      | some _ | none => none := by
  simp only [IR.Body.exec]
  all_goals repeat' (split <;> simp_all [Option.bind, tolean.Runtime.LoopResult.run])

/-- `includes` on the encoded elements of a list, when SameValueZero of `v`
and each element is a test `p` of the element. -/
theorem includesVal_map {α : Type} (enc : α → Val N) (v : Val N) (p : α → Bool)
    (h : ∀ y, Eval.sameValueZero v (enc y) = some (p y)) :
    ∀ xs : List α, Eval.includesVal v (xs.map enc) = some (xs.any p)
  | [] => by simp [Eval.includesVal]
  | y :: ys => by
    simp only [List.map_cons, Eval.includesVal, h y, Option.bind_eq_bind, Option.bind_some, List.any_cons]
    cases p y
    · simp [includesVal_map enc v p h ys]
    · simp

/-- `includes` of `v` is membership of `x`, when `v` is the same as the
encoding of an element exactly when the element is `x`. A certificate states
it for each constructor of a literal union. -/
theorem includesVal_enc {α : Type} [DecidableEq α] (enc : α → Val N) (v : Val N) (x : α)
    (h : ∀ y, Eval.sameValueZero v (enc y) = some (decide (y = x))) (xs : List α) :
    Eval.includesVal v (xs.map enc) = some (decide (x ∈ xs)) := by
  rw [includesVal_map enc v _ h]
  induction xs with
  | nil => simp
  | cons y ys ih => by_cases hy : y = x <;> simp_all [eq_comm]

@[simp] theorem includesVal_int (x : Int) (xs : List Int) :
    Eval.includesVal (N := N) (.int x) (xs.map .int) = some (decide (x ∈ xs)) :=
  includesVal_enc _ _ _ (fun y => by simp [Eval.sameValueZero, Eval.strictEq, eq_comm]) xs

@[simp] theorem includesVal_bool (x : Bool) (xs : List Bool) :
    Eval.includesVal (N := N) (.bool x) (xs.map .bool) = some (decide (x ∈ xs)) :=
  includesVal_enc _ _ _ (fun y => by simp [Eval.sameValueZero, Eval.strictEq, eq_comm]) xs

@[simp] theorem includesVal_str (x : JSString) (xs : List JSString) :
    Eval.includesVal (N := N) (.str x) (xs.map .str) = some (decide (x ∈ xs)) :=
  includesVal_enc _ _ _ (fun y => by simp [Eval.sameValueZero, Eval.strictEq, eq_comm]) xs

@[simp] theorem includesVal_num (x : N) (xs : List N) :
    Eval.includesVal (.num x) (xs.map .num) = some (xs.any (JSNumber.sameValueZero x)) :=
  includesVal_map _ _ _ (fun _ => rfl) xs

omit [JSNumber N] in
/-- The element of an encoded list at an integer index. -/
@[simp] theorem elementAt_map_some {α : Type} (enc : α → Val N) (xs : List α) (k : Int) :
    Eval.elementAt (xs.map enc) (some k) = Eval.encUndef enc (if 0 ≤ k then xs[k.toNat]? else none) := by
  by_cases hk : 0 ≤ k
  · simp only [Eval.elementAt, hk, if_true, List.getElem?_map]
    cases xs[k.toNat]? <;> rfl
  · simp [Eval.elementAt, hk]

omit [JSNumber N] in
/-- The element of a list literal at an integer index, one step at a time, as
a pattern on a literal reads it. -/
@[simp] theorem elementAt_cons (x : Val N) (xs : List (Val N)) (k : Int) :
    Eval.elementAt (x :: xs) (some k) =
      if k = 0 then x else if 0 < k then Eval.elementAt xs (some (k - 1)) else .undefined := by
  simp only [Eval.elementAt]
  by_cases h0 : k = 0
  · subst h0; simp
  · by_cases hp : 0 < k
    · have h1 : 0 ≤ k - 1 := by omega
      have h2 : k.toNat = (k - 1).toNat + 1 := by omega
      rw [if_pos (Int.le_of_lt hp), if_neg h0, if_pos hp, if_pos h1, h2, List.getElem?_cons_succ]
    · have h3 : ¬ 0 ≤ k := by omega
      simp [h0, hp, h3]

/-- `xs[i]` with a number `i`, on an encoded list. -/
@[simp] theorem elementAt_map_toSafeInt {α : Type} (enc : α → Val N) (xs : List α) (i : N) :
    Eval.elementAt (xs.map enc) (JSNumber.toSafeInt i) = Eval.encUndef enc (JSNumber.elementAt? xs i) := by
  unfold JSNumber.elementAt?
  cases JSNumber.toSafeInt i with
  | none => rfl
  | some k => exact elementAt_map_some enc xs k

omit [JSNumber N] in
/-- Every index of the empty array, such as the `[]` that `m ?? []` gives when
a match result is `null`, reads `undefined`. -/
@[simp] theorem elementAt_nil (k : Option Int) : Eval.elementAt ([] : List (Val N)) k = .undefined := by
  cases k with
  | none => rfl
  | some k => by_cases hk : 0 ≤ k <;> simp [Eval.elementAt, hk]

/-- The output's side of `elementAt_nil`. -/
@[simp] theorem elementAt?_nil {α : Type} (i : N) : JSNumber.elementAt? ([] : List α) i = none := by
  unfold JSNumber.elementAt?
  split <;> simp

omit [JSNumber N] in
/-- `xs.at(k)` on an encoded list: a negative `k` counts from the end, which
is an index of the reversed list. -/
@[simp] theorem atVal_map {α : Type} (enc : α → Val N) (xs : List α) (k : Int) :
    Eval.atVal (xs.map enc) k =
      Eval.encUndef enc (if 0 ≤ k then xs[k.toNat]? else xs.reverse[(-k - 1).toNat]?) := by
  unfold Eval.atVal
  by_cases hk : 0 ≤ k
  · simp only [hk, if_true, elementAt_map_some]
  · simp only [hk, if_false, elementAt_map_some, List.length_map]
    congr 1
    by_cases hl : 0 ≤ (xs.length : Int) + k
    · have hlt : (-k - 1).toNat < xs.length := by omega
      rw [if_pos hl, List.getElem?_reverse hlt]
      congr 1
      omega
    · rw [if_neg hl, eq_comm, List.getElem?_eq_none]
      simp only [List.length_reverse]
      omega

/-- `slice` on an encoded list is `slice` on the list, encoded. It comes before
the lemmas for each kind of bound, so that the list keeps the shape
`List.map enc xs` that the lemmas of callbacks match. -/
@[simp high] theorem sliceList_map {α β : Type} (f : α → β) (xs : List α) (start : Int) (stop : Option Int) :
    Eval.sliceList (xs.map f) start stop = (Eval.sliceList xs start stop).map f := by
  simp [Eval.sliceList, JSNumber.sliceInt, List.map_take, List.map_drop]

/-- An element of a reversed list, with no side condition. -/
theorem getElem?_rev {α : Type} (l : List α) (i : Nat) :
    l.reverse[i]? = if i < l.length then l[l.length - 1 - i]? else none := by
  split
  · exact List.getElem?_reverse ‹_›
  · rw [List.getElem?_eq_none]; simp; omega

/-- The elements of two slices agree at every index. -/
macro "slice_tac" : tactic => `(tactic| (
  apply List.ext_getElem?
  intro i
  simp only [Eval.sliceList, JSNumber.sliceInt, JSNumber.clampIndex, List.getElem?_take, List.getElem?_drop, getElem?_rev,
    List.length_take, List.length_drop, List.length_reverse]
  repeat' split
  all_goals first
    | rfl
    | omega
    | (congr 1; omega)
    | (rw [List.getElem?_eq_none (by omega)])
    | (rw [eq_comm, List.getElem?_eq_none (by omega)])
    | (rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)])))

/-- `slice` with bounds that are not negative. -/
@[simp] theorem sliceList_nonneg {α : Type} (xs : List α) (k e : Int) (hk : 0 ≤ k) (he : 0 ≤ e) :
    Eval.sliceList xs k (some e) = (xs.take e.toNat).drop k.toNat := by
  slice_tac

/-- `slice` with a start that is not negative and no end. -/
@[simp] theorem sliceList_from {α : Type} (xs : List α) (k : Int) (hk : 0 ≤ k) :
    Eval.sliceList xs k none = xs.drop k.toNat := by
  slice_tac

/-- `slice` with a negative start and no end: the last elements. -/
@[simp] theorem sliceList_last {α : Type} (xs : List α) (k : Int) (hk : k < 0) :
    Eval.sliceList xs k none = (xs.reverse.take (-k).toNat).reverse := by
  slice_tac

/-- `slice` with a start that is not negative and a negative end. -/
@[simp] theorem sliceList_dropLast {α : Type} (xs : List α) (k e : Int) (hk : 0 ≤ k) (he : e < 0) :
    Eval.sliceList xs k (some e) = ((xs.reverse.drop (-e).toNat).reverse).drop k.toNat := by
  slice_tac

/-- `slice` with a negative start and an end that is not negative: the start
counts back from the length. -/
@[simp] theorem sliceList_mixed {α : Type} (xs : List α) (k e : Int) (hk : k < 0) (he : 0 ≤ e) :
    Eval.sliceList xs k (some e) = (xs.take e.toNat).drop (xs.length - (-k).toNat) := by
  slice_tac

/-- `slice` with two negative bounds. -/
@[simp] theorem sliceList_neg {α : Type} (xs : List α) (k e : Int) (hk : k < 0) (he : e < 0) :
    Eval.sliceList xs k (some e) = ((xs.reverse.take (-k).toNat).drop (-e).toNat).reverse := by
  slice_tac

/-! ### Certificates: sorts -/

/-- Compare numbers by their order, treating signed zero as equal. -/
def numberOrder (a b : N) : Ordering :=
  if JSNumber.lt a b then .lt else if JSNumber.lt b a then .gt else .eq

theorem numberOrder_ne_gt [NumberOrderLaws N] {a b : N}
    (ha : JSNumber.isNaN a = false) (hb : JSNumber.isNaN b = false) :
    (numberOrder a b != .gt) = !JSNumber.lt b a := by
  unfold numberOrder
  cases hab : JSNumber.lt a b <;> cases hba : JSNumber.lt b a <;> simp_all
  have := NumberOrderLaws.lt_asymm ha hb hab
  simp_all

/-- A number key gives a consistent comparison on inputs without NaN keys. -/
theorem consistentOn_numberOrder {α : Type} [NumberOrderLaws N]
    (key : α → N) (xs : List α)
    (h : ∀ x ∈ xs, JSNumber.isNaN (key x) = false) :
    Eval.consistentOn (fun a b => some (numberOrder (key a) (key b))) xs = true := by
  unfold Eval.consistentOn
  simp only [List.all_eq_true, Option.isSome_some, Bool.true_and, Bool.and_eq_true]
  intro a ha b hb
  constructor
  · have hab := NumberOrderLaws.lt_asymm (h a ha) (h b hb)
    have hba := NumberOrderLaws.lt_asymm (h b hb) (h a ha)
    unfold numberOrder
    cases e : JSNumber.lt (key a) (key b) <;>
      cases e' : JSNumber.lt (key b) (key a) <;> simp_all
  · intro c hc
    have hab := numberOrder_ne_gt (h a ha) (h b hb)
    have hbc := numberOrder_ne_gt (h b hb) (h c hc)
    have hac := numberOrder_ne_gt (h a ha) (h c hc)
    have ht := NumberOrderLaws.not_lt_trans (h c hc) (h b hb) (h a ha)
    cases e : JSNumber.lt (key b) (key a) <;>
      cases e' : JSNumber.lt (key c) (key b) <;>
      cases e'' : JSNumber.lt (key c) (key a) <;> simp_all

/-- A finite-key difference has the sign of the keys' order, even if it
overflows to infinity. -/
theorem compareSign_sub [SafeIntLaws N] [SpecialValueLaws N] [NumberOrderLaws N]
    {a b : N} (ha : JSNumber.isFinite a = true) (hb : JSNumber.isFinite b = true) :
    JSNumber.compareSign (JSNumber.sub a b) = some (numberOrder a b) := by
  have hz : JSNumber.isNaN (JSNumber.ofSafeInt (N := N) 0) = false :=
    isNaN_eq_false_of_safe (SafeIntLaws.ofSafeInt (by unfold InRange maxSafe; omega))
  have he := NumberOrderLaws.eq_iff (NumberOrderLaws.sub_not_nan ha hb) hz
  simp only [NumberOrderLaws.sub_lt_zero ha hb, NumberOrderLaws.zero_lt_sub ha hb] at he
  unfold JSNumber.compareSign numberOrder
  rw [NumberOrderLaws.sub_lt_zero ha hb, NumberOrderLaws.zero_lt_sub ha hb, he]
  cases JSNumber.lt a b <;> cases JSNumber.lt b a <;> rfl

/-- Consistency reads only pairs of elements of the input list. -/
theorem consistentOn_congr_on {α : Type} {f g : α → α → Option Ordering} {xs : List α}
    (h : ∀ a ∈ xs, ∀ b ∈ xs, f a b = g a b) :
    Eval.consistentOn f xs = Eval.consistentOn g xs := by
  unfold Eval.consistentOn
  have all_congr_mem {p q : α → Bool} (hh : ∀ x ∈ xs, p x = q x) :
      xs.all p = xs.all q := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true]
    exact forall_congr' fun x => forall_congr' fun hx => by rw [hh x hx]
  apply all_congr_mem
  intro a ha
  apply all_congr_mem
  intro b hb
  simp only [h a ha b hb, h b hb a ha]
  congr 1
  apply all_congr_mem
  intro c hc
  simp only [h b hb c hc, h a ha c hc]

/-- The reverse number order is consistent on the same non-NaN inputs. -/
theorem consistentOn_numberOrder_reverse {α : Type} [NumberOrderLaws N]
    (key : α → N) (xs : List α)
    (h : ∀ x ∈ xs, JSNumber.isNaN (key x) = false) :
    Eval.consistentOn (fun a b => some (numberOrder (key b) (key a))) xs = true := by
  unfold Eval.consistentOn
  simp only [List.all_eq_true, Option.isSome_some, Bool.true_and, Bool.and_eq_true]
  intro a ha b hb
  constructor
  · have hab := NumberOrderLaws.lt_asymm (h a ha) (h b hb)
    have hba := NumberOrderLaws.lt_asymm (h b hb) (h a ha)
    unfold numberOrder
    cases e : JSNumber.lt (key a) (key b) <;>
      cases e' : JSNumber.lt (key b) (key a) <;> simp_all
  · intro c hc
    have hab := numberOrder_ne_gt (h b hb) (h a ha)
    have hbc := numberOrder_ne_gt (h c hc) (h b hb)
    have hac := numberOrder_ne_gt (h c hc) (h a ha)
    have ht := NumberOrderLaws.not_lt_trans (h a ha) (h b hb) (h c hc)
    cases e : JSNumber.lt (key a) (key b) <;>
      cases e' : JSNumber.lt (key b) (key c) <;>
      cases e'' : JSNumber.lt (key a) (key c) <;> simp_all

/-- A comparator is consistent for every list when its signs are those of a
lawful comparison: one that `Std.TransCmp` says is a total preorder. -/
theorem consistentOn_of_transCmp {α : Type} {cmp : α → α → Option Ordering} (o : α → α → Ordering)
    [Std.TransCmp o] (h : ∀ a b, cmp a b = some (o a b)) (xs : List α) :
    Eval.consistentOn cmp xs = true := by
  unfold Eval.consistentOn
  simp only [List.all_eq_true]
  intro a _ b _
  simp only [h, Option.isSome_some, Option.map_some, beq_iff_eq, Option.some.injEq, Bool.true_and,
    Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true']
  refine ⟨Std.OrientedCmp.eq_swap, fun c _ => ?_⟩
  by_cases hab : o a b = .gt
  · simp [hab]
  by_cases hbc : o b c = .gt
  · simp [hbc]
  right
  have hle : ∀ x : Ordering, x ≠ .gt → x.isLE = true := by decide
  have := Std.TransCmp.isLE_trans (hle _ hab) (hle _ hbc)
  cases hac : o a c <;> simp_all

/-- On a domain without NaN keys, number comparison is a total preorder.
The domain may be the subtype of elements of one input list. -/
theorem transCmp_numberOrder {α : Type} [NumberOrderLaws N] (key : α → N)
    (h : ∀ x, JSNumber.isNaN (key x) = false) :
    Std.TransCmp (fun a b => numberOrder (key a) (key b)) := by
  refine { eq_swap := ?_, isLE_trans := ?_ }
  · intro a b
    have hab := NumberOrderLaws.lt_asymm (h a) (h b)
    have hba := NumberOrderLaws.lt_asymm (h b) (h a)
    unfold numberOrder
    cases e : JSNumber.lt (key a) (key b) <;>
      cases e' : JSNumber.lt (key b) (key a) <;> simp_all
  · intro a b c hab hbc
    have eab := numberOrder_ne_gt (h a) (h b)
    have ebc := numberOrder_ne_gt (h b) (h c)
    have eac := numberOrder_ne_gt (h a) (h c)
    have ht := NumberOrderLaws.not_lt_trans (h c) (h b) (h a)
    have eqLE : ∀ o : Ordering, o.isLE = (o != .gt) := by decide
    simp only [eqLE, eab, ebc, eac] at *
    simp only [Bool.not_eq_true'] at hab hbc ⊢
    exact ht hbc hab

/-- A comparison may be lawful only on the elements of the input. -/
theorem consistentOn_of_transCmp_on {α : Type} (xs : List α)
    {cmp : α → α → Option Ordering}
    (o : {x // x ∈ xs} → {x // x ∈ xs} → Ordering) [Std.TransCmp o]
    (h : ∀ a b, cmp a.val b.val = some (o a b)) :
    Eval.consistentOn cmp xs = true := by
  have hc := consistentOn_of_transCmp o h xs.attach
  unfold Eval.consistentOn at hc ⊢
  simp only [List.all_eq_true, Bool.and_eq_true] at hc ⊢
  intro a ha b hb
  have hab := hc ⟨a, ha⟩ (by simp) ⟨b, hb⟩ (by simp)
  exact ⟨hab.1, fun c hc => hab.2 ⟨c, hc⟩ (by simp)⟩

/-- A sort of encoded values and `JSNumber.sortWith` agree when the comparator
is consistent on this input list. The condition need not hold for other
inputs, so a proof may exclude NaN keys or infinite keys. -/
theorem sortValues_sortWith_on {α : Type} (fs : List (DeclRef × List String × IR.Body)) (fuel : Nat)
    (ρ : Eval.Env N) (param other : String) (body : IR.Expr) (encX : α → Val N) (cmp : α → α → N)
    (hb : ∀ x y, IR.Expr.eval fs fuel ((param, encX x) :: (other, encX y) :: ρ) body = some (.num (cmp x y)))
    (hu : ∀ x, encX x ≠ .undefined)
    (xs : List α)
    (hc : Eval.consistentOn (fun x y => JSNumber.compareSign (cmp x y)) xs = true) :
    Eval.sortValues (ArrayCallback.compare Eval.arrayCallbackModel.isUndefined Eval.arrayCallbackModel.sign
      (IR.Expr.evalCallback fs fuel ρ [(1, other), (0, param)] body)) (xs.map encX) =
      some ((JSNumber.sortWith cmp xs).map encX) := by
  have he : ∀ x y, ArrayCallback.compare Eval.arrayCallbackModel.isUndefined Eval.arrayCallbackModel.sign
      (IR.Expr.evalCallback fs fuel ρ [(1, other), (0, param)] body) (encX x) (encX y) =
      JSNumber.compareSign (cmp x y) := by
    intro x y
    have hx := hu x
    have hy := hu y
    have hux : (Eval.arrayCallbackModel (N := N)).isUndefined (encX x) = false := by
      cases hv : encX x <;> simp_all [Eval.arrayCallbackModel]
    have huy : (Eval.arrayCallbackModel (N := N)).isUndefined (encX y) = false := by
      cases hv : encX y <;> simp_all [Eval.arrayCallbackModel]
    simp only [ArrayCallback.compare, hux, huy, Bool.false_eq_true, ↓reduceIte]
    simp [IR.Expr.evalCallback, hb x y, Eval.arrayCallbackModel]
  have hcons : Eval.consistentOn (ArrayCallback.compare Eval.arrayCallbackModel.isUndefined Eval.arrayCallbackModel.sign
      (IR.Expr.evalCallback fs fuel ρ [(1, other), (0, param)] body)) (xs.map encX) = true := by
    unfold Eval.consistentOn at hc ⊢
    simpa [List.all_map, he] using hc
  unfold Eval.sortValues JSNumber.sortWith
  rw [if_pos hcons, List.map_mergeSort (s := fun a b =>
      ArrayCallback.compare Eval.arrayCallbackModel.isUndefined Eval.arrayCallbackModel.sign
        (IR.Expr.evalCallback fs fuel ρ [(1, other), (0, param)] body) a b != some .gt)
    (fun a _ b _ => by simp only [he])]

/-- A sort of encoded values and `JSNumber.sortWith` agree, when the body of
the comparator gives the number `cmp x y`, when no encoded value is
`undefined`, and when the comparator is consistent for every list. A
certificate proves a lemma for each sort from this one. -/
theorem sortValues_sortWith {α : Type} (fs : List (DeclRef × List String × IR.Body)) (fuel : Nat)
    (ρ : Eval.Env N) (param other : String) (body : IR.Expr) (encX : α → Val N) (cmp : α → α → N)
    (hb : ∀ x y, IR.Expr.eval fs fuel ((param, encX x) :: (other, encX y) :: ρ) body = some (.num (cmp x y)))
    (hu : ∀ x, encX x ≠ .undefined)
    (hc : ∀ xs : List α, Eval.consistentOn (fun x y => JSNumber.compareSign (cmp x y)) xs = true)
    (xs : List α) :
    Eval.sortValues (ArrayCallback.compare Eval.arrayCallbackModel.isUndefined Eval.arrayCallbackModel.sign
      (IR.Expr.evalCallback fs fuel ρ [(1, other), (0, param)] body)) (xs.map encX) =
      some ((JSNumber.sortWith cmp xs).map encX) :=
  sortValues_sortWith_on fs fuel ρ param other body encX cmp hb hu xs (hc xs)

theorem int_compare_of_lt {a b : Int} (h : a < b) : compare a b = .lt := Int.compare_eq_lt.mpr h
theorem int_compare_of_gt {a b : Int} (h : b < a) : compare a b = .gt := Int.compare_eq_gt.mpr h
theorem int_compare_of_eq {a b : Int} (h1 : ¬a < b) (h2 : ¬b < a) : compare a b = .eq :=
  Int.compare_eq_eq.mpr (by omega)

/-- What a loop visits in `xs.entries()`, on an encoded list: the pairs of
`JSNumber.entries`, each encoded as the array `[i, x]`, which is how a
certificate encodes a tuple. -/
@[simp] theorem entriesOf_map {α : Type} (enc : α → Val N) (xs : List α) :
    Eval.entriesOf (xs.map enc) =
      (JSNumber.entries (N := N) xs).map (Eval.encTuple (Eval.encCons Val.num (Eval.encLast enc))) := by
  apply List.ext_getElem
  · simp [Eval.entriesOf, JSNumber.entries]
  · intro i h₁ h₂
    simp [Eval.entriesOf, JSNumber.entries, Eval.encCons]

/-- `JSNumber.sliceInt` on an encoded list, which the output calls for a slice
with a bound that is not a literal. -/
@[simp high] theorem sliceInt_map {α β : Type} (f : α → β) (xs : List α) (a : Int) (b : Option Int) :
    JSNumber.sliceInt (xs.map f) a b = (JSNumber.sliceInt xs a b).map f := by
  simp [JSNumber.sliceInt, List.map_take, List.map_drop]

/-- `xs.at(i)` with a number `i`, on an encoded list: `JSNumber.atIndex?`,
which the output calls. It comes before `atVal_map`, which would write the
index out. -/
@[simp high] theorem atVal_map_toIndexInt {α : Type} (enc : α → Val N) (xs : List α) (i : N) :
    Eval.atVal (xs.map enc) (JSNumber.toIndexInt i) = Eval.encUndef enc (JSNumber.atIndex? xs i) := by
  rw [atVal_map]
  rfl

end tolean.TypeScript.Proof

/-- The proof that the sign of a comparator of keys is a lexicographic
comparison of the keys, for every two elements: split on each test of the
comparator, and compare the keys in each branch. -/
syntax "sort_tac" : tactic
macro_rules
  | `(tactic| sort_tac) =>
    `(tactic| (
      intro a b
      try simp only []
      repeat' split
      all_goals simp_all [tolean.TypeScript.compareSign_one, tolean.TypeScript.compareSign_zero,
        tolean.TypeScript.compareSign_neg_one, tolean.TypeScript.compareSign_neg_zero, compareLex, compareOn, Ordering.then,
        tolean.TypeScript.JSString.compare_of_lt, tolean.TypeScript.JSString.compare_of_gt,
        tolean.TypeScript.JSString.compare_of_eq, tolean.TypeScript.Proof.int_compare_of_lt,
        tolean.TypeScript.Proof.int_compare_of_gt, tolean.TypeScript.Proof.int_compare_of_eq]))

namespace tolean.TypeScript.IR

open Lean Elab Tactic Meta in
/-- Evaluate straight-line statements without opening a fold. Select the
equations by their body constructor, so their order does not matter.
Reject equations without a known body constructor rather than unfold a
possible fold. -/
elab "loop_prepare" "[" defs:Lean.Parser.Tactic.simpLemma,* "]" : tactic => do
  let some equations ← getEqnsFor? ``Body.exec
    | throwError "loop_prepare: no equations for Body.exec"
  let mut lemmas : Array (TSyntax `Lean.Parser.Tactic.simpLemma) := #[]
  for equation in equations do
    let constructor ← forallTelescopeReducing (← getConstInfo equation).type fun _ type => do
      let some (_, lhs, _) := type.eq?
        | throwError "loop_prepare: {equation} is not an equality"
      unless lhs.isAppOf ``Body.exec do
        throwError "loop_prepare: {equation} does not evaluate Body.exec"
      let .const constructor _ := lhs.appArg!.getAppFn
        | throwError "loop_prepare: {equation} has no known body constructor"
      let .ctorInfo info ← getConstInfo constructor
        | throwError "loop_prepare: {equation} has no known body constructor"
      unless info.induct == ``tolean.IR.Body do
        throwError "loop_prepare: {equation} does not match a Body constructor"
      return constructor
    if constructor != ``tolean.IR.Body.fold then
      lemmas := lemmas.push (← `(Lean.Parser.Tactic.simpLemma| $(mkIdent equation):ident))
  evalTactic (← `(tactic| (try simp [
      runIn, callIn, initializeConstants, callFunctionsIn, Except.toOption, functionsOf, functions,
      $lemmas,*,
      Expr.eval, Expr.evalList, bindState, eqVal, tolean.IR.IntOp.apply,
      List.lookup, DeclRef.beq_def, Eval.Env.set,
      Eval.decList_list_null, Eval.decList_encList_null, Eval.decUndef_encUndef,
      -List.map_map, $defs,*])))

open Lean Elab Tactic Meta in
/-- Split the current loop result on both sides of a link goal. The two
steps can use distinct match helpers, so rewrite with definitional equality
before inspecting the result. -/
elab "split_loop_result" : tactic => withMainContext do
  let target ← instantiateMVars (← getMainTarget)
  let some e := target.find? fun e =>
      e.isAppOf ``tolean.Runtime.LoopResult.ofParts && !e.hasLooseBVars
    | throwError "split_loop_result: no loop result in the goal"
  let stx ← Term.exprToSyntax e
  evalTactic (← `(tactic| (
    generalize loop_result_eq : $stx = loop_result
    try erw [loop_result_eq]
    cases loop_result <;> simp only [tolean.Runtime.LoopResult.run, Except.toOption])))

open Lean Elab Tactic Meta in
/-- Split on the value of a `List.find? p xs` in the goal, the value of a
call of `find`. The evaluator reads that value only through a `match`, which
`split` cannot take apart until it knows whether the value is `some`. -/
elab "split_find" : tactic => withMainContext do
  let target ← instantiateMVars (← getMainTarget)
  let eligible := fun e => e.isAppOfArity ``List.find? 3 && !e.hasLooseBVars
  let mut found := target.find? eligible
  -- A generic split can leave an impossible encoding branch whose goal
  -- is `False`. Its unsplit payload then occurs only in the hypotheses.
  if found.isNone then
    for h in ← getLocalHyps do
      let type ← instantiateMVars (← inferType h)
      if let some encoded := type.find? fun e =>
          e.isAppOf ``tolean.TypeScript.Eval.encUndef && !e.hasLooseBVars then
        if let some e := encoded.find? eligible then
          found := some e
          break
  let some e := found
    | throwError "split_find: no List.find? in the goal"
  let stx ← Term.exprToSyntax e
  evalTactic (← `(tactic| cases _ : $stx))

open Lean Elab Tactic Meta in
/-- Split on an element that the goal reads from a list, such as `xs[0]?` or
`JSNumber.elementAt? xs i` or `JSNumber.atIndex? xs i`, where the evaluator
encodes it with `encUndef`, on the result of `s.match(r)`, or on the code unit that `s.at(k)` reads from a
string, `JSString.at? s k`.
The value is `undefined` when there is no element, so the evaluator and the
printed definition read it only through a `match`, as for `find`. -/
elab "split_undef" : tactic => withMainContext do
  let target ← instantiateMVars (← getMainTarget)
  -- A lookup, or a lookup that later steps flatten or continue: an index of
  -- an array of `T | undefined` is `(xs[i]?).join`, and an optional read
  -- `xs[i]?.[j]` binds the first lookup. Their payloads are split the same way.
  let rec lookup : Nat → Lean.Expr → Bool
    | 0, _ => false
    | n + 1, e =>
      e.isAppOf ``GetElem?.getElem? || e.isAppOf ``tolean.TypeScript.JSNumber.elementAt? ||
        e.isAppOf ``tolean.TypeScript.JSNumber.atIndex? ||
        (e.isAppOfArity ``Option.join 2 && lookup n e.appArg!) ||
        (e.isAppOfArity ``Option.bind 4 && lookup n (e.getArg! 2))
  let isElement := fun (e : Lean.Expr) =>
    e.isAppOf ``tolean.TypeScript.Eval.encUndef && e.getAppNumArgs > 0 &&
      lookup 16 e.appArg! && !e.hasLooseBVars
  -- Split the innermost payload first: an outer payload that contains an
  -- inner one would otherwise hide the inner one from the other side.
  let mut element := target.find? isElement
  for _ in [0:16] do
    if let some e := element then
      if let some inner := e.appArg!.find? isElement then element := some inner
  let unit := target.find? fun e => e.isAppOfArity ``tolean.TypeScript.JSString.at? 2 && !e.hasLooseBVars
  -- The result of `s.match(r)`, which is `null` or an array: the evaluator
  -- reads it through a `match` on the encoded value, as for an element.
  let matched := target.find? fun e =>
    e.isAppOfArity ``tolean.TypeScript.JSRegExp.Regex.stringMatch 2 && !e.hasLooseBVars
  let some e := ((element.map (·.appArg!)).orElse fun _ => unit).orElse fun _ => matched
    | throwError "split_undef: no element of a list or code unit of a string in the goal"
  let stx ← Term.exprToSyntax e
  evalTactic (← `(tactic| cases _ : $stx))

open Lean Elab Tactic Meta in
/-- Split the optional value of a record lookup after its ownership guard
has reduced. Prefer the encoded payload: an optional-valued record flattens
its lookup, so splitting only the outer option leaves the payload unknown.
The encoding can occur only in a hypothesis when the goal is a contradiction. -/
elab "split_record" : tactic => withMainContext do
  let target ← instantiateMVars (← getMainTarget)
  let findPayload := fun (e : Lean.Expr) =>
    (e.find? fun e => e.isAppOfArity ``tolean.TypeScript.Eval.encUndef 4 &&
      !e.hasLooseBVars).map (·.appArg!)
  let mut payload := findPayload target
  if payload.isNone then
    for decl in ← getLCtx do
      if !decl.isImplementationDetail && payload.isNone then
        payload := findPayload decl.type
  let mut record := target.find? fun e =>
    e.isAppOf ``tolean.TypeScript.JSRecord.get? && !e.hasLooseBVars
  if record.isNone then
    for decl in ← getLCtx do
      if !decl.isImplementationDetail && record.isNone then
        record := decl.type.find? fun e =>
          e.isAppOf ``tolean.TypeScript.JSRecord.get? && !e.hasLooseBVars
  let some e := payload.orElse fun _ => record
    | throwError "split_record: no record lookup in the goal or hypotheses"
  let stx ← Term.exprToSyntax e
  evalTactic (← `(tactic| cases _ : $stx))

/-- An `Option` bind distributes over an `if`. A local function lifted with
guards returns an `if`, and its caller binds the result. A certificate for
such a file passes this lemma to `link_tac`, which then moves the bind into
each branch before it splits. -/
theorem ite_optionBind {α β : Type} {c : Prop} [Decidable c] (a b : Option α) (f : α → Option β) :
    (if c then a else b).bind f = if c then a.bind f else b.bind f := by
  split <;> rfl

/-- One evaluator-normalization phase, shared before and after a receiver
or a saturated callback application becomes available. -/
syntax "link_reduce" "[" Lean.Parser.Tactic.simpLemma,* "]" : tactic
-- `simp` would fold the printed `if c then true else b` into `decide c || b`,
-- which `split` cannot take apart, so those four lemmas stay out.
macro_rules
  | `(tactic| link_reduce [$defs,*]) =>
    `(tactic| (
      try simp [runIn, callIn, initializeConstants, callFunctionsIn, Except.toOption, tryCatch, tryCatchThe, MonadExceptOf.tryCatch, Except.tryCatch,
        pure, Except.pure, bind, Except.bind, functionsOf, functions, Body.exec, Body.runFold, Expr.eval,
        Expr.evalCall, Expr.evalList, tolean.IR.Body.returnedState,
        Expr.evalFields, ↓tolean.TypeScript.Proof.applyBound_erase,
        tolean.TypeScript.Proof.evalLambda_erase, tolean.TypeScript.Proof.run_erasedCallback,
        tolean.TypeScript.Proof.run_reduce_out,
        -- Only concrete maps compute: symbolic callback functions stay intact.
        tolean.TypeScript.ArrayCallback.map_nil, tolean.TypeScript.ArrayCallback.map_cons,
        tolean.TypeScript.Proof.evalCallback_args,
        bindState, callResult, eqVal, ← List.map_reverse,
        -- `includes` on an array literal compares with `===` once the list
        -- has reduced, so strict equality on primitives must reduce too.
        Eval.includesVal, Eval.sameValueZero, Eval.strictEq, Eval.setProp,
        tolean.IR.IntOp.apply, tolean.IR.Order.apply,
        tolean.IR.Division.apply, ExprExt.apply, listItems?, StringPart.toStr, StringMethod.apply, Eval.regexpReplace, Eval.regexpMatch_regexp, Eval.oneString, Eval.noArgs, Eval.stringAndInt, Eval.oneInt, Eval.sliceArgs, Eval.padArgs, Eval.padArgs.lengthArg, Eval.stringAt, Eval.intArg, Eval.asciiCase, NumberOp.apply, NumberConstant.value,
        NumberTest.apply, tagOf, Eval.Val.typeOf, Eval.Env.set, Eval.getProp, Eval.getKey_ofString, Eval.getPath,
        Eval.objectPrototypeNames, List.lookup, DeclRef.beq_def, Eval.rangeError, Eval.getErrorProp, JSError.name, JSError.isRangeError, JSDate.ofNumber, -List.map_map, -List.map_tail, ← List.map_tail, ← List.map_dropLast, ← List.map_drop, ← List.map_take, ← List.map_reverse, ← List.map_append,
        -- A map or set read, such as the initial value of a `reduce`, must
        -- reach a value before a fold lemma can rewrite the call that uses it.
        -- So must the map or set that the read looks in, when `new Map(items)`
        -- or `new Set(items)` makes it.
        Eval.mapFind, Eval.setHas, Eval.mapOfItems, Eval.setOfItems, Eval.mapSet, Eval.setAdd,
        Eval.sameKey, Eval.storedKey,
        -- The output's side of such a read, in the model of `Map.lean`. On a
        -- key with decidable equality it reduces without these, but not on a
        -- `number` key, which stays abstract.
        JSMap.has, JSMap.get?, JSMap.ofList, JSMap.set, JSMap.empty,
        JSSet.has, JSSet.ofList, JSSet.add, JSSet.empty,
        JSKey.same_ofDecidableEq, JSKey.stored_ofDecidableEq, JSKey.same_ofJSNumber, JSKey.stored_ofJSNumber,
        -List.find?_eq_none,
        -Bool.if_true_left, -Bool.if_false_right, -Bool.if_false_left, -Bool.if_true_right, $defs,*]))

/-- Normalize callable application after a receiver becomes available,
including after a conditional callee certificate has rewritten its call. -/
syntax "callback_calls" "[" Lean.Parser.Tactic.simpLemma,* "]" : tactic
macro_rules
  | `(tactic| callback_calls [$defs,*]) =>
    `(tactic| (
      all_goals repeat' ((first
        | rw [tolean.TypeScript.Proof.run_erasedCallback]
        | rw [tolean.TypeScript.Proof.run_reduce_out]) <;> link_reduce [$defs,*])))

open Lean Meta Elab Tactic in
/-- Relate result equations whose left sides agree by unfolding. Distinct
branches can generate distinct auxiliary functions for the same callback. -/
elab "search_eqs" : tactic => withMainContext do
  let hyps ← getLocalHyps
  let mut facts : Array Lean.Expr := #[]
  for h in hyps do
    let some (_, a, b) := (← instantiateMVars (← inferType h)).eq? | continue
    if a.isAppOf ``List.find? && b.isAppOf ``Option.some then
      facts := facts.push (← mkAppM ``List.mem_of_find?_eq_some #[h])
      facts := facts.push (← mkAppM ``List.find?_some #[h])
  for i in [0:hyps.size] do
    for j in [i + 1:hyps.size] do
      let h₁ := hyps[i]!
      let h₂ := hyps[j]!
      let some (_, a, _) := (← instantiateMVars (← inferType h₁)).eq? | continue
      let some (_, a', _) := (← instantiateMVars (← inferType h₂)).eq? | continue
      if a != a' && a.isAppOf ``List.find? && a'.isAppOf ``List.find? then
        if ← withNewMCtxDepth (isDefEq a a') then
          facts := facts.push (← mkEqTrans (← mkEqSymm h₁) h₂)
  let mut g ← getMainGoal
  for p in facts do
    -- Do not shadow an earlier fact: `find_witness` uses the inaccessible
    -- witness and equation introduced by the search split.
    let name ← g.withContext do return (← getLCtx).getUnusedName `search_eq
    let (_, g') ← (← g.assert name (← inferType p) p).intro1P
    g := g'
  replaceMainGoal [g]

/-- The proof of a link theorem: unfold the IR's evaluator on the IR and the
printed definitions, then split on each branch. `defs` names the IR, the
encoders, the printed definitions and the loop lemmas. -/
syntax "link_tac" "[" Lean.Parser.Tactic.simpLemma,* "]" : tactic
macro_rules
  | `(tactic| link_tac [$defs,*]) =>
    `(tactic| (
      link_reduce [$defs,*]
      callback_calls [$defs,*]
      -- Resolve receivers before searches over them. A nullable parameter
      -- is already split by the generated proof, but a computed receiver
      -- is not. Splitting its search first can leave two differently
      -- normalized copies of the same search in separate branches.
      -- Generic branch splits can expose more results too, so all three
      -- split rules share this normalization loop.
      all_goals repeat' ((first | split_undef | split_find | split) <;>
        link_reduce [$defs,*] <;> callback_calls [$defs,*] <;>
        (try simp_all [bindState, eqVal, tolean.IR.Body.returnedState, tolean.IR.IntOp.apply,
        tolean.IR.Order.apply, tolean.IR.Division.apply, ExprExt.apply, listItems?, StringPart.toStr, StringMethod.apply, Eval.regexpReplace, Eval.regexpMatch_regexp, Eval.oneString, Eval.noArgs, Eval.stringAndInt, Eval.oneInt, Eval.sliceArgs, Eval.padArgs, Eval.padArgs.lengthArg, Eval.stringAt, Eval.intArg, Eval.asciiCase, NumberOp.apply,
        NumberTest.apply, tagOf, Eval.Val.typeOf, Eval.Env.set, Eval.getProp, Eval.getKey_ofString, Eval.getPath,
        Eval.objectPrototypeNames, List.lookup, DeclRef.beq_def, Eval.rangeError, Eval.getErrorProp, JSError.name, JSError.isRangeError, JSDate.ofNumber, -List.map_map, -List.map_tail, ← List.map_tail, ← List.map_dropLast, ← List.map_drop, ← List.map_take, ← List.map_reverse, ← List.map_append,
        -List.find?_eq_none,
        -Bool.if_true_left, -Bool.if_false_right, -Bool.if_false_left, -Bool.if_true_right, $defs,*]))
      all_goals (try simp_all [bindState, eqVal, Eval.Env.set, Eval.getProp, Eval.getKey_ofString, Eval.getPath, Eval.objectPrototypeNames, List.lookup, DeclRef.beq_def, Option.isSome_iff_ne_none, -List.map_map, -List.map_tail, ← List.map_tail, ← List.map_dropLast, ← List.map_drop, ← List.map_take, ← List.map_reverse, ← List.map_append, $defs,*])
      -- The steps above keep `List.map enc (xs ++ ys)` whole, so that a fold
      -- lemma can rewrite a loop over an array with a spread. Where an
      -- encoded literal stands beside it, the two sides agree once the map
      -- splits again.
      all_goals (try simp [-List.map_map, List.map_append])
      all_goals (try simp_all [-List.map_map, JSString.ofString, JSString.utf16])
      -- A case change of a string that the translator showed is ASCII
      -- leaves a branch where it is not, which a literal refutes.
      all_goals (try exact absurd ‹JSString.isAscii _ = false› (by decide))
      -- Two `match`es that differ only in their auxiliary functions, as a
      -- loop lemma's step and the printed definition can, agree by `rfl`.
      all_goals (try rfl)
      -- Search equations also carry membership and predicate facts. These
      -- discharge inconsistent branches even when simplification has
      -- turned a `none` equation into a universally quantified condition.
      -- Leave a residual witness goal unchanged if these facts do not
      -- close it. The generated proof has a separate witness tactic.
      all_goals (first
        | (search_eqs
           all_goals (try simp_all [-List.map_map, Option.isSome_iff_ne_none])
           all_goals (try grind only [List.mem_of_find?_eq_some, List.find?_some,
             List.mem_reverse, Option.isSome_iff_ne_none])
           done)
        | skip)))

open Lean Meta Elab Tactic in
/-- Split the variable `v` into its tuple components with `cases`, and split
each component that is again a pair or a `Bool`. `simp` writes an `∃` over a
tuple as one `∃` for each component and an `∃` over a `Bool` as a
disjunction of its two values, so after the split the components can serve
as witnesses one at a time. -/
elab "split_tuple " v:ident : tactic => withMainContext do
  let rec go (g : MVarId) (x : FVarId) (fuel : Nat) : MetaM (List MVarId) := do
    match fuel with
    | 0 => return [g]
    | fuel + 1 =>
      let ty ← g.withContext do whnfR (← instantiateMVars (← x.getType))
      unless ty.isAppOfArity ``Prod 2 || ty.isConstOf ``Bool do return [g]
      let subgoals ← g.cases x
      let mut out := []
      for sg in subgoals do
        let mut gs := [sg.mvarId]
        for f in sg.fields do
          if let .fvar fx := f then
            gs := (← gs.mapM fun g' => go g' fx fuel).flatten
        out := out ++ gs
      return out
  let x ← getFVarId v
  replaceMainGoal (← go (← getMainGoal) x 8)

/-- Prove a goal of `∃`, `∨` and `∧` from the membership `hm` and the fact
`hp` about the found element: introduce each witness as a hole, try each side
of a disjunction, and close the rest with `hm` and `hp`. -/
syntax "find_witness_search " ident ident : tactic
macro_rules
  | `(tactic| find_witness_search $hm $hp) => `(tactic| first
    | exact ⟨$hm, by
        revert $hp
        simp_all [Classical.or_iff_not_imp_left, Option.isSome_iff_ne_none] <;>
          grind only [Option.isSome_iff_ne_none]⟩
    | (apply Exists.intro; find_witness_search $hm $hp)
    | (apply Or.inl; find_witness_search $hm $hp)
    | (apply Or.inr; find_witness_search $hm $hp))

/-- Close a goal `∃ x, x ∈ items ∧ q x` that `every` or `some` leaves, from a
hypothesis `items.find? p = some v` and `p v` that implies `q v`. On an array of
tuples, `simp` has split the `∃` into one variable for each component, and a
`Bool` component into a disjunction, so the tactic splits `v` the same way
before it searches for the witness.

When every element passes, the goal is the callback for one element, and
`simp` may have stated an `||` in it as `¬a ∨ b` but the hypothesis as
`a → b`, or an `Int` comparison as `¬(a < b)` on one side and `b ≤ a` on the
other. The second case rewrites the goal to match and applies the
hypothesis. -/
macro "find_witness" : tactic => `(tactic| first
  | (rename_i v h
     have hm := List.mem_of_find?_eq_some h
     have hp := List.find?_some h
     clear h
     split_tuple v
     all_goals find_witness_search hm hp)
  | (simp only [Classical.or_iff_not_imp_left, Classical.not_not, Int.not_lt, Int.not_le, Option.isSome_iff_ne_none]
     intros
     solve_by_elim))

open Lean Meta Elab Tactic in
/-- For two hypotheses `h₁ : a = b` and `h₂ : a' = b'`, where `a` and `a'`
apply the same function and agree by unfolding, add `b = b'`. A loop lemma's
step and the printed definition's step are such a pair when they hold a
`match`, because each `match` has its own auxiliary function. After a split
on the result of each loop, this lets `simp_all` see that the two results
are the same. If one hypothesis projects the return slot from a loop result,
also project the equality for the whole state. Rewrite the goal with these
hypotheses by definitional equality, so a result can also select the next
branch when the goal still contains the loop itself. -/
elab "link_eqs" : tactic => withMainContext do
  let hyps ← getLocalHyps
  let mut facts : Array Lean.Expr := #[]
  -- One fact for each pair: both directions would make `simp_all` loop.
  for i in [0:hyps.size] do
    for j in [i + 1:hyps.size] do
      let h₁ := hyps[i]!
      let h₂ := hyps[j]!
      let some (_, a, _) := (← instantiateMVars (← inferType h₁)).eq? | continue
      let some (_, a', _) := (← instantiateMVars (← inferType h₂)).eq? | continue
      if a != a' && a'.isAppOf ``Prod.fst then
        let base := a'.getAppArgs.back!
        if ← withNewMCtxDepth (isDefEq a base) then
          let projected ← mkAppM ``tolean.TypeScript.Proof.fst_eq_of_eq #[h₁]
          facts := facts.push (← mkEqTrans (← mkEqSymm projected) h₂)
      else if a != a' && a.isAppOf ``Prod.fst then
        let base := a.getAppArgs.back!
        if ← withNewMCtxDepth (isDefEq base a') then
          let projected ← mkAppM ``tolean.TypeScript.Proof.fst_eq_of_eq #[h₂]
          facts := facts.push (← mkEqTrans (← mkEqSymm h₁) projected)
      else if a != a' && a.getAppFn.isConst && a.getAppFn == a'.getAppFn then
        if ← withNewMCtxDepth (isDefEq a a') then
          facts := facts.push (← mkEqTrans (← mkEqSymm h₁) h₂)
  let mut g ← getMainGoal
  for p in facts do
    let (_, g') ← (← g.assert `link_eq (← inferType p) p).intro1P
    g := g'
  -- Unlike `simp`, rewriting compares the loop steps by definitional
  -- equality, even when their matches have different auxiliary functions.
  for h in hyps do
    let some (_, a, _) := (← instantiateMVars (← inferType h)).eq? | continue
    unless a.getAppFn.isConst do continue
    try
      let result ← g.rewrite (← g.getType) h (config := { transparency := .all })
      unless result.mvarIds.isEmpty do continue
      g ← g.replaceTargetEq result.eNew result.eqProof
    catch _ => pure ()
  replaceMainGoal [g]

end tolean.TypeScript.IR
