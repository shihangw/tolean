import tolean.TypeScript.Proof.Expr
import tolean.TypeScript.Proof.Callable

/-!
Function values (plan step 33). The IR evaluator runs the output of an arrow
function's body when the program calls the function value
(`IR.ExprExt.applyFn`). The translator checks that the output of each arrow
function in a function's body is what `fnValueCore` gives for it
(`checkFnValues`), and `fnValue_apply` turns that into the meaning of the
call: the output of the body gives what the source body gives, with the
arguments in front of the variables that the function value copied.
-/
namespace tolean.TypeScript.Proof

open tolean.TypeScript tolean.TypeScript.Syntax tolean.TypeScript.Translate
open tolean.TypeScript.Eval (Val Outcome)

variable {N : Type} [JSNumber N] [IR.Constants N]

omit [JSNumber N] [IR.Constants N] in
theorem fnValueAgain_file {ctx : Ctx} {env : Translate.Env} {l : IR.FnLam}
    (h : fnValueAgain ctx env l = true) : l.file = env.file := by
  simp only [fnValueAgain, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨_, -, ⟨⟨⟨⟨⟨⟨-, hf⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := h
  exact hf

omit [JSNumber N] [IR.Constants N] in
theorem zip_range_map {α β γ : Type} (f : α → γ) (d : β) :
    ∀ (xs : List α) (vs : List β), xs.length = vs.length →
      ((List.range xs.length).zip xs).map (fun (i, x) => (f x, vs[i]?.getD d)) = (xs.map f).zip vs := by
  intro xs vs h
  apply List.ext_getElem
  · simp [h]
  · intro i h1 h2
    simp at h1
    have hi : i < vs.length := h ▸ h1
    simp [List.getElem_zip, hi]

theorem fnValueCore_ok {tr : Translate.Env → Option Ty → Expr → TM Code} {env : Translate.Env}
    {types : List Ty} {result : Ty} {ps : List Param} {body : Stmt} {ctx ctx' : Ctx}
    {names : List (Nat × String)} {code : IR.Expr}
    (h : fnValueCore tr env types result ps body ctx = .ok (names, code) ctx') :
    ∃ inner binders reads c₁ c₂ c₃ c₄ b callback,
      prepareCallbackParams env ((List.range ps.length).zip (ps.zip types) |>.map fun (i, p, t) => (i, p, t)) c₁ =
        .ok (inner, binders, reads) c₂ ∧
      translateCallback tr inner (some result) binders reads body c₃ = .ok (b, callback) c₄ ∧
      names = binders.map (fun (i, n, _) => (i, n)) ∧ code = callback.body := by
  simp only [fnValueCore, bind_ok] at h
  obtain ⟨_, s₁, -, ⟨inner, binders, reads⟩, s₂, hp, ⟨b, callback⟩, s₃, hb, h⟩ := h
  simp only [ite_state] at h
  split at h
  · simp only [pure_bind, pure_ok, Prod.mk.injEq] at h
    exact ⟨inner, binders, reads, _, _, _, _, b, callback, hp, hb, h.1.1.symm, h.1.2.symm⟩
  · rw [bind_ok] at h
    obtain ⟨_, _, h, -⟩ := h
    exact absurd h (reject_ne_ok _ _ _ _ _)

omit [JSNumber N] [IR.Constants N] in
theorem mapM_callbackBindings (a : Nat → Val N) :
    ∀ (xs : List (Nat × Param)), (∀ x ∈ xs, x.2.pattern = none) →
      xs.mapM (fun (i, p) => Eval.callbackBindings p (a i)) = some (xs.map fun (i, p) => [(p.name, a i)])
  | [], _ => rfl
  | (i, p) :: xs, h => by
    have hp : p.pattern = none := h (i, p) (List.mem_cons_self ..)
    have ih := mapM_callbackBindings a xs fun x hx => h x (List.mem_cons_of_mem _ hx)
    rw [List.mapM_cons, ih]
    simp [Eval.callbackBindings, hp]

omit [JSNumber N] [IR.Constants N] in
/-- A function value binds its parameters as a callback binds them, when it
gets one argument for each. -/
theorem bindCallbackArgs_eq {ps : List Param} {types : List Ty} {vs : List (Val N)}
    (hpat : ∀ p ∈ ps, p.pattern = none) (ht : types.length = ps.length) (hv : vs.length = ps.length) :
    Eval.bindCallbackArgs ((((List.range ps.length).zip (ps.zip types)).map
        fun (i, p, t) => (i, p, t)).map fun (i, p, _) => (i, p)) vs =
      Eval.bindArgs (ps.map (·.name)) vs := by
  have hz : ((((List.range ps.length).zip (ps.zip types)).map
      fun (i, p, t) => (i, p, t)).map fun (i, p, _) => (i, p)) = (List.range ps.length).zip ps := by
    apply List.ext_getElem
    · simp [ht]
    · intro i h1 h2
      simp
  rw [hz, Eval.bindCallbackArgs, mapM_callbackBindings (fun i => vs[i]?.getD Val.undefined) _
    (fun x hx => hpat x.2 (List.of_mem_zip hx).2)]
  have hb : Eval.bindArgs (ps.map (·.name)) vs = some ((ps.map (·.name)).zip vs).reverse := by
    simp [Eval.bindArgs, hv]
  rw [hb, ← zip_range_map (·.name) Val.undefined ps vs hv.symm]
  simp only [Option.pure_def, Option.bind_eq_bind, Option.bind_some, Option.some.injEq]
  congr 1
  induction ((List.range ps.length).zip ps) <;> simp_all

omit [JSNumber N] [IR.Constants N] in
theorem lookup_isSome_mem {n : String} :
    ∀ {ρ : Eval.Env N}, (ρ.lookup n).isSome = true → ∃ c ∈ ρ, c.1 = n
  | [], h => by simp at h
  | (x, w) :: ρ, h => by
    by_cases hx : n = x
    · exact ⟨(x, w), List.mem_cons_self .., hx.symm⟩
    · have hx' : (n == x) = false := by simpa using hx
      simp only [List.lookup, hx'] at h
      obtain ⟨c, hc, hcn⟩ := lookup_isSome_mem h
      exact ⟨c, List.mem_cons_of_mem _ hc, hcn⟩

/-- A call of a function value: the output of the arrow function's body,
which `fnValueAgain` checked, gives what its source body gives. -/
theorem fnValue_apply {p : Eval.Program} {fs : List (DeclRef × List String × IR.Body)} {fuel : Nat}
    (hc : CallsAgree (N := N) p fs fuel) {ctx : Ctx} {env : Translate.Env} {l : IR.FnLam}
    (hres : Resolves ⟨p, l.file⟩ env) (hcv : ConstantValues (N := N) ⟨p, l.file⟩ env)
    (h : fnValueAgain ctx env l = true) {captured : Eval.Env N} {vs : List (Val N)} {ρ : Eval.Env N}
    {v : Val N} (he : l.env captured vs = some ρ) (hv : IR.Expr.eval fs fuel ρ l.code = some v) :
    Eval.applyCallback ⟨p, l.file⟩ fuel captured (Eval.bindArgs l.params) l.body vs = some v := by
  simp only [fnValueAgain, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    List.all_eq_true] at h
  obtain ⟨r, -, ⟨⟨⟨⟨⟨⟨hbody, -⟩, hparams⟩, hpat⟩, htylen⟩, hnlen⟩, hcaps⟩, hcore⟩ := h
  split at hcore
  rotate_left
  · simp at hcore
  rename_i names code ctx' hfc
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcore
  obtain ⟨hnames, rfl⟩ := hcore
  obtain ⟨inner, binders, reads, c₁, c₂, c₃, c₄, b, callback, hp, hb, hbn, hcode⟩ := fnValueCore_ok hfc
  simp only [IR.FnLam.env, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at he
  split at he
  rotate_left
  · simp at he
  rename_i hcond
  obtain ⟨⟨hvlen, hin⟩, hout⟩ := hcond
  simp only [Option.some.injEq] at he
  subst he
  have hpat' : ∀ q ∈ r.params, q.pattern = none := fun q hq => by simpa using hpat q hq
  have hsc : Scoped (N := N) ⟨p, l.file⟩ (fnValueEnv env r.locals) captured := by
    refine ⟨fun n => ?_, ⟨hres.1, hres.2.1, hres.2.2.1, hres.2.2.2.1, hres.2.2.2.2.congr rfl rfl rfl⟩, hcv⟩
    simp only [Env.has, Env.lookup, fnValueEnv]
    apply Bool.eq_iff_iff.mpr
    rw [List.find?_isSome]
    constructor
    · intro hl
      obtain ⟨c, hc, rfl⟩ := lookup_isSome_mem hl
      have := hout c hc
      rw [hcaps, List.contains_iff_mem, List.mem_map] at this
      obtain ⟨x, hx, hxn⟩ := this
      exact ⟨x, hx, by simp [hxn]⟩
    · rintro ⟨x, hx, hxn⟩
      have hxn' : x.name = n := by simpa using hxn
      exact hin n (by rw [hcaps]; exact List.mem_map.mpr ⟨x, hx, hxn'⟩)
  have htr := (expr_sound (N := N) ⟨p, l.file⟩ fs fuel hc r.fuel).1
  have href := callable_refines ⟨p, l.file⟩ fs fuel htr hp hb (fun _ => rfl) hsc vs v
  obtain ⟨hcb, -⟩ := translateCallback_body_sound ⟨p, l.file⟩ fs fuel htr hb
  subst hcb
  have hbind : (binders.map fun (index, name, _) => (name, vs[index]?.getD (Val.undefined : Val N))) =
      ((List.range l.names.length).zip l.names).map fun (i, x) => (x, vs[i]?.getD .undefined) := by
    rw [hnames.symm.trans hbn, List.map_map]
    rfl
  have hev : IR.Expr.evalLambda fs fuel captured ⟨binders, letsIn reads b.value⟩ vs = some v := by
    simp only [IR.Expr.evalLambda, tolean.IR.Lambda.applyBound, tolean.IR.Lambda.bind, hbind]
    rw [hcode] at hv
    exact hv
  have hr := href hev
  have hbe := bindCallbackArgs_eq (N := N) hpat' htylen (hvlen.trans hnlen)
  rw [← hbody, hparams]
  rw [Eval.applyCallback, Eval.applyCallbackBody] at hr ⊢
  rw [← hbe]
  exact hr

end tolean.TypeScript.Proof
