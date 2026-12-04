import tolean.TypeScript.Proof.CallbackBody

/-!
Callable parameter preparation depends on an abstract body runner. Neither
the parameter proof nor application distinguishes a method or body form.
-/
namespace tolean.TypeScript.Proof

open tolean tolean.TypeScript Syntax Translate
open tolean.TypeScript.Eval (Val)

variable {N : Type} [JSNumber N] [IR.Constants N]
variable (m : Eval.Scope) (fs : List (DeclRef × List String × IR.Body)) (fuel : Nat)

theorem prepareCallbackParams_sound :
    ∀ specs env inner params reads ctx ctx',
      prepareCallbackParams env specs ctx = .ok (inner, params, reads) ctx' →
      ∀ (run : Eval.Env N → Option (Val N)) (code : IR.Expr),
        RunSim m fs fuel inner run code →
        ∀ (ρs ρo : Eval.Env N), Agree ρs ρo → Scoped m env ρs →
          ∀ (args : List (Val N)) (v : Val N),
            IR.Expr.evalLambda fs fuel ρo ⟨params, letsIn reads code⟩ args = some v →
            ((Eval.bindCallbackArgs (specs.map fun (i, p, _) => (i, p)) args).bind
              (fun bindings => run (bindings ++ ρs))) = some v := by
  intro specs
  induction specs with
  | nil =>
    intro env inner params reads ctx ctx' h run code hbody ρs ρo ha hs args v hv
    simp only [prepareCallbackParams, pure_ok] at h
    obtain ⟨he, -⟩ := h
    obtain ⟨rfl, rfl, rfl⟩ := he
    apply hbody ρs ρo v ha hs
    simpa [IR.Expr.evalLambda, tolean.IR.Lambda.applyBound, tolean.IR.Lambda.bind,
      letsIn, Eval.bindCallbackArgs] using hv
  | cons spec rest ih =>
    rcases spec with ⟨position, param, type⟩
    cases rest with
    | nil =>
      intro env inner params reads ctx ctx' h run code hbody ρs ρo ha hs args v hv
      simp only [prepareCallbackParams, List.isEmpty_nil, ↓reduceIte,
        pure_bind, bind_ok, pure_ok] at h
      obtain ⟨_, st₁, _, ⟨next, name, before⟩, st₂, hd, he, -⟩ := h
      simp only [List.append_nil, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl, rfl⟩ := he
      obtain ⟨-, hparam⟩ := declareCallbackParam_sound m fs fuel hd hbody
      have hh := hparam ρs ρo ha hs (args[position]?.getD .undefined) v
        (by simpa [IR.Expr.evalLambda, tolean.IR.Lambda.applyBound,
          tolean.IR.Lambda.bind] using hv)
      simpa [Eval.bindCallbackArgs, Eval.callbackEnv, List.reverse_append,
        Option.bind_assoc] using hh
    | cons next rest =>
      intro env inner params reads ctx ctx' h run code hbody ρs ρo ha hs args v hv
      rw [prepareCallbackParams] at h
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, bind_ok, pure_ok] at h
      obtain ⟨_, st₀, hn, _, st₁, _, ⟨withParam, name, before⟩, st₂, hd,
        ⟨last, afterParams, afterReads⟩, st₃, ht, he, -⟩ := h
      have hp := checkNamedParam_ok hn
      simp only [declareCallbackParam, hp, bind_ok, pure_ok] at hd
      obtain ⟨declared, st, hdecl, hd, -⟩ := hd
      simp only [Prod.mk.injEq] at hd
      obtain ⟨rfl, rfl, rfl⟩ := hd
      obtain ⟨-, rfl, -⟩ := declare_ok hdecl
      simp only [List.nil_append, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl, rfl⟩ := he
      have hv' : IR.Expr.evalLambda fs fuel
          ((param.name, args[position]?.getD .undefined) :: ρo)
          ⟨afterParams, letsIn afterReads code⟩ args = some v := by
        simpa [IR.Expr.evalLambda, tolean.IR.Lambda.applyBound, tolean.IR.Lambda.bind,
          List.reverse_cons, List.append_assoc] using hv
      have hh := ih _ _ _ _ _ _ ht run code hbody
        ((param.name, args[position]?.getD .undefined) :: ρs)
        ((param.name, args[position]?.getD .undefined) :: ρo)
        (agree_cons ha _ _) (scoped_cons m hs _ .param type _) args v hv'
      simpa [Eval.bindCallbackArgs, Eval.callbackBindings, hp, List.reverse_cons,
        List.reverse_append, List.append_assoc, Option.bind_assoc] using hh

omit [JSNumber N] [IR.Constants N] in
theorem callbackExpression?_some {body : Stmt} {e : Expr}
    (h : callbackExpression? body = some e) :
    ∃ rs, blockStatements body = [.returnStmt rs (some e)] := by
  unfold callbackExpression? at h
  split at h
  · cases h; exact ⟨_, by assumption⟩
  · cases h

/-- The only body correctness lemma: both the concise-return optimization
and the continuation compiler run the original statement evaluator. -/
theorem translateCallback_body_sound
    {tr : Translate.Env → Option Ty → Expr → TM Code}
    (htr : ∀ env exp e ctx c ctx', tr env exp e ctx = .ok c ctx' →
      Sim (N := N) m fs fuel env e c.code)
    {env : Translate.Env} {exp : Option Ty} {params : List (Nat × String × IR.Ty)}
    {reads : List (String × Ty × IR.Expr)} {body : Stmt}
    {ctx ctx' : Ctx} {b : Code} {callback : tolean.IR.Lambda IR.Ty IR.Expr}
    (h : translateCallback tr env exp params reads body ctx = .ok (b, callback) ctx') :
    callback = ⟨params, letsIn reads b.value⟩ ∧
      RunSim (N := N) m fs fuel env
        (fun inner => Eval.applyCallback m fuel inner (fun _ => some []) body []) b.value := by
  cases hsingle : callbackExpression? body with
  | none =>
    simp only [translateCallback, hsingle, bind_ok, pure_ok] at h
    obtain ⟨c, st, hc, he, -⟩ := h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    refine ⟨rfl, ?_⟩
    intro ρs ρo v ha hs hv
    change compileCallbackBody ctx.fuel tr env exp body.span
      (blockStatements body) ctx = .ok c st at hc
    have he := (compileCallbackBody_sound m fs fuel htr ctx.fuel).1
      _ _ _ _ _ _ _ hc ρs ρo v ha hs hv
    have hr := callbackBlock_ret m fuel body he
    simp [Eval.applyCallback, Eval.applyCallbackBody, hr]
  | some e =>
    simp only [translateCallback, hsingle, bind_ok, pure_ok] at h
    obtain ⟨c, st, hc, he, -⟩ := h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    refine ⟨rfl, ?_⟩
    intro ρs ρo v ha hs hv
    have he := htr _ _ _ _ _ _ hc ρs ρo v ha hs (by rwa [eval_value] at hv)
    obtain ⟨rs, hrs⟩ := callbackExpression?_some hsingle
    have hl : Eval.exec m fuel ρs (blockStatements body) = some (.ret (.ok v)) := by
      rw [hrs]
      simp [Eval.exec, Eval.execStmt, Stmt.constAssignedIn_nil, evalTop_ok m fuel he]
    have hr := callbackBlock_ret m fuel body hl
    simp [Eval.applyCallback, Eval.applyCallbackBody, hr]

/-- Closure application is refined once, for any body runner and argument
layout. Array methods need only their generic callback hypothesis. -/
theorem callable_refines
    {tr : Translate.Env → Option Ty → Expr → TM Code}
    (htr : ∀ env exp e ctx c ctx', tr env exp e ctx = .ok c ctx' →
      Sim (N := N) m fs fuel env e c.code)
    {env inner : Translate.Env} {specs : List (Nat × Param × Ty)}
    {params : List (Nat × String × IR.Ty)} {reads : List (String × Ty × IR.Expr)}
    {ctx ctx₁ ctx₂ ctx₃ : Ctx} {exp : Option Ty} {body : Stmt}
    {b : Code} {callback : tolean.IR.Lambda IR.Ty IR.Expr}
    (hp : prepareCallbackParams env specs ctx = .ok (inner, params, reads) ctx₁)
    (hb : translateCallback tr inner exp params reads body ctx₂ = .ok (b, callback) ctx₃)
    {ρs ρo : Eval.Env N} (ha : Agree ρs ρo) (hs : Scoped m env ρs) :
    Callback.Refines (IR.Expr.evalLambda fs fuel ρo callback)
      (Eval.applyCallback m fuel ρs
        (Eval.bindCallbackArgs (specs.map fun (i, p, _) => (i, p))) body) := by
  obtain ⟨rfl, hbody⟩ := translateCallback_body_sound m fs fuel htr hb
  intro args v hv
  have hh := prepareCallbackParams_sound m fs fuel _ _ _ _ _ _ _ hp _ _ hbody
    ρs ρo ha hs args v hv
  simpa [Eval.applyCallback, Eval.applyCallbackBody, Option.bind_assoc] using hh

end tolean.TypeScript.Proof
