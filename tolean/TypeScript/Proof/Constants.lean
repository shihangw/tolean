import tolean.TypeScript.Translate
import tolean.TypeScript.IR.Eval

/-!
The module bindings of an expression's scope, and the immutable values that
the IR reads for them. These facts are separate from agreement of the local
environments: a local may shadow a module constant.
-/
namespace tolean.TypeScript.Proof

open tolean.TypeScript tolean.TypeScript.Syntax tolean.TypeScript.Translate

/-- The translator records exactly the module's constant bindings. Reserved
globals and enum objects are not hidden by those bindings. -/
structure ConstantNames (m : Eval.Scope) (env : Translate.Env) : Prop where
  lookup : ∀ name, Eval.resolveConstant m name =
    (env.constants.find? (·.name == name)).map ConstantInfo.ref
  globals : ∀ name, isGlobalName name = true → Eval.resolveConstant m name = none
  enums : ∀ e ∈ env.enums, Eval.resolveConstant m e.name = none
  /-- The translator knows the file of the scope, which a function value names. -/
  file : env.file = m.file

variable {N : Type} [JSNumber N] [IR.Constants N]

/-- The global IR table gives each visible constant that the scope resolves
its source value. Extra entries from other files do not bind any local name. -/
def ConstantValues (m : Eval.Scope) (env : Translate.Env) : Prop :=
  ∀ c ∈ env.constants, Eval.resolveConstant m c.name = some c.ref →
    Eval.constantValue (N := N) m c.ref = IR.Constants.values.lookup c.ref

theorem ConstantNames.congr {m : Eval.Scope} {env env' : Translate.Env}
    (h : ConstantNames m env) (hc : env'.constants = env.constants)
    (he : env'.enums = env.enums) (hf : env'.file = env.file) : ConstantNames m env' := by
  exact ⟨fun name => by simpa [hc] using h.lookup name,
    h.globals, fun e hmem => h.enums e (he ▸ hmem), hf.trans h.file⟩

theorem ConstantValues.congr {m : Eval.Scope} {env env' : Translate.Env}
    (h : ConstantValues (N := N) m env) (hc : env'.constants = env.constants) :
    ConstantValues (N := N) m env' := by
  intro c hmem
  exact h c (hc ▸ hmem)

/-- A constant reference reads the global table, not a same-named slot of
the IR's local environment. Source locals still take precedence. -/
theorem constant_read {m : Eval.Scope} {env : Translate.Env} {name : String}
    {constant : ConstantInfo} {ρs ρo : Eval.Env N}
    (hn : ConstantNames m env) (hv : ConstantValues (N := N) m env)
    (hf : env.constants.find? (·.name == name) = some constant)
    (hl : ρs.lookup name = none)
    (fs : List (DeclRef × List String × IR.Body)) (fuel : Nat) (sp : Span) :
    Eval.eval m fuel ρs (.ident sp name) =
      IR.Expr.eval fs fuel ρo (.const constant.ref) := by
  have hr : Eval.resolveConstant m name = some constant.ref := by
    rw [hn.lookup name, hf]
    rfl
  have hm : constant ∈ env.constants := List.mem_of_find?_eq_some hf
  have hname : constant.name = name := by simpa using List.find?_some hf
  simp [Eval.eval, hl, hr, IR.Expr.eval, hv constant hm (hname ▸ hr)]

end tolean.TypeScript.Proof
