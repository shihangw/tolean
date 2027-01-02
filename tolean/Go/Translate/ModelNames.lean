import Lean.Elab.Term
import tolean.Go.Spec.Basic

/-! The names that the model of Go declares, read from the model itself. The
output cannot declare one of them again. -/

namespace tolean.Go.Translate

open Lean Elab Term in
/-- The components of every name that `tolean.Go.Spec.Basic` declares. -/
elab "model_declarations%" : term => do
  let names := (← getEnv).constants.fold (init := #[]) fun names name _ =>
    if (`tolean.Go).isPrefixOf name && !name.isInternal then
      names.push (name.components.map (·.toString (escape := false)))
    else names
  return toExpr names.toList

def modelDeclarations : List (List String) := model_declarations%

end tolean.Go.Translate
