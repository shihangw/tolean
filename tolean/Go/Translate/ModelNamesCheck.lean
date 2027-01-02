import Lean.Elab.Command
import tolean.Go.Spec.Basic
import tolean.Go.Translate.ModelNames

/-! Compares `modelDeclarations` with the declarations of the model, as the
build elaborates this module. Nothing imports it, so the translator does not
import Lean's elaborator. -/

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let declared := env.constants.fold (init := #[]) fun names name _ =>
    let fromModel := (env.getModuleIdxFor? name).any fun i =>
      (`tolean.Go.Spec).isPrefixOf env.header.moduleNames[i.toNat]!
    if fromModel && (`tolean.Go).isPrefixOf name && !name.isInternal then
      names.push (name.components.map (·.toString (escape := false)))
    else names
  let listed := tolean.Go.Translate.modelDeclarations
  let show' := fun (names : List (List String)) =>
    ", ".intercalate ((names.map (".".intercalate ·)).toArray.qsort (· < ·)).toList
  let missing := declared.toList.filter (!listed.contains ·)
  let stale := listed.filter (!declared.contains ·)
  unless missing.isEmpty && stale.isEmpty do
    throwError "tolean/Go/Translate/ModelNames.lean differs from the model.\n\
      Missing from the list: {show' missing}\n\
      In the list but not in the model: {show' stale}"
