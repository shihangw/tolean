import Lean
import tolean.IR

/-! `IR.leanReserved` and `IR.leanImported` have every word that Lean reads as
a keyword in a file that Tolean writes. The translator would otherwise accept a
name that Lean cannot read in the output. The Go check program runs this file,
but the lists serve every source language. -/

open Lean

/-- The words that Lean's parser reads as keywords in a file that imports
`module`. -/
unsafe def keywords (module : Name) : IO (List String) := do
  enableInitializersExecution
  let env ← importModules #[{ module }] {} (loadExts := true)
  return (Parser.getTokenTable env).values.toList.filter fun word =>
    word.all fun c => c.isAlphanum || c == '_'

/-- Fail when a file that imports `module` has keywords outside `known`. `_`
is left out, because the translators handle it on their own. -/
unsafe def check (module : Name) (known : List String) : IO Unit := do
  let words ← keywords module
  unless words.length > 100 do
    throw <| IO.userError s!"only {words.length} keywords found after {module}"
  let missing := words.filter fun word => word != "_" && !known.contains word
  unless missing.isEmpty do throw <| IO.userError s!"the list for {module} lacks {missing}"

#eval check `Init tolean.IR.leanReserved
-- The imports of certificates, which include those of every translation.
#eval check `tolean.Go.Certify.Tactic (tolean.IR.leanReserved ++ tolean.IR.leanImported)
#eval check `tolean.TypeScript.Proof.Link (tolean.IR.leanReserved ++ tolean.IR.leanImported)
