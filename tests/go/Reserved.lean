import Lean
import tolean.IR

/-! `IR.leanReserved` has every word that Lean reads as a keyword in a file
without imports, as a translation is. The translator would otherwise accept a
name that Lean cannot read in the output. The Go check program runs this file,
but the list serves every source language. -/

open Lean

/-- The words that Lean's parser reads as keywords after `Init`. -/
unsafe def keywords : IO (List String) := do
  enableInitializersExecution
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `Init }] {} (loadExts := true)
  return (Parser.getTokenTable env).values.toList.filter fun word =>
    word.all fun c => c.isAlphanum || c == '_'

/-- The keywords that the list lacks. `_` is left out, because the translators
handle it on their own. -/
unsafe def missing : IO (List String) :=
  return (← keywords).filter fun word => word != "_" && !tolean.IR.leanReserved.contains word

#eval do
  let known := (← keywords).length
  unless known > 100 do throw <| IO.userError s!"only {known} keywords found"
  let words ← missing
  unless words.isEmpty do throw <| IO.userError s!"IR.leanReserved lacks {words}"
