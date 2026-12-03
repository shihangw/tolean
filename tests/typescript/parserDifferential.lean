import tolean.TypeScript.Syntax.Parser
import tolean.TypeScript.Syntax.Print
import tolean.TypeScript.Syntax.Source
import Lean.Data.Json

open tolean tolean.TypeScript tolean.TypeScript.Syntax

/-- Record both targets for every source path in the manifest. Run this file
from each worktree so that each parser uses its own built modules. -/
def main (args : List String) : IO Unit := do
  let [manifest] := args | throw (IO.userError "expected a file manifest")
  let stdout ← IO.getStdout
  for path in (← IO.FS.readFile manifest).splitOn "\n" do
    unless path.isEmpty do
      let text ← IO.FS.readFile path
      for target in [Edition.default, Edition.es2019] do
        let result := match parse text target with
          | .ok m => Lean.Json.mkObj [
              ("status", .str "ok"), ("tree", .str m.erase.toSexp.render)]
          | .error e => Lean.Json.mkObj [
              ("status", .str "error"), ("message", .str (e.render path))]
        stdout.putStrLn (Lean.Json.mkObj [
          ("path", .str path), ("target", .str target.name), ("source", .str text),
          ("result", result)]).compress
