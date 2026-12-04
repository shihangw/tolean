import tolean.TypeScript.Translate
import tolean.TypeScript.Syntax.Print
import tolean.TypeScript.Syntax.Source
import Lean.Data.Json

open tolean tolean.TypeScript tolean.TypeScript.Syntax

/-- Record the parser and translator on the same immutable invocation. -/
def record (path text : String) (target : Edition) : Lean.Json :=
  let result := match parse text target with
    | .ok m => Lean.Json.mkObj [
        ("status", .str "ok"), ("tree", .str m.erase.toSexp.render),
        ("printed", .str m.source)]
    | .error e => Lean.Json.mkObj [
        ("status", .str "error"), ("message", .str (e.render path))]
  let translation := match Translate.translate path text "Differential" target with
    | .ok lean => Lean.Json.mkObj [("status", .str "ok"), ("lean", .str lean)]
    | .error message => Lean.Json.mkObj [("status", .str "error"), ("message", .str message)]
  Lean.Json.mkObj [
    ("path", .str path), ("target", .str target.name), ("source", .str text),
    ("result", result), ("translation", translation)]

/-- A manifest reads files once. Replay reads only the archived source text,
so fixture moves and edits cannot change the audited invocations. Run from
each worktree so each invocation uses that worktree's built modules. -/
def main (args : List String) : IO Unit := do
  let (input, replay) ← match args with
    | [manifest] => pure (manifest, false)
    | ["--replay", snapshot] => pure (snapshot, true)
    | _ => throw (IO.userError "expected a file manifest, or --replay snapshot.jsonl")
  let stdout ← IO.getStdout
  for line in (← IO.FS.readFile input).splitOn "\n" do
    unless line.isEmpty do
      if replay then
        let archived ← IO.ofExcept (Lean.Json.parse line)
        let path ← IO.ofExcept (archived.getObjValAs? String "path")
        let text ← IO.ofExcept (archived.getObjValAs? String "source")
        let targetName ← IO.ofExcept (archived.getObjValAs? String "target")
        let some target := Edition.parse? targetName
          | throw (IO.userError s!"unknown target {targetName}")
        stdout.putStrLn (record path text target).compress
      else
        let text ← IO.FS.readFile line
        for target in [Edition.default, Edition.es2019] do
          stdout.putStrLn (record line text target).compress
