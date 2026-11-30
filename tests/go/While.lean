import tolean.Go.Syntax.Parser
import tolean.Go.Proof.Package

/-! Condition-only loops `for i < b { …; i++ }`: the translation and the
interpreter agree, with `break` and a switch in the body.
The translator refuses other conditions, a body that does not end with
`i++`, a `continue`, a body that changes `i` elsewhere or what `b` reads, and
a bound that reads `i`. -/
open tolean.Go

private def parseDecls (src : String) : Except String (List Syntax.Decl) := do
  match Syntax.parse ("package k\n" ++ src) with
  | .ok file => return file.decls
  | .error _ => throw "the loop test did not parse"

/-- Both sides give the same outcome for `F(input)`, which is `expected`. -/
private def agree (src : String) (roots : List String) (input : Int)
    (expected : Except Eval.Val Eval.Val) : Bool :=
  match parseDecls src with
  | .error _ => false
  | .ok decls =>
    let translated := Pure.translateFuncs decls roots
    let same : Option (Except Eval.Val Eval.Val) → Bool
      | some (.ok v) => match expected with
        | .ok w => decide (v = w)
        | .error _ => false
      | some (.error v) => match expected with
        | .error w => decide (v = w)
        | .ok _ => false
      | none => false
    translated.length == roots.length &&
      same (IR.runIn (IR.functions (translated.map (·.1))) ⟨"", "F"⟩ [.int input]) &&
      same (Eval.runIn (Eval.program decls) "F" [.int input])

private def fn (body : String) : String := "func F(x int) int {\n" ++ body ++ "\n}\n"

private def check (body : String) (input expected : Int) : Bool :=
  agree (fn body) ["F"] input (.ok (.int expected))

private def panics (body : String) (input : Int) (message : String) : Bool :=
  agree (fn body) ["F"] input (.error (.str message))

private def refused (src : String) : Bool :=
  match parseDecls src with
  | .error _ => false
  | .ok decls => (Pure.translateFuncs decls ["F"]).isEmpty

-- Literals, `len` and indexing.

-- The counter ends at the bound, or stays where it starts.
#guard check "i := 0; n := 0; for i < x { n += i; i++ }; return n * 100 + i" 5 1005
#guard check "i := 7; for i < x { i++ }; return i" 3 7
#guard check "i := x; s := 0; for i < 10 { s += 1; i++ }; return s" (-2) 12
-- The bound reads a local, `len` and arithmetic, and the counter is a parameter.
#guard check "s := \"hello\"; n := 0; for x < len(s) - 1 { n = n * 10 + x; x++ }; return n" 1 123
-- `break` leaves the counter where it is.
#guard check "i := 0; for i < 100 { if i * i > x { break }; i++ }; return i" 50 8
-- A switch in the body.
#guard check "i := 0; a := 0; for i < x { switch i % 3 { case 0: a += 1; default: a += 10 }; i++ }; return a * 1000 + i" 7 43007
-- An element panics in the body.
#guard panics "i := 0; for i < 3 { x = 10 / (x - i); i++ }; return x" 0
  "runtime error: integer divide by zero"

-- Other conditions and bodies.
#guard refused (fn "i := 0; for i <= x { i++ }; return i")
#guard refused (fn "i := 0; for x > i { i++ }; return i")
#guard refused (fn "i := 0; for i < x { i += 2 }; return i")
#guard refused (fn "i := 0; for i < x { i++; x-- }; return i")
#guard refused (fn "i := 0; n := 0; for i < x { n++ }; return n")
#guard refused (fn "i := 0; for i < x { if i == 2 { continue }; i++ }; return i")
#guard refused (fn "i := 0; for i < x { i = i + 0; i++ }; return i")
#guard refused (fn "i := 0; for i < x + i { i++ }; return i")
#guard refused (fn "i := 0; for i < x { j := 0; for j < x { j++ }; i++ }; return i")
#guard refused (fn "var i int64 = 0; for i < int64(x) { i++ }; return int(i)")
#guard refused (fn "for { return x }")
-- `return` in the body, as in a counted loop, for now.
#guard refused (fn "i := 0; for i < x { if i * i == x { return i }; i++ }; return -1")
