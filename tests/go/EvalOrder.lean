import tolean.Go.Syntax.Parser
import tolean.Go.Proof.Package

/-! The order of an expression's checks. Go fixes the order of calls only,
and gc evaluates the calls of an expression, and `len` and `append`, before
its other operands: in `("é" + s[1])[len(s[3])]` gc panics on the index `3`
first. The translator refuses a statement that mixes an index check inside
such an argument with a check outside one, and keeps those where every
order gives the same panic or gc's order is the interpreter's. Seed
589164818 of the differential test found the case. -/
open tolean.Go

private def parseDecls (src : String) : Except String (List Syntax.Decl) := do
  match Syntax.parse ("package k\n" ++ src) with
  | .ok file => return file.decls
  | .error _ => throw "the order test did not parse"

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
-- The differential's case, and its parts.
#guard refused (fn "s := []string{}; if int(s[1][len(s[3])]) > 0 { return 1 }; return 0")
#guard refused (fn "s := []string{}; v := int((\"é\" + s[1])[len(s[3])]); return v")
#guard refused (fn "s := []int{}; t := []string{}; return s[1] + len(t[3])")
#guard refused (fn "s := []int{}; t := []string{}; return len(t[3]) + s[1]")
-- The checks all inside such arguments, or all outside: gc's order is the interpreter's.
#guard panics "t := []string{}; return len(t[1]) + len(t[3])" 0
  "runtime error: index out of range [1] with length 0"
#guard panics "s := []int{}; return s[1] + s[3]" 0
  "runtime error: index out of range [1] with length 0"
#guard panics "s := []string{}; v := int((\"é\" + s[1])[x]); return v" 3
  "runtime error: index out of range [1] with length 0"
-- A division outside gives a different panic, so it may not mix either.
#guard refused (fn "t := []string{}; return x / x + len(t[3])")
-- One index check, or no check outside the arguments, keeps the statement.
#guard check "t := []string{\"ab\"}; return 2 * x + len(t[0])" 5 12
#guard check "s := []int{x}; return s[0] + len(s)" 5 6
