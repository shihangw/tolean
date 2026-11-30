import tolean.Go.Syntax.Parser
import tolean.Go.Proof.Package

/-! `xs[i] = e` on a slice that the function owns. The translation
and the interpreter agree, and an index out of range panics with Go's
message. -/
open tolean.Go

private def parseDecls (src : String) : Except String (List Syntax.Decl) := do
  match Syntax.parse ("package k\n" ++ src) with
  | .ok file => return file.decls
  | .error _ => throw "the slice test did not parse"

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

-- An element changes; the others stay.
#guard check "xs := []int{1, 2, 3}; xs[1] = x; return xs[0] + xs[1] + xs[2]" 10 14
#guard check "xs := []int{}; xs = append(xs, 1, 2); xs[1] = x; return xs[0] * 10 + xs[1]" 4 14
#guard check "var ss []string; ss = append(ss, \"a\"); ss[0] = \"abc\"; return len(ss[0])" 0 3
-- In loops whose bound does not read the slice.
#guard check "xs := []int{0, 0, 0}; for i := 0; i < 3; i++ { xs[i] = i * x }; return xs[1] + xs[2]" 5 15
#guard check "ys := []int{1, 2, 3}; xs := []int{0, 0, 0}; i := 0; for _, v := range ys { xs[i] = v * x; i++ }; return xs[0] + xs[1] + xs[2]" 2 12
-- The index and the value are evaluated first, then the index is tested.
#guard panics "xs := []int{1}; xs[x] = 5; return 0" 3 "runtime error: index out of range [3] with length 1"
#guard panics "xs := []int{1}; xs[x] = 5; return 0" (-1) "runtime error: index out of range [-1]"
#guard panics "xs := []int{1}; xs[x] = 10 / (x - 3); return 0" 3 "runtime error: integer divide by zero"
#guard panics "xs := []int{1}; xs[10 / x] = xs[x]; return 0" 0 "runtime error: integer divide by zero"
-- Refused: a slice that the function does not own, or that a loop reads.
#guard refused "func F(xs []int) int {\n\txs[0] = 1\n\treturn xs[0]\n}\n"
#guard refused (fn "xs := []int{1}; ys := xs; xs[0] = x; return ys[0]")
#guard refused (fn "xs := []int{1, 2}; for _, v := range xs { xs[0] = v + x }; return xs[0]")
#guard refused (fn "xs := []int{1, 2}; for i := 0; i < len(xs); i++ { xs[i] = x }; return xs[0]")
#guard refused (fn "xs := []int{1}; xs[0] = \"a\"; return 0")
