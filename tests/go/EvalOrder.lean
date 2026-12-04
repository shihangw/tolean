import tolean.Go.Syntax.Parser
import tolean.Go.Proof.Package

/-! The order of an expression's checks. Go fixes the order of calls only,
and gc evaluates the calls of an expression, and `len` and `append`, before
its other operands: in `("é" + s[1])[len(s[3])]` gc panics on the index `3`
first. The translator refuses an ordinary check before a later hoisted
check. It keeps a hoisted prefix followed by ordinary checks, as well as
those where every order gives the same panic. Seed
589164818 of the differential test found the case.

gc also tests the bound of each `xs[a:]` before the other checks: with `s`
empty, `s[0:][3] + s[1:][3]` panics with `slice bounds out of range [1:0]`.
The translator keeps a statement only when its slices, with the checks of
their bases and bounds, come first in its checks. Like any check, a slice may not sit inside the
argument of a call, `len` or `append` while another check sits outside.
Seed 3 of the differential test, on the CI of #371, found the case. -/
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
#guard panics "s := []int{}; t := []string{}; return len(t[3]) + s[1]" 0
  "runtime error: index out of range [3] with length 0"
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

-- The bound of `xs[a:]` after another check: gc tests the bound first.
#guard refused (fn "s := []string{}; return len(s[0:][3] + s[1:][3])")
#guard refused (fn "s := []int{}; t := []int{1}; return s[3] + t[2:][0]")
#guard refused (fn "s := []int{}; return 1 / x + s[2:][0]")
-- An index check between two slice bounds.
#guard refused (fn "s := []int{}; t := []int{1}; return s[3:][0] + t[2:][0]")
-- A slice inside the argument of len with a check outside, and the reverse.
#guard refused (fn "s := []string{\"a\"}; return len(s[2:]) + s[0]")
#guard refused (fn "s := []int{x}; t := []int{1}; return s[x] + len(t[2:])")
-- Slices and checks all inside the arguments of calls, `len` and `append`,
-- slices first. Seed 103 of the differential test found the call.
#guard panics "s := []string{\"a\"}; return len(s[2:]) + len(s[0])" 0
  "runtime error: slice bounds out of range [2:1]"
#guard panics "s := []int{}; t := []int{1}; s = append(s, t[2:][0]); return s[0] + x" 0
  "runtime error: slice bounds out of range [2:1]"
#guard agree ("func G(a int, b bool) (bool, int) {\n return b, a\n}\n" ++
    fn "s := []int{1}; v, _ := G(s[:][3], x > 0); if v { return 1 }; return 0") ["G", "F"] 0
  (.error (.str "runtime error: index out of range [3] with length 1"))
-- Slice bounds first keep the statement, in the interpreter's order.
-- The checks that a slice needs come with it: those of its base and its bound.
#guard panics "s := []int{x}; t := []int{}; return s[t[1]:][0]" 0
  "runtime error: index out of range [1] with length 0"
#guard check "xss := [][]int{[]int{1, 2}}; s := []int{}; return xss[0][x:][0] + len(s)" 1 2
#guard panics "s := []int{}; t := []int{1}; return t[2:][0] + s[3]" 0
  "runtime error: slice bounds out of range [2:1]"
#guard panics "s := []int{}; t := []int{1}; return t[1:][2] + s[3]" 0
  "runtime error: index out of range [2] with length 0"
#guard check "s := []int{1, 2, x}; return s[1:][1] + s[0]" 7 8
-- In the arguments of a call too, gc tests a slice bound first.
#guard match parseDecls ("func G(a int, b bool) (bool, int) {\n return b, a\n}\n" ++
    fn "s := []int{1}; t := []int{}; v, _ := G(t[0], len(s[2:]) > 0); if v { return 1 }; return 0") with
  | .ok decls => (Pure.translateFuncs decls ["G", "F"]).map (·.2.name) == ["G"]
  | .error _ => false

/-! Nested slices (#394): gc evaluates an inner `xs[a:]` in the base or the
bound of another slice before the other checks there. The translator refuses
a slice whose base or bound has a check before such an inner slice. -/
#guard refused (fn "xs := []int{1}; return len(xs[1/x + xs[2:][0]:])")
#guard refused (fn "s := []int{}; t := []int{1}; u := []int{}; return len(u[s[3] + t[2:][0]:])")
-- An inner slice that comes first in the bound is kept, and agrees with Go.
#guard panics "t := []int{1}; u := []int{5, 6}; return len(u[t[2:][0]:])" 0
  "runtime error: slice bounds out of range [2:1]"
#guard check "t := []int{1, 1}; u := []int{5, 6}; return len(u[t[1:][0]:]) + x" 0 1
#guard panics "t := []int{1, 1}; u := []int{5}; return len(u[t[1:][0] + 2:])" 0
  "runtime error: slice bounds out of range [3:1]"

/-! Several values (#398): `return a, b` and `a, b := …` follow the same
rule as one value. -/
#guard refused "func F(x int) (int, int) {\n s := []int{}; t := []int{1}; return s[3] + t[2:][0], x\n}\n"
#guard refused (fn "s := []int{}; t := []int{1}; a, b := s[3] + t[2:][0], x; return a + b")
#guard refused (fn "s := []int{}; t := []int{1}; a, b := 0, 0; a, b = s[3] + t[2:][0], x; return a + b")
-- Values where only one has checks are kept, and agree with Go.
#guard panics "t := []int{}; a, b := t[1:][0], x; return a + b" 0
  "runtime error: slice bounds out of range [1:0]"

/-! Base and bound (#424 review): gc may test a check of the bound of
`xs[a:]` before one of its base. With `x = 0`, `len(ss[:][3][1/x:])` panics
with a division by zero in Go, where the interpreter tests `[3]` first. A
slice whose base and bound both have such checks is refused, in every form
of statement. -/
#guard refused (fn "ss := [][]int{}; return len(ss[:][3][1/x:])")
#guard refused (fn "ss := [][]int{}; return len(ss[:][3][0:1/x])")
#guard refused (fn "ss := [][]int{}; s := []int{}; return len(ss[s[3]][1/x:])")
#guard refused (fn "ss := [][]int{}; s := []int{}; return len(ss[1/x][s[3]:])")
#guard refused (fn "ss := [][]int{}; a, b := len(ss[:][3][1/x:]), x; return a + b")
#guard refused (fn "ss := [][]int{}; a, b := 0, 0; a, b = len(ss[:][3][1/x:]), x; return a + b")
#guard refused "func F(x int) (int, int) {\n ss := [][]int{}; return len(ss[:][3][1/x:]), x\n}\n"
#guard match parseDecls ("func G(a int, b int) int {\n return a + b\n}\n" ++
    "func P(a int, b int) int {\n return a / b\n}\n" ++
    fn "ss := [][]int{}; return G(len(ss[:][3][1/x:]), x) + P(len(ss[:][3][1/x:]), x)") with
  | .ok decls => (Pure.translateFuncs decls ["G", "P", "F"]).map (·.2.name) == ["G", "P"]
  | .error _ => false
-- A base or a bound alone with checks is kept, and agrees with Go.
#guard panics "ss := [][]int{}; return len(ss[:][3][1:])" 0
  "runtime error: index out of range [3] with length 0"
#guard panics "t := []int{1}; return len(t[1/x:])" 0
  "runtime error: integer divide by zero"
