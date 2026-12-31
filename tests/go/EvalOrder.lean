import tolean.Go.Syntax.Parser
import tolean.Go.Proof.Package

/-! The order of an expression's checks. Go fixes the order of calls,
receive operations and logical operations only (Go specification, "Order of
evaluation"), so in `s[3] + 1/x` either check may come first. The translator
refuses two operands that can panic in different ways. When both can panic in
one way only, every order gives the same outcome, and it accepts them. The
tests run the interpreter in several orders. Seed 589164818 and seed 3 of the
differential test found the first cases, where gc does not go from left to
right. -/
open tolean.Go

private def parseDecls (src : String) : Except String (List Syntax.Decl) := do
  match Syntax.parse ("package k\n" ++ src) with
  | .ok file => return file.decls
  | .error _ => throw "the order test did not parse"

/-- Four orders for the operands of an expression: from left to right, the
later operand first, and two that depend on where an operand stands. -/
private def orders : List (Syntax.Expr → Bool) :=
  [fun _ => false, fun _ => true, fun e => e.span.start.col % 2 == 0, fun e => e.span.start.col % 3 == 0]

/-- Both sides give the same outcome for `F(input)`, which is `expected`, in
each of `orders`. -/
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
      orders.all fun late => same (Eval.runIn ((Eval.program decls).ordered late) "F" [.int input])

private def fn (body : String) : String := "func F(x int) int {\n" ++ body ++ "\n}\n"

private def check (body : String) (input expected : Int) : Bool :=
  agree (fn body) ["F"] input (.ok (.int expected))

private def panics (body : String) (input : Int) (kind : tolean.Go.Panic) : Bool :=
  agree (fn body) ["F"] input (.error (.panic kind))

private def refused (src : String) : Bool :=
  match parseDecls src with
  | .error _ => false
  | .ok decls => (Pure.translateFuncs decls ["F"]).isEmpty

/-- `F` is on the proved path, and it gives the same outcome as the
interpreter for each of some inputs, in each of `orders`. -/
private def acceptedIn (roots : List String) (src : String) : Bool :=
  match parseDecls src with
  | .error _ => false
  | .ok decls =>
    let translated := Pure.translateFuncs decls roots
    translated.length == roots.length &&
      [-1, 0, 1, 3, 13, 677].all fun input => orders.all fun late =>
        match IR.runIn (IR.functions (translated.map (·.1))) ⟨"", "F"⟩ [.int input],
            Eval.runIn ((Eval.program decls).ordered late) "F" [.int input] with
        | some (.ok a), some (.ok b) | some (.error a), some (.error b) => decide (a = b)
        | _, _ => false

private def accepted : String → Bool := acceptedIn ["F"]

-- Two index checks: the differential's case, and its parts.
#guard accepted (fn "s := []string{}; if int(s[1][len(s[3])]) > 0 { return 1 }; return 0")
#guard accepted (fn "s := []string{}; v := int((\"é\" + s[1])[len(s[3])]); return v")
#guard accepted (fn "s := []int{}; t := []string{}; return s[1] + len(t[3])")
#guard panics "s := []int{}; t := []string{}; return len(t[3]) + s[1]" 0 .indexOutOfRange
#guard panics "s := []string{}; v := int((\"é\" + s[1])[x]); return v" 3 .indexOutOfRange
#guard check "t := []string{\"ab\"}; return 2 * x + len(t[0])" 5 12
#guard check "s := []int{x}; return s[0] + len(s)" 5 6
-- An index and a division, in both orders, and when they could not both fail.
#guard refused (fn "s := []int{}; return s[1] + 1 / x")
#guard refused (fn "s := []int{}; return 1 / x + s[1]")
#guard refused (fn "t := []string{}; return x / x + len(t[3])")
#guard refused (fn "s := []int{x}; return s[0] + 1 / x")
-- One operand after the other: the value of an index before its test.
#guard panics "s := []int{}; return s[1 / x]" 0 .divideByZero
#guard panics "s := []int{}; return s[1 / x]" 1 .indexOutOfRange
#guard panics "s := []int{}; return s[3] / x" 0 .indexOutOfRange
-- The left operand of `&&` always comes first. The right one may not panic.
#guard accepted (fn "s := []int{}; if s[x] > 0 && x > 0 { return 1 }; return 0")

-- An index and a slice bound panic in different ways.
#guard refused (fn "s := []string{}; return len(s[0:][3] + s[1:][3])")
#guard refused (fn "s := []int{}; t := []int{1}; return s[3] + t[2:][0]")
#guard refused (fn "s := []int{}; t := []int{1}; return t[2:][0] + s[3]")
#guard refused (fn "s := []int{}; return 1 / x + s[2:][0]")
#guard refused (fn "s := []string{\"a\"}; return len(s[2:]) + len(s[0])")
#guard refused (fn "s := []int{x}; t := []int{1}; return s[x] + len(t[2:])")
#guard accepted (fn "s := []int{x}; t := []int{1}; return len(s[x:]) + len(t[2:])")
#guard panics "s := []int{}; t := []int{1}; s = append(s, t[2:][0]); return s[0] + x" 0 .sliceOutOfRange
#guard panics "s := []int{x}; t := []int{}; return s[t[1]:][0]" 0 .indexOutOfRange
#guard check "xss := [][]int{[]int{1, 2}}; s := []int{}; return xss[0][x:][0] + len(s)" 1 2

/-! The base and the bound of `xs[a:]` are two operands. -/
#guard refused (fn "ss := [][]int{}; return len(ss[:][3][1/x:])")
#guard refused (fn "ss := [][]int{}; return len(ss[:][3][0:1/x])")
#guard accepted (fn "ss := [][]int{}; s := []int{}; return len(ss[0][s[3]:])")
#guard refused (fn "ss := [][]int{}; s := []int{}; return len(ss[1/x][s[3]:])")
#guard panics "ss := [][]int{}; return len(ss[:][3][1:])" 0 .indexOutOfRange
#guard panics "t := []int{1}; return len(t[1/x:])" 0 .divideByZero
#guard panics "t := []int{1}; u := []int{5, 6}; return len(u[t[2:][0]:])" 0 .sliceOutOfRange
#guard check "t := []int{1, 1}; u := []int{5, 6}; return len(u[t[1:][0]:]) + x" 0 1

/-! The values of `return a, b` and `a, b := …`, the arguments of a call,
the elements of a literal and the values that `append` adds. -/
#guard refused "func F(x int) (int, int) {\n s := []int{}; return s[3], 1 / x\n}\n"
#guard accepted "func F(x int) (int, int) {\n s := []int{}; return s[x], s[3]\n}\n"
#guard refused (fn "s := []int{}; a, b := s[3], 1 / x; return a + b")
#guard refused (fn "s := []int{}; a, b := 0, 0; a, b = s[3], 1 / x; return a + b")
#guard accepted (fn "s := []int{}; a, b := s[3], s[x]; return a + b")
#guard refused (fn "s := []int{}; t := []int{s[3], 1 / x}; return t[0]")
#guard accepted (fn "s := []int{}; t := []int{s[3], s[x]}; return t[0]")
#guard refused (fn "s := []int{}; t := []int{}; s = append(s, t[3], 1 / x); return s[0]")
#guard accepted (fn "s := []int{}; t := []int{}; s = append(s, t[3], t[x]); return s[0]")
private def two (body : String) : String := "func G(a int, b int) int {\n return a + b\n}\n" ++ fn body
#guard acceptedIn ["G", "F"] (two "s := []int{}; return G(s[3], s[x])")
#guard match parseDecls (two "s := []int{}; return G(s[3], 1 / x)") with
  | .ok decls => (Pure.translateFuncs decls ["G", "F"]).map (·.2.name) == ["G"]
  | .error _ => false
