import tolean.Go.Syntax.Parser
import tolean.Go.Proof.Package

/-! Range loops `for _, x := range s` over a local slice: the translation and
the interpreter agree, with `break`, `continue`, a switch and a panic in the
body, `for i := range s` over the indices of a local slice, and
`for i, x := range s`, handled as the index loop whose body starts with
`x := s[i]`, and `for _, x := range e` over another slice expression, such
as a literal or `s[a:]`, which panics before the loop when its checks fail.
The translator refuses a body that changes the element or what the range
expression reads, and nested loops. -/
open tolean.Go

private def parseDecls (src : String) : Except String (List Syntax.Decl) := do
  match Syntax.parse ("package k\n" ++ src) with
  | .ok file => return file.decls
  | .error _ => throw "the range test did not parse"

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

#guard check "s := []int{1, 2, 3, x}; t := 0; for _, v := range s { t += v }; return t" 4 10
#guard check "s := []int{}; t := x; for _, v := range s { t += v }; return t" 4 4
#guard check "s := []string{\"ab\", \"c\", \"\"}; n := 0; for _, w := range s { n = n * 10 + len(w) }; return n" 0 210
#guard check "s := []int{5, 1, x, 7}; m := 0; for _, v := range s { if v > m { m = v } }; return m" 9 9
-- `append` builds the slice first; the loop reads it.
#guard check "s := []int{}; s = append(s, x); s = append(s, x * 2, 1); t := 0; for _, v := range s { t += v }; return t" 4 13
-- `break` and `continue`.
#guard check "s := []int{1, 2, 3, 4, 5}; t := 0; for _, v := range s { if v == x { break }; t += v }; return t" 4 6
#guard check "s := []int{1, 2, 3, 4, 5}; t := 0; for _, v := range s { if v % 2 == 0 { continue }; t += v }; return t" 0 9
#guard check "s := []int{1, 2, 3}; a := 0; for _, v := range s { switch v { case 2: a += 100; default: a += v } }; return a" 0 104
-- A panic in the body.
#guard panics "s := []int{1, 0}; for _, v := range s { x = x / v }; return x" 7
  "runtime error: integer divide by zero"
-- The indices of a local slice.
#guard check "s := []int{1, 2, 3}; t := 0; for i := range s { t += i * 10 }; return t" 0 30
#guard check "s := []int{}; t := x; for i := range s { t += i }; return t" 4 4
#guard check "s := []int{5, 1, x, 7}; t := 0; for i := range s { t += s[i] }; return t" 9 22
#guard check "s := []string{\"a\", \"b\", \"c\"}; t := 0; for i := range s { if i == x { break }; t += 1 }; return t" 2 2
#guard check "s := []int{1, 2, 3, 4}; t := 0; for i := range s { if i % 2 == 0 { continue }; t += i }; return t" 0 4
#guard panics "s := []int{1, 0, 2}; for i := range s { x = x / s[i] }; return x" 6
  "runtime error: integer divide by zero"
#guard refused (fn "s := []int{1}; for i := range s { i++; x += i }; return x")
#guard refused (fn "s := []int{1}; for i := range s { s = append(s, i) }; return len(s)")
#guard refused (fn "s := \"ab\"; t := 0; for i := range s { t += i }; return t")
#guard refused (fn "s := []int{1}; for i := range s { return i }; return x")

-- Other slice expressions: a literal and a slice of a local.
#guard check "t := 0; for _, v := range []int{1, 2, x} { t += v }; return t" 4 7
#guard check "s := []int{1, 2, 3, 4}; t := 0; for _, v := range s[2:] { t += v }; return t" 0 7
#guard check "s := []int{1, 2, 3}; t := 0; for _, v := range s[:] { t = t * 10 + v }; return t" 0 123
#guard check "t := 0; for _, w := range []string{\"ab\", \"\"} { t += len(w) + x }; return t" 1 4
#guard check "t := x; for _, v := range []int{} { t += v }; return t" 3 3
#guard check "s := []int{1, 2, 3}; t := 0; for _, v := range s[1:] { if v == x { break }; t += v }; return t" 3 2
-- A range expression that panics does so before the loop.
#guard check "s := []int{1, 2}; t := 0; for _, v := range s[x:] { t += v }; return t" 1 2
#guard panics "s := []int{1}; t := 0; for _, v := range s[x:] { t += v }; return t" 3
  "runtime error: slice bounds out of range [3:1]"
#guard panics "t := 0; for _, v := range []int{10 / x} { t += v }; return t" 0
  "runtime error: integer divide by zero"
-- Bodies that change what the range expression reads.
#guard refused (fn "s := []int{1, 2}; for _, v := range s[1:] { s = append(s, v) }; return len(s)")
#guard refused (fn "t := 0; for _, x := range []int{x} { t += x }; return t")
#guard refused (fn "for _, v := range []int{1} { return v }; return x")

-- The index and the element of a local slice.
#guard check "s := []int{1, 2, x}; t := 0; for i, v := range s { t += i * v }; return t" 5 12
#guard check "s := []int{}; t := x; for i, v := range s { t += i + v }; return t" 4 4
#guard check "s := []int{3, 4, 5}; t := 0; for i, v := range s { v += i; t = t * 10 + v }; return t" 0 357
#guard check "s := []int{1, 2, 3, 4}; t := 0; for i, v := range s { if v == x { break }; t += i }; return t" 3 1
#guard check "s := []int{1, 2, 3, 4}; t := 0; for i, v := range s { if i % 2 == 0 { continue }; t += v }; return t" 0 6
#guard panics "s := []int{1, 0}; for i, v := range s { x = x / v + i }; return x" 7
  "runtime error: integer divide by zero"
#guard refused (fn "s := []int{1}; for i, v := range s { i++; x += v }; return x")
#guard refused (fn "s := []int{1}; for i, v := range s { s = append(s, v + i) }; return len(s)")
#guard refused (fn "s := []int{1}; for i, i := range s { x += i }; return x")
#guard refused (fn "s := []int{1}; for i, v := range s { }; return x")

#guard check "t := 0; for _, v := range []int{1, 2} { t += v }; return t" 0 3

-- Other iterables, and bodies that change the element or the slice.
#guard refused (fn "s := []int{1}; for _, v := range s { v++; x += v }; return x")
#guard refused (fn "s := []int{1}; for _, v := range s { s = append(s, v) }; return len(s)")
#guard refused (fn "s := []int{1}; for _, v := range s { for i := 0; i < v; i++ { x++ } }; return x")
#guard refused (fn "s := \"ab\"; t := 0; for _, c := range s { t += int(c) }; return t")
#guard refused (fn "s := []int{1}; for _, v := range s { return v }; return x")
-- `range xs[a:]` only reads `xs`, so `xs` keeps its own array for `append`.
#guard check "s := make([]int, 0); s = append(s, x, 2); t := 0; for _, v := range s[1:] { t += v }; return t" 5 2
