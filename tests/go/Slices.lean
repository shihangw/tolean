import tolean.Go.Syntax.Parser
import tolean.Go.Proof.Package

/-! Slices on the proved path: slice literals, `len`, indexing and slice
parameters translate, and the translation and the interpreter agree, an index
out of range included. The forms the subset leaves out make the translator
refuse the function. -/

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

-- Literals, `len` and indexing.
#guard check "xs := []int{3, 1, 4, 1, 5}; return xs[x] + len(xs)" 2 9
#guard check "ss := []string{\"a\", \"bc\"}; return len(ss[x])" 1 2
#guard check "bs := []bool{true, false}; if bs[x] { return 1 }; return 0" 0 1
#guard check "var xs []int; return len(xs)" 7 0
#guard check "xs := []int{}; return len(xs) + x" 7 7
-- An element divides, and an index is read from a slice.
#guard check "if x == 0 { return 0 }; xs := []int{10 / x, x}; return xs[xs[1] - x]" 5 2
-- An index out of range panics with Go's message.
#guard panics "xs := []int{1, 2, 3}; return xs[x]" 3
  "runtime error: index out of range [3] with length 3"
#guard panics "xs := []int{1, 2, 3}; return xs[x]" (-1) "runtime error: index out of range [-1]"
#guard panics "var xs []string; return len(xs[x])" 0
  "runtime error: index out of range [0] with length 0"
-- The divisor comes before the index, as Go evaluates them.
#guard panics "xs := []int{1}; return xs[5 / x]" 0 "runtime error: integer divide by zero"
-- `xs[a:]` and `xs[:]`, and a low bound out of range.
#guard check "xs := []int{1, 2, 3}; ys := xs[x:]; return len(ys) * 10 + ys[0]" 1 22
#guard check "xs := []int{1, 2, 3}; return len(xs[x:])" 3 0
#guard check "xs := []int{1, 2, 3}; n := len(xs[:]); return n + xs[:][x]" 0 4
#guard check "xs := []int{1, 2}; return xs[x:][0]" 1 2
#guard check "xss := [][]int{[]int{1, 2}}; ys := xss[0][x:]; return ys[0]" 1 2
#guard panics "xs := []int{1, 2, 3}; return len(xs[x:])" 4
  "runtime error: slice bounds out of range [4:3]"
#guard panics "xs := []int{1, 2, 3}; return len(xs[x:])" (-1)
  "runtime error: slice bounds out of range [-1:]"
#guard panics "xs := []int{1}; return len(xs[1 / x:])" 0 "runtime error: integer divide by zero"
-- Slices as parameters and results.
#guard agree ("func Tail(xs []int, a int) []int {\n return xs[a:]\n}\n" ++
    fn "ys := Tail([]int{1, 2, 3}, x); return len(ys)") ["Tail", "F"] 1 (.ok (.int 2))
#guard agree ("func Sum3(xs []int) int {\n return xs[0] + xs[1] + xs[2]\n}\n" ++
    "func Mk(a int) []int {\n return []int{a, a * 2, a * 3}\n}\n" ++
    fn "return Sum3(Mk(x))") ["Sum3", "Mk", "F"] 2 (.ok (.int 12))
-- Slices of slices: literals, `var`, indexing, `len`, `append` and `xs[i] = e`.
#guard check "xss := [][]int{[]int{x}, []int{1, 2}}; n := len(xss[1]); return xss[0][0] + xss[1][1] + n" 5 9
#guard check "var xss [][]int; return len(xss)" 3 0
#guard check "xss := [][]int{}; xss = append(xss, []int{x, x}); return len(xss) + xss[0][1]" 4 5
#guard check "xss := [][]int{[]int{1}}; xss[0] = []int{x, 2}; n := len(xss[0]); return xss[0][0] + n" 7 9
#guard check "xsss := [][][]string{[][]string{[]string{\"ab\"}}}; return len(xsss[0][0][0]) + x" 1 3
#guard panics "xss := [][]int{[]int{}}; return xss[0][x]" 0 "runtime error: index out of range [0] with length 0"
#guard panics "xss := [][]int{[]int{1}}; return xss[x][0]" 1 "runtime error: index out of range [1] with length 1"
#guard agree ("func Sum(xss [][]int) int {\n return xss[0][0] + xss[1][0]\n}\n" ++
    fn "return Sum([][]int{[]int{x}, []int{3}})") ["Sum", "F"] 2 (.ok (.int 5))
#guard check "xss := [][]int{[]int{x}, []int{1, 2}}; n := 0; for _, ys := range xss { n += len(ys) }; return n" 3 3
-- Setting an element of an inner slice, keyed elements and elided types.
#guard refused (fn "xss := [][]int{[]int{1}}; xss[0][0] = x; return xss[0][0]")
#guard refused (fn "xss := [][]int{1: []int{x}}; return len(xss)")
#guard refused (fn "xss := [][]int{{x}}; return xss[0][0]")
#guard refused (fn "ys := []int{1}; xss := [][]int{ys}; ys[0] = x; return xss[0][0]")
-- Appending, writing an element, `make`, slice expressions, nil,
-- comparison, keyed elements and slices of structs.
#guard refused ("func F(xs []int) int {\n\txs[0] = 1\n\treturn xs[0]\n}\n")
#guard refused (fn "xs := []int{1, 2, 3}; ys := xs[1:3]; return len(ys)")
#guard refused (fn "xs := []int{1, 2, 3}; ys := xs[:2]; return len(ys)")
#guard refused (fn "s := \"abc\"; t := s[1:]; return len(t)")
-- The result of `xs[a:]` shares the array of `xs`, so neither may change.
#guard refused (fn "xs := []int{1, 2, 3}; ys := xs[1:]; xs[1] = 9; return ys[0]")
#guard refused (fn "xs := []int{1, 2, 3}; ys := xs[1:]; ys = append(ys, 4); return xs[2]")
#guard refused (fn "xs := []int{1, 2, 3}; xs = append(xs[1:], 4); return len(xs)")
-- Reading an element through `xs[a:]` keeps `xs` owned.
#guard check "xs := []int{1, 2, 3}; xs[0] = 7; return xs[x:][0]" 0 7
#guard refused (fn "var xs []int; if xs == nil { return 1 }; return 0")
#guard refused (fn "xs := []int{1}; ys := []int{1}; if xs == ys { return 1 }; return 0")
#guard refused (fn "xs := []int{2: 5, 1: 4}; return len(xs)")
#guard refused ("type P struct { A int }\n" ++ fn "ps := []P{{x}}; return ps[0].A")
#guard refused (fn "xs := []int{1, 2}; n := 0; for i, v := range xs { n += i * v }; return n")
