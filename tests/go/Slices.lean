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
-- Slices as parameters and results.
#guard agree ("func Sum3(xs []int) int {\n return xs[0] + xs[1] + xs[2]\n}\n" ++
    "func Mk(a int) []int {\n return []int{a, a * 2, a * 3}\n}\n" ++
    fn "return Sum3(Mk(x))") ["Sum3", "Mk", "F"] 2 (.ok (.int 12))
-- Appending, writing an element, `make`, slice expressions, nil,
-- comparison, keyed elements, slices of structs and nested slices.
#guard refused (fn "xs := []int{}; xs = append(xs, x); return len(xs)")
#guard refused (fn "xs := []int{1, 2}; xs[0] = x; return xs[0]")
#guard refused (fn "xs := make([]int, 0, 4); return len(xs)")
#guard refused (fn "xs := []int{1, 2, 3}; ys := xs[1:]; return len(ys)")
#guard refused (fn "var xs []int; if xs == nil { return 1 }; return 0")
#guard refused (fn "xs := []int{1}; ys := []int{1}; if xs == ys { return 1 }; return 0")
#guard refused (fn "xs := []int{2: 5}; return len(xs)")
#guard refused ("type P struct { A int }\n" ++ fn "ps := []P{P{x}}; return ps[0].A")
#guard refused (fn "xss := [][]int{[]int{x}}; return xss[0][0]")
#guard refused (fn "xs := []int{1, 2}; n := 0; for _, v := range xs { n += v }; return n")
