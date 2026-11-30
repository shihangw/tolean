import tolean.Go.Syntax.Parser
import tolean.Go.Proof.Package

/-! `append` and `make` on slices that the function owns: the translation and
the interpreter agree. A function that appends to a slice that another slice
or a caller may share, or calls `append` anywhere else, is refused, and so is
`make` with sizes other than `0` and a small literal capacity. -/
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

-- `append` on a local, after a literal, `var`, or `make`.
#guard check "xs := []int{}; xs = append(xs, x); xs = append(xs, x + 1, 2); return len(xs) * 100 + xs[1]" 5 306
#guard check "var ss []string; ss = append(ss, \"ab\", \"c\"); return len(ss[0]) + len(ss)" 0 4
#guard check "xs := make([]int, 0, 4); xs = append(xs, x); return xs[0] + len(xs)" 7 8
#guard check "bs := make([]bool, 0); bs = append(bs, x > 0); if bs[0] { return 1 }; return 0" 3 1
#guard check "var xs []int = make([]int, 0, 8); xs = append(xs, x); return xs[0]" 9 9
-- In a loop, and after the slice is given a new literal.
#guard check "var xs []int; for i := 0; i < x; i++ { xs = append(xs, i * i) }; return xs[x - 1] + len(xs)" 4 13
#guard check "xs := []int{1, 2}; xs = []int{}; xs = append(xs, x); return len(xs)" 6 1
-- An element divides, and an index after `append` panics out of range.
#guard panics "xs := []int{}; xs = append(xs, 10 / x); return xs[0]" 0 "runtime error: integer divide by zero"
#guard panics "xs := []int{}; xs = append(xs, x); return xs[1]" 3
  "runtime error: index out of range [1] with length 1"
-- A function returns a slice that it built.
#guard agree ("func Build(n int) []int {\n var xs []int\n for i := 0; i < n; i++ {\n xs = append(xs, i)\n }\n return xs\n}\n" ++
  fn "ys := Build(x); return len(ys) + ys[x - 1]") ["Build", "F"] 5 (.ok (.int 9))

-- Another slice may share the array: an alias, a parameter, a call.
#guard refused (fn "xs := []int{1}; ys := xs; ys = append(ys, x); return xs[0]")
#guard refused (fn "xs := []int{1}; ys := xs; xs = append(xs, x); return ys[0]")
#guard refused "func F(xs []int) int {\n xs = append(xs, 1)\n return len(xs)\n}\n"
#guard refused ("func H(xs []int) int {\n return len(xs)\n}\n" ++
  fn "xs := []int{}; xs = append(xs, x); return H(xs)")
-- `append` that is not `x = append(x, …)`.
#guard refused (fn "xs := []int{}; ys := append(xs, x); return len(ys)")
#guard refused (fn "xs := []int{}; return len(append(xs, x))")
#guard refused (fn "ys := []int{}; xs := []int{}; xs = append(ys, x); return len(xs)")
-- `make` with a length, a variable capacity, or a large one.
#guard refused (fn "xs := make([]int, x); return len(xs)")
#guard refused (fn "xs := make([]int, 0, x); return len(xs)")
#guard refused (fn "xs := make([]int, 0, 2000000); return len(xs)")
#guard refused (fn "xs := make([]int, 1, 4); return len(xs)")
-- Index assignment on an appended slice (tests/go/SliceSet.lean has more).
#guard check "xs := []int{}; xs = append(xs, 1); xs[0] = x; return xs[0]" 4 4
