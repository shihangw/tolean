import tolean.Go.Syntax.Parser
import tolean.Go.Proof.Package

/-! Slice expressions: slices of structs, and keyed elements. The translation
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
private def pt : String := "type P struct {\n\tA int\n\tB string\n}\n"

private def checkP (body : String) (input expected : Int) : Bool :=
  agree (pt ++ fn body) ["F"] input (.ok (.int expected))

private def panicsP (body : String) (input : Int) (message : String) : Bool :=
  agree (pt ++ fn body) ["F"] input (.error (.str message))

-- Slices of structs.
#guard checkP "ps := []P{P{x, \"a\"}, P{A: 2, B: \"bc\"}}; b := ps[1].B; return ps[0].A + ps[1].A + len(b)" 5 9
#guard checkP "ps := []P{}; ps = append(ps, P{x, \"\"}); return len(ps) + ps[0].A" 3 4
#guard checkP "var ps []P; return len(ps)" 3 0
#guard panicsP "ps := []P{P{1, \"\"}}; return ps[x].A" 2
  "runtime error: index out of range [2] with length 1"
#guard refused (pt ++ fn "ps := []P{{1, \"\"}}; return ps[0].A")

-- Keyed elements: each at its index, with zeros in the gaps.
#guard check "xs := []int{2: x, 4: 7}; return len(xs) * 100 + xs[0] + xs[2] + xs[4]" 3 510
#guard check "xs := []int{1, 3: x, 9}; return len(xs) * 100 + xs[1] + xs[3] + xs[4]" 2 511
#guard check "ss := []string{1: \"a\", \"b\"}; return len(ss[0]) + len(ss[1]) + len(ss[2]) + len(ss)" 0 5
#guard check "bs := []bool{2: true}; n := 0; b := bs[0]; c := bs[2]; if c && !b { n = len(bs) }; return n" 0 3
#guard panics "xs := []int{1: x}; return xs[x]" 4
  "runtime error: index out of range [4] with length 2"
-- Keys that do not grow, computed keys, huge keys, and structs in the gaps.
#guard refused (fn "xs := []int{2: 1, 0: x}; return xs[0]")
#guard refused (fn "xs := []int{x: 1}; return len(xs)")
#guard refused (fn "xs := []int{1 << 30: 1}; return len(xs)")
#guard refused (pt ++ fn "ps := []P{1: P{x, \"\"}}; return len(ps)")
