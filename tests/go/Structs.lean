import tolean.Go.Syntax.Parser
import tolean.Go.Proof.Package

/-! Structs on the proved path: field reads and writes and composite
literals translate, and the translation and the interpreter agree. The forms
the subset leaves out make the translator refuse the function. -/

open tolean.Go

private def parseDecls (types body : String) : Except String (List Syntax.Decl) := do
  match Syntax.parse ("package k\n" ++ types ++ "\nfunc F(x int) int {\n" ++ body ++ "\n}\n") with
  | .ok file => return file.decls
  | .error _ => throw "the struct test did not parse"

/-- `F` is translated, and both sides give `expected` for `input`. -/
private def check (types body : String) (input expected : Int) : Bool :=
  match parseDecls types body with
  | .error _ => false
  | .ok decls =>
    let translated := Pure.translateFuncs decls ["F"]
    let same : Option (Except Eval.Val Eval.Val) → Bool
      | some (.ok v) => v == .int expected
      | _ => false
    translated.length == 1 &&
      same (IR.runIn (IR.functions (translated.map (·.1))) ⟨"", "F"⟩ [.int input]) &&
      same (Eval.runIn (Eval.program decls) "F" [.int input])

private def refused (types body : String) : Bool :=
  match parseDecls types body with
  | .error _ => false
  | .ok decls => (Pure.translateFuncs decls ["F"]).isEmpty

private def point := "type P struct {\n  X int\n  Y int\n  On bool\n}"

-- Positional, keyed and empty literals, and field reads.
#guard check point "p := P{x, 2, true}; return p.X + p.Y" 5 7
#guard check point "p := P{X: x, Y: 3, On: false}; if p.On { return 0 }; return p.X * p.Y" 4 12
#guard check point "p := P{}; if p.On { return 1 }; return p.X + p.Y" 9 0
-- `var p P` without a value: the zero value of each field.
#guard check point "var p P; if p.On { return 1 }; return p.X + p.Y + x" 9 9
#guard check point "var p P; p.Y = x; var q P; q.X = p.Y * 2; return q.X + q.Y" 4 8
#guard check "type S struct {\n  N string\n  B bool\n}" "var s S; if s.N == \"\" && !s.B { return x }; return 0" 3 3
-- A keyed literal that leaves out fields gives them their zero values.
#guard check point "p := P{X: x}; if p.On { return 0 }; return p.X + p.Y" 6 6
#guard check point "p := P{Y: x * 2, On: true}; if p.On { return p.X + p.Y }; return 0" 3 6
#guard check point "if x == 0 { return -1 }; p := P{Y: 8 / x, On: true}; return p.Y" 4 2
-- `==` and `!=` on structs compare every field.
#guard check point "p := P{}; q := P{}; if p == q { return 1 }; return 0" 0 1
#guard check point "p := P{X: x}; q := P{X: 3}; if p == q { return 1 }; return 0" 3 1
#guard check point "p := P{X: x}; q := P{X: 3}; if p != q { return 1 }; return 0" 4 1
#guard check point "p := P{X: x}; q := P{X: x, On: true}; if p == q { return 1 }; return 0" 4 0
-- Field writes change only the field.
#guard check point "p := P{1, 2, false}; p.X = x; p.On = true; if p.On { return p.X + p.Y }; return 0" 10 12
-- A literal's division panics, as Go's does.
#guard check point "if x == 0 { return -1 }; p := P{10 / x, 0, false}; return p.X" 5 2
-- A struct with a field of a struct type that is outside the subset.
#guard refused "type Q struct { A []int }\ntype R struct { Q Q }" "r := R{}; return len(r.Q.A)"
-- Keys out of order. A value with a check keeps the order of the source.
#guard check point "p := P{Y: x, X: 2, On: true}; return p.X * 10 + p.Y" 5 25
#guard check point "p := P{On: true, X: x}; return p.X" 5 5
#guard refused point "p := P{Y: 1, X: 10 / x}; return p.X"
#guard refused point "p := P{Y: 1, X: x, Y: 2}; return p.X"
-- A field may not have a name that Lean declares for every structure. The
-- proved path leaves the function to the string translation, which refuses it.
#guard refused "type S struct { mk int }" "s := S{x}; return s.mk"
#guard refused "type S struct { rec int }" "s := S{x}; return s.rec"
#guard check "type S struct {\n  inj int\n  reprove int\n}" "s := S{reprove: 2, inj: x}; return s.inj * 10 + s.reprove" 4 42
-- Embedded fields.
#guard refused "type A struct { N int }\ntype B struct {\n  A\n  M int\n}" "b := B{}; return b.M"
-- The printed update names the type of its base: Lean may elaborate
-- `{ p with … }` after `decide (p ≠ p)` needs its type, which seed 110 of the
-- differential test found.
#guard check point "p := P{}; p.X = x; b := p != p; if b { return 0 }; return p.X" 5 5
#guard match parseDecls point "p := P{}; p.X = x; b := p != p; if b { return 0 }; return p.X" with
  | .ok decls => (Pure.translateFuncs decls ["F"]).any fun r =>
      ((tolean.IR.Decl.print {} r.1).splitOn "({ p with X := x } : type_of% p)").length > 1
  | .error _ => false
