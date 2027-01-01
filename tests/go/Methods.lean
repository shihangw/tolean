import tolean.Go.Syntax.Parser
import tolean.Go.Proof.Package

/-! Methods with a value receiver on a struct type: `x.M(a)` calls the
function `T.M(x, a)`, and the translation and the interpreter agree. These tests call the value translator without the pointer pass. It
refuses pointer receivers, receivers without a name, methods on other types, a method name
that two types declare, and calls of methods that can panic. -/
open tolean.Go

private def parseDecls (src : String) : Except String (List Syntax.Decl) := do
  match Syntax.parse ("package k\n" ++ src) with
  | .ok file => return file.decls
  | .error _ => throw "the method test did not parse"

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

private def pt : String := "type P struct {\n X int\n Y int\n}\n"

private def check (decls : String) (roots : List String) (body : String) (input expected : Int) : Bool :=
  agree (pt ++ decls ++ "func F(x int) int {\n" ++ body ++ "\n}\n") (roots ++ ["F"]) input
    (.ok (.int expected))

private def refused (decls : String) (roots : List String) (body : String) : Bool :=
  match parseDecls (pt ++ decls ++ "func F(x int) int {\n" ++ body ++ "\n}\n") with
  | .error _ => false
  | .ok decls => !((Pure.translateFuncs decls (roots ++ ["F"])).any (·.2.name == "F"))

private def sum : String := "func (p P) Sum() int {\n return p.X + p.Y\n}\n"
private def scale : String := "func (p P) Scale(k int) P {\n p.X = p.X * k\n p.Y = p.Y * k\n return p\n}\n"

-- A method without arguments, and one with an argument that returns a struct.
#guard check sum ["P.Sum"] "p := P{X: x, Y: 2}; return p.Sum()" 5 7
#guard check (sum ++ scale) ["P.Sum", "P.Scale"] "p := P{x, 3}; return p.Scale(2).Sum() + p.X" 4 18
-- The receiver is a copy: the method's assignments do not change `p`.
#guard check scale ["P.Scale"] "p := P{x, 1}; q := p.Scale(10); return p.X * 1000 + q.X" 3 3030
-- A method that calls another.
#guard check (sum ++ "func (p P) Twice() int {\n return p.Sum() + p.Sum()\n}\n") ["P.Sum", "P.Twice"]
  "p := P{x, x}; return p.Twice()" 3 12
-- The receiver is evaluated before the arguments.
#guard check scale ["P.Scale"] "return P{x, 0}.Scale(x).X" 6 36

-- Pointer receivers, methods on other types, and repeated method names.
#guard refused "func (p *P) Sum() int {\n return p.X\n}\n" ["P.Sum"] "p := P{x, 1}; return p.Sum()"
#guard refused "type C int\nfunc (c C) Get() int {\n return int(c)\n}\n" ["C.Get"]
  "c := C(x); return c.Get()"
#guard refused (sum ++ "type Q struct {\n Z int\n}\nfunc (q Q) Sum() int {\n return q.Z\n}\n")
  ["P.Sum", "Q.Sum"] "p := P{x, 1}; return p.Sum()"
-- A receiver without a name, as for parameters: it binds `_`.
#guard check "func (P) Zero() int {\n return 0\n}\n" ["P.Zero"] "p := P{x, 1}; return p.Zero()" 5 0
-- A receiver and a parameter without a name both bind `_`.
#guard check "func (P) Seven(int) int {\n return 7\n}\n" ["P.Seven"] "p := P{x, 1}; return p.Seven(x)" 5 7
-- A method that can panic.
#guard refused "func (p P) Div() int {\n return p.X / p.Y\n}\n" ["P.Div"] "p := P{x, 0}; return p.Div()"
-- A method that the translator has not seen first.
#guard refused sum [] "p := P{x, 1}; return p.Sum()"
