import tolean.Go.Syntax.Parser
import tolean.Go.Proof.Package
import tolean.Go.Spec.Run
import tolean.Go.Translate.Pointers

/-! Methods with a pointer receiver and local pointers in the owner form. Each
accepted program gives one value in three ways: the interpreter over the store
runs the program as it is, with real pointers, and the other interpreter and
the IR run the output of `Pointers.lower`. A program that could give a struct
a second name stays as it is, and then the proved path refuses it. -/
open tolean.Go

private def parseDecls (src : String) : Except String (List Syntax.Decl) := do
  match Syntax.parse ("package k\n" ++ src) with
  | .ok file => return file.decls
  | .error _ => throw "the pointer test did not parse"

private def counter : String :=
  "type C struct {\n total int\n calls int\n}\n" ++
  "func NewC(n int) *C { return &C{total: n} }\n" ++
  "func (c *C) Add(n int) int {\n c.total += n\n c.calls++\n return c.total\n}\n" ++
  "func (c *C) Reset() { c.total = 0 }\n" ++
  "func (c *C) Two(n int) (int, int) {\n c.calls++\n return c.total, n\n}\n" ++
  "func (c *C) Get() int { return c.total }\n" ++
  "func (c C) Calls() int { return c.calls }\n"

private def counterRoots : List String := ["NewC", "C.Add", "C.Reset", "C.Two", "C.Get", "C.Calls"]

private def translated (decls : List Syntax.Decl) (roots : List String) :=
  Pure.translateFuncs (Pointers.lower decls) roots

/-- `F(input)` is `expected` in the three ways. -/
private def check (more : String) (roots : List String) (body : String) (input expected : Int) : Bool :=
  match parseDecls (counter ++ more ++ "func F(x int) int {\n" ++ body ++ "\n}\n") with
  | .error _ => false
  | .ok decls =>
    let roots := counterRoots ++ roots ++ ["F"]
    let out := translated decls roots
    let same : Option (Except Eval.Val Eval.Val) → Bool
      | some (.ok v) => decide (v = .int expected)
      | _ => false
    out.length == roots.length &&
      same (Eval.runIn (Eval.program (Pointers.lower decls)) "F" [.int input]) &&
      same (IR.runIn (IR.functions (out.map (·.1))) ⟨"", "F"⟩ [.int input]) &&
      match Run.run (Run.program {} decls) 1000 "F" [(.int input, .num "int" true 64)] [] with
      | some (.ok [(.int n, _)], _) => n == expected
      | _ => false

/-- The proved path refuses `F`. -/
private def refused (more : String) (roots : List String) (body : String) : Bool :=
  match parseDecls (counter ++ more ++ "func F(x int) int {\n" ++ body ++ "\n}\n") with
  | .error _ => false
  | .ok decls => !(translated decls (counterRoots ++ roots ++ ["F"])).any (·.2.name == "F")

-- A local struct, `&C{…}` and a function that returns a new struct.
#guard check "" [] "var c C\nc.Add(x)\nreturn c.total" 3 3
#guard check "" [] "c := C{total: 1}\nc.Add(x)\nc.Add(x)\nreturn c.total*10 + c.calls" 3 72
#guard check "" [] "c := &C{}\nc.total = 5\ny := c.Add(x)\nreturn y*10 + c.Calls()" 3 81
#guard check "" [] "c := NewC(x)\nreturn c.Add(1)" 3 4
-- A second struct for the same pointer variable.
#guard check "" [] "c := NewC(x)\nc.Add(1)\nc = &C{total: 9}\nc.Add(1)\nc = NewC(c.Get())\nreturn c.total*10 + c.calls" 3 100
-- The copy of a struct is another struct.
#guard check "" [] "c := C{total: x}\nd := c\nc.Add(1)\nreturn c.total*10 + d.total" 3 43
#guard check "" [] "c := C{total: x}\nd := c\nd.Add(1)\ne := d\ne.Add(1)\nreturn c.total*100 + d.total*10 + e.total" 3 345
#guard check "func Make(n int) C { return C{total: n} }\n" ["Make"] "c := Make(x)\nc.Add(1)\nreturn c.total" 3 4
-- A struct parameter is a copy, so its caller does not see the change.
#guard check "func G(c C) int { return c.Add(1) }\n" ["G"] "c := C{total: x}\ny := G(c)\nreturn y*10 + c.total" 3 43
-- The result goes to a field of the changed struct, or to another variable.
#guard check "" [] "c := NewC(x)\nc.calls = c.Add(4)\nreturn c.total*10 + c.calls" 3 77
#guard check "" [] "c := NewC(x)\nx = c.Add(x)\nreturn x*10 + c.total" 3 66
#guard check "" [] "c := NewC(x)\na, b := c.Two(7)\nreturn a*100 + b*10 + c.calls" 3 371
-- Calls and assignments under a condition and in a switch.
#guard check "" [] "c := NewC(x)\nif c.total > 2 {\n c.Add(10)\n} else {\n c.Reset()\n}\nreturn c.total" 3 13
#guard check "" [] "c := NewC(x)\nswitch c.Get() {\ncase 3:\n c.Reset()\n}\nreturn c.total" 3 0
-- A method that calls others on its receiver, and one with early returns.
#guard check "func (c *C) Both(n int) {\n if n == 0 {\n  return\n }\n c.Reset()\n c.Add(n)\n}\n" ["C.Both"]
  "c := NewC(x)\nc.Both(0)\ny := c.total\nc.Both(5)\nreturn y*10 + c.total" 3 35

-- A second name for the pointer.
#guard refused "" [] "c := &C{}\nd := c\nd.Add(x)\nreturn c.total"
#guard refused "" [] "c := C{}\nd := &c\nd.Add(x)\nreturn c.total"
#guard refused "" [] "c := &C{}\nvar d *C = c\nd.Add(x)\nreturn c.total"
#guard refused "func (c *C) Self() *C { return c }\n" ["C.Self"] "c := &C{}\nd := c.Self()\nd.Add(x)\nreturn c.total"
#guard refused "func Keep(c *C) *C { return c }\n" ["Keep"] "c := &C{}\nd := Keep(c)\nd.Add(x)\nreturn c.total"
#guard refused "type Box struct { c *C }\n" [] "c := &C{}\nb := Box{c}\nc.Add(x)\nreturn b.c.total"
#guard refused "" [] "c := &C{}\nf := c.Add\nf(x)\nreturn c.total"
#guard refused "" [] "c := &C{}\nf := func() { c.Add(x) }\nf()\nreturn c.total"
#guard refused "" [] "c := &C{}\nd := *c\nc.Add(x)\nreturn d.total"
-- Pointers as values.
#guard refused "" [] "c := &C{}\nd := &C{}\nif c == d {\n return 1\n}\nreturn x"
#guard refused "" [] "var c *C\nreturn c.Add(x)"
#guard refused "" [] "c := &C{}\nc = nil\nreturn c.Add(x)"
-- A method that points its receiver at another struct does not change the caller's.
#guard refused "func (c *C) Swap() {\n c = &C{}\n c.Add(1)\n}\n" ["C.Swap"] "c := NewC(x)\nc.Swap()\nreturn c.total"
-- Go leaves the order of a field and a call that changes it open.
#guard refused "" [] "c := NewC(x)\nreturn c.total + c.Add(1)"
#guard refused "" [] "c := NewC(x)\nxs := []int{0, 0, 0, 0, 0}\nxs[c.total] = c.Add(1)\nreturn xs[3]"
#guard refused "" [] "c := NewC(x)\nc.total += c.Add(1)\nreturn c.total"
#guard refused "" [] "c := NewC(x)\nif c.Add(1) > 3 {\n return 1\n}\nreturn 0"
-- A variable that the function does not own, and a name with two variables.
#guard refused "var g C\n" [] "g.Add(x)\nreturn g.total"
#guard refused "" [] "cs := []C{C{}}\ncs[0].Add(x)\nreturn cs[0].total"
#guard refused "" [] "c := &C{}\nif x > 0 {\n c := &C{}\n c.Add(x)\n}\nreturn c.total"
-- The method of an embedded struct changes only that field.
#guard refused "type D struct {\n C\n n int\n}\n" [] "d := D{n: x}\nd.Add(1)\nreturn d.n"
-- An interface with a method of the same name.
#guard refused "type Adder interface { Add(n int) int }\nfunc G(a Adder) int { return a.Add(1) }\n" ["G"]
  "return G(&C{total: x})"
-- Two types with a method of one name.
#guard refused "type D struct { n int }\nfunc (d *D) Add(n int) int {\n d.n = n\n return n\n}\n" ["D.Add"]
  "c := NewC(x)\nreturn c.Add(1)"
