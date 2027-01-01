import tolean.Go.Translate

/-! Names of the source that a name of the output would capture. The output
writes the name that it means from the root. -/

open tolean.Go

private def output (src : String) (roots : List String) : String :=
  match Translate.translate [("k.go", "package k\n" ++ src)] ⟨roots, [], []⟩ "K" with
  | .ok out => out
  | .error e => e

private def writes (out text : String) : Bool := (out.splitOn text).length > 1

/-! A field named like a type or a value of Lean hides it in the rest of the
structure. It is `protected`, so that a method does not read it as the type. -/

private def fields : String := output
  "type S struct {\n  false bool\n  Int int\n  on bool\n  x int\n}\nfunc (s S) get() int { return s.x + s.Int }\nfunc F() int { return S{false: true}.get() }" ["F"]

#guard writes fields "protected Int : Int := 0"
#guard writes fields "protected false : Bool := _root_.Bool.false"
#guard writes fields "on : Bool := _root_.Bool.false"
#guard writes fields "x : _root_.Int := 0"

/-! A receiver, a parameter or a local named like a type of the package hides
that type, on both paths of the translator. -/

-- The proved path writes the names of a function with such a local from the root.
#guard writes (output "type t struct{ x int }\nfunc (t t) get() t { return t }" ["t.get"])
  "def t.get (t : _root_.K.t) : _root_.K.t"
-- So does the owner form of a pointer receiver.
#guard writes (output "type t struct{ x int }\nfunc (t *t) inc() { t.x++ }" ["t.inc"])
  "def t.inc (t : _root_.K.t) : _root_.K.t"
-- The string translation does it for a type.
#guard writes (output "type t struct{ x int }\nfunc F(a int) int {\n  t := t{x: a}\n  for a < 10 { a++ }\n  return t.x + a\n}" ["F"])
  "({ x := a } : _root_.K.t)"

/-! A parameter or a local named like its function would capture the call of a
loop helper, such as `sum.loop1`. The recursive calls keep the short name, which
Lean reads as the helper itself. -/

private def nested : String := output
  "func sum(sum []int) int {\n  n := 0\n  for _, x := range sum {\n    for _, y := range sum {\n      n += x * y\n    }\n  }\n  return n\n}" ["sum"]

#guard writes nested "match (← _root_.K.sum.loop2 x 0 sum n) with"
#guard writes nested "match (← _root_.K.sum.loop1 sum 0 sum n) with"
#guard writes nested "    sum.loop1 sum (i + 1) «rest» n"
