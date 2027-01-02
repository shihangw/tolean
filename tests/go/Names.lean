import tolean.Go.Certify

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

/-! `Eval.lastPart` and `Eval.importName` give the last part of an import path.
A certificate reduces them in the kernel, which cannot reduce `String.splitOn`.
They give what `splitOn` gives. -/

private def lastBySplit (path : String) : String := (path.splitOn "/").getLast?.getD path

/-- Every string of `n` of the characters `a`, `b`, `/` and `"`. -/
private def strings : Nat → List String
  | 0 => [""]
  | n + 1 => (strings n).flatMap fun s => ['a', 'b', '/', '"'].map s.push

#guard (List.range 7).all fun n => (strings n).all fun s =>
  Eval.lastPart s == lastBySplit s &&
    Eval.importName s == String.ofList ((lastBySplit s).toList.filter (· != '"'))

example : Eval.importName "\"fmt\"" = "fmt" := by decide +kernel
example : Eval.importName "\"math/bits\"" = "bits" := by decide +kernel
example : Eval.importName "\"example.com/a/errors\"" = "errors" := by decide +kernel
example : Eval.importName "\"errors/\"" = "" := by decide +kernel
example : Eval.lastPart "errors/" = "" := by decide +kernel
example : Eval.lastPart "" = "" := by decide +kernel

/-! The certificate of a large package raises `maxRecDepth`, which Lean needs to
elaborate its list of declarations. A small certificate is as before. -/

private def depth (functions : Nat) : Option String :=
  let src := String.join <| (List.range functions).map fun i => s!"\nfunc F{i}(a int) int \{ return a }"
  match tolean.Go.Certify.certify [("k.go", "package k\n" ++ src)] ⟨["F0"], [], []⟩ "K" "K" "KCert" with
  | .ok c => some <| ((c.text.splitOn "set_option maxRecDepth ")[1]?.map fun rest =>
      (rest.takeWhile Char.isDigit).toString).getD "default"
  | .error _ => none

#guard depth 1 == some "default"
#guard depth 64 == some "20000"
#guard tolean.Go.Certify.recDepth true 6000 == some 100000
#guard tolean.Go.Certify.recDepth false 10 == some 20000

-- A struct with no method has no such place, so its fields stay as they were.
#guard writes (output "type S struct{ Sum int }\nfunc F() int { s := S{}; return s.Sum }" ["F"])
  "\n  Sum : Int := 0"

/-! A method is in the namespace of its struct too. One named like a type or a
value of Lean, or like a declaration of the package, is `protected`, and so is
not read in place of it there. -/

private def methods : String := output
  "type S struct{ x int }\nfunc h() int { return 1 }\nfunc (s S) Int() int { return s.x }\nfunc (s S) h() int { return 2 }\nfunc (s S) get() int { return s.Int() + s.h() + h() }\nfunc F() int { return S{x: 2}.get() }" ["F"]

#guard writes methods "protected def S.Int (s : S) : Int :="
#guard writes methods "protected def S.h (s : S) : Int :="
#guard writes methods "\ndef S.get (s : S) : Int :="

-- A method of an interface is a field of its structure, which hides a type in
-- the lines after it.
#guard writes (output "import \"context\"\ntype I interface {\n  Int(ctx context.Context, n int) (int, error)\n}\nfunc F(ctx context.Context, i I, a int) (int, error) {\n  x, err := i.Int(ctx, a)\n  return x, err\n}" ["F"])
  "Int : Go.Context → _root_.Int → StateM State (_root_.Int × Go.error)"
