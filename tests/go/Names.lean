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
