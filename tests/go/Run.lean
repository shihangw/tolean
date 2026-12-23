import tolean.Go.Spec.Run
import tolean.Go.Syntax.Parser

/-! The store interpreter gives the result of Go on every function of
`storerun/programs.go`. `storerun/expected.txt` has the results, and
`storerun/storerun_test.go` checks that file against Go. -/
open tolean.Go

private def source : String := include_str "storerun/programs.go"
private def expected : String := include_str "storerun/expected.txt"

/-- The result of a function, or the kind of its panic. -/
private def outcome (decls : List Syntax.Decl) (impl : Run.Impl) (name : String) : String :=
  match Run.run (Run.program impl decls) 1000 name [] with
  | some (.ok [(.int i, _)], _) => toString i
  | some (.error e, _) => ((reprStr e).splitOn ".").getLast!
  | _ => "stuck"

/-- The functions whose result differs from the expected one. -/
private def differences (impl : Run.Impl) : List String :=
  match Syntax.parse source with
  | .error _ => ["programs.go does not parse"]
  | .ok file => (expected.splitOn "\n").filterMap fun line =>
    match line.splitOn " " with
    | [name, want] =>
      let got := outcome file.decls impl name
      if got == want then none else some s!"{name}: {got}, but Go gives {want}"
    | _ => none

#guard (expected.splitOn "\n").length > 40

/-- info: [] -/
#guard_msgs in #eval differences {}

-- No result depends on the capacity that `append` picks.
/-- info: [] -/
#guard_msgs in #eval differences { spare := fun m => m.length % 4 }

/-- The result of the function `F` of a source text. -/
private def resultOf (impl : Run.Impl) (body : String) : String :=
  match Syntax.parse ("package k\nfunc F() int { " ++ body ++ " }") with
  | .ok file => outcome file.decls impl "F"
  | .error _ => "no parse"

-- `int` has 32 or 64 bits, and `int64` has 64.
private def overflow : String := "x := 1 << 31 - 1; x++; if x < 0 { return 1 }; return 0"
#guard resultOf { width := 32 } overflow == "1"
#guard resultOf { width := 64 } overflow == "0"
#guard resultOf { width := 32 }
  "var x int64 = 1 << 31 - 1; x++; if x < 0 { return 1 }; return 0" == "0"

-- Pointers to two variables of size zero may or may not be equal.
#guard resultOf {} "p, q := new(struct{}), new(struct{}); if p == q { return 1 }; return 0" ==
  "stuck"

/-- The result of the function `F` of a package with these declarations. -/
private def packageResult (decls : String) : String :=
  match Syntax.parse ("package k\n" ++ decls) with
  | .ok file => outcome file.decls {} "F"
  | .error _ => "no parse"

-- A panic while the package starts ends the run.
#guard packageResult "var z int\nvar x = 1 / z\nfunc F() int { return 0 }" == "divideByZero"

-- `t{}.b()` refers to a method. The interpreter does not find the type of the
-- receiver before the run, so it gives no answer when the order depends on it.
#guard packageResult ("type t struct{}\nvar n int\nvar a = t{}.b()\nvar c = 2\n" ++
  "func (t) b() int { return c }\nfunc F() int { return a }") == "stuck"
#guard packageResult ("type t struct{}\nvar c = 2\nvar a = t{}.b()\n" ++
  "func (t) b() int { return c }\nfunc F() int { return a }") == "2"

-- A type that a function declares hides a package variable. The order of the
-- variables depends on that, so there is no answer.
#guard packageResult ("var t int\nfunc note(v int) int { t = t*10 + v; return v }\n" ++
  "var a = f()\nvar b = note(2)\n" ++
  "func f() int { if false { type b int; var x b; _ = x }; return note(1) }\n" ++
  "func F() int { return t }") == "stuck"

-- A declared `iota` hides the predeclared one, from the next spec on.
#guard packageResult "const iota = 10\nfunc F() int { const x = iota; return x }" == "10"
#guard packageResult ("func F() int {\nconst (\na = iota\niota = 99\nb = iota\n)\n" ++
  "return a*1000 + b }") == "99"

-- Two errors that are not `nil` have an identity that the model leaves out.
#guard packageResult ("import \"errors\"\nfunc F() int { a, b := errors.New(\"x\"), " ++
  "errors.New(\"x\"); if a == b { return 1 }; return 0 }") == "stuck"

-- `errors.New` has its meaning only from the package `errors`, and a variable
-- hides that package.
#guard packageResult ("import \"example.com/errors\"\n" ++
  "func F() int { if errors.New(\"x\") != nil { return 1 }; return 0 }") == "stuck"
#guard packageResult ("import \"errors\"\ntype t struct{}\nfunc (t) New(s string) error { return nil }\n" ++
  "func F() int { a := errors.New(\"x\"); errors := t{}; b := errors.New(\"x\")\n" ++
  "if a != nil && b == nil { return 1 }; return 0 }") == "1"
