import tolean.Go.Syntax.Parser
import tolean.Go.Proof.Package

/-! Package-level variables that the package changes, on the proved path. A
function that uses one takes the variables as its first parameters, and one
that assigns one also returns them, after its own results. -/

open tolean.Go

private def parseDecls (src : String) : Except String (List Syntax.Decl) := do
  match Syntax.parse ("package k\n" ++ src) with
  | .ok file => return file.decls
  | .error _ => throw "the state test did not parse"

/-- Every function of `order` is translated, and both sides give `expected`
for a call of `f` with `args`. -/
private def check (src : String) (order : List String) (f : String) (args : List Eval.Val)
    (expected : Eval.Val) : Bool :=
  match parseDecls src with
  | .error _ => false
  | .ok decls =>
    let translated := Pure.translateFuncs decls order
    let same : Option (Except Eval.Val Eval.Val) → Bool
      | some (.ok v) => v == expected
      | _ => false
    translated.length == order.length &&
      same (IR.runIn (IR.functions (translated.map (·.1))) ⟨"", f⟩ args) &&
      same (Eval.runIn (Eval.program decls) f args)

/-- `f` is left out of the translation of `order`. -/
private def refused (src : String) (order : List String) (f : String) : Bool :=
  match parseDecls src with
  | .error _ => false
  | .ok decls => !(Pure.translateFuncs decls order).any (·.2.name == f)

/-- The message with which `translateFunc` refuses `f` after the functions
of `before`, if it does. -/
private def message (src : String) (before : List String) (f : String) : Option String :=
  match parseDecls src with
  | .error _ => none
  | .ok decls =>
    match Pure.findFunc decls f with
    | none => none
    | some d =>
      let known := (Pure.translateFuncs decls before).map (·.2)
      match Pure.translateFunc ⟨Eval.program decls, known⟩ d with
      | .error e => some e
      | .ok _ => none

-- A reader takes the variable as its first parameter.
#guard check "var n = 7\nfunc G() { n = 8 }\nfunc F(x int) int { return x + n }"
  ["G", "F"] "F" [.int 5, .int 3] (.int 8)
-- A writer with no results returns the new values.
#guard check "var n = 7\nfunc G() { n = 8 }" ["G"] "G" [.int 1] (.int 8)
#guard check "var n = 7\nfunc G() { n++ }" ["G"] "G" [.int 1] (.int 2)
-- A writer with results returns them, then the variables.
#guard check "var n int\nfunc Bump(d int) int {\n  n = n + d\n  return n\n}"
  ["Bump"] "Bump" [.int 4, .int 3] (.pair (.int 7) (.int 7))
-- Two variables, a string and a bool.
#guard check "var s string\nvar b = true\nfunc G(t string) {\n  if b { s = s + t }\n  b = !b\n}"
  ["G"] "G" [.str "a", .bool true, .str "x"] (.pair (.str "ax") (.bool false))
-- A reader calls another reader.
#guard check "var n = 7\nfunc G() { n = 8 }\nfunc R(x int) int { return x + n }\nfunc F(x int) int { return R(x) * 2 }"
  ["G", "R", "F"] "F" [.int 5, .int 1] (.int 12)

-- A writer called inside an expression is refused.
#guard message "var n = 7\nfunc G() int { n = 8; return 1 }\nfunc F(x int) int { return x + G() }" ["G"] "F" ==
  some "4:32: 'G' assigns a package-level variable, so a call of it cannot stand in an expression"
-- So is a writer called as a statement, until the translation threads it.
#guard refused "var n = 7\nfunc G() { n = 8 }\nfunc F(x int) int { G(); return x }" ["G", "F"] "F"
-- A function that declares the name of a variable it uses is refused.
#guard refused "var n = 7\nfunc G() { n = 8 }\nfunc F(n int) int { return n }" ["G", "F"] "F"
#guard refused "var n = 7\nfunc G() { n = 8 }\nfunc F(x int) int { n := x; return n }" ["G", "F"] "F"
-- When a writer is left out, so is every function that uses the variables.
#guard refused "var n = 7\nfunc G() { n = 8 }\nfunc F(x int) int { return x + n }" ["F"] "F"
-- A variable whose address is taken is not modelled.
#guard refused "var n = 7\nfunc G() *int { return &n }\nfunc F(x int) int { return x + n }" ["G", "F"] "F"
-- A method may read the variables, but a call of such a method is refused
-- for now.
#guard check "type P struct{ X int }\nvar n = 7\nfunc G() { n = 8 }\nfunc (p P) M() int { return p.X + n }"
  ["G", "P.M"] "P.M" [.int 5, .strct [("X", .int 1)]] (.int 6)
#guard refused "type P struct{ X int }\nvar n = 7\nfunc G() { n = 8 }\nfunc (p P) M() int { return p.X + n }\nfunc F(x int) int { return P{x}.M() }"
  ["G", "P.M", "F"] "F"
