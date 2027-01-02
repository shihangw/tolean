import tolean.Go.Syntax.Parser
import tolean.Go.Proof.Package
import tolean.Go.Translate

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
  some "4:1: 'F' calls 'G', which assigns a package-level variable, inside an expression; such a call must stand alone as a statement, after = or :=, or after return"
#guard refused "var n = 7\nfunc G(a int) int { n = a; return 1 }\nfunc F(x int) int { y := G(G(x)); return y }" ["G", "F"] "F"
#guard refused "var n = 7\nfunc G() int { n = 8; return 1 }\nfunc F(x int) int { if G() > 0 { return 1 }; return x }" ["G", "F"] "F"
#guard refused "var n = 7\nfunc G() int { n = 8; return 1 }\nfunc F(x int) int { x += G(); return x }" ["G", "F"] "F"

/-! A call of a function that assigns state, standing alone. The caller
assigns state too, so it returns the variables after its results. -/

-- As a statement.
#guard check "var n = 7\nfunc G() { n++ }\nfunc F(x int) int { G(); G(); return x + n }"
  ["G", "F"] "F" [.int 1, .int 10] (.pair (.int 13) (.int 3))
-- After :=, twice in one block, and in a loop.
#guard check "var n int\nfunc G(d int) int { n = n + d; return n * 10 }\nfunc F(x int) int {\n  a := G(x)\n  b := G(1)\n  for i := 0; i < 2; i++ {\n    c := G(i)\n    a = a + c\n  }\n  return a + b\n}"
  ["G", "F"] "F" [.int 0, .int 2] (.pair (.int 120) (.int 4))
-- After =, with two results.
#guard check "var n = 1\nfunc G() (int, bool) { n = n * 2; return n, true }\nfunc F(x int) int {\n  var a int\n  var ok bool\n  a, ok = G()\n  if ok { return a + x }\n  return 0\n}"
  ["G", "F"] "F" [.int 1, .int 5] (.pair (.int 7) (.int 2))
-- After return, and in a branch.
#guard check "var s string\nfunc G(t string) string { s = s + t; return s }\nfunc F(b bool) string {\n  if b { return G(\"x\") }\n  G(\"y\")\n  return G(\"z\")\n}"
  ["G", "F"] "F" [.str "a", .bool false] (.pair (.str "ayz") (.str "ayz"))
-- The arguments read the state before the call.
#guard check "var n = 3\nfunc G(d int) int { n = n + d; return n }\nfunc F() int { return G(n) }"
  ["G", "F"] "F" [.int 3] (.pair (.int 6) (.int 6))
-- In a range loop over a slice.
#guard check "var n int\nfunc G(d int) int { n = n + d; return n }\nfunc F(xs []int) int {\n  s := 0\n  for _, x := range xs {\n    y := G(x)\n    s = s + y\n  }\n  return s\n}"
  ["G", "F"] "F" [.int 0, .slice [.int 1, .int 2, .int 3]] (.pair (.int 10) (.int 6))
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

/-! Every function that assigns a variable must be on the proved path when a
reached function uses one, or the package is refused. -/

private def pkgMessage (src : String) (roots : List String) : Option String :=
  match Translate.translate [("k.go", "package k\n" ++ src)] ⟨roots, [], []⟩ "K" with
  | .ok _ => none
  | .error e => some e

-- A writer that the roots do not reach.
#guard pkgMessage "var n int\nfunc G(x int) { n = n + x }\nfunc F(x int) int { return x + n }" ["F"] ==
  some "k.go:4:1: 'F' uses a package-level variable that 'G' assigns, and every function that assigns one must be on the proved path, but it is not reached from the roots; add --root G"
-- With it, both are translated.
#guard (pkgMessage "var n int\nfunc G(x int) { n = n + x }\nfunc F(x int) int { return x + n }" ["F", "G"]).isNone
-- A writer that the proved path refuses.
#guard (pkgMessage "var n int\nfunc G(x int) { n = n + x; if G2() > 0 { n = 0 } }\nfunc G2() int { n = 1; return 1 }\nfunc F(x int) int { return x + n }" ["F", "G"]).any
  (·.startsWith "k.go:5:1: 'F' uses a package-level variable that 'G' assigns, and every function that assigns one must be on the proved path, but the proved path refuses it: ")

/-! A field may not have a name that Lean declares for every structure. -/

#guard pkgMessage "type S struct{ mk int }\nfunc F(x int) int { return S{mk: x}.mk }" ["F"] ==
  some "k.go:2:19: a field cannot have the name 'mk', which Lean declares for every structure; choose another name"

/-! Nor may a method of a struct type, or an interface method: the output writes
`T.M`, and a field of a structure for each interface method. A method of any
other type may. -/

private def methodRefusal (line col : Nat) (name : String) : String :=
  s!"k.go:{line}:{col}: a method of a struct type cannot have the name '{name}', which Lean declares for every structure; choose another name"

-- A value receiver.
#guard pkgMessage "type S struct{ x int }\nfunc (s S) mk() int { return s.x }\nfunc F(x int) int { return S{x}.mk() }" ["F"] ==
  some (methodRefusal 3 1 "mk")
-- A pointer receiver that the proved path writes in the owner form, and one
-- that only the string translation reads.
#guard pkgMessage "type S struct{ x int }\nfunc (s *S) casesOn() int { s.x++; return s.x }\nfunc F(x int) int { s := &S{x: x}; return s.casesOn() }" ["F"] ==
  some (methodRefusal 3 1 "casesOn")
#guard pkgMessage "type S struct{ x int }\nfunc (s *S) rec() int { return s.x }\nfunc F(x int) int { s := &S{x: x}; p := s; return p.rec() }" ["F"] ==
  some (methodRefusal 3 1 "rec")
#guard (pkgMessage "type N int\nfunc (n N) mk() int { return int(n) }" ["N.mk"]).isNone
#guard pkgMessage "type I interface{ mk() int }\nfunc F(i I) int { return i.mk() }" ["F"] ==
  some "k.go:2:8: an interface method cannot have the name 'mk', which Lean declares for every structure; choose another name"
