import tolean.Go.Syntax.Parser
import tolean.Go.Proof.Package

/-! Package-level constants on the proved path: the translation and the
interpreter agree, and the constants that the proved path leaves out make it
refuse the function that reads them. -/

open tolean.Go

private def parseDecls (consts body : String) : Except String (List Syntax.Decl) := do
  match Syntax.parse ("package k\n" ++ consts ++ "\nfunc F(x int) int {\n" ++ body ++ "\n}\n") with
  | .ok file => return file.decls
  | .error _ => throw "the constant test did not parse"

/-- `F` is translated, and both sides give `expected` for `input`. -/
private def check (consts body : String) (input expected : Int) : Bool :=
  match parseDecls consts body with
  | .error _ => false
  | .ok decls =>
    let translated := Pure.translateFuncs decls ["F"]
    let same : Option (Except Eval.Val Eval.Val) → Bool
      | some (.ok v) => v == .int expected
      | _ => false
    translated.length == 1 &&
      same (IR.runIn (IR.functions (translated.map (·.1))) ⟨"", "F"⟩ [.int input]) &&
      same (Eval.runIn (Eval.program decls) "F" [.int input])

/-- The name of the type of the constant `name`, if it has one. -/
private def constType (consts name : String) : Option String :=
  match parseDecls consts "return x" with
  | .error _ => some "parse error"
  | .ok decls =>
    match (Eval.program decls).consts.find? (·.1 == name) with
    | some (_, some (.ident _ t), _) => some t
    | some (_, _, _) => none
    | none => some "missing"

private def refused (consts body : String) : Bool :=
  match parseDecls consts body with
  | .error _ => false
  | .ok decls => (Pure.translateFuncs decls ["F"]).isEmpty

-- Untyped and typed integer constants, alone and in a group.
#guard check "const N = 7" "return x + N" 3 10
#guard check "const N int = -7" "return x * N" 3 (-21)
#guard check "const (\n  A = 2\n  B int64 = 5\n)" "var y int64 = B; return x + A" 1 3
-- A constant of type int64 does not fit an int.
#guard refused "const B int64 = 5" "return x + B"
-- An untyped constant is exact, so two of them make a constant expression.
#guard refused "const A = 2\nconst B = 3" "return A + B"
-- String and boolean constants.
#guard check "const S = \"ab\"\nconst T bool = true" "if T && S + \"c\" == \"abc\" { return 1 }; return 0" 0 1
-- A local hides a constant.
#guard check "const N = 7" "N := x; return N" 4 4
-- A constant divisor: zero is refused, and another one needs no test.
#guard check "const D = 3" "return x / D" 10 3
#guard refused "const D = 0" "return x / D"
-- A constant of a type of the package over int. NamedTypes.lean has more.
#guard check "type T int\nconst A T = 2" "return x + int(A)" 1 3
-- A constant of a type over another type of the package.
#guard check "type T int\ntype U T\nconst A U = 2" "return x + int(A)" 1 3
-- iota, and a spec without values that repeats the one before it.
#guard check "const (\n  A = iota\n  B\n  C\n)" "return x + C" 1 3
#guard check "const (\n  _ = iota\n  KB = 1 << (10 * iota)\n  MB\n)" "return x + MB" 0 1048576
#guard check "type Day int\nconst (\n  Sun Day = iota + 1\n  Mon\n)" "return x + int(Mon)" 0 2
-- Mon keeps the type Day, whether it repeats Sun's spec or is built from Sun
-- without a type of its own, as in Go. A comparison of typed constants is an
-- untyped boolean.
#guard constType "type Day int\nconst (\n  Sun Day = iota + 1\n  Mon\n)" "Mon" == some "Day"
#guard check "type Day int\nconst Sun Day = 1\nconst Mon = Sun + 1" "return x + int(Mon)" 0 2
#guard constType "type Day int\nconst Sun Day = 1\nconst Mon = Sun + 1" "Mon" == some "Day"
#guard constType "type Day int\nconst Sun Day = 1\nconst Mon = 1 + Sun << 1" "Mon" == some "Day"
#guard constType "type Day int\nconst Sun Day = 1\nconst Late = Sun > 0" "Late" == none
#guard constType "const A = 1\nconst B = A + 1" "B" == none
-- Typed operands of two types are a compile error in Go, even over the same
-- predeclared type, and so is a typed value for a constant of another type.
#guard refused "type D int\ntype W int\nconst A D = 1\nconst B W = 2\nconst C = A + B" "return x + int(C)"
#guard refused "type D int\ntype W int\nconst A D = 1\nconst B W = 2\nconst C = A < B" "if C { return 1 }; return x"
#guard refused "type D int\nconst A D = 1\nconst B int = A" "return x + B"
-- A typed constant must fit its type at every step, as `go build` checks:
-- A * 4 leaves int64 although A * 4 / 8 would fit. Untyped steps are exact.
#guard refused "type Day int\nconst A Day = 1 << 62\nconst B = A * 4 / 8" "return x + int(B)"
#guard refused "type Day int\nconst A Day = 1 << 62\nconst B int = A * 4 / 8" "return x + B"
#guard refused "const A int64 = 1 << 62\nconst B = A * 4 >> 3" "var y int64 = B; return x + int(y)"
#guard check "const A int64 = 1 << 62\nconst B = A >> 3 * 4" "var y int64 = B; return x + int(y)" 0 2305843009213693952
#guard check "const A = 1 << 62\nconst B int = A * 4 / 8" "return x + B" 0 2305843009213693952
#guard refused "const A int64 = 1 << 63" "var y int64 = A; return x + int(y)"
-- The untyped operand of a mixed operation becomes the typed operand's type,
-- so it must fit that type too, also in a comparison.
#guard refused "type Day int\nconst A Day = 1\nconst C = A / (1 << 70)" "return x + int(C)"
#guard refused "type Day int\nconst A Day = 1\nconst C = A % (1 << 70)" "return x + int(C)"
#guard refused "type Day int\nconst A Day = 1\nconst C = A < 1 << 70" "if C { return 1 }; return x"
#guard refused "const A int64 = 1\nconst C = A == 1 << 63" "if C { return 1 }; return x"
#guard check "const A int64 = 1\nconst C = A == 1 << 62" "if C { return 1 }; return x" 5 5
#guard check "const (\n  A, B = iota, -iota\n  C, D\n)" "return x * C + D" 10 9
-- A constant from other constants and operators, exact before it is used.
#guard check "const A = 2\nconst B = A" "return x + B" 1 3
#guard check "const A = 3\nconst B = (A*7 - 1) / 4 % 3" "return x + B" 0 2
#guard check "const Big = 1 << 70\nconst Small = Big >> 68" "return x + Small" 0 4
#guard check "const S = \"a\" + \"b\"\nconst T = S == \"ab\" && !false" "if T { return x + len(S) }; return 0" 1 3
#guard check "const A = -7\nconst B = A / 2\nconst C = A % 2" "return x * B + C" 10 (-31)
-- Forms that leave the subset: a constant from a later one, a zero divisor,
-- a negative shift, a float, and one too large for int64.
#guard refused "const B = A + 1\nconst A = 2" "return x + B"
#guard refused "const A = 0\nconst B = 1 / A" "return x + B"
#guard refused "const A = 1 >> -1" "return x + A"
-- `>>` rounds down, as Go's arithmetic shift does, so -7 >> 1 is -4.
#guard check "const A = -7 >> 1" "return x + A" 0 (-4)
-- A shift count above 512 is refused, even when a later shift would bring the
-- value back into int64.
#guard refused "const A = 1 << 600 >> 598" "return x + A"
#guard refused "const A = 3.5\nconst B = A * 2" "return x + B"
#guard refused "const Big = 9223372036854775808" "return x + Big"
#guard refused "const Big = 1 << 63" "return x + Big"
-- An untyped constant that does not fit int64 is fine while nothing uses it,
-- as in Go.
#guard check "const Big = 1 << 63\nconst A = 2" "return x + A" 1 3
#guard check "const Big = 1 << 70\nconst A = 2" "return x + A" 1 3
-- The string translation still writes `def Big : Int` with its exact value,
-- which no function reads: the golden of the `constexpr` corpus package.
-- A package that declares `iota` itself.
#guard refused "var iota = 3\nconst A = iota" "return x + A"
-- An exported package-level `var` stays on the string path.
#guard refused "var V = 2" "return x + V"

/-! Package-level variables that nothing changes. -/

#guard check "var n = 7" "return x + n" 3 10
#guard check "var n int" "return x + n" 3 3
#guard check "var (\n  s string\n  b = true\n)" "if b && s == \"\" { return 1 }; return 0" 0 1
-- An untyped integer variable is an int, so it may meet another int.
#guard check "var n = 2\nconst M = 3" "return n * M + x" 1 7
-- A variable that some function assigns, increments or takes the address of.
#guard refused "var n = 7\nfunc G() { n = 8 }" "return x + n"
#guard refused "var n = 7\nfunc G() { n++ }" "return x + n"
#guard refused "var n = 7\nfunc G() *int { return &n }" "return x + n"
#guard refused "var n = 7\nfunc G() { f := func() { n += 1 }; f() }" "return x + n"
-- An exported variable, which another package can assign.
#guard refused "var N = 7" "return x + N"
-- A variable whose initial value is a constant expression.
#guard check "const A = 2\nvar n int = A * 3" "return x + n" 1 7
#guard check "const S = \"ab\"\nvar s = S + \"c\"" "return x + len(s)" 1 4
-- Without a type, an integer variable from a constant expression may take a
-- typed constant's type, so it stays refused.
#guard refused "const A = 2\nvar n = A * 3" "return x + n"
-- A variable whose initial value is no constant expression.
#guard refused "var n = len(\"ab\")" "return x + n"
