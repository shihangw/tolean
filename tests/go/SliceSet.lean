import tolean.Go.Syntax.Parser
import tolean.Go.Proof.Package

/-! `xs[i] = e` on a slice that the function owns. The translation
and the interpreter agree, and an index out of range panics. -/
open tolean.Go

private def parseDecls (src : String) : Except String (List Syntax.Decl) := do
  match Syntax.parse ("package k\n" ++ src) with
  | .ok file => return file.decls
  | .error _ => throw "the slice test did not parse"

/-- Four orders for the operands of an expression: from left to right, the
later operand first, and two that depend on where an operand stands. -/
private def orders : List (Syntax.Expr → Bool) :=
  [fun _ => false, fun _ => true, fun e => e.span.start.col % 2 == 0, fun e => e.span.start.col % 3 == 0]

/-- Both evaluators give `expected` for `F(inputs)`, in each of `orders`. -/
private def agreeInputs (src : String) (roots : List String) (inputs : List Eval.Val)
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
      same (IR.runIn (IR.functions (translated.map (·.1))) ⟨"", "F"⟩ inputs) &&
      orders.all fun late => same (Eval.runIn ((Eval.program decls).ordered late) "F" inputs)

private def agree (src : String) (roots : List String) (input : Int)
    (expected : Except Eval.Val Eval.Val) : Bool :=
  agreeInputs src roots [.int input] expected

private def fn (body : String) : String := "func F(x int) int {\n" ++ body ++ "\n}\n"

private def check (body : String) (input expected : Int) : Bool :=
  agree (fn body) ["F"] input (.ok (.int expected))

private def panics (body : String) (input : Int) (kind : tolean.Go.Panic) : Bool :=
  agree (fn body) ["F"] input (.error (.panic kind))

/-- `F` is on the proved path, and it gives the same outcome as the
interpreter for each of some inputs, in each of `orders`. -/
private def acceptedIn (roots : List String) (src : String) : Bool :=
  match parseDecls src with
  | .error _ => false
  | .ok decls =>
    let translated := Pure.translateFuncs decls roots
    translated.length == roots.length &&
      [-1, 0, 1, 3, 13, 677].all fun input => orders.all fun late =>
        match IR.runIn (IR.functions (translated.map (·.1))) ⟨"", "F"⟩ [.int input],
            Eval.runIn ((Eval.program decls).ordered late) "F" [.int input] with
        | some (.ok a), some (.ok b) | some (.error a), some (.error b) => decide (a = b)
        | _, _ => false

private def accepted : String → Bool := acceptedIn ["F"]

private def refused (src : String) : Bool :=
  match parseDecls src with
  | .error _ => false
  | .ok decls => (Pure.translateFuncs decls ["F"]).isEmpty

-- An element changes; the others stay.
#guard check "xs := []int{1, 2, 3}; xs[1] = x; return xs[0] + xs[1] + xs[2]" 10 14
#guard check "xs := []int{}; xs = append(xs, 1, 2); xs[1] = x; return xs[0] * 10 + xs[1]" 4 14
#guard check "var ss []string; ss = append(ss, \"a\"); ss[0] = \"abc\"; return len(ss[0])" 0 3
-- In loops whose bound does not read the slice.
#guard check "xs := []int{0, 0, 0}; for i := 0; i < 3; i++ { xs[i] = i * x }; return xs[1] + xs[2]" 5 15
#guard check "ys := []int{1, 2, 3}; xs := []int{0, 0, 0}; i := 0; for _, v := range ys { xs[i] = v * x; i++ }; return xs[0] + xs[1] + xs[2]" 2 12
-- The index and the value are evaluated first, then the index is tested.
#guard panics "xs := []int{1}; xs[x] = 5; return 0" 3 .indexOutOfRange
#guard panics "xs := []int{1}; xs[x] = 5; return 0" (-1) .indexOutOfRange
-- The index and the value are two operands, and Go does not say which comes
-- first. When both can panic in one way only, the order does not matter.
#guard panics "xs := []int{1}; ys := []int{1, 2}; xs[ys[13]] = ys[x]; return 0" (-776) .indexOutOfRange
#guard panics "xs := []int{1}; ys := []int{1, 2}; xs[ys[13]] = ys[x]; return 0" 677 .indexOutOfRange
#guard panics "xs := []int{1}; ys := []int{1, 2}; xs[ys[13]] = ys[x]; return 0" 0 .indexOutOfRange
#guard panics "xs := []int{1}; ys := []int{1, 2}; xs[ys[x]] = ys[13]; return 0" 0 .indexOutOfRange
#guard panics "xs := []int{1}; ys := []string{}; xs[len(ys[13])] = xs[x]; return 0" 677 .indexOutOfRange
#guard panics "xs := []int{1}; ys := []string{}; xs[len(ys[13])] = len(ys[3]); return 0" 0 .indexOutOfRange
#guard panics "xs := []int{1}; ys := []int{1}; zs := []string{}; xs[ys[13]+0] = len(zs[x]); return 0" 677 .indexOutOfRange
#guard panics "xs := []int{1}; ys := []int{1}; zs := []string{}; xs[-ys[13]] = len(zs[x]); return 0" 677 .indexOutOfRange
#guard panics "xs := []int{1}; ys := []int{1}; zs := []string{}; xs[len(zs)+ys[13]] = len(zs[x]); return 0" 677 .indexOutOfRange
#guard panics "xs := []int{1}; ys := []int{1}; zs := []string{}; xs[ys[len(zs[13])]] = ys[x]; return 0" 677 .indexOutOfRange
-- `&&`, `||` and their negation.
#guard panics "xs := []bool{false}; ys := []int{1}; xs[ys[13]+0] = ys[x] == 0 && x == 0; return 0" 677 .indexOutOfRange
#guard panics "xs := []bool{false}; ys := []int{1}; xs[-ys[13]] = !(ys[x] == 0 || x == 0); return 0" 677 .indexOutOfRange
#guard panics "xs := []bool{false}; ys := []int{1}; xs[ys[13]+0] = ys[x] == 0; return 0" 677 .indexOutOfRange
-- An index and a slice bound panic in different ways.
#guard refused (fn "xs := []int{1}; ys := []int{1}; zs := []string{}; xs[len(zs[13])] = ys[x:][0]; return 0")
#guard refused (fn "xs := []int{1}; ys := []int{1}; xs[ys[13]+0] = ys[x:][0]; return 0")
#guard refused (fn "xs := []int{1}; ys := []int{1}; xs[ys[13]+0] = ys[x:][0]; return 0")
#guard refused (fn "xs := []int{1}; ys := []int{1}; zs := []string{}; xs[len(zs[13])+ys[13]] = ys[x:][0]; return 0")
-- The operands of a struct comparison.
private def compared (body : String) : String :=
  "type P struct { V int }\ntype E struct { N int; B bool }\nfunc F(x int) int {\nps := []P{P{0}}; ys := []int{1}; zs := []string{}; " ++ body ++ "\n}\n"
#guard accepted (compared "xs := []bool{false}; xs[E{B: ps[13] == ps[0]}.N] = ys[x] == 0 && x == 0; return 0")
#guard refused (compared "xs := []int{1}; xs[E{B: ps[13] == ps[0]}.N] = ys[x:][0]; return 0")
#guard accepted (compared "xs := []int{1}; xs[E{B: ps[13] == ps[0]}.N+len(zs[14])] = ys[x]; return 0")
#guard agree (compared "xs := []int{1}; xs[E{B: ps[13] == ps[0]}.N] = ys[x]; return 0") ["F"] 677 (.error (.panic .indexOutOfRange))
-- The same rule in a plain statement.
#guard accepted (compared "return E{B: ps[13] == ps[0]}.N + len(zs[x])")
#guard accepted (compared "v := (ps[13] == ps[0]) == E{B: ps[x] == ps[0]}.B; if v { return 1 }; return 0")
#guard agree (compared "return E{B: P{ys[13]} == P{0}}.N + len(zs[x])") ["F"] 677 (.error (.panic .indexOutOfRange))
-- String operations.
private def text (body : String) : String :=
  "type S struct { A string; B string }\nfunc Two(a string, b string) int { return len(a) + len(b) }\nfunc G(a int, b string) int { return a + len(b) }\nfunc F(x int) int {\nss := []string{\"a\"}; ys := []int{1}; " ++ body ++ "\n}\n"
#guard accepted (text "v := (ys[13] == 0) == (ss[x] < ss[0]); if v { return 1 }; return 0")
#guard accepted (text "v := (ys[13] == 0) == (ss[x] == ss[0]); if v { return 1 }; return 0")
#guard accepted (text "if ss[13] < \"a\"+ss[x] { return 1 }; return 0")
#guard accepted (text "ss = append(ss, ss[13], \"a\"+ss[x]); return len(ss)")
private def acceptedCall (body : String) : Bool := acceptedIn ["Two", "G", "F"] (text body)
#guard acceptedCall "return Two(ss[13], \"a\"+ss[x])"
#guard acceptedCall "return G(ys[13], \"a\"+ss[x])"
-- A literal as an argument, also in `append`.
#guard acceptedIn ["G", "F"] "type P struct { V int }\nfunc G(a int, p P) int { return a + p.V }\nfunc F(x int) int {\nys := []int{1}; return G(ys[13], P{ys[x]})\n}\n"
#guard accepted "type P struct { V int }\nfunc F(x int) int {\nps := []P{P{0}}; ys := []int{1}; ps = append(ps, ps[13], P{ys[x]}); return len(ps)\n}\n"
-- The values that `append` adds.
#guard accepted (fn "xs := []int{1}; ys := []int{1}; xs = append(xs, ys[13], ys[x]+1); return len(xs)")
#guard accepted (fn "xs := []int{1}; ys := []int{1}; xs = append(xs, ys[13], int(ys[x])); return len(xs)")
#guard panics "xs := []int{1}; ys := []int{1}; xs = append(xs, ys[13]+1, ys[x]); return len(xs)" 677 .indexOutOfRange
#guard panics "xs := []int{1}; ys := []int{1}; xs = append(xs, ys[13], ys[x+1]); return len(xs)" 676 .indexOutOfRange
#guard panics "ys := []int{1}; xs := []int{ys[13], ys[x]+1}; return len(xs)" 677 .indexOutOfRange
#guard refused (fn "vs := []string{\"xyz\"}; return len(vs[:][int64((\"a\"+vs[x])[0])-97])")
#guard refused (fn "vs := []string{\"xyz\"}; return len(vs[:][int64((\"a\"+vs[x])[0])-97])")
#guard refused (text "if (ys[x:][0] == 0) == (ss[1] == ss[0]) { return 1 }; return 0")
#guard agree (text "v := (ys[13] == 0) == (ss[x] == \"\"); if v { return 1 }; return 0") ["F"] 677 (.error (.panic .indexOutOfRange))
#guard accepted (text "v := (ys[13] == 0) == (\"a\"+ss[x] == \"\"); if v { return 1 }; return 0")
#guard agree (text "if ss[13] == \"a\"+ss[x] { return 1 }; return 0") ["F"] 677 (.error (.panic .indexOutOfRange))
#guard agree (text "return len(ss[13] + (\"a\"+ss[x]))") ["F"] 677 (.error (.panic .indexOutOfRange))
#guard agree (text "v := S{A: ss[13], B: \"a\"+ss[x]}; return len(v.B)") ["F"] 677 (.error (.panic .indexOutOfRange))
#guard agree (text "return Two(ss[13]+\"a\", ss[x])") ["Two", "F"] 677 (.error (.panic .indexOutOfRange))
#guard panics "xs := []int{1}; ys := []int{1}; xs[ys[x+1]] = ys[x]; return 0" 677 .indexOutOfRange
#guard panics "xs := []int{1}; ys := []int{1}; xs[ys[x+1]] = ys[x]; return 0" 0 .indexOutOfRange
#guard refused (fn "xs := []int{1}; ys := []int{}; zs := []int{}; xs[ys[2:][0]] = zs[3:][0]; return 0")
-- Logical checks are lexical too, even inside an otherwise unused field.
#guard agreeInputs "type Pair struct { B bool; I int }\nfunc F(j int, flag bool) int {\nxs := []int{7}; ys := []int{0, 1}; xs[Pair{ys[13] == 0 && flag, 0}.I] = ys[j]; return xs[0]\n}\n" ["F"] [.int 677, .bool true] (.error (.panic .indexOutOfRange))
#guard agreeInputs "type Pair struct { B bool; I int }\nfunc F(j int, flag bool) int {\nxs := []int{7}; ys := []int{0, 1}; xs[Pair{ys[13] == 0 || flag, 0}.I] = ys[j]; return xs[0]\n}\n" ["F"] [.int 677, .bool false] (.error (.panic .indexOutOfRange))
#guard accepted "type Atom struct { V int }\nfunc F(j int) int {\nys := []int{0,1}; v := ys[13] + Atom{ys[j]}.V; return v\n}\n"
#guard accepted "type Atom struct { V int }\nfunc F(j int) int {\nys := []int{0,1}; v := ys[13] + (Atom{ys[j]}.V + 0); return v\n}\n"
private def hoistedPrefix := "type Atom struct { V int }\ntype BoolFirst struct { B bool; I int }\nfunc F(i int, j int) int {\nys := []int{0,1}; v := BoolFirst{Atom{ys[i]} == Atom{0}, ys[j]}; return v.I\n}\n"
#guard agreeInputs hoistedPrefix ["F"] [.int 13, .int 677] (.error (.panic .indexOutOfRange))
#guard agreeInputs hoistedPrefix ["F"] [.int 0, .int 1] (.ok (.int 1))
#guard agreeInputs hoistedPrefix ["F"] [.int 0, .int 677] (.error (.panic .indexOutOfRange))
#guard agreeInputs hoistedPrefix ["F"] [.int 1, .int 0] (.ok (.int 0))
-- A selected literal as an argument of a call.
private def callFields := "type Atom struct { V int }\nfunc Sum(a int, b int) int { return a+b }\nfunc F(i int, j int) int {\nys := []int{0,1}; return Sum(Atom{ys[i]}.V, ys[j])\n}\n"
#guard agreeInputs callFields ["Sum", "F"] [.int 13, .int 677] (.error (.panic .indexOutOfRange))
#guard agreeInputs callFields ["Sum", "F"] [.int 0, .int 1] (.ok (.int 1))
#guard agreeInputs callFields ["Sum", "F"] [.int 0, .int 677] (.error (.panic .indexOutOfRange))
#guard agreeInputs callFields ["Sum", "F"] [.int 1, .int 0] (.ok (.int 1))
#guard acceptedIn ["Sum", "F"] "type Atom struct { V int }\nfunc Sum(a int, b int) int { return a+b }\nfunc F(j int) int {\nys := []int{0,1}; return Sum(ys[13], Atom{ys[j]}.V)\n}\n"
#guard acceptedIn ["Sum", "F"] "type Atom struct { V int }\nfunc Sum(a int, b int) int { return a+b }\nfunc F(j int) int {\nys := []int{0,1}; return Sum(0, ys[13] + Atom{ys[j]}.V)\n}\n"
#guard acceptedIn ["Sum", "Id", "F"] "func Sum(a int, b int) int { return a+b }\nfunc Id(a int) int { return a }\nfunc F(j int) int {\nys := []int{0,1}; return Sum(ys[13], Id(ys[j]))\n}\n"
#guard accepted "type Atom struct { V int }\ntype Target struct { I int; B bool }\nfunc F(j int) int {\nxs := []int{7}; ys := []int{0, 1}; xs[Target{ys[12], Atom{ys[13]} == Atom{0}}.I] = ys[j]; return xs[0]\n}\n"
#guard accepted "type Atom struct { V int }\ntype Target struct { I int; B bool }\nfunc F(j int) int {\nxs := []int{7}; ys := []int{0, 1}; xs[Target{ys[12], Atom{ys[13]} != Atom{0}}.I] = ys[j]; return xs[0]\n}\n"
#guard agree "type Atom struct { V int }\ntype Target struct { B bool; I int }\nfunc F(j int) int {\nxs := []int{7}; ys := []int{0, 1}; xs[Target{Atom{ys[13]} == Atom{0}, ys[12]}.I] = ys[j]; return xs[0]\n}\n" ["F"] 677 (.error (.panic .indexOutOfRange))
#guard panics "xs := []int{1}; xs[x] = 10 / (x - 3); return 0" 3 .divideByZero
#guard refused (fn "xs := []int{1}; xs[10 / x] = xs[x]; return 0")
-- Arithmetic in the index.
#guard panics "xs := []int{7}; ys := []int{0, 1}; xs[ys[13]+0] = ys[x]; return 0" 677 .indexOutOfRange
#guard refused (fn "xs := []int{7}; ys := []int{0, 1}; xs[13/x] = ys[677]; return 0")
#guard refused (fn "xs := []int{7}; ys := []int{0, 1}; xs[13%x] = ys[677]; return 0")
#guard panics "xs := []int{7}; ys := []int{0, 1}; xs[(ys[13]+0)] = ys[x]; return 0" 677 .indexOutOfRange
#guard panics "xs := []int{7}; ys := []int{0, 1}; xs[x+0] = ys[677]; return 0" 13 .indexOutOfRange
-- Conversions of the index.
#guard panics "xs := []int{7}; ys := []int{0, 1}; xs[int64(ys[13])] = ys[x]; return 0" 677 .indexOutOfRange
#guard accepted (fn "xs := []int{7}; ys := []int{0, 1}; xs[int(ys[13])] = ys[x]; return 0")
#guard agree "type Pair struct { B bool; I int }\nfunc F(j int) int {\nxs := []int{7}; ys := []int{0, 1}; xs[Pair{ys[13] == 0, 0}.I] = ys[j]; return xs[0]\n}\n" ["F"] 677 (.error (.panic .indexOutOfRange))
-- Unary minus. Unary plus is not in the subset.
#guard panics "xs := []int{7}; ys := []int{0, 1}; xs[-ys[13]] = ys[x]; return 0" 677 .indexOutOfRange
#guard panics "xs := []int{7}; ys := []int{0, 1}; xs[-ys[1]] = ys[x]; return 0" 677 .indexOutOfRange
#guard panics "xs := []int{7}; ys := []int{0, 1}; xs[-ys[1]] = ys[x]; return 0" 0 .indexOutOfRange
#guard check "xs := []int{7}; ys := []int{0, 1}; xs[-ys[0]] = ys[x]; return xs[0]" 1 1
#guard refused (fn "xs := []int{7}; ys := []int{0, 1}; xs[+ys[13]] = ys[x]; return 0")
-- The index can panic in two ways, and the value in one.
#guard refused (fn "xs := []int{7}; ys := []int{0, 1}; xs[ys[13 % (x+1)]] = ys[677]; return 0")
#guard refused (fn "xs := []int{7}; ys := []int{0, 1}; xs[ys[13 % (x+1)]] = ys[677]; return 0")
-- A package type named `len` makes `len(...)` a conversion, not a call.
#guard accepted "type len int\nfunc F(j int) int {\nxs := []int{7}; ys := []len{0, 1}; xs[len(ys[13])] = int(ys[j]); return xs[0]\n}\n"
#guard agree "type len int\nfunc F(j int) int {\nxs := []len{7}; ys := []int{0, 1}; xs[ys[13]+0] = len(ys[j]); return int(xs[0])\n}\n" ["F"] 677 (.error (.panic .indexOutOfRange))
-- A function with the name of a predeclared one.
#guard refused "func int(x int64) int64 {\nzs := []int64{}; return zs[x]\n}\nfunc F(x int64) int64 {\nxs := []int64{7}; ys := []int64{0, 1}; xs[ys[x:][0]] = int(x); return xs[0]\n}\n"
-- An index or a value that reads the slice of the write.
#guard check "xs := []int{0, 1, 2}; xs[xs[x:][0]] = 9; return xs[0] + xs[1]" 1 9
#guard refused (fn "xs := []int{0, 1, 2}; xs[xs[0]] = xs[x:][0]; return xs[0]")
#guard check "xs := []int{0, 1, 2}; ys := []int{0, 1, 2}; xs[ys[x:][0]] = 9; ys[0] = 5; return xs[0] + ys[0]" 0 14
-- Writes inside loops and branches.
#guard refused (fn "xs := []int{0, 0, 0}; ys := []int{2, 0, 1}; for i := 0; i < len(ys); i++ { xs[ys[i:][0]] = ys[i] * x }; return xs[0] + xs[1] * 10 + xs[2] * 100")
#guard refused (fn "xs := []int{0, 0}; ys := []int{1, 0}; if x > 0 { xs[ys[x:][0]] = ys[0] } else { xs[ys[6/(x-1)+6]] = ys[0] }; return xs[0] * 10 + xs[1]")
#guard refused (fn "xs := []int{0, 0}; ys := []int{1, 0}; switch x { case 1: xs[ys[x:][0]] = ys[0]; default: xs[ys[0:][0]] = ys[0] + 1 }; xs[ys[x:][0]] = ys[0:][0] + xs[1]; return xs[0] * 10 + xs[1]")
-- Refused: a slice that the function does not own, or that a loop reads.
#guard refused "func F(xs []int) int {\n\txs[0] = 1\n\treturn xs[0]\n}\n"
#guard refused (fn "xs := []int{1}; ys := xs; xs[0] = x; return ys[0]")
#guard refused (fn "xs := []int{1, 2}; for _, v := range xs { xs[0] = v + x }; return xs[0]")
-- Setting an element keeps the length that the bound reads
-- (`Proof.Bound.counted_bound_fixed`).
#guard check "xs := []int{1, 2, 3}; for i := 0; i < len(xs); i++ { xs[i] = xs[i] * x }; return xs[0] + xs[1] + xs[2]" 2 12
#guard check "xs := []int{1, 2, 3}; for i := 0; i < len(xs) - 1; i++ { xs[i+1] = xs[i] + x }; return xs[2]" 5 11
#guard check "xs := []int{4, 5}; for i := 0; i < len(xs); i++ { if i == 0 { continue }; xs[i] = x }; return xs[0] + xs[1]" 7 11
#guard panics "xs := []int{1, 2}; for i := 0; i < len(xs); i++ { xs[i] = 10 / (x - i) }; return 0" 1 .divideByZero
-- The bound reads `xs` itself, or the body changes its length.
#guard refused (fn "xs := []int{1, 2}; for i := 0; i < len(xs); i++ { xs = append(xs, x) }; return xs[0]")
#guard refused (fn "xs := []int{1, 2}; for i := 0; i < len(xs); i++ { xs = []int{x} }; return xs[0]")
#guard refused (fn "xs := []int{1, 2}; for i := 0; i < xs[0]; i++ { xs[0] = x }; return xs[0]")
#guard refused (fn "xs := []int{1, 2}; for i := 0; i < len(xs); i++ { xs := []int{x}; xs[0] = 1 }; return xs[0]")
-- `len` that the package declares is not the predeclared function.
#guard refused "func len(xs []int) int {\n\treturn x0\n}\n\nvar x0 = 1\n\nfunc F(x int) int {\n\txs := []int{1}\n\tfor i := 0; i < len(xs); i++ {\n\t\txs[i] = x\n\t}\n\treturn xs[0]\n}\n"
#guard refused (fn "xs := []int{1}; xs[0] = \"a\"; return 0")
