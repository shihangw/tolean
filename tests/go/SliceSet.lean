import tolean.Go.Syntax.Parser
import tolean.Go.Proof.Package

/-! `xs[i] = e` on a slice that the function owns. The translation
and the interpreter agree, and an index out of range panics with Go's
message. -/
open tolean.Go

private def parseDecls (src : String) : Except String (List Syntax.Decl) := do
  match Syntax.parse ("package k\n" ++ src) with
  | .ok file => return file.decls
  | .error _ => throw "the slice test did not parse"

/-- Both evaluators give `expected` for `F(inputs)`. -/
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
      same (Eval.runIn (Eval.program decls) "F" inputs)

private def agree (src : String) (roots : List String) (input : Int)
    (expected : Except Eval.Val Eval.Val) : Bool :=
  agreeInputs src roots [.int input] expected

private def fn (body : String) : String := "func F(x int) int {\n" ++ body ++ "\n}\n"

private def check (body : String) (input expected : Int) : Bool :=
  agree (fn body) ["F"] input (.ok (.int expected))

private def panics (body : String) (input : Int) (message : String) : Bool :=
  agree (fn body) ["F"] input (.error (.str message))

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
#guard panics "xs := []int{1}; xs[x] = 5; return 0" 3 "runtime error: index out of range [3] with length 1"
#guard panics "xs := []int{1}; xs[x] = 5; return 0" (-1) "runtime error: index out of range [-1]"
-- gc evaluates the right side before the ordinary checks of the left index.
#guard panics "xs := []int{1}; ys := []int{1, 2}; xs[ys[13]] = ys[x]; return 0" (-776) "runtime error: index out of range [-776]"
#guard panics "xs := []int{1}; ys := []int{1, 2}; xs[ys[13]] = ys[x]; return 0" 677 "runtime error: index out of range [677] with length 2"
#guard panics "xs := []int{1}; ys := []int{1, 2}; xs[ys[13]] = ys[x]; return 0" 0 "runtime error: index out of range [13] with length 2"
#guard panics "xs := []int{1}; ys := []int{1, 2}; xs[ys[x]] = ys[13]; return 0" 0 "runtime error: index out of range [13] with length 2"
#guard panics "xs := []int{1}; ys := []string{}; xs[len(ys[13])] = xs[x]; return 0" 677 "runtime error: index out of range [13] with length 0"
#guard panics "xs := []int{1}; ys := []string{}; xs[len(ys[13])] = len(ys[3]); return 0" 0 "runtime error: index out of range [13] with length 0"
-- A call on the right comes before an arithmetic index, but not before one
-- that is or contains a call.
#guard panics "xs := []int{1}; ys := []int{1}; zs := []string{}; xs[ys[13]+0] = len(zs[x]); return 0" 677 "runtime error: index out of range [677] with length 0"
#guard panics "xs := []int{1}; ys := []int{1}; zs := []string{}; xs[-ys[13]] = len(zs[x]); return 0" 677 "runtime error: index out of range [677] with length 0"
#guard panics "xs := []int{1}; ys := []int{1}; zs := []string{}; xs[len(zs)+ys[13]] = len(zs[x]); return 0" 677 "runtime error: index out of range [677] with length 0"
#guard panics "xs := []int{1}; ys := []int{1}; zs := []string{}; xs[ys[len(zs[13])]] = ys[x]; return 0" 677 "runtime error: index out of range [13] with length 0"
-- `&&`, `||` and their negation on the right come before an arithmetic index.
#guard panics "xs := []bool{false}; ys := []int{1}; xs[ys[13]+0] = ys[x] == 0 && x == 0; return 0" 677 "runtime error: index out of range [677] with length 1"
#guard panics "xs := []bool{false}; ys := []int{1}; xs[-ys[13]] = !(ys[x] == 0 || x == 0); return 0" 677 "runtime error: index out of range [677] with length 1"
#guard panics "xs := []bool{false}; ys := []int{1}; xs[ys[13]+0] = ys[x] == 0; return 0" 677 "runtime error: index out of range [13] with length 1"
-- An index that is a call comes before a slice bound on the right, but an
-- arithmetic index does not.
#guard panics "xs := []int{1}; ys := []int{1}; zs := []string{}; xs[len(zs[13])] = ys[x:][0]; return 0" 677 "runtime error: index out of range [13] with length 0"
-- The bound, then the index, then the element.
#guard panics "xs := []int{1}; ys := []int{1}; xs[ys[13]+0] = ys[x:][0]; return 0" 677 "runtime error: slice bounds out of range [677:1]"
#guard panics "xs := []int{1}; ys := []int{1}; xs[ys[13]+0] = ys[x:][0]; return 0" 1 "runtime error: index out of range [13] with length 1"
#guard panics "xs := []int{1}; ys := []int{1}; zs := []string{}; xs[len(zs[13])+ys[13]] = ys[x:][0]; return 0" 677 "runtime error: index out of range [13] with length 0"
-- gc evaluates calls, `&&`, `||` and slice bounds before the operands of a
-- struct comparison, so a comparison before one of them is refused.
private def compared (body : String) : String :=
  "type P struct { V int }\ntype E struct { N int; B bool }\nfunc F(x int) int {\nps := []P{P{0}}; ys := []int{1}; zs := []string{}; " ++ body ++ "\n}\n"
#guard refused (compared "xs := []bool{false}; xs[E{B: ps[13] == ps[0]}.N] = ys[x] == 0 && x == 0; return 0")
#guard refused (compared "xs := []int{1}; xs[E{B: ps[13] == ps[0]}.N] = ys[x:][0]; return 0")
#guard refused (compared "xs := []int{1}; xs[E{B: ps[13] == ps[0]}.N+len(zs[14])] = ys[x]; return 0")
#guard agree (compared "xs := []int{1}; xs[E{B: ps[13] == ps[0]}.N] = ys[x]; return 0") ["F"] 677 (.error (.str "runtime error: index out of range [13] with length 1"))
-- The same rule in a plain statement. A literal operand is evaluated with the calls.
#guard refused (compared "return E{B: ps[13] == ps[0]}.N + len(zs[x])")
#guard refused (compared "v := (ps[13] == ps[0]) == E{B: ps[x] == ps[0]}.B; if v { return 1 }; return 0")
#guard agree (compared "return E{B: P{ys[13]} == P{0}}.N + len(zs[x])") ["F"] 677 (.error (.str "runtime error: index out of range [13] with length 1"))
-- gc concatenates and compares strings with calls of its runtime, so it does
-- that before the ordinary checks to their left.
private def text (body : String) : String :=
  "type S struct { A string; B string }\nfunc Two(a string, b string) int { return len(a) + len(b) }\nfunc G(a int, b string) int { return a + len(b) }\nfunc F(x int) int {\nss := []string{\"a\"}; ys := []int{1}; " ++ body ++ "\n}\n"
#guard refused (text "v := (ys[13] == 0) == (ss[x] < ss[0]); if v { return 1 }; return 0")
#guard refused (text "v := (ys[13] == 0) == (ss[x] == ss[0]); if v { return 1 }; return 0")
#guard refused (text "if ss[13] < \"a\"+ss[x] { return 1 }; return 0")
#guard refused (text "ss = append(ss, ss[13], \"a\"+ss[x]); return len(ss)")
private def refusedCall (body : String) : Bool :=
  match parseDecls (text body) with
  | .ok ds => (Pure.translateFuncs ds ["Two", "G", "F"]).map (·.2.name) == ["Two", "G"]
  | .error _ => false
#guard refusedCall "return Two(ss[13], \"a\"+ss[x])"
#guard refusedCall "return G(ys[13], \"a\"+ss[x])"
-- A whole literal comes before the earlier arguments too, also in `append`.
#guard match parseDecls "type P struct { V int }\nfunc G(a int, p P) int { return a + p.V }\nfunc F(x int) int {\nys := []int{1}; return G(ys[13], P{ys[x]})\n}\n" with
  | .ok ds => (Pure.translateFuncs ds ["G", "F"]).map (·.2.name) == ["G"]
  | .error _ => false
#guard refused "type P struct { V int }\nfunc F(x int) int {\nps := []P{P{0}}; ys := []int{1}; ps = append(ps, ps[13], P{ys[x]}); return len(ps)\n}\n"
-- `append` reads a plain element after it computes the other values.
#guard refused (fn "xs := []int{1}; ys := []int{1}; xs = append(xs, ys[13], ys[x]+1); return len(xs)")
#guard refused (fn "xs := []int{1}; ys := []int{1}; xs = append(xs, ys[13], int(ys[x])); return len(xs)")
#guard panics "xs := []int{1}; ys := []int{1}; xs = append(xs, ys[13]+1, ys[x]); return len(xs)" 677 "runtime error: index out of range [13] with length 1"
#guard panics "xs := []int{1}; ys := []int{1}; xs = append(xs, ys[13], ys[x+1]); return len(xs)" 676 "runtime error: index out of range [13] with length 1"
#guard panics "ys := []int{1}; xs := []int{ys[13], ys[x]+1}; return len(xs)" 677 "runtime error: index out of range [13] with length 1"
-- A slice bound comes before a string operation, which comes before the index.
#guard panics "vs := []string{\"xyz\"}; return len(vs[:][int64((\"a\"+vs[x])[0])-97])" 677 "runtime error: index out of range [677] with length 1"
#guard check "vs := []string{\"xyz\"}; return len(vs[:][int64((\"a\"+vs[x])[0])-97])" 0 3
#guard refused (text "if (ys[x:][0] == 0) == (ss[1] == ss[0]) { return 1 }; return 0")
-- gc compares with `""` by length, in order.
#guard agree (text "v := (ys[13] == 0) == (ss[x] == \"\"); if v { return 1 }; return 0") ["F"] 677 (.error (.str "runtime error: index out of range [13] with length 1"))
#guard refused (text "v := (ys[13] == 0) == (\"a\"+ss[x] == \"\"); if v { return 1 }; return 0")
-- A concatenation inside another or inside `==`, a field and a result stay in order.
#guard agree (text "if ss[13] == \"a\"+ss[x] { return 1 }; return 0") ["F"] 677 (.error (.str "runtime error: index out of range [13] with length 1"))
#guard agree (text "return len(ss[13] + (\"a\"+ss[x]))") ["F"] 677 (.error (.str "runtime error: index out of range [13] with length 1"))
#guard agree (text "v := S{A: ss[13], B: \"a\"+ss[x]}; return len(v.B)") ["F"] 677 (.error (.str "runtime error: index out of range [13] with length 1"))
#guard agree (text "return Two(ss[13]+\"a\", ss[x])") ["Two", "F"] 677 (.error (.str "runtime error: index out of range [13] with length 1"))
-- gc computes an index that cannot panic early, and checks it after the value.
#guard panics "xs := []int{1}; ys := []int{1}; xs[ys[x+1]] = ys[x]; return 0" 677 "runtime error: index out of range [677] with length 1"
#guard panics "xs := []int{1}; ys := []int{1}; xs[ys[x+1]] = ys[x]; return 0" 0 "runtime error: index out of range [1] with length 1"
#guard panics "xs := []int{1}; ys := []int{}; zs := []int{}; xs[ys[2:][0]] = zs[3:][0]; return 0" 0 "runtime error: slice bounds out of range [2:0]"
-- Logical checks are lexical too, even inside an otherwise unused field.
#guard agreeInputs "type Pair struct { B bool; I int }\nfunc F(j int, flag bool) int {\nxs := []int{7}; ys := []int{0, 1}; xs[Pair{ys[13] == 0 && flag, 0}.I] = ys[j]; return xs[0]\n}\n" ["F"] [.int 677, .bool true] (.error (.str "runtime error: index out of range [13] with length 2"))
#guard agreeInputs "type Pair struct { B bool; I int }\nfunc F(j int, flag bool) int {\nxs := []int{7}; ys := []int{0, 1}; xs[Pair{ys[13] == 0 || flag, 0}.I] = ys[j]; return xs[0]\n}\n" ["F"] [.int 677, .bool false] (.error (.str "runtime error: index out of range [13] with length 2"))
-- Go emits only Boolean and/or expressions. Other shared IR conditional
-- forms fail closed rather than silently losing their nested checks.
#guard Pure.orderScope (.and (.eq (.ext .sliceAt [.var "ys", .int 13, .int 0]) (.int 0)) (.bool true)) == some (true, false)
#guard Pure.orderScope (.or (.eq (.ext .sliceAt [.var "ys", .int 13, .int 0]) (.int 0)) (.bool false)) == some (true, false)
#guard Pure.orderScope (.ite (.bool true) (.int 1) (.int 0)) == none
#guard Pure.orderScope (.coalesce (.none) (.int 0) false) == none
#guard Pure.orderScope (.matchNull "x" (.int 0) (.int 1)) == none
#guard Pure.orderScope (.propAnd (.bool true) (.bool false)) == none
#guard Pure.orderScope (.propOr (.bool true) (.bool false)) == none
-- Typed comparison operands retain their materialization phase at any depth.
#guard Pure.orderScope (.ext .structOperand [.ext .sliceAt [.var "ys", .int 13, .int 0]]) == some (true, false)
#guard Pure.orderJoin (some (true, false)) (some (false, true)) == some (true, true)
#guard Pure.orderJoin (some (false, true)) (some (true, false)) == none
#guard Pure.orderHoist (some (true, true)) == some (true, false)
#guard refused "type Atom struct { V int }\nfunc F(j int) int {\nys := []int{0,1}; v := ys[13] + Atom{ys[j]}.V; return v\n}\n"
#guard refused "type Atom struct { V int }\nfunc F(j int) int {\nys := []int{0,1}; v := ys[13] + (Atom{ys[j]}.V + 0); return v\n}\n"
private def hoistedPrefix := "type Atom struct { V int }\ntype BoolFirst struct { B bool; I int }\nfunc F(i int, j int) int {\nys := []int{0,1}; v := BoolFirst{Atom{ys[i]} == Atom{0}, ys[j]}; return v.I\n}\n"
#guard agreeInputs hoistedPrefix ["F"] [.int 13, .int 677] (.error (.str "runtime error: index out of range [13] with length 2"))
#guard agreeInputs hoistedPrefix ["F"] [.int 0, .int 1] (.ok (.int 1))
#guard agreeInputs hoistedPrefix ["F"] [.int 0, .int 677] (.error (.str "runtime error: index out of range [677] with length 2"))
#guard agreeInputs hoistedPrefix ["F"] [.int 1, .int 0] (.ok (.int 0))
-- A selected literal comes before the other arguments of a call, unless gc
-- inlines the call. Only the order that holds in both cases is accepted.
private def callFields := "type Atom struct { V int }\nfunc Sum(a int, b int) int { return a+b }\nfunc F(i int, j int) int {\nys := []int{0,1}; return Sum(Atom{ys[i]}.V, ys[j])\n}\n"
#guard agreeInputs callFields ["Sum", "F"] [.int 13, .int 677] (.error (.str "runtime error: index out of range [13] with length 2"))
#guard agreeInputs callFields ["Sum", "F"] [.int 0, .int 1] (.ok (.int 1))
#guard agreeInputs callFields ["Sum", "F"] [.int 0, .int 677] (.error (.str "runtime error: index out of range [677] with length 2"))
#guard agreeInputs callFields ["Sum", "F"] [.int 1, .int 0] (.ok (.int 1))
#guard match parseDecls "type Atom struct { V int }\nfunc Sum(a int, b int) int { return a+b }\nfunc F(j int) int {\nys := []int{0,1}; return Sum(ys[13], Atom{ys[j]}.V)\n}\n" with
  | .ok ds => (Pure.translateFuncs ds ["Sum", "F"]).map (·.2.name) == ["Sum"]
  | .error _ => false
#guard match parseDecls "type Atom struct { V int }\nfunc Sum(a int, b int) int { return a+b }\nfunc F(j int) int {\nys := []int{0,1}; return Sum(0, ys[13] + Atom{ys[j]}.V)\n}\n" with
  | .ok ds => (Pure.translateFuncs ds ["Sum", "F"]).map (·.2.name) == ["Sum"]
  | .error _ => false
#guard match parseDecls "func Sum(a int, b int) int { return a+b }\nfunc Id(a int) int { return a }\nfunc F(j int) int {\nys := []int{0,1}; return Sum(ys[13], Id(ys[j]))\n}\n" with
  | .ok ds => (Pure.translateFuncs ds ["Sum", "Id", "F"]).map (·.2.name) == ["Sum", "Id"]
  | .error _ => false
#guard refused "type Atom struct { V int }\ntype Target struct { I int; B bool }\nfunc F(j int) int {\nxs := []int{7}; ys := []int{0, 1}; xs[Target{ys[12], Atom{ys[13]} == Atom{0}}.I] = ys[j]; return xs[0]\n}\n"
#guard refused "type Atom struct { V int }\ntype Target struct { I int; B bool }\nfunc F(j int) int {\nxs := []int{7}; ys := []int{0, 1}; xs[Target{ys[12], Atom{ys[13]} != Atom{0}}.I] = ys[j]; return xs[0]\n}\n"
#guard agree "type Atom struct { V int }\ntype Target struct { B bool; I int }\nfunc F(j int) int {\nxs := []int{7}; ys := []int{0, 1}; xs[Target{Atom{ys[13]} == Atom{0}, ys[12]}.I] = ys[j]; return xs[0]\n}\n" ["F"] 677 (.error (.str "runtime error: index out of range [13] with length 2"))
#guard panics "xs := []int{1}; xs[x] = 10 / (x - 3); return 0" 3 "runtime error: integer divide by zero"
#guard panics "xs := []int{1}; xs[10 / x] = xs[x]; return 0" 0 "runtime error: integer divide by zero"
-- Arithmetic index values are eager; only the target check is deferred.
#guard panics "xs := []int{7}; ys := []int{0, 1}; xs[ys[13]+0] = ys[x]; return 0" 677 "runtime error: index out of range [13] with length 2"
#guard panics "xs := []int{7}; ys := []int{0, 1}; xs[13/x] = ys[677]; return 0" 0 "runtime error: integer divide by zero"
#guard panics "xs := []int{7}; ys := []int{0, 1}; xs[13%x] = ys[677]; return 0" 0 "runtime error: integer divide by zero"
#guard panics "xs := []int{7}; ys := []int{0, 1}; xs[(ys[13]+0)] = ys[x]; return 0" 677 "runtime error: index out of range [13] with length 2"
#guard panics "xs := []int{7}; ys := []int{0, 1}; xs[x+0] = ys[677]; return 0" 13 "runtime error: index out of range [677] with length 2"
-- A conversion that changes the type is an early step. gc drops one that does
-- not, so its checks come late, and it is refused.
#guard panics "xs := []int{7}; ys := []int{0, 1}; xs[int64(ys[13])] = ys[x]; return 0" 677 "runtime error: index out of range [13] with length 2"
#guard refused (fn "xs := []int{7}; ys := []int{0, 1}; xs[int(ys[13])] = ys[x]; return 0")
#guard agree "type Pair struct { B bool; I int }\nfunc F(j int) int {\nxs := []int{7}; ys := []int{0, 1}; xs[Pair{ys[13] == 0, 0}.I] = ys[j]; return xs[0]\n}\n" ["F"] 677 (.error (.str "runtime error: index out of range [13] with length 2"))
-- Unary minus uses the eager path; unary plus is not treated as negation.
#guard panics "xs := []int{7}; ys := []int{0, 1}; xs[-ys[13]] = ys[x]; return 0" 677 "runtime error: index out of range [13] with length 2"
#guard panics "xs := []int{7}; ys := []int{0, 1}; xs[-ys[1]] = ys[x]; return 0" 677 "runtime error: index out of range [677] with length 2"
#guard panics "xs := []int{7}; ys := []int{0, 1}; xs[-ys[1]] = ys[x]; return 0" 0 "runtime error: index out of range [-1]"
#guard check "xs := []int{7}; ys := []int{0, 1}; xs[-ys[0]] = ys[x]; return xs[0]" 1 1
#guard refused (fn "xs := []int{7}; ys := []int{0, 1}; xs[+ys[13]] = ys[x]; return 0")
-- The division comes before the right side, and the element check after it.
#guard panics "xs := []int{7}; ys := []int{0, 1}; xs[ys[13 % (x+1)]] = ys[677]; return 0" (-1) "runtime error: integer divide by zero"
#guard panics "xs := []int{7}; ys := []int{0, 1}; xs[ys[13 % (x+1)]] = ys[677]; return 0" 20 "runtime error: index out of range [677] with length 2"
-- A package type named `len` makes `len(...)` a conversion, not a call.
#guard refused "type len int\nfunc F(j int) int {\nxs := []int{7}; ys := []len{0, 1}; xs[len(ys[13])] = int(ys[j]); return xs[0]\n}\n"
#guard agree "type len int\nfunc F(j int) int {\nxs := []len{7}; ys := []int{0, 1}; xs[ys[13]+0] = len(ys[j]); return int(xs[0])\n}\n" ["F"] 677 (.error (.str "runtime error: index out of range [13] with length 2"))
-- A function with the name of a predeclared one gets no steps.
#guard refused "func int(x int64) int64 {\nzs := []int64{}; return zs[x]\n}\nfunc F(x int64) int64 {\nxs := []int64{7}; ys := []int64{0, 1}; xs[ys[x:][0]] = int(x); return xs[0]\n}\n"
-- A write that one order of its operands gets right has no steps. A step for a
-- slice would share the slice, and one for a conversion would cost a certificate.
#guard check "xs := []int{0, 1, 2}; xs[xs[x:][0]] = 9; return xs[0] + xs[1]" 1 9
#guard check "xs := []int{0, 1, 2}; xs[xs[0]] = xs[x:][0]; return xs[0]" 2 2
#guard check "xs := []int{0, 1, 2}; ys := []int{0, 1, 2}; xs[ys[x:][0]] = 9; ys[0] = 5; return xs[0] + ys[0]" 0 14
private def steps (src : String) : Bool := match parseDecls src with
  | .ok ds => (Eval.funcDecls ds).any fun
    | .func _ _ _ _ _ (.block _ ss) => ss.any fun
      | .assign _ ":=" [.ident _ x] _ => Eval.isStep x
      | _ => false
    | _ => false
  | .error _ => false
#guard !steps "type MyInt int\nfunc F(x int, j int) int {\nxs := []int{0, 1}; ys := []int{0, 1}; xs[MyInt(x)] = ys[j]; return xs[0]\n}\n"
#guard steps "func F(x int, j int) int {\nxs := []int{0, 1}; ys := []int{0, 1}; xs[ys[x:][0]] = ys[j]; return xs[0]\n}\n"
-- Steps inside loops and branches, and several in one function.
#guard check "xs := []int{0, 0, 0}; ys := []int{2, 0, 1}; for i := 0; i < len(ys); i++ { xs[ys[i:][0]] = ys[i] * x }; return xs[0] + xs[1] * 10 + xs[2] * 100" 2 420
#guard check "xs := []int{0, 0}; ys := []int{1, 0}; if x > 0 { xs[ys[x:][0]] = ys[0] } else { xs[ys[6/(x-1)+6]] = ys[0] }; return xs[0] * 10 + xs[1]" 1 10
#guard check "xs := []int{0, 0}; ys := []int{1, 0}; switch x { case 1: xs[ys[x:][0]] = ys[0]; default: xs[ys[0:][0]] = ys[0] + 1 }; xs[ys[x:][0]] = ys[0:][0] + xs[1]; return xs[0] * 10 + xs[1]" 0 3
-- Refused: a slice that the function does not own, or that a loop reads.
#guard refused "func F(xs []int) int {\n\txs[0] = 1\n\treturn xs[0]\n}\n"
#guard refused (fn "xs := []int{1}; ys := xs; xs[0] = x; return ys[0]")
#guard refused (fn "xs := []int{1, 2}; for _, v := range xs { xs[0] = v + x }; return xs[0]")
-- Setting an element keeps the length that the bound reads
-- (`Proof.Bound.counted_bound_fixed`).
#guard check "xs := []int{1, 2, 3}; for i := 0; i < len(xs); i++ { xs[i] = xs[i] * x }; return xs[0] + xs[1] + xs[2]" 2 12
#guard check "xs := []int{1, 2, 3}; for i := 0; i < len(xs) - 1; i++ { xs[i+1] = xs[i] + x }; return xs[2]" 5 11
#guard check "xs := []int{4, 5}; for i := 0; i < len(xs); i++ { if i == 0 { continue }; xs[i] = x }; return xs[0] + xs[1]" 7 11
#guard panics "xs := []int{1, 2}; for i := 0; i < len(xs); i++ { xs[i] = 10 / (x - i) }; return 0" 1 "runtime error: integer divide by zero"
-- The bound reads `xs` itself, or the body changes its length.
#guard refused (fn "xs := []int{1, 2}; for i := 0; i < len(xs); i++ { xs = append(xs, x) }; return xs[0]")
#guard refused (fn "xs := []int{1, 2}; for i := 0; i < len(xs); i++ { xs = []int{x} }; return xs[0]")
#guard refused (fn "xs := []int{1, 2}; for i := 0; i < xs[0]; i++ { xs[0] = x }; return xs[0]")
#guard refused (fn "xs := []int{1, 2}; for i := 0; i < len(xs); i++ { xs := []int{x}; xs[0] = 1 }; return xs[0]")
-- `len` that the package declares is not the predeclared function.
#guard refused "func len(xs []int) int {\n\treturn x0\n}\n\nvar x0 = 1\n\nfunc F(x int) int {\n\txs := []int{1}\n\tfor i := 0; i < len(xs); i++ {\n\t\txs[i] = x\n\t}\n\treturn xs[0]\n}\n"
#guard refused (fn "xs := []int{1}; xs[0] = \"a\"; return 0")
