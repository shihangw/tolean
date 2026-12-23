// Command ordercheck checks the 416 assignment shapes from the second review
// of PR #460 against Go, the interpreter and the IR. Refusals are allowed.
// Run from tests/go with go run ./ordercheck after lake build.
// Use --struct for the review's 460-shape struct-comparison matrix.
// Use --ordinary for the same 460 shapes in ordinary declarations.
package main

import (
	"flag"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"strconv"
	"strings"

	"tolean/tests/go/internal/panickind"
)

func main() {
	structs := flag.Bool("struct", false, "Check the 460-shape struct-comparison matrix.")
ordinary := flag.Bool("ordinary", false, "Check the 460-shape ordinary-declaration matrix.")
	flag.Parse()
	root, err := filepath.Abs("../..")
	must(err)
	dir, err := os.MkdirTemp("", "tolean-ordercheck-")
	must(err)
fmt.Println("ordering matrix artifacts:", dir)
	left := []string{
		"0", "ys[13]", "13/x", "Id(ys[13])", "len(zs[13])",
		"ys[13:][0]", "len(ys[13:])", "ys[0:][13]",
		"Pair{ys[13] == 0 && flag, 0}.I",
		"Pair{ys[13] == 0 || flag, 0}.I",
		"Pair{!(ys[13] == 0 && flag), 0}.I",
		"Pair{flag && true, 0}.I",
		"Pair{(ys[13] == 0 && flag) || flag, 0}.I",
		"Pair{ys[13] == 0 && flag, ys[14]}.I",
		"Pair{ys[13] == 0, 0}.I",
		"Pair{B: ys[13] == 0 && flag}.I",
		"[]Pair{Pair{ys[13] == 0 && flag, 0}}[0].I",
		"Id(Pair{ys[13] == 0 && flag, 0}.I)",
		"int64(ys[13])",
		"Pair{bool(Bool(ys[13] == 0 && flag)), 0}.I",
		"ys[Pair{flag && true, 13}.I]",
		"Pair{ys[13] == 0 && flag, 0}.I + ys[14]",
		"Pair{ys[13] == 0 && flag, 0}.I + Id(ys[14])",
		"ys[Id(13)]", "ys[13 % (x+1)]",
		"ys[13] + 0", "ys[13] - 0", "-ys[13]", "+ys[13]",
		"int(ys[13])", "ys[13] * 1", "Pair{false, ys[13]}.I",
	}
	right := []string{
		"9", "ys[j]", "13/x", "Id(ys[j])", "len(zs[j])",
		"ys[j:][0]", "len(ys[j:])", "ys[0:][j]",
		"Pair{ys[j] == 0 && flag, 0}.I",
		"Pair{ys[j] == 0 || flag, 0}.I",
		"Pair{!(ys[j] == 0 && flag), 0}.I",
		"Pair{ys[j] == 0, 0}.I",
		"Pair{ys[j] == 0 && flag, ys[j+1]}.I",
	}
if *structs || *ordinary {
		left, right = structShapes(left)
	}
	var src, runner strings.Builder
	src.WriteString("package main\n\ntype Pair struct { B bool; I int }\ntype Reverse struct { I int; B bool }\ntype S struct { V int }\ntype Triple struct { A int; B bool; I int }\ntype Bool bool\nfunc Id(i int) int { return i }\n")
	runner.WriteString("package main\nimport \"fmt\"\nfunc call(f func(int,bool,int) int) (r string) { defer func(){ if p:=recover();p!=nil { r=fmt.Sprint(p) } }(); return fmt.Sprint(f(677,true,0)) }\nfunc main(){\n")
	var names, labels []string
	for _, l := range left {
		for _, r := range right {
			n := fmt.Sprintf("F%d", len(names))
			names = append(names, n)
			labels = append(labels, l+" = "+r)
if *ordinary {
fmt.Fprintf(&src, "func %s(j int, flag bool, x int) int {\nys:=[]int{0,1}\nzs:=[]string{\"a\",\"b\"}\nj += 0 * (len(ys) + len(zs))\nv := int(%s) + int(%s)\nreturn v\n}\n", n, l, r)
} else {
			fmt.Fprintf(&src, "func %s(j int, flag bool, x int) int {\nxs:=[]int{7}\nys:=[]int{0,1}\nzs:=[]string{\"a\",\"b\"}\nj += 0 * (len(ys) + len(zs))\nxs[%s] = %s\nreturn xs[0]\n}\n", n, l, r)
}
			fmt.Fprintf(&runner, "fmt.Println(call(%s))\n", n)
		}
	}
	runner.WriteString("}\n")
	must(os.WriteFile(filepath.Join(dir, "gen.go"), []byte(src.String()), 0600))
	must(os.WriteFile(filepath.Join(dir, "main.go"), []byte(runner.String()), 0600))
	cmd := exec.Command("go", "run", filepath.Join(dir, "gen.go"), filepath.Join(dir, "main.go"))
	out, err := cmd.CombinedOutput()
	if err != nil {
		panic(fmt.Sprintf("go run: %v\n%s", err, out))
	}
	wants := strings.Split(strings.TrimSpace(string(out)), "\n")
	if len(wants) != len(names) {
		panic(fmt.Sprintf("Go printed %d results for %d shapes", len(wants), len(names)))
	}
	for i, want := range wants {
		if strings.HasPrefix(want, "runtime error") {
			wants[i], err = panickind.Of(want)
			must(err)
		}
	}
	var lean strings.Builder
	lean.WriteString("import tolean.Go.Syntax.Parser\nimport tolean.Go.Proof.Package\nopen tolean.Go\n")
	fmt.Fprintf(&lean, "def structMatrix : Bool := %t\n", *structs)
fmt.Fprintf(&lean, "def ordinaryMatrix : Bool := %t\n", *ordinary)
	fmt.Fprintf(&lean, "def src : String := %s\n", strconv.Quote(src.String()))
	lean.WriteString("def roots : List String := [\"Id\"")
	for _, n := range names {
		fmt.Fprintf(&lean, ",%s", strconv.Quote(n))
	}
	lean.WriteString("]\ndef cases : List (String × String × String) := [\n")
	for i, n := range names {
		if i != 0 {
			lean.WriteString(",\n")
		}
		fmt.Fprintf(&lean, "(%s,%s,%s)", strconv.Quote(n), strconv.Quote(labels[i]), strconv.Quote(wants[i]))
	}
	lean.WriteString("]\nset_option maxRecDepth 8192\n")
	lean.WriteString(`
def text : Option (Except Eval.Val Eval.Val) → String
  | some (.ok (.int n)) => toString n
  | some (.error (.panic p)) => ((reprStr p).splitOn ".").getLast!
  | x => reprStr x
#eval show IO Unit from do
  let .ok f := Syntax.parse src | throw (IO.userError "parse failed")
  let translated := Pure.translateFuncs f.decls roots
  let fs := IR.functions (translated.map (·.1))
  let program := Eval.program f.decls
  let accepted := translated.map (·.2.name)
  if !structMatrix && !ordinaryMatrix then
    unless accepted.contains "F14" do
      throw (IO.userError "the original deferred-index regression was refused")
    unless accepted.contains "F352" && accepted.contains "F183" do
      throw (IO.userError "the unary-minus or dynamic-struct recovery was refused")
  let mut count := 0
  let mut mismatches := 0
  for (n, label, want) in cases do
    if accepted.contains n then
      count := count + 1
      let ev := text (Eval.runIn program n [.int 677, .bool true, .int 0])
      let ir := text (IR.runIn fs ⟨"", n⟩ [.int 677, .bool true, .int 0])
      unless ev == want && ir == want do
        mismatches := mismatches + 1
        IO.println s!"MISMATCH {n}: {label}: gc={want}, Eval={ev}, IR={ir}"
  let kind := if ordinaryMatrix then "ordinary" else "assignment"
  IO.println s!"{kind} matrix: {count} accepted of {cases.length}, {mismatches} mismatches"
  let expected := if ordinaryMatrix then 189 else if structMatrix then 316 else 378
  let shapes := if ordinaryMatrix || structMatrix then 460 else 416
  unless cases.length == shapes && count == expected do
    throw (IO.userError s!"expected {expected} accepted of {shapes} shapes, got {count}")
  unless mismatches == 0 do throw (IO.userError "ordering mismatch")
`)
	path := filepath.Join(dir, "Matrix.lean")
	must(os.WriteFile(path, []byte(lean.String()), 0600))
	cmd = exec.Command("lake", "env", "lean", path)
	cmd.Dir = root
	cmd.Stdout, cmd.Stderr = os.Stdout, os.Stderr
	must(cmd.Run())
	must(os.RemoveAll(dir))
}

func must(err error) {
	if err != nil {
		panic(err)
	}
}
