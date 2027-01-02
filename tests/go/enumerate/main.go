// Command enumerate searches for Go functions that the certificate rules
// admit but whose proofs Lean rejects (#425). It writes one small package
// for each combination of index depth, leaf type, use of the leaf, source,
// local alias, helper call, loop and writes, plus mixed reads in one loop
// (mixed), branches without a loop (branches), appends to local literals
// (appended), error values (errorValues), structs that hold structs
// (structNests), the limits for their certificates (structLimits) and a few fixed shapes,
// certifies it, and compiles every certificate that covers a function. It
// exits non-zero on an unexpected rejection.
//
// Leaves are int, string (whose byte is the last level), bool, a struct of
// two ints and a struct that holds one. A struct leaf is read by a field,
// copied to a local and then read, or passed as the receiver of a value
// method that indexes nothing or one that indexes.
//
// Run it from tests/go after `lake build tolean-cli`:
//
//	go run ./enumerate
//
// Set TOLEAN_ENUMERATE_JOBS to compile more certificates at once (default 2)
// and TOLEAN_ENUMERATE_ONLY to a regular expression of case names to run
// fewer, such as `^D[34]Pt` for a shard,
// or TOLEAN_ENUMERATE_LIST=1 to print the names only.
// TOLEAN_ENUMERATE_ROOT selects a separately built baseline checkout;
// expected failures are disabled when measuring a baseline.
package main

import (
	"encoding/json"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"sort"
	"strconv"
	"strings"
	"sync"

	"tolean/tests/go/internal/certcheck"
)

// A kase is one package to certify: its name, its source and the
// functions to root the translation at.
type kase struct {
	name, source string
	roots        []string
}

type spec struct {
	depth   int    // index levels, counting the byte of a string
	leaf    string // "Int", "Str", "Bool", "Pt" (a struct) or "Nest" (a struct in a struct)
	use     string // of a struct leaf: "Field", "Copy", "Meth" or "IMeth"
	literal bool   // the slice is a local literal, not a parameter
	alias   bool   // a local holds the first index
	palias  bool   // a local holds the parameter itself
	helper  bool   // a helper function reads the index
	loop    string // "", "counted" or "range"
	writes  int    // writes to the slice before the read
}

func (s spec) str() bool { return s.leaf == "Str" }

func (s spec) structLeaf() bool { return s.leaf == "Pt" || s.leaf == "Nest" }

func (s spec) name() string {
	src := "Param"
	if s.literal {
		src = "Lit"
	}
	n := fmt.Sprintf("D%d%s%s%s", s.depth, s.leaf, s.use, src)
	if s.palias {
		n += "PAlias"
	}
	if s.alias {
		n += "Alias"
	}
	if s.helper {
		n += "Call"
	}
	switch s.loop {
	case "counted":
		n += "Loop"
	case "range":
		n += "Range"
	}
	return n + "W" + strconv.Itoa(s.writes)
}

// valid leaves out the combinations that Go cannot write: a write to or an
// alias of a string with no slice around it.
func (s spec) valid() bool {
	levels := s.depth // slice levels
	if s.str() {
		levels--
	}
	// The translation assigns only to locals, so a write needs a literal.
	if s.writes > 0 && (levels == 0 || !s.literal) {
		return false
	}
	if s.palias && s.literal {
		return false
	}
	return !s.alias || s.depth >= 2
}

func (s spec) leafType() string {
	switch s.leaf {
	case "Str":
		return "string"
	case "Bool":
		return "bool"
	case "Pt":
		return "Point"
	case "Nest":
		return "Outer"
	}
	return "int"
}

// typ is the type of the slice after `skip` levels.
func (s spec) typ(skip int) string {
	levels := s.depth
	if s.str() {
		levels--
	}
	return strings.Repeat("[]", levels-skip) + s.leafType()
}

// lit is a literal of the type after `skip` levels, with leaf `leaf`.
func (s spec) lit(skip int, leaf string) string {
	t := s.typ(skip)
	if !strings.HasPrefix(t, "[]") {
		return leaf
	}
	inner := s.lit(skip+1, leaf)
	return t + "{" + inner + ", " + inner + "}"
}

func (s spec) leafValue(write bool) string {
	v := "1"
	if write {
		v = "v"
	}
	switch s.leaf {
	case "Str":
		if write {
			return `"abc"`
		}
		return `"ab"`
	case "Bool":
		if write {
			return "false"
		}
		return "true"
	case "Pt":
		return "Point{X: " + v + ", Y: 2}"
	case "Nest":
		return "Outer{P: Point{X: " + v + ", Y: 2}, Z: 3}"
	}
	return v
}

// use turns the leaf `e` into an int.
func (s spec) useOf(e string) string {
	switch {
	case s.str():
		return "int(" + e + ")"
	case s.use == "Field" && s.leaf == "Pt":
		return e + ".X"
	case s.use == "Field":
		return e + ".P.X"
	case s.use == "Meth":
		return e + ".Sum()"
	case s.use == "IMeth":
		return e + ".At(1)"
	}
	return e
}

// reader returns the statements that compute the read of `g` at `idx`
// into the int `x`.
func (s spec) reader(indent, g string, idx []string) []string {
	var out []string
	if s.alias {
		out = append(out, indent+"a := "+g+"["+idx[0]+"]")
		g, idx = "a", idx[1:]
	}
	e := g
	for _, i := range idx {
		e += "[" + i + "]"
	}
	switch {
	case s.leaf == "Bool":
		return append(out, indent+"x := 0", indent+"if "+e+" {", indent+"\tx = 1", indent+"}")
	case s.use == "Copy":
		field := ".X"
		if s.leaf == "Nest" {
			field = ".P.X"
		}
		return append(out, indent+"y := "+e, indent+"x := y"+field)
	}
	return append(out, indent+"x := "+s.useOf(e))
}

const point = `type Point struct{ X, Y int }

func (p Point) Sum() int { return p.X + p.Y }

func (p Point) At(i int) int {
	xs := []int{p.X, p.Y}
	return xs[i]
}

`

// outer holds a Point. Only a Nest leaf declares it, so that the other
// cases certify no more structs than they use.
const outer = `type Outer struct {
	P Point
	Z int
}

func (o Outer) Sum() int {
	p := o.P
	return p.X + p.Y + o.Z
}

func (o Outer) At(i int) int {
	xs := []int{o.P.X, o.Z}
	return xs[i]
}

`

func (s spec) source() string {
	idx := make([]string, s.depth)
	params := make([]string, s.depth)
	for i := range idx {
		idx[i] = fmt.Sprintf("p%d", i+1)
		params[i] = idx[i]
	}
	var b strings.Builder
	b.WriteString("package p\n\n")
	if s.structLeaf() {
		b.WriteString(point)
	}
	if s.leaf == "Nest" {
		b.WriteString(outer)
	}
	if s.helper {
		fmt.Fprintf(&b, "func H(g %s, %s int) int {\n", s.typ(0), strings.Join(params, ", "))
		for _, l := range s.reader("\t", "g", idx) {
			b.WriteString(l + "\n")
		}
		b.WriteString("\treturn x\n}\n\n")
	}
	fparams := []string{}
	if !s.literal {
		fparams = append(fparams, "g "+s.typ(0))
	}
	if s.loop == "range" {
		fparams = append(fparams, "xs []int")
	}
	fparams = append(fparams, strings.Join(params, ", ")+", v, w1, w2 int")
	fmt.Fprintf(&b, "func F(%s) int {\n", strings.Join(fparams, ", "))
	g := "g"
	if s.literal {
		b.WriteString("\tg := " + s.lit(0, s.leafValue(false)) + "\n")
	}
	if s.palias {
		b.WriteString("\th := g\n")
		g = "h"
	}
	for i := 0; i < s.writes; i++ {
		fmt.Fprintf(&b, "\tg[w%d] = %s\n", i+1, s.lit(1, s.leafValue(true)))
	}
	indent := "\t"
	at := idx
	if s.loop != "" {
		at = append([]string{"i"}, idx[1:]...)
		b.WriteString("\ts := 0\n")
		if s.loop == "counted" {
			b.WriteString("\tfor i := 0; i < 2; i++ {\n")
		} else {
			b.WriteString("\tfor _, i := range xs {\n")
		}
		indent = "\t\t"
	}
	if s.helper {
		fmt.Fprintf(&b, "%sx := H(%s, %s)\n", indent, g, strings.Join(at, ", "))
	} else {
		for _, l := range s.reader(indent, g, at) {
			b.WriteString(l + "\n")
		}
	}
	if s.loop != "" {
		b.WriteString("\t\ts += x\n\t}\n\treturn s + p1\n}\n")
	} else {
		b.WriteString("\treturn x\n}\n")
	}
	return b.String()
}

// fixed holds the shapes outside the grid: range over a string, a slice
// of strings and nested strings, a struct field that holds a slice, a method of such a
// struct, range over a slice of structs and over its rows, and nested
// loops.
var fixed = []kase{
	{"RangeStr", "package p\n\nfunc F(s string) int {\n\tn := 0\n\tfor _, c := range s {\n\t\tn += int(c)\n\t}\n\treturn n\n}\n", []string{"F"}},
	{"RangeStrs", "package p\n\nfunc F(g [][]string, i int) int {\n\tn := 0\n\tfor _, s := range g[i] {\n\t\tn += len(s)\n\t}\n\treturn n\n}\n", []string{"F"}},
	{"RangeStrSlice", "package p\n\nfunc F(xs []string) int {\n\tn := 0\n\tfor _, s := range xs {\n\t\tn += len(s) + int(s[0])\n\t}\n\treturn n\n}\n", []string{"F"}},
	{"RangeStrsLocal", "package p\n\nfunc F(g [][]string, i int) int {\n\tn := 0\n\trow := g[i]\n\tfor _, s := range row {\n\t\tn += len(s)\n\t}\n\treturn n\n}\n", []string{"F"}},
	{"SliceField", "package p\n\ntype Row struct{ V []int }\n\nfunc F(r []Row, i, j int) int { return r[i].V[j] }\n", []string{"F"}},
	{"SliceFieldMeth", "package p\n\ntype Row struct{ V []int }\n\nfunc (r Row) At(j int) int { return r.V[j] }\n\nfunc F(r []Row, i, j int) int { return r[i].At(j) }\n", []string{"F"}},
	{"RangeRowsPt", "package p\n\ntype Point struct{ X, Y int }\n\nfunc F(g [][]Point, j int) int {\n\ts := 0\n\tfor _, row := range g {\n\t\ts += row[j].X\n\t}\n\treturn s\n}\n", []string{"F"}},
	{"RangePt", "package p\n\ntype Point struct{ X, Y int }\n\nfunc (p Point) Sum() int { return p.X + p.Y }\n\nfunc F(g []Point) int {\n\ts := 0\n\tfor _, p := range g {\n\t\ts += p.Sum()\n\t}\n\treturn s\n}\n", []string{"F"}},
	{"TwoBoolLoop", "package p\n\nfunc F(f [][]bool, h [][]bool, j, k int) int {\n\ts := 0\n\tfor i := 0; i < 2; i++ {\n\t\tif f[i][j] {\n\t\t\tif h[i][k] {\n\t\t\t\ts++\n\t\t\t}\n\t\t}\n\t}\n\treturn s\n}\n", []string{"F"}},
	{"NestedLoop", "package p\n\nfunc F(g [][]int) int {\n\tn := 0\n\tfor i := 0; i < len(g); i++ {\n\t\tfor j := 0; j < len(g[i]); j++ {\n\t\t\tn += g[i][j]\n\t\t}\n\t}\n\treturn n\n}\n", []string{"F"}},
}

// keep trims the grid to what each leaf needs, since every case that
// certifies a function costs a Lean run of half a minute or more. Int and
// string leaves keep the whole grid, with the parameter alias added
// without the other aliases, helpers and writes. A bool leaf takes at
// most one write. A struct leaf comes from a parameter, since the subset
// refuses a list literal of structs, so it has no writes either.
func keep(leaf string, literal, palias, alias, helper bool, writes int) bool {
	if palias && (alias || helper || writes > 0) {
		return false
	}
	switch leaf {
	case "Bool":
		return !palias && writes <= 1
	case "Pt", "Nest":
		return !literal && writes == 0
	}
	return true
}

// mixed lists the loops that read two families at once (#425): a slice of
// bools that a branch reads, or a field of a slice of structs, at one or
// two levels in a loop body, beside an index of ints of one to four levels
// in the same loop body, outside the loop, or in a helper that the
// function calls outside the loop. Each grid case reads one index only, so
// it never meets the cost of the two together.
func mixed() []kase {
	var out []kase
	idx := func(name string, depth int, first string) string {
		e := name + "[" + first + "]"
		for l := 1; l < depth; l++ {
			e += "[p" + strconv.Itoa(l) + "]"
		}
		return e
	}
	ty := func(depth int, leaf string) string {
		return strings.Repeat("[]", depth) + leaf
	}
	for _, fam := range []string{"Bool", "Pt"} {
		for fd := 1; fd <= 2; fd++ {
			for _, where := range []string{"Loop", "Outer", "Helper"} {
				for d := 1; d <= 4; d++ {
					if where == "Loop" && d == 4 {
						continue
					}
					var b strings.Builder
					b.WriteString("package p\n\n")
					leaf := "bool"
					if fam == "Pt" {
						leaf = "Point"
						b.WriteString("type Point struct{ X, Y int }\n\n")
					}
					ps := "p1, p2, p3 int"
					roots := []string{"F"}
					if where == "Helper" {
						fmt.Fprintf(&b, "func H(g %s, i, %s) int { return %s }\n\n", ty(d, "int"), ps, idx("g", d, "i"))
						roots = append(roots, "H")
					}
					fmt.Fprintf(&b, "func F(g %s, f %s, a, %s) int {\n\tx := 0\n", ty(d, "int"), ty(fd, leaf), ps)
					switch where {
					case "Outer":
						fmt.Fprintf(&b, "\tx = %s\n", idx("g", d, "a"))
					case "Helper":
						b.WriteString("\tx = H(g, a, p1, p2, p3)\n")
					}
					b.WriteString("\ts := 0\n\tfor i := 0; i < 2; i++ {\n")
					other := "1"
					if where == "Loop" {
						other = idx("g", d, "i")
					}
					if fam == "Bool" {
						fmt.Fprintf(&b, "\t\tif %s {\n\t\t\ts += %s\n\t\t}\n", idx("f", fd, "i"), other)
					} else {
						fmt.Fprintf(&b, "\t\ts += %s.X + %s\n", idx("f", fd, "i"), other)
					}
					b.WriteString("\t}\n\treturn s + x + p1 + p2 + p3\n}\n")
					out = append(out, kase{fmt.Sprintf("Mixed%s%d%sD%d", fam, fd, where, d), b.String(), roots})
				}
			}
		}
	}
	return out
}

// branches lists functions that branch without a loop (#425): an if on an
// int parameter or on one or two levels of a slice of bools, whose branch
// reads one to four levels of a slice of ints or of structs, directly or
// through a helper. The rule counts an index of bools or structs one level
// more, and the levels of callees, across the branch and its condition.
func branches() []kase {
	var out []kase
	idx := func(name string, depth int, first string) string {
		e := name + "[" + first + "]"
		for l := 1; l < depth; l++ {
			e += "[p" + strconv.Itoa(l) + "]"
		}
		return e
	}
	for _, cond := range []string{"Param", "Bool1", "Bool2"} {
		for _, leaf := range []string{"Int", "Pt", "Helper"} {
			for d := 1; d <= 4; d++ {
				var b strings.Builder
				b.WriteString("package p\n\n")
				roots := []string{"F"}
				ty := strings.Repeat("[]", d) + "int"
				read := idx("g", d, "a")
				switch leaf {
				case "Pt":
					b.WriteString("type Point struct{ X, Y int }\n\n")
					ty = strings.Repeat("[]", d) + "Point"
					read += ".X"
				case "Helper":
					fmt.Fprintf(&b, "func H(g %s, a, p1, p2, p3 int) int { return %s }\n\n", ty, read)
					roots = append(roots, "H")
					read = "H(g, a, p1, p2, p3)"
				}
				test := "a > 0"
				ft := "[]bool"
				switch cond {
				case "Bool1":
					test = "f[a]"
				case "Bool2":
					test = "f[a][p1]"
					ft = "[][]bool"
				}
				fmt.Fprintf(&b, "func F(g %s, f %s, a, p1, p2, p3 int) int {\n\tif %s {\n\t\treturn %s\n\t}\n\treturn p1 + p2 + p3\n}\n", ty, ft, test, read)
				out = append(out, kase{fmt.Sprintf("Branch%s%sD%d", cond, leaf, d), b.String(), roots})
			}
		}
	}
	return out
}

// comparisons covers each comparable field type and both comparison operators.
func comparisons() []kase {
	var out []kase
	for _, field := range []string{"int", "int64", "bool", "string", "mixed"} {
		fields := "X " + field
		if field == "mixed" {
			fields = "X int; B bool; S string"
		}
		for _, op := range []string{"==", "!="} {
			for depth := 1; depth <= 2; depth++ {
				for _, where := range []string{"Return", "Branch", "Loop"} {
					read := "xs[i]"
					if depth == 2 {
						read += "[j]"
					}
					cmp := read + " " + op + " p"
					body := "return " + cmp
					ret := "bool"
					if where == "Branch" {
						ret = "int"
						body = "if " + cmp + " { return 1 }; return 0"
					}
					if where == "Loop" {
						ret = "int"
						body = "s := 0; for i := 0; i < 2; i++ { if " + cmp + " { s++ } }; return s"
					}
					name := fmt.Sprintf("Compare%s%sD%d%s", field, map[string]string{"==": "Eq", "!=": "Ne"}[op], depth, where)
					indices := "i, j int"
					if where == "Loop" {
						indices = "j int"
					}
					src := fmt.Sprintf("package p\ntype P struct { %s }\nfunc F(xs %sP, %s, p P) %s { %s }\n", fields, strings.Repeat("[]", depth), indices, ret, body)
					out = append(out, kase{name, src, []string{"F"}})
				}
			}
		}
	}
	return out
}

// structNests covers structs whose fields are structs, one to four deep, and
// an empty struct beside them. Each shape reads, builds, passes, copies or
// compares such values, alone, in a branch, in a loop or in a slice.
func structNests() []kase {
	var out []kase
	for depth := 1; depth <= 4; depth++ {
		var types strings.Builder
		types.WriteString("package p\n\ntype E struct{}\n\ntype S0 struct {\n\tV int\n\tB bool\n\tW string\n}\n\n")
		for i := 1; i <= depth; i++ {
			fmt.Fprintf(&types, "type S%d struct {\n\tIn S%d\n\tE  E\n\tN  int\n}\n\n", i, i-1)
		}
		t := "S" + strconv.Itoa(depth)
		leaf := strings.Repeat(".In", depth) + ".V"
		build := "S0{V: n}"
		for i := 1; i <= depth; i++ {
			build = fmt.Sprintf("S%d{In: %s}", i, build)
		}
		mk := fmt.Sprintf("func Mk(n int) %s {\n\treturn %s\n}\n\n", t, build)
		add := func(shape, body string) {
			name := fmt.Sprintf("Struct%sD%d", shape, depth)
			out = append(out, kase{name, types.String() + mk + body, []string{"F", "Mk"}})
		}
		add("Read", fmt.Sprintf("func F(x %s) int {\n\treturn x%s\n}\n", t, leaf))
		add("Zero", fmt.Sprintf("func F(n int) int {\n\tvar x %s\n\tvar e E\n\tif x == (%s{}) && e == x.E {\n\t\treturn x%s + n\n\t}\n\treturn n\n}\n", t, t, leaf))
		add("Copy", fmt.Sprintf("func F(n int) int {\n\tx := Mk(n)\n\ty := x\n\tx = Mk(n + 1)\n\treturn x%s*10 + y%s\n}\n", leaf, leaf))
		add("Build", fmt.Sprintf("func F(n int) %s {\n\tx := %s\n\treturn x\n}\n", t, build))
		add("Two", fmt.Sprintf("func F(n int) (%s, %s) {\n\treturn Mk(n), %s{}\n}\n", t, t, t))
		add("Eq", fmt.Sprintf("func F(x, y %s) bool {\n\treturn x == y\n}\n", t))
		add("Ne", fmt.Sprintf("func F(x %s, n int) int {\n\tif x != Mk(n) {\n\t\treturn 1\n\t}\n\treturn 0\n}\n", t))
		add("Branch", fmt.Sprintf("func F(n int) int {\n\tx := Mk(1)\n\tif n > 0 {\n\t\tx = Mk(n)\n\t}\n\treturn x%s\n}\n", leaf))
		add("Loop", fmt.Sprintf("func F(n int) int {\n\tx := Mk(0)\n\ts := 0\n\tfor i := 0; i < n; i++ {\n\t\tif x != Mk(i) {\n\t\t\tx = Mk(i)\n\t\t}\n\t\ts += x%s\n\t}\n\treturn s + x%s\n}\n", leaf, leaf))
		add("Elem", fmt.Sprintf("func F(xs []%s, i int) int {\n\treturn xs[i]%s\n}\n", t, leaf))
		add("ElemEq", fmt.Sprintf("func F(xs []%s, x %s, i int) bool {\n\treturn xs[i] == x\n}\n", t, t))
		add("Range", fmt.Sprintf("func F(xs []%s) int {\n\ts := 0\n\tfor _, x := range xs {\n\t\ts += x%s\n\t}\n\treturn s\n}\n", t, leaf))
		add("Meth", fmt.Sprintf("func (s S0) Get() int {\n\treturn s.V\n}\n\nfunc F(x %s) int {\n\treturn x%s.Get()\n}\n", t, strings.Repeat(".In", depth)))
		// Branches that assign a struct local, each under a condition with
// `||`, are proved one statement at a time.
for _, branches := range []int{5, 8} {
var b strings.Builder
b.WriteString("func F(n int) int {\n\tx := Mk(n)\n\ty := x\n\ts := 0\n")
for i := 1; i <= branches; i++ {
fmt.Fprintf(&b, "\tif x != y || x%s > %d {\n\t\tx = Mk(x%s + %d)\n\t\ts += x%s\n\t}\n", leaf, i, leaf, i, leaf)
}
b.WriteString("\treturn s\n}\n")
add("Joins"+strconv.Itoa(branches), b.String())
}
add("Panic", fmt.Sprintf("func Q(a, b int) %s {\n\treturn Mk(a / b)\n}\n\nfunc F(a, b int) int {\n\tx := Q(a, b)\n\treturn x%s\n}\n", t, leaf))
	}
	return out
}

// structLimits covers names that are also struct types, and bodies on both
// sides of the limits for functions that use a struct that holds a struct
// (`nestedLimit`). A `Struct` case must keep its root. A `Nest` case may be
// listed without a theorem, but its certificate file must still check, with
// the theorem of `Keep`.
func structLimits() []kase {
var out []kase
head := "package p\n\ntype Point struct {\n\tX, Y int\n}\n\ntype Segment struct {\n\tFrom, To Point\n}\n\nfunc Keep(n int) int {\n\treturn n + 1\n}\n\n"
add := func(name, source string) {
out = append(out, kase{name, source, []string{"F", "Keep"}})
}
add("StructTypeNames", head+"func F(Point, n int) int {\n\tSegment := Point * n\n\treturn Segment\n}\n")
add("StructTypeNameZero", head+"func F(Point int) int {\n\tvar s Segment\n\treturn s.From.X + Point\n}\n")
body := func(n int, branch string) string {
var b strings.Builder
for i := 1; i <= n; i++ {
b.WriteString(strings.ReplaceAll(branch, "#", strconv.Itoa(i)))
}
return b.String()
}
for _, n := range []int{2, 8, 12, 24} {
kind := "Struct"
if n > 8 {
kind = "Nest"
}
add(fmt.Sprintf("%sReads%d", kind, n), head+"func F(s []Segment, a Segment, i int) Segment {\n\tr := a\n"+body(n, "\tif r.From.X > i {\n\t\tr = s[#]\n\t}\n")+"\treturn r\n}\n")
add(fmt.Sprintf("%sContinue%d", kind, n), head+"func F(s []Segment, a Segment, i int) Segment {\n\tr := a\n\tfor j := 0; j < i; j++ {\n"+body(n/2, "\t\tif r.From.X > # {\n\t\t\tcontinue\n\t\t}\n\t\tif r != s[j] {\n\t\t\tr = s[#]\n\t\t}\n")+"\t}\n\treturn r\n}\n")
}
for _, n := range []int{8, 24} {
kind := "Struct"
if n > 8 {
kind = "Nest"
}
add(fmt.Sprintf("%sStraight%d", kind, n), head+"func F(s []Segment, a Segment, i int) Segment {\n\tr := a\n"+body(n, "\tr = s[i+#]\n\tr.From = s[#].To\n")+"\treturn r\n}\n")
}
// A function that uses such a struct only through a call.
callee := head + "func H(n int) int {\n\tvar a Segment\n\treturn a.From.X + n\n}\n\n"
for _, n := range []int{2, 24} {
kind := "Struct"
if n > 8 {
kind = "Nest"
}
add(fmt.Sprintf("%sCaller%d", kind, n), callee+"func F(s []int, i int) int {\n\tr := 0\n"+body(n, "\tif s[#] > i {\n\t\tr += H(s[i])\n\t}\n")+"\treturn r\n}\n")
}
for _, width := range []int{2, 8, 16, 32, 40} {
var fields strings.Builder
for i := 0; i < width; i++ {
fmt.Fprintf(&fields, "\tF%d int\n", i)
}
leaf := "package p\n\ntype Leaf struct {\n" + fields.String() + "}\n\nfunc Keep(n int) int {\n\treturn n + 1\n}\n\n"
two := leaf + "type S struct {\n\tA, B Leaf\n}\n\n"
for _, n := range []int{1, 4, 8} {
// A struct with more than 32 fields has no decoder, flat or not.
if width > 32 {
break
}
add(fmt.Sprintf("NestCompareW%dB%d", width, n), two+"func F(a S, i int) S {\n\tr := a\n\tvar z S\n"+body(n, "\tif r != z && r.A != a.B {\n\t\tr = z\n\t} else if r.A.F0 > # {\n\t\tr = a\n\t}\n")+"\treturn r\n}\n")
}
// A struct with more than 32 fields, one of which holds a struct.
wide := "package p\n\ntype In struct {\n\tV int\n}\n\ntype S struct {\n" + fields.String() + "\tIn In\n}\n\nfunc Keep(n int) int {\n\treturn n + 1\n}\n\n"
add(fmt.Sprintf("NestWide%d", width), wide+"func F(a S) int {\n\treturn a.F0 + a.In.V\n}\n")
}
for _, depth := range []int{5, 14} {
var b strings.Builder
b.WriteString("package p\n\ntype S0 struct {\n\tA, B int\n}\n\n")
for i := 1; i <= depth; i++ {
fmt.Fprintf(&b, "type S%d struct {\n\tA, B S%d\n}\n\n", i, i-1)
}
fmt.Fprintf(&b, "func Keep(n int) int {\n\treturn n + 1\n}\n\nfunc F(x S%d) int {\n\treturn x%s.B\n}\n", depth, strings.Repeat(".A", depth))
add(fmt.Sprintf("NestTree%d", depth), b.String())
}
return out
}

// sequential varies the body cost independently of the number of iterations.
func sequential() []kase {
	var out []kase
	for branches := 1; branches <= 6; branches++ {
		for _, iterations := range []int{0, 1, 2, 3, 8} {
			var b strings.Builder
			b.WriteString("package p\nfunc F(")
			var params []string
			for n := 0; n < branches; n++ {
				params = append(params, fmt.Sprintf("a%d []bool", n))
			}
			fmt.Fprintf(&b, "%s) int { s := 0; for i := 0; i < %d; i++ {\n", strings.Join(params, ", "), iterations)
			for n := 0; n < branches; n++ {
				fmt.Fprintf(&b, "if a%d[i] { s += %d }\n", n, 1<<n)
			}
			b.WriteString("}; return s }\n")
			out = append(out, kase{fmt.Sprintf("SequentialB%dI%d", branches, iterations), b.String(), []string{"F"}})
		}
	}
	return out
}

// conditionLoops crosses condition syntax, statement count and reachability.
func conditionLoops() []kase {
	var out []kase
	for _, kind := range []string{"Read", "Not", "EqTrue", "EqFalse", "Int", "Alias", "Helper", "Mixed"} {
		for count := 1; count <= 6; count++ {
			for _, reach := range []string{"Live", "DeadFalse", "DeadElse"} {
				var b strings.Builder
				b.WriteString("package p\n")
				roots := []string{"F"}
				if kind == "Helper" {
					b.WriteString("func H(a []bool, i int) int { if a[i] { return 1 }; return 0 }\n")
					roots = append(roots, "H")
				}
				b.WriteString("func F(")
				var params []string
				for n := 0; n < count; n++ {
					ty := "[]bool"
					if kind == "Int" || kind == "Mixed" && n%3 == 1 { ty = "[]int" }
					if kind == "Mixed" && n%3 == 2 { ty = "bool" }
					params = append(params, fmt.Sprintf("a%d %s", n, ty))
				}
				fmt.Fprintf(&b, "%s) int { s := 0; for i := 0; i < 2; i++ {\n", strings.Join(params, ", "))
				switch reach {
				case "DeadFalse": b.WriteString("if false {\n")
				case "DeadElse": b.WriteString("if true { s++ } else {\n")
				}
				for n := 0; n < count; n++ {
					cond := fmt.Sprintf("a%d[i]", n)
					switch kind {
					case "Not": cond = "!" + cond
					case "EqTrue": cond += " == true"
					case "EqFalse": cond += " == false"
					case "Int": cond += " > 0"
					case "Alias":
						fmt.Fprintf(&b, "b%d := %s\n", n, cond)
						cond = fmt.Sprintf("b%d", n)
					case "Helper":
						fmt.Fprintf(&b, "x%d := H(a%d, i); s += x%d\n", n, n, n)
						continue
					case "Mixed":
						switch n%3 {
						case 1: cond += " > 0"
						case 2: cond = fmt.Sprintf("a%d", n)
						}
					}
					fmt.Fprintf(&b, "if %s { s += %d }\n", cond, 1<<n)
				}
				if reach != "Live" { b.WriteString("}\n") }
				b.WriteString("}; return s }\n")
				out = append(out, kase{fmt.Sprintf("Conditions%sB%d%s", kind, count, reach), b.String(), roots})
			}
		}
	}
	return out
}

// scaling checks state width, fallible branch arms and composed loop lemmas.
func scaling() []kase {
	var out []kase
	for _, family := range []string{"State", "Panic", "HelperArm", "Loops"} {
		width := 1
		if family == "State" || family == "Loops" { width = 3 }
		for size := 1; size <= width; size++ {
			for count := 1; count <= 10; count++ {
				var b strings.Builder
				b.WriteString("package p\n")
				roots := []string{"F"}
				if family == "HelperArm" {
					b.WriteString("func H(x, z int) int { return x/z }\n")
					roots = append(roots, "H")
				}
				var params []string
				for n := 0; n < count; n++ {
					params = append(params, fmt.Sprintf("a%d []bool", n))
				}
				if family == "Panic" || family == "HelperArm" { params = append(params, "z int") }
				fmt.Fprintf(&b, "func F(%s) int {\n", strings.Join(params, ", "))
				locals, loops := 1, 1
				if family == "State" { locals = size }
				if family == "Loops" { loops = size }
				for n := 0; n < locals; n++ { fmt.Fprintf(&b, "s%d := %d\n", n, n) }
				for loop := 0; loop < loops; loop++ {
					idx := fmt.Sprintf("i%d", loop)
					fmt.Fprintf(&b, "for %s := 0; %s < 2; %s++ {\n", idx, idx, idx)
					for n := 0; n < count; n++ {
						fmt.Fprintf(&b, "if a%d[%s] {\n", n, idx)
						if family == "HelperArm" {
							fmt.Fprintf(&b, "v%d := H(%s,z); s0 += v%d\n", n, idx, n)
						} else {
							fmt.Fprintf(&b, "s0 += %d\n", n+1)
							for local := 1; local < locals; local++ {
								fmt.Fprintf(&b, "s%d -= %d\n", local, local+1)
							}
						}
						if family != "Loops" {
							b.WriteString("} else {\n")
							if family == "Panic" { b.WriteString("s0 += 1/z\n")
							} else if family == "HelperArm" { b.WriteString("s0 -= 1\n")
							} else {
								b.WriteString("s0 -= 3\n")
								for local := 1; local < locals; local++ {
									fmt.Fprintf(&b, "s%d += %d\n", local, n+local+1)
								}
							}
						}
						b.WriteString("}\n")
					}
					b.WriteString("}\n")
				}
				var sums []string
				for n := 0; n < locals; n++ { sums = append(sums, fmt.Sprintf("s%d", n)) }
				fmt.Fprintf(&b, "return %s\n}\n", strings.Join(sums, "+"))
				out = append(out, kase{fmt.Sprintf("Scale%sL%dB%02d", family, size, count), b.String(), roots})
			}
		}
	}
	return out
}

// appended varies where a literal and its append run. A branch or loop can
// enclose both statements, but cannot separate them. Read each result at
// one or more positions to exercise the cost of the link proof.
func appended() []kase {
	var out []kase
	for _, block := range []string{"Straight", "Branch", "Loop", "Arms", "LoopArms", "Conditional", "Gap"} {
		for _, shape := range [][2]int{{1, 1}, {1, 4}, {2, 2}, {4, 1}, {5, 1}} {
			lists, reads := shape[0], shape[1]
			var b strings.Builder
			b.WriteString("package p\nfunc F(i, v int) int {\ns := 0\n")
			switch block {
			case "Branch":
				b.WriteString("if v > 0 {\n")
			case "Loop", "LoopArms":
				b.WriteString("for j := 0; j < 2; j++ {\n")
			}
			read := func(n int) {
				if block == "LoopArms" {
					fmt.Fprintf(&b, "if v > %d {\n", n)
					defer b.WriteString("}\n")
				}
				for r := 0; r < reads; r++ {
					fmt.Fprintf(&b, "s += a%d[i + %d]\n", n, r)
				}
			}
			for n := 0; n < lists; n++ {
				if block == "Arms" {
					fmt.Fprintf(&b, "if v > %d {\n", n)
				}
				fmt.Fprintf(&b, "a%d := []int{v, %d}\n", n, n)
				switch block {
				case "Conditional":
					fmt.Fprintf(&b, "if v > %d {\n", n)
				case "Gap":
					b.WriteString("s += v\n")
				}
				fmt.Fprintf(&b, "a%d = append(a%d, v + %d)\n", n, n, n)
				if block == "Conditional" {
					b.WriteString("}\n")
				}
				if block == "Arms" {
					read(n)
					b.WriteString("}\n")
				}
			}
			for n := 0; block != "Arms" && n < lists; n++ {
				read(n)
			}
			if block == "Branch" || block == "Loop" || block == "LoopArms" {
				b.WriteString("}\n")
			}
			b.WriteString("return s\n}\n")
			name := fmt.Sprintf("Append%sL%dR%d", block, lists, reads)
			out = append(out, kase{name, b.String(), []string{"F"}})
		}
	}
	return out
}

// reads puts one to eight conditional reads in a row, with no loop (#625):
// of a parameter, of a local literal after a store that the next one replaces,
// and of a field of a slice of structs.
func reads() []kase {
	var out []kase
	for _, src := range []string{"Param", "Lit", "Pt"} {
		for count := 1; count <= 8; count++ {
			var b strings.Builder
			b.WriteString("package p\n")
			params, read := "a []int, j, v int", "a[j]"
			switch src {
			case "Lit":
				params = "j, v int"
			case "Pt":
				b.WriteString("type Point struct{ X, Y int }\n")
				params, read = "a []Point, j, v int", "a[j].X"
			}
			fmt.Fprintf(&b, "func F(%s) int {\n", params)
			if src == "Lit" {
				b.WriteString("a := []int{v, 0, v + 1}\n")
				// The first value is dead in the output, which made the
				// proof of five reads too dear.
				b.WriteString("s := 1\ns = 0\n")
			} else {
				b.WriteString("s := 0\n")
			}
			for n := 0; n < count; n++ {
				fmt.Fprintf(&b, "if v > %d {\ns += %s\n}\n", n, read)
			}
			b.WriteString("return s\n}\n")
			out = append(out, kase{fmt.Sprintf("Reads%sB%d", src, count), b.String(), []string{"F"}})
		}
	}
	return out
}

// branchReads puts a branch that reads by index before or after a loop or a
// second branch that does (#625).
func branchReads() []kase {
	const branch = "if j > 0 {\ns = xs[j]\n} else {\ns = xs[0]\n}\n"
	const loop = "for k := 0; k < 2; k++ {\nif xs[k] > 0 {\ns = s + 1\n}\n}\n"
	shapes := []struct{ name, body string }{
		{"Loop", branch + loop},
		{"TwiceLoop", branch + branch + loop},
		{"AfterLoop", loop + branch},
		{"NoElseLoop", "if j > 0 {\ns = xs[j]\n}\n" + loop},
		{"Range", branch + "for _, x := range xs {\nif x > 0 {\ns = s + xs[j]\n}\n}\n"},
		{"Read", branch + "if xs[1] > 0 {\ns = s + xs[j]\n}\n"},
		{"LoopElse", branch + "for k := 0; k < 2; k++ {\nif xs[k] > 0 {\ns = s + xs[j]\n} else {\ns = s - xs[k]\n}\n}\n"},
	}
	var out []kase
	for _, shape := range shapes {
		src := "package p\nfunc F(xs []int, j int) int {\ns := 0\n" + shape.body + "return s\n}\n"
		out = append(out, kase{"BranchRead" + shape.name, src, []string{"F"}})
	}
	return out
}

// Vary how an error is made and returned, then test nil on either side
// of each comparison. The second group reads the result of a helper.
func errorValues() []kase {
	var out []kase
	add := func(name, src string) { out = append(out, kase{"Error" + name, "package p\n" + src, []string{"F"}}) }
	for _, source := range []struct{ name, imports, value string }{
		{"Param", "", "e"}, {"New", `import "errors"`, `errors.New(s)`}, {"Wrap", `import "fmt"`, `fmt.Errorf("%w: failed", e)`},
	} {
		for _, result := range []struct{ name, ty, value, zero string }{
			{"Single", "error", source.value, "nil"},
			{"Pair", "(int, error)", "n, " + source.value, "0, nil"},
			{"First", "(error, bool)", source.value + ", true", "nil, false"},
			{"Panic", "(int, error)", "8/n, " + source.value, "0, nil"},
		} {
			for _, branch := range []string{"", "Branch"} {
				body := "return " + result.value
				if branch != "" {
					body = "if e == nil {return " + result.zero + "}\n" + body
				}
				add(source.name+result.name+branch, fmt.Sprintf("%s\nfunc F(n int, s string, e error) %s {\n%s\n}\n", source.imports, result.ty, body))
			}
		}
	}
	for _, helper := range []string{"Direct", "Call", "Pair", "Panic"} {
		for _, op := range []string{"==", "!="} {
			for _, side := range []string{"Left", "Right"} {
				for _, use := range []string{"Test", "Branch"} {
					test := "nil " + op + " e"
					if side == "Right" {
						test = "e " + op + " nil"
					}
					h, bind := "", "e := err\n"
					switch helper {
					case "Call":
						h = "func H(e error) error {return e}\n"
						bind = "e := H(err)\n"
					case "Pair", "Panic":
						v := "n"
						if helper == "Panic" {
							v = "8/n"
						}
						h = "func H(e error, n int) (int, error) {return " + v + ", e}\n"
						bind = "_, e := H(err,n)\n"
					}
					ret := "bool {return " + test + "}"
					if use == "Branch" {
						ret = "int {if " + test + " {return n}\nreturn 0}"
					}
					name := helper + map[string]string{"==": "Eq", "!=": "Ne"}[op] + side + use
					add(name, h+"func F(err error, n int) "+strings.Replace(ret, "{", "{\n"+bind, 1)+"\n")
				}
			}
		}
	}
	// The most branches of each kind that the size limit admits. The proof
	// must not take one path for each combination of them.
	const pair, newError = "(int, error)", `import "errors"` + "\n"
	for _, c := range []struct {
		name               string
		count              int
		before, result     string
		start, branch, end string
	}{
		{"Return", 15, "", "error", "", "if p# {return e}", "return nil"},
		{"ReturnNew", 11, newError, "error", "", `if p# {return errors.New("#")}`, "return e"},
		{"Set", 10, "", "error", "var r error", "if p# {r = e}", "return r"},
		{"Clear", 11, "", "error", "", "if p# {e = nil}", "return e"},
		{"ReturnPair", 8, "", pair, "", "if p# {return #, e}", "return n, nil"},
		{"ReturnNewPair", 7, newError, pair, "", `if p# {return #, errors.New("#")}`, "return n, nil"},
		{"ReturnPanic", 2, "", pair, "", "if p# {return 8/n, e}", "return n, nil"},
		{"SetPair", 5, newError, pair, "x := 0", "if p# {\nx = #\ne = errors.New(\"#\")\n}", "return x, e"},
		{"ReturnCall", 7, "func H(e error) error {return e}\n", "error", "", "if p# {return H(e)}", "return nil"},
		{"Chain", 1, "func H(n int, b bool, e error) (int, error) {\nif b {return 0, e}\nreturn n, nil\n}\n", pair, "s := 0",
			"v#, e# := H(n, p#, e)\nif e# != nil {return s, e#}\ns += v#", "return s, nil"},
	} {
		body, params := c.start+"\n", "n int, e error"
		for n := 0; n < c.count; n++ {
			body += strings.ReplaceAll(c.branch, "#", strconv.Itoa(n)) + "\n"
			params += fmt.Sprintf(", p%d bool", n)
		}
		add(fmt.Sprintf("Many%s%d", c.name, c.count), fmt.Sprintf("%sfunc F(%s) %s {\n%s%s\n}\n", c.before, params, c.result, body, c.end))
	}
	return out
}

// all lists every case: the grid of specs, then the fixed shapes.
func all() []kase {
	var out []kase
	add := func(s spec) {
		if s.valid() {
			roots := []string{"F"}
			if s.helper {
				roots = append(roots, "H")
			}
			out = append(out, kase{s.name(), s.source(), roots})
		}
	}
	for depth := 1; depth <= 5; depth++ {
		for _, leaf := range []string{"Int", "Str", "Bool", "Pt", "Nest"} {
			uses := []string{""}
			if leaf == "Pt" || leaf == "Nest" {
				uses = []string{"Field", "Copy", "Meth", "IMeth"}
			}
			for _, use := range uses {
				for _, literal := range []bool{false, true} {
					for _, palias := range []bool{false, true} {
						for _, alias := range []bool{false, true} {
							for _, helper := range []bool{false, true} {
								for _, loop := range []string{"", "counted", "range"} {
									for writes := 0; writes <= 2; writes++ {
										if !keep(leaf, literal, palias, alias, helper, writes) {
											continue
										}
										add(spec{depth, leaf, use, literal, alias, palias, helper, loop, writes})
									}
								}
							}
						}
					}
				}
			}
		}
	}
	out = append(out, appended()...)
	out = append(out, errorValues()...)
	out = append(append(append(append(append(append(append(out, mixed()...), branches()...), fixed...), comparisons()...), sequential()...), conditionLoops()...), scaling()...)
	return append(append(append(append(out, reads()...), branchReads()...), structNests()...), structLimits()...)
}

type result struct {
	name, status, detail string
}

// These families must keep their roots, not just compile an emitted helper.
// In particular, a refusal must not hide a loss of main's dead-arm proofs.
func requiresRoot(name string) bool {
	if strings.HasPrefix(name, "Append") {
		return !strings.HasPrefix(name, "AppendConditional") && !strings.HasPrefix(name, "AppendGap") &&
			!strings.Contains(name, "L5R")
	}
	return strings.HasPrefix(name, "Error") || strings.HasPrefix(name, "Compare") || strings.HasPrefix(name, "Sequential") ||
strings.HasPrefix(name, "Conditions") || strings.HasPrefix(name, "Scale") ||
		strings.HasPrefix(name, "Reads") || strings.HasPrefix(name, "BranchRead") ||
		strings.HasPrefix(name, "Struct")
}

func main() {
	only, err := regexp.Compile(os.Getenv("TOLEAN_ENUMERATE_ONLY"))
	if err != nil {
		fmt.Fprintln(os.Stderr, err)
		os.Exit(2)
	}
	var cases []kase
	for _, c := range all() {
		if !only.MatchString(c.name) {
			continue
		}
		if os.Getenv("TOLEAN_ENUMERATE_LIST") == "1" {
			fmt.Println(c.name)
			continue
		}
		cases = append(cases, c)
	}
	if os.Getenv("TOLEAN_ENUMERATE_LIST") == "1" {
		return
	}
	jobs := 2
	if n, err := strconv.Atoi(os.Getenv("TOLEAN_ENUMERATE_JOBS")); err == nil && n > 0 {
		jobs = n
	}
	root, err := filepath.Abs("../..")
if baseline := os.Getenv("TOLEAN_ENUMERATE_ROOT"); baseline != "" {
	root, err = filepath.Abs(baseline)
}
	if err != nil {
		fmt.Fprintln(os.Stderr, err)
		os.Exit(2)
	}
	results := make([]result, len(cases))
	work := make(chan int)
	var wg sync.WaitGroup
	for j := 0; j < jobs; j++ {
		wg.Add(1)
		go func() {
			defer wg.Done()
			for i := range work {
				results[i] = check(root, cases[i])
if requiresRoot(cases[i].name) && (results[i].status == "refused" || results[i].status == "untranslated") {
	results[i].status = "LOST"
	results[i].detail = "required root has no certificate: " + results[i].detail
}
				r := results[i]
				fmt.Printf("%-32s %s %s\n", r.name, r.status, firstLine(r.detail))
			}
		}()
	}
	for i := range cases {
		work <- i
	}
	close(work)
	wg.Wait()
	counts := map[string]int{}
checked := 0
required := 0
	var failed []result
	for _, r := range results {
		counts[r.status]++
if requiresRoot(r.name) {
	required++
}
if strings.HasPrefix(r.detail, "certified ") {
checked++
}
if r.status == "FAILED" || r.status == "INVALID" || r.status == "LOST" {
			failed = append(failed, r)
		}
	}
	keys := []string{}
	for k := range counts {
		keys = append(keys, k)
	}
	sort.Strings(keys)
	fmt.Printf("\n%d cases:", len(results))
	for _, k := range keys {
		fmt.Printf(" %s %d", k, counts[k])
	}
	fmt.Println()
fmt.Printf("Lean-checked certificates: %d; admitted-but-failing: %d\n", checked, counts["FAILED"])
fmt.Printf("Required roots: %d; required-root losses: %d\n", required, counts["LOST"])
	for _, r := range failed {
		fmt.Printf("\n%s %s\n%s\n", r.status, r.name, r.detail)
	}
	if len(failed) > 0 {
		os.Exit(1)
	}
}

func firstLine(s string) string {
	s, _, _ = strings.Cut(strings.TrimSpace(s), "\n")
	return s
}

func check(root string, s kase) result {
	r := result{name: s.name}
	dir, err := os.MkdirTemp("", "tolean-enumerate-")
	if err != nil {
		return result{r.name, "INVALID", err.Error()}
	}
	defer os.RemoveAll(dir)
	src := filepath.Join(dir, "p.go")
	text := s.source
	if err := os.WriteFile(src, []byte(text), 0o644); err != nil {
		return result{r.name, "INVALID", err.Error()}
	}
	if out, err := exec.Command("gofmt", "-e", src).CombinedOutput(); err != nil {
		return result{r.name, "INVALID", string(out) + text}
	}
	module := filepath.Join(dir, "Repro.lean")
	args := []string{}
	for _, root := range s.roots {
		args = append(args, "--root", root)
	}
args = append(args, module, "Repro", "p.go")
// Keep the source path in generated headers stable so certcheck can
// reuse a kernel-checked certificate, independent of this temporary directory.
translate := func(prefix ...string) ([]byte, error) {
cmd := exec.Command(filepath.Join(root, ".lake/build/bin/tolean"), append(prefix, args...)...)
cmd.Dir = dir
return cmd.CombinedOutput()
}
	// A form that the translation refuses is outside the certificate.
out, err := translate("translate-go")
	if err != nil {
		if exit, ok := err.(*exec.ExitError); ok && exit.ExitCode() == 1 && !strings.Contains(string(out), "uncaught exception") {
			return result{r.name, "untranslated", string(out)}
		}
		return result{r.name, "INVALID", string(out) + "\n" + text}
	}
out, err = translate("translate-go", "--certify")
	if err != nil {
		if strings.Contains(string(out), "there is no function to certify") {
			return result{r.name, "refused", reason(string(out))}
		}
		return result{r.name, "INVALID", string(out) + "\n" + text}
	}
	manifest, err := os.ReadFile(module + ".chain.json")
	if err != nil {
		return result{r.name, "INVALID", err.Error()}
	}
	var m struct {
		Nodes []struct {
			ID string `json:"id"`
		} `json:"nodes"`
	}
	if err := json.Unmarshal(manifest, &m); err != nil {
		return result{r.name, "INVALID", err.Error()}
	}
	certified := []string{}
rootCertified := false
	for _, n := range m.Nodes {
		if name, ok := strings.CutPrefix(n.ID, "certificate:"); ok {
			certified = append(certified, name)
rootCertified = rootCertified || name == "F"
		}
	}
if requiresRoot(r.name) && !rootCertified {
return result{r.name, "LOST", "required root F has no certificate in the manifest"}
}
if err := certcheck.Compile(root, module, filepath.Join(dir, "ReproCert.lean"), ""); err != nil {
		return result{r.name, "FAILED", err.Error() + "\n" + text}
	}
	status := "compiled"
if !rootCertified {
		status = "refused"
	}
	return result{r.name, status, "certified " + strings.Join(certified, ", ") + "; " + reason(string(out))}
}

// reason picks the refusal of F out of the generator's output.
func reason(out string) string {
	for _, l := range strings.Split(out, "\n") {
		if strings.Contains(l, "F") && (strings.Contains(l, "only") || strings.Contains(l, "refus") || strings.Contains(l, "no ")) {
			return strings.TrimSpace(l)
		}
	}
	return ""
}
