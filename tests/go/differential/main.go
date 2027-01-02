// Command differential checks the Go interpreter of tolean/Go/Spec/Eval.lean
// against Go itself, on random programs.
//
// Every claim of translate_sound holds relative to the interpreter, so the
// interpreter is trusted. This check is evidence that it means what Go means.
// It writes random pure functions of the proved subset, then runs each one
// with random arguments in four ways, and requires that all of them give the
// value that `go run` prints, or the same kind of panic:
//
//   - the interpreter, Eval.runIn, on the functions as tolean parses them;
//   - the interpreter over the store, Run.run;
//   - the IR that Pure.translateFuncs produces, through IR.runIn;
//   - the Lean code that `tolean translate-go` prints, compiled by Lean.
//
// It also requires that Pure.translateFuncs accepts every generated function.
// A refusal means that the generator left the proved subset, or that the
// subset shrank, and both need a look.
//
// The generator covers the subset as docs/go/README.md describes it: int,
// int64, bool and string values; wrapping +, - and *; / and %, which panic on
// a zero divisor; the orders on integers; == and != on every type; &&, || and
// !; string concatenation; locals declared with := and var; =, +=, -=, *=,
// /=, %=, ++ and --; if statements that change locals or return, with and
// without an init statement; expression switches with and without a tag, an
// init statement, several values in a case and a default anywhere, that
// change locals or return, and break in a clause; an if or a switch with an
// init statement that returns, followed by more code; counted loops anywhere but
// inside another loop, with a break or a continue under a test of the index,
// and with literal bounds or bounds that read the length of a string, and
// condition-only loops for i < b { …; i++ } with a break, and range loops
// for _, e := range s, s[k:] and s[:], for i := range s and for range s over a slice local, with a break
// or a continue; calls
// of functions declared earlier; package-level constants, typed and
// untyped, alone and in groups, and package-level variables that no
// function changes; a struct type per program, with locals from
// positional, keyed and empty literals, field reads and field writes,
// calls of methods with a value receiver that read a field; and
// calls of methods with a pointer receiver that change a field, on a struct
// local, on p := &S{…} and on p := NewS(…); and
// slice locals of the basic types from literals, `var xs []T` and
// make([]T, 0, c), with xs = append(xs, …), len(xs), xs[i] and xs[a:][i],
// which panic when i or a is out of range, and slices of slices [][]T from
// literals of literals and `var`, with append, xss[i] = []T{…}, len(xss) and
// xss[i][j]. A
// function that may panic is called only
// where the subset allows it: alone after :=, =, var or return. Go's main
// recovers each panic and prints its message. The generator also writes
// len(s), the byte s[i] converted to int or int64, which panics when i is out
// of range, and the orders of strings. Functions may have several results,
// which `return` gives as values or as a call; `a, b := …` and `a, b = …`
// take them from a call that cannot panic or from as many values, with blank
// names. When the subset grows, add the new construct here too.
//
// Run it from tests/go after `lake build`:
//
//	go run ./differential
//
// Set TOLEAN_SEED to repeat a run, and TOLEAN_PROGRAMS to run more programs.
// Set TOLEAN_KEEP=1 to keep the generated files. The check prints where they
// are.
package main

import (
	"fmt"
	"math"
	"math/rand"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"strconv"
	"strings"
	"time"

	"tolean/tests/go/internal/certcheck"
	"tolean/tests/go/internal/panickind"
)

const tolean = "../../.lake/build/bin/tolean"

const callsPerFunction = 5

type ty int

const (
	tInt ty = iota
	tInt64
	tBool
	tString
)

var allTypes = []ty{tInt, tInt64, tBool, tString}

func (t ty) String() string {
	return [...]string{"int", "int64", "bool", "string"}[t]
}

func (t ty) isInt() bool { return t == tInt || t == tInt64 }

// results is every result of f, in order.
func (f fn) results() []ty { return append([]ty{f.result}, f.more...) }

// resultText is the result list of f's declaration.
func (f fn) resultText() string {
	if len(f.more) == 0 {
		return f.result.String()
	}
	parts := make([]string, 0, 1+len(f.more))
	for _, t := range f.results() {
		parts = append(parts, t.String())
	}
	return "(" + strings.Join(parts, ", ") + ")"
}

// tStruct is the type of a local that holds the program's struct.
const tStruct ty = -1

// tSlice is the type of a local that holds a slice. Its elem field is the
// type of the elements.
const tSlice ty = -2

type local struct {
	name string
	t    ty
	// The element type of a slice.
	elem ty
	// A slice of slices of elem.
	nested  bool
	// A pointer to a struct that nothing else points to.
	pointer bool
	used    bool
	mutable bool
}

type fn struct {
	name   string
	params []ty
	result ty
	// The results after the first, for a function with several results.
	more []ty
	// The body divides, or calls a function that may panic, so a call of it
	// may panic.
	panics bool
}

type gen struct {
	r      *rand.Rand
	out    strings.Builder
	indent int
	// The functions of the current program that a body may call.
	callable []fn
	// The locals in scope, innermost last.
	locals []*local
	// The constants of the program being written.
	consts []*constant
	// The name and field types of the program's struct type, if any.
	structName   string
	structFields []ty
	// The fields that a method SGj of the struct type S reads, by index.
	structMethods []int
	// The program has pointers: the methods SPj, SVj and SRj of the struct
	// type S, whose receiver is a pointer, and the function NewS.
	pointers bool
	next          int
	// Inside a loop, a string assignment reads no string local and calls
	// nothing, so that a string cannot double on each iteration.
	inLoop, literalStrings bool
	// The function being written divides or calls a function that may panic.
	panics bool
	// The only kind of panic that the checks of the expression being written
	// may have. Go leaves the order of two operands open, so the subset
	// refuses two whose panics have different kinds (Pure.anyOrder).
	only kind
	// The results of the function being written.
	results []ty
	// The expression being written is the right operand of && or ||, or a part
	// of a switch header, where the subset refuses a division and an index.
	noDivide bool
}

func (g *gen) line(format string, args ...any) {
	g.out.WriteString(strings.Repeat("\t", g.indent))
	fmt.Fprintf(&g.out, format, args...)
	g.out.WriteString("\n")
}

// kind is the kind of a run-time panic.
type kind int

const (
	anyKind kind = iota
	index
	sliceBound
	divide
)

// allows reports whether the expression being written may have a check that
// panics with k.
func (g *gen) allows(k kind) bool { return g.only == anyKind || g.only == k }

// operands writes the operands of one operation, call, literal or
// statement. Their checks have one kind. The check of the operation itself
// comes after them, so it may have another kind.
func (g *gen) operands(write func()) {
	only := g.only
	if only == anyKind {
		g.only = index + kind(g.pick(3))
	}
	write()
	g.only = only
}

func (g *gen) fresh() string {
	g.next++
	return fmt.Sprintf("v%d", g.next)
}

func (g *gen) pick(n int) int { return g.r.Intn(n) }

func (g *gen) chance(p float64) bool { return g.r.Float64() < p }

func (g *gen) visible(t ty, mutable bool) []*local {
	var out []*local
	for _, l := range g.locals {
		if l.t == t && (!mutable || l.mutable) {
			out = append(out, l)
		}
	}
	return out
}

var words = []string{"", "a", "ab", "Go", "xyz", "lean", "é", "日本"}

func (g *gen) literal(t ty) string {
	switch t {
	case tBool:
		return [...]string{"true", "false"}[g.pick(2)]
	case tString:
		return strconv.Quote(words[g.pick(len(words))])
	default:
		return strconv.Itoa(g.pick(1001))
	}
}

// constant is a package-level constant. An untyped one holds an integer,
// and it can stand for an int or an int64.
type constant struct {
	name    string
	t       ty
	untyped bool
}

// constants writes the package-level constants of one program, alone or in
// a group. Their integers are small, so that -C cannot overflow.
func (g *gen) constants(p int) {
	g.consts = nil
	n := g.pick(4)
	if n == 0 {
		return
	}
	grouped := g.chance(0.5)
	if grouped {
		g.line("const (")
		g.indent++
	}
	for j := range n {
		c := &constant{name: fmt.Sprintf("P%dK%d", p, j), t: allTypes[g.pick(len(allTypes))]}
		value := g.literal(c.t)
		if c.t.isInt() && g.chance(0.3) {
			value = "-" + value
		}
		decl := c.name + " " + c.t.String() + " = " + value
		if c.t.isInt() && g.chance(0.4) {
			c.untyped = true
			decl = c.name + " = " + value
		}
		// A constant expression: iota, or the constant before it of the
		// same type, under operators. Go evaluates it exactly.
		// The fixed certificate sample leaves them out, so that its programs
		// and its expected failures stay those of the generator before them.
		if j > 0 && os.Getenv("TOLEAN_CERTIFY_ONLY") != "1" && g.chance(0.5) {
			prev := g.consts[j-1]
			same := prev.t == c.t && prev.untyped == c.untyped
			var expr string
			switch {
			case c.t.isInt() && same && g.chance(0.5):
				expr = fmt.Sprintf("(%s%%97 - iota) << %d", prev.name, g.pick(3))
			case c.t.isInt():
				expr = fmt.Sprintf("iota*%d - (%s)/3", 1+g.pick(5), value)
			case c.t == tString && same:
				expr = prev.name + " + \"x\""
			case c.t == tBool && same:
				expr = "!" + prev.name + " || iota > 2"
			}
			if expr != "" {
				if c.untyped {
					decl = c.name + " = " + expr
				} else {
					decl = c.name + " " + c.t.String() + " = " + expr
				}
			}
		}
		if grouped {
			g.line("%s", decl)
		} else {
			g.line("const %s", decl)
		}
		g.consts = append(g.consts, c)
	}
	if grouped {
		g.indent--
		g.line(")")
	}
	g.line("")
	g.variables(p)
}

// variables writes package-level variables that no function changes, alone
// or in a group. The proved path reads them as constants. A variable without
// a type and with an integer literal is an int.
func (g *gen) variables(p int) {
	n := g.pick(3)
	if n == 0 {
		return
	}
	grouped := g.chance(0.5)
	if grouped {
		g.line("var (")
		g.indent++
	}
	for j := range n {
		c := &constant{name: fmt.Sprintf("p%dv%d", p, j), t: allTypes[g.pick(len(allTypes))]}
		value := g.literal(c.t)
		if c.t.isInt() && g.chance(0.3) {
			value = "-" + value
		}
		var decl string
		switch g.pick(3) {
		case 0:
			decl = c.name + " " + c.t.String()
		case 1:
			decl = c.name + " " + c.t.String() + " = " + value
		default:
			if c.t == tInt64 {
				c.t = tInt
			}
			decl = c.name + " = " + value
		}
		if grouped {
			g.line("%s", decl)
		} else {
			g.line("var %s", decl)
		}
		g.consts = append(g.consts, c)
	}
	if grouped {
		g.indent--
		g.line(")")
	}
	g.line("")
}

// structType declares the program's struct type, or none. Its fields are
// F0, F1, … with basic types.
func (g *gen) structType(p int) {
	g.structName, g.structFields, g.structMethods, g.pointers = "", nil, nil, false
	if g.chance(0.4) {
		return
	}
	g.structName = fmt.Sprintf("P%dS", p)
	g.line("type %s struct {", g.structName)
	for j := range 1 + g.pick(3) {
		t := allTypes[g.pick(len(allTypes))]
		g.structFields = append(g.structFields, t)
		g.line("\tF%d %s", j, t)
	}
	g.line("}")
	g.line("")
	// Methods with a value receiver, each reading a field: SGj returns Fj, or
	// twice Fj for an int, through a receiver that it changes. The names differ
	// across the package, because the subset calls only a method whose name
	// one type declares.
	for j, t := range g.structFields {
		if !g.chance(0.5) {
			continue
		}
		g.structMethods = append(g.structMethods, j)
		g.line("func (r %s) %sG%d() %s {", g.structName, g.structName, j, t)
		if t == tInt {
			g.line("\tr.F%d = r.F%d * 2", j, j)
		}
		g.line("\treturn r.F%d", j)
		g.line("}")
		g.line("")
	}
	// Certificates have no theorem for pointers yet.
	if os.Getenv("TOLEAN_CERTIFY_ONLY") != "1" && g.chance(0.6) {
		g.pointerMethods()
	}
}

// pointerMethods declares the methods with a pointer receiver, and NewS,
// which returns a pointer to a new struct. For each field, SPj changes it and
// returns its old value, SVj calls SPj and has no result, and SRj reads it.
func (g *gen) pointerMethods() {
	g.pointers = true
	n := g.structName
	for j, t := range g.structFields {
		g.line("func (r *%s) %sP%d(x %s) %s {", n, n, j, t, t)
		g.line("\told := r.F%d", j)
		switch {
		case t.isInt() && g.chance(0.3):
			g.line("\tif x > old {")
			g.line("\t\tr.F%d++", j)
			g.line("\t\treturn x")
			g.line("\t}")
			g.line("\tr.F%d -= x", j)
		case t.isInt() && g.chance(0.5), t == tString && g.chance(0.5):
			g.line("\tr.F%d += x", j)
		default:
			g.line("\tr.F%d = x", j)
		}
		g.line("\treturn old")
		g.line("}")
		g.line("")
		g.line("func (r *%s) %sV%d(x %s) {", n, n, j, t)
		switch g.pick(3) {
		case 0:
			g.line("\tr.%sP%d(x)", n, j)
		case 1:
			g.line("\ty := r.%sP%d(x)", n, j)
			g.line("\tif y != x {")
			g.line("\t\tr.%sP%d(y)", n, j)
			g.line("\t}")
		default:
			g.line("\tif r.F%d == x {", j)
			g.line("\t\treturn")
			g.line("\t}")
			g.line("\tr.F%d = r.%sP%d(x)", j, n, j)
		}
		g.line("}")
		g.line("")
		g.line("func (r *%s) %sR%d() %s { return r.F%d }", n, n, j, t, j)
		g.line("")
	}
	g.line("func New%s(x %s) *%s {", n, g.structFields[0], n)
	if g.chance(0.5) {
		g.line("\treturn &%s{F0: x}", n)
	} else {
		g.line("\tr := &%s{}", n)
		g.line("\tr.%sV0(x)", n)
		g.line("\treturn r")
	}
	g.line("}")
	g.line("")
}

// pointerRoots is the names of the declarations of pointerMethods.
func (g *gen) pointerRoots() []string {
	var out []string
	for j := range g.structFields {
		for _, m := range []string{"P", "V", "R"} {
			out = append(out, fmt.Sprintf("%s.%s%s%d", g.structName, g.structName, m, j))
		}
	}
	return append(out, "New"+g.structName)
}

// changingCall returns a call that changes a struct local, through its
// address or through a pointer, and the type of its result.
func (g *gen) changingCall() (string, ty, bool) {
	ss := g.visible(tStruct, false)
	if !g.pointers || g.inLoop || len(ss) == 0 {
		return "", 0, false
	}
	j := g.pick(len(g.structFields))
	t := g.structFields[j]
	e, _ := g.expr(t, 2)
	return fmt.Sprintf("%s.%sP%d(%s)", ss[g.pick(len(ss))].name, g.structName, j, e), t, true
}

// pointerStmt writes a statement that calls a method with a pointer receiver.
func (g *gen) pointerStmt() bool {
	e, t, ok := g.changingCall()
	if !ok {
		return false
	}
	switch g.pick(4) {
	case 0:
		g.line("%s", e)
	case 1:
		g.line("%s", strings.Replace(e, g.structName+"P", g.structName+"V", 1))
	case 2:
		if vs := g.visible(t, true); len(vs) > 0 {
			g.line("%s = %s", vs[g.pick(len(vs))].name, e)
			return true
		}
		fallthrough
	default:
		l := g.declare(t)
		g.line("%s := %s", l.name, e)
	}
	return true
}

// fields returns the fields `v.Fj` of type t of the struct locals in scope.
func (g *gen) fields(t ty) []string {
	var out []string
	for _, l := range g.locals {
		if l.t != tStruct {
			continue
		}
		for j, ft := range g.structFields {
			if ft == t {
				out = append(out, fmt.Sprintf("%s.F%d", l.name, j))
			}
		}
		for _, j := range g.structMethods {
			if g.structFields[j] == t {
				out = append(out, fmt.Sprintf("%s.%sG%d()", l.name, g.structName, j))
			}
		}
		if g.pointers {
			for j, ft := range g.structFields {
				if ft == t {
					out = append(out, fmt.Sprintf("%s.%sR%d()", l.name, g.structName, j))
				}
			}
		}
	}
	return out
}

// structLocal declares a local of the program's struct type from a
// positional, keyed (perhaps leaving out fields) or empty literal, or with `var v S` and no value, then
// sets one of its fields, which also uses it.
func (g *gen) structLocal() {
	if g.structName == "" {
		return
	}
	var lit string
	if g.pointers && g.chance(0.3) {
		e, _ := g.expr(g.structFields[0], 1)
		l := &local{name: g.fresh(), t: tStruct, used: true, pointer: true}
		g.line("%s := New%s(%s)", l.name, g.structName, e)
		g.locals = append(g.locals, l)
		g.setField(l)
		return
	}
	switch g.pick(4) {
	case 3:
		// No literal, so that no local is read and left unused.
		l := &local{name: g.fresh(), t: tStruct, used: true}
		g.line("var %s %s", l.name, g.structName)
		g.locals = append(g.locals, l)
		g.setField(l)
		return
	case 0:
		lit = g.structName + "{}"
	default:
		keyed := g.chance(0.5)
		// The keys may come in another order when no value can panic.
		shuffled := keyed && g.chance(0.5)
		saved := g.noDivide
		g.noDivide = g.noDivide || shuffled
		var parts []string
		value := g.values()
		for j, t := range g.structFields {
			// A keyed literal may leave out a field, which gets its zero value.
			if keyed && g.chance(0.3) {
				continue
			}
			e, _ := value(t, 1)
			if keyed {
				e = fmt.Sprintf("F%d: %s", j, e)
			}
			parts = append(parts, e)
		}
		g.noDivide = saved
		if shuffled {
			g.r.Shuffle(len(parts), func(i, j int) { parts[i], parts[j] = parts[j], parts[i] })
		}
		lit = g.structName + "{" + strings.Join(parts, ", ") + "}"
	}
	l := &local{name: g.fresh(), t: tStruct, used: true}
	if g.pointers && g.chance(0.4) {
		l.pointer = true
		lit = "&" + lit
	}
	g.line("%s := %s", l.name, lit)
	g.locals = append(g.locals, l)
	g.setField(l)
}

// setField writes `v.Fj = e` for the struct local l.
func (g *gen) setField(l *local) {
	j := g.pick(len(g.structFields))
	e, _ := g.expr(g.structFields[j], 2)
	g.line("%s.F%d = %s", l.name, j, e)
}

// leaf returns a constant expression of type t: a literal, or a constant
// or unchanged variable of the package.
func (g *gen) leaf(t ty) string {
	var fit []*constant
	for _, c := range g.consts {
		if c.t == t || (c.untyped && t.isInt()) {
			fit = append(fit, c)
		}
	}
	if len(fit) > 0 && g.chance(0.4) {
		return fit[g.pick(len(fit))].name
	}
	return g.literal(t)
}

// expr returns an expression of type t, and whether Go reads it as a
// constant. Two constant operands of an arithmetic operator would make Go
// fold them at compile time, where overflow is an error, so the generator
// never writes one.
// The types that every generated file declares over predeclared types. A
// conversion to one and back keeps the value.
var namedInts = [2]string{"Count", "Wide"}

const namedBool = "Flag"

const namedTypes = "type Count int\n\ntype Wide = int64\n\ntype Flag bool\n"

func (g *gen) expr(t ty, depth int) (string, bool) {
	if t == tString && g.literalStrings {
		if depth > 0 && g.chance(0.3) {
			a, _ := g.expr(t, depth-1)
			b, _ := g.expr(t, depth-1)
			return "(" + a + " + " + b + ")", true
		}
		return g.literal(t), true
	}
	// A conversion to a type of the package and back keeps the value.
	if depth > 0 && t != tString && g.chance(0.1) {
		// Go evaluates a conversion of a constant when it compiles, so
		// only a value that is not constant is converted.
		e, isConst := g.expr(t, depth-1)
		if isConst {
			return e, true
		}
		switch t {
		case tBool:
			return "(" + namedBool + "(" + e + ") == " + namedBool + "(true))", false
		case tInt:
			return "int(" + namedInts[g.pick(2)] + "(" + e + "))", false
		default:
			return "int64(" + namedInts[g.pick(2)] + "(" + e + "))", false
		}
	}
	vars := g.visible(t, false)
	if depth <= 0 || g.chance(0.3) {
		if !g.noDivide && g.chance(0.2) {
			if e, ok := g.sliceIndex(t, depth); ok {
				return e, false
			}
		}
		if fs := g.fields(t); len(fs) > 0 && g.chance(0.3) {
			return fs[g.pick(len(fs))], false
		}
		if len(vars) > 0 && g.chance(0.7) {
			l := vars[g.pick(len(vars))]
			l.used = true
			return l.name, false
		}
		return g.leaf(t), true
	}
	var calls []fn
	for _, f := range g.callable {
		if f.result == t && len(f.more) == 0 {
			calls = append(calls, f)
		}
	}
	var safe []fn
	for _, f := range calls {
		if !f.panics {
			safe = append(safe, f)
		}
	}
	calls = safe
	if len(calls) > 0 && g.chance(0.15) {
		f := calls[g.pick(len(calls))]
		args := make([]string, len(f.params))
		g.operands(func() {
			for i, p := range f.params {
				args[i], _ = g.expr(p, depth-1)
			}
		})
		return fmt.Sprintf("%s(%s)", f.name, strings.Join(args, ", ")), false
	}
	switch t {
	case tInt, tInt64:
		if g.chance(0.1) {
			if e, ok := g.sliceLen(t); ok {
				return e, false
			}
		}
		if g.chance(0.1) {
			a, c := g.expr(tString, depth-1)
			if t == tInt {
				return "len(" + a + ")", c
			}
			return "int64(len(" + a + "))", c
		}
		if !g.noDivide && g.chance(0.15) {
			if e, ok := g.index(t, depth-1); ok {
				return e, false
			}
		}
		if g.chance(0.15) {
			a, c := g.expr(t, depth-1)
			return "-(" + a + ")", c
		}
		ops := []string{"+", "-", "*", "/", "%"}
		if g.noDivide || !g.allows(divide) {
			ops = ops[:3]
		}
		op := ops[g.pick(len(ops))]
		if op == "/" || op == "%" {
			return g.division(t, op, depth-1)
		}
		a, b, ok := g.intOperands(t, depth-1)
		if !ok {
			return a, true
		}
		return "(" + a + " " + op + " " + b + ")", false
	case tString:
		var a, b string
		var ca, cb bool
		g.operands(func() {
			a, ca = g.expr(t, depth-1)
			b, cb = g.expr(t, depth-1)
		})
		return "(" + a + " + " + b + ")", ca && cb
	default:
		// `==` or `!=` on two struct locals, or on one and the zero struct.
		var ss []*local
		for _, l := range g.visible(tStruct, false) {
			// The proved path refuses the comparison of two pointers.
			if !l.pointer {
				ss = append(ss, l)
			}
		}
		if len(ss) > 0 && g.chance(0.15) {
			a := ss[g.pick(len(ss))].name
			b := g.structName + "{}"
			if g.chance(0.5) {
				b = ss[g.pick(len(ss))].name
			}
			op := []string{"==", "!="}[g.pick(2)]
			return "(" + a + " " + op + " " + b + ")", false
		}
		switch g.pick(4) {
		case 0:
			a, c := g.expr(tBool, depth-1)
			return "!(" + a + ")", c
		case 1:
			op := []string{"&&", "||"}[g.pick(2)]
			var a, b string
			var ca, cb bool
			g.operands(func() {
				a, ca = g.expr(tBool, depth-1)
			saved := g.noDivide
			g.noDivide = true
				b, cb = g.expr(tBool, depth-1)
			g.noDivide = saved
			})
			return "(" + a + " " + op + " " + b + ")", ca && cb
		case 2:
			it := []ty{tInt, tInt64}[g.pick(2)]
			op := []string{"<", "<=", ">", ">=", "==", "!="}[g.pick(6)]
			a, b, ok := g.intOperands(it, depth-1)
			if !ok {
				return g.literal(tBool), true
			}
			return "(" + a + " " + op + " " + b + ")", false
		default:
			et := allTypes[g.pick(len(allTypes))]
			op := []string{"==", "!="}[g.pick(2)]
			if et == tString && g.chance(0.5) {
				op = []string{"<", "<=", ">", ">="}[g.pick(4)]
			}
			if et.isInt() {
				a, b, ok := g.intOperands(et, depth-1)
				if !ok {
					return g.literal(tBool), true
				}
				return "(" + a + " " + op + " " + b + ")", false
			}
			var a, b string
			var ca, cb bool
			write := func() {
				a, ca = g.expr(et, depth-1)
				b, cb = g.expr(et, depth-1)
			}
			g.operands(write)
			return "(" + a + " " + op + " " + b + ")", ca && cb
		}
	}
}

// sliceLocal declares a local slice of a basic type, from a literal with up
// to three elements, as `var xs []T`, which is empty, or from
// `make([]T, 0)` or `make([]T, 0, c)`. Then it may append to it: the slice
// is owned, because no other slice or call ever reads it, and set its
// elements.
func (g *gen) sliceLocal() {
	if g.chance(0.25) {
		g.nestedLocal()
		return
	}
	et := allTypes[g.pick(len(allTypes))]
	l := &local{name: g.fresh(), t: tSlice, elem: et}
	if g.chance(0.2) {
		g.line("var %s []%s", l.name, et)
	} else if g.chance(0.2) {
		if g.chance(0.5) {
			g.line("%s := make([]%s, 0)", l.name, et)
		} else {
			g.line("%s := make([]%s, 0, %d)", l.name, et, g.pick(9))
		}
	} else {
		parts := make([]string, g.pick(4))
		// Some elements have keys, which grow, so the zero value fills the gaps.
value := g.values()
		next := 0
		for j := range parts {
parts[j], _ = value(et, 1)
			if g.chance(0.3) {
				next += g.pick(3)
				parts[j] = fmt.Sprintf("%d: %s", next, parts[j])
			}
			next++
		}
		g.line("%s := []%s{%s}", l.name, et, strings.Join(parts, ", "))
	}
	for n := g.pick(3); n > 0; n-- {
		value := g.values()
		parts := make([]string, 1+g.pick(2))
		for j := range parts {
			parts[j], _ = value(et, 1)
		}
		g.line("%s = append(%s, %s)", l.name, l.name, strings.Join(parts, ", "))
	}
	// xs[i] = e sets an element, after the index and the value, and panics
	// when the index is out of range.
	for n := g.pick(3); n > 0; n-- {
		i, v := strconv.Itoa(g.pick(4)), ""
		g.operands(func() {
			if g.chance(0.5) {
				if e, ok := g.nonConst([]ty{tInt, tInt64}[g.pick(2)], 1); ok {
					i = e
				}
			}
			v, _ = g.expr(et, 1)
		})
		g.line("%s[%s] = %s", l.name, i, v)
		g.panics = true
	}
	g.locals = append(g.locals, l)
}

// innerLit returns a literal []T with up to two elements of type et.
// The caller shares value across every element of the enclosing literal, so
// all their checks have one kind.
func (g *gen) innerLit(et ty, value func(ty, int) (string, bool)) string {
	parts := make([]string, g.pick(3))
	for j := range parts {
parts[j], _ = value(et, 1)
	}
	return fmt.Sprintf("[]%s{%s}", et, strings.Join(parts, ", "))
}

// nestedLocal declares a local slice of slices of a basic type, from a
// literal of inner literals or as `var xss [][]T`. Then it may append an
// inner literal and set an element to one; the subset refuses setting an
// element of an inner slice.
func (g *gen) nestedLocal() {
	et := allTypes[g.pick(len(allTypes))]
	l := &local{name: g.fresh(), t: tSlice, elem: et, nested: true}
	if g.chance(0.2) {
		g.line("var %s [][]%s", l.name, et)
	} else {
		parts := make([]string, g.pick(4))
value := g.values()
		for j := range parts {
parts[j] = g.innerLit(et, value)
		}
		g.line("%s := [][]%s{%s}", l.name, et, strings.Join(parts, ", "))
	}
	for n := g.pick(3); n > 0; n-- {
		inner := g.innerLit(et, g.values())
g.line("%s = append(%s, %s)", l.name, l.name, inner)
	}
	for n := g.pick(2); n > 0; n-- {
g.line("%s[%d] = %s", l.name, g.pick(3), g.innerLit(et, g.values()))
		g.panics = true
	}
	g.locals = append(g.locals, l)
}

// nestedSlices returns the slices of slices in scope whose inner elements
// have type t.
func (g *gen) nestedSlices(t ty) []*local {
	var out []*local
	for _, l := range g.locals {
		if l.t == tSlice && l.nested && l.elem == t {
			out = append(out, l)
		}
	}
	return out
}

// slices returns the slice locals in scope whose elements have type t.
func (g *gen) slices(t ty) []*local {
	var out []*local
	for _, l := range g.locals {
		if l.t == tSlice && !l.nested && l.elem == t {
			out = append(out, l)
		}
	}
	return out
}

// sliceLen returns len(xs) of a slice local in scope, as a t.
func (g *gen) sliceLen(t ty) (string, bool) {
	var all []*local
	for _, et := range allTypes {
		all = append(all, g.slices(et)...)
		all = append(all, g.nestedSlices(et)...)
	}
	if len(all) == 0 {
		return "", false
	}
	l := all[g.pick(len(all))]
	l.used = true
	if t == tInt {
		return "len(" + l.name + ")", true
	}
	return "int64(len(" + l.name + "))", true
}

// sliceIndex returns xs[i] of a slice local in scope whose elements have
// type t. It panics when i is out of range.
func (g *gen) sliceIndex(t ty, depth int) (string, bool) {
	if !g.allows(index) {
		return "", false
	}
	// xss[i][j] reads an element of an inner slice; both indexes may panic.
	if ns := g.nestedSlices(t); len(ns) > 0 && g.chance(0.4) {
		l := ns[g.pick(len(ns))]
		l.used = true
		g.panics = true
		return fmt.Sprintf("%s[%d][%d]", l.name, g.pick(3), g.pick(3)), true
	}
	ls := g.slices(t)
	if len(ls) == 0 {
		return "", false
	}
	l := ls[g.pick(len(ls))]
	// Sometimes the index reads xs[a:] or xs[:], whose low bound panics out of
	// range. A computed bound is always written: it may have marked a local as
	// used.
	base := l.name
	// Go refuses a constant index that is negative, so a computed index is
	// not constant, and a constant one is a small literal.
	i := strconv.Itoa(g.pick(4))
	g.operands(func() {
		if g.allows(sliceBound) && g.chance(0.5) {
			a := ""
			if !g.chance(0.2) {
				a = strconv.Itoa(g.pick(4))
				if g.chance(0.5) {
					if e, ok := g.nonConst(tInt, depth-1); ok {
						a = e
					}
				}
			}
			base = fmt.Sprintf("%s[%s:]", l.name, a)
		}
		if g.chance(0.5) {
			if e, ok := g.nonConst([]ty{tInt, tInt64}[g.pick(2)], depth-1); ok {
				i = e
			}
		}
	})
	l.used = true
	g.panics = true
	return fmt.Sprintf("%s[%s]", base, i), true
}

// usedSet returns whether each local in scope counts as used, for
// restoreUsed to undo an expression that is dropped.
func (g *gen) usedSet() []bool {
	used := make([]bool, len(g.locals))
	for j, l := range g.locals {
		used[j] = l.used
	}
	return used
}

func (g *gen) restoreUsed(used []bool) {
	for j, u := range used {
		g.locals[j].used = u
	}
}

// index returns int(s[i]) or int64(s[i]). Go refuses a constant index that
// is negative, and a constant index out of the range of a constant string, so
// a constant index is a small literal and the string is not constant then.
func (g *gen) index(t ty, depth int) (string, bool) {
	// A failed attempt reads no local, because only a constant fails, so no
	// local counts as used when the index is dropped.
	if !g.allows(index) {
		return "", false
	}
	var s, i string
	if g.chance(0.5) {
		used, panics := g.usedSet(), g.panics
		var ok bool
		g.operands(func() {
			s, _ = g.expr(tString, depth)
			i, ok = g.nonConst([]ty{tInt, tInt64}[g.pick(2)], depth)
		})
		if !ok {
			g.restoreUsed(used)
			g.panics = panics
			return "", false
		}
	} else {
		e, ok := g.nonConst(tString, depth)
		if !ok {
			return "", false
		}
		s, i = e, strconv.Itoa(g.pick(6))
	}
	g.panics = true
	return fmt.Sprintf("%s(%s[%s])", t, s, i), true
}

// intOperands returns two operands of the integer type t for a binary
// operator. They are never both constants: Go would fold them at compile
// time, where overflow is an error, and the subset leaves out constant
// expressions. It reports false when it cannot avoid that, because no local
// of type t is in scope.
func (g *gen) intOperands(t ty, depth int) (string, string, bool) {
	var a, b string
	var ca, cb bool
	g.operands(func() {
		a, ca = g.expr(t, depth)
		b, cb = g.expr(t, depth)
	})
	if ca && cb {
		vars := g.visible(t, false)
		if len(vars) == 0 {
			return a, "", false
		}
		l := vars[g.pick(len(vars))]
		l.used = true
		b = l.name
	}
	return a, b, true
}

// division returns a / b or a % b on the integer type t. Go refuses a
// constant zero divisor, so a constant divisor becomes a nonzero literal, and
// two constant operands become a constant and a local.
func (g *gen) division(t ty, op string, depth int) (string, bool) {
	var a, b string
	var ca, cb bool
	g.operands(func() {
		a, ca = g.expr(t, depth)
		b, cb = g.expr(t, depth)
	})
	if cb {
		if ca {
			vars := g.visible(t, false)
			if len(vars) == 0 {
				return a, true
			}
			l := vars[g.pick(len(vars))]
			l.used = true
			b = l.name
		} else {
			// The translation tests no nonzero literal divisor, so the
			// division cannot panic.
			b = strconv.Itoa(1 + g.pick(9))
			return "(" + a + " " + op + " " + b + ")", false
		}
	}
	g.panics = true
	return "(" + a + " " + op + " " + b + ")", false
}

// panicking returns a call of a function of type t that may panic, and
// reports false when there is none. Inside a loop it calls none that returns
// a string, so that a string cannot double on each iteration.
func (g *gen) panicking(t ty) (string, bool) {
	var fs []fn
	for _, f := range g.callable {
		if f.panics && f.result == t && len(f.more) == 0 && !(g.inLoop && t == tString) {
			fs = append(fs, f)
		}
	}
	if len(fs) == 0 {
		return "", false
	}
	f := fs[g.pick(len(fs))]
	args := make([]string, len(f.params))
	g.operands(func() {
	for i, p := range f.params {
		g.literalStrings = g.inLoop && p == tString
		args[i], _ = g.expr(p, 1)
		g.literalStrings = false
	}
	})
	g.panics = true
	return fmt.Sprintf("%s(%s)", f.name, strings.Join(args, ", ")), true
}

// nonConst returns an expression of type t that Go does not read as a
// constant, so that `x := e` gives x the type t.
func (g *gen) nonConst(t ty, depth int) (string, bool) {
	for range 8 {
		if e, c := g.expr(t, depth); !c {
			return e, true
		}
	}
	return "", false
}

func (g *gen) declare(t ty) *local {
	l := &local{name: g.fresh(), t: t, mutable: true}
	g.locals = append(g.locals, l)
	return l
}

// use reads every local declared since mark that nothing read, because Go
// refuses a local that is never used. The `if` changes the local, so that the
// subset accepts it.
func (g *gen) use(mark int) {
	for _, l := range g.locals[mark:] {
		if l.used || l.t == tStruct {
			continue
		}
		l.used = true
		switch l.t {
		case tSlice:
			brackets := "[]"
			if l.nested {
				brackets = "[][]"
			}
			g.line("if len(%s) > 0 {", l.name)
			g.line("\t%s = %s%s{}", l.name, brackets, l.elem)
		case tBool:
			g.line("if %s {", l.name)
			g.line("\t%s = false", l.name)
		case tString:
			g.line("if %s == \"a\" {", l.name)
			g.line("\t%s = \"\"", l.name)
		default:
			g.line("if %s > 0 {", l.name)
			g.line("\t%s = 0", l.name)
		}
		g.line("}")
	}
}

// assign writes a statement that changes a local declared before mark, so
// that an if that does not return changes some local, as the subset
// requires. It reports false when there is no such local.
func (g *gen) assign(mark int) bool {
	var outer []*local
	for _, l := range g.locals[:mark] {
		if l.mutable {
			outer = append(outer, l)
		}
	}
	if len(outer) == 0 {
		return false
	}
	l := outer[g.pick(len(outer))]
	if l.t.isInt() && g.chance(0.3) {
		g.line("%s%s", l.name, []string{"++", "--"}[g.pick(2)])
		return true
	}
	if g.chance(0.15) {
		if e, ok := g.panicking(l.t); ok {
			g.line("%s = %s", l.name, e)
			return true
		}
	}
	g.literalStrings = g.inLoop && l.t == tString
	e, ce := g.expr(l.t, 2)
	g.literalStrings = false
	switch {
	case l.t.isInt() && g.chance(0.2):
		// Go refuses a constant zero divisor.
		if ce {
			e = strconv.Itoa(1 + g.pick(9))
		} else {
			g.panics = true
		}
		g.line("%s %s %s", l.name, []string{"/=", "%="}[g.pick(2)], e)
	case l.t.isInt() && g.chance(0.5):
		g.line("%s %s %s", l.name, []string{"+=", "-=", "*="}[g.pick(3)], e)
	case l.t == tString && g.chance(0.5):
		g.line("%s += %s", l.name, e)
	default:
		g.line("%s = %s", l.name, e)
	}
	return true
}

// stmts writes up to n statements that do not return.
func (g *gen) stmts(n, depth int) {
	for range n {
		switch g.pick(9) {
		case 0, 1:
			t := allTypes[g.pick(len(allTypes))]
			if g.chance(0.2) {
				if e, ok := g.panicking(t); ok {
					l := g.declare(t)
					if g.chance(0.5) {
						g.line("%s := %s", l.name, e)
					} else {
						g.line("var %s %s = %s", l.name, t, e)
					}
					continue
				}
			}
			if g.chance(0.5) {
				if e, ok := g.nonConst(t, 2); ok {
					g.declare(t)
					g.line("%s := %s", g.locals[len(g.locals)-1].name, e)
					continue
				}
			}
			if g.chance(0.3) {
				l := g.declare(t)
				g.line("var %s %s", l.name, t)
			} else {
				e, _ := g.expr(t, 2)
				l := g.declare(t)
				g.line("var %s %s = %s", l.name, t, e)
			}
		case 2, 3:
			if g.pointers && g.chance(0.4) && g.pointerStmt() {
				continue
			}
			// The proved counted loop leaves out slice locals.
			if !g.inLoop && g.chance(0.15) {
				g.sliceLocal()
				continue
			}
			// The proved counted loop leaves out struct locals.
			if !g.inLoop && g.structName != "" && g.chance(0.25) {
				var outer []*local
				for _, l := range g.locals {
					if l.t == tStruct {
						outer = append(outer, l)
					}
				}
				if len(outer) > 0 && g.chance(0.5) {
					g.setField(outer[g.pick(len(outer))])
				} else {
					g.structLocal()
				}
				continue
			}
			g.assign(len(g.locals))
		case 4:
			if depth > 0 {
				g.stateIf(depth - 1)
			}
		case 5:
			// The proved counted loop leaves out bodies with a switch or an
			// init statement.
			if depth > 0 && !g.inLoop {
				g.stateSwitch(depth - 1)
			}
		case 6:
			if depth > 0 && !g.inLoop {
				g.stateIfInit(depth - 1)
			}
		case 7:
			// The proved counted loop leaves out a body that assigns
			// several values.
			if !g.inLoop {
				g.multiAssign()
			}
		default:
			// A counted loop may stand anywhere, but not inside another loop.
			if depth > 0 && !g.inLoop && len(g.visible(tInt, true)) > 0 {
				g.loop()
			}
		}
	}
}

// multiCall returns a call of a function with the results ts, and reports
// false when there is none. Inside a loop it calls none that may panic.
func (g *gen) multiCall(ts []ty) (string, []ty, bool) {
	var fs []fn
	for _, f := range g.callable {
		if len(f.more) > 0 && !(f.panics && g.inLoop) && (ts == nil || sameTypes(f.results(), ts)) {
			fs = append(fs, f)
		}
	}
	if len(fs) == 0 {
		return "", nil, false
	}
	f := fs[g.pick(len(fs))]
	args := make([]string, len(f.params))
	g.operands(func() {
	for i, p := range f.params {
		args[i], _ = g.expr(p, 1)
	}
	})
	g.panics = g.panics || f.panics
	return fmt.Sprintf("%s(%s)", f.name, strings.Join(args, ", ")), f.results(), true
}

func sameTypes(a, b []ty) bool {
	if len(a) != len(b) {
		return false
	}
	for i := range a {
		if a[i] != b[i] {
			return false
		}
	}
	return true
}

// values returns a writer of the values of one `return`, literal or
// assignment. As in operands, their checks have one kind.
func (g *gen) values() func(t ty, depth int) (string, bool) {
	only := g.only
	if only == anyKind {
		only = index + kind(g.pick(3))
	}
	return func(t ty, depth int) (string, bool) {
		saved := g.only
		g.only = only
		e, c := g.expr(t, depth)
		g.only = saved
		return e, c
	}
}

// multiAssign writes `a, b := …` or `a, b = …`: from a call of a function
// with several results, or from as many values, which are evaluated before
// any is assigned. A name may be the blank identifier.
func (g *gen) multiAssign() {
	rhs, ts, ok := "", []ty(nil), false
	before, mayPanic := g.panics, false
	g.panics = false
	if g.chance(0.5) {
		rhs, ts, ok = g.multiCall(nil)
		mayPanic = g.panics
	}
	g.panics = before || mayPanic
	// Go gives a constant its default type, so `:=` declares no local from
	// a constant value. A generated value is never dropped: it may read a
	// local, which then counts as used.
	var constant []bool
	if !ok {
		var es []string
		values := g.values()
		for range 2 + g.pick(2) {
			t := allTypes[g.pick(len(allTypes))]
			e, c := values(t, 2)
			es = append(es, e)
			ts = append(ts, t)
			constant = append(constant, c)
		}
		rhs = strings.Join(es, ", ")
	}
	names := make([]string, len(ts))
	// The subset refuses `_, _ = f()` when f may panic, so such a call
	// always declares a local.
	if mayPanic || g.chance(0.5) {
		blank := g.pick(len(ts) + 2)
		declared := false
		for i := range ts {
			declared = declared || (i != blank && (constant == nil || !constant[i]))
		}
		// `:=` declares at least one new local.
		if declared {
			for i, t := range ts {
				if i == blank || (constant != nil && constant[i]) {
					names[i] = "_"
				} else {
					names[i] = g.declare(t).name
				}
			}
			g.line("%s := %s", strings.Join(names, ", "), rhs)
			return
		}
	}
	// `=` assigns each local once; `_` takes a value that no local of its
	// type is left for.
	taken := map[*local]bool{}
	for i, t := range ts {
		names[i] = "_"
		var free []*local
		for _, l := range g.visible(t, true) {
			if !taken[l] {
				free = append(free, l)
			}
		}
		if len(free) > 0 && g.chance(0.8) {
			l := free[g.pick(len(free))]
			taken[l] = true
			names[i] = l.name
		}
	}
	g.line("%s = %s", strings.Join(names, ", "), rhs)
}

// block writes `{ … }` whose statements change a local declared before it.
func (g *gen) stateBlock(depth int) {
	mark := len(g.locals)
	g.indent++
	g.stmts(g.pick(3), depth)
	g.assign(mark)
	g.use(mark)
	g.indent--
	g.locals = g.locals[:mark]
}

// hasMutable reports whether some local in scope can be assigned.
func (g *gen) hasMutable() bool {
	return len(g.visible(tInt, true))+len(g.visible(tInt64, true))+
		len(g.visible(tBool, true))+len(g.visible(tString, true)) > 0
}

// stateIf writes an if that does not return.
func (g *gen) stateIf(depth int) {
	if !g.hasMutable() {
		return
	}
	c, _ := g.expr(tBool, 2)
	g.line("if %s {", c)
	g.stateBlock(depth)
	if g.chance(0.5) {
		g.line("} else {")
		g.stateBlock(depth)
	}
	g.line("}")
}

// initLocal declares the local of an init statement, `v := e`, and returns
// the statement. The local cannot be assigned, so that each clause or branch
// changes a local declared outside the statement, as the subset requires.
func (g *gen) initLocal() (*local, string, bool) {
	t := allTypes[g.pick(len(allTypes))]
	e, ok := g.nonConst(t, 2)
	if !ok {
		return nil, "", false
	}
	l := g.declare(t)
	l.used = true
	l.mutable = false
	return l, l.name + " := " + e, true
}

// initTest returns a condition that reads the init local l, so that Go sees
// it used.
func (g *gen) initTest(l *local) string {
	switch l.t {
	case tBool:
		return []string{l.name, "!" + l.name}[g.pick(2)]
	case tString:
		return fmt.Sprintf("%s %s %s", l.name, []string{"==", "!="}[g.pick(2)], g.literal(tString))
	default:
		return fmt.Sprintf("%s %s %d", l.name, []string{"<", ">", "==", "!="}[g.pick(4)], g.pick(1001)-500)
	}
}

// ifInit writes the header of an if with an init statement: a new local, or
// an assignment to a local declared before it.
func (g *gen) ifInit() bool {
	if outer := g.visible(tInt, true); len(outer) > 0 && g.chance(0.3) {
		l := outer[g.pick(len(outer))]
		c, _ := g.expr(tBool, 2)
		g.line("if %s%s; %s {", l.name, []string{"++", "--"}[g.pick(2)], c)
		return true
	}
	l, init, ok := g.initLocal()
	if !ok {
		return false
	}
	c := g.initTest(l)
	if g.chance(0.3) {
		// The right operand of && or || may not divide or index.
		saved := g.noDivide
		g.noDivide = true
		d, _ := g.expr(tBool, 1)
		g.noDivide = saved
		c = "(" + c + ") " + []string{"&&", "||"}[g.pick(2)] + " " + d
	}
	g.line("if %s; %s {", init, c)
	return true
}

// stateIfInit writes an if with an init statement that does not return.
func (g *gen) stateIfInit(depth int) {
	if !g.hasMutable() {
		return
	}
	mark := len(g.locals)
	if !g.ifInit() {
		return
	}
	g.stateBlock(depth)
	if g.chance(0.5) {
		g.line("} else {")
		g.stateBlock(depth)
	}
	g.line("}")
	g.locals = g.locals[:mark]
}

// switchHead writes nothing. It returns the header of an expression switch,
// with an init statement or not, and the case values of its clauses, at least
// one of them. A constant case value appears at most once, because Go refuses
// a duplicate constant case. It reports false when it finds no switch
// expression.
//
// The translation repeats the switch expression in the test of each case,
// and joins the values of a case with ||, so the subset refuses a division
// there, and the head divides nothing.
func (g *gen) switchHead(clauses int) (string, [][]string, bool) {
	saved := g.noDivide
	g.noDivide = true
	defer func() { g.noDivide = saved }()
	header := "switch "
	t := allTypes[g.pick(len(allTypes))]
	tag := ""
	if g.chance(0.3) {
		l, init, ok := g.initLocal()
		if !ok {
			return "", nil, false
		}
		header += init + "; "
		t, tag = l.t, l.name
	} else if g.chance(0.7) {
		e, ok := g.nonConst(t, 2)
		if !ok {
			return "", nil, false
		}
		tag = e
	}
	if tag != "" {
		header += tag + " "
	}
	seen := map[string]bool{}
	var cases [][]string
	found := false
	for range clauses {
		var values []string
		for range 1 + g.pick(3) {
			if tag == "" {
				if e, ok := g.nonConst(tBool, 2); ok {
					values = append(values, e)
				}
			} else if g.chance(0.5) {
				if e, ok := g.nonConst(t, 1); ok {
					values = append(values, e)
				}
			} else if lit := g.literal(t); !seen[lit] {
				seen[lit] = true
				values = append(values, lit)
			}
		}
		found = found || len(values) > 0
		cases = append(cases, values)
	}
	// The tag may read locals, so the switch must be written. When every
	// attempt failed, no literal is taken yet.
	if !found {
		if tag == "" {
			cases[0] = []string{"true"}
		} else {
			cases[0] = []string{g.literal(t)}
		}
	}
	return header + "{", cases, true
}

// stateSwitch writes an expression switch that does not return. Each clause
// changes a local declared before the switch.
func (g *gen) stateSwitch(depth int) {
	if !g.hasMutable() {
		return
	}
	mark := len(g.locals)
	clauses := 1 + g.pick(3)
	header, cases, ok := g.switchHead(clauses)
	if !ok {
		g.locals = g.locals[:mark]
		return
	}
	dflt := -1
	if g.chance(0.5) {
		dflt = g.pick(clauses + 1)
	}
	g.line("%s", header)
	for i := 0; i <= clauses; i++ {
		if i == dflt {
			g.line("default:")
			g.stateBlock(depth)
		}
		if i < clauses && len(cases[i]) > 0 {
			g.line("case %s:", strings.Join(cases[i], ", "))
			if g.chance(0.3) {
				// A break leaves the switch before the rest of the clause.
				c, _ := g.expr(tBool, 1)
				g.indent++
				g.line("if %s {", c)
				g.indent++
				g.line("break")
				g.indent--
				g.line("}")
				g.indent--
			}
			g.stateBlock(depth)
		}
	}
	g.line("}")
	g.locals = g.locals[:mark]
}

// returningSwitch writes an expression switch whose every clause returns a
// value of type t. It has a default clause, so nothing can follow it.
func (g *gen) returningSwitch(t ty, depth int) bool {
	mark := len(g.locals)
	clauses := 1 + g.pick(3)
	header, cases, ok := g.switchHead(clauses)
	if !ok {
		g.locals = g.locals[:mark]
		return false
	}
	dflt := g.pick(clauses + 1)
	g.line("%s", header)
	for i := 0; i <= clauses; i++ {
		if i == dflt {
			g.line("default:")
			g.indent++
			g.returning(t, depth)
			g.indent--
		}
		if i < clauses && len(cases[i]) > 0 {
			g.line("case %s:", strings.Join(cases[i], ", "))
			g.indent++
			g.returning(t, depth)
			g.indent--
		}
	}
	g.line("}")
	g.locals = g.locals[:mark]
	return true
}

// returningIfInit writes an if with an init statement whose branches both
// return a value of type t, so nothing can follow it.
func (g *gen) returningIfInit(t ty, depth int) bool {
	mark := len(g.locals)
	if !g.ifInit() {
		return false
	}
	g.indent++
	g.returning(t, depth)
	g.indent--
	g.line("} else {")
	g.indent++
	g.returning(t, depth)
	g.indent--
	g.line("}")
	g.locals = g.locals[:mark]
	return true
}

// returningInitThen writes an if, or a tagless switch with one clause, with
// an init statement that returns, and then more code that ends with a return
// of type t. The init local goes out of scope at the end of the statement.
func (g *gen) returningInitThen(t ty, depth int) bool {
	mark := len(g.locals)
	l, init, ok := g.initLocal()
	if !ok {
		return false
	}
	c := g.initTest(l)
	if g.chance(0.5) {
		g.line("if %s; %s {", init, c)
	} else {
		g.line("switch %s; {", init)
		g.line("case %s:", c)
	}
	g.indent++
	g.returning(t, depth)
	g.indent--
	g.line("}")
	g.locals = g.locals[:mark]
	g.returning(t, depth)
	return true
}

// returning writes statements that end with a return of type t.
func (g *gen) returning(t ty, depth int) {
	mark := len(g.locals)
	g.stmts(g.pick(4), depth)
	g.use(mark)
	switch {
	case depth > 0 && g.chance(0.15) && g.returningSwitch(t, depth-1):
	case depth > 0 && g.chance(0.15) && g.returningIfInit(t, depth-1):
	case depth > 0 && g.chance(0.15) && g.returningInitThen(t, depth-1):
	case depth > 0 && g.chance(0.3):
		g.use(mark)
		c, _ := g.expr(tBool, 2)
		g.line("if %s {", c)
		g.indent++
		g.returning(t, depth-1)
		g.indent--
		g.line("}")
		g.returning(t, depth-1)
	case depth > 0 && g.chance(0.3):
		g.use(mark)
		c, _ := g.expr(tBool, 2)
		g.line("if %s {", c)
		g.indent++
		g.returning(t, depth-1)
		g.indent--
		g.line("} else {")
		g.indent++
		g.returning(t, depth-1)
		g.indent--
		g.line("}")
	case len(g.results) > 1:
		g.use(mark)
		g.multiReturn()
	default:
		e, ok := "", false
		if g.pointers && g.chance(0.4) {
			used, panics := g.usedSet(), g.panics
			if c, ct, found := g.changingCall(); found && ct == t {
				e, ok = c, true
			} else {
				// The call is not in the program, so what it reads is not used.
				g.restoreUsed(used)
				g.panics = panics
			}
		}
		if !ok && g.chance(0.2) {
			e, ok = g.panicking(t)
		}
		if !ok {
			e, _ = g.expr(t, 3)
		}
		g.use(mark)
		g.line("return %s", e)
	}
	g.locals = g.locals[:mark]
}

// multiReturn writes the return of a function with several results: a call
// of a function with the same results, or a value for each.
func (g *gen) multiReturn() {
	if g.chance(0.3) {
		if e, _, ok := g.multiCall(g.results); ok {
			g.line("return %s", e)
			return
		}
	}
	es := make([]string, len(g.results))
	values := g.values()
	for i, t := range g.results {
		es[i], _ = values(t, 3)
	}
	g.line("return %s", strings.Join(es, ", "))
}

// loop writes a counted loop, or a condition-only loop that counts: literal
// bounds or bounds that read the length of a string, and a body that changes
// locals and may break, or continue in a counted loop.
func (g *gen) loop() {
	if g.chance(0.2) {
		// A new slice local to range over.
		g.sliceLocal()
		// A slice of slices is not ranged over, so it needs a use of its own:
		// nothing after the loop reads a local declared here.
		if s := g.locals[len(g.locals)-1]; !s.nested {
			g.rangeLoop(s)
		} else {
			g.use(len(g.locals) - 1)
		}
		return
	}
	var slices []*local
	for _, l := range g.visible(tSlice, false) {
		if !l.nested {
			slices = append(slices, l)
		}
	}
	if len(slices) > 0 && g.chance(0.3) {
		g.rangeLoop(slices[g.pick(len(slices))])
		return
	}
	start := g.pick(20)
	stop := start + g.pick(40)
	if g.chance(0.1) {
		stop = start + 256
	}
	if g.chance(0.05) {
		// An empty loop. Its bound must be a literal, which is never
		// negative.
		start++
		stop = start - 1
	}
	if g.chance(0.1) {
		// Over 256 iterations, the output computes the list with Go.upTo.
		stop = start + 300
	}
	startText, stopText := fmt.Sprint(start), fmt.Sprint(stop)
	// A bound may read the length of a string. The body must not change what
	// the bound reads, so the string cannot be assigned inside the loop.
	var frozen *local
	if strs := g.visible(tString, true); len(strs) > 0 && g.chance(0.5) {
		frozen = strs[g.pick(len(strs))]
		frozen.used = true
		frozen.mutable = false
		n := frozen.name
		switch g.pick(3) {
		case 0:
			stopText = fmt.Sprintf("len(%s)", n)
		case 1:
			stopText = fmt.Sprintf("len(%s) + %d", n, g.pick(5))
		default:
			stopText = fmt.Sprintf("%d * len(%s)", 1+g.pick(3), n)
		}
		if g.chance(0.3) {
			startText = fmt.Sprintf("len(%s) - %d", n, g.pick(4))
		}
	}
	index := &local{name: g.fresh(), t: tInt, used: true}
	// A condition-only loop `for i < b { …; i++ }` counts with a local
	// declared before it, which keeps its last value after the loop. Its body
	// ends with i++ and has no continue, which would skip it.
	while := g.chance(0.35)
	if while {
		g.line("%s := %s", index.name, startText)
		g.locals = append(g.locals, index)
		g.line("for %s < %s {", index.name, stopText)
	} else {
		g.line("for %s := %s; %s < %s; %s++ {", index.name, startText, index.name, stopText, index.name)
	}
	mark := len(g.locals)
	if !while {
		g.locals = append(g.locals, index)
	}
	g.inLoop = true
	g.indent++
	g.stmts(g.pick(3), 1)
	if g.chance(0.4) {
		// A break or a continue in the middle of the body, under a test of the
		// index.
		g.line("if %s %s %d {", index.name, []string{"==", "<", ">"}[g.pick(3)], start+g.pick(stop-start+2))
		g.indent++
		if while {
			g.line("break")
		} else {
			g.line("%s", []string{"break", "continue"}[g.pick(2)])
		}
		g.indent--
		g.line("}")
	}
	g.assign(mark)
	if while {
		g.use(mark)
		g.line("%s++", index.name)
	} else {
		g.use(mark + 1)
	}
	g.inLoop = false
	g.indent--
	g.locals = g.locals[:mark]
	g.line("}")
	// After the loop, code may change the counter of a condition-only loop.
	index.mutable = true
	if frozen != nil {
		frozen.mutable = true
	}
}

// rangeLoop writes `for _, e := range s`, `for e := range s` over the
// indices, or `for i, e := range s`, over the slice local s, or
// `for _, e := range s[k:]` or `s[:]`, whose constant low bound panics out
// of range before the loop. The body changes neither i, e nor s, and tests
// e to break or continue, which also uses e. Some loops name no element, as
// in `for range s`.
func (g *gen) rangeLoop(s *local) {
	s.used = true
	elem := &local{name: g.fresh(), t: s.elem, used: true}
	var index *local
	switch r := g.pick(12); {
	case r < 4:
		elem.t = tInt
		g.line("for %s%s := range %s {", elem.name, []string{"", ", _"}[g.pick(2)], s.name)
	case r < 6:
		index = &local{name: g.fresh(), t: tInt, used: true}
		// The translation reads `s[i]` with a bounds check, so the function
		// returns `Except`.
		g.panics = true
		g.line("for %s, %s := range %s {", index.name, elem.name, s.name)
	case r < 8:
		g.panics = true
		low := strconv.Itoa(g.pick(4))
		if g.chance(0.2) {
			low = ""
		}
		g.line("for _, %s := range %s[%s:] {", elem.name, s.name, low)
	case r < 10:
		g.line("for _, %s := range %s {", elem.name, s.name)
	default:
		elem = nil
		g.line("for %srange %s {", []string{"", "_ = ", "_, _ = "}[g.pick(3)], s.name)
	}
	mark := len(g.locals)
	if index != nil {
		g.locals = append(g.locals, index)
	}
	if elem != nil {
		g.locals = append(g.locals, elem)
	}
	g.inLoop = true
	g.indent++
	g.stmts(g.pick(3), 1)
	if elem == nil {
		cond, _ := g.expr(tBool, 1)
		g.line("if %s {", cond)
	} else if index != nil {
		g.line("if %s == %s || %s == %d {", elem.name, g.literal(elem.t), index.name, g.pick(4))
	} else {
		g.line("if %s == %s {", elem.name, g.literal(elem.t))
	}
	g.line("\t%s", []string{"break", "continue"}[g.pick(2)])
	g.line("}")
	g.assign(mark)
	switch {
	case elem == nil:
		g.use(mark)
	case index != nil:
		g.use(mark + 2)
	default:
		g.use(mark + 1)
	}
	g.inLoop = false
	g.indent--
	g.locals = g.locals[:mark]
	g.line("}")
}

func (g *gen) function(f *fn) {
	g.locals = nil
	g.panics = false
	params := make([]string, len(f.params))
	for i, p := range f.params {
		l := &local{name: fmt.Sprintf("p%d", i), t: p, mutable: true}
		g.locals = append(g.locals, l)
		params[i] = l.name + " " + p.String()
	}
	g.results = f.results()
	g.line("func %s(%s) %s {", f.name, strings.Join(params, ", "), f.resultText())
	g.indent++
	if len(params) > 0 && g.chance(0.3) {
		g.loop()
	}
	g.returning(f.result, 2)
	g.indent--
	g.line("}")
	g.line("")
	f.panics = g.panics
}

func (g *gen) value(t ty) (goText, leanVal, leanArg string) {
	switch t {
	case tBool:
		b := []string{"true", "false"}[g.pick(2)]
		return b, "(.bool " + b + ")", b
	case tString:
		s := strconv.Quote(words[g.pick(len(words))])
		return s, "(.str " + s + ")", s
	}
	var n int64
	switch g.pick(4) {
	case 0:
		n = int64(g.pick(11) - 5)
	case 1:
		n = []int64{math.MaxInt64, math.MinInt64, math.MaxInt64 - 1, math.MinInt64 + 1}[g.pick(4)]
	case 2:
		n = int64(g.r.Uint64())
	default:
		n = int64(g.pick(2001) - 1000)
	}
	s := strconv.FormatInt(n, 10)
	return s, "(.int (" + s + "))", "(" + s + " : Int)"
}

type call struct {
	fn               string
	goArgs, leanVals []string
	leanArgs         []string
	results          []ty
	// The translation returns an Except.
	panics bool
}

// chunks defines name as a list of items. It writes the list in parts of 50,
// because Lean's elaborator and code generator run out of recursion depth on
// one long list literal.
func chunks(l *strings.Builder, name, elem string, items []string) {
	var parts []string
	for i := 0; i < len(items); i += 50 {
		part := fmt.Sprintf("%s%d", name, len(parts))
		parts = append(parts, part)
		fmt.Fprintf(l, "def %s : List %s := [\n%s]\n\n", part, elem, strings.Join(items[i:min(i+50, len(items))], ",\n"))
	}
	if len(parts) == 0 {
		parts = []string{"[]"}
	}
	fmt.Fprintf(l, "def %s : List %s := %s\n\n", name, elem, strings.Join(parts, " ++ "))
}


func leanString(s string) string {
	r := strings.NewReplacer(`\`, `\\`, `"`, `\"`, "\n", `\n`, "\t", `\t`)
	return `"` + r.Replace(s) + `"`
}

func run(dir, name string, args ...string) (string, error) {
	cmd := exec.Command(name, args...)
	cmd.Dir = dir
	out, err := cmd.CombinedOutput()
	if err != nil {
		return "", fmt.Errorf("%s %s: %v\n%s", name, strings.Join(args, " "), err, out)
	}
	return string(out), nil
}

// regression is a program whose Go behavior once disagreed with the proved
// translation. Go must print want. Accepted cases must also agree with the
// interpreter in two orders, the IR and printed Lean. The proved path must
// refuse the rest.
type regression struct {
	name   string
	source string
// condition calls F and returns a bool; an empty value means F().
condition string
	// files are more files of the module, by path, such as a package of
	// its own named errors.
	files map[string]string
	// others are more files of package main, each with its own imports,
	// which the proved path reads with gen.go.
	others []string
	want   string
accepted bool
}

const safePrefixSource = "type Atom struct { V int }\ntype BoolFirst struct { B bool; I int }\nfunc F(i int, j int) int {\nys := []int{0,1}\nv := BoolFirst{Atom{ys[i]} == Atom{0}, ys[j]}\nreturn v.I\n}\n"

var regressionCases = []regression{
{name: "append to an indexed slice", source: "func F(x int) int {\nxss := [][]int{[]int{1}}; ys := []int{1}; v := append(xss[13], ys[x]); return len(v)\n}\n", condition: "F(677) == 0", want: "index out of range [677] with length 1"},
{name: "len check is an ordered hoisted prefix", source: "func F(x int) int {\ns := []int{}; t := []string{}; return len(t[3]) + s[1]\n}\n", condition: "F(0) == 0", want: "index out of range [3] with length 0", accepted: true},
{name: "ordinary composite materializes before an earlier scalar", source: "type Atom struct { V int }\nfunc F(j int) int {\nys := []int{0,1}; v := ys[13] + Atom{ys[j]}.V; return v\n}\n", condition: "F(677) == 0", want: "index out of range [677] with length 2", accepted: true},
{name: "nested ordinary composite materialization", source: "type Atom struct { V int }\nfunc F(j int) int {\nys := []int{0,1}; v := ys[13] + (Atom{ys[j]}.V + 0); return v\n}\n", condition: "F(677) == 0", want: "index out of range [677] with length 2", accepted: true},
{name: "slice literal is built before an earlier index", source: "func F(j int) int {\nys := []int{0,1}; return ys[13] + []int{ys[j]}[0]\n}\n", condition: "F(677) == 0", want: "index out of range [677] with length 2", accepted: true},
{name: "slice literal of structs is built before an earlier index", source: "type E struct { N int }\nfunc F(j int) int {\nys := []int{0,1}; return ys[13] + []E{E{N: ys[j]}}[0].N\n}\n", condition: "F(677) == 0", want: "index out of range [677] with length 2", accepted: true},
{name: "hoisted prefix first check fails", source: safePrefixSource, condition: "F(13,677) == 0", want: "index out of range [13] with length 2", accepted: true},
{name: "hoisted prefix success", source: safePrefixSource, condition: "F(0,1) == 1", want: "true", accepted: true},
{name: "hoisted prefix second check fails", source: safePrefixSource, condition: "F(0,677) == 0", want: "index out of range [677] with length 2", accepted: true},
{name: "hoisted prefix alternate success", source: safePrefixSource, condition: "F(1,0) == 0", want: "true", accepted: true},
{
name: "review 460 struct equality operands precede an earlier field",
source: "type Atom struct { V int }\ntype Target struct { I int; B bool }\nfunc F(j int) int {\n\txs := []int{7}\n\tys := []int{0, 1}\n\txs[Target{ys[12], Atom{ys[13]} == Atom{0}}.I] = ys[j]\n\treturn xs[0]\n}\n",
condition: "F(677) == 0",
want: "index out of range [13] with length 2",
accepted: true,
},
{
name: "review 460 struct inequality operands precede an earlier field",
source: "type Atom struct { V int }\ntype Target struct { I int; B bool }\nfunc F(j int) int {\n\txs := []int{7}\n\tys := []int{0, 1}\n\txs[Target{ys[12], Atom{ys[13]} != Atom{0}}.I] = ys[j]\n\treturn xs[0]\n}\n",
condition: "F(677) == 0",
want: "index out of range [13] with length 2",
accepted: true,
},
{
name: "review 460 struct comparison with reversed field order",
accepted: true,
source: "type Atom struct { V int }\ntype Target struct { B bool; I int }\nfunc F(j int) int {\n\txs := []int{7}\n\tys := []int{0, 1}\n\txs[Target{Atom{ys[13]} == Atom{0}, ys[12]}.I] = ys[j]\n\treturn xs[0]\n}\n",
condition: "F(677) == 0",
want: "index out of range [13] with length 2",
},
{
name: "review 460 nested struct comparison in a field",
source: "type Atom struct { V int }\ntype Target struct { I int; B bool }\nfunc F(j int) int {\n\txs := []int{7}\n\tys := []int{0, 1}\n\txs[Target{ys[12], !(Atom{ys[13]} != Atom{0}) == true}.I] = ys[j]\n\treturn xs[0]\n}\n",
condition: "F(677) == 0",
want: "index out of range [13] with length 2",
accepted: true,
},
{
name: "review 460 struct comparison outside index assignments",
source: "type Atom struct { V int }\ntype Target struct { I int; B bool }\nfunc F(j int) int {\n\tys := []int{0, 1}\n\tt := Target{ys[12], Atom{ys[13]} == Atom{0}}\n\treturn t.I + j\n}\n",
condition: "F(677) == 0",
want: "index out of range [13] with length 2",
accepted: true,
},
{
name: "computed nested index needs an early arithmetic phase",
source: "func F(j int, x int) int {\n\txs := []int{7}\n\tys := []int{0, 1}\n\txs[ys[13%(x+1)]] = ys[j]\n\treturn xs[0]\n}\n",
condition: "F(677, -1) == 0",
want: "integer divide by zero",
},
{
name: "computed nested index needs a deferred element check",
source: "func F(j int, x int) int {\n\txs := []int{7}\n\tys := []int{0, 1}\n\txs[ys[13%(x+1)]] = ys[j]\n\treturn xs[0]\n}\n",
condition: "F(677, 20) == 0",
want: "index out of range [677] with length 2",
},
{
name: "conversion index that keeps the type",
source: "func F(j int) int {\n\txs := []int{7}\n\tys := []int{0, 1}\n\txs[int(ys[13])] = ys[j]\n\treturn xs[0]\n}\n",
condition: "F(677) == 0",
want: "index out of range [677] with length 2",
accepted: true,
},
{
name: "conversion index that changes the type",
accepted: true,
source: "func F(j int) int {\n\txs := []int{7}\n\tys := []int{0, 1}\n\txs[int64(ys[13])] = ys[j]\n\treturn xs[0]\n}\n",
condition: "F(677) == 0",
want: "index out of range [13] with length 2",
},
{
name: "review 460 assignment left index has a checked logical and",
accepted: true,
source: "type Pair struct { B bool; I int }\nfunc F(j int, flag bool) int {\n\txs := []int{7}\n\tys := []int{0, 1}\n\txs[Pair{ys[13] == 0 && flag, 0}.I] = ys[j]\n\treturn xs[0]\n}\n",
condition: "F(677, true) == 0",
want: "index out of range [13] with length 2",
},
{
name: "review 460 assignment left index has a checked logical or",
accepted: true,
source: "type Pair struct { B bool; I int }\nfunc F(j int, flag bool) int {\n\txs := []int{7}\n\tys := []int{0, 1}\n\txs[Pair{ys[13] == 0 || flag, 0}.I] = ys[j]\n\treturn xs[0]\n}\n",
condition: "F(677, false) == 0",
want: "index out of range [13] with length 2",
},
{
name: "assignment left index has a check inside len",
accepted: true,
source: "func F() bool {\n\txs := []int{1}\n\tys := []string{}\n\tx := 3\n\txs[len(ys[13])] = xs[x]\n\treturn true\n}\n",
condition: "F() == true",
want: "index out of range [13] with length 0",
},
{
name: "assignment has checks inside len in both operands",
accepted: true,
source: "func F() bool {\n\txs := []int{1}\n\tys := []string{}\n\txs[len(ys[13])] = len(ys[3])\n\treturn true\n}\n",
condition: "F() == true",
want: "index out of range [13] with length 0",
},
{
name: "assignment left index has a slice before a checked value",
source: "func F() bool {\n\txs := []int{1}\n\tys := []int{}\n\tx := 3\n\txs[ys[2:][0]] = xs[x]\n\treturn true\n}\n",
condition: "F() == true",
want: "slice bounds out of range [2:0]",
},
{
name: "struct comparison before len",
source: "type P struct{ V int }\ntype E struct {\n\tN int\n\tB bool\n}\n\nfunc F() bool {\n\tps := []P{P{V: 0}}\n\tys := []int{}\n\tzs := []string{}\n\tx := 3\n\treturn (E{B: ps[x] == ps[0]}.N+len(zs[4]) == 0) == (len(ys) == 0)\n}\n",
condition: "F() == true",
want: "index out of range [4] with length 0",
accepted: true,
},
{
name: "struct comparison before a selected literal",
source: "type P struct{ V int }\ntype E struct {\n\tN int\n\tB bool\n}\n\nfunc F() bool {\n\tps := []P{P{V: 0}}\n\tys := []int{}\n\tzs := []string{}\n\tx := 3\n\treturn (ps[x] == ps[0]) == E{B: ps[4] == ps[0]}.B && len(ys) == len(zs)\n}\n",
condition: "F() == true",
want: "index out of range [4] with length 1",
accepted: true,
},
{
name: "concatenation after an index in a call",
source: "//go:noinline\nfunc G(a int, s string) bool { return a == len(s) }\n\nfunc F() bool {\n\tss := []string{\"a\"}\n\tys := []int{}\n\tx := 3\n\treturn G(ys[x], \"a\"+ss[4])\n}\n",
condition: "F() == true",
want: "index out of range [4] with length 1",
accepted: true,
},
{
name: "concatenation in a string order",
source: "func F() bool {\n\tss := []string{\"a\"}\n\tys := []int{}\n\tx := 3\n\treturn ss[x] < \"a\"+ss[4] && len(ys) == 0\n}\n",
condition: "F() == true",
want: "index out of range [4] with length 1",
accepted: true,
},
{
name: "string comparison after an index",
source: "func F() bool {\n\tss := []string{\"a\"}\n\tys := []int{}\n\tx := 3\n\treturn (ys[x] == 0) == (ss[4] == ss[0])\n}\n",
condition: "F() == true",
want: "index out of range [4] with length 1",
accepted: true,
},
{
name: "selected literal after an index in a call",
source: "type P struct{ V int }\n\n//go:noinline\nfunc G(a int, b int) bool { return a == b }\n\nfunc F() bool {\n\tys := []int{1}\n\tx := 3\n\treturn G(ys[x], P{V: ys[4]}.V)\n}\n",
condition: "F() == true",
want: "index out of range [4] with length 1",
accepted: true,
},
{
name: "struct literal after an index in a call",
source: "type P struct{ V int }\n\n//go:noinline\nfunc G(a int, p P) bool { return a == p.V }\n\nfunc F() bool {\n\tys := []int{1}\n\tx := 3\n\treturn G(ys[x], P{V: ys[4]})\n}\n",
condition: "F() == true",
want: "index out of range [4] with length 1",
accepted: true,
},
{
name: "computed value after an element in append",
source: "func F() bool {\n\txs := []int{}\n\tys := []int{1}\n\tx := 3\n\txs = append(xs, ys[x], ys[4]+1)\n\treturn len(xs) == 2\n}\n",
condition: "F() == true",
want: "index out of range [4] with length 1",
accepted: true,
},
{
name: "assignment has slices in both operands",
source: "func F() bool {\n\txs := []int{1}\n\tys := []int{}\n\tzs := []int{}\n\txs[ys[2:][0]] = zs[3:][0]\n\treturn true\n}\n",
condition: "F() == true",
want: "slice bounds out of range [2:0]",
},
	{
		name: "errors.New argument order",
		source: "import \"errors\"\n\nfunc F() bool {\n\txs := []int{}\n\tss := []string{}\n" +
			"\treturn (xs[1] == 0) == (errors.New(ss[2]) == nil)\n}\n",
		condition: "F() == true",
want: "index out of range [2] with length 0",
accepted: true,
	},
	{
		name: "fmt.Errorf argument order",
		source: "import (\n\t\"errors\"\n\t\"fmt\"\n)\n\nfunc F() bool {\n\txs := []int{}\n\tss := []string{}\n" +
			"\treturn (xs[1] == 0) == (fmt.Errorf(\"%w\", errors.New(ss[2])) == nil)\n}\n",
		condition: "F() == true",
want: "index out of range [2] with length 0",
accepted: true,
	},
	{
		// A package of the module named errors whose New returns nil.
		name:   "errors from another path",
		source: "import \"example.com/reg/errors\"\n\nfunc F() bool {\n\treturn errors.New(\"x\") == nil\n}\n",
		files: map[string]string{
			"errors/errors.go": "package errors\n\nfunc New(s string) error { return nil }\n",
		},
		want: "true",
	},
	{
		name:   "fmt from another path",
		source: "import \"example.com/reg/fmt\"\n\nfunc F() bool {\n\treturn fmt.Errorf(\"%w\", nil) == nil\n}\n",
		files: map[string]string{
			"fmt/fmt.go": "package fmt\n\nfunc Errorf(f string, a ...any) error { return nil }\n",
		},
		want: "true",
	},
	{
		// A package whose path ends in custom but whose package clause
		// says errors: the import binds the name errors.
		name:   "errors named by its package clause",
		source: "import \"example.com/reg/custom\"\n\nfunc F() bool {\n\treturn errors.New(\"x\") == nil\n}\n",
		files: map[string]string{
			"custom/custom.go": "package errors\n\nfunc New(s string) error { return nil }\n",
		},
		others: []string{"import \"errors\"\n\nfunc G() error {\n\treturn errors.New(\"g\")\n}\n"},
		want:   "true",
	},
	{
		name:   "fmt named by its package clause",
		source: "import \"example.com/reg/custom\"\n\nfunc F() bool {\n\treturn fmt.Errorf(\"%w\", nil) == nil\n}\n",
		files: map[string]string{
			"custom/custom.go": "package fmt\n\nfunc Errorf(f string, a ...any) error { return nil }\n",
		},
		others: []string{"import \"fmt\"\n\nfunc G() error {\n\treturn fmt.Errorf(\"%w\", nil)\n}\n"},
		want:   "true",
	},
	{
		// Another file imports the standard errors; F's file imports its
		// own package named errors.
		name:   "errors from another path in a second file",
		source: "import \"example.com/reg/errors\"\n\nfunc F() bool {\n\treturn errors.New(\"x\") == nil\n}\n",
		files: map[string]string{
			"errors/errors.go": "package errors\n\nfunc New(s string) error { return nil }\n",
		},
		others: []string{"import \"errors\"\n\nfunc G() error {\n\treturn errors.New(\"g\")\n}\n"},
		want:   "true",
	},
	{
		name:   "fmt from another path in a second file",
		source: "import \"example.com/reg/fmt\"\n\nfunc F() bool {\n\treturn fmt.Errorf(\"%w\", nil) == nil\n}\n",
		files: map[string]string{
			"fmt/fmt.go": "package fmt\n\nfunc Errorf(f string, a ...any) error { return nil }\n",
		},
		others: []string{"import \"fmt\"\n\nfunc G() error {\n\treturn fmt.Errorf(\"%w\", nil)\n}\n"},
		want:   "true",
	},
	{
		// gc evaluates the inner slice in the bound of another slice before
		// the division (#394).
		name:   "division before a nested slice",
		source: "func F() bool {\n\tx := 0\n\txs := []int{1}\n\treturn len(xs[1/x+xs[2:][0]:]) > 0\n}\n",
		want:   "slice bounds out of range [2:1]",
	},
	{
		name:   "index before a nested slice",
		source: "func F() bool {\n\ts := []int{}\n\tt := []int{1}\n\tu := []int{}\n\treturn len(u[s[3]+t[2:][0]:]) > 0\n}\n",
		want:   "slice bounds out of range [2:1]",
	},
	{
		// The values of return a, b and a, b := … are operands (#398).
		name:   "index before a slice in return a, b",
		source: "func G(x int) (int, int) {\n\ts := []int{}\n\tt := []int{1}\n\treturn s[3] + t[2:][0], x\n}\n\nfunc F() bool {\n\ta, b := G(0)\n\treturn a == b\n}\n",
		want:   "slice bounds out of range [2:1]",
	},
	{
		name:   "index before a slice in a, b := …",
		source: "func F() bool {\n\tx := 0\n\ts := []int{}\n\tt := []int{1}\n\ta, b := s[3]+t[2:][0], x\n\treturn a == b\n}\n",
		want:   "slice bounds out of range [2:1]",
	},
	{
		// gc may test the bound of xs[a:] before an index in its base (#424).
		name:   "division in a bound after an index in the base",
		source: "func F() bool {\n\tx := 0\n\tss := [][]int{}\n\treturn len(ss[:][3][1/x:]) > 0\n}\n",
		want:   "integer divide by zero",
	},
	{
		name:   "division in a high bound after an index in the base",
		source: "func F() bool {\n\tx := 0\n\tss := [][]int{}\n\treturn len(ss[:][3][0:1/x]) > 0\n}\n",
		want:   "integer divide by zero",
	},
	{
		name:   "base and bound in return a, b",
		source: "func G(x int) (int, int) {\n\tss := [][]int{}\n\treturn len(ss[:][3][1/x:]), x\n}\n\nfunc F() bool {\n\ta, b := G(0)\n\treturn a == b\n}\n",
		want:   "integer divide by zero",
	},
	{
		name:   "base and bound in a, b := …",
		source: "func F() bool {\n\tx := 0\n\tss := [][]int{}\n\ta, b := len(ss[:][3][1/x:]), x\n\treturn a == b\n}\n",
		want:   "integer divide by zero",
	},
	{
		name:   "base and bound in a, b = …",
		source: "func F() bool {\n\tx := 0\n\tss := [][]int{}\n\ta, b := 0, 0\n\ta, b = len(ss[:][3][1/x:]), x\n\treturn a == b\n}\n",
		want:   "integer divide by zero",
	},
	{
		name:   "base and bound in a call argument",
		source: "func G(a int, b int) int {\n\treturn a + b\n}\n\nfunc F() bool {\n\tx := 0\n\tss := [][]int{}\n\treturn G(len(ss[:][3][1/x:]), x) > 0\n}\n",
		want:   "integer divide by zero",
	},
	{
		name:   "base and bound in the argument of a call that panics",
		source: "func P(a int, b int) int {\n\treturn a / b\n}\n\nfunc F() bool {\n\tx := 0\n\tss := [][]int{}\n\treturn P(len(ss[:][3][1/x:]), x) > 0\n}\n",
		want:   "integer divide by zero",
	},
}

// functionName matches the start of a function declaration.
var functionName = regexp.MustCompile(`(?m)^func (\w+)\(`)

// regressions runs each regression in Go, then checks its required refusal
// or its accepted result on all three implementations.
func regressions() error {
	root, err := filepath.Abs("../..")
	if err != nil {
		return err
	}
	for _, r := range regressionCases {
		dir, err := os.MkdirTemp("", "tolean-regression-")
		if err != nil {
			return err
		}
condition := r.condition
if condition == "" {
condition = "F()"
}
source := r.source
if r.accepted {
call, expected, ok := strings.Cut(condition, " == ")
if !ok {
return fmt.Errorf("%s: accepted condition must compare a call", r.name)
}
source += "\nfunc Regression() bool { value := " + call + "; return value == " + expected + " }\n"
}
		files := map[string]string{
			"go.mod":  "module example.com/reg\n\ngo 1.22\n",
"gen.go":  "package main\n\n" + source,
"main.go": "package main\n\nimport \"os\"\n\nfunc main() {\n\tdefer func() {\n\t\tif r := recover(); r != nil {\n\t\t\tos.Stdout.WriteString(\"panic: \" + r.(error).Error())\n\t\t}\n\t}()\n\tif " + condition + " {\n\t\tos.Stdout.WriteString(\"true\")\n\t} else {\n\t\tos.Stdout.WriteString(\"false\")\n\t}\n}\n",
		}
		for path, text := range r.files {
			files[path] = text
		}
		parses := "Syntax.parse source"
defs := "def source : String := " + leanString("package main\n\n"+source) + "\n"
		for i, text := range r.others {
			files[fmt.Sprintf("other%d.go", i)] = "package main\n\n" + text
			defs += fmt.Sprintf("def other%d : String := %s\n", i, leanString("package main\n\n"+text))
			parses += fmt.Sprintf(", Syntax.parse other%d", i)
		}
		for path, text := range files {
			full := filepath.Join(dir, path)
			if err := os.MkdirAll(filepath.Dir(full), 0o755); err != nil {
				return err
			}
			if err := os.WriteFile(full, []byte(text), 0o644); err != nil {
				return err
			}
		}
		out, err := run(dir, "go", "run", ".")
		if err != nil {
			return fmt.Errorf("%s: %v", r.name, err)
		}
		if !strings.Contains(out, r.want) {
			return fmt.Errorf("%s: go printed %q, want %q", r.name, out, r.want)
		}
		// The proved path must refuse F, because Go permits another result.
		check := "import tolean.Go.Syntax.Parser\nimport tolean.Go.Proof.Package\nopen tolean.Go\n\n" +
			defs + "\n" +
			"#eval show IO Unit from do\n" +
			"  let .ok files := [" + parses + "].mapM id | throw (IO.userError \"parse\")\n" +
			"  unless (Pure.translateFuncs (files.flatMap (·.decls)) [\"F\"]).isEmpty do\n" +
			"    throw (IO.userError \"the proved path translates F\")\n"
if r.accepted {
translated := filepath.Join(dir, "Recovery.lean")
if _, err := run(dir, filepath.Join(root, ".lake/build/bin/tolean"), "translate-go",
"--root", "F", "--root", "Regression", translated, "Recovery", "gen.go"); err != nil {
return fmt.Errorf("%s: %v", r.name, err)
}
printed, err := os.ReadFile(translated)
if err != nil {
return err
}
var roots []string
for _, m := range functionName.FindAllStringSubmatch(source, -1) {
roots = append(roots, strconv.Quote(m[1]))
}
expected := ".ok (.bool " + strings.TrimSpace(out) + ")"
if msg, ok := strings.CutPrefix(out, "panic: "); ok {
kind, err := panickind.Of(msg)
if err != nil {
return fmt.Errorf("%s: %v", r.name, err)
}
expected = ".error (.panic ." + kind + ")"
}
check = "import tolean.Go.Syntax.Parser\nimport tolean.Go.Proof.Package\n" +
strings.Replace(string(printed), "import tolean.Go.Spec.Basic\n", "", 1) +
"\nopen tolean.Go\n" + defs + "\n#eval show IO Unit from do\n" +
"  let .ok file := Syntax.parse source | throw (IO.userError \"parse\")\n" +
"  let translated := Pure.translateFuncs file.decls [" + strings.Join(roots, ", ") + "]\n" +
"  unless translated.length == " + strconv.Itoa(len(roots)) + " do throw (IO.userError \"accepted regression refused\")\n" +
"  let expected : Except Eval.Val Eval.Val := " + expected + "\n" +
"  let evs := [fun _ => false, fun _ => true].map fun late =>\n" +
"    Eval.runIn ((Eval.program file.decls).ordered late) \"Regression\" []\n" +
"  let ir := IR.runIn (IR.functions (translated.map (·.1))) ⟨\"\", \"Regression\"⟩ []\n" +
"  unless evs.all (reprStr · == reprStr (some expected)) && reprStr ir == reprStr (some expected) do\n" +
"    throw (IO.userError s!\"expected {reprStr expected}, Eval={reprStr evs}, IR={reprStr ir}\")\n" +
"  let printed : Except Eval.Val Eval.Val := match Recovery.Regression with\n" +
"    | .ok b => .ok (.bool b)\n    | .error e => .error (.panic e)\n" +
"  unless reprStr printed == reprStr expected do throw (IO.userError \"printed Lean disagrees\")\n"
}
		checkPath := filepath.Join(dir, "Check.lean")
		if err := os.WriteFile(checkPath, []byte(check), 0o644); err != nil {
			return err
		}
		if _, err := run(root, "lake", "env", "lean", checkPath); err != nil {
			return fmt.Errorf("%s: Go prints %q: %v", r.name, out, err)
		}
		os.RemoveAll(dir)
	}
	fmt.Printf("differential: %d regressions\n", len(regressionCases))
	return nil
}

func main() {
	seed := time.Now().UnixNano() % 1_000_000_000
	if s := os.Getenv("TOLEAN_SEED"); s != "" {
		seed, _ = strconv.ParseInt(s, 10, 64)
	}
	programs := 100
	if s := os.Getenv("TOLEAN_PROGRAMS"); s != "" {
		programs, _ = strconv.Atoi(s)
	}
	if err := regressions(); err != nil {
		fmt.Printf("FAIL regressions: %v\n", err)
		os.Exit(1)
	}
	fmt.Printf("differential: seed %d, %d programs\n", seed, programs)
	if err := check(seed, programs); err != nil {
		fmt.Printf("FAIL (TOLEAN_SEED=%d): %v\n", seed, err)
		os.Exit(1)
	}
}

func check(seed int64, programs int) (err error) {
	root, err := filepath.Abs("../..")
	if err != nil {
		return err
	}
	toleanPath, err := filepath.Abs(tolean)
	if err != nil {
		return err
	}
	dir, err := os.MkdirTemp("", "tolean-differential-")
	if err != nil {
		return err
	}
	// The generated program, its main and the translation stay on a
	// failure, so that the failing program can be read and rerun.
	if os.Getenv("TOLEAN_KEEP") != "" {
		fmt.Printf("differential: files in %s\n", dir)
	} else {
		defer func() {
			if err != nil {
				fmt.Printf("differential: the failing program is in %s\n", dir)
			} else {
				os.RemoveAll(dir)
			}
		}()
	}

	g := &gen{r: rand.New(rand.NewSource(seed))}
	g.line("package main")
	g.line("")
	g.line("%s", namedTypes)
	var order []string
	var calls []call
	for p := range programs {
		start, first := g.out.Len(), len(order)
		g.callable = nil
		g.constants(p)
		g.structType(p)
		for _, j := range g.structMethods {
			order = append(order, fmt.Sprintf("%s.%sG%d", g.structName, g.structName, j))
		}
		if g.pointers {
			order = append(order, g.pointerRoots()...)
		}
		for j := range 1 + g.pick(4) {
			f := fn{name: fmt.Sprintf("P%dF%d", p, j), result: allTypes[g.pick(len(allTypes))]}
			if g.chance(0.25) {
				for range 1 + g.pick(2) {
					f.more = append(f.more, allTypes[g.pick(len(allTypes))])
				}
			}
			for range g.pick(4) {
				f.params = append(f.params, allTypes[g.pick(len(allTypes))])
			}
			g.function(&f)
			g.callable = append(g.callable, f)
			order = append(order, f.name)
			for range callsPerFunction {
				c := call{fn: f.name, results: f.results(), panics: f.panics}
				for _, t := range f.params {
					a, v, l := g.value(t)
					c.goArgs = append(c.goArgs, a)
					c.leanVals = append(c.leanVals, v)
					c.leanArgs = append(c.leanArgs, l)
				}
				calls = append(calls, c)
			}
		}
		if os.Getenv("TOLEAN_CERTIFY_ONLY") == "1" {
			sample := filepath.Join(dir, fmt.Sprintf("sample%d", p))
			if err := os.MkdirAll(sample, 0o755); err != nil {
				return err
			}
			source := "package main\n" + namedTypes + "\n" + g.out.String()[start:]
			if err := os.WriteFile(filepath.Join(sample, "gen.go"), []byte(source), 0o644); err != nil {
				return err
			}
			args := []string{"translate-go", "--certify"}
			for _, name := range order[first:] {
				args = append(args, "--root", name)
			}
			module := filepath.Join(sample, "Diff.lean")
			args = append(args, module, "Diff", "gen.go")
			if _, err := run(sample, toleanPath, args...); err != nil {
				return err
			}
			issue, err := differentialIssue(root, seed, p)
			if err != nil {
				return err
			}
			if err := certcheck.Compile(root, module, filepath.Join(sample, "DiffCert.lean"), issue); err != nil {
				return fmt.Errorf("program %d: %w", p, err)
			}
		}
	}
	if os.Getenv("TOLEAN_CERTIFY_ONLY") == "1" {
		fmt.Printf("differential: checked every claimed-covered function in %d programs (expected failures listed above)\n", programs)
		return nil
	}
// Keep the minimized index-order and call-argument regressions in the parser
// corpus and run the same runtime, interpreter, IR and printed-code checks.
for _, path := range []string{"corpus/parse/accept/call_field_order.go", "corpus/parse/accept/index_assign_order.go"} {
fixture, err := os.ReadFile(path)
if err != nil {
return err
}
g.out.WriteString(strings.TrimPrefix(string(fixture), "package main\n"))
}
order = append(order, "IndexAssignOrder")
for _, pair := range [][2]int{{13, -776}, {13, 677}, {13, 0}, {0, 13}, {1, 0}, {0, 1}} {
c := call{fn: "IndexAssignOrder", results: []ty{tInt}, panics: true}
for _, n := range pair {
s := strconv.Itoa(n)
c.goArgs = append(c.goArgs, s)
c.leanVals = append(c.leanVals, "(.int ("+s+"))")
c.leanArgs = append(c.leanArgs, "("+s+" : Int)")
}
calls = append(calls, c)
}
for _, name := range []string{"LogicalAndAssignOrder", "LogicalOrAssignOrder", "ArithmeticIndexOrder"} {
order = append(order, name)
for _, n := range []int{0, 1, 13, 677} {
s := strconv.Itoa(n)
calls = append(calls, call{fn: name, results: []ty{tInt}, panics: true,
goArgs: []string{s}, leanVals: []string{"(.int ("+s+"))"}, leanArgs: []string{"("+s+" : Int)"}})
}
}
order = append(order, "DivideIndexOrder")
for _, pair := range [][2]int{{677, 0}, {0, 0}, {0, 13}, {677, 13}} {
c := call{fn: "DivideIndexOrder", results: []ty{tInt}, panics: true}
for _, n := range pair {
s := strconv.Itoa(n)
c.goArgs = append(c.goArgs, s)
c.leanVals = append(c.leanVals, "(.int ("+s+"))")
c.leanArgs = append(c.leanArgs, "("+s+" : Int)")
}
calls = append(calls, c)
}
order = append(order, "NegateIndexOrder", "StructIndexOrder", "LogicalStructIndexOrder", "CallOrderSum", "CallFieldOrder",
	"CallLeftIndexOrder", "CallRightIndexOrder", "ComputedNestedIndexOrder", "LogicalRightIndexOrder", "SliceRightIndexOrder")
for _, test := range []struct {
name string
args []int
}{
{"CallFieldOrder", []int{13, 677}},
{"CallFieldOrder", []int{0, 1}},
{"CallFieldOrder", []int{0, 677}},
{"CallFieldOrder", []int{1, 0}},
{"CallLeftIndexOrder", []int{13, 677}},
{"CallLeftIndexOrder", []int{0, 677}},
{"CallLeftIndexOrder", []int{13, 0}},
{"CallLeftIndexOrder", []int{1, 0}},
{"CallLeftIndexOrder", []int{0, 1}},
{"CallLeftIndexOrder", []int{-1, 1}},
{"CallRightIndexOrder", []int{13, 677}},
{"CallRightIndexOrder", []int{0, 677}},
{"CallRightIndexOrder", []int{13, 0}},
{"CallRightIndexOrder", []int{1, 0}},
{"CallRightIndexOrder", []int{0, 1}},
{"CallRightIndexOrder", []int{-1, 1}},
{"ComputedNestedIndexOrder", []int{13, 677}},
{"ComputedNestedIndexOrder", []int{0, 677}},
{"ComputedNestedIndexOrder", []int{13, 0}},
{"ComputedNestedIndexOrder", []int{1, 0}},
{"ComputedNestedIndexOrder", []int{0, 1}},
{"ComputedNestedIndexOrder", []int{-1, 1}},
{"LogicalRightIndexOrder", []int{13, 677}},
{"LogicalRightIndexOrder", []int{0, 677}},
{"LogicalRightIndexOrder", []int{13, 0}},
{"LogicalRightIndexOrder", []int{1, 0}},
{"LogicalRightIndexOrder", []int{0, 1}},
{"LogicalRightIndexOrder", []int{-1, 1}},
{"SliceRightIndexOrder", []int{13, 677}},
{"SliceRightIndexOrder", []int{0, 677}},
{"SliceRightIndexOrder", []int{13, 0}},
{"SliceRightIndexOrder", []int{1, 0}},
{"SliceRightIndexOrder", []int{0, 1}},
{"SliceRightIndexOrder", []int{-1, 1}},
{"NegateIndexOrder", []int{13, 677}},
{"NegateIndexOrder", []int{1, 677}},
{"NegateIndexOrder", []int{1, 0}},
{"NegateIndexOrder", []int{0, 1}},
{"StructIndexOrder", []int{13, 677, 0}},
{"StructIndexOrder", []int{0, 677, 13}},
{"StructIndexOrder", []int{0, 0, 13}},
{"StructIndexOrder", []int{0, 1, 0}},
{"LogicalStructIndexOrder", []int{13, 677, 0}},
{"LogicalStructIndexOrder", []int{0, 677, 13}},
{"LogicalStructIndexOrder", []int{0, 0, 13}},
{"LogicalStructIndexOrder", []int{0, 1, 0}},
} {
c := call{fn: test.name, results: []ty{tInt}, panics: true}
if test.name == "LogicalRightIndexOrder" {
c.results = []ty{tBool}
}
if test.name == "CallFieldOrder" {
c.goArgs = []string{"[]int{0, 1}"}
c.leanVals = []string{"(.slice [.int 0, .int 1])"}
c.leanArgs = []string{"([0, 1] : List Int)"}
}
for _, n := range test.args {
s := strconv.Itoa(n)
c.goArgs = append(c.goArgs, s)
c.leanVals = append(c.leanVals, "(.int ("+s+"))")
c.leanArgs = append(c.leanArgs, "("+s+" : Int)")
}
calls = append(calls, c)
}
	source := g.out.String()
	if err := os.WriteFile(filepath.Join(dir, "gen.go"), []byte(source), 0o644); err != nil {
		return err
	}

	// Go: a main that prints each result on its own line.
	var m strings.Builder
	// show recovers a panic and prints its message.
	m.WriteString("package main\n\nimport \"fmt\"\n\n")
	m.WriteString("func show(f func() string) (s string) {\n\tdefer func() {\n" +
		"\t\tif r := recover(); r != nil {\n\t\t\ts = fmt.Sprint(\"panic: \", r)\n\t\t}\n\t}()\n" +
		"\treturn f()\n}\n\nfunc main() {\n")
	for _, c := range calls {
		// Each result, separated by tabs, which %q escapes.
		var formats, names []string
		for i, t := range c.results {
			format := "%d"
			switch t {
			case tBool:
				format = "%t"
			case tString:
				format = "%q"
			}
			formats = append(formats, format)
			names = append(names, fmt.Sprintf("r%d", i))
		}
		fmt.Fprintf(&m, "\tfmt.Println(show(func() string { %s := %s(%s); return fmt.Sprintf(%q, %s) }))\n",
			strings.Join(names, ", "), c.fn, strings.Join(c.goArgs, ", "),
			strings.Join(formats, "\t"), strings.Join(names, ", "))
	}
	m.WriteString("}\n")
	if err := os.WriteFile(filepath.Join(dir, "main.go"), []byte(m.String()), 0o644); err != nil {
		return err
	}
	goOut, err := run(dir, "go", "run", "gen.go", "main.go")
	if err != nil {
		return err
	}
	results := strings.Split(strings.TrimSuffix(goOut, "\n"), "\n")
	if len(results) != len(calls) {
		return fmt.Errorf("go run printed %d results for %d calls", len(results), len(calls))
	}

	// The translation that `tolean translate-go` prints.
	translated := filepath.Join(dir, "Diff.lean")
	translateArgs := []string{"translate-go"}
	for _, n := range order {
		translateArgs = append(translateArgs, "--root", n)
	}
	translateArgs = append(translateArgs, translated, "Diff", "gen.go")
	if _, err := run(dir, toleanPath, translateArgs...); err != nil {
		return err
	}
	text, err := os.ReadFile(translated)
	if err != nil {
		return err
	}
	body := strings.Replace(string(text), "import tolean.Go.Spec.Basic\n", "", 1)

	// Lean: the translation, then one #eval that parses gen.go once and runs
	// every call in the interpreter and in the IR, and one that runs every
	// call of the translation. Each prints every disagreement and fails.
	var l strings.Builder
	l.WriteString("import tolean.Go.Spec.Basic\nimport tolean.Go.Syntax.Parser\nimport tolean.Go.Proof.Package\nimport tolean.Go.Spec.Run\nimport tolean.Go.Translate.Pointers\n")
	l.WriteString(body)
	l.WriteString("\nopen tolean.Go\n\n")
	fmt.Fprintf(&l, "def source : String := %s\n\n", leanString(source))
	quoted := make([]string, len(order))
	for i, n := range order {
		quoted[i] = strconv.Quote(n)
	}
	fmt.Fprintf(&l, "def order : List String := [%s]\n\n", strings.Join(quoted, ", "))
	var vals, translatedChecks []string
	for i, c := range calls {
		var leanResult, leanVal string
		label := fmt.Sprintf("%s(%s) = %s", c.fn, strings.Join(c.goArgs, ", "), results[i])
		leanCall := fmt.Sprintf("Diff.%s %s", c.fn, strings.Join(c.leanArgs, " "))
		if msg, ok := strings.CutPrefix(results[i], "panic: "); ok {
			if !c.panics {
				return fmt.Errorf("%s panics, but the generator wrote no division or call that may panic", label)
			}
			kind, err := panickind.Of(msg)
			if err != nil {
				return fmt.Errorf("%s: %v", label, err)
			}
			vals = append(vals, fmt.Sprintf("  (%q, [%s], .error (.panic .%s))", c.fn, strings.Join(c.leanVals, ", "), kind))
			translatedChecks = append(translatedChecks, fmt.Sprintf("  (%s, match %s with | .error e => e == .%s | .ok _ => false)",
				leanString(label), leanCall, kind))
			continue
		}
		parts := strings.Split(results[i], "\t")
		if len(parts) != len(c.results) {
			return fmt.Errorf("go run printed %q for %d results", results[i], len(c.results))
		}
		var leanResults, leanVals []string
		for j, t := range c.results {
			switch t {
			case tBool:
				leanResult, leanVal = parts[j], "(.bool "+parts[j]+")"
			case tString:
				s, err := strconv.Unquote(parts[j])
				if err != nil {
					return fmt.Errorf("go run printed %q", results[i])
				}
				leanResult = leanString(s)
				leanVal = "(.str " + leanResult + ")"
			default:
				leanResult = "(" + parts[j] + " : Int)"
				leanVal = "(.int (" + parts[j] + "))"
			}
			leanResults = append(leanResults, leanResult)
			leanVals = append(leanVals, leanVal)
		}
		// Several results are a tuple in Lean and a right-nested pair in the
		// interpreter.
		leanResult = leanResults[0]
		if len(leanResults) > 1 {
			leanResult = "(" + strings.Join(leanResults, ", ") + ")"
		}
		leanVal = leanVals[len(leanVals)-1]
		for j := len(leanVals) - 2; j >= 0; j-- {
			leanVal = "(.pair " + leanVals[j] + " " + leanVal + ")"
		}
		vals = append(vals, fmt.Sprintf("  (%q, [%s], .ok %s)", c.fn, strings.Join(c.leanVals, ", "), leanVal))
		check := fmt.Sprintf("%s == %s", leanCall, leanResult)
		if c.panics {
			check = fmt.Sprintf("match %s with | .ok v => v == %s | .error _ => false", leanCall, leanResult)
		}
		translatedChecks = append(translatedChecks, fmt.Sprintf("  (%s, %s)", leanString(label), check))
	}
	chunks(&l, "calls", "(String × List Eval.Val × Except Eval.Val Eval.Val)", vals)
	l.WriteString(`/-- The results of a call, with commas between them. -/
def plain : Eval.Val → String
  | .int i => toString i
  | .bool b => toString b
  | .str s => s.quote
  | .pair a b => plain a ++ ", " ++ plain b
  | _ => "another value"

`)
	l.WriteString(`#eval show IO Unit from do
  let original ← match Syntax.parse source with
    | .ok file => pure file.decls
    | .error _ => throw (IO.userError "tolean cannot parse gen.go")
  -- The interpreter and the IR run the owner form. The interpreter over the
  -- store runs the program as it is, with real pointers.
  let decls := Pointers.lower original
  let program := Eval.program decls
  let out := Pure.translateFuncs decls order
  let known := out.map (·.2)
  -- The reason for each refusal, as gen.go:LINE:COL: REASON, so that a
  -- generator bug shows where it is.
  let refusals := order.filterMap fun n =>
    match Pure.findFunc decls n with
    | none => some s!"{n}: not found"
    | some d => match Pure.translateFunc ⟨program, known⟩ d with
      | .ok _ => if known.any (·.name == n) then none else some s!"{n}: calls a refused function"
      | .error e => some s!"{n}: gen.go:{e}"
  unless refusals.isEmpty do
    throw (IO.userError ("the proved path refuses generated functions:\n" ++ "\n".intercalate refusals))
  let fs := IR.functions (out.map (·.1))
  -- The value that a call returns, or the panic, as text: Except has no
  -- BEq instance.
  let text : Option (Except Eval.Val Eval.Val) → String
    | some (.ok v) => s!"value {repr v}"
    | some (.error v) => s!"panic {repr v}"
    | none => "no result"
  -- The interpreter over the store takes each argument with its type.
  let stored := Run.program {} original
  let basic : Eval.Val → Option Memory.Val
    | .int i => some (.int i)
    | .bool b => some (.bool b)
    | .str s => some (.str s)
    | _ => none
  -- A slice argument gets an array of its own.
  let input : Eval.Val → StateT Memory.Store Option Memory.Val
    | .slice vs => do
      let ws ← (vs.mapM basic : Option (List Memory.Val))
      let (r, m) := Memory.newSlice (← get) ws vs.length
      set m
      return .slice (some r)
    | v => (basic v : Option Memory.Val)
  let result : List Run.TVal → String := fun vs => ", ".intercalate (vs.map fun (v, _) => match v with
    | .int i => toString i
    | .bool b => toString b
    | .str s => s.quote
    | _ => "another value")
  let panicText (p : Panic) : String := "panic " ++ ((reprStr p).splitOn ".").getLast!
  let storeWant : Except Eval.Val Eval.Val → String
    | .error (.panic p) => panicText p
    | .error _ => "another panic"
    | .ok v => plain v
  let runStore (f : String) (args : List Eval.Val) : String :=
    let out := do
      let fn ← stored.funcs.lookup f
      let (typed, m) ← ((fn.params.zip args).mapM fun (q : Run.Param × Eval.Val) => do
        return (← input q.2, ← (Run.typeOf stored q.1.2 : Option Run.Ty))).run []
      -- Each iteration of a loop takes fuel, and a loop up to the length of a
      -- string that another loop builds has thousands.
      Run.run stored 100000 f typed m
    match out with
    | some (.ok vs, _) => result vs
    | some (.error e, _) => panicText e
    | none => "no result"
  let mut bad : Array String := #[]
  for (f, args, want) in calls do
    let stored := runStore f args
    if stored != storeWant want then
      bad := bad.push s!"store interpreter: {f} {repr args} gives {stored}, Go gives {storeWant want}"
    let want := text (some want)
    -- From left to right, the later operand first, and a mix of the two.
    let orders : List (Syntax.Expr → Bool) :=
      [fun _ => false, fun _ => true, fun e => e.span.start.col % 2 == 0]
    for late in orders do
      let got := text (Eval.runIn (program.ordered late) f args)
      if got != want then
        bad := bad.push s!"interpreter: {f} {repr args} gives {got}, Go gives {want}"
    let got := text (IR.runIn fs ⟨"", f⟩ args)
    if got != want then
      bad := bad.push s!"IR: {f} {repr args} gives {repr got}, Go gives {repr want}"
  unless bad.isEmpty do
    throw (IO.userError ("\n".intercalate bad.toList))

`)
	chunks(&l, "translated", "(String × Bool)", translatedChecks)
	l.WriteString(`#eval show IO Unit from do
  let bad := translated.filter (!·.2)
  unless bad.isEmpty do
    throw (IO.userError ("the translation disagrees with Go:\n" ++ "\n".intercalate (bad.map (·.1))))
`)
	check := filepath.Join(dir, "Check.lean")
	if err := os.WriteFile(check, []byte(l.String()), 0o644); err != nil {
		return err
	}
	if _, err := run(root, "lake", "env", "lean", check); err != nil {
		return err
	}
	fmt.Printf("differential: %d functions and %d calls agree with go run\n", len(order), len(calls))
	return nil
}

func differentialIssue(root string, seed int64, program int) (string, error) {
	text, err := os.ReadFile(filepath.Join(root, "tests/certificates/expected-failures.tsv"))
	if err != nil {
		return "", err
	}
	key := fmt.Sprintf("go-differential:%d:%d", seed, program)
	for _, line := range strings.Split(string(text), "\n") {
		fields := strings.Fields(line)
		if len(fields) == 2 && fields[0] == key {
			return fields[1], nil
		}
	}
	return "", nil
}
