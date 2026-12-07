package main

import (
	"fmt"
	"go/ast"
	"go/parser"
	"go/token"
	"math/rand"
	"testing"
)

// These seeds exposed missing slice guards in the differential generator.
var sliceGuardSeeds = []int64{237909262, 148449362, 9114288, 93647850}

func guardGenerator(seed int64) *gen {
	g := &gen{r: rand.New(rand.NewSource(seed))}
	for j, t := range allTypes {
		g.locals = append(g.locals,
			&local{name: fmt.Sprintf("p%d", j), t: t, mutable: true},
			&local{name: fmt.Sprintf("xs%d", j), t: tSlice, elem: t, mutable: true})
	}
	return g
}

func hasSlice(e ast.Node) bool {
	found := false
	ast.Inspect(e, func(n ast.Node) bool {
		if _, ok := n.(*ast.SliceExpr); ok {
			found = true
		}
		return true
	})
	return found
}

func hasCheck(e ast.Node) bool {
found := false
ast.Inspect(e, func(n ast.Node) bool {
switch n := n.(type) {
case *ast.IndexExpr, *ast.SliceExpr:
found = true
case *ast.BinaryExpr:
if n.Op == token.QUO || n.Op == token.REM {
// The generator writes nonzero literal divisors without a panic check.
if _, literal := n.Y.(*ast.BasicLit); !literal {
found = true
}
}
}
return true
})
return found
}

func TestSliceLiteralCheckBudget(t *testing.T) {
keyed, nested, checked := 0, 0, 0
for _, seed := range append([]int64{667750276}, sliceGuardSeeds...) {
t.Run(fmt.Sprint(seed), func(t *testing.T) {
g := guardGenerator(seed)
for range 200 {
mark := len(g.locals)
g.lineChecks = g.checks
g.sliceLocal()
g.locals = g.locals[:mark]
}
source := "package main\nfunc F() {\n"+g.out.String()+"}\n"
file, err := parser.ParseFile(token.NewFileSet(), "gen.go", source, 0)
if err != nil {
t.Fatal(err)
}
ast.Inspect(file, func(n ast.Node) bool {
lit, ok := n.(*ast.CompositeLit)
if !ok {
return true
}
array, ok := lit.Type.(*ast.ArrayType)
if !ok {
return true
}
if _, ok := array.Elt.(*ast.ArrayType); ok {
nested++
}
checks := 0
for _, elt := range lit.Elts {
if _, ok := elt.(*ast.KeyValueExpr); ok {
keyed++
}
if hasCheck(elt) {
checks++
}
}
if checks > 0 {
checked++
}
if checks > 1 {
t.Errorf("slice literal has checks in %d elements: %s", checks, source[lit.Pos()-1:lit.End()-1])
}
return true
})
})
}
if keyed == 0 || nested == 0 || checked == 0 {
t.Fatalf("missing literal coverage: keyed=%d nested=%d checked=%d", keyed, nested, checked)
}
}

func TestNestedAppendSliceGuard(t *testing.T) {
	for _, seed := range sliceGuardSeeds {
		t.Run(fmt.Sprint(seed), func(t *testing.T) {
			appends := 0
			for _, saved := range []bool{false, true} {
				g := guardGenerator(seed)
				g.noSlice = saved
				for range 100 {
					mark := len(g.locals)
					g.nestedLocal()
					g.locals = g.locals[:mark]
					if g.noSlice != saved {
						t.Fatal("nestedLocal changed the enclosing slice guard")
					}
				}
				file, err := parser.ParseFile(token.NewFileSet(), "gen.go",
					"package main\nfunc F() {\n"+g.out.String()+"}\n", 0)
				if err != nil {
					t.Fatal(err)
				}
				ast.Inspect(file, func(n ast.Node) bool {
					call, ok := n.(*ast.CallExpr)
					if !ok {
						return true
					}
					name, ok := call.Fun.(*ast.Ident)
					if !ok || name.Name != "append" {
						return true
					}
					appends++
					for _, arg := range call.Args {
						if hasSlice(arg) {
							t.Errorf("append argument at offset %d contains a refused slice", arg.Pos())
						}
					}
					return true
				})
			}
			if appends == 0 {
				t.Fatal("the test did not generate an append")
			}
		})
	}
}

func TestStringIndexSliceGuard(t *testing.T) {
	for _, seed := range sliceGuardSeeds {
		t.Run(fmt.Sprint(seed), func(t *testing.T) {
			computed := 0
			for _, saved := range []bool{false, true} {
				g := guardGenerator(seed)
				g.noSlice = saved
				for range 100 {
					g.lineChecks = g.checks
					expr, ok := g.index(tInt, 2)
					if g.noSlice != saved {
						t.Fatal("index changed the enclosing slice guard")
					}
					if !ok {
						continue
					}
					e, err := parser.ParseExpr(expr)
					if err != nil {
						t.Fatal(err)
					}
					call := e.(*ast.CallExpr)
					index := call.Args[0].(*ast.IndexExpr).Index
					if _, literal := index.(*ast.BasicLit); !literal {
						computed++
					}
					if hasSlice(index) {
						t.Errorf("string index contains a slice generated before its base: %s", expr)
					}
				}
			}
			if computed == 0 {
				t.Fatal("the test did not generate a computed index")
			}
		})
	}
}

// programSource writes the programs of a differential seed as check does,
// without the regression fixtures.
func programSource(seed int64, programs int) string {
	g := &gen{r: rand.New(rand.NewSource(seed))}
	g.line("package main")
	g.line("")
	g.line("%s", namedTypes)
	for p := range programs {
		g.callable = nil
		g.constants(p)
		g.structType(p)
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
			for range callsPerFunction {
				for _, t := range f.params {
					g.value(t)
				}
			}
		}
	}
	return g.out.String()
}

// checkOrder mirrors Pure.orderScope on Go syntax. It reports whether e
// holds hoisted checks, inside a call or a logical operation, and ordinary
// checks outside them, and false when an ordinary check precedes a later
// hoisted one.
type checkOrder struct{ hoisted, ordinary, ok bool }

func orderJoin(a, b checkOrder) checkOrder {
	if !a.ok || !b.ok || a.ordinary && b.hoisted {
		return checkOrder{}
	}
	return checkOrder{a.hoisted || b.hoisted, a.ordinary || b.ordinary, true}
}

func orderHoist(a checkOrder) checkOrder {
	return checkOrder{a.hoisted || a.ordinary, false, a.ok}
}

var checkFree = checkOrder{ok: true}
var ordinaryCheck = checkOrder{ordinary: true, ok: true}

func orderList(es []ast.Expr) checkOrder {
	o := checkFree
	for _, e := range es {
		o = orderJoin(o, orderOf(e))
	}
	return o
}

// conversions are the type names that the generator converts to; the
// translator erases a conversion, so it does not hoist its operand.
var conversions = map[string]bool{"int": true, "int64": true, "Count": true, "Wide": true, "Flag": true}

func orderOf(e ast.Expr) checkOrder {
	switch e := e.(type) {
	case *ast.ParenExpr:
		return orderOf(e.X)
	case *ast.UnaryExpr:
		return orderOf(e.X)
	case *ast.SelectorExpr:
		return orderOf(e.X)
	case *ast.KeyValueExpr:
		return orderOf(e.Value)
	case *ast.CompositeLit:
		return orderList(e.Elts)
	case *ast.CallExpr:
		if id, ok := e.Fun.(*ast.Ident); ok && conversions[id.Name] && len(e.Args) == 1 {
			return orderOf(e.Args[0])
		}
		return orderHoist(orderList(e.Args))
	case *ast.IndexExpr:
		return orderJoin(orderList([]ast.Expr{e.X, e.Index}), ordinaryCheck)
	case *ast.SliceExpr:
		return orderJoin(orderList([]ast.Expr{e.X, e.Low, e.High}), ordinaryCheck)
	case *ast.BinaryExpr:
		o := orderJoin(orderOf(e.X), orderOf(e.Y))
		switch e.Op {
		case token.LAND, token.LOR:
			return orderHoist(o)
		case token.QUO, token.REM:
			if _, literal := e.Y.(*ast.BasicLit); !literal {
				return orderJoin(o, ordinaryCheck)
			}
		}
		return o
	}
	return checkFree
}

// TestGeneratedCheckOrder generates whole programs and checks that no
// statement puts an ordinary check before a check that gc hoists, in
// literal elements, operands, call arguments or several values (#491).
func TestGeneratedCheckOrder(t *testing.T) {
	logical, calls := 0, 0
	for _, seed := range append([]int64{141, 667750276}, sliceGuardSeeds...) {
		t.Run(fmt.Sprint(seed), func(t *testing.T) {
			source := programSource(seed, 100)
			fset := token.NewFileSet()
			file, err := parser.ParseFile(fset, "gen.go", source, 0)
			if err != nil {
				t.Fatal(err)
			}
			check := func(n ast.Node, es []ast.Expr) {
				if !orderList(es).ok {
					t.Errorf("%s: an ordinary check precedes a hoisted one: %s",
						fset.Position(n.Pos()), source[n.Pos()-1:n.End()-1])
				}
			}
			ast.Inspect(file, func(n ast.Node) bool {
				switch n := n.(type) {
				case *ast.AssignStmt:
					check(n, n.Rhs)
				case *ast.ValueSpec:
					check(n, n.Values)
				case *ast.ReturnStmt:
					check(n, n.Results)
				case *ast.IfStmt:
					check(n.Cond, []ast.Expr{n.Cond})
				case *ast.BinaryExpr:
					if (n.Op == token.LAND || n.Op == token.LOR) && hasCheck(n) {
						logical++
					}
				case *ast.CallExpr:
					for _, a := range n.Args {
						if hasCheck(a) {
							calls++
							break
						}
					}
				}
				return true
			})
		})
	}
	if logical == 0 || calls == 0 {
		t.Fatalf("missing coverage: logical=%d calls=%d", logical, calls)
	}
}

// TestElementSetIndex checks that no generated xs[i] = e with a checked e
// reads xs[a:] in i. The subset refuses that statement, and the string
// translation then fails on another construct (#498). A slice in i is
// accepted when e has no checks, so that family must still be generated.
func TestElementSetIndex(t *testing.T) {
sets, sliceIndices := 0, 0
seeds := append([]int64{1597463007, 141, 667750276}, sliceGuardSeeds...)
for seed := range int64(100) {
seeds = append(seeds, seed)
}
for _, seed := range seeds {
		t.Run(fmt.Sprint(seed), func(t *testing.T) {
			source := programSource(seed, 100)
			fset := token.NewFileSet()
			file, err := parser.ParseFile(fset, "gen.go", source, 0)
			if err != nil {
				t.Fatal(err)
			}
			ast.Inspect(file, func(n ast.Node) bool {
				a, ok := n.(*ast.AssignStmt)
				if !ok || len(a.Lhs) != 1 || len(a.Rhs) != 1 {
					return true
				}
				ix, ok := a.Lhs[0].(*ast.IndexExpr)
if !ok {
					return true
				}
checked := hasCheck(a.Rhs[0])
if checked {
sets++
}
if hasSlice(ix.Index) {
sliceIndices++
if checked {
						t.Errorf("%s: the index reads xs[a:] before a checked value: %s",
							fset.Position(a.Pos()), source[a.Pos()-1:a.End()-1])
					}
}
				return true
			})
		})
	}
	if sets == 0 {
		t.Fatal("no element set with a checked value")
	}
if sliceIndices == 0 {
t.Fatal("no element set with a slice in its index and an unchecked value")
}
t.Logf("generated %d checked values and %d slice indices with unchecked values", sets, sliceIndices)
}
