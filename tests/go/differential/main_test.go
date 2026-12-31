package main

import (
	"fmt"
	"go/ast"
	"go/parser"
	"go/token"
	"maps"
	"math/rand"
	"testing"
)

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

// kinds returns the kinds of the panics that e can cause, in kinds of the
// generator. It calls refused for operands whose panics have different kinds,
// as Pure.anyOrder refuses them.
func kinds(e ast.Expr, refused func(ast.Node)) map[kind]bool {
	switch e := e.(type) {
	case *ast.ParenExpr:
		return kinds(e.X, refused)
	case *ast.UnaryExpr:
		return kinds(e.X, refused)
	case *ast.SelectorExpr:
		return kinds(e.X, refused)
	case *ast.KeyValueExpr:
		return kinds(e.Value, refused)
	case *ast.CompositeLit:
		return operandKinds(e, e.Elts, refused)
	case *ast.CallExpr:
		return operandKinds(e, e.Args, refused)
	case *ast.IndexExpr:
		return with(operandKinds(e, []ast.Expr{e.X, e.Index}, refused), index)
	case *ast.SliceExpr:
		return with(operandKinds(e, []ast.Expr{e.X, e.Low}, refused), sliceBound)
	case *ast.BinaryExpr:
		ks := operandKinds(e, []ast.Expr{e.X, e.Y}, refused)
		if e.Op == token.QUO || e.Op == token.REM {
			// The generator writes nonzero literal divisors, which cannot panic.
			if _, literal := e.Y.(*ast.BasicLit); !literal {
				ks = with(ks, divide)
			}
		}
		return ks
	}
	return nil
}

func with(ks map[kind]bool, k kind) map[kind]bool {
	out := map[kind]bool{k: true}
	for k := range ks {
		out[k] = true
	}
	return out
}

func operandKinds(n ast.Node, es []ast.Expr, refused func(ast.Node)) map[kind]bool {
	all := map[kind]bool{}
	for _, e := range es {
		ks := kinds(e, refused)
		if len(all) > 0 && len(ks) > 0 && (len(all) > 1 || len(ks) > 1 || !maps.Equal(all, ks)) {
			refused(n)
		}
		maps.Copy(all, ks)
	}
	return all
}

// TestGeneratedOperandKinds generates whole programs and checks that no two
// operands can panic in different ways. It also requires that the programs
// hold operands that can both panic, and operations whose own check has
// another kind than those of their operands.
func TestGeneratedOperandKinds(t *testing.T) {
	both, mixed, sets := 0, 0, 0
	seeds := []int64{141, 667750276, 1597463007, 237909262, 148449362, 9114288, 93647850}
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
			refused := func(n ast.Node) {
				t.Errorf("%s: two operands can panic in different ways: %s",
					fset.Position(n.Pos()), source[n.Pos()-1:n.End()-1])
			}
			silent := func(ast.Node) {}
			check := func(n ast.Node, es []ast.Expr) {
				if len(operandKinds(n, es, refused)) > 1 {
					mixed++
				}
			}
			ast.Inspect(file, func(n ast.Node) bool {
				switch n := n.(type) {
				case *ast.AssignStmt:
					es := n.Rhs
					if len(n.Lhs) == 1 {
						if ix, ok := n.Lhs[0].(*ast.IndexExpr); ok {
							es = []ast.Expr{ix.Index, n.Rhs[0]}
							if len(kinds(ix.Index, silent)) > 0 && len(kinds(n.Rhs[0], silent)) > 0 {
								sets++
							}
						}
					}
					check(n, es)
				case *ast.ValueSpec:
					check(n, n.Values)
				case *ast.ReturnStmt:
					check(n, n.Results)
				case *ast.IfStmt:
					check(n.Cond, []ast.Expr{n.Cond})
				case *ast.BinaryExpr:
					if len(kinds(n.X, silent)) > 0 && len(kinds(n.Y, silent)) > 0 {
						both++
					}
				}
				return true
			})
		})
	}
	if both == 0 || mixed == 0 || sets == 0 {
		t.Fatalf("missing coverage: both=%d mixed=%d sets=%d", both, mixed, sets)
	}
	t.Logf("both=%d mixed=%d sets=%d", both, mixed, sets)
}
