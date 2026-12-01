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
