package main

import (
	"errors"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"slices"
	"strings"
)

// These cases exercise ordinary translation, not the certificate path.
func checkLocalTranslation() error {
	dir, err := os.MkdirTemp("", "tolean-local-")
	if err != nil {
		return err
	}
	defer os.RemoveAll(dir)
	const generic = `func Identity[T any](v T) T { return v }
`
	const counter = `type Counter struct{ N int }
func (c *Counter) Inc() { c.N = c.N + 1 }
`
	cases := []struct{ root, body, guard, refusal string }{
		{"AddOne", generic + `func AddOne(n int) int { return n + 1 }`, `Example.AddOne 4 == 5`, ""},
		// An `init` function and a function that the roots do not reach can
		// change a package-level variable before a root reads it (#559).
		{"F", `var G = 1
func init() { G = 5 }
func F() int { return G }`, "", "'init' may assign the package-level variable 'G'"},
		{"F", `var G = 1
func Set() { G = 5 }
func F() int { return G }`, "", "'Set' may assign the package-level variable 'G'"},
		{"F", `var G = 1
var side = func() int { G = 9; return 0 }()
func F() int { return G }`, "", "the first value of 'side' may assign the package-level variable 'G'"},
		{"F", `var xs = []int{1}
func init() { ys := xs; ys[0] = 7 }
func F() int { return xs[0] }`, "", "'init' can get the value of the package-level variable 'xs'"},
		{"F", `var xs = []int{1}
func F() []int { return xs }
func init() { ys := F(); ys[0] = 99 }`, "", "'init' can get the value of the package-level variable 'xs'"},
		{"F", `type T struct{ n int }
var xs = []int{1}
func (t T) Get() []int { return xs }
func init() { var t T; get := t.Get; ys := get(); ys[0] = 99 }
func F() int { var t T; return t.Get()[0] }`, "", "'init' can get the value of the package-level variable 'xs'"},
		{"F", `var xs = []int{1}
var ys = get()
func get() []int { return xs }
func F() int { return get()[0] }`, "", "the variable 'ys' can share the value of 'xs'"},
		{"F", `var xs = []int{1}
func F() int { return xs[0] }
func main() { println(F()) }`, `Shown.text Example.F == "1"`, ""},
		{"F", `var g = 1
var side = func() int { g = 5; return 0 }()
func F() int { return g }`, "", "the first value of 'side' may assign the package-level variable 'g'"},
		{"F", `var G = 1
func Other() int { G := 2; G = 3; return G }
func F() int { return G }`, `Example.F == 1`, ""},
		{"F", `var xs = []int{1}
var ys = xs
func F() int { return xs[0] }`, "", "the variable 'ys' can share the value of 'xs'"},
		{"F", `var G = 1
var c int
func init() { c++ }
func F() int { return G }`, `Example.F == 1`, ""},
		{"F", `var Max = 10 * 1024
func Other() int { return Max }
func F() int { return Max }`, `Example.F == 10240`, ""},
		{"F", `import "errors"
var ErrA = errors.New("a")
func Other() error { return ErrA }
func F(e error) bool { return e == nil || Max > 1 && ErrA != nil }
const Max = 2`, `Example.F none == true`, ""},
		// Two errors.New values differ, also with one text (#548).
		{"F", `import "errors"
var ErrA = errors.New("same")
var ErrB = errors.New("same")
func F() (bool, bool) { return ErrA == ErrB, ErrA == ErrA }`, `Example.F == (false, true)`, ""},
		{"F", `import "errors"
var ErrA = errors.New("same")
var ErrB = errors.New("same")
func get() error { return ErrB }
func F() (bool, bool) { e := errors.New("same"); return e == ErrA, get() != ErrA }`, `Example.F == (false, true)`, ""},
		{"F", `import "errors"
func F() bool { a := errors.New("x"); b := errors.New("x"); return a == b }`, "", "Go compares two errors by identity"},
		// The output must compile, or the program is refused (#560).
		{"F", `func F() bool { var xs []int; ys := []int{}; return xs == nil && ys != nil }`, "", "the output cannot tell nil from an empty value"},
		{"F", `func F(xs []int) bool { return nil == xs }`, "", "the output cannot tell nil from an empty value"},
		{"F", `func fact(n int) int { if n <= 1 { return 1 }; return n * fact(n-1) }
func F() int { return fact(5) }`, "", "the output must define 'fact' before this use"},
		{"F", `func even(n int) bool { if n == 0 { return true }; return odd(n - 1) }
func odd(n int) bool { if n == 0 { return false }; return even(n - 1) }
func F() bool { return even(4) }`, "", "a recursive function is not supported"},
		{"F", `func fill(xs []int, n int) { xs[0] = n; if n > 0 { fill(xs, n-1) } }
func F() int { xs := []int{0}; fill(xs, 3); return xs[0] }`, "", "not supported"},
		{"F", `type A struct{ b B }
type B struct{ n int }
func (b B) Len() int { return b.n }
func (a A) Len() int { return a.b.Len() }
func F() int { a := A{b: B{n: 3}}; return a.Len() }`, `Example.F == 3`, ""},
		{"F", `var A = B + 1
var B = 2
func F() int { return A }`, `Example.F == 3`, ""},
		{"F", `var A = f()
func f() int { return B * 2 }
var B = 4
func F() int { return A }`, `Example.F == 8`, ""},
		{"F", `func F() int { return outer() }
func outer() int { return g + h }
var h = inner() + g
func inner() int { return g * 2 }
var g = helper(2)
func helper(n int) int { if n > 1 { return n * k }; return k }
const k = 7`, `Example.F == 56`, ""},
		{"F", `func at(n int) int { xs := []int{1}; return xs[n] }
var P = at(0)
func F() int { return P }`, "", "the first value of 'P' can panic"},
		{"F", `func F(ys []int) []int { return append([]int{}, ys...) }`, "", "passing a slice with '...' is not supported"},
		{"F", `func F(ys []int) int { n := 0; for _ := range ys { n++ }; return n }`, "", "this range with ':=' declares no variable"},
		{"F", `func F(ys []int) int { n := 0; for _, _ := range ys { n++ }; return n }`, "", "this range with ':=' declares no variable"},
		// `append` can write to an array that another slice shares (#547).
		{"F", `func F() int { base := make([]int, 0, 4); a := append(base, 1); b := append(base, 2); return a[0]*10 + b[0] }`, "", "append can write to an array that another slice shares"},
		{"F", `func F() int { xs := make([]int, 0, 4); ys := xs; ys = append(ys, 1); xs = append(xs, 2); return ys[0] }`, "", "another name can share the slice 'ys'"},
		{"F", `func F() int { base := make([]int, 0, 4); base = append(base, 1); a := append(base, 2); base = append(base, 3); return a[1] }`, "", "another name can share the slice 'base'"},
		{"F", `func add(p []int, v int) []int { return append(p, v) }
func F() int { base := make([]int, 0, 4); a := add(base, 1); b := add(base, 2); return a[0]*10 + b[0] }`, "", "'add' appends to this argument"},
		{"F", `type S struct{ n int }
func (s S) Add(p []int, v int) []int { return append(p, v) }
func F() int { s := S{}; base := make([]int, 0, 4); a := s.Add(base, 1); b := s.Add(base, 2); return a[0]*10 + b[0] }`, "", "'S.Add' appends to this argument"},
		{"F", `type I interface{ V() int }
func add(x I, p []int, v int) []int { _ = x.V(); return append(p, v) }
func F(x I) int { base := make([]int, 0, 4); a := add(x, base, 1); b := add(x, base, 2); return a[0]*10 + b[0] }`, "", "'add' appends to this argument"},
		{"F", `type I interface{ V() int }
func down(x I, n int) int { v := x.V(); if n == 0 { return v }; w := down(x, n-1); return w }
func F(x I) int { v := down(x, 3); return v }`, "", "a recursive function is not supported"},
		{"F", `type S struct{ xs []int }
func F() int { s := S{xs: make([]int, 0, 4)}; t := s; s.xs = append(s.xs, 1); t.xs = append(t.xs, 2); return s.xs[0] }`, "", "append can write to an array that another slice shares"},
		{"F", `func F() ([]int, []int) { xs := make([]int, 0, 4); return append(xs, 7), append(xs, 8) }`, "", "append can write to an array that another slice shares"},
		{"F", `func F() []int { xs := []int{}; for i := 0; i < 3; i++ { xs = append(xs, i) }; return append(xs, 9) }`, `Example.F == [0,1,2,9]`, ""},
		{"F", `func F() ([]int, int) { var xs []int; xs = append(xs, 7); return append(xs, 8), 3 }`, `Example.F == ([7,8],3)`, ""},
		{"F", `func add(p []int, v int) []int { return append(p, v) }
func F() []int { return add(append([]int{}, 1), 2) }`, `Example.F == [1,2]`, ""},
		// Go evaluates an operator on constants exactly (#549).
		{"F", `func F() bool { return 9223372036854775807+1 > 0 }`, `Example.F == true`, ""},
		{"F", `const K = 9223372036854775807
func F() bool { return K*4 > 0 }`, `Example.F == true`, ""},
		{"F", `const K = 9223372036854775807
func F() int { return K * 4 / 8 }`, `Example.F == 4611686018427387903`, ""},
		{"F", `func F() int { return -7 / 2 }`, `Example.F == -3`, ""},
		{"F", `func F() int { return -7 % 2 }`, `Example.F == -1`, ""},
		{"F", `const K = 4611686018427387904
func F(K int) bool { return K*4 > 0 }`, `Example.F 4611686018427387904 == false`, ""},
		{"F", `func F() int { return 1 / 0 * 2 }`, "", "this constant expression is not supported"},
		{"F", generic + `func F(Identity int) int { return Identity+1 }`, `Example.F 4 == 5`, ""},
		{"F", generic + `type S struct{Identity int}
func F() int { s:=S{Identity:1}; return s.Identity }`, `Example.F == 1`, ""},
		{"F", `func F(false bool) (bool,bool) { m:=make(map[int]bool); v,ok:=m[1]; return v,ok }`, `Example.F true == (false,false)`, ""},
		{"F", `const entry = 3
func F() int {m:=make(map[int]int); m[1]=4; v,_:=m[1]; return v+entry}`, `Example.F == 7`, ""},
		{"F", `type A struct{N int}
type B struct{N int}
func F()int{a:=&A{}; b:=&B{}; a.Inc(); b.Inc();return a.N+b.N}
func(a *A)Inc(){a.N++}
func(b *B)Inc(){b.N++}`, `Example.F == 2`, ""},
		{"F", `type C struct{N int}
func(c *C) Inc(){if c.N==0 {c.N++;return} else {c.N+=2;return}}
func F()int {C:=&C{}; C.Inc();return C.N}`, `Example.F == 1`, ""},
		{"C.Print", `type C struct{ N int }
type Logger interface{ Log(n int) }
func(c *C) Print(l Logger){ l.Log(c.N) }`, `true`, ""},
		{"F", `func len[T any](x T) int {return 77}
func F(s string) int {return len(s)}`, "", "type parameters"},
		{"F", generic + `func G[T any](x T) T {return Identity(x)}
func F() int {return 2}`, `Example.F == 2`, ""},
		{"C.Print", `type C struct{N int}
type Logger interface{Log(n int)}
func(c *C) Print(l Logger){if c.N==0 { c:=1; c++; l.Log(c) } }`, `true`, ""},
		{"F", `type C struct{N int}
func(c *C) Inc(){switch c.N {case 0: c.N++; return; default: c.N+=2; return}}
func F()int {c:=&C{}; c.Inc();return c.N}`, `Example.F == 1`, ""},
		{"F", generic + `func G[T any](x T)T{return Identity(x)}
func F(G int)int{return G+1}`, `Example.F 2 == 3`, ""},
		{"F", `func F(s string)(int,bool){m:=make(map[int]int);m[len(s)]=1;v,ok:=m[2];return v,ok}`, `Example.F "é" == (1,true)`, ""},
		{"F", `func F(nil int)(int,bool){m:=make(map[int]int);m[nil]=1;v,ok:=m[2];return v,ok}`, `Example.F 2 == (1,true)`, ""},
		{"F", `func F(List int)(int,bool){m:=make(map[int]int);m[List]=3;v,ok:=m[List];return v,ok}`, `Example.F 2 == (3,true)`, ""},
		{"F", `const nil=2
func F()(int,bool){m:=make(map[int]int);m[nil]=1;v,ok:=m[2];return v,ok}`, `Example.F == (1,true)`, ""},
		{"F", `func len(s string)int{return 2}
func F()(int,bool){m:=make(map[int]int);m[len("x")]=1;v,ok:=m[2];return v,ok}`, `Example.F == (1,true)`, ""},
		{"F", `func F() int {m:=make(map[int]int);m[2]=1;v:=3;for _,k:=range []int{2}{v,ok:=m[k];if !ok{return v}};return v}`, `Example.F == 3`, ""},
		{"F", generic + `func G()int{return Identity(1)}
func Unused()int{return G()}
func F()int{G:=2;return G}`, `Example.F == 2`, ""},
		{"F", `func F() int {m:=make(map[int]int);m[2]=1;for _,k:=range []int{2}{k,ok:=m[k];if ok{return k}};return 0}`, `Example.F == 1`, ""},
		{"F", `func F() int {m:=make(map[int]int);m[2]=1;var ok bool;for _,k:=range []int{2}{k,ok=m[k];if ok{return k}};return 0}`, "", "cannot assign to a range variable"},
		{"F", generic + `type C struct{N int}
func(c C) G()int{return Identity(c.N)}
func F()int{c:=C{N:1}; G:=2; return c.N+G}`, `Example.F == 3`, ""},
		{"F", generic + `type C struct{N int}
func(c C) G()int{return Identity(c.N)}
func F()int{c:=C{N:1}; return c.G()}`, `Example.F == 1`, ""},
		{"F", `func append(xs []int,x int)[]int{return xs}
func F()(int,bool){m:=make(map[int]int);m[len(append([]int{},1))]=3;v,ok:=m[0];return v,ok}`, `Example.F == (3,true)`, ""},
		{"F", generic + `type C struct{N int}
type D struct{N int}
func(c C) G()int{return Identity(c.N)}
func(d *D) G(){d.N++}
func F()int{c:=C{N:1}; d:=&D{N:2};d.G(); return c.N+d.N}`, `Example.F == 4`, ""},
		{"F", generic + `var G=Identity(1)
func F()int{G:=2;return G+1}`, `Example.F == 3`, ""},
		{"F", generic + `var G=Identity(1)
func F()int{return G+1}`, "", "type parameters"},
		{"F", generic + `type C struct{N int}
type D struct{G int}
func(c C) G()int{return Identity(c.N)}
func F()int{c:=C{N:1};d:=D{G:2};return c.N+(d).G}`, `Example.F == 3`, ""},
		{"F", generic + `type S struct{Identity int}
var s=S{Identity:1}
func F()int{return s.Identity}`, `Example.F == 1`, ""},
		{"F", generic + `type C struct{N int}
type D struct{N int}
func(d D) G()int{return d.N}
func(c *C) G(){c.N=Identity(c.N)}
func F(x D)int{c:=C{N:1}; d:=x; return c.N+d.G()}`, `Example.F {N:=2} == 3`, ""},
		{"F", `type C struct{N int}
type D struct{N int}
func(c *C) Add(x D){c.N+=x.Value()}
func(x D)Value()int{return x.N}
func F()int{c:=&C{};c.Add(D{N:2});return c.N}`, `Example.F == 2`, ""},
		{"Read", `type Row struct{ N int }
func (r Row) value() *int { return &r.N }
func Read(r Row) int { value := r.N; return value }`, `Example.Read {N:=3} == 3`, ""},
		{"Read", `type Row struct{ N int }
func (r Row) value() *int { return &r.N }
func Read(r Row) int { return *r.value() }`, "", "pointers are not supported"},
		{"F", `const K = 1
func F() int { xs := []int{K: 5}; return xs[1] }`, "", "not supported"},
		{"F", `type A = B
type B struct{ N int }
func (b B) Get() int { return b.N }
func F(a A) int { return a.Get() }`, `Example.F {N:=3} == 3`, ""},
		{"AddOne", `func idle() { select {} }
func AddOne(n int) int { return n + 1 }`, `Example.AddOne 4 == 5`, ""},
		{"AddOne", `type W struct{}
func (w W) idle(c int) { x := struct{}{}; go func() {}(); _ = x }
func AddOne(n int) int { return n + 1 }`, `Example.AddOne 4 == 5`, ""},
		{"AddOne", `func idle() { select {} }
func AddOne(n int) int { idle(); return n + 1 }`, "", "example.go:2:15: 'select' is not supported"},
		{"idle", `func idle() { select {} }`, "", "'select' is not supported"},
		{"F", `func idle() { x := ; select {} }
func F() int { return 1 }`, "", "expected"},
		{"F", `var g = 1
func idle() { g = 2; select {} }
func F() int { return g }`, "", "'select' is not supported"},
		{"F", `var g = 1
func set[T any](x T) { g = 2 }
func F() int { return g }`, "", "type parameters"},
		{"F", `var g = 1
func set[T any](x T) { g = 2 }
func init() { set(1) }
func F() int { return g }`, "", "type parameters"},
		{"F", `var g = 1
func set[T any](x T) { func() { g = 2 }() }
func F() int { return g }`, "", "type parameters"},
		{"F", `var g = 1
func set[T any](x T) { for g = range []int{1, 2} {} }
func F() int { return g }`, "", "type parameters"},
		{"F", `var g = 1
func set[T any](x T) { switch any(x).(type) { case int: g = 2 } }
func F() int { return g }`, "", "type parameters"},
		{"Run", `type Point struct{ X int }
type Dot struct{ Point }
func Run(x int) int { d := Dot{Point: Point{X: x}}; return d.X }`, `Example.Run 7 == 7`, ""},
		{"Run", `type Point struct{ X, Y int }
type Dot struct{ Point; X int; Q Point }
type Deep struct{ Dot }
func Run(d Deep) (int, int, int) { return d.X, d.Y, d.Dot.Point.X }`,
			`Example.Run {Dot := {Point := {X:=1,Y:=2}, X:=3}} == (3,2,1)`, ""},
		{"Run", `type A struct{ X int }
type B struct{ X int }
type C struct{ A; B }
func Run(c C) int { return c.A.X + c.B.X }`, `Example.Run {A := {X:=1}, B := {X:=2}} == 3`, ""},
		{"Run", `type Reader interface{ Read() int }
type Device interface { Reader; Reset() error }
func Run(d Device) int { return d.Read() }`, `Id.run ((Example.Run ({Read := fun s => (s, s+1)} : Example.Device Int)).run 4) == (4, 5)`, ""},
		{"Run", `type R interface{ Read(k Key) Key }
type Key struct{ N int }
type Mid interface { R }
type Device interface { Mid }
func Run(d Device, k Key) int { r := d.Read(k); return r.N }`, `Id.run ((Example.Run ({Read := fun k => pure k} : Example.Device Int) {N:=4}).run 0) == (4, 0)`, ""},
		{"Identity", generic, `Example.Identity "a" == "a"`, ""},
		{"F", generic + `func F() int {return Identity(1)}`, `Example.F == 1`, ""},
		{"F", generic + `func F() int {return G()}
func G() int {return Identity[int](1)}`, "", "this call is not supported"},
		{"Count", counter + `func Count(n int) int { c := &Counter{N:n}; c.Inc(); return c.N }`, `Example.Count 4 == 5`, ""},
		{"Count", `func Count(n int) int { c := &Counter{N:n}; c.Inc(); c.Inc(); return c.N }
` + counter, `Example.Count 4 == 6`, ""},
		{"F", counter + `func F() int { c := &Counter{N:1}; d := c; d.Inc(); return c.N }`, "", "cannot be copied"},
		{"F", counter + `func F() *Counter { c := &Counter{N:1}; return c }`, `(Example.F).N == 1`, ""},
		{"Read", `type Key struct{ A, B int }

func Read(k, q Key) (int, bool) {
	m := make(map[Key]int)
	m[k] = 3
	v, ok := m[q]
	return v, ok
}`, `Example.Read {A:=1,B:=2} {A:=1,B:=2} == (3,true) && Example.Read {A:=1,B:=2} {A:=1,B:=3} == (0,false) && Example.Read {A:=1,B:=2} {A:=0,B:=2} == (0,false)`, ""},
		{"Size", `func Size(k, q int) int {
	m := make(map[int]int)
	m[k] = 1
	m[q] = 2
	return len(m)
}`, `Example.Size 4 4 == 1 && Example.Size 4 5 == 2`, ""},
		{"Lookup", `type Item struct {
	Count int
}

func Lookup(k, q int) (Item, bool) {
	m := make(map[int]Item)
	m[k] = Item{Count: 1}
	v, ok := m[q]
	return v, ok
}`, `Example.Lookup 3 3 == ({Count:=1},true) && Example.Lookup 3 4 == ({Count:=0},false)`, ""},
		{"Lookup", `type Store struct {
	items map[int]int
}

func Lookup(k, q int) (int, bool) {
	s := Store{items: make(map[int]int)}
	s.items[k] = 1
	v, ok := s.items[q]
	return v, ok
}`, `Example.Lookup 3 3 == (1,true) && Example.Lookup 3 4 == (0,false)`, ""},
		{"Lookup", `type Key [4]byte

func Lookup(k, q Key) (int, bool) {
	m := make(map[Key]int)
	m[k] = 1
	v, ok := m[q]
	return v, ok
}`, `Example.Lookup #v[1,2,3,4] #v[1,2,3,4] == (1,true) && Example.Lookup #v[1,2,3,4] #v[1,2,3,5] == (0,false)`, ""},
		{"ReadSingle", `func ReadSingle(k, q int) int {
	m := make(map[int]int)
	m[k] = 3
	return m[q]
}

func AddEntry(k int) int {
	m := make(map[int]int)
	m[k] += 2
	v, _ := m[k]
	return v
}`, `Example.ReadSingle 3 3 == 3 && Example.ReadSingle 3 4 == 0`, ""},
		{"AddEntry", `func ReadSingle(k, q int) int {
	m := make(map[int]int)
	m[k] = 3
	return m[q]
}

func AddEntry(k int) int {
	m := make(map[int]int)
	m[k] += 2
	v, _ := m[k]
	return v
}`, `Example.AddEntry 7 == 2`, ""},
		{"Lookup", `func Lookup(k, q, n int) (int, bool) {
	m := make(map[int]int, n)
	m[k] = 1
	v, ok := m[q]
	return v, ok
}`, `Example.Lookup 3 3 4 == (1,true) && Example.Lookup 3 4 4 == (0,false)`, ""},
		{"F", `func F(k [2]byte) int {m:=make(map[[2]byte]int);m[k]=3;m[k]+=2;return m[k]}`, `Example.F #v[1,2] == 5`, ""},
		{"F", `type Store struct{ m map[int]int }
func F(k int) int {s:=Store{m:make(map[int]int)};s.m[k]+=2;s.m[k]++;return len(s.m)+s.m[k]}`, `Example.F 3 == 4`, ""},
		{"F", `type Store struct{ m map[int]int }
func F() int {s:=Store{m:make(map[int]int)};t:=s;t.m[1]=3;return s.m[1]}`, "", "cannot be copied"},
		{"F", `type Store struct{ m map[int]int }
func F() int {s:=Store{};s.m[1]=3;return s.m[1]}`, "", "needs make"},
		{"F", `func F(n int) int {m:=make(map[int]int, 4/n);return len(m)}`, "", "unsupported map size hint"},
		{"F", `type I interface{ Size() int }
func F(i I) int {m:=make(map[int]int,i.Size());return len(m)}`, "", "unsupported map size hint"},
		{"F", `type K struct{ _ int; I int }
func F(k K) int {m:=make(map[K]int);return m[k]}`, "", "value keys"},
		{"F", `type V struct{ xs []int }
func F(k int) V {m:=make(map[int]V);return m[k]}`, "", "value keys"},
		{"Read", `type Box struct{ N int }

func (b *Box) Value() int { return b.N }
func Read(n int) int {
	b := &Box{N: n}
	return b.Value()
}`, `Example.Read 4 == 4`, ""},
		{"Read", `type Box struct{ N int }

func (b *Box) Inc() { b.N += 1 }
func Read(n int) int {
	b := Box{N: n}
	b.Inc()
	return b.N
}`, `Example.Read 4 == 5`, ""},
		{"Read", `type Box struct{ N int }

func Read(n int) int {
	b := &Box{N: n}
	b.N = 3
	return b.N
}`, `Example.Read 4 == 3`, ""},
		{"Count", `type Counter struct {
	N int
}

func newCounter(n int) *Counter {
	return &Counter{N: n}
}

func (c *Counter) Inc() {
	c.N = c.N + 1
}

func Count(n int) int {
	c := newCounter(n)
	c.Inc()
	return c.N
}`, `Example.Count 4 == 5`, ""},
		{"Run", `type Counter struct {
	N int
}

func (c *Counter) Add(delta int) int {
	c.N = c.N + delta
	return c.N
}

func Run(n, delta int) (int, int) {
	c := &Counter{N: n}
	got := c.Add(delta)
	return got, c.N
}`, `Example.Run 4 3 == (7,7)`, ""},
		{"Run", `type Adder interface {
	Add(n int)
}

type Counter struct {
	N int
}

func (c *Counter) Add(n int) {
	c.N = c.N + n
}

func apply(a Adder, n int) {
	a.Add(n)
}

func Run(n int) int {
	c := &Counter{}
	apply(c, n)
	return c.N
}`, `Example.Run 4 == 4`, ""},
		{"CountAll", `type Counter struct {
	N int
}

func (c *Counter) Inc() {
	c.N = c.N + 1
}

func CountAll(xs []int) int {
	c := &Counter{}
	for _, x := range xs {
	    if x > 0 {
	        c.Inc()
	    }
	}
	return c.N
}`, `Example.CountAll [1,0,2] == 2`, ""},
		{"Update", `type Entry struct{ N int }

func Update(n int) int {
	e := Entry{N: n}
	e.N += 1
	return e.N
}`, `Example.Update 4 == 5`, ""},
		{"Update", `type Item struct{ N int }
type Box struct{ V Item }

func Update(n int) int {
	b := Box{V: Item{N: n}}
	b.V.N = b.V.N + 1
	return b.V.N
}`, `Example.Update 4 == 5`, ""},
		{"F", `type C struct{ N int }
func (c *C) Inc() { c.N++ }
func (c *C) Add(n int) int { c.N += n; return c.N }
func F(a, b int) (int, int) { c := &C{}; x, y := a, b; x, y = y, x; c.Inc(); return x, y*c.N }`, `Example.F 1 2 == (2,1)`, ""},
		{"F", `type C struct{ N int }
func (c *C) Inc() { c.N++ }
func (c *C) Add(n int) int { c.N += n; return c.N }
func (c *C) Both(n int) int { c.Inc(); return c.Add(n) }
func F() (int, int) { c := &C{N: 1}; got := c.Both(2); return got, c.N }`, `Example.F == (4,4)`, ""},
		{"F", `type C struct{ N int }
func (c *C) Find(xs []int) int { for i, x := range xs { c.N++; if x == 3 { return i } }; return -1 }
func F(xs []int) (int, int) { c := &C{}; i := c.Find(xs); return i, c.N }`, `Example.F [1,3,5] == (1,2) && Example.F [1] == (-1,1)`, ""},
		{"F", `import "errors"
type C struct{ N int }
func (c *C) Put(n int) (int, error) { c.N = n; if n > 3 { return 0, errors.New("big") }; return n, nil }
func F(n int) (int, int, bool) { c := &C{}; v, err := c.Put(n); return v, c.N, err != nil }`, `Example.F 2 == (2,2,false) && Example.F 5 == (0,5,true)`, ""},
		{"F", `type C struct{ N int }
func (c *C) Inc() { c.N++ }
func (c *C) Add(n int) int { c.N += n; return c.N }
func F(xs []int) int { c := C{}; for range xs { for _, y := range xs { if y > 1 { c.Add(y) } } }; return c.N }`, `Example.F [1,2] == 4`, ""},
		{"F", `type C struct{ N int }
func (c *C) Inc() { c.N++ }
func (c *C) Add(n int) int { c.N += n; return c.N }
func F() int { c := &C{}; c.Inc(); if c.N == 1 { c := &C{N: 5}; c.Inc() }; return c.N }`, `Example.F == 1`, ""},
		{"F", `type C struct{ N int }
func (c *C) Inc() { c.N++ }
func (c *C) Add(n int) int { c.N += n; return c.N }
func F() (int, int) { a := C{}; b := a; b.Inc(); return a.N, b.N }`, `Example.F == (0,1)`, ""},
		{"F", `type C struct{ N int }
func (c *C) Inc() { c.N++ }
func (c *C) Add(n int) int { c.N += n; return c.N }
func mk(n int) *C { c := &C{N: n}; c.Inc(); return c }
func mk2(n int) *C { return mk(n) }
func F() int { a := mk2(1); b := mk2(5); a.Inc(); return a.N*10 + b.N }`, `Example.F == 36`, ""},
		{"F", `type P struct{ X, Y int }
type D struct{ P; Q P }
func F() (int, int, int) { d := D{}; d.X = 1; d.Q.Y = 2; d.P.Y += 3; return d.X, d.Q.Y, d.Y }`, `Example.F == (1,2,3)`, ""},
		{"F", `type R struct{ N int }
func bump(r R) R { r.N++; return r }
func F() (int, int) { a := R{N: 1}; b := bump(a); return a.N, b.N }`, `Example.F == (1,2)`, ""},
		{"F", `type A interface{ Add(n int) int; Get() int }
type C struct{ N int }
func (c *C) Inc() { c.N++ }
func (c *C) Add(n int) int { c.N += n; return c.N }
func (c *C) Get() int { return c.N }
func use(a A, n int) int { x := a.Add(n); y := a.Get(); return x + y }
func other(a A) { a.Get() }
func F(n int) (int, int) { c := C{N: 1}; got := use(&c, n); other(&c); return got, c.N }`, `Example.F 2 == (6,3)`, ""},
		{"F", `type A interface{ Add(n int) int }
type C struct{ N int }
func (c *C) Inc() { c.N++ }
func (c *C) Add(n int) int { c.N += n; return c.N }
func use(a A, n int) { a.Add(n) }
func F(xs []int) int { c := &C{}; for _, x := range xs { use(c, x) }; return c.N }`, `Example.F [1,2,3] == 6`, ""},
		{"F", `type C struct{ N int }
func (c *C) Inc() { c.N++ }
func (c *C) Add(n int) int { c.N += n; return c.N }
func (c *C) Self() *C { return c }
func F() int { c := &C{}; d := c.Self(); d.Inc(); return c.N }`, "", "new pointer"},
		{"F", `type C struct{ N int }
func (c *C) Inc() { c.N++ }
func (c *C) Add(n int) int { c.N += n; return c.N }
func F() int { c := &C{}; return c.Add(1) + c.N }`, "", "needs its own statement"},
		{"F", `type C struct{ N int }
func (c *C) Inc() { c.N++ }
func (c *C) Add(n int) int { c.N += n; return c.N }
func F(xs []C) int { n := 0; for _, x := range xs { x.Inc(); n += x.N }; return n }`, "", "needs a local struct"},
		{"F", `type A interface{ Add(n int) int }
type C struct{ N int }
func (c *C) Inc() { c.N++ }
func (c *C) Add(n int) int { c.N += n; return c.N }
func use(a, b A) { a.Add(1); b.Add(2) }
func F() int { c := &C{}; use(c, c); return c.N }`, "", "only one interface argument"},
		{"F", `type C struct{ N int }
func find(ok bool) *C { if ok { return &C{} }; return nil }
func F() int { c := find(true); return c.N }`, "", "new pointer"},
		{"Change", `type Row struct{ N int }

func Change(n int) int {
	xs := []Row{Row{N: n}}
	xs[0].N = 1
	return xs[0].N
}`, `(Example.Change 4).toOption == some 1`, ""},
		{"Run", `func Run(xs []int) []int {
    ys := make([]int, len(xs))
    for i, x := range xs { ys[i] = x + 1 }
    return ys
}`, `(Example.Run [1,2]).toOption == some [2,3]`, ""},
		{"Run", `func Run(xs []int) int {
    total := 0
    for i := len(xs) - 1; i >= 0; i-- {
        total += xs[i]
    }
    return total
}`, `(Example.Run [1,2,3]).toOption == some 6 && (Example.Run []).toOption == some 0`, ""},
		{"Run", `func Run(xs []int) int {
    for i := 0; i < len(xs); i++ {
        if xs[i] > 0 { return xs[i] }
    }
    return 0
}`, `(Example.Run [0,-1,5,6]).toOption == some 5 && (Example.Run [0]).toOption == some 0`, ""},
		{"Run", `func fill(a []int, x int) error {
    a[0] = x
    return nil
}
func Run(x int) (int, error) {
    a := []int{0}
    err := fill(a, x)
    return a[0], err
}`, `(Example.Run 7).toOption == some (7,none)`, ""},
		{"Ordered", `import "sort"

func Ordered(a, b int) []int {
	xs := []int{a, b}
	sort.SliceStable(xs, func(i, j int) bool { return xs[i] < xs[j] })
	return xs
}`, `Example.Ordered 4 2 == [2,4]`, ""},
		{"F", `func F() int { xs := []int{1,2,3}; ys := xs; xs[0] = 9; return ys[0] }`, "", "another name can share the slice 'xs', so this write is not supported"},
		{"F", `func F() int { xs := []int{1,2,3}; xs[0] = 9; ys := []int{4}; ys[0] += xs[0]; return ys[0]*100+xs[0] }`, `Shown.text Example.F == "1309"`, ""},
		{"F", `func F() int { xs := []int{1,2,3}; n := 0; for i, x := range xs { if i+1 < len(xs) { xs[i+1] = 7 }; n = n*10+x }; return n }`, "", "the body writes to the slice of this range"},
		{"F", `func F() int { xs := []int{1,2,3}; n := 0; for i := range xs { if i+1 < len(xs) { xs[i+1] += xs[i] }; n = n*10+xs[i] }; return n }`, `Shown.text Example.F == "136"`, ""},
		{"F", `func F() int { xs := make([]int, 5); for i := 0; i < len(xs); i++ { if i == 3 { continue }; for j := i; j > 0; j-- { if j == 2 { break }; xs[i] += j }; xs[i]++ }; n := 0; for _, x := range xs { n = n*10+x }; return n }`, `Shown.text Example.F == "12108"`, ""},
		{"F", `func F() int { xs := []int{1}; xs[3] += xs[2]; return 0 }`, `Shown.text Example.F == "panic: indexOutOfRange"`, ""},
		{"F", `func F() int { xs := []int{1}; i := -2; return xs[i] }`, `Shown.text Example.F == "panic: indexOutOfRange"`, ""},
		{"F", `func F() int { n := -1; xs := make([]int, n); return len(xs) }`, `Shown.text Example.F == "panic: makeSliceSize"`, ""},
		{"F", `type E struct{ N, K int }
func F() int { xs := make([]E, 2); xs[1].N = 4; xs[1].K += xs[1].N; xs[0].N++; e := xs[1]; xs[1].N = 0; return e.N*100+xs[1].K*10+xs[0].N }`, `Shown.text Example.F == "441"`, ""},
		{"F", `import "sort"
type E struct{ N, K int }
func F() int { xs := []E{E{N:3,K:1},E{N:1,K:2},E{N:3,K:3},E{N:1,K:4}}; sort.SliceStable(xs, func(i, j int) bool { return xs[i].N > xs[j].N }); n := 0; for _, x := range xs { n = n*10+x.K }; return n }`, `Shown.text Example.F == "1324"`, ""},
		{"F", `import "sort"
func F() int { xs := []int{3,1,2}; sort.SliceStable(xs, func(i, j int) bool { return xs[i] <= xs[j] }); return xs[0] }`, "", "the function must return one '<' or '>' between the two elements"},
		{"F", `import "sort"
func F() int { xs := []int{3,1,2}; sort.Slice(xs, func(i, j int) bool { return xs[i] < xs[j] }); return xs[0] }`, "", "only calls with effects can stand alone"},
		{"F", `import "sort"
func F() string { xs := []string{"b","a","ab"}; sort.SliceStable(xs, func(i, j int) bool { return xs[i] < xs[j] }); return xs[0]+xs[1]+xs[2] }`, `Shown.text Example.F == "aabb"`, ""},
		{"F", `func set(a []int, i, v int) { a[i] = v }
func set2(b []int, v int) int { set(b, 0, v); set(b, 1, v+1); return b[0] }
func F() int { xs := []int{3,1,2}; r := set2(xs, 5); return r*1000+xs[0]*100+xs[1]*10+xs[2] }`, `Shown.text Example.F == "5562"`, ""},
		{"F", `func cp(a, b []int) { for i, x := range b { a[i] = x+1 } }
func F() int { xs := []int{3,1,2}; cp(xs, xs); return xs[0] }`, "", "'cp' writes to 'xs', so another argument cannot be 'xs'"},
		{"F", `func cp(a, b []int) (int, int) { for i, x := range b { a[i] = x+1; if x == 1 { return i, x } }; return 9, 9 }
func F() int { xs := []int{3,1,2}; ys := make([]int, len(xs)); p, q := cp(ys, xs); return ys[0]*1000+ys[2]*100+p*10+q }`, `Shown.text Example.F == "4011"`, ""},
		{"F", `func id(a []int) []int { return a }
func F() int { xs := []int{3}; ys := id(xs); xs[0] = 1; return ys[0] }`, "", "another name can share the slice 'xs', so this write is not supported"},
		{"F", `type S struct{ xs []int }
func F() int { xs := []int{3}; s := S{xs: xs}; xs[0] = 1; return s.xs[0] }`, "", "another name can share the slice 'xs', so this write is not supported"},
		{"F", `func F() int { xs := []int{3}; all := [][]int{}; all = append(all, xs); xs[0] = 1; return all[0][0] }`, "", "another name can share the slice 'xs', so this write is not supported"},
		{"F", `func F() int { xs := []int{3}; xs = append(xs, 4); xs[1] = 7; xs = append(xs, xs[1]); xs[0] = 1; n := 0; for _, x := range xs { n = n*10+x }; return n }`, `Shown.text Example.F == "177"`, ""},
		{"F", `func F() int { xs := []int{1,2}; i := 5; if i < len(xs) && xs[i] > 0 { return 1 }; if i >= len(xs) || xs[i] > 0 { return 2 }; return 3 }`, `Shown.text Example.F == "2"`, ""},
		{"F", `func F() int { n := 0; xs := []int{1,2}; for i := 0; i < len(xs); i++ { if n < 5 { xs = append(xs, 3) }; n++ }; return n }`, "", "the body of a counted loop cannot change its bound"},
		{"F", `func F() int { n := 0; k := 3; for i := 0; i < k; i++ { k = 2; n++ }; return n }`, "", "the body of a counted loop cannot change its bound"},
		{"F", `func F() int { n := 0; for i := 5; i >= 2; i-- { n = n*10+i }; for i := 0; i <= 3; i++ { n = n*10+i }; for i := 3; i < 1; i++ { n = 0 }; return n }`, `Shown.text Example.F == "54320123"`, ""},
		{"F", `func F() int { xs := []int{1,2,3}; if xs[0] == 1 { xs[0] = 5; if xs[1] == 2 { xs[1] = 6 } else { xs[2] = 1 } }; return xs[0]*10+xs[1] }`, `Shown.text Example.F == "56"`, ""},
		{"F", `import "errors"
func a(xs []int) error { xs[0] = 2; if xs[1] > 0 { return errors.New("x") }; xs[1] = 1; return nil }
func F() int { xs := []int{0,0}; if err := a(xs); err != nil { return 1 }; if err := a(xs); err != nil { return xs[0]*10+xs[1] }; return 3 }`, `Shown.text Example.F == "21"`, ""},
		{"F", `func g(n int) int { xs := []int{1}; return xs[n] }
func F() int { xs := []int{1}; return xs[7] + g(5) }`, "", "an index and a call that can panic need separate statements"},
		{"F", `func g(n int) int { xs := []int{1}; return xs[n] }
func F() int { xs := []int{1}; xs[4] = 1 + g(xs[0]); return 1 }`, `Shown.text Example.F == "panic: indexOutOfRange"`, ""},
		{"F", `func F() int { xs := []int{1,2,3}; for i := 0; i < 3; i++ { if xs[i] == 2 { xs[i] = 9; break }; xs[i] = 0 }; return xs[0]*100+xs[1]*10+xs[2] }`, `Shown.text Example.F == "93"`, ""},
		{"F", `func fill(xs []int, v int) int { for i := range xs { xs[i] = v; if i == 1 { return i } }; return -1 }
func F() int { xs := []int{1,2,3}; n := 0; for i := 0; i < 2; i++ { n += 1; k := fill(xs, i); n += k }; return n*1000+xs[0]*100+xs[1]*10+xs[2] }`, `Shown.text Example.F == "4113"`, ""},
		{"F", `func F() int { a := []int{1,2}; a = make([]int, 1); a[0] = 5; return a[0] }`, `Shown.text Example.F == "5"`, ""},
		{"F", `func f(xs []int) { xs[0] = 5 }
func F() int { a := []int{1,2}; n := 0; for _, x := range a { f(a); n += x }; return n }`, "", "the body writes to the slice of this range"},
		{"F", `type W struct{ xs []int }
func F() int { a := []W{W{xs: []int{1}}}; a[0].xs = []int{4}; return 1 }`, "", "only a slice of plain values can be written"},
		{"F", `func f(xs []int) int { xs[0] = 5; return 1 }
func F() int { a := []int{1,2}; n := a[0] + f(a); return n }`, "", "'f' writes to a slice argument; call it in its own statement"},
		{"F", `func f(xs []int, k int) int { xs[0] = 5; return k }
func F() int { a := []int{1,2}; n := f(a, a[0]); return n*10+a[0] }`, `Shown.text Example.F == "15"`, ""},
		{"F", `func mapKey() int { return 10 }
func F() int { m := make(map[int]int); m[1] += mapKey(); return m[1] }`, `Example.F == 10`, ""},
		{"F", `const mapKey = 10
func F(xs []int) int { m := make(map[int]int); for _, x := range xs { m[x] += mapKey }; return m[1] }`, `Example.F [1] == 10`, ""},
		{"F", `func F() [2]bool { false := true; m := make(map[int][2]bool); if false { return m[1] }; return m[2] }`, `Example.F == #v[false, false]`, ""},
		{"F", `type Int byte
func F(x Int) bool { m := make(map[int]int); m[1] = 5; m[1] += 2; return m[1] == 7 }`, `Example.F 1`, ""},
		{"F", `const false = true
func F() [2]bool { m := make(map[int][2]bool); if false { return m[1] }; return m[2] }`, "", "the output uses the name 'false'"},
		{"F", `func false_2() bool { return false }
func F() bool { m := make(map[int]int); m[1] = 1; false := true; if false { return false_2() }; return len(m) == 1 }`, `!Example.F`, ""},
		{"F", `const false_2 = false
func F(xs []int) bool {
	m := make(map[int]int)
	for _, x := range xs { m[x] = 1; false := true; if false { return false_2 } }
	return len(m) == 0
}`, `!Example.F [1]`, ""},
		{"Run", `func twice(x int) int { return x + x }
func apply(x int, f func(int) int) int { return f(x) }
func Run(x int) int { return apply(x, twice) }`, `Example.Run 4 == 8`, ""},
		{"Apply", `func identity[T any](x T) T { return x }
func Apply(n int) int       { return identity(n) }`, `Example.Apply 7 == 7`, ""},
		{"F", `func id[T any](x T) T { return x }
func F() string { n := id(3); s := id("x"); if n == 3 { return s }; return "" }`, `Shown.text Example.F == "x"`, ""},
		{"F", `func id[T any](x T) T { return x }
type E struct{ N int }
func F() int { e := id(E{N: 4}); return e.N + id(e).N }`, `Shown.text Example.F == "8"`, ""},
		{"F", `func last[T any](xs []T, d T) T { for i := len(xs)-1; i >= 0; i-- { return xs[i] }; return d }
func F() int { return last([]int{1,2,3}, 0)*10 + last([]int{}, 5) }`, `Shown.text Example.F == "35"`, ""},
		{"F", `func fst[T, U any](a T, b U) T { return a }
func snd[T any, U any](a T, b U) U { return b }
func F() int { if fst(true, 1) { return snd("a", 6) }; return 0 }`, `Shown.text Example.F == "6"`, ""},
		{"F", `func mp[T, U any](xs []T, f func(T) U) []U { ys := []U{}; for _, x := range xs { ys = append(ys, f(x)) }; return ys }
func sz(s string) int { return len(s) }
func F() int { ys := mp([]string{"a","bbb"}, sz); n := 0; for _, y := range ys { n = n*10+y }; return n }`, "", "cannot infer the type parameter 'U' from the arguments"},
		{"F", `func mp[T any](xs []T, f func(T) T) []T { ys := []T{}; for _, x := range xs { ys = append(ys, f(x)) }; return ys }
func inc(n int) int { return n+1 }
func F() int { ys := mp([]int{1,2}, inc); n := 0; for _, y := range ys { n = n*10+y }; return n }`, `Shown.text Example.F == "23"`, ""},
		{"F", `func two(x int) int { return x+x }
func sq(x int) int { return x*x }
func ap(x int, f func(int) int) int { return f(f(x)) }
func via(f func(int) int) int { return ap(3, f) }
func F() int { return via(two)*1000 + ap(2, sq) }`, `Shown.text Example.F == "12016"`, ""},
		{"F", `func dv(x int) int { return 6/x }
func ap(x int, f func(int) int) int { return f(x) }
func F() int { return ap(3, dv) }`, "", "'dv' has effects, can panic or writes to an argument, so it cannot be passed as a value"},
		{"F", `func ix(x int) int { xs := []int{1}; xs[0] = 2; return xs[x] }
func ap(x int, f func(int) int) int { return f(x) }
func F() int { return ap(0, ix) }`, "", "'ix' has effects, can panic or writes to an argument, so it cannot be passed as a value"},
		{"F", `func ap(x int, f func(int) int) int { if f == nil { return 1 }; return f(x) }
func F() int { return ap(0, nil) }`, "", "a function parameter can only be called or passed on"},
		{"F", `func two(x int) int { return x+x }
func ap(two int, f func(int) int) int { return f(two) }
func F() int { return ap(3, two) }`, `Shown.text Example.F == "6"`, ""},
		{"F", `func keep(xs []int) []int { return xs }
func len2(xs []int) int { return len(xs) }
func ap(len2 func([]int) []int) int { a := []int{1}; b := len2(a); a[0] = 5; return b[0] }
func F() int { return ap(keep) + len2([]int{}) }`, "", "another name can share the slice 'a', so this write is not supported"},
		{"F", `func le(a, b int) bool { return a < b }
func mx(xs []int, f func(a, b int) bool) int { m := xs[0]; for _, x := range xs { if f(m, x) { m = x } }; return m }
func F() int { return mx([]int{3,9,4}, le) }`, `Shown.text Example.F == "9"`, ""},
		{"F", `type N int
func pr[T any](a, b T) T { return b }
func F() int { var n N; n = 3; m := pr(n, 4); if m == 4 { return 1 }; return 0 }`, `Shown.text Example.F == "1"`, ""},
		{"F", `func z[T any](a T) T { var x T; return x }
func F() int { return z(4) }`, "", "the zero value of a type parameter is not supported"},
		{"F", `type T int
func id[T any](a T) T { return a }
func F() int { var x T; x = 2; if x == 2 { return id(4) }; return 0 }`, "", "the type parameter 'T' hides a name of the package"},
		{"F", `func id[T comparable](a T) T { return a }
func F() int { return id(4) }`, "", "type parameters are not supported"},
		{"F", `func id[T any](a T) T { return a }
func F() int { return id[int](4) }`, "", "this call is not supported"},
		{"F", `type St struct{ n int }
var g = 0
func bump(x int) int { g = g + x; return g }
func ap(x int, f func(int) int) int { return f(x) + f(x) }
func F() int { return ap(2, bump) + g }`, "", "'F' uses a package-level variable that 'bump' assigns, and every function that assigns one must be on the proved path, but it calls a function that the proved path refuses"},
		{"F", `func set[T any](xs []T, v T) { xs[0] = v }
func F() int { a := []int{1}; set(a, 5); return a[0] }`, "", "another name can share the slice 'xs', so this write is not supported"},
		{"F", `func id[T any](a T) T { return a }
func ap(f func(int) int) int { return f(1) }
func F() int { return ap(id) }`, "", "a generic function cannot be passed as a value"},
		{"F", `func pr[T any](a, b T) T { return b }
func F(b byte) byte { return pr(3, b) }`, `Example.F 9 == 9`, ""},
		{"Ap", `func Ap(f func(int) int) int { return f(1) }`, "", "a root cannot take a function"},
		{"F", `func g(c int) int { xs := make([]int, 0, c); xs = append(xs, 4); return xs[0] }
func F() int { return g(3) }`, `Shown.text Example.F == "4"`, ""},
		{"F", `func len(xs []int) int { return xs[99] }
func F() int { a := make([]int, 1); xs := make([]int, 0, len(a)); return xs[0] + 1 }`, "", "an index and a call"},
		{"F", `type T struct { xs []int }
func (t T) m() bool { return t.xs[99] == 0 }
func F() int { t := T{xs: make([]int, 1)}; if false && t.m() { return 1 }; return 0 }`, `Shown.text Example.F == "0"`, ""},
		{"F", `func F() int { m := make(map[int]int); m[0] = 1; c := 0; for i := 0; i < len(m); i++ { c++; if i == 0 { m[1] = 2 } }; return c }`, "", "cannot change its bound"},
		{"F", `func append(a []int, b []int) []int { return b }
func F() int { xs := make([]int, 2); ys := []int{3, 4}; xs = append(xs, ys); xs[0] = 99; return ys[0] }`, "", "needs the built-in 'append'"},
		{"F", `type S struct{ N int }
func (s *S) Inc() { s.N += 1 }
type MyS S
func (m *MyS) Inc() { m.N += 100 }
func F() (int, int) { s := &S{N: 0}; s.Inc(); m := &MyS{N: 0}; m.Inc(); return s.N, m.N }`, "", "only calls with effects"},
		{"F", `type Adder interface { Add(n int) }
type S struct{ N int }
func (s *S) Add(n int) { s.N += n }
type MyS S
func (m *MyS) Add(n int) { m.N += n * 100 }
func apply(a Adder, n int) { a.Add(n) }
func F() (int, int) { s := &S{N: 0}; apply(s, 1); m := &MyS{N: 0}; apply(m, 1); return s.N, m.N }`, "", "an interface argument must be"},
		{"F", `type C struct{ N int }
func f() int { return 1 }
func F() int { c := &C{N: 0}; f, g := 10, f() + c.N; return (f)*1000 + g }`, `Example.F == 10001`, ""},
		{"F", `const a = 1
const b = 2
func F() int { x, y := 0, 0; for i := 0; i < 1; i++ { a, b := b, a; x, y = a, b }; return (x)*1000 + y }`, `Example.F == 2001`, ""},
		{"F", `type S struct{ N int }
func (s S) G() int { return s.N }
type MyS S
func (m MyS) G() int { return m.N + 100 }
func F() int { s := S{N: 1}; m := MyS{N: 1}; return (s.G())*1000 + m.G() }`, "", "a type defined as another struct type"},
		{"F", `type S struct{ N int }
func (s S) G() int { return s.N }
type MyS S
func (m MyS) G() int { return m.N + 100 }
func F() int { s := &S{N: 1}; m := &MyS{N: 1}; s.N = 2; m.N = 3; return (s.G())*1000 + m.G() }`, "", "a type defined as another struct type"},
		{"F", `type A = B
type B struct{ N int }
func (b *B) Inc() { b.N++ }
func F() int { a := &A{N: 1}; a.Inc(); return a.N }`, `Example.F == 2`, ""},
		{"F", `type I interface { Add(n int) int }
type A = B
type B struct{ N int }
func (b *B) Add(n int) int { b.N += n; return b.N }
func ap(i I) int { return i.Add(2) }
func F() int { a := &A{N: 1}; k := ap(a); return a.N*10+k }`, `Example.F == 33`, ""},
		{"F", `func f(x int) int { return 1 }
func two(x int) int { return x+x }
func ap(f func(int) int) int { return f(3) }
func F() int { return ap(two)*10 + f(1) }`, `Shown.text Example.F == "61"`, ""},
		{"F", `func two(x int) int { return x+x }
func ap(xs []int, f func(int) int) int { return f(xs[0]) }
func F() int { return ap([]int{4}, two) }`, `Shown.text Example.F == "8"`, ""},
		{"F", `func two(x int) int { return x+x }
func ap(xs []int, f func(int) int) int { return f(xs[0]) }
func F() int { return ap([]int{}, two) }`, `Shown.text Example.F == "panic: indexOutOfRange"`, ""},
		{"F", `func ln(xs []int) int { return len(xs) }
func ap(len func([]int) int) int { ys := []int{1,2}; return len(ys)+5 }
func F() int { return ap(ln) }`, `Shown.text Example.F == "7"`, ""},
		{"F", `func k(xs []int, x int) []int { return []int{7} }
func ap(append func([]int, int) []int) int { ys := []int{1,2}; ys = append(ys, 3); return ys[0] }
func F() int { return ap(k) }`, `Shown.text Example.F == "7"`, ""},
		{"F", `func ty[T any](x T) []T { return []T{x, x} }
func F() int { a := ty(3); return a[0] + len(ty("s")) }`, `Shown.text Example.F == "5"`, ""},
		{"F", `func sum(xs []int, f func(int) int) int { s := 0; for i := 0; i < len(xs); i++ { s += f(xs[i]) }; return s }
func two(x int) int { return x+x }
func F() int { return sum([]int{1,2,3}, two) }`, `Shown.text Example.F == "12"`, ""},
		{"F", `func two(x int) int { return x+x }
type W struct{ N int }
func (w *W) ap(f func(int) int) { w.N = f(w.N) }
func F() int { w := &W{N: 4}; w.ap(two); return w.N }`, `Shown.text Example.F == "8"`, ""},
		{"F", `func id[List any](x List) []List { return []List{x} }
func F() int { return id(2)[0] }`, "", "hides a name that the output uses"},
		{"F", `func F() int { xs := make([]int, 1); _ = xs[99]; return 42 }`, `Shown.text Example.F == "panic: indexOutOfRange"`, ""},
		{"F", `func F() int { c := -1; _ = make([]int, 0, c); return 42 }`, `Shown.text Example.F == "panic: makeSliceSize"`, ""},
		{"F", `func F() int { a, _ := 1, make([]int, 2)[0]; xs := make([]int, 1); b, _ := 1, xs[9]; return a+b }`, `Shown.text Example.F == "panic: indexOutOfRange"`, ""},
		{"F", `func boom() int { xs := make([]int, 1); return xs[5] }
func F() int { _ = boom(); return 42 }`, `Shown.text Example.F == "panic: indexOutOfRange"`, ""},
		{"F", `func boom() int { xs := make([]int, 1); return xs[5] }
func F() int { x := boom(); _ = x; for range make([]int, 2) { _ = boom() }; return 4 }`, `Shown.text Example.F == "panic: indexOutOfRange"`, ""},
		{"F", `func id(x int) int { return x }
func F() int { a := []int{1}; b := []int{1}; return a[7] + id(b[8]) }`, `Shown.text Example.F == "panic: indexOutOfRange"`, ""},
		{"F", `func F() int { a := []int{1}; b := []string{"x"}; return a[7] + len(b[8]) }`, `Shown.text Example.F == "panic: indexOutOfRange"`, ""},
		{"F", `type E struct{ N int }
func F() int { a := []int{1}; b := []int{1}; return a[7] + E{N: b[8]}.N }`, `Shown.text Example.F == "panic: indexOutOfRange"`, ""},
		{"F", `type E struct{ N int }
func F() int { a := []int{1}; b := []int{1}; if (a[7] == 1) == (E{N: b[8]} == E{N: 1}) { return 1 }; return 0 }`, `Shown.text Example.F == "panic: indexOutOfRange"`, ""},
		{"F", `func F() int { a := []int{1}; b := []int{1}; if (a[7] == 1) == (b[8] == 1 && b[0] == 1) { return 1 }; return 0 }`, `Shown.text Example.F == "panic: indexOutOfRange"`, ""},
		{"F", `func id(x int) int { return x }
func F() int { a := []int{1}; x, y := a[7], id(a[8]); return x+y }`, `Shown.text Example.F == "panic: indexOutOfRange"`, ""},
		{"F", `type C struct{ N int }
func (c C) M(x int) int { return x + c.N }
func F() int { c := C{N: 1}; a := []int{1}; return a[7] + c.M(a[8]) }`, `Shown.text Example.F == "panic: indexOutOfRange"`, ""},
		{"F", `func k(a, b int) int { return a+b }
func id(x int) int { return x }
func F() int { a := []int{1}; return k(a[7], id(a[8])) }`, `Shown.text Example.F == "panic: indexOutOfRange"`, ""},
		{"F", `func ap(f func(int) int, a []int) int { return a[7] + f(a[8]) }
func id(x int) int { return x }
func F() int { return ap(id, []int{1}) }`, `Shown.text Example.F == "panic: indexOutOfRange"`, ""},
		{"F", `func F() int { a := []int{1}; b := []int{1}; return a[7] + []int{b[8]}[0] }`, `Shown.text Example.F == "panic: indexOutOfRange"`, ""},
		{"F", `func F() int { m := make(map[int]int); a := []int{1}; b := []int{1}; return a[7] + m[b[8]] }`, `Shown.text Example.F == "panic: indexOutOfRange"`, ""},
		{"F", `func F() int { m := make(map[int]int); a := []int{}; b := []int{}; m[a[7]] = b[8]; return 0 }`, `Shown.text Example.F == "panic: indexOutOfRange"`, ""},
		{"F", `func F() int { m := make(map[int]int); a := []int{}; b := []int{}; m[a[7]] += b[8]; return 0 }`, `Shown.text Example.F == "panic: indexOutOfRange"`, ""},
		{"F", `func F() int { a := []int{1}; b := []int{1}; xs := append([]int{}, a[7], b[8]+1); return len(xs) }`, `Shown.text Example.F == "panic: indexOutOfRange"`, ""},
		{"F", `func F() int { a := []int{1}; n := -1; return a[7] + len(make([]int, n)) }`, "", "two operands can panic in different ways"},
		{"F", `func F() int { a := []int{1}; n := -1; return len(make([]int, n)) + a[7] }`, "", "two operands can panic in different ways"},
		{"F", `func F() int { a := []int{1}; n := -1; x, y := a[7], len(make([]int, n)); return x+y }`, "", "two operands can panic in different ways"},
		{"F", `func k(a, b int) int { return a+b }
func F() int { a := []int{1}; n := -1; return k(a[7], len(make([]int, n))) }`, "", "two operands can panic in different ways"},
		{"F", `func F() int { a := []int{1}; n := 1; return len(make([]int, a[n])) }`, `Shown.text Example.F == "panic: indexOutOfRange"`, ""},
		{"F", `func F() int { m := make(map[int]int); a := []int{}; n := -1; m[a[7]] = len(make([]int, n)); return 0 }`, "", "the two sides can panic in different ways"},
		{"F", `func F() int { a := []int{1}; b := []int{1}; xs := append([]int{}, a[7], b[8]); return len(xs) }`, `Shown.text Example.F == "panic: indexOutOfRange"`, ""},
		{"F", `func F() int { m := make(map[int]int); a := []int{1}; m[a[0]] = 5; return m[a[0]] }`, `Shown.text Example.F == "5"`, ""},
		{"F", `func G[int any](x int) int { var y int; return y }
func F() int { return G(2) }`, "", "the zero value of a type parameter"},
		{"F", `func cnt[Sum any](xs []Sum) int { n := 0; for range xs { n++ }; return n }
func F() int { return cnt([]int{1, 2, 3}) }`, "", "hides a name that the output uses"},
		{"F", `func id(x int) int { return x }
func F() int { a := []int{1}; b := []int{1}; return id(b[8]) + a[7] }`, `Shown.text Example.F == "panic: indexOutOfRange"`, ""},
		{"F", `func cnt[T any](x T, n int) int { s := 0; for i := 0; i < n; i++ { ys := []T{}; s += len(ys) + 1 }; return s }
func F() int { return cnt(1, 3) }`, `Shown.text Example.F == "3"`, ""},
		{"G", `func G[int any](x int) int { var y int; return y }`, "", "the zero value of a type parameter"},
		{"Lookup", `func Lookup(k, q int) (int, bool) { m := make(map[int]int); m[k] = 0; v, ok := m[q]; return v, ok }`, `Example.Lookup 3 3 == (0,true) && Example.Lookup 3 4 == (0,false)`, ""},
		{"F", `func F(k int) (int,bool) {m := make(map[int]int); m[k]=2; m[k]=7; v,ok := m[k]; return v,ok}`, `Example.F 1 == (7,true)`, ""},
		{"F", `func F() int {m:=make(map[int]int); a:=m; a[1]=1; v,_:=m[1]; return v}`, "", "cannot be copied"},
	}
	err = errors.Join(parallel(len(cases), func(i int) error {
		tc := cases[i]
		work := filepath.Join(dir, fmt.Sprint(i))
		if err := os.Mkdir(work, 0o700); err != nil {
			return err
		}
		src := filepath.Join(work, "example.go")
		if err := os.WriteFile(src, []byte("package example\n"+tc.body+"\n"), 0600); err != nil {
			return err
		}
		args := []string{"--root", tc.root, filepath.Join(work, "Example.lean"), "Example"}
		if err := checkLocalCase(args, []string{src}, tc.guard, tc.refusal); err != nil {
			return fmt.Errorf("%s: %w", tc.body, err)
		}
		return nil
	})...)
	if err != nil {
		return err
	}
	return checkLocalFiles(dir)
}

// Cases with several files or with erased types.
func checkLocalFiles(dir string) error {
	const stats = `type Stats struct{ Total int }
type Printer interface{ Print(n int) error }
`
	const printer = `({Print := fun n s => (none, s ++ [n])} : Example.Printer (List Int))`
	for _, tc := range []struct {
		root           string
		files          []string
		guard, refusal string
	}{
		{"Read", []string{"func Read(x Inner) int { return x.N }", "\n\ntype Inner struct {\n\tN int\n\tData chan2\n}"}, "", "b.go:6:7: the type 'chan2' is not supported"},
		{"Read", []string{"func Read(x Inner) int { return Get(x) }", "\nfunc Get(x Inner) []func() { return nil }\ntype Inner struct{ N int }"}, "", "b.go:3:21: this type is not supported"},
		{"Run", []string{stats + `func Run(p, q Printer, s *Stats) int {
	if s != nil { if p == q { s.Total = 1 } }
	return 0
}`}, "", "cannot be erased"},
		{"Run", []string{stats + `type Helper struct{}
func (h Helper) count(p Printer) int { p.Print(1); return 2 }
func Run(p Printer, h Helper, s *Stats) error {
	if s != nil { s.Total += h.count(p) }
	return nil
}`}, "", "cannot be erased"},
		{"Run", []string{stats + `func Run(n int, s *Stats) int {
	if s.Total > 0 { s.Total += n }
	return n
}`}, "", "cannot be erased"},
		{"Run", []string{`type Stats struct{ Items []int }
func Run(n int, s *Stats) int {
	if s != nil { s.Items[1/n] = 1 }
	return n
}`}, "", "cannot be erased"},
		{"Run", []string{`type Stats struct{ Total int; Items []int }
func Run(n int, s *Stats) int {
	for _, x := range s.Items { s.Total += x }
	return n
}`}, "", "cannot be erased"},
		{"Run", []string{stats + `func Run(s *Stats, n int) int {
	if s != nil { if n > 0 { s.Total = 1/(n-1) } }
	return n
}`}, "", "cannot be erased"},
		{"Run", []string{stats + `func Run(s, other *Stats, n int) int {
	if s != nil { if n > 0 { other.Total = n } }
	return n
}`}, "", "cannot be erased"},
		{"Run", []string{stats + `func Run(s *Stats, xs []int) int {
	if s != nil { for range xs { s.Total += xs[1] } }
	return 0
}`}, "", "cannot be erased"},
		{"Run", []string{stats + `func Run(p Printer, n int, s *Stats) error {
	err := p.Print(n)
	if s != nil {
		if err == nil { s.Total += n } else { s.Total = 0 }
		for _, x := range []int{n} { s.Total += x }
	}
	return err
}`}, `Id.run ((Example.Run ` + printer + ` 4).run []) == (none, [4])`, ""},
		{"Run", []string{stats + `func Run(p Printer, n int, s *Stats) error {
	if s != nil { if n > 0 { return p.Print(n) } }
	return nil
}`}, "", "cannot be erased"},
		{"Run", []string{stats + `func Run(p Printer, n int, s *Stats) error {
	if s != nil { if p.Print(n) == nil { s.Total += n } }
	return nil
}`}, "", "cannot be erased"},
		{"Run", []string{stats + `func count(p Printer) int { p.Print(1); return 2 }
func Run(p Printer, n int, s *Stats) error {
	if s != nil { s.Total += count(p) }
	return nil
}`}, "", "cannot be erased"},
		{"Run", []string{stats + `func Run(p Printer, n int, s *Stats) (int, error) {
	k := 0
	if s != nil { for range []int{n} { k++ } }
	return k, p.Print(n)
}`}, "", "cannot be erased"},
	} {
		var srcs []string
		for i, body := range tc.files {
			src := filepath.Join(dir, string(rune('a'+i))+".go")
			if err := os.WriteFile(src, []byte("package example\n"+body+"\n"), 0600); err != nil {
				return err
			}
			srcs = append(srcs, src)
		}
		for range 2 {
			args := append([]string{"--root", tc.root, "--erase-type", "Stats"}, filepath.Join(dir, "Example.lean"), "Example")
			if err := checkLocalCase(args, srcs, tc.guard, tc.refusal); err != nil {
				return fmt.Errorf("%s: %w", strings.Join(tc.files, "\n"), err)
			}
			slices.Reverse(srcs)
		}
	}
	return nil
}

// Shown.text gives one text for the result of a function that can panic and for
// that of one that cannot.
const shown = `
class Shown (a : Type) where text : a → String
instance : Shown Int := ⟨toString⟩
instance : Shown String := ⟨id⟩
instance {a} [Shown a] : Shown (Except tolean.Go.Panic a) :=
  ⟨fun | .ok v => Shown.text v | .error e => "panic: " ++ ((reprStr e).splitOn ".").getLast!⟩
`

func checkLocalCase(args, srcs []string, guard, refusal string) error {
	_, stderr, err := run(tolean, append(append([]string{"translate-go"}, args...), srcs...)...)
	if refusal != "" {
		if err == nil || !strings.Contains(stderr, refusal) {
			return fmt.Errorf("expected %q, got %q", refusal, stderr)
		}
		return nil
	}
	if err != nil {
		return errors.New(stderr)
	}
	out := args[len(args)-2]
	f, err := os.OpenFile(out, os.O_APPEND|os.O_WRONLY, 0)
	if err != nil {
		return err
	}
	_, err = fmt.Fprint(f, shown, "#guard ", guard, "\n")
	f.Close()
	if err != nil {
		return err
	}
	cmd := exec.Command("lake", "env", "lean", out)
	cmd.Dir = "../.."
	if log, err := cmd.CombinedOutput(); err != nil {
		text, _ := os.ReadFile(out)
		return fmt.Errorf("%s\n%s", log, text)
	}
	return nil
}
