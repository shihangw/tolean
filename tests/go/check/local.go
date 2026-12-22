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
	src := filepath.Join(dir, "example.go")
	out := filepath.Join(dir, "Example.lean")
	const generic = `func Identity[T any](v T) T { return v }
`
	const counter = `type Counter struct{ N int }
func (c *Counter) Inc() { c.N = c.N + 1 }
`
	var failures []error
	for _, tc := range []struct{ root, body, guard, refusal string }{
		{"AddOne", generic + `func AddOne(n int) int { return n + 1 }`, `Example.AddOne 4 == 5`, ""},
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
func F()int{c:=C{N:1}; return c.G()}`, "", "type parameters"},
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
		{"Identity", generic, "", "type parameters"},
		{"F", generic + `func F() int {return Identity(1)}`, "", "type parameters"},
		{"F", generic + `func F() int {return G()}
func G() int {return Identity[int](1)}`, "", "type parameters"},
		{"Count", counter + `func Count(n int) int { c := &Counter{N:n}; c.Inc(); return c.N }`, `Example.Count 4 == 5`, ""},
		{"Count", `func Count(n int) int { c := &Counter{N:n}; c.Inc(); c.Inc(); return c.N }
` + counter, `Example.Count 4 == 6`, ""},
		{"F", counter + `func F() int { c := &Counter{N:1}; d := c; d.Inc(); return c.N }`, "", "cannot be copied"},
		{"F", counter + `func F() *Counter { c := &Counter{N:1}; return c }`, "", "pointers are not supported"},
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
		{"Lookup", `func Lookup(k, q int) (int, bool) { m := make(map[int]int); m[k] = 0; v, ok := m[q]; return v, ok }`, `Example.Lookup 3 3 == (0,true) && Example.Lookup 3 4 == (0,false)`, ""},
		{"F", `func F(k int) (int,bool) {m := make(map[int]int); m[k]=2; m[k]=7; v,ok := m[k]; return v,ok}`, `Example.F 1 == (7,true)`, ""},
		{"F", `func F() int {m:=make(map[int]int); a:=m; a[1]=1; v,_:=m[1]; return v}`, "", "cannot be copied"},
	} {
		if err := os.WriteFile(src, []byte("package example\n"+tc.body+"\n"), 0600); err != nil {
			return err
		}
		args := []string{"--root", tc.root, out, "Example"}
		if err := checkLocalCase(args, []string{src}, tc.guard, tc.refusal); err != nil {
			failures = append(failures, fmt.Errorf("%s: %w", tc.body, err))
		}
	}
	if err := errors.Join(failures...); err != nil {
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
	_, err = fmt.Fprintln(f, "\n#guard "+guard)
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
