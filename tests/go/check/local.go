package main

import (
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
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
		{"Identity", generic, "", "type parameters"},
		{"F", generic + `func F() int {return Identity(1)}`, "", "type parameters"},
		{"F", generic + `func F() int {return G()}
func G() int {return Identity[int](1)}`, "", "type parameters"},
		{"Count", counter + `func Count(n int) int { c := &Counter{N:n}; c.Inc(); return c.N }`, `Example.Count 4 == 5`, ""},
		{"Count", `func Count(n int) int { c := &Counter{N:n}; c.Inc(); c.Inc(); return c.N }
` + counter, `Example.Count 4 == 6`, ""},
		{"F", counter + `func F() int { c := &Counter{N:1}; d := c; d.Inc(); return c.N }`, "", "cannot be copied"},
		{"F", counter + `func F() *Counter { c := &Counter{N:1}; return c }`, "", "pointers are not supported"},
		{"Lookup", `func Lookup(k, q int) (int, bool) { m := make(map[int]int); m[k] = 0; v, ok := m[q]; return v, ok }`, `Example.Lookup 3 3 == (0,true) && Example.Lookup 3 4 == (0,false)`, ""},
		{"F", `func F(k int) (int,bool) {m := make(map[int]int); m[k]=2; m[k]=7; v,ok := m[k]; return v,ok}`, `Example.F 1 == (7,true)`, ""},
		{"F", `func F() int {m:=make(map[int]int); a:=m; a[1]=1; v,_:=m[1]; return v}`, "", "cannot be copied"},
	} {
		if err := os.WriteFile(src, []byte("package example\n"+tc.body+"\n"), 0600); err != nil {
			return err
		}
		_, stderr, err := run(tolean, "translate-go", "--root", tc.root, out, "Example", src)
		if tc.refusal != "" {
			if err == nil || !strings.Contains(stderr, tc.refusal) {
				return fmt.Errorf("%s: expected %q, got %q", tc.body, tc.refusal, stderr)
			}
			continue
		}
		if err != nil {
			return fmt.Errorf("%s: %s", tc.body, stderr)
		}
		f, err := os.OpenFile(out, os.O_APPEND|os.O_WRONLY, 0)
		if err != nil {
			return err
		}
		_, err = fmt.Fprintln(f, "\n#guard "+tc.guard)
		f.Close()
		if err != nil {
			return err
		}
		cmd := exec.Command("lake", "env", "lean", out)
		cmd.Dir = "../.."
		if log, err := cmd.CombinedOutput(); err != nil {
			return fmt.Errorf("%s: %s", tc.body, log)
		}
	}
	return nil
}
