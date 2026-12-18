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
