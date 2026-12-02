// Command enumerate searches for Go functions that the certificate rules
// admit but whose proofs Lean rejects (#425). It writes one small package
// for each combination of index depth, leaf type, source, local alias,
// helper call, loop and writes, certifies it, and compiles every
// certificate that covers a function. It exits non-zero if Lean rejects
// any of them.
//
// Run it from tests/go after `lake build`:
//
//	go run ./enumerate
//
// Set TOLEAN_ENUMERATE_JOBS to compile more certificates at once (default 2)
// and TOLEAN_ENUMERATE_ONLY to a substring of case names to run fewer,
// or TOLEAN_ENUMERATE_LIST=1 to print the names only.
package main

import (
	"encoding/json"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"sort"
	"strconv"
	"strings"
	"sync"

	"tolean/tests/go/internal/certcheck"
)

const tolean = "../../.lake/build/bin/tolean"

type spec struct {
	depth   int    // index levels, counting the byte of a string
	str     bool   // the last level reads a byte of a string
	literal bool   // the slice is a local literal, not a parameter
	alias   bool   // a local holds the first index
	helper  bool   // a helper function reads the index
	loop    string // "", "counted" or "range"
	writes  int    // writes to the slice before the read
}

func (s spec) name() string {
	leaf := "Int"
	if s.str {
		leaf = "Str"
	}
	src := "Param"
	if s.literal {
		src = "Lit"
	}
	n := fmt.Sprintf("D%d%s%s", s.depth, leaf, src)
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
	if s.str {
		levels--
	}
	// The translation assigns only to locals, so a write needs a literal.
	if s.writes > 0 && (levels == 0 || !s.literal) {
		return false
	}
	return !s.alias || s.depth >= 2
}

// typ is the type of the slice after `skip` levels.
func (s spec) typ(skip int) string {
	if s.str {
		return strings.Repeat("[]", s.depth-1-skip) + "string"
	}
	return strings.Repeat("[]", s.depth-skip) + "int"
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

func (s spec) leaf(write bool) string {
	switch {
	case s.str && write:
		return `"abc"`
	case s.str:
		return `"ab"`
	case write:
		return "v"
	default:
		return "1"
	}
}

// read indexes `base` at the positions from `first` on.
func (s spec) read(base string, idx []string) string {
	e := base
	for _, i := range idx {
		e += "[" + i + "]"
	}
	if s.str {
		return "int(" + e + ")"
	}
	return e
}

// body returns the statements that compute the read into `x`.
func (s spec) reader(indent, g string, idx []string) []string {
	if s.alias {
		return []string{
			indent + "a := " + g + "[" + idx[0] + "]",
			indent + "x := " + s.read("a", idx[1:]),
		}
	}
	return []string{indent + "x := " + s.read(g, idx)}
}

func (s spec) source() string {
	idx := make([]string, s.depth)
	params := make([]string, s.depth)
	for i := range idx {
		idx[i] = fmt.Sprintf("p%d", i+1)
		params[i] = idx[i]
	}
	var b strings.Builder
	b.WriteString("package p\n\n")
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
	if s.literal {
		b.WriteString("\tg := " + s.lit(0, s.leaf(false)) + "\n")
	}
	for i := 0; i < s.writes; i++ {
		fmt.Fprintf(&b, "\tg[w%d] = %s\n", i+1, s.lit(1, s.leaf(true)))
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
		fmt.Fprintf(&b, "%sx := H(g, %s)\n", indent, strings.Join(at, ", "))
	} else {
		for _, l := range s.reader(indent, "g", at) {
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

type result struct {
	name, status, detail string
}

func main() {
	var specs []spec
	for depth := 1; depth <= 5; depth++ {
		for _, str := range []bool{false, true} {
			for _, literal := range []bool{false, true} {
				for _, alias := range []bool{false, true} {
					for _, helper := range []bool{false, true} {
						for _, loop := range []string{"", "counted", "range"} {
							for writes := 0; writes <= 2; writes++ {
								s := spec{depth, str, literal, alias, helper, loop, writes}
								if s.valid() && strings.Contains(s.name(), os.Getenv("TOLEAN_ENUMERATE_ONLY")) {
									if os.Getenv("TOLEAN_ENUMERATE_LIST") == "1" {
										fmt.Println(s.name())
										continue
									}
									specs = append(specs, s)
								}
							}
						}
					}
				}
			}
		}
	}
	if os.Getenv("TOLEAN_ENUMERATE_LIST") == "1" {
		return
	}
	jobs := 2
	if n, err := strconv.Atoi(os.Getenv("TOLEAN_ENUMERATE_JOBS")); err == nil && n > 0 {
		jobs = n
	}
	root, err := filepath.Abs("../..")
	if err != nil {
		fmt.Fprintln(os.Stderr, err)
		os.Exit(2)
	}
	results := make([]result, len(specs))
	work := make(chan int)
	var wg sync.WaitGroup
	for j := 0; j < jobs; j++ {
		wg.Add(1)
		go func() {
			defer wg.Done()
			for i := range work {
				results[i] = check(root, specs[i])
				r := results[i]
				fmt.Printf("%-32s %s %s\n", r.name, r.status, firstLine(r.detail))
			}
		}()
	}
	for i := range specs {
		work <- i
	}
	close(work)
	wg.Wait()
	counts := map[string]int{}
	var failed []result
	for _, r := range results {
		counts[r.status]++
		if r.status == "FAILED" || r.status == "INVALID" {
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

func check(root string, s spec) result {
	r := result{name: s.name()}
	dir, err := os.MkdirTemp("", "tolean-enumerate-")
	if err != nil {
		return result{r.name, "INVALID", err.Error()}
	}
	defer os.RemoveAll(dir)
	src := filepath.Join(dir, "p.go")
	text := s.source()
	if err := os.WriteFile(src, []byte(text), 0o644); err != nil {
		return result{r.name, "INVALID", err.Error()}
	}
	if out, err := exec.Command("gofmt", "-e", src).CombinedOutput(); err != nil {
		return result{r.name, "INVALID", string(out) + text}
	}
	module := filepath.Join(dir, "Repro.lean")
	args := []string{"--root", "F"}
	if s.helper {
		args = append(args, "--root", "H")
	}
	args = append(args, module, "Repro", src)
	// A form that the translation refuses is outside the certificate.
	out, err := exec.Command(tolean, append([]string{"translate-go"}, args...)...).CombinedOutput()
	if err != nil {
		if exit, ok := err.(*exec.ExitError); ok && exit.ExitCode() == 1 && !strings.Contains(string(out), "uncaught exception") {
			return result{r.name, "untranslated", string(out)}
		}
		return result{r.name, "INVALID", string(out) + "\n" + text}
	}
	out, err = exec.Command(tolean, append([]string{"translate-go", "--certify"}, args...)...).CombinedOutput()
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
	for _, n := range m.Nodes {
		if name, ok := strings.CutPrefix(n.ID, "certificate:"); ok {
			certified = append(certified, name)
		}
	}
	if err := certcheck.Compile(root, module, filepath.Join(dir, "ReproCert.lean"), ""); err != nil {
		return result{r.name, "FAILED", err.Error() + "\n" + text}
	}
	status := "compiled"
	if !strings.Contains(strings.Join(certified, " "), "F") {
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
