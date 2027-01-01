// Command check compares tolean's Go parser with go/parser.
//
//   - corpus/parse/accept/*.go: both parsers accept the file, and the two
//     syntax trees are equal, spans included.
//   - corpus/parse/reject/*.go: tolean refuses the file. The first line is
//     `// expect: LINE:COL TEXT`, and tolean's message must start at LINE:COL
//     and contain TEXT.
//   - corpus/translate/*/: tolean translates the package's .go files with the
//     options in `args` (the namespace first), the result equals the
//     committed .lean file in the directory, and Lean compiles it. Then
//     `tolean translate-go --certify` writes its certificate with the same
//     options, and Lean must accept it. The manifest must record the
//     certificate and keep the parser trusted. A package with no function that a certificate
//     covers must be refused for that reason. When the directory has a file
//     `certified`, every function of the proved path must have a theorem.
//     A file `uncovered` names functions that must have none yet.
//     The committed manifest must equal the one tolean writes. With the
//     marker, it comes from `--certify` and records the committed
//     certificate; without it, it records only the fixed output.
//   - corpus/projects/*/: a project with a `tolean.json` whose Go unit sets
//     `"certify": true`. `tolean translate --check` finds the committed Lean,
//     certificate and manifest current. Lean must accept each certificate in
//     `src`, and its manifest must record it with the parser trusted.
//   - *.lean: executable interpreter and IR checks, including refusals.
//   - Any extra paths on the command line are checked like accepted files.
//
// Run it from tests/go after `lake build`:
//
//	go run ./check [-corpus] [file.go ...]
//
// With -corpus it checks only the files under corpus/, the *.lean files and the
// extra paths. The private test set puts its own files there and uses that,
// because CI runs the other checks already.
package main

import (
	"bytes"
	"encoding/json"
	"errors"
	"flag"
	"fmt"
	"go/ast"
	"go/parser"
	"go/token"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"runtime"
	"slices"
	"strings"
	"sync"

	"tolean/tests/go/internal/certcheck"
)

const tolean = "../../.lake/build/bin/tolean"

// parallel runs check for 0 to n-1, one job for each CPU, and gives the results
// in that order.
func parallel(n int, check func(i int) error) []error {
	results := make([]error, n)
	next := make(chan int)
	var wg sync.WaitGroup
	for range runtime.NumCPU() {
		wg.Add(1)
		go func() {
			defer wg.Done()
			for i := range next {
				results[i] = check(i)
			}
		}()
	}
	for i := range n {
		next <- i
	}
	close(next)
	wg.Wait()
	return results
}

func main() {
	corpusOnly := flag.Bool("corpus", false, "check only the files under corpus/, the *.lean files and the extra paths")
	flag.Parse()
	goast := filepath.Join(os.TempDir(), "tolean-goast")
	if out, err := exec.Command("go", "build", "-o", goast, "./goast").CombinedOutput(); err != nil {
		fmt.Fprintf(os.Stderr, "build goast: %v\n%s", err, out)
		os.Exit(2)
	}
	accept, _ := filepath.Glob("corpus/parse/accept/*.go")
	reject, _ := filepath.Glob("corpus/parse/reject/*.go")
	accept = append(accept, flag.Args()...)
	failed := 0
	if !*corpusOnly {
		if err := checkLocalTranslation(); err != nil {
			fmt.Printf("FAIL local translation: %v\n", err)
			failed++
		}
	}
	for _, path := range accept {
		if err := checkAccept(goast, path); err != nil {
			fmt.Printf("FAIL %s: %v\n", path, err)
			failed++
		}
		if err := checkParseCertificate(path); err != nil {
			fmt.Printf("FAIL %s: %v\n", path, err)
			failed++
		}
	}
	for _, path := range reject {
		if err := checkReject(path); err != nil {
			fmt.Printf("FAIL %s: %v\n", path, err)
			failed++
		}
	}
	translate, _ := filepath.Glob("corpus/translate/*/args")
	for i, err := range parallel(len(translate), func(i int) error {
		return checkTranslate(filepath.Dir(translate[i]))
	}) {
		if err != nil {
			fmt.Printf("FAIL %s: %v\n", filepath.Dir(translate[i]), err)
			failed++
		}
	}
	projects, _ := filepath.Glob("corpus/projects/*/tolean.json")
	for _, config := range projects {
		if err := checkProject(filepath.Dir(config)); err != nil {
			fmt.Printf("FAIL %s: %v\n", filepath.Dir(config), err)
			failed++
		}
	}
	if !*corpusOnly {
		if err := checkIssueCertificates(); err != nil {
			fmt.Printf("FAIL certificate regressions: %v\n", err)
			failed++
		}
		// Run.lean compares the store interpreter with storerun/expected.txt, and
		// this compares that file with Go.
		if output, err := exec.Command("go", "test", "./storerun").CombinedOutput(); err != nil {
			fmt.Printf("FAIL storerun: %v\n%s", err, output)
			failed++
		}
	}
	leanChecks, _ := filepath.Glob("*.lean")
	for i, err := range parallel(len(leanChecks), func(i int) error {
		cmd := exec.Command("lake", "env", "lean", filepath.Join("tests/go", leanChecks[i]))
		cmd.Dir = "../.."
		if output, err := cmd.CombinedOutput(); err != nil {
			return fmt.Errorf("%w\n%s", err, output)
		}
		return nil
	}) {
		if err != nil {
			fmt.Printf("FAIL %s: %v\n", leanChecks[i], err)
			failed++
		}
	}
	fmt.Printf("corpus: %d accepted files, %d refused files, %d translated packages, %d projects, %d Lean checks, %d failures\n",
		len(accept), len(reject), len(translate), len(projects), len(leanChecks), failed)
	if failed > 0 {
		os.Exit(1)
	}
}

func run(name string, args ...string) (string, string, error) {
	var stdout, stderr bytes.Buffer
	cmd := exec.Command(name, args...)
	cmd.Stdout = &stdout
	cmd.Stderr = &stderr
	err := cmd.Run()
	return stdout.String(), stderr.String(), err
}

func checkAccept(goast, path string) error {
	want, stderr, err := run(goast, path)
	if err != nil {
		return fmt.Errorf("go/parser: %s", strings.TrimSpace(stderr))
	}
	got, stderr, err := run(tolean, "parse", path)
	if err != nil {
		return fmt.Errorf("tolean refused it: %s", strings.TrimSpace(stderr))
	}
	if got == want {
		return nil
	}
	wantLines := strings.Split(want, "\n")
	gotLines := strings.Split(got, "\n")
	for i := 0; i < len(wantLines) && i < len(gotLines); i++ {
		if wantLines[i] != gotLines[i] {
			return fmt.Errorf("line %d differs:\n  go/parser: %s\n  tolean:    %s",
				i+1, wantLines[i], gotLines[i])
		}
	}
	return fmt.Errorf("go/parser printed %d lines, tolean %d", len(wantLines), len(gotLines))
}

func checkReject(path string) error {
	src, err := os.ReadFile(path)
	if err != nil {
		return err
	}
	first, _, _ := strings.Cut(string(src), "\n")
	spec, ok := strings.CutPrefix(first, "// expect: ")
	if !ok {
		return fmt.Errorf("the first line must be `// expect: LINE:COL TEXT`")
	}
	pos, text, _ := strings.Cut(spec, " ")
	_, stderr, err := run(tolean, "parse", path)
	if err == nil {
		return fmt.Errorf("tolean accepted it")
	}
	prefix := path + ":" + pos + ": "
	message := strings.TrimSpace(stderr)
	if !strings.HasPrefix(message, prefix) || !strings.Contains(message, text) {
		return fmt.Errorf("want %q and %q, got %q", prefix, text, message)
	}
	return nil
}

func checkTranslate(dir string) error {
	argText, err := os.ReadFile(filepath.Join(dir, "args"))
	if err != nil {
		return err
	}
	fields := strings.Fields(string(argText))
	if len(fields) == 0 {
		return fmt.Errorf("args must start with the namespace")
	}
	ns, opts := fields[0], fields[1:]
	sources, _ := filepath.Glob(filepath.Join(dir, "*.go"))
	expectedPath := filepath.Join(dir, ns+".lean")
	expected, err := os.ReadFile(expectedPath)
	if err != nil {
		return fmt.Errorf("missing %s", expectedPath)
	}
	out := filepath.Join(os.TempDir(), "tolean-"+ns+".lean")
	cmdArgs := append(append([]string{"translate-go"}, opts...), out, ns)
	cmdArgs = append(cmdArgs, sources...)
	if _, stderr, err := run(tolean, cmdArgs...); err != nil {
		return fmt.Errorf("tolean refused it: %s", strings.TrimSpace(stderr))
	}
	got, err := os.ReadFile(out)
	if err != nil {
		return err
	}
	if !bytes.Equal(got, expected) {
		return fmt.Errorf("the translation differs from %s", expectedPath)
	}
	lean := exec.Command("lake", "env", "lean", out)
	lean.Dir = "../.."
	if output, err := lean.CombinedOutput(); err != nil {
		return fmt.Errorf("Lean refused the translation:\n%s", output)
	}
	if err := checkManifest(dir, ns, opts, sources); err != nil {
		return err
	}
	return checkCertificate(dir, ns, opts, sources)
}

// checkManifest requires the committed manifest of the package in `dir` to
// say how the package is checked. A package marked certified records its
// certificate, which is committed next to it. Its translator is proved
// only when every function has a theorem, so it stays tested when a file
// `uncovered` names one without, or when the string translation writes one.
// Any other package records only the fixed corpus output. The manifest must also
// equal the one that tolean writes now, so that it cannot drift from the
// sources or from the marker.
func checkManifest(dir, ns string, opts, sources []string) error {
	_, missing := os.Stat(filepath.Join(dir, "certified"))
	certified := missing == nil
	_, missing = os.Stat(filepath.Join(dir, "uncovered"))
	uncovered := missing == nil
	manifest := filepath.Join(dir, ns+".lean.chain.json")
	cert := filepath.Join(dir, ns+"Cert.lean")
	if !certified {
		if _, err := os.Stat(cert); err == nil {
			return fmt.Errorf("%s is committed, but the package is not marked certified", cert)
		}
	}
	want, err := os.ReadFile(manifest)
	if err != nil {
		if !os.IsNotExist(err) {
			return fmt.Errorf("read %s: %w", manifest, err)
		}
		if certified {
			return fmt.Errorf("missing %s", manifest)
		}
		// A package without the marker may leave its manifest out.
		return nil
	}
	var m struct {
		Certificate *struct{ Path string } `json:"certificate"`
		Nodes       []struct {
			ID     string `json:"id"`
			Status string `json:"status"`
		} `json:"nodes"`
	}
	if err := json.Unmarshal(want, &m); err != nil {
		return fmt.Errorf("%s: %v", manifest, err)
	}
	translator := ""
	for _, n := range m.Nodes {
		if n.ID == "translator" {
			translator = n.Status
		}
	}
	switch {
	case certified && m.Certificate == nil:
		return fmt.Errorf("%s records no certificate, but the package is marked certified", manifest)
	case !certified && m.Certificate != nil:
		return fmt.Errorf("%s records a certificate, but the package is not marked certified", manifest)
	case (!certified || uncovered) && translator != "tested":
		return fmt.Errorf("%s: the translator is %s, but some function has no theorem", manifest, translator)
	}
	if certified {
		if err := checkCertManifest(manifest); err != nil {
			return err
		}
	}

	// Translate a copy of the package at the same relative path, because the
	// manifest records the paths of its files.
	work, err := os.MkdirTemp("", "tolean-manifest-")
	if err != nil {
		return err
	}
	defer os.RemoveAll(work)
	if err := os.MkdirAll(filepath.Join(work, dir), 0o755); err != nil {
		return err
	}
	for _, source := range sources {
		text, err := os.ReadFile(source)
		if err != nil {
			return err
		}
		if err := os.WriteFile(filepath.Join(work, source), text, 0o644); err != nil {
			return err
		}
	}
	args := []string{"translate-go"}
	if certified {
		args = append(args, "--certify")
	}
	args = append(append(args, opts...), filepath.Join(dir, ns+".lean"), ns)
	args = append(args, sources...)
	abs, err := filepath.Abs(tolean)
	if err != nil {
		return err
	}
	cmd := exec.Command(abs, args...)
	cmd.Dir = work
	if output, err := cmd.CombinedOutput(); err != nil {
		return fmt.Errorf("tolean %s: %v\n%s", strings.Join(args, " "), err, output)
	}
	regenerate := fmt.Sprintf("run tolean %s in tests/go", strings.Join(args, " "))
	got, err := os.ReadFile(filepath.Join(work, manifest))
	if err != nil {
		return err
	}
	if !bytes.Equal(got, want) {
		return fmt.Errorf("%s is out of date; %s", manifest, regenerate)
	}
	if certified {
		got, err := os.ReadFile(filepath.Join(work, cert))
		if err != nil {
			return err
		}
		want, err := os.ReadFile(cert)
		if err != nil {
			return fmt.Errorf("missing %s; %s", cert, regenerate)
		}
		if !bytes.Equal(got, want) {
			return fmt.Errorf("%s is out of date; %s", cert, regenerate)
		}
	}
	return nil
}

// checkCertificate certifies the translation of the package in `dir`, and
// requires Lean to accept the certificate.
func checkCertificate(dir, ns string, opts, sources []string) error {
	_, missing := os.Stat(filepath.Join(dir, "certified"))
	required := missing == nil
	work, err := os.MkdirTemp("", "tolean-cert-")
	if err != nil {
		return err
	}
	defer os.RemoveAll(work)
	module := filepath.Join(work, ns+".lean")
	cert := filepath.Join(work, ns+"Cert.lean")
	cmdArgs := append(append([]string{"translate-go", "--certify"}, opts...), module, ns)
	cmdArgs = append(cmdArgs, sources...)
	_, stderr, err := run(tolean, cmdArgs...)
	if err != nil {
		if required || !strings.Contains(stderr, "there is no function to certify") {
			return fmt.Errorf("tolean refused the certificate: %s", strings.TrimSpace(stderr))
		}
		if _, err := os.Stat(cert); err == nil {
			return fmt.Errorf("a refused certificate was written")
		}
		return nil
	}
	// A file `uncovered` names the functions that must have no theorem yet,
	// one to a line, so that a refusal cannot turn into a broken theorem. In
	// a package marked certified, every other function must have one.
	var uncovered []string
	if names, err := os.ReadFile(filepath.Join(dir, "uncovered")); err == nil {
		for _, line := range strings.Split(string(names), "\n") {
			// A line that starts with # says why, such as the issue that tracks it.
			if line = strings.TrimSpace(line); line != "" && !strings.HasPrefix(line, "#") {
				uncovered = append(uncovered, line)
			}
		}
	}
	for _, name := range uncovered {
		if !strings.Contains(stderr, name+": no theorem") {
			return fmt.Errorf("%s has a theorem, but uncovered lists it", name)
		}
	}
	if required {
		for _, line := range strings.Split(strings.TrimSpace(stderr), "\n") {
			name, _, found := strings.Cut(line, ": no theorem")
			if line != "" && (!found || !slices.Contains(uncovered, name)) {
				return fmt.Errorf("a function has no theorem: %s", line)
			}
		}
	}
	if err := checkCertManifest(module + ".chain.json"); err != nil {
		return err
	}
	root, err := filepath.Abs("../..")
	if err != nil {
		return err
	}
	return certcheck.Compile(root, module, cert, "")
}

// Parse fixtures need not translate. Once generation succeeds, however, Lean
// must accept the whole certificate, even when it covers only some functions.
func checkParseCertificate(source string) error {
	return checkSourceCertificate(source, "", false)
}

func checkSourceCertificate(source, issue string, required bool) error {
	file, err := parser.ParseFile(token.NewFileSet(), source, nil, parser.ParseComments)
	if err != nil {
		return err
	}
	args := []string{"translate-go"}
	// A function whose doc comment has a line that starts with "Refused:"
	// must get no theorem, and each other function must get one, so a change
	// in the rules cannot drop a case silently. A parse fixture is held to
	// this only once it marks a function.
	refused := map[string]bool{}
	for _, decl := range file.Decls {
		if f, ok := decl.(*ast.FuncDecl); ok {
			name := f.Name.Name
			if f.Recv != nil {
				t := f.Recv.List[0].Type
				if p, ok := t.(*ast.StarExpr); ok {
					t = p.X
				}
				if receiver, ok := t.(*ast.Ident); ok {
					name = receiver.Name + "." + name
				}
			}
			args = append(args, "--root", name)
			refused[name] = false
			if f.Doc != nil {
				for _, line := range strings.Split(f.Doc.Text(), "\n") {
					refused[name] = refused[name] || strings.HasPrefix(line, "Refused:")
				}
			}
		}
	}
	work, err := os.MkdirTemp("", "tolean-source-cert-")
	if err != nil {
		return err
	}
	defer os.RemoveAll(work)
	module := filepath.Join(work, "Repro.lean")
	args = append(args, module, "Repro", source)
	_, stderr, err := run(tolean, args...)
	if err != nil {
		if exit, ok := err.(*exec.ExitError); !required && ok && exit.ExitCode() == 1 &&
			strings.TrimSpace(stderr) != "" && !strings.Contains(stderr, "uncaught exception") {
			return nil
		}
		return fmt.Errorf("translate %s: %w\n%s", source, err, stderr)
	}
	args = append([]string{"translate-go", "--certify"}, args[1:]...)
	_, stderr, err = run(tolean, args...)
	if err != nil {
		if !required && strings.Contains(stderr, "there is no function to certify") {
			return nil
		}
		return fmt.Errorf("%s must generate a certificate, not refuse it: %w\n%s", source, err, stderr)
	}
	if err := checkCertManifest(module + ".chain.json"); err != nil {
		return err
	}
	if err := checkRefusals(source, module+".chain.json", refused, required); err != nil {
		return err
	}
	root, err := filepath.Abs("../..")
	if err != nil {
		return err
	}
	return certcheck.Compile(root, module, filepath.Join(work, "ReproCert.lean"), issue)
}

func checkIssueCertificates() error {
	text, err := os.ReadFile("../certificates/expected-failures.tsv")
	if err != nil {
		return err
	}
	expected := map[string]string{}
	sample := regexp.MustCompile(`^go-differential:20261130:[0-4]$`)
	for _, line := range strings.Split(string(text), "\n") {
		fields := strings.Fields(line)
		if len(fields) == 0 || strings.HasPrefix(fields[0], "#") {
			continue
		}
		if len(fields) != 2 || !strings.HasPrefix(fields[1], "#") || expected[fields[0]] != "" ||
			(!strings.HasPrefix(fields[0], "tests/certificates/issue-") && !sample.MatchString(fields[0])) {
			return fmt.Errorf("invalid expected-failure entry: %q", line)
		}
		if !sample.MatchString(fields[0]) {
			if _, err := os.Stat(filepath.Join("../..", fields[0])); err != nil {
				return err
			}
		}
		expected[fields[0]] = fields[1]
	}
	sources, err := filepath.Glob("../certificates/*.go")
	if err != nil {
		return err
	}
	return errors.Join(parallel(len(sources), func(i int) error {
		key := "tests/certificates/" + filepath.Base(sources[i])
		return checkSourceCertificate(sources[i], expected[key], true)
	})...)
}

// checkRefusals requires the manifest at `path` to have a theorem for each
// function in `refused` that is false and none for each that is true. A
// required regression under tests/certificates is always checked, so
// removing every mark cannot turn the check off. A parse fixture is checked
// once some function is marked.
func checkRefusals(source, path string, refused map[string]bool, required bool) error {
	marked := required
	for _, r := range refused {
		marked = marked || r
	}
	if !marked {
		return nil
	}
	text, err := os.ReadFile(path)
	if err != nil {
		return err
	}
	var m struct {
		Nodes []struct {
			ID string `json:"id"`
		} `json:"nodes"`
	}
	if err := json.Unmarshal(text, &m); err != nil {
		return fmt.Errorf("%s: %v", path, err)
	}
	certified := map[string]bool{}
	for _, n := range m.Nodes {
		if name, ok := strings.CutPrefix(n.ID, "certificate:"); ok {
			certified[name] = true
		}
	}
	var wrong []string
	for name, r := range refused {
		if r && certified[name] {
			wrong = append(wrong, name+" is marked Refused but has a theorem")
		} else if !r && !certified[name] {
			wrong = append(wrong, name+" has no theorem and is not marked Refused")
		}
	}
	if len(wrong) > 0 {
		slices.Sort(wrong)
		return fmt.Errorf("%s: %s", source, strings.Join(wrong, "; "))
	}
	return nil
}

// checkCertManifest requires the manifest at `path` to record a certificate
// with a proved theorem for some function, and to keep the Go parser tested
// rather than proved, because the certificate does not check the parse.
func checkCertManifest(path string) error {
	text, err := os.ReadFile(path)
	if err != nil {
		return err
	}
	var m struct {
		Certificate *struct{ Path string } `json:"certificate"`
		Nodes       []struct {
			ID     string `json:"id"`
			Status string `json:"status"`
		} `json:"nodes"`
	}
	if err := json.Unmarshal(text, &m); err != nil {
		return fmt.Errorf("%s: %v", path, err)
	}
	if m.Certificate == nil {
		return fmt.Errorf("%s records no certificate", path)
	}
	proved := false
	for _, n := range m.Nodes {
		switch {
		case n.ID == "parser" && n.Status != "tested":
			return fmt.Errorf("%s: the Go parser is %s, not tested", path, n.Status)
		case n.ID == "parsed":
			return fmt.Errorf("%s claims that the parse is proved", path)
		case strings.HasPrefix(n.ID, "certificate:") && n.Status == "proved":
			proved = true
		}
	}
	if !proved {
		return fmt.Errorf("%s has no proved theorem", path)
	}
	return nil
}

// checkProject checks the committed output of the project in `dir`, whose
// modules start at `dir/src`.
func checkProject(dir string) error {
	abs, err := filepath.Abs(tolean)
	if err != nil {
		return err
	}
	cmd := exec.Command(abs, "translate", "--check")
	cmd.Dir = dir
	if output, err := cmd.CombinedOutput(); err != nil {
		return fmt.Errorf("tolean translate --check: %v\n%s", err, output)
	}
	certs, _ := filepath.Glob(filepath.Join(dir, "src", "*Cert.lean"))
	if len(certs) == 0 {
		return fmt.Errorf("no certificate in %s/src", dir)
	}
	src, err := filepath.Abs(filepath.Join(dir, "src"))
	if err != nil {
		return err
	}
	work, err := os.MkdirTemp("", "tolean-project-")
	if err != nil {
		return err
	}
	defer os.RemoveAll(work)
	path, err := exec.Command("lake", "env", "printenv", "LEAN_PATH").Output()
	if err != nil {
		return err
	}
	env := append(os.Environ(), "LEAN_PATH="+strings.TrimSpace(string(path))+string(os.PathListSeparator)+work)
	for _, cert := range certs {
		cert, err := filepath.Abs(cert)
		if err != nil {
			return err
		}
		module := strings.TrimSuffix(cert, "Cert.lean") + ".lean"
		if err := checkCertManifest(module + ".chain.json"); err != nil {
			return err
		}
		olean := filepath.Join(work, strings.TrimSuffix(filepath.Base(module), ".lean")+".olean")
		for _, args := range [][]string{
			{"env", "lean", "--root=" + src, "-o", olean, module},
			{"env", "lean", cert},
		} {
			lean := exec.Command("lake", args...)
			lean.Dir = "../.."
			lean.Env = env
			if output, err := lean.CombinedOutput(); err != nil {
				return fmt.Errorf("Lean refused %s:\n%s", cert, output)
			}
		}
	}
	return nil
}
