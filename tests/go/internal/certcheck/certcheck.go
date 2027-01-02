// Package certcheck asks Lean to compile generated translations and certificates.
package certcheck

import (
	"crypto/sha256"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"strings"
	"sync"
)

var fingerprint struct {
	sync.Once
	value []byte
	err   error
}

// hashTolean hashes what decides whether Lean accepts a certificate. A check
// can run in a copy where `tolean` is a symbolic link. WalkDir does not follow
// one, so the hash would miss every change of a tactic.
func hashTolean(root string) ([]byte, error) {
	h := sha256.New()
	for _, path := range []string{"lean-toolchain", ".lake/build/bin/tolean"} {
		b, err := os.ReadFile(filepath.Join(root, path))
		if err != nil {
			return nil, err
		}
		h.Write(b)
	}
	sources, err := filepath.EvalSymlinks(filepath.Join(root, "tolean"))
	if err != nil {
		return nil, err
	}
	err = filepath.WalkDir(sources, func(path string, d os.DirEntry, err error) error {
		if err != nil || d.IsDir() || !strings.HasSuffix(path, ".lean") {
			return err
		}
		b, err := os.ReadFile(path)
		if err == nil {
			h.Write([]byte(path))
			h.Write(b)
		}
		return err
	})
	return h.Sum(nil), err
}

// Compile checks the translation before the certificate. Only certificate
// rejection may match an expected failure. Successful checks cache both oleans.
// leanError matches an error that Lean reports, such as `error:` or, with
// its name, `error(lean.unknownIdentifier):`.
var leanError = regexp.MustCompile(`: error(\([a-zA-Z.]+\))?:`)

func Compile(root, module, cert, issue string) error {
	fingerprint.Do(func() { fingerprint.value, fingerprint.err = hashTolean(root) })
	if fingerprint.err != nil {
		return fingerprint.err
	}
	h := sha256.New()
	h.Write(fingerprint.value)
	for _, path := range []string{module, cert} {
		b, err := os.ReadFile(path)
		if err != nil {
			return err
		}
		h.Write(b)
	}
	cache := filepath.Join(root, ".lake/certificate-check/go", fmt.Sprintf("%x", h.Sum(nil)))
	if issue == "" {
		if _, err := os.Stat(filepath.Join(cache, "accepted")); err == nil {
			return nil
		}
	}
	if err := os.MkdirAll(cache, 0o755); err != nil {
		return err
	}
	path := exec.Command("lake", "env", "printenv", "LEAN_PATH")
	path.Dir = root
	leanPath, err := path.Output()
	if err != nil {
		return fmt.Errorf("get LEAN_PATH: %w", err)
	}
	work := filepath.Dir(module)
	env := append(os.Environ(), "LEAN_PATH="+strings.TrimSpace(string(leanPath))+string(os.PathListSeparator)+cache)
	for i, source := range []string{module, cert} {
		olean := filepath.Join(cache, strings.TrimSuffix(filepath.Base(source), ".lean")+".olean")
		cmd := exec.Command("lake", "env", "lean", "--root="+work, "-o", olean, source)
		cmd.Dir = root
		cmd.Env = env
		out, err := cmd.CombinedOutput()
		if err != nil {
			if exit, ok := err.(*exec.ExitError); ok && exit.ExitCode() == 1 &&
				i == 1 && issue != "" && leanError.Match(out) {
				fmt.Printf("expected: Lean rejected %s (%s)\n", filepath.Base(cert), issue)
				return nil
			}
			return fmt.Errorf("Lean rejected %s: %w\n%s", source, err, out)
		}
	}
	if issue != "" {
		return fmt.Errorf("%s now passes; remove its %s expected-failure entry", module, issue)
	}
	return os.WriteFile(filepath.Join(cache, "accepted"), nil, 0o644)
}
