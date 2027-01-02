package certcheck

import (
	"os"
	"path/filepath"
	"strings"
	"testing"
)

func TestCompile(t *testing.T) {
	root := t.TempDir()
	for path, text := range map[string]string{
		"lean-toolchain":           "test-toolchain",
		".lake/build/bin/tolean":   "test-generator",
		"tolean/Library.lean":      "-- test library",
		"generated/Repro.lean":     "-- test translation",
		"generated/ReproCert.lean": "-- test certificate",
		"bin/lake": `#!/bin/sh
if [ "$2" = printenv ]; then
  echo .
  exit 0
fi
for last; do :; done
case "$last" in
  *Cert.lean) status=$CERTCHECK_CERT_STATUS ;;
  *) status=$CERTCHECK_TRANSLATION_STATUS ;;
esac
if [ "$status" != 0 ]; then
  echo 'Repro.lean:1:0: error: test rejection'
fi
exit "$status"
`,
	} {
		dest := filepath.Join(root, path)
		if err := os.MkdirAll(filepath.Dir(dest), 0o755); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(dest, []byte(text), 0o755); err != nil {
			t.Fatal(err)
		}
	}
	t.Setenv("PATH", filepath.Join(root, "bin")+string(os.PathListSeparator)+os.Getenv("PATH"))
	module := filepath.Join(root, "generated/Repro.lean")
	cert := filepath.Join(root, "generated/ReproCert.lean")
	for _, tc := range []struct {
		name, translation, certificate, issue, want string
	}{
		{"new rejection", "0", "1", "", "Lean rejected"},
		{"expected rejection", "0", "1", "#399", ""},
		{"translation rejection is never expected", "1", "1", "#399", "Lean rejected"},
		{"unexpected pass", "0", "0", "#399", "now passes"},
		{"crashed compiler is never expected", "0", "137", "#399", "Lean rejected"},
		{"accepted", "0", "0", "", ""},
		{"accepted cache hit", "1", "1", "", ""},
		{"expected cases bypass the cache", "0", "0", "#399", "now passes"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			t.Setenv("CERTCHECK_TRANSLATION_STATUS", tc.translation)
			t.Setenv("CERTCHECK_CERT_STATUS", tc.certificate)
			err := Compile(root, module, cert, tc.issue)
			if tc.want == "" {
				if err != nil {
					t.Fatal(err)
				}
			} else if err == nil || !strings.Contains(err.Error(), tc.want) {
				t.Fatalf("want %q, got %v", tc.want, err)
			}
		})
	}
	if err := os.WriteFile(cert, []byte("-- changed certificate"), 0o644); err != nil {
		t.Fatal(err)
	}
	t.Setenv("CERTCHECK_TRANSLATION_STATUS", "0")
	t.Setenv("CERTCHECK_CERT_STATUS", "1")
	if err := Compile(root, module, cert, ""); err == nil {
		t.Fatal("a changed certificate reused the old success")
	}
}

func TestLeanError(t *testing.T) {
	for text, want := range map[string]bool{
		"Repro.lean:1:0: error: test rejection":                       true,
		"Cert.lean:15:16: error(lean.unknownIdentifier): Unknown `S`": true,
		"Cert.lean:1:0: warning: declaration uses `sorry`":            false,
	} {
		if got := leanError.MatchString(text); got != want {
			t.Errorf("leanError on %q: %v, want %v", text, got, want)
		}
	}
}

func TestHashFollowsLink(t *testing.T) {
	sources, root := t.TempDir(), t.TempDir()
	write := func(path, text string) {
		t.Helper()
		if err := os.MkdirAll(filepath.Dir(path), 0o755); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(path, []byte(text), 0o644); err != nil {
			t.Fatal(err)
		}
	}
	write(filepath.Join(root, "lean-toolchain"), "test")
	write(filepath.Join(root, ".lake/build/bin/tolean"), "test")
	if err := os.Symlink(sources, filepath.Join(root, "tolean")); err != nil {
		t.Fatal(err)
	}
	hash := func(tactic string) string {
		t.Helper()
		write(filepath.Join(sources, "Tactic.lean"), tactic)
		h, err := hashTolean(root)
		if err != nil {
			t.Fatal(err)
		}
		return string(h)
	}
	if hash("-- one") == hash("-- two") {
		t.Fatal("a changed tactic behind a link keeps the hash")
	}
}
