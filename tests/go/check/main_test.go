package main

import (
	"os"
	"path/filepath"
	"strings"
	"testing"
)

func TestCheckManifestWithoutManifest(t *testing.T) {
	for _, tc := range []struct {
		name      string
		certified bool
		orphan    bool
		readError bool
		wantError string
	}{
		{name: "unmarked package"},
		{name: "orphan certificate", orphan: true, wantError: "is committed, but the package is not marked certified"},
		{name: "certified package", certified: true, wantError: "missing "},
		{name: "manifest read error", readError: true, wantError: "read "},
	} {
		t.Run(tc.name, func(t *testing.T) {
			dir := t.TempDir()
			for name, needed := range map[string]bool{
				"certified":           tc.certified,
				"BranchloopCert.lean": tc.orphan,
			} {
				if needed {
					if err := os.WriteFile(filepath.Join(dir, name), nil, 0o644); err != nil {
						t.Fatal(err)
					}
				}
			}
			if tc.readError {
				if err := os.Mkdir(filepath.Join(dir, "Branchloop.lean.chain.json"), 0o755); err != nil {
					t.Fatal(err)
				}
			}
			err := checkManifest(dir, "Branchloop", nil, nil)
			if tc.wantError == "" {
				if err != nil {
					t.Fatal(err)
				}
			} else if err == nil || !strings.Contains(err.Error(), tc.wantError) {
				t.Fatalf("want error containing %q, got %v", tc.wantError, err)
			}
		})
	}
}
