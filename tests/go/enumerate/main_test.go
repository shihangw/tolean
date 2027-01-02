package main

import (
	"go/format"
	"strings"
	"testing"
)

func TestScalingFamilies(t *testing.T) {
	cases := scaling()
	if len(cases) != 80 {
		t.Fatalf("got %d scaling cases", len(cases))
	}
	names := map[string]bool{}
	counts := map[string]int{}
	for _, c := range cases {
		if names[c.name] || !requiresRoot(c.name) || len(c.roots) == 0 || c.roots[0] != "F" {
			t.Errorf("%s: duplicate case or missing required root", c.name)
		}
		names[c.name] = true
		for _, family := range []string{"State", "Panic", "HelperArm", "Loops"} {
			if strings.HasPrefix(c.name, "Scale"+family) {
				counts[family]++
			}
		}
		if _, err := format.Source([]byte(c.source)); err != nil {
			t.Errorf("%s: invalid Go source: %v", c.name, err)
		}
	}
	for family, want := range map[string]int{"State": 30, "Panic": 10, "HelperArm": 10, "Loops": 30} {
		if counts[family] != want {
			t.Errorf("%s: got %d cases, want %d", family, counts[family], want)
		}
	}
	required := 0
	for _, c := range all() {
		if requiresRoot(c.name) {
			required++
		}
	}
	if len(all()) != 1756 || required != 487 {
		t.Fatalf("got %d total cases and %d required roots", len(all()), required)
	}
}

func TestAppended(t *testing.T) {
	names := map[string]bool{}
	for _, c := range appended() {
		if names[c.name] || len(c.roots) != 1 || c.roots[0] != "F" {
			t.Errorf("%s: duplicate case or missing root", c.name)
		}
		names[c.name] = true
		if _, err := format.Source([]byte(c.source)); err != nil {
			t.Errorf("%s: invalid Go source: %v", c.name, err)
		}
	}
	if len(names) != 35 {
		t.Fatalf("got %d append cases", len(names))
	}
}

func TestErrorValues(t *testing.T) {
	names := map[string]bool{}
	for _, c := range errorValues() {
		if names[c.name] || len(c.roots) != 1 || c.roots[0] != "F" || !requiresRoot(c.name) {
			t.Errorf("%s: duplicate case or missing required root", c.name)
		}
		names[c.name] = true
		if _, err := format.Source([]byte(c.source)); err != nil {
			t.Errorf("%s: invalid Go source: %v", c.name, err)
		}
	}
	if len(names) != 66 {
		t.Fatalf("got %d error cases", len(names))
	}
}
