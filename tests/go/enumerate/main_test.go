package main

import (
	"errors"
	"go/format"
	"strings"
	"testing"
)

func TestScalingFamilies(t *testing.T) {
	cases := scaling()
	if len(cases) != 80 || len(trackedScalingFailures) != 37 {
		t.Fatalf("got %d scaling cases, %d tracked failures", len(cases), len(trackedScalingFailures))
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
	for name := range trackedScalingFailures {
		if !names[name] {
			t.Errorf("stale tracked failure: %s", name)
		}
	}
	required := 0
	for _, c := range all() {
		if requiresRoot(c.name) {
			required++
		}
	}
	if len(all()) != 1568 || required != 314 {
		t.Fatalf("got %d total cases and %d required roots", len(all()), required)
	}
}

func TestTrackedFailureSignature(t *testing.T) {
	heartbeat := "maximum number of heartbeats (200000)"
	for _, test := range []struct {
		name string
		err  error
		want bool
	}{
		{"certificate heartbeat", errors.New("Lean rejected /tmp/ReproCert.lean: exit status 1\n" + heartbeat), true},
		{"translation heartbeat", errors.New("Lean rejected /tmp/Repro.lean: exit status 1\n" + heartbeat), false},
		{"recursion", errors.New("Lean rejected /tmp/ReproCert.lean: exit status 1\nmaximum recursion depth"), false},
		{"other proof error", errors.New("Lean rejected /tmp/ReproCert.lean: exit status 1\nunsolved goals"), false},
		{"different budget", errors.New("Lean rejected /tmp/ReproCert.lean: exit status 1\nmaximum number of heartbeats (200001)"), false},
		{"process failure", errors.New("Lean rejected /tmp/ReproCert.lean: signal: killed\n" + heartbeat), false},
		{"success", nil, false},
	} {
		t.Run(test.name, func(t *testing.T) {
			if got := isCertificateHeartbeat(test.err); got != test.want {
				t.Fatalf("got %t, want %t", got, test.want)
			}
		})
	}
}
