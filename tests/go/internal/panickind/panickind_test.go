package panickind

import "testing"

func fails(f func()) (msg string) {
	defer func() { msg = recover().(error).Error() }()
	f()
	return ""
}

// TestOf takes the texts from the running Go, so a release that changes one
// fails here.
func TestOf(t *testing.T) {
	xs, zero, neg := []int{1}, 0, -1
	var p *int
	var m map[int]int
	for want, f := range map[string]func(){
		"indexOutOfRange": func() { _ = xs[zero+1] },
		"sliceOutOfRange": func() { _ = xs[zero+2:] },
		"makeSliceSize":   func() { _ = make([]int, neg) },
		"nilDereference":  func() { *p = 1 },
		"nilMapWrite":     func() { m[1] = 1 },
		"divideByZero":    func() { zero = 1 / zero },
		"negativeShift":   func() { zero = 1 << neg },
	} {
		msg := fails(f)
		if got, err := Of(msg); err != nil || got != want {
			t.Errorf("Of(%q) = %q, %v; want %q", msg, got, err, want)
		}
	}
}

func TestOfUnknown(t *testing.T) {
	if kind, err := Of("runtime error: hash of unhashable type []int"); err == nil {
		t.Errorf("an unknown panic has the kind %q", kind)
	}
}
