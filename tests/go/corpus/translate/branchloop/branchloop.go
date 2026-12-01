// Package branchloop has a loop with constant bounds inside a branch, whose
// certificate made simp loop (#416).
package branchloop

// Sum declares a in both branches, with different types.
func Sum(b bool) int {
	s := 0
	if b {
		a := 1
		s = a
	} else {
		a := "x"
		for i := 0; i < 2; i++ {
			s += len(a)
		}
	}
	return s
}
