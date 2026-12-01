// Package branchloop has a loop with constant bounds inside a branch. Its
// certificate fails (#416), so the certificate leaves Sum out, and the check
// requires that there is no function to certify.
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
