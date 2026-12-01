// Package boolrange ranges over a slice of bool.
package boolrange

// Any reports whether some element is true.
func Any(xs []bool) bool {
	r := false
	for _, x := range xs {
		r = r || x
	}
	return r
}
