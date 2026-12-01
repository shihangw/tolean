// Package structeq compares struct parameters, and a struct whose field has
// a named type over int.
package structeq

// Pair has fields of basic types.
type Pair struct {
	X int
	Y bool
}

// Count is a named type over int.
type Count int

// Tally has a field of a named type.
type Tally struct {
	N Count
}

// Same compares two struct parameters.
func Same(a, b Pair) bool { return a == b }

// SameTally compares two structs whose field has a named type.
func SameTally(a, b Tally) bool { return a == b }
