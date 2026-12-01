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

// Total is a named type over a named type over int.
type Total Count

// Tally has fields of named types.
type Tally struct {
	N Count
	T Total
}

// Same compares two struct parameters.
func Same(a, b Pair) bool { return a == b }

// SameTally compares two structs whose field has a named type.
func SameTally(a, b Tally) bool { return a == b }
