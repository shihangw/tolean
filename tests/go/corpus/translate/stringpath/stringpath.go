// Package stringpath holds a function that the proved path refuses, so that
// the older string translation writes it. A slice expression `xs[a:b]` needs
// the capacity in the slice value first.
package stringpath

// Tail drops the first element, and panics on an empty slice.
func Tail(xs []int) []int { return xs[1:] }

// Caller calls it the way that translation declares it.
func Caller(xs []int) int { return len(Tail(xs)) }
