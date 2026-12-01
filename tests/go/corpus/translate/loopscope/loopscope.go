// Package loopscope has loops whose certificates depend on the scope they
// run in, and on helpers that build structs.
package loopscope

// Point is built by Twice.
type Point struct {
	X int
}

// Pick declares a in both branches, with different types. The loop sees
// only the string.
func Pick(b bool, n int) int {
	s := 0
	if b {
		a := 1
		s = a
	} else {
		a := "x"
		for i := 0; i < n; i++ {
			s += len(a)
		}
	}
	return s
}

// Twice builds a struct and has no loop.
func Twice(x int) int {
	p := Point{X: x}
	return p.X * 2
}

// Sum calls Twice in its loop.
func Sum(xs []int) int {
	s := 0
	for _, x := range xs {
		s += Twice(x)
	}
	return s
}
