package p

// Reads by index that --certify admitted and Lean rejected (#625).

// ConditionalReads has five conditional reads in a row. The unused literal
// b is part of the reproduction.
func ConditionalReads(j, v int) int {
	a := []int{v, 0, v + 1}
	b := []int{v, 1, v + 1}
	s := 0
	if v > 0 {
		s += a[j]
	}
	if v > 1 {
		s += a[j]
	}
	if v > 2 {
		s += a[j]
	}
	if v > 3 {
		s += a[j]
	}
	if v > 4 {
		s += a[j]
	}
	return s
}

// BranchThenLoop reads in both branches of an if, before a loop that reads in
// its condition.
func BranchThenLoop(xs []int, j int) int {
	s := 0
	if j > 0 {
		s = xs[j]
	} else {
		s = xs[0]
	}
	for k := 0; k < 2; k++ {
		if xs[k] > 0 {
			s = s + 1
		}
	}
	return s
}

type Point struct{ X, Y int }

// StructReads has six conditional reads of a field of a slice of structs.
func StructReads(a []Point, j, v int) int {
	s := 0
	if v > 0 {
		s += a[j].X
	}
	if v > 1 {
		s += a[j].X
	}
	if v > 2 {
		s += a[j].X
	}
	if v > 3 {
		s += a[j].X
	}
	if v > 4 {
		s += a[j].X
	}
	if v > 5 {
		s += a[j].X
	}
	return s
}
