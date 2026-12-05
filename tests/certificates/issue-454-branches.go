package p

// Three distinct indexed branches are just below the admission boundary.
func ThreeFlags(a, b, c []bool) int {
	s := 0
	for i := 0; i < 2; i++ {
		if a[i] {
			s += 1
		}
		if b[i] {
			s += 2
		}
		if c[i] {
			s += 4
		}
	}
	return s
}

// Refused: four distinct indexed Boolean state branches exceed the
// symbolic loop-step proof budget, regardless of the iteration count.
func FourFlags(a, b, c, d []bool) int {
	s := 0
	for i := 0; i < 2; i++ {
		if a[i] {
			s += 1
		}
		if b[i] {
			s += 2
		}
		if c[i] {
			s += 4
		}
		if d[i] {
			s += 8
		}
	}
	return s
}
