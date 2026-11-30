package loopexits

// Pick adds the elements of xs at the indices in is, and panics on an index
// out of range.
func Pick(xs []int, is []int) int {
	total := 0
	for _, i := range is {
		total += xs[i]
	}
	return total
}

// Quotients adds x / d for each x, and panics when d is zero.
func Quotients(xs []int, d int) int {
	total := 0
	for _, x := range xs {
		total += x / d
	}
	return total
}

// FirstBig is the first element above 10, or 0.
func FirstBig(xs []int) int {
	best := 0
	for _, x := range xs {
		if x > 10 {
			best = x
			break
		}
	}
	return best
}

// PickUntil adds the elements of xs at the indices in is, up to the first
// negative index.
func PickUntil(xs []int, is []int) int {
	total := 0
	for _, i := range is {
		if i < 0 {
			break
		}
		total += xs[i]
	}
	return total
}

// Shares divides each count below n by d, and stops after 100 steps.
func Shares(n int, d int) (int, int) {
	s := 0
	c := 0
	for i := 0; i < n; i++ {
		if i > 100 {
			break
		}
		s += i / d
		c++
	}
	return s, c
}

// Sum adds the elements of xs.
func Sum(xs []int) int {
	total := 0
	for _, x := range xs {
		total += x
	}
	return total
}

// SumRows adds the sums of the rows, each through Sum and its loop.
func SumRows(rows [][]int) int {
	total := 0
	for _, r := range rows {
		total += Sum(r)
	}
	return total
}
