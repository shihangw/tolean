package calc

// Clamp keeps x between lo and hi.
func Clamp(x int, lo int, hi int) int {
	if x < lo {
		return lo
	}
	if x > hi {
		return hi
	}
	return x
}

// Share divides total among n, and panics when n is zero.
func Share(total int, n int) int {
	return Clamp(total/n, 0, total)
}

// Label names the sign of x.
func Label(x int) string {
	if x < 0 {
		return "negative"
	}
	return "other"
}

// Sum adds the numbers from 0 to n-1. Its loop has no theorem yet.
func Sum(n int) int {
	s := 0
	for i := 0; i < n; i++ {
		s += i
	}
	return s
}
