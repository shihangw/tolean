package rangeexprs

// Tail ranges over a slice of a local and over a literal. The bound of
// xs[k:] panics before the loop when k is out of range.
func Tail(a int, k int) int {
	xs := []int{a, 2, 3, 4}
	total := 0
	for _, x := range xs[k:] {
		total += x
	}
	for _, w := range []string{"go", "lean"} {
		total += len(w)
	}
	return total
}
