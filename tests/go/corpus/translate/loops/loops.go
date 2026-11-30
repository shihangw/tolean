package loops

// Sum adds the elements of a slice.
func Sum(xs []int) int {
	total := 0
	for _, x := range xs {
		total += x
	}
	return total
}

// Scaled adds k times each number below n, and counts them.
func Scaled(n int, k int) (int, int) {
	sum := 0
	count := 0
	for i := 0; i < n; i++ {
		sum += i * k
		count++
	}
	return sum, count
}

// Longest is the longest word, the first of those that are as long.
func Longest(words []string) string {
	best := ""
	for _, w := range words {
		if len(w) > len(best) {
			best = w
		}
	}
	return best
}

// AnyAbove says whether some element is above the limit.
func AnyAbove(xs []int, limit int) bool {
	found := false
	for _, x := range xs {
		found = found || x > limit
	}
	return found
}

// Squares lists the squares of the numbers below n.
func Squares(n int) []int {
	out := []int{}
	for i := 0; i < n; i++ {
		out = append(out, i*i)
	}
	return out
}

// Fixed adds the numbers of a slice literal, after a loop of three steps.
func Fixed(a int) int {
	ws := []int{a, 2, 3}
	total := 0
	for _, w := range ws {
		total += w
	}
	for i := 0; i < 3; i++ {
		total += i
	}
	return total
}

// Twice calls a function with a loop.
func Twice(xs []int) int {
	return Sum(xs) * 2
}
