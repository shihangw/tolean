// Package fallback holds pure functions that the proved path once refused
// and the older string translation wrote. The proved path now names a
// parameter without a name `_`, as the interpreter binds it, and quotes a
// name that Lean reads as a keyword.
package fallback

// Ignore has a parameter without a name, which still takes an argument.
func Ignore(int) int { return 7 }

// IgnoreBoth has two parameters without a name.
func IgnoreBoth(int, bool) int { return 8 }

// partial is a Lean keyword, so the output must quote it.
func partial(x int) int { return x }

// Sum names its range element with a keyword.
func Sum(xs []int) int {
	t := 0
	for _, partial := range xs {
		t += partial
	}
	return t
}

// Count names its counter with a keyword.
func Count(n int) int {
	t := 0
	for at := 0; at < n; at++ {
		t += at
	}
	return t
}

// Caller calls them all.
func Caller() int {
	return Ignore(42) + IgnoreBoth(1, true) + partial(1) + Sum([]int{1, 2}) + Count(3)
}
