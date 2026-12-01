// Package counter keeps a running count in a package-level variable.
package counter

var count int

// Bump adds n to the count and returns the new count.
func Bump(n int) int {
	count = count + n
	return count
}

// Twice bumps the count by n two times.
func Twice(n int) int {
	Bump(n)
	return Bump(n)
}

// Reset sets the count to zero.
func Reset() {
	count = 0
}

// Current reads the count.
func Current() int {
	return count
}

// Restart resets the count, then bumps it by n.
func Restart(n int) int {
	Reset()
	return Bump(n)
}
