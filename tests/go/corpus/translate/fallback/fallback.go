// Package fallback holds pure functions that the proved path once refused
// and the older string translation wrote. The proved path now names a
// parameter without a name `_`, as the interpreter binds it, and quotes a
// name that Lean reads as a keyword.
package fallback

// Ignore has a parameter without a name, which still takes an argument.
func Ignore(int) int { return 7 }

// partial is a Lean keyword, so the output must quote it.
func partial(x int) int { return x }

// Caller calls both.
func Caller() int { return Ignore(42) + partial(1) }
