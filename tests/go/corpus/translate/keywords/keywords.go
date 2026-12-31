// Package keywords has names that Lean reads as keywords, on both paths of the
// translator. The output has to quote them.
package keywords

type Pause struct {
	until int
}

func Add(repeat int, matches int) int {
	exists := repeat + matches
	return exists
}

func End(p Pause) int {
	return p.until
}
