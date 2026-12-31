// Package keywords has names that Lean reads as keywords: of parameters,
// locals and a field. The output has to quote them.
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

func Total(reprove []int) int {
	throwError := 0
	for _, test_extern := range reprove {
		throwError += test_extern
	}
	return throwError
}
