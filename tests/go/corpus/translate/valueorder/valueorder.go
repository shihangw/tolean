// Package valueorder computes strings after an index. gc keeps the order of
// the values in a return, an assignment and a literal, so the output does too.
package valueorder

type Pair struct {
	N int
	S string
}

func Return(ys []int, ss []string, i int, j int) (int, string) {
	return ys[i], "a" + ss[j]
}

func Assign(ys []int, ss []string, i int, j int) int {
	a, b := ys[i], !(ss[j] < "b")
	if b {
		return a
	}
	return 0
}

func Literal(ys []int, ss []string, i int, j int) Pair {
	return Pair{N: ys[i], S: ss[j] + "a"}
}
