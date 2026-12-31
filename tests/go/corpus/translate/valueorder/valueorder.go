// Package valueorder has two values that can panic in a return, an assignment
// and a literal. All the panics are indexes out of range, so every order of
// the values gives the same result.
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
