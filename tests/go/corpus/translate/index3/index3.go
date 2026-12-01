// Package index3 indexes slices of slices. Two levels of index have a
// certificate. Three levels, and an index inside an index, do not yet
// (#406), however a local, a loop element or a call carries a level, and the
// certificate leaves those functions out.
package index3

// At2 reads g[i][j].
func At2(g [][]int, i, j int) int { return g[i][j] }

// At3 reads g[i][j][k].
func At3(g [][][]int, i, j, k int) int { return g[i][j][k] }

// Alias reads the same element through a local.
func Alias(g [][][]int, i, j, k int) int {
	a := g[i]
	return a[j][k]
}

// Elem reads it through a loop element.
func Elem(g [][][]int, j, k int) int {
	s := 0
	for _, a := range g {
		s += a[j][k]
	}
	return s
}

// Len reads the length of g[i][j].
func Len(g [][][]int, i, j int) int { return len(g[i][j]) }

// Bytes reads a byte of a string of a slice of slices.
func Bytes(g [][]string, i, j, k int) int { return int(g[i][j][k]) }

// Nested indexes with indexes.
func Nested(g []int, i int) int { return g[g[g[i]]] }

// Target assigns at an index that an index gives.
func Target(g [][]int, i, j int) int {
	a := []int{0, 0}
	a[g[i][j]] = 1
	return a[0]
}

// Source returns a slice of slices of slices.
func Source() [][][]int { return [][][]int{} }

// Called indexes three levels into the result of a call.
func Called(i, j, k int) int {
	g := Source()
	return g[i][j][k]
}

// Chain indexes three times in a row through locals.
func Chain(g []int, i int) int {
	j := g[i]
	k := g[j]
	return g[k]
}
