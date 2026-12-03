// Package index3 indexes slices of slices. Three levels of index have a
// certificate, through a parameter, a local or a loop element (#406). An index
// at a value that another index or a call gives does not yet, and the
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

// CalledLen reads a length two levels into the result of a call.
func CalledLen(i, j int) int {
	g := Source()
	return len(g[i][j])
}

// Source2 returns a slice of slices of slices with a second result.
func Source2() ([][][]int, int) { return [][][]int{}, 0 }

// Called2 indexes into the first result of a call.
func Called2(i, j, k int) int {
	g, _ := Source2()
	return g[i][j][k]
}

// Two indexes twice.
func Two(g []int, i int) int { return g[i] + g[i+1] }

// ViaHelper indexes at the result of a helper that indexes.
func ViaHelper(g []int, i int) int {
	j := Two(g, i)
	k := g[j]
	return g[k]
}

// BranchJoin indexes at a local that a branch assigns from an index.
func BranchJoin(g []int, i int, b bool) int {
	j := 0
	if b {
		j = g[i]
	}
	k := g[j]
	return g[k]
}

// LoopJoin indexes at a local that a loop assigns from an index.
func LoopJoin(g []int, i int) int {
	j := 0
	for n := 0; n < 2; n++ {
		j = g[i]
	}
	k := g[j]
	return g[k]
}

// WriteRead stores an element of g in a slice, reads it back and indexes
// g at it.
func WriteRead(g []int, i, n, m int) int {
	a := []int{0, 0}
	j := g[i]
	a[n] = j
	k := a[m]
	return g[k]
}

// Wrapped indexes into a literal that holds a row of g.
func Wrapped(g [][]int, i, j, k int) int {
	a := [][]int{g[i]}
	return a[j][k]
}

// Copied indexes through literals that hold elements of g.
func Copied(g []int, i, j, k int) int {
	a := []int{g[i]}
	b := []int{a[j]}
	return b[k]
}

// AtArg indexes at the argument of a helper that indexes.
func AtArg(g []int, i int) int { return Two(g, g[i]) }

// At2At reads g[i][k].
func At2At(g [][]int, i, k int) int { return g[i][k] }

// AtArg2 indexes, through a helper, at an element of a slice of slices.
func AtArg2(g [][]int, i, j, k int) int { return At2At(g, g[i][j], k) }

// ViaLocal passes an element of g to a helper that indexes, through a local.
func ViaLocal(g []int, i int) int {
	j := g[i]
	return Two(g, j)
}

// Read reads g[i].
func Read(g []int, i int) int { return g[i] }

// Read2 reads g[i], with a second result.
func Read2(g []int, i int) (int, bool) { return g[i], true }

// ViaRead passes the result of a helper that indexes to another.
func ViaRead(g []int, i int) int {
	j := Read(g, i)
	return Two(g, j)
}

// ViaRead2 does the same through the first of two results.
func ViaRead2(g []int, i int) int {
	j, _ := Read2(g, i)
	return Two(g, j)
}

// LenArg passes the length of a row to a helper that indexes.
func LenArg(g []int, rows [][]int, i int) int {
	n := len(rows[i])
	return Two(g, n)
}

// Box holds an int.
type Box struct {
	I int
}

// FieldArg passes a field that holds an element of g.
func FieldArg(g []int, i int) int {
	s := Box{I: g[i]}
	return Two(g, s.I)
}

// SliceArg passes a slice of g to a helper that indexes it.
func SliceArg(g [][]int, i, j, k int) int { return At2At(g[i:], j, k) }
