package p

// At3 reads three levels of index (#406).
func At3(g [][][]int, i, j, k int) int { return g[i][j][k] }

// Row reads through a local that indexes once.
func Row(g [][][]int, i, j, k int) int {
	a := g[i]
	return a[j][k]
}

// Mark writes an element of a local literal (#425).
func Mark(i, x int) []int {
	g := []int{0, 0}
	g[i] = x
	return g
}

// At4 reads four levels of index.
func At4(g [][][][]int, i, j, k, l int) int { return g[i][j][k][l] }
