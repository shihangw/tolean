// Package index3 indexes slices of slices. Two levels of index have a
// certificate; three do not yet (#406), and the certificate leaves At3 out.
package index3

// At2 reads g[i][j].
func At2(g [][]int, i, j int) int { return g[i][j] }

// At3 reads g[i][j][k].
func At3(g [][][]int, i, j, k int) int { return g[i][j][k] }
