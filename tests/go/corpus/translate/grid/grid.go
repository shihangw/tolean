package grid

type Cell struct {
	Row int
	Col int
}

func At(g [][]int, i int, j int) int {
	return g[i][j]
}

func Width(g [][]int, i int) int {
	return len(g[i])
}

func Square(a int, b int) [][]int {
	return [][]int{[]int{a, b}, []int{b, a}}
}

func Mark(a int, i int, j int) [][]int {
	g := [][]int{[]int{0, 0}, []int{0, 0}}
	g[i] = []int{a, j}
	return g
}

func Corner(cells [][]Cell) Cell {
	return cells[0][0]
}

func Names(xs [][]string) ([][]string, int) {
	return xs, len(xs)
}
