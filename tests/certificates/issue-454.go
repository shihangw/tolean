package p

// These functions used to receive certificates that Lean rejected. Every
// function in this file must receive a certificate that Lean accepts.

type Point struct{ X, Y int }

func IndexedStructEqual(xs []Point, i int, p Point) bool { return xs[i] == p }

func Deep2(g [][]int, i, j int) int { return g[i][j] }

func Lit1(i int) int {
	g := []int{1, 2}
	return g[i]
}

func Lit2(i, j int) int {
	g := [][]int{[]int{1, 1}, []int{1, 1}}
	return g[i][j]
}

func Lit2Loop(j int) int {
	g := [][]int{[]int{1, 1}, []int{1, 1}}
	s := 0
	for i := 0; i < 2; i++ {
		s += g[i][j]
	}
	return s
}

func LitBool(i int) int {
	g := []bool{true, false}
	if g[i] {
		return 1
	}
	return 0
}

func Bool2(g [][]bool, i, j int) int {
	if g[i][j] {
		return 1
	}
	return 0
}

func Pt2(g [][]Point, i, j int) int { return g[i][j].X }

func Pt2Loop(g [][]Point, j int) int {
	s := 0
	for i := 0; i < 2; i++ {
		s += g[i][j].X
	}
	return s
}

func BranchBoolInt2(g [][]int, f []bool, a, b int) int {
	if f[a] {
		return g[a][b]
	}
	return 0
}

func HiddenBool(g [][]int, flags []bool, a, b int) int {
	x := Deep2(g, a, b)
	s := 0
	for i := 0; i < 2; i++ {
		if flags[i] {
			s++
		}
	}
	return s + x
}

func MixedBool(g [][]int, flags []bool, a, b int) int {
	x := g[a][b]
	s := 0
	for i := 0; i < 2; i++ {
		if flags[i] {
			s++
		}
	}
	return s + x
}

func MixedStruct(g [][]int, ps []Point, a int) int {
	s := 0
	for i := 0; i < 2; i++ {
		s += ps[i].X + g[i][a]
	}
	return s
}

func TwoBoolLoop(f, h [][]bool, j, k int) int {
	s := 0
	for i := 0; i < 2; i++ {
		if f[i][j] {
			if h[i][k] {
				s++
			}
		}
	}
	return s
}

func EmptyBool(i int) int {
	g := []bool{}
	if g[i] {
		return 1
	}
	return 0
}

func EmptyRows(i, j int) int {
	g := [][]bool{[]bool{}, []bool{}}
	if g[i][j] {
		return 1
	}
	return 0
}

func MixedEmptyRows(i, j int) int {
	g := [][]bool{[]bool{}, []bool{true}}
	if g[i][j] {
		return 1
	}
	return 0
}

func TrailingEmptyRows(i, j int) int {
	g := [][]bool{[]bool{true}, []bool{}}
	if g[i][j] {
		return 1
	}
	return 0
}
