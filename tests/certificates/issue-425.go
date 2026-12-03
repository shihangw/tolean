package p

// Each function tries a rule that #406 and #425 relaxed, or one step past
// it. A function that the certificate admits must have a theorem that Lean
// accepts.

type Point struct{ X, Y int }

func (p Point) Add(q Point) Point { return Point{X: p.X + q.X, Y: p.Y + q.Y} }

// PickAt indexes at a field.
//
// Refused: a position read from a field is not one that the rule can read
// off the syntax.
func PickAt(p Point, g []int) int { return g[p.X] }

// At5 reads five levels of index.
func At5(g [][][][][]int, a, b, c, d, e int) int { return g[a][b][c][d][e] }

// At8 reads eight.
func At8(g [][][][][][][][]int, a, b, c, d, e, f, h, i int) int {
	return g[a][b][c][d][e][f][h][i]
}

// Local2 indexes a local that indexes a local that indexes.
//
// Refused: only a local that indexes a parameter or literal once counts as a
// slice.
func Local2(g [][][]int, i, j, k int) int {
	a := g[i]
	b := a[j]
	return b[k]
}

// ElemAt indexes at the element of a loop over a parameter.
func ElemAt(xs, ys []int) int {
	s := 0
	for _, x := range xs {
		s += ys[x]
	}
	return s
}

// ElemAt2 indexes at an index at the element.
//
// Refused: an index at another index chains the splits.
func ElemAt2(xs, ys []int) int {
	s := 0
	for _, x := range xs {
		s += ys[ys[x]]
	}
	return s
}

// WriteOnce reads after a write of a local literal.
func WriteOnce(i, j, k int) int {
	xs := []int{0, 1, 2}
	xs[i] = j
	return xs[k]
}

// WriteTwice writes what it reads after a write.
//
// Refused: after two writes, the read splits on both and the link proof
// exceeds the heartbeat limit.
func WriteTwice(i, j, k, l int) int {
	xs := []int{0, 1, 2}
	xs[i] = j
	xs[k] = xs[i]
	return xs[l]
}

// ScaleAt reads after writes in a loop.
func ScaleAt(k, j int) int {
	xs := []int{1, 2, 3}
	for i := 0; i < 3; i++ {
		xs[i] = xs[i] * k
	}
	return xs[j]
}

// Moved calls a method that indexes nothing with a struct literal.
func Moved(x, y int) int {
	p := Point{X: x, Y: y}
	q := p.Add(Point{X: 1, Y: -1})
	return q.X
}

// Picked passes a struct literal that holds an index to a function that
// indexes at it.
//
// Refused: the callee indexes at the field, so the two indexes chain.
func Picked(g []int, i int) int {
	return PickAt(Point{X: g[i], Y: 0}, g)
}

// Bytes3 reads a byte of a string two indexes deep.
func Bytes3(g [][]string, i, j, k int) int { return int(g[i][j][k]) }

// Bytes4 reads a byte of a string three indexes deep.
//
// Refused: four levels that end in a byte exceed the heartbeat limit.
func Bytes4(g [][][]string, i, j, k, l int) int { return int(g[i][j][k][l]) }

// Loop3 sums three levels of index in a counted loop.
func Loop3(g [][][]int, j, k int) int {
	s := 0
	for i := 0; i < 3; i++ {
		s += g[i][j][k]
	}
	return s
}

// Loop4 sums four levels of index in a counted loop.
//
// Refused: the loop step exceeds the heartbeat limit at four levels.
func Loop4(g [][][][]int, j, k, l int) int {
	s := 0
	for i := 0; i < 3; i++ {
		s += g[i][j][k][l]
	}
	return s
}

// Range4 sums four levels of index at the elements of a range loop.
//
// Refused: as Loop4.
func Range4(g [][][][]int, xs []int, j, k, l int) int {
	s := 0
	for _, i := range xs {
		s += g[i][j][k][l]
	}
	return s
}

// Nested reads two levels after a write to a slice of slices.
//
// Refused: the read splits on the write at each level and the link proof
// exceeds the heartbeat limit.
func Nested(a, b, i, j, k int) int {
	xs := [][]int{[]int{a}, []int{a}}
	xs[i] = []int{b}
	return xs[j][k]
}

// Nested3 reads three levels after a write.
//
// Refused: as Nested.
func Nested3(a, b, i, j, k, l int) int {
	xs := [][][]int{[][]int{[]int{a}}, [][]int{[]int{a}}}
	xs[i] = [][]int{[]int{b}}
	return xs[j][k][l]
}

// The cases below come from tests/go/enumerate.

// Deep3 reads three levels of index.
func Deep3(g [][][]int, i, j, k int) int { return g[i][j][k] }

// Deep3Loop calls Deep3 in a counted loop.
//
// Refused: the loop step unfolds the link of Deep3, and three levels of
// index in a loop body exceed the heartbeat limit.
func Deep3Loop(g [][][]int, j, k int) int {
	s := 0
	for i := 0; i < 2; i++ {
		x := Deep3(g, i, j, k)
		s += x
	}
	return s
}

// Deep2 reads two levels of index.
func Deep2(g [][]int, i, j int) int { return g[i][j] }

// Deep2Range calls Deep2 in a range loop.
func Deep2Range(g [][]int, xs []int, j int) int {
	s := 0
	for _, i := range xs {
		x := Deep2(g, i, j)
		s += x
	}
	return s
}

// StrWrite reads a byte of a string after a write to the slice of strings.
//
// Refused: the read splits on the write at each level, as in Nested.
func StrWrite(i, j, k int) int {
	xs := []string{"a", "b"}
	xs[i] = "abc"
	return int(xs[j][k])
}

// Lit2 reads two levels of a local list literal.
//
// Refused: outside a loop, the proof splits on more bounds than go_bools
// takes.
func Lit2(i, j int) int {
	g := [][]int{[]int{1, 1}, []int{1, 1}}
	return g[i][j]
}

// Lit2Loop reads two levels of a local list literal in a loop.
func Lit2Loop(j int) int {
	g := [][]int{[]int{1, 1}, []int{1, 1}}
	s := 0
	for i := 0; i < 2; i++ {
		s += g[i][j]
	}
	return s
}

// Sum adds the fields of a point.
func (p Point) Sum() int { return p.X + p.Y }

// Pt2 reads a field of two levels of index of a slice of structs.
func Pt2(g [][]Point, i, j int) int {
	return g[i][j].X
}

// Pt3 reads a field of three levels of index of a slice of structs.
//
// Refused: the proof unfolds the struct again at each level and exceeds
// the heartbeat limit.
func Pt3(g [][][]Point, i, j, k int) int {
	return g[i][j][k].X
}

// Pt2Loop reads a field of two levels of a slice of structs in a loop.
//
// Refused: in a loop body, one level of a slice of structs is the limit.
func Pt2Loop(g [][]Point, j int) int {
	s := 0
	for i := 0; i < 2; i++ {
		s += g[i][j].X
	}
	return s
}

// Pt1Meth calls a method on one level of index of a slice of structs.
func Pt1Meth(g []Point, i int) int {
	return g[i].Sum()
}

// Pt2Meth calls a method on two levels of index of a slice of structs.
//
// Refused: as the receiver of a method, one level is the limit.
func Pt2Meth(g [][]Point, i, j int) int {
	return g[i][j].Sum()
}

// Bool2 branches on two levels of index of a slice of bools.
func Bool2(g [][]bool, i, j int) int {
	if g[i][j] {
		return 1
	}
	return 0
}

// Bool3 branches on three levels of index of a slice of bools.
//
// Refused: the proof splits on the bool at each level and exceeds the
// heartbeat limit.
func Bool3(g [][][]bool, i, j, k int) int {
	if g[i][j][k] {
		return 1
	}
	return 0
}

// Bool2Loop branches on two levels of a slice of bools in a loop. Nothing
// outside the loop indexes, so the link proof is the plain one from before
// #425, which Lean accepts.
func Bool2Loop(g [][]bool, j int) int {
	s := 0
	for i := 0; i < 2; i++ {
		if g[i][j] {
			s++
		}
	}
	return s
}

// LitBool branches on an index of a local list literal of bools.
//
// Refused: go_bools takes no branch on such a read outside a loop.
func LitBool(i int) int {
	g := []bool{true, false}
	if g[i] {
		return 1
	}
	return 0
}
