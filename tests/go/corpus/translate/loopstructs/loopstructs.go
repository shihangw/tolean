// Package loopstructs has loops whose locals or elements are structs.
package loopstructs

// Acc is a running total and count.
type Acc struct {
	Sum   int
	Count int
}

// Point is a point in the plane.
type Point struct {
	X int
	Y int
}

// Tally adds up xs and counts them, in a struct local.
func Tally(xs []int) Acc {
	a := Acc{}
	for _, x := range xs {
		a = Acc{a.Sum + x, a.Count + 1}
	}
	return a
}

// Spread adds x - y over the points.
func Spread(ps []Point) int {
	t := 0
	for _, p := range ps {
		t += p.X - p.Y
	}
	return t
}

// Furthest is the point with the largest x, starting from the origin.
func Furthest(ps []Point) Point {
	best := Point{}
	for _, p := range ps {
		if p.X > best.X {
			best = p
		}
	}
	return best
}
