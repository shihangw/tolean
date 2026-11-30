package methods

type Point struct {
	X int
	Y int
}

func (p Point) Manhattan() int {
	dx := p.X
	if dx < 0 {
		dx = -dx
	}
	dy := p.Y
	if dy < 0 {
		dy = -dy
	}
	return dx + dy
}

func (p Point) Add(q Point) Point {
	return Point{p.X + q.X, p.Y + q.Y}
}

func Distance(x int, y int) int {
	p := Point{x, y}
	return p.Add(Point{1, -1}).Manhattan()
}
