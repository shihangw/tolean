package results

type Pt struct {
	X int
	Y int
}

func Split(p Pt) (int, int) {
	return p.X, p.Y
}

func Both(a Pt, b Pt) ([]Pt, Pt) {
	return []Pt{a, b}, Pt{X: a.X + b.X, Y: a.Y + b.Y}
}

func Width(p Pt) int {
	lo, hi := Split(p)
	return hi - lo
}
