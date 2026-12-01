package p

func F(xs []int, d int) bool {
	b := false
	for _, i := range xs {
		b = i/d > 10
	}
	return b
}
