package p

func Any(xs []bool) bool {
	b := false
	for _, x := range xs {
		b = b || x
	}
	return b
}
