package p

func Sum(b bool) int {
	s := 0
	if b {
		a := 1
		s = a
	} else {
		a := "x"
		for i := 0; i < 2; i++ {
			s += len(a)
		}
	}
	return s
}
