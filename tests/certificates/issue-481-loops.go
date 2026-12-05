package p

// Review #480: both loop lemmas compile, but the function link must compose them.
func F(a0, a1, a2, a3, a4, a5 []bool) int {
	s := 0
	for i := 0; i < 2; i++ {
		if a0[i] { s += 1 }
		if a1[i] { s += 2 }
		if a2[i] { s += 3 }
		if a3[i] { s += 4 }
		if a4[i] { s += 5 }
		if a5[i] { s += 6 }
	}
	for j := 0; j < 2; j++ {
		if a0[j] { s += 1 }
		if a1[j] { s += 2 }
		if a2[j] { s += 3 }
		if a3[j] { s += 4 }
		if a4[j] { s += 5 }
		if a5[j] { s += 6 }
	}
	return s
}
