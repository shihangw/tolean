package p

// Review #480: the complete state tuple must be joined before continuing.
func F(a0, a1, a2 []bool) int {
	s := 0
	t := 1
	for i := 0; i < 2; i++ {
		if a0[i] { s += 1; t -= 2 } else { s -= 3; t += 2 }
		if a1[i] { s += 2; t -= 2 } else { s -= 3; t += 3 }
		if a2[i] { s += 3; t -= 2 } else { s -= 3; t += 4 }
	}
	return s + t
}
