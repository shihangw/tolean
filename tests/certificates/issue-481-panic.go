package p

// Review #480: join the conditional Except result before the next statement.
func F(a0, a1, a2, a3, a4, a5, a6 []bool, z int) int {
	s := 0
	for i := 0; i < 2; i++ {
		if a0[i] { s += 1 } else { s += 1/z }
		if a1[i] { s += 2 } else { s += 1/z }
		if a2[i] { s += 3 } else { s += 1/z }
		if a3[i] { s += 4 } else { s += 1/z }
		if a4[i] { s += 5 } else { s += 1/z }
		if a5[i] { s += 6 } else { s += 1/z }
		if a6[i] { s += 7 } else { s += 1/z }
	}
	return s
}
