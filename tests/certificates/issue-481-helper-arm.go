package p

func H(x, z int) int { return x/z }

// Review #480: a helper call inside an arm must not copy the continuation.
func F(a0, a1, a2, a3, a4, a5 []bool, z int) int {
	s := 0
	for i := 0; i < 2; i++ {
		if a0[i] { v0 := H(i,z); s += v0 } else { s -= 1 }
		if a1[i] { v1 := H(i,z); s += v1 } else { s -= 1 }
		if a2[i] { v2 := H(i,z); s += v2 } else { s -= 1 }
		if a3[i] { v3 := H(i,z); s += v3 } else { s -= 1 }
		if a4[i] { v4 := H(i,z); s += v4 } else { s -= 1 }
		if a5[i] { v5 := H(i,z); s += v5 } else { s -= 1 }
	}
	return s
}
