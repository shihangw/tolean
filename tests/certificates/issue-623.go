package p

// A loop whose body has nine or ten branches, where each arm calls a helper
// that can panic (#623). Lean ran out of heartbeats on the loop step.

func H(x, z int) int { return x / z }

func Arms9(a0 []bool, a1 []bool, a2 []bool, a3 []bool, a4 []bool, a5 []bool, a6 []bool, a7 []bool, a8 []bool, z int) int {
	s := 0
	for i := 0; i < 2; i++ {
		if a0[i] {
			v0 := H(i, z)
			s += v0
		} else {
			s -= 1
		}
		if a1[i] {
			v1 := H(i, z)
			s += v1
		} else {
			s -= 1
		}
		if a2[i] {
			v2 := H(i, z)
			s += v2
		} else {
			s -= 1
		}
		if a3[i] {
			v3 := H(i, z)
			s += v3
		} else {
			s -= 1
		}
		if a4[i] {
			v4 := H(i, z)
			s += v4
		} else {
			s -= 1
		}
		if a5[i] {
			v5 := H(i, z)
			s += v5
		} else {
			s -= 1
		}
		if a6[i] {
			v6 := H(i, z)
			s += v6
		} else {
			s -= 1
		}
		if a7[i] {
			v7 := H(i, z)
			s += v7
		} else {
			s -= 1
		}
		if a8[i] {
			v8 := H(i, z)
			s += v8
		} else {
			s -= 1
		}
	}
	return s
}

func Arms10(a0 []bool, a1 []bool, a2 []bool, a3 []bool, a4 []bool, a5 []bool, a6 []bool, a7 []bool, a8 []bool, a9 []bool, z int) int {
	s := 0
	for i := 0; i < 2; i++ {
		if a0[i] {
			v0 := H(i, z)
			s += v0
		} else {
			s -= 1
		}
		if a1[i] {
			v1 := H(i, z)
			s += v1
		} else {
			s -= 1
		}
		if a2[i] {
			v2 := H(i, z)
			s += v2
		} else {
			s -= 1
		}
		if a3[i] {
			v3 := H(i, z)
			s += v3
		} else {
			s -= 1
		}
		if a4[i] {
			v4 := H(i, z)
			s += v4
		} else {
			s -= 1
		}
		if a5[i] {
			v5 := H(i, z)
			s += v5
		} else {
			s -= 1
		}
		if a6[i] {
			v6 := H(i, z)
			s += v6
		} else {
			s -= 1
		}
		if a7[i] {
			v7 := H(i, z)
			s += v7
		} else {
			s -= 1
		}
		if a8[i] {
			v8 := H(i, z)
			s += v8
		} else {
			s -= 1
		}
		if a9[i] {
			v9 := H(i, z)
			s += v9
		} else {
			s -= 1
		}
	}
	return s
}
