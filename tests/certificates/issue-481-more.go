package p

// Bodies outside the four shapes that #481 measured. Each has a number of paths
// that no proof can visit one at a time.

func NoLoop(a0, a1, a2, a3, a4, a5, a6, a7 bool) (int, int) {
	s, t := 0, 0
	if a0 { s += 1; t -= 1 } else { t += 2 }
	if a1 { s += 2; t -= 1 } else { t += 3 }
	if a2 { s += 3; t -= 1 } else { t += 4 }
	if a3 { s += 4; t -= 1 } else { t += 5 }
	if a4 { s += 5; t -= 1 } else { t += 6 }
	if a5 { s += 6; t -= 1 } else { t += 7 }
	if a6 { s += 7; t -= 1 } else { t += 8 }
	if a7 { s += 8; t -= 1 } else { t += 9 }
	return s, t
}

func NoPanic(a0, a1, a2, a3, a4, a5, a6, a7 bool) int {
	s, t := 0, 0
	for i := 0; i < 2; i++ {
		if a0 { s += 1; t += 2 } else { t -= i }
		if a1 { s += 1; t += 2 } else { t -= i }
		if a2 { s += 1; t += 2 } else { t -= i }
		if a3 { s += 1; t += 2 } else { t -= i }
		if a4 { s += 1; t += 2 } else { t -= i }
		if a5 { s += 1; t += 2 } else { t -= i }
		if a6 { s += 1; t += 2 } else { t -= i }
		if a7 { s += 1; t += 2 } else { t -= i }
	}
	for i := 0; i < 3; i++ {
		if a0 { s += t } else { t -= i }
		if a1 { s += t } else { t -= i }
		if a2 { s += t } else { t -= i }
		if a3 { s += t } else { t -= i }
		if a4 { s += t } else { t -= i }
		if a5 { s += t } else { t -= i }
		if a6 { s += t } else { t -= i }
		if a7 { s += t } else { t -= i }
	}
	return s - t
}

func Nested(a0, a1, a2, a3, a4, a5, a6, a7 []bool) int {
	s, t := 0, 0
	for i := 0; i < 2; i++ {
		if a0[i] { s += 1; t += 2 } else { if a0[i+1] { s -= 1 } }
		if a1[i] { s += 1; t += 2 } else { if a1[i+1] { s -= 1 } }
		if a2[i] { s += 1; t += 2 } else { if a2[i+1] { s -= 1 } }
		if a3[i] { s += 1; t += 2 } else { if a3[i+1] { s -= 1 } }
		if a4[i] { s += 1; t += 2 } else { if a4[i+1] { s -= 1 } }
		if a5[i] { s += 1; t += 2 } else { if a5[i+1] { s -= 1 } }
		if a6[i] { s += 1; t += 2 } else { if a6[i+1] { s -= 1 } }
		if a7[i] { s += 1; t += 2 } else { if a7[i+1] { s -= 1 } }
	}
	return s * t
}

func Break(a0, a1, a2, a3, a4, a5, a6, a7 []bool) int {
	s, t := 0, 0
	for i := 0; i < 2; i++ {
		if a0[i] { s += 1; t += 2 } else { t -= i }
		if a1[i] { s += 1; t += 2 } else { t -= i }
		if a2[i] { s += 1; t += 2 } else { t -= i }
		if a3[i] { s += 1; t += 2 } else { t -= i }
		if a4[i] { s += 1; t += 2 } else { t -= i }
		if a5[i] { s += 1; t += 2 } else { t -= i }
		if a6[i] { s += 1; t += 2 } else { t -= i }
		if a7[i] { s += 1; t += 2 } else { t -= i }
		if s > 5 { break }
	}
	return s - t
}

func Return(a0, a1, a2, a3, a4, a5, a6, a7 bool) int {
	s, t := 0, 0
	if a0 { s += 1; t += 2 } else { t -= 0 }
	if s > 5 { return t }
	if a1 { s += 1; t += 2 } else { t -= 1 }
	if s > 6 { return t }
	if a2 { s += 1; t += 2 } else { t -= 2 }
	if s > 7 { return t }
	if a3 { s += 1; t += 2 } else { t -= 3 }
	if s > 8 { return t }
	if a4 { s += 1; t += 2 } else { t -= 4 }
	if s > 9 { return t }
	if a5 { s += 1; t += 2 } else { t -= 5 }
	if s > 10 { return t }
	if a6 { s += 1; t += 2 } else { t -= 6 }
	if s > 11 { return t }
	if a7 { s += 1; t += 2 } else { t -= 7 }
	if s > 12 { return t }
	return s - t
}

func dec(x int) int {
	if x > 3 { return x - 1 }
	return x
}

func swap(x, y int) (int, int) { return y, x }

func Call(a0, a1, a2, a3, a4, a5, a6, a7 bool) int {
	s, t := 1, 0
	if a0 { s = dec(s); t += 2 } else { s, t = swap(s, t) }
	if a1 { s = dec(s); t += 2 } else { s, t = swap(s, t) }
	if a2 { s = dec(s); t += 2 } else { s, t = swap(s, t) }
	if a3 { s = dec(s); t += 2 } else { s, t = swap(s, t) }
	if a4 { s = dec(s); t += 2 } else { s, t = swap(s, t) }
	if a5 { s = dec(s); t += 2 } else { s, t = swap(s, t) }
	if a6 { s = dec(s); t += 2 } else { s, t = swap(s, t) }
	if a7 { s = dec(s); t += 2 } else { s, t = swap(s, t) }
	return s - t
}

func ElseIf(a0, a1, a2, a3, a4, a5, a6, a7 bool, x int) int {
	s, t := 0, x
	if a0 && s < 0 { s += 1 } else if t > 0 { t -= 3 } else { s, t = t, s }
	if a1 && s < 1 { s += 1 } else if t > 1 { t -= 3 } else { s, t = t, s }
	if a2 && s < 2 { s += 1 } else if t > 2 { t -= 3 } else { s, t = t, s }
	if a3 && s < 3 { s += 1 } else if t > 3 { t -= 3 } else { s, t = t, s }
	if a4 && s < 4 { s += 1 } else if t > 4 { t -= 3 } else { s, t = t, s }
	return s - t
}

func Range(xs []int) (int, bool, string) {
	s, t, u := 0, false, ""
	for _, x := range xs {
		if x > 0 { s += 0; t = !t } else { u += "a" }
		if x > 1 { s += 1; t = !t } else { u += "a" }
		if x > 2 { s += 2; t = !t } else { u += "a" }
		if x > 3 { s += 3; t = !t } else { u += "a" }
		if x > 4 { s += 4; t = !t } else { u += "a" }
	}
	return s, t, u
}
