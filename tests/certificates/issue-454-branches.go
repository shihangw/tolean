package p

// Sequential branches must compose without duplicating their continuations.
func ThreeFlags(a, b, c []bool) int {
	s := 0
	for i := 0; i < 2; i++ {
		if a[i] {
			s += 1
		}
		if b[i] {
			s += 2
		}
		if c[i] {
			s += 4
		}
	}
	return s
}

// This was the original four-slice proof-budget reproduction.
func FourFlags(a, b, c, d []bool) int {
	s := 0
	for i := 0; i < 2; i++ {
		if a[i] {
			s += 1
		}
		if b[i] {
			s += 2
		}
		if c[i] {
			s += 4
		}
		if d[i] {
			s += 8
		}
	}
	return s
}

func Negated4(a, b, c, d []bool) int {
	s := 0
	for i := 0; i < 2; i++ {
		if !a[i] { s += 1 }
		if !b[i] { s += 2 }
		if !c[i] { s += 4 }
		if !d[i] { s += 8 }
	}
	return s
}

func EqTrue4(a, b, c, d []bool) int {
	s := 0
	for i := 0; i < 2; i++ {
		if a[i] == true { s += 1 }
		if b[i] == true { s += 2 }
		if c[i] == true { s += 4 }
		if d[i] == true { s += 8 }
	}
	return s
}

func EqFalse4(a, b, c, d []bool) int {
	s := 0
	for i := 0; i < 2; i++ {
		if a[i] == false { s += 1 }
		if b[i] == false { s += 2 }
		if c[i] == false { s += 4 }
		if d[i] == false { s += 8 }
	}
	return s
}

func Locals4(a, b, c, d []bool) int {
	s := 0
	for i := 0; i < 2; i++ {
		b0 := a[i]
		b1 := b[i]
		b2 := c[i]
		b3 := d[i]
		if b0 { s += 1 }
		if b1 { s += 2 }
		if b2 { s += 4 }
		if b3 { s += 8 }
	}
	return s
}

func Ints4(a, b, c, d []int) int {
	s := 0
	for i := 0; i < 2; i++ {
		if a[i] > 0 { s += 1 }
		if b[i] > 0 { s += 2 }
		if c[i] > 0 { s += 4 }
		if d[i] > 0 { s += 8 }
	}
	return s
}

func FlagValue(a []bool, i int) int { if a[i] { return 1 }; return 0 }

func HelperSpread4(a, b, c, d []bool) int {
	s := 0
	for i := 0; i < 2; i++ {
		x0 := FlagValue(a, i); s += x0
		x1 := FlagValue(b, i); s += x1
		x2 := FlagValue(c, i); s += x2
		x3 := FlagValue(d, i); s += x3
	}
	return s
}

func ThreePlusInt3(a, b, c, d []bool, xs []int) int {
	s := 0
	for i := 0; i < 2; i++ {
		if a[i] { s += 1 }
		if b[i] { s += 2 }
		if c[i] { s += 4 }
		if xs[i] > 0 { s += 16 }
		if xs[i] > 1 { s += 32 }
	}
	return s
}

func ThreePlusParam3(a, b, c, d []bool, q, r bool) int {
	s := 0
	for i := 0; i < 2; i++ {
		if a[i] { s += 1 }
		if b[i] { s += 2 }
		if c[i] { s += 4 }
		if q { s += 16 }
		if r { s += 32 }
	}
	return s
}

func DeadFalse4(a, b, c, d []bool) int {
	s := 0
	for i := 0; i < 2; i++ {
		if false {
			if a[i] { s++ }
			if b[i] { s++ }
			if c[i] { s++ }
			if d[i] { s++ }
		}
	}
	return s
}

func DeadElse4(a, b, c, d []bool) int {
	s := 0
	for i := 0; i < 2; i++ {
		if true { s++ } else {
			if a[i] { s++ }
			if b[i] { s++ }
			if c[i] { s++ }
			if d[i] { s++ }
		}
	}
	return s
}
