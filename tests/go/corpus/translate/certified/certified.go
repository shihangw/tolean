package certified

func Add(a int, b int) int {
	if a > b {
		return a - b
	}
	return a + b
}

func Pick(ok bool, s string) string {
	if ok {
		return s + "!"
	}
	return "no"
}

func Div(a int, b int) int {
	return a / b
}

func Twice(a int) int {
	x := Add(a, a)
	if x > 10 {
		x = x - 1
	}
	return x
}

func Safe(a int, b int) int {
	if b == 0 {
		return 0
	}
	q := Div(a, b)
	return q + 1
}

func Len(s string) int {
	return len(s)
}
