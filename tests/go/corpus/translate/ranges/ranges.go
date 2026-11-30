package ranges

func Total(a int, b int) int {
	xs := []int{a, b, a * b}
	total := 0
	for _, x := range xs {
		total += x
	}
	return total
}

func FirstLong(limit int) int {
	words := []string{"go", "lean", "translate"}
	found := -1
	for _, w := range words {
		if len(w) > limit {
			found = len(w)
			break
		}
	}
	return found
}

func Squares(n int) int {
	sq := []int{}
	sq = append(sq, n*n, (n+1)*(n+1))
	sum := 0
	for _, v := range sq {
		if v%2 == 0 {
			continue
		}
		sum += v
	}
	return sum
}

func Weighted(a int) int {
	ws := []int{a, 2, 3}
	total := 0
	for i := range ws {
		total += ws[i] * i
	}
	return total
}

func Tail(a int, k int) int {
	xs := []int{a, 2, 3, 4}
	total := 0
	for _, x := range xs[k:] {
		total += x
	}
	for _, w := range []string{"go", "lean"} {
		total += len(w)
	}
	return total
}
