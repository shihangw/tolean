package slices

func Second(xs []int) int {
	return xs[1]
}

func Count(names []string) int {
	return len(names)
}

func Squares(n int) []int {
	return []int{n * n, (n + 1) * (n + 1), (n + 2) * (n + 2)}
}

func Pick(flags []bool, i int) string {
	var empty []string
	labels := []string{"off", "on"}
	if len(empty) > 0 {
		return empty[0]
	}
	if flags[i] {
		return labels[1]
	}
	return labels[0]
}

func Evens(n int) []int {
	evens := make([]int, 0, 8)
	for i := 0; i < n; i++ {
		if i%2 == 0 {
			evens = append(evens, i)
		}
	}
	return evens
}

func Scale(k int) []int {
	xs := []int{1, 2, 3}
	for i := 0; i < 3; i++ {
		xs[i] = xs[i] * k
	}
	return xs
}

func Rows(n int) [][]int {
	rows := [][]int{}
	for i := 0; i < n; i++ {
		rows = append(rows, []int{i, i * i})
	}
	return rows
}

// Rest sums the elements of xs from index a on.
func Rest(xs []int, a int) int {
	ys := xs[a:]
	n := 0
	for _, x := range ys {
		n += x
	}
	return n
}
