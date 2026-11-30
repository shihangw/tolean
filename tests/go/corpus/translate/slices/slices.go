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
