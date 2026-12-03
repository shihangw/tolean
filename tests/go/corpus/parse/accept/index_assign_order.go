package main

func IndexAssignOrder(i int, j int) int {
	xs := []int{7}
	ys := []int{0, 1}
	xs[ys[i]] = ys[j]
	return xs[0]
}
