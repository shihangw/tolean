package while

func Triangle(n int) int {
	i := 0
	total := 0
	for i < n {
		total += i
		i++
	}
	return total + i
}

func FirstSquareAbove(limit int) int {
	i := 0
	for i < 1000 {
		if i*i > limit {
			break
		}
		i++
	}
	return i
}

func Steps(start int, stop int) int {
	steps := 0
	for start < stop {
		steps += 2
		start++
	}
	return steps + start
}
