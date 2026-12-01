package p

func F(xs []int, d int) bool {
	b := false
	for _, i := range xs {
		b = i/d > 10
	}
	return b
}

// Count compares a division in a loop's condition.
func Count(xs []int, d int) int {
n := 0
for _, i := range xs {
if i/d > 10 {
n++
}
}
return n
}

// Rem compares a remainder in a loop assignment.
func Rem(xs []int, d int) bool {
b := false
for _, i := range xs {
b = i%d == 0
}
return b
}
