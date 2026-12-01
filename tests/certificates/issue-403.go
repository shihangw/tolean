package p

func Sum(b bool, n int) int {
s := 0
if b {
a := 1
s = a
} else {
a := "x"
for i := 0; i < n; i++ {
s += len(a)
}
}
return s
}
