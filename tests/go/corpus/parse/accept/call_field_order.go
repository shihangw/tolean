package main

type CallOrderAtom struct { V int }

func CallOrderSum(a int, b int) int { return a + b }

// A slice parameter keeps the link proof below the default heartbeat limit.
func CallFieldOrder(ys []int, i int, j int) int {
return CallOrderSum(ys[i], CallOrderAtom{ys[j]}.V)
}
