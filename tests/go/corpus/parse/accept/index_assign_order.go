package main

func IndexAssignOrder(i int, j int) int {
	xs := []int{7}
	ys := []int{0, 1}
	xs[ys[i]] = ys[j]
	return xs[0]
}

type IndexOrderPair struct {
	B bool
	I int
}

func LogicalAndAssignOrder(i int) int {
	xs := []int{7}
	ys := []int{0, 1}
	xs[IndexOrderPair{ys[i] == 0 && i == 0, 0}.I] = 9
	xs[IndexOrderPair{i == 0 && true, 0}.I] = ys[i]
	return xs[0]
}

func LogicalOrAssignOrder(i int) int {
	xs := []int{7}
	ys := []int{0, 1}
	xs[IndexOrderPair{ys[i] == 0 || i == 0, 0}.I] = 9
	xs[IndexOrderPair{i == 0 || false, 0}.I] = ys[i]
	return xs[0]
}

func ArithmeticIndexOrder(j int) int {
	xs := []int{7}
	ys := []int{0, 1}
	xs[ys[13]+0] = ys[j]
	return xs[0]
}

func DivideIndexOrder(j int, x int) int {
	xs := []int{7}
	ys := []int{0, 1}
	xs[13/x] = ys[j]
	return xs[0]
}

func NegateIndexOrder(i int, j int) int {
	xs := []int{7}
	ys := []int{0, 1}
	xs[-ys[i]] = ys[j]
	return xs[0]
}

func StructIndexOrder(i int, j int, k int) int {
	xs := []int{7}
	ys := []int{0, 1}
	xs[IndexOrderPair{ys[i] == 0, k}.I] = ys[j]
	return xs[0]
}

func LogicalStructIndexOrder(i int, j int, k int) int {
	xs := []int{7}
	ys := []int{0, 1}
	xs[IndexOrderPair{ys[i] == 0 && i == 0, k}.I] = IndexOrderPair{ys[j] == 0 || j == 0, 1}.I
	return xs[0]
}

func CallLeftIndexOrder(i int, j int) int {
	xs := []int{7}
	ys := []int{0, 1}
	xs[CallOrderSum(ys[i], 0)] = ys[j]
	return xs[0]
}

func CallRightIndexOrder(i int, j int) int {
	xs := []int{7}
	ys := []int{0, 1}
	xs[ys[i]+0] = CallOrderSum(ys[j], 1)
	return xs[0]
}

func ComputedNestedIndexOrder(i int, j int) int {
	xs := []int{7}
	ys := []int{0, 1}
	xs[ys[i+1]] = ys[j]
	return xs[0]
}

func LogicalRightIndexOrder(i int, j int) bool {
	xs := []bool{false}
	ys := []int{0, 1}
	xs[ys[i]+0] = ys[j] == 0 && j == 0
	return xs[0]
}

func SliceRightIndexOrder(i int, j int) int {
	xs := []int{7}
	ys := []int{0, 1}
	xs[CallOrderSum(ys[i], 0)] = ys[j:][0]
	return xs[0]
}

func SliceIndexOrder(i int, j int) int {
	xs := []int{7}
	ys := []int{0, 1}
	xs[ys[i:][0]] = ys[j]
	return xs[0]
}

func DivideNestedIndexOrder(j int, x int) int {
	xs := []int{7}
	ys := []int{0, 1}
	xs[ys[13%(x+1)]] = ys[j]
	return xs[0]
}

func MixedIndexOrder(i int, j int, k int) int {
	xs := []int{7, 8}
	ys := []int{0, 1}
	xs[ys[k]+CallOrderSum(ys[i], 0)] = ys[j:][0]
	return xs[0]
}

func ConvertIndexOrder(i int, j int) int {
	xs := []int{7}
	ys := []int64{0, 1}
	xs[int(ys[i])] = int(ys[j])
	return xs[0]
}

func LoopIndexOrder(j int, x int) int {
	xs := []int{0, 0, 0}
	ys := []int{2, 0, 1}
	for i := 0; i < 3; i++ {
		if i == x {
			xs[ys[i:][0]] = ys[j]
		} else {
			xs[ys[6/(i+1)-2]] = ys[j:][0]
		}
	}
	return xs[0]*100 + xs[1]*10 + xs[2]
}
