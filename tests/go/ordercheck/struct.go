package main

// structShapes reproduces the review's MATRIX_STRUCT, MATRIX_LAYOUT=1
// matrix. The original 32 indices plus 60 integer-first struct literals,
// each with five right sides, make 460 shapes.
// --ordinary uses these same inputs in declarations instead of assignments.
func structShapes(left []string) ([]string, []string) {
	right := []string{
		"9", "ys[j]", "Pair{ys[j]==0,0}.I",
		"Pair{ys[j]==0&&flag,0}.I", "Id(ys[j])",
	}
	for _, boolean := range []string{
		"ys[13]==0",
		"ys[13]==0 && flag",
		"!(ys[13]==0 || flag)",
		"S{ys[13]} == S{ys[14]}",
		"S{ys[13]} != S{ys[14]}",
		"!(S{ys[13]} == S{ys[14]})",
		"S{0} == S{ys[13]}",
		"S{ys[13]} == S{0}",
		"Pair{ys[13]==0,0} == Pair{false,0}",
		"\"a\"+zs[13] == zs[14]",
		"zs[13] < zs[14]",
		"len(zs[13])==0",
	} {
		for _, integer := range []string{"0", "ys[12]", "13/x", "ys[j]", "ys[12:][0]"} {
			left = append(left, "Reverse{"+integer+","+boolean+"}.I")
		}
	}
	return left, right
}
