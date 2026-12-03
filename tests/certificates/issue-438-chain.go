// Regression for #438: a chain of 32 helpers with a loop must certify.
package p

func F(x int) int {
	for i := 0; i < 2; i++ {
		x++
	}
	return H1(x)
}

func H1(x int) int { return H2(x) + 1 }

func H2(x int) int { return H3(x) + 1 }

func H3(x int) int { return H4(x) + 1 }

func H4(x int) int { return H5(x) + 1 }

func H5(x int) int { return H6(x) + 1 }

func H6(x int) int { return H7(x) + 1 }

func H7(x int) int { return H8(x) + 1 }

func H8(x int) int { return H9(x) + 1 }

func H9(x int) int { return H10(x) + 1 }

func H10(x int) int { return H11(x) + 1 }

func H11(x int) int { return H12(x) + 1 }

func H12(x int) int { return H13(x) + 1 }

func H13(x int) int { return H14(x) + 1 }

func H14(x int) int { return H15(x) + 1 }

func H15(x int) int { return H16(x) + 1 }

func H16(x int) int { return H17(x) + 1 }

func H17(x int) int { return H18(x) + 1 }

func H18(x int) int { return H19(x) + 1 }

func H19(x int) int { return H20(x) + 1 }

func H20(x int) int { return H21(x) + 1 }

func H21(x int) int { return H22(x) + 1 }

func H22(x int) int { return H23(x) + 1 }

func H23(x int) int { return H24(x) + 1 }

func H24(x int) int { return H25(x) + 1 }

func H25(x int) int { return H26(x) + 1 }

func H26(x int) int { return H27(x) + 1 }

func H27(x int) int { return H28(x) + 1 }

func H28(x int) int { return H29(x) + 1 }

func H29(x int) int { return H30(x) + 1 }

func H30(x int) int { return H31(x) + 1 }

func H31(x int) int { return H32(x) + 1 }

func H32(x int) int { return x }
