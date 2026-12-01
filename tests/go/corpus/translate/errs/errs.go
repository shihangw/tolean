package errs

import (
	"errors"
	"fmt"
)

func Validate(n int) error {
	if n < 0 {
		return errors.New("negative")
	}
	if n > 100 {
		return fmt.Errorf("%w: above 100", errors.New("too large"))
	}
	return nil
}

func Clamp(n int) int {
	if err := Validate(n); err != nil {
		return 0
	}
	return n
}

func SafeDiv(a int, b int) (int, error) {
	if b == 0 {
		return 0, errors.New("division by zero")
	}
	return a / b, nil
}

func Ratio(a int, b int) int {
	q, err := SafeDiv(a, b)
	if err != nil {
		return -1
	}
	return q
}

func FirstBad(a int, b int) error {
	var bad error
	if a < 0 {
		bad = errors.New("a")
	} else if b < 0 {
		bad = fmt.Errorf("%w", errors.New("b"))
	}
	return bad
}
