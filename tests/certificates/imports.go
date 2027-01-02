package p

import (
	"errors"
	"fmt"
)

// A certificate of a package with imports: the kernel reduces the names that
// the imports bind.
func Wrapped(fail bool) bool {
	var e error
	if fail {
		e = errors.New("x")
	}
	if e != nil {
		e = fmt.Errorf("%w", e)
	}
	return e != nil
}
