// Package panickind names the kinds of Go's run-time panics as Go.Panic of
// tolean/Go/Spec/Basic.lean does.
package panickind

import (
	"fmt"
	"strings"
)

// Of is the kind of the runtime error with the text msg. The Go specification
// defines no text, so the checks compare the kind only.
func Of(msg string) (string, error) {
	for _, k := range []struct{ part, kind string }{
		{"index out of range", "indexOutOfRange"},
		{"slice bounds out of range", "sliceOutOfRange"},
		{"makeslice", "makeSliceSize"},
		{"nil pointer dereference", "nilDereference"},
		{"assignment to entry in nil map", "nilMapWrite"},
		{"integer divide by zero", "divideByZero"},
		{"negative shift amount", "negativeShift"},
	} {
		if strings.Contains(msg, k.part) {
			return k.kind, nil
		}
	}
	return "", fmt.Errorf("the model has no kind for the panic %q", msg)
}
