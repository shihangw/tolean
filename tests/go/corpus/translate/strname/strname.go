// Package strname declares a struct whose name matches the certificate's
// string decoder, decStr, once it is prefixed with dec.
package strname

// Str holds a string.
type Str struct {
	X string
}

// Same returns its argument.
func Same(p Str) Str { return p }
