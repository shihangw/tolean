# Go: the order of slice bounds and other checks

**Status:** accepted · **Date:** 2026-12-04

The differential test (seed 3, on the CI of #371) found a function where
the translation and the interpreter panicked with `index out of range [3]
with length 0`, but Go panicked with `slice bounds out of range [1:0]`. The
statement returned `(v[0:][3] + v[2]) + (("lean" + v[1:][3]) + …)` with `v`
empty.

## Go's rule

The Go specification ("Order of evaluation") fixes the order of calls,
method calls, receive operations and binary logical operations only. gc
evaluates each slice expression `xs[a:]` of an expression, with the checks
that its value needs, before the other checks. Checked on go1.26 with `s`
empty and `t := []string{"a"}`:

- `s[3] + t[2:][0]`, `s[3] == t[2:][0]` and `("x" + s[3]) + t[2:][0]` panic
  with `slice bounds out of range [2:1]`.
- `t[1:][2] + s[3]` panics with `index out of range [2] with length 0`:
  the slice is fine, and its index comes first left to right.

The interpreter and the output test the checks left to right, so the
translator from #361 accepted statements where gc's order differs. This is
a translator bug, not a generator bug: the generator wrote valid Go.

## The decision

`Pure.slicesFirst` is a new condition of `orderKnown`. A statement with a
slice bound is kept only when:

- the checks of its outermost slices (`sliceChecks`: those of the base and
  the bound, then the bound's test) come first in `divisors`, so gc's order
  and the interpreter's agree;
- no other slice bound comes later;
- unless all of its checks belong to slices, no check sits in the argument
  of a call, `len` or `append`. The order of those checks against a slice is
  not settled.

`translate_sound` is unchanged, because the translator only refuses more.

The generator now writes `xs[a:]` only when no other check has been written
in the statement so far. Its bound is a constant or a computed bound without
a check, and it never appears in an argument of `append`.

## Refused

- A statement with a check before a slice bound, such as `s[3] + t[2:][0]`
  or `1 / x + s[2:][0]`.
- A statement with two slices that have an index between them, such as
  `s[3:][0] + t[2:][0]`.
- A slice inside the argument of `len` or `append`, together with a check
  outside the slices.

Modelling gc's hoisting in the interpreter would tie the semantics to one
compiler, in an area that the specification leaves open.
`tests/go/EvalOrder.lean` holds the regression.
