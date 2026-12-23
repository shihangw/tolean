# Go: an identity for package-level errors

**Status:** accepted · **Date:** 2026-12-22

[Issue #548](https://github.com/shihangw/tolean/issues/548) showed a wrong
result. Two package-level variables held `errors.New("same")`, and the
output said that they were equal. In Go they differ, because the
documentation of `errors.New` says that each call returns a distinct value,
even for the same text. The specification's section "Comparison operators"
compares two interface values by their dynamic values, and these are two
different pointers.

The model `Go.GoError` recorded only how an error was made, so it could not
tell the two apart. The proved path already refused to compare two errors
that are not `nil`. The string translation did not.

## The decision

`Go.GoError` gets a third form, `named name text`. It is the one error that
the package-level variable `name` holds from its initializer
`errors.New(text)`. The package runs that initializer once, so the name
identifies the value. A `named` error equals only the same `named` error. It
never equals an error from another call of `errors.New`, whatever the text.

The string translation writes such a variable as `Go.errorNamed name text`.
It then accepts `a == b` and `a != b` on errors only when one side is `nil`
or is such a variable by name. This is the common Go idiom
`err == ErrNotFound`. The same rule holds for the cases of a `switch` on an
error.

The rule is correct for every value that the other side can hold. If it is
the same variable's error, both sides are the same `named` value. If it
comes from any other call of `errors.New` or `fmt.Errorf`, Go says that the
two differ, and so does the output, because no other code makes that
`named` value.

## What stays refused

- A comparison of two errors when neither side is `nil` or a package-level
  variable from `errors.New`. Two locals from `errors.New("x")` differ in
  Go, and the output has no identity for them.
- `==` and `!=` on structs or arrays that hold an error. The proved path
  refuses this now too. Its output for such a comparison did not compile
  before, because the structure has no decidable equality.
- A comparison with a variable that only copies a named error, such as
  `var ErrC = ErrA`. The value is right, but the check reads the
  initializer of the compared variable and does not follow the copy.

Identity for every error needs an allocation counter in the store. That is
step 6 of the [Go plan](../plans/go-proofs.md#order-of-work).

## The proved path

The interpreter never makes a `named` error, because the proved path still
refuses package-level errors. The IR gets the operation `errNamed` so that
`errCode` stays total over `Go.error`, and `eval_valueCode` covers it.
