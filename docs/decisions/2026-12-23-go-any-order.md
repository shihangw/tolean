# Go: every order of evaluation that Go permits

**Status:** accepted · **Date:** 2026-12-23

The Go specification ("Order of evaluation") fixes the order of calls, method
calls, receive operations and logical operators in an expression. It leaves
the order of the other operands to the compiler. In `a / b + xs[i]`, one
compiler may divide first and another may test the index first. When `b` is
zero and `i` is out of range, the two programs panic with different errors,
and both are correct.

Tolean used to follow gc here. The interpreter had rules for when gc tests an
index, a slice bound or a string operation, and three earlier records
describe them:
[calls and `len`](2026-11-30-go-check-order.md),
[slice bounds](2026-12-04-go-slice-check-order.md) and
[index assignments](2026-12-01-go-slice-assign.md). Each rule came from a
measurement, some measurements were wrong, and gc can change any of them in a
new release. A theorem about such an order says what one compiler does. The
[Go plan](../plans/go-proofs.md) asks for what the specification says.

## The decision

The interpreter in `tolean/Go/Spec/Eval.lean` now takes the order as an input.
`late e` says that the operand `e` waits for the operands on its right. The
proof covers every function `late`, so `translate_sound` and every
certificate now say that the output gives the result of the source in each of
these orders.

`late` looks at the expression, which holds its line and column. So each
operand of a file has an order of its own, and it keeps that order each time
that it runs. A compiler makes the same choice once, when it writes the code.
The choice does not lose any result, because the result of an expression
depends only on which operand panics first.

The place does not name the file. Two equal expressions at the same line and
column of two files share one order, so the theorem does not say what happens
when a compiler orders them differently. The check below looks at each
expression alone, so it does not depend on this.

The translator accepts two operands only when their order cannot change the
result:

- At most one of them can panic, or
- all of their panics have the same [kind](2026-12-23-go-panic-kinds.md).

Otherwise it refuses the function, and the message asks for a separate
statement. This check runs wherever Go has two operands: at a binary
operator, an index, a slice bound, the arguments of a call, the elements of a
literal, the values of `return a, b` or `a, b := …`, and the index and the
value of `xs[i] = e`. The string translation applies the same rule.

Calls need no rule of their own on the proved path. A call that can panic or
change a variable stands in its own statement there, so the place of the
other calls has no effect.

## What changes for a user

Some functions are refused now that were accepted before:

```go
return int(s[i])*256 + int(s[j])/(j-i) // An index and a division.
```

Two statements give the order that the program needs:

```go
high := int(s[i]) * 256
return high + int(s[j])/(j-i)
```

Other functions are accepted now that were refused because gc does not go
from left to right, such as `s[1][len(s[3])]` and `ys[i] + Atom{ys[j]}.V`.
Each of their panics is an index out of range, so the order has no effect.

In the matrices of `tests/go/ordercheck`, the translator accepts 240 of 416
assignments, where it accepted 378. Most of the difference has an index out
of range on one side and a slice bound or a division on the other. It accepts
310 of 460 declarations, where it accepted 189.

A certificate states its theorem for every `late`, so a project has to run
`tolean translate` again.

## Alternatives

- **Keep the order of gc.** The theorem would stay about one compiler, and the
  rules would need a new measurement for each release.
- **Take the order from left to right as the meaning.** The proof would be
  shorter, but gc does not use this order, so an accepted program could panic
  in another way than the theorem says.
- **Describe the results as a set.** The interpreter would return a set of
  outcomes instead of one. The theorem would say the same, and every proof
  about the interpreter would have to handle sets. An order as an input keeps
  the interpreter a function.
- **Accept two kinds of panics and return only that the function panics.**
  Then the output could not say which kind. A user can write the second
  statement instead, and the function keeps an exact meaning.
