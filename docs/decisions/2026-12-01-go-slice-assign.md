# Go: `xs[i] = e` on an owned slice

**Status:** accepted · **Date:** 2026-12-01

Step 4 of the [Go plan](../plans/go-proofs.md) lists `xs[i] = e` among the
slice operations left to do. This record says when the proved path accepts
it.

## The decision

- `xs[i] = e`, for a local slice `xs`, becomes `let xs := Go.sliceSet xs i e`.
  `Go.sliceSet` is `List.set` at a non-negative index. Go evaluates the
  operands of the index and the right side first, in the usual order, and
  only then tests the index and stores the value (Go specification,
  "Assignment statements"). The output does the same. It checks the divisors
  and indexes of `i` and then of `e`, then tests the index with
  `Go.sliceFault`, then sets the element. So a division by zero in `e` panics
  before an index out of range does.
- The interpreter has the same rule (`Eval.setIndex`), and
  `Proof.setIndex_sound` shows that the code agrees with it.
- The list model is exact only when no other slice shares the array of
  `xs`. So `xs[i] = e` counts as a use that needs ownership, like
  `xs = append(xs, …)` (`Owned.check`, see the
  [append decision record](2026-11-30-go-append.md)). `xs` must not be a
  parameter. Nothing may read it except `len(xs)`, `xs[j]` and
  `return xs`. It may be given only a new slice.

## Refused

- `xs[i] = e` on a parameter, whose array the caller sees, or on a slice
  that another slice, call or struct may share.
- `xs[i] = e` in the body of a counted loop whose bound reads `xs`, as in
  `for i := 0; i < len(xs); i++`, and in a `range` loop over `xs`. Both
  loops fix the names that their bound or slice reads
  (`Eval.countedBodySafe`). A later step can relax this for `len(xs)`,
  which `xs[i] = e` does not change.
- `xs[i] op= e`, `xs[i]++`, `xs[i].f = e`, `xs[i][j] = e`, and a
  statement with several targets.
