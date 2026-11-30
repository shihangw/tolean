# Go range loops over local slices

**Status:** accepted · **Date:** 2026-11-30

The proved path had counted and condition-only loops, but refused every
`range` statement. This record adds `for _, x := range s` over a local slice
and generalizes the loop law that both forms use.

## The decision

- The interpreter (`tolean/Go/Spec/Eval.lean`) runs
  `for _, x := range s { … }` by evaluating `s` once, then running the body
  once for each element, with a new `x` bound to it (Go specification, "For
  statements with range clause"; since Go 1.22 each iteration has its own
  variable). It uses the shared `execLoop`, as the counted loop does.
- The body must not change `x` or `s` and holds no other loop
  (`countedBodySafe [x, s]`). The elements are therefore those of `s` before
  the loop, whether or not Go reads them again on each iteration.
- The translator writes the shared `lowerLoop` over the local itself:
  `List.foldl` or `forIn` over `s`. The IR's `Expr.items` takes a local whose
  value is a slice as its list of elements.
- `LoopLaw` (`tolean/Go/Proof/Stmt.lean`) is now stated for any statement
  that runs its body over the items of the output's loop, with an element
  type of its own, rather than for the counted head alone. `loop_law`
  proves it once. The counted loop gets its premise from
  `execStmt_counted`, and the range loop gets its own from the value of `s`.
- `Owned.check` counts `range s` as a read of `s` that does not share its
  array, so a function may append to a slice and then range over it.

## Refused

- `for i := range s` and `for i, x := range s`. The index needs a second
  binding, which the shared fold does not have yet.
- Ranging over anything but a local slice: literals, calls, fields,
  strings (whose range gives runes), arrays, maps, channels, integers and
  function iterators.
- `=` instead of `:=` in the range clause.
- A body that assigns the element or the slice, holds a `return`, or holds
  another loop, as for counted loops.
