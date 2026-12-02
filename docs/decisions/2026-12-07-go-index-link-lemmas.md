# Go index link lemmas

**Status:** accepted · **Date:** 2026-12-07

Follows [Go certificates](2026-11-30-go-certificates.md) and the allowlist of
#418, which left out indexes three levels deep and, with them, six functions
that had certificates before (#425).

## The decision

- **Rewrite, do not split.** The link proof unfolded each index with
  `sliceAt_eq`, which splits on whether the index is in range, and an index
  of an index split again. Now `tolean.Go.sliceAt` unfolds to
  `getD` of `getElem?`, and `List.getElem?_map`, `Option.getD_map` and
  `getD_map_slice_map` move the encoder out, so an element of a slice of
  slices stays an encoded slice. Only the tests of the indexes split, once
  each. `g[i][j][k]` of a parameter compiles in about 20 seconds.
- **Finish on an element.** When the interpreter encodes an element before
  it takes the zero value, and the printed function after, `go_opt` splits
  on `xs[i]?`, in the goal or a hypothesis, and each case closes by simp.
- **`go_and` only with an equation.** It splits a conjunction or substitutes
  only when some hypothesis gives an equation. Splitting every conjunction
  of bounds ran a second `simp_all` that cost as much as the proof.
- **The allowlist.** The depth of a type no longer counts. A local that
  indexes an allowed slice once, the element of a loop over an `int` slice
  parameter, the state of a loop that only writes change, a method that
  indexes nothing, and a struct literal of plain fields as an argument are
  allowed. An index at a value that another index or a call gives stays out
  and keeps its entry in `uncovered`.

## Why

Issue #406 asks for compositional link lemmas, and #425 for the functions
that the allowlist dropped. Rewriting makes the cost of an index linear in
the depth, which settles both without raising `maxHeartbeats`.

## What is left

Chained indexes, such as `g[g[i]]` or an index at the result of a helper,
still split once per index and exceed the limit. The plan keeps them as a
Later row; `index3/uncovered` names the twenty functions.
