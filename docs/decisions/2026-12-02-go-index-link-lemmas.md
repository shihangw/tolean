# Go index link lemmas

**Status:** accepted · **Date:** 2026-12-02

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
- **Any depth.** Rewriting alone still timed out at four levels, because
  each split ran `simp_all` over the whole chain. `go_gen` now names each
  element `xs[i]?.getD d` of a list variable, innermost first, so both sides
  read the same variable and an index of any depth leaves one test per
  level. `go_ite` cases on each test `i < 0 ∨ n ≤ i`, outermost first, and
  `simp only` decides it on both sides, after `imp_le_iff` writes the
  interpreter's test the same way. `simp_all` runs once on each leaf; at
  each level it would cost twice the level below. Four, five, eight and
  twelve levels compile in under ten seconds, and the step leaves the goal
  as it was unless it closes it.
- **Limits of depth.** Two shapes still exceed the heartbeat limit at four
  levels: a byte of a string, as in `int(g[i][j][k][l])`, and any index in
  a loop body, where the loop step proves the chain again. The allowlist
  refuses an index four or more levels deep in either place, counting the
  levels that a local adds. Three levels still have certificates.
- **A read after one write.** A read after a write of a list literal
  rewrites with `List.getElem_set` and `List.getElem_cons` and splits on
  the positions. After two writes of the same slice the proof exceeds the
  heartbeat limit, so the allowlist counts each write as a binding then.
  A read by index of a slice of slices after one write splits on the write
  at each level and also exceeds it, so a write to such a slice counts as a
  binding when the function also reads the slice by index.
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
- **Regressions.** tests/certificates/issue-406.go has three and four
  levels and a write. tests/certificates/issue-425.go tries each relaxed
  rule and one step past it: five and eight levels, a local of a local, an
  index at a loop element and at an index of it, one and two writes, a write
  in a loop, a method with a struct literal, a struct literal that holds
  an index, a string byte and a loop at three and four levels, and a read
  of a slice of slices after a write. A doc comment line that starts with
  `Refused:` marks a function that must get no theorem. In a file with such
  a mark, every other function must get one, and Lean must accept it.

## Why

Issue #406 asks for compositional link lemmas, and #425 for the functions
that the allowlist dropped. Rewriting makes the cost of an index linear in
the depth, and naming each element makes the tests linear too, which
settles both without raising `maxHeartbeats`.

## What is left

Chained indexes, such as `g[g[i]]` or an index at the result of a helper,
two writes of one slice, a read of a slice of slices after a write, and
four levels of index in a loop body or before a string byte, still exceed
the limit. The plan keeps them as a
Later row; `index3/uncovered` names the twenty functions.
