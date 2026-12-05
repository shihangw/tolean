# Go index link lemmas

**Status:** accepted · **Date:** 2026-12-02

Follows [Go certificates](2026-11-30-go-certificates.md) and the allowlist of
#418, which left out indexes three levels deep and, with them, six functions
that had certificates before (#425).

The [compositional-link follow-up](2026-12-04-go-compositional-links.md)
supersedes the proof split and the tolerated-failure list below. It keeps
the admission rules, but all emitted certificates in the enumerator compile.

## The decision

- **Two layers.** The certificate first runs main's admission rule from
  5a9902d, unchanged but for its names (`legacyIndex`). A function that
  main admits keeps main's link proof, `go_link` or `go_loop_link`, and
  sees only the theorems and loop lemmas that main would have at that
  point. So its certificate text is the one main generates, byte for byte,
  also where Lean rejects it on main (#454). Only a function that main
  refuses goes through the rules below (`deepIndex`, `branchIndex`) and
  takes the new link proof, `go_deep_link` or `go_deep_loop_link`. This
  change neither loses nor adds a theorem for a function that main admits.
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
- **Shapes, not exceptions.** Two rounds of review each found a shape that
  the rule let through and Lean then rejected. So `deepIndex` now lists the
  shapes it admits and refuses everything else with a reason that names the
  limit. Index levels count the byte of a string and follow locals and
  calls: `bodyIndexDepth` gives each function the deepest index it reads,
  its callees' included. A loop body may call a function that reads at most
  two levels, and may itself read at most three. Outside a loop, a local
  list literal may be indexed one level deep. A write to a slice of strings
  counts like a write to a slice of slices when the function also reads
  it.
- **Structs and bools.** An index of a slice of structs costs more than an
  index of ints, because the proof unfolds the struct again for each field
  it reads. A branch on an index of a slice of bools splits on the bool, so
  it costs more too. Lean accepts two levels of either outside a loop and
  one level in a loop body, but rejects one more level in both places.
  Main admits some shapes of two levels of bools in a loop body, such as
  `Bool2Loop`, and they keep main's proof, which Lean accepts. Reads of two families also cost more together:
  beside a read of bools in a loop body, any other read of two levels,
  in the function or a callee, exceeds the limit, and so does one of two
  levels in a loop body beside a read of structs, or one of three levels
  elsewhere. Where main refuses such a function, the allowlist refuses it
  too until compositional link lemmas exist.
- **Blanket limit for branches.** Rules for single shapes kept missing
  combinations, including one without a loop: a branch on `f[a][j]` that
  returns `g[a][b][c][d]`. So a function that branches or loops, itself or
  through a callee, now reads at most two weighted levels. The weight is
  the deepest read of bools or structs, plus one, added to the deepest
  other read or callee. An `if` whose branch throws, such as the bounds
  check of an index, is no branch. The limit applies only to functions
  that main refuses, so `Bool2Loop` and the corpus function `Pick` keep
  their theorems. `Loop3` and the int reads of three levels in a branch
  lose the theorems that earlier rounds of this change had given them. A
  method on an index of structs rejects two levels even outside a loop, so
  the allowlist admits one level as the receiver of a method or the
  argument of a call. A helper that reads an index of structs or bools
  counts one more level when a loop calls it. Outside a loop, Lean rejects
  a branch on an index of a local list literal of bools, as it rejects two
  levels of a local list literal.
- **Enumeration.** tests/go/enumerate writes one package for each
  combination of these choices:
  - one to five levels;
  - an `int`, string, bool or struct leaf, or a struct that holds a struct;
  - for a struct leaf, a field read, a copy to a local that is then read, a
    method that indexes nothing and one that indexes;
  - a parameter or a local literal, an alias of the parameter, and a local
    alias of the first level;
  - a helper call;
  - no loop, a counted loop or a range loop;
  - zero to two writes.

  It trims the grid where a choice cannot apply. For example, a struct
  leaf comes only from a parameter, because the subset refuses a list
  literal of structs. Nine fixed shapes add range over a string, over a
  slice of strings and over a row of one, a struct field that holds a
  slice, a method of such a struct, range over a slice of structs and over
  its rows, and nested loops. A tenth, `TwoBoolLoop` from the review,
  branches on two slices of bools of two levels in a loop. Thirty-six branch cases put a read of ints
  or structs of one to four levels, directly or through a helper, in an
  `if` on a parameter or on one or two levels of bools. Forty-four mixed cases put a read of bools or
  structs of one or two levels in a loop body beside an index of ints of
  one to four levels, in the same loop body, outside it or in a helper. It
  certifies each case and compiles every certificate that covers a
  function. Of the 1,254 cases, 129 get theorems that Lean accepts, 591 are
  refused, 478 do not translate, and 56 are known failures of main.
  In the 191 cases where main admits a function, 62 compile, 73 certify
  only a helper, and 56 fail. Main generates the same certificates for
  them and Lean rejects them there too (#454). `knownMain` in the
  enumerator lists these cases. The run counts them apart, and it fails
  when one of them compiles, so the list stays exact. In the other 1,063
  cases, 67 compile with the new proof, 518 are refused, 478 do not
  translate, and none fail.
  Most cases that do not translate are subset limits: a slice of a struct
  that holds a struct, a call of a method that indexes on an index, range
  over a string, a slice field and nested loops. Before the struct and
  bool rules, the partial runs found admitted cases that Lean rejected.
  They included `g[i][j][k][l].X`, `g[i][j][k].Sum()` and its counted loop
  from the review, and also `g[i][j].Sum()`, `g[i][j][k].X`, `g[i][j].X` in
  a counted loop, a branch on `g[i][j][k]` of bools, and a branch on
  `g[i][j]` of bools in a counted loop.
- **Regressions.** tests/certificates/issue-406.go has three and four
  levels and a write. tests/certificates/issue-425.go tries each relaxed
  rule and one step past it: five and eight levels, a local of a local, an
  index at a loop element and at an index of it, one and two writes, a write
  in a loop, a method with a struct literal, a struct literal that holds
  an index, a string byte and a loop at three and four levels, and a read
  of a slice of slices after a write. The enumerator added a three-level
  helper called in a loop, a two-level one in a range loop, a string byte
  after a write, and a two-level local literal in and out of a loop. It
  also added a field of two and three levels of structs, two levels in a
  loop, a method on one and two levels, a branch on two and three levels of
  bools, two levels of bools in a loop, and a branch on a local literal of
  bools. It also has two functions that main certifies and that keep their
  theorems: `KeepBranch` returns `g[b]` when `f[a]` holds, and `KeepLoop`
  adds `g[i]` when `f[i]` holds in a loop of two steps. Shapes that main
  admits and Lean rejects, such as `Bool2`, are not in the file, since the
  certificate keeps main's text for them. The enumerator tracks them. A doc
  comment line that starts with `Refused:` marks a function that must get
  no theorem. Every other function in tests/certificates must get one, and
  Lean must accept it, whether or not the file marks any.

## Why

Issue #406 asks for compositional link lemmas, and #425 for the functions
that the allowlist dropped. Rewriting makes the cost of an index linear in
the depth, and naming each element makes the tests linear too, which
settles both without raising `maxHeartbeats`.

## What is left

Chained indexes, such as `g[g[i]]` or an index at the result of a helper,
two writes of one slice, a read of a slice of slices or strings after a
write, four levels of index in a loop body or before a string byte, a call
in a loop of a function that reads three levels, and two levels of a local
list literal outside a loop still exceed the limit. So do three levels of
structs or bools, two in a loop body, a method on two levels of structs,
and a branch on a local literal of bools outside a loop. A
compositional lemma that reads a struct field after an index, like the one
for an index of ints, would lift the struct limits. The loop rule is
conservative: a helper that reads two levels and a string byte compiles in
a loop, but counts as three and is refused. Reusing the callee's link
lemma in the loop step would lift that limit. The plan keeps them as a
Later row; `index3/uncovered` names the twenty functions.
