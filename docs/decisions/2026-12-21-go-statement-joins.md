# Go: prove a long body one statement at a time

**Status:** accepted · **Date:** 2026-12-21

[Issue #481](https://github.com/shihangw/tolean/issues/481) tracked 37
certificates that the Go certifier emitted but Lean rejected. Each one ran
out of heartbeats, because the proof visited every path through the body. A
body with ten branches has 1,024 paths. The
[earlier record](2026-12-04-go-compositional-links.md) joined the branches
of one local, but not of several, and not across a panic or a second loop.

## The decision

The proof now cuts the body at each statement that joins its branches. The
new file `tolean/Go/Certify/Join.lean` has one lemma for each kind of cut:

| Lemma | Statement |
| --- | --- |
| `join_let`, `join_letTuple` | An assignment |
| `join_ite` | A branch that ends the body |
| `join_letState` | A branch that changes some locals |
| `join_bind` | A call |
| `join_afterFold`, `join_fold` | A loop, after its own lemma |

`join_letState` shows the idea. First, the proof shows that the branch gives
the same value as the printed code. That value is either a tuple of the
changed locals or a panic. Then the proof handles the rest of the body once,
for any tuple `t` and any environment that holds `t`. The rest no longer
mentions the branch, so the branch cannot multiply its paths. A panic ends
the body, so it needs no second proof.

The tactic `go_join` applies these lemmas. It reads the interpreter's body
and the printed code side by side, and it uses the simplifier only for the
expressions of one statement. The number of steps therefore grows with the
number of statements, not with the number of paths.

`go_join` runs before the older proof, but only for a loop body with at
least three joins, or a function with at least two loops or three joins. It
fails on anything else, and then the older proof runs as before. It has to
run first, because Lean does not let a tactic recover from a heartbeat
timeout. Short bodies keep the proof that they had.

## What does not change

- The heartbeat limit stays at Lean's default.
- The certifier refuses and accepts the same functions as before.
- The text of the certificates and of the printed Lean stays the same.
- No theorem that existed before changes. `encExcept` moves to the new file.
- There is no new axiom and no new `partial def`. The tactic recurses on a
  depth bound instead.

## Limits

`go_join` covers locals, results and loop elements of the types `int`,
`int64`, `bool` and `string`, and slices of these. It does not cover a local
or an element that is a struct. A long body with one still uses the older
proof, so it can still run out of heartbeats. Lean then rejects its
certificate, so the result is a missing proof and never a wrong one.

A call without a panic has no statement of its own in the output, so the
simplifier still unfolds it in place. A long helper that a long body calls
in that way can still be slow.

## Evidence

The enumerator compiles the certificates of 1,568 shapes. Lean now accepts
all 726 certificate packages that the certifier emits. The 37 scaling cases
that #481 tracked are among them, so the list of tracked failures is gone.
All 314 shapes that must keep a certificate still have one.

`tests/certificates/issue-481-more.go` has eight long functions outside
those cases. They cover a body with no loop, loops that cannot panic, nested
branches, `break`, an early return, calls inside branches, `else if` and a
`range` loop. Lean accepts a certificate for each one.

`tests/go/Join.lean` runs `go_join` without the older proof. It proves the
right printed code for a body with three joins and a panic. It also checks
that `go_join` rejects a wrong value, swapped locals, a wrong panic message
and a missing panic.
