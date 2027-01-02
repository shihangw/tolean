# Go: make three certificate proofs cheaper

**Status:** accepted · **Date:** 2027-01-01

[#623](https://github.com/shihangw/tolean/issues/623) and
[#625](https://github.com/shihangw/tolean/issues/625) list functions that
`--certify` admits but whose proofs Lean rejects. One rejected proof breaks
the certificate file, so the other functions lose their theorems too.

## The causes

- **The whole package in every simplifier call.** The rules of `go_join`
  unfold `IR.functions ir`, so `simp` walked the IR of the package each time
  it evaluated an expression. It also evaluated each condition of a branch
  twice. Together this put a loop with nine branches that call a helper just
  over the heartbeat limit (#623).
- **A form of `>>=` that `go_join` did not read.** Unfolding a printed
  function that starts with `let` can leave `>>=` as a projection of the
  instance. `go_join` then stopped at the first join, and the older proof ran
  out of heartbeats on five conditional reads (#625).
- **Two zeros of a struct.** The two sides can write the zero value of a
  struct in different syntax, and `go_join` did not compare them by
  definition.
- **A short body.** `go_join` runs first only for a long body. A branch that
  reads by index before a loop that does is short, and the older proof ends
  in `go_bools` with too many cases (#625).

## The decision

We made the proofs cheaper and added no refusal. `go_join` keeps the
functions as a variable while it simplifies, unless the result needs them.
It evaluates each condition once and reads the projection form of `>>=`.
`go_join_short`, which is `go_join` without the length test, runs after every
other tactic has failed. So a short body that the older proof closes keeps
that proof. The text of the certificates does not change.

## Limits

A loop whose body calls a helper in each branch still runs out of heartbeats
at thirteen such branches. `go_join` still does not cover a local that is a
struct. For example, four conditional reads followed by a branch that sets a
struct local are admitted and rejected, as before this change.
[#628](https://github.com/shihangw/tolean/issues/628) tracks both limits. A
[later record](2027-01-02-go-nested-structs.md) lets `go_join` cover a local
that is a struct.
