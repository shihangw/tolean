# Go structs that hold structs

**Status:** accepted · **Date:** 2027-01-02

A struct field may now have a struct type, to any depth. The proved path reads
such a field, builds, passes, returns, copies and compares such values, and
certificates cover these forms. This record extends the
[record on Go structs](2026-11-26-go-structs.md).

## The decision

- A struct type is in the subset when each field has one of `int`, `int64`,
  `bool`, `string` or a type of the package over one of them, or is a struct
  type in the subset. It has no embedded field. An empty struct has no field,
  so it is in the subset.
- The types may nest at most 64 deep (`Eval.structDepth`). Go refuses a
  struct type that holds itself, so a valid type has some depth. The
  interpreter has no zero value past the limit, and the translator refuses
  such a type.
- The zero value of a struct is the zero value of each field, as "The zero
  value" says. The output writes it in full, so a literal that leaves a field
  out, `var x T` and the padding value of a slice read all name every field.
- `==` compares field by field and goes into a field of a struct type, as
  "Comparison operators" says. The subset has no field that Go cannot compare
  and no blank field.
- A struct is a value. An assignment copies it, and the output uses an
  immutable `structure`, so no two names share a struct.
- `r.a = s` assigns a whole struct to a field of a local. It needs no new
  rule, because it is the existing field assignment. `r.a.x = e` is not on the
  proved path yet.

## Erased types

`--erase-type` writes a field of an erased struct as `Unit`. The proved path
reads only the declarations of the package, so the translator leaves out each
function that the proved path accepts only because it reads the type of such a
field. The certificate gives no encoder to a struct with such a field.

## Certificates

A proof that Lean rejects takes the other theorems of its file with it. So a
newly admitted function must not have a proof that Lean may reject. A function
is newly admitted when it uses a struct that holds a struct, directly or
through a call.

`go_join`, which proves a long body one statement at a time, had three gaps.
It had no encoder for a struct, so it left every struct local to the older
proof, whose cost grows with the number of paths. It could not use a
condition after it had rewritten a variable that the condition names. It did
not see that two spellings of a zero struct are equal when a goal had several
such equations. All three are closed, and a function that uses a struct that
holds a struct now runs `go_join` before the other tactics, which would spend
the heartbeat limit that it shares with them.

That is still not enough for every body. So such a function gets a theorem
only within limits that we measured (`nestedLimit` in `Certify.lean`). The
limits are in the certificate only. The function is still translated, and the
certificate lists it without a theorem. A function that uses no such struct
is not limited, so no function loses a theorem that it had before.

| Limit | Measured |
|---|---|
| 8 branches | Bodies with 10 branches on a struct of 63 fields, or with 24 on a small one, ran out of heartbeats |
| 16 tests before a panic | 16 indexed reads in a straight body passed, and 32 did not |
| 64 fields of basic types in a struct | 128 did not pass |
| 32 fields of its own | Lean rejects the decoder of 33 |
| comparisons times the square of the fields at most 1024 | Two comparisons of 32 fields did not pass in one body |

The limits are estimates for shapes that we tried, and not a proof that every
body inside them passes. `tests/go/enumerate` has shapes on both sides.

Flat structs have limits of their own, which this change leaves as they are
([#628](https://github.com/shihangw/tolean/issues/628)). For example, a flat
struct with more than 32 fields has no decoder either.

The theorem that relates the two interpreters, `Proof/RunCall.lean`, still
covers only fields of basic types.

## Proof

`zeroAt_sound` in `Proof/Expr.lean` proves that the code of a zero value has
the value that the interpreter gives. The rest of `translate_sound` needed no
new case: a selector, a literal and `==` already worked on any struct value.
The generator in `tests/go/enumerate` covers structs one to four deep.
