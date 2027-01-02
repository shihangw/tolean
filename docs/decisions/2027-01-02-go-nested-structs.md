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

## Names

The output names the type of a field in the zero value, as in
`({ x := 0 } : Inner)`. A parameter or a local named `Inner` would hide that
type in Lean. So the proved path refuses such a name when `Inner` is the type
of a field, and the string translation writes the function.

## Long bodies with struct locals

A newly admitted function whose proof Lean rejects takes the other theorems
of its file with it. So we looked for such a function among structs that
branches assign, and found that five branches with `||` in their conditions
were enough. Flat structs and `int` locals failed in the same way.

`go_join`, which proves a long body one statement at a time, had two gaps.
It had no encoder for a struct, so it left every struct local to the older
proof, whose cost grows with the number of paths. It now uses the encoder
and the decoder that the certificate defines for the struct. It also could not
use a condition after it had rewritten a variable that the condition names.
It now asks `omega` before it gives up. We added no limit on admission.

## Limits

Certificates have the limits that they have for flat structs. For example, a
function with loops and struct locals gets a certificate only in the shapes
the [guide](../go/README.md) lists, and a long loop body that calls a helper in
each branch can exceed Lean's heartbeat limit.

The theorem that relates the two interpreters, `Proof/RunCall.lean`, still
covers only fields of basic types.

## Proof

`zeroAt_sound` in `Proof/Expr.lean` proves that the code of a zero value has
the value that the interpreter gives. The rest of `translate_sound` needed no
new case: a selector, a literal and `==` already worked on any struct value.
The generator in `tests/go/enumerate` covers structs one to four deep.
