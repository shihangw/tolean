# Go constant expressions on the proved path

**Status:** accepted · **Date:** 2026-12-06

Follows [Go package constants](2026-11-26-go-package-constants.md), which
read only literal constants.

## The decision

- **The interpreter.** `Eval.constExpr` evaluates a constant expression
  (Go specification, "Constant expressions", "Constant declarations",
  "Iota"): literals, `true` and `false`, `iota`, constants declared
  before it, and `-`, `!`, `+`, `-`, `*`, `/`, `%`, `<<`, `>>`,
  comparisons, `&&` and `||`. `Eval.packageConsts` walks the declarations
  in order. Within a `const` group the `i`th spec has `iota = i`, and a
  spec without type and values repeats the last one with values.
- **Exact arithmetic.** Go evaluates constants exactly. A typed constant
  must be representable at each step, or `go build` refuses the package, so
  for every package that compiles exact `Int` arithmetic gives Go's value.
  `/` truncates and `%` follows the dividend, as Go does for integer
  constants. `>>` is a floor division by a power of two. The final value
  must still fit `int64` where the translator uses it.
- **The proof.** The proved path already inlines a constant's value from
  `Program.consts`, so the proof needs no change: the interpreter and the
  translator read the same value.
- **The output.** The string translation writes `def X : T := v` with the
  computed value, since a spec that repeats the one before has no
  expression of its own.
- **Variables.** An unexported `var` that nothing changes may start at a
  constant expression. Without a type, an integer variable takes the type of
  its expression, which can be a typed constant's such as `int64`; the
  subset then accepts only a literal, which gives `int`.
- **Left out:** constants from later ones (Go allows any order), floats,
  runes, `&`, `|`, `^`, `&^`, `len` and conversions in constants, shifts
  by more than 512, and variables whose value is no constant expression,
  which depend on the order of package initialization.
- **Testing.** `tests/go/Consts.lean` checks both sides, and the
  differential generator writes constants with `iota`, the constant before
  and operators, which `go run` checks.
