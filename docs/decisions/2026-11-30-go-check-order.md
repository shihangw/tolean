# Go: the order of checks around calls and len

**Status:** superseded · **Date:** 2026-11-30

The record on [every order of evaluation](2026-12-23-go-any-order.md) replaces
this one.

The differential test (seed 589164818, on the CI of #329) found a function
whose translation panicked with `index out of range [1] with length 0`
where Go panicked with `index out of range [3] with length 0`. The
statement was `if v := int64(("é" + s[1])[len(s[3])]); …` with `s` empty.

## Go's rule

The Go specification ("Order of evaluation") fixes the order of function
calls, method calls, receive operations and binary logical operations, and
leaves the rest unspecified. gc evaluates the calls of an expression, and
`len` (and `cap` and `append`) of anything but a name, before its other
operands, left to right, and does the same inside their arguments. Checked
on go1.26:

- `s[1][len(s[3])]`, `t[1] + len(s[3])`, `t[1] + g(0, t[3])` and
  `1/z + len(s[3])` panic on the check inside the argument.
- `s[1] + s[3]`, `len(s[1]) + len(s[3])` and `(x + s[1])[t[3]]` panic left
  to right. Conversions are not moved. This record first said the same of
  string concatenation, which is wrong: see the follow-up.

The interpreter and the output test the checks left to right.

## The decision

`Pure.orderKnown` accepts a statement's expression when it has no index
check, so any order gives the same panic, or when, in each part, the checks
are either all inside the arguments of calls, `len` and `append`, or all
outside them. gc's order is then the interpreter's. `translateStmtExpr` and
`translateTopArgs` apply it to the expression of every statement and to the
arguments of a bound call. Values `a, b` keep `checkedOnce`, which allows at
most one check.

`translate_sound` is unchanged: the translator only refuses more, and the
proof takes the expression's translation from the new wrappers through
`translateStmtExpr_ok` and `translateTopArgs_ok`.

## Refused

A statement that mixes an index check inside such an argument with a check
outside one, such as `s[1][len(s[3])]`, `xs[0] + len(t[0])` or
`a / b + len(t[i])`. Modelling gc's order in the interpreter instead would
tie the semantics to one compiler's choice in an area the specification
leaves open.

The differential generator no longer divides or indexes inside the
arguments of a call or of `len`. `tests/go/EvalOrder.lean` holds the
regression.

## Follow-up: string operations (December 22, 2026)

The random differential test found a program that main accepted in the wrong
order (seed 583506589). In `G(ys[i], "a"+ss[j])`, gc checks `[j]` first, but
the interpreter and the output check `[i]` first. The bug was there before
the test found it.

gc turns concatenation, and `==`, `!=`, `<`, `<=`, `>` and `>=` on strings,
into calls of its runtime, and evaluates them with the other calls. Measured
on go1.26:

- An index before a string operation is checked after it in the arguments of
  a call or of `append`, in arithmetic, and in a comparison, such as
  `(ys[i] == 0) == (ss[j] == t)` or `ss[i] < "a"+ss[j]`.
- When gc inlines the called function, the arguments keep their order. The
  translator cannot tell what gc inlines, so it refuses both cases.
- `s == ""` only tests the length, so it stays in order. gc also compares
  with some other short constants inline, but how short depends on the
  processor, so those are treated as calls.
- A concatenation inside another one is part of it, and so is one directly
  under `==` or `!=`. `ss[i] + ("a"+ss[j])` and `ss[i] == "a"+ss[j]` check
  `[i]` first.
- The fields and elements of a literal, the values of `return a, b` and
  `a, b = c, d`, and the operands of `&&` and `||` stay in order.
- A slice bound comes before the string operations.

`Pure.orderKnown` now also runs two passes with string operations counted as
calls. The IR has no type on `==`, so it counts as a string comparison unless
an operand is `""` or clearly an integer, a boolean or a struct. The larger
translator, `tolean/Go/Translate.lean`, applies the same rule. Both only
refuse more programs than before.

### Literals in the arguments of a call, and `append`

Testing string operations with functions that gc does not inline showed more
wrong orders on main:

- In `G(ys[i], P{ys[j]}.V)` and `G(ys[i], P{ys[j]})`, gc checks `[j]` first.
  The [slice-assignment record](2026-12-01-go-slice-assign.md) accepted the
  first form because its measurement used a function that gc inlines, which
  keeps the order. The pass for literals now compares all the arguments of a
  call, so an index before such an argument is refused. The reverse,
  `G(P{ys[i]}.V, ys[j])`, has the same order in both cases and stays accepted.
- In `append(xs, ys[i], ys[j]+1)`, gc also checks `[j]` first. It reads
  `ys[i]` only when it stores it, after it has computed the other values.
  `Pure.appendKnown` refuses an element or a field before a computed value
  when both have checks. It looks at the source, because a conversion such
  as `int(ys[j])` also counts as computed and the IR does not keep it. The
  elements of a slice literal stay in order.
- In `append(xss[i], ys[j])`, gc checks `[j]` first. The first argument may
  not have an index when a later one does.

`tests/go/SliceSet.lean` and the fixed cases of the differential test hold
the regressions. The random generator writes no index before a later string
operation with a check of its own.
