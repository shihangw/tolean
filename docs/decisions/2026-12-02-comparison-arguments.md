# Comparison arguments after a `<`

**Status:** accepted · **Date:** 2026-12-02

Issue #208 showed that Tolean refused `f(a < b, c > d)`. TypeScript 6.0.3
reads two comparisons there, and so does JavaScript, so the refusal was a
gap and not a real ambiguity.

`tsc` reads type arguments after a `<` only when two things hold. The tokens
up to a `>` must parse as a list of types, and the token after that `>` must
pass a follow-token test (`canFollowTypeArgumentsInExpression`). The test
accepts `(`, a template, a binary operator, a line break, or a token that
cannot start an expression. It rejects `d`, so `tsc` reads comparisons.

## The decision

The parser guard before a `<` or `<<` now calls
`possibleTypeArgumentClose`. It looks for each `>` that could close type
arguments, as the old guard did, but it counts a `>` only when the token
after it passes the follow-token test. The guard does not parse types, so it
stays conservative. It refuses whenever some `>` could close a type list,
even if the tokens before it are not a type.

Two cases stay refused, and both need parentheses:

- A line break after the `>`, because the follow-token test passes there.
- `c >= d` after a `<`. The lexer gives `>=` as `>` then `=`, and `=` passes
  the test.

## The proof

The round trip needs the guard to pass on the printed tokens wherever it
passed on the source. The old guard read only brackets and a few operators,
so the proof compared token skeletons. The new guard also reads the token
after each `>` and its line break. `afterOK` now states the guard as
`closeObs` on the printed tokens. The parser-output proof gets it from the
source through `ObsLE`: the printer puts no line break inside an expression,
and dropping a line break can only make the follow-token test fail. No
theorem was weakened.
