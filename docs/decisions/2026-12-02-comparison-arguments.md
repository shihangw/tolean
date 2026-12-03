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

TypeScript rescans the closing `>`, and `>=`, `>>`, `>>=`, `>>>` and
`>>>=` cannot close type arguments. Tolean's lexer gives `>=` as `>` then
`=`, so the guard counts an `=` after a `>` as failing the follow-token
test. A `>` after a `>` already fails it. Thus `f(a < b, c >= d)` and
`f(a < b, c >> d)` read as comparisons, as in `tsc`.

The guard does not check that the `=` touches the `>`. The proofs see token
kinds and line breaks but not positions, and the printer's spacing between
words is not part of what they state. With a space, `tsc` reads
`f(a < b, c > = d)` as type arguments followed by `= d`. Tolean's parser
refuses that code at the `=`, because no expression starts with `=`, so
the guard does not need to.

A line break after the `>` stays refused, and this matches `tsc`. The
follow-token test passes on a line break, so `tsc` reads
`f(a < b, c >` and `d` on the next line as type arguments and reports a
missing comma.

## The proof

The round trip needs the guard to pass on the printed tokens wherever it
passed on the source. The old guard read only brackets and a few operators,
so the proof compared token skeletons. The new guard also reads the token
after each `>` and its line break. `afterOK` now states the guard as
`closeObs` on the printed tokens. The parser-output proof gets it from the
source through `ObsLE`: the printer puts no line break inside an expression,
and dropping a line break can only make the follow-token test fail. No
theorem was weakened. For the `=` rule, `EndStop` now also states that no `=`
follows an expression, because the parser would have read it as an
assignment.
