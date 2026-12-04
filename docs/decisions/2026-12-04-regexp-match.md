# Model String.prototype.match as an array, without index and groups

**Status:** accepted · **Date:** 2026-12-04

This is a step of [#218](https://github.com/shihangw/tolean/issues/218). It
builds on the [flags decision](2026-12-02-regexp-flags.md) and the
[u decision](2026-12-04-regexp-unicode.md).

## Decision

The translator accepts `s.match(r)` (ECMA-262 §22.1.3.13), where `r` is a
regular expression literal or an alias to one. `Edition.lean` records it as
`regexpMatch`, from ES2015. The result has the type
`Array<string | undefined> | null`, and the Lean output is
`JSRegExp.Regex.stringMatch r s : Option (List (Option JSString))`.

- Without `g`, the result follows RegExpBuiltinExec (§22.2.7.2): `null`
  when no match is found, or the matched text followed by one element per
  capture, with `undefined` for a capture that did not take part.
- With `g`, the result follows §22.2.6.8: every match, or `null` when there
  is none. After an empty match the search moves on by AdvanceStringIndex
  (§22.2.7.3), by a code point with `u`.
- `y` and `g` with `y` behave as for `replace`. Like `replace`, `match` takes
  `g` and `y` only on a direct literal argument, a new object whose
  `lastIndex` is 0. On an alias these flags stay refused.

## Index, input and groups are refused

A match array in JS also has the properties `index`, `input` and `groups`.
The model leaves them out: the result is a plain array, so reading
`m.index` is refused with a message that names the property. `groups` is
always `undefined` here, because named groups are refused. `index` and
`input` would need a record type with array behavior, which the type
system does not have. A program that needs the position can capture the
text before the match and take its length.

## One type for g and non-g

The element type is `string | undefined` with and without `g`, as in the
TypeScript library (`RegExpMatchArray` is an array of `string`, but its
captures can be `undefined` at run time). With `g` no element is
`undefined`, but the type does not depend on the flags, so the spec and
translator have one definition for both. Reads use `??`, a test, or
`?.[i]`. Indexing an array whose elements are `T | undefined` gives `T |
undefined`; the IR flattens the two layers of `Option`, and the lemma
`eval_flattenIndex` shows that this does not change the value.

## One search

`Regex.matches` gives the list of matches of a regular expression: every
match from index 0 with `g`, otherwise the first one. `Regex.replace` and
`Regex.stringMatch` both use it, so there is one search loop
(`matchesFrom`, sharing its termination measure with `advanceIn`), and
replacement and `match` cannot disagree on where matches are.

## Certificates

A certificate links the IR's `match` to `Regex.stringMatch` with the lemma
`Eval.regexpMatch_regexp`, which states that the evaluator's result is the
encoding of `stringMatch` at `Array<string | undefined> | null`. The link
tactic splits on the result of `stringMatch`, as it splits on a list
element, and it splits a flattened read `(xs[i]?).join` and a read of a read
`xs[i]?.[j]` from the innermost lookup outward. The fixtures
`corpus/certify/accept/regexpMatch.ts` and `nestedOptionalIndex.ts` require
these certificates.

A split can leave a branch whose evaluator steps have not reduced: when a
match result is `null`, `m ?? []` feeds `[]` to a callback or a loop. So
`link_tac` runs its evaluator reduction (`link_reduce`) and its callback
normalization (`callback_calls`) again after the element and result splits,
for every consumer, and then splits what that exposes. Array methods go
through the generic callback layer of `Spec/Array.lean`, so this holds for
expression and block-body callbacks alike. `elementAt_nil` and `elementAt?_nil` read an index of `[]`.
`regexpMatchConsumers.ts` requires certificates for `??`, ternary and `if`
consumers with `map`, `filter`, `reduce`, `for...of`, `length` and indexing,
including block-body callbacks.

Decoding a nested argument, such as a field of type
`Array<string | undefined> | null` or an array of optional arrays, needs
the round-trip side conditions of each layer. `simp` discharges side
conditions only to a fixed depth, so the classes `RoundTrip`,
`NeverUndefined` and `NeverNull` carry them, and instance search builds
them for any nesting.

## Not in this step

Callback replacement, `matchAll`, `RegExp.prototype.exec`, `g` and `y` on
aliases (which need `lastIndex`), `i` on non-ASCII patterns, `u` with `i`,
property escapes and lookaround remain refused.
