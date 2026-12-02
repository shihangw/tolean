# TypeScript: array patterns in callback parameters

**Status:** accepted · **Date:** 2026-12-02

Step 27 of the [TypeScript plan](../plans/pure-typescript.md) asks for flat
array patterns in callback parameters, such as
`entries.map(([k, v]) => v)` ([#427](https://github.com/shihangw/tolean/issues/427)).
The parser did not read them before this change. It now reads an array
pattern as a callback parameter (`Param.pattern`), the interpreter and the
spec bind its names (`callbackEnv`), and the translator handles it as below.

## The decision

The element parameter of a callback may be an array pattern when the array
holds tuples. This holds for `map`, with or without the index, and for
`filter`, `find`, `some`, `every` and `reduce`. Each place of the pattern is a
name or a hole.

The output's function takes the tuple under the last name of the pattern.
Then one `let` per name reads its place, so `([k, v]) => e` becomes
`fun v => let k := v.1; let v := v.2; e`. Each `let` before the last binds a
name that differs from the parameter, so every read still sees the whole
tuple. The last `let` shadows the parameter with its own element.

The translator refuses these forms, each with its own message:

- a pattern on an array whose elements are not tuples;
- a rest element;
- a pattern with more places than the tuple has elements;
- a pattern for the accumulator of `reduce`, the index of `map` or a
  parameter of a sort comparator.

## Why the last name

A fresh name for the parameter would need a name that the body cannot see,
and the translator has no such name yet. The last name of the pattern is
new in the scope, because the translator declares it, so the parameter hides
no local that the body reads. The `let` that binds it comes last, so it
cannot hide the tuple from an earlier read.

## Proof

`declareCallbackParam_sound` proves the step once, for a name and for a
pattern. It says that the names are new in the scope, and that the output's
function binds what the interpreter binds from the argument. The proofs of
`map`, `filter`, `find`, `some`, `every`, `reduce` and `map` with the index
all use it, so `program_sound` covers the form.

The certificate printer now writes the pattern of a parameter, because the
kernel parses the source again and compares the trees. The certificate of
`every` on an array of tuples fails with or without a pattern, which
[#446](https://github.com/shihangw/tolean/issues/446) tracks.

## Not yet

The parser refuses an arrow whose pattern parameter has a return type, such
as `([k]): number => k.length`. Its probe for a pattern arrow looks only for
`=>` right after the closing parenthesis. Telling that colon from a colon
after an ordinary parenthesized expression needs a probe of its own.
