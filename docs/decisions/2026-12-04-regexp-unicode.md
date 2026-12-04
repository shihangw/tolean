# Accept the RegExp flag u without i

**Status:** accepted · **Date:** 2026-12-04

This is a step of [#218](https://github.com/shihangw/tolean/issues/218). It
extends the [flags decision](2026-12-02-regexp-flags.md).

## Decision

The translator accepts the flag `u` on a regular expression literal when
the literal has no `i`. It refuses `u` with `i`, and it refuses property
escapes such as `\p{L}`. `u` dates from ES2015, which is the oldest target,
so every target has it. `Edition.lean` records it as `regexpUnicode`.

## Grammar

With `u`, the parser reads the pattern as code points (ECMA-262 §22.2.1
with UnicodeMode). A character past U+FFFF is one atom, so `/(?:😀+)/u`
repeats the whole emoji. `\u{…}` names a code point up to U+10FFFF, and
`\uLLLL\uTTTT` with a lead and a trail surrogate is one code point. The
grammar is stricter: an identity escape is only a SyntaxCharacter or `/`,
and `\-` only in a class. The parser refuses each such early error. A test
checks that every body that it accepts with `u` is valid in Node with `u`.

The lexer reads the flags after the body, but it checks the body with the
same grammar for every literal. It now accepts a body that either grammar
reads, and with `u` it reports the diagnostic of the grammar with `u`. The
translator then parses the body with the grammar that the flags select.

This is a decision, not just a detail. The lexer could instead check the
body against the grammar that the flags select. That would change the
round-trip proofs of the lexer, which state acceptance in terms of the body
alone. Accepting either grammar keeps those proofs. A body is still refused
when it does not fit the grammar of its own flags, by the translator instead
of the lexer. For example, the flagless `/(?:\u{41})/` now reaches the
translator, which refuses it with main's message, "invalid hexadecimal
regular expression escape", at the same position. The diagnostic now also
names the literal, as every translator refusal does. The fixture
`regexpBracedEscapeWithoutUnicode.ts` checks this.

## Matching

The model keeps positions as UTF-16 code unit indices. With `u`, a
character is read with CodePointAt (§11.1.4): a lead surrogate followed by
a trail surrogate is one code point of two units, and any other unit, a
lone surrogate too, is itself. Dot, `char` and `chars` nodes read whole
characters this way. Matching starts only at positions between characters,
because RegExpBuiltinExec advances `lastIndex` with AdvanceStringIndex by
code points (§22.2.7.2 and §22.2.7.3). After an empty match, `replace` and
`replaceAll` with `g` also advance by a code point. Every position that the
matcher reaches is then between two characters. So `^` and `$` with `m`
can keep reading the code unit next to the position, because a line
terminator is never a surrogate. Captures and GetSubstitution work on code
units as before, because GetStringIndex maps a character index to the same
unit index.

The parser builds the new nodes `char` and `chars`, over code points, only
with `u`. Without `u` it builds the same nodes as before, so every program
that main accepts translates to the same output.

## Why u with i and property escapes stay refused

With `u` and `i`, Canonicalize uses simple case folding
(§22.2.2.7.3), and property escapes use the Unicode property tables. Both
follow the Unicode version of the engine. So the same program could give
different results on two conforming engines, and no fixed table in the
model would match them all. This is the same reason that `i` needs an ASCII
pattern without `u`.

## Proofs

`compile_forward` covers the new nodes through `oneCode_forward` and
`oneChar_forward`. `replaceGlobalFrom` terminates with `advanceIn_le`. The
evaluator and the IR call the same model, so `program_sound` covers `u`
without a new statement.
