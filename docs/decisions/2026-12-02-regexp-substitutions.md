# Expand dollar patterns in RegExp replacement

**Status:** accepted · **Date:** 2026-12-02

Tolean now expands the dollar patterns of a literal replacement string in
`s.replace(/(?:pattern)/, "template")`. The model follows GetSubstitution in
ES2024 §22.1.3.19.1 on UTF-16 code units. It refuses the references whose
meaning changed between editions. This is a step of
[#218](https://github.com/shihangw/tolean/issues/218), and it extends the
[RegExp decision](2026-11-14-regexp-subset.md).

## What the model expands

`getSubstitution` in `Spec/RegExp.lean` reads the template from left to right.
`$$` gives one dollar sign. `$&` gives the match, `` $` `` the input before it
and `$'` the input after it. `$n` and `$nn` give a capture. A capture that did
not take part in the match gives the empty string, as the spec requires for
an undefined capture. The subset has no named groups, so the spec keeps `$<`
as literal text. Any other dollar sign is literal too.

## Refuse the references that editions disagree on

ES2015 to ES2022 say that the result of `$n` or `$nn` is defined by the
engine when the index is larger than the number of captures. ES2023 fixed it:
a two-digit reference that is too large falls back to one digit, and a
one-digit reference that is too large stays literal. `$0` also stays literal
in ES2023, while older editions do not list it.

The first rule of the [plan](../plans/pure-typescript.md) needs the same
result in every edition that a target allows. So the translator refuses a
template with `$0`, `$00`, or a reference past the last capture. It also
refuses a two-digit reference such as `$12` when only one capture exists,
because ES2015 reads it as an undefined reference. A reference that names an
existing capture means the same in every edition.

The translator checks the template when it reads the literal. A dynamic
replacement string stays refused, because the check needs the text.

## Keep the proof unchanged

The evaluator, the interpreter and the Lean output call the same
`Regex.replaceFirst`. So `program_sound` covers the call through the existing
string-method case and needs no new lemma. Interpreter tests compare every
accepted template with Node and check that each unstable template is refused.
