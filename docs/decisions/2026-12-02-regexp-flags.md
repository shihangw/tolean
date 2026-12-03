# Accept the RegExp flags g, i, m and s

**Status:** accepted · **Date:** 2026-12-02

Tolean now translates regular expression literals with the flags `m`, `s`,
`i` and `g`, each with a restriction that keeps the result the same in every
engine and edition. `u` and `y` stay refused. This is a step of
[#218](https://github.com/shihangw/tolean/issues/218), and it extends the
[RegExp decision](2026-11-14-regexp-subset.md).

## Flags live in the regular expression value

`JSRegExp.Regex` now holds a `Flags` record next to its pattern. `compile`
and `search` in `Spec/RegExp.lean` read the flags, so the evaluator, the
interpreter and the Lean output all call the same matcher. `program_sound`
covers the flags through the existing cases for literals, `test` and string
methods. The proof changes are a new lemma for the literal, `regexpLiteral_sim`,
and a hypothesis that `test` sees a regular expression without `g`.

## m and s

With `m`, `^` also matches after a line terminator and `$` before one
(ES2024 §22.2.2.6). With `s`, `.` matches every code unit (§22.2.2.7).
Both are cheap, because the matcher already had a case for each construct.
`s` was added in ES2018, so the translator refuses it for an older target.

## i only on ASCII patterns

Without `u`, Canonicalize (§22.2.2.7.3) maps a character to its uppercase
with the Unicode case tables of the engine. The tables grow with each Unicode
version, so a pattern with non-ASCII letters could match differently in two
engines that both follow the spec. A table generated from one version of
UnicodeData would fix one answer, and the first rule of the
[plan](../plans/pure-typescript.md) forbids that, because engines on other
versions would disagree with it.

The ASCII case is stable. Step 7 of Canonicalize keeps a character from 128
up when its uppercase is below 128. So such a character never canonicalizes
to an ASCII one, and it can never match an ASCII character of the pattern.
The model therefore uppercases only `a` to `z` and leaves every other code
unit alone. That gives the same answer as any engine, as long as each
character and class bound in the pattern is ASCII. The translator refuses
`i` on any other pattern, which includes `\s` because its class has
non-ASCII members.

## g only as the pattern of replace and replaceAll

With `g`, `test` and `exec` read `lastIndex` and write it back, so the same
literal object gives different answers on repeated calls. The model has no
object identity or `lastIndex`, so it refuses `g` there. RegExp.prototype[@@replace]
(§22.2.6.11) is different: with `g` it sets `lastIndex` to 0 first and then
replaces every match. A literal that is the direct argument of `replace` or
`replaceAll` is a fresh object that nothing else can see, so its `lastIndex`
does not matter. The translator handles such an argument separately and
refuses `g` on every other literal, including one bound to a variable.

The same reasoning holds for a literal that is the direct receiver of
`test`. Each evaluation of `/(?:a)/g.test(s)` makes a new object whose
`lastIndex` is 0, so the answer is fixed. Refusing it is a conservative
choice that keeps the rule syntactic and simple. A follow-up PR will lift it.

`replaceGlobalFrom` follows the loop of §22.2.6.11. After an empty match it
advances by one code unit, as AdvanceStringIndex does without `u`. Its
termination guard always holds on a match, because a match starts at or after
`lastIndex` and ends at or after its start. `replaceAll` needs ES2021, and
it is refused without `g`, because JS throws a `TypeError` there.

## u and y stay refused

`u` changes the pattern grammar and makes matching work on code points, so
it needs a second parser and matcher. `y` makes matching start exactly at
`lastIndex`, which needs the same state as `g` on `test`.

## Tests

Interpreter tests compare `test` with Node for every combination of `i`, `m`
and `s` on a set of patterns and inputs, including `\u212A` (the Kelvin
sign), `\u017F` (long s) and lone surrogates. They also compare `replace`
and `replaceAll` with `g` on patterns that match the empty string. Corpus
fixtures cover each refusal.
