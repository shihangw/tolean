# More Record reads need no guard of their own

Tolean now certifies three more forms of string-keyed `Record` read
([#380](https://github.com/shihangw/tolean/issues/380)). Each one has a
proof that the read finds an own property or `undefined`, so none of them
weakens the claim that the
[decision on string-keyed records](2026-11-16-string-record-keys.md) makes.

## A safe key in a local

A local that is bound once to a key with a safe literal prefix is a safe
key:

```ts
const key = `item:${id}`;
return r[key] ?? 0;
```

The translation keeps the binding as a Lean `let`. The certificate's
`simp` call inlines it, so the read becomes `r[ofString "item:" ++ id]` and
`getKey_encRecord_of_prefix` applies as before. The analysis in
`Certify/Record.lean` records the local as safe until something binds it
again. A reassigned key is a new binding, so the analysis forgets it, and
`recordKeyLocalRebound.ts` checks that refusal. A local bound to a key that
starts a prototype name is not safe (`recordKeyLocalPrototypePrefix.ts`).
A safe local read inside a callback still needs a guard
(`recordKeyLocalInCallback.ts`), because the callback's lemma holds for
every environment and does not see the binding.

## A literal key alone

`r["apple"]` needs no guard when `"apple"` is not a name of
`Object.prototype`. `Eval.safeKeyLiteral` checks the literal against
`objectPrototypeNames`, which lists every member of `Object.prototype`
(ECMA-262 §20.1.3 and Annex B.2.2). Each certificate proves that check by
`decide` once for each literal. Then `getKey_encRecord_of_literal` and its
flattened form rewrite the read with no premise. The translator still
refuses a literal that names a prototype member, such as `r["toString"]`.

## A guard around an array callback

An `Object.hasOwn(r, k)` guard now covers the reads of `r[k]` inside the
callback of `map`, `filter`, `find`, `findIndex`, `findLast`, `some` and
`every`, when `r` and `k` are captured variables:

```ts
if (Object.hasOwn(r, k)) {
  return xs.map((x) => (r[k] ?? 0) + x);
}
```

The callback's lemma gets one premise for each guard that its reads need,
such as `hown0 : JSRecord.hasOwn r k = true`, stated over the lemma's
environment. The function's proof rewrites the call with the lemma, and
`simp_all` closes the premise from the branch condition. The callback runs
before the function returns, while `r` and `k` still hold the guarded
values, so the premise is the same fact that the branch proves. A callback
parameter that has the name of the key would shadow it, but the translator
refuses such shadowing. A callback that guards its own reads keeps a lemma
with no premise.
The guard also holds when the callback binds an index, as in
`xs.map((x, i) => …)`, or destructures a tuple, as in
`xs.map(([x, y]) => …)`, because the analysis forgets only the guards
that mention a name the callback binds
(`recordOuterGuardBinders.ts`).

A guard around a loop, a `reduce` or a sort comparator still does not
cover reads inside it (`recordOuterGuardLoop.ts`,
`recordOuterGuardReduce.ts`). The loop lemma is an induction whose
invariant every step must keep. Carrying the guard means adding it to that
invariant and proving each step preserves it. The generator does not write
that proof yet, so it refuses the read rather than state a premise it
cannot prove.

## What stays refused

- An unguarded read of a plain `Record<string, V>`, even with `?? d`.
  JavaScript can find an inherited member such as `toString`, which the
  record model cannot represent.
- `/** @tolean trusted */` on an inline type, a non-Record alias, or a
  stray `@tolean` comment, and a trusted Record built from an object
  literal, because the literal has a prototype.
- A key whose literal prefix starts a prototype name, such as
  `` `to${id}` `` or `"__" + id`, and a key with no literal at the start.

## Editions

`Feature.recordSafeKeyForms` records the first two forms. They need only
ES2015: `const` (§14.3.1), template literals (§13.2.8), string `+`
(§13.15.3) and `OrdinaryGet` (§10.1.8.1). `Feature.recordOuterGuard`
records the third, which needs ES2022 for `Object.hasOwn` (§20.1.2.13).

`recordKeyLocal.ts` and `recordOuterGuard.ts` are required certificates.
