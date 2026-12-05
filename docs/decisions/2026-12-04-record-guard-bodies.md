# Carry Record ownership into body proofs

An outer `Object.hasOwn(r, k)` guard now covers certified reads in
`for...of` and supported counted `for` loops. It also covers `reduce`
callbacks with expression or block bodies. Nested loops, nested callbacks
and callbacks inside loops use the same ownership fact.

The main branch already accepted block-body element callbacks and nested
element callbacks after #470. This change does not add another callback
representation or method-specific translation. The generic array callback
layer still handles their evaluation and soundness.

## Keep the guarded bindings unchanged

The analysis carries ownership across a body boundary only when the body
cannot replace the record or the key. A callback drops facts about its
parameters. A loop drops facts about its element and every name in its
changing state. This check covers every iteration, so an assignment after
a read also prevents an outer guard from justifying that read.
Narrowing an unrelated nullable or tagged value forgets only facts about
that binding, so the record's ownership fact survives.

The generated callback lemma takes each required ownership fact as a
premise. The loop lemma adds the same facts to its environment invariant.
The kernel checks that each step preserves the invariant. The enclosing
proof supplies ownership from the branch condition. This works for a
negated guard that returns early too.

The analysis does not prove soundness by itself. It chooses premises and
invariants for proofs that Lean must check. The existing `program_sound`
chain and the six headline theorem statements do not change.

## What remains refused

A changed record or key invalidates an outer guard. A local guard inside
the body may still justify a subsequent read. The translator already
refuses writes to Record properties, including writes through aliases.
It also refuses callbacks that change captured variables.

`while` loops have no supported translation, so this change does not
accept them. Callback blocks still cannot contain loops. Arbitrary sort
comparators remain refused by the existing comparator shape check.
These forms need their own translation and proof work, not an ownership
assumption that the generator cannot justify.

Unguarded dynamic reads remain refused, even with a fallback. An inherited
`toString` must never become an absent own property in the translation.
The other refusals in #380 remain unchanged.

## Proof interfaces and specification

No existing library theorem statement changes. The new
`Proof.decRecord_encRecord` lemma states that decoding the encoded fields
returns the original record when the field codec has that property.
Generated loop lemmas gain ownership conjuncts only when their reads need
an outer guard. Generated `reduce` lemmas gain the ownership premises that
other callbacks already used.

`Feature.recordOuterGuard` records ES2022 and `Object.hasOwn`
(ECMA-262 2024 §20.1.2.13). It also names loop body evaluation
(§14.7.4.3 and §14.7.5.7), block evaluation (§14.2), closures (§10.2)
and array callbacks (§23.1.3).

The required `recordOuterBodies.ts` and `recordOuterNarrowing.ts` fixtures
exercise the new forms.
The interpreter test compares them with Node on missing keys, own
prototype-name keys, inherited prototype members, empty arrays and
optional values. Reject fixtures cover property mutation, reassignment
before the loop and reassignment inside the loop.
