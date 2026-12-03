# Project proofs use a fixed axiom policy

**Status:** narrowed

[#265](https://github.com/shihangw/tolean/pull/265) added project manifest
obligations. [#266](https://github.com/shihangw/tolean/pull/266) connected
additional bigint comparator statements to certificates.
[#284](https://github.com/shihangw/tolean/pull/284) added regression tests for
forbidden transitive axioms.

Tolean accepts project proofs of obligations whose statements it
generates. The project supplies a theorem in a separate Lean module, not a
replacement statement or a tactic string. The checker requires the theorem's
type to be exactly the named statement. It accepts only `propext`,
`Classical.choice` and `Quot.sound`, including dependencies of dependencies.
The project cannot add axioms to this list. In particular, a proof that uses
Lean's `sorryAx` must fail.

The first slice adds an `obligations` field to the project chain manifest.
Each entry names `spec`, `proof` and `module`. `chain check` imports the
module and checks the theorem with the fixed policy. Existing claims retain
their explicit axiom lists because claims describe project trust choices.
An obligation instead promises a proof within Tolean's policy.

The comparator slice generates statements for additional comparators on bigint
elements. Each statement binds the number model and the lexical scope, then
requires `Eval.Consistent` for the translated comparator. This means that the
comparator must be consistent on every finite input list. Its name contains
the source location, so a project cannot substitute another statement through
its manifest.

The certificate first tries the existing sort tactic against the constant
ordering. It then uses the supplied theorem if that attempt fails. Without a
supplied theorem, the generator currently attempts automatic proofs only for
a literal-zero comparator. Other shapes require a manifest entry. The sort
link theorem passes the resulting consistency proof to
`sortValues_sortWith`, so the function certificate still follows through
`program_sound`.

Generated output records each required statement. The chain checker reads
these records independently of the project's supplied proof list. It checks
either the supplied theorem or the certificate's consistency theorem, under
the same fixed axiom policy. A missing manifest entry cannot remove a
generated requirement.

## What step 18 leaves refused

Additional comparator shapes on other element types remain refused in this
slice. Obligations that capture generic types also remain refused. These
restrictions do not change the existing support for known key comparisons.
The mechanism does not serve `@decreases`, which remains refused here.

Step 18 is narrowed to these implemented slices. Other element types need a
corresponding certificate path for the new comparator forms. Generic captures
need type-parameter binders in generated statements. `@decreases` needs
generated termination obligations and a checked connection to recursive
calls, not just a manifest entry. These extensions are outside this plan's
step 18. Steps 23 and 25 of the [plan](../plans/pure-typescript.md#steps)
now schedule termination obligations and the broader comparator path.

Literal nonzero comparators remain refused because their consistency
obligation cannot hold, even on a singleton array. A consistent comparator
must compare each element with itself as equal. Interpreter seed 359337175
exposed this case: main refused the program, but the comparator extension
initially accepted it while the interpreter correctly gave no value.

Direct `NaN` and infinite comparator results are currently refused by the
translator, but those results do not by themselves violate consistency.
ECMA-262 `CompareArrayElements` normalizes a `NaN` comparator result to `+0`,
so a constant `NaN` comparator treats every pair as equal. A comparator may
also consistently return negative infinity, zero or positive infinity.
A constant infinite result is still inconsistent because it does not
compare an element with itself as equal.

CI seeds 326945034 and 326945742 exposed the unmodeled `NaN` case.
The current evaluator makes no claim for that case, so the translator keeps
it refused today. Step 25 must model the normalization before checking
consistency and ordering, and extend the evaluator and certificate proofs
to cover consistent infinite results. These are implementation gaps, not
permanent restrictions justified by implementation-defined sort order.
