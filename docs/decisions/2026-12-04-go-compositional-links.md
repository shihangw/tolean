# Go: compositional printer links

**Status:** accepted · **Date:** 2026-12-04

Issue #454 found certificates that the Go certifier emitted but Lean
rejected. The earlier [index work](2026-12-02-go-index-link-lemmas.md)
kept these failures under the legacy proof to preserve existing working
certificates. Its enumerator recorded 56 failing certificate packages.
Emitting a theorem is not enough: every admitted certificate must compile.

## The decision

Both admission layers use one link proof. The generated tactic names stay
unchanged, so existing certificate text stays unchanged too. `go_link` and
`go_loop_link` are aliases of the compositional proof, not alternate
algorithms for particular shapes. Both admission layers also enforce the
loop branch limit described below.

The proof rewrites each Go operation with its own equation from
`ExprExt.apply`. The `go_construct` rewrite set contains the 27 successful
equations, but not the catch-all equation for unsupported operands. It does
not unfold the operation's whole match before the arguments have values.
This keeps the index lemma available when the slice is still encoded.

`sliceAt_map` says that reading an encoded slice encodes the native read.
The default-value version checks that the encoded native zero equals the
interpreter's zero. `sliceSet_map` does the same for a write. A field read,
another index or a Boolean branch can then consume that encoded result
without another split on the first index.

The two simplifier procedures propose these rewrites for mapped slices and
for literals of integers, Booleans, strings and nested slices. They recover
native literal data only to construct an instance of the general lemma.
The kernel checks the resulting equality. Literal recovery does not change
the evaluator, the encoder or admission.

The branch lemmas move result encoding and `some` through an `if`. The
state-binding lemmas compose individual bindings without opening a monadic
fold. The proof leaves a printed `foldlM` over a literal list folded, so a
two-iteration loop does not copy its step proof twice. The existing loop
lemmas connect the folds, and `go_fold` can name their common result.

`go_gen` recognizes native reads as well as optional list elements. When
two reads differ only in the syntax of a zero value, it checks definitional
equality before naming them together. An early reflexivity check closes
such goals before a tactic can split their structure.

Struct comparison uses `eqFields_nil`, `eqFields_cons` and `eqBasic` in
the main construct simplification pass. A comparison can then expose a
Boolean operand before `ExprExt.pure.apply` reduces. This also handles
inequality and comparisons in branch conditions. Native reads from
decoded loop environments need the same normalization as parameter reads.
`go_gen` now normalizes definitionally equal reads in hypotheses too.
The final simplification introduces field-equality premises before it
checks a compound inequality for contradiction.

## Scope and limits

All 56 formerly failing certificate packages
compile. In 51 of them the root now has an accepted certificate. The other
five already refused the root, but their helper's certificate used to fail:

- `D2BoolLitCallW0`, `D2BoolLitCallLoopW0` and
  `D2BoolLitCallRangeW0` pass a local nested literal to a helper that may
  index. The existing argument rule refuses the root.
- `D2BoolParamCallRangeW0` and `D2PtFieldParamCallRangeW0` call a helper
  whose weighted index depth exceeds the existing loop-call limit.

The review found another class outside the old enumerator. Four sequential
indexed Boolean state branches exhaust the default heartbeat budget in the
symbolic loop-step proof. The cost grows with the branches in one step,
not with the number of iterations. Even a loop with zero literal iterations
still generates that step proof.

Both admission layers now refuse a function if any loop step contains four
or more distinct indexed Boolean tests whose branch results bind state.
The rule inspects `letState` over an `ite` with a Boolean `sliceAt` condition.
It does not count bounds-check guards, and it counts repeated tests once.
It traverses the whole step, including nested branches. The refusal names
the proof-budget reason and #454. Callers remain subject to the existing
rule that every called function must have a certificate.

In the expanded enumerator, the new refusal removes exactly
`SequentialB{4,5,6}I{0,1,2,3,8}` from main's admission. These 15 roots
previously received failing certificates. The original 1,254 cases lose
no certificates. The three-branch cases still compile for all five
iteration counts. The rule does not attempt to predict Lean's exact cost
for every possible body; it defines a syntactic limit on this class.

The admission rules retain all earlier depth caps. The legacy layer keeps
its two-level type test. The second layer keeps three levels in a loop
body or before a string byte, two levels of Boolean or struct reads outside
a loop, one struct level in a loop, one struct level as a call argument,
and two weighted levels for calls from a loop. It keeps the weighted
two-level limit for functions that branch or loop. Local literals outside
a loop keep their one-level limit. Boolean literals outside a loop remain
outside the second layer unless legacy admission already covers them.
Repeated writes and reads of nested
slices after a write keep their existing refusals. The rules also retain
the exceptions that legacy admission already supplies.

The new lemmas have no mathematical depth cap. That alone does not show
that every larger combination fits Lean's elaboration budget. Raising the
caps would admit functions outside the current proof-tested fragment, so
it needs a separate admission change and wider tests. This change leaves
the `index3/uncovered` list and all `Refused:` regressions intact.
The package-wide `maxRecDepth 20000` setting for loops also remains.
Splitting the package IR into named chunks is still needed for #438.
No heartbeat setting is raised.

## Auxiliary statements

No existing theorem statement changes or disappears. The public Go and
TypeScript soundness statements and all generated link and certificate
statements are unchanged.

The new auxiliary theorems in `tolean.Go.Certify.Link` are:

- `default_list`, `default_bool`, `default_int`, `default_string`;
- `some_ite`;
- `bindState_nil`, `bindState_cons`;
- `sliceAt_map`, `sliceAt_map_default`, `sliceAt_eq_zero`, `sliceSet_map`.

The new auxiliary theorems in `tolean.Go.Certify.Tactic` are
`encExcept_ite`, `encExcept_ok` and `encExcept_error`. The operation
equations in `go_construct` already existed; only their use changes.
The existing `sliceAt_eq`, `getD_map_slice` and `dite_slice` statements
remain available for compatibility, but the new proof does not use them.

The new metaprogram helpers are `emptyLiteralAs`, `nativeLiteral` and
`nativeSlice`.
`linkSliceAt` and `linkSliceSet` are simplifier procedures, not trusted
evaluation rules. The tactic aliases and `go_gen` change implementation,
not theorem statements.

The review fix adds two admission helpers, `boolStateTests` and
`loopBranchRefusal`. It changes `go_simp_deep`, `go_deep_link_with` and
`go_gen`. It adds no theorem: the struct-field equations already existed
and now run in the per-construct simplification pass.

## Evidence

The enumerator previously reported 129 compiled roots, 591 refusals,
478 untranslated shapes and 56 known failing certificate packages. It now
reports 255 compiled roots, 611 refusals and 478 untranslated shapes across
1,344 cases. The five earlier extra refusal classifications are the
helper-only cases above, not a loss of admission. Lean checks all 397
emitted certificates. There are zero admitted-but-failing certificates,
and the tolerated-failure list is gone.

The 90 added shapes cover 60 struct comparisons and 30 sequential-branch
loops. All 60 comparisons compile, as do all 15 loops below the boundary.
With the new admission check temporarily disabled, all 15 loops at or
above the boundary exhaust the unchanged default heartbeat budget.

The enumerator uses a stable relative source path so its generated headers
can share the existing certificate cache. The cache still fingerprints the
toolchain, binary, Lean library sources, translation and certificate.
The first check compiles both files; a changed proof cannot reuse an old
success.

`tests/certificates/issue-454.go` restores the named regressions, including
`Bool2`, `BranchBoolInt2`, `HiddenBool`, `MixedBool`, `MixedStruct`,
`Lit2`, `LitBool` and `Pt2Loop`. It also covers `Lit2Loop`, `Pt2` and the
two-Boolean loop. Every function in the file must receive a theorem.
Empty Boolean slices and nested literals with leading or trailing empty
rows also have regressions. Empty rows do not carry a leaf type in `Val`,
so literal recovery takes that type from another row when it can.
`sliceAt_eq_zero` handles a literal made entirely of zero values.
`tests/go/Link.lean` rejects a wrong printed definition, a wrong index
zero and swapped branch results. It also checks the positive cases.
The new lemmas use no axioms beyond `propext`.

The indexed struct-equality reproduction is in `issue-454.go`.
`issue-454-branches.go` contains the four-slice reproduction with a
required refusal and the three-slice case with a required certificate.
The Lean tests also reject wrong equality results for equal and unequal
structs. The tactic's final alternatives must close every goal, so an
arithmetic simplification cannot prevent the Boolean proof from running.

The gates pass: `lake build --wfail`; the Go parser, translator and Lean
suites; all Go certificate regressions; the fixed five-program CI
certificate sample; and the runtime differential with seed 20261130
(100 programs, 307 functions and 1,213 calls). Go native and WebAssembly
outputs match for all 33 corpus packages. The TypeScript vitest suite
passes all 311 tests. The Go corpus check also requires
byte-identical translations and current committed certificates.
