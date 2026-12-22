# Go: compositional printer links

**Status:** accepted · **Date:** 2026-12-04

> The failures that this record lists under "Remaining admitted failures" are
> fixed. See [Prove a long body one statement at a time](2026-12-21-go-statement-joins.md).

Issue #454 found certificates that the Go certifier emitted but Lean
rejected. The earlier [index work](2026-12-02-go-index-link-lemmas.md)
kept these failures under the legacy proof to preserve existing working
certificates. Its enumerator recorded 56 failing certificate packages.
Emitting a theorem is not enough: every admitted certificate must compile.

## The decision

Both admission layers use one link proof. The generated tactic names stay
unchanged, so existing certificate text stays unchanged too. `go_link` and
`go_loop_link` are aliases of the compositional proof, not alternate
algorithms for particular shapes. Neither admission layer adds a refusal.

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

Sequential statements also compose before the proof opens the next
statement. `exec_letState_link` projects a completed branch's changed
locals into an encoded state. Its successful arms join under the value
constructors. Only then does `resume` apply the continuation.
`resume_congr` tells the simplifier not to inspect that continuation while
the branch is still symbolic.

`exec_bind_link` does the same for a helper call. `callState` binds its
return value, or records its panic, before the next statement runs.
The proof keeps native `Except.bind` folded until its argument has a
value. The two sides then agree statement by statement rather than after
splitting the product of their successful paths. Bounds failures still
end the step, but ordinary branch conditions stay inside encoded values.
This works for any condition syntax, including aliases and negated reads.
It does not yet join arbitrary state tuples or mixed successful and
failing results without duplicating their continuations.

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

The review found that copying a continuation across sequential successful
branches exhausted the default heartbeat budget. The number of bare
Boolean slice reads did not measure this cost. Negation, comparisons,
aliases and inlined helper calls could all expose the same path product.
The attempted count-based refusal also removed working certificates when
the counted branches were unreachable.

The compositional statement lemmas replace that refusal. `boolStateTests`
and `loopBranchRefusal` are gone, and both admission layers have their
original rules. Four through six sequential branches now compile at all
five tested iteration counts. Dead arms do not create proof paths because
the ordinary construct simplifier folds their constant conditions.
The exact `DeadFalse4` and `DeadElse4` reviewer reproductions again receive
certificates, as they do on main. No function loses a working main
certificate in the expanded checks.

### Remaining admitted failures

[Issue #481](https://github.com/shihangw/tolean/issues/481) tracks three
remaining proof-scaling classes. The functions remain admitted, but their
certificates exhaust the default 200,000-heartbeat budget. A rejected
certificate is an incomplete proof, not a wrong proof.

The final fix round tried conditional-product normalization and a root
proof that kept successive folds folded. The product prototype moved the
multi-local boundary but still failed the requested grid. The root
prototype still exhausted the budget. Neither partial change is included.
The proof and admission code remain unchanged from `9a333b6`.

The new enumerator families use two iterations per loop and test every
branch count from one through ten:

| Shape | Compiles on this head | Emits a failing certificate |
| --- | --- | --- |
| One updated local | 1 through 10 branches | None in tested range |
| Two or three updated locals | 1 and 2 branches | 3 through 10 |
| Division in a branch arm | 1 through 6 branches | 7 through 10 |
| Division helper called inside an arm | 1 through 5 branches | 6 through 10 |
| One loop with successful scalar branches | 1 through 10 branches | None in tested range |
| Two or three sequential loops | 1 through 4 branches per loop | 5 through 10 |

On the main baseline `244f4b1`, one branch compiles in each family and two
is the first measured failure. Both versions were checked on all 80
cases. Main compiles eight and rejects 72 certificates. This head
compiles 43 and rejects 37. All eight passing baseline controls remain
compiled.

The intended fix must link the entire changed-state tuple as one typed
result. It must preserve a joined `Except` result through panic-capable
arms, so the continuation is proved once for an arbitrary successful
state. The outcome relation must also preserve early returns. The
function-level proof must rewrite with each proved loop lemma and name
the common fold result before opening the next continuation.

There is no new count-based refusal, budget increase or admission change.
The final round adds no auxiliary lemma or theorem statement.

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

The statement-composition fix adds the definitions `resume`, `branchState`
and `callState`. Its auxiliary theorems are:

- `resume_none`, `resume_error`, `resume_ok`, `resume_ite`,
  `resume_some_ite`, `resume_congr`;
- `branchState_normal`, `branchState_panic`, `branchState_ite`,
  `branchState_some_ite`, `exec_letState_link`;
- `callState_ret`, `callState_panic`, `callState_ite`,
  `callState_some_ite`, `exec_bind_link`;
- `ite_ok`, `ite_int`, `ite_ret`, `ite_set`, `ite_bind_except`,
  `except_bind_ok`, `except_bind_error`, `foldRanM_some_ite`.

The new tactic `go_comp_link` tries this composition before the existing
index and control-flow normalization. `go_deep_link_with` invokes it for
both admission layers. The earlier struct fix also changes `go_simp_deep`
and `go_gen`, but it uses existing struct-field equations. The attempted
admission helpers `boolStateTests` and `loopBranchRefusal` are removed.

## Evidence

The enumerator previously reported 129 compiled roots, 591 refusals,
478 untranslated shapes and 56 known failing certificate packages. The
expanded check now covers 1,568 cases: 457 compiled roots, 596 refusals,
478 untranslated shapes and 37 admitted-but-failing cases tracked in
#481. Lean accepts 599 complete certificate packages. The five extra
refusal classifications are the helper-only cases above, not a loss of
admission. There are zero unexpected failures and zero lost required
roots. The complete check runs in two shards under the existing timeout.

The 234 added shapes cover 60 struct comparisons, 30 sequential-branch
loops at five iteration counts, and 144 condition combinations. The latter
cross eight condition kinds with one through six branches and three
reachability forms: a live body, `if false`, and the dead arm of `if true`.
The condition kinds are direct Boolean reads, negation, equality to true,
equality to false, integer comparisons, aliases, helper calls and mixed
conditions. All 234 roots must compile. The enumerator fails if admission
refuses one of them, so a helper-only certificate cannot hide a regression.

The final review adds 80 scaling cases: one through three updated locals
at ten branch counts, ten panic-capable cases, ten helper-arm cases, and
one through three loops at ten branch counts. Of these, 43 compile and
37 have the measured heartbeat rejection. All 80 must retain a root
theorem in the manifest. Together with the earlier families, this gives
314 required roots and zero admission losses.

The finite test allowlist names the 37 failures explicitly. It is not an
admission rule. A different error, a failed translation, a refusal or a
newly successful proof fails the check. Unit tests check the family sizes
and reject unrelated error signatures. The four reviewer reproductions
are in `issue-481-state.go`, `issue-481-panic.go`,
`issue-481-helper-arm.go` and `issue-481-loops.go`. Their entries in
`expected-failures.tsv` require certificate rejection under #481, while
their manifests must still contain every root theorem.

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
The index lemmas use no axioms beyond `propext`. The statement lemmas
depend at most on `propext` and `Quot.sound`, which the recursive
interpreter already uses. No axiom is declared.

The indexed struct-equality reproduction is in `issue-454.go`.
`issue-454-branches.go` requires certificates for the original four-slice
reproduction, all eight admitted-but-failing reviewer variants and both
dead-arm admission regressions. It also keeps the three-slice case.
The Lean tests reject wrong equality results for equal and unequal structs,
swapped state branches, a wrong continuation and a discarded panic.
The tactic's final alternatives must close every goal, so an arithmetic
simplification cannot prevent the Boolean proof from running.

The gates pass: `lake build --wfail`; the Go parser, translator and Lean
suites; the certificate regressions with the four explicit #481 expected
rejections; the two enumerator shards; and the fixed five-program CI
certificate sample. The earlier runtime differential with seed 20261130
checked 100 programs, 307 functions and 1,213 calls. Fresh Go native and
WebAssembly outputs match for all 33 corpus packages. The TypeScript
vitest suite passes all 311 tests. The Go corpus check also requires
byte-identical translations and current committed certificates.
