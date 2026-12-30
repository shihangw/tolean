# Go: `xs[i] = e` on an owned slice

**Status:** accepted · **Date:** 2026-12-01

Step 4 of the [Go plan](../plans/go-proofs.md) lists `xs[i] = e` among the
slice operations left to do. This record says when the proved path accepts
it. The rules below about the order of the checks are superseded by
[every order of evaluation](2026-12-23-go-any-order.md).

## The decision

- `xs[i] = e`, for a local slice `xs`, becomes `let xs := Go.sliceSet xs i e`.
  `Go.sliceSet` is `List.set` at a non-negative index. Go evaluates the
  operands of the index and the right side first, in the usual order, and
  only then tests the index and stores the value (Go specification,
  "Assignment statements"). The output does the same. Arithmetic index
  values, unary minus and fields of direct struct literals are evaluated
  first. For plain nested indices, it checks the divisors
  and indexes of `e` and then of `i`. It then tests the target index with
  `Go.sliceFault`, then sets the element. So a division by zero in `e` panics
  before an out-of-range target index does.
- The interpreter has the same rule (`Eval.setIndex`), and
  `Proof.setIndex_sound` shows that the code agrees with it.
- The list model is exact only when no other slice shares the array of
  `xs`. So `xs[i] = e` counts as a use that needs ownership, like
  `xs = append(xs, …)` (`Owned.check`, see the
  [append decision record](2026-11-30-go-append.md)). `xs` must not be a
  parameter. Nothing may read it except `len(xs)`, `xs[j]` and
  `return xs`. It may be given only a new slice.

## Counted loops over `len(xs)`

`for i := 0; i < len(xs); i++ { xs[i] = … }` is accepted. Go evaluates
`i < len(xs)` before each iteration, and the interpreter evaluates the bound
once, before the loop. The two agree because the body cannot change what the
bound reads, and this is proved, not assumed:

- `Eval.boundReads` gives `len(xs)` the reads `len` and `Eval.lenKey xs`,
  not `xs`. `Eval.countedBodySafe` refuses a body that assigns, declares or
  shadows `xs`, but allows `xs[j] = e`.
- `Proof.Bound.stmt_ok` shows that a body that the check accepts keeps the
  value of each name the bound reads, and keeps the length of each slice
  whose `len` it reads. `xs[j] = e` keeps the length because `Eval.setIndex`
  gives a list of the same length (`Proof.Bound.setIndex_slice`).
- `Proof.Bound.bound_rel` shows that the bound then has the same value, up
  to the contents of a slice that only `len` reads, and
  `Proof.Bound.counted_bound_fixed` concludes that an integer bound has the
  same value after each iteration as before it.
- This needs `len` to be the predeclared function. A package may declare its
  own `len`, so the interpreter and the translator refuse such a bound
  (`Eval.lenBuiltin`).

The `range` loop over `xs` stays refused. It walks the elements, not just the
length, so a set element would change what later iterations see.

## Refused

- `xs[i] = e` on a parameter, whose array the caller sees, or on a slice
  that another slice, call or struct may share.
- `xs[i] = e` in a `range` loop over `xs`, and in a counted loop whose
  bound reads `xs` other than through `len(xs)`, as in `i < xs[0]`. Both
  loops fix the names that their bound or slice reads
  (`Eval.countedBodySafe`).
- A counted bound that calls `len` when the package declares the name `len`
  (`Eval.lenBuiltin`).
- `xs[i] op= e`, `xs[i]++`, `xs[i].f = e`, `xs[i][j] = e`, and a
  statement with several targets.
- A checked value `e` together with other checked index forms that need eager
  or hoisted evaluation phases. These include conversions, unary plus,
  fields reached through another index and computations inside nested indices, as well as calls, `len`,
  `&&`, `||` and slice bounds when the existing order guard cannot keep
  their checks in gc's order.

## Follow-up: ordinary checks in the left index (#459)

Main CI on `5bc52aa` failed with differential seed `87532376`. The assignment
was `v187[v186[v185]] = 835 - v186[p1]`, with `v185 = 13` and two elements
in `v186`. The interpreter and output tested `[13]` first, but gc tested
`[p1]` first. This rule was wrong since #351 introduced index assignment.
The preceding main commit has identical Go code, so the TypeScript change
in `5bc52aa` did not cause it.

Go's specification fixes the order of calls but leaves ordinary operand
order open. gc evaluates the right side before the deferred checks of the
left index. For these deferred forms, the interpreter evaluates `[e, i]`, and `Pure.divisors`
orders the checks of `sliceSet` the same way. The target's own bounds check
still comes last. The shared IR evaluator and `Go.sliceSet` need no change.

This is not a blanket reversal of lexical call order. The proved path
refuses a checked right side when the left index has checks inside a call,
`len`, `&&` or `||`, even when both operands' checks are inside calls. The same guard
refuses a slice in the left index after a checked right side, even when
the right side also contains a slice. These forms need separate hoisting phases before they can be
accepted. The minimized corpus fixture `index_assign_order.go` runs against
Go, the interpreter, the IR and printed Lean in every differential run.

`translate_sound` and the package soundness statements are unchanged.
The auxiliary `Proof.setIndex_sound` now takes the translation and
evaluation of `[e, i]` instead of `[i, e]`.

### Review follow-up: binary logical operations (#460)

The first fix missed checked `&&` and `||` operations in the left index.
Go's order-of-evaluation rule gives these operations lexical order too.
For `xs[Pair{ys[13] == 0 && flag, 0}.I] = ys[j]`, gc tests `[13]` first,
but the first fix tested `[j]` first. Main had this case right.

`orderScope` now treats the operands of both logical operators as hoisted.
The assignment guard refuses them with a checked right side until the
lowering can preserve their lexical order. The ordinary expression guard
also refuses mixtures of hoisted logical checks and ordinary checks.
The runtime-backed regressions include the reviewer's exact function and
its `||` counterpart. The corpus keeps accepted cases with an unchecked
right side or an unchecked logical left side, so these do not regress.

The audit covers every expression that the Go translator emits. Unary `!`
only evaluates its one operand, so its analysis recurses without changing
the order. Go has no conditional expression. The translator does not emit
the shared IR's conditional, nullish, or proposition short-circuit forms,
and it refuses receive operations. `orderScope` now returns `none` for
unsupported IR constructors instead of assuming they have no checks.
Tests record this conservative result for `ite`, `coalesce`, `matchNull`,
`propAnd` and `propOr`. A translation that starts emitting these forms will
need to extend the analysis.

### Review follow-up: eager index values (#460)

The second review found that the first fix also reversed eager computations.
gc's `safeExpr` leaves addressable index operands in place but materializes
other index values before the right side. For `xs[ys[13]+0] = ys[677]`,
gc panics at `[13]`, not `[677]`. Division, conversions and dynamic struct
fields exposed the same mistake. Main had these cases right.

The evaluator now distinguishes arithmetic index values from deferred
indices. `Eval.indexFirst` recognizes an arithmetic expression at the root,
including parentheses. Its checks precede those of the right side. The
Go IR operation `sliceSetIndexFirst` records this order for `Pure.divisors`;
it prints the same `Go.sliceSet` call. Both modes check the final target
index only after both operands. The new auxiliary theorem
`Proof.setIndex_first_sound` covers the eager mode. The existing
`Proof.setIndex_sound` and public soundness statements are unchanged.

The deferred mode now also checks the original source expression.
`Pure.deferredIndex` admits only names, literals, parentheses and plain
nested indices when both sides have checks. Other eager forms need the
separate index-first mode or remain refused. A conversion may
disappear in the IR, so an IR-only test cannot enforce this rule.

The corpus compares the review's arithmetic, division and dynamic struct
reproductions against Go, the interpreter, the IR and printed Lean.
A runtime-backed refusal regression covers the conversion reproduction.
`go run ./ordercheck` from `tests/go` runs the review's complete 416-shape
matrix against Go, the interpreter and the IR. It allows refusals but
requires the original deferred case to remain accepted and requires zero
mismatches.

### Acceptance follow-up: unary minus and direct struct fields (#460)

Unary minus is equivalent to subtraction from zero, so it uses the existing
index-first lowering. A field of a direct struct literal also uses that
lowering because gc materializes the struct before the right side. This
recovers ordinary dynamic fields and logical-only struct operands when the
existing check-order guard accepts their order. Each recovered family has
four accepted runtime-backed cases: a failed index-value computation, a
failed right side, a failed target bounds check, and a successful store.
The existing eager proof covers them without a new evaluation phase.

The matrix now requires 105 accepted shapes out of 416, with zero
mismatches. It also requires the unary-minus and direct-struct regressions
to remain accepted. Unary plus is deliberately separate because gc can
erase it rather than materialize a value.

The computed nested index `ys[13 % (x+1)]` cannot use either complete-operand
order. With `x = -1` and `j = 677`, gc reports division by zero before the
right-side `ys[j]`. With `x = 20` and the same `j`, gc reports `[677]` before
the nested element check `[13]`. Runtime-backed refusal tests cover both
cases. Supporting this form needs an eager bound computation followed by a
deferred element check, not the existing single eager mode.

### Review follow-up: struct-comparison operands (#460, #462)

gc materializes the operands of struct `==` and `!=` before ordinary
surrounding checks. In `Target{ys[12], Atom{ys[13]} == Atom{0}}`, it checks
`[13]` first even though the `[12]` field comes first. The interpreter
evaluates fields in order, so this mixture must be refused until its
hoisting is modeled. This hole already existed on main. The direct-struct
recovery exposed it again after the earlier head had refused the checked
assignment.

The translator now marks each struct-comparison operand while its type is
still known. The Go IR's `structOperand` is an identity in the evaluator
and printer, but `orderScope` treats its checks as hoisted. Scalar equality
is unchanged. The marker propagates through nested comparisons, Boolean
operators, fields and literal elements, so the ordinary expression guard
also refuses the bad mixture outside index assignments.

The new auxiliary `Proof.structOperand_eval` proves that the marker does
not change a value. Existing theorem statements are unchanged. Runtime
regressions cover equality, inequality, reversed field order, a nested
comparison and a plain local declaration. The first two reproduce the
reported order mismatch; the others cover the guard's scope.

`go run ./ordercheck --struct` runs the reviewer's complete 460-shape
integer-first struct matrix. It requires 135 accepted shapes and zero
mismatches. The original 416-shape matrix still requires 105 accepted
shapes and zero mismatches. Mixed checked struct-comparison operands are
another refused family tracked by #462.

### Final scope and prefix recovery (#460, #462)

The global guard now accepts hoisted checks followed by ordinary checks.
`orderJoin` refuses only an ordinary check before a later hoisted one.
Each child scope must pass this test before `orderHoist` combines its checks.
This recovers the reviewer's ordinary `BoolFirst` declaration across all
four inputs: success, either check failing and the alternate successful
field values. The reversed-field-order comparison and the original checked
logical assignment cases now have accepted regressions instead of refusal
tests. These tests compare Go with the interpreter, IR and printed Lean.

The ordinary expression `ys[13] + Atom{ys[j]}.V` exposed a separate hole
that already existed on main. gc materializes the selected literal before
the earlier scalar operand. The existing analysis handles this context
without a new IR marker or a new lowering phase. `orderScopeAt` runs first
with the existing lexical-operation markers, then again with the fields of
selected direct literals treated as hoisted. Both passes must succeed.
Marking every struct as hoisted in a single pass is unsound because gc can
still evaluate a later call before an earlier literal's ordinary checks.
The two passes retain that distinction. An unselected declaration literal
does not acquire this extra marker.

Two runtime-backed ordinary-expression regressions refuse the reported
expression and a nested arithmetic version. The ordinary-declaration matrix
from the review is committed as `go run ./ordercheck --ordinary`. It checks
the same 460 shapes with `v := int(left) + int(right)`. The required counts
are now 141 accepted of 416 assignments, 168 of 460 struct assignments and
189 of 460 ordinary declarations. Every matrix requires zero mismatches.
The previous ordinary baseline accepted 148 with 11 mismatches, so this
round gains 52 correct accepted cases at the recorded input. It recovers
54 previously refused cases. Two previously matching observations now
remain refused because slice and computed-index element checks need a
separate phase from literal materialization.

Ordinary checks before selected-literal materialization, or before lexical
operations, remain refused when these guards cannot establish their order.
The remaining families stay with #462. This is the last scope expansion
for #460; further holes that predate this PR belong to that follow-up.

### Call-argument boundary correction (#460)

Superseded: the measurement below used a function that gc inlines. See the
follow-up on string operations in the
[check-order record](2026-11-30-go-check-order.md).

The materialization pass must not compare the ordinary checks of one
function argument with selected-literal checks in another. gc evaluates
`Sum(ys[i], Atom{ys[j]}.V)` in argument order. The previous guard refused
this function even though main accepted it correctly.

For IR function calls, the materialization pass now checks each argument
before it combines their summaries. The lexical-operation pass still
compares all arguments, so a later nested call cannot pass an earlier
ordinary check. A materialization conflict within a single argument is
still refused. Both negative cases have Lean tests.

Four accepted runtime-backed inputs cover both successful sums and either
argument failing. Every differential run compares them with Go in the
interpreter, IR and printed Lean. The three committed matrix counts stay
141 of 416, 168 of 460 and 189 of 460, with zero mismatches. The separate
12-case call-field probe accepts all 12 with zero mismatches, so it recovers
the eight cases that main accepted.

This follow-up changes no theorem statement. Across the PR, the auxiliary
`Proof.setIndex_sound` statement did change: its operand evaluation premise
uses `[e, i]` instead of `[i, e]`. The public soundness statements remain
unchanged. The pre-existing slice-literal materialization hole stays in
#462 and is not changed here.

## Follow-up: calls and computed nested indices (#462)

Three families are accepted again. gc evaluates calls first, then arithmetic
index values, then the rest of the right side, then the element checks of a
deferred index. So one of the two complete-operand orders is right when:

- the index is a call of a function or of `len`, as in `xs[Id(ys[i])] = e`.
  The index comes first.
- the right side is such a call and the index is arithmetic with no call,
  slice, logical operation or comparison, as in `xs[ys[i]+1] = Id(ys[j])`.
  The right side comes first.
- the index reads an element at a computed index that cannot panic, as in
  `xs[ys[i+1]] = e`. The right side comes first.

`Eval.indexFirst` now takes the program and both operands. The program tells
a call from a conversion. No theorem statement changed, because the proofs
hold for either order. The matrices now accept 228 of 416 and 200 of 460
assignments, up from 141 and 168, and the ordinary matrix still accepts 189,
with no mismatches. A separate run of 990 other shapes on nine inputs
accepted 717 with no mismatches.

These families stay refused when both sides have checks:

- **Conversions.** gc erases `int(ys[i])` when `ys` has `int` elements and
  computes `int64(ys[i])` early. The interpreter has no types to tell them
  apart. Unary plus is outside the proved subset.
- **Computed nested indices that can panic**, such as `ys[13 % (x+1)]`, need
  an order in which the right side comes between two parts of the index.
- **A slice in the index with an element check after it**, such as
  `ys[i:][0]`, needs the same.
- **A right side with both kinds of checks**, such as `ys[j:][0]`, after an
  arithmetic index. The index comes between them.
- **Literals reached through an index**, such as `[]P{P{…}}[0].I`, and
  indices that mix calls with ordinary checks.

## Follow-up: logical values and slice bounds on the right (#462)

Two more families are accepted. Neither needs a new order, only a better
choice between the two that exist:

- **`&&` or `||` on the right of an arithmetic index**, as in
  `xs[ys[i]+1] = ys[j] == 0 && ok`, also under `!`. gc evaluates these with
  the calls, so the right side comes first. `Eval.isHoisted` says which
  values these are.
- **A slice bound on the right of an index whose checks are all in calls or
  logical operations**, as in `xs[f(ys[i])] = ys[j:][0]`. gc evaluates the
  calls of the index before the bound. `translateIndexFirst` accepts this
  when each operand is in a known order by itself.

An arithmetic index with a slice bound on the right stays refused: gc tests
the bound, then the index, then the element.

The assignment matrix now accepts 255 of 416, up from 228. The other two
still accept 200 and 189 of 460. None has a mismatch. The families listed as
refused above stay refused.

### A wrong order for struct comparisons, found on main

Testing the two families showed that main accepted some programs in the
wrong order. In `return E{B: ps[i] == ps[0]}.N + f(ys[j])`, gc checks `[j]`
first, but the interpreter and the output check `[i]` first. The same holds
for `&&`, `len` or a slice bound after the comparison, in any statement. It
also holds for a selected literal after a bare comparison, as in
`(ps[i] == ps[0]) == E{B: ps[j] == ps[0]}.B`.

The cause is that `orderScope` counted every operand of a struct comparison
as hoisted. gc has a level in between: it evaluates calls, logical
operations and literals first, then other operands of struct comparisons
such as `ps[i]`, then the remaining checks. A literal operand such as
`P{ys[i]}` belongs to the first level.

`orderKnown` now also runs both of its passes with the non-literal operands
counted as ordinary. All four passes must succeed, so a comparison of `ps[i]`
is accepted only after every hoisted check and before every ordinary one.
The translator refuses more programs than before and accepts no new ones
because of this rule. The three matrices keep the counts above.

## Follow-up: one statement for each step (#462)

The forms that stayed refused above need an order in which the right side
comes between two parts of the index. No choice between the two operand
orders gives that. gc 1.26.5 runs the checks of `xs[i] = e` in four steps:

1. calls, slice bounds, `&&` and `||`, of the index and then of `e`;
2. arithmetic, and struct or slice literals, in the index;
3. the rest of `e`;
4. the element checks left in the index, then the target's own check.

When neither operand order is right, `Eval.splitWrite` now rewrites the write
as one statement for each step. `xs[ys[a:][0]] = zs[j]` becomes
`index'1 := ys[a:]; xs[index'1[0]] = zs[j]`. Go names have no `'`, and each
number is used once in a function, so the new names are never equal to
others. `Eval.funcDecls` applies the rewrite, so the interpreter and the
translator read the same statements and the soundness theorems hold as
stated. The rewrite itself is part of the interpreter's specification of gc,
so it is tested, not proved, like the order rules before it.

A write keeps its form when evaluating one whole side and then the other is
already gc's order. This matters for more than readable output. A step such
as `index'1 := xs[a:]` is a second name for the array of `xs`, so the
ownership check would refuse `xs[xs[a:][0]] = 9`, and a function with steps
gets no certificate.

The rewrite gives up on a form whose step is not known. The older guards then
decide, as before.

**Conversions.** gc drops a conversion that does not change the type. It
checks `int(ys[i])` in step 4 when `ys` holds `int`, but in step 2 when `ys`
holds `int64`. The rewrite always puts a conversion in step 2, and the
translator, which has the types, refuses it when the type stays the same
(`Pure.keepsType`). The subset translates `type M int` as `int`, so it also
refuses `int(ms[i])` for a slice of `M`, although gc computes that early.

The matrices now accept 378 of 416 and 316 of 460 assignments, up from 255
and 200. The ordinary matrix still accepts 189 of 460. Separate runs compared
other shapes, among them calls that panic, mixed calls and arithmetic, and
conversions, with Go on nine inputs each. None had a mismatch.

Still refused when both sides have checks:

- a conversion of an element in the index that keeps its type, and unary
  plus, which is outside the proved subset;
- a comparison of structs next to other checks, and `==` between two values
  that are not literals, which may be such a comparison;
- a literal read through an index, as in `[]P{P{ys[i]}}[0].V`;
- a right side that no order rule covers by itself, such as
  `ys[j] + P{ys[k]}.V`.

Each has a simple rewrite in the source: give the index or the value its own
variable.
