# Plan: prove the Go translator

**Status:** in progress · **Date:** 2026-11-09

The TypeScript translator is proved for every program it accepts. The Go
translator is proved only for pure functions: those that take and return
`int`, `int64`, `bool` and `string` values, and whose bodies declare and
assign locals, read the package's literal constants and unchanged variables,
use types declared over a basic type, build and change structs of those
values, build, index and take the length of slices of them, test with `if` and `switch`, and return. The [Go guide](../go/README.md)
describes that part. Everything else still goes through the older string
translation in `tolean/Go/Translate.lean`, which Lean cannot reason about,
because it builds text with `partial def`.

This plan moves the rest of the Go subset onto the proved path, one
construct at a time, until the string translation can be deleted. It is
step 5 of the [shared core plan](shared-core.md), and it uses the state and
exception pieces that step 3 of that plan adds to the IR.

## The rules for every addition

Each construct keeps the rules that TypeScript's do.

1. **The Go specification defines the behavior.** The interpreter in
   `tolean/Go/Spec/Eval.lean` follows the section that defines the
   construct, and a comment names it. Behavior that depends on the platform
   or the scheduler stays refused.
2. **The translation sees every change to state.** A value that two names
   can reach, such as the target of a pointer or the backing array of a
   slice, changes only where the translation can see the change.
3. **The proof covers it.** Each construct extends `Pure.lean`, the IR and
   its evaluator, and the interpreter, so that `translate_sound` holds for
   programs that use it.

## Local maps

Ordinary translation keeps a list of writes, newest first. It counts each
key once for `len`. A local struct can hold maps if each field starts with a
fresh map. Copies stay refused because a copy would share those writes.
Iteration stays refused because Go does not specify the order. Certificates
need a model of lookup and update in the interpreter and a proof that the
list gives the same result, including the zero value for a missing key.

## Local pointers

Ordinary translation gives each local pointer a struct of its own. A method
that changes its receiver returns the new struct after its results. This is
correct because no second name can reach the struct: a copy of the pointer is
refused, a function can return only a new struct, and an interface argument
runs with the struct as its whole state. Certificates need an interpreter that
models addresses, and a proof that a program without copies gives the same
result as this translation.

## Local slices

Ordinary translation writes an element with `Go.indexSet`, which returns a new
list. This is correct because the written slice has one name: a syntactic check
over the whole function refuses a write when any statement could share the
slice. A certificate for element writes already covers a fresh local slice in
the proved subset. To certify the rest, the interpreter needs slices with a
backing array, and the check needs a proof that no other name reaches it.

## Function parameters and generic functions

Ordinary translation gives a function parameter a pure Lean function type, and
gives a generic function a type argument. The IR has neither: certificates need
a function value in the interpreter, limited to named functions at first, and
type variables or a separate copy of the function for each type.

## What to add

A construct leaves these tables when the proved path translates it, and the
Go guide documents it from then on.

### Values and types

| Go | Lean | Refused |
|---|---|---|
| Done: a `const` built with `iota`, earlier constants and the operators `-`, `!`, `+`, `-`, `*`, `/`, `%`, `<<`, `>>`, comparisons, `&&` and `||`, specs that repeat the one before, and an unexported `var` whose value is such a constant expression ([decision](../decisions/2026-12-06-go-constant-expressions.md)) | The value, exact as Go computes it, inlined on the proved path and written as a `def` | A constant from a later one, a float, rune or other constant, `&`, `|`, `^`, `&^`, `len` and conversions in a constant, and an untyped `var` from a non-literal integer expression, whose type may be a typed constant's |
| An exported `var`, and a `var` whose initial value is no constant expression | A `def` | A call of a function that assigns a package-level `var` inside an expression, whose order against a read Go leaves unspecified; a package where a function that assigns one is not on the proved path, while a reached function uses one ([decision](../decisions/2026-11-29-go-package-state.md)) |
| Done: a conversion of a string to a named type over `string`, and a named type over another named type ([decision](../decisions/2026-12-05-go-named-type-chains.md)) | `abbrev`; the conversion is its operand | An integer converted to a string type, a cycle of types, and methods on a named type of a basic type |
| Later: a named type over a composite type, such as `type Pair [2]int` or `type Q P` for a struct `P` | Needs arrays, and struct identity under a second name | Refused until then |
| Done: `==` and `!=` on structs, as `decide (p = q)` on a structure that derives `DecidableEq`; a keyed literal that leaves out fields, in field order, with zero values for the rest; and `var s S` without a value, as the code of `S{}` ([decision](../decisions/2026-11-26-go-structs.md)) | The structure with the zero value of each field | |
| A struct with a field outside `int`, `int64`, `bool` and `string`, a keyed literal that reorders fields, and an assignment to a nested field | A structure, and `{ s with f := e }` for an assignment to a field | Embedded fields, and a struct that a pointer can reach |
| Done: `error`, `errors.New` and `fmt.Errorf` with a literal format that starts with `%w`, and `==` or `!=` with `nil` ([decision](../decisions/2026-12-05-go-errors.md)) | `Option GoError`, as today; `Go.isNil` for a comparison with `nil` | Other uses of `fmt` and `errors`, comparing two errors that are not `nil`, package-level sentinel errors, and errors in struct fields or slices |

### Statements and loops

| Go | Lean | Refused |
|---|---|---|
| `for i := a; i < b; i++`, at any position, with bounds of literals, locals, `len` and `+`, `-`, `*` | A same-type integer list computed once from the bounds, lowered through the [shared loop core](../decisions/2026-11-22-shared-loop-core.md) to `Body.fold`. The bound must not refer to the counter and must stay unchanged by the header update and the body. Unlabeled `break` and `continue` in the body, also inside an `if`, a block or a switch, are proved; the output then uses `forIn`. | Labeled `break` and `continue`, a switch that both breaks and continues, other updates or tests, mixed-type bounds, and bodies that assign the counter or change what the bound reads |
| `for i < b { …; i++ }` with no `continue`, a body that writes `i` only in the trailing `i++`, and a bound that does not read `i` | The counted loop `for i' := i; i' < b; i'++ { i = i'; …; i++ }`, proved equal in the interpreter by `execStmt_while`; `i` keeps its last value. See the [decision record](../decisions/2026-11-30-go-condition-loops.md). | `continue`, other conditions or updates, `return` in the body, and every other condition loop, which has no termination measure |
| Done: `for _, x := range s` over a local slice, with `break` and `continue` ([decision](../decisions/2026-11-30-go-range-slices.md)) | Elements in order through the shared loop core, printed as `List.foldl` or `forIn` over `s` | A body that changes `x` or `s`, `return` in the body, nested loops, and ranging over anything but a local slice |
| Done: `for _, x := range e` over a slice expression, such as a literal, `s[a:]` or a call ([decision](../decisions/2026-12-05-go-range-expr.md)) | `e` is evaluated once, after its checks, then the elements go through the shared loop core | A body that changes `x` or a local that `e` reads, `return` in the body, nested loops, `append(…)` as `e`, and the index forms over anything but a local slice; certificates refuse it for now |
| Later: `for _, x := range` over arrays, with `return` | The same, with the shared return carrier | Range over a map, channel or function iterator |
| Done: `for i := range s` over a local slice ([decision](../decisions/2026-11-30-go-range-slices.md)) | `Go.upTo 0 (Go.sliceLen s)` through the shared loop core | A body that changes `i` or `s`, `return` in the body, nested loops, and ranging over a string or anything but a local slice |
| Done: `for i, x := range s` over a local slice ([decision](../decisions/2026-11-30-go-range-slices.md)) | The index loop over `Go.upTo 0 (Go.sliceLen s)` whose body starts with `x := s[i]` | A body that changes `i` or `s`, an empty body, `_` for either name, `return` in the body, nested loops, arrays, and ranging over anything but a local slice |
| Later: a loop inside a loop | Needs the frame proof that an inner loop keeps the outer bound: `Eval.countedBodySafe` refuses a body with a loop, and lifting that needs `Proof/Bound.lean`, `Proof/Stmt.lean` and `Proof/LoopFrame.lean` to cover an inner loop | Refused until then |
| Later: `x.f = e` in a loop body | `Eval.countedBodySafe` accepts only assignments to locals, so the proof that the bound keeps its value does not cover a field assignment | Refused until then. A body may assign the whole struct, `x = T{…}` |
| Done: an `if` or `switch` with an init statement `v := e` that returns on some path and has statements after it, such as `if v := f(); v > 0 { return v }; return 0` | The `let` of the init statement in front of the `if` and the code after it, proved by the frame lemma of `Proof/Unused.lean`. See the [decision record](../decisions/2026-11-26-go-switch-as-if-chain.md). | Code after the statement that reads the init statement's name (an outer local of that name), a name that is a package variable, and an init statement other than `v := e`. A plain block or a switch without an init statement that returns must still end its statements. |

Go supplies each loop head and its `HeadSim`, not a second fold proof.
The shared interpreter requires `brk` and `cont` cases in Go's `Outcome`, and Go now has them.
Its evaluator and soundness layers depend on step 6 of the
[shared-core plan](shared-core.md); step 9 there records the loop work.
Labeled jumps and `goto` remain refused. The loop-core decision does not
change the separate work on `switch` and `if`.

### Slices

| Go | Lean | Refused |
|---|---|---|
| Done: `x = append(x, …)` on a local slice that the function owns ([decision](../decisions/2026-11-30-go-append.md)) | `List T`, with `xs ++ [a, b]` | `append` anywhere else, and on a slice that a parameter, another local or a call may share |
| Done: `make([]T, 0)` and `make([]T, 0, c)` with a literal `c` up to 2^20 | `[]` | `make` with a nonzero or computed length, or a computed capacity |
| Done: slices of structs and keyed elements with growing literal keys ([decision](../decisions/2026-11-30-go-slice-literals.md)) | `List P`; the zeros of the gaps written out | Keys that are not literals or do not grow, keyed literals of structs, elided element types |
| Done: `xs[i] = e` on an owned local, also in a counted loop over `len(xs)` ([decision](../decisions/2026-12-01-go-slice-assign.md)) | `Go.sliceSet`, `List.set` after a test of the index | A parameter or a shared slice, a slice that a `range` walks or that a counted bound reads other than by `len(xs)`, `xs[i] op= e` |
| Done: slices of slices ([decision](../decisions/2026-12-02-go-slices-of-slices.md)) | `List (List T)` | `xss[i][j] = e`, keyed literals of slices, inner literals without their type |
| Done: slice expressions `xs[a:]` and `xs[:]` ([decision](../decisions/2026-12-03-go-slice-from.md)) | `Go.sliceFrom`, `List.drop` after a test of the bound | A high bound `xs[a:b]` or `xs[a:b:c]`, which can reach past the length up to the capacity; strings; `append` or `xs[i] = e` on a slice that shares its array |
| Later: `xs[a:b]` | Needs the capacity and the array in the slice value | Refused until then |
| Later: `xs == nil` | Needs a nil flag on the slice value | Refused until then: the list model cannot tell a nil slice from an empty one, so it needs a flag in `Eval.Val`, the interpreter and the output type, which is larger than one step |

An index check inside a call, `len`, `&&`, `||` or a struct-comparison operand
after an ordinary check in one statement is refused: gc tests the inner check first.
A hoisted prefix followed by ordinary checks is accepted
([decision](../decisions/2026-11-30-go-check-order.md)). A statement whose
slice bound `xs[a:]` comes after another check is refused too, because gc
tests slice bounds first
([decision](../decisions/2026-12-04-go-slice-check-order.md)). The rule applies inside the base and the bound of each slice, and
to every value of `return a, b` and `a, b := …` (#394, #398). A slice whose base and bound both have
checks is refused, since gc may test the bound first. Slices and
checks that all sit inside the arguments of calls are kept when the slices
come first
([decision](../decisions/2026-12-05-go-differential-seeds.md)).

For `xs[i] = e`, the interpreter and output evaluate arithmetic index
values, unary minus and fields of direct struct literals before `e`.
For plain nested indices, `e` precedes their deferred
checks. The target index is checked last in both cases. Other checked
indices with a checked `e` stay refused when they need eager or hoisted
phases, including conversions, unary plus, fields reached through another
index, computations inside a nested index and a slice expression
`xs[a:]` in the index, such as `ys[xs[0:][k]] = xs[1] > 2` (#498). The translator retains the source expression to
distinguish conversions that the IR erases
([decision](../decisions/2026-12-01-go-slice-assign.md)).

Struct-comparison operands keep a typed marker through the check-order
analysis. An ordinary check before their hoisted checks is refused, including
inside literal fields and outside index assignments. The same analysis runs
again with the fields of selected direct literals marked as hoisted.
Both passes must accept the order. This closes the ordinary-expression
materialization hole without a new lowering mechanism. The remaining
conflicts and any further pre-existing holes belong to #462.
For IR function calls, the materialization pass checks arguments separately.
The lexical pass still compares all arguments. This preserves accepted
calls whose later argument selects a field of a direct literal.

### Methods and effects

| Go | Lean | Refused |
|---|---|---|
| A method on a value receiver of a struct type, and calls `x.M(…)` | The function `T.M` that takes the receiver first, proved through the function proof; see the [decision record](../decisions/2026-11-30-go-methods.md) | Pointer receivers, methods on other types, a method name that several types declare, calls of methods that can panic, method values |
| Later: certificates for chained indexes, an index at a value that another index or a call gives | Both admission layers now use compositional link lemmas ([decision](../decisions/2026-12-04-go-compositional-links.md)). All 322 emitted certificates in the 1,254-shape enumerator compile. No known proof failures are tolerated. Admission still refuses chained indexes such as `g[g[i]]`, an index at a call result or a local assigned by a branch, a loop or a second write. The existing depth caps remain until a separate admission change tests their wider fragment | The corpus package `index3` lists the functions that remain refused in its `uncovered` file. `deepIndex` and `branchIndex` keep their explicit reasons |
| Later: certificates for pointer receivers | The proved path leaves out a method with a pointer receiver `(r *T)` (`Eval.recvOf`), so no certificate meets one. A certificate theorem waits until the proved path accepts it | Refused until then |
| A call of a method on an interface parameter, such as a store | A step in `StateM State`, as today, built from the shared piece for external calls | Interfaces that the package implements itself |
| Code that only feeds observability, such as tracing | Nothing: the translator erases it, as today, and a proof shows that the erased statements change no other value | |
| Later: removing the string translator (`Translate.lean`) | The last step. The proved path must write every function that the string translator writes now, so that nothing falls back to it. The corpus package `ledger` needs the calls of methods on an interface parameter as `StateM` steps, errors from `fmt.Errorf` with arguments and `(T, error)` results as `Option GoError`, a `return` inside a loop, and the proof that erased statements change no other value. Every other Later row of these tables must be done too | The string translator writes what the proved path refuses, as the corpus package `stringpath` shows, until then |

### Checks

| Check | What it does |
|---|---|
| Certificates | Prove the printer link for one file, as TypeScript's certificates do. `"certify": true` in `tolean.json`, or `translate-go --certify`, covers functions of `int`, `bool`, `string`, structs, slices, slices of slices and several results, and counted and `range` loops, also ones that can `break`, panic or call a function, loops over struct locals and struct elements, methods with a value receiver, and functions that read or assign package-level variables ([decision](../decisions/2026-11-30-go-certificates.md)). In a corpus package marked `certified`, every function has a theorem except the ones that its `uncovered` file lists, which must have none; the chained indexes that `deepIndex` leaves out are such entries (#406, #425). Nested loops and pointer receivers wait on the proved path (see Statements and loops, and Methods and effects) |

### Compositional Go link lemmas

Done for the shapes named in #454, but general composition still has the
gaps tracked in [#481](https://github.com/shihangw/tolean/issues/481).
Both admission layers now use the same proof, which rewrites
each operation after its arguments have values. The index and write lemmas
commute with the encoder, and the branch lemmas preserve the condition.
The former 56 failing certificate packages all compile. Of these, 51 now
certify the root; five already refused the root and now compile its helper's
certificate. The expanded enumerator covers 1,568 cases: 457 compiled
roots, 596 refused roots, 478 shapes outside the translator and 37
admitted-but-failing cases tracked in #481. Lean accepts 599 complete
certificate packages. All 414 previously compiled enumerator roots remain
compiled.

Struct comparisons now simplify their fields in the per-construct pass.
The loop-step proof now composes sequential statements before it opens
their continuations. It joins successful branch arms inside the encoded
state, and does the same for a helper's return value. This removes the
path product for the successful scalar cases. The attempted branch-count
refusal is gone, so unreachable arms retain main's working certificates.
The expanded enumerator checks one through six branches at five iteration
counts. It also crosses eight condition kinds with live and dead bodies,
and fails if any of those required roots loses its certificate.

Next, join the whole loop-state tuple, not each local independently.
Preserve one `Except` result through panic-capable arms and relate early
returns without copying the continuation. At the function level, rewrite
with each proved loop lemma and keep its fold result opaque until the
next continuation opens.

The final review adds 80 cases with one through three locals, fallible
arms, helper calls inside arms, and one through three loops. Each family
tests one through ten branches. Forty-three compile. The other 37 exhaust
the default heartbeat limit: two or three locals at three through ten
branches, panic arms at seven through ten, helper arms at six through ten,
and two or three loops at five through ten branches per loop. The main
baseline compiles one branch in each family and first fails at two.
Issue #481 records these boundaries and all four reviewer reproductions.
A failing certificate is an incomplete proof, not a wrong proof.

The time-boxed prototypes did not cover this grid, so the final round
changes neither the proof nor admission. The finite test allowlist keeps
the 37 failures visible and rejects a different error or a newly passing
proof. There are zero unexpected failures and zero admission losses
among 314 required roots. No branch-count refusal or proof-budget increase
is part of the follow-up plan.

The [decision record](../decisions/2026-12-04-go-compositional-links.md)
lists every new auxiliary theorem. It also records the unchanged depth
caps. These lemmas have no mathematical depth limit, but this change does
not broaden admission or claim that all larger combinations fit the proof
budget. Chained positions, additional writes and broader control flow need
their own admission tests before those caps can change.

### Certificate proof budgets

The [Go loop certificate generator](../decisions/2026-11-30-go-certificates.md#loops)
still writes `maxRecDepth 20000` for every package with a loop
([#438](https://github.com/shihangw/tolean/issues/438)). A link theorem
unfolds the IR of the whole package, so its depth grows with list width,
tuple width and call depth. A gate on list width alone missed a function
with 64 results and a package with a chain of 32 helpers; both are now
regressions in `tests/certificates/issue-438-*.go`. With the raised limit,
a 128-result tuple and a 64-helper chain also check.

To remove the setting, name the IR of each function and each long literal
or tuple as separate definitions. Then prove their evaluation in chunks, and
let each link theorem unfold only the functions it calls. The translation
and the existing certificate statements must stay unchanged.

## Open questions

- The interpreter assumes that `int` is 64 bits wide, as it is on every
  64-bit platform. Should the translator refuse `int` and accept only
  `int64`, so that a claim holds on 32-bit platforms too?
- Recursion: the proved path refuses a function that calls itself, because
  Lean would need a proof that the recursion ends. TypeScript's plan has the
  same open question.
