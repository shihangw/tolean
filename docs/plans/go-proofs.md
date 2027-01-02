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
   construct, and a comment names it. Where the specification leaves a
   choice open, the interpreter allows every permitted result, and it never
   copies the choice of one compiler. A value that the implementation
   defines, such as the width of `int`, is a stated setting.
2. **The translation sees every change to state.** A value that two names
   can reach, such as the target of a pointer or the backing array of a
   slice, changes only where the translation can see the change.
3. **The proof covers it.** Each construct extends `Pure.lean`, the IR and
   its evaluator, and the interpreter, so that `translate_sound` holds for
   programs that use it.

## Audit against the specification

This audit was made on 2026-12-22, against the specification for language
version go1.27 and main at `f1bc36f9`. It ran 92 small programs, at least
one for most sections of the specification, through the translator and
through `go run`, and it then evaluated the Lean output.

| Result | Programs |
|---|---|
| Refused with a reason | 59 |
| On the proved path, and Lean agrees with Go | 12 |
| On the string translation, and Lean agrees with Go | 11 |
| On the string translation, and Lean gives a different result | 5 |
| On the string translation, and Lean rejects the output | 5 |

No program on the proved path gave a wrong result. Every wrong result came
from the string translation, which no theorem covers.

### Divergences

These are the places where an accepted program does not get the behavior
that the specification gives it. Each one is a bug under the first rule.

| Divergence | Section of the specification | Issue |
|---|---|---|
| Fixed: two appends to one slice with spare capacity wrote to separate lists. An `append` is now refused when another slice can share the array that it writes to | Appending to and copying slices | #547 |
| Fixed: two errors with the same text compared equal. A package-level error now has an [identity](../decisions/2026-12-22-go-error-identity.md), and other comparisons of two errors are refused | Comparison operators, and the documentation of `errors.New` | #548 |
| Fixed: an untyped constant expression in a function body wrapped to 64 bits. The string translation now computes it exactly | Constant expressions | #549 |
| Fixed: an `init` function was ignored, and so was a write by a function that the roots do not reach. A variable that the package can change before a root reads it is now refused | Package initialization | #559 |
| Fixed: the output did not compile for a slice compared with `nil`, a recursive function, package variables declared out of dependency order, and two local errors. Variables now come in dependency order, and the others are refused | Comparison operators, Calls, Package initialization | #560 |
| Fixed: the interpreter ordered index checks, slice checks and calls as gc does. The specification orders only calls, method calls, receive operations and the logical operators, and the theorems now cover [every order](../decisions/2026-12-23-go-any-order.md) of the other operands | Order of evaluation | |
| Fixed: a panic carried the message that gc prints. The specification defines no message, so a panic now has only its [kind](../decisions/2026-12-23-go-panic-kinds.md) | Run-time panics | |
| `int` is 64 bits wide without a statement of that choice | Numeric types | Step 7 below |

### Coverage by section

"Proved" means that the proved path translates the construct and
`translate_sound` covers it. "Unproved" includes code that only the string
translation writes and pointer code outside the checked subset. A section
that the audit did not probe says so.

| Section | Proved | Unproved | Refused or missing |
|---|---|---|---|
| Lexical elements | Integer and string literals with the simple escapes | | Rune literals, the escapes `\x` and `\u`, floating-point and imaginary literals |
| Constants | Package constants with `iota` and the listed operators, exact | Integer constant expressions in a function body, exact | Float and rune constants, shifts in a function body |
| Variables, the zero value | Locals of the supported types | | |
| Boolean, numeric and string types | `bool`, `int`, `int64`, `string` | | `int8` to `int32`, the unsigned types, `byte`, `rune`, floats, complex numbers; the length of a string in bytes was not probed, because the probe needed `\u` |
| Array types | | | All of it. Arrays are values, so an assignment copies |
| Slice types | A list, for a slice with one name | `make` with a length | Shared slices, capacity, `cap`, a nil slice as distinct from an empty one |
| Struct types | Structs of supported fields, `==`, zero values | Fields through a local pointer | Embedded fields |
| Pointer types | | A local pointer with no copy, a fresh pointer result | A copied pointer, a pointer parameter, a nil pointer |
| Function types | | A function parameter, as a pure Lean function | Function literals and closures |
| Interface types | | A method call on an interface parameter | `any`, interface values, type assertions, type switches |
| Map types | | A local map from `make`, with struct keys | Map literals, `delete`, a nil map, iteration |
| Channel types | | | All of it, by design |
| Properties of types and values | Named types over `string` and over another named type | | Not probed further: assignability, representability and method sets rely on the program having compiled |
| Blocks, declarations and scope | Shadowing in a block | Redeclaration in `:=` | A `:=` that redeclares one name from a call with two results |
| Type parameter declarations | | A generic function | Constraints beyond `any` (#553) |
| Method declarations | Value receivers | Pointer receivers on a local | Methods on non-struct types, method values and method expressions |
| Composite literals | Structs and slices | | Arrays and maps |
| Index expressions | Slices and the bytes of a string, with the panic | Maps | |
| Slice expressions | `xs[a:]` and `xs[:]` | | `xs[a:b]`, `xs[a:b:c]`, strings |
| Calls | Calls of package functions | | Recursion, variadic parameters |
| Arithmetic operators | `+`, `-`, `*`, `/`, `%`, with overflow, division by zero and the most negative value divided by `-1` | | Shifts, `&`, the bitwise or and xor, `&^` |
| Comparison operators | Integers, strings, booleans, structs without an error inside | An error with a package-level error | Interface values, arrays, a slice with `nil` |
| Logical operators | All three | | |
| Address operators | | `&T{…}` into a local | Everything else |
| Conversions | To a named string or integer type, between `int` and `int64`, and a byte of a string to `int64` | | The other numeric types, and between strings, bytes and runes |
| Order of evaluation | [Every order](../decisions/2026-12-23-go-any-order.md) of the operands that Go leaves open | | Two operands that can panic in different ways |
| Assignment statements | Locals, fields, tuples, `xs[i] = e`, `op=` on locals, `op=` through a pointer and `y.f = x.m()` for a changing method in the checked subset | Other pointer writes | A tuple assignment to elements |
| If and switch statements | `if`, expression switches with lists and `default` | | `fallthrough`, type switches |
| For statements | Counted loops and the listed condition loop | A counted loop inside a counted loop | Other condition loops, `for {}` |
| For statements with range clause | A slice, in all three forms | | An integer, a string, an array, a map, a channel, a function |
| Return statements | One or several results | | Named results |
| Break and continue statements | Without a label | | With a label |
| Goto and labeled statements | | | All of it |
| Defer statements, handling panics | | | All of it; `panic(v)` was not probed |
| Go, select and send statements, the receive operator | | | All of it, by design |
| Built-in functions | `len`, `append` on an owned slice, `make([]T, 0)` | `make([]T, n)` | `cap`, `copy`, `delete`, `min`, `max`; `clear` and `new` were not probed |
| Packages | One package with imports of `errors` and `fmt` | | Several files and packages were not probed |
| Package initialization | Constant initial values | Dependency order | Initial values that can panic, `init` functions that change a reached variable |
| Errors | `error` as `Option GoError`, compared with `nil`, `errors.New`, `fmt.Errorf` with `%w` | An error compared with a package-level variable from `errors.New` | `Error()`, two other errors compared |
| Run-time panics | Index out of range, slice bounds out of range, division by zero | | Nil dereference, nil map write, failed type assertion, negative shift |
| System considerations | | | Package `unsafe`, by design; the width of `int` is fixed, see Divergences |

## The effect model

The [decision record](../decisions/2026-12-22-go-effect-model.md) replaces
the separate check for each kind of mutable value with one model. Every Go
function takes the world and the store, and it returns an outcome with the
new store and the new world. Three effects exist, and each is one monad
layer in the output.

| Effect | Covers | Lean output |
|---|---|---|
| Store | Slices with array, offset, length and capacity; pointers; maps; package variables; captured variables | Nothing in the owner form; `StateM Store` in the later heap form |
| Panic | Run-time panics and `panic(v)`, without a message text | `Except Panic` |
| World | Calls on an interface parameter | State over the model of the interface |

The translator writes the owner form first. It accepts a function when each
mutable object has one owner at a time, and it writes plain lists and
structures. The certificate proves that this output agrees with the
interpreter, whose store has real sharing, so the ownership inference needs
no trust. A function with real aliasing is refused until the heap form
exists.

Goroutines, channels, `select`, `sync`, `unsafe`, cgo, reflection, direct
input and output, time and random numbers stay refused. Where the
specification leaves a choice open, the interpreter allows every permitted
result, and the translator accepts a function only when they all agree.

The sections on local maps, local pointers and local slices below describe
the checks that this model replaces.

## Order of work

1. **Stop the wrong results.** Fix #549, #548, #559, #547 and #560, or
   refuse the program, each with a regression test. The string translation
   does not grow in any other way.
2. **The store in the interpreter.** Slices get a backing array, an offset,
   a length and a capacity. Pointers and maps become addresses in the same
   store. Package variables are initialized in dependency order, and the
   `init` functions run after them.
   `tolean/Go/Spec/Store.lean` has the store and its operations, with
   proofs that it behaves as memory. `tolean/Go/Spec/Run.lean` is a second
   interpreter, which runs the syntax tree over that store, with package
   constants, variables and `init` functions. A theorem will say that it
   agrees with `Spec/Eval.lean` on the proved subset, so the existing
   certificates keep their meaning while the trusted interpreter changes.
   `tolean/Go/Proof/RunCall.lean` proves this for functions whose bodies have assignments, declarations, `if`,
   `switch`, counted, condition-only and `range` loops and calls, on
   integers, strings, booleans and errors and on structs and slices of
   them, with package constants and with package variables. A function can
   read and change package variables. It has one or more results, or none
   if it changes a package variable. The results can have names, but each
   `return` gives its values. A run starts the package first, and
   the theorem covers that too. The bodies read slices and make new ones
   with literals, `make` and `s[a:]`. They change a slice with
   `x = append(x, …)` and `x[i] = e` when no other variable has the array of
   `x`. Such a variable starts with a new slice or without a value, and
   the code can read its elements and its length and return it. The code can
   also loop over it with `range` and pass it to a function whose result has
   no slice, such as `sum(xs)`, and change it again afterwards. It cannot
   copy it to another variable. The bodies also call methods of struct
   types with a value receiver, when no other type declares a method with
   that name and the method changes no package variable. They read a field
   or an element of the result of a call, as in `f(x)[i]`, and convert
   between types over the same basic type, as in `Celsius(x)`. They compare
   structs with `==` and `!=`, and slice literals can have keys, as in
   `[]int{2: x}`. A slice can have structs as its elements,
   `xs[i].f` reads a field of one, and
   `xs[i].m()` calls a method on one. The elements can also be slices, as in
   `xs[i][j]`. The bodies read a byte of a string as
   `s[i]`, compare it and convert it to an integer. Arithmetic on bytes is
   left out, because `Spec/Eval.lean` would not wrap it. They call `len` on a
   string or a slice, and have negative constants such as `-2`. A parameter can
   have the name `_`. A `switch` can have a byte or a struct as its expression.
   A loop can go over a part `xs[a:]` of a slice that the code changes elsewhere.
   The code in front of an index, a field or a method call can be any expression
   that the theorem covers, as in `s.name[i]` and `(a + b)[i]`.
   `append` in `Spec/Eval.lean` can make a slice that is longer than an
   `int` counts, and a string there can have more bytes than that. Go can
   make neither. The theorem leaves out a run that makes such a slice or
   takes the length of such a string.
   The two interpreters differ on `count = bump(1)` when `count` is a
   package variable that `bump` also changes. Go assigns the result to
   `count` after the call, and `Spec/Run.lean` does that.
   `Spec/Eval.lean` instead keeps the value that `bump` gave to `count`.
   The theorem leaves this statement out. The translator refuses it,
   because its output would assign one name twice, so no certificate is
   wrong. The difference goes away when `Spec/Run.lean` becomes the
   trusted interpreter.
3. **Panics without text.** This step is done. The outcome records that the
   function panics and the kind of the error (`Go.Panic`). The message left
   the semantics, and the differential tests compare the kind. The two
   interpreters now agree on the kind too.
4. **Every permitted order.** This step is [done](../decisions/2026-12-23-go-any-order.md). The
   interpreter takes the order of the operands as an input, and
   `translate_sound` and the certificates hold for every order. The
   translator accepts two operands when their order cannot change the result,
   and the rules that copied gc are gone. The families that #462 lists are
   accepted when their panics have one kind.
5. **The owner form.** One ownership inference replaces the checks for
   maps, pointers and slices. Certificates against the store cover it, and
   these constructs move to the proved path.
   For the subset below, `PointerPass.lower_agrees` checks the actual output
   of `Pointers.lower` against the hypotheses of `calls_agree`. The kernel
   repeats this check in each pointer certificate. See the
   [record on pointer receivers](../decisions/2026-12-31-go-pointer-receivers.md).
6. **The world and errors.** Calls on an interface parameter become proved
   state steps. Errors get an identity. The standard library is an
   allow-list whose entries cite their documentation.
7. **The width of `int`.** The [proposal](../decisions/2027-01-02-go-int64.md)
   keeps `int64` at 64 bits. The output for `int` will use `Int64` by default
   or `Int32` at width 32. The arithmetic tactics are available now. The
   output still uses `Int` with `Go.wrap64`. Both interpreters, the output
   and the loop proofs must use the same capped length for a counted loop
   up to `len(xs)` and for every slice `range`, including a value range.
   Prove the fold over the prefix first. A fold over the whole list needs
   a proof that its length fits.
8. **Delete the string translation.** This is #558. After it, every
   accepted function has a theorem.

The feature issues #551, #552 and #554 to #557 wait for step 5 or step 6,
because each of them would otherwise extend the string translation.

## Local maps

Ordinary translation keeps a list of writes, newest first. It counts each
key once for `len`. A local struct can hold maps if each field starts with a
fresh map. Copies stay refused because a copy would share those writes.
Iteration stays refused because Go does not specify the order.

`Spec/IntMap.lean` defines the contents of a local `map[int]int`. The
operations in `IR/IntMap.lean` agree with the store on evaluated operands
(`Proof/IntMap.lean`). A missing key gives zero and a false second result.
A write to a nil map panics. No program uses these operations yet.

Next, [restrict map access to the owner](../decisions/2027-01-01-go-map-owners.md)
in both the value interpreter and the IR evaluator. The proof must cover
the order of operand evaluation before a write and the two results of a
lookup. The proved translator and its certificates still exclude maps.

## Local pointers

`tolean/Go/Translate/Pointers.lean` gives each local pointer a struct of its
own. A method that changes its receiver returns the new struct after its
results. In `y.f = x.m()` the caller takes that struct back before it sets
`y.f`, even when `y` is `x`. The kernel can check this order with
`PointerPass.check` in `tolean/Go/Proof/PointerPass.lean`. If it succeeds,
`run_lower_agrees` shows that the store interpreter can match each result
or panic of the value interpreter for a checked entry function. The proof
assumes 64-bit `int`. On its own it does not prove termination.

For each entry that needs the pass and has a certificate for its owner form, the value
certificate supplies a result or a panic. `PointerPass.source_sound` in
`tolean/Go/Certify/Pointer.lean` uses that fact and the kernel check to prove
that the store interpreter on the original declarations reaches that outcome
with some fuel. Independent functions keep their all-orders theorems on the
original declarations whether the check succeeds or fails. The manifest
names only the source theorems. The command prints a `no theorem` line
for each reached function without one, including methods and constructors.
In a package marked `certified`, list each such name in `uncovered`.

The package must have a pointer method or constructor. A local pointer
alone does not qualify. The checker accepts one struct with distinct,
nonblank fields. Fields and
parameters can have type `int`, `bool` or `string`. Methods also
take a named pointer receiver. The checker rejects variadic calls and pointer
parameters. The entry theorem requires related argument values. An entry
function returns one scalar of those types. A constructor returns a fresh
pointer. A method can return one scalar or nothing. A changing method can end in an
explicit `return`. A resultless reader must fall through. The proof checks
that exit but not a call to such a reader as a statement.

Scalar expressions include `+`, `-`, `*`, `/`, `%`, unary `-`, comparisons and
Boolean operations.
The checker also handles string concatenation and byte indexing. It leaves
out operations on two untyped integers, `len` on strings, bitwise operators,
shifts and unary `+`.

The checker rejects `var` declarations, assignments to several targets,
`_ = p.n` and a compound assignment to a local, such as `x += 2`. A method
can change its receiver and return a value, but then the checker accepts the
call only in an assignment to a field.

Local pointers start with `p := &T{}` or a constructor call. The check
rejects reassignment such as `p = &T{}` and pointer copies. Package variables
and methods that write them stay outside. The checker handles
`if` and `else` with early returns. It rejects initializers that the pass
rewrites.

Nested structs fail the check. Before accepting them, replace the scalar
field premise in `FieldTypes` and `HasFields` with a recursive relation and
prove that both interpreters agree on copying and zero values. The checker
can then track more than one struct.

The checker uses `BasicCode.count` for `for i := a; i < b; i++` and
`BasicCode.while` for `for i < b { …; i++ }`. Bounds can use integer
variables and literals with the supported forms of `+`, `-` and `*`.
The upper bound must not read the counter. The body may not change or
shadow the counter or a name that the upper bound reads, apart from the
final increment in the second form. The checker tests these conditions on
the owner body, including the assignments that method calls produce.
A field assignment changes the whole struct for this test. The same guard
allows a counted loop or a condition loop to update fields on the proved
path in a package without pointers.

The loop proof needs the types of the locals it reads. It can recover the
type of a receiver from a struct literal, including the one that the pass
writes for `&T{}`. A read such as `s = s + t.Get(i)` can then have a
certificate even though the loop never writes `t`. The proof uses loop
lemmas for calls only when a callee can run a loop.

Both forms admit field updates, method calls and `break`. A counted loop
also admits `continue`. The checker rejects a `continue` that could skip
the increment in a condition loop. It excludes nested loops, other loop
conditions and `range`. The check relates a
`return` from either loop, but the value certificate does not yet cover a
loop that can return. It also needs a local that the loop changes and a
proof for each callee. The command names every missing source theorem.

The value interpreter traverses a finite list of counter values. Each
iteration uses the same call fuel. A value certificate at fuel 64 therefore
does not limit the trip count to 64. The store proof supplies some fuel
for the source run, not a fixed bound. If the value interpreter has no
outcome, the pass theorem alone gives no conclusion. No proof here covers
an infinite loop.

## Local slices

The proved translator writes `xs[i] = v` as `Go.sliceSet`. It translates
`xs = append(xs, v)` as list concatenation. `Owned.check` rejects a write
when another name might share the array. The value interpreter also uses
lists. The ordinary certificate proves agreement with that interpreter,
not that the array has one owner.

For an entry that needs the pointer pass, `PointerPass.check` now builds
a proof of ownership for `xs := []int{…}` with no keys. It checks each
element, read and write against the store rules. It rejects aliases, slice
parameters and results, other element types, `var`, `make` and reslicing.
It accepts `len(xs)`. The existing value proof must also succeed. For
example, it can handle a read after one indexed write but not after two
in sequence.

`BasicCode.boundedAppend` allows a statement to establish the length bound
for the next append. The checker uses an unkeyed literal immediately
before `xs = append(xs, …)`. The two lists of expressions give the exact
length on success. The kernel checks the sum against the largest signed
64-bit integer. The store proof covers both reuse and allocation, without
a new input premise or a change to the value interpreter. The certificate
can index the result of an append to a local integer list literal when both
lists have simple elements and the local has no other binding. The proof
requires the two statements to be consecutive in the same block. A branch
or a loop can enclose both. A loop then starts each iteration with a fresh
slice. A function that uses this can have at most four index checks, because
more can exhaust the proof budget.

A loop that grows one slice across iterations still needs a bound. For
`for i := a; i < b; i++`, start with the length before the loop and add
at most `max(0, b - a)` times the largest number of elements that one
iteration can append. Compute that bound as a mathematical integer, not
with Go subtraction, which can wrap. The loop proof must carry the bound
through each step and account for every path that can reach the append.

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
| Done: a field whose type is a struct of the subset, read, built, passed, copied and compared ([decision](../decisions/2027-01-02-go-nested-structs.md)) | Nested structures; `r.a.x` | |
| A struct with a field of any other type, a keyed literal that reorders fields when a value can panic, and an assignment to a nested field | A structure, and `{ s with f := e }` for an assignment to a field | Embedded fields |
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

Two operands of one statement may both panic only when their panics have one
kind, such as two indexes. The [record on the order of
evaluation](../decisions/2026-12-23-go-any-order.md) gives the rule, and it replaced the rules that
followed gc.

### Methods and effects

| Go | Lean | Refused |
|---|---|---|
| A method on a value receiver of a struct type, and calls `x.M(…)` | The function `T.M` that takes the receiver first, proved through the function proof; see the [decision record](../decisions/2026-11-30-go-methods.md) | Methods on other types, a method name that several types declare, calls of methods that can panic, method values |
| Later: certificates for chained indexes, an index at a value that another index or a call gives | Both admission layers now use compositional link lemmas ([decision](../decisions/2026-12-04-go-compositional-links.md)). All 322 emitted certificates in the 1,254-shape enumerator compile. No known proof failures are tolerated. Admission still refuses chained indexes such as `g[g[i]]`, an index at a call result or a local assigned by a branch, a loop or a second write. The existing depth caps remain until a separate admission change tests their wider fragment | The corpus package `index3` lists the functions that remain refused in its `uncovered` file. `deepIndex` and `branchIndex` keep their explicit reasons |
| Certificates for pointer receivers | The kernel checks the pass and the translation for the subset above | Other pointer code and separate source theorems for methods |
| A call of a method on an interface parameter, such as a store | A step in `StateM State`, as today, built from the shared piece for external calls | Interfaces that the package implements itself |
| Code that only feeds observability, such as tracing | Nothing: the translator erases it, as today, and a proof shows that the erased statements change no other value | |
| Later: removing the string translator (`Translate.lean`) | The last step. The proved path must write every function that the string translator writes now, so that nothing falls back to it. The corpus package `ledger` needs the calls of methods on an interface parameter as `StateM` steps, errors from `fmt.Errorf` with arguments and `(T, error)` results as `Option GoError`, a `return` inside a loop, and the proof that erased statements change no other value. Every other Later row of these tables must be done too | The string translator writes what the proved path refuses, as the corpus package `stringpath` shows, until then |

### Checks

| Check | What it does |
|---|---|
| Certificates | Prove the printer link for one file, as TypeScript's certificates do. `"certify": true` in `tolean.json`, or `translate-go --certify`, covers functions of `int`, `bool`, `string`, structs, slices, slices of slices and several results, and counted and `range` loops, also ones that can `break`, panic or call a function, loops over struct locals and struct elements, methods with a value receiver, and functions that read or assign package-level variables ([decision](../decisions/2026-11-30-go-certificates.md)). In a corpus package marked `certified`, every function has a theorem except the ones that its `uncovered` file lists, which must have none; the chained indexes that `deepIndex` leaves out are such entries (#406, #425). Certificates for nested loops remain open. See Local pointers for the subset with a store theorem |

### Compositional Go link lemmas

Done for the shapes named in #454 and #481.
Both admission layers now use the same proof, which rewrites
each operation after its arguments have values. The index and write lemmas
commute with the encoder, and the branch lemmas preserve the condition.
The former 56 failing certificate packages all compile. Of these, 51 now
certify the root; five already refused the root and now compile its helper's
certificate.

The enumerator now covers 1,603 cases. The 35 append cases add 20 roots
that Lean accepts and 15 refusals. Across the full set, Lean accepts 744
certificate packages. Two more time out in the loop step:
`ScaleHelperArmL1B09` and `ScaleHelperArmL1B10`. Both also time out on
main at `f9e77243` with identical translations and certificates
([#623](https://github.com/shihangw/tolean/issues/623)).

Struct comparisons now simplify their fields in the per-construct pass.
The loop-step proof now composes sequential statements before it opens
their continuations. It joins successful branch arms inside the encoded
state, and does the same for a helper's return value. This removes the
path product for the successful scalar cases. The attempted branch-count
refusal is gone, so unreachable arms retain main's working certificates.
The expanded enumerator checks one through six branches at five iteration
counts. It also crosses eight condition kinds with live and dead bodies,
and fails if any of those required roots loses its certificate.

A long body is now proved
[one statement at a time](../decisions/2026-12-21-go-statement-joins.md).
Each branch, call and loop joins the whole tuple of changed locals, or a
panic, before the proof of the rest starts. This compiles the 37 scaling
cases that #481 tracked. Next, cover locals and loop elements that are
structs, which still use the older proof.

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

- Decided: the width of `int` is a setting, 64 by default, and the output
  uses `Int64` or `Int32`
  ([decision](../decisions/2026-12-22-go-effect-model.md)).
- Until the string translation is deleted, should a function that only it
  can write be refused unless a flag allows it, or be written with a
  warning? Issue #550 asks for the first. Today the function is written
  without a warning.
- Recursion: the proved path refuses a function that calls itself, because
  Lean would need a proof that the recursion ends. TypeScript's plan has the
  same open question.
