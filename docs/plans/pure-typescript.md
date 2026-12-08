# Plan: translate the pure TypeScript that real modules use

**Status:** in progress · **Date:** 2026-11-03

Pure TypeScript in practice uses much more of the language than the subset
accepts. A function is pure when it does no input or output and depends only
on its arguments. A survey of one pure module of about 2,000 lines, which
folds a list of events into a state, found generics, recursion, callbacks,
closures, exceptions, `Map`, `switch` and template literals in almost every
file. When the survey ran, Tolean could translate none of its fourteen files.
What Tolean translates now is in the [TypeScript
guide](../typescript/README.md).

This plan lists what is left to add so that such a module translates
without a rewrite. It also states the rules that each addition must keep,
and the behavior that Tolean must still refuse.

## The rules for every addition

Every new construct keeps three rules. A construct that cannot keep them
stays refused, even when the code that uses it is pure.

1. **ECMA-262 specifies the behavior, and it is deterministic.** The spec
   must define the result, and the result must be the same in every edition
   that a target allows. Each construct records the edition that added it and
   the section that defines it, in `tolean/TypeScript/Edition.lean`. The
   section numbers in this plan are those of ES2024. Behavior
   that the spec leaves to the engine, the locale or the time zone stays
   refused.
2. **The translation sees every change to state.** The translation is a
   shallow embedding, so a Lean value cannot change behind a name. A `Date`
   and a class instance are references in JavaScript, so two names can point
   to one object. Each of them gets the ownership rule that arrays, maps and
   sets have now: only the function that created the object may change it,
   and nothing else may hold it while it changes.
   Interface fields need not say `readonly`, because the translator refuses
   every field write regardless of that mark. The [TypeScript
   guide](../typescript/README.md#the-subset) explains why the claim concerns
   each call's values, not aliases that caller code keeps between calls.
3. **The proof of the translator still covers it.** Each construct extends
   the Tolean IR, its evaluator and the interpreter, so `program_sound` holds
   for programs that use it. `tests/typescript/interpreter.test.ts` checks
   the interpreter against Node on random programs that use it. Both
   translators give the same output, byte for byte.

## What to add

The tables group the constructs by the stage that adds them. Each row says
what the Lean output is, and what Tolean refuses so that the translation stays
exact. A construct leaves these tables when Tolean translates it, and the
[TypeScript guide](../typescript/README.md) documents it from then on.

### Types and narrowing

Inline object types now use generated structures. This includes object
aliases and anonymous members of named tagged unions. The translator shares
equivalent shapes and captures their lexical type parameters rather than
giving each annotation a different nominal type. The
[TypeScript guide](../typescript/README.md#the-subset) describes the supported
positions and the restrictions inherited from named interfaces.

| TypeScript | Lean | Refused |
|---|---|---|
| `f?.()` | No accepted program to translate: `Syntax.TypeExpr` and `Translate.Ty` have no function type, and no accepted declaration gives a possibly `undefined` value a callable type. A generic type parameter does not make a value callable. Local function values cannot escape a direct call. | Optional calls stay refused; so does `==` against anything except `null` and `undefined`. |

[#247](https://github.com/shihangw/tolean/pull/247) fixes optional indexing
after a conditional join makes a `Record` nullable, as in
`(absent ? null : r)?.[k]`. The required-certificate fixture and
Node-backed interpreter test cover that case. Optional calls remain refused.

### Functions

| TypeScript | Lean | Refused |
|---|---|---|
| An arrow function passed to a function of the program, whose captures are stable primitives or admitted function values (steps 32 and 33) | `fun` | A callback that captures an array, object, map or set, or changes a variable outside itself |
| A state-writing local function whose final return is an expression or names a variable other than a changed captured variable | A Lean function that returns the value and the new values of the captured variables, which the call binds again | A `return` before the last statement of such a function |
| A sibling call whose callee captures variables or siblings not named by the caller, or a value-returning caller whose only change comes from a value-returning sibling | Lifted functions with transitive capture and state arguments | Recursive local functions |
| A function-typed field or parameter, such as a comparator in an options object (parameters in step 33; fields and certificates in step 36; returned and stored values in step 34) | A field of a function type | A function value that changes state or reads a captured collection that changes elsewhere (step 35) |
| A destructured parameter, such as `{ a, b }: Options` | A pattern on the structure | Defaults inside the pattern |
| A default parameter value | `Option` with a default at the call | A default that reads another parameter |
| `while` and `do … while`, with a `@decreases` tag that names a measure | A recursive function with `termination_by`, as for recursion below | A loop without such a measure |
| A rest parameter `...xs: T[]`, and a spread argument `f(...xs)` | A `List T` argument | A spread argument to a function whose parameters are not a rest parameter |

### Generics

| TypeScript | Lean | Refused |
|---|---|---|
| A type parameter with a constraint, such as `T extends Named` | Nothing in the first version | All constraints, until the open question below is settled |

A constraint is hard to translate, because TypeScript checks it by the shape
of a type and Lean has no subtyping by shape.

### Recursion

| TypeScript | Lean | Refused |
|---|---|---|
| Recursion where a call does not pass a part of one parameter, with a `@decreases` JSDoc tag that names a measure | A `def` with `termination_by` that measure. Lean must prove that each call makes the measure smaller, and the translator refuses the file when Lean cannot. | Recursion without such a proof |
| Functions in one file that call each other | A `mutual` block | Recursion across files |
| A tagged union whose members refer to the union, such as `interface Add { readonly kind: 'add'; readonly left: Expr }` with `type Expr = Num \| Add` | A `mutual` block of the structures and the inductive type, which Lean accepts | |

Lean also accepts `partial def` without a proof that the function ends. But
Lean cannot prove anything about a partial function, so Tolean never writes
one. A JavaScript call can also fail where the Lean function does not: deep
recursion makes Node throw a `RangeError` when the stack runs out. So a claim
about a recursive function holds when the JavaScript call returns, as every
value claim already does.

### Arrays

| TypeScript | Lean | Refused |
|---|---|---|
| The `index` argument of a callback other than one of `map`, and the `array` argument of any callback | The `List` functions that also pass the index, as `List.mapIdx` does for `map`, and the list itself | |
| A number-sort certificate inside `findLast`, `reduce` or an indexed `map`, for changing loop state or body-local lists, for a remaining computed list shape, or under an enclosing nullable narrowing | A hypothesis over the parameters excludes `NaN` keys, or requires finite keys for a difference. Sorts and calls in ordinary expressions and records, in `map`, `filter`, `some`, `every`, `find` and `findIndex`, and over loop elements or captured inputs already carry these conditions. Inputs may use parameter fields, local aliases, spreads, literal elements, maps, filters, slices, conditionals and calls. Calls in nullable matches carry guarded conditions for the selected branch. | Lists that cannot be reached from parameters. |

The certifier uses `sortValues_sortWith_on` for a direct sort of a
parameter. Its input hypothesis excludes NaN keys for a comparison, or
requires finite keys for a difference.

### Strings

Each operation below becomes a function on `JSString`, the list of UTF-16
code units that Tolean translates a `string` to, written from its algorithm
in the spec. [A decision record](../decisions/2026-11-06-jsstring.md)
explains the model.

A literal that holds a lone surrogate, such as `"\uD800"`, should print its
code units. The lexer refuses it now, because the syntax tree keeps the text
of a literal as a Lean `String`.

| TypeScript | Lean | Refused |
|---|---|---|
| A number argument of `padStart` or `padEnd` that is not an integer literal | `ToLength` on the argument, then padding on code units. A dynamic length can exceed the engine's string limit and throw a `RangeError`, whose opaque message the error model does not yet support. | |

Issue [#218](https://github.com/shihangw/tolean/issues/218) is partly
implemented. PR #239 delivers flagless regular-expression `test` with a
string argument. `test` accepts a literal or an alias to one. A literal must
start with `(?:` so the parser can distinguish it from division. The matcher
uses UTF-16 code units and total ordered backtracking.

PR #244 adds first-match replacement, including empty matches, only for
`s.replace(/(?:pattern)/, "replacement")`. The pattern may contain captures,
but the replacement must be a literal. A later change adds the dollar
patterns of GetSubstitution, which substitute the match, its surroundings and
captures. The translator refuses `$0` and a reference past the last capture,
because ES2015 to ES2022 leave them to the engine. Replacement requires a
direct regex literal, while `test` may use an alias. Dynamic replacement
strings remain refused because the translator cannot check their dollar
patterns. Function replacers remain refused because callback replacement is
not modeled.
The flags `m` and `s` work in every position, and `s` needs ES2018.
The flag `i` works on patterns whose characters and class bounds are ASCII,
because only there is case folding the same in every Unicode version. The
flags `g` and `y` work on a literal that is the direct argument of `replace`
or `replaceAll` or the direct receiver of `test`. Such a literal is a new
object whose `lastIndex` is 0. Elsewhere they are refused, because `test`
with `g` or `y` needs `lastIndex` state. The flag `u` works without `i`:
the pattern is read as code points, and matching and the step past an
empty match work on whole code points. `u` with `i` and property escapes
such as `\p{L}` remain refused, because both follow the Unicode version of
the engine. The flags `d` and `v` remain refused. See the
[flags decision](../decisions/2026-12-02-regexp-flags.md) and the
[u decision](../decisions/2026-12-04-regexp-unicode.md).

The parser refuses ordinary `/pattern/` literals and regular-expression
constructor calls. The supported grammar includes capturing and
non-capturing groups, but refuses lazy quantifiers, backreferences,
lookaround, named groups and escapes without a specified character set.

A later change adds `s.match(r)`. It gives `Array<string | undefined> | null`:
without `g` the match and its captures, with `undefined` for a capture that
did not take part, and with `g` every match. It accepts `g` and `y` on a
direct literal argument, as `replace` does. The `index`, `input` and
`groups` properties are refused, because the result is a plain array. The
spec function `Regex.stringMatch` uses the same list of matches as
`replace`. See the [match decision](../decisions/2026-12-04-regexp-match.md).
`matchAll`, `RegExp.exec` and callback replacement remain refused. Regex values also
remain outside certificate boundaries because certificates have no encoder
or decoder for them. The [decision record](../decisions/2026-11-14-regexp-subset.md)
explains these restrictions and the future work.

### Maps and sets

| TypeScript | Lean | Refused |
|---|---|---|
| A map borrow with an imported callee | A function that returns the changed maps, with its ordinary result when there is one. The caller binds the changed maps again. | A call where the caller keeps another name for the same map |

The translator accepts changed Map parameters in a function whose body
holds `set`, `delete`, forwarding calls, `const` declarations and `throw`.
These may also stand inside `if` statements, `switch` statements and
`for…of` loops. A function may return early, and a function that is not
`void` ends with `return e;`. The call copies the maps in and back out, and
`program_sound` covers that call rule. The
[TypeScript guide](../typescript/README.md#map-borrows) describes these
cases. Steps 20 and 21 cover the remaining map-borrow forms.

The initial value of a `reduce` can read a map or a set that `new Map(items)`
or `new Set(items)` makes from a list it cannot see, such as a parameter:
`xs.reduce((a, x) => a || x, new Set<bigint>(ys).has(0n))`. The link proof
unfolds the constructor only on a visible list, so the set would stay
`Eval.setOfItems` of an unknown list. The certifier therefore refuses such an
initial value. A lemma about `setOfItems` and `mapOfItems` would let it
write the certificate.

### Numbers and dates

| TypeScript | Lean | Refused |
|---|---|---|
| `**` on `bigint` (§6.1.6.2.3) whose exponent is not a literal | `a ^ b.toNat`, after a check that `b` is not negative. JS throws a `RangeError` otherwise, which the output throws as `JSError.rangeError`. Done for the whole value of a declaration or a `return`. | `>>>` on a `bigint`, because it throws; `**` with a non-literal exponent inside a larger expression |
| `BigInt(n)` (§21.2.1.1) | `(JSNumber.toBigInt? n).getD 0`, after a check that `n` is an integer. JS throws a `RangeError` otherwise, which the output throws as `JSError.rangeError`. The call must be the whole value of a declaration or a `return`. | |
| `d.toISOString()` (§21.4.4.36) | `JSDate.toISOString d`, after a check that `d` is valid. JS throws a `RangeError` otherwise, which the output throws as `JSError.rangeError`. The call must be the whole value of a declaration or a `return`. | Local-time getters, setters, `Date.now()`, and `JSON.stringify` of a date |

`JSError.rangeError` models a built-in `RangeError`, whose message the
program cannot read ([decision](../decisions/2026-11-29-built-in-range-errors.md)).
A catch handler may read `e.name` of it and test `e instanceof RangeError`.
The remaining operations above can throw it once their own models exist. The new number laws are hypotheses, as the
current ones are. `jsNumberLaws.test.ts` checks each of them on every
maintained Node release line.

## What stays refused

These stay refused after the plan is done, because no translation of them can
be exact:

- `localeCompare`, `Intl`, and every local-time `Date` method, because their
  results depend on the host.
- `normalize`, and `toUpperCase` and `toLowerCase` on a string that the
  translator cannot show is ASCII, because their results follow the Unicode
  version of the engine, and that version changes between Node releases.
- `Date.now()`, `Math.random()` and `crypto`, because they are not
  deterministic. The [effects plan](effects.md) makes them inputs.
- `Error.prototype.stack`, and every other property that ECMA-262 does not
  define.
- `toLocaleString` and the other `toLocale…` methods, and `Number.prototype.toFixed`
  and its relatives until the model of `Number::toString` covers fractions.
- `structuredClone`, `setTimeout` and the other functions that the host
  provides, because ECMA-262 does not define them.
- `Symbol`, `Proxy`, `Reflect`, `eval`, `with`, `arguments`, and getters on
  object literals.
- Assignment to an array's `length`, `delete` on objects, and `Object.assign`
  onto an object that the function does not own.
- `Object.keys`, `Object.entries` and `for … in` on objects with keys that look
  like integers. ECMA-262 lists those keys first, in numeric order
  (§10.1.11.1), so the order differs from the order of the literal. These
  are accepted on objects whose keys the type fixes and none of which looks
  like an integer.
- Reflection, prototype changes, and an escaping `this` that is then changed,
  because they expose state changes that the ownership translation does not
  track (rule 2).
- Ordinary class fields before ES2022, because the target edition does not
  define their field-initialization semantics (rule 1).
- `e.message` of a built-in `RangeError`, because the engine chooses its
  text (rule 1).
- Inconsistent comparators, such as a constant nonzero result, because their
  sort order is implementation-defined (rule 1).
- Unguarded plain `Record<string, V>` reads that can reach inherited members,
  and `trusted` on non-Record forms, because prototype observations have no
  counterpart in the own-key model or its proof (rules 1 and 3).
- Unicode property escapes under RegExp `u` or `v` whose character sets vary
  with the engine's Unicode version (rule 1).

## Type-argument lookalikes

The parser reads `f(a < b, c > d)` as two comparisons, as TypeScript 6.0.3
does ([#208](https://github.com/shihangw/tolean/issues/208)). Before a `<` or
`<<`, the guard looks for every `>` that could close type arguments. It
applies TypeScript's follow-token test to the token after each one. When every
such `>` fails the test, `tsc` cannot read type arguments, so the parser
reads comparisons. Otherwise it refuses the code, as in `f < A, B > (x)` and
`f(a < b, c > (d))`.

TypeScript rescans a `>` before it closes type arguments, so `>=`, `>>`,
`>>=`, `>>>` and `>>>=` cannot close them. Tolean's lexer splits these
into single `>` and `=` tokens, so the guard treats a `=` after a `>` as
failing the follow-token test. A `>` after a `>` already fails it. So
`f(a < b, c >= d)` and `f(a < b, c >> d)` are comparisons. The guard does
not check that the `=` touches the `>`, because the proofs see only token
kinds and line breaks. When a space separates them, `tsc` reads type
arguments in `f(a < b, c > = d)`, but the parser refuses the code anyway,
because no expression starts with `=`.

A line break after the `>` passes the follow-token test, and `tsc` does
read type arguments there: it reads `f(a < b, c >` and `d` on the next line
as `f(a<b, c>` followed by `d`, and reports a missing comma. So the guard
refuses that code, and the refusal matches `tsc`.

The round-trip proof covers the new guard. `afterOK` checks `closeObs`, the
guard on token kinds and newline flags, on the printed tokens. The printer
puts no line breaks inside an expression, so the printed tokens pass the
guard wherever the source tokens pass it (`ObsLE`).

## Steps

Each step ends with all checks green, with both translators in agreement, and
with no change to the output of code that is already in the subset. A fix
for output that Lean does not accept may change that output too.

Each step has a priority. The P0 steps come first, then the P1 steps, then
the P2 steps. Steps with the same priority keep the order of their numbers.
The steps keep the numbers that pull requests refer to, so a finished step
leaves a gap.

10. **P1.** Sorting: number-key certificates inside `findLast`, `reduce` and
    an indexed `map`, for changing loop state and body locals,
    remaining computed list shapes, and direct sorts or conditioned helpers
    under enclosing nullable narrowing. Calls inside nullable matches, and
    in `some`, `every`, `find` and `findIndex`, are covered. See the
    [decision record](../decisions/2026-11-27-sort-search-callbacks.md).

<!-- Keep the next step's number when Markdown renders the list. -->

12. **P1.** Non-literal padding lengths. The [decision record](../decisions/2026-11-29-built-in-range-errors.md)
    adds a `RangeError` whose message the program cannot read, and bigint
    `**` with a non-literal exponent now uses it as the whole value of a
    declaration or a `return`, and so do `BigInt(n)` on a number and
    `d.toISOString()`. `JSON.stringify` of a date, or of an array, a tuple
    or a nullable value of dates, writes that text, or `null` for an invalid
    date. It never throws, so it is accepted anywhere. A dynamic padding length throws only past
    an engine's string limit, which differs between engines.

<!-- Keep the next step's number when Markdown renders the list. -->

20. **P1.** Map borrows, remaining forms: forwarding to an imported borrowing
    function, a return inside a loop, a switch anywhere in the body and
    clauses without a final break, and certificates for files that declare a
    borrowing function. Extend forwarding checks to the imported borrow list,
    preserve switch fallthrough, and prove the certificate call rule instead
    of rejecting the whole file. Loop returns also need the state-carrying
    completion in step 21. The [decision record](../decisions/2026-11-14-map-borrows.md#what-step-8-leaves-out)
    records the current checks and proof boundary.
21. **P1.** Earlier returns with changed state, shared by map borrows and
    local functions: make `.ret` carry the environment and update
    `stmts_sound` for that completion. Then support any earlier return in a
    state-writing local function, callers whose only change comes from a
    value-returning sibling call, and implicit transitive captures. The call
    analysis must track the callee's closure and propagate its captures, not
    require the caller to name them all. See the
    [local-function decision](../decisions/2026-11-30-local-function-state.md#closing-step-14).
22. **P1.** Full `try` and `catch`: support a try followed by code, changes
    to outer variables in the protected body, protected calls with throw
    analysis, general uses of the caught value and rethrow, tests against
    user error classes, throws of non-Error values, and `finally`. Preserve
    the environment on thrown completions, model every caught value, and
    define how `finally` preserves or overrides an earlier completion.
    Certificates for loops in `Except` functions need exception-aware
    invariants, and error-class unions need encoders. See the
    [catch decision](../decisions/2026-11-17-try-catch.md#what-step-17-leaves-refused).
23. **P2.** Full recursion: add certificates for recursive interfaces and
    functions, recursive tagged unions, mutual recursion, user-supplied
    `@decreases` measures and `while` loops with checked termination
    obligations, never `partial def`. Recursive codecs need round-trip
    proofs, recursive calls need existential fuel and a fuel-monotonicity
    proof, and mutually recursive types need one mutual block. Generate
    `@decreases` manifest obligations and check their connection to each
    recursive call or loop. See the
    [recursion decision](../decisions/2026-11-17-recursion-certificates.md#what-step-11-leaves-refused)
    and the [obligation decision](../decisions/2026-11-17-project-proof-obligations.md#what-step-18-leaves-refused).
24. **P2.** Full classes: add inheritance, accessors, static members,
    generic classes, optional fields, field initializers and constructor
    statements. Support class-typed parameters and container annotations,
    locals and results without a direct `new`, dispatch through unions of class types,
    method extraction with modeled receivers, and `instanceof` against a
    source class. Add constructor checks against a known class and safe
    receiver returns, such as `self()` returning `this` followed by field
    reads. These forms need construction and dispatch semantics, analysis
    that establishes class-instance provenance and receiver identity, and a
    semantic-preservation proof of elaboration. Mutable fields must obey the
    ownership rule. See the [class decision](../decisions/2026-11-17-readonly-classes.md#refusals).
25. **P2.** Full proof obligations: generate comparator obligations for
    non-bigint element types and generic captures. Add the corresponding
    certificate paths and bind captured type parameters in the generated
    statements, while keeping the exact theorem-type check and fixed axiom
    policy. Model `CompareArrayElements` normalization of `NaN` to `+0` and
    support consistent infinite comparator results, with matching evaluator
    rules and certificate proofs. See the [obligation decision](../decisions/2026-11-17-project-proof-obligations.md#what-step-18-leaves-refused).
26. **P1.** Top-level module `const`
    ([#426](https://github.com/shihangw/tolean/issues/426)): accept private
    and exported constants, including readonly arrays of interface values.
    Define module initialization order, preserve the ownership of shared
    values, and extend the parser, interpreter and translation proof so that
    callers can use the constants without inlining them.
    The first part landed. A private or exported `const` whose value is a
    primitive literal, or a negated number or bigint literal, becomes a Lean
    definition, and a function reads it by name. Imports and re-exports of
    these constants work, and `program_sound` covers the reads. Files with
    such constants certify, because the link tactics unfold the constant
    definitions. See the [decision](../decisions/2026-12-02-module-literal-constants.md).
    The second part landed too. An initializer may be a constant expression:
    literals, constants declared earlier in the same file, and operators on
    them. Arrays and objects are allowed when their type is readonly, such
    as `ReadonlyArray<Tier>` of an interface with readonly fields, or when
    an array ends in `as const`. The interpreter evaluates the initializers
    in source order, and `program_sound` covers them. See the
    [second decision](../decisions/2026-12-02-module-constant-expressions.md).
    These forms stay refused. Calls and `new` are refused because the value
    would depend on when the module runs. Reads of later constants or
    imported names are refused because of the temporal dead zone and import
    cycles. Top-level `let` and `var` are refused too. An object with `as const` and no declared type is refused,
    because an object literal must build a declared interface. Template
    literals are refused because the lexer does not read them yet. One
    refusal stays on purpose for now. A
    closure that reads a module constant which a later local binding of the
    same name shadows is refused, although `tsc` accepts it. In JS that read
    throws a ReferenceError while the local is uninitialized, and the IR has
    no way to throw at a read. Lifting it needs that IR support.
    The third part landed. A constant may be a `ReadonlyMap` or `ReadonlySet`
    built from an array literal of its entries, and functions read it with
    `get`, `has`, `size` and `for...of`. A `const` may destructure a constant
    tuple or interface value, and each name becomes its own constant. The
    interpreter binds the names as the patterns do in JS, and
    `program_sound` covers the reads. Mutable map or set types, tables
    built from other values, rest elements and array patterns over
    non-tuples stay refused. See the
    [third decision](../decisions/2026-12-03-module-constant-tables.md).
27. **P1.** Flat array patterns in callback parameters (narrowed), such as
    `([key, value]) => value`, with names and holes, as in local array
    destructuring ([#427](https://github.com/shihangw/tolean/issues/427)).
    The parts that landed: the element parameter of `map`, with or without
    the index, `filter`, `find`, `some`, `every` and `reduce` may be such a
    pattern on an array of tuples. The output binds each name with a `let`
    of a projection, and `program_sound` covers the form. The
    [decision record](../decisions/2026-12-02-callback-tuple-patterns.md)
    explains the choice. The certificate of `every` on an array of tuples
    fails with or without a pattern
    ([#446](https://github.com/shihangw/tolean/issues/446)).

    Still refused: a pattern on an array whose elements are not tuples, a
    rest element, a pattern for the accumulator of `reduce`, the index of
    `map` or a comparator of `sort`, and pattern-parameter arrows with a
    return annotation, such as `([key]): number => key.length`. Distinguishing
    their return-type colon from a colon following an ordinary parenthesized
    expression needs a context-specific probe. The balanced pattern probe
    recognizes only an immediate `=>` after the matching `)`.
29. **P2.** RegExp
    ([#218](https://github.com/shihangw/tolean/issues/218)): add
    `g` and `y` on aliases, `i` on non-ASCII patterns, `u` with `i`, and
    callback replacement. `u` without `i` and `match` without `index` and
    `groups` are done. Add fixed-set Unicode
    property escapes such as `\p{ASCII}` and `\p{Any}` on top of it.
    Model `index` and `groups` on match results, track `lastIndex` for
    global and sticky matching, and extend the matcher for each flag and
    replacement rule. The interpreter, IR evaluator and translation proof
    must cover these results and state changes, and certificates need their
    encoders and decoders. See the [RegExp decision](../decisions/2026-11-14-regexp-subset.md).
30. **P2.** String-keyed Record reads
    ([#380](https://github.com/shihangw/tolean/issues/380)): a safe-prefix
    key stored in a local, a literal key alone and an outer guard around an
    array callback are certified. A guard around a loop, a `reduce` or a
    sort comparator still does not cover reads inside it, because the loop
    lemma's invariant would have to carry the guard through every step.
    Unguarded reads of a plain Record, `trusted` on a non-alias and
    prefixes that start a prototype name stay refused. See the
    [Record decision](../decisions/2026-11-16-string-record-keys.md#keys-with-a-safe-prefix).
31. **P2.** Error fields of Records and maps
    ([#484](https://github.com/shihangw/tolean/issues/484)). An error field
    now takes any readonly type that an interface field takes, through one
    shared check, and the throw builds a Record, a map or a set from the
    expression that the field type expects; see the
    [decision](../decisions/2026-12-06-readonly-field-types.md). Still
    refused: optional fields of an interface that an error holds, an inline
    `Readonly<Record<K, V>>` without an alias (as everywhere), quoted or
    numeric keys in a Record object literal, and reads of the fields in a
    handler. A module constant of a `Readonly<Record<K, V>>` alias is
    readonly too, so a function can throw it as an error field. Certificates for functions that throw a custom error stay
    refused.
32. **P1.** Lexical names in local functions
    ([#476](https://github.com/shihangw/tolean/issues/476)): a call of a
    local function finds each name it reads in the function's own scope,
    even when a binding between the function and the call hides the name.
    The interpreter runs such a function with a name of its own for each
    binding, and the translator refuses it. A call in a function that
    changes a collection its caller passes still finds the caller's binding.
    See the [decision record](../decisions/2026-12-05-function-values.md#captures).
33. **P1. Done (narrowed).** The function type and pure function values.
    The parser reads function types, with a round-trip proof. The
    translator admits a parameter of a function type, written `A → B → R`
    in Lean, and an arrow function passed to such a parameter, written
    `fun x => e`. A function may call the parameter, also in a callback,
    a loop or a local function, and may pass it to another parameter of
    the same type. Any other read of it is refused.
    Each capture must hold a supported primitive or an admitted function
    value whose captures recursively meet the same rule. The binding must
    be a `const`, or a `let` or parameter that the enclosing function never
    assigns or mutates. Captured arrays, objects, maps and sets wait for
    step 35, because other code can change their contents after the
    function value is created. The arrow function may change no variable
    outside itself, may not read a local function, and gives no output
    that throws. Its arguments hold no object, so it cannot change them.
    The interpreter and the IR evaluator give the arrow function the same
    `Val.fn`, which holds its source body and copies its captures.
    The IR evaluator applies it by finding the output of that body
    (`IR.findLam`) and running it with the arguments before the copied
    variables. The translator checks each arrow function's output again
    in a scope of only its captures (`checkFnValues`). `calls_agree`
    proves `CallsAgree.apply` from that check, so `program_sound` covers
    a call of a function value.
    Certificates moved to step 36: a function-typed parameter has no
    codec, so the certifier still refuses the whole file. Certification
    needs a codec and a link lemma, not another evaluator proof.
    A local function passed as a value, a function type in a type alias,
    a function-typed field, and a parameter of a function type that holds
    an object also moved to step 36. These extensions are separable from
    the pure parameters and arrows delivered here. See the
    [decision record](../decisions/2026-12-05-function-values.md).
34. **P2.** Returned and stored pure function values: a function that
    returns a function value, and a function value in an array, a map or a
    returned object. The capture rule from step 33 still applies.
    Certificates need an encoding of a function result:
    a theorem about each application of the returned value, since a codec
    cannot encode an arbitrary Lean function as a `Val`.
35. **P2.** Function values with shared captured state: a function value
    that assigns a captured `let`, changes a captured collection or reads
    a captured collection that other code can change. This includes changes
    through borrowing calls or other references. The output
    passes the captured state in and out of each call, as a state-writing
    local function does today, and the interpreter needs a store for the
    captured bindings.
36. **P2.** More pure function values: a local function passed as a
    value, a function type in a type alias, a function-typed field in an
    object that the program passes straight to a call, and a parameter of
    a function type that holds an object. The last one needs the rule that
    a function value writes nothing outside itself to cover its arguments,
    and it depends on step 35. These items moved here from step 33,
    because step 33 delivered pure function values for parameters and
    arrows; these extend it and are separable.
    Certificates for function-valued parameters also moved here from
    step 33. The certifier refuses the whole file when a callee has such
    a parameter, because a function type has no codec. This work needs
    a codec and a link lemma that relates the arrow function's output
    to what the callee does with it. It is separate from the evaluator
    agreement that `program_sound` now proves.
37. **P1.** Generic exports and importable classes
    ([#499](https://github.com/shihangw/tolean/issues/499)). Each file
    exports one table, `ModuleExports.entries`, a list of `Declaration`s.
    A declaration holds its `DeclarationKind`, and its key, its `Namespace`
    (value, type or both) and its `DeclarationOrigin` are computed from the
    kind, so they cannot disagree with it. One resolver,
    `ModuleExports.resolve`, looks a name up by key and namespace, and it
    serves imports and re-exports. A re-export keeps the origin, so
    identity survives a chain. The work comes in steps. First, the table
    replaces the lists of each kind with no change to any output. The lists
    remain as views that filter the table. `exportsError?`, which checks
    the file's own export lists against the translator state, moves onto
    the table in the second step, when error classes join it. Second, a
    file may import an error class and throw it,
    and each file's `Thrown` has a case for every class that it can throw,
    so one class has one case in the generated Lean. The first step has
    landed. The second step has landed too, except for a handler that tests
    a caught error with `instanceof`, which stays refused even in one file.
    Each file's `Thrown` has a case for each class that it declares and each
    imported class that its code names. A case of an imported class is named by the
    class's origin, the declaring file's path and the declared name, such
    as `«errors.ts:ShipError»`. So two classes with one name can share a
    `Thrown`, and an import or a re-export may rename a class with `as`.
    The table holds error classes, and `exportsError?` reads the file's
    own table. `import { type C }` of an error class stays refused, because
    no annotation may name an error class, and TypeScript forbids `new` on
    a type-only import. The third step has landed and closes #499. A
    caller's `Thrown` has a case for each case of each callee's `Thrown`
    that it calls, and a generated total lift, `Thrown.«lift ship.ts»`,
    maps the callee's errors into the caller's. The IR has one form for a
    call with a lift, `bindLift`. `checkCrossFileThrow` is gone. The
    follow-up has landed too: an error in the spec and the IR carries its
    class's `DeclarationOrigin`, so same-named classes from two files make
    different errors. `bindLift` holds the lift's case map, `IR.Lift`, and
    the IR evaluator maps the callee's error through it, so
    `program_sound` covers the map. The translator checks that each call's
    map is the one that the file's printed lift declares.
    A map borrow of a function of another file that can throw stays
    refused in a file with error classes. A local that shares a name with
    an imported class still counts as a mention of the class, so the file
    may get a case that it never throws; scope-aware mentions remain.
    Ordinary classes can be imported too. Each class becomes its parts
    before translation, and an import of the class becomes an import of
    its interface, its constructor function and its method functions. The
    table records each class as a `DeclarationKind.class`, which only the
    elaboration of the importing file reads. A re-export, an export list
    and `as` work as for functions. A class renamed with `as` has no type
    under its new name, because a type cannot be renamed yet, so no
    annotation may name it. A method call on a class instance that an
    imported class's field or method gives back stays refused, because its
    type names a declaration of the other file.
    Certificates for files with imports have landed too. The certificate
    of an importing file holds every file that it imports from, directly
    or through other files. The kernel parses each of them again and runs
    the translator on each in turn, and `Proof.files_sound` carries the
    result to `program_sound` for the whole program. The theorems state
    `runIn programs ⟨file, name⟩`, the program of all these files. They
    assume nothing about the imported declarations beyond the parser and
    the interpreter, and they need no certificate of the imported file.
    The certifier still refuses a call of another file's function that
    has a loop, a callback, a local function, a Record read or a function
    value, that calls itself or that throws an error class, because its
    proof needs lemmas that only its own file's certificate states. It
    also refuses a call through the lift, a file whose program declares
    an ordinary class, and two files that declare a type with one name.
    `program_sound` covers the lift's case map, but the caller's result
    holds its file's `Thrown` type, which the certifier cannot encode.
    Callees that throw an error class are separately refused. See the
    [import certificates record](../decisions/2026-12-07-import-certificates.md).
    The remaining work includes certificates for calls through the lift
    and for files whose program declares an ordinary class. A handler
    that tests a caught error with `instanceof` of an error class stays
    refused, but the proof no longer blocks it: it is unblocked.
    Import cycles, `export *` and declaration merging stay refused. See the
    [decision record](../decisions/2026-12-06-generic-exports.md).

## Refactors from review

These entries record design feedback from pull requests and separate fixes
that have landed from work that remains. A fix in a descendant does not mean
that the earlier pull request already contains it.

- **Make expression scans exhaustive.** Enumerate leaf constructors instead
  of ending a scan with `| _ => false` or `| _ => []`. Traverse ordinary
  children, and name any deliberately unsupported binding scopes explicitly.
  Audit the call, name, callback and number scans rather than adding another
  independently maintained partial traversal. Keep source-call counts as
  invariant checks, not as the definition of which syntax is supported.

  The [call-traversal review on #220](https://github.com/shihangw/tolean/pull/220#discussion_r4576745761)
  identified dropped `.struct` fields and `.structUpdate` children.
  **#220 now covers the condition-call traversal:** `conditionCalls` visits
  record fields, the update base and replacement fields, and enumerates
  leaves explicitly. The source scan also counts calls in object spreads.
  Required certificates cover each record position and both update sides.
  `bodyConditionCalls` explicitly refuses tagged narrowing with a named
  scope error because its rebound parameter needs guarded conditions over
  the original union. #238 retains its additional record certificate cases.
  The other scans still need the broader audit described above.

  The [number-use scan on #221](https://github.com/shihangw/tolean/pull/221#discussion_r4576744315)
  has landed: `exprUsesNumber` follows an optional-index receiver, and it
  names the expression forms that cannot use numbers. The accepted
  `optionalIndexNumberReceiver` fixture keeps the receiver-only regression
  visible. Do not repeat that fix. The broader scan audit remains open,
  because `typeUsesNumber` and `stmtUsesNumber` still have fallback cases.
  Keep checking all of these traversals against their syntax constructors;
  do not treat source-call counts as a definition of coverage.

- **Preserve the state-aware local-function return path.**
  The [review on #226](https://github.com/shihangw/tolean/pull/226#discussion_r4576809523),
  also inherited by #236, found that `callLocal` could run a state-writing,
  value-returning body twice. That is fixed: `callLocal` recognizes a
  changing body with a final value return before it calls `execStmt`, then
  runs `execReturnState` once and writes the captured values back. This fixes
  execution order, not the supported syntax. Earlier returns with captured
  changes still have no modeled result. A final return expression is
  accepted, including one that reads body locals or calls functions. Step 14,
  now closed, added leading guard returns and longer sibling chains, and
  callers that change state only through a sibling call statement. Other
  earlier returns, implicit transitive captures and callers whose only
  change comes from a value-returning sibling stay refused.

- **Preserve both map-escape regression tests.**
  The [review on #231](https://github.com/shihangw/tolean/pull/231#discussion_r4577273721)
  found that a rebase removed the nested-map case where `forward(a, b)`
  stores `b` in `a` through `change`, then the caller mutates `b`.
  [#231](https://github.com/shihangw/tolean/pull/231) restored that test in
  commit `4bd0eac`, with `refused: true`, alongside the direct-call escape
  test. Keep both tests so the direct and forwarding paths stay protected.

- **Share literal-encoding normalization between certificate proof paths.**
  The [review on #233](https://github.com/shihangw/tolean/pull/233#discussion_r4576995912)
  found that a literal appended inside a conditional callback prevented the
  sort lemma from matching. #237 fixes the concrete certificate failure,
  as the reviewer verified, but the step 10 tip still emits the reverse
  literal-map and append normalization in separate callback, loop and
  function paths. Extract one proof-emission step that takes the required
  encoders. Keep the nested literal-append and loop certificate cases so
  the shared step preserves their normalization order.

## Proof budgets

Three raised budgets remain ([#438](https://github.com/shihangw/tolean/issues/438)).
The other TypeScript proofs check at Lean's defaults, and certificates otherwise check
at the default heartbeats.

The mutual block of the evaluator in `Spec/Eval.lean` sets `maxHeartbeats`
to 800000, down from 2000000. It fails at 500000 and passes at 700000. Lean
counts the whole block as one command, and most of the cost is the
well-founded recursion setup for `eval`, whose `match` has many overlapping
`.call` patterns. To bring it to the default, move the `.call` cases into a
nested `match` on the callee, so that the matcher stays small. That change
touches every proof that unfolds `eval`.

The certificate generator writes `set_option maxHeartbeats 400000` on a loop
lemma whose loop calls a local function. The step proof of such a loop in
`localFunctionStateValue.ts` needs between 250000 and 300000 heartbeats.
Neither leaving the closure out of the simp set nor naming fewer functions
brought it under the default. A next step is to state the step obligation
with the local function's result bound once, so that `link_tac` does not
unfold it in each of the three state components.

Each certificate still sets `maxRecDepth 10000` at the top of the file. A
link theorem for a function that builds a record encodes and evaluates every
field in one term, so a record with 64 fields passes the default depth
(`tests/certificates/issue-438-record.ts`). A record with 128 fields checks
with the setting. To remove it, prove the encoding and evaluation of a
record one field at a time, in shallow lemmas.
The remaining cost of checking a large certificate comes from
`program_parsed`, which `decide +kernel` proves, not from these budgets.

## Open questions

An open question ends with a recommendation until a step decides it. A
decision record then states the choice and any limits that remain.

- How should a local function return both its value and the captured state
  when its final return is an expression? And which part of step 14 comes
  first?

  Decision: the lifted function returns the tuple of the changed variables
  and then the value, so the output runs the body once. Lifting the body
  twice, once for the value and once for the state, is rejected because it
  runs the body twice at every call. The first slice instead handles callers
  that change state only through a sibling call statement, because it needs
  no new output form. See the
  [decision record](../decisions/2026-11-30-local-function-state.md).

- How should a certificate cover a generic function or interface? Before the
  generic codecs, the certifier had no encoder for a type parameter, so a file
  with either got no certificate. The claim could take an encoder for each
  type parameter as an argument, since the code never looks inside such a value.

  Decision: require a `Codec N T` for each type parameter. A codec proves that
  its decoder reverses its encoder, and that the encoder never gives `null`
  or `undefined`. The exclusions distinguish a payload from the nullish case
  of a surrounding type, which lifts the optional-nullable generic refusal.
  A generic interface gets a codec constructor from the codecs of its
  parameters. Recursive interfaces and generic-interface uses with a
  non-parameter argument remain refused; see the
  [decision record](../decisions/2026-11-16-generic-codecs.md).

  Separate loops over `bigint | undefined` and loops that capture a generic
  nullable value certify, including when a function contains several loops.
  Returning loops certify when they change one or two locals and when their
  elements are optional or nullable. A returning loop followed by one plain
  loop also certifies.

  `nestedLoops<T>` certifies when its outer loop narrows an element of
  `ReadonlyArray<bigint | undefined>` and adds it to an accumulator, then its
  inner loop adds bigint elements when a captured `T | null` value is null.
  Two returning loops over `bigint | undefined` or `bigint | null` also
  certify. Each loop exposes a shared returned-or-completed result, which
  the proof splits before it continues to the next loop.

  An outer `bigint | undefined` loop with two inner loops around an
  accumulator update now certifies too. The certifier applies each child
  lemma to the environment at that point, after the preceding fold and
  accumulator update. Required fixtures also cover three returning loops
  with mixed element types and two returning loops that share an accumulator.

  An inner loop that returns from the function is refused during translation
  for every element kind in the matrix, whether the outer loop contains one,
  two or three inner loops. The refusal says that a loop body may return only
  where the statements after the loop end in a return. This translation
  restriction remains separate from the certificate composition fixed in #289.

- How should a certificate cover an interface that refers to itself, and a
  function that calls itself? The decision is to keep both outside certificates
  until the recursive codec and fuel proofs exist. The certifier refuses them
  with explicit errors. The
  [decision record](../decisions/2026-11-17-recursion-certificates.md) gives
  the reasons and limits. For a later implementation, quantify the fuel
  existentially for each input:

  ```lean
  theorem f_cert (x : Tree) : ∃ n, ∀ fuel, n ≤ fuel →
      run program "f" [encTree x] fuel = some (encTree (f x))
  ```

  The proof follows the function's own `termination_by`: induction on
  `sizeOf x`, where the step takes the largest of the children's fuels. That
  step needs one lemma the library lacks, that more fuel never changes a
  `some` result of the interpreter or of the IR evaluator. The existential
  form composes: a caller of a recursive function gets a claim of the same
  shape. An explicit bound such as `sizeOf x + depth ≤ fuel` would leak into
  every caller's statement.

- How should a certificate cover a counted `for` loop? The interpreter gives
  no value when the counter would pass `Number.MAX_SAFE_INTEGER`, as it
  would for a bound of `Infinity`, so the claim that it gives a value for
  every input does not hold. The claim could take the hypothesis that the
  interpreter gives a value, or that the bound is at most
  `Number.MAX_SAFE_INTEGER`.

  Decision: take a hypothesis on the bound, stated over the parameters. The
  [decision record](../decisions/2026-11-16-counted-loop-certificates.md)
  records why the certificate requires this precondition and keeps non-parameter
  bounds refused.

  The translation of a counted loop is the `for … of` fold over
  `JSNumber.countUp k b`, the IR evaluator gives `countUp? k b` and has no
  value when that is `none`, and `countUp` is `countUp?` with `[]` for
  `none`. So the link theorem fails only where `countUp? k b = none`, and
  each counted loop adds one binder to the function's two theorems.

  Nullish narrowing guards stay around the bound's condition when it reaches
  the function boundary. Enclosing loops carry child safety conditions in
  their invariants, so their lemmas do not rely on a later function hypothesis.
  A non-nullable bound needs no guard:

  ```lean
  theorem sum_cert {N : Type} [JSNumber N] (xs : List Int) (n : N)
      (h0 : (JSNumber.countUp? 0 n).isSome) :
      run program "sum" [encList Val.int xs, Val.num n] = some (Val.int (sum xs n))
  ```

  The bound inside `countUp?` is the loop's bound, printed over the
  parameters as the translation prints it. For `i < xs.length` it is
  `JSNumber.ofSafeInt xs.length`, so the hypothesis says that the list has at
  most `Number.MAX_SAFE_INTEGER` elements. One library lemma,
  `countUp?_eq_of_isSome`, rewrites the evaluator's value into
  `some (.list (List.map Val.num (countUp k b)))`, which is the shape the loop
  lemma already proves, so the loop lemma needs no new code. The certifier
  checks that the bound reads only parameters and refuses the other loops. A
  literal bound such as `i < 10` keeps the hypothesis, because the theorems
  hold for an abstract number model and `countUp?` on a literal reduces only
  under the safe-integer laws. A follow-up can cover a bound that is a
  `const` local by inlining the chain of definitions back to the parameters.
  The other hypothesis, that the interpreter gives a value, would need the
  converse of soundness, that a value of the interpreter implies a value of
  the IR evaluator. That is a second proof of the translator and not worth
  its cost.

- How should a type parameter with a constraint translate? One option is a
  type class that the translator writes for each constraint, with one
  method per field that the constraint names. Another is to pass the
  fields that the function reads as explicit arguments.

  Recommendation: the type class. `T extends Named` becomes `[Named T]`, with
  `class Named (T : Type) where name : T → JSString`, and the translator
  writes `instance : Named Person := ⟨Person.name⟩` wherever it checks the
  constraint at a call. The signature then mirrors the TypeScript one, call
  sites stay as they are, `A & B` becomes two instance arguments, and a
  constraint on a generic interface's parameter works, which explicit fields
  cannot do. Explicit fields are dictionary passing by hand, and they change
  every caller. For a certificate, the codec of `T` gains one law per method:
  the object's field holds the encoding of the method's result. The first
  version accepts constraints that are interfaces or object types with
  typed fields, and refuses primitive bounds. Field writes stay refused,
  whether or not the fields say `readonly`. Every instance gets a name,
  so that instance search never has two candidates.

- Should `try` and `catch` come in a later step? The survey had none, but much
  other pure code catches its own errors.

  Decision: step 17 is narrowed to the implemented
  [restricted catch scope](../decisions/2026-11-17-try-catch.md). Terminal try
  statements accept handlers that ignore the binding. Later built-in-error
  work also permits `e.name` and `e instanceof RangeError` in files without
  error classes. It does not add arbitrary caught-value tests or rethrows.
  The protected body cannot change outer state, because thrown completions
  do not retain the environment. Other protected calls and operations need
  exception analysis, and `finally` needs rules for overriding completions.
  Step 22 now schedules the environment, effect analysis and completion
  rules beyond the finished step 17.

- The map-borrow question is settled by the
  [decision to pass changed maps back](../decisions/2026-11-14-map-borrows.md).
  A single map now passes back on normal completion, including a terminal
  bare return and forwarding through another checked call. The remaining
  tuple result must carry several maps or an ordinary result as well.
  `ReadonlyMap` stays plain. Step 8 is closed; early returns and returned
  values preserve the final parameter bindings too.

- Should a comparator that is not one of the two shapes be accepted when the
  project supplies a proof that it is consistent?

  Decision: step 18 is narrowed to manifest checks and the implemented
  bigint comparator obligations. Tolean generates the statement as a
  proposition in the output. The project supplies only a proof with that
  exact type, under the
  [fixed axiom policy](../decisions/2026-11-17-project-proof-obligations.md).
  Generated output determines the required obligations, so omitting a manifest
  entry cannot remove one. Literal-zero comparators can use an automatic proof;
  other new shapes need a project proof.

  Step 25 now covers other comparator element types and generic captures.
  Step 23 covers `@decreases` obligations. Each needs generated statements
  and certificate proofs beyond the finished step 18.
  Known number-key comparisons keep their existing input hypotheses about
  `NaN`; this step does not add project obligations for those hypotheses.
  Counted-loop bounds likewise remain certificate hypotheses, not a second
  use of the project-obligation mechanism.

