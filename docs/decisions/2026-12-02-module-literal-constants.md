# Module constants with literal values

Date: 2026-12-02. Issue: [#426](https://github.com/shihangw/tolean/issues/426), first part.

## Decision

Tolean translates a module-level `const` whose initializer is a primitive
literal, or a negated number or bigint literal. Both private and exported
constants work, and so do imports and re-exports of them. Each constant
becomes a Lean definition, such as `def MAX_ITEMS : N := 10`, and a function
reads it by name instead of inlining the value. The interpreter resolves the
same names through the module graph, and `program_sound` covers the reads.
A file with such constants certifies, because the link tactics unfold the
constant definitions.

The translator keeps a conservative check for the temporal dead zone. The
temporal dead zone is the part of a block before a `let` or `const` is
initialized, and JS throws a ReferenceError for a read of the name there. The
translator refuses a function body when a read of a module constant could
fall in such a zone, with the message "a local binding hides a module
constant before the local is initialized". We did not build an interpreter
model that marks bindings as uninitialized.

## Why the check is enough

In straight-line code the check refuses only what `tsc` refuses too. We
checked this with TypeScript 6.0.3 and `tsc --noEmit --strict`:

```ts
const VALUE = 7n;
export function later(): bigint {
  const result = VALUE;
  const VALUE = 2n;
  return result;
}
```

`tsc` reports:

```
straight.ts:3:18 - error TS2448: Block-scoped variable 'VALUE' used before its declaration.
straight.ts:3:18 - error TS2454: Variable 'VALUE' is used before being assigned.
```

So the refusal matches `tsc`, as the refusal in
[#208](https://github.com/shihangw/tolean/issues/208) does.

The one real gap is a closure. `tsc` accepts this file with no errors:

```ts
const VALUE = 7n;
export function closure(): bigint {
  const read = (): bigint => { return VALUE; };
  const VALUE = 2n;
  return read();
}
```

Node returns `2n` here, because `read` runs after the local `VALUE` is
initialized. Tolean refuses the body. Whether the read throws depends on when
the closure runs, and the translator does not track that.

## Why not an exact model

An exact model would not let the translator accept more. `program_sound`
says that when the output gives a value, the interpreter gives the same
value. In the dead zone JS throws, so an exact interpreter throws too. The
Lean output reads the module constant at that point and gives a value. The
translator would still have to refuse those bodies, unless the IR could throw
a ReferenceError at a read, and it cannot.

The model would also cost a lot. The interpreter scope needs a new field, and
every scope predicate needs a congruence lemma for it. The statement proofs
need an invariant that ties the uninitialized names to the static check. The
only gain would be that the interpreter declines fewer bodies, and only bodies
that the translator refuses anyway.

## What stays refused

- A closure that reads a module constant which a later local binding of the
  same name shadows. Lifting this needs IR support for throwing a
  ReferenceError at a read.
- Initializers other than literals, such as calls, `Date`, `Math.random()`,
  arrays and objects.
- Top-level `let` and `var`, top-level destructuring, and top-level
  statements other than declarations.
- An assignment to a module constant.
- Import cycles between files with constants, because their initialization
  order would matter.

## Tests

`tests/typescript/interpreter.test.ts` compares the interpreter with Node on
literal constants, local shadows, imports and re-exports, the dead zone
refusals and the closure gap. The corpus has accepted fixtures
(`clamp.ts`, `exportedLiteralConstant.ts`, `topLevelLiterals.ts`) and a
rejected fixture for each refusal.
