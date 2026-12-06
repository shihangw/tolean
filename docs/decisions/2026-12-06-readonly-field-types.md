# Error fields take the readonly field types

Issue [#484](https://github.com/shihangw/tolean/issues/484) asks for an
error field of type `Readonly<Record<string, V>>`, built from object
literals at the `throw` and read by a caller outside the translated files
with `Object.entries`. The fix for
[#483](https://github.com/shihangw/tolean/pull/485) gave error classes an
allow-list of their own: primitives, literal unions and readonly
interfaces. This record replaces that list with the check that interface
fields already use, so an error field is not a special case.

## One check for every composite position

`fieldTy` in `Translate.lean` decides which types a composite value may
hold. Interface fields and error fields both call it. Array, tuple, map,
set and Record element types reach the same types through `translateType`.
It accepts every type that names data, nested in any way, and refuses a
function value and a regular expression.

An error field must also have a type that no alias can change after the
throw. `readonlyType` checks that, as it did for #483, and now counts
`Readonly<Record<K, V>>` too. So these become valid error fields:
`Readonly<Record<K, V>>` with a literal-union key, `Readonly<Record<string,
V>>` where `V` may be a union with `null`, `ReadonlyMap`, `ReadonlySet`,
`ReadonlyArray`, readonly tuples and readonly interfaces that hold any of
them. A mutable `Record`, `Map`, `Set` or array stays refused.

`readonlyType` gives every caller the same answer. A module constant whose
type is a `Readonly<Record<K, V>>` alias is readonly too, so an object
literal may build it, and a function may throw it as an error field. An
earlier draft of this change gave module constants a version without the
Record case. That made one type readonly for an error field but not for a
constant, and it refused `export const T: N = { b: 1, a: 2 }` for
`type N = Readonly<Record<string, number>>`. Main accepted no constant that
needs the Record case, so the constants that main accepted keep their
output. `mainReadonlyType` keeps main's answer for the one place that needs
it: `addsConstForms` marks a module whose constant only the new readonly
types allow, because main refused that module.

## The expected type builds the value

An object literal, an array literal or a `new` takes its type from the
place that expects it, not from where it stands. This already held for
arguments, returns, annotated constants and object-literal fields. The
throw hoists each argument of an error constructor to a fresh name
(`Eval.Stmt.hoisted`), and that name now takes the parameter's type for any
of these three forms, not only for an object literal. The hoisted name of a
map or a set is a plain constant, because nothing but the throw reads it.

## The prototype

An object literal builds an ordinary object whose prototype is
`Object.prototype` (ES2024 §13.2.5.4), and the Record model already
describes such a value. No separate model for fields is added. The
existing rules for string-keyed Records apply: a read with a computed key
needs an `Object.hasOwn` guard, a safe-prefix key or a trusted alias for a
certificate (see the [decision on string keys](2026-11-16-string-record-keys.md)).
A trusted alias still cannot be built from an object literal, because a
trusted Record has no prototype (see the
[decision on trust annotations](2026-11-30-trust-annotations.md)).

The literal defines its own keys in source order. `Object.entries` lists
own keys in the order of OrdinaryOwnPropertyKeys (§10.1.11.1), which puts
array-index names first. A Record object literal accepts only identifier
keys, which are never array-index names, so the order of the literal is
the order that `Object.entries` gives in Node. The interpreter tests check
that order, and the issue's reader, against Node at ES2015 and ESNext.

## What stays refused

- Optional fields of an interface that an error holds.
- An inline `Readonly<Record<K, V>>` without an alias, which is refused
  everywhere.
- Quoted or numeric keys in an object literal that builds a Record.
- Reads of the fields in a catch handler.
- Certificates for functions that throw a custom error.
