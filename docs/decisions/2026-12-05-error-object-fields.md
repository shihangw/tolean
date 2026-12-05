# Error fields of literal unions and readonly interfaces

Issue [#483](https://github.com/shihangw/tolean/issues/483) asks for error
fields whose type is not primitive. Two forms are now accepted, both as
readonly parameter properties and as separately declared readonly fields:

- a literal union of strings, written as a named type or through a chain of
  aliases. The `Thrown` constructor takes the generated inductive.
- a named interface of the file whose fields are readonly, required, and of
  the supported field types, including another such interface. The
  constructor stores the same-name parameter. The throw passes either an
  object literal or a value of the interface. The `Thrown` constructor takes
  the generated structure.

## Why this is exact

The annotation erases before execution, so the field stores its argument as
a primitive field does. `Val.error` already holds any value, so the error
AST, the evaluator and `program_sound` are unchanged. An object literal
argument must follow the interface's field order and may not have extra
keys, as any object literal of an interface must. So the stored object has
the own-key order that the structure records. The interpreter tests compare
the complete thrown values with Node at ES2015 and ESNext without sorting
fields.

## Placement

`Thrown` now comes after the last type that it names, not first in the file.
Files whose error fields are all primitive keep their output byte for byte.
Error classes are translated before the other declarations, so a class whose
fields name a type of the same file must come before every function and
constant. The type itself must come before the class.

## The parser's check

A separately declared field needs a same-name parameter with the same type
annotation, compared as written apart from spans. The parser cannot resolve
aliases, so a field declared as `'a' | 'b'` whose parameter says `Reason`
stays refused. The translator checks what the type means.

## What stays refused

- Mutable or optional interface fields, anonymous object types, and plain
  (non-field) parameters of object type.
- `Readonly<Record<…>>` and `ReadonlyMap` fields. The message links
  [#484](https://github.com/shihangw/tolean/issues/484), which tracks them.
- Field names that Error owns (`message`, `name`, `stack`, `cause`) and
  `__proto__`, as before.
- A computed-key read of the stored object, such as `detail[k]`. An object
  literal inherits from `Object.prototype`, so a key such as `toString`
  would not read a field. The existing rule for interfaces applies: only
  arrays, tuples and named Records may be indexed.
- Reads of the fields in a handler. A catch handler still may not read its
  binding in a file with error classes.
- Certificates for functions that throw a custom error type. The certifier
  still refuses them, as before; this change adds no encoder for `Thrown`.
