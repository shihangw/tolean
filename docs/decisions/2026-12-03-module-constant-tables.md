# Module constants: map and set tables and destructuring

Date: 2026-12-03. Issue: [#426](https://github.com/shihangw/tolean/issues/426), third part.

## Decision

A module-level `const` may now be a readonly table. Its type must be
`ReadonlyMap<K, V>` or `ReadonlySet<T>`, and its value `new Map()`,
`new Set()`, or one of them applied to an array literal of entries. A
function reads the table with `get`, `has`, `size` and `for...of`, through
the same lowering as a local map or set. The interpreter builds the table
as JS does: a later entry with the same key replaces the earlier value but
keeps its place.

A module-level `const` may also destructure a constant value. An array
pattern needs a value of a tuple type, and an object pattern needs a value
of an interface type. The translator writes one Lean definition per name:
an array name reads its element of the tuple, and an object name reads its
field. Each name is then an ordinary module constant, which functions read
by name and other files may import. A computed bigint divisor or exponent
in a pattern's value gets the same guard as in a plain constant.

The interpreter's table of constants now takes all names of a declaration
at once (`Eval.declValues`). An array pattern iterates the value and binds
each name to the element in its place. An object pattern reads each key.
The translator checks each output definition against the pattern
(`bindingAgrees`), and `bindingAgrees_eval` proves that the checked output
gives the interpreter's value. So `program_sound` still covers every
accepted program.

## What stays refused, and why

- A map or set with a mutable type, or with no declared type. Any function
  could change a shared table with `set`, `add` or `delete`, and the Lean
  definition would not see the change.
- `as const` in place of a readonly table type. TypeScript refuses it
  after `new`, and on an array it leaves a table inside the array mutable.
- A constant with a mutable declared type that reads a constant with a
  readonly type, as in `const [A, B]: [number, string] = P`. The
  translator's types do not record readonlyness, so `readonlyFlowError`
  works on the source types. It takes each constant's declared type, or
  the type that `as const` or an alias gives it, and follows elements and
  fields. It unfolds type aliases at every level, and it fills in the type
  arguments of a generic interface or alias. A type without a collection
  never counts. `mayMutable` keeps the aliases and interfaces it has
  entered, so a recursive type ends: on a cycle only the type arguments
  can bring a new collection. The same alias or interface on both sides
  compares only its type arguments. The analysis fails closed: a type
  form it does not model, such as an indexed access type or a name it
  cannot see, counts as a refusal when the target is mutable. A constant
  with a mutable declared type, or a fresh literal, may fill a mutable
  type, as TypeScript allows.
- An indexed access type in the declared type of a constant, in a module
  with a table or a pattern. The readonly check does not model it.
- `as const` on an operand that is not a literal (TS1355). A sign counts
  as part of a literal only as TypeScript counts it: `-` on a number or
  bigint literal, and `+` on a number literal but not on a bigint one. Since #465,
  every module refuses it, as TypeScript does, and not only one with a
  table or a pattern.

These checks apply only in a module that main refused, which
`addsConstForms` finds. The diff enables three forms that main refused: a
destructuring constant, a `new Map` or `new Set`, and a constant whose
declared type is readonly only through `ReadonlySet` or `ReadonlyMap`, such
as an empty `ReadonlyArray<ReadonlySet<number>>`. For the last form,
`mainReadonlyType` keeps main's view of readonly types, and the module
counts only if the initializer then fails main's constant check. A
constant that ends in `as const` passed that check on main, so it does not
count. Main refused every such module. Any
other module keeps main's behavior exactly, so this change cannot refuse a
program that main accepts. Issue #466 tracks main's own gap there in the readonly check. The
`as const` gap of #465 is closed: every module now refuses `as const` on
an operand that is not a literal.
- A table built from anything other than an array literal, such as
  `new Map(PAIRS)` or a spread. The proof would need to know that the
  other value is a list of entries, which the constant check does not show.
- A rest element in a top-level pattern. It builds a new array, which the
  constant subset does not build yet.
- An array pattern over a value without a tuple type, such as
  `[1, 2] as const`, whose type is a readonly array. A name would then read
  an element that may not exist.
- An object pattern over a value that is not an interface, such as the
  `length` of a tuple.
- A destructuring `let` or `var` at the top level, as for any other
  top-level `let` or `var`.

## Changed auxiliary statements

- `translateDecl` returns a list of declarations, because a pattern writes
  one definition per name in source order. `IR.functions` of the output is
  the same, now flattened instead of filtered.
- `Eval.constantOf` only says whether a name is a constant of the module,
  since its callers used no more.
- `constantsFaithful` checks every name of a declaration, not only a
  `const` name, through `bindingAgrees`.

The certificate cannot yet link `Map.get` on a literal map, for a local map
as much as for a module constant
([#458](https://github.com/shihangw/tolean/issues/458)). So the fixture leaves out `get`, and the
interpreter tests cover it against Node.
