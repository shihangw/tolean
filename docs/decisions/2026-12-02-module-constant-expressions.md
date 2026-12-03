# Module constants with constant expressions and readonly values

Date: 2026-12-02. Issue: [#426](https://github.com/shihangw/tolean/issues/426), second part.

## Decision

A module-level `const` may now have a constant expression as its value. A
constant expression is a literal, a constant that the same file declares
earlier, or an operator applied to constant expressions. The operators are
arithmetic, bitwise operators and shifts, `+` on strings, the comparisons,
`===`, `!==`, `&&`, `||`, `!`, unary minus and `?:`.
On bigints, `/` and `%` need a nonzero bigint literal as the divisor, and
`**` needs a bigint literal as the exponent. `/` truncates toward zero, and
`%` takes the sign of the dividend, as ECMA-262 defines them (§6.1.6.2).

An array or object literal is allowed when no alias can change it. That
holds when the declared type is readonly, such as `ReadonlyArray<Tier>`
where `Tier` has only `readonly` fields, or a `readonly` tuple, or when an
array ends in `as const`.

The interpreter evaluates the initializers once, in source order, and each
one sees only the constants before it. ECMA-262 does the same when it
initializes a module (§16.2.1.6.4). The IR builds its table of constants in
the same order. The translator checks each output initializer against its
source, and `constAgrees_eval` proves that the checked output gives the
value that the interpreter gives. So `program_sound` still covers every
accepted program.

## What stays refused, and why

A call or `new` is refused, because its value could depend on when the
module runs. `Date.now()` and `Math.random()` are the plain cases.

A read of a constant that the file declares later, or of the constant
itself, is refused. JS throws a ReferenceError for such a read, because the
binding is still in its temporal dead zone, and the IR cannot throw there.

A read of an imported name is refused. With an import cycle, the other file
may not have run yet, so the read could also hit the temporal dead zone.
Tolean would need a model of the order in which files run to accept it.

A bigint division or remainder by `0n`, or a bigint power with a negative
exponent, is refused. JS throws a RangeError there when the module runs, and
the IR cannot throw in an initializer. The divisor must be a nonzero literal
and the exponent a literal, so the translator can see that the operation
does not throw.

`??`, `instanceof`, `NaN` and spreads are refused in an initializer. None of
them is needed for the examples in #426, and each would need more rules in
the interpreter's constant evaluator.

An array or object with a mutable type is refused. A function could change
the shared value through an alias, and the translation copies values
instead. An object with `as const` and no declared type is refused too,
because the translator builds every object literal as an interface that the
file declares. Template literals are refused, because the lexer does not
read them yet.

## Changed auxiliary statements

These statements changed. None of them is a public soundness theorem.

- `constantsFaithful` now takes the file name, because an initializer may
  name an earlier constant of the same file.
- `constantsFaithful_sound` is replaced by `constantsFaithful_at`, which
  gives the check for one declaration.
- `translateDecls_constants` now concludes `constantsFaithful s.file m ds`.
- `programTranslation_faithful` now concludes `constantsFaithful f m ds`.
- `literalAgrees_eval` is replaced by `constAgrees_eval`.
- `translateConstant_ok` now takes the module, because `translateConstant`
  reads the file's interfaces to check that a declared type is readonly.
- `initialize_lookup` also says that the table an initializer ran in is
  kept in the final table.
