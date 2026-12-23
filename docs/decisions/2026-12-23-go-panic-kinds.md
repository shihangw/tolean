# Go: a panic has a kind and no text

**Status:** accepted · **Date:** 2026-12-23

The [record on Go panics](2026-11-26-go-panics.md) modeled a panic by the text
that gc prints, such as `runtime error: index out of range [5] with length 3`.
The Go specification says which operations panic, and that the value of such a
panic is a `runtime.Error`. It does not define the text. A theorem about the
text was therefore a claim about one compiler. The
[effect model](2026-12-22-go-effect-model.md) decided to remove it, and this
record says how.

## The decision

- `Go.Panic` in `tolean/Go/Spec/Basic.lean` lists the kinds of run-time
  panics, such as `indexOutOfRange` and `divideByZero`. Both interpreters, the
  IR and the Lean output use this one type.
- A function that can panic returns `Except Go.Panic T`. It returned
  `Except String T` before.
- The test of an index gives `Option Go.Panic`, where `none` means that the
  index is in range. The output is
  `if (Go.sliceFault xs i).isSome then throw …`. The helpers `Go.index`,
  `Go.indexSet`, `Go.makeSlice` and `Go.makeEmpty` of the string translation
  throw the same kinds.
- `make` with a bad length and `make` with a bad capacity have one kind,
  because the specification has one rule for both.
- `translate_sound` and the certificates say that the output and the
  interpreter panic with the same kind. The agreement of the two interpreters
  said only that both panic, and now it also says that the kinds are the same.
- The tests take the kind from gc's text with a list of its phrases. A
  message that the list does not have fails the test.

## What changes for a user

Generated files whose functions can panic change, so a project has to run
`tolean translate` again. A proof that names a message, such as
`F x = .error "runtime error: integer divide by zero"`, has to name the kind,
as in `F x = .error .divideByZero`.

## Alternatives

- **Keep the text beside the kind.** The text would stay in the theorems, and
  it can change with each release of Go.
- **No kind at all.** The theorem would say only that the function panics. A
  person who proves that a function never divides by zero needs the kind, and
  the specification defines which operation caused the panic.
