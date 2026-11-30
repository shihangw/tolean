# Go package-level variables that the package changes

**Status:** accepted · **Date:** 2026-11-29

The proved path now translates a function that reads or assigns an
unexported package-level variable that some code of the package changes.
This record settles the two questions that the
[record on variables that nothing changes](2026-11-26-go-package-variables.md)
left open, and splits the work into three changes.

## The decision

- **Explicit passing.** The variables that change are the package's state.
  A function that uses one takes all of them as its first parameters, in the
  order of their declarations. A function that assigns one, a writer, also
  returns them, after its own results. A writer with no results returns the
  variables alone. The output uses plain parameters and tuples, not
  `StateM`, so the IR and its evaluator need no new construct, and
  `translate_sound` covers the output as it covers any other function.
- **A writer call inside an expression is outside the model.** In `x + f()`,
  where `f` assigns `x`, Go does not say whether `x` is read before or after
  the call (Go specification, "Order of evaluation"). The interpreter gives
  no result for a call of a writer inside an expression, and the translator
  refuses it with the message "'f' assigns a package-level variable, so a
  call of it cannot stand in an expression". A program that needs one stays
  on the string translation.
- **Every writer must be proved.** If a function that assigns a variable is
  left out of the proved path, the proved path leaves out every function
  that uses the variables, and the string translation keeps them as before.
  If the proved path does thread the variables, a function that it leaves out
  may not use them, so the translator refuses the package with a message.
- A function that declares a parameter, result or local with the name of a
  variable is refused, because the variable is a parameter in the output.
- A method with a value receiver is the function `T.M` here too, so one
  that uses a variable takes the variables. A call `x.M(…)` of such a method
  is refused for now, and the interpreter gives no result for one that
  assigns a variable.
- A variable's type is its declared type, or `bool` or `string` for a
  literal of that kind, or `int` for an integer literal.

## Three changes

1. Interpreter state, and proved functions that read or assign the
   variables directly and call no writer. This change.
2. Writer calls as a statement, after `:=` or `=`, and after `return`, with
   the tuple taken apart into the variables again.
3. The refusal rule for a writer call nested in an expression in the Go
   guide's subset rules, and the check that every writer is proved.

Until the second change lands, a function that calls a writer is refused.
