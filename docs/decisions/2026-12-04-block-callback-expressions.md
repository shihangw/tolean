# Compile callback statements to expressions

Block callbacks compile to expression lets and conditionals. A returning
branch compiles on its own. A branch that assigns existing locals receives
the expression for the remaining callback statements as its continuation.
The generated expression does not evaluate that continuation after a return.

The proof targets the original statement evaluator. It tracks the source
environment after each assignment and proves that the expression sees the
same bindings. A branch that continues preserves the source environment's
length, so the evaluator's block exit does not discard an outer local.
The public expression, statement and source soundness statements stay
unchanged.

We refuse declarations inside a branch that continues after its `if`.
Such a branch would need to discard its private bindings before the
continuation runs. Returning branches may declare locals because they
never execute that continuation.

We also refuse loops inside callbacks. The expression proof does not
provide a loop invariant or relate the loop's state and fuel to an
expression-level iteration. The parser and interpreter still accept these
loops, but translation reports an error rather than claiming an unproved
lowering.
