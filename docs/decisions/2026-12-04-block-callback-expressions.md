# Compile callback statements to expressions

Stage 1 has three layers. `Spec/Eval.lean` owns callback application and
normalizes expression arrows to a returning block once. `Spec/Array.lean`
owns the method algorithms over an abstract application function;
`Proof/Array.lean` and its generic refinement lemmas establish that layer.
`Translate.lean` prepares parameters and lowers either body form through
one `translateCallback` into `IR.Lambda`; `Proof/Callable.lean` proves that
lowering once, and `Proof/Callback.lean` instantiates the generic method
refinement. There are no separate expression/block method evaluators.

All translated callback methods share this path: map, indexed map, filter,
some, every, find, findIndex, findLast, reduce, sort and toSorted. A
single-return body retains the previous expression-lambda output exactly.
The general statement translator and local-function application wrapper
are reserved for Stage 2; callbacks use the shared application core without
consuming the named-call wrapper's fuel step.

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

Stage 2 will share the local-function statement translator and restructure
the internal expression/statement induction. It is a follow-up, not a reason
to duplicate a loop evaluator or introduce a new public soundness statement.
