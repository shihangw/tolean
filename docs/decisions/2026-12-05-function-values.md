# Function values: lexical names first, then pure function values

**Status:** accepted · **Date:** 2026-12-05

Steps 31 and 32 of the [plan](../plans/pure-typescript.md) add function
values in two stages. Step 31 fixes how a local function finds the names it
reads ([#476](https://github.com/shihangw/tolean/issues/476)). Step 32 adds
a function type and pure function values: an arrow function or a local
function that the program passes to a function of the program, and a
parameter or field of a function type. Steps 33 and 34 cover the rest. This
record settles the design questions of steps 31 and 32.

## Captures

Step 31 resolves each name lexically and keeps no copy of a value. The
interpreter keeps one list of variables, and a call of a local function
finds the names it reads in the caller's list. When a binding between the
function and the call hides such a name, the interpreter runs the function
with a name of its own for each binding, so the call finds the binding of
the function's scope. A `let` that the enclosing function assigns after it
creates the local function must show the new value at the call, so a copy
of the values at creation would be wrong there. The translator refuses a
function in which a call would find another binding, so the proofs do not
change.

Step 32 copies the captured values when the program creates a function
value, and the value carries that copy. A function value captures only
bindings that never change after it exists: `const` bindings, and `let`
bindings that the enclosing function never assigns and never changes with
a method such as `push`. So each later read of a captured name gives the
value that the copy holds, and the copy is exact. A function value that
reads a binding the program declares after the function value is refused,
as a read in the temporal dead zone is refused today.

We rejected a store with references for step 32. It would make every value
of the interpreter carry a heap, and the proofs of every construct would
change. Step 34 needs a store only for function values that change state.

## The function type

- `TypeExpr` gets `function (span) (params : List (String × TypeExpr))
  (result : TypeExpr)` for `(x: A, y: B) => R`. The parser reads it in a
  type position, after a parenthesized parameter list and `=>`.
- `Ty` gets `fn (params : List Ty) (result : Ty)`. Two function types are
  equal when their parameter types and their result types are equal.
  Parameter names do not matter.
- In Lean, `fn [A, B] R` is `A → B → R`, and `fn [] R` is `Unit → R`. The
  result may not be `void`, and a function type may not be optional or
  nullable in step 32.

`Val` gets `fn (ref : FnRef) (captured : List (String × Val N))`. A `FnRef`
names the function's declaration in the program and its position there. The
interpreter finds the source body by the reference, and the IR evaluator
finds the lifted IR function by the same reference.

## Which function values are admitted

A function value is admitted when its body writes nothing outside itself.
A write is any of these, on a name that the body does not declare:

- an assignment, a compound assignment, `++` or `--`;
- a call of a method that changes its receiver: `push`, `set`, `add` or
  `delete`;
- an assignment to a field or an element of an object that the body did
  not create;
- a call of a local function that changes captured state.

A captured `let` binding is admitted when `Stmt.assigns` and
`Stmt.mutates` are false for it over the whole enclosing function, and the
function value does not change it. Any other captured `let` is refused.

A function value may call a function-typed parameter, because the rule
holds for every value of that parameter. A function value may create a
nested function value. The nested value follows the same rule, and its
captures may include the bindings that the outer value captured. A function
value may not refer to itself or to the declaration that creates it, so
the lifted Lean functions need no termination proof.

Step 32 also refuses a function value whose body may throw.

## program_sound

The statement of `program_sound` stays textually the same. It quantifies
over `args : List (Val N)` and a result `v : Val N`, and the new `Val`
constructor only adds values to that type. The interpreter and the IR
evaluator apply a `Val.fn` by looking up its reference, and the existing
relation between each function of the program and its output covers the
lifted functions too. So `calls_agree` gives the agreement of an
application in the same way that it gives the agreement of a call. A
`Val.fn` whose reference names nothing in the program gives no value in
either evaluator.

## Certificates

A function that only passes function values to other functions of the
program keeps its certificate. The certificate states the caller's theorem
over its own parameters, and the callee's link lemma covers the call.

A function with a parameter of a function type gets no certificate in step
32. Its theorem would quantify over every Lean function `A → R`, but a codec
for a function type would need to encode an arbitrary Lean function as a
`Val`, and a `Val.fn` must name a body in the program. No such encoder
exists, so the round trip that `Codec` requires fails. The certifier
reports these functions as not certifiable, and the translation and
`program_sound` still cover them. Step 33 revisits this.

## What stays refused

- A function value that changes state when it is called (step 34).
- Returning a function value, or storing one in an array, a map or an
  object that a function returns (step 33). Step 32 admits a function value
  in a field only in an object that the program passes straight to a
  function of the program.
- A function value whose body may throw.
- A generic function type, an overloaded function type, an optional or
  nullable function parameter, and a function type with a `void` result.
- `this` in a function value, and comparing function values with `===`.
- A function value that refers to itself or to the declaration that creates
  it.
