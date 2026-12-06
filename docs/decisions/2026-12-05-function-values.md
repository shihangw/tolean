# Function values: lexical names first, then pure function values

**Status:** accepted · **Date:** 2026-12-05

Steps 32 and 33 of the [plan](../plans/pure-typescript.md) add function
values in two stages. Step 32 fixes how a local function finds the names it
reads ([#476](https://github.com/shihangw/tolean/issues/476)). Step 33 adds
a function type and pure function values: an arrow function that the
program passes to a function of the program, and a parameter of a function
type. Step 33 is done with this narrower scope. Steps 34 and 35 cover
returned and stored values and shared captured state. Step 36 holds the
other extensions and certificates for function-valued parameters, which
need a codec and a link lemma. This record settles the design questions of
steps 32 and 33.

## Captures

Step 32 resolves each name lexically and keeps no copy of a value. The
interpreter keeps one list of variables, and a call of a local function
finds the names it reads in the caller's list. When a binding between the
function and the call hides such a name, the interpreter runs the function
with a name of its own for each binding, so the call finds the binding of
the function's scope. A `let` that the enclosing function assigns after it
creates the local function must show the new value at the call, so a copy
of the values at creation would be wrong there. The translator refuses a
function in which a call would find another binding, so the proofs do not
change.

Step 33 copies the captured values when the program creates a function
value, and the value carries that copy. It admits a capture only when both
the binding and the value it holds cannot change. The captured value must
be a supported primitive or an admitted function value whose captures
recursively meet this rule. The binding must be a `const`, or a `let` or
parameter that the enclosing function never assigns. A function value that
reads a binding the program declares after the function value is refused,
as a read in the temporal dead zone is refused today.

Step 33 refuses all captures of arrays, objects, maps and sets, even
through a `const` binding or a readonly type. A `const` fixes a binding,
not the contents of its collection. A readonly view alone does not rule
out a write through another reference or a borrowing call. For example,
Node returns `1` here, but a copy of `xs` at function creation would give
`0`:

```ts
function use(f: () => number): number { return f(); }
function example(): number {
  const xs: bigint[] = [];
  const f = () => xs.length;
  xs.push(1n);
  return use(f);
}
```

This example stays refused until step 35, even though `f` writes nothing.
Step 34 keeps the same capture rule for returned and stored functions.

We rejected a store with references for step 33. It would make every value
of the interpreter carry a heap, and the proofs of every construct would
change. Step 35 needs a store for shared captured state, including
collections that change outside the function value's body.

## The function type

- `TypeExpr` gets `function (span) (params : List (String × TypeExpr))
  (result : TypeExpr)` for `(x: A, y: B) => R`. The parser reads it in a
  type position, after a parenthesized parameter list and `=>`.
- `Ty` gets `fn (params : List Ty) (result : Ty)`. Two function types are
  equal when their parameter types and their result types are equal.
  Parameter names do not matter.
- In Lean, `fn [A, B] R` is `A → B → R`, and `fn [] R` is `Unit → R`. The
  result may not be `void`, and a function type may not be optional or
  nullable in step 33.

`Val` gets `fn (ref : FnRef) (captured : List (String × Val N))`. A `FnRef`
names the function's declaration in the program and its position there. The
interpreter finds the source body by the reference, and the IR evaluator
finds the lifted IR function by the same reference.

Update, 2026-12-05: the interpreter's `Val.fn` holds the file, the
parameter names and the body of the arrow function, as `Val.closure` does,
instead of a `FnRef`. The interpreter's scope does not know which
declaration it runs, so it could not build a reference. The IR evaluator
still needs a way to find the lifted function, which the next slice of
step 33 settles.

Update, 2026-12-05 (third slice): the translator now admits a parameter of
a function type and translates a call of it to a Lean application. The IR
evaluator applies a function value through the function table, as it calls a
function of the program. The translator will lift each admitted function
value to a definition of its own, and the interpreter's `Val.fn` will gain
the source position of its arrow function. The pair of the file and that
position is the reference: the lifted definition is listed under it, and
the IR evaluator finds the body there. It binds the copied captures and then
the arguments, as the interpreter does. `calls_agree` then extends to the
lifted definitions, because each one is the translation of the body that
the interpreter runs. Until a caller can pass a function value, the IR
evaluator gives no value for a call of a parameter of a function type
(`ExprExt.applyFn`). So `program_sound` holds for such a function, but it
says nothing about a call of the parameter yet.

Update, 2026-12-05 (third slice, review): the output types a parameter of a
function type as a pure Lean function, but the third slice does not check
that the function is pure. A function that changes its argument breaks the
translation. For example, in `const n = f(p); return n + p.x;`, an `f` that
sets `p.x` gives a different result in Node than in Lean. So the translator
now refuses a function type when a parameter of it may hold an object: an
array, a tuple, a map, a set, a `Date`, a `RegExp` or an interface value. It
refuses every interface value, also one with only readonly fields, because
the translator does not track readonly fields reliably. One assumption
remains. The translation holds only for an `f` that gives the same result
for the same arguments and does not throw. Otherwise `f(1n) - f(1n)` could
be nonzero in Node, and a throw would leave the Lean value meaningless.
`program_sound` says nothing about calls of `f`, and the certifier refuses
these functions, so no certificate relies on the assumption. The next slice
must apply the rule that a function value writes nothing outside itself to
the arguments that an arrow function receives, as well as to its captures.
It must also check that the arrow function cannot throw.

Update, 2026-12-05 (fourth slice): the translator now admits an arrow
function that a call of a function of the program passes to a parameter of
a function type, and writes it as `fun x => e`. It checks the rules of this
record. A captured variable must hold a primitive or a function value, and
the function must never assign it (`Lexical.unstable`). The body may change
no variable outside itself and may not read a local function. It goes
through the callback translation, which gives no output that throws. The
arguments that the arrow function receives hold no object, because the
third slice refuses a function type whose parameters may hold one. So the
rule that a function value writes nothing outside itself holds for its
arguments too, and the assumption of the third slice holds for every
function value that a caller can pass.

This slice departs from the record in three ways. First, the interpreter
runs a function with function values as written, not renamed.
`Eval.preparedBody` marks each arrow function that a call of a named
function passes (`Lexical.markStmt`), so the translator and the interpreter
see the same body, and the proofs of the translator still apply. The walk
flags a function value that reads a name in its temporal dead zone, and
then the interpreter runs the renamed function as before, because the copy
would miss the name and a name of the module could answer the read instead.
Second, the translator writes the arrow function in place as a Lean `fun`,
not as a lifted definition, and the IR evaluator gives no value for it yet
(`ExprExt.lam`). So `program_sound` holds for the caller but says nothing
about a call that passes a function value. Third, the certifier refuses a
function that passes a function value, until the IR evaluator applies
`Val.fn` and `calls_agree` covers it. The section on certificates below
still describes the goal.

Update, 2026-12-06 (fifth slice): the IR evaluator now gives an arrow
function a value. The output's `ExprExt.lam` holds the file, the parameter
names and the source body of the arrow function, and the IR evaluator makes
the same `Val.fn` from them that the interpreter makes. This departs from the
record, because the IR value names the source body, not a lifted
definition. The copy of the captured variables now lists each name once, in
sorted order. Before, it followed the order of the interpreter's list of
variables, and the proofs know only that both evaluators read the same
value for each name, not that the lists have the same order. So
`program_sound` now covers a call that passes an arrow function, until the
callee applies it. The IR evaluator still gives no value for an application
(`ExprExt.applyFn`), and the certifier still refuses the caller. Applying a
function value needs the lifted definitions and a relation between each one
and the body that the interpreter runs, which the next slice adds.

Update, 2026-12-06 (sixth slice): the IR evaluator now applies a function
value. The value names the file and the source body of its arrow function,
and `IR.findLam` finds the arrow function with that file, those parameters
and that body among the output's `ExprExt.lam` nodes. The source body holds
its position in the file, so it identifies the arrow function. The
evaluator runs the output of the body with the arguments in front of the
copied variables, at one less unit of fuel. It gives no value when the
copy names other variables than the `lam` node lists. This departs from
the record again: no definition is lifted, and the reference is the
source body. To relate each output to the body that the interpreter runs,
the translator translates an arrow function's body in a scope of only the
variables that the value copies, and at the end of each function it
translates each arrow function again from what it recorded and compares
(`checkFnValues`). The proof of `CallsAgree.apply` reads that check, so
`program_sound` now covers a call of a function value. The certifier still
refuses a function that passes one, because the callee's parameter has no
codec, and no certificate changed. The plan moves a local function passed
as a value, a function type in a type alias, a function-typed field, and a
parameter of a function type that holds an object to step 36: step 33
delivered pure function values for parameters and arrows; these extend it
and are separable.

## Which function values are admitted

A function value is admitted when its captures meet the rule above and
its body writes nothing outside itself.
A write is any of these, on a name that the body does not declare:

- an assignment, a compound assignment, `++` or `--`;
- a call of a method that changes its receiver: `push`, `set`, `add` or
  `delete`;
- an assignment to a field or an element of an object that the body did
  not create;
- a call of a local function that changes captured state.

A captured `let` or parameter must also have `Stmt.assigns` and
`Stmt.mutates` false for it over the whole enclosing function. These scans
do not establish that a collection's contents are stable, so they do not
relax the refusal of collection captures.

A function value may call a function-typed parameter, because the rule
holds for every value of that parameter. A function value may create a
nested function value. The nested value follows the same rule, and its
captures may include the bindings that the outer value captured. A function
value may not refer to itself or to the declaration that creates it, so
the lifted Lean functions need no termination proof.

Step 33 also refuses a function value whose body may throw.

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

Certificates for function-valued parameters are deferred to step 36.
The certifier still refuses the whole file when a function has such a
parameter, so a caller that only passes an arrow function gets no
certificate either. The translation and `program_sound` cover both the
caller and the application, but certification needs a codec and a link
lemma that relates the arrow function's output to what the callee does
with it. This work is separate from the evaluator agreement proved in
step 33, so step 33 is done with this narrower scope.

The current codec cannot encode a function type. A theorem over every Lean
function `A → R` would need to encode an arbitrary Lean function as a `Val`,
but a `Val.fn` must name a body in the program. No such encoder exists, so
the round trip that `Codec` requires fails. Step 36 must address this
restriction rather than assume an encoder exists.

## What stays refused

- A function value that changes state when it is called, or captures an
  array, object, map or set even if its body only reads it (step 35).
- Returning a function value, or storing one in an array, a map or an
  object that a function returns (step 34). A function-typed field in an
  object passed straight to a function of the program waits for step 36,
  as do a local function passed as a value, a function type in a type
  alias, and a parameter of a function type that holds an object.
- A function value whose body may throw.
- A generic function type, an overloaded function type, an optional or
  nullable function parameter, and a function type with a `void` result.
- `this` in a function value, and comparing function values with `===`.
- A function value that refers to itself or to the declaration that creates
  it.
