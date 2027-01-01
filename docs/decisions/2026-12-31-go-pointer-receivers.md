# Go: a method with a pointer receiver returns the changed struct

**Status:** accepted · **Date:** 2026-12-31

The owner-form pass can now remove some pointers before the proved
translator handles the resulting code. Certificates cover the subset below. The
[effect model](2026-12-22-go-effect-model.md) chose the owner form for such
code: the output is a plain structure, and a function that changes its
argument returns the new value. This record says how the proved path gets
there, and in which order.

## The decision

The interpreter already has this form for package variables. A function that
assigns one gets the variables as its first arguments and returns their new
values after its results (`Stmt.thread` and `Stmt.withState` in
`tolean/Go/Spec/Eval.lean`). A pointer receiver is the same thing for one
variable that the caller owns:

```go
func (c *Counter) Add(n int) int { // func Add(c Counter, n int) (int, Counter)
	c.total += n
	return c.total
}

x := c.Add(2) // x, c = Add(c, 2)
```

So a pass over the syntax tree rewrites the pointers away, and the
translator, the IR and `translate_sound` stay as they are. It also rewrites a
local `p := &T{…}` as a local struct, and a function that returns a new
`*T` as one that returns a `T`.

The pass aims to keep one name for each struct that a pointer reaches:

- The code can read or assign a field and call a method. A constructor
  can also return a local pointer, but not a borrowed receiver.
- The caller can lend a local struct, an owned local pointer or the
  receiver itself.
- The pass rejects a copy of a local pointer or a comparison of pointers.
  If it cannot rewrite a function, it leaves that declaration and the
  pointer methods it calls for the older translation to handle or refuse.

## The proof

The store interpreter in `tolean/Go/Spec/Run.lean` runs the original program.
The value interpreter in `Spec/Eval.lean` runs the owner form. The theorem
`calls_agree` in `Proof/RunCall.lean` takes both programs as inputs. For
64-bit `int`, if their bodies and signatures satisfy the stated relations,
the store interpreter can match each result or panic of the value interpreter.
The theorem does not promise that the value interpreter produces an outcome.

A method that changes its receiver returns the new struct (`BasicLender`).
If the method has no results, the pass adds a return of the receiver at the
end. If the source already ends in `return`, the pass changes that statement
instead. A reader (`BasicReader`) takes the struct by value. When a reader has
no results, `applyReader` observes normal exit from its body as the empty
tuple. This observation does not make a resultless call an expression.
A constructor returns a struct that corresponds to a fresh address
(`BasicMaker`).

## What the checker proves

`PointerPass.check` in `tolean/Go/Proof/PointerPass.lean` inspects the whole
package. It infers signatures and builds a proof for each source body. It
checks the corresponding body against the one that `Eval.program` gets from
`Pointers.lower decls`. If the check succeeds, `lower_agrees` gives
`CallsAgree` for that pair at every fuel. For a checked entry function,
`run_lower_agrees` also covers package startup. The certificate command uses
this theorem for each entry function whose owner form has a certificate.

The kernel checks `PointerPass.check source = true` with `decide +kernel`.
The certificate defines the owner form as `Pointers.lower source`, so the
proof of the translation and the proof of the pass use the same tree.
The value certificate gives a result or panic at fuel 64. A call through
`applyFunc` takes one more step. The proof uses the order from left to
right and applies `run_lower_agrees` at fuel 65. This rules out the case
where the value interpreter runs out of fuel.

The public theorem states that the store interpreter runs the source
with some fuel and returns the value of the printed function or raises
the same panic. It requires each integer argument to fit in a signed
64-bit integer. The proof constructs the corresponding store arguments.
The manifest names this theorem, not the all-orders lemma for the owner
form. Independent functions keep their all-orders theorem on the original
declarations without integer bounds. The command reports each method and
constructor with no separate source theorem. If the check fails, the command
can still certify independent functions.

The checker requires a pointer method or constructor. It needs one struct
with distinct, nonblank fields of type `int`, `bool` or `string`.
Functions, constructors and methods may take `int`, `bool` and `string`
arguments. The check matches each argument to the declared parameter in
order. It rejects pointer parameters and variadic calls. A method must
have a named pointer receiver. An entry function returns one scalar of
these types. A method can return one scalar or nothing. A constructor
returns one unnamed pointer.

Scalar expressions can call functions and readers. They include `+`, `-`,
`*`, `/`, `%`, unary `-`, comparisons and short-circuit Boolean operators. The checker also accepts
string concatenation and byte indexing. A byte can be compared with a byte
or an in-range constant, or converted to `int`. The proof excludes binary
operations on two untyped integers. Go evaluates them at arbitrary precision.
It also excludes `len` on strings because the value interpreter would need a
length limit that the pass does not supply. The check also fails on bitwise
operators, shifts and unary `+`.

A local can start with `p := &T{}` or a call to a constructor. A constructor
can return either of these expressions or its own fresh local. The checker
handles field reads and writes through a pointer, including increments and
compound assignments. It accepts calls to changing methods without results
as statements. For `y.f = x.m()`, the caller takes back the changed struct
before it sets the field, even when `x` and `y` name the same variable.

The check fails on some statements that Go allows. It rejects `var`
declarations, assignments to several targets, `_ = p.n` and a compound
assignment to a local, such as `x += 2`. You can write `x = x + 2` or `x++`
instead. When a method changes its receiver and also returns a value, the
check accepts the call only in an assignment to a field. It rejects
`return p.Next()`, `x := p.Next()` and a statement that drops the result.

The check fails on pointer copies and reassignment to an existing pointer.
It rejects package variables, including methods that write them. It accepts
`if`, `else if`, `else` and early returns. An
initializer must be an assignment or an increment or decrement that the
pass leaves unchanged. A reader without results must fall through:
the value interpreter does not handle a bare `return`. Calls to these readers
as statements are outside the check, even though it checks their bodies.

Nested value structs need a different relation. In `RunEval.lean`, both
`FieldTypes` and `HasFields` require `HoldsScalar` for each field. It is
false for a struct. The proof would need recursive field types and values,
a proof that copying preserves them and a zero value for each nested field.
The value interpreter uses `basicZeroOf`, which only handles scalar types.
The checker rejects nested structs rather than treating a struct as a scalar.

## Local slices

The checker uses the same ownership rules for slice writes that the store
proof uses. It does not take `Owned.check` as a hypothesis. For an unkeyed
`[]int` literal in a short declaration, `BasicCode.defineNew` gives the
local sole ownership of the new array. The checker verifies the element
type and zero value in both programs. It compares the literal and its
elements with the code that the pass wrote.

`BasicCode.assignElem` requires an owner and preserves that ownership.
The code may read an element, including in a return expression. It cannot
copy the slice, pass it to a call or return it. The source theorem keeps
its conclusion for an index panic. Slice parameters, other element types,
`make`, reslicing and `range` stay outside the check.

The checker accepts `len(xs)` and one `xs = append(xs, …)` immediately
after the declaration. It checks that the names refer to the built-ins.
`BasicCode.boundedAppend` uses the preceding statement to bound the length.
If the literal evaluates normally, its length equals the number of
expressions in it. Each further argument contributes one element if it
evaluates normally. The kernel checks that the sum fits in a signed 64-bit
integer. The usual panic proof applies if an argument panics.

This proof does not change the value interpreter's length limit or require
an extra premise from the caller. The original `BasicCode.append` rule
still uses that limit. Both rules use the same proof for the backing array.
The checker rejects keyed literals, spread arguments, intervening statements
and repeated growth of the same slice. A loop can declare a fresh slice
and append to it on each iteration, but cannot grow a slice declared
outside the loop.

The value certificate can cover a later indexed read when the integer
list literal and the append are the only bindings of that local. Both
bindings must be consecutive in the same block of `IR.Body`. The flat
list of bindings cannot tell whether a condition guards only the append.
Such a condition can double the number of cases in the link proof. Both
lists must have elements that `literalItem` admits. The link proof then
sees a list of the same kind as a single literal. Calls or other indexes
in the elements stay outside this rule.

A function that uses this rule can have at most four index checks, on any
slice. Eight lists that a loop reads, each under its own `if`, exhaust
Lean's heartbeat limit. So do ten lists in a single branch. The limit
stays well below both, and it counts reads of other slices because they
add to the same proof. The generator counts the checks, not the reads in
the IR, because the code for a panic can repeat the indexed expression.

## Loops

The checker compares the entire loop that the pass writes with the loop
that the proof describes. It checks the bounds and the writes in the owner
body. In particular, `p.f = e` replaces the value of `p`. The guard
`countedBodySafe` therefore protects `p` just as it protects a variable in
`p = e`. The proof in `Proof/Bound.lean` shows that the update preserves
what the bound reads. The same guard sees the assignment that takes back
the result of a changing method. This guard also lets the proved path
translate field writes in counted and condition loops without pointers.

A loop can read a receiver without changing it. The certificate recovers
its type from the struct literal or field update that bound it. The loop
proof uses the loop lemmas of earlier functions only if the body calls a
function that runs a loop, directly or through another call. Otherwise
those lemmas can make the simplifier recurse on unrelated local values.

A counted loop has the form `for i := a; i < b; i++`. The condition form
`for i < b { …; i++ }` uses a fresh internal counter. The body may read
or write fields and call methods. It cannot change the bound or the counter
except for the final increment. Both forms allow `break`. A `continue` is
safe only in the counted form, where it still runs the increment. Other
conditions, nested loops and `range` stay outside the check.

The pass proof handles an early `return` inside a loop. That does not by
itself give a certificate. The value proof needs a loop that changes a
local and has no such return. It must also cover the calls in the body.
The value interpreter runs the body over a finite list. Its fuel limits
calls, not iterations. The store theorem supplies enough fuel for a source
run with the same result or panic. If the value interpreter has no outcome,
the pass proof says nothing. It does not prove that an arbitrary loop ends.

## Alternatives

- **Pointers in the interpreter's values and in the IR.** Each proof about
  expressions and statements would get cases for them, and the output would
  still have no pointer in it.
- **Wait for the theorem before the first step.** The string translation
  would write these methods in the meantime, and it has neither the theorem
  nor the check that refuses the second name in one place.
