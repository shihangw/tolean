# Go: a method with a pointer receiver returns the changed struct

**Status:** accepted · **Date:** 2026-12-31

The owner-form pass can now remove some pointers before the proved
translator handles the resulting code. No certificate covers this step. The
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
A method that only reads its receiver must have at least one result
(`BasicReader`). Neither may write package variables. A constructor returns
a struct that corresponds to a fresh address (`BasicMaker`). The statement
proof covers `y.f = x.m()` even when `x` and `y` name the same variable:
the caller takes back the changed struct before it sets the field.

The pass also handles cases outside these relations. For example, it can
assign a new pointer to an existing local with `p = &T{}`. The proof covers
`p := &T{}`, not that reassignment. For a method without results,
`BasicLender` expects a final return of the receiver after the related body.
If the source ends in an explicit `return`, the pass rewrites that statement
instead of appending another return. So the theorem does not cover such a
method, for example `func (a *Acct) Bump() { a.ops++; return }`.

No theorem yet shows that `Pointers.lower` produces a related program.
The certificate generator therefore uses the original declarations and
gives no certificate for pointer code. The next step is to check that
relation before issuing certificates. Local maps and slices with a capacity
come later.

## Alternatives

- **Pointers in the interpreter's values and in the IR.** Each proof about
  expressions and statements would get cases for them, and the output would
  still have no pointer in it.
- **Wait for the theorem before the first step.** The string translation
  would write these methods in the meantime, and it has neither the theorem
  nor the check that refuses the second name in one place.
