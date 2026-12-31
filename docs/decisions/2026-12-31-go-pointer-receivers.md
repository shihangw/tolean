# Go: a method with a pointer receiver returns the changed struct

**Status:** accepted · **Date:** 2026-12-31

The proved path refuses every pointer, so the older string translation writes
each method with a pointer receiver, and no theorem covers it. The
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

The pass accepts a pointer only when one name can reach its struct:

- A receiver or a local pointer is used only to read or assign a field, to
  call a method, or as the whole value of `return`.
- The target of a call is a local struct, an owned local pointer or the
  receiver itself.
- A second name for the pointer, a comparison of pointers, a `nil` pointer
  and a pointer inside a struct or a slice keep the whole function out of the
  pass, together with the methods that it calls. The string translation then
  writes these functions or refuses them.

## The proof

The pass is not trusted. `tolean/Go/Spec/Run.lean` runs the original program
over a store with real pointers. A theorem has to say that a run of the
rewritten program gives the result that this interpreter gives for the
original. `Proof/RunCall.lean` proves the same statement for package
variables (`BasicWriter`), and it is the model for this proof.

Until that theorem exists, a certificate has no theorem for a function that
the pass changed. It still covers the other functions of the package. The
order of work is:

1. The pass, with corpus cases and the differential test against Go, for
   functions without a certificate.
2. The theorem for methods that change their receiver and for local pointers.
3. Certificates for these packages.
4. The same steps for local maps, and then for slices with a capacity, which
   replaces the check in `tolean/Go/Translate/Owned.lean`.

## Alternatives

- **Pointers in the interpreter's values and in the IR.** Each proof about
  expressions and statements would get cases for them, and the output would
  still have no pointer in it.
- **Wait for the theorem before the first step.** The string translation
  would write these methods in the meantime, and it has neither the theorem
  nor the check that refuses the second name in one place.
