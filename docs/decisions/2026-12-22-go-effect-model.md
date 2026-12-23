# Go: one effect model, owner form first, and a chosen width for `int`

**Status:** accepted · **Date:** 2026-12-22

An [audit against the Go specification](../plans/go-proofs.md#audit-against-the-specification)
found four accepted programs whose Lean output gives a result that Go does
not, and five whose output Lean rejects. All nine reach only the unproved
string translation. Most of them involve an effect: a write through a shared
slice, the identity of an error value, or package initialization. The
translator handled each kind of mutable value with its own syntactic check,
and each new feature added another check. This record replaces those checks
with one model.

The rule behind every choice here is the one in the `spec-conformance`
skill: the output never diverges from the official specification. A program
that Tolean accepts gives only results that the specification requires or
permits. A compiler such as gc is evidence, and it is never the authority.

## Three effects

A Go function means more than its return value. It reads and writes memory,
it can panic, and it can call code outside the package. The interpreter
gives every function that full meaning: it takes the world and the store,
and it returns an outcome with the new store and the new world. The store
is the memory that Go values share. The world is everything outside the
package.

Only three effects exist in the model, and each one is a standard monad
layer in the Lean output.

| Effect | What it covers | Lean output |
|---|---|---|
| Store | Slices with a backing array, an offset, a length and a capacity; pointers; maps; package variables; variables that a closure captures | `StateM Store`, or no layer in the owner form below |
| Panic | Run-time panics and `panic(v)` | `Except Panic` |
| World | A call of a method on an interface parameter, such as a store of records | State over the model of that interface |

A function uses only the layers it needs, so a function that computes and
does nothing else stays a plain Lean function. Each layer is proved once,
and a new construct states which layers it uses. It does not bring a new
safety check of its own.

A panic is an outcome, but its message is not part of the claim. The
specification defines which operations panic and that the value is a
`runtime.Error`. It does not define the text. A theorem therefore says that
the function panics and with which kind of error, and the text that gc
prints stays out of the semantics.

Where the specification leaves a choice open, the model does not pick. The
order of evaluation between operands, and the order of a `range` over a map,
have several permitted results. The interpreter describes the set of all of
them, and a theorem about a function holds only if it holds for every one.
The translator accepts a function when all permitted orders give the same
result, and it refuses the function otherwise. This removes the rules that
copied gc's order of checks.

## What stays refused

| Go | Reason |
|---|---|
| Goroutines, channels, `select` and package `sync` | The result depends on the scheduler, and a data race breaks Go's memory safety |
| Package `unsafe`, cgo and reflection | The specification does not define their results |
| Direct input and output, time and random numbers | They reach the world without an interface that the proof can model |
| A loop or recursion without a termination measure | Lean needs a proof that it ends |

`defer` and `recover` come after the panic layer, because they are defined
in terms of it. A standard-library call is accepted only from an allow-list,
and each entry cites the documentation of its package. Errors get an
identity, so two calls of `errors.New` with the same text are different
values, as the documentation of `errors.New` says.

## Owner form first

Go's memory is like Java's with two additions. Every pointer, slice, map and
closure is a reference, any number of names can reach the same object, and
all of them can write to it. Nothing like Rust's ownership restricts this.
The additions are that a pointer can point inside an object, and that two
slices can share one backing array with different lengths.

The interpreter models this sharing in full, for every program. The
question was what the Lean output looks like.

**The decision is the owner form first.** The translator accepts a function
when each mutable object has one owner at a time. A move passes the owner
on, and a call can borrow the object until it returns. The output is then
plain lists and structures with no store, and a function that changes its
argument returns the new value. This is the translation that
[Aeneas](../vs_aeneas.md) uses for `&mut` in Rust. A function with real
aliasing is refused, with the position of the second name.

Go has no borrow checker, so Tolean infers the ownership. The inference
does not have to be trusted. Each certificate proves that the owner-form
output agrees with the interpreter, and the interpreter has the shared
store. If the inference is wrong, the certificate fails and the program is
refused. A wrong inference cannot produce a wrong theorem.

The alternative was to add a heap form at the same time. That form writes
aliased programs as Lean code over an explicit `Store`, and it accepts every
program. It was not chosen as the first step, because proofs about such
functions need a frame argument for every write, and most Go code does not
need it. The heap form stays a later and separate step. The store layer in
the table above is where it will attach.

## The width of `int`

The specification says that `int` and `uint` have the same size, and that
this size is 32 or 64 bits. The compiler fixes it for each target
architecture. It is 64 bits on amd64 and arm64, and 32 bits on 386 and
32-bit ARM.

**The decision is a chosen width, 64 by default, with a switch to 32.** The
width is a setting of the translation, and the output states it. Go's `int`
becomes Lean's `Int64` at width 64 and `Int32` at width 32, and `uint`
becomes `UInt64` or `UInt32`. Go's `int64` is always `Int64`. These Lean
types wrap on overflow as two's complement, which is what the specification
requires for signed and unsigned integers. A theorem is then a claim about
the program on a target of the stated width.

Today the translator writes `Int` and wraps each result with `Go.wrap64`.
That form is correct at width 64, but its type does not say that the value
is bounded, and it has no 32-bit counterpart. The move to `Int64` changes
the value model, the interpreter, the IR and every proof about arithmetic,
so it is its own step in the plan. It comes after the wrong results are
fixed.

The two forms differ for a person who proves a claim. Lean's `omega` tactic
decides linear arithmetic over `Int` and `Nat`, and it does not read
`Int64`. A goal about `Int64` goes to `bv_decide`, or the proof first moves
to `Int` with `Int64.toInt` and its lemmas. The library will provide those
lemmas for the operations that the translator writes.

The alternative was to refuse `int` and accept only the sized types. It was
rejected because nearly every Go program uses `int`: it is the type of
`len`, of an index and of an untyped integer constant in a variable.
