# Elaborate readonly classes before evaluation

**Status:** narrowed · **Date:** 2026-11-17

[#271](https://github.com/shihangw/tolean/pull/271) implemented the ordinary
class slice below. [#287](https://github.com/shihangw/tolean/pull/287) added
object destructuring of readonly fields without giving the bound names a
class type.

Ordinary classes use static dispatch in the accepted slice. Tolean elaborates
them before both interpretation and IR translation. It does not add a runtime
class tag or change `Eval.Val`. The existing `extends Error` parser remains
separate.

Each class becomes an interface of its readonly fields. Its constructor
becomes a free function that returns an object literal. Each method becomes a
free function whose first parameter holds the receiver. `new C(args)` calls
the constructor function. A method call passes its receiver once, followed by
its arguments, to the method function.

The constructor assigns each declared field once. Its right-hand sides become
local bindings in assignment order, so elaboration does not reorder their
evaluation. The final object lists its fields in declaration order. Readonly
parameter properties precede declared fields, as TypeScript emits them.
Generated names use a reserved prefix that the source cannot bind.

Dispatch requires the receiver's declared or inferred type to be exactly the
class. A union, `any`, an unresolved type alias, or an unknown type cannot
select a method. The pass tracks parameter annotations, local annotations, constructor
results, annotated function and method results, and class field types. It
does not claim to implement TypeScript's full type inference.

The pass checks class-instance provenance at explicitly annotated bindings
and result boundaries before it erases methods. An explicitly class-typed
local or result must use a direct `new C` expression. A plain object, a
function result, or a spread copy cannot acquire class provenance from its
annotation. Inferred locals differ: after `const c = new C(1n);`, the alias
`const d = c;` keeps the inferred class identity and permits `d.get()`.
An inferred local array such as `const xs = [new C(1n)];` also permits
`xs.length`.

A type alias to a class keeps that identity when the pass checks calls and
spreads. Source functions, methods, and constructors cannot accept class-typed
parameters, because callers could supply an object with matching fields but
no class prototype.

An inferred receiver with a known non-class type keeps its normal operation.
For example, `Map.get` remains valid when an unrelated class also declares a
`get` method. An unknown or possibly class-typed receiver still cannot use
static class dispatch.

## What is proved

The ordinary-class parser has separate token round-trip theorems for fields,
constructors, methods, the member loop and class declarations. The parser
well-formedness proof and source-text round trip include ordinary classes.
The old error-class parser and its reading theorem remain separate.

The existing `program_sound_call` theorem still relates the interpreter and
the IR on the **elaborated module**. Its value relation is unchanged.
Certificates retain the original parsed tree and prove, by kernel reduction
split into source-hygiene and structural elaboration steps, that the pass
produces the literal lowered module used in the translation theorem. This
establishes which tree the pass produces. It is not a proof that elaboration
preserves the semantics of the original class program.

The certificate chain records these as separate facts. It keeps the structural
`program_elaborated` theorem, then records the semantic-preservation boundary
as tested against Node. The translator stays tested rather than proved for a
class-bearing file.

## What Node checks

`tests/typescript/interpreter.test.ts` runs original class programs in Node and
compares their results with interpretation after elaboration. Cases cover
construction, inferred local receiver types, explicit receiver annotations,
method calls on `this`, constructor assignment order, parameter properties,
class results passed through annotated functions, rejection of plain objects
and copies, object destructuring of class fields, and unrelated `Map.get`
dispatch. These comparisons test the
semantic boundary that the Lean theorem does not yet prove. They do not
establish semantic preservation for every accepted program.

## Refusals

The pass handles one concrete class with direct field reads and static
dispatch. Inheritance, accessors, static members and generic classes stay
refused because they need additional dispatch and construction rules.
The constructor must assign each required readonly field exactly once in an
order the pass preserves, so mutable or optional fields, field initializers,
arbitrary constructor statements and duplicate assignments stay refused.
Computed class properties also stay refused.

Elaboration erases class identity, so it cannot model constructor identity,
`instanceof`, reflection, prototype operations or constructor-property reads.
Extracted methods and bare `this`, including a return of it or an argument
that passes it out, stay refused because the pass does not model those
receiver observations.
Returning `this` from a readonly `self()` method and then reading its fields
does not hide a state change. Checking a privately constructed instance's
constructor against its known class is deterministic too. Step 24 schedules
these safe receiver returns and constructor checks, which need receiver
identity and class-instance provenance in the model. They are not ownership
violations. An escaping receiver that is then changed can hide updates from
an alias, so it remains outside the ownership rule.
An arrow may read a field through lexical `this`; a nested ordinary function
cannot borrow the enclosing method's receiver.
It also refuses class-typed source parameters and explicit container
annotations that contain class types at binding, field or result boundaries.
Structural annotations alone cannot establish class-instance provenance.
Explicitly class-typed locals must use a direct constructor expression.
These checks do not forbid inferred local aliases or arrays.
Object destructuring may read a class instance's readonly fields,
but each destructured name has no class type. The existing type checks still
refuse uses that require a class method, including calls through a destructured
name.

The remaining translator checks still apply after elaboration. In particular,
this work does not introduce mutable object aliases, prototype mutation,
reflection, dynamic dispatch or arbitrary JavaScript interoperation.

Ordinary field declarations require ES2022. `Edition.lean` records the class,
field-initialization and construction operations. Earlier targets refuse the
ordinary-class parser rather than silently downlevel the original source.

Step 13 is narrowed to this implemented elaboration and its stated trust
boundary. Step 24 of the [plan](../plans/pure-typescript.md#steps) now
schedules additional class behavior and a semantic-preservation proof.
Reflection, prototype changes and changes to an escaped receiver that violate
the plan's ownership rule remain outside that work. The structural certificate
theorem alone does not settle the semantic question.
