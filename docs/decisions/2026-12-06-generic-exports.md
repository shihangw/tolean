# One export table for every kind of declaration

**Status:** accepted · **Date:** 2026-12-06

Each translated file gives the files that import from it a summary of what
it exports. Until now that summary, `Interface` in
`tolean/TypeScript/Translate.lean`, kept one list for each kind of
declaration: constants, functions, interfaces, type aliases, enums and
unions. Error classes appeared only as a flag that says the file has some.
Every new kind needed a new list, and the import code, the export-list check
and the re-export check each searched the lists in their own order. Issue
[#499](https://github.com/shihangw/tolean/issues/499) shows the cost: a file
cannot import an error class, so programs that declare their errors in one
file and throw them from others must copy each class, and the copies are
different classes to `instanceof`.

This record replaces the lists with one table and plans the steps that make
error classes, and later ordinary classes, importable.

## One table of declarations

The summary becomes `ModuleExports`. Its table, `entries`, is a list of
`Declaration`s. A declaration holds one thing, its `kind`, a
`DeclarationKind`: a function, a constant, an interface, a type alias, an
enum or a union, with what the translator knows about it. Later steps add an
error class and a class. Three more facts about a declaration are computed
from its kind, so they cannot disagree with it:

- `name` is its key in the table, the name that the file exports it under.
- `namespace`, a `Namespace`, says whether the name means a value, a type or
  both. TypeScript tells these apart with its `SymbolFlags`, and we follow
  it. A function and a constant are values. An interface, a type alias and a
  union are types. A string enum is both, because code reads its object and
  names its type. A class will be both too.
- `origin`, a `DeclarationOrigin`, names the file that declares the
  declaration and the name it has there.

The table also holds the private interfaces, enums and unions that an
exported declaration names, because an importer must read and build their
fields. No file may import these by name.

One resolver, `ModuleExports.resolve`, finds the declaration that an import
or a re-export names. It takes the namespace that the import asks for: a
name with `type` asks for a type, and a name without it asks for a value.
It returns the first entry whose key is the name, which a file may import,
and whose namespace serves the request. It does not search the kinds in
turn. The table puts constants first, then type aliases, enums, functions,
unions and interfaces, so the first match is the one that the old lists found.
Imports, re-exports, the first pass over imported constants and the borrow
list of imported functions all go through it, so they cannot disagree about
what a name means. A read of an imported or re-exported constant takes the
origin of the declaration that the lookup finds. A message that refuses a
name of the wrong kind says which kind the file found, such as "'Color' is
a union of string literals".

The lists of each kind remain, but only as views that filter the table by
kind. The translator reads them where it needs every declaration of a kind,
such as the interfaces whose fields a file may read, and the proofs state
their facts about them.

A re-export copies the declaration with its origin unchanged. So a chain of
re-exports still names the original declaration, and its identity survives
the chain. This is the rule that the
[value re-export decision](2026-11-26-value-reexports.md) set for functions;
the table now applies it to every kind.

TypeScript merges some declarations that share a name, such as an interface
and a namespace. Tolean keeps refusing a second declaration of a name, so
each name in the table has one meaning.

## Classes as declarations

An error class becomes a structure that its declaring file owns. Today each
file has its own `Thrown` type with a case for each error class it
declares. After the change, a file's `Thrown` has a case for every class
that it can throw: its own classes, the classes that it imports, and the
classes that the functions it calls can throw. The generated Lean uses the
class's declaring file and name to identify its case. Since step 5 below,
the spec and the IR carry them too. `instanceof` of an error class stays
refused.

Ordinary classes come later. The table records each class with its methods,
so that a file that imports the class can construct it and call its methods.
Step 6 below does this.

## Calls that throw across files

A call of a function of another file that can throw was refused when
either file declared error classes, because the callee returns its own
`Thrown` (`checkCrossFileThrow`). The translator now generates a total lift
from the callee's `Thrown` into the caller's. Every case of the callee has a
case in the caller, because the caller's `Thrown` includes every case of
each callee that it calls. A class of the callee's file becomes a case named
by its origin, such as `«ship.ts:OutOfStock»`. An imported class keeps its
origin name, and `error` stays `error`. In the generated Lean, one class has
one case wherever it travels, and two classes with one name from two files
stay apart. A callee without error classes returns `JSError`, which the
lift wraps in `error`. A file without a `Thrown` of its own calls such a
function as before, with no lift.

```lean
def Thrown.«lift ship.ts» : _root_.Ship.Thrown → Thrown
  | .«error» x0 => .«error» x0
  | .«OutOfStock» x0 x1 => .«ship.ts:OutOfStock» x0 x1
  | .«errors.ts:ShipError» x0 => .«errors.ts:ShipError» x0
```

The IR has one form for a call with the lift, `bindLift`, which prints as
`(Except.mapError (lift) (f a)) >>= fun x =>`.

## Errors carry their origin

Step 4 left the lift's case map as trusted printer output. Errors in the
spec and the IR carried a class name and fields but no declaring file, so
two classes with one name from two files gave equal values. The IR
evaluator ignored the lift. A map to the wrong class of the same name
would type check when the field types agree, and `program_sound` would
still hold. Step 5 closes this gap.

An error value now holds its class's origin, a `DeclarationOrigin`: the
file that declares the class and the name it has there. The interpreter
makes `new C(m)` an error of the origin of `C`, which an import with `as`
does not change. A built-in class, `Error` or `RangeError`, has the empty
file, which no file of a program has. JavaScript cannot see the file, so
`e.name`, `message`, the fields and the class name that the Node tests
compare stay the same.

The lift is now a map in the IR. `IR.Lift` lists its cases, and each case
pairs the origin of a callee's case with the origin of a caller's case,
or none for `error`. One function, `IR.caseIn`, names the case of an
origin in a file's `Thrown`. The printer uses it for the constructors that
`throw` builds, for the lift's arms on both sides, and through
`ClassInfo.caseName` for the cases of `Thrown`. `bindLift` holds the whole
`Lift`, and the IR evaluator maps the callee's error through it
(`IR.liftError`): the error of a class goes to the class of its case's
target, with the same fields. The translator refuses a lift that maps a
class to another class, because `liftFor` checks `Lift.faithful`. The
proof relies on that check.

The proof needs each case to map a class to itself. The translator builds
the lift so (`Ctx.liftOf`), and `liftFor` checks `Lift.faithful`.
`liftFor_ok` gives that fact to `liftError_faithful`, and `exec_bindVia`
then shows that the lift returns the callee's error unchanged. A wrong
printed arm is covered only by the trusted printer link, though the
unproved `IR.liftsDeclared` runtime check narrows that gap. The printed
call names the lift's definition, so the translator checks that each
call's lift is one that the file declares with the same cases. This check
plays the part that the equal-print check plays for local functions: it is
not proved, but it makes the printed definition the map that the proof
relates. The statement of `program_sound` does not change.

The output of every accepted program stays byte-identical. Tolean still
refuses `instanceof` of an error class in a handler, but nothing in the
proof blocks it now.

`checkCrossFileThrow` is gone. A map borrow of a function of another file
that can throw stays refused in a file with error classes, because the
borrow form has no lift yet.

## Ordinary classes across files

Tolean elaborates an ordinary class before it interprets or translates a
file, as the [class decision](2026-11-17-readonly-classes.md) describes. The
class becomes its parts: an interface, a constructor function and one
function for each method. So an import of a class can become an import of
its parts, and the translator and the interpreter need no new form. Each
part is a declaration that they already import, re-export and prove.

In a project, an exported class exports its parts too. A file on its own
leaves them private, because nothing imports from it. Its certificate states
the elaboration of the file, and so its text does not change. The parts are
functions either way, so their meaning does not depend on this.

The table gets a new kind, `DeclarationKind.class`, whose entry names the
class, its origin, its fields and the result types of its methods. The
translator never resolves this entry, so it is not importable. The
elaboration of an importing file reads it instead: it replaces each import of
the class with an import of the parts, under names made from the local name
of the class. A re-export and an export list do the same. A rename with `as`
renames the constructor and the method functions in the same way, so two
classes with one name from two files stay apart. The elaboration of the
importing file then dispatches a method call on the imported class as it
does for its own class, and the call names the method function of the
declaring file.

A type cannot be renamed yet, so a class renamed with `as` has no type under
its new name. The importing file may construct it and call its methods, but
no annotation may name it. The entry records this as `typed`. Under its own
name, the class is a type too, and the rules for a class's own file apply:
a local of the class's type must come from `new`, and a parameter may not
have it.

The fields and method results of an imported class keep their types only
when the types name no declaration. A name means what it means in the
declaring file, and it could mean another class in the importing file. Such
a type becomes `unknown`, so a method call on the value is refused, while
the translator still checks a read of a field.

`program_sound` covers this without a change, because the importing file
contains only imports of interfaces and functions after the elaboration.
The elaboration itself is checked against Node, as it is in one file: the
interpreter test runs the importing programs in Node and in the
interpreter.

## Steps

1. This record and the plan step.
2. The export table: `ModuleExports`, `Declaration` and the one resolver.
   The output of every program that the translator accepts stays
   byte-identical. Messages change only where they named the wrong kind.
   `exportsError?` checks a file's own export lists against the translator
   state, not against a table, so this step leaves it alone.
3. Error classes as declarations: a file can import an error class and
   throw it. `exportsError?` moves onto the table, because an export list
   can then name an error class. A call of another file's function that
   throws stays refused, so this step does not close #499. The case of
   `Thrown` for an imported class is named by its origin: the declaring
   file's path and the declared name with a colon between them, such as
   `«errors.ts:ShipError»`. No name in the source has a colon, so a case of
   an imported class never clashes with another case. The file's own
   classes keep cases named by their own names, so no accepted output
   changes. Two classes with one name from two files can then both be
   thrown in one file, and an import or a re-export may rename a class
   with `as`, because the local name is only an alias for the origin.
   A file gets a case only for an imported class that its code names, so
   an unused import does not change what the file may call.
4. The lift from a callee's `Thrown` into the caller's, with a proof for
   `bindLift` but not the printed case map.
   This removes `checkCrossFileThrow`. Another file can then call a
   function that throws, and this closes #499. This step has landed.
5. Errors carry their origin, and `program_sound` covers the lift's case
   map. See "Errors carry their origin" above.
6. Imports of ordinary classes, with construction and method calls. This
   step has landed. See "Ordinary classes across files" above.
7. Certificates for files with imports. This step has landed, except for
   the cases that the
   [import certificates record](2026-12-07-import-certificates.md) keeps
   refused, such as a call through the lift and files whose program
   declares an ordinary class.

## What stays refused

- Import cycles. A file must be translated before the files that import
  from it.
- `export *`. A wildcard would make the table of one file depend on names
  that the file never lists.
- Declaration merging. Each exported name has one declaration.
- `import { type C }` of an error class. No annotation may name an error
  class, so such an import has no use. TypeScript also forbids `new` on a
  name that a type-only import binds.
- A handler that tests a caught error with `instanceof` of an error class.
  Tolean refuses this in one file too. Step 5 removed the proof gap that
  blocked it, so it is a candidate for the next step.
- A map borrow of a function of another file that can throw, in a file
  with error classes.
- A local that shares a name with an imported error class counts as a
  mention of the class, so the file gets a case for it. Mentions are not
  scope-aware yet.
- An annotation that names an ordinary class renamed with `as`, and an
  import with `type` of such a class, because Tolean cannot rename a type.
- `new` on a class imported with `type`, which TypeScript forbids too.
- An export list that names an imported class. An export list names only
  declarations of the file, as for functions, so the file re-exports the
  class with `from`.
- A method call on a class instance that a field or a method of an imported
  class gives back, because its type names a declaration of the other file.
- Everything that the class decision refuses in one file, such as a
  parameter of a class type, `instanceof` and inheritance.
