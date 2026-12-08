# Certificates for files with imports

**Status:** accepted · **Date:** 2026-12-07

A certificate proves that one file's translation computes what the
interpreter computes for its source. Until now a file with imports got no
certificate, because its functions call functions and read types that
another file declares, and the certificate had no way to state what it
knows about them. This record settles how the certificate of an importing
file refers to the declarations that it imports, and what it assumes about
them. It is the last step of plan step 37 and of the
[generic exports record](2026-12-06-generic-exports.md).

## The certificate holds every file that it imports from

The certificate of an importing file proves its theorems about a program of
several files: the file itself and every file that it imports from, directly
or through other files. It holds each of these files the way a single-file
certificate holds its one file:

- the characters of the source, and a theorem that the parser gives the
  printed syntax tree for them, which the kernel checks by running the
  parser;
- the Tolean IR that the translator gives for the file.

One theorem, `program_translated`, states that the translator gives the IR
of each file in turn. Each file starts from the export tables of the files
before it, as `tolean translate` gives them in a project. The kernel decides
this by running the translator on the parsed files. `Proof.translatesFiles`
is that check, and `Proof.files_sound` turns it into a `ProgramTranslation`
for the whole program, so `program_sound` applies to it.

Each function of the importing file then gets a theorem of this shape:

```lean
theorem raise_cert {N : Type} [tolean.TypeScript.JSNumber N] (g : _root_.lib.Util.Gauge) (step : Int) :
    runIn (N := N) programs ⟨"raise.ts", "raise"⟩ [(encodeGauge g), (Val.int step)] =
      some (encodeGauge (_root_.Raise.raise g step))
```

`programs` is the list of the program's files, each with its path in the
project and its parsed module. The interpreter resolves an import by that
path, as it does for any program. A file without imports keeps its old
certificate, whose program is the single file `""`.

## What the certificate assumes about the imported declarations

It assumes nothing about them beyond what a single-file certificate assumes
about its own file. The parser and the interpreter are trusted, and the
translator and the printer are not. The importing certificate does not
import the certificate of the file it imports from, and it does not need
that file to have one. Instead, it checks again that the parser gives that
file's tree and that the translator gives that file's IR.

The link proof of each function unfolds the IR and the printed Lean
definitions of every function that it calls, in its own file or in another,
as it already did for calls inside one file. The certificate refers to an
imported declaration by the name that the printer gives it, such as
`_root_.lib.Util.clamp`, and by its IR in `importedDecls1`. For an imported
interface, enum or union, the certificate writes its own codec, as it does
for the file's own types.

The chain manifest of an importing file has a proved parse node for each
file of the program, with the theorem `importedProgram{n}_parsed` of the
certificate. So `tolean chain trust` and the graph show each parse that the
certificate proves.

We chose to check each imported file again, not to reuse its certificate,
for three reasons:

- A certificate's theorems are about the one-file program `""`. Before an
  importing certificate could use them, it would need a lemma that a call
  runs the same way when the program has more files. No such lemma exists
  yet.
- A file whose own certificate is refused can still serve the files that
  import it, when the functions that they call can be proved.
- The kernel's work is small: it parses each file and translates it once
  more. That work grows with the size of the import closure, not with the
  number of functions.

The cost is that the certificate of a file deep in a chain repeats the work
for every file below it.

## What stays refused

The certifier refuses these cases, each with its reason:

- A function from another file that the importing file calls, directly or
  through other functions, has a loop, a callback, a local function, a
  Record read or a function value, calls itself, or throws an error class.
  The proof of such a function needs lemmas that the certifier writes only
  for the functions of the file that it certifies. A callee that throws a
  plain `Error` is fine, and the theorem of its caller keeps the thrown
  value, as `callIn` does.
- A call through the lift of another file's errors (`bindLift`).
  `program_sound` covers the lift's case map since errors carry their
  origin (`liftFor_ok`, `liftError_faithful`, `exec_bindVia`), so the
  lift itself is not the gap. The translator uses `bindLift` whenever the
  caller's file has a `Thrown` type and calls a throwing function of
  another file, even if the callee throws only a plain `Error`. The
  caller's result is then an `Except` over its file's `Thrown` type. The
  certifier has no codec for a `Thrown` type, so it cannot state the
  caller's theorem. A file that throws an error class has no certificate
  for the same reason. A callee that throws an error class is separately
  refused under the first item.
- A file of the program that declares an ordinary class, whether the
  importing file itself or a file that it imports from. A file may import
  an ordinary class in translation, but the certifier refuses it because
  the kernel checks each file before cross-file class elaboration.
- A file that the importing file imports from when that file has a trusted
  type alias.
- Two files of the program that declare a type with one name. The codecs
  are named by the type's name, so they would clash.
- An import that only the project's module resolution maps to a `.ts`
  file: `"./base.js"` under `bundler` or `node16` resolution, or an
  extensionless import under `bundler`. The project rewrites such a path before it translates
  the file. The kernel translates the file with the paths that its source
  writes, and the interpreter does not map a `.js` path to a `.ts` file. So
  the certifier refuses the file and names the import.

## Changes to the interpreter

`Eval.resolvePath` split paths with `String.splitOn`, which the kernel does
not evaluate. The kernel must evaluate it, because the translator resolves
each import with it. It now splits through lists of characters, with the
new `Eval.splitPath`. The theorem `Coverage.splitPath_eq_splitOn` proves
that it gives the same result as `String.splitOn "/"` for every string, so no
output changes. The coverage theorems about `resolvePath` now state their
hypotheses with `splitPath`.
