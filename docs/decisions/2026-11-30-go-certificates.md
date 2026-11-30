# Go: certificates for the printer link

**Status:** accepted · **Date:** 2026-11-30

The Go translator is proved up to the printer: when the evaluator of the IR
gives a value, the interpreter gives the same value. The printed Lean is
text, so no theorem can state for every program that it computes what the
evaluator gives. TypeScript closes that gap for one file at a time with a
certificate, and step 5 of the shared core plan asks the same for Go.

## The decision

A Go package gets a certificate the way a TypeScript file does: with
`"certify": true` in its settings in `tolean.json`, or with the `--certify`
flag of `translate-go`. The certificate goes next to the translation, and the
translation's manifest records it. A first version had its own command,
`tolean certify-go`, which needed the module and the namespaces of the
translation again. It was dropped before it merged, because one command
surface for every language is simpler to learn and to script, and the
project file already knows the output and the namespace.

The certificate holds the
declarations that the parser read, as a Lean term, and the IR that
`Pure.translateFuncs` gives for them. The kernel runs the translator and
checks the IR with `decide +kernel`. For each covered function, a link
theorem states that the printed definition computes what `IR/Eval.lean`
gives, and the `go_link` tactic proves it by unfolding the evaluator and
splitting each `if`. The theorem about the interpreter then follows from
`translate_sound`.

The manifest marks each theorem as proved, and the translator as proved
when every function of the output has one. `Chain.withCertificate` takes
`parserProved := false` for Go, so the manifest keeps the parser tested and
makes it a link of each theorem, instead of claiming a proof of the parse.

The certificates cover functions whose parameters and results are `int`,
`int64`, `bool`, `string`, a struct of the package, or a slice of one of
these, and whose bodies and callees have no loop. A function that can panic is covered too: its result is `.error` of
the message. The certificate lists each other function with the reason, and
the translator refuses to certify a package where no function is covered.
The functions are picked automatically, so a user names none.

A theorem states its parameters and result as the interpreter's values, so
each printed type needs an encoder to `Eval.Val`. A struct's encoder is a
definition in the certificate: `encPoint p` is `.strct` of each field of `p`,
in the order that the type declares them, as the interpreter builds a
struct. A slice maps the encoder of its elements, so `[]Point` is
`.slice (ps.map encPoint)`. A function with several results prints a tuple
`A × B × C`, and the interpreter returns `pair a (pair b c)`, so the
encoder of `t` is `Val.pair (encA t.1) (Val.pair (encB t.2.1) (encC t.2.2))`.
A slice of slices nests the encoder, so `[][]int` is
`.slice (xss.map fun xs => .slice (xs.map .int))`. For `xss[i][j]`, the
output evaluates `xss[i]` before it panics on `j`, also when `i` is out of
range, so `go_link` has a lemma that such an element is still a slice
(`getD_map_slice`), and `go_and` splits the equations of a matched list.
The encoders live in the certificate, not in the
library, because the printed structures belong to the translation. The
`go_link` tactic gets one lemma for slices: `sliceAt_eq` writes `xs[i]` with
the same test of the index as `Go.sliceFault`, so one split decides the
index on both sides.

## What stays open

- **The parser.** The Go parser is a `partial def`, so the kernel cannot run
  it. A certificate states its theorems about the declarations that the
  parser gave, and the test against `go/parser` remains the evidence that
  they are what the source says. TypeScript's certificates check the parser
  too, because its parser is total. Making the Go parser total would close
  this link, and it is a separate change.
- **Loops.** A loop needs a lemma that runs the fold as the printed
  `List.foldl` or `forIn`, as TypeScript's loop lemmas do.
- **Methods and package state.** A method's printed name and a function that
  takes the package's variables need their own theorem shapes.
