# Go: certificates for the printer link

**Status:** accepted · **Date:** 2026-11-30

The Go translator is proved up to the printer: when the evaluator of the IR
gives a value, the interpreter gives the same value. The printed Lean is
text, so no theorem can state for every program that it computes what the
evaluator gives. TypeScript closes that gap for one file at a time with a
certificate, and step 5 of the shared core plan asks the same for Go.

## The decision

`tolean certify-go` writes a certificate for one package. It holds the
declarations that the parser read, as a Lean term, and the IR that
`Pure.translateFuncs` gives for them. The kernel runs the translator and
checks the IR with `decide +kernel`. For each covered function, a link
theorem states that the printed definition computes what `IR/Eval.lean`
gives, and the `go_link` tactic proves it by unfolding the evaluator and
splitting each `if`. The theorem about the interpreter then follows from
`translate_sound`.

The first certificates cover functions whose parameters and results are
`int`, `int64`, `bool` or `string`, and whose bodies and callees have no
loop. A function that can panic is covered too: its result is `.error` of
the message. The certificate lists each other function with the reason, and
the command refuses a package where no function is covered.

## What stays open

- **The parser.** The Go parser is a `partial def`, so the kernel cannot run
  it. A certificate states its theorems about the declarations that the
  parser gave, and the test against `go/parser` remains the evidence that
  they are what the source says. TypeScript's certificates check the parser
  too, because its parser is total. Making the Go parser total would close
  this link, and it is a separate change.
- **Loops.** A loop needs a lemma that runs the fold as the printed
  `List.foldl` or `forIn`, as TypeScript's loop lemmas do.
- **Structs, slices, tuples and named types.** Each needs an encoder from the
  printed Lean type to the interpreter's values.
- **Methods and package state.** A method's printed name and a function that
  takes the package's variables need their own theorem shapes.
- **Chain manifests.** `certify-go` does not record the certificate in the
  translation's manifest yet. `Chain.withCertificate` states that the
  certificate also proves the parser, which a Go certificate does not.
