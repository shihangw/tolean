---
name: spec-conformance
description: Keep every interpreter, translator and trusted value model faithful to the language's official specification. Use before you change or review `*/Spec/*.lean`, a translator, generated-output semantics, or the tests and docs that describe them.
---

# Spec conformance

NEVER diverge from the official specification. No exception for coverage, convenience, schedule, or agreement with a compiler.

Authority:
- Go: The Go Programming Language Specification (https://go.dev/ref/spec). For a modeled standard-library call: that package's official documentation.
- TypeScript: the editions and sections recorded in `tolean/TypeScript/Edition.lean`.
- A compiler or runtime (`gc`, `go run`, `tsc`, `node`) is evidence, never authority. Differential tests find bugs; they do not define behavior.

Rules:
- Accepted program ⇒ every result the output can give is a result the specification requires or permits for that program. Anything else is a bug, not a limitation.
- Never encode one implementation's choice as semantics: evaluation order the specification leaves open, inlining, panic or error message text, capacity growth, map iteration order, integer width.
- Specification leaves behavior open ⇒ the model allows every permitted behavior, and a theorem claims only what all of them share. Otherwise refuse. Never pick one.
- Implementation-defined value that must be fixed to translate at all ⇒ a named assumption, visible in the output and the guide, with a decision record and the user's approval first. Approved so far: Go `int` width (64 default, 32 switch; `docs/decisions/2026-12-22-go-effect-model.md`).
- Every interpreter rule names its specification section in a comment. No section to cite ⇒ do not add the rule.
- No translation without semantics: a construct enters a translator only after the interpreter defines it. A translation path without a soundness proof must not grow.
- Unsupported ⇒ refuse with location and reason. Never approximate (drop part of a value, assume non-nil, keep an initial value, treat distinct things as equal).
- Found divergence ⇒ issue plus regression test; fix it or refuse the program in the same PR. Never document it and keep it.
- Review: a PR that breaks a rule above fails review, even when every test against the compiler passes.
- Go effects: only store, panic, world (same decision record). New mutable construct ⇒ extend the store model and the owner-form inference; no per-construct aliasing check.
