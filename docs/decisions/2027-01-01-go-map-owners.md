# Go: only the owner may use a local map

**Status:** accepted · **Date:** 2027-01-01

Go copies a reference when it assigns a map to another variable. Both
variables then see writes to the same entries (Go specification,
[Representation of values](https://go.dev/ref/spec#Representation_of_values)
and [Assignments](https://go.dev/ref/spec#Assignments)). The store interpreter
models this sharing with an address. The value interpreter cannot model it
by giving each name its own list of entries.

We will therefore allow a local map only where a map operation names its
owner directly. An ordinary identifier read must not produce the map as a
value. Otherwise a binding could copy it, a call could pass it to another
function or a return could let it escape.

Both the value interpreter and the IR evaluator must enforce this rule
in the same change. `translate_sound` covers every list of argument values,
not just arguments of the declared types. If only the source interpreter
refused to read a map argument, the IR could still return it. We will keep
the theorem without a typing premise. Until both evaluators enforce the
rule, the [map operations](../plans/go-proofs.md#local-maps) remain separate
from program evaluation.
