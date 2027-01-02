# Go: only the owner may use a local map

**Status:** accepted · **Date:** 2027-01-01

Go copies a reference when it assigns a map to another variable. Both
variables then see writes to the same entries (Go specification,
[Representation of values](https://go.dev/ref/spec#Representation_of_values)
and [Assignments](https://go.dev/ref/spec#Assignments)). The store interpreter
models this sharing with an address. The value interpreter cannot model it
by giving each name its own list of entries.

We will therefore allow a local map only where a map operation names its
owner directly. No ordinary expression may produce a map or a value that
contains one. Both evaluators must check every part of a value before an
ordinary read. Otherwise a struct copy could share a map field. A slice
element or a tuple component could also expose a map without reading the
owner by name. The same rule applies when an evaluator builds a compound
value. Only the owner binding may take the result of map creation.

Both the value interpreter and the IR evaluator must enforce this rule
in the same change. `translate_sound` covers every list of argument values,
not just arguments of the declared types. If only the source interpreter
refused to read a map argument, the IR could still return it. We will keep
the theorem without a typing premise. Until both evaluators enforce the
rule, the [map operations](../plans/go-proofs.md#local-maps) remain separate
from program evaluation.

A separate environment for map owners would keep maps out of the value
type. We chose recursive checks instead because a second environment would
change how both evaluators carry state through branches and loops. Each
scope would also have to track which of two bindings hides the other.
The existing environment already handles shadowing.
