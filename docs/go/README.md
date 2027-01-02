# Go

Tolean translates Go code that has effects. A function that calls methods on
an interface, such as a database store, becomes a function in a state monad,
so a proof can plug in a model of what the interface does. The
[README](../../README.md) describes the parts that all languages share.

[This graph](verification.svg) shows the verification chain for Go. It
marks which links are proved, tested against a reference, or trusted.

## The translator

### Parsing

`tolean/Go/Syntax/` puts on every node the span that `go/ast` gives it, and it
inserts semicolons at line breaks as the Go specification requires. It reads:

- **Declarations:** `package`, imports, `const`, `var` and `type` (including
  aliases), each alone or grouped; functions and methods.
- **Types:** names and qualified names, pointers, arrays, slices, maps, structs
  (with embedded fields and tags), interfaces (with embedded interfaces),
  function types and `...` parameters.
- **Statements:** blocks, `:=`, `=` and the compound assignments, `++` and
  `--`, declarations, `return`, `break` and `continue`, `if` with an init
  statement and `else`, the three forms of `for`, `range` with `:=`, `=` or
  no variables, `switch` with an init statement and a tag, type switches and
  `defer`.
- **Expressions:** names; integer (decimal, hex, octal, binary, with
  separators), floating-point, rune, string and raw string literals; composite
  literals, including those whose element type is left out; selectors,
  indexing, two-index slicing, calls with `...`, unary and binary operators,
  type assertions and function literals. Like `go/parser`, it does not read `T{` as a
composite literal in the header of `if`, `for` or `switch` when `T` is a plain
type name, unless the literal is in parentheses.

The parser refuses generics, channels, `go`, `goto`, `select`, labels,
`fallthrough`, three-index slices, `[...]T` arrays, imaginary literals and
non-ASCII names. It reads type switches, type assertions, function literals
and `defer` even though the translator refuses them, so that a file can be
read when the translator needs only some of its declarations.

`tests/go/check` checks the parser against `go/parser`.
`tests/go/goast` prints the tree from `go/parser` in the same S-expression
form, with columns counted in code points, and it refuses the node kinds that
the Lean parser does not read:

- For `corpus/parse/accept/*.go`, both parsers must accept the file, and the
  two trees must be equal, spans included.
- For `corpus/parse/reject/*.go`, the Lean parser must refuse the file. The
  first line gives the line, the column and part of the message to expect.
- Any Go file named on the command line is checked like an accepted file.

### Translation

`tolean/Go/Translate.lean` translates one Go package at a time. It starts
from the functions named with `--root` and keeps only the declarations they
reach, so a file can hold code that Tolean does not support:

```sh
tolean translate-go --root Post --erase-type Log --erase-package time \
  Ledger.lean Ledger ledger.go
```

Ordinary translation can leave out a function that Tolean cannot read, as
long as no root reaches it. This covers a generic function with a constraint
other than `any`, and a function whose body uses Go that the parser refuses,
such as `select`. Tolean reports the refusal when a root reaches the function.
It also reports it when the
function might assign a package variable that a root reads, because the output
would keep the variable's initial value. A syntax error stops translation if
the parser meets it before it skips the rest of the body. Tolean assumes that
Go accepts the source. The `parse` command and certificates still refuse all
of these.

The output writes a package-level variable as a definition with its first
value, so Tolean refuses a variable that the package can change before a
root reads it. Go runs every `init` function before any other function of
the package, and a function that no root reaches can run before a root does.
Tolean therefore refuses a reached variable when any function of the
package, or the first value of any variable, assigns it or takes its
address. A number, a string, a boolean or an error changes in no other way.
A slice, a map or a pointer can also change through another name. The
translation checks only the reached functions for such a write, and an
`init` function is never reached. So if a variable may hold one of these
three, Tolean refuses it when code that is not reached names it, or calls a
function that can hand its value on. A `main` that only prints an element
through a reached function is fine. A variable that the proved path passes
as a parameter follows its own rules, given below.

Go also computes every variable that no root reaches, including `var _ = …`,
and runs every `init` function, before any root can run. The output leaves
them out. Tolean looks at this code by its form alone. It does not follow
values, calls or loops.

Tolean refuses the package only when an `init` function calls `panic`,
`os.Exit` or `log.Fatal` as a statement that is certainly reached: at the top
level of its body, after only statements of the silent kind. Even then, it
only warns if Go can leave the file out of a build: a file with a `//go:build`
or `+build` line, with a name that starts with `_` or `.`, ends in `_test.go`
or names a system or an architecture, such as `x_windows.go`, or with
`import "C"`. Tolean does not evaluate the constraint. The rule above for
reached variables still applies: code that can change one of them is refused.

Tolean is silent about these forms, which cannot fail:

- literals, constants and reads of variables
- composite literals of such forms, with map keys of a basic or pointer type,
  and arrays and structs of at most 64 MiB
- function literals that are not called, and method expressions of the
  package's types
- conversions between basic types, and `(*T)(nil)`
- `make` with constant sizes below 2²⁴ and `new` of a type, for at most
  64 MiB of elements, and `len`, `cap` and `append`
- operators that cannot panic: division and shifts by a suitable constant, and
  `==` with a constant or `nil`
- `errors.New`, `fmt.Errorf` and `fmt.Sprint` of literals and `errors.New`
  calls, and the other library calls that Tolean can leave out elsewhere
- `regexp.MustCompile` of a constant pattern with only plain characters,
  simple classes, groups, `?*+|^$` and escaped punctuation
- in an `init` function: assignments to variables, and `if` and `else`

These forms assume that there is enough memory. For everything else, Tolean
translates the package and prints a warning: it assumes that this part of
initialization finishes normally. This covers every loop, every index, every
write into a map and every call of a function of the package, so a table that
a loop fills and registration through a function give a warning. So does
`fmt.Errorf` of an error variable, as in `fmt.Errorf("%w", ErrNotFound)`.
The output has each assumption in a comment after its first line, and the chain manifest has it as
a trusted node of kind `assumption`, so `tolean chain trust` lists it. One
comment gives up to five places of a variable or `init` function.

The check does not look into imported packages. In a project, each package
that Tolean translates gets this check.

A struct can embed another struct. The embedded field has the name of its
type, so `Dot{Point: Point{X: 1}}` sets it, and `d.X` reads the promoted field
as `d.Point.X`. Promoted methods are not supported. An interface parameter can
call a method that its interface gets from an embedded interface of the same
package.

Three forms of local mutation work in ordinary translation, without certificates:

- A local struct can change. `b.N = 1`, `b.V.N += 2` and `b.N++` assign its
  fields, also through an embedded struct. A local such as
  `c := &Counter{N: n}` or `c := newCounter(n)` points to a struct of its own,
  and Tolean treats it in the same way.
- A local `m := make(map[int]int)` supports `m[k] = v`, `m[q]` and
  `v, ok := m[q]`. The newest write wins. A missing key gives the zero
  value and `false`, while a stored zero gives zero and `true`. An integer
  update such as `m[k] += 1` evaluates the key once. `len(m)` counts distinct
  keys. A size hint can be a name or a literal, and it changes nothing.
- A local slice that starts as `[]T{…}`, `make([]T, n)` or `var xs []T`
  supports `xs[i] = v`, `xs[i] += v` and `xs[i].N = v` when its elements are
  plain values. `sort.SliceStable` works with a function that returns one `<`
  or `>` between the same field of two elements.

`append` can write to the array of its first argument, past the end of that
slice, when the array has room. Another slice of the same array would then
see the write, but the output keeps each slice as a separate list. So Tolean
accepts these forms only:

- `xs = append(xs, v)`, when `xs` is a local slice that started as in the last
  item of the list above and that no other name can share.
- `return append(xs, v)`, for such a local slice or for a parameter.
- `append` to a new slice, such as `append([]int{}, v)`.

A function of the package that returns `append(p, v)` for its parameter `p`
must get a new slice for `p` from each caller in the package. The output
shows only the result of such a function. If you call it from your own Go
code, the call can also write past the end of the slice that you pass.

Map keys and values can be integers (`int`, `int64` or `byte`), booleans or
strings. They can also be arrays of these types or flat structs with named
fields of these types. A local struct such as `s := Store{items: make(map[int]int)}`
can hold maps if every field starts with its own `make`. Use `s.items[k]` as
you would `m[k]`.

A method with a pointer receiver can change a local struct. The Lean method
returns its results and then the updated struct, so `got := c.Add(1)` sets
both `got` and `c`. Such a call must be a statement, the only value of an
assignment, or the only result of a `return`. A method that only reads its
receiver can stand anywhere. Tolean assumes that a receiver is not `nil`.

A function can return a pointer if every `return` gives a new struct: `&T{…}`,
a local that points to one, or a call to another such function. The caller
must keep the result in a new local.

A local struct can also stand for an interface parameter, as in `apply(c, n)`
or `apply(&b, n)`. The Lean call runs `apply` with the struct as its state, and
then stores the final state in the local. The function can have only one
interface parameter for this. It cannot panic or return an interface.

Neither the pointer nor the map can be copied, and the map cannot escape the
function. This also rules out copies of the struct that holds the map, because
both copies would share the map. Map iteration is not supported.

Tolean refuses a write to a slice if any statement of the function could give
the slice a second name, such as `ys := xs`, `s := T{xs: xs}` or a call to a
function that stores or returns its argument. A function can write to its own
slice parameter if its callers pass such a local slice. The Lean function
returns the written slice after its results, so a root cannot do this. A
`range` loop with an element variable cannot write to the slice it reads.

An index out of range panics, so the Lean function returns
an `Except`. When a statement has both an index and a call that can panic, Go
can run the call first. Tolean refuses this, except when the index is in the
call's own arguments or receiver.

A counted loop can go up, as in `for i := a; i < b; i++`, or down, as in
`for i := a; i > b; i--`. It can hold `break`, `continue`, `return` and other
loops. Its body cannot change the counter or the bound `b`. The forms with
`<=` and `>=` need a literal or `len(xs)` as the bound, because with another
bound the counter could wrap and the loop could run forever.

A function can take another function, as in `apply(x, twice)`. The parameter
becomes a pure Lean function. So Tolean accepts only a named function, or
another such parameter, and refuses one that has effects, can panic or writes
to an argument. A root cannot take a function.

A root can also reach a generic function if each type parameter has the
constraint `any` and the arguments of each call give its type. The Lean
function then has a type argument. Tolean refuses `f[int](x)`, other
constraints, a zero value such as `var x T`, and a generic function that
mentions a package variable. Certificates do not cover generic functions.

The generated code imports `tolean/Go/Spec/Basic.lean`, the trusted model of
Go values. Review it with care.

- A function that calls a method on an interface parameter, such as a store,
  becomes a function in `StateM State`. The interface becomes a structure that
  holds the methods the code calls, so a proof can plug in a model of the
  store.
- A `range` loop over a slice becomes its own recursive function. `continue`
  is the recursive call, `break` returns the locals that the loop changes, and
  `return` leaves the function with its result.
- A `break` in a `switch` leaves only the `switch`, also inside a loop. The
  output moves the code after an `if` that breaks into the other branch.
  Tolean refuses a `break` when it cannot move that code, as when the `if` has
  an init statement and more code follows it.
- The output leaves out code that can never run, such as a statement after an
  `if` or a `switch` whose branches all return.
- `int` and `int64` arithmetic wraps as Go's does, through `Go.wrap64`. A
  proof shows that the values stay in range and then reasons over `Int`.
- Each definition comes after the ones it uses, as Go initializes package
  variables in the order of their dependencies. Tolean refuses a recursive
  function, because Lean needs a proof that it ends. It also refuses a
  variable whose first value can panic.
- Only an error compares with `nil`. The output writes a nil slice and an
  empty slice as the same list, so `xs == nil` is refused.
- An `error` is `Option GoError`. Tolean models how an error was made
  (`errors.New`, or `fmt.Errorf` with a leading `%w`) and drops the rest of
  the message.
- Code that only feeds observability is erased. A statement is erased when it
  reads a value of a type named by `--erase-type` or calls a package named by
  `--erase-package`. Tolean refuses to erase a statement unless it only
  assigns through the erased value, so that erasing it cannot change any
  other value. The statement can hold an `if` or a `range` around such
  assignments. A write through a pointer needs a guard such as `if log != nil`.
  Tolean refuses calls in the condition or range, and an index or division
  on the right of an erased assignment, because these could panic. It also
  refuses a condition that compares two variables, because Go can panic when
  it compares two interface values. An argument passed to an erased
  parameter must also be safe to leave out. A field may hold the erased
  pointer, even a nil one. Reading the pointer is safe, but reading through
  it is not. A fresh struct or a constructor with a single return can supply
  the argument when the arguments and fields have no effects and cannot panic.
  For ordinary function and method calls, the output can also run checks in
  the fields of an erased struct literal. It runs them at the argument's
  position, even though it does not pass the struct.

`tests/go/check` also translates each package in `corpus/translate/*/` with
the options in its `args` file. The result must equal the committed `.lean`
file in the same directory, and Lean must compile it. The corpus package
`ledger` posts a double-entry journal entry, and `fees` computes the fee on
a transfer with pure functions.

### Proofs about signed integers

The translator still writes `Int` with `Go.wrap64`. For proofs that use
Lean's `Int64` or `Int32`, import `tolean.Go.IntOmega` in the proof file.
The two tactics share the same rules. Both can use bounds on `Int` and
`Nat`, including the length of a list.

```lean
import tolean.Go.IntOmega

example (x : Int64) (h : x < Int64.maxValue) : x < x + 1 := by
  int64_omega

example : Int32.maxValue + 1 = Int32.minValue := by
  int32_omega
```

The tactics account for overflow exactly. The first example needs the
bound because adding one to the largest value gives the smallest value.
Multiplication needs a constant factor. Division and remainder need a
constant divisor. Signed division rounds toward zero. The tactics do not
reason about bitwise operations or prove loop invariants by induction.
They use bounds on bytes, lengths and remainders before trying cases.
For example, they can bound a sum of five terms of the form `x % 10` by 45
without knowing the signs. If the proof needs the exact remainders, five
or more unknown signs can still be expensive. Give the signs or bound
parts of the sum separately. Decoding digits of a negative number may
also need a separate proof. For example, prove the result for the
nonnegative magnitude first, taking care not to negate `Int64.minValue`
in `Int64`.

The tactics stop after six levels of case splits. A long switch, several
independent conditions or many inequalities can reach a limit. For nested
`if` expressions, try `repeat' split` followed by `all_goals int64_omega`.
For a dependent `if h : p then … else …` (`dite`), use `split` first.

The tactics also know the [length rule](../decisions/2027-01-02-go-int64.md#lengths).
`tolean.Go.len xs` caps a list length at `Int64.maxValue`. Use `len32` for
`Int32`. A length is never negative, and only the empty list has length
zero. An index between zero and that length, excluding the upper bound,
is valid without any assumption about the size of the list. To add lengths
with `tolean.Go.len_append`, prove that the total fits first.

### What is proved

A pure function takes and returns `int`, `int64`, `bool`, `string` and
`error` values, one or several, and calls only other pure functions. Its body may declare locals with
`:=` or `var`, assign them with `=`, `+=`, `-=`, `*=`, `/=`, `%=`, `++`
and `--`, test with `if`, `else` and `switch`, and return. The translator writes each pure
function through `tolean/Go/Translate/Pure.lean`, which proves that
translation, and it writes everything else as before.

A parameter without a name, as in `func Ignore(int) int`, still takes an
argument. The output names it `_`, as the interpreter binds it. A function,
a struct type, a field, a parameter or a local whose name Lean reads as a
keyword, such as `partial`, is written quoted, as `«partial»`. The corpus
package `keywords` shows this. A field, a method of
a struct type or an interface method cannot be named `mk`, `rec`, `casesOn` or
another name that Lean declares for every structure, and Tolean refuses such a
package.

A pure function may read a constant that the package declares at the top
level, such as `const Limit = 100` or `const Fee int64 = 3`, alone or in a
group. The constant's value must be an integer or string literal, an integer
literal after `-`, `true` or `false`, and a typed constant must have one of
the four types above. The output writes the value where the function reads
the name. A constant may also use `iota`, constants declared before it and the
operators `-`, `!`, `+`, `-`, `*`, `/`, `%`, `<<`, `>>`, comparisons, `&&`
and `||`, and a spec without values repeats the one before it, as in
`const ( Low Level = iota; Mid; High )`. The value is exact, as Go computes
constants, and the output writes it. An unexported `var` may start at such a
constant expression when it has a type or is not an integer. A constant from a
later one, a float or rune, other operators and calls keep the function on
the string translation. The
[decision record](../decisions/2026-11-26-go-package-constants.md) gives the
reasons, and the corpus package `consts` shows the output.

A pure function may also use a type that the package declares over `int`,
`int64`, `bool` or `string`, such as `type Celsius int` or the alias
`type Count = int64`, for its parameters, results, locals and constants. It
may convert a value to such a type, as in `Celsius(x)` or `Name(s)`, and back
with `int(c)` or `int64(c)`. A type may also be declared over another such
type of the package, as in `type Reading Celsius`, in any order. A conversion keeps the
value, so the output uses the underlying type, `Int` or `Bool`, and writes the
operand alone. Go's type checker keeps `Celsius` apart from `int`, so the
translator reads only programs that `go build` accepts. A conversion to a
type over `string` is proved only for an operand of type `string`; an
integer operand keeps the function on the string translation, because Go
turns it into a code point. A type over a composite type, or a cycle of
types, does too. The
[decision record](../decisions/2026-11-26-go-named-types.md) and
[its follow-up](../decisions/2026-12-05-go-named-type-chains.md) give the
reasons, and the corpus package `named` shows the output.

A pure function may also read a package-level variable that nothing in the
package changes, such as `var fallback string` or `var limit = 10`. The
variable must be unexported, because another package can assign an exported
one. Its initial value must be a literal of the kind a constant may have, or
it must have a type and no value, and then it starts at the zero value. No
function, method, `init` function or function literal of the package may
assign it, increment it, assign it in a `range` clause, or take its address. The check
is syntactic, so a local of the same name that is assigned counts too. Such
a variable keeps its initial value, so the output writes that value as it
does for a constant. A variable that some code changes stays on the string
translation, as the
[decision record](../decisions/2026-11-26-go-package-variables.md) explains.

A pure function may also read or assign an unexported package-level variable
that the package changes. Such a function takes every variable of the
package's state as its first parameters, and a function that assigns one
also returns them after its own results. For example, `func Bump(d int) int`
that assigns `count` becomes `def Bump (count : Int) (d : Int) : (Int × Int)`.
A call of a function that assigns a variable may stand alone: as a
statement `f(…)`, after `=` or `:=`, or after `return`. The caller then
assigns the variables too, and takes the new values from the call's tuple,
as in `let (a, n'11_2) := (G n x)` then `let n := n'11_2`. Such a call cannot
stand inside an expression, in its arguments, after `var` or in the head of
an `if`, `for` or `switch`, because Go leaves open whether `x` in
`x + f()` is read before or after the call. The translator refuses a
function with such a call with a message. When a reached function uses a
variable that changes, every function that assigns one must be on the
proved path: a root, or reached from one, and accepted. Otherwise the
translator refuses the package with a message that names the function and
the reason, such as "add --root G" for one the roots do not reach, since the
output would read the variable as its initial value. A function may not
declare a name of a variable it uses. The
[decision record](../decisions/2026-11-29-go-package-state.md) gives the
reasons.

A pure function may also use a struct type of the package whose fields have
those four types, such as `type Point struct { X int; Y int }`, or are such
struct types themselves, to any depth up to 64. An empty struct is one too. It
may build one with `Point{}`, `Point{x, y}`, `Point{Y: y, X: x}`, which can
name the fields in any order, or `Point{X: x}`, which gives the other fields
their zero values, or declare one with `var p Point`, which holds the zero
value of each field, read a field with `p.X`, and set a field of a local
with `p.X = e`, and compare two with `==` or `!=`, which compares every
field. A field of a struct type is read as `r.a.x`, and a whole struct can be
passed, returned and copied. The output declares a `structure`, which derives
`DecidableEq` when every field has one of the four types or is such a
structure, writes `{ p with X := e }` for the
assignment and `decide (p = q)` for `p == q`. An embedded field, a field of
another type, and a keyed literal in another order than the fields with a
value that can panic keep the function on the string translation. So does
`r.a.x = e`, which assigns a field inside a field. The
[record on nested structs](../decisions/2027-01-02-go-nested-structs.md)
gives the rules. The [decision record](../decisions/2026-11-26-go-structs.md)
gives the reasons, and the corpus package `structs` shows the output.

A pure function may also take, return and build slices of those four types,
such as `[]int`. It may build one with `[]int{a, b}` or `var xs []int`, read
`len(xs)`, and read `xs[i]`, which panics as Go does when `i` is out of
range. The output writes `List Int`, `Go.sliceLen xs` and `Go.sliceAt xs i 0`
after a test of the index. A local made by a literal, `var xs []int`,
`make([]int, 0)` or `make([]int, 0, 8)` can grow with `xs = append(xs, a, b)`,
written `xs ++ [a, b]`, when the function owns it: no other slice, parameter
or call ever reads it, and it leaves only by `return xs`. The
[append decision record](../decisions/2026-11-30-go-append.md) gives the
check. Such a local can also change an element with
`xs[i] = e`, written `Go.sliceSet xs i e`. The function
panics when `i` is out of range. The
[index assignment decision record](../decisions/2026-12-01-go-slice-assign.md)
gives the rules. Any other `append` or `xs[i] = e`, `make` with a length or
a computed capacity, slice expressions with a high bound such as `xs[a:b]`,
`xs == nil`, `xss[i][j] = e`, keyed elements whose keys are not growing
literals, and `range` over a slice keep the function on the string
translation. Slices of structs, such as `[]P{P{1, "a"}}`, slices of slices such as `[][]int{[]int{1}}`
([decision](../decisions/2026-12-02-go-slices-of-slices.md)), and keyed elements
such as `[]int{2: x, 5: y}`, whose gaps the output fills with zeros, are on
the proved path, and so are `xs[a:]` and `xs[:]`, written
`Go.sliceFrom xs a` after a test of the bound
([decision](../decisions/2026-12-03-go-slice-from.md)); the [decision record](../decisions/2026-11-30-go-slice-literals.md)
explains why `xs == nil` waits for a slice model that records `nil`. Only the
statements of an owned local change a slice, and no other slice shares its
array, so a list is exact even when two other slices share one; the
[decision record](../decisions/2026-11-29-go-slices.md) gives the
reasons, and the corpus package `slices` shows the output.

An `if` may have an init statement, as in `if d := x - y; d > 0 { … }`. A
`switch` may have a tag or none, an init statement, several values in one
case, and a `default` clause anywhere in its body. The translator writes a
switch as the chain of `if` statements that Go's rules give it: the first
case value that equals the tag picks its clause, and `default` runs when
none does. A plain block `{ … }` is accepted too. `Proof/Switch.lean` proves
that the interpreter gives each of these statements the meaning of the
statements that the translator writes for it.

An `if` or a `switch` with an init statement `v := e` that returns on
some path may be followed by more code, as in
`if v := f(); v > 0 { return v }; return 0`, when that code does not use the
name `v` and `v` is not a package variable. The output keeps `v` bound in
the code after the statement, where it goes unused; `Proof/Unused.lean`
proves that such a binding changes nothing.

Some forms of these statements stay on the string translation. Otherwise, an
`if` with an init statement, a `switch` or a block that returns on some
path must be the last statement of its list. So must one whose later code
reads an outer local with the init statement's name. A switch with a tag needs at least one case value,
because only a case test evaluates the tag. A case with several values
becomes a `||` of tests, so a value after the first may not divide or index
a string, and neither may the tag of such a switch. A `break` inside a
switch leaves the switch. A switch whose clauses break must change a local,
and it must not also hold a `continue` of an enclosing loop. The [decision record](../decisions/2026-11-26-go-switch-as-if-chain.md)
gives the reasons.

Integer `/` and `%` become `Int.tdiv` and `Int.tmod`, which round toward
zero as Go does. `/` wraps through `Go.wrap64`, so `MinInt64 / -1` is
`MinInt64`, as in Go. Go panics when the divisor is zero, and Lean's
division gives zero instead, so a statement that divides first tests each
divisor that is not a nonzero literal. When one of them is zero, the function
throws `Go.Panic.divideByZero`. The Go specification says which operations
panic, but it does not define the text of the error, so the output has the kind
of the panic and no message. A function that can panic returns
`Except Go.Panic T` and `pure` of its value; a function whose
divisors are all nonzero literals still returns `T`:

```lean
def Quo (a : Int) (b : Int) : (Except Go.Panic Int) :=
  if b = (0 : Int) then
    let _ := (Go.wrap64 (Int.tdiv a b))
    throw Go.Panic.divideByZero
  else
    (pure (Go.wrap64 (Int.tdiv a b)))
```

A string is a sequence of bytes, as in Go. `len(s)` gives the number of
its bytes, and `s[i]` gives the byte at index `i`, which the subset converts
with `int(s[i])` or `int64(s[i])`. The orders `<`, `<=`, `>` and `>=`
compare the bytes of two strings. The output writes `Go.byteLen`,
`Go.byteAt` and `Go.strLt` and its siblings. An index out of range panics
with `Go.Panic.indexOutOfRange`, so a statement that indexes a string first
tests each index:

```lean
def First (s : String) : (Except Go.Panic Int) :=
  if (Go.indexFault s (0 : Int)).isSome then
    throw (Go.after (Go.byteAt s (0 : Int)) Go.Panic.indexOutOfRange)
  else
    (pure (Go.byteAt s (0 : Int)))
```

The translator refuses a slice of a string, `range` over a string, runes,
and arithmetic on a byte. A slice can cut a character of UTF-8 in two, and
the interpreter keeps a string as a Lean `String`, which holds only valid
UTF-8. The [decision record](../decisions/2026-11-26-go-strings-as-bytes.md)
gives the reasons. The corpus package `strbytes` shows the output.

The translator refuses a division by the constant zero, which Go refuses
too, and a division or an index in the right operand of `&&` or `||`, which
Go might not evaluate. The corpus package `divide` shows the output.

Go fixes the order of the calls in an expression, and it leaves the order of
the other operands to the compiler. In `a / b + xs[i]`, either the division or
the index may come first, so the panic depends on the compiler when both fail.
The translator refuses two operands that can panic in different ways. Give
the first one a name in a statement of its own:

```go
q := a / b
return q + xs[i]
```

Two operands whose panics have the same kind are accepted, such as
`xs[i] + xs[j]`, because every order gives the same result. The rule covers
operators, the arguments of a call, the elements of a literal, the values of
`return a, b` and `a, b := …`, and the index and the value of `xs[i] = e`
([decision](../decisions/2026-12-23-go-any-order.md)).

A pure function may call a function that can panic, when the call stands
alone after `:=`, `=`, `var x T =` or `return`. Its arguments may divide, but
they may not call another such function. The output binds the call with
`>>=`, so the callee's panic ends the caller, and the caller can panic too:

```lean
def Scaled (a : Int) (b : Int) : (Except Go.Panic Int) :=
  (Quo a ((2 : Int))) >>= fun half =>
  (Quo half ((Go.wrap64 (Int.tdiv b ((2 : Int)))))) >>= fun result =>
  (pure result)
```

The proved path refuses such a call inside a larger expression, and in
`x += f(…)` and the other compound assignments. The string translation
accepts it inside an expression: a function there that calls a function that
can panic runs in `Except Go.Panic`, or in `ExceptT Go.Panic (StateM σ)` when it
has effects, and binds each such call with `←`. It refuses one in the right
operand of `&&` or `||`, because `←` would run it even when Go does not. The
corpus package `panics` shows both.

A pure function may have several results, such as
`func DivMod(a int, b int) (int, int)` or `(q, r int)`. A named result is a
local that starts at its type's zero value. Its output returns a Lean tuple,
`(Int × Int)`. `return a, b` returns two values, and
`return f(…)` returns the results of a call with the same results. The
statements `a, b := …` and `a, b = …` take their values from one call of a
function with as many results, or from as many expressions, and any name
may be the blank identifier `_`. Every value is evaluated before any local
changes, so `a, b = b, a` swaps. The output takes the tuple apart with
`let`:

```lean
def Rotate (a : Int) (b : Int) (c : Int) : Int :=
  let (a, b, c) := (b, c, a)
  (Go.wrap64 ((Go.wrap64 ((Go.wrap64 (a * (100 : Int))) + (Go.wrap64 (b * (10 : Int))))) + c))
```

A call with several results of a function that can panic may be the right
side of `a, b := …` or `a, b = …`, or the value of `return`. The output
binds the tuple with `>>=` and then takes it apart, so the callee's panic
ends the caller.

The proved path refuses a bare `return` with named results, `_, _ = f()`
when `f` can panic, a `:=` that would redeclare a local in scope, two
values of one statement that can panic in different ways, and an
assignment of several values in the body of a counted loop. The
[decision record](../decisions/2026-11-26-go-multiple-results.md) gives the
reasons, and the corpus package `multi` shows the output.

The proved path accepts `for _, x := range s` over a local slice `s`, with
`break` and `continue`, when the body changes neither `x` nor `s` and holds
no other loop. It folds over `s` with `List.foldl` or `forIn`. It also
accepts `for i := range s` under the same rules for `i`, and folds over
`Go.upTo 0 (Go.sliceLen s)`. It accepts `for i, x := range s` as that
index loop whose body starts with `x := s[i]`, when `i`, `x` and `s` are
three names, neither is `_`, and the body is not empty. The element may
change in the body. The output reads `Go.sliceAt s i` after a bounds test,
so the function returns `Except`. The
[decision record](../decisions/2026-11-30-go-range-slices.md) gives the
details, and the corpus package `ranges` shows the output.

It also accepts `for _, x := range e` over any pure expression `e` of a
slice type, such as a literal, `s[a:]`, `s[:]` or a call. The output computes
`e` once, before the loop. When `e` can panic, as on the bound of `s[a:]`,
the panic comes before the loop, as in Go. The body may not change `x` or
any local that `e` reads. `range append(…)` and the index forms over
anything but a local slice are refused. A certificate covers a range over a
literal list, but not over a sliced expression such as `s[a:]` or `s[:]`
or over a call. The
[decision record](../decisions/2026-12-05-go-range-expr.md) gives the
details, and the corpus package `rangeexprs` shows the output.

A loop may leave out the element or write `_` for it. `for range e`,
`for _ = range e` and `for _, _ = range e` are the loop over the elements of
`e` whose element has the name `_x'` in the output, which no Go name can be.
`for i, _ := range s` is `for i := range s`.

The proved path accepts values of type `error`: `nil`, `errors.New(s)`, and
`fmt.Errorf` with a literal format that starts with `%w` and has no other
verb, when the file imports the package by its exact standard library path,
`"errors"` or `"fmt"`. A package of another path whose name is `errors` or
`fmt`, such as `example.com/errors`, may define `New` otherwise, so its calls
stay refused, and so do these calls in every file of the package when any
file binds the name `errors` or `fmt` to another path, since the
declarations of a package do not record their file. An import without an
alias binds the name in the imported package clause, which can be `errors`
or `fmt` for any path, so an import without an alias of a path outside a
short list of standard library paths refuses these calls too. An error compares only with `nil`,
as `Go.isNil e`. Comparing two errors that are not `nil`, package-level
sentinel errors, `errors.Is`, `.Error()`, other uses of `fmt` and errors in
struct fields or slices stay refused, because Go compares errors by
identity, which the model leaves out. The
[decision record](../decisions/2026-12-05-go-errors.md) gives the details,
and the corpus package `errs` shows the output and the certificate.

The string translation accepts extra arguments after the error in
`fmt.Errorf`. Go evaluates them before the call even though the model does
not keep their values. The output keeps checks that can panic and calls
that affect the state. It leaves out arguments that do neither. If Tolean
cannot express a check or an effect, or if the order that Go leaves open
could change the result, it refuses the call.

For example, a conversion, a shift by a nonnegative constant or a division
by a nonzero constant can disappear when its operands are safe. The same
holds for selected library calls such as `strconv.Itoa` and `math.Sqrt`.
`strconv.Itoa(xs[i])` keeps the index check, not the conversion. Floating
division does not need a check, but an integer division inside a conversion
to a float does. A function literal creates a function without running it.
A map literal evaluates keys and values. Tolean refuses keys that can contain
an interface, since hashing one can panic.

Only the expression forms the translator recognizes and the functions in
[the table in Translate.lean](../../tolean/Go/Translate.lean) can be left
out. The table checks the import path and any argument restrictions. For
example, an append by `strconv.AppendInt` needs a fresh destination and a
constant base from 2 through 36. A call of `math/bits.Div64` needs constants
that rule out division by zero and quotient overflow. A callback such as
the one in `strings.Map` must be a known safe function of `unicode`.
The order of `math.Jn` and `math.Yn` must be a constant from −65535 through
65535. Both functions can take a number of steps proportional to the
absolute value of the order.

The output can omit `errors.Is`, `errors.As` and `errors.Unwrap` only when
no user method can run. For example, `errors.Is(err, nil)` stops at the nil
test. An error parameter alone gives no such guarantee for `errors.Unwrap`.
When `errors.As` can write its target, the target must be fresh.
A nested `fmt.Sprint` or `fmt.Sprintf` needs operands that the formatter can
print without calling user methods.

Tolean accepts `strings.Split`, `strings.Fields`, `strings.Join`,
`strings.Replace` and `strings.ReplaceAll` here, and `strings.Repeat` with a
constant count from 0 through 65535. Tolean assumes the length of each
resulting string fits in a Go `int`. As with slices, the model assumes
enough memory for the result.

`strconv.FormatFloat` needs a constant bit size of 32 or 64 and a constant
precision from −1 through 65536. Go panics on other bit sizes and uses the
precision to size a buffer. Tolean also refuses a discarded slice allocation
with a known length or capacity of 2³² or more.

A conversion from a slice to an array, such as `[4]int(xs)` or `A(xs)` for
`type A [4]int`, copies the first four elements. It panics if the slice has
fewer than four, even when the call discards the array. The check uses the
length, not the capacity. As in Go, `len(A(xs))` for a slice variable is a
constant and does not evaluate the conversion. The same holds for
`len(A(xs[i:]))` when evaluating the operand would make no calls or receives.

The checks include a negative shift count, a zero integer divisor, a low
bound outside the length in `xs[i:]` and a call of `err.Error()` on a nil
error. The last check assumes the same abstract error model as the rest of
the translation. It does not run a user implementation or compute its text.
A slice with an explicit high bound can depend on the capacity, which the
translation does not know.

A call on the right of `&&` or `||` runs only when Go needs it. Even if a
guard always prevents a panic, a function with one of these checks can now
have an `Except` result. It can no longer stand for a pure function argument
or for a method in the adapter that lets a local struct implement an interface.

Neither translation runs the formatter. The model records the first wrapped
error, not the message or further wraps. It does not cover code that
formatting itself can run, such as a user-defined `Error`, `String` or
`Format` method.

The string translation also accepts a comparison of an error with a
package-level variable that `errors.New` initializes, such as
`err == ErrNotFound`. It writes that variable as `Go.errorNamed`, which
equals no error from another call, as an
[identity for package-level errors](../decisions/2026-12-22-go-error-identity.md)
describes. It refuses every other comparison of two errors, and `==` on a
struct that holds an error.

The proved path accepts a method with a value receiver on a struct type,
`func (p T) M(…) R`, as the function `T.M` that takes `p` first, and a call
`x.M(…)` as `T.M x …`. On the proved path, methods on other types, a method
name that several types declare and calls of methods that can panic stay
refused. The [decision record](../decisions/2026-11-30-go-methods.md) gives
the reasons, and the corpus package `methods` shows the output. A
certificate covers methods as it covers functions: the theorem for `T.M`
runs the interpreter on the method with the receiver as the first argument.

The proved path writes a method with a pointer receiver in the owner form,
in which a method that changes its receiver returns the new struct after its
results:

```lean
def Counter.Add (c : Counter) (n : Int) : (Int × Counter) :=
  let c := ({ c with total := (Go.wrap64 (c.total + n)) } : type_of% c)
  let c := ({ c with calls := (Go.wrap64 (c.calls + (1 : Int))) } : type_of% c)
  (c.total, c)
```

A pass over the syntax tree, `tolean/Go/Translate/Pointers.lean`, gives this
form before the proved path reads the package. It also writes a local
`p := &T{…}` as a struct, and a function that returns a new `*T` as one that
returns a `T`. It accepts a pointer only when no second name can reach the
struct, as the [decision record](../decisions/2026-12-31-go-pointer-receivers.md)
explains. The kernel checks the pass when it certifies an entry function
in the [supported subset](../plans/go-proofs.md#local-pointers). The random test described below compares the output
with Go and with an interpreter that has real pointers.

The proved path also accepts a counted loop at any position in a body:
`for i := a; i < b; i++ { body }`. A bound may be an integer literal, a
local, `len` of a local, or a sum, difference or product of those. Each bound
must have type `int`, must not read the counter, and must contain no division,
so it cannot panic. The body must not change what the bounds read. It may set
an element of a slice whose length alone the bound reads, as
`for i := 0; i < len(xs); i++ { xs[i] = 2 * xs[i] }`, because that keeps the
length (`Proof.Bound.counted_bound_fixed`); the package must not declare its
own `len`. The counter
must have a fresh, unreserved name. The body may update locals, declare
iteration-local variables, and use the existing non-returning `if` forms. For
example, `func Bytes(s string) int` may sum `int(s[i])` with
`for i := 0; i < len(s); i++`. Arithmetic in the body still wraps.

The interpreter evaluates both bounds once, before the first iteration, and
runs the body over the finite list `Go.upTo a b`. The translation emits the
same list. When both bounds are literals and the loop takes at most 256
iterations, it prints the list element by element, as before; otherwise it
prints `(Go.upTo a b)`. The shared `IR.Body.fold` threads the changed locals,
and `LoopFrame.loop_law` uses `Core.Loop.execLoop_refines` to connect the
source loop with that fold wherever the loop stands. A panic in the body ends
the loop, as a return does. The
[record on counted-loop termination](../decisions/2026-11-28-go-counted-loop-termination.md)
explains why the loop needs no fuel.

The body may hold `break` and `continue`, and so may an `if`, a block or a
switch inside it. The interpreter and the IR both have a `break` and a
`continue` outcome, and the shared loop core stops on a `break`. The output
runs such a body with `forIn`, where each run of the body gives a
`ForInStep`: `continue` and the end of the body give `yield`, and `break`
gives `done`. A block that breaks or continues must end its list of
statements. A labeled `break` or `continue` stays refused.

This proved form refuses early return, nested loops, other comparison or
update operators, counter mutation, bounds of another integer type, and
bounds that could panic.

A condition-only loop `for i < b { …; i++ }` is accepted when the body ends
with `i++`, writes `i` nowhere else, holds no `continue`, and `b` does not
read `i`. It is proved as the counted loop
`for i' := i; i' < b; i'++ { i = i'; …; i++ }`, so `i` keeps its last
value after the loop. Other condition loops stay refused, because the proved
path has no termination measure for them. The
[decision record](../decisions/2026-11-30-go-condition-loops.md) gives the
details, and the corpus package `while` shows the output.
The other restrictions keep the loop within the existing state-only body
translation and the leading-loop proof. Ranges over slices use the same loop core; see below. The older string translator's
range support is unchanged and is not covered by this theorem.

`Pure.lean` is a total function, so Lean can reason about it. It does not
write text. It builds the [Tolean IR](../decisions/2026-10-30-tolean-ir.md),
the Lean code it writes as Lean data. `tolean/Go/IR.lean` adds what only Go
needs to the shared IR: `Go.wrap64`, `++` on strings, `pure` for the
value of a function that can panic, and the byte operations on strings. The shared IR gives `Int.tdiv`,
`Int.tmod`, `throw`, and the tuples of several results.
`tolean/Go/IR/Eval.lean` gives the IR a meaning.

`tolean/Go/Spec/Eval.lean` is an interpreter for the pure subset. It runs
the syntax tree that the parser returns and follows the Go specification.
The interpreter has an outcome for a panic next to the one for a return. The
theorem `translate_sound` in `tolean/Go/Proof/Package.lean` states that when
a function of the IR returns a value for a call, or throws, the interpreter
returns the same value for the same call of the source's function, or has
the same kind of panic. It holds for every package, every input, every
amount of fuel and every order `late` of the operands whose order Go leaves
open. The proof follows the
one for TypeScript, in three files: `Proof/Expr.lean` for expressions,
`Proof/Stmt.lean` for statements and `Proof/Package.lean` for calls.

The translator types each expression as Go does. An integer literal is an
untyped constant that takes the type of the other operand. The translator
refuses an operator on two constants, because Go computes such an operator
exactly at compile time. In Go, `9223372036854775807 + 1 > 0` is true, but
the wrapping arithmetic of the output would make it false. The older
string translation then writes such a function. It computes the operator
exactly when both operands are integer constants, so the output holds the
value `true` here. No theorem covers that function.

Three links of the chain are still trusted for a pure function. The parser
is tested against `go/parser`. The printer writes the IR as Lean text, and
the corpus tests it. The interpreter states what Go means, and a test
compares it with the Go runtime on random programs. A certificate proves the
printer link for one package, as the next section describes.

### Certificates

A certificate is a Lean file with two theorems for each function that it
covers. `tolean translate` writes one next to the translation of a Go
package whose settings in `tolean.json` have `"certify": true`, as it does
for a TypeScript file. The output `Sums.lean` with the namespace `Sums` gets
`SumsCert.lean` with the namespace `SumsCert`:

```json
{
  "go": {
    "sources": ["src/*.go"],
    "moduleRoot": "src",
    "overrides": [{ "sources": ["src/*.go"], "output": "src/Sums.lean", "certify": true }]
  }
}
```

Without a project file, `translate-go --certify` does the same:

```sh
tolean translate-go --certify --root Add Sums.lean Sums sums.go
```

The translator picks the functions. Each function that qualifies gets
theorems, and the certificate lists every other function of the proved
path with the reason. It refuses the package only when no function
qualifies. The certificate is recorded in the translation's `.chain.json`.

The certificate holds the declarations that the parser read and the IR that
`Pure.lean` gives for them. The kernel runs `Pure.translateFuncs` on the
declarations and checks that it gives that IR. Then `Add_link` states that
the printed `Sums.Add` computes what the evaluator of the IR gives, for every
input, and `Add_cert` follows from `translate_sound`:

```lean
theorem Add_cert (late : tolean.Go.Syntax.Expr → Bool) (x0 : Int) (x1 : Int) :
    tolean.Go.Eval.runIn ((tolean.Go.Eval.program decls).ordered late) "Add" [.int x0, .int x1] =
      some (.ok (.int (_root_.Sums.Add x0 x1)))
```

So when Lean accepts the certificate, the printed function returns what the
interpreter returns for the same call, or has the same kind of panic, in every
order `late`. The parser stays trusted. It is a `partial def`, so the kernel cannot run it, and
the certificate cannot check that `decls` is what the source says.

For a package with pointers, `--certify` and `"certify": true` in `tolean.json`
ask the kernel to check the pointer pass too. The package must have at
least one pointer method or constructor. A local pointer alone does not
qualify. The check covers one struct with `int`, `bool` or `string` fields.
A local can start with `p := &T{}` or a constructor call. The code can
use branches and early returns but cannot copy a pointer.

The pointer check also accepts a fresh local such as `xs := []int{a, b}`.
It can read `xs[i]` and write `xs[i] = v`. An index outside the slice
causes the same panic in the source and the translation. The function
cannot copy the slice or pass it to another function. It can pass an
element and read `len(xs)`.

The statement right after the unkeyed literal can be
`xs = append(xs, v, w)`. The checker adds the number of new elements to
the number in the literal, and proves that the sum fits in a signed 64-bit
integer. This step needs no bound on the values of the elements.

The value certificate can also cover a read such as `xs[i]` after this
append. The literal and the append must be the only two bindings of `xs`.
They must be consecutive in the same block. A branch can enclose both
statements but cannot guard just the append. The elements can be constants,
unchanged parameters or simple arithmetic on them. A call in an element
or a later write can prevent that certificate. A function that reads such
a slice by index can have at most four slice index checks in total.

The check covers the whole package. If any function uses `make`, a map or
another form of `append`, no pointer code in the package gets a certificate,
even when that function is not a root. A loop can declare a fresh slice
and append to it in the next statement on each iteration. It cannot grow
a slice declared outside the loop. The check also excludes `len` of
anything but a local slice that it accepts.
A function that neither uses pointers nor calls code that does keeps its
usual theorem. A function that passes the check can also miss its value
theorem. For example, two indexed writes followed by a read get none
([#406](https://github.com/shihangw/tolean/issues/406)).

Two loop forms can read and update fields or call methods:
`for i := a; i < b; i++` and `for i < b { …; i++ }`. The body must leave
the upper bound unchanged. Only the indicated increment can change `i`.
Both forms allow `break`. Only the first allows `continue`, because in the
second it would skip the increment. The pointer check excludes nested loops,
`range` and other conditions. See the [plan](../plans/go-proofs.md#local-pointers).

The loop certificate can use the result of a reader in a local, as in
`s = s + t.Get(i)` or `v := t.Get(i)`. The proof needs the type of each
local the loop reads. It can infer the receiver type from `t := &T{}`
and keep it after a field update. If it cannot infer a local's type, the
command names that local.

The proved path also handles field writes in these two loop forms without
pointers. This can change the printed definition. A fold can replace a
separate recursive loop helper.

The pointer check can relate an early `return` in a loop, but the value
certificate cannot cover that loop. The command reports the missing theorem.
The check alone says nothing if the value interpreter gives no result.
A certificate proves an outcome for a finite loop. Fuel 64 in the value
certificate limits call depth, not the number of iterations. The store
interpreter may need more fuel. No theorem promises an outcome for a loop
that runs forever.

For each covered entry `F` that needs the pass, `F_cert` relates the printed function
to the store interpreter in `tolean.Go.Spec.Run` on the original declarations.
The theorem uses the order from left to right. For inputs whose integers
fit in 64 signed bits, the interpreter returns the same value or raises the
same panic with some fuel. The all-orders theorem about the owner form
is available as `owner.F_cert`. Independent functions keep their usual
all-orders theorem on the original tree, without bounds on integer inputs.

The manifest lists only the theorems about the original declarations.
For the store theorem, read `Matches` in `Go/Certify/Pointer.lean` alongside
`Returns` in `Go/Proof/RunExpr.lean` and `Has` and `InRange` in
`Go/Proof/RunEval.lean`. The certificate checks the entry signatures once
for the package. The command prints a `no theorem` line for each method,
constructor or other reached function without a source theorem. If the
package fails the check, pointer code has no certificate.

The link proof composes equations for the individual Go operations. An
index of an encoded slice encodes the native element, and a write encodes
the native write. The index lemma also checks the zero value used outside
the bounds. Encoding a branch preserves its condition, so a field read or
a Boolean test can use the result without splitting the index again.
Both historical tactic names, `go_link` and `go_deep_link`, use this proof.
The [decision record](../decisions/2026-12-04-go-compositional-links.md)
lists the lemmas and the remaining admission limits.

The shape enumerator checks every emitted certificate, including one that
covers only a helper. Of the 35 shapes for append, 20 get certificates
that Lean accepts. The other 15 fall outside the rule above. The
[plan](../plans/go-proofs.md#compositional-go-link-lemmas) records the
results for the full set.

The loop-step proof links each sequential branch before it opens the next
statement. Successful arms join inside the encoded state, and a helper
call binds its value before the continuation runs. This avoids splitting
every combination of successful branches. No branch-count refusal remains,
and constant conditions still fold away unreachable arms.

The enumerator varies one through six branches and zero, one, two, three
and eight iterations. It also crosses Boolean reads, negation, equality
to true or false, integer comparisons, aliases, helper calls and mixed
conditions with live and statically dead bodies. All those roots must keep
their certificates, so a refusal makes the check fail.
The enumerator also checks indexed struct equality and inequality for `int`, `int64`,
`bool`, `string` and mixed fields, with nested indexes and comparisons
inside branches and loops.

Another 80 cases have one through three updated locals, arms that can
panic, helper calls inside arms, and one through three sequential loops,
each with one through ten branches. A long body like these is proved
[one statement at a time](../decisions/2026-12-21-go-statement-joins.md), so
the cost of the proof grows with its length and not with its number of
paths. The proof covers a local or a loop element that is a struct. A loop
whose body calls a helper in each of thirteen branches still exhausts Lean's
default heartbeat limit, and then Lean rejects its certificate
([#628](https://github.com/shihangw/tolean/issues/628)).

A function that uses a struct that holds a struct, directly or through a
call, has a theorem only within limits, because a proof that Lean rejects takes the other theorems with it.
It may have at most 8 branches and 16 tests before a panic. Each such struct
may have at most 64 fields of basic types in all and 32 of its own. A
comparison counts more as the struct grows: with 16 such fields a function may
make 4 comparisons. A function past these limits is translated, and the
certificate lists it without a theorem.

A theorem covers a function whose parameters and result are `int`, `int64`,
`bool`, `string`, a struct of the package, or a slice of one of these or of
a slice of one. It can also cover a function that can panic or has several
such results. The certificate
defines an encoder for each struct, such as `enc.Point`, which gives the
interpreter's value of a printed `Point`. A slice is encoded element by
element, and several results are `Val.pair` of the first and the rest, as
the interpreter returns them.

A small function can also take or return an `error`, alone or in a tuple
such as `(int, error)`. Its theorem relates the translation to the value
interpreter for every abstract `Go.error` and every evaluation order. It
covers tests against `nil`, not the identity of Go errors or the execution
of formatting methods. The certificate uses `Val.err` for an error value,
including `nil`. A panic is a separate outcome.

This rule also applies to callers. Neither the function nor its helpers
may loop, index or slice. To limit the work of the link proof, the
translator counts parameters, IR expressions and bindings, counting each
helper once per call, and stops at 48 in total. These limits do not apply
when an error is only a local and no call uses the rule. A function that uses
package-level variables takes them as parameters and returns their new
values after its results, in the interpreter and in the printed Lean, so
its theorem has the form of any other. The
manifest marks the theorems as proved, and the translator as proved only
when every function of the output has one. It keeps the parser tested,
because the certificate does not check the parse.

A loop gets a lemma before the theorem of its function. The lemma states
that the evaluator runs the loop as the printed `List.foldl`. It holds in
every environment where the locals that the loop reads have values of their
types, and it reads them back with decoders such as `decInt`. Each lemma
follows from `exec_fold` in `Certify/Loop.lean`, and the link theorem
rewrites the loop with it. A loop that a `break` can end is printed with
`forIn`, and its lemma states that instead. A loop whose body can panic,
for example on an index or a division, runs in `Except Go.Panic`, and its
lemma states that a panic in the body is the panic of the loop. The
certificate covers a counted loop and a `range` over a slice when the body
holds no other loop, and calls only functions that have a theorem. The locals and the elements must
be `int`, `bool`, `string`, structs, or slices of these.

`go run ./check` translates every package of `tests/go/corpus/translate`
with `--certify`, and Lean must accept each certificate. A package with a
file named `certified` must have a theorem for every function of the proved
path. Each project in `tests/go/corpus/projects` sets `"certify": true`, and
its committed certificate and manifest must be current.

That test is `tests/go/differential`. It writes random functions of the
proved subset, calls each one with random arguments, and requires five
results to agree: the value that `go run` prints, or the kind of its
panic, the interpreter's value, the value of the interpreter over a store,
the value of the IR that `Pure.lean` builds, and the value of the Lean code
that `tolean translate-go` prints. It also requires that `Pure.lean`
accepts every generated function, so a generator that leaves the subset
fails loudly instead of testing less. The test checks a sample, so it is
evidence for the interpreter and the printer, not a proof. It assumes that
`int` is 64 bits wide, as the interpreter does, so it runs on a 64-bit
platform. When the subset grows, the generator should grow with it. Run it
from `tests/go` after `lake build`:

```sh
go run ./differential
```

A failing seed is a bug in the generator, the translator or the printer;
[this record](../decisions/2026-12-05-go-differential-seeds.md) shows
one of each. Rebuild `tolean` before a run, because a stale binary gives
false failures.

`TOLEAN_SEED` repeats a run, `TOLEAN_PROGRAMS` sets the number of random
programs, and `TOLEAN_KEEP=1` keeps the generated files.
