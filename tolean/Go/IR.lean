import tolean.IR
import tolean.Go.Spec.Basic

/-!
The Go extension of the Tolean IR: the operations that the Go translator adds
to the shared IR in `tolean/IR.lean`.

Go adds no types, because its `int`, `int64`, `bool` and `string` are the
shared `Int`, `Bool` and `String`, and a slice `[]T` is the shared `List T`.
A `byte` is an `Int` too. It adds
`Go.wrap64`, which wraps an integer into the 64-bit range as Go's arithmetic
does, `++` on strings, which is Go's `+` on strings, `pure`, which returns
a value from a function that can panic, and the tuple of a call's arguments. Such a function returns
`Except Go.Panic T`, and a panic is `throw` of its kind. The operations on
the bytes of a string, `len`, indexing and the orders, are functions of
`tolean/Go/Spec/Basic.lean`.

`IR/Eval.lean` gives the IR a meaning, so that a theorem can state what the
translator writes for every function it accepts.
-/
namespace tolean.Go.IR

/-- The types that Go adds to the IR. -/
inductive TyExt where
  /-- `Go.error`, Go's `error`, which is `Option GoError`. -/
  | error
  /-- `Go.Panic`, the kind of a run-time panic. -/
  | panic
deriving BEq, Repr, DecidableEq

/-- The operations that Go adds to the IR, each with the number of arguments
it takes. -/
inductive ExprExt where
  /-- `(Go.wrap64 a)`: `a` wrapped into the 64-bit range. -/
  | wrap64
  /-- `(a ++ b)` on two strings. -/
  | append
  /-- `(pure a)`: the value `a` as the result of a function that can panic. -/
  | pure
  /-- `(Go.byteLen s)`: `len(s)`, the number of bytes of a string. -/
  | byteLen
  /-- `(Go.byteAt s i)`: `s[i]`, the byte at index `i` of a string. -/
  | byteAt
  /-- `(Go.strLt a b)` and the other orders of strings, as `Bool`s. -/
  | strLt | strLe | strGt | strGe
  /-- `(Go.indexFault s i)`: the panic of `s[i]`, or `none`. -/
  | indexFault
  /-- `k.isSome`: the check `k` finds a panic. -/
  | isFault
  /-- `Go.Panic.p`: the panic `p`, or `none`, which no output has. -/
  | fault (p : Option tolean.Go.Panic)
  /-- `(Go.sliceLen xs)`: `len(xs)` of a slice. -/
  | sliceLen
  /-- `(none : Go.error)`: the error `nil`. -/
  | errNil
  /-- `(Go.errorsNew s)`: `errors.New(s)`. -/
  | errorsNew
  /-- `(Go.errorf e)`: `fmt.Errorf` with a leading `%w` of `e`. -/
  | errorf
  /-- `(Go.errorNamed name text)`: the error of the package-level variable
  `name`, which `errors.New(text)` initializes. -/
  | errNamed
  /-- `(Go.isNil e)`: `e == nil` on an error. -/
  | isNil
  /-- `(Go.sliceAt xs i z)`: `xs[i]` of a slice, or `z`, the zero value of the
  element type, out of range. -/
  | sliceAt
  /-- `(Go.sliceFault xs i)`: the panic of `xs[i]` on a slice, or
  `none`. -/
  | sliceFault
  /-- `(Go.sliceSet xs i v)`: `xs` with `v` at index `i`, for `xs[i] = v`. -/
  | sliceSet
  /-- A typed marker for a materialized struct-comparison operand. -/
  | structOperand
  /-- `(a ++ b)` on two lists: `append(a, b…)` of a slice. -/
  | sliceAppend
  /-- `(Go.after c m)`: the value `m`, after the output has evaluated `c`. -/
  | after
  /-- `(a, b, …)`: the arguments of a call, evaluated for a test of their
  divisors without the call itself. The output binds it to `_`. -/
  | args
  /-- `(Go.upTo a b)`: the values of a counter from `a` up to below `b`. Only
  a loop's list of items uses it. -/
  | upTo
  /-- `a` itself, on a string: a conversion to a type of the package over
  `string`. -/
  | asString
  /-- `(Go.sliceFrom xs a)`: `xs[a:]` of a slice. -/
  | sliceFrom
  /-- `(Go.sliceFromFault xs a)`: the panic of `xs[a:]`, or
  `none`. -/
  | sliceFromFault
deriving BEq, Repr, Inhabited, DecidableEq

abbrev Ty := tolean.IR.Ty TyExt
abbrev Expr := tolean.IR.Expr TyExt ExprExt
abbrev Body := tolean.IR.Body TyExt ExprExt
abbrev Decl := tolean.IR.Decl TyExt ExprExt

@[match_pattern] abbrev Expr.wrap64 (a : Expr) : Expr := .ext .wrap64 [a]
@[match_pattern] abbrev Expr.append (a b : Expr) : Expr := .ext .append [a, b]
@[match_pattern] abbrev Expr.pure (a : Expr) : Expr := .ext .pure [a]

/-! ### Printing -/

/-- The Lean names the output uses, with their full names from the root. -/
def leanNames : List (String × String) := tolean.IR.leanNames ++ [("Go", "tolean.Go")]

/-- The names of the model, such as `Go.wrap64`, that the short form would not
reach from one of the namespaces `writing`, because the output declares one of
`declared` (full names). Lean reads a name from the current namespace outwards,
so in a namespace that ends in `Go` a function `wrap64` of the package takes
the place of `Go.wrap64`, and so does a method `wrap64` of a type `Go`. -/
def capturedNames (writing declared : List String) : List String :=
  -- `«Go»` is the namespace `Go`.
  let parts := fun (n : String) => (n.splitOn ".").map fun p => (p.replace "«" "").replace "»" ""
  let declared := declared.map parts
  (writing.flatMap fun w =>
    let w := parts w
    (List.range (w.length + 1)).flatMap fun k =>
      let pre := w.take k ++ ["Go"]
      declared.filterMap fun d =>
        if pre.isPrefixOf d && pre.length < d.length then
          some (".".intercalate ("Go" :: d.drop pre.length))
        else none).eraseDups

/-- Write the Lean name `name` (or `name.rest`), from the root when the
package declares the same name. A name of the model is also written from the
root when `clashes` lists all of it (`capturedNames`). -/
def leanName (names : tolean.IR.Names) (name : String) : String :=
  if name.startsWith "Go." && names.clashes.contains name then s!"_root_.tolean.{name}"
  else tolean.IR.leanNameIn leanNames names name

instance : tolean.IR.PrintTy TyExt where
  print names
    | .error => leanName names "Go.error"
    | .panic => leanName names "Go.Panic"
  namesParam _ _ := false
  binders _ := ""
  -- The Go translator writes no map or set type yet. A Go map has no order,
  -- unlike the shared IR's map, so it will need a model of its own.
  map names := leanName names "Std.HashMap"
  set names := leanName names "Std.HashSet"
  -- Lean may elaborate `{ x with … }` after a later use of the result needs
  -- its type, as in `decide (x ≠ x)` (seed 110 of the differential test), so
  -- the update names the type of its base.
  structUpdate base sets := s!"(\{ {base} with {sets} } : type_of% {base})"

/-- Whether the parenthesis that opens `cs` closes only at its end. It skips
string literals, whose parentheses do not count. -/
def oneGroup (cs : List Char) : Bool :=
  go cs 0 false false
where
  /-- `depth` open parentheses, inside a string literal or not, after an
  escaping backslash or not. -/
  go : List Char → Nat → Bool → Bool → Bool
    | [], _, _, _ => false
    | c :: rest, depth, inStr, esc =>
      if inStr then
        if esc then go rest depth true false
        else if c == '\\' then go rest depth true true
        else go rest depth (c != '"') false
      else if c == '"' then go rest depth true false
      else if c == '(' then go rest (depth + 1) false false
      else if c == ')' then
        if depth == 1 then rest.isEmpty else go rest (depth - 1) false false
      else if depth == 0 then false
      else go rest depth false false

/-- A printed argument, in parentheses unless it is a name, a number, or one
group in parentheses. -/
def arg (a : String) : String :=
  -- String.all specializes a slice iterator that calls a private standard-library
  -- helper absent from the WASM build. Traverse the characters instead.
  let atom := a.toList.all fun c => c.isAlphanum || c == '_' || c == '.' || c == '\''
  if (atom && !a.isEmpty) || oneGroup a.toList then a else s!"({a})"

/-- The name of the constructor. -/
def _root_.tolean.Go.Panic.name : tolean.Go.Panic → String
  | .indexOutOfRange => "indexOutOfRange"
  | .sliceOutOfRange => "sliceOutOfRange"
  | .makeSliceSize => "makeSliceSize"
  | .nilDereference => "nilDereference"
  | .nilMapWrite => "nilMapWrite"
  | .divideByZero => "divideByZero"
  | .negativeShift => "negativeShift"

/-- An operation on its printed arguments. The translator gives each one the
number of arguments it takes, and the printer writes nothing for others. -/
def ExprExt.print (names : tolean.IR.Names) (op : ExprExt) (args : List String) : String :=
  match op, args with
  | .wrap64, [a] => s!"({tolean.IR.wrapped (leanName names "Go.wrap64") a})"
  | .append, [a, b] => s!"({a} ++ {b})"
  | .pure, [a] => s!"({tolean.IR.wrapped (leanName names "pure") a})"
  | .byteLen, [a] => s!"({tolean.IR.wrapped (leanName names "Go.byteLen") a})"
  | .byteAt, [a, b] => s!"({leanName names "Go.byteAt"} {arg a} {arg b})"
  | .strLt, [a, b] => s!"({leanName names "Go.strLt"} {arg a} {arg b})"
  | .strLe, [a, b] => s!"({leanName names "Go.strLe"} {arg a} {arg b})"
  | .strGt, [a, b] => s!"({leanName names "Go.strGt"} {arg a} {arg b})"
  | .strGe, [a, b] => s!"({leanName names "Go.strGe"} {arg a} {arg b})"
  | .indexFault, [a, b] => s!"({leanName names "Go.indexFault"} {arg a} {arg b})"
  | .isFault, [a] => s!"{a}.isSome"
  | .fault none, [] => leanName names "none"
  | .fault (some p), [] => leanName names s!"Go.Panic.{p.name}"
  | .errNil, [] => s!"(none : {leanName names "Go.error"})"
  | .errorsNew, [a] => s!"({leanName names "Go.errorsNew"} {arg a})"
  | .errorf, [a] => s!"({leanName names "Go.errorf"} {arg a})"
  | .errNamed, [a, b] => s!"({leanName names "Go.errorNamed"} {arg a} {arg b})"
  | .isNil, [a] => s!"({leanName names "Go.isNil"} {arg a})"
  | .sliceLen, [a] => s!"({tolean.IR.wrapped (leanName names "Go.sliceLen") a})"
  | .sliceAt, [a, b, z] => s!"({leanName names "Go.sliceAt"} {arg a} {arg b} {arg z})"
  | .sliceFault, [a, b] => s!"({leanName names "Go.sliceFault"} {arg a} {arg b})"
  | .sliceFrom, [a, b] => s!"({leanName names "Go.sliceFrom"} {arg a} {arg b})"
  | .sliceFromFault, [a, b] => s!"({leanName names "Go.sliceFromFault"} {arg a} {arg b})"
  | .sliceSet, [a, b, v] => s!"({leanName names "Go.sliceSet"} {arg a} {arg b} {arg v})"
  | .structOperand, [a] => a
  | .sliceAppend, [a, b] => s!"({a} ++ {b})"
  | .after, [a, b] => s!"({leanName names "Go.after"} {arg a} {arg b})"
  | .upTo, [a, b] => s!"({leanName names "Go.upTo"} {arg a} {arg b})"
  | .asString, [a] => a
  | .args, [a] => a
  | .args, args@(_ :: _) => "(" ++ ", ".intercalate args ++ ")"
  | _, _ => ""

instance : tolean.IR.PrintOp ExprExt := ⟨ExprExt.print⟩

end tolean.Go.IR
