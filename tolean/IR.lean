import tolean.Sexp
import tolean.Source
import tolean.Runtime.LoopResult
import tolean.IR.Lambda

/-!
The Tolean IR, the Tolean intermediate representation: the Lean code that a
translator writes, as Lean data.

This file holds the part of the IR that every language shares, because every
language translates into Lean: integers, booleans, strings, `Option`, `if`,
`let`, structures, lists and `List.foldl`. A language adds its own types and
operations at two extension points. `Ty T` has a case `ext` for a type of `T`,
and `Expr T E` has a case `ext` for an operation of `E` on a list of
arguments. TypeScript, for example, adds JavaScript numbers and `null` in
`tolean/TypeScript/IR.lean`.

The translator builds the IR, and `print` writes it as text. Each constructor
is one form that the output can take. The printer asks the language how to
write its own types and operations, through the classes `PrintTy` and
`PrintOp`. `docs/decisions/2026-10-30-tolean-ir.md` explains why the IR is a
type of its own rather than `Lean.Expr`.

The printer is total, and it reads nothing but the IR and the names of the
file (`Names`).
-/
namespace tolean.IR

/-- Words that Lean reads as keywords, so a plain name cannot be one. -/
def leanReserved : List String :=
  ["_root_", "abbrev", "at", "axiom", "by", "class", "def",
   "deriving", "do", "else", "end", "example", "extends", "for", "from", "fun", "have", "if",
   "import", "in", "inductive", "instance", "let", "match", "mut", "namespace", "open",
   "private", "protected", "return", "section", "show", "structure", "then", "theorem",
   "universe", "unless", "variable", "where", "with", "Type", "Prop", "Sort",
   -- Lean's parser reads these as keywords too, so a parameter or local with
   -- such a name would not parse.
   "attribute", "binder_predicate", "builtin_initialize", "calc", "coinductive",
   "declare_syntax_cat", "decreasing_by", "elab", "elab_rules", "hiding", "include", "infix",
   "infixl", "infixr", "initialize", "local", "macro", "macro_rules", "meta", "mutual",
   "nofun", "nomatch", "noncomputable", "nonrec", "notation", "omit", "opaque", "partial",
   "postfix", "prefix", "public", "renaming", "scoped", "set_option", "show_term", "sorry",
   "suffices", "syntax", "termination_by", "unif_hint", "unsafe", "using",
   -- The other words that Lean reads as keywords in a file without imports.
   -- `tests/go/Reserved.lean` fails when a new toolchain adds one.
   "StateRefT", "add_decl_doc", "assert_not_exists", "assert_not_imported", "bif", "break",
   "builtin_cbv_simproc", "builtin_cbv_simproc_decl", "builtin_dsimproc", "builtin_dsimproc_decl",
   "builtin_grind_propagator", "builtin_simproc", "builtin_simproc_decl", "by_elab", "catch",
   "cbv_eval", "cbv_simproc", "cbv_simproc_decl", "coinductive_fixpoint", "continue", "dbg_trace",
   "declare_bitwise_int_theorems", "declare_bitwise_uint_theorems", "declare_int_theorems",
   "declare_simp_like_tactic", "declare_uint_theorems", "docs_to_verso", "dsimproc",
   "dsimproc_decl", "eval_prec", "eval_prio", "exists", "export", "finally", "forall",
   "generalizing", "grind_annotated", "grind_pattern", "grind_propagator", "haveI", "idbg",
   "include_str", "inductive_fixpoint", "inferInstanceAs", "init_grind_norm", "init_quot",
   "leading_parser", "letI", "let_delayed", "let_expr", "let_fun", "let_tmp", "logNamedError",
   "logNamedErrorAt", "logNamedWarning", "logNamedWarningAt", "match_expr", "matches", "max_prec",
   "mod_cast", "nat_lit", "no_index", "norm_cast_add_elim", "partial_fixpoint",
   "recommended_spelling", "register_error_explanation", "register_sym_simp",
   "register_tactic_tag", "repeat", "run_cmd", "run_elab", "run_meta", "seal",
   "set_library_suggestions", "show_term_elab", "simproc", "simproc_decl", "tactic_alt",
   "tactic_extension", "tactic_name", "tactic_tag", "throwNamedError", "throwNamedErrorAt",
   "trailing_parser", "try", "unseal", "until", "while", "with_weak_namespace",
   "without_expected_type"]

/-- The other words that Lean reads as keywords in a file that imports Lean's
own modules, as a certificate and the output of a recursive function do. The
output quotes them everywhere, so a source name may be one. -/
def leanImported : List String :=
  ["declare_command_config_elab", "declare_config_elab", "declare_config_getter",
   "declare_eval_bin", "declare_eval_bin_bitwise", "declare_eval_bin_bool_pred",
   "declare_sint_simprocs", "declare_uint_simprocs", "elab_stx_quot", "register_builtin_option",
   "register_grind_attr", "register_label_attr", "register_linter_set", "register_option",
   "register_parser_alias", "register_simp_attr", "register_sym_simp_attr", "reprove",
   "show_panel_widgets", "test_extern", "throwError", "throwErrorAt"]

/-- A Lean type in the output. `T` holds the types that a language adds. -/
inductive Ty (T : Type) where
  | int | bool | string
  | option (value : Ty T)
  /-- `Option T`, for a value that a language leaves out rather than setting to
  a null, such as TypeScript's optional field `f?: T`. A structure gives such
  a field the default `none`, so that an instance can leave it out too. -/
  | optional (value : Ty T)
  | list (elem : Ty T)
  /-- A structure of the program: one that the file declares, or one that it
  imports. -/
  | struct (ref : DeclRef)
  /-- An inductive type of the program whose constructors take no arguments,
  such as the type of the TypeScript literal union `type T = 'a' | 'b'`. -/
  | enum (ref : DeclRef)
  /-- An inductive type with one constructor for each member of a tagged
  union, each of which holds a value of the member: a union of structures,
  such as TypeScript's `type T = A | B`, or a union of primitive types, such
  as `type T = string | bigint`. -/
  | tagged (ref : DeclRef)
  /-- The type of a tag field, such as `kind: 'circle'`. A structure leaves
  the field out, because its value never changes. -/
  | tag (value : String)
  /-- `A × B × C`: a tuple of two elements or more, such as TypeScript's
  `[A, B, C]`. Lean nests the product to the right, so `[A, [B, C]]` has the
  same Lean type, and the list of elements keeps the two apart. -/
  | tuple (elems : List (Ty T))
  /-- A type parameter of a generic function, such as `T` in TypeScript's
  `function first<T>(xs: T[]): T | null`. -/
  | param (name : String)
  /-- A generic structure of the program applied to types, such as `Box Int`
  for TypeScript's `Box<bigint>`. -/
  | app (ref : DeclRef) (args : List (Ty T))
  /-- A map from `key` to `value` that keeps its entries in the order that
  each key was first added, such as TypeScript's `Map<K, V>`. The language
  names the Lean type of such a map. -/
  | map (key value : Ty T)
  /-- A set of `elem` that keeps its elements in the order that each was
  first added, such as TypeScript's `Set<T>`. The language names its Lean
  type. -/
  | set (elem : Ty T)
  /-- `Except E V`: the result of a function that can throw an `E`, and that
  returns a `V` when it does not. -/
  | except (error value : Ty T)
  /-- `A → B → R`: a function from `params` to `result`, such as
  TypeScript's `(x: A, y: B) => R`. A function of no parameters takes
  `Unit`. -/
  | fn (params : List (Ty T)) (result : Ty T)
  /-- A type that the language adds. -/
  | ext (t : T)
deriving Repr, Inhabited

/-- `+`, `-` and `*` on `Int`. -/
inductive IntOp where
  | add | sub | mul
deriving BEq, Repr, Inhabited

/-- An order on `Int`, which is a `Prop`. -/
inductive Order where
  | lt | le | gt | ge
deriving BEq, Repr, Inhabited

/-- `Int.tdiv` and `Int.tmod`. -/
inductive Division where
  | tdiv | tmod
deriving BEq, Repr, Inhabited

/-- A function on lists that takes a function on the elements: `List.map`,
`List.filter`, `List.any`, `List.all` and `List.find?`, or `List.mapIdx`,
whose function also takes the position of the element, bound to `index`.
`findIndex` is the position of the first element that passes, as the
language writes an index, and `findLast` is `List.find?` on the reversed
list. `sortWith` sorts the list by a comparator, whose function takes two
elements: the first under the parameter's name, the second under `other`. -/
inductive ListMethod where
  | map | filter | any | all | find
  | mapIdx (index : String)
  | findIndex | findLast
  | sortWith (other : String)
deriving BEq, Repr, Inhabited

/-- What a certificate needs to know about a callback, besides its code. The
printer does not read it. -/
structure CallbackInfo (T : Type) where
  /-- The span of the call, such as `xs.map(x => e)`. -/
  span : Span
  /-- The type of the callback's value. -/
  result : Ty T
  /-- The locals in scope at the call, in the order they were declared. -/
  scope : List (String × Ty T)
  /-- The translator requires a separate proof for this comparator. -/
  sortObligation : Bool := false
deriving Repr, Inhabited

/-- Which nullish value a source test matches. -/
inductive MatchNullKind where
  | nullable
  | optional
  | nullish
  | strictNull
  | strictUndefined
  deriving BEq, DecidableEq, Repr

/-- A Lean expression in the output. Some are a `Prop`, such as `a < b`; the
translator knows which, and wraps one in `decide` where Lean needs a `Bool`.
`T` holds the types that a language adds, and `E` its operations. -/
inductive Expr (T E : Type) where
  /-- `(n : Int)`. The translator gives it only a literal's value, which is
  not negative. -/
  | int (n : Int)
  | none
  | bool (b : Bool)
  | string (s : String)
  | var (name : String)
  /-- An immutable module value, distinct from a local or a function call. -/
  | const (ref : DeclRef)
  /-- `x.f`, or `(e).f` when `wrap` is true. -/
  | field (obj : Expr T E) (wrap : Bool) (name : String)
  /-- `¬(p)`, on a `Prop`. -/
  | propNot (p : Expr T E)
  /-- `!(b)`, on a `Bool`. -/
  | not (b : Expr T E)
  /-- `(-a)`, on an `Int`. -/
  | neg (a : Expr T E)
  /-- `(if c then a else b)`. -/
  | ite (c a b : Expr T E)
  /-- `(f a b)`: a call of a function of the program, one that the file
  declares or one that it imports. When the function is generic over the type
  parameter, the call passes it by name: `(f (N := N) a b)`. -/
  | call (ref : DeclRef) (args : List (Expr T E))
  /-- `([a, b] : List T)`, where `elem` is `T`. -/
  | list (elems : List (Expr T E)) (elem : Ty T)
  /-- `({ f := a, g := b } : S)`, or `({ … } : (S A))` for a generic structure,
  where `args` are its type arguments. -/
  | struct (fields : List (String × Expr T E)) (ref : DeclRef) (args : List (Ty T))
  /-- `a.isNone`. -/
  | isNone (a : Expr T E)
  /-- `a.isSome`. -/
  | isSome (a : Expr T E)
  /-- Match the selected nullish state without evaluating the unselected
  branch. The defined branch binds the value. -/
  | matchNull (name : String) (whenNull whenValue : Expr T E)
      (kind : MatchNullKind := .nullable)
  /-- `T.a`: the constructor `a` of the inductive type `T`. -/
  | enumCase (ref : DeclRef) (member : String)
  /-- The value of a tag field in a structure instance, such as `kind:
  'circle'`. The printer leaves it out, because the structure has no such
  field, but the source's object has it. -/
  | tagValue (value : String)
  /-- `(T.a e)`: the member `a` of a tagged union `T`, from the value `e` of
  that member. When `T` is generic over the type parameter, the constructor
  gets it by name: `(T.a (N := N) e)`. -/
  | inject (ref : DeclRef) (tag : String) (e : Expr T E)
  /-- `(Option.getD a b)`, or `(Option.or a b)` when `nullable` is true: the
  value of `a ?? b`. `b` is a `T` in the first, and an `Option T` in the
  second. -/
  | coalesce (a b : Expr T E) (nullable : Bool)
  /-- `(a + b)`. -/
  | intOp (op : IntOp) (a b : Expr T E)
  /-- `a < b`, a `Prop`. -/
  | order (op : Order) (a b : Expr T E)
  /-- `(Int.tdiv a b)`. -/
  | division (op : Division) (a b : Expr T E)
  /-- `a = b`, a `Prop`. -/
  | eq (a b : Expr T E)
  /-- `a ≠ b`, a `Prop`. -/
  | ne (a b : Expr T E)
  /-- `(p) ∧ (q)`, on two `Prop`s. -/
  | propAnd (p q : Expr T E)
  /-- `(p) ∨ (q)`, on two `Prop`s. -/
  | propOr (p q : Expr T E)
  /-- `(a && b)`, on two `Bool`s. -/
  | and (a b : Expr T E)
  /-- `(a || b)`, on two `Bool`s. -/
  | or (a b : Expr T E)
  /-- `decide (p)`: a `Prop` as a `Bool`. -/
  | decide (p : Expr T E)
  /-- `xs ++ [a]`: the new value of an owned array after a push. -/
  | push (name : String) (a : Expr T E)
  /-- `x + a`: the new value of a `let` local after `x += a`. -/
  | update (op : IntOp) (name : String) (a : Expr T E)
  /-- An operation that the language adds, on `args`. -/
  | ext (op : E) (args : List (Expr T E))
  /-- `(e : T)`: `e` with its type written out, where Lean cannot infer it,
  such as a `let` of `none` that nothing else uses. -/
  | ascribe (e : Expr T E) (type : Ty T)
  /-- `(a, b, c)`: a tuple of two elements or more. -/
  | tuple (elems : List (Expr T E))
  /-- `e.2.1`: the element `index` of the tuple `e`, which has `size`
  elements. -/
  | proj (e : Expr T E) (index size : Nat)
  /-- `(let x := value; body)`: `body` with `name` bound to `value`. A
  callback uses it to name the parts of an array pattern parameter. -/
  | letIn (name : String) (value body : Expr T E)
  /-- `(List.map (fun (x : T) => body) items)`, or another `method` with the
  function `fun (x : T) => body` on the elements of `items`, where `param` is
  `x` and `elem` is `T`. For `List.mapIdx`, the function also binds the
  position of the element, written as the language writes an index. -/
  | listMethod (method : ListMethod) (items : Expr T E)
      (callback : Lambda (Ty T) (Expr T E)) (info : CallbackInfo T)
  /-- `{ base with f := e, … }`: the structure `base` with the fields `fields`
  set. -/
  | structUpdate (base : Expr T E) (fields : List (String × Expr T E))
  /-- `(List.foldl (fun (acc : A) (x : T) => body) init items)`, where `A` is
  `info.result`, the type of `init` and of `body`, and `elem` is `T`. -/
  | listFold (items init : Expr T E) (callback : Lambda (Ty T) (Expr T E)) (info : CallbackInfo T)
deriving Repr, Inhabited

/-- What the printer and a certificate need to know about a loop, besides its
code. -/
structure LoopInfo (T : Type) where
  /-- The span of the `for…of` statement. -/
  span : Span
  /-- The types of the locals that the loop changes, in the order of the state. -/
  stateTypes : List (Ty T)
  /-- The type of the elements. -/
  elem : Ty T
  /-- The other locals in scope at the loop, in the order they were declared. -/
  scope : List (String × Ty T)
  /-- A `break` or a `return` can end the loop. The output then runs it with
  `forIn`, and each run of the body gives a `ForInStep`. -/
  breaks : Bool := false
  /-- The type of the function's value, when a `return` in the body can end
  the function. The loop's state then starts with an `Option` of it, which
  holds the value to return. -/
  returns : Option (Ty T) := none
deriving Repr, Inhabited

/-- The name of the case for the class `origin` in the error type of
`file`: `error` for none, which stands for a built-in error. A class
that `file` declares has a case with its own name. A class of another
file has a case named by its origin, the declaring file's path and the
declared name with a colon between them, such as `errors.ts:ShipError`. -/
def caseIn (origin : Option DeclRef) (file : String) : String :=
  match origin with
  | none => "error"
  | some o => if o.file == file then o.name else s!"{o.file}:{o.name}"

/-- One case of a lift: the class of the callee's case, and the class of the
caller's case that it maps to, each none for the case `error` of a built-in
error, and the number of fields that the case holds. -/
structure LiftCase where
  source : Option DeclRef
  target : Option DeclRef
  arity : Nat
deriving Repr, Inhabited, DecidableEq

/-- A lift from the error type of the file `source` to the error type of
the file `ref.file`. `ref` names the function that `Decl.lift` declares
with these cases. Each case maps a case of `source` to a case of the
caller, both named by `caseIn`. When `cases` is empty, the callee throws
only built-in errors, and every value maps to the caller's `error`. -/
structure Lift where
  ref : DeclRef
  source : String
  cases : List LiftCase
deriving Repr, Inhabited, DecidableEq

/-- Each case of the lift maps a class to the same class. -/
def Lift.faithful (l : Lift) : Bool :=
  l.cases.all fun c => c.target == c.source

/-- The body of a function: `let`s that end in a value. -/
inductive Body (T E : Type) where
  /-- Run `handler` when `attempt` throws. Both bodies run from the same
  entry environment, and the handler sees the thrown value under `bind`
  when it is not `none`. -/
  | handle (attempt : Body T E) (bind : Option String) (handler : Body T E)
  /-- The value of the function. -/
  | value (e : Expr T E)
  /-- The locals that a branch or a loop body changes: `x` or `(x, y)`. -/
  | state (names : List String)
  /-- `ForInStep.yield (x, y)`: the end of one run of the body of a loop that
  a `break` can end, with the locals that the body changes. In a loop that a
  `return` can end (`slot`), the state starts with `none`, for no value to
  return: `ForInStep.yield (none, x, y)`. -/
  | yield (names : List String) (slot : Bool)
  /-- `ForInStep.done (x, y)`: a `break`, which ends its loop with the locals
  that the body changes, after `none` when `slot`. -/
  | done (names : List String) (slot : Bool)
  /-- `ForInStep.done (some e, x, y)`: a `return e` in a loop body, which ends
  the loop, and then the function with the value of `e`. -/
  | exit (e : Expr T E) (names : List String)
  /-- `let x := e`, then `rest`. -/
  | «let» (name : String) (e : Expr T E) (rest : Body T E)
  /-- `let xs : T := [a, b]`: an owned array, then `rest`. -/
  | letArray (name : String) (type : Ty T) (elems : List (Expr T E)) (rest : Body T E)
  /-- `if c then … else …`. -/
  | ite (c : Expr T E) (whenTrue whenFalse : Body T E)
  /-- Match the selected nullish state. -/
  | matchNull (name : String) (kind : MatchNullKind) (whenNull whenValue : Body T E)
  /-- `match x with | T.a x => … | T.b x => …`: a test of the tag of `x`, a
  value of the tagged union `T`. The tag is the tag field `field` of the
  source's value, or its type, such as TypeScript's `typeof x`, when `field`
  is none. The first branch is for the tag `tag`. The second names the member
  `other` when it is the only one left, and then runs only for its tag, as
  Lean's `match` does, or else matches every other member. -/
  | matchTag (name : String) (ref : DeclRef) (field : Option String) (tag : String)
      (other : Option String) (whenTag whenOther : Body T E)
  /-- `let (x, y) := branch`, where `branch` is an `ite` or a `matchNull`
  that ends in the state, then `rest`. -/
  | letState (names : List String) (branch : Body T E) (rest : Body T E)
  /-- `let (x, y) := e`, then `rest`: one name for each element of the tuple
  `e`, which has two elements or more. -/
  | letTuple (names : List String) (e : Expr T E) (rest : Body T E)
  /-- `let (x, y) := List.foldl (fun (x, y) e => body) (x, y) items`, then
  `rest`. When a `break` can end the loop (`info.breaks`), it is
  `let (x, y) := Id.run (forIn items (x, y) (fun e (x, y) => body))`. When a
  `return` can end it (`info.returns`), it is
  `match Id.run (forIn items (none, x, y) (fun e (_, x, y) => body)) with`,
  with the arms `| (some r, _) => r` and `| (none, x, y) => rest`. -/
  | fold (names : List String) (element : String) (body : Body T E) (items : Expr T E)
      (rest : Body T E) (info : LoopInfo T)
  /-- `throw e`: the function ends with the error `e`. Its type is an
  `Except`. -/
  | throw (e : Expr T E)
  /-- `(f a b) >>= fun x =>`, then `rest`: a call of a function of the program
  that can throw. The function ends with the error when the call throws, and
  `rest` runs with `x` bound to its value otherwise. -/
  | bind (name : String) (ref : DeclRef) (args : List (Expr T E)) (rest : Body T E)
  /-- `(Except.mapError lift (f a b)) >>= fun x =>`, then `rest`: a call of a
  function of another file that can throw. The callee's error type differs
  from the caller's, so `lift`, a function that `Decl.lift` declares with
  the same cases, maps each error of the callee to a case of the caller's
  error. The translator checks that the declaration has these cases
  (`liftsDeclared`). -/
  | bindLift (name : String) (ref : DeclRef) (args : List (Expr T E)) (lift : Lift) (rest : Body T E)
  /-- `let (x, y) := f a b`, then `rest`: a global call that copies the
  final value of the parameter at each of `indices` back into the variable
  of `names` at the same position. When `result` is none, the body completes
  with a state result rather than a return. When it is `some x`, the
  function returns a value too: the body returns the tuple of the value and
  the final maps, and `x` takes the value, as in `let (x, a, b) := f a b`.
  When the function can throw (`throws`), the call is
  `(f a b) >>= fun (x, y) =>`, which passes its error on. -/
  | letBorrow (throws : Bool) (result : Option String) (names : List String) (ref : DeclRef)
      (indices : List Nat) (args : List (Expr T E)) (rest : Body T E)
  /-- `let (x, y) := f.g a b`, then `rest`: a call of the function `ref` that
  the translator lifted out of the function around the call. The call holds
  the lifted function: its parameters, its result type and its body, which
  the output declares before the function around it. The body ends in the
  state `names`, or returns a value when `returns`. For the IR's meaning,
  the call also names the local `fn` that the source calls and the value
  `value` it holds, which `letLifted` bound; the output writes neither. -/
  | letCall (names : List String) (ref : DeclRef) (fn : String) (value : Expr T E)
      (params : List (String × Ty T)) (ret : Ty T) (returns : Bool) (body : Body T E) (args : List (Expr T E))
      (rest : Body T E)
  /-- `rest`, with `name` bound to `e` for the IR's meaning only: the name of a
  local function that the translator lifted out. The output has no binding
  for it, because each call names the lifted function. -/
  | letLifted (name : String) (e : Expr T E) (rest : Body T E)
deriving Repr, Inhabited

/-- Whether a body contains a loop whose body can return from its function. -/
def Body.hasReturningLoop : Body T E → Bool
  | .handle a _ b => a.hasReturningLoop || b.hasReturningLoop
  | .value _ | .state _ | .yield .. | .done .. | .exit .. | .throw _ => false
  | .let _ _ rest | .letArray _ _ _ rest | .letTuple _ _ rest |
      .bind _ _ _ rest | .bindLift _ _ _ _ rest | .letBorrow _ _ _ _ _ _ rest | .letLifted _ _ rest => rest.hasReturningLoop
  | .ite _ a b | .matchNull _ _ a b | .matchTag _ _ _ _ _ a b |
      .letState _ a b => a.hasReturningLoop || b.hasReturningLoop
  | .fold _ _ body _ rest info =>
      info.returns.isSome || body.hasReturningLoop || rest.hasReturningLoop
  | .letCall _ _ _ _ _ _ _ body _ rest => body.hasReturningLoop || rest.hasReturningLoop

/-- Whether a body never returns a value of its own: it has no `value` or
`exit`, outside the bodies of the lifted functions that it calls. It may
still throw. -/
def Body.valueFree : Body T E → Bool
  | .value _ | .exit .. => false
  | .state _ | .yield .. | .done .. | .throw _ => true
  | .handle a _ b => a.valueFree && b.valueFree
  | .ite _ a b | .matchNull _ _ a b | .matchTag _ _ _ _ _ a b |
      .letState _ a b => a.valueFree && b.valueFree
  | .let _ _ rest | .letArray _ _ _ rest | .letTuple _ _ rest |
      .bind _ _ _ rest | .bindLift _ _ _ _ rest | .letBorrow _ _ _ _ _ _ rest | .letLifted _ _ rest |
      .letCall _ _ _ _ _ _ _ _ _ rest => rest.valueFree
  | .fold _ _ body _ rest _ => body.valueFree && rest.valueFree

/-- The state that a body returns on normal completion. Borrow calls check
this before copying out a parameter, rather than accepting any normal
completion. A branch that throws completes with no state, so the other
branch decides; when both branches complete normally, they must return the
same state. A `match` is a branch in the same way. -/
def Body.returnedState : Body T E → Option (List String)
  | .state names => some names
  | .let _ _ rest | .letBorrow _ _ _ _ _ _ rest | .bind _ _ _ rest | .bindLift _ _ _ _ rest | .letState _ _ rest
  | .fold _ _ _ _ rest _ => rest.returnedState
  | .ite _ (.throw _) b => b.returnedState
  | .ite _ a (.throw _) => a.returnedState
  | .ite _ a b => if a.returnedState == b.returnedState then a.returnedState else none
  | .letArray _ _ _ rest | .letTuple _ _ rest => rest.returnedState
  | .matchNull _ _ a b | .matchTag _ _ _ _ _ a b =>
    if a.returnedState == b.returnedState then a.returnedState else none
  | _ => none

/-- A declaration in the output. -/
inductive Decl (T E : Type) where
  /-- `structure S (A : Type) where`, with one field per line. `typeParams`
  are the type parameters of a generic structure, in order. -/
  | struct (name : String) (typeParams : List String) (fields : List (String × Ty T))
  /-- `abbrev T := U`: a type alias. The translator writes the type `U` itself
  wherever the source names `T`, so the output names `T` only here, for the
  claims about it to use. -/
  | alias (name : String) (typeParams : List String) (type : Ty T)
  /-- `inductive T where | a | b`, with decidable equality: a type whose
  constructors take no arguments. -/
  | enum (name : String) (members : List String)
  /-- `inductive T where | a (value : A) | b (value : B)`: a tagged union,
  with the tag and the type of each member. The source's values tell the
  members apart by the field `field`, as objects of a union of structures do,
  or by their type when `field` is none, as values of a union of primitive
  types do. -/
  | tagged (name : String) (field : Option String) (members : List (String × Ty T))
  /-- `inductive Thrown where`, the errors that a file's functions can throw:
  one constructor per member, with a field for each of its pairs. The
  TypeScript translator writes one for a file that declares error classes,
  with `error (value : JSError)` for `throw new Error(m)` and a constructor
  with the message and the `readonly` fields for each class. -/
  | errors (name : String) (members : List (String × List (String × Ty T)))
  /-- `def name : source → target` by cases, where `name` is `lift.ref.name`:
  the function that maps each error of another file's error type `source`
  to an error of `target`. Each case of `lift` maps a constructor of
  `source` to one of `target` with the same number of fields. When it has
  no cases, `source` is not an inductive of errors, and every value maps
  to `target.error`. -/
  | lift (source target : Ty T) (lift : Lift)
  /-- `def f (x : T) : R :=`, then the body. -/
  | function (name : String) (params : List (String × Ty T)) (ret : Ty T) (body : Body T E)
  /-- `def name : type := value`, with no callable parameter list. -/
  | const (name : String) (type : Ty T) (value : Expr T E)
deriving Repr, Inhabited

variable {T E : Type}

/-! ### The declarations that the output names -/

mutual

def Ty.refs : Ty T → List DeclRef
  | .struct r | .enum r | .tagged r => [r]
  | .option t | .optional t | .list t => t.refs
  | .tuple ts => Ty.refsList ts
  | .app r args => r :: Ty.refsList args
  | .map k v => k.refs ++ v.refs
  | .set t => t.refs
  | .except e v => e.refs ++ v.refs
  | .fn ps r => Ty.refsList ps ++ r.refs
  | _ => []

def Ty.refsList : List (Ty T) → List DeclRef
  | [] => []
  | t :: ts => t.refs ++ Ty.refsList ts

end

mutual

/-- The functions and structures of the program that `e` names. -/
def Expr.refs : Expr T E → List DeclRef
  | .const ref => [ref]
  | .call r args => r :: Expr.refsList args
  | .list elems t => Expr.refsList elems ++ t.refs
  | .struct fields r args => r :: (Expr.refsFields fields ++ Ty.refsList args)
  | .ext _ args => Expr.refsList args
  | .field a _ _ | .propNot a | .not a | .neg a | .isNone a | .isSome a
  | .decide a | .push _ a | .update _ _ a => a.refs
  | .ite a b c => a.refs ++ b.refs ++ c.refs
  | .matchNull _ a b _ | .letIn _ a b | .coalesce a b _ | .intOp _ a b | .order _ a b | .division _ a b
  | .eq a b | .ne a b | .propAnd a b | .propOr a b | .and a b | .or a b =>
    a.refs ++ b.refs
  | .enumCase r _ => [r]
  | .inject r _ e => r :: e.refs
  | .ascribe e t => e.refs ++ t.refs
  | .tuple es => Expr.refsList es
  | .proj e _ _ => e.refs
  | .listMethod _ items ⟨params, body⟩ _ =>
    items.refs ++ params.flatMap (fun p => p.2.2.refs) ++ body.refs
  | .structUpdate base fields => base.refs ++ Expr.refsFields fields
  | .listFold items init ⟨params, body⟩ info =>
    items.refs ++ init.refs ++ params.flatMap (fun p => p.2.2.refs) ++ body.refs ++ info.result.refs
  | .tagValue _ => []
  | .int _ | .none | .bool _ | .string _ | .var _ => []

def Expr.refsList : List (Expr T E) → List DeclRef
  | [] => []
  | e :: es => e.refs ++ Expr.refsList es

def Expr.refsFields : List (String × Expr T E) → List DeclRef
  | [] => []
  | (_, e) :: fs => e.refs ++ Expr.refsFields fs

end

def Body.refs : Body T E → List DeclRef
  | .handle a _ b => a.refs ++ b.refs
  | .value e => e.refs
  | .state _ | .yield .. | .done .. => []
  | .exit e _ => e.refs
  | .let _ e rest | .letTuple _ e rest => e.refs ++ rest.refs
  | .letArray _ t elems rest => t.refs ++ Expr.refsList elems ++ rest.refs
  | .ite c a b => c.refs ++ a.refs ++ b.refs
  | .matchNull _ _ a b | .letState _ a b => a.refs ++ b.refs
  | .matchTag _ r _ _ _ a b => r :: (a.refs ++ b.refs)
  | .fold _ _ body items rest _ => body.refs ++ items.refs ++ rest.refs
  | .throw e => e.refs
  | .bind _ r args rest | .bindLift _ r args _ rest | .letBorrow _ _ _ r _ args rest => r :: (Expr.refsList args ++ rest.refs)
  -- The lifted function is declared with the function around the call, so
  -- only what it names counts.
  | .letCall _ _ _ _ ps rt _ body args rest =>
    Ty.refsList (ps.map (·.2)) ++ rt.refs ++ body.refs ++ Expr.refsList args ++ rest.refs
  | .letLifted _ e rest => e.refs ++ rest.refs

/-- The lifts that the calls of `b` use, in order. -/
def Body.lifts : Body T E → List Lift
  | .handle a _ b => a.lifts ++ b.lifts
  | .value _ | .state _ | .yield .. | .done .. | .exit .. | .throw _ => []
  | .let _ _ rest | .letTuple _ _ rest | .letArray _ _ _ rest | .letLifted _ _ rest
  | .bind _ _ _ rest | .letBorrow _ _ _ _ _ _ rest => rest.lifts
  | .bindLift _ _ _ l rest => l :: rest.lifts
  | .ite _ a b | .matchNull _ _ a b | .letState _ a b | .matchTag _ _ _ _ _ a b => a.lifts ++ b.lifts
  | .fold _ _ body _ rest _ => body.lifts ++ rest.lifts
  | .letCall _ _ _ _ _ _ _ body _ rest => body.lifts ++ rest.lifts

/-- Each call of `decls` that lifts its error uses a lift that `decls`
declares with the same cases, so the printed lift is the one that the call's
meaning uses. -/
def liftsDeclared (decls : List (Decl T E)) : Bool :=
  let declared := decls.filterMap fun | .lift _ _ l => some l | _ => none
  decls.all fun
    | .function _ _ _ body => body.lifts.all fun l => declared.contains l
    | _ => true

/-- `b` can throw: it holds a `throw`, or a `bind` of a call that can throw.
The printer then writes the branch or the loop in the `Except` monad. -/
def Body.throws : Body T E → Bool
  | .handle .. => true
  | .throw _ | .bind .. | .bindLift .. => true
  | .value _ | .state _ | .yield .. | .done .. | .exit .. => false
  | .let _ _ rest | .letTuple _ _ rest | .letArray _ _ _ rest => rest.throws
  | .ite _ a b | .matchNull _ _ a b | .matchTag _ _ _ _ _ a b | .letState _ a b => a.throws || b.throws
  | .fold _ _ body _ rest _ => body.throws || rest.throws
  -- The lifted function is printed apart from the call, and it cannot
  -- throw, so only what comes after the call counts.
  | .letCall _ _ _ _ _ _ _ _ _ rest | .letLifted _ _ rest | .letBorrow false _ _ _ _ _ rest => rest.throws
  | .letBorrow true .. => true

/-- The functions and structures of the program that `d` names. -/
def Decl.refs : Decl T E → List DeclRef
  | .const _ type value => type.refs ++ value.refs
  | .struct _ _ fields => fields.flatMap (·.2.refs)
  | .alias _ _ type => type.refs
  | .enum .. => []
  | .tagged _ _ members => members.flatMap (·.2.refs)
  | .errors _ members => members.flatMap fun (_, fields) => fields.flatMap (·.2.refs)
  | .lift source target _ => source.refs ++ target.refs
  | .function _ params ret body => params.flatMap (·.2.refs) ++ ret.refs ++ body.refs

/-! ### The declarations that name the string type -/

mutual

/-- The printed type names the string type. A tag field has a string type,
but the printer leaves tag fields out. -/
def Ty.usesString : Ty T → Bool
  | .string => true
  | .option t | .optional t | .list t => t.usesString
  | .tuple ts | .app _ ts => Ty.usesStringList ts
  | .map k v => k.usesString || v.usesString
  | .set t => t.usesString
  | .except e v => e.usesString || v.usesString
  | .fn ps r => Ty.usesStringList ps || r.usesString
  | _ => false

def Ty.usesStringList : List (Ty T) → Bool
  | [] => false
  | t :: ts => t.usesString || Ty.usesStringList ts

end

mutual

/-- `e` names the string type or holds a string literal. `opUses` tells
whether an operation that the language adds names the string type, as an
operation on strings does. -/
def Expr.usesString (opUses : E → Bool) : Expr T E → Bool
  | .const _ => false
  | .string _ => true
  | .call _ args => Expr.usesStringList opUses args
  | .ext op args => opUses op || Expr.usesStringList opUses args
  | .list elems t => Expr.usesStringList opUses elems || t.usesString
  | .struct fields _ args => Expr.usesStringFields opUses fields || Ty.usesStringList args
  | .field a _ _ | .propNot a | .not a | .neg a | .isNone a | .isSome a
  | .decide a | .push _ a | .update _ _ a | .inject _ _ a => Expr.usesString opUses a
  | .ite a b c => Expr.usesString opUses a || Expr.usesString opUses b || Expr.usesString opUses c
  | .matchNull _ a b _ | .letIn _ a b | .coalesce a b _ | .intOp _ a b | .order _ a b | .division _ a b
  | .eq a b | .ne a b | .propAnd a b | .propOr a b | .and a b | .or a b =>
    Expr.usesString opUses a || Expr.usesString opUses b
  | .ascribe e t => Expr.usesString opUses e || t.usesString
  | .tuple es => Expr.usesStringList opUses es
  | .proj e _ _ => Expr.usesString opUses e
  | .listMethod _ items ⟨params, body⟩ _ =>
    Expr.usesString opUses items || params.any (fun p => p.2.2.usesString) || Expr.usesString opUses body
  | .structUpdate base fields =>
    Expr.usesString opUses base || Expr.usesStringFields opUses fields
  | .listFold items init ⟨params, body⟩ info =>
    Expr.usesString opUses items || Expr.usesString opUses init || params.any (fun p => p.2.2.usesString) ||
      Expr.usesString opUses body || info.result.usesString
  -- The printer leaves a tag value out, as it leaves the tag field out.
  | .int _ | .none | .bool _ | .var _ | .enumCase .. | .tagValue _ => false

def Expr.usesStringList (opUses : E → Bool) : List (Expr T E) → Bool
  | [] => false
  | e :: es => Expr.usesString opUses e || Expr.usesStringList opUses es

def Expr.usesStringFields (opUses : E → Bool) : List (String × Expr T E) → Bool
  | [] => false
  | (_, e) :: fs => Expr.usesString opUses e || Expr.usesStringFields opUses fs

end

def Body.usesString (opUses : E → Bool) : Body T E → Bool
  | .handle a _ b => a.usesString opUses || b.usesString opUses
  | .value e => Expr.usesString opUses e
  | .state _ | .yield .. | .done .. => false
  | .exit e _ => Expr.usesString opUses e
  | .let _ e rest | .letTuple _ e rest => Expr.usesString opUses e || Body.usesString opUses rest
  | .letArray _ t elems rest =>
    t.usesString || Expr.usesStringList opUses elems || Body.usesString opUses rest
  | .ite c a b => Expr.usesString opUses c || Body.usesString opUses a || Body.usesString opUses b
  | .matchNull _ _ a b | .letState _ a b | .matchTag _ _ _ _ _ a b =>
    Body.usesString opUses a || Body.usesString opUses b
  | .fold _ _ body items rest info =>
    Body.usesString opUses body || Expr.usesString opUses items || Body.usesString opUses rest ||
      info.stateTypes.any (·.usesString) || info.elem.usesString
  | .throw e => Expr.usesString opUses e
  | .bind _ _ args rest | .bindLift _ _ args _ rest | .letBorrow _ _ _ _ _ args rest => Expr.usesStringList opUses args || Body.usesString opUses rest
  | .letCall _ _ _ _ ps rt _ body args rest =>
    ps.any (·.2.usesString) || rt.usesString || Body.usesString opUses body ||
      Expr.usesStringList opUses args || Body.usesString opUses rest
  -- The output does not write the bound value.
  | .letLifted _ _ rest => Body.usesString opUses rest

/-! ### The declarations that name a map -/

mutual

/-- The printed type names a map type or a set type. -/
def Ty.usesMap : Ty T → Bool
  | .map .. | .set _ => true
  | .option t | .optional t | .list t => t.usesMap
  | .tuple ts | .app _ ts => Ty.usesMapList ts
  | .except e v => e.usesMap || v.usesMap
  | .fn ps r => Ty.usesMapList ps || r.usesMap
  | _ => false

def Ty.usesMapList : List (Ty T) → Bool
  | [] => false
  | t :: ts => t.usesMap || Ty.usesMapList ts

end

section
variable (onMap : E → Bool)

mutual

/-- `e` names a map or set type, or runs an operation that `onMap` says is on
maps or sets. -/
def Expr.usesMap : Expr T E → Bool
  | .const _ => false
  | .ext op args => onMap op || Expr.usesMapList args
  | .call _ args | .tuple args => Expr.usesMapList args
  | .list elems t => Expr.usesMapList elems || t.usesMap
  | .struct fields _ args => Expr.usesMapFields fields || Ty.usesMapList args
  | .structUpdate base fields => base.usesMap || Expr.usesMapFields fields
  | .field a _ _ | .propNot a | .not a | .neg a | .isNone a | .isSome a
  | .decide a | .push _ a | .update _ _ a | .inject _ _ a | .proj a _ _ => a.usesMap
  | .ite a b c => a.usesMap || b.usesMap || c.usesMap
  | .matchNull _ a b _ | .letIn _ a b | .coalesce a b _ | .intOp _ a b | .order _ a b | .division _ a b
  | .eq a b | .ne a b | .propAnd a b | .propOr a b | .and a b | .or a b => a.usesMap || b.usesMap
  | .ascribe e t => e.usesMap || t.usesMap
  | .listMethod _ items ⟨params, body⟩ _ =>
    items.usesMap || params.any (fun p => p.2.2.usesMap) || body.usesMap
  | .listFold items init ⟨params, body⟩ info =>
    items.usesMap || init.usesMap || params.any (fun p => p.2.2.usesMap) || body.usesMap || info.result.usesMap
  | .int _ | .none | .bool _ | .string _ | .var _ | .enumCase .. | .tagValue _ => false

def Expr.usesMapList : List (Expr T E) → Bool
  | [] => false
  | e :: es => e.usesMap || Expr.usesMapList es

def Expr.usesMapFields : List (String × Expr T E) → Bool
  | [] => false
  | (_, e) :: fs => e.usesMap || Expr.usesMapFields fs

end

def Body.usesMap : Body T E → Bool
  | .handle a _ b => a.usesMap || b.usesMap
  | .value e | .exit e _ => e.usesMap onMap
  | .state _ | .yield .. | .done .. => false
  | .let _ e rest | .letTuple _ e rest => e.usesMap onMap || rest.usesMap
  | .letArray _ t elems rest => t.usesMap || Expr.usesMapList onMap elems || rest.usesMap
  | .ite c a b => c.usesMap onMap || a.usesMap || b.usesMap
  | .matchNull _ _ a b | .letState _ a b | .matchTag _ _ _ _ _ a b => a.usesMap || b.usesMap
  | .fold _ _ body items rest info =>
    body.usesMap || items.usesMap onMap || rest.usesMap ||
      info.stateTypes.any (·.usesMap) || info.elem.usesMap
  | .throw e => e.usesMap onMap
  | .bind _ _ args rest | .bindLift _ _ args _ rest | .letBorrow _ _ _ _ _ args rest => Expr.usesMapList onMap args || rest.usesMap
  | .letCall _ _ _ _ ps rt _ body args rest =>
    ps.any (·.2.usesMap) || rt.usesMap || body.usesMap || Expr.usesMapList onMap args || rest.usesMap
  | .letLifted _ _ rest => rest.usesMap

/-- The output of `d` names a map or set type, or runs an operation on maps
or sets. A language imports its model of them then. -/
def Decl.usesMap : Decl T E → Bool
  | .const _ type value => type.usesMap || value.usesMap onMap
  | .struct _ _ fields | .tagged _ _ fields => fields.any (·.2.usesMap)
  | .errors _ members => members.any fun (_, fields) => fields.any (·.2.usesMap)
  | .lift .. => false
  | .alias _ _ type => type.usesMap
  | .enum .. => false
  | .function _ params ret body => params.any (·.2.usesMap) || ret.usesMap || body.usesMap onMap

end

section
variable (p : E → Bool)

mutual

/-- `e` runs an operation for which `p` holds. -/
def Expr.anyOp : Expr T E → Bool
  | .const _ => false
  | .ext op args => p op || Expr.anyOpList args
  | .call _ args | .tuple args | .list args _ => Expr.anyOpList args
  | .struct fields _ _ => Expr.anyOpFields fields
  | .structUpdate base fields => base.anyOp || Expr.anyOpFields fields
  | .field a _ _ | .propNot a | .not a | .neg a | .isNone a | .isSome a
  | .decide a | .push _ a | .update _ _ a | .inject _ _ a | .proj a _ _ | .ascribe a _ => a.anyOp
  | .ite a b c => a.anyOp || b.anyOp || c.anyOp
  | .matchNull _ a b _ | .letIn _ a b | .coalesce a b _ | .intOp _ a b | .order _ a b | .division _ a b
  | .eq a b | .ne a b | .propAnd a b | .propOr a b | .and a b | .or a b => a.anyOp || b.anyOp
  | .listMethod _ items ⟨_, body⟩ _ => items.anyOp || body.anyOp
  | .listFold items init ⟨_, body⟩ _ => items.anyOp || init.anyOp || body.anyOp
  | .int _ | .none | .bool _ | .string _ | .var _ | .enumCase .. | .tagValue _ => false

def Expr.anyOpList : List (Expr T E) → Bool
  | [] => false
  | e :: es => e.anyOp || Expr.anyOpList es

def Expr.anyOpFields : List (String × Expr T E) → Bool
  | [] => false
  | (_, e) :: fs => e.anyOp || Expr.anyOpFields fs

end

def Body.anyOp : Body T E → Bool
  | .handle a _ b => a.anyOp || b.anyOp
  | .value e | .exit e _ | .throw e => e.anyOp p
  | .state _ | .yield .. | .done .. => false
  | .let _ e rest | .letTuple _ e rest => e.anyOp p || rest.anyOp
  | .letArray _ _ elems rest => Expr.anyOpList p elems || rest.anyOp
  | .ite c a b => c.anyOp p || a.anyOp || b.anyOp
  | .matchNull _ _ a b | .letState _ a b | .matchTag _ _ _ _ _ a b => a.anyOp || b.anyOp
  | .fold _ _ body items rest _ => body.anyOp || items.anyOp p || rest.anyOp
  | .bind _ _ args rest | .bindLift _ _ args _ rest | .letBorrow _ _ _ _ _ args rest => Expr.anyOpList p args || rest.anyOp
  | .letCall _ _ _ _ _ _ _ body args rest => body.anyOp || Expr.anyOpList p args || rest.anyOp
  | .letLifted _ _ rest => rest.anyOp

end

section
variable {α : Type} (f : E → List (Expr T E) → List α)

mutual

/-- What `f` gives for each operation that `e` runs, with its arguments, in
the order of `anyOp`. -/
def Expr.collectOps : Expr T E → List α
  | .const _ => []
  | .ext op args => f op args ++ Expr.collectOpsList args
  | .call _ args | .tuple args | .list args _ => Expr.collectOpsList args
  | .struct fields _ _ => Expr.collectOpsFields fields
  | .structUpdate base fields => base.collectOps ++ Expr.collectOpsFields fields
  | .field a _ _ | .propNot a | .not a | .neg a | .isNone a | .isSome a
  | .decide a | .push _ a | .update _ _ a | .inject _ _ a | .proj a _ _ | .ascribe a _ => a.collectOps
  | .ite a b c => a.collectOps ++ b.collectOps ++ c.collectOps
  | .matchNull _ a b _ | .letIn _ a b | .coalesce a b _ | .intOp _ a b | .order _ a b | .division _ a b
  | .eq a b | .ne a b | .propAnd a b | .propOr a b | .and a b | .or a b => a.collectOps ++ b.collectOps
  | .listMethod _ items ⟨_, body⟩ _ => items.collectOps ++ body.collectOps
  | .listFold items init ⟨_, body⟩ _ => items.collectOps ++ init.collectOps ++ body.collectOps
  | .int _ | .none | .bool _ | .string _ | .var _ | .enumCase .. | .tagValue _ => []

def Expr.collectOpsList : List (Expr T E) → List α
  | [] => []
  | e :: es => e.collectOps ++ Expr.collectOpsList es

def Expr.collectOpsFields : List (String × Expr T E) → List α
  | [] => []
  | (_, e) :: fs => e.collectOps ++ Expr.collectOpsFields fs

end

/-- What `f` gives for each operation that `b` runs, as `Expr.collectOps`. -/
def Body.collectOps : Body T E → List α
  | .handle a _ b => a.collectOps ++ b.collectOps
  | .value e | .exit e _ | .throw e => e.collectOps f
  | .state _ | .yield .. | .done .. => []
  | .let _ e rest | .letTuple _ e rest => e.collectOps f ++ rest.collectOps
  | .letArray _ _ elems rest => Expr.collectOpsList f elems ++ rest.collectOps
  | .ite c a b => c.collectOps f ++ a.collectOps ++ b.collectOps
  | .matchNull _ _ a b | .letState _ a b | .matchTag _ _ _ _ _ a b => a.collectOps ++ b.collectOps
  | .fold _ _ body items rest _ => body.collectOps ++ items.collectOps f ++ rest.collectOps
  | .bind _ _ args rest | .bindLift _ _ args _ rest | .letBorrow _ _ _ _ _ args rest => Expr.collectOpsList f args ++ rest.collectOps
  | .letCall _ _ _ _ _ _ _ body args rest => body.collectOps ++ Expr.collectOpsList f args ++ rest.collectOps
  | .letLifted _ _ rest => rest.collectOps

end

section
variable (p : E → Bool)

/-- The output of `d` runs an operation for which `p` holds. A language
imports the model that defines such operations then. -/
def Decl.anyOp : Decl T E → Bool
  | .const _ _ value => value.anyOp p
  | .function _ _ _ body => body.anyOp p
  | .struct .. | .tagged .. | .alias .. | .enum .. | .errors .. | .lift .. => false

end

section
variable (onTy : T → Bool) (onOp : E → Bool)

mutual

/-- The printed type names a type that the language adds, for which `onTy`
holds. -/
def Ty.anyExt : Ty T → Bool
  | .ext t => onTy t
  | .option t | .optional t | .list t | .set t => t.anyExt
  | .map k v | .except k v => k.anyExt || v.anyExt
  | .tuple ts | .app _ ts => Ty.anyExtList ts
  | .fn ps r => Ty.anyExtList ps || r.anyExt
  | .int | .bool | .string | .struct _ | .enum _ | .tagged _ | .tag _ | .param _ => false

def Ty.anyExtList : List (Ty T) → Bool
  | [] => false
  | t :: ts => t.anyExt || Ty.anyExtList ts

end

mutual

/-- `e` names a type for which `onTy` holds, or runs an operation for which
`onOp` holds. -/
def Expr.mentions : Expr T E → Bool
  | .const _ => false
  | .ext op args => onOp op || Expr.mentionsList args
  | .call _ args | .tuple args => Expr.mentionsList args
  | .list elems t => Expr.mentionsList elems || t.anyExt onTy
  | .struct fields _ args => Expr.mentionsFields fields || Ty.anyExtList onTy args
  | .structUpdate base fields => base.mentions || Expr.mentionsFields fields
  | .field a _ _ | .propNot a | .not a | .neg a | .isNone a | .isSome a
  | .decide a | .push _ a | .update _ _ a | .inject _ _ a | .proj a _ _ => a.mentions
  | .ite a b c => a.mentions || b.mentions || c.mentions
  | .matchNull _ a b _ | .letIn _ a b | .coalesce a b _ | .intOp _ a b | .order _ a b | .division _ a b
  | .eq a b | .ne a b | .propAnd a b | .propOr a b | .and a b | .or a b => a.mentions || b.mentions
  | .ascribe e t => e.mentions || t.anyExt onTy
  | .listMethod _ items ⟨params, body⟩ _ =>
    items.mentions || params.any (fun p => p.2.2.anyExt onTy) || body.mentions
  | .listFold items init ⟨params, body⟩ info =>
    items.mentions || init.mentions || params.any (fun p => p.2.2.anyExt onTy) ||
      body.mentions || info.result.anyExt onTy
  | .int _ | .none | .bool _ | .string _ | .var _ | .enumCase .. | .tagValue _ => false

def Expr.mentionsList : List (Expr T E) → Bool
  | [] => false
  | e :: es => e.mentions || Expr.mentionsList es

def Expr.mentionsFields : List (String × Expr T E) → Bool
  | [] => false
  | (_, e) :: fs => e.mentions || Expr.mentionsFields fs

end

def Body.mentions : Body T E → Bool
  | .handle a _ b => a.mentions || b.mentions
  | .value e | .exit e _ | .throw e => e.mentions onTy onOp
  | .state _ | .yield .. | .done .. => false
  | .let _ e rest | .letTuple _ e rest => e.mentions onTy onOp || rest.mentions
  | .letArray _ t elems rest => t.anyExt onTy || Expr.mentionsList onTy onOp elems || rest.mentions
  | .ite c a b => c.mentions onTy onOp || a.mentions || b.mentions
  | .matchNull _ _ a b | .letState _ a b | .matchTag _ _ _ _ _ a b => a.mentions || b.mentions
  | .fold _ _ body items rest info =>
    body.mentions || items.mentions onTy onOp || rest.mentions ||
      info.stateTypes.any (·.anyExt onTy) || info.elem.anyExt onTy
  | .bind _ _ args rest | .bindLift _ _ args _ rest | .letBorrow _ _ _ _ _ args rest => Expr.mentionsList onTy onOp args || rest.mentions
  | .letCall _ _ _ _ ps rt _ body args rest =>
    ps.any (·.2.anyExt onTy) || rt.anyExt onTy || body.mentions || Expr.mentionsList onTy onOp args ||
      rest.mentions
  | .letLifted _ _ rest => rest.mentions

/-- The output of `d` names a type for which `onTy` holds, or runs an
operation for which `onOp` holds. A language imports the model that defines
them then. -/
def Decl.mentions : Decl T E → Bool
  | .const _ type value => type.anyExt onTy || value.mentions onTy onOp
  | .struct _ _ fields | .tagged _ _ fields => fields.any (·.2.anyExt onTy)
  | .alias _ _ type => type.anyExt onTy
  | .enum .. => false
  | .errors _ members => members.any fun (_, fields) => fields.any (·.2.anyExt onTy)
  | .lift source target _ => source.anyExt onTy || target.anyExt onTy
  | .function _ params ret body =>
    params.any (·.2.anyExt onTy) || ret.anyExt onTy || body.mentions onTy onOp

end

/-- The output of `d` names the string type, or holds a string literal. A
language whose strings are not Lean's `String` imports its model then. -/
def Decl.usesString (opUses : E → Bool) : Decl T E → Bool
  | .const _ type value => type.usesString || value.usesString opUses
  | .struct _ _ fields => fields.any (·.2.usesString)
  | .alias _ _ type => type.usesString
  | .enum .. => false
  | .tagged _ _ members => members.any (·.2.usesString)
  | .errors _ members => members.any fun (_, fields) => fields.any (·.2.usesString)
  | .lift .. => false
  | .function _ params ret body =>
    params.any (·.2.usesString) || ret.usesString || Body.usesString opUses body

/-! ### Printing -/

/-- Another file of the program, as the output of a file that imports from it
writes its declarations. -/
structure ImportedFile where
  /-- The namespace of its translation. -/
  ns : String
  /-- Its declarations are generic over the type parameter. -/
  generic : Bool
  /-- The name under which its declarations bind the type parameter. -/
  typeParam : String

/-- The names that the printer needs from the file. -/
structure Names where
  /-- Lean names the output uses that the source also declares. The output
  writes them in full from the root, so a source name never hides them. -/
  clashes : List String := []
  /-- The type parameter that a language may make every declaration generic
  over, such as the number type of TypeScript: `N`, or a fresh name when the
  source uses `N`. -/
  typeParam : String := "N"
  /-- Every declaration of the file is generic over the type parameter. -/
  generic : Bool := false
  /-- The namespace of the translation, with a final dot, before the names of
  its structures and functions. The translation itself writes them inside
  that namespace, so it leaves this empty; a certificate, outside it, sets it. -/
  namespacePrefix : String := ""
  /-- The file of the translation. The output writes a declaration of another
  file with the namespace of that file's translation. -/
  file : String := ""
  /-- The files that the file imports from, by path. -/
  imported : List (String × ImportedFile) := []
  /-- Each `match` names the equation of its value `_h'`, as in
  `match _h' : x with`. The proof that a recursive function ends needs it, to
  know that a narrowed value is a part of the value it came from. No source
  name has a `'`, so `_h'` hides none, and Lean does not warn that the body
  leaves it unused, because it starts with `_`. -/
  matchHyp : Bool := false

/-- What the output writes after `match` and before the value. -/
def Names.matchBinder (names : Names) : String := if names.matchHyp then "_h' : " else ""

/-- Names that Lean declares in the namespace of a structure, so that neither a
field nor a method of a structure can have one. Quotes do not help: `«mk»` is
the same name. -/
def structureNames : List String :=
  ["mk", "rec", "recOn", "casesOn", "noConfusion", "noConfusionType", "ctorIdx",
    "_sizeOf_1", "_sizeOf_inst"]

/-- A source identifier, in quotes when Lean would not read it as a name: a
keyword, or a name with `$`, which TypeScript allows. -/
def identName (name : String) : String :=
  if leanReserved.contains name || leanImported.contains name || name.contains '$' then s!"«{name}»"
  else name

/-- How the output writes the declaration `r`, and the name under which it
binds the type parameter when it is generic over it. -/
def Names.ref (names : Names) (r : DeclRef) : String × Option String :=
  if r.file == names.file then
    (names.namespacePrefix ++ identName r.name, if names.generic then some names.typeParam else none)
  else match names.imported.lookup r.file with
    -- From the root, so that a local name or the current namespace cannot
    -- capture it.
    | some i => ("_root_." ++ i.ns ++ "." ++ r.name, if i.generic then some i.typeParam else none)
    | none => (r.name, none)

/-- The Lean names that the shared part of the output uses, with their full
names from the root. -/
def leanNames : List (String × String) :=
  [("decide", "Decidable.decide"), ("List", "List"), ("Option", "Option"),
   ("JSNullish", "tolean.TypeScript.JSNullish"),
   ("some", "Option.some"), ("none", "Option.none"), ("Int", "Int"), ("Nat", "Nat"), ("Bool", "Bool"),
   ("String", "String"), ("DecidableEq", "DecidableEq"), ("Repr", "Repr"), ("Except", "Except"),
   ("pure", "Pure.pure"), ("Unit", "Unit")]

/-- Write the Lean name `name` (or `name.rest`), from the root when the source
declares the same name, or when `clashes` lists all of `name`. `table` gives
the full names. -/
def leanNameIn (table : List (String × String)) (names : Names) (name : String) : String :=
  let (head, rest) := match name.splitOn "." with
    | h :: t => (h, String.join (t.map ("." ++ ·)))
    | [] => (name, "")
  if names.clashes.contains head || names.clashes.contains name then s!"_root_.{(table.lookup head).getD head}{rest}"
  else name

/-- Write a Lean name of the shared part of the output. -/
def leanName (names : Names) (name : String) : String := leanNameIn leanNames names name


/-- Lean code as an argument: parenthesized unless it is one atom. A prefix
`!` or `¬` takes the rest of the line in Lean, so code that starts with one is
not an atom even without a space: `f !(a) b` reads as `f !((a) b)`. -/
def argument (code : String) : String :=
  if code.contains ' ' || code.startsWith "!" || code.startsWith "¬" then s!"({code})" else code

def wrapped (constructor argument : String) : String :=
  constructor ++ " " ++
    (if argument.contains ' ' && !argument.startsWith "(" then s!"({argument})" else argument)


/-- `code`, or `pure code` in the `Except` monad. -/
def inMonad (names : Names) (monadic : Bool) (code : String) : String :=
  if monadic then wrapped (leanName names "pure") code else code

def tuple (names : List String) : String :=
  let names := names.map identName
  match names with
  | [name] => name
  | _ => "(" ++ ", ".intercalate names ++ ")"

def indentBy (by_ : String) (lines : List String) : List String := lines.map (by_ ++ ·)

def indent (lines : List String) : List String := indentBy "  " lines

/-- A constructor of an inductive type as the output names it: always in
`«»`. Lean reads some words as keywords or modifiers, such as `open` or
`unsafe`, and no list of them stays complete across Lean versions. The
quotes change only how the name is written, so a claim can still name the
constructor `T.closed`. -/
def memberName (member : String) : String := s!"«{member}»"

/-- How a language prints the types it adds. -/
class PrintTy (T : Type) where
  /-- The type `t`. -/
  print : Names → T → String
  /-- The printed type names the type parameter. -/
  namesParam : Names → T → Bool
  /-- A proof-only parameter is printed as Unit. Its argument is erased
  only at a lifted call, whose evaluator still checks the original value. -/
  erased : T → Bool := fun _ => false
  /-- What a function that is generic over the type parameter binds after its
  name, such as ` {N : Type} [JSNumber N]`. -/
  binders : Names → String
  /-- The string type. A language whose strings are not Lean's `String`
  writes its own, as TypeScript writes `JSString`. -/
  string : Names → String := fun names => leanName names "String"
  /-- The string literal `s`, written as a value of the string type. It may
  be an application, such as `JSString.ofString "a"`, so the printer puts it
  in parentheses where it is an argument. -/
  stringLit : Names → String → String := fun _ s => Sexp.quote s
  /-- The position `index`, a `Nat`, as a value of the type that the
  language gives the index of an array, such as `JSNumber.ofSafeInt` of it. -/
  indexValue : Names → String → String := fun names i => s!"({leanName names "Int.ofNat"} {i})"
  /-- A sort of the list `xs` by the comparator `fn`, a function of two
  elements, both as printed code. By default the comparator gives whether
  the first may come before the second, as `List.mergeSort` reads it. A
  language whose comparator gives a sign prints its own sort, as TypeScript
  prints `JSNumber.sortWith`. -/
  sortCall : Names → String → String → String := fun names fn xs =>
    s!"({leanName names "List.mergeSort"} {xs} {fn})"
  /-- The name of the type of a map that keeps its entries in insertion
  order, which takes the key type and the value type, such as `JSMap`. -/
  map : Names → String
  /-- The name of the type of a set that keeps its elements in insertion
  order, which takes the element type, such as `JSSet`. -/
  set : Names → String
  /-- A language may represent an object with a runtime container rather
  than a generated Lean structure. The fields are already printed terms. -/
  structLiteral : Names → DeclRef → String → List (String × String) → Option String :=
    fun _ _ _ _ => none
  /-- The update of the struct `base` with the printed fields `sets`, both
  printed terms; `base` is already an argument. -/
  structUpdate : String → String → String := fun base sets => s!"\{ {base} with {sets} }"

/-- How a language prints the operations it adds, given its arguments as
printed code. -/
class PrintOp (E : Type) where
  print : Names → E → List String → String

mutual

def Ty.print [PrintTy T] (names : Names) : Ty T → String
  | .int => leanName names "Int"
  | .bool => leanName names "Bool"
  | .string => PrintTy.string (T := T) names
  | .optional (.option t) => wrapped (leanName names "JSNullish") (t.print names)
  | .option t | .optional t => wrapped (leanName names "Option") (t.print names)
  | .list t => wrapped (leanName names "List") (t.print names)
  | .struct ref =>
    match names.ref ref with
    | (name, some _) => s!"({name} {names.typeParam})"
    | (name, Option.none) => name
  | .enum ref => (names.ref ref).1
  | .tagged ref =>
    match names.ref ref with
    | (name, some _) => s!"({name} {names.typeParam})"
    | (name, Option.none) => name
  | .tag _ => PrintTy.string (T := T) names
  | .tuple ts => "(" ++ " × ".intercalate (Ty.printList names ts) ++ ")"
  | .param name => identName name
  | .app ref args =>
    let (name, generic) := names.ref ref
    let number := if generic.isSome then s!" {names.typeParam}" else ""
    -- Each argument is one term: `List Int` needs its parentheses.
    let grouped := (Ty.printList names args).map fun a =>
      if a.contains ' ' && !a.startsWith "(" then s!"({a})" else a
    s!"({name}{number} {" ".intercalate grouped})"
  | .map k v =>
    let group (a : String) : String := if a.contains ' ' && !a.startsWith "(" then s!"({a})" else a
    s!"({PrintTy.map (T := T) names} {group (k.print names)} {group (v.print names)})"
  | .set t => wrapped (PrintTy.set (T := T) names) (t.print names)
  | .except e v =>
    let group (a : String) := if a.contains ' ' && !a.startsWith "(" then s!"({a})" else a
    s!"({leanName names "Except"} {group (e.print names)} {group (v.print names)})"
  | .fn ps r =>
    let group (a : String) := if a.contains ' ' && !a.startsWith "(" then s!"({a})" else a
    let domain := if ps.isEmpty then [leanName names "Unit"] else (Ty.printList names ps).map group
    "(" ++ " → ".intercalate (domain ++ [group (r.print names)]) ++ ")"
  | .ext t => PrintTy.print names t

def Ty.printList [PrintTy T] (names : Names) : List (Ty T) → List String
  | [] => []
  | t :: ts => t.print names :: Ty.printList names ts

end

mutual

/-- The printed type names the type parameter, so a declaration of it must
bind it. -/
def Ty.namesParam [PrintTy T] (names : Names) : Ty T → Bool
  | .struct ref | .tagged ref => (names.ref ref).2.isSome
  | .option t | .optional t | .list t => t.namesParam names
  | .tuple ts => Ty.namesParamList names ts
  | .app ref args => (names.ref ref).2.isSome || Ty.namesParamList names args
  | .map k v => k.namesParam names || v.namesParam names
  | .set t => t.namesParam names
  | .except e v => e.namesParam names || v.namesParam names
  | .fn ps r => Ty.namesParamList names ps || r.namesParam names
  | .ext t => PrintTy.namesParam names t
  | _ => false

def Ty.namesParamList [PrintTy T] (names : Names) : List (Ty T) → Bool
  | [] => false
  | t :: ts => t.namesParam names || Ty.namesParamList names ts

end

mutual

/-- The type parameters of a generic function that `t` names, in order. -/
def Ty.typeVars : Ty T → List String
  | .param name => [name]
  | .option t | .optional t | .list t => t.typeVars
  | .tuple ts | .app _ ts => Ty.typeVarsList ts
  | .map k v => k.typeVars ++ v.typeVars
  | .set t => t.typeVars
  | .except e v => e.typeVars ++ v.typeVars
  | .fn ps r => Ty.typeVarsList ps ++ r.typeVars
  | _ => []

def Ty.typeVarsList : List (Ty T) → List String
  | [] => []
  | t :: ts => t.typeVars ++ Ty.typeVarsList ts

end

/-- How the output reads the element `index` of a tuple of `size` elements,
which Lean nests to the right: `.1`, `.2.1`, …, and `.2.2` for the last of
three. -/
def projPath (index size : Nat) : String :=
  String.join (List.replicate index ".2") ++ (if index + 1 < size then ".1" else "")

def IntOp.symbol : IntOp → String
  | .add => "+" | .sub => "-" | .mul => "*"

def Order.symbol : Order → String
  | .lt => "<" | .le => "≤" | .gt => ">" | .ge => "≥"

def Division.name : Division → String
  | .tdiv => "tdiv" | .tmod => "tmod"

/-! The values that the shared operations on `Int` compute. -/

def IntOp.apply : IntOp → Int → Int → Int
  | .add => (· + ·) | .sub => (· - ·) | .mul => (· * ·)

def Order.apply : Order → Int → Int → Bool
  | .lt, a, b => decide (a < b)
  | .le, a, b => decide (a ≤ b)
  | .gt, a, b => decide (a > b)
  | .ge, a, b => decide (a ≥ b)

def Division.apply : Division → Int → Int → Int
  | .tdiv => Int.tdiv | .tmod => Int.tmod

/-- The body tests the tag of the local `name` somewhere. -/
def Body.testsTag (name : String) : Body T E → Bool
  | .handle a _ b => a.testsTag name || b.testsTag name
  | .matchTag n _ _ _ _ a b => n == name || a.testsTag name || b.testsTag name
  | .let _ _ rest | .letArray _ _ _ rest | .letTuple _ _ rest => rest.testsTag name
  | .ite _ a b | .matchNull _ _ a b | .letState _ a b => a.testsTag name || b.testsTag name
  | .fold _ _ body _ rest _ => body.testsTag name || rest.testsTag name
  | .bind _ _ _ rest | .bindLift _ _ _ _ rest | .letCall _ _ _ _ _ _ _ _ _ rest | .letLifted _ _ rest
  | .letBorrow _ _ _ _ _ _ rest => rest.testsTag name
  | .value _ | .state _ | .yield .. | .done .. | .exit .. | .throw _ => false

/-! ### Recursion

A function of the output that calls itself must end, or Lean refuses it.
Tolean accepts a call of the function in its own body only on a part of one
of its parameters: a field of it, a value that a `match` narrows it to, an
element of a list in it, or a part of one of these. Each step makes the
value smaller by `sizeOf`, so `termination_by` the parameter holds, and the
tactic `tolean_decreasing` proves each call. These functions find that
parameter. -/

/-- How many steps below a parameter `p` an expression is, when `depths`
gives that number for each name that holds `p` or a part of it: `0` for `p`
itself, and `none` for a value that is not a part of `p`. Each step down
makes `sizeOf` smaller by one at least. A value that Lean wraps in `some` is
one step up, so a wrap of `p` itself is at `-1`. -/
def Expr.partOf (depths : List (String × Int)) : Expr T E → Option Int
  | .var x => depths.lookup x
  | .field e _ _ | .proj e _ _ => (e.partOf depths).map (· + 1)
  -- `(n : Option T)` may wrap a narrowed `n` in `some` again, which is one
  -- step up. The analysis does not know the type of `n`, so it counts the
  -- step even where `n` is an `Option` already, which only refuses more.
  | .ascribe e ty => (e.partOf depths).map fun d => if ty matches .option _ | .optional _ then d - 1 else d
  | _ => Option.none

/-- The depths after `x` is bound to a value at depth `d` below `p`. -/
def bindPart (depths : List (String × Int)) (x : String) (d : Option Int) : List (String × Int) :=
  let depths := depths.filter (·.1 != x)
  match d with
  | some d => (x, d) :: depths
  | Option.none => depths

/-- The depths after a `match` narrows `x`, which is one step down. -/
def narrowPart (depths : List (String × Int)) (x : String) : List (String × Int) :=
  match depths.lookup x with
  | some d => bindPart depths x (some (d + 1))
  | Option.none => depths

/-- An argument without its ascription to an `Option` type, such as the
`(v : Option T)` that the translator writes for an optional parameter of a
generic function. A parameter of an `Option` type already needs a part two
steps below it, for the `some` that Lean may add, and the ascription adds
that `some` in its place, not as well. -/
def Expr.unascribed : Expr T E → Expr T E
  | .ascribe e ty => if ty matches .option _ | .optional _ then e else .ascribe e ty
  | e => e

mutual

/-- Each call of `self` in the expression passes as its argument `i` a part
of `p` at least `need` steps below it. -/
def Expr.callsShrink (self : DeclRef) (i : Nat) (need : Int) (depths : List (String × Int)) : Expr T E → Bool
  | .const _ => true
  | .call r args =>
    (r != self || (args[i]?.bind fun a => a.unascribed.partOf depths).any (need ≤ ·)) &&
      Expr.callsShrinkList self i need depths args
  | .listMethod method items ⟨params, body⟩ _ =>
    let elemPart := (items.partOf depths).map (· + 1)
    let inner := params.foldl (fun inner (position, name, _) =>
      bindPart inner name (if position == 0 || (method matches .sortWith _) then elemPart else Option.none)) depths
    items.callsShrink self i need depths && body.callsShrink self i need inner
  -- The accumulator is not a part of `p`, and the element is one step below
  -- `items`, as in a `listMethod`.
  | .listFold items init ⟨params, body⟩ _ =>
    items.callsShrink self i need depths && init.callsShrink self i need depths &&
      body.callsShrink self i need
        (params.foldl (fun inner (position, name, _) =>
          bindPart inner name (if position == 1 then (items.partOf depths).map (· + 1) else Option.none)) depths)
  | .matchNull name whenNull whenValue _ =>
    whenNull.callsShrink self i need depths && whenValue.callsShrink self i need (narrowPart depths name)
  | .letIn name value body =>
    value.callsShrink self i need depths &&
      body.callsShrink self i need (bindPart depths name (value.partOf depths))
  | .field e _ _ | .propNot e | .not e | .neg e | .isNone e | .isSome e | .inject _ _ e
  | .decide e | .push _ e | .update _ _ e | .ascribe e _ | .proj e _ _ => e.callsShrink self i need depths
  | .ite a b c => a.callsShrink self i need depths && b.callsShrink self i need depths &&
      c.callsShrink self i need depths
  | .coalesce a b _ | .intOp _ a b | .order _ a b | .division _ a b | .eq a b | .ne a b
  | .propAnd a b | .propOr a b | .and a b | .or a b =>
    a.callsShrink self i need depths && b.callsShrink self i need depths
  | .list es _ | .tuple es | .ext _ es => Expr.callsShrinkList self i need depths es
  | .struct fields _ _ => Expr.callsShrinkFields self i need depths fields
  | .structUpdate base fields =>
    base.callsShrink self i need depths && Expr.callsShrinkFields self i need depths fields
  | .int _ | .none | .bool _ | .string _ | .var _ | .enumCase .. | .tagValue _ => true

def Expr.callsShrinkList (self : DeclRef) (i : Nat) (need : Int) (depths : List (String × Int)) :
    List (Expr T E) → Bool
  | [] => true
  | e :: es => e.callsShrink self i need depths && Expr.callsShrinkList self i need depths es

def Expr.callsShrinkFields (self : DeclRef) (i : Nat) (need : Int) (depths : List (String × Int)) :
    List (String × Expr T E) → Bool
  | [] => true
  | (_, e) :: fs => e.callsShrink self i need depths && Expr.callsShrinkFields self i need depths fs

end

/-- The depths after `names` get new values that are not parts of `p`. -/
def forgetParts (depths : List (String × Int)) (names : List String) : List (String × Int) :=
  depths.filter (!names.contains ·.1)

/-- Each call of `self` in the body passes as its argument `i` a part of `p`
at least `need` steps below it. -/
def Body.callsShrink (self : DeclRef) (i : Nat) (need : Int) (depths : List (String × Int)) : Body T E → Bool
  | .handle a _ b => a.callsShrink self i need depths && b.callsShrink self i need depths
  | .value e | .exit e _ => e.callsShrink self i need depths
  | .state _ | .yield .. | .done .. => true
  | .let name e rest =>
    e.callsShrink self i need depths && rest.callsShrink self i need (bindPart depths name (e.partOf depths))
  | .letArray name _ elems rest =>
    Expr.callsShrinkList self i need depths elems &&
      rest.callsShrink self i need (bindPart depths name Option.none)
  | .ite c a b => c.callsShrink self i need depths && a.callsShrink self i need depths &&
      b.callsShrink self i need depths
  | .matchNull name _ whenNull whenValue =>
    whenNull.callsShrink self i need depths && whenValue.callsShrink self i need (narrowPart depths name)
  | .matchTag name _ _ _ other whenTag whenOther =>
    whenTag.callsShrink self i need (narrowPart depths name) &&
      whenOther.callsShrink self i need (if other.isSome then narrowPart depths name else depths)
  | .letState names branch rest =>
    branch.callsShrink self i need depths && rest.callsShrink self i need (forgetParts depths names)
  | .letTuple names e rest =>
    e.callsShrink self i need depths && rest.callsShrink self i need (forgetParts depths names)
  | .fold names element body items rest _ =>
    let outer := forgetParts depths names
    items.callsShrink self i need depths &&
      body.callsShrink self i need (bindPart outer element ((items.partOf depths).map (· + 1))) &&
      rest.callsShrink self i need outer
  | .throw e => e.callsShrink self i need depths
  -- The value of a call is not a part of `p`.
  | .bind name r args rest | .bindLift name r args _ rest =>
    (Expr.call r args).callsShrink self i need depths &&
      rest.callsShrink self i need (bindPart depths name Option.none)
  | .letBorrow _ result names r _ args rest =>
    (Expr.call r args).callsShrink self i need depths &&
      rest.callsShrink self i need (forgetParts depths (result.toList ++ names))
  -- A lifted function never calls the function around it.
  | .letCall names _ _ _ _ _ _ _ args rest =>
    Expr.callsShrinkList self i need depths args && rest.callsShrink self i need (forgetParts depths names)
  | .letLifted name _ rest => rest.callsShrink self i need (bindPart depths name Option.none)

mutual

/-- The expression calls `self`. -/
def Expr.calls (self : DeclRef) : Expr T E → Bool
  | .const _ => false
  | .call r args => r == self || Expr.callsList self args
  | .listMethod _ items ⟨_, body⟩ _ => items.calls self || body.calls self
  | .listFold items init ⟨_, body⟩ _ => items.calls self || init.calls self || body.calls self
  | .matchNull _ a b _ | .letIn _ a b | .coalesce a b _ | .intOp _ a b | .order _ a b | .division _ a b | .eq a b
  | .ne a b | .propAnd a b | .propOr a b | .and a b | .or a b => a.calls self || b.calls self
  | .field e _ _ | .propNot e | .not e | .neg e | .isNone e | .isSome e | .inject _ _ e
  | .decide e | .push _ e | .update _ _ e | .ascribe e _ | .proj e _ _ => e.calls self
  | .ite a b c => a.calls self || b.calls self || c.calls self
  | .list es _ | .tuple es | .ext _ es => Expr.callsList self es
  | .struct fields _ _ => Expr.callsFields self fields
  | .structUpdate base fields => base.calls self || Expr.callsFields self fields
  | .int _ | .none | .bool _ | .string _ | .var _ | .enumCase .. | .tagValue _ => false

def Expr.callsList (self : DeclRef) : List (Expr T E) → Bool
  | [] => false
  | e :: es => e.calls self || Expr.callsList self es

def Expr.callsFields (self : DeclRef) : List (String × Expr T E) → Bool
  | [] => false
  | (_, e) :: fs => e.calls self || Expr.callsFields self fs

end

/-- The body calls `self`. -/
def Body.calls (self : DeclRef) : Body T E → Bool
  | .handle a _ b => a.calls self || b.calls self
  | .value e | .exit e _ => e.calls self
  | .state _ | .yield .. | .done .. => false
  | .let _ e rest | .letTuple _ e rest => e.calls self || rest.calls self
  | .letArray _ _ elems rest => Expr.callsList self elems || rest.calls self
  | .ite c a b => c.calls self || a.calls self || b.calls self
  | .matchNull _ _ a b | .matchTag _ _ _ _ _ a b | .letState _ a b => a.calls self || b.calls self
  | .fold _ _ body items rest _ => body.calls self || items.calls self || rest.calls self
  | .throw e => e.calls self
  | .bind _ r args rest | .bindLift _ r args _ rest | .letBorrow _ _ _ r _ args rest => r == self || Expr.callsList self args || rest.calls self
  | .letCall _ _ _ _ _ _ _ _ args rest => Expr.callsList self args || rest.calls self
  | .letLifted _ _ rest => rest.calls self

/-- The parameter that each call of `self` in `body` makes smaller, the first
one when there are several. `none` when the body does not call `self`, or
when no parameter gets smaller in every call. A parameter of an `Option` type
needs a part two steps below it. Where such a parameter expects a value that
a `match` narrowed, Lean wraps the value in `some` again, which is one step
up, so a part one step below would be the parameter itself. -/
def Body.decreasingParam? (self : DeclRef) (params : List (String × Ty T)) (body : Body T E) :
    Option String :=
  if body.calls self then
    (params.zipIdx.find? fun ((p, ty), i) =>
      body.callsShrink self i (if ty matches .option _ | .optional _ then 2 else 1) [(p, 0)]).map (·.1.1)
  else Option.none

/-- The declaration is a function of the file `file` that calls itself, each
time on a part of one parameter. The output then proves that it ends with
`tolean.TypeScript.Decreasing`. -/
def Decl.recursive (file : String) : Decl T E → Bool
  | .function name params _ body => (body.decreasingParam? ⟨file, name⟩ params).isSome
  | _ => false

section
variable [PrintTy T] [PrintOp E]

/-- The type of a loop's state, such as `Int × Bool`, or `Unit` for a loop that changes no
local. -/
def foldState (names : Names) (info : LoopInfo T) : String :=
  if info.stateTypes.isEmpty then leanName names "Unit"
  else " × ".intercalate (info.stateTypes.map (·.print names))

/-- The state of one step of a loop: the tuple of `names`, after `slot`, the
value to return, in a loop that a `return` can end. -/
def stepTuple (slot : Option String) (names : List String) : String :=
  match slot with
  | some s => if names.isEmpty then s else s!"({s}, {", ".intercalate (names.map identName)})"
  | Option.none => tuple names

/-- The binders of the function that `List.foldl` runs for a loop, with their
types: `((x, y) : Int × Bool) (e : T)`. Lean elaborates the body before it
knows the types, so in `{ f := e }` with a field of type `Option N` it would
take `e` to be an `Option N`, not an `N` to wrap. `forIn` passes the element
first, so a loop that a `break` can end has the binders the other way round. -/
def foldBinders (names : Names) (state : List String) (element : String) (info : LoopInfo T) :
    String :=
  let stateBinder := match info.returns with
    | some r =>
      let slotTy := (Ty.option r).print names
      if state.isEmpty then s!"(_ : {slotTy})"
      else s!"({stepTuple (some "_") state} : {slotTy} × {foldState names info})"
    | Option.none => s!"({tuple state} : {foldState names info})"
  let elementBinder := s!"({identName element} : {info.elem.print names})"
  if info.breaks then s!"{elementBinder} {stateBinder}" else s!"{stateBinder} {elementBinder}"

mutual

def Expr.print (names : Names) : Expr T E → String
  | .const ref =>
    let (name, generic) := names.ref ref
    match generic with
    | some binder => s!"({name} ({binder} := {names.typeParam}))"
    | Option.none => name
  | .int n => s!"({n} : {leanName names "Int"})"
  | .none => leanName names "none"
  | .ascribe e t => s!"({e.print names} : {t.print names})"
  | .listMethod method items callback _ => Id.run do
    let some (param, elem) := callback.param? 0 | return "<invalid callback: missing argument 0>"
    let body := callback.body
    let param := identName param
    let fn := s!"(fun ({param} : {elem.print names}) => {body.print names})"
    let xs := argument (items.print names)
    return match method with
    | .map => s!"({leanName names "List.map"} {fn} {xs})"
    | .filter => s!"({leanName names "List.filter"} {fn} {xs})"
    | .any => s!"({leanName names "List.any"} {xs} {fn})"
    | .all => s!"({leanName names "List.all"} {xs} {fn})"
    | .find => s!"({leanName names "List.find?"} {fn} {xs})"
    | .mapIdx index =>
      -- The function takes the position as a `Nat` and binds it again under
      -- the same name, as a value of the type the language gives an index.
      let index := identName index
      let value := PrintTy.indexValue (T := T) names index
      let fn := s!"(fun ({index} : {leanName names "Nat"}) ({param} : {elem.print names}) => " ++
        s!"let {index} := {value}; {body.print names})"
      s!"({leanName names "List.mapIdx"} {fn} {xs})"
    | .findIndex =>
      -- The position of the first element that passes, or `-1`.
      let ofNat := leanName names "Int.ofNat"
      PrintTy.indexValue (T := T) names
        s!"((({leanName names "List.findIdx?"} {fn} {xs}).map {ofNat}).getD (-1))"
    | .findLast => s!"({leanName names "List.find?"} {fn} ({leanName names "List.reverse"} {xs}))"
    | .sortWith other =>
      let elemTy := elem.print names
      PrintTy.sortCall (T := T) names
        s!"(fun ({param} : {elemTy}) ({identName other} : {elemTy}) => {body.print names})" xs
  | .listFold items init callback _ => Id.run do
    let some (acc, accType) := callback.param? 0 | return "<invalid callback: missing accumulator>"
    let some (param, elem) := callback.param? 1 | return "<invalid callback: missing element>"
    let body := callback.body
    let fn := s!"(fun ({identName acc} : {accType.print names}) ({identName param} : {elem.print names}) => {body.print names})"
    return s!"({leanName names "List.foldl"} {fn} {argument (init.print names)} {argument (items.print names)})"
  | .structUpdate base fields =>
    if fields.isEmpty then base.print names
    else
      let sets := ", ".intercalate (Expr.printFields names fields)
      PrintTy.structUpdate (T := T) (argument (base.print names)) sets
  | .bool b => if b then "true" else "false"
  | .string s => PrintTy.stringLit (T := T) names s
  | .var name => identName name
  | .enumCase ref member => s!"{(names.ref ref).1}.{memberName member}"
  | .tagValue value => PrintTy.stringLit (T := T) names value
  | .inject ref tag e =>
    -- The constructor gets the type parameter by name, as a call does. A
    -- value such as `(1 : Int)` does not mention the parameter, so Lean
    -- could not infer it.
    let head := match names.ref ref with
      | (name, some binder) => s!"{name}.{memberName tag} ({binder} := {names.typeParam})"
      | (name, Option.none) => s!"{name}.{memberName tag}"
    s!"({head} {argument (e.print names)})"
  | .field obj wrap name =>
    let o := obj.print names
    s!"{if wrap then s!"({o})" else o}.{identName name}"
  | .propNot p => s!"¬({p.print names})"
  | .not b => s!"!({b.print names})"
  | .neg a => s!"(-{a.print names})"
  | .ite c a b => s!"(if {c.print names} then {a.print names} else {b.print names})"
  | .call ref args =>
    -- The function binds the type parameter under its own name, `N` or a
    -- fresh one.
    let head := match names.ref ref with
      | (name, some binder) => [name, s!"({binder} := {names.typeParam})"]
      | (name, Option.none) => [name]
    "(" ++ " ".intercalate (head ++ (Expr.printList names args).map argument) ++ ")"
  | .list elems elem =>
    s!"([{", ".intercalate (Expr.printList names elems)}] : {(Ty.list elem).print names})"
  | .struct fields ref args =>
    let type : Ty T := if args.isEmpty then .struct ref else .app ref args
    match PrintTy.structLiteral (T := T) names ref (type.print names)
        (Expr.printFieldPairs names fields) with
    | some literal => literal
    | Option.none =>
      "({ " ++ ", ".intercalate (Expr.printFields names fields) ++ " } : " ++ type.print names ++ ")"
  | .isNone a => s!"{argument (a.print names)}.isNone"
  | .isSome a => s!"{argument (a.print names)}.isSome"
  | .matchNull name whenNull whenValue kind =>
    let name := identName name
    let none_ := leanName names "none"
    let some_ := leanName names "some"
    let nullish := leanName names "JSNullish"
    let scrutinee := names.matchBinder ++ name
    let noneBinding := s!"(let {name} := {leanName names "Option"}.join {name}; {whenValue.print names})"
    let someBinding := s!"(let {name} := {some_} {name}; {whenValue.print names})"
    match kind with
    | .nullable | .optional =>
      s!"(match {scrutinee} with | {none_} => {whenNull.print names} | {some_} {name} => {whenValue.print names})"
    | .nullish =>
      s!"(match {scrutinee} with | {nullish}.undefined => {whenNull.print names} | " ++
        s!"{nullish}.null => {whenNull.print names} | {nullish}.value {name} => {whenValue.print names})"
    | .strictNull =>
      -- Expression null arms retain the original environment and representation.
      s!"(match {scrutinee} with | {nullish}.undefined => {noneBinding} | " ++
        s!"{nullish}.null => {whenNull.print names} | {nullish}.value {name} => {someBinding})"
    | .strictUndefined =>
      s!"(match {scrutinee} with | {nullish}.undefined => {whenNull.print names} | " ++
        s!"{nullish}.null => {noneBinding} | {nullish}.value {name} => {someBinding})"
  | .coalesce a b nullable =>
    let fn := leanName names (if nullable then "Option.or" else "Option.getD")
    let receiver := match a with
      | .ascribe _ (.optional (.option _)) => s!"{argument (a.print names)}.join"
      | _ => a.print names
    s!"({fn} {argument receiver} {argument (b.print names)})"
  | .intOp op a b => s!"({a.print names} {op.symbol} {b.print names})"
  | .order op a b => s!"{a.print names} {op.symbol} {b.print names}"
  | .division op a b =>
    s!"({leanName names s!"Int.{op.name}"} {argument (a.print names)} {argument (b.print names)})"
  | .eq a b => s!"{a.print names} = {b.print names}"
  | .ne a b => s!"{a.print names} ≠ {b.print names}"
  | .propAnd p q => s!"({p.print names}) ∧ ({q.print names})"
  | .propOr p q => s!"({p.print names}) ∨ ({q.print names})"
  | .and a b => s!"({a.print names} && {b.print names})"
  | .or a b => s!"({a.print names} || {b.print names})"
  | .decide p => s!"{leanName names "decide"} ({p.print names})"
  | .push name a => s!"{identName name} ++ [{a.print names}]"
  | .update op name a => s!"{identName name} {op.symbol} {a.print names}"
  | .ext op args => PrintOp.print names op (Expr.printList names args)
  | .tuple es => "(" ++ ", ".intercalate (Expr.printList names es) ++ ")"
  | .proj e index size => argument (e.print names) ++ projPath index size
  | .letIn name value body =>
    s!"(let {identName name} := {value.print names}; {body.print names})"

def Expr.printList (names : Names) : List (Expr T E) → List String
  | [] => []
  | e :: es => e.print names :: Expr.printList names es

def Expr.printFieldPairs (names : Names) : List (String × Expr T E) → List (String × String)
  | [] => []
  | (key, value) :: rest => (key, value.print names) :: Expr.printFieldPairs names rest

def Expr.printFields (names : Names) : List (String × Expr T E) → List String
  | [] => []
  | (key, e) :: fs =>
    match e with
    -- The structure has no tag field.
    | .tagValue _ => Expr.printFields names fs
    | _ => s!"{identName key} := {e.print names}" :: Expr.printFields names fs

end

mutual

/-- The lines of a body. In the `Except` monad (`monadic`), which a branch
or a loop body that can throw runs in, the end of a branch or of a run of a
loop body is `pure` of its state, and the body of a loop that can throw runs
in the monad with `>>=`. -/
def Body.lines (names : Names) (monadic : Bool := false) : Body T E → List String
  | .handle a x b => ["try"] ++ indent (a.lines names true) ++
      [s!"catch {(x.map identName).getD "_"} =>"] ++ indent (b.lines names true)
  | .value e => [e.print names]
  | .state ns => [inMonad names monadic (tuple ns)]
  | .yield ns slot =>
    [inMonad names monadic (wrapped (leanName names "ForInStep.yield")
      (stepTuple (if slot then some (leanName names "none") else Option.none) ns))]
  | .done ns slot =>
    [inMonad names monadic (wrapped (leanName names "ForInStep.done")
      (stepTuple (if slot then some (leanName names "none") else Option.none) ns))]
  | .exit e ns =>
    [inMonad names monadic (wrapped (leanName names "ForInStep.done")
      (stepTuple (some (wrapped (leanName names "some") (e.print names))) ns))]
  | .let name e rest => s!"let {identName name} := {e.print names}" :: rest.lines names monadic
  | .letTuple ns e rest => s!"let {tuple ns} := {e.print names}" :: rest.lines names monadic
  | .letArray name type elems rest =>
    s!"let {identName name} : {type.print names} := [{", ".intercalate (Expr.printList names elems)}]" ::
      rest.lines names monadic
  | .ite c whenTrue whenFalse =>
    [s!"if {c.print names} then"] ++ indent (whenTrue.lines names monadic) ++ ["else"] ++
      indent (whenFalse.lines names monadic)
  | .matchNull name kind whenNull whenValue =>
    let name := identName name
    let none_ := leanName names "none"
    let some_ := leanName names "some"
    let nullish := leanName names "JSNullish"
    let scrutinee := names.matchBinder ++ name
    let noneBinding := [s!"let {name} := {leanName names "Option"}.join {name}"] ++ whenValue.lines names monadic
    let someBinding := [s!"let {name} := {some_} {name}"] ++ whenValue.lines names monadic
    -- A null read may inhabit any nullable payload type in this branch.
    let nullBinding := [s!"let {name} \{α : Type} : {leanName names "Option"} α := {none_}"] ++ whenNull.lines names monadic
    match kind with
    | .nullable | .optional =>
      [s!"match {scrutinee} with", s!"| {none_} =>"] ++ indent (whenNull.lines names monadic) ++
        [s!"| {some_} {name} =>"] ++ indent (whenValue.lines names monadic)
    | .nullish =>
      [s!"match {scrutinee} with", s!"| {nullish}.undefined =>"] ++ indent (whenNull.lines names monadic) ++
        [s!"| {nullish}.null =>"] ++ indent (whenNull.lines names monadic) ++
        [s!"| {nullish}.value {name} =>"] ++ indent (whenValue.lines names monadic)
    | .strictNull =>
      [s!"match {scrutinee} with", s!"| {nullish}.undefined =>"] ++ indent noneBinding ++
        [s!"| {nullish}.null =>"] ++ indent nullBinding ++
        [s!"| {nullish}.value {name} =>"] ++ indent someBinding
    | .strictUndefined =>
      [s!"match {scrutinee} with", s!"| {nullish}.undefined =>"] ++ indent (whenNull.lines names monadic) ++
        [s!"| {nullish}.null =>"] ++ indent noneBinding ++
        [s!"| {nullish}.value {name} =>"] ++ indent someBinding
  | .matchTag name ref _ tag other whenTag whenOther =>
    let printed := identName name
    let ctor (t : String) := s!"{(names.ref ref).1}.{memberName t}"
    let rest : List String := match other with
      | some t => s!"| {ctor t} {printed} =>" :: indent (whenOther.lines names monadic)
      | Option.none =>
        match whenOther with
        | .matchTag n .. =>
          if n == name then Body.tagArms names monadic name whenOther
          else s!"| {printed} =>" :: indent (whenOther.lines names monadic)
        | _ => s!"| {printed} =>" :: indent (whenOther.lines names monadic)
    s!"match {names.matchBinder}{printed} with" :: s!"| {ctor tag} {printed} =>" ::
      indent (whenTag.lines names monadic) ++ rest
  | .letState ns branch rest =>
    if branch.throws then
      -- The branch throws or gives the state, so it runs in the monad, and
      -- the statements after it take the state from `>>=`.
      let branchLines := branch.lines names true
      let lastLine := branchLines.getLast?.getD ""
      let closed := branchLines.dropLast ++ [lastLine ++ s!") >>= fun {tuple ns} =>"]
      (match closed with
        | first :: more => ("(" ++ first) :: more
        | [] => []) ++ rest.lines names monadic
    else
      [s!"let {tuple ns} :="] ++ indent (branch.lines names) ++ rest.lines names monadic
  | .fold ns element body items rest info =>
    let throws := body.throws
    let bodyLines := body.lines names throws
    let lastLine := bodyLines.getLast?.getD ""
    if throws then
      -- The loop runs in the `Except` monad, and the statements after it
      -- take its state from `>>=`.
      if info.returns.isSome then
        let none_ := leanName names "none"
        [s!"({leanName names "forIn"} {items.print names} {stepTuple (some none_) ns}",
          s!"    (fun {foldBinders names ns element info} =>"] ++
          indentBy "      " (bodyLines.dropLast ++ [lastLine ++ ")) >>= fun"]) ++
          [s!"  | {stepTuple (some s!"{leanName names "some"} r") (if ns.isEmpty then [] else ["_"])} => r",
            s!"  | {stepTuple (some none_) ns} =>"] ++ indentBy "    " (rest.lines names monadic)
      else if info.breaks then
        [s!"({leanName names "forIn"} {items.print names} {tuple ns}",
          s!"    (fun {foldBinders names ns element info} =>"] ++
          indentBy "      " (bodyLines.dropLast ++ [lastLine ++ s!")) >>= fun {tuple ns} =>"]) ++
          rest.lines names monadic
      else
        [s!"({leanName names "List.foldlM"}",
          s!"    (fun {foldBinders names ns element info} =>"] ++
          indentBy "      " (bodyLines.dropLast ++ [lastLine ++ ")"]) ++
          [s!"    {tuple ns} {items.print names}) >>= fun {tuple ns} =>"] ++ rest.lines names monadic
    else if info.returns.isSome then
      let none_ := leanName names "none"
      let run := s!"{leanName names "Id.run"} ({leanName names "forIn"} {items.print names} {stepTuple (some none_) ns}"
      let step :=
        [s!"    (fun {foldBinders names ns element info} =>"] ++
          indentBy "      " (bodyLines.dropLast ++ [lastLine ++ "))"])
      if ns.isEmpty then
        [s!"_root_.tolean.Runtime.LoopResult.runOption ({run}\n{String.intercalate "\n" step})",
          "    (fun r => r)", "    (fun _ =>"] ++
          indent (rest.lines names monadic) ++ [")"]
      else
        [s!"_root_.tolean.Runtime.LoopResult.runPair ({run}\n{String.intercalate "\n" step})",
          "    (fun r => r)", s!"    (fun {tuple ns} =>"] ++
          indent (rest.lines names monadic) ++ [")"]
    else if info.breaks then
      [s!"let {tuple ns} :=",
        s!"  {leanName names "Id.run"} ({leanName names "forIn"} {items.print names} {tuple ns}",
        s!"    (fun {foldBinders names ns element info} =>"] ++
        indentBy "      " (bodyLines.dropLast ++ [lastLine ++ "))"]) ++ rest.lines names monadic
    else
      [s!"let {tuple ns} :=", s!"  {leanName names "List.foldl"}",
        s!"    (fun {foldBinders names ns element info} =>"] ++
        indentBy "      " (bodyLines.dropLast ++ [lastLine ++ ")"]) ++
        [s!"    {tuple ns} {items.print names}"] ++ rest.lines names monadic
  | .throw e => [wrapped "throw" (e.print names)]
  | .bind name ref args rest =>
    s!"{(Expr.call ref args).print names} >>= fun {identName name} =>" :: rest.lines names monadic
  | .bindLift name ref args lift rest =>
    s!"({leanName names "Except.mapError"} {(Expr.call (T := T) (E := E) lift.ref []).print names} {(Expr.call ref args).print names}) >>= fun {identName name} =>" ::
      rest.lines names monadic
  | .letBorrow false result ns ref _ args rest =>
    s!"let {tuple (result.toList ++ ns)} := {(Expr.call ref args).print names}" :: rest.lines names monadic
  | .letBorrow true result ns ref _ args rest =>
    s!"{(Expr.call ref args).print names} >>= fun {tuple (result.toList ++ ns)} =>" :: rest.lines names monadic
  -- A call whose value the body returns at once is that value. The lifted
  -- body of the call is not printed here: `printFunction` prints the body
  -- that the declaration gave, and the translator checks that each call's
  -- body prints the same (`translateLocalCall`), so the printed `f.g` and
  -- the body that `Body.exec` runs at a call are one function.
  | .letCall ns ref _ _ params _ _ _ args rest =>
    let args := (params.zip args).map fun ((_, t), arg) =>
      match t with
      | .ext t => if PrintTy.erased t then .tuple [] else arg
      | _ => arg
    let call := (Expr.call ref args).print names
    match ns, rest with
    | [x], .value (.var y) => if x == y then [call] else s!"let {identName x} := {call}" :: rest.lines names monadic
    | _, _ => s!"let {tuple ns} := {call}" :: rest.lines names monadic
  | .letLifted _ _ rest => rest.lines names monadic

/-- The arms of `match name with` for a test of its tag, nested in the arm
for the other members of a test of the same local. They join the outer
`match`, so that Lean sees that the arms cover every member: a nested
`match` would not know which members the outer one ruled out. -/
def Body.tagArms (names : Names) (monadic : Bool) (name : String) : Body T E → List String
  | .matchTag _ ref _ tag other whenTag whenOther =>
    let printed := identName name
    let ctor (t : String) := s!"{(names.ref ref).1}.{memberName t}"
    let rest : List String := match other with
      | some t => s!"| {ctor t} {printed} =>" :: indent (whenOther.lines names monadic)
      | Option.none =>
        match whenOther with
        | .matchTag n .. =>
          if n == name then Body.tagArms names monadic name whenOther
          else s!"| {printed} =>" :: indent (whenOther.lines names monadic)
        | _ => s!"| {printed} =>" :: indent (whenOther.lines names monadic)
    s!"| {ctor tag} {printed} =>" :: indent (whenTag.lines names monadic) ++ rest
  -- `Body.lines` calls this only on a test of a tag.
  | _ => []

end

/-- The functions that the calls of a body lifted out, with their
parameters, result types and bodies. A callee comes before its caller. -/
def Body.lifted : Body T E → List (DeclRef × List (String × Ty T) × Ty T × Body T E)
  | .handle a _ b => a.lifted ++ b.lifted
  | .letCall _ r _ _ ps rt _ body _ rest => body.lifted ++ (r, ps, rt, body) :: rest.lifted
  | .let _ _ rest | .letTuple _ _ rest | .letArray _ _ _ rest | .letLifted _ _ rest | .bind _ _ _ rest | .bindLift _ _ _ _ rest
  | .letBorrow _ _ _ _ _ _ rest =>
    rest.lifted
  | .ite _ a b | .matchNull _ _ a b | .matchTag _ _ _ _ _ a b | .letState _ a b => a.lifted ++ b.lifted
  | .fold _ _ body _ rest _ => body.lifted ++ rest.lifted
  | .value _ | .state _ | .yield .. | .done .. | .exit .. | .throw _ => []

/-- `def f (x : T) : R :=` and the body. -/
def printFunction (names : Names) (name : String) (params : List (String × Ty T)) (ret : Ty T)
    (body : Body T E) : String :=
  -- A function that calls itself ends because each call passes a part of
  -- one parameter. Lean then needs that parameter as the measure, and the
  -- proof of each call.
  let decreasing := body.decreasingParam? ⟨names.file, name⟩ params
  let names := if decreasing.isSome then { names with matchHyp := true } else names
  let termination := match decreasing with
    | some p => [s!"termination_by {identName p}", "decreasing_by all_goals tolean_decreasing"]
    | Option.none => []
  let generic := if names.generic then PrintTy.binders (T := T) names else ""
  -- The type parameters, in the order that the parameters name them. The
  -- translator refuses one that no parameter's type names.
  let vars := (Ty.typeVarsList (params.map (·.2) ++ [ret])).eraseDups
  let generic := if vars.isEmpty then generic else generic ++ " {" ++ " ".intercalate (vars.map identName) ++ " : Type}"
  -- An optional parameter defaults to `none`, so that a claim may leave
  -- it out, as a call in the source may.
  let leanParams := params.map fun (param, type) =>
    let default := match type with
      | .optional (.option _) => s!" := {leanName names "JSNullish.undefined"}"
      | .optional _ => s!" := {leanName names "none"}"
      | _ => ""
    s!"({identName param} : {type.print names}{default})"
  -- A map borrow that can throw ends in `pure` of its state.
  let monadic := body.returnedState.isSome && (match ret with | .except .. => true | _ => false)
  "\n".intercalate
    (s!"def {identName name}{generic} {" ".intercalate leanParams} : {ret.print names} :=" ::
      indent (body.lines names monadic) ++ termination)

def Decl.print (names : Names) : Decl T E → String
  | .const name type value =>
    let generic := if names.generic then PrintTy.binders (T := T) names else ""
    s!"def {identName name}{generic} : {type.print names} :=\n  {value.print names}"
  | .struct name typeParams fields =>
    let generic := if names.generic then s!" ({names.typeParam} : Type)" else ""
    let generic := generic ++ String.join (typeParams.map fun v => s!" ({identName v} : Type)")
    -- A tag field never changes, so the structure leaves it out.
    let kept := fields.filter fun (_, type) => !(type matches .tag _)
    "\n".intercalate (s!"structure {identName name}{generic} where" ::
      kept.map fun (field, type) =>
        let default := match type with
          | .optional (.option _) => s!" := {leanName names "JSNullish.undefined"}"
          | .optional _ => s!" := {leanName names "none"}"
          | _ => ""
        s!"  {identName field} : {type.print names}{default}")
  | .tagged name _ members =>
    let generic := if names.generic then s!" ({names.typeParam} : Type)" else ""
    "\n".intercalate (s!"inductive {identName name}{generic} where" ::
      members.map fun (tag, type) => s!"  | {memberName tag} (value : {type.print names})")
  | .enum name members =>
    "\n".intercalate (s!"inductive {identName name} where" ::
      members.map (s!"  | {memberName ·}") ++
      [s!"deriving {leanName names "DecidableEq"}, {leanName names "Repr"}"])
  | .errors name members =>
    let generic := if names.generic then s!" ({names.typeParam} : Type)" else ""
    "\n".intercalate (s!"inductive {identName name}{generic} where" ::
      members.map fun (tag, fields) =>
        s!"  | {memberName tag}" ++ String.join (fields.map fun (f, t) => s!" ({identName f} : {t.print names})"))
  | .lift source target l =>
    let generic := if names.generic then PrintTy.binders (T := T) names else ""
    let arms := if l.cases.isEmpty then ["  | value => .error value"] else
      l.cases.map fun c =>
        let vars := String.join ((List.range c.arity).map (s!" x{·}"))
        s!"  | .{memberName (caseIn c.source l.source)}{vars} => .{memberName (caseIn c.target l.ref.file)}{vars}"
    "\n".intercalate (s!"def {identName l.ref.name}{generic} : {source.print names} → {target.print names}" :: arms)
  | .alias name typeParams type =>
    let generic := if type.namesParam names then s!" ({names.typeParam} : Type)" else ""
    let generic := generic ++ String.join (typeParams.map fun v => s!" ({identName v} : Type)")
    s!"abbrev {identName name}{generic} := {type.print names}"
  -- Each function that a call lifted out comes first, once.
  | .function name params ret body =>
    let lifted := body.lifted.foldl (fun acc f => if acc.any (·.1 == f.1) then acc else acc ++ [f]) []
    -- A lifted function takes each local that its body names, also one that
    -- the body only sets, which Lean would report as unused.
    "\n\n".intercalate (lifted.map (fun (r, ps, rt, b) =>
        "set_option linter.unusedVariables false in\n" ++ printFunction names r.name ps rt b) ++
      [printFunction names name params ret body])

end

end tolean.IR
