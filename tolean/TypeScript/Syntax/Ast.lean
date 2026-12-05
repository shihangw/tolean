import tolean.Source
import tolean.TypeScript.Edition

/-!
The TypeScript syntax tree: the part of TypeScript that the parser reads.
Every node has its span. Parentheses stay in the tree as `paren` nodes, as in
`tsc`, so a printed tree shows how the source grouped each expression.
-/
namespace tolean.TypeScript.Syntax

open tolean

inductive BinOp where
  | coalesce | or | and | bitOr | bitXor | bitAnd
  | looseEq | looseNe | strictEq | strictNe
  | lt | gt | le | ge | instanceof | «in»
  | shl | shr | ushr
  | add | sub | mul | div | mod | exp
deriving BEq, Repr, Inhabited

def BinOp.symbol : BinOp → String
  | .coalesce => "??" | .or => "||" | .and => "&&"
  | .bitOr => "|" | .bitXor => "^" | .bitAnd => "&"
  | .looseEq => "==" | .looseNe => "!=" | .strictEq => "===" | .strictNe => "!=="
  | .lt => "<" | .gt => ">" | .le => "<=" | .ge => ">="
  | .instanceof => "instanceof" | .«in» => "in"
  | .shl => "<<" | .shr => ">>" | .ushr => ">>>"
  | .add => "+" | .sub => "-" | .mul => "*" | .div => "/" | .mod => "%" | .exp => "**"

/-- Higher binds tighter. `**` is right-associative; the others are
left-associative. -/
def BinOp.precedence : BinOp → Nat
  | .coalesce => 1
  | .or => 2
  | .and => 3
  | .bitOr => 4
  | .bitXor => 5
  | .bitAnd => 6
  | .looseEq | .looseNe | .strictEq | .strictNe => 7
  | .lt | .gt | .le | .ge | .instanceof | .«in» => 8
  | .shl | .shr | .ushr => 9
  | .add | .sub => 10
  | .mul | .div | .mod => 11
  | .exp => 12

def BinOp.all : List BinOp :=
  [.coalesce, .or, .and, .bitOr, .bitXor, .bitAnd, .looseEq, .looseNe, .strictEq,
   .strictNe, .lt, .gt, .le, .ge, .instanceof, .«in», .shl, .shr, .ushr, .add, .sub,
   .mul, .div, .mod, .exp]

def BinOp.ofSymbol? (s : String) : Option BinOp := BinOp.all.find? (·.symbol == s)

inductive UnaryOp where
  | not | neg | plus | bitNot | typeof | void
deriving BEq, Repr, Inhabited

def UnaryOp.symbol : UnaryOp → String
  | .not => "!" | .neg => "-" | .plus => "+" | .bitNot => "~"
  | .typeof => "typeof" | .void => "void"

inductive UpdateOp where
  | increment | decrement
deriving BEq, Repr, Inhabited

def UpdateOp.symbol : UpdateOp → String
  | .increment => "++" | .decrement => "--"

inductive AssignOp where
  | assign | add | sub | mul | div | mod | exp | shl | shr | ushr
  | bitAnd | bitOr | bitXor | and | or | coalesce
deriving BEq, Repr, Inhabited

def AssignOp.symbol : AssignOp → String
  | .assign => "=" | .add => "+=" | .sub => "-=" | .mul => "*=" | .div => "/="
  | .mod => "%=" | .exp => "**=" | .shl => "<<=" | .shr => ">>=" | .ushr => ">>>="
  | .bitAnd => "&=" | .bitOr => "|=" | .bitXor => "^=" | .and => "&&=" | .or => "||="
  | .coalesce => "??="

def AssignOp.all : List AssignOp :=
  [.assign, .add, .sub, .mul, .div, .mod, .exp, .shl, .shr, .ushr, .bitAnd, .bitOr,
   .bitXor, .and, .or, .coalesce]

def AssignOp.ofSymbol? (s : String) : Option AssignOp := AssignOp.all.find? (·.symbol == s)

/-- A literal type, such as `'a'`, `1` or `true`. -/
inductive LitType where
  | string (value : String)
  | number (text : String)
  | bigint (text : String)
  | bool (value : Bool)

mutual

inductive TypeExpr where
  /-- `number`, `bigint`, `boolean`, `string`, `void`, `undefined`, `any`,
  `unknown`, `never`, `object` or `symbol`. -/
  | keyword (span : Span) (name : String)
  | null (span : Span)
  | literal (span : Span) (lit : LitType)
  /-- A named type, with its type arguments: `Item`, `ReadonlyArray<Item>`. -/
  | ref (span : Span) (name : String) (args : List TypeExpr)
  /-- `T[]`. -/
  | array (span : Span) (elem : TypeExpr)
  /-- `T['field']`, with one literal string key. -/
  | indexed (span : Span) (receiver : TypeExpr) (key : String)
  | union (span : Span) (members : List TypeExpr)
  | paren (span : Span) (inner : TypeExpr)
  /-- `[A, B]`, or `readonly [A, B]` when `readonly` is true: a tuple type. -/
  | tuple (span : Span) (readonly : Bool) (elems : List TypeExpr)
  /-- An anonymous object type. Each field keeps its source span, readonly
  marker, name, optional marker and type, in source order. -/
  | object (span : Span) (fields : List TypeField)
  /-- A predicate return annotation, `parameter is target`. -/
  | predicate (span : Span) (parameter : String) (target : TypeExpr)
  /-- A function type, `(x: A, y: B) => R`: its parameters, in source order,
  and its result type. -/
  | function (span : Span) (params : List TypeParam) (result : TypeExpr)

inductive TypeField where
  | field (span : Span) (readonly : Bool) (name : String) (optional : Bool) (type : TypeExpr)

/-- A parameter of a function type, `x: A`. -/
inductive TypeParam where
  | param (name : String) (type : TypeExpr)

end

/-- The names of an array destructuring, `[a, , b, ...rest]`: one entry for
each place, none for a hole, and the name that takes the rest. -/
structure ArrayPattern where
  elems : List (Option String)
  rest : Option String
deriving DecidableEq

/-- The names that the pattern declares, in order. -/
def ArrayPattern.names (p : ArrayPattern) : List String :=
  p.elems.filterMap id ++ p.rest.toList

/-- A parameter of a function or an arrow function. An optional parameter,
`x?: T`, is `undefined` when a call leaves it out. -/
structure Param where
  span : Span
  name : String
  optional : Bool := false
  type : Option TypeExpr
  /-- An array binding in a callback parameter. The name is unused for a
  pattern; the pattern retains the source bindings and holes. -/
  pattern : Option ArrayPattern := none

/-- All names bound by a parameter. Holes do not bind a name. -/
def Param.boundNames (p : Param) : List String :=
  match p.pattern with
  | none => [p.name]
  | some pattern => pattern.names

/-- A parameter of the constructor of an error class. With `readonly` before
it, TypeScript declares a field of the class with the parameter's name and
type, which the constructor sets to the argument. -/
structure CtorParam where
  readonly : Bool
  param : Param

/-- The key of an object literal property. -/
inductive PropKey where
  | ident (name : String)
  | string (value : String)
  | number (text : String)

inductive VarKind where
  | const | «let»
deriving BEq, Repr, Inhabited

def VarKind.keyword : VarKind → String
  | .const => "const" | .«let» => "let"

mutual

inductive Expr where
  | ident (span : Span) (name : String)
  /-- As written in the source. -/
  | number (span : Span) (text : String)
  /-- As written in the source, with its `n`. -/
  | bigint (span : Span) (text : String)
  | string (span : Span) (value : String)
  | regexp (span : Span) (source : String) (target : Edition) (flags : String)
  | bool (span : Span) (value : Bool)
  | null (span : Span)
  | array (span : Span) (elems : List Expr)
  | object (span : Span) (props : List Property)
  | paren (span : Span) (inner : Expr)
  | member (span : Span) (obj : Expr) (name : String)
  /-- `obj?.name`: `undefined` when `obj` is `null` or `undefined`. -/
  | optMember (span : Span) (obj : Expr) (name : String)
  | index (span : Span) (obj : Expr) (idx : Expr)
  /-- `obj?.[idx]` skips the index when the receiver is absent. -/
  | optIndex (span : Span) (obj : Expr) (idx : Expr)
  | call (span : Span) (callee : Expr) (args : List Expr)
  /-- The `this` value of a method or constructor. -/
  | «this» (span : Span)
  | unary (span : Span) (op : UnaryOp) (arg : Expr)
  | prefix (span : Span) (op : UpdateOp) (arg : Expr)
  | postfix (span : Span) (op : UpdateOp) (arg : Expr)
  | binary (span : Span) (op : BinOp) (lhs rhs : Expr)
  | cond (span : Span) (test ifTrue ifFalse : Expr)
  | assign (span : Span) (op : AssignOp) (target value : Expr)
  /-- `(a: T, b) => body`, or `a => body` when `parens` is false. The body is
  an expression. -/
  | arrow (span : Span) (parens : Bool) (params : List Param) (body : Expr)
  /-- `(a: T, b) => { … }`: an arrow function whose body is a block
  (ECMA-262 §15.3, ConciseBody `{ FunctionBody }`). -/
  | arrowBlock (span : Span) (parens : Bool) (params : List Param) (body : Stmt)
  /-- `expr as const`. Type stripping removes `as const`, so it has the value
  of `expr`. -/
  | asConst (span : Span) (expr : Expr)
  /-- `expr satisfies type`. Type stripping removes `satisfies type`, so it has
  the value of `expr`. -/
  | satisfies (span : Span) (expr : Expr) (type : TypeExpr)
  /-- `new C<A, B>(args)`, where `C` is a name. The type arguments may be
  absent, and the arguments are always in parentheses. -/
  | new (span : Span) (callee : String) (typeArgs : List TypeExpr) (args : List Expr)
  /-- `...expr`, an element of an array literal or an argument of a call or a
  `new`, and nothing else. It is not an expression on its own: as in `tsc`'s
  tree, it is a node of its own kind that only a list of elements or
  arguments may hold. -/
  | spread (span : Span) (expr : Expr)

inductive Property where
  /-- `{ a }`. -/
  | shorthand (span : Span) (name : String)
  /-- `{ a: e }`. -/
  | keyValue (span : Span) (key : PropKey) (value : Expr)
  /-- `{ ...e }`, which copies the properties of `e`. -/
  | spread (span : Span) (value : Expr)

/-- One `const` or `let` declaration. -/
structure VarDecl where
  kind : VarKind
  name : String
  type : Option TypeExpr
  init : Option Expr

inductive Stmt where
  | varDecl (span : Span) (decl : VarDecl)
  /-- `const [a, , b, ...rest]: T = init;`, an array destructuring
  (ECMA-262 §14.3.3), with an optional type. -/
  | destructure (span : Span) (kind : VarKind) (pattern : ArrayPattern) (type : Option TypeExpr) (init : Expr)
  /-- A flat object binding in a local declaration (ECMA-262 §14.3.3). -/
  | objectDestructure (span : Span) (kind : VarKind) (pattern : Expr) (type : Option TypeExpr) (init : Expr)
  | exprStmt (span : Span) (expr : Expr)
  | returnStmt (span : Span) (value : Option Expr)
  | ifStmt (span : Span) (test : Expr) (thenBranch : Stmt) (elseBranch : Option Stmt)
  | forOfStmt (span : Span) (kind : VarKind) (name : String) (iterable : Expr) (body : Stmt)
  /-- `for (const [k, v] of iterable) body`: a loop whose head destructures
  each value (ECMA-262 §14.7.5.7). -/
  | forOfPattern (span : Span) (kind : VarKind) (pattern : ArrayPattern) (iterable : Expr) (body : Stmt)
  /-- `for (init; test; update) body`, the counted loop. Each of the three
  parts may be absent. -/
  | forStmt (span : Span) (init : Option VarDecl) (test : Option Expr) (update : Option Expr) (body : Stmt)
  | whileStmt (span : Span) (test : Expr) (body : Stmt)
  | block (span : Span) (body : List Stmt)
  | breakStmt (span : Span)
  | continueStmt (span : Span)
  | empty (span : Span)
  /-- `switch (disc) { … }`, with its clauses in source order. A clause is
  `case test:` or, when `test` is `none`, `default:`, with its statements. -/
  | switchStmt (span : Span) (disc : Expr) (clauses : List (Option Expr × List Stmt))
  /-- `throw value;`. -/
  | throwStmt (span : Span) (value : Expr)
  /-- `try { … } catch (name) { … }` (ECMA-262 §14.15). Both children
  are blocks. A `finally` clause is not part of this constructor. -/
  | tryCatch (span : Span) (body : Stmt) (name : String) (handler : Stmt)
  /-- `function name<A>(params): T { … }` in a block: a function declaration
  (ECMA-262 §15.2) inside another function, which the block binds to
  `name`. -/
  | funDecl (span : Span) (name : String) (typeParams : List String) (params : List Param)
      (returnType : Option TypeExpr) (body : Stmt)

end

instance : Inhabited Expr := ⟨.null default⟩

/-- `&&` or `||`, not in parentheses. -/
def Expr.isLogical : Expr → Bool
  | .binary _ .and _ _ | .binary _ .or _ _ => true
  | _ => false

/-- `??`, not in parentheses. -/
def Expr.isCoalesce : Expr → Bool
  | .binary _ .coalesce _ _ => true
  | _ => false

/-- `=`, `+=`, `-=` or `*=`: the assignments that the Tolean subset has. -/
def AssignOp.isSimple : AssignOp → Bool
  | .assign | .add | .sub | .mul => true
  | _ => false

/-- `null`, not in parentheses. -/
def Expr.isNull : Expr → Bool
  | .null _ => true
  | _ => false

/-- The name `undefined`, not in parentheses. -/
def Expr.isUndefinedName : Expr → Bool
  | .ident _ "undefined" => true
  | _ => false

/-- A name, not in parentheses. -/
def Expr.isIdent : Expr → Bool
  | .ident .. => true
  | _ => false

/-- The name `Infinity`, not in parentheses. -/
def Expr.isInfinity : Expr → Bool
  | .ident _ "Infinity" => true
  | _ => false

/-- An array literal. -/
def Expr.isArrayLiteral : Expr → Bool
  | .array .. => true
  | _ => false

/-- A target that `=`, `++` and `--` can change. -/
def Expr.isSimpleTarget : Expr → Bool
  | .ident .. | .member .. | .index .. => true
  | .paren _ inner => inner.isSimpleTarget
  | _ => false

/-- A flat object binding reuses the spelling of an object literal. Only
identifier keys and identifier binding targets belong to this pattern. -/
def Expr.isObjectPattern : Expr → Bool
  | .object _ props => !props.isEmpty && props.all fun
    | .shorthand .. | .keyValue _ (.ident _) (.ident ..) => true
    | _ => false
  | _ => false

/-- The property and local name of each binding, in source order. -/
def Expr.objectBindings : Expr → List (String × String)
  | .object _ props => props.filterMap fun
    | .shorthand _ n => some (n, n)
    | .keyValue _ (.ident key) (.ident _ name) => some (key, name)
    | _ => none
  | _ => []

def Expr.objectBindingNames (p : Expr) : List String :=
  p.objectBindings.map Prod.snd

instance : Inhabited Stmt := ⟨.empty default⟩

/-- Expressions allowed in the first try bodies. Translation still checks
their types and bindings. `typeof` may read a local name. Calls, property
access and arithmetic stay out because their exceptions need a separate
analysis. -/
def Expr.catchSafe : Expr → Bool
  | .ident .. | .number .. | .bigint .. | .string .. | .bool .. | .null _ => true
  | .paren _ e | .unary _ .not e => e.catchSafe
  | .unary _ .typeof (.ident ..) => true
  | .binary _ .strictEq a b | .binary _ .strictNe a b => a.catchSafe && b.catchSafe
  -- bigint `**` can throw only a built-in `RangeError`, which the handler
  -- may catch. It changes no state.
  | .binary _ .exp a b => a.catchSafe && b.catchSafe
  | _ => false

mutual

/-- A try body cannot change outer state or evaluate an operation whose
exception the model represents as no result. Local initializers can only
read values. The only explicit throw constructs a built-in Error. -/
def Stmt.catchSafe : Stmt → Bool
  | .block _ ss => Stmt.catchSafeList ss
  | .varDecl _ { init := some e, .. } => e.catchSafe
  | .returnStmt _ (some e) => e.catchSafe
  | .throwStmt _ (.new _ "Error" [] [msg]) => msg.catchSafe
  | .ifStmt _ e b none => e.catchSafe && b.catchSafe
  | .ifStmt _ e b (some h) => e.catchSafe && b.catchSafe && h.catchSafe
  | .empty _ => true
  | _ => false

def Stmt.catchSafeList : List Stmt → Bool
  | [] => true
  | s :: ss => s.catchSafe && Stmt.catchSafeList ss

end

/-- `e` is the name `n` as an assignment target, as in `n = 1` or `(n) = 1`. -/
def Expr.namesTarget (n : String) : Expr → Bool
  | .ident _ m => m == n
  | .paren _ e => e.namesTarget n
  | _ => false

mutual

/-- `e` assigns the name `n` somewhere inside it, with `=`, `+=`, `??=`,
`++` or another assignment. The cases list every constructor, so a new one
cannot be missed. -/
def Expr.assigns (n : String) : Expr → Bool
  | .regexp .. => false
  | .ident .. | .number .. | .bigint .. | .string .. | .bool .. | .null _ | .this _ => false
  | .array _ es => Expr.assignsList n es
  | .object _ ps => Property.assignsList n ps
  | .paren _ e | .member _ e _ | .optMember _ e _ | .unary _ _ e => e.assigns n
  | .prefix _ _ e | .postfix _ _ e => e.namesTarget n || e.assigns n
  | .index _ a b | .optIndex _ a b | .binary _ _ a b => a.assigns n || b.assigns n
  | .call _ c args => c.assigns n || Expr.assignsList n args
  | .spread _ e => e.assigns n
  | .cond _ a b c => a.assigns n || b.assigns n || c.assigns n
  | .assign _ _ target value => target.namesTarget n || target.assigns n || value.assigns n
  -- The body runs only when the arrow is called; counting it anyway only
  -- refuses more.
  | .arrow _ _ _ body => body.assigns n
  | .arrowBlock _ _ _ body => body.assigns n
  | .asConst _ e | .satisfies _ e _ => e.assigns n
  | .new _ _ _ args => Expr.assignsList n args

def Expr.assignsList (n : String) : List Expr → Bool
  | [] => false
  | e :: es => e.assigns n || Expr.assignsList n es

def Property.assignsList (n : String) : List Property → Bool
  | [] => false
  | .shorthand .. :: ps => Property.assignsList n ps
  | .keyValue _ _ v :: ps | .spread _ v :: ps => v.assigns n || Property.assignsList n ps


/-- `s` assigns the name `n` somewhere inside it. -/
def Stmt.assigns (n : String) : Stmt → Bool
  | .destructure _ _ _ _ e | .objectDestructure _ _ _ _ e => e.assigns n
  | .varDecl _ { init := some e, .. } => e.assigns n
  | .varDecl _ _ => false
  | .exprStmt _ e => e.assigns n
  | .returnStmt _ e => match e with
    | some e => e.assigns n
    | none => false
  | .ifStmt _ t a b => t.assigns n || a.assigns n || (match b with
    | some b => b.assigns n
    | none => false)
  | .forOfStmt _ _ _ it b | .forOfPattern _ _ _ it b => it.assigns n || b.assigns n
  | .forStmt _ init t u b => (match init with
    | some { init := some e, .. } => e.assigns n
    | _ => false) || (match t with
    | some t => t.assigns n
    | none => false) || (match u with
    | some u => u.assigns n
    | none => false) || b.assigns n
  | .whileStmt _ t b => t.assigns n || b.assigns n
  | .block _ ss => Stmt.assignsList n ss
  | .breakStmt _ | .continueStmt _ | .empty _ => false
  | .switchStmt _ d cs => d.assigns n || Stmt.assignsClauses n cs
  | .throwStmt _ e => e.assigns n
  | .tryCatch _ b _ h => b.assigns n || h.assigns n
  -- The body runs only when the function is called; counting it anyway only
  -- refuses more.
  | .funDecl _ _ _ _ _ b => b.assigns n

def Stmt.assignsList (n : String) : List Stmt → Bool
  | [] => false
  | s :: ss => s.assigns n || Stmt.assignsList n ss

def Stmt.assignsClauses (n : String) : List (Option Expr × List Stmt) → Bool
  | [] => false
  | (t, body) :: cs => (match t with
    | some t => t.assigns n
    | none => false) || Stmt.assignsList n body || Stmt.assignsClauses n cs

end

/-- A `for … of` binding is immutable when its declaration uses `const`.
Assignments anywhere in the body, including compound assignments and
increments, make that loop body invalid for the interpreter and translator. -/
def Stmt.constLoopAssignedIn (kind : VarKind) (names : List String) (body : Stmt) : Bool :=
  kind == .const && names.any (fun name => body.assigns name)

/-- The methods that change the array, map or set that they are called on. -/
def changingMethods : List String := ["push", "set", "add", "delete"]

mutual

/-- `e` calls a method that changes the array, map or set that the name `n`
holds, such as `n.push(x)` or `n.delete(k)`, somewhere inside it. -/
def Expr.mutates (n : String) : Expr → Bool
  | .regexp .. => false
  | .call _ (.member _ (.ident _ m) method) args =>
    (m == n && changingMethods.contains method) || Expr.mutatesList n args
  | .ident .. | .number .. | .bigint .. | .string .. | .bool .. | .null _ | .this _ => false
  | .array _ es => Expr.mutatesList n es
  | .object _ ps => Property.mutatesList n ps
  | .paren _ e | .member _ e _ | .optMember _ e _ | .unary _ _ e | .prefix _ _ e | .postfix _ _ e =>
    e.mutates n
  | .index _ a b | .optIndex _ a b | .binary _ _ a b | .assign _ _ a b => a.mutates n || b.mutates n
  | .call _ c args => c.mutates n || Expr.mutatesList n args
  | .cond _ a b c => a.mutates n || b.mutates n || c.mutates n
  | .arrow _ _ _ body => body.mutates n
  | .arrowBlock _ _ _ body => body.mutates n
  | .asConst _ e | .satisfies _ e _ | .spread _ e => e.mutates n
  | .new _ _ _ args => Expr.mutatesList n args

def Expr.mutatesList (n : String) : List Expr → Bool
  | [] => false
  | e :: es => e.mutates n || Expr.mutatesList n es

def Property.mutatesList (n : String) : List Property → Bool
  | [] => false
  | .shorthand .. :: ps => Property.mutatesList n ps
  | .keyValue _ _ v :: ps | .spread _ v :: ps => v.mutates n || Property.mutatesList n ps


/-- `s` changes the array, map or set that the name `n` holds somewhere
inside it, as `Expr.mutates` says. -/
def Stmt.mutates (n : String) : Stmt → Bool
  | .tryCatch _ b _ h => b.mutates n || h.mutates n
  | .destructure _ _ _ _ e | .objectDestructure _ _ _ _ e => e.mutates n
  | .varDecl _ { init := some e, .. } => e.mutates n
  | .varDecl _ _ => false
  | .exprStmt _ e | .throwStmt _ e => e.mutates n
  | .returnStmt _ e => match e with
    | some e => e.mutates n
    | none => false
  | .ifStmt _ t a b => t.mutates n || a.mutates n || (match b with
    | some b => b.mutates n
    | none => false)
  | .forOfStmt _ _ _ it b | .forOfPattern _ _ _ it b => it.mutates n || b.mutates n
  | .forStmt _ init t u b => (match init with
    | some { init := some e, .. } => e.mutates n
    | _ => false) || (match t with
    | some t => t.mutates n
    | none => false) || (match u with
    | some u => u.mutates n
    | none => false) || b.mutates n
  | .whileStmt _ t b => t.mutates n || b.mutates n
  | .block _ ss => Stmt.mutatesList n ss
  | .breakStmt _ | .continueStmt _ | .empty _ => false
  | .switchStmt _ d cs => d.mutates n || Stmt.mutatesClauses n cs
  | .funDecl _ _ _ _ _ b => b.mutates n

def Stmt.mutatesList (n : String) : List Stmt → Bool
  | [] => false
  | s :: ss => s.mutates n || Stmt.mutatesList n ss

def Stmt.mutatesClauses (n : String) : List (Option Expr × List Stmt) → Bool
  | [] => false
  | (t, body) :: cs => (match t with
    | some t => t.mutates n
    | none => false) || Stmt.mutatesList n body || Stmt.mutatesClauses n cs

end

mutual

/-- `s` calls the name `n` as a statement of its own, `n(…);`, somewhere
inside it. A local function that a caller calls this way returns nothing,
so it exists to change a variable that it captures. -/
def Stmt.callsAsStatement (n : String) : Stmt → Bool
  | .exprStmt _ (.call _ (.ident _ m) _) => m == n
  | .exprStmt .. | .varDecl .. | .destructure .. | .objectDestructure .. | .returnStmt .. | .throwStmt ..
  | .breakStmt _ | .continueStmt _ | .empty _ => false
  | .ifStmt _ _ a b => a.callsAsStatement n || (match b with
    | some b => b.callsAsStatement n
    | none => false)
  | .forOfStmt _ _ _ _ b | .forOfPattern _ _ _ _ b | .forStmt _ _ _ _ b | .whileStmt _ _ b
  | .funDecl _ _ _ _ _ b => b.callsAsStatement n
  | .block _ ss => Stmt.callsAsStatementList n ss
  | .switchStmt _ _ cs => Stmt.callsAsStatementClauses n cs
  | .tryCatch _ b _ h => b.callsAsStatement n || h.callsAsStatement n

def Stmt.callsAsStatementList (n : String) : List Stmt → Bool
  | [] => false
  | s :: ss => s.callsAsStatement n || Stmt.callsAsStatementList n ss

def Stmt.callsAsStatementClauses (n : String) : List (Option Expr × List Stmt) → Bool
  | [] => false
  | (_, body) :: cs => Stmt.callsAsStatementList n body || Stmt.callsAsStatementClauses n cs

end

/-- `s` may change the variable `n` that a local function captures: it
assigns it, changes the collection it holds, or calls `n` as a statement,
which for a captured local function means a call that changes the variables
that function captures. -/
def Stmt.changesName (n : String) (s : Stmt) : Bool :=
  s.assigns n || s.mutates n || s.callsAsStatement n

mutual

/-- `e` mentions a name that `p` holds for. Such an expression may give the
collection of that name, such as `(s)`, `s satisfies T`, `c ? s : t` or
`f(s)`. So may the arguments of a `new`: `new Map([[k, s]])` holds `s` as a
value, and `.get(k)` gives it back. -/
def Expr.mayHold (p : String → Bool) : Expr → Bool
  | .regexp .. => false
  | .ident _ n => p n
  | .number .. | .bigint .. | .string .. | .bool .. | .null _ | .this _ => false
  -- A constructor name is a read too. In particular, a catch binding can
  -- hide `Error` or another constructor even when no argument mentions it.
  | .new _ name _ args => p name || Expr.mayHoldList p args
  | .array _ es => Expr.mayHoldList p es
  | .object _ ps => Property.mayHoldList p ps
  | .paren _ e | .member _ e _ | .optMember _ e _ | .unary _ _ e | .prefix _ _ e | .postfix _ _ e =>
    e.mayHold p
  | .index _ a b | .optIndex _ a b | .binary _ _ a b | .assign _ _ a b => a.mayHold p || b.mayHold p
  | .call _ c args => c.mayHold p || Expr.mayHoldList p args
  | .cond _ a b c => a.mayHold p || b.mayHold p || c.mayHold p
  | .arrow _ _ _ body => body.mayHold p
  -- A body in braces may name anything; counting it as holding every name
  -- only refuses more.
  | .arrowBlock .. => true
  | .asConst _ e | .satisfies _ e _ | .spread _ e => e.mayHold p

def Expr.mayHoldList (p : String → Bool) : List Expr → Bool
  | [] => false
  | e :: es => e.mayHold p || Expr.mayHoldList p es

def Property.mayHoldList (p : String → Bool) : List Property → Bool
  | [] => false
  | .shorthand _ n :: ps => p n || Property.mayHoldList p ps
  | .keyValue _ _ v :: ps | .spread _ v :: ps => v.mayHold p || Property.mayHoldList p ps

end

mutual

/-- `s` names `n` somewhere inside it: it reads it, assigns it, declares it
or binds it in a loop or a parameter. The names that a local function's body
mentions are the variables around it that it may read or change. Counting a
name that the body declares itself only adds a variable that the body never
sees from outside. -/
def Stmt.mentions (n : String) : Stmt → Bool
  | .tryCatch _ b x h => x == n || b.mentions n || h.mentions n
  | .varDecl _ d => d.name == n || (match d.init with
    | some e => e.mayHold (· == n)
    | none => false)
  | .destructure _ _ p _ e => p.names.contains n || e.mayHold (· == n)
  | .objectDestructure _ _ p _ e => p.objectBindingNames.contains n || e.mayHold (· == n)
  | .exprStmt _ e | .throwStmt _ e => e.mayHold (· == n)
  | .returnStmt _ e => match e with
    | some e => e.mayHold (· == n)
    | none => false
  | .ifStmt _ t a b => t.mayHold (· == n) || a.mentions n || (match b with
    | some b => b.mentions n
    | none => false)
  | .forOfStmt _ _ x it b => x == n || it.mayHold (· == n) || b.mentions n
  | .forOfPattern _ _ p it b => p.names.contains n || it.mayHold (· == n) || b.mentions n
  | .forStmt _ init t u b => (match init with
    | some d => d.name == n || (match d.init with
      | some e => e.mayHold (· == n)
      | none => false)
    | none => false) || (match t with
    | some t => t.mayHold (· == n)
    | none => false) || (match u with
    | some u => u.mayHold (· == n)
    | none => false) || b.mentions n
  | .whileStmt _ t b => t.mayHold (· == n) || b.mentions n
  | .block _ ss => Stmt.mentionsList n ss
  | .breakStmt _ | .continueStmt _ | .empty _ => false
  | .switchStmt _ d cs => d.mayHold (· == n) || Stmt.mentionsClauses n cs
  | .funDecl _ name _ params _ b => name == n || params.any (·.name == n) || b.mentions n

def Stmt.mentionsList (n : String) : List Stmt → Bool
  | [] => false
  | s :: ss => s.mentions n || Stmt.mentionsList n ss

def Stmt.mentionsClauses (n : String) : List (Option Expr × List Stmt) → Bool
  | [] => false
  | (t, body) :: cs => (match t with
    | some t => t.mayHold (· == n)
    | none => false) || Stmt.mentionsList n body || Stmt.mentionsClauses n cs

end

/-- `e` is a new collection: a `new`, perhaps in parentheses or with `as const`
or `satisfies T`. No name holds it, so a loop over it sees no change that the
body makes to a name. A `new Set(s)` copies the values of `s` when it runs. -/
def Expr.isFresh : Expr → Bool
  | .new .. => true
  | .paren _ e | .asConst _ e | .satisfies _ e _ => e.isFresh
  | _ => false

/-- The body of `for (… of iterable)` may change what the loop runs over: it
changes the array, map or set of a name that `iterable` may give. A JS loop
sees such a change while it runs. The test is conservative: it does not need
to know which name, if any, the iterable gives at run time. Only a new
collection is safe whatever names it mentions. -/
def Stmt.mutatesIterable (iterable : Expr) (body : Stmt) : Bool :=
  !iterable.isFresh && iterable.mayHold body.mutates

/-- `e` adds one to the name `n`: `n++`, `++n` or `n += 1`. -/
def Expr.incrementsName (n : String) : Expr → Bool
  | .postfix _ .increment (.ident _ m) | .prefix _ .increment (.ident _ m) => m == n
  | .assign _ .add (.ident _ m) (.number _ "1") => m == n
  | _ => false

/-- The counted loop `for (let name = k; name < bound; name++) body` may not
run as the subset models it. The model takes each value of `name` from the
one before, and reads `bound` once. JS reads `bound` again before each run of
the body, and adds one to `name` after it. The two agree when the body leaves
`name` alone and changes nothing that `bound` reads. -/
def Stmt.countedChanges (name : String) (bound : Expr) (body : Stmt) : Bool :=
  body.assigns name || bound.mayHold (· == name) || bound.mayHold body.assigns ||
    bound.mayHold body.mutates

/-! ### Which collections a function may change

The spec models an array, a map or a set as a value, so a `push`, `set`, `add`
or `delete` changes only the variable that it names. JS changes the one object
that every name of it shares. The two agree when nothing else holds the object
while it changes, which `Stmt.ownsChanges` checks. -/

mutual

/-- The names whose array, map or set `e` changes: the receiver of each
`push`, `set`, `add` or `delete` in it. -/
def Expr.changed : Expr → List String
  | .regexp .. => []
  | .call _ (.member _ (.ident _ m) method) args =>
    (if changingMethods.contains method then [m] else []) ++ Expr.changedList args
  | .ident .. | .number .. | .bigint .. | .string .. | .bool .. | .null _ | .this _ => []
  | .array _ es | .new _ _ _ es => Expr.changedList es
  | .object _ ps => Property.changedList ps
  | .paren _ e | .member _ e _ | .optMember _ e _ | .unary _ _ e | .prefix _ _ e | .postfix _ _ e
  | .arrow _ _ _ e | .asConst _ e | .satisfies _ e _ | .spread _ e => e.changed
  | .arrowBlock _ _ _ b => b.changed
  | .index _ a b | .optIndex _ a b | .binary _ _ a b | .assign _ _ a b => a.changed ++ b.changed
  | .call _ c args => c.changed ++ Expr.changedList args
  | .cond _ a b c => a.changed ++ b.changed ++ c.changed

def Expr.changedList : List Expr → List String
  | [] => []
  | e :: es => e.changed ++ Expr.changedList es

def Property.changedList : List Property → List String
  | [] => []
  | .shorthand .. :: ps => Property.changedList ps
  | .keyValue _ _ v :: ps | .spread _ v :: ps => v.changed ++ Property.changedList ps


/-- The names whose array, map or set `s` changes, as `Expr.changed` says. -/
def Stmt.changed : Stmt → List String
  | .tryCatch _ b _ h => b.changed ++ h.changed
  | .destructure _ _ _ _ e | .objectDestructure _ _ _ _ e => e.changed
  | .varDecl _ { init := some e, .. } => e.changed
  | .varDecl _ _ => []
  | .exprStmt _ e | .throwStmt _ e => e.changed
  | .returnStmt _ e => match e with
    | some e => e.changed
    | none => []
  | .ifStmt _ t a b => t.changed ++ a.changed ++ (match b with
    | some b => b.changed
    | none => [])
  | .forOfStmt _ _ _ it b | .forOfPattern _ _ _ it b => it.changed ++ b.changed
  | .forStmt _ init t u b => (match init with
    | some { init := some e, .. } => e.changed
    | _ => []) ++ (match t with
    | some t => t.changed
    | none => []) ++ (match u with
    | some u => u.changed
    | none => []) ++ b.changed
  | .whileStmt _ t b => t.changed ++ b.changed
  | .block _ ss => Stmt.changedList ss
  | .breakStmt _ | .continueStmt _ | .empty _ => []
  | .switchStmt _ d cs => d.changed ++ Stmt.changedClauses cs
  | .funDecl _ _ _ _ _ b => b.changed

def Stmt.changedList : List Stmt → List String
  | [] => []
  | s :: ss => s.changed ++ Stmt.changedList ss

def Stmt.changedClauses : List (Option Expr × List Stmt) → List String
  | [] => []
  | (t, body) :: cs => (match t with
    | some t => t.changed
    | none => []) ++ Stmt.changedList body ++ Stmt.changedClauses cs

end


mutual

/-- `e` hands on the object that the name `n` holds, so that something else
may hold it: `n` stands on its own anywhere but as the receiver of a member,
a call or an index, or as what a `new` or a spread copies. A receiver gives a new value, such as `n.size` or
`n.get(k)`; the spec has no rule for a method that gives `n` itself back,
such as `n.set(k, v)` used as a value. -/
def Expr.leaks (n : String) : Expr → Bool
  | .regexp .. => false
  | .ident _ m => m == n
  | .number .. | .bigint .. | .string .. | .bool .. | .null _ | .this _ => false
  | .member _ (.ident ..) _ | .optMember _ (.ident ..) _ => false
  | .index _ (.ident ..) i | .optIndex _ (.ident ..) i => i.leaks n
  | .call _ (.member _ (.ident ..) _) args => Expr.leaksList n args
  -- `new Map(m)`, `new Set(s)` and `...s` copy the values of the collection,
  -- not the collection itself. `new Map([[k, s]])` holds `s`, so it leaks.
  | .new _ _ _ [.ident ..] | .spread _ (.ident ..) => false
  | .array _ es | .new _ _ _ es => Expr.leaksList n es
  | .object _ ps => Property.leaksList n ps
  | .paren _ e | .member _ e _ | .optMember _ e _ | .unary _ _ e | .prefix _ _ e | .postfix _ _ e
  | .arrow _ _ _ e | .asConst _ e | .satisfies _ e _ | .spread _ e => e.leaks n
  | .arrowBlock _ _ _ b => b.leaks n
  | .index _ a b | .optIndex _ a b | .binary _ _ a b | .assign _ _ a b => a.leaks n || b.leaks n
  | .call _ c args => c.leaks n || Expr.leaksList n args
  | .cond _ a b c => a.leaks n || b.leaks n || c.leaks n

def Expr.leaksList (n : String) : List Expr → Bool
  | [] => false
  | e :: es => e.leaks n || Expr.leaksList n es

def Property.leaksList (n : String) : List Property → Bool
  | [] => false
  | .shorthand _ m :: ps => m == n || Property.leaksList n ps
  | .keyValue _ _ v :: ps | .spread _ v :: ps => v.leaks n || Property.leaksList n ps


/-- `s` hands on the object that `n` holds (`Expr.leaks`), outside a
`return` and outside the place of the collection that a `for … of` runs
over. A `return` ends the function, so nothing changes the object after
that. A loop reads the collection without keeping it. -/
def Stmt.leaks (n : String) : Stmt → Bool
  | .tryCatch _ b _ h => b.leaks n || h.leaks n
  | .destructure _ _ _ _ e | .objectDestructure _ _ _ _ e => e.leaks n
  | .varDecl _ { init := some e, .. } => e.leaks n
  | .varDecl _ _ => false
  | .exprStmt _ e | .throwStmt _ e => e.leaks n
  | .returnStmt .. => false
  | .ifStmt _ t a b => t.leaks n || a.leaks n || (match b with
    | some b => b.leaks n
    | none => false)
  | .forOfStmt _ _ _ it b | .forOfPattern _ _ _ it b => (match it with
    | .ident .. => false
    | it => it.leaks n) || b.leaks n
  | .forStmt _ init t u b => (match init with
    | some { init := some e, .. } => e.leaks n
    | _ => false) || (match t with
    | some t => t.leaks n
    | none => false) || (match u with
    | some u => u.leaks n
    | none => false) || b.leaks n
  | .whileStmt _ t b => t.leaks n || b.leaks n
  | .block _ ss => Stmt.leaksList n ss
  | .breakStmt _ | .continueStmt _ | .empty _ => false
  | .switchStmt _ d cs => d.leaks n || Stmt.leaksClauses n cs
  -- A local function may hold any name that it mentions and hand it on, so
  -- the test counts it as handing on each of those. It cannot reach a name
  -- that it does not mention: a call captures only the names that the body
  -- names (`Eval.captures`).
  | .funDecl _ name _ params _ b => name == n || params.any (·.name == n) || b.mentions n

def Stmt.leaksList (n : String) : List Stmt → Bool
  | [] => false
  | s :: ss => s.leaks n || Stmt.leaksList n ss

def Stmt.leaksClauses (n : String) : List (Option Expr × List Stmt) → Bool
  | [] => false
  | (t, body) :: cs => (match t with
    | some t => t.leaks n
    | none => false) || Stmt.leaksList n body || Stmt.leaksClauses n cs

end


/-- `d` makes a new collection that only its name holds: `const m = new Map()`,
`const s = new Set(xs)`, or `const xs: Array<T> = [...]`. -/
def VarDecl.owns (d : VarDecl) : Bool :=
  d.kind == .const &&
    match d.init, d.type with
    | some (.new _ "Map" _ _), _ | some (.new _ "Set" _ _), _ => true
    | some (.array _ _), some (.ref _ "Array" [_]) | some (.array _ _), some (.array _ _) => true
    | _, _ => false

mutual

/-- The statements of `s` that bind the name `n`, each as whether it makes a
new collection that only `n` holds (`VarDecl.owns`). A loop variable never
does: it holds an element of something else. -/
def Stmt.binds (n : String) : Stmt → List Bool
  | .tryCatch _ b x h => b.binds n ++ (if x == n then [false] else []) ++ h.binds n
  | .varDecl _ d => if d.name == n then [d.owns] else []
  -- A destructured name holds an element of something else, or a copy of
  -- the rest that nothing owns.
  | .destructure _ _ p _ _ => if p.names.contains n then [false] else []
  | .objectDestructure _ _ p _ _ => if p.objectBindingNames.contains n then [false] else []
  | .forOfStmt _ _ x _ b => (if x == n then [false] else []) ++ b.binds n
  | .forOfPattern _ _ p _ b => (if p.names.contains n then [false] else []) ++ b.binds n
  | .forStmt _ init _ _ b =>
    (match init with
     | some d => if d.name == n then [d.owns] else []
     | none => []) ++ b.binds n
  | .ifStmt _ _ a b => a.binds n ++ (match b with
    | some b => b.binds n
    | none => [])
  | .whileStmt _ _ b => b.binds n
  | .block _ ss => Stmt.bindsList n ss
  | .switchStmt _ _ cs => Stmt.bindsClauses n cs
  | .exprStmt .. | .returnStmt .. | .breakStmt _ | .continueStmt _ | .empty _ | .throwStmt .. => []
  -- The function's name and its parameters hold no new collection.
  | .funDecl _ name _ params _ b =>
    (if name == n then [false] else []) ++ (params.filter (·.name == n)).map (fun _ => false) ++ b.binds n

def Stmt.bindsList (n : String) : List Stmt → List Bool
  | [] => []
  | s :: ss => s.binds n ++ Stmt.bindsList n ss

def Stmt.bindsClauses (n : String) : List (Option Expr × List Stmt) → List Bool
  | [] => []
  | (_, body) :: cs => Stmt.bindsList n body ++ Stmt.bindsClauses n cs

end

/-- A function with the parameters `params` and the body `body` changes only
collections that nothing else holds: each name whose array, map or set the
body changes is not a parameter, every binding of it in the body makes a new
collection, and the body hands the collection on only in a `return`. Then the
spec's model of a collection as a value is exact. The test is on names, so it
also refuses a second, unrelated variable of the same name in another block
when that one is not such a collection. -/
def Stmt.ownsChanges (params : List String) (body : Stmt) : Bool :=
  body.changed.all fun n =>
    !params.contains n && !(body.binds n).isEmpty && (body.binds n).all id && !body.leaks n

/-- The first borrow implementation accepts only atoms in the callee's map
operations. In particular, evaluating an argument cannot call another function. -/
def Expr.borrowAtom : Expr → Bool
  | .ident .. | .number .. | .bigint .. | .string .. | .bool .. => true
  | _ => false

/-- A value that a borrowing function may compute: an atom or `null`, a
read of a map with `get` or `has`, a field read such as `p.id` or `m.size`,
an element read, or unary and binary operators and `?:` over such values. It
calls no other function, so it cannot change a map. -/
def Expr.borrowValue : Expr → Bool
  | .ident .. | .number .. | .bigint .. | .string .. | .bool .. | .null _ => true
  | .member _ e _ => e.borrowValue
  | .index _ a b => a.borrowValue && b.borrowValue
  | .call _ (.member _ (.ident ..) method) [arg] => (method == "get" || method == "has") && arg.borrowValue
  | .paren _ e | .unary _ _ e => e.borrowValue
  | .binary _ _ a b => a.borrowValue && b.borrowValue
  | .cond _ a b c => a.borrowValue && b.borrowValue && c.borrowValue
  | _ => false

/-- The test of an `if` in a borrowing function: a value that
`borrowValue` accepts, or its negation with `!`. -/
def Expr.borrowTest : Expr → Bool
  | .unary _ .not e => e.borrowValue
  | e => e.borrowValue

mutual
/-- An update of a borrowing function, at the top of its body or inside a
branch or loop: a forwarding call, `set`, `delete`, `throw`, `if` or
`for…of`. -/
def Stmt.borrowBranchUpdate (ps : List String) : Stmt → Bool
  | .exprStmt _ (.call _ (.ident _ _) args) =>
    args.all (fun e => e.borrowAtom || (e.borrowValue && ps.all (fun p => !e.leaks p))) &&
      ps.all fun p => (args.filter (fun e => match e with
        | .ident _ name => name == p
        | _ => false)).length ≤ 1
  | .exprStmt _ (.call _ (.member _ (.ident _ name) method) args) =>
    ps.contains name &&
      ((method == "set" && args.length == 2) || (method == "delete" && args.length == 1)) &&
      args.all (fun e => e.borrowValue && ps.all (fun p => !e.leaks p))
  | .throwStmt _ e => ps.all fun p => !e.leaks p
  -- `break` and `continue` in a loop of the body. A function body cannot
  -- hold either outside a loop, because the parser refuses that.
  | .breakStmt _ | .continueStmt _ => true
  -- `const next = (m.get(k) ?? 0n) + x`: a local that holds a value, which
  -- is not one of the maps.
  | .varDecl _ { name, init := some e, .. } =>
    !ps.contains name && e.borrowValue && ps.all (fun p => !e.leaks p)
  | .ifStmt _ c t e =>
    c.borrowTest && ps.all (fun p => !c.leaks p) && t.borrowBranchUpdate ps &&
      (match e with
        | some e => e.borrowBranchUpdate ps
        | none => true)
  | .forOfStmt _ _ x (.ident _ xs) body =>
    !ps.contains x && !ps.contains xs && body.borrowBranchUpdate ps
  | .block _ ss => Stmt.borrowBranchUpdateList ps ss
  | _ => false

def Stmt.borrowBranchUpdateList (ps : List String) : List Stmt → Bool
  | [] => true
  | s :: ss => s.borrowBranchUpdate ps && Stmt.borrowBranchUpdateList ps ss
end

/-- The shape of an update of the candidate parameters `ps`. A forwarding
call also needs `borrowCallsValid` to establish which arguments change. No
candidate may appear twice among a call's arguments, so one call never
borrows the same map for two parameters. An update may also be a `throw`,
an `if` whose test is a `borrowTest`, or a `for…of` loop, and those hold
updates in turn. -/
def Stmt.borrowUpdate (ps : List String) (s : Stmt) : Bool :=
  s.borrowBranchUpdate ps

/-- An early return of a `void` borrowing function: `if (c) { …; return; }`
with no `else`, where the test and the statements before the `return` are
those that a branch may hold. -/
def Stmt.borrowEarlyReturn (ps : List String) : Stmt → Bool
  | .ifStmt sp c (.block _ ss) none =>
    match ss.getLast? with
    | some (.returnStmt _ none) => (Stmt.ifStmt sp c (.block sp ss.dropLast) none).borrowBranchUpdate ps
    | _ => false
  | .ifStmt _ c (.returnStmt _ none) none => c.borrowTest && ps.all (fun p => !c.leaks p)
  | _ => false

/-- An early return of a borrowing function that returns a value:
`if (c) { …; return e; }` or `if (c) return e;` with no `else`. The test and
the statements before the `return` are those that a branch may hold, and `e`
is a value that a borrowing function may return. -/
def Stmt.borrowEarlyValue (ps : List String) : Stmt → Bool
  | .ifStmt sp c (.block _ ss) none =>
    match ss.getLast? with
    | some (.returnStmt _ (some e)) =>
      e.borrowValue && ps.all (fun p => !e.leaks p) &&
        (Stmt.ifStmt sp c (.block sp ss.dropLast) none).borrowBranchUpdate ps
    | _ => false
  | .ifStmt _ c (.returnStmt _ (some e)) none =>
    c.borrowTest && ps.all (fun p => !c.leaks p) &&
      e.borrowValue && ps.all (fun p => !e.leaks p)
  | _ => false

/-- The statements of a `void` borrowing function with each early return
turned into an `else` that holds the rest of the body. In JS,
`if (c) { a; return; } b` runs `a` and completes when `c` holds, and runs
`b` otherwise, which is what `if (c) { a } else { b }` does. -/
def Stmt.borrowReturns : List Stmt → List Stmt
  | [] => []
  | s :: rest =>
    match s with
    | .ifStmt sp c (.block bs ss) none =>
      match ss.getLast? with
      | some (.returnStmt _ none) =>
        [.ifStmt sp c (.block bs ss.dropLast) (some (.block sp (Stmt.borrowReturns rest)))]
      | _ => s :: Stmt.borrowReturns rest
    | .ifStmt sp c (.returnStmt bs none) none =>
      [.ifStmt sp c (.block bs []) (some (.block sp (Stmt.borrowReturns rest)))]
    | _ => s :: Stmt.borrowReturns rest

/-- The statements of a borrowing function that returns a value, with each
`return e` turned into `r = e`. An early return becomes an `else` that holds
the rest of the body, as in `borrowReturns`, and the body ends with `r = last`
for its final `return last`. So every path that completes normally assigns
`r` last. -/
def Stmt.borrowValueReturns (sp : Span) (r : String) (last : Expr) : List Stmt → List Stmt
  | [] => [.exprStmt sp (.assign sp .assign (.ident sp r) last)]
  | s :: rest =>
    match s with
    | .ifStmt sp c (.block bs ss) none =>
      match ss.getLast? with
      | some (.returnStmt rs (some e)) =>
        [.ifStmt sp c (.block bs (ss.dropLast ++ [.exprStmt rs (.assign rs .assign (.ident rs r) e)]))
          (some (.block sp (Stmt.borrowValueReturns sp r last rest)))]
      | _ => s :: Stmt.borrowValueReturns sp r last rest
    | .ifStmt sp c (.returnStmt rs (some e)) none =>
      [.ifStmt sp c (.block rs [.exprStmt rs (.assign rs .assign (.ident rs r) e)])
        (some (.block sp (Stmt.borrowValueReturns sp r last rest)))]
    | _ => s :: Stmt.borrowValueReturns sp r last rest

mutual
/-- The candidate parameters that an update statement names as changed: the
receiver of `set` or `delete`, or an argument of a forwarding call, in
either branch of an `if` too. -/
def Stmt.borrowTargets (ps : List String) : Stmt → List String
  | .exprStmt _ (.call _ (.member _ (.ident _ name) _) _) => if ps.contains name then [name] else []
  | .exprStmt _ (.call _ (.ident _ _) args) =>
    args.filterMap fun e => match e with
      | .ident _ name => if ps.contains name then some name else none
      | _ => none
  | .ifStmt _ _ t e =>
    t.borrowTargets ps ++ (match e with
      | some e => e.borrowTargets ps
      | none => [])
  | .forOfStmt _ _ _ _ body => body.borrowTargets ps
  | .block _ ss => Stmt.borrowTargetsList ps ss
  | _ => []

def Stmt.borrowTargetsList (ps : List String) : List Stmt → List String
  | [] => []
  | s :: ss => s.borrowTargets ps ++ Stmt.borrowTargetsList ps ss
end

mutual
/-- `return;` turned into `break;`, outside nested loops, whose `break`
would stop only the nested loop. -/
def Stmt.returnsToBreaks : Stmt → Stmt
  | .returnStmt sp none => .breakStmt sp
  | .ifStmt sp c t none => .ifStmt sp c t.returnsToBreaks none
  | .ifStmt sp c t (some e) => .ifStmt sp c t.returnsToBreaks (some e.returnsToBreaks)
  | .block sp ss => .block sp (Stmt.returnsToBreaksList ss)
  | s => s

def Stmt.returnsToBreaksList : List Stmt → List Stmt
  | [] => []
  | s :: ss => s.returnsToBreaks :: Stmt.returnsToBreaksList ss
end

/-- The statements of a `void` function, where a `return;` in a final
`for…of` loop becomes `break;`. Nothing runs after that loop, so stopping
the loop ends the function, as the `return` does in JS. -/
def Stmt.borrowLoopReturns (ss : List Stmt) : List Stmt :=
  match ss.getLast? with
  | some (.forOfStmt sp k x it body) => ss.dropLast ++ [.forOfStmt sp k x it body.returnsToBreaks]
  | _ => ss

/-- A clause of a `switch` declares a local at its top, outside braces. The
clauses share one scope (ECMA-262 §14.12.2, §14.12.4): such a local is in
its temporal dead zone from the start of the case block, and two clauses
may not declare the same name. A name that ends in `'` is one that the
hoisting of a call that can throw made (`Eval.Stmt.hoisted`). JS has no such
name, and only the statement after it, in the same clause, reads it, so it
does not count. -/
def clausesDeclare (clauses : List (Option Expr × List Stmt)) : Bool :=
  clauses.any fun (_, body) => body.any fun
    | .varDecl _ d => !d.name.endsWith "'"
    | .destructure .. | .objectDestructure .. => true
    | _ => false

mutual
/-- Whether `s` holds a `break` outside nested loops. In a `switch` clause
such a `break` ends the `switch`. -/
def Stmt.breaksOut : Stmt → Bool
  | .breakStmt _ => true
  | .ifStmt _ _ t e => t.breaksOut || (match e with
    | some e => e.breaksOut
    | none => false)
  | .block _ ss => Stmt.breaksOutList ss
  | _ => false

def Stmt.breaksOutList : List Stmt → Bool
  | [] => false
  | s :: ss => s.breaksOut || Stmt.breaksOutList ss
end

/-- The statements of a `switch` clause without its final `break;`, or its
final `return;` when `returnOk`. When what is left is one block, the
statements are those of the block. Only the last clause may lack both,
because
any other would fall through to the next. No other `break` may end the
`switch` early. -/
def Stmt.switchClauseBody (returnOk last : Bool) (ss : List Stmt) : Option (List Stmt) := do
  let body ← match ss.getLast? with
    | some (.breakStmt _) => some ss.dropLast
    | some (.returnStmt _ none) => if returnOk then some ss.dropLast else none
    | _ => if last then some ss else none
  -- `case 'a': { … } break;`: the block's statements, whose declarations
  -- stay inside the branch that the clause becomes, as they stay in the
  -- block.
  let body := match body with
    | [.block _ inner] => inner
    | body => body
  if Stmt.breaksOutList body then none else some body

/-- A literal label of a `case`: a string, number, bigint, boolean or
`null`. -/
def Expr.isSwitchLiteral : Expr → Bool
  | .string .. | .number .. | .bigint .. | .bool .. | .null _ => true
  | _ => false

/-- The clauses of `switch (d)` as `if (d === a) { … } else if …`, with a
`default` clause, which must come last, as the final `else`, or none when
no clause does anything. JS evaluates
`d` once and then each label in order until one is strictly equal to it
(ECMA-262 §14.12.4). When `d` and the labels only read values, as a
borrowing function's tests do, evaluating `d` again for each test gives the
same value, so the chain runs the same clause. -/
def Stmt.switchChain (sp : Span) (d : Expr) (returnOk : Bool) :
    List (Option Expr × List Stmt) → Option (Option Stmt)
  | [] => some none
  | [(none, ss)] => do
    let body ← Stmt.switchClauseBody returnOk true ss
    some (if body.isEmpty then none else some (.block sp body))
  | (none, _) :: _ :: _ => none
  -- A case with no statements runs into the next clause, so it runs that
  -- clause's body: `case a: case b: s` becomes
  -- `if (d === a) { s } else if (d === b) { s }`. A test `d === a || d === b`
  -- would say the same, but the translator narrows a tagged union only on a
  -- test of one tag.
  -- Before a `default`, the label adds nothing, because the `default` takes
  -- every value that no later case takes. A label can go only when it is a
  -- literal, as below.
  | (some lab, []) :: next@((some _, _) :: _) => do
    match ← Stmt.switchChain sp d returnOk next with
    | none => if lab.isSwitchLiteral then some none else none
    | some (.ifStmt sp' c t e) =>
      some (some (.ifStmt sp (.binary sp .strictEq d lab) t (some (.ifStmt sp' c t e))))
    | some _ => none
  | (some lab, []) :: next@((none, _) :: _) =>
    if lab.isSwitchLiteral then Stmt.switchChain sp d returnOk next else none
  | (some lab, ss) :: rest => do
    let body ← Stmt.switchClauseBody returnOk rest.isEmpty ss
    let e ← Stmt.switchChain sp d returnOk rest
    -- Trailing clauses that do nothing can go when their label is a
    -- literal: no later clause depends on them, and evaluating a literal
    -- has no effect and cannot throw. Another label stays, because JS
    -- evaluates it when no earlier case matched.
    if body.isEmpty && e.isNone && lab.isSwitchLiteral then some none
    else some (some (.ifStmt sp (.binary sp .strictEq d lab) (.block sp body) e))

/-- The clauses of a `switch` end in a `default` that checks that the cases
cover every member of a union: its first statement, also inside one block,
is `const x: never = …;`. The translator checks the rest (`checksNever`). -/
def Stmt.endsInNeverCheck (cs : List (Option Expr × List Stmt)) : Bool :=
  match cs.getLast? with
  | some (none, body) =>
    let body := match body with
      | [.block _ ss] => ss
      | ss => ss
    match body with
    | .varDecl _ { kind := .const, type := some (.keyword _ "never"), .. } :: _ => true
    | _ => false
  | _ => false

/-- A clause of a `switch` with its final `return;` turned into `break;`.
The two do the same when nothing follows the `switch` in a `void`
function. -/
def Stmt.clauseReturnToBreak (ss : List Stmt) : List Stmt :=
  match ss.getLast? with
  | some (.returnStmt sp none) => ss.dropLast ++ [.breakStmt sp]
  | _ => ss

/-- The statements of a borrowing function with each top-level `switch`
written as an `if` chain (`switchChain`). A `switch` whose `default` checks
exhaustiveness (`endsInNeverCheck`) stays a `switch`, which the translator
reads as a `match` on the tag of a union, so the `default` never runs. In
the last statement of a `void` function its clauses' `return;` becomes
`break;`. A clause of the last statement of
a `void` function may end with `return;`, which ends the function as the end
of the chain does. A `switch` that does not fit stays, and the borrow check
refuses it. -/
def Stmt.borrowSwitches (void : Bool) : List Stmt → List Stmt
  | [] => []
  | s :: rest =>
    let s' := match s with
      | .switchStmt sp d cs =>
        -- The clauses share one scope, so a declaration outside braces
        -- has a temporal dead zone across them and may clash with one of
        -- another clause. Separate branches would lose both, so such a
        -- `switch` stays, and the borrow check refuses it.
        if clausesDeclare cs then s
        else if Stmt.endsInNeverCheck cs then
          if void && rest.isEmpty then
            .switchStmt sp d (cs.map fun (t, ss) => (t, Stmt.clauseReturnToBreak ss))
          else s
        else
        match Stmt.switchChain sp d (void && rest.isEmpty) cs with
        | some (some c) => c
        -- No clause does anything. JS still evaluates `d`, so only a
        -- literal `d` may go.
        | some none => if d.isSwitchLiteral then .block sp [] else s
        | none => s
      | _ => s
    s' :: Stmt.borrowSwitches void rest

/-- The updates of a borrowing function's body and the value it returns.
A `void` function may end with a bare `return`, which the updates leave out.
A function of another return type must end with `return e`, and `e` is the
value. A `return;` in the final loop of a `void` function becomes
`break;` (`borrowLoopReturns`), and a `switch` becomes an `if` chain
(`borrowSwitches`). -/
def Stmt.borrowSplit (ret : Option TypeExpr) : Stmt → Option (List Stmt × Option Expr)
  | .block _ ss =>
    match ret, ss.getLast? with
    | some (.keyword _ "void"), some (.returnStmt _ none) =>
      some (Stmt.borrowLoopReturns (Stmt.borrowSwitches true ss.dropLast), none)
    | some (.keyword _ "void"), _ => some (Stmt.borrowLoopReturns (Stmt.borrowSwitches true ss), none)
    | some _, some (.returnStmt _ (some e)) => some (Stmt.borrowSwitches false ss.dropLast, some e)
    | _, _ => none
  | _ => none

/-- The variable that keeps the value of a borrowing function: `result`,
with as many `_` after it as it takes to be a name that is not a parameter
and that the body does not mention. After a few tries the name may still be
taken, and `borrowCandidate?` then refuses the function. -/
def borrowResultName (params : List String) (body : Stmt) : String :=
  go 8 "result"
where
  go : Nat → String → String
    | 0, s => s
    | n + 1, s => if params.contains s || body.mentions s then go n (s ++ "_") else s

/-- The body that a borrowing function runs. A `void` function runs its
updates, and the caller copies the final maps out of its parameters. A
function that returns `e` assigns `e` to the variable `r` instead, which the
caller binds before the call and reads after it, with the final maps. JS
evaluates `e` after the updates and before the function ends, and so does the
assignment. The function then completes normally, so that no other call of
it gives a value. -/
def Stmt.borrowBody (ret : Option TypeExpr) (r : String) (body : Stmt) : Stmt :=
  match body, body.borrowSplit ret with
  | .block sp _, some (ss, none) => .block sp (Stmt.borrowReturns ss)
  | .block sp _, some (ss, some e) => .block sp (Stmt.borrowValueReturns sp r e ss)
  | _, _ => body

mutual
/-- The variable that the body of a borrowing function that returns a value
assigns its value to: the target of the last statement, or of the last
statement of the `else` that an early return leaves. -/
def Stmt.borrowResult? : Stmt → Option String
  | .block _ ss => Stmt.borrowResultList ss
  | _ => none

def Stmt.borrowResultList : List Stmt → Option String
  | [] => none
  | [.exprStmt _ (.assign _ .assign (.ident _ r) _)] => some r
  | [.ifStmt _ _ _ (some e)] => e.borrowResult?
  | [_] => none
  | _ :: s :: ss => Stmt.borrowResultList (s :: ss)
end

/-- The indices of the parameters whose type is a mutable `Map`. -/
def mapParamIndices (params : List Param) : List Nat :=
  (params.zipIdx.filter fun (p, _) =>
    match p.type with
    | some (.ref _ "Map" [_, _]) => true
    | _ => false).map (·.2)

/-- The names of the parameters at `indices`, in order. -/
def paramNamesAt (params : List Param) (indices : List Nat) : List String :=
  indices.filterMap fun i => (params[i]?).map (·.name)

/-- What the borrow checks read of a statement at the top of a borrowing
body. A `switch` that ends in a check of exhaustiveness, which
`borrowSwitches` keeps, reads as an `if` on its scrutinee that holds the
statements of every clause, so the checks apply to each clause and to the
scrutinee. Any other `switch` that is left did not fit the `if` chain, and
the checks refuse it. -/
def Stmt.borrowView : Stmt → Stmt
  | .switchStmt sp d cs =>
    if Stmt.endsInNeverCheck cs then .ifStmt sp d (.block sp (cs.flatMap (·.2))) none
    else .switchStmt sp d cs
  | s => s

/-- A statement that may stand at the top of the body of a borrowing
function. `returns` says whether the function returns a value. -/
def Stmt.borrowTop (ps : List String) (returns : Bool) (s : Stmt) : Bool :=
  s.borrowView.borrowUpdate ps || (!returns && s.borrowEarlyReturn ps) || (returns && s.borrowEarlyValue ps)

/-- The candidate map parameters for copy-out, in parameter order. Every
mutable `Map` parameter must be changed by some statement, and every
statement must change only candidates. Forwarded calls still need the
callee-index check in `borrowParam?` before this becomes a signature. -/
def borrowCandidate? (params : List Param) (ret : Option TypeExpr) (body : Stmt) : Option (List Nat) := do
  let (ss, value) ← body.borrowSplit ret
  let is := mapParamIndices params
  let ps := paramNamesAt params is
  if is.isEmpty || params.any (·.optional) || ss.isEmpty || !(ss.all (·.borrowTop ps value.isSome)) ||
      !(ps.all fun p => ss.any fun s => (s.borrowView.borrowTargets ps).contains p) ||
      !(value.all fun e => e.borrowValue && ps.all (fun p => !e.leaks p)) ||
      (value.isSome && (let r := borrowResultName (params.map (·.name)) body
        params.any (·.name == r) || body.mentions r)) then none
  else some is

mutual
/-- A forwarded call changes a candidate parameter only when it occurs at
one of the checked callee's borrowed argument indices, and every such index
holds a candidate, inside branches and loops too. No parameter may hide
the callee. A call of a
function that borrows nothing may not pass a candidate: such a call matters
only when it throws, and the throw ends the caller's call too. -/
def Stmt.borrowCallsValid (borrows : List (String × List Nat)) (params : List String)
    (ps : List String) : Stmt → Bool
  | .exprStmt _ (.call _ (.ident _ name) args) =>
    !params.contains name &&
      match borrows.lookup name with
      | some is =>
        (is.all fun i => match args[i]? with
          | some (.ident _ actual) => ps.contains actual
          | _ => false) &&
        (args.zipIdx.all fun (a, j) => match a with
          | .ident _ x => !ps.contains x || is.contains j
          | _ => true)
      | none => args.all fun a => match a with
          | .ident _ x => !ps.contains x
          | _ => true
  | .ifStmt _ _ t e =>
    t.borrowCallsValid borrows params ps && (match e with
      | some e => e.borrowCallsValid borrows params ps
      | none => true)
  | .forOfStmt _ _ _ _ body => body.borrowCallsValid borrows params ps
  | .block _ ss => Stmt.borrowCallsValidList borrows params ps ss
  | _ => true

def Stmt.borrowCallsValidList (borrows : List (String × List Nat)) (params : List String)
    (ps : List String) : List Stmt → Bool
  | [] => true
  | s :: ss => s.borrowCallsValid borrows params ps && Stmt.borrowCallsValidList borrows params ps ss
end

/-- The map parameters whose final values a normal completion copies out.
Every forwarded call must use an already checked borrowing signature. -/
def borrowParam? (borrows : List (String × List Nat)) (params : List Param)
    (ret : Option TypeExpr) (body : Stmt) : Option (List Nat) := do
  let is ← borrowCandidate? params ret body
  let ps := paramNamesAt params is
  let (ss, _) ← body.borrowSplit ret
  if ss.all (·.borrowView.borrowCallsValid borrows (params.map (·.name)) ps) then some is else none

/-- The borrowed variables of a call: the identifier at each borrowed index,
with its span. -/
def borrowTargetsAt (args : List Expr) (is : List Nat) : Option (List (Span × String)) :=
  is.mapM fun i => match (args[i]? : Option Expr) with
    | some (Expr.ident ms map) => some (ms, map)
    | _ => none

/-- The arguments of a call at the indices that it does not borrow. -/
def argsExcept (args : List Expr) (is : List Nat) : List Expr :=
  (args.zipIdx.filter fun (_, j) => !is.contains j).map (·.1)

mutual
/-- Replace a checked borrow statement by mutation markers for the existing
ownership test, inside `if` statements, `for…of` loops and blocks too. Every
other mention of a borrowing function is refused here, so nested calls
cannot bypass the check on the caller's source. A call that passes the same
variable at two borrowed indices is refused, because the two parameters
would share one map. -/
def Stmt.borrowMarkers (borrows : List (String × List Nat)) (s : Stmt) : Option Stmt :=
  match s with
  | .exprStmt sp (.call cs (.ident ns fn) args) =>
    match borrows.lookup fn with
    | some is => do
      let targets ← borrowTargetsAt args is
      let others := argsExcept args is
      if !decide (targets.map (·.2)).Nodup || targets.any (fun (_, map) => others.any (·.leaks map)) then none
      else some (.block sp (targets.map fun (ms, map) =>
        .exprStmt sp (.call cs (.member ns (.ident ms map) "delete") others)))
    | none => if borrows.any (fun b => s.mentions b.1) then none else some s
  -- `const v = f(m, x)`, where `f` returns a value too: the markers, then
  -- `v` holds the other arguments, which is all that it may hold of the
  -- caller's collections.
  | .varDecl sp d =>
    match d.init with
    | some (.call cs (.ident ns fn) args) =>
      match borrows.lookup fn with
      | some is => do
        let targets ← borrowTargetsAt args is
        let others := argsExcept args is
        if !decide (targets.map (·.2)).Nodup || targets.any (fun (_, map) => others.any (·.leaks map)) ||
            borrows.any (fun b => others.any (fun e => (Stmt.exprStmt sp e).mentions b.1)) then none
        else some (.block sp (targets.map (fun (ms, map) =>
            .exprStmt sp (.call cs (.member ns (.ident ms map) "delete") others)) ++
          [.varDecl sp { d with init := some (.array cs others) }]))
      | none => if borrows.any (fun b => s.mentions b.1) then none else some s
    | _ => if borrows.any (fun b => s.mentions b.1) then none else some s
  | .ifStmt sp c t e =>
    if borrows.any (fun b => (Stmt.exprStmt sp c).mentions b.1) then none
    else do
      let t ← t.borrowMarkers borrows
      match e with
      | some e => return .ifStmt sp c t (some (← e.borrowMarkers borrows))
      | none => return .ifStmt sp c t none
  | .forOfStmt sp k x it body =>
    if borrows.any (fun b => (Stmt.exprStmt sp it).mentions b.1) then none
    else return .forOfStmt sp k x it (← body.borrowMarkers borrows)
  | .block sp ss => return .block sp (← Stmt.borrowMarkersList borrows ss)
  | _ => if borrows.any (fun b => s.mentions b.1) then none else some s

def Stmt.borrowMarkersList (borrows : List (String × List Nat)) : List Stmt → Option (List Stmt)
  | [] => some []
  | s :: ss => return (← s.borrowMarkers borrows) :: (← Stmt.borrowMarkersList borrows ss)
end

/-- The body with each checked borrow statement replaced by its markers. -/
def Stmt.borrowOwnershipBody (borrows : List (String × List Nat)) (body : Stmt) : Option Stmt :=
  match body with
  | .block sp ss => return .block sp (← Stmt.borrowMarkersList borrows ss)
  | _ => if borrows.any (fun b => body.mentions b.1) then none else some body

/-- The interpreter and translator share this source-level ownership guard.
The marker makes a borrowed argument count as changed, but not as an alias
that escapes the call. It retains the other arguments so collections that
they hold still fail the ordinary leak test. -/
def Stmt.ownsChangesBorrow (borrows : List (String × List Nat)) (params : List String) (body : Stmt) : Bool :=
  (body.borrowOwnershipBody borrows).any (Stmt.ownsChanges params)

/-- `s` declares a `const` that a statement of `rest` assigns. In JS that
assignment throws a `TypeError` (ECMA-262 §9.1.1.1.5), so the spec gives no
value for such a block, and the translator refuses it. -/
def Stmt.constAssignedIn (s : Stmt) (rest : List Stmt) : Bool :=
  match s with
  | .varDecl _ d => d.kind == .const && Stmt.assignsList d.name rest
  | .destructure _ kind p _ _ => kind == .const && p.names.any (Stmt.assignsList · rest)
  | .objectDestructure _ kind p _ _ => kind == .const && p.objectBindingNames.any (Stmt.assignsList · rest)
  | _ => false

/-- Only a declaration can be a `const` that a later statement assigns. -/
@[simp] theorem Stmt.constAssignedIn_exprStmt : (Stmt.exprStmt sp e).constAssignedIn rest = false := rfl
@[simp] theorem Stmt.constAssignedIn_returnStmt : (Stmt.returnStmt sp e).constAssignedIn rest = false := rfl
@[simp] theorem Stmt.constAssignedIn_ifStmt : (Stmt.ifStmt sp t a b).constAssignedIn rest = false := rfl
@[simp] theorem Stmt.constAssignedIn_forOfStmt : (Stmt.forOfStmt sp k x it b).constAssignedIn rest = false := rfl
@[simp] theorem Stmt.constAssignedIn_forOfPattern : (Stmt.forOfPattern sp k p it b).constAssignedIn rest = false := rfl
@[simp] theorem Stmt.constAssignedIn_forStmt : (Stmt.forStmt sp i t u b).constAssignedIn rest = false := rfl
@[simp] theorem Stmt.constAssignedIn_whileStmt : (Stmt.whileStmt sp t b).constAssignedIn rest = false := rfl
@[simp] theorem Stmt.constAssignedIn_block : (Stmt.block sp ss).constAssignedIn rest = false := rfl
@[simp] theorem Stmt.constAssignedIn_breakStmt : (Stmt.breakStmt sp).constAssignedIn rest = false := rfl
@[simp] theorem Stmt.constAssignedIn_continueStmt : (Stmt.continueStmt sp).constAssignedIn rest = false := rfl
@[simp] theorem Stmt.constAssignedIn_empty : (Stmt.empty sp).constAssignedIn rest = false := rfl
@[simp] theorem Stmt.constAssignedIn_switchStmt : (Stmt.switchStmt sp d cs).constAssignedIn rest = false := rfl
@[simp] theorem Stmt.constAssignedIn_throwStmt : (Stmt.throwStmt sp e).constAssignedIn rest = false := rfl
@[simp] theorem Stmt.constAssignedIn_funDecl : (Stmt.funDecl sp n tps ps rt b).constAssignedIn rest = false := rfl

@[simp] theorem Stmt.constAssignedIn_nil (s : Stmt) : s.constAssignedIn [] = false := by
  cases s <;> simp [Stmt.constAssignedIn, Stmt.assignsList]

/-- A property of an interface. -/
structure Field where
  span : Span
  readonly : Bool
  name : String
  optional : Bool
  type : TypeExpr

/-- A member of a string enum: `Name = "value"`. -/
structure EnumMember where
  span : Span
  name : String
  value : String
deriving DecidableEq

/-- A method of an ordinary class. -/
structure ClassMethod where
  span : Span
  name : String
  params : List Param
  returnType : Option TypeExpr
  body : Stmt

/-- One member of an ordinary class, retained in source order. -/
inductive ClassMember where
  | field (field : Field)
  | ctor (params : List CtorParam) (body : Stmt)
  | method (method : ClassMethod)

def ClassMember.isCtor : ClassMember → Bool
  | .ctor .. => true
  | _ => false

/-- An ordinary class retained for the elaborator, which lowers it before
interpretation and translation. -/
structure ClassDecl where
  span : Span
  exported : Bool
  name : String
  members : List ClassMember

/-- One name of `import { a, type B } from "./x.ts"`. `typeOnly` is true for
`type B`, and for every name of `import type { … }`. `alias` is the name
after `as`: in an import, the name that the file binds to what the other file
exports as `name`; in an export list, the name that the file exports `name`
as. -/
structure ImportName where
  span : Span
  typeOnly : Bool
  name : String
  alias : Option String := none
deriving DecidableEq

/-- The name after `as`, or the name itself without `as`: what an import
binds, or what an export list exports. -/
def ImportName.binding (n : ImportName) : String := n.alias.getD n.name

/-- Parameters, the super message, and an optional literal assignment to
the runtime name property of an error. -/
abbrev ErrorCtor := List CtorParam × Expr × Option String

inductive Decl where
  /-- `import { a, b } from "source"`: named imports from another file. -/
  | «import» (span : Span) (names : List ImportName) (source : String)
  /-- `export { a, type B }`, which exports declarations of the file, or
  `export { a } from "source"`, which exports names of another file. -/
  | exports (span : Span) (names : List ImportName) (source : Option String)
  /-- `body` is a `block`. `typeParams` are the names in `<A, B>` after the
  name of a generic function. -/
  | function (span : Span) (exported : Bool) (name : String) (typeParams : List String) (params : List Param)
      (returnType : Option TypeExpr) (body : Stmt)
  /-- `typeParams` are the names in `<A, B>` after the name of a generic
  interface, as for a type alias and a function. -/
  | interface (span : Span) (exported : Bool) (name : String) (typeParams : List String) (fields : List Field)
  | typeAlias (span : Span) (exported : Bool) (name : String) (typeParams : List String) (type : TypeExpr)
  /-- `enum Name { A = "a", B = "b" }`: an enum whose members are strings. -/
  | enum (span : Span) (exported : Bool) (name : String) (members : List EnumMember)
  | classDecl (decl : ClassDecl)
  /-- `class Name extends Error { constructor(params) { super(message); } }`,
  an error class (ECMA-262 §15.7, and §20.5.1 for `Error`). Its fields are
  the `readonly` parameters of its constructor and its optional runtime name.
  Without a constructor (`ctor`
  is none), `new Name(m)` makes an error with the message `m`, as
  `new Error(m)` does. -/
  | errorClass (span : Span) (exported : Bool) (name : String) (ctor : Option ErrorCtor)
  | exportedVar (span : Span) (decl : VarDecl)
  | stmt (stmt : Stmt)

structure Module where
  decls : List Decl

-- These types have decidable equality. The ones that hold lists of
-- themselves get theirs in `Equality.lean`, because Lean cannot derive it.
deriving instance DecidableEq for BinOp
deriving instance DecidableEq for UnaryOp
deriving instance DecidableEq for UpdateOp
deriving instance DecidableEq for AssignOp
deriving instance DecidableEq for LitType
deriving instance DecidableEq for PropKey
deriving instance DecidableEq for VarKind

end tolean.TypeScript.Syntax

namespace tolean.TypeScript.Syntax

open tolean

def TypeExpr.span : TypeExpr → Span
  | .keyword s _ | .null s | .literal s _ | .ref s _ _ | .array s _ | .indexed s _ _ | .union s _ | .paren s _
  | .tuple s _ _ | .object s _ | .predicate s _ _ | .function s _ _ => s

def Expr.span : Expr → Span
  | .regexp s .. => s
  | .ident s _ | .number s _ | .bigint s _ | .string s _ | .bool s _ | .null s | .array s _
  | .object s _ | .paren s _ | .member s _ _ | .optMember s _ _ | .index s _ _ | .optIndex s _ _ | .call s _ _ | .this s | .unary s _ _
  | .prefix s _ _ | .postfix s _ _ | .binary s _ _ _ | .cond s _ _ _ | .assign s _ _ _
  | .arrow s _ _ _ | .arrowBlock s _ _ _ | .asConst s _ | .satisfies s _ _ | .new s _ _ _ | .spread s _ => s

def Stmt.span : Stmt → Span
  | .varDecl s _ | .destructure s _ _ _ _ | .objectDestructure s _ _ _ _ | .exprStmt s _ | .returnStmt s _ | .ifStmt s _ _ _ | .forOfStmt s _ _ _ _
  | .forOfPattern s _ _ _ _
  | .forStmt s _ _ _ _ | .whileStmt s _ _ | .block s _ | .breakStmt s | .continueStmt s | .empty s | .switchStmt s _ _
  | .throwStmt s _ | .tryCatch s _ _ _ | .funDecl s _ _ _ _ _ => s

mutual

/-- `e` has no `<` or `<<` operator. -/
def Expr.lessFree : Expr → Bool
  | .regexp .. => true
  | .binary _ op l r => op != .lt && op != .shl && l.lessFree && r.lessFree
  | .array _ es => Expr.lessFreeList es
  | .object _ ps => Property.lessFreeList ps
  | .paren _ e | .member _ e _ | .optMember _ e _ | .unary _ _ e | .prefix _ _ e | .postfix _ _ e =>
    e.lessFree
  | .index _ a b | .optIndex _ a b | .assign _ _ a b => a.lessFree && b.lessFree
  | .call _ c args => c.lessFree && Expr.lessFreeList args
  | .cond _ a b c => a.lessFree && b.lessFree && c.lessFree
  -- What the parser checks after an arrow is what it checks after its body.
  | .arrow _ _ _ body => body.lessFree
  | .arrowBlock .. => false
  -- A `<` in the type reads type arguments, which the parser checks itself.
  | .asConst _ e | .satisfies _ e _ => e.lessFree
  | .spread _ e => e.lessFree
  -- The type arguments are a group that the parser reads itself.
  | .new _ _ _ args => Expr.lessFreeList args
  | .ident .. | .number .. | .bigint .. | .string .. | .bool .. | .null _ | .this _ => true

def Expr.lessFreeList : List Expr → Bool
  | [] => true
  | e :: es => e.lessFree && Expr.lessFreeList es

def Property.lessFreeList : List Property → Bool
  | [] => true
  | .shorthand .. :: ps => Property.lessFreeList ps
  | .keyValue _ _ v :: ps | .spread _ v :: ps => v.lessFree && Property.lessFreeList ps

end

mutual

/-- `e` has no `in` operator outside parentheses, `{ … }`, the arguments of a
call, an index and the middle of a conditional. ECMA-262 reads the
declaration at the start of a counted `for` this way (§14.7.4, the `[~In]`
parameter), so that an `in` after the declaration starts a `for … in` loop.
ECMA-262 also allows an `in` inside `[ … ]` there, but `tsc` does not, so
`e` has none there either. -/
def Expr.inFree : Expr → Bool
  | .regexp .. => true
  | .binary _ op l r => op != .«in» && l.inFree && r.inFree
  | .cond _ test _ ifFalse => test.inFree && ifFalse.inFree
  | .assign _ _ target value => target.inFree && value.inFree
  | .array _ es => Expr.inFreeList es
  | .member _ e _ | .optMember _ e _ | .index _ e _ | .optIndex _ e _ | .call _ e _ | .unary _ _ e | .prefix _ _ e
  | .postfix _ _ e | .arrow _ _ _ e | .asConst _ e | .satisfies _ e _ | .spread _ e => e.inFree
  | .arrowBlock .. => true
  | .ident .. | .number .. | .bigint .. | .string .. | .bool .. | .null _ | .this _ | .object .. | .paren ..
  | .new .. => true

def Expr.inFreeList : List Expr → Bool
  | [] => true
  | e :: es => e.inFree && Expr.inFreeList es

end

/-- The value of `d` has no `in` where `Expr.inFree` finds one. -/
def VarDecl.inFree (d : VarDecl) : Bool :=
  match d.init with
  | some e => e.inFree
  | none => true

/-- A `break`. -/
def Stmt.isBreak : Stmt → Bool
  | .breakStmt _ => true
  | _ => false

def Decl.span : Decl → Span
  | .import s .. | .exports s .. | .function s .. | .interface s .. | .typeAlias s .. | .enum s .. | .errorClass s .. | .exportedVar s _ => s
  | .classDecl d => d.span
  | .stmt st => st.span

/-- `e` reads a property after a `?.`, through property reads and not
through parentheses, as `a?.b` and `a?.b.c` do. A property read of such an
`e` is a part of the same optional chain (ECMA-262 §13.3.9), so it is
skipped too where the `?.` meets `null` or `undefined`. -/
def Expr.optSpine : Expr → Bool
  | .optMember .. | .optIndex .. => true
  | .member _ o _ => o.optSpine
  | _ => false

/-- An optional chain that reads `path` from `base`, the first property after
a `?.`: `a?.b.c` reads `[b, c]` from `a`. -/
def Expr.optChain? : Expr → Option (Expr × List String)
  | .optMember _ base f => some (base, [f])
  | .member _ o f => (o.optChain?).map fun (b, fs) => (b, fs ++ [f])
  | _ => none

/-- `e` without the parentheses around it. -/
def Expr.stripParens : Expr → Expr
  | .paren _ inner => inner.stripParens
  | e => e

/-- Stripping parentheses does not grow an expression, so a function that
matches on `e.stripParens` may recurse on a part of what it finds. -/
theorem Expr.sizeOf_stripParens_le (e : Expr) : sizeOf e.stripParens ≤ sizeOf e := by
  unfold Expr.stripParens
  split
  · rename_i s inner
    have := Expr.sizeOf_stripParens_le inner
    simp only [Expr.paren.sizeOf_spec]
    omega
  · exact Nat.le_refl _
termination_by sizeOf e

end tolean.TypeScript.Syntax
