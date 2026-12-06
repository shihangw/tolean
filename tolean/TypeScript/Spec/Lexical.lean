import tolean.TypeScript.Syntax.Ast

/-!
Where a local function finds the names that it reads.

JS resolves each name in a local function's body in the scope where the
function stands (ECMA-262 §9.1.2.1 and §10.2.11). The interpreter in
`Spec/Eval.lean` keeps one list of variables, and a call of a local function
finds the variables that its body names in the caller's list (`captures`).
The two agree unless a binding between the function and the call hides one
of those names, or the call is in another local function whose frame left
the name out ([#476](https://github.com/shihangw/tolean/issues/476)).

`hazard` walks a function of the module once. It numbers every binding, and
it follows the list of variables that the interpreter builds. At each call
of a local function, it compares the variable that the call finds for each
name the function reads from outside with the binding that the function's
own scope gives that name. The walk also refuses a use of a local function
other than a call, because then a closure moves away from its scope.

When some call disagrees, the interpreter runs the function that `renamed`
gives instead. It renames every binding to `n#i`, which no source name can
be, because `#` is not part of an identifier. Then no two bindings share a
name, so the variable that a call finds by name is the binding of the
function's scope, or none, and a name of the module is never hidden. When
every call agrees, the interpreter runs the function as written. The
translator refuses a function for which `hazard` holds, so the proof of the
translator never meets the renamed function.

An arrow function that a call of a named function passes is a function
value (plan step 33). It holds a copy of the variables it reads
(`Eval.fnValue`). `markStmt` marks every such arrow function in the body that
`Eval.preparedBody` gives, and the renamed function keeps the mark. The walk
flags a function value that reads a name in its temporal dead zone, because
the copy would miss it and a name of the module could answer instead. The copy
is exact only when no binding that it holds ever changes, so the walk also
collects the bindings that the function assigns. When a function value reads
one of them (`unstable`), the interpreter gives no value for the function.
-/
namespace tolean.TypeScript.Lexical

open tolean.TypeScript.Syntax

/-- The names that a statement of a block declares in the whole block. -/
def declared : Stmt → List String
  | .varDecl _ d => [d.name]
  | .destructure _ _ p _ _ => p.names
  | .objectDestructure _ _ p _ _ => p.objectBindingNames
  | .funDecl _ name .. => [name]
  | _ => []

/-- The local functions that a statement of a block declares. -/
def declaredFuns : Stmt → List String
  | .funDecl _ name .. => [name]
  | _ => []

/-! ### Finding a call that disagrees -/

/-- The state of the walk. Each binding is a number. `frees` gives each local
function the names that its body reads from outside, each with the binding
that its scope gives the name, or none for a name of the module. `refs`
collects the names that the current function reads. -/
structure St where
  next : Nat := 0
  frees : List (Nat × List (String × Option Nat)) := []
  funs : List Nat := []
  refs : List (String × Option Nat) := []
  hazard : Bool := false
  /-- The bindings that a function value reads from outside its body. -/
  fnReads : List Nat := []
  /-- The bindings that the function assigns somewhere. -/
  written : List Nat := []
  /-- How many function values the walk is inside. -/
  fnDepth : Nat := 0

abbrev M := StateM St

def flag : M Unit := modify fun s => { s with hazard := true }

/-- A new binding for each of `ns`, in front of `sc`. -/
def bindAll (sc : List (String × Nat)) : List String → M (List (String × Nat))
  | [] => pure sc
  | n :: ns => do
    let s ← get
    set { s with next := s.next + 1 }
    bindAll ((n, s.next) :: sc) ns

/-- The binding of each of `ns` in `sc`, as variables in front of others. -/
def pairs (sc : List (String × Nat)) (ns : List String) : List (String × Nat) :=
  (ns.filterMap fun n => (sc.lookup n).map (n, ·)).reverse

def isFun (s : St) : Option Nat → Bool
  | some i => s.funs.contains i
  | none => false

/-- Inside a function value, a name whose binding is not among the variables
yet is in its temporal dead zone where the function value is made. The
function value holds no copy of it, and a name of the module could answer the
read instead, so the walk flags it, and the interpreter runs the renamed
function, where the read gives no value. -/
def tdz (s : St) (sc dyn : List (String × Nat)) (n : String) : M Unit :=
  if s.fnDepth > 0 && (sc.lookup n).isSome && sc.lookup n != dyn.lookup n then flag else pure ()

/-- A read of `n` other than a call. It must not find a local function. -/
def read (sc dyn : List (String × Nat)) (n : String) : M Unit := do
  let s ← get
  set { s with refs := (n, sc.lookup n) :: s.refs }
  if isFun s (sc.lookup n) || isFun s (dyn.lookup n) then flag
  tdz s sc dyn n

/-- A call of `n`. When either the scope or the variables give a local
function, both must give the same one, and each name that its body reads
from outside must find, among the variables, the binding that its scope
gives the name, or nothing for a name of the module. -/
def call (sc dyn : List (String × Nat)) (n : String) : M Unit := do
  let s ← get
  let lex := sc.lookup n
  set { s with refs := (n, lex) :: s.refs }
  tdz s sc dyn n
  if isFun s lex || isFun s (dyn.lookup n) then
    if lex != dyn.lookup n then flag
    else match lex with
      | some f => match s.frees.lookup f with
        | some xs => unless xs.all (fun x => dyn.lookup x.1 == x.2) do flag
        | none => pure ()
      | none => pure ()

/-- An assignment to `target`: each binding in `sc` whose name the target
mentions counts as written. A target such as `o.f` writes no binding, so this
counts more than JS writes, which only refuses more. -/
def write (sc : List (String × Nat)) (target : Expr) : M Unit :=
  modify fun s => { s with written := (sc.filter fun p => target.mayHold (· == p.1)).map (·.2) ++ s.written }

/-- The walk is about to enter an arrow function that the program passes to
a named function, which makes a function value (`Eval.fnValue`). The
function value copies the variables it reads, so the walk notes the reads
(`leaveFn`) and the reads in the temporal dead zone (`tdz`). -/
def enterFn : M (Nat × List (String × Option Nat)) := do
  let s ← get
  set { s with refs := [], fnDepth := s.fnDepth + 1 }
  pure (s.next, s.refs)

/-- The walk has left such an arrow function, which started at the binding
`start`: the bindings older than `start` that it read are captures. -/
def leaveFn (start : Nat) (saved : List (String × Option Nat)) : M Unit := do
  let s ← get
  let outer := s.refs.filterMap fun r => match r.2 with
    | some i => if i < start then some i else none
    | none => none
  set { s with refs := s.refs ++ saved, fnReads := outer ++ s.fnReads, fnDepth := s.fnDepth - 1 }

/-- An arrow function: its own parameters, then its body. -/
def isArrow : Expr → Bool
  | .arrow .. | .arrowBlock .. => true
  | _ => false

mutual

def expr (sc dyn : List (String × Nat)) : Expr → M Unit
  | .ident _ n => read sc dyn n
  | .new _ c _ args => do read sc dyn c; exprs sc dyn args
  | .array _ es => exprs sc dyn es
  | .object _ ps => props sc dyn ps
  | .paren _ e => expr sc dyn e
  | .member _ e _ => expr sc dyn e
  | .optMember _ e _ => expr sc dyn e
  | .index _ a b => do expr sc dyn a; expr sc dyn b
  | .optIndex _ a b => do expr sc dyn a; expr sc dyn b
  | .call _ (.ident _ n) args => do fnArgs sc dyn args; call sc dyn n
  | .call _ c args => do expr sc dyn c; exprs sc dyn args
  | .unary _ _ e => expr sc dyn e
  | .prefix _ _ e => do expr sc dyn e; write sc e
  | .postfix _ _ e => do expr sc dyn e; write sc e
  | .binary _ _ a b => do expr sc dyn a; expr sc dyn b
  | .cond _ a b c => do expr sc dyn a; expr sc dyn b; expr sc dyn c
  | .assign _ _ a b => do expr sc dyn a; expr sc dyn b; write sc a
  -- A callback runs in front of all the variables of its caller.
  | .arrow _ _ params body => do
    let ns := params.flatMap Param.boundNames
    let sc' ← bindAll sc ns
    expr sc' (pairs sc' ns ++ dyn) body
  | .arrowBlock _ _ params body => do
    let ns := params.flatMap Param.boundNames
    let sc' ← bindAll sc ns
    let _ ← stmt sc' (pairs sc' ns ++ dyn) body
  | .asConst _ e => expr sc dyn e
  | .satisfies _ e _ => expr sc dyn e
  | .spread _ e => expr sc dyn e
  | .number .. => pure ()
  | .bigint .. => pure ()
  | .string .. => pure ()
  | .regexp .. => pure ()
  | .bool .. => pure ()
  | .null _ => pure ()
  | .this _ => pure ()
termination_by x => sizeOf x

def exprs (sc dyn : List (String × Nat)) : List Expr → M Unit
  | [] => pure ()
  | e :: es => do expr sc dyn e; exprs sc dyn es
termination_by x => sizeOf x

/-- The arguments of a call of a named function. An arrow function among
them becomes a function value. -/
def fnArgs (sc dyn : List (String × Nat)) : List Expr → M Unit
  | [] => pure ()
  | e :: es => do
    if isArrow e then
      let (start, saved) ← enterFn
      expr sc dyn e
      leaveFn start saved
    else expr sc dyn e
    fnArgs sc dyn es
termination_by x => sizeOf x

def props (sc dyn : List (String × Nat)) : List Property → M Unit
  | [] => pure ()
  | .shorthand _ n :: ps => do read sc dyn n; props sc dyn ps
  | .keyValue _ _ v :: ps => do expr sc dyn v; props sc dyn ps
  | .spread _ v :: ps => do expr sc dyn v; props sc dyn ps
termination_by x => sizeOf x

/-- A statement, with the scope `sc` and the variables `dyn` before it. It
gives the variables after it. -/
def stmt (sc dyn : List (String × Nat)) : Stmt → M (List (String × Nat))
  | .varDecl _ ⟨_, name, _, init⟩ => do
    match init with
    | some e => expr sc dyn e
    | none => pure ()
    pure (pairs sc [name] ++ dyn)
  | .destructure _ _ p _ e => do expr sc dyn e; pure (pairs sc p.names ++ dyn)
  | .objectDestructure _ _ p _ e => do expr sc dyn e; pure (pairs sc p.objectBindingNames ++ dyn)
  | .exprStmt _ e => do expr sc dyn e; pure dyn
  | .throwStmt _ e => do expr sc dyn e; pure dyn
  | .returnStmt _ e => do
    match e with
    | some e => expr sc dyn e
    | none => pure ()
    pure dyn
  | .ifStmt _ t a b => do
    expr sc dyn t
    let _ ← stmt sc dyn a
    match b with
    | some b => let _ ← stmt sc dyn b
    | none => pure ()
    pure dyn
  | .forOfStmt _ _ x it b => do
    expr sc dyn it
    let sc' ← bindAll sc [x]
    let _ ← stmt sc' (pairs sc' [x] ++ dyn) b
    pure dyn
  | .forOfPattern _ _ p it b => do
    expr sc dyn it
    let sc' ← bindAll sc p.names
    let _ ← stmt sc' (pairs sc' p.names ++ dyn) b
    pure dyn
  | .forStmt _ init t u b => do
    let (sc', dyn') ← match init with
      | none => pure (sc, dyn)
      | some ⟨_, name, _, init⟩ => do
        let sc' ← bindAll sc [name]
        match init with
        | some e => expr sc' dyn e
        | none => pure ()
        pure (sc', pairs sc' [name] ++ dyn)
    match t with
    | some t => expr sc' dyn' t
    | none => pure ()
    match u with
    | some u => expr sc' dyn' u
    | none => pure ()
    let _ ← stmt sc' dyn' b
    pure dyn
  | .whileStmt _ t b => do
    expr sc dyn t
    let _ ← stmt sc dyn b
    pure dyn
  | .block _ ss => do
    let sc' ← bindAll sc (ss.flatMap declared)
    modify fun s => { s with funs := (pairs sc' (ss.flatMap declaredFuns)).map (·.2) ++ s.funs }
    let _ ← stmts sc' dyn ss
    pure dyn
  | .switchStmt _ d cs => do
    expr sc dyn d
    let sc' ← bindAll sc (cs.flatMap fun c => c.2.flatMap declared)
    modify fun s => { s with
      funs := (pairs sc' (cs.flatMap fun c => c.2.flatMap declaredFuns)).map (·.2) ++ s.funs }
    clauses sc' dyn cs
    pure dyn
  | .tryCatch _ b x h => do
    let _ ← stmt sc dyn b
    let sc' ← bindAll sc [x]
    let _ ← stmt sc' (pairs sc' [x] ++ dyn) h
    pure dyn
  -- The body of a local function runs in front of the variables of its
  -- caller that it mentions (`Eval.captures`). The names it reads from
  -- outside are those whose binding is older than its parameters.
  | .funDecl _ name _ params _ body => do
    let dyn' := pairs sc [name] ++ dyn
    let names := params.map (·.name)
    let start := (← get).next
    let saved := (← get).refs
    modify fun s => { s with refs := [] }
    let sc' ← bindAll sc names
    let frame := dyn'.filter fun p => body.mentions p.1 && !names.contains p.1
    let _ ← stmt sc' (pairs sc' names ++ frame) body
    let s ← get
    let frees := s.refs.filter fun r => match r.2 with
      | some i => decide (i < start)
      | none => true
    let fs := match sc.lookup name with
      | some f => (f, frees) :: s.frees
      | none => s.frees
    set { s with refs := s.refs ++ saved, frees := fs }
    pure dyn'
  | .breakStmt _ => pure dyn
  | .continueStmt _ => pure dyn
  | .empty _ => pure dyn
termination_by x => sizeOf x

def stmts (sc dyn : List (String × Nat)) : List Stmt → M Unit
  | [] => pure ()
  | s :: ss => do
    let dyn ← stmt sc dyn s
    stmts sc dyn ss
termination_by x => sizeOf x

def clauses (sc dyn : List (String × Nat)) : List (Option Expr × List Stmt) → M Unit
  | [] => pure ()
  | (t, ss) :: cs => do
    match t with
    | some t => expr sc dyn t
    | none => pure ()
    stmts sc dyn ss
    clauses sc dyn cs
termination_by x => sizeOf x

end

/-- The walk over `body`, the body of a function with the parameters `params`. -/
def walk (params : List String) (body : Stmt) : St :=
  let run : M Unit := do
    let sc ← bindAll [] params
    let _ ← stmt sc (pairs sc params) body
  (run.run {}).2

/-- Some function value in `body` reads a binding that the function assigns
somewhere. A function value holds a copy of what it reads (`Eval.fnValue`),
which is exact only when the binding never changes. -/
def unstable (params : List String) (body : Stmt) : Bool :=
  let s := walk params body
  s.fnReads.any s.written.contains

/-- The interpreter cannot run `body`, the body of a function with the
parameters `params`, as written: some call of a local function would find a
name in another binding than the local function's own scope gives it, a
function value reads a name in its temporal dead zone, or a function value
reads a binding that the function assigns (`unstable`). -/
def hazard (params : List String) (body : Stmt) : Bool :=
  (walk params body).hazard || unstable params body

/-! ### The renamed function -/

/-- The name of the binding numbered `i` of the source name `n`. -/
def fresh (n : String) (i : Nat) : String := n ++ "#" ++ toString i

abbrev R := StateM Nat

/-- A new name for each of `ns`, in front of `sc`. -/
def freshAll (sc : List (String × String)) : List String → R (List (String × String))
  | [] => pure sc
  | n :: ns => do
    let i ← get
    set (i + 1)
    freshAll ((n, fresh n i) :: sc) ns

def rename (sc : List (String × String)) (n : String) : String := (sc.lookup n).getD n

def renamePattern (sc : List (String × String)) (p : ArrayPattern) : ArrayPattern :=
  { elems := p.elems.map (·.map (rename sc)), rest := p.rest.map (rename sc) }

def renameParam (sc : List (String × String)) (p : Param) : Param :=
  { p with name := rename sc p.name, pattern := p.pattern.map (renamePattern sc) }

/-- A shorthand property `{ n }` or binding, with `n` renamed: `{ n: n#i }`. -/
def renameShorthand (sc : List (String × String)) (s : Span) (n : String) : Property :=
  if rename sc n == n then .shorthand s n else .keyValue s (.ident n) (.ident s (rename sc n))

def renameBindingProps (sc : List (String × String)) : List Property → List Property
  | [] => []
  | .shorthand s n :: ps => renameShorthand sc s n :: renameBindingProps sc ps
  | .keyValue s k (.ident s' n) :: ps => .keyValue s k (.ident s' (rename sc n)) :: renameBindingProps sc ps
  | p :: ps => p :: renameBindingProps sc ps

/-- The name of the last parameter that `markFn` adds. No source name can
be it, because `#` is not part of an identifier. -/
def fnMark : String := "#fn"

/-- An arrow function that a call of a named function passes, marked by a last
parameter `fnMark`. The interpreter makes a function value of a marked arrow
function only (`Eval.fnValue`). -/
def markFn : Expr → Expr
  | .arrow s parens params body => .arrow s parens (params ++ [{ span := s, name := fnMark, type := none }]) body
  | .arrowBlock s parens params body =>
    .arrowBlock s parens (params ++ [{ span := s, name := fnMark, type := none }]) body
  | e => e

/-- `markFn` that leaves an arrow function alone when it has the mark
already, so marking twice marks once. -/
def markOnce : Expr → Expr
  | e@(.arrow _ _ params _) | e@(.arrowBlock _ _ params _) =>
    if params.getLast?.any (·.name == fnMark) then e else markFn e
  | e => e

/-! ### Marking without renaming

`markStmt` marks each arrow function that a call of a named function passes
(`markFn`) and keeps every name. The interpreter and the translator see the
body that `Eval.preparedBody` gives, which is marked. -/

mutual

def mexpr : Expr → Expr
  | .new s c ts args => .new s c ts (mexprs args)
  | .array s es => .array s (mexprs es)
  | .object s ps => .object s (mprops ps)
  | .paren s e => .paren s (mexpr e)
  | .member s e n => .member s (mexpr e) n
  | .optMember s e n => .optMember s (mexpr e) n
  | .index s a b => .index s (mexpr a) (mexpr b)
  | .optIndex s a b => .optIndex s (mexpr a) (mexpr b)
  | .call s (.ident si n) args => .call s (.ident si n) ((mexprs args).map markOnce)
  | .call s c args => .call s (mexpr c) (mexprs args)
  | .unary s op e => .unary s op (mexpr e)
  | .prefix s op e => .prefix s op (mexpr e)
  | .postfix s op e => .postfix s op (mexpr e)
  | .binary s op a b => .binary s op (mexpr a) (mexpr b)
  | .cond s a b c => .cond s (mexpr a) (mexpr b) (mexpr c)
  | .assign s op a b => .assign s op (mexpr a) (mexpr b)
  | .arrow s parens params body => .arrow s parens params (mexpr body)
  | .arrowBlock s parens params body => .arrowBlock s parens params (mstmt body)
  | .asConst s e => .asConst s (mexpr e)
  | .satisfies s e t => .satisfies s (mexpr e) t
  | .spread s e => .spread s (mexpr e)
  | e@(.ident ..) => e
  | e@(.number ..) => e
  | e@(.bigint ..) => e
  | e@(.string ..) => e
  | e@(.regexp ..) => e
  | e@(.bool ..) => e
  | e@(.null _) => e
  | e@(.this _) => e
termination_by x => sizeOf x

def mexprs : List Expr → List Expr
  | [] => []
  | e :: es => mexpr e :: mexprs es
termination_by x => sizeOf x

def mprops : List Property → List Property
  | [] => []
  | .keyValue s k v :: ps => .keyValue s k (mexpr v) :: mprops ps
  | .spread s v :: ps => .spread s (mexpr v) :: mprops ps
  | p :: ps => p :: mprops ps
termination_by x => sizeOf x

def mexpr? : Option Expr → Option Expr
  | some e => some (mexpr e)
  | none => none
termination_by x => sizeOf x

def mstmt : Stmt → Stmt
  | .varDecl s ⟨k, name, ty, init⟩ => .varDecl s ⟨k, name, ty, mexpr? init⟩
  | .destructure s k p t e => .destructure s k p t (mexpr e)
  | .objectDestructure s k p t e => .objectDestructure s k p t (mexpr e)
  | .exprStmt s e => .exprStmt s (mexpr e)
  | .throwStmt s e => .throwStmt s (mexpr e)
  | .returnStmt s e => .returnStmt s (mexpr? e)
  | .ifStmt s t a b => .ifStmt s (mexpr t) (mstmt a) (mstmt? b)
  | .forOfStmt s k x it b => .forOfStmt s k x (mexpr it) (mstmt b)
  | .forOfPattern s k p it b => .forOfPattern s k p (mexpr it) (mstmt b)
  | .forStmt s init t u b =>
    let init := match init with
      | some ⟨k, name, ty, i⟩ => some ⟨k, name, ty, mexpr? i⟩
      | none => none
    .forStmt s init (mexpr? t) (mexpr? u) (mstmt b)
  | .whileStmt s t b => .whileStmt s (mexpr t) (mstmt b)
  | .block s ss => .block s (mstmts ss)
  | .switchStmt s d cs => .switchStmt s (mexpr d) (mclauses cs)
  | .tryCatch s b x h => .tryCatch s (mstmt b) x (mstmt h)
  | .funDecl s name tps params rt body => .funDecl s name tps params rt (mstmt body)
  | .breakStmt s => .breakStmt s
  | .continueStmt s => .continueStmt s
  | .empty s => .empty s
termination_by x => sizeOf x

def mstmt? : Option Stmt → Option Stmt
  | some s => some (mstmt s)
  | none => none
termination_by x => sizeOf x

def mstmts : List Stmt → List Stmt
  | [] => []
  | s :: ss => mstmt s :: mstmts ss
termination_by x => sizeOf x

def mclauses : List (Option Expr × List Stmt) → List (Option Expr × List Stmt)
  | [] => []
  | (t, ss) :: cs => (mexpr? t, mstmts ss) :: mclauses cs
termination_by x => sizeOf x

end

/-- The body with each arrow function that a call of a named function passes
marked as a function value. -/
@[irreducible] def markStmt (body : Stmt) : Stmt := mstmt body

mutual

def rexpr (sc : List (String × String)) : Expr → R Expr
  | .ident s n => pure (.ident s (rename sc n))
  | .new s c ts args => do pure (.new s (rename sc c) ts (← rexprs sc args))
  | .array s es => do pure (.array s (← rexprs sc es))
  | .object s ps => do pure (.object s (← rprops sc ps))
  | .paren s e => do pure (.paren s (← rexpr sc e))
  | .member s e n => do pure (.member s (← rexpr sc e) n)
  | .optMember s e n => do pure (.optMember s (← rexpr sc e) n)
  | .index s a b => do pure (.index s (← rexpr sc a) (← rexpr sc b))
  | .optIndex s a b => do pure (.optIndex s (← rexpr sc a) (← rexpr sc b))
  | .call s (.ident si n) args => do pure (.call s (.ident si (rename sc n)) ((← rexprs sc args).map markOnce))
  | .call s c args => do pure (.call s (← rexpr sc c) (← rexprs sc args))
  | .unary s op e => do pure (.unary s op (← rexpr sc e))
  | .prefix s op e => do pure (.prefix s op (← rexpr sc e))
  | .postfix s op e => do pure (.postfix s op (← rexpr sc e))
  | .binary s op a b => do pure (.binary s op (← rexpr sc a) (← rexpr sc b))
  | .cond s a b c => do pure (.cond s (← rexpr sc a) (← rexpr sc b) (← rexpr sc c))
  | .assign s op a b => do pure (.assign s op (← rexpr sc a) (← rexpr sc b))
  | .arrow s parens params body => do
    let sc' ← freshAll sc ((params.flatMap Param.boundNames).filter (· != fnMark))
    pure (.arrow s parens (params.map (renameParam sc')) (← rexpr sc' body))
  | .arrowBlock s parens params body => do
    let sc' ← freshAll sc ((params.flatMap Param.boundNames).filter (· != fnMark))
    pure (.arrowBlock s parens (params.map (renameParam sc')) (← rstmt sc' body))
  | .asConst s e => do pure (.asConst s (← rexpr sc e))
  | .satisfies s e t => do pure (.satisfies s (← rexpr sc e) t)
  | .spread s e => do pure (.spread s (← rexpr sc e))
  | e@(.number ..) => pure e
  | e@(.bigint ..) => pure e
  | e@(.string ..) => pure e
  | e@(.regexp ..) => pure e
  | e@(.bool ..) => pure e
  | e@(.null _) => pure e
  | e@(.this _) => pure e
termination_by x => sizeOf x

def rexprs (sc : List (String × String)) : List Expr → R (List Expr)
  | [] => pure []
  | e :: es => do
    let e ← rexpr sc e
    pure (e :: (← rexprs sc es))
termination_by x => sizeOf x

def rprops (sc : List (String × String)) : List Property → R (List Property)
  | [] => pure []
  | .shorthand s n :: ps => do pure (renameShorthand sc s n :: (← rprops sc ps))
  | .keyValue s k v :: ps => do
    let v ← rexpr sc v
    pure (.keyValue s k v :: (← rprops sc ps))
  | .spread s v :: ps => do
    let v ← rexpr sc v
    pure (.spread s v :: (← rprops sc ps))
termination_by x => sizeOf x

def rstmt (sc : List (String × String)) : Stmt → R Stmt
  | .varDecl s ⟨k, name, ty, init⟩ => do
    let init ← match init with
      | some e => some <$> rexpr sc e
      | none => pure none
    pure (.varDecl s ⟨k, rename sc name, ty, init⟩)
  | .destructure s k p t e => do pure (.destructure s k (renamePattern sc p) t (← rexpr sc e))
  | .objectDestructure s k p t e => do
    let p := match p with
      | .object sp ps => .object sp (renameBindingProps sc ps)
      | p => p
    pure (.objectDestructure s k p t (← rexpr sc e))
  | .exprStmt s e => do pure (.exprStmt s (← rexpr sc e))
  | .throwStmt s e => do pure (.throwStmt s (← rexpr sc e))
  | .returnStmt s e => do
    match e with
    | some e => pure (.returnStmt s (some (← rexpr sc e)))
    | none => pure (.returnStmt s none)
  | .ifStmt s t a b => do
    let t ← rexpr sc t
    let a ← rstmt sc a
    let b ← match b with
      | some b => some <$> rstmt sc b
      | none => pure none
    pure (.ifStmt s t a b)
  | .forOfStmt s k x it b => do
    let it ← rexpr sc it
    let sc' ← freshAll sc [x]
    pure (.forOfStmt s k (rename sc' x) it (← rstmt sc' b))
  | .forOfPattern s k p it b => do
    let it ← rexpr sc it
    let sc' ← freshAll sc p.names
    pure (.forOfPattern s k (renamePattern sc' p) it (← rstmt sc' b))
  | .forStmt s init t u b => do
    let (sc', init) ← match init with
      | none => pure (sc, none)
      | some ⟨k, name, ty, init⟩ => do
        let sc' ← freshAll sc [name]
        let i ← match init with
          | some e => some <$> rexpr sc' e
          | none => pure none
        pure (sc', some (VarDecl.mk k (rename sc' name) ty i))
    let t ← match t with
      | some t => some <$> rexpr sc' t
      | none => pure none
    let u ← match u with
      | some u => some <$> rexpr sc' u
      | none => pure none
    pure (.forStmt s init t u (← rstmt sc' b))
  | .whileStmt s t b => do
    let t ← rexpr sc t
    pure (.whileStmt s t (← rstmt sc b))
  | .block s ss => do
    let sc' ← freshAll sc (ss.flatMap declared)
    pure (.block s (← rstmts sc' ss))
  | .switchStmt s d cs => do
    let d ← rexpr sc d
    let sc' ← freshAll sc (cs.flatMap fun c => c.2.flatMap declared)
    pure (.switchStmt s d (← rclauses sc' cs))
  | .tryCatch s b x h => do
    let b ← rstmt sc b
    let sc' ← freshAll sc [x]
    pure (.tryCatch s b (rename sc' x) (← rstmt sc' h))
  | .funDecl s name tps params rt body => do
    let sc' ← freshAll sc (params.map (·.name))
    pure (.funDecl s (rename sc name) tps (params.map (renameParam sc')) rt (← rstmt sc' body))
  | .breakStmt s => pure (.breakStmt s)
  | .continueStmt s => pure (.continueStmt s)
  | .empty s => pure (.empty s)
termination_by x => sizeOf x

def rstmts (sc : List (String × String)) : List Stmt → R (List Stmt)
  | [] => pure []
  | s :: ss => do
    let s ← rstmt sc s
    pure (s :: (← rstmts sc ss))
termination_by x => sizeOf x

def rclauses (sc : List (String × String)) :
    List (Option Expr × List Stmt) → R (List (Option Expr × List Stmt))
  | [] => pure []
  | (t, ss) :: cs => do
    let t ← match t with
      | some t => some <$> rexpr sc t
      | none => pure none
    let ss ← rstmts sc ss
    pure ((t, ss) :: (← rclauses sc cs))
termination_by x => sizeOf x

end

/-- The parameters and the body with a name of its own for each binding. -/
def renamed (params : List String) (body : Stmt) : List String × Stmt :=
  let run : R (List String × Stmt) := do
    let sc ← freshAll [] params
    pure (params.map (rename sc), ← rstmt sc body)
  (run.run 0).1

/-- The function that the interpreter runs: the renamed one when some call
of a local function disagrees with the function's scope or a function
value reads a name in its temporal dead zone, and otherwise the function as
written. When a
function value could read a stale copy, it runs a body that gives no value. -/
def scopedFn (params : List String) (body : Stmt) : List String × Stmt :=
  if hazard params body then
    -- A `break` outside a loop gives no value, so a function value that
    -- could read a stale copy gives none either.
    if unstable params body then (params, .breakStmt default) else renamed params body
  else (params, body)

end tolean.TypeScript.Lexical
