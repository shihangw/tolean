import tolean.Go.Syntax.Ast

/-!
The check that makes `append` and `x[i] = e` exact on the proved path.

A Go slice is a view of a backing array, and `append` writes into that array
when it has room, and `x[i] = e` always writes into it. Two slices that
share an array can then see each other's appends and elements, which a
`List` cannot show. The proved path models a slice as the
list of its elements, so it accepts `append` only on a slice whose array no
other slice can reach.

A local `x` is *owned* when the function has the statement
`x = append(x, …)` or `x[i] = e` somewhere, and every other use of `x` is one of these:

- an assignment `x = e` or `x := e`, or a declaration `var x []T` or
  `var x []T = e`, where `e` is a slice literal, a call of `make`, or
  `append(x, …)`. Each of these gives `x` a new array, or keeps its own;
- `len(x)`, the base of an index `x[i]` or `x[a:][i]`, and the slice of
  `range x` or `range x[a:]`, which only read it;
- `return x`, which hands the array to the caller and ends the function.

`x` must not be a parameter, whose array the caller holds. A function passes
the check when every call of `append` is the right side of such a statement
for an owned local. Then no other slice ever shares an owned local's array
while the function runs, and the list model is exact.

This check is syntactic, and it refuses more than it needs to. A name that
an inner scope declares again counts as the same name. The proof of
`translate_sound` does not depend on it, because the interpreter models
`append` on lists too: the check is what makes that model agree with Go, and
the differential test compares both with the Go runtime.
-/
namespace tolean.Go.Owned

open tolean.Go.Syntax

/-- A use of a name that the check looks at. -/
inductive Use where
  /-- `x = append(x, …)`. -/
  | appendTo (name : String)
  /-- `x` read in some other way than `len(x)`, `x[i]` or `return x`. -/
  | read (name : String)
  /-- `x` given a value that is not a new slice. -/
  | assign (name : String)
  /-- `x[i] = e`. -/
  | setAt (name : String)
  /-- A call of `append` anywhere else. -/
  | strayAppend
deriving BEq, Repr

/-- `e` is a new slice: a slice literal or a call of `make`. -/
def fresh : Expr → Bool
  | .composite _ (some (.sliceType ..)) _ => true
  | .call _ (.ident _ "make") _ false => true
  | .paren _ e => fresh e
  | _ => false

mutual

/-- The uses in an expression. -/
def Expr.uses : Expr → List Use
  | .ident _ n => [.read n]
  | .lit .. => []
  | .composite _ t es => optExprUses t ++ exprsUses es
  | .keyValue _ k v => Expr.uses k ++ Expr.uses v
  | .paren _ e => Expr.uses e
  | .selector _ o _ => Expr.uses o
  -- `x[i]` only reads an element of `x`.
  | .index _ (.ident _ _) i => Expr.uses i
  -- `x[a:][i]` only reads an element of `x` too: the slice `x[a:]` is gone
  -- once the element is read.
  | .index _ (.sliceExpr _ (.ident _ _) l h) i => optExprUses l ++ optExprUses h ++ Expr.uses i
  | .index _ o i => Expr.uses o ++ Expr.uses i
  | .sliceExpr _ o l h => Expr.uses o ++ optExprUses l ++ optExprUses h
  -- `len(x)` only reads the length of `x`.
  | .call _ (.ident _ "len") [.ident _ _] false => []
  | .call _ (.ident _ "append") as _ => .strayAppend :: exprsUses as
  | .call _ f as _ => Expr.uses f ++ exprsUses as
  | .star _ e => Expr.uses e
  | .unary _ _ a => Expr.uses a
  | .binary _ _ l r => Expr.uses l ++ Expr.uses r
  | .sliceType .. | .arrayType .. | .mapType .. | .structType .. | .interfaceType ..
  | .funcType .. | .ellipsis .. => []
  | .typeAssert _ o _ => Expr.uses o
  | .funcLit _ _ b => Stmt.uses b

def exprsUses : List Expr → List Use
  | [] => []
  | e :: es => Expr.uses e ++ exprsUses es

def optExprUses : Option Expr → List Use
  | none => []
  | some e => Expr.uses e

/-- The uses in a statement. -/
def Stmt.uses : Stmt → List Use
  | .block _ ss => stmtsUses ss
  | .expr _ e => Expr.uses e
  -- `x = append(x, …)`.
  | .assign _ "=" [.ident _ x] [.call _ (.ident _ "append") (.ident _ y :: es) false] =>
    if x == y then .appendTo x :: exprsUses es
    else [.assign x, .strayAppend, .read y] ++ exprsUses es
  -- `x = e` and `x := e` with a new slice.
  | .assign _ op [.ident _ x] [e] =>
    if (op == "=" || op == ":=") && fresh e then Expr.uses e
    else .assign x :: Expr.uses e
  -- `x[i] = e` changes an element of `x`.
  | .assign _ "=" [.index _ (.ident _ x) i] [e] => .setAt x :: Expr.uses i ++ Expr.uses e
  | .assign _ _ lhs rhs => targetsUses lhs ++ exprsUses rhs
  | .incDec _ _ t => Expr.uses t
  | .decl _ d => genUses d
  -- `return x` hands the array to the caller.
  | .ret _ [.ident _ _] => []
  | .ret _ es => exprsUses es
  | .brk _ | .cont _ => []
  | .ifStmt _ i c b e => optStmtUses i ++ Expr.uses c ++ Stmt.uses b ++ optStmtUses e
  | .forStmt _ i c p b => optStmtUses i ++ optExprUses c ++ optStmtUses p ++ Stmt.uses b
  -- `range x` only reads the elements of `x` that it has before the loop.
  | .range _ _ k v (.ident _ _) b => optTargetUses k ++ optTargetUses v ++ Stmt.uses b
  -- So does `range x[a:]`: the slice `x[a:]` is gone after the loop, and the
  -- body cannot change `x`.
  | .range _ _ k v (.sliceExpr _ (.ident _ _) l none) b =>
    optTargetUses k ++ optTargetUses v ++ optExprUses l ++ Stmt.uses b
  | .range _ _ k v x b =>
    optTargetUses k ++ optTargetUses v ++ Expr.uses x ++ Stmt.uses b
  | .switchStmt _ i t _ cs => optStmtUses i ++ optExprUses t ++ clausesUses cs
  | .typeSwitch _ i g _ cs => optStmtUses i ++ Stmt.uses g ++ clausesUses cs
  | .deferStmt _ c => Expr.uses c

/-- The targets of an assignment that the check does not know as new: each
name is given some other value, and any other target is read. -/
def targetsUses : List Expr → List Use
  | [] => []
  | .ident _ x :: ts => .assign x :: targetsUses ts
  | t :: ts => Expr.uses t ++ targetsUses ts

def optTargetUses : Option Expr → List Use
  | none => []
  | some (.ident _ x) => [.assign x]
  | some t => Expr.uses t

def stmtsUses : List Stmt → List Use
  | [] => []
  | s :: ss => Stmt.uses s ++ stmtsUses ss

def optStmtUses : Option Stmt → List Use
  | none => []
  | some s => Stmt.uses s

def clausesUses : List CaseClause → List Use
  | [] => []
  | .mk _ es body :: cs => (match es with | some es => exprsUses es | none => []) ++
      stmtsUses body ++ clausesUses cs

def genUses : GenDecl → List Use
  | .mk _ _ specs => specsUses specs

/-- `var x []T` starts empty, and `var x []T = e` with a new slice is new. -/
def specsUses : List Spec → List Use
  | [] => []
  | .value _ [_] _ [] :: rest => specsUses rest
  | .value _ [x] _ [e] :: rest =>
    (if fresh e then Expr.uses e else .assign x :: Expr.uses e) ++ specsUses rest
  | .value _ names _ vs :: rest => names.map .assign ++ exprsUses vs ++ specsUses rest
  | _ :: rest => specsUses rest

end

/-- The function with parameters `params` and body `body` appends to, and sets
elements of, only owned locals. -/
def check (params : List String) (body : Stmt) : Bool :=
  let uses := Stmt.uses body
  let owned := uses.filterMap fun | .appendTo x | .setAt x => some x | _ => none
  !uses.contains .strayAppend &&
    owned.all fun x => !params.contains x && !uses.contains (.read x) && !uses.contains (.assign x)

end tolean.Go.Owned
