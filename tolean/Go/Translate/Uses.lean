import tolean.Go.Syntax.Ast

/-!
Questions about Go syntax that the ordinary translation asks before it writes
code. They read the syntax tree alone, without types.
-/
namespace tolean.Go.Uses

open tolean tolean.Go.Syntax

/-- The operand shows that a comparison cannot panic. Go panics when it
compares two interface values that hold a type such as a slice, but not when
one side is `nil`, a literal, or the result of an operator. -/
def comparesSafely : Expr → Bool
  | .lit .. | .ident _ "nil" | .unary .. | .binary .. => true
  | .paren _ e => comparesSafely e
  | _ => false

mutual

/-- Evaluating the expression makes no calls and has no index or division. -/
def isTotal : Expr → Bool
  | .ident .. | .lit .. => true
  | .paren _ a => isTotal a
  | .unary _ op a => (op == "!" || op == "-") && isTotal a
  | .binary _ op a b => !["/", "%", "<<", ">>"].contains op && isTotal a && isTotal b &&
    (!["==", "!="].contains op || comparesSafely a || comparesSafely b)
  | .composite _ (some (.sliceType ..)) es => areTotal es
  | _ => false

def areTotal : List Expr → Bool
  | [] => true
  | e :: es => isTotal e && areTotal es

end

mutual

/-- Every name in an expression, in any role. -/
def names : Expr → List String
  | .ident _ n => [n]
  | .paren _ a | .star _ a | .unary _ _ a | .selector _ a _ | .typeAssert _ a _ => names a
  | .index _ a b | .binary _ _ a b | .keyValue _ a b => names a ++ names b
  | .sliceExpr _ a lo hi => names a ++ optNames lo ++ optNames hi
  | .composite _ _ es => allNames es
  | .call _ f args _ => names f ++ allNames args
  | _ => []

def allNames : List Expr → List String
  | [] => []
  | e :: es => names e ++ allNames es

def optNames : Option Expr → List String
  | none => []
  | some e => names e

end

mutual

/-- The names whose slice an expression can hand to something that keeps it.
Reading an element or the length keeps nothing, and neither does a call that
`keepsNone` accepts. The names in a function literal all count. -/
def kept (keepsNone : Expr → Bool) : Expr → List String
  | .ident _ n => [n]
  | .index _ (.ident ..) i => kept keepsNone i
  | .index _ a i => kept keepsNone a ++ kept keepsNone i
  | .selector _ (.ident ..) _ => []
  | .selector _ a _ | .paren _ a | .star _ a | .unary _ _ a | .typeAssert _ a _ => kept keepsNone a
  | .binary _ _ a b | .keyValue _ a b => kept keepsNone a ++ kept keepsNone b
  | .sliceExpr _ a lo hi => kept keepsNone a ++ optKept keepsNone lo ++ optKept keepsNone hi
  | .composite _ _ es => allKept keepsNone es
  | .call _ f args _ => if keepsNone f then allInner keepsNone args else allKept keepsNone args
  | .funcLit _ _ b => literalNames b
  | _ => []

/-- As `kept`, but a bare name is not kept. -/
def inner (keepsNone : Expr → Bool) : Expr → List String
  | .ident .. => []
  | .index _ (.ident ..) i => kept keepsNone i
  | .index _ a i => kept keepsNone a ++ kept keepsNone i
  | .selector _ (.ident ..) _ => []
  | .selector _ a _ | .paren _ a | .star _ a | .unary _ _ a | .typeAssert _ a _ => kept keepsNone a
  | .binary _ _ a b | .keyValue _ a b => kept keepsNone a ++ kept keepsNone b
  | .sliceExpr _ a lo hi => kept keepsNone a ++ optKept keepsNone lo ++ optKept keepsNone hi
  | .composite _ _ es => allKept keepsNone es
  | .call _ f args _ => if keepsNone f then allInner keepsNone args else allKept keepsNone args
  | .funcLit _ _ b => literalNames b
  | _ => []

def allKept (keepsNone : Expr → Bool) : List Expr → List String
  | [] => []
  | e :: es => kept keepsNone e ++ allKept keepsNone es

def allInner (keepsNone : Expr → Bool) : List Expr → List String
  | [] => []
  | e :: es => inner keepsNone e ++ allInner keepsNone es

def optKept (keepsNone : Expr → Bool) : Option Expr → List String
  | none => []
  | some e => kept keepsNone e

/-- The names in the body of a function literal, which is one `return`. A
longer body is refused before anything reads this. -/
def literalNames : Stmt → List String
  | .block _ [.ret _ es] => allNames es
  | _ => []

end

/-- `sort.SliceStable(xs, …)`: the slice. -/
def stableSort? : Expr → Option String
  | .call _ (.selector _ (.ident _ "sort") "SliceStable") [.ident _ xs, .funcLit ..] _ => some xs
  | _ => none

/-- A new slice: `[]T{…}`, `make([]T, …)`, or `append` to one of these. -/
def isNewSlice : Expr → Bool
  | .composite _ (some (.sliceType ..)) _ => true
  | .call _ (.ident _ "make") (.sliceType .. :: _) _ => true
  | .call _ (.ident _ "append") (xs :: _) _ => isNewSlice xs
  | _ => false

mutual

/-- The names that can share their slice with another name after the
statement, or that stop naming the slice they started with. A write through
such a name could change a value that the output keeps under another name. -/
def shared (keepsNone : Expr → Bool) : Stmt → List String
  | .block _ ss => allShared keepsNone ss
  | .expr _ e => if (stableSort? e).isSome then [] else kept keepsNone e
  | .deferStmt _ e => names e
  | .incDec _ _ e => inner keepsNone e
  | .ret _ [.call _ (.ident _ "append") (.ident _ _ :: es) false] => allKept keepsNone es
  | .ret _ [e] => inner keepsNone e
  | .ret _ es => allReturned keepsNone es
  | .assign _ op lhs rhs => match op, lhs, rhs with
    | ":=", [.ident ..], [e] => if isNewSlice e then inner keepsNone e else kept keepsNone e
    | "=", [.ident _ n], [.call _ (.ident _ "append") (.ident _ m :: es) false] =>
      (if n == m then [] else [n, m]) ++ allKept keepsNone es
    | "=", [.ident _ n], [e] => if isNewSlice e then inner keepsNone e else n :: kept keepsNone e
    | _, _, _ => allTargets keepsNone true lhs ++ allKept keepsNone rhs
  | .decl _ (.mk _ _ specs) => specShared keepsNone specs
  | .ifStmt _ i c b e =>
    optShared keepsNone i ++ inner keepsNone c ++ shared keepsNone b ++ optShared keepsNone e
  | .forStmt _ i c p b => optShared keepsNone i ++ (match c with
      | some c => inner keepsNone c
      | none => []) ++ optShared keepsNone p ++ shared keepsNone b
  | .range _ _ _ _ xs b => inner keepsNone xs ++ shared keepsNone b
  | .switchStmt _ i t _ cs => optShared keepsNone i ++ (match t with
      | some t => inner keepsNone t
      | none => []) ++ casesShared keepsNone cs
  | .typeSwitch _ i g _ cs => optShared keepsNone i ++ shared keepsNone g ++ casesShared keepsNone cs
  | .brk _ | .cont _ => []

def allTargets (keepsNone : Expr → Bool) (assigns : Bool) : List Expr → List String
  | [] => []
  | .ident _ n :: es => (if assigns then [n] else []) ++ allTargets keepsNone assigns es
  | e :: es => inner keepsNone e ++ allTargets keepsNone assigns es

/-- Each result of a `return`: a name may leave the function once, also as
the first argument of `append`. -/
def allReturned (keepsNone : Expr → Bool) : List Expr → List String
  | [] => []
  | .ident _ n :: es => (if (allNames es).contains n then [n] else []) ++ allReturned keepsNone es
  | .call _ (.ident _ "append") (.ident _ n :: args) false :: es =>
    (if (allNames es).contains n then [n] else []) ++ allKept keepsNone args ++ allReturned keepsNone es
  | e :: es => kept keepsNone e ++ allReturned keepsNone es

def allShared (keepsNone : Expr → Bool) : List Stmt → List String
  | [] => []
  | s :: ss => shared keepsNone s ++ allShared keepsNone ss

def optShared (keepsNone : Expr → Bool) : Option Stmt → List String
  | none => []
  | some s => shared keepsNone s

def specShared (keepsNone : Expr → Bool) : List Spec → List String
  | [] => []
  | .value _ _ _ vs :: rest => allKept keepsNone vs ++ specShared keepsNone rest
  | _ :: rest => specShared keepsNone rest

def casesShared (keepsNone : Expr → Bool) : List CaseClause → List String
  | [] => []
  | .mk _ es b :: rest => (match es with
      | some es => allKept keepsNone es
      | none => []) ++ allShared keepsNone b ++ casesShared keepsNone rest

end

end tolean.Go.Uses
