import tolean.Go.Syntax.Ast

/-!
Every name that Go syntax mentions, in any role: a variable, a function, a
type, or the field or method after a dot. Function literals count too.
-/
namespace tolean.Go.Syntax

mutual

def exprIdents : Expr → List String
  | .ident _ n => [n]
  | .lit .. => []
  | .composite _ ty elts => optExprNames ty ++ exprsNames elts
  | .keyValue _ k v => exprIdents k ++ exprIdents v
  | .paren _ e | .star _ e | .unary _ _ e | .sliceType _ e | .ellipsis _ e => exprIdents e
  | .selector _ e n => n :: exprIdents e
  | .index _ a b | .binary _ _ a b | .arrayType _ a b | .mapType _ a b =>
    exprIdents a ++ exprIdents b
  | .sliceExpr _ e lo hi => exprIdents e ++ optExprNames lo ++ optExprNames hi
  | .call _ f args _ => exprIdents f ++ exprsNames args
  | .structType _ fs | .interfaceType _ fs => fieldsNames fs
  | .funcType _ ps none => fieldsNames ps
  | .funcType _ ps (some rs) => fieldsNames ps ++ fieldsNames rs
  | .typeAssert _ e t => exprIdents e ++ optExprNames t
  | .funcLit _ t b => exprIdents t ++ stmtIdents b

def exprsNames : List Expr → List String
  | [] => []
  | e :: es => exprIdents e ++ exprsNames es

def optExprNames : Option Expr → List String
  | none => []
  | some e => exprIdents e

def fieldIdents : Field → List String
  | .mk _ _ ty tag => exprIdents ty ++ optExprNames tag

def fieldsNames : List Field → List String
  | [] => []
  | f :: fs => fieldIdents f ++ fieldsNames fs

def specsNames : List Spec → List String
  | [] => []
  | .value _ _ t vs :: rest => optExprNames t ++ exprsNames vs ++ specsNames rest
  | .type _ _ t _ :: rest => exprIdents t ++ specsNames rest
  | .import .. :: rest => specsNames rest

def stmtIdents : Stmt → List String
  | .block _ ss => stmtsNames ss
  | .expr _ e | .deferStmt _ e => exprIdents e
  | .assign _ _ l r => exprsNames l ++ exprsNames r
  | .incDec _ _ e => exprIdents e
  | .decl _ (.mk _ _ specs) => specsNames specs
  | .ret _ es => exprsNames es
  | .brk _ | .cont _ => []
  | .ifStmt _ i c b e => optStmtNames i ++ exprIdents c ++ stmtIdents b ++ optStmtNames e
  | .forStmt _ i c p b => optStmtNames i ++ optExprNames c ++ optStmtNames p ++ stmtIdents b
  | .range _ _ k v x b => optExprNames k ++ optExprNames v ++ exprIdents x ++ stmtIdents b
  | .switchStmt _ i t _ cs => optStmtNames i ++ optExprNames t ++ casesNames cs
  | .typeSwitch _ i g _ cs => optStmtNames i ++ stmtIdents g ++ casesNames cs

def stmtsNames : List Stmt → List String
  | [] => []
  | s :: ss => stmtIdents s ++ stmtsNames ss

def optStmtNames : Option Stmt → List String
  | none => []
  | some s => stmtIdents s

def casesNames : List CaseClause → List String
  | [] => []
  | .mk _ none body :: cs => stmtsNames body ++ casesNames cs
  | .mk _ (some es) body :: cs => exprsNames es ++ stmtsNames body ++ casesNames cs

end

end tolean.Go.Syntax
