import tolean.TypeScript.Syntax.Ast
import tolean.TypeScript.IR

/-! A closed syntax boundary for the new computed nullable receiver.
The generator enumerates the callback schemas below, not arbitrary callbacks.
Functions that only take nullable-array parameters never enter this check. -/
namespace tolean.TypeScript.Certify.Match

open Syntax

def ident (name : String) (e : Expr) : Bool :=
  match e.stripParens with | .ident _ n => n == name | _ => false

def emptyString (e : Expr) : Bool :=
  match e.stripParens with | .string _ "" => true | _ => false

def emptyArray (e : Expr) : Bool :=
  match e.stripParens with | .array _ [] => true | _ => false

def value (name : String) (optional : Bool) (e : Expr) : Bool :=
  if optional then
    match e.stripParens with
    | .binary _ .coalesce a b => ident name a && emptyString b
    | _ => false
  else ident name e

def test (name : String) (optional : Bool) (e : Expr) : Bool :=
  match e.stripParens with
  | .binary _ .gt a b =>
    (match a.stripParens with | .member _ x "length" => value name optional x | _ => false) &&
    (match b.stripParens with | .number _ "1" => true | _ => false)
  | _ => false

def returns (p : Expr → Bool) : Stmt → Bool
  | .returnStmt _ (some e) => p e
  | _ => false

def singleParam : List Param → Option String
  | [p] =>
    if !p.optional && p.pattern.isNone && p.type.isNone && p.name != "undefined"
    then some p.name else none
  | _ => none

def predicateBlock (name : String) (optional : Bool) : Stmt → Bool
  | .block _ [.varDecl _ d, ret] =>
    d.kind == .const && d.type.isNone && d.name != name && d.name != "undefined" &&
      d.init.any (test name optional) && returns (ident d.name) ret
  | .block _ [.ifStmt _ c yes none, ret] =>
    (match c.stripParens with
      | .binary _ .strictEq a b => value name optional a && emptyString b
      | _ => false) &&
    returns (fun e => match e.stripParens with | .bool _ false => true | _ => false) yes &&
    returns (test name optional) ret
  | _ => false

def predicate (optional : Bool) (e : Expr) : Bool :=
  match e.stripParens with
  | .arrow _ _ ps body => (singleParam ps).any (fun n => test n optional body)
  | .arrowBlock _ _ ps body => (singleParam ps).any (fun n => predicateBlock n optional body)
  | _ => false

def preMap (e : Expr) : Bool :=
  match e.stripParens with
  | .arrow _ _ ps body => (singleParam ps).any (fun n => value n true body)
  | _ => false

def preFilter (e : Expr) : Bool :=
  match e.stripParens with
  | .arrow _ _ ps body =>
    (singleParam ps).any fun n =>
      match body.stripParens with
      | .binary _ .strictNe a b => ident n a && ident "undefined" b
      | _ => false
  | _ => false

/-- At most one preprocessing callback; its result has known element shape. -/
def receiver (base : Expr → Bool) (e : Expr) : Option Bool :=
  if base e then some true
  else
    match e.stripParens with
    | .call _ callee [cb] =>
      match callee.stripParens with
      | .member _ xs "map" => if base xs && preMap cb then some false else none
      | .member _ xs "filter" => if base xs && preFilter cb then some true else none
      | _ => none
    | _ => none

def consumer (base : Expr → Bool) (method : String) (e : Expr) : Bool :=
  match e.stripParens with
  | .call _ callee [cb] =>
    match callee.stripParens with
    | .member _ xs m => m == method && (receiver base xs).any (fun opt => predicate opt cb)
    | _ => false
  | _ => false

/-- Every schema returns a Boolean, so its fallback is always false. -/
def result (base : Expr → Bool) (e : Expr) : Bool :=
  match e.stripParens with
  | .binary _ .strictNe a b =>
    emptyString b &&
      (match a.stripParens with
      | .binary _ .coalesce search fallback =>
        emptyString fallback && (consumer base "find" search || consumer base "findLast" search)
      | _ => false)
  | .binary _ .ge a b =>
    (match b.stripParens with | .number _ "0" => true | _ => false) &&
      consumer base "findIndex" a
  | _ => consumer base "some" e || consumer base "every" e

def nullTest (name : String) (op : BinOp) (e : Expr) : Bool :=
  match e.stripParens with
  | .binary _ actual a b =>
    actual == op && ident name a && (match b.stripParens with | .null _ => true | _ => false)
  | _ => false

def falseValue (e : Expr) : Bool :=
  match e.stripParens with | .bool _ false => true | _ => false

def guarded (name : String) : List Stmt → Bool
  | [ret] =>
    returns (fun e =>
      match e.stripParens with
      | .cond _ c a b => nullTest name .strictEq c && falseValue a && result (ident name) b
      | _ => result (fun xs =>
          match xs.stripParens with
          | .binary _ .coalesce a b => ident name a && emptyArray b
          | _ => false) e) ret
  | [.ifStmt _ c (.block _ [ret]) none, fallback] =>
    nullTest name .strictNe c && returns (result (ident name)) ret && returns falseValue fallback
  | _ => false

def root (name : String) (e : Expr) : Bool :=
  match e.stripParens with
  | .call _ callee [.regexp ..] =>
    match callee.stripParens with
    | .member _ s "match" => ident name s
    | _ => false
  | _ => false

/-- One direct returned match, or the finite, depth-one consumer grammar.
Parentheses and bound names do not change the grammar. -/
def admitted : Decl → Bool
  | .function _ _ _ [] [p] _ (.block _ stmts) =>
    !p.optional && p.pattern.isNone && p.name != "undefined" &&
    (match p.type with | some (.keyword _ "string") => true | _ => false) &&
    (match stmts with
    | [ret] => returns (root p.name) ret
    | .varDecl _ d :: rest =>
      d.kind == .const && d.type.isNone && d.name != p.name && d.name != "undefined" &&
        d.init.any (root p.name) && guarded d.name rest
    | _ => false)
  | _ => false

/-- This tests the actual translated operation, not a property called `match`. -/
def operation : IR.ExprExt → Bool
  | .stringMethod .regexpMatch _ => true
  | _ => false

def reason : String :=
  "match-fed certificate outside the checked grammar: use a direct returned literal match, " ++
  "or one const receiver and the depth-one length-predicate consumer schemas; " ++
  "stored search results, nested callbacks, captures and calls through helpers have no certificate yet " ++
  "(see shihangw/tolean#482)"

end tolean.TypeScript.Certify.Match
