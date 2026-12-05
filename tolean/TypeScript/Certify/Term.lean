import tolean.TypeScript.Syntax.Ast
import tolean.TypeScript.Syntax.Print

/-!
The syntax tree as a Lean term. `tolean certify` writes the parsed program
with these functions, so that a certificate can state facts about the exact
tree the parser returned.

Each constructor prints as itself, with its full name, and each span prints
as `sp startLine startCol stopLine stopCol`. The functions are total, so the
printer covers every tree.
-/
namespace tolean.TypeScript.Certify

open tolean tolean.TypeScript.Syntax

def str (s : String) : String := Sexp.quote s

def span (s : Span) : String := s!"(sp {s.start.line} {s.start.col} {s.stop.line} {s.stop.col})"

def list (items : List String) : String := "[" ++ ", ".intercalate items ++ "]"

def option (o : Option String) : String :=
  match o with
  | some x => s!"(some {x})"
  | none => "none"

def ns : String := "tolean.TypeScript.Syntax."

def binOp (op : BinOp) : String :=
  ns ++ "BinOp." ++ match op with
  | .coalesce => "coalesce" | .or => "or" | .and => "and" | .bitOr => "bitOr"
  | .bitXor => "bitXor" | .bitAnd => "bitAnd" | .looseEq => "looseEq" | .looseNe => "looseNe"
  | .strictEq => "strictEq" | .strictNe => "strictNe" | .lt => "lt" | .gt => "gt" | .le => "le"
  | .ge => "ge" | .instanceof => "instanceof" | .«in» => "«in»" | .shl => "shl" | .shr => "shr"
  | .ushr => "ushr" | .add => "add" | .sub => "sub" | .mul => "mul" | .div => "div"
  | .mod => "mod" | .exp => "exp"

def unaryOp (op : UnaryOp) : String :=
  ns ++ "UnaryOp." ++ match op with
  | .not => "not" | .neg => "neg" | .plus => "plus" | .bitNot => "bitNot"
  | .typeof => "typeof" | .void => "void"

def updateOp (op : UpdateOp) : String :=
  ns ++ "UpdateOp." ++ match op with
  | .increment => "increment" | .decrement => "decrement"

def assignOp (op : AssignOp) : String :=
  ns ++ "AssignOp." ++ match op with
  | .assign => "assign" | .add => "add" | .sub => "sub" | .mul => "mul" | .div => "div"
  | .mod => "mod" | .exp => "exp" | .shl => "shl" | .shr => "shr" | .ushr => "ushr"
  | .bitAnd => "bitAnd" | .bitOr => "bitOr" | .bitXor => "bitXor" | .and => "and"
  | .or => "or" | .coalesce => "coalesce"

def litType (l : LitType) : String :=
  match l with
  | .string v => s!"({ns}LitType.string {str v})"
  | .number t => s!"({ns}LitType.number {str t})"
  | .bigint t => s!"({ns}LitType.bigint {str t})"
  | .bool b => s!"({ns}LitType.bool {b})"

mutual

def typeExpr : TypeExpr → String
  | .keyword s n => s!"({ns}TypeExpr.keyword {span s} {str n})"
  | .null s => s!"({ns}TypeExpr.null {span s})"
  | .literal s l => s!"({ns}TypeExpr.literal {span s} {litType l})"
  | .ref s n args => s!"({ns}TypeExpr.ref {span s} {str n} {list (args.map typeExpr)})"
  | .array s e => s!"({ns}TypeExpr.array {span s} {typeExpr e})"
  | .indexed s e key => s!"({ns}TypeExpr.indexed {span s} {typeExpr e} {str key})"
  | .union s ms => s!"({ns}TypeExpr.union {span s} {list (ms.map typeExpr)})"
  | .paren s e => s!"({ns}TypeExpr.paren {span s} {typeExpr e})"
  | .tuple s ro es => s!"({ns}TypeExpr.tuple {span s} {ro} {list (es.map typeExpr)})"
  | .object s fields => s!"({ns}TypeExpr.object {span s} {list (typeFields fields)})"
  | .predicate s n t => s!"({ns}TypeExpr.predicate {span s} {str n} {typeExpr t})"
  | .function s ps r => s!"({ns}TypeExpr.function {span s} {list (typeParams ps)} {typeExpr r})"

def typeFields : List TypeField → List String
  | [] => []
  | .field sp ro name optional type :: fields =>
    s!"({ns}TypeField.field {span sp} {ro} {str name} {optional} {typeExpr type})" :: typeFields fields

def typeParams : List TypeParam → List String
  | [] => []
  | .param name type :: ps => s!"({ns}TypeParam.param {str name} {typeExpr type})" :: typeParams ps

end

def propKey (k : PropKey) : String :=
  match k with
  | .ident n => s!"({ns}PropKey.ident {str n})"
  | .string v => s!"({ns}PropKey.string {str v})"
  | .number t => s!"({ns}PropKey.number {str t})"

def pattern (p : ArrayPattern) : String :=
  s!"\{ elems := {list (p.elems.map fun n => option (n.map str))}, rest := {option (p.rest.map str)} }"

def param (p : Param) : String :=
  s!"\{ span := {span p.span}, name := {str p.name}, optional := {p.optional}, type := {option (p.type.map typeExpr)}" ++
    (match p.pattern with
      | none => ""
      | some a => s!", pattern := some {pattern a}") ++ " }"

def varKind : VarKind → String
  | .const => s!"{ns}VarKind.const"
  | .«let» => s!"{ns}VarKind.«let»"

mutual

def expr : Expr → String
  | .ident s n => s!"({ns}Expr.ident {span s} {str n})"
  | .number s t => s!"({ns}Expr.number {span s} {str t})"
  | .bigint s t => s!"({ns}Expr.bigint {span s} {str t})"
  | .string s v => s!"({ns}Expr.string {span s} {str v})"
  | .regexp s v target fl => s!"({ns}Expr.regexp {span s} {str v} .es{target.year} {str fl})"
  | .bool s b => s!"({ns}Expr.bool {span s} {b})"
  | .null s => s!"({ns}Expr.null {span s})"
  | .this s => s!"({ns}Expr.this {span s})"
  | .array s es => s!"({ns}Expr.array {span s} {list (exprs es)})"
  | .object s ps => s!"({ns}Expr.object {span s} {list (props ps)})"
  | .paren s e => s!"({ns}Expr.paren {span s} {expr e})"
  | .member s o n => s!"({ns}Expr.member {span s} {expr o} {str n})"
  | .optMember s o n => s!"({ns}Expr.optMember {span s} {expr o} {str n})"
  | .index s o i => s!"({ns}Expr.index {span s} {expr o} {expr i})"
  | .optIndex s o i => s!"({ns}Expr.optIndex {span s} {expr o} {expr i})"
  | .call s c as => s!"({ns}Expr.call {span s} {expr c} {list (exprs as)})"
  | .unary s op a => s!"({ns}Expr.unary {span s} {unaryOp op} {expr a})"
  | .prefix s op a => s!"({ns}Expr.prefix {span s} {updateOp op} {expr a})"
  | .postfix s op a => s!"({ns}Expr.postfix {span s} {updateOp op} {expr a})"
  | .binary s op l r => s!"({ns}Expr.binary {span s} {binOp op} {expr l} {expr r})"
  | .cond s t a b => s!"({ns}Expr.cond {span s} {expr t} {expr a} {expr b})"
  | .assign s op t v => s!"({ns}Expr.assign {span s} {assignOp op} {expr t} {expr v})"
  | .arrow s p ps b => s!"({ns}Expr.arrow {span s} {p} {list (ps.map param)} {expr b})"
  | .arrowBlock s p ps b => s!"({ns}Expr.arrowBlock {span s} {p} {list (ps.map param)} {stmt b})"
  | .asConst s e => s!"({ns}Expr.asConst {span s} {expr e})"
  | .satisfies s e t => s!"({ns}Expr.satisfies {span s} {expr e} {typeExpr t})"
  | .new s c ts as => s!"({ns}Expr.new {span s} {str c} {list (ts.map typeExpr)} {list (exprs as)})"
  | .spread s e => s!"({ns}Expr.spread {span s} {expr e})"

def exprs : List Expr → List String
  | [] => []
  | e :: es => expr e :: exprs es

def props : List Property → List String
  | [] => []
  | .shorthand s n :: ps => s!"({ns}Property.shorthand {span s} {str n})" :: props ps
  | .keyValue s k v :: ps => s!"({ns}Property.keyValue {span s} {propKey k} {expr v})" :: props ps
  | .spread s v :: ps => s!"({ns}Property.spread {span s} {expr v})" :: props ps

def optExpr : Option Expr → Option String
  | some e => some (expr e)
  | none => none

def varDecl : VarDecl → String
  | ⟨kind, name, type, init⟩ =>
    s!"\{ kind := {varKind kind}, name := {str name}, type := {option (type.map typeExpr)}, " ++
      s!"init := {option (optExpr init)} }"

def optVarDecl : Option VarDecl → Option String
  | some d => some (varDecl d)
  | none => none

def stmt : Stmt → String
  | .varDecl s d => s!"({ns}Stmt.varDecl {span s} {varDecl d})"
  | .destructure s k p t e =>
    s!"({ns}Stmt.destructure {span s} {varKind k} {pattern p} {option (t.map typeExpr)} {expr e})"
  | .objectDestructure s k p t e =>
    s!"({ns}Stmt.objectDestructure {span s} {varKind k} {expr p} {option (t.map typeExpr)} {expr e})"
  | .exprStmt s e => s!"({ns}Stmt.exprStmt {span s} {expr e})"
  | .returnStmt s v => s!"({ns}Stmt.returnStmt {span s} {option (optExpr v)})"
  | .ifStmt s t a b =>
    s!"({ns}Stmt.ifStmt {span s} {expr t} {stmt a} {option (optStmt b)})"
  | .forOfStmt s k n i b =>
    s!"({ns}Stmt.forOfStmt {span s} {varKind k} {str n} {expr i} {stmt b})"
  | .forOfPattern s k p i b =>
    s!"({ns}Stmt.forOfPattern {span s} {varKind k} {pattern p} {expr i} {stmt b})"
  | .forStmt s i t u b =>
    s!"({ns}Stmt.forStmt {span s} {option (optVarDecl i)} {option (optExpr t)} {option (optExpr u)} {stmt b})"
  | .whileStmt s t b => s!"({ns}Stmt.whileStmt {span s} {expr t} {stmt b})"
  | .block s body => s!"({ns}Stmt.block {span s} {list (stmts body)})"
  | .breakStmt s => s!"({ns}Stmt.breakStmt {span s})"
  | .continueStmt s => s!"({ns}Stmt.continueStmt {span s})"
  | .empty s => s!"({ns}Stmt.empty {span s})"
  | .switchStmt s d cs => s!"({ns}Stmt.switchStmt {span s} {expr d} {list (clauses cs)})"
  | .throwStmt s e => s!"({ns}Stmt.throwStmt {span s} {expr e})"
  | .tryCatch s b n h => s!"({ns}Stmt.tryCatch {span s} {stmt b} {str n} {stmt h})"
  | .funDecl s n tps ps r b =>
    s!"({ns}Stmt.funDecl {span s} {str n} {list (tps.map str)} {list (ps.map param)} " ++
      s!"{option (r.map typeExpr)} {stmt b})"

def optStmt : Option Stmt → Option String
  | some s => some (stmt s)
  | none => none

def stmts : List Stmt → List String
  | [] => []
  | s :: ss => stmt s :: stmts ss

def clauses : List (Option Expr × List Stmt) → List String
  | [] => []
  | (t, b) :: cs => s!"({option (optExpr t)}, {list (stmts b)})" :: clauses cs

end

def field (f : Field) : String :=
  s!"\{ span := {span f.span}, readonly := {f.readonly}, name := {str f.name}, " ++
    s!"optional := {f.optional}, type := {typeExpr f.type} }"

def enumMember (m : EnumMember) : String :=
  s!"\{ span := {span m.span}, name := {str m.name}, value := {str m.value} }"

def importName (n : ImportName) : String :=
  s!"\{ span := {span n.span}, typeOnly := {n.typeOnly}, name := {str n.name}, alias := {option (n.alias.map str)} }"

def decl : Decl → String
  | .classDecl d =>
    let members := d.members.map fun
      | .field f => s!"({ns}ClassMember.field {field f})"
      | .ctor ps b =>
        let params := ps.map fun p => s!"\{ readonly := {p.readonly}, param := {param p.param} }"
        s!"({ns}ClassMember.ctor {list params} {stmt b})"
      | .method m =>
        s!"({ns}ClassMember.method \{ span := {span m.span}, name := {str m.name}, " ++
          s!"params := {list (m.params.map param)}, returnType := {option (m.returnType.map typeExpr)}, body := {stmt m.body} })"
    s!"({ns}Decl.classDecl \{ span := {span d.span}, exported := {d.exported}, " ++
      s!"name := {str d.name}, members := {list members} })"
  | .import s names source => s!"({ns}Decl.import {span s} {list (names.map importName)} {str source})"
  | .exports s names source =>
    s!"({ns}Decl.exports {span s} {list (names.map importName)} {option (source.map str)})"
  | .function s e n tps ps r b =>
    s!"({ns}Decl.function {span s} {e} {str n} {list (tps.map str)} {list (ps.map param)} " ++
      s!"{option (r.map typeExpr)}\n    {stmt b})"
  | .interface s e n tps fs =>
    s!"({ns}Decl.interface {span s} {e} {str n} {list (tps.map str)} {list (fs.map field)})"
  | .typeAlias s e n tps t => s!"({ns}Decl.typeAlias {span s} {e} {str n} {list (tps.map str)} {typeExpr t})"
  | .enum s e n ms => s!"({ns}Decl.enum {span s} {e} {str n} {list (ms.map enumMember)})"
  | .errorClass s e n ctor =>
    let c := match ctor with
      | none => "none"
      | some (ps, m, runtimeName) =>
        let n := match runtimeName with
          | none => "none"
          | some n => s!"(some {str n})"
        s!"(some ({list (ps.map fun (p : CtorParam) => s!"\{ readonly := {p.readonly}, param := {param p.param} }")}, {expr m}, {n}))"
    s!"({ns}Decl.errorClass {span s} {e} {str n} {c})"
  | .exportedVar s d => s!"({ns}Decl.exportedVar {span s} {varDecl d})"
  | .stmt s => s!"({ns}Decl.stmt {stmt s})"

/-- The module as a Lean term. -/
def module (m : Module) : String :=
  "{ decls := [\n  " ++ ",\n  ".intercalate (m.decls.map decl) ++ "] }"

end tolean.TypeScript.Certify
