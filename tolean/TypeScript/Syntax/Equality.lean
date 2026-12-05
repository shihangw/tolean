import tolean.TypeScript.Syntax.Ast

/-!
Equality of syntax trees, as a function that the kernel can run.

Lean cannot derive `DecidableEq` for a type that holds lists of itself, such
as `Expr`. So `beq` compares two trees field by field, recursing on the
tree, and `beq_iff` proves that it is true exactly when the trees are equal.
A certificate uses `Module.beq` to check that the parser gives the program
that its theorems are about: the kernel runs the parser and `beq`, and
`beq_iff` turns the result into an equality.
-/
namespace tolean.TypeScript.Syntax

-- Every proof here has the same shape, so some pass a lemma that they do not use.
set_option linter.unusedSimpArgs false


mutual

def TypeExpr.beq : TypeExpr → TypeExpr → Bool
  | .keyword a0 a1, .keyword b0 b1 => decide (a0 = b0) && decide (a1 = b1)
  | .null a0, .null b0 => decide (a0 = b0)
  | .literal a0 a1, .literal b0 b1 => decide (a0 = b0) && decide (a1 = b1)
  | .ref a0 a1 a2, .ref b0 b1 b2 => decide (a0 = b0) && decide (a1 = b1) && TypeExpr.beqList a2 b2
  | .array a0 a1, .array b0 b1 => decide (a0 = b0) && TypeExpr.beq a1 b1
  | .indexed a0 a1 a2, .indexed b0 b1 b2 =>
    decide (a0 = b0) && TypeExpr.beq a1 b1 && decide (a2 = b2)
  | .union a0 a1, .union b0 b1 => decide (a0 = b0) && TypeExpr.beqList a1 b1
  | .paren a0 a1, .paren b0 b1 => decide (a0 = b0) && TypeExpr.beq a1 b1
  | .tuple a0 a1 a2, .tuple b0 b1 b2 => decide (a0 = b0) && decide (a1 = b1) && TypeExpr.beqList a2 b2
  | .object a0 a1, .object b0 b1 => decide (a0 = b0) && TypeField.beqList a1 b1
  | .predicate a0 a1 a2, .predicate b0 b1 b2 => decide (a0 = b0) && decide (a1 = b1) && TypeExpr.beq a2 b2
  | .function a0 a1 a2, .function b0 b1 b2 => decide (a0 = b0) && TypeParam.beqList a1 b1 && TypeExpr.beq a2 b2
  | _, _ => false

def TypeExpr.beqList : List TypeExpr → List TypeExpr → Bool
  | [], [] => true
  | x :: xs, y :: ys => TypeExpr.beq x y && TypeExpr.beqList xs ys
  | _, _ => false

def TypeField.beq (a b : TypeField) : Bool :=
  match a, b with
  | .field sp ro n optional type, .field sp' ro' n' optional' type' =>
    decide (sp = sp') && decide (ro = ro') && decide (n = n') &&
      decide (optional = optional') && TypeExpr.beq type type'

def TypeField.beqList : List TypeField → List TypeField → Bool
  | [], [] => true
  | x :: xs, y :: ys => TypeField.beq x y && TypeField.beqList xs ys
  | _, _ => false

def TypeParam.beqList : List TypeParam → List TypeParam → Bool
  | [], [] => true
  | .param n t :: xs, .param n' t' :: ys => decide (n = n') && TypeExpr.beq t t' && TypeParam.beqList xs ys
  | _, _ => false

end

def TypeExpr.beqOpt : Option TypeExpr → Option TypeExpr → Bool
  | none, none => true
  | some x, some y => TypeExpr.beq x y
  | _, _ => false

mutual

theorem TypeExpr.beq_iff : (a b : TypeExpr) → TypeExpr.beq a b = true ↔ a = b
  | .keyword a0 a1, b => by
    cases b <;> simp [and_assoc, TypeExpr.beq]
  | .null a0, b => by
    cases b <;> simp [and_assoc, TypeExpr.beq]
  | .literal a0 a1, b => by
    cases b <;> simp [and_assoc, TypeExpr.beq]
  | .ref a0 a1 a2, b => by
    cases b <;> simp [and_assoc, TypeExpr.beq, TypeExpr.beqList_iff a2]
  | .array a0 a1, b => by
    cases b <;> simp [and_assoc, TypeExpr.beq, TypeExpr.beq_iff a1]
  | .indexed a0 a1 a2, b => by
    cases b <;> simp [and_assoc, TypeExpr.beq, TypeExpr.beq_iff a1]
  | .union a0 a1, b => by
    cases b <;> simp [and_assoc, TypeExpr.beq, TypeExpr.beqList_iff a1]
  | .paren a0 a1, b => by
    cases b <;> simp [and_assoc, TypeExpr.beq, TypeExpr.beq_iff a1]
  | .tuple a0 a1 a2, b => by
    cases b <;> simp [and_assoc, TypeExpr.beq, TypeExpr.beqList_iff a2]
  | .object a0 a1, b => by
    cases b <;> simp [and_assoc, TypeExpr.beq, TypeField.beqList_iff a1]
  | .predicate a0 a1 a2, b => by
    cases b <;> simp [and_assoc, TypeExpr.beq, TypeExpr.beq_iff a2]
  | .function a0 a1 a2, b => by
    cases b <;> simp [and_assoc, TypeExpr.beq, TypeParam.beqList_iff a1, TypeExpr.beq_iff a2]

theorem TypeExpr.beqList_iff : (xs ys : List TypeExpr) → TypeExpr.beqList xs ys = true ↔ xs = ys
  | [], ys => by cases ys <;> simp [and_assoc, TypeExpr.beqList]
  | x :: xs, ys => by
    cases ys <;> simp [and_assoc, TypeExpr.beqList, TypeExpr.beq_iff x, TypeExpr.beqList_iff xs]

theorem TypeField.beq_iff (a b : TypeField) : TypeField.beq a b = true ↔ a = b := by
  cases a with
  | field span readonly name optional type =>
    cases b with
    | field span' readonly' name' optional' type' =>
      simp [and_assoc, TypeField.beq, TypeExpr.beq_iff type]

theorem TypeField.beqList_iff : (xs ys : List TypeField) → TypeField.beqList xs ys = true ↔ xs = ys
  | [], ys => by cases ys <;> simp [and_assoc, TypeField.beqList]
  | x :: xs, ys => by
    cases ys with
    | nil => simp [TypeField.beqList]
    | cons y ys =>
      simp [and_assoc, TypeField.beqList, TypeField.beq_iff x, TypeField.beqList_iff xs]

theorem TypeParam.beqList_iff : (xs ys : List TypeParam) → TypeParam.beqList xs ys = true ↔ xs = ys
  | [], ys => by cases ys <;> simp [TypeParam.beqList]
  | .param n t :: xs, ys => by
    cases ys with
    | nil => simp [TypeParam.beqList]
    | cons y ys =>
      cases y
      simp [and_assoc, TypeParam.beqList, TypeExpr.beq_iff t, TypeParam.beqList_iff xs]

end

theorem TypeExpr.beqOpt_iff : (o p : Option TypeExpr) → TypeExpr.beqOpt o p = true ↔ o = p
  | none, p => by cases p <;> simp [and_assoc, TypeExpr.beqOpt]
  | some x, p => by
    cases p <;> simp [and_assoc, TypeExpr.beqOpt, TypeExpr.beq_iff x]

def Param.beq (a b : Param) : Bool :=
  decide (a.span = b.span) && decide (a.name = b.name) && decide (a.optional = b.optional) &&
    TypeExpr.beqOpt a.type b.type && decide (a.pattern = b.pattern)

theorem Param.beq_iff (a b : Param) : Param.beq a b = true ↔ a = b := by
  obtain ⟨span, name, optional, type, pattern⟩ := a
  cases b
  simp [and_assoc, Param.beq, TypeExpr.beqOpt_iff type]

def Param.beqList : List Param → List Param → Bool
  | [], [] => true
  | x :: xs, y :: ys => Param.beq x y && Param.beqList xs ys
  | _, _ => false

theorem Param.beqList_iff : (xs ys : List Param) → Param.beqList xs ys = true ↔ xs = ys
  | [], ys => by cases ys <;> simp [and_assoc, Param.beqList]
  | x :: xs, ys => by
    cases ys <;> simp [and_assoc, Param.beqList, Param.beq_iff x, Param.beqList_iff xs]

mutual

def Expr.beq : Expr → Expr → Bool
  | .regexp a0 a1 a2 a3, .regexp b0 b1 b2 b3 =>
    decide (a0 = b0) && decide (a1 = b1) && decide (a2 = b2) && decide (a3 = b3)
  | .ident a0 a1, .ident b0 b1 => decide (a0 = b0) && decide (a1 = b1)
  | .number a0 a1, .number b0 b1 => decide (a0 = b0) && decide (a1 = b1)
  | .bigint a0 a1, .bigint b0 b1 => decide (a0 = b0) && decide (a1 = b1)
  | .string a0 a1, .string b0 b1 => decide (a0 = b0) && decide (a1 = b1)
  | .bool a0 a1, .bool b0 b1 => decide (a0 = b0) && decide (a1 = b1)
  | .null a0, .null b0 => decide (a0 = b0)
  | .this a0, .this b0 => decide (a0 = b0)
  | .array a0 a1, .array b0 b1 => decide (a0 = b0) && Expr.beqList a1 b1
  | .object a0 a1, .object b0 b1 => decide (a0 = b0) && Property.beqList a1 b1
  | .paren a0 a1, .paren b0 b1 => decide (a0 = b0) && Expr.beq a1 b1
  | .member a0 a1 a2, .member b0 b1 b2 => decide (a0 = b0) && Expr.beq a1 b1 && decide (a2 = b2)
  | .optMember a0 a1 a2, .optMember b0 b1 b2 => decide (a0 = b0) && Expr.beq a1 b1 && decide (a2 = b2)
  | .index a0 a1 a2, .index b0 b1 b2 => decide (a0 = b0) && Expr.beq a1 b1 && Expr.beq a2 b2
  | .optIndex a0 a1 a2, .optIndex b0 b1 b2 => decide (a0 = b0) && Expr.beq a1 b1 && Expr.beq a2 b2
  | .call a0 a1 a2, .call b0 b1 b2 => decide (a0 = b0) && Expr.beq a1 b1 && Expr.beqList a2 b2
  | .unary a0 a1 a2, .unary b0 b1 b2 => decide (a0 = b0) && decide (a1 = b1) && Expr.beq a2 b2
  | .prefix a0 a1 a2, .prefix b0 b1 b2 => decide (a0 = b0) && decide (a1 = b1) && Expr.beq a2 b2
  | .postfix a0 a1 a2, .postfix b0 b1 b2 => decide (a0 = b0) && decide (a1 = b1) && Expr.beq a2 b2
  | .binary a0 a1 a2 a3, .binary b0 b1 b2 b3 => decide (a0 = b0) && decide (a1 = b1) && Expr.beq a2 b2 && Expr.beq a3 b3
  | .cond a0 a1 a2 a3, .cond b0 b1 b2 b3 => decide (a0 = b0) && Expr.beq a1 b1 && Expr.beq a2 b2 && Expr.beq a3 b3
  | .assign a0 a1 a2 a3, .assign b0 b1 b2 b3 => decide (a0 = b0) && decide (a1 = b1) && Expr.beq a2 b2 && Expr.beq a3 b3
  | .arrow a0 a1 a2 a3, .arrow b0 b1 b2 b3 =>
    decide (a0 = b0) && decide (a1 = b1) && Param.beqList a2 b2 && Expr.beq a3 b3
  | .arrowBlock a0 a1 a2 a3, .arrowBlock b0 b1 b2 b3 =>
    decide (a0 = b0) && decide (a1 = b1) && Param.beqList a2 b2 && Stmt.beq a3 b3
  | .asConst a0 a1, .asConst b0 b1 => decide (a0 = b0) && Expr.beq a1 b1
  | .satisfies a0 a1 a2, .satisfies b0 b1 b2 => decide (a0 = b0) && Expr.beq a1 b1 && TypeExpr.beq a2 b2
  | .new a0 a1 a2 a3, .new b0 b1 b2 b3 =>
    decide (a0 = b0) && decide (a1 = b1) && TypeExpr.beqList a2 b2 && Expr.beqList a3 b3
  | .spread a0 a1, .spread b0 b1 => decide (a0 = b0) && Expr.beq a1 b1
  | _, _ => false

def Expr.beqList : List Expr → List Expr → Bool
  | [], [] => true
  | x :: xs, y :: ys => Expr.beq x y && Expr.beqList xs ys
  | _, _ => false

def Property.beq : Property → Property → Bool
  | .shorthand a0 a1, .shorthand b0 b1 => decide (a0 = b0) && decide (a1 = b1)
  | .keyValue a0 a1 a2, .keyValue b0 b1 b2 => decide (a0 = b0) && decide (a1 = b1) && Expr.beq a2 b2
  | .spread a0 a1, .spread b0 b1 => decide (a0 = b0) && Expr.beq a1 b1
  | _, _ => false

def Property.beqList : List Property → List Property → Bool
  | [], [] => true
  | x :: xs, y :: ys => Property.beq x y && Property.beqList xs ys
  | _, _ => false

def Expr.beqOpt : Option Expr → Option Expr → Bool
  | none, none => true
  | some x, some y => Expr.beq x y
  | _, _ => false

def VarDecl.beq : VarDecl → VarDecl → Bool
  | ⟨kind, name, type, init⟩, ⟨kind', name', type', init'⟩ =>
    decide (kind = kind') && decide (name = name') && TypeExpr.beqOpt type type' && Expr.beqOpt init init'

def VarDecl.beqOpt : Option VarDecl → Option VarDecl → Bool
  | none, none => true
  | some x, some y => VarDecl.beq x y
  | _, _ => false

def Stmt.beq : Stmt → Stmt → Bool
  | .varDecl a0 a1, .varDecl b0 b1 => decide (a0 = b0) && VarDecl.beq a1 b1
  | .destructure a0 a1 a2 a3 a4, .destructure b0 b1 b2 b3 b4 =>
    decide (a0 = b0) && decide (a1 = b1) && decide (a2 = b2) && TypeExpr.beqOpt a3 b3 && Expr.beq a4 b4
  | .objectDestructure a0 a1 a2 a3 a4, .objectDestructure b0 b1 b2 b3 b4 =>
    decide (a0 = b0) && decide (a1 = b1) && Expr.beq a2 b2 && TypeExpr.beqOpt a3 b3 && Expr.beq a4 b4
  | .exprStmt a0 a1, .exprStmt b0 b1 => decide (a0 = b0) && Expr.beq a1 b1
  | .returnStmt a0 a1, .returnStmt b0 b1 => decide (a0 = b0) && Expr.beqOpt a1 b1
  | .ifStmt a0 a1 a2 a3, .ifStmt b0 b1 b2 b3 => decide (a0 = b0) && Expr.beq a1 b1 && Stmt.beq a2 b2 && Stmt.beqOpt a3 b3
  | .forOfStmt a0 a1 a2 a3 a4, .forOfStmt b0 b1 b2 b3 b4 => decide (a0 = b0) && decide (a1 = b1) && decide (a2 = b2) && Expr.beq a3 b3 && Stmt.beq a4 b4
  | .forOfPattern a0 a1 a2 a3 a4, .forOfPattern b0 b1 b2 b3 b4 => decide (a0 = b0) && decide (a1 = b1) && decide (a2 = b2) && Expr.beq a3 b3 && Stmt.beq a4 b4
  | .forStmt a0 a1 a2 a3 a4, .forStmt b0 b1 b2 b3 b4 => decide (a0 = b0) && VarDecl.beqOpt a1 b1 && Expr.beqOpt a2 b2 && Expr.beqOpt a3 b3 && Stmt.beq a4 b4
  | .whileStmt a0 a1 a2, .whileStmt b0 b1 b2 => decide (a0 = b0) && Expr.beq a1 b1 && Stmt.beq a2 b2
  | .block a0 a1, .block b0 b1 => decide (a0 = b0) && Stmt.beqList a1 b1
  | .breakStmt a0, .breakStmt b0 => decide (a0 = b0)
  | .continueStmt a0, .continueStmt b0 => decide (a0 = b0)
  | .empty a0, .empty b0 => decide (a0 = b0)
  | .switchStmt a0 a1 a2, .switchStmt b0 b1 b2 => decide (a0 = b0) && Expr.beq a1 b1 && Stmt.beqClauses a2 b2
  | .throwStmt a0 a1, .throwStmt b0 b1 => decide (a0 = b0) && Expr.beq a1 b1
  | .tryCatch a0 a1 a2 a3, .tryCatch b0 b1 b2 b3 =>
    decide (a0 = b0) && Stmt.beq a1 b1 && decide (a2 = b2) && Stmt.beq a3 b3
  | .funDecl a0 a1 a2 a3 a4 a5, .funDecl b0 b1 b2 b3 b4 b5 =>
    decide (a0 = b0) && decide (a1 = b1) && decide (a2 = b2) && Param.beqList a3 b3 && TypeExpr.beqOpt a4 b4 &&
      Stmt.beq a5 b5
  | _, _ => false

def Stmt.beqList : List Stmt → List Stmt → Bool
  | [], [] => true
  | x :: xs, y :: ys => Stmt.beq x y && Stmt.beqList xs ys
  | _, _ => false

def Stmt.beqOpt : Option Stmt → Option Stmt → Bool
  | none, none => true
  | some x, some y => Stmt.beq x y
  | _, _ => false

def Stmt.beqClauses : List (Option Expr × List Stmt) → List (Option Expr × List Stmt) → Bool
  | [], [] => true
  | (t, b) :: xs, (u, c) :: ys => Expr.beqOpt t u && Stmt.beqList b c && Stmt.beqClauses xs ys
  | _, _ => false

end

mutual

theorem Expr.beq_iff : (a b : Expr) → Expr.beq a b = true ↔ a = b
  | .regexp a0 a1 a2 a3, b => by
    cases b <;> simp [and_assoc, Expr.beq]
  | .ident a0 a1, b => by
    cases b <;> simp [and_assoc, Expr.beq]
  | .number a0 a1, b => by
    cases b <;> simp [and_assoc, Expr.beq]
  | .bigint a0 a1, b => by
    cases b <;> simp [and_assoc, Expr.beq]
  | .string a0 a1, b => by
    cases b <;> simp [and_assoc, Expr.beq]
  | .bool a0 a1, b => by
    cases b <;> simp [and_assoc, Expr.beq]
  | .null a0, b => by
    cases b <;> simp [and_assoc, Expr.beq]
  | .this a0, b => by
    cases b <;> simp [and_assoc, Expr.beq]
  | .array a0 a1, b => by
    cases b <;> simp [and_assoc, Expr.beq, Expr.beqList_iff a1]
  | .object a0 a1, b => by
    cases b <;> simp [and_assoc, Expr.beq, Property.beqList_iff a1]
  | .paren a0 a1, b => by
    cases b <;> simp [and_assoc, Expr.beq, Expr.beq_iff a1]
  | .member a0 a1 a2, b => by
    cases b <;> simp [and_assoc, Expr.beq, Expr.beq_iff a1]
  | .optMember a0 a1 a2, b => by
    cases b <;> simp [and_assoc, Expr.beq, Expr.beq_iff a1]
  | .index a0 a1 a2, b => by
    cases b <;> simp [and_assoc, Expr.beq, Expr.beq_iff a1, Expr.beq_iff a2]
  | .optIndex a0 a1 a2, b => by
    cases b <;> simp [and_assoc, Expr.beq, Expr.beq_iff a1, Expr.beq_iff a2]
  | .call a0 a1 a2, b => by
    cases b <;> simp [and_assoc, Expr.beq, Expr.beq_iff a1, Expr.beqList_iff a2]
  | .unary a0 a1 a2, b => by
    cases b <;> simp [and_assoc, Expr.beq, Expr.beq_iff a2]
  | .prefix a0 a1 a2, b => by
    cases b <;> simp [and_assoc, Expr.beq, Expr.beq_iff a2]
  | .postfix a0 a1 a2, b => by
    cases b <;> simp [and_assoc, Expr.beq, Expr.beq_iff a2]
  | .binary a0 a1 a2 a3, b => by
    cases b <;> simp [and_assoc, Expr.beq, Expr.beq_iff a2, Expr.beq_iff a3]
  | .cond a0 a1 a2 a3, b => by
    cases b <;> simp [and_assoc, Expr.beq, Expr.beq_iff a1, Expr.beq_iff a2, Expr.beq_iff a3]
  | .assign a0 a1 a2 a3, b => by
    cases b <;> simp [and_assoc, Expr.beq, Expr.beq_iff a2, Expr.beq_iff a3]
  | .arrow a0 a1 a2 a3, b => by
    cases b <;> simp [and_assoc, Expr.beq, Param.beqList_iff a2, Expr.beq_iff a3]
  | .arrowBlock a0 a1 a2 a3, b => by
    cases b <;> simp [and_assoc, Expr.beq, Param.beqList_iff a2, Stmt.beq_iff a3]
  | .asConst a0 a1, b => by
    cases b <;> simp [and_assoc, Expr.beq, Expr.beq_iff a1]
  | .satisfies a0 a1 a2, b => by
    cases b <;> simp [and_assoc, Expr.beq, Expr.beq_iff a1, TypeExpr.beq_iff a2]
  | .new a0 a1 a2 a3, b => by
    cases b <;> simp [and_assoc, Expr.beq, TypeExpr.beqList_iff a2, Expr.beqList_iff a3]
  | .spread a0 a1, b => by
    cases b <;> simp [and_assoc, Expr.beq, Expr.beq_iff a1]
  termination_by structural x _ => x

theorem Expr.beqList_iff : (xs ys : List Expr) → Expr.beqList xs ys = true ↔ xs = ys
  | [], ys => by cases ys <;> simp [and_assoc, Expr.beqList]
  | x :: xs, ys => by
    cases ys <;> simp [and_assoc, Expr.beqList, Expr.beq_iff x, Expr.beqList_iff xs]
  termination_by structural x _ => x

theorem Property.beq_iff : (a b : Property) → Property.beq a b = true ↔ a = b
  | .shorthand a0 a1, b => by
    cases b <;> simp [and_assoc, Property.beq]
  | .keyValue a0 a1 a2, b => by
    cases b <;> simp [and_assoc, Property.beq, Expr.beq_iff a2]
  | .spread a0 a1, b => by
    cases b <;> simp [and_assoc, Property.beq, Expr.beq_iff a1]
  termination_by structural x _ => x

theorem Property.beqList_iff : (xs ys : List Property) → Property.beqList xs ys = true ↔ xs = ys
  | [], ys => by cases ys <;> simp [and_assoc, Property.beqList]
  | x :: xs, ys => by
    cases ys <;> simp [and_assoc, Property.beqList, Property.beq_iff x, Property.beqList_iff xs]
  termination_by structural x _ => x

theorem Expr.beqOpt_iff : (o p : Option Expr) → Expr.beqOpt o p = true ↔ o = p
  | none, p => by cases p <;> simp [and_assoc, Expr.beqOpt]
  | some x, p => by
    cases p <;> simp [and_assoc, Expr.beqOpt, Expr.beq_iff x]
  termination_by structural x _ => x

theorem VarDecl.beq_iff : (a b : VarDecl) → VarDecl.beq a b = true ↔ a = b
  | ⟨kind, name, type, init⟩, b => by
    cases b
    simp [and_assoc, VarDecl.beq, TypeExpr.beqOpt_iff type, Expr.beqOpt_iff init]
  termination_by structural x _ => x

theorem VarDecl.beqOpt_iff : (o p : Option VarDecl) → VarDecl.beqOpt o p = true ↔ o = p
  | none, p => by cases p <;> simp [VarDecl.beqOpt]
  | some x, p => by
    cases p <;> simp [VarDecl.beqOpt, VarDecl.beq_iff x]
  termination_by structural x _ => x

theorem Stmt.beq_iff : (a b : Stmt) → Stmt.beq a b = true ↔ a = b
  | .varDecl a0 a1, b => by
    cases b <;> simp [and_assoc, Stmt.beq, VarDecl.beq_iff a1]
  | .destructure a0 a1 a2 a3 a4, b => by
    cases b <;> simp [and_assoc, Stmt.beq, TypeExpr.beqOpt_iff a3, Expr.beq_iff a4]
  | .objectDestructure a0 a1 a2 a3 a4, b => by
    cases b <;> simp [and_assoc, Stmt.beq, Expr.beq_iff a2, TypeExpr.beqOpt_iff a3, Expr.beq_iff a4]
  | .exprStmt a0 a1, b => by
    cases b <;> simp [and_assoc, Stmt.beq, Expr.beq_iff a1]
  | .returnStmt a0 a1, b => by
    cases b <;> simp [and_assoc, Stmt.beq, Expr.beqOpt_iff a1]
  | .ifStmt a0 a1 a2 a3, b => by
    cases b <;> simp [and_assoc, Stmt.beq, Expr.beq_iff a1, Stmt.beq_iff a2, Stmt.beqOpt_iff a3]
  | .forOfStmt a0 a1 a2 a3 a4, b => by
    cases b <;> simp [and_assoc, Stmt.beq, Expr.beq_iff a3, Stmt.beq_iff a4]
  | .forOfPattern a0 a1 a2 a3 a4, b => by
    cases b <;> simp [and_assoc, Stmt.beq, Expr.beq_iff a3, Stmt.beq_iff a4]
  | .forStmt a0 a1 a2 a3 a4, b => by
    cases b <;> simp [and_assoc, Stmt.beq, VarDecl.beqOpt_iff a1, Expr.beqOpt_iff a2, Expr.beqOpt_iff a3,
      Stmt.beq_iff a4]
  | .whileStmt a0 a1 a2, b => by
    cases b <;> simp [and_assoc, Stmt.beq, Expr.beq_iff a1, Stmt.beq_iff a2]
  | .block a0 a1, b => by
    cases b <;> simp [and_assoc, Stmt.beq, Stmt.beqList_iff a1]
  | .breakStmt a0, b => by
    cases b <;> simp [and_assoc, Stmt.beq]
  | .continueStmt a0, b => by
    cases b <;> simp [and_assoc, Stmt.beq]
  | .empty a0, b => by
    cases b <;> simp [and_assoc, Stmt.beq]
  | .switchStmt a0 a1 a2, b => by
    cases b <;> simp [and_assoc, Stmt.beq, Expr.beq_iff a1, Stmt.beqClauses_iff a2]
  | .throwStmt a0 a1, b => by
    cases b <;> simp [and_assoc, Stmt.beq, Expr.beq_iff a1]
  | .tryCatch a0 a1 a2 a3, b => by
    cases b <;> simp [and_assoc, Stmt.beq, Stmt.beq_iff a1, Stmt.beq_iff a3]
  | .funDecl a0 a1 a2 a3 a4 a5, b => by
    cases b <;> simp [and_assoc, Stmt.beq, Param.beqList_iff a3, TypeExpr.beqOpt_iff a4, Stmt.beq_iff a5]
  termination_by structural x _ => x

theorem Stmt.beqList_iff : (xs ys : List Stmt) → Stmt.beqList xs ys = true ↔ xs = ys
  | [], ys => by cases ys <;> simp [and_assoc, Stmt.beqList]
  | x :: xs, ys => by
    cases ys <;> simp [and_assoc, Stmt.beqList, Stmt.beq_iff x, Stmt.beqList_iff xs]
  termination_by structural x _ => x

theorem Stmt.beqOpt_iff : (o p : Option Stmt) → Stmt.beqOpt o p = true ↔ o = p
  | none, p => by cases p <;> simp [and_assoc, Stmt.beqOpt]
  | some x, p => by
    cases p <;> simp [and_assoc, Stmt.beqOpt, Stmt.beq_iff x]
  termination_by structural x _ => x

theorem Stmt.beqClauses_iff : (xs ys : List (Option Expr × List Stmt)) → Stmt.beqClauses xs ys = true ↔ xs = ys
  | [], ys => by cases ys <;> simp [Stmt.beqClauses]
  | (t, b) :: xs, ys => by
    cases ys with
    | nil => simp [Stmt.beqClauses]
    | cons y ys =>
      obtain ⟨u, c⟩ := y
      simp [and_assoc, Stmt.beqClauses, Expr.beqOpt_iff t, Stmt.beqList_iff b, Stmt.beqClauses_iff xs]
  termination_by structural x _ => x

end

def Field.beq (a b : Field) : Bool := decide (a.span = b.span) && decide (a.readonly = b.readonly) && decide (a.name = b.name) && decide (a.optional = b.optional) && TypeExpr.beq a.type b.type

theorem Field.beq_iff (a b : Field) : Field.beq a b = true ↔ a = b := by
  obtain ⟨span, readonly, name, optional, type⟩ := a
  cases b
  simp [and_assoc, Field.beq, TypeExpr.beq_iff type]

def Field.beqList : List Field → List Field → Bool
  | [], [] => true
  | x :: xs, y :: ys => Field.beq x y && Field.beqList xs ys
  | _, _ => false

theorem Field.beqList_iff : (xs ys : List Field) → Field.beqList xs ys = true ↔ xs = ys
  | [], ys => by cases ys <;> simp [and_assoc, Field.beqList]
  | x :: xs, ys => by
    cases ys <;> simp [and_assoc, Field.beqList, Field.beq_iff x, Field.beqList_iff xs]

def CtorParam.beq (a b : CtorParam) : Bool := decide (a.readonly = b.readonly) && Param.beq a.param b.param

theorem CtorParam.beq_iff (a b : CtorParam) : CtorParam.beq a b = true ↔ a = b := by
  obtain ⟨r, p⟩ := a
  cases b
  simp [CtorParam.beq, Param.beq_iff p]

def CtorParam.beqList : List CtorParam → List CtorParam → Bool
  | [], [] => true
  | x :: xs, y :: ys => CtorParam.beq x y && CtorParam.beqList xs ys
  | _, _ => false

theorem CtorParam.beqList_iff : (xs ys : List CtorParam) → CtorParam.beqList xs ys = true ↔ xs = ys
  | [], ys => by cases ys <;> simp [CtorParam.beqList]
  | x :: xs, ys => by
    cases ys <;> simp [CtorParam.beqList, CtorParam.beq_iff x, CtorParam.beqList_iff xs]

/-- The constructor of an error class: its parameters and its message. -/
def ctorBeq : Option ErrorCtor → Option ErrorCtor → Bool
  | none, none => true
  | some (ps, m, name), some (qs, n, other) =>
    CtorParam.beqList ps qs && Expr.beq m n && name == other
  | _, _ => false

theorem ctorBeq_iff : (a b : Option ErrorCtor) → ctorBeq a b = true ↔ a = b
  | none, b => by cases b <;> simp [ctorBeq]
  | some (ps, m, name), b => by
    cases b with
    | none => simp [ctorBeq]
    | some q => obtain ⟨qs, n, other⟩ := q; simp [ctorBeq, CtorParam.beqList_iff ps, Expr.beq_iff m, Bool.and_assoc]

def ClassMethod.beq (a b : ClassMethod) : Bool :=
  decide (a.span = b.span) && decide (a.name = b.name) &&
    Param.beqList a.params b.params && TypeExpr.beqOpt a.returnType b.returnType &&
    Stmt.beq a.body b.body

def ClassMethod.beqList : List ClassMethod → List ClassMethod → Bool
  | [], [] => true
  | a :: as, b :: bs => ClassMethod.beq a b && ClassMethod.beqList as bs
  | _, _ => false

theorem ClassMethod.beq_iff (a b : ClassMethod) : ClassMethod.beq a b = true ↔ a = b := by
  obtain ⟨span, name, params, returnType, body⟩ := a
  cases b
  simp [ClassMethod.beq, and_assoc, Param.beqList_iff params,
    TypeExpr.beqOpt_iff returnType, Stmt.beq_iff body]

theorem ClassMethod.beqList_iff :
    (xs ys : List ClassMethod) → ClassMethod.beqList xs ys = true ↔ xs = ys
  | [], ys => by cases ys <;> simp [ClassMethod.beqList]
  | x :: xs, ys => by
    cases ys <;> simp [ClassMethod.beqList, ClassMethod.beq_iff x, ClassMethod.beqList_iff xs]

def ClassMember.beq : ClassMember → ClassMember → Bool
  | .field a, .field b => Field.beq a b
  | .ctor ps body, .ctor qs body' => CtorParam.beqList ps qs && Stmt.beq body body'
  | .method a, .method b => ClassMethod.beq a b
  | _, _ => false

def ClassMember.beqList : List ClassMember → List ClassMember → Bool
  | [], [] => true
  | a :: as, b :: bs => ClassMember.beq a b && ClassMember.beqList as bs
  | _, _ => false

theorem ClassMember.beq_iff (a b : ClassMember) : ClassMember.beq a b = true ↔ a = b := by
  cases a <;> cases b <;>
    simp [ClassMember.beq, Field.beq_iff, CtorParam.beqList_iff, Stmt.beq_iff,
      ClassMethod.beq_iff]

theorem ClassMember.beqList_iff :
    (xs ys : List ClassMember) → ClassMember.beqList xs ys = true ↔ xs = ys
  | [], ys => by cases ys <;> simp [ClassMember.beqList]
  | x :: xs, ys => by
    cases ys <;> simp [ClassMember.beqList, ClassMember.beq_iff x, ClassMember.beqList_iff xs]

def ClassDecl.beq (a b : ClassDecl) : Bool :=
  decide (a.span = b.span) && decide (a.exported = b.exported) &&
    decide (a.name = b.name) && ClassMember.beqList a.members b.members

theorem ClassDecl.beq_iff (a b : ClassDecl) : ClassDecl.beq a b = true ↔ a = b := by
  obtain ⟨span, exported, name, members⟩ := a
  cases b
  simp [ClassDecl.beq, and_assoc, ClassMember.beqList_iff members]

def Decl.beq : Decl → Decl → Bool
  | .import a0 a1 a2, .import b0 b1 b2 => decide (a0 = b0) && decide (a1 = b1) && decide (a2 = b2)
  | .exports a0 a1 a2, .exports b0 b1 b2 => decide (a0 = b0) && decide (a1 = b1) && decide (a2 = b2)
  | .function a0 a1 a2 a6 a3 a4 a5, .function b0 b1 b2 b6 b3 b4 b5 => decide (a0 = b0) && decide (a1 = b1) && decide (a2 = b2) && decide (a6 = b6) && Param.beqList a3 b3 && TypeExpr.beqOpt a4 b4 && Stmt.beq a5 b5
  | .interface a0 a1 a2 a4 a3, .interface b0 b1 b2 b4 b3 => decide (a0 = b0) && decide (a1 = b1) && decide (a2 = b2) && decide (a4 = b4) && Field.beqList a3 b3
  | .typeAlias a0 a1 a2 a4 a3, .typeAlias b0 b1 b2 b4 b3 => decide (a0 = b0) && decide (a1 = b1) && decide (a2 = b2) && decide (a4 = b4) && TypeExpr.beq a3 b3
  | .enum a0 a1 a2 a3, .enum b0 b1 b2 b3 => decide (a0 = b0) && decide (a1 = b1) && decide (a2 = b2) && decide (a3 = b3)
  | .classDecl a, .classDecl b => ClassDecl.beq a b
  | .errorClass a0 a1 a2 a3, .errorClass b0 b1 b2 b3 => decide (a0 = b0) && decide (a1 = b1) && decide (a2 = b2) && ctorBeq a3 b3
  | .exportedVar a0 a1, .exportedVar b0 b1 => decide (a0 = b0) && VarDecl.beq a1 b1
  | .stmt a0, .stmt b0 => Stmt.beq a0 b0
  | _, _ => false

theorem Decl.beq_iff : (a b : Decl) → Decl.beq a b = true ↔ a = b
  | .import a0 a1 a2, b => by
    cases b <;> simp [and_assoc, Decl.beq]
  | .exports a0 a1 a2, b => by
    cases b <;> simp [and_assoc, Decl.beq]
  | .function a0 a1 a2 a6 a3 a4 a5, b => by
    cases b <;> simp [and_assoc, Decl.beq, Param.beqList_iff a3, TypeExpr.beqOpt_iff a4, Stmt.beq_iff a5]
  | .interface a0 a1 a2 a4 a3, b => by
    cases b <;> simp [and_assoc, Decl.beq, Field.beqList_iff a3]
  | .typeAlias a0 a1 a2 a4 a3, b => by
    cases b <;> simp [and_assoc, Decl.beq, TypeExpr.beq_iff a3]
  | .enum a0 a1 a2 a3, b => by
    cases b <;> simp [and_assoc, Decl.beq]
  | .classDecl a, b => by
    cases b <;> simp [and_assoc, Decl.beq, ClassDecl.beq_iff a]
  | .errorClass a0 a1 a2 a3, b => by
    cases b <;> simp [and_assoc, Decl.beq, ctorBeq_iff a3]
  | .exportedVar a0 a1, b => by
    cases b <;> simp [and_assoc, Decl.beq, VarDecl.beq_iff a1]
  | .stmt a0, b => by
    cases b <;> simp [and_assoc, Decl.beq, Stmt.beq_iff a0]

def Decl.beqList : List Decl → List Decl → Bool
  | [], [] => true
  | x :: xs, y :: ys => Decl.beq x y && Decl.beqList xs ys
  | _, _ => false

theorem Decl.beqList_iff : (xs ys : List Decl) → Decl.beqList xs ys = true ↔ xs = ys
  | [], ys => by cases ys <;> simp [and_assoc, Decl.beqList]
  | x :: xs, ys => by
    cases ys <;> simp [and_assoc, Decl.beqList, Decl.beq_iff x, Decl.beqList_iff xs]

def Module.beq (a b : Module) : Bool := Decl.beqList a.decls b.decls

theorem Module.beq_iff (a b : Module) : Module.beq a b = true ↔ a = b := by
  obtain ⟨decls⟩ := a
  cases b
  simp [and_assoc, Module.beq, Decl.beqList_iff decls]

instance : DecidableEq Stmt := fun a b => decidable_of_iff _ (Stmt.beq_iff a b)

/-- A statement shows as a placeholder. Only a closure value of the spec
holds one, and no output prints it. -/
instance : Repr Stmt := ⟨fun _ _ => "<statement>"⟩

end tolean.TypeScript.Syntax
