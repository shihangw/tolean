import tolean.TypeScript.Syntax.Ast

/-!
The fuel bound for a statement includes blocks inside expressions. An arrow
body starts another block parser, even when the arrow occurs in a return or
an argument.
-/
namespace tolean.TypeScript.Syntax

mutual

/-- The greatest statement depth reached through a block arrow in `e`.
Ordinary expression nesting does not use statement-parser fuel. -/
def Expr.blockDepth : Expr → Nat
  | .arrowBlock _ _ _ b => b.depth + 1
  | .array _ es | .new _ _ _ es => Expr.blockDepthOf es
  | .object _ ps => Property.blockDepthOf ps
  | .paren _ e | .member _ e _ | .optMember _ e _ | .unary _ _ e | .prefix _ _ e
  | .postfix _ _ e | .arrow _ _ _ e | .asConst _ e | .satisfies _ e _ | .spread _ e => e.blockDepth
  | .index _ a b | .optIndex _ a b | .binary _ _ a b | .assign _ _ a b => max a.blockDepth b.blockDepth
  | .call _ e es => max e.blockDepth (Expr.blockDepthOf es)
  | .cond _ t a b => max t.blockDepth (max a.blockDepth b.blockDepth)
  | .ident .. | .number .. | .bigint .. | .string .. | .regexp .. | .bool .. | .null _ | .this _ => 0

def Expr.blockDepthOf : List Expr → Nat
  | [] => 0
  | e :: es => max e.blockDepth (Expr.blockDepthOf es)

def Expr.blockDepthOpt : Option Expr → Nat
  | none => 0
  | some e => e.blockDepth

def Property.blockDepth : Property → Nat
  | .shorthand .. => 0
  | .keyValue _ _ e | .spread _ e => e.blockDepth

def Property.blockDepthOf : List Property → Nat
  | [] => 0
  | p :: ps => max p.blockDepth (Property.blockDepthOf ps)

def VarDecl.blockDepth : VarDecl → Nat
  | ⟨_, _, _, init⟩ => Expr.blockDepthOpt init

def VarDecl.blockDepthOpt : Option VarDecl → Nat
  | none => 0
  | some d => d.blockDepth

/-- How deep statements nest, including statements in block-arrow bodies. -/
def Stmt.depth : Stmt → Nat
  | .varDecl _ d => d.blockDepth
  | .destructure _ _ _ _ e | .exprStmt _ e | .throwStmt _ e => e.blockDepth
  | .objectDestructure _ _ p _ e => max p.blockDepth e.blockDepth
  | .returnStmt _ e => Expr.blockDepthOpt e
  | .tryCatch _ b _ h => max b.depth h.depth + 1
  | .ifStmt _ test t none => max test.blockDepth t.depth + 1
  | .ifStmt _ test t (some e) => max test.blockDepth (max t.depth e.depth) + 1
  | .forOfStmt _ _ _ it b | .forOfPattern _ _ _ it b =>
    max it.blockDepth b.depth + 1
  | .forStmt _ init test update b =>
    max (max (VarDecl.blockDepthOpt init) (Expr.blockDepthOpt test))
      (max (Expr.blockDepthOpt update) b.depth) + 1
  | .whileStmt _ test b => max test.blockDepth b.depth + 1
  | .block _ body => Stmt.depthOf body + 1
  | .switchStmt _ disc cs => max disc.blockDepth (Stmt.depthClauses cs) + 1
  | .funDecl _ _ _ _ _ b => b.depth + 1
  | .breakStmt _ | .continueStmt _ | .empty _ => 0

def Stmt.depthOf : List Stmt → Nat
  | [] => 0
  | s :: ss => max s.depth (Stmt.depthOf ss)

def Stmt.depthClauses : List (Option Expr × List Stmt) → Nat
  | [] => 0
  | (test, b) :: cs =>
    max (max (Expr.blockDepthOpt test) (Stmt.depthOf b)) (Stmt.depthClauses cs)

end

theorem Expr.blockDepth_le_blockDepthOf {x : Expr} :
    ∀ {es : List Expr}, x ∈ es → x.blockDepth ≤ Expr.blockDepthOf es
  | e :: es, h => by
    simp only [List.mem_cons] at h
    rcases h with rfl | h
    · simp only [Expr.blockDepthOf]; omega
    · have := Expr.blockDepth_le_blockDepthOf h
      simp only [Expr.blockDepthOf]
      omega

theorem Property.blockDepth_le_blockDepthOf {q : Property} :
    ∀ {ps : List Property}, q ∈ ps → q.blockDepth ≤ Property.blockDepthOf ps
  | p :: ps, h => by
    simp only [List.mem_cons] at h
    rcases h with rfl | h
    · simp only [Property.blockDepthOf]; omega
    · have := Property.blockDepth_le_blockDepthOf h
      simp only [Property.blockDepthOf]
      omega

theorem Stmt.testDepth_le_depthClauses :
    ∀ {cs : List (Option Expr × List Stmt)} {c : Option Expr × List Stmt}, c ∈ cs →
      Expr.blockDepthOpt c.1 ≤ Stmt.depthClauses cs
  | (t, b) :: cs, c, hc => by
    simp only [List.mem_cons] at hc
    rcases hc with rfl | hc
    · simp only [Stmt.depthClauses]; omega
    · have := Stmt.testDepth_le_depthClauses hc
      simp only [Stmt.depthClauses]; omega

mutual

/-- This test visits every expression child and finds any block arrow. -/
def Expr.hasBlockArrow : Expr → Bool
  | .arrowBlock .. => true
  | .array _ es | .new _ _ _ es => Expr.hasBlockArrowOf es
  | .object _ ps => Property.hasBlockArrowOf ps
  | .paren _ e | .member _ e _ | .optMember _ e _ | .unary _ _ e | .prefix _ _ e
  | .postfix _ _ e | .arrow _ _ _ e | .asConst _ e | .satisfies _ e _ | .spread _ e => e.hasBlockArrow
  | .index _ a b | .optIndex _ a b | .binary _ _ a b | .assign _ _ a b => a.hasBlockArrow || b.hasBlockArrow
  | .call _ e es => e.hasBlockArrow || Expr.hasBlockArrowOf es
  | .cond _ t a b => t.hasBlockArrow || a.hasBlockArrow || b.hasBlockArrow
  | .ident .. | .number .. | .bigint .. | .string .. | .regexp .. | .bool .. | .null _ | .this _ => false

def Expr.hasBlockArrowOf : List Expr → Bool
  | [] => false
  | e :: es => e.hasBlockArrow || Expr.hasBlockArrowOf es

def Expr.hasBlockArrowOpt : Option Expr → Bool
  | none => false
  | some e => e.hasBlockArrow

def Property.hasBlockArrow : Property → Bool
  | .shorthand .. => false
  | .keyValue _ _ e | .spread _ e => e.hasBlockArrow

def Property.hasBlockArrowOf : List Property → Bool
  | [] => false
  | p :: ps => p.hasBlockArrow || Property.hasBlockArrowOf ps

end

mutual

def Stmt.hasBlockArrow : Stmt → Bool
  | .varDecl _ d => Expr.hasBlockArrowOpt d.init
  | .destructure _ _ _ _ e | .exprStmt _ e | .throwStmt _ e => e.hasBlockArrow
  | .objectDestructure _ _ p _ e => p.hasBlockArrow || e.hasBlockArrow
  | .returnStmt _ e => Expr.hasBlockArrowOpt e
  | .tryCatch _ b _ h => b.hasBlockArrow || h.hasBlockArrow
  | .ifStmt _ test t none => test.hasBlockArrow || t.hasBlockArrow
  | .ifStmt _ test t (some e) => test.hasBlockArrow || t.hasBlockArrow || e.hasBlockArrow
  | .forOfStmt _ _ _ it b | .forOfPattern _ _ _ it b | .whileStmt _ it b =>
    it.hasBlockArrow || b.hasBlockArrow
  | .forStmt _ init test update b =>
    (match init with | none => false | some d => Expr.hasBlockArrowOpt d.init) ||
      Expr.hasBlockArrowOpt test || Expr.hasBlockArrowOpt update || b.hasBlockArrow
  | .block _ body => Stmt.hasBlockArrowOf body
  | .switchStmt _ disc cs => disc.hasBlockArrow || Stmt.hasBlockArrowClauses cs
  | .funDecl _ _ _ _ _ b => b.hasBlockArrow
  | .breakStmt _ | .continueStmt _ | .empty _ => false

def Stmt.hasBlockArrowOf : List Stmt → Bool
  | [] => false
  | s :: ss => s.hasBlockArrow || Stmt.hasBlockArrowOf ss

def Stmt.hasBlockArrowClauses : List (Option Expr × List Stmt) → Bool
  | [] => false
  | (test, b) :: cs =>
    Expr.hasBlockArrowOpt test || Stmt.hasBlockArrowOf b || Stmt.hasBlockArrowClauses cs

end

mutual

/-- The statement-only depth used before block arrows were expressions. -/
def Stmt.statementDepth : Stmt → Nat
  | .tryCatch _ b _ h => max b.statementDepth h.statementDepth + 1
  | .ifStmt _ _ t none => t.statementDepth + 1
  | .ifStmt _ _ t (some e) => max t.statementDepth e.statementDepth + 1
  | .forOfStmt _ _ _ _ b | .forOfPattern _ _ _ _ b | .forStmt _ _ _ _ b | .whileStmt _ _ b =>
    b.statementDepth + 1
  | .block _ body => Stmt.statementDepthOf body + 1
  | .switchStmt _ _ cs => Stmt.statementDepthClauses cs + 1
  | .funDecl _ _ _ _ _ b => b.statementDepth + 1
  | .varDecl .. | .destructure .. | .objectDestructure .. | .exprStmt .. | .returnStmt ..
  | .breakStmt _ | .continueStmt _ | .empty _ | .throwStmt .. => 0

def Stmt.statementDepthOf : List Stmt → Nat
  | [] => 0
  | s :: ss => max s.statementDepth (Stmt.statementDepthOf ss)

def Stmt.statementDepthClauses : List (Option Expr × List Stmt) → Nat
  | [] => 0
  | (_, b) :: cs => max (Stmt.statementDepthOf b) (Stmt.statementDepthClauses cs)

end

mutual

theorem Expr.blockDepth_eq_zero : ∀ e : Expr, e.blockDepth = 0 ↔ e.hasBlockArrow = false
  | .arrowBlock .. => by simp [Expr.blockDepth, Expr.hasBlockArrow]
  | .array _ es => by simp [Expr.blockDepth, Expr.hasBlockArrow, Expr.blockDepthOf_eq_zero]
  | .new _ _ _ es => by simp [Expr.blockDepth, Expr.hasBlockArrow, Expr.blockDepthOf_eq_zero]
  | .object _ ps => by simp [Expr.blockDepth, Expr.hasBlockArrow, Property.blockDepthOf_eq_zero]
  | .paren _ e | .member _ e _ | .optMember _ e _ | .unary _ _ e | .prefix _ _ e
  | .postfix _ _ e | .arrow _ _ _ e | .asConst _ e | .satisfies _ e _ | .spread _ e => by
    simp [Expr.blockDepth, Expr.hasBlockArrow, Expr.blockDepth_eq_zero e]
  | .index _ a b | .optIndex _ a b | .binary _ _ a b | .assign _ _ a b => by
    simp [Expr.blockDepth, Expr.hasBlockArrow, Expr.blockDepth_eq_zero a, Expr.blockDepth_eq_zero b]
  | .call _ e es => by
    simp [Expr.blockDepth, Expr.hasBlockArrow, Expr.blockDepth_eq_zero e, Expr.blockDepthOf_eq_zero es]
  | .cond _ t a b => by
    simp [Expr.blockDepth, Expr.hasBlockArrow,
      Expr.blockDepth_eq_zero t, Expr.blockDepth_eq_zero a, Expr.blockDepth_eq_zero b, and_assoc]
  | .ident .. | .number .. | .bigint .. | .string .. | .regexp .. | .bool .. | .null _ | .this _ => by
    simp [Expr.blockDepth, Expr.hasBlockArrow]

theorem Expr.blockDepthOf_eq_zero : ∀ es : List Expr,
    Expr.blockDepthOf es = 0 ↔ Expr.hasBlockArrowOf es = false
  | [] => by simp [Expr.blockDepthOf, Expr.hasBlockArrowOf]
  | e :: es => by
    simp [Expr.blockDepthOf, Expr.hasBlockArrowOf, Expr.blockDepth_eq_zero e, Expr.blockDepthOf_eq_zero es]

theorem Property.blockDepth_eq_zero : ∀ p : Property, p.blockDepth = 0 ↔ p.hasBlockArrow = false
  | .shorthand .. => by simp [Property.blockDepth, Property.hasBlockArrow]
  | .keyValue _ _ e | .spread _ e => by
    simp [Property.blockDepth, Property.hasBlockArrow, Expr.blockDepth_eq_zero e]

theorem Property.blockDepthOf_eq_zero : ∀ ps : List Property,
    Property.blockDepthOf ps = 0 ↔ Property.hasBlockArrowOf ps = false
  | [] => by simp [Property.blockDepthOf, Property.hasBlockArrowOf]
  | p :: ps => by
    simp [Property.blockDepthOf, Property.hasBlockArrowOf,
      Property.blockDepth_eq_zero p, Property.blockDepthOf_eq_zero ps]

end

theorem Expr.blockDepthOpt_eq_zero {e : Option Expr} (h : Expr.hasBlockArrowOpt e = false) :
    Expr.blockDepthOpt e = 0 := by
  cases e with
  | none => rfl
  | some e => exact (Expr.blockDepth_eq_zero e).mpr h

mutual

/-- The extended bound agrees with the old bound on every tree without a
block arrow. -/
theorem Stmt.depth_eq_statementDepth : ∀ st : Stmt, st.hasBlockArrow = false →
    st.depth = st.statementDepth
  | .varDecl _ ⟨_, _, _, init⟩, h => Expr.blockDepthOpt_eq_zero h
  | .destructure _ _ _ _ e, h | .exprStmt _ e, h | .throwStmt _ e, h =>
    (Expr.blockDepth_eq_zero e).mpr h
  | .objectDestructure _ _ p _ e, h => by
    simp only [Stmt.hasBlockArrow, Bool.or_eq_false_iff] at h
    simp [Stmt.depth, Stmt.statementDepth, (Expr.blockDepth_eq_zero p).mpr h.1,
      (Expr.blockDepth_eq_zero e).mpr h.2]
  | .returnStmt _ e, h => Expr.blockDepthOpt_eq_zero h
  | .tryCatch _ b _ handler, h => by
    simp only [Stmt.hasBlockArrow, Bool.or_eq_false_iff] at h
    simp [Stmt.depth, Stmt.statementDepth, Stmt.depth_eq_statementDepth b h.1,
      Stmt.depth_eq_statementDepth handler h.2]
  | .ifStmt _ test t none, h => by
    simp only [Stmt.hasBlockArrow, Bool.or_eq_false_iff] at h
    simp [Stmt.depth, Stmt.statementDepth, (Expr.blockDepth_eq_zero test).mpr h.1,
      Stmt.depth_eq_statementDepth t h.2]
  | .ifStmt _ test t (some e), h => by
    simp only [Stmt.hasBlockArrow, Bool.or_eq_false_iff] at h
    simp [Stmt.depth, Stmt.statementDepth, (Expr.blockDepth_eq_zero test).mpr h.1.1,
      Stmt.depth_eq_statementDepth t h.1.2, Stmt.depth_eq_statementDepth e h.2]
  | .forOfStmt _ _ _ it b, h | .forOfPattern _ _ _ it b, h | .whileStmt _ it b, h => by
    simp only [Stmt.hasBlockArrow, Bool.or_eq_false_iff] at h
    simp [Stmt.depth, Stmt.statementDepth, (Expr.blockDepth_eq_zero it).mpr h.1,
      Stmt.depth_eq_statementDepth b h.2]
  | .forStmt _ init test update b, h => by
    simp only [Stmt.hasBlockArrow, Bool.or_eq_false_iff] at h
    have hi : VarDecl.blockDepthOpt init = 0 := by
      cases init with
      | none => rfl
      | some d =>
        cases d
        exact Expr.blockDepthOpt_eq_zero h.1.1.1
    simp [Stmt.depth, Stmt.statementDepth, hi, Expr.blockDepthOpt_eq_zero h.1.1.2,
      Expr.blockDepthOpt_eq_zero h.1.2, Stmt.depth_eq_statementDepth b h.2]
  | .block _ body, h => by
    simp [Stmt.depth, Stmt.statementDepth, Stmt.depthOf_eq_statementDepthOf body h]
  | .switchStmt _ disc cs, h => by
    simp only [Stmt.hasBlockArrow, Bool.or_eq_false_iff] at h
    simp [Stmt.depth, Stmt.statementDepth, (Expr.blockDepth_eq_zero disc).mpr h.1,
      Stmt.depthClauses_eq_statementDepthClauses cs h.2]
  | .funDecl _ _ _ _ _ b, h => by
    simp [Stmt.depth, Stmt.statementDepth, Stmt.depth_eq_statementDepth b h]
  | .breakStmt _, _ | .continueStmt _, _ | .empty _, _ => rfl

theorem Stmt.depthOf_eq_statementDepthOf : ∀ ss : List Stmt, Stmt.hasBlockArrowOf ss = false →
    Stmt.depthOf ss = Stmt.statementDepthOf ss
  | [], _ => rfl
  | s :: ss, h => by
    simp only [Stmt.hasBlockArrowOf, Bool.or_eq_false_iff] at h
    simp [Stmt.depthOf, Stmt.statementDepthOf, Stmt.depth_eq_statementDepth s h.1,
      Stmt.depthOf_eq_statementDepthOf ss h.2]

theorem Stmt.depthClauses_eq_statementDepthClauses :
    ∀ cs : List (Option Expr × List Stmt), Stmt.hasBlockArrowClauses cs = false →
      Stmt.depthClauses cs = Stmt.statementDepthClauses cs
  | [], _ => rfl
  | (test, b) :: cs, h => by
    simp only [Stmt.hasBlockArrowClauses, Bool.or_eq_false_iff] at h
    simp [Stmt.depthClauses, Stmt.statementDepthClauses, Expr.blockDepthOpt_eq_zero h.1.1,
      Stmt.depthOf_eq_statementDepthOf b h.1.2, Stmt.depthClauses_eq_statementDepthClauses cs h.2]

end

end tolean.TypeScript.Syntax
