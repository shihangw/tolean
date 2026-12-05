import tolean.Go.IR.Eval
import Lean.Elab.Tactic

register_simp_attr go_construct

namespace tolean.Go.Certify

open tolean.Go.Eval (Val)

@[simp] theorem default_list {α : Type} : (default : List α) = [] := rfl
@[simp] theorem default_bool : (default : Bool) = false := rfl
@[simp] theorem default_int : (default : Int) = 0 := rfl
@[simp] theorem default_string : (default : String) = "" := rfl

/-- A successful evaluation preserves a branch rather than splitting it. -/
theorem some_ite {α : Type} (c : Prop) [Decidable c] (a b : α) :
    some (if c then a else b) = if c then some a else some b := by
  split <;> rfl

theorem bindState_nil (inner outer : tolean.Go.Eval.Env) :
    tolean.Go.IR.bindState [] inner outer = some outer := rfl

theorem bindState_cons (n : String) (ns : List String) (inner outer : tolean.Go.Eval.Env) :
    tolean.Go.IR.bindState (n :: ns) inner outer =
      (inner.lookup n).bind (fun v => tolean.Go.IR.bindState ns inner
        (if (outer.lookup n).isSome then tolean.Go.Eval.Env.set outer n v else (n, v) :: outer)) := by
  cases h : inner.lookup n <;> simp [tolean.Go.IR.bindState, List.foldlM_cons, h]

/- The equations of `ExprExt.apply` form the per-construct rewrite set. -/

/-- Reading an encoded slice encodes the element that the printed code reads. -/
theorem sliceAt_map {α β : Type} (enc : α → β) (xs : List α) (i : Int) (z : α) :
    tolean.Go.sliceAt (xs.map enc) i (enc z) =
      enc (tolean.Go.sliceAt xs i z) := by
  simp [tolean.Go.sliceAt, List.getD_eq_getElem?_getD, List.getElem?_map, Option.getD_map]

/-- The zero value must agree too, including on an out-of-range read. -/
theorem sliceAt_map_default {α β : Type} [Inhabited α] (enc : α → β)
    (xs : List α) (i : Int) (z : β) (h : enc default = z) :
    tolean.Go.sliceAt (xs.map enc) i z =
      enc (tolean.Go.sliceAt xs i default) := by
  rw [← h, sliceAt_map]

/-- A literal made entirely of zero values reads as zero at every position. -/
theorem sliceAt_eq_zero {α : Type} (n : Nat) (i : Int) (z : α) :
    tolean.Go.sliceAt (List.replicate n z) i z = z := by
  simp only [tolean.Go.sliceAt, List.getD_eq_getElem?_getD, List.getElem?_replicate]
  split <;> rfl

/-- Writing an encoded slice encodes the same write to the native slice. -/
theorem sliceSet_map {α β : Type} (enc : α → β) (xs : List α) (i : Int) (v : α) :
    tolean.Go.sliceSet (xs.map enc) i (enc v) =
      (tolean.Go.sliceSet xs i v).map enc := by
  unfold tolean.Go.sliceSet
  split <;> simp [List.map_set]

open Lean Meta in
/-- Empty nested lists carry no leaf type in `Val`. Recover that type from
another element without inventing a scalar value. -/
def emptyLiteralAs : Nat → Lean.Expr → Lean.Expr → MetaM (Option Lean.Expr)
  | 0, _, _ => return none
  | fuel + 1, ty, value => do
    unless ty.isAppOfArity ``List 1 do return none
    unless value.isAppOfArity ``List.cons 3 || value.isAppOfArity ``List.nil 1 do return none
    let some vs ← getListLit? value | return none
    let mut values := []
    for v in vs do
      let some x ← emptyLiteralAs fuel (ty.getArg! 0) v | return none
      values := values ++ [x]
    return some (← mkListLit (ty.getArg! 0) values)

open Lean Meta in
/-- Recover the native data of a literal. This only proposes a rewrite;
`linkSliceAt` checks its proof against the original expression. -/
def nativeLiteral : Nat → Lean.Expr → MetaM (Option (Lean.Expr × Lean.Expr × Lean.Expr))
  | 0, _ => return none
  | fuel + 1, e => do
    for (ctor, ty) in [(``Val.int, ``Int), (``Val.bool, ``Bool), (``Val.str, ``String)] do
      if e.isAppOfArity ctor 1 then
        return some (mkConst ty, mkConst ctor, e.appArg!)
    if !e.isAppOfArity ``Val.slice 1 then return none
    unless e.appArg!.isAppOfArity ``List.cons 3 || e.appArg!.isAppOfArity ``List.nil 1 do
      return none
    let some es ← getListLit? e.appArg! | return none
    let mut values := #[]
    let mut α := mkConst ``Int
    let mut enc := mkConst ``Val.int
    for v in es do
      let some (β, f, x) ← nativeLiteral fuel v | return none
      let mut x := x
      if values.isEmpty then
        α := β
        enc := f
      else if !(← isDefEq α β) then
        let changed ← values.mapM (emptyLiteralAs fuel β)
        if changed.all Option.isSome then
          values := changed.map (·.get!)
          α := β
          enc := f
        else
          let some y ← emptyLiteralAs fuel α x | return none
          x := y
      values := values.push x
    let ty ← mkAppM ``List #[α]
    let value ← mkListLit α values.toList
    let f ← withLocalDeclD `xs ty fun xs => do
      let mapped ← mkAppM ``List.map #[enc, xs]
      mkLambdaFVars #[xs] (mkApp (mkConst ``Val.slice) mapped)
    return some (ty, f, value)

open Lean Meta in
def nativeSlice (e : Lean.Expr) : MetaM (Option (Lean.Expr × Lean.Expr × Lean.Expr)) := do
  if e.isAppOfArity ``List.map 4 then
    return some (e.getArg! 0, e.getArg! 2, e.getArg! 3)
  let some (_, f, native) ← nativeLiteral e.approxDepth.toNat (mkApp (mkConst ``Val.slice) e)
    | return none
  unless f.isLambda do return none
  unless f.bindingBody!.isAppOfArity ``Val.slice 1 do return none
  let body := f.bindingBody!.appArg!
  unless body.isAppOfArity ``List.map 4 do return none
  return some (body.getArg! 0, body.getArg! 2, native)

open Lean Meta in
/-- Normalize a write before the next construct reads the slice. -/
simproc ↓ linkSliceSet (tolean.Go.sliceSet _ _ _) := fun e => do
  unless e.isAppOfArity ``tolean.Go.sliceSet 4 do return .continue
  let some (α, enc, xs) ← nativeSlice (e.getArg! 1) | return .continue
  let v := e.getArg! 3
  let some (β, f, x) ← nativeLiteral v.approxDepth.toNat v | return .continue
  unless ← withTransparency .default (isDefEq α β <&&> isDefEq enc f) do return .continue
  let proof ← mkAppM ``sliceSet_map #[enc, xs, e.getArg! 2, x]
  let some (_, _, rhs) := (← inferType proof).eq? | return .continue
  return .visit { expr := rhs, proof? := some proof }

open Lean Meta in
/-- Apply the index lemma only when the two zero values are definitionally
equal. The proof term retains that check for the kernel. -/
simproc ↓ linkSliceAt (tolean.Go.sliceAt _ _ _) := fun e => do
  unless e.isAppOfArity ``tolean.Go.sliceAt 4 do return .continue
  let values := e.getArg! 1
  let i := e.getArg! 2
  let z := e.getArg! 3
  if values.isAppOfArity ``List.cons 3 || values.isAppOfArity ``List.nil 1 then
    if let some vs ← getListLit? values then
      if ← vs.allM (fun v => withTransparency .default (isDefEq v z)) then
        let proof ← mkAppM ``sliceAt_eq_zero #[toExpr vs.size, i, z]
        return .visit { expr := z, proof? := some proof }
  let some (α, enc, xs) ← nativeSlice (e.getArg! 1) | return .continue
  let some inst ← synthInstance? (← mkAppM ``Inhabited #[α]) | return .continue
  let zero ← mkAppOptM ``default #[some α, some inst]
  let encoded := mkApp enc zero
  unless ← withTransparency .default (isDefEq encoded z) do return .continue
  let proof ← mkAppM ``sliceAt_map_default #[enc, xs, i, z, ← mkEqRefl encoded]
  let some (_, _, rhs) := (← inferType proof).eq? | return .continue
  return .visit { expr := rhs, proof? := some proof }

end tolean.Go.Certify
