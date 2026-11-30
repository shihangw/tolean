import tolean.TypeScript.IR

namespace tolean.TypeScript.Certify

/-- Ownership evidence names both the dictionary and the key variable.
The analysis forgets evidence across bindings and at callback entry. The generated
link proof still checks every lookup; this analysis only chooses its statement. -/
abbrev RecordOwners := List (String × String)

def dynamicRecordOp : IR.ExprExt → Bool
  | .recordGet ref _ | .recordGetFlatten ref _ | .optRecordGet ref _ _
  | .optRecordGetFlatten ref _ _ => ref == IR.dictionaryRef
  | _ => false

/-- The guards that locals hold: `const has = Object.hasOwn(r, k)` binds
`has` to the evidence for `(r, k)`. -/
abbrev RecordGuardVars := List (String × RecordOwners)

/-- The ownership that a true `condition` proves. -/
def ownRecordGuard (bound : RecordGuardVars := []) : IR.Expr → RecordOwners
  | .ext .recordHasOwn [.var record, .var key] => [(record, key)]
  | .var name => (bound.lookup name).getD []
  | _ => []

/-- The ownership that a false `condition` proves: the condition is the
negation of a guard, as in `if (!Object.hasOwn(r, k)) return 0;`. -/
def ownRecordGuardElse (bound : RecordGuardVars := []) : IR.Expr → RecordOwners
  | .not condition => ownRecordGuard bound condition
  | _ => []

/-- Forget the evidence that mentions `name`, which a binding replaces. -/
def RecordOwners.forget (owners : RecordOwners) (name : String) : RecordOwners :=
  owners.filter fun (record, key) => record != name && key != name

/-- Forget the guard variables that a binding of `name` replaces or whose
evidence mentions `name`. -/
def RecordGuardVars.forget (bound : RecordGuardVars) (name : String) : RecordGuardVars :=
  (bound.filter (·.1 != name)).map fun (v, owners) => (v, owners.forget name)

def recordBodyGuards : IR.Body → RecordOwners
  | .handle attempt _ handler => recordBodyGuards attempt ++ recordBodyGuards handler
  | .ite condition yes no =>
    ownRecordGuard [] condition ++ ownRecordGuardElse [] condition ++
      recordBodyGuards yes ++ recordBodyGuards no
  | .let _ value rest => ownRecordGuard [] value ++ recordBodyGuards rest
  | .letArray _ _ _ rest | .letTuple _ _ rest
  | .letLifted _ _ rest | .bind _ _ _ rest | .letBorrow _ _ _ _ _ _ rest =>
    recordBodyGuards rest
  | .matchNull _ _ yes no | .matchTag _ _ _ _ _ yes no =>
    recordBodyGuards yes ++ recordBodyGuards no
  | .letState _ branch rest => recordBodyGuards branch ++ recordBodyGuards rest
  | .fold _ _ body _ rest _ => recordBodyGuards body ++ recordBodyGuards rest
  | .letCall _ _ _ _ _ _ _ body _ rest => recordBodyGuards body ++ recordBodyGuards rest
  | .value _ | .state _ | .yield _ _ | .done _ _ | .exit _ _ | .throw _ => []

mutual

def unguardedRecordExpr (owners : RecordOwners) : IR.Expr → Bool
  | .ext op args =>
    let owned := match args with
      | [.var record, .var key] => owners.contains (record, key)
      | _ => false
    (dynamicRecordOp op && !owned) || unguardedRecordExprs owners args
  | .ite condition yes no =>
    unguardedRecordExpr owners condition ||
      unguardedRecordExpr (ownRecordGuard [] condition ++ owners) yes ||
      unguardedRecordExpr (ownRecordGuardElse [] condition ++ owners) no
  | .coalesce value fallback _ | .eq value fallback | .ne value fallback =>
    unguardedRecordExpr owners value || unguardedRecordExpr owners fallback
  | .not value | .propNot value | .decide value | .isNone value | .isSome value =>
    unguardedRecordExpr owners value
  | .listMethod _ items _ _ body _ =>
    unguardedRecordExpr owners items || unguardedRecordExpr [] body
  | .listFold items init _ _ _ body _ =>
    unguardedRecordExpr owners items || unguardedRecordExpr owners init ||
      unguardedRecordExpr [] body
  | expr => expr.anyOp dynamicRecordOp

def unguardedRecordExprs (owners : RecordOwners) : List IR.Expr → Bool
  | [] => false
  | head :: tail => unguardedRecordExpr owners head || unguardedRecordExprs owners tail

end

/-- Whether `body` has a Record read that no `Object.hasOwn` guard covers.
A guard covers the reads in its `then` branch, the reads in the `else`
branch of its negation (so an early return guards the rest), and the reads
after bindings of other names. A local bound to a guard is a guard. -/
def unguardedRecordBody (owners : RecordOwners := []) (bound : RecordGuardVars := []) :
    IR.Body → Bool
  | .value value | .exit value _ | .throw value => unguardedRecordExpr owners value
  | .ite condition yes no =>
    unguardedRecordExpr owners condition ||
      unguardedRecordBody (ownRecordGuard bound condition ++ owners) bound yes ||
      unguardedRecordBody (ownRecordGuardElse bound condition ++ owners) bound no
  | .let name value rest =>
    let bound := bound.forget name
    let bound := match ownRecordGuard bound value with
      | [] => bound
      | guard => (name, guard) :: bound
    unguardedRecordExpr owners value || unguardedRecordBody (owners.forget name) bound rest
  | .letTuple _ value rest =>
    unguardedRecordExpr owners value || unguardedRecordBody [] [] rest
  | .letState _ branch rest =>
    unguardedRecordBody owners bound branch || unguardedRecordBody [] [] rest
  | .fold _ _ body items rest _ =>
    unguardedRecordExpr owners items ||
      unguardedRecordBody [] [] body || unguardedRecordBody [] [] rest
  | body => body.anyOp dynamicRecordOp

end tolean.TypeScript.Certify
