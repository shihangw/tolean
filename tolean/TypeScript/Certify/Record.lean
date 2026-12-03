import tolean.TypeScript.IR
import tolean.TypeScript.Spec.Eval

namespace tolean.TypeScript.Certify

/-- Ownership evidence names both the dictionary and the key variable.
The analysis forgets evidence across bindings and at callback entry. The generated
link proof still checks every lookup; this analysis only chooses its statement. -/
abbrev RecordOwners := List (String × String)

def dynamicRecordOp : IR.ExprExt → Bool
  | .recordGet ref _ | .recordGetFlatten ref _ | .optRecordGet ref _ _
  | .optRecordGetFlatten ref _ _ => ref == IR.dictionaryRef
  | _ => false

/-- The literal text that a string key starts with: `"item:"` for
`` `item:${id}` `` or `"item:" + id`, whose IR is `"item:" ++ id`. -/
def recordKeyLiteralPrefix : IR.Expr → Option String
  | .string text => some text
  | .ext (.stringAppend .string _) [left, _] => recordKeyLiteralPrefix left
  | _ => none

/-- A key that a literal starts and something else ends, where the literal
starts no name of `Object.prototype`. A read of such a key finds an own
property or `undefined`, so it needs no guard. A literal key alone is left
to the guards: the lemma is about `ofString p ++ s`. -/
def safeRecordKey : IR.Expr → Option String
  | .ext (.stringAppend .string _) [left, _] =>
    (recordKeyLiteralPrefix left).filter Eval.safeKeyPrefix
  | _ => none

mutual

/-- The keys of the dynamic record reads in an expression. -/
def recordReadKeys : IR.Expr → List IR.Expr
  | .const _ => []
  | .ext op args =>
    let here := match args with
      | [_, key] => if dynamicRecordOp op then [key] else []
      | _ => if dynamicRecordOp op then [.none] else []
    here ++ recordReadKeysList args
  | .call _ args | .tuple args | .list args _ => recordReadKeysList args
  | .struct fields _ _ => recordReadKeysFields fields
  | .structUpdate base fields => recordReadKeys base ++ recordReadKeysFields fields
  | .field a _ _ | .propNot a | .not a | .neg a | .isNone a | .isSome a
  | .decide a | .push _ a | .update _ _ a | .inject _ _ a | .proj a _ _ | .ascribe a _ =>
    recordReadKeys a
  | .ite a b c => recordReadKeys a ++ recordReadKeys b ++ recordReadKeys c
  | .matchNull _ a b _ | .letIn _ a b | .coalesce a b _ | .intOp _ a b | .order _ a b | .division _ a b
  | .eq a b | .ne a b | .propAnd a b | .propOr a b | .and a b | .or a b =>
    recordReadKeys a ++ recordReadKeys b
  | .listMethod _ items _ _ body _ => recordReadKeys items ++ recordReadKeys body
  | .listFold items init _ _ _ body _ =>
    recordReadKeys items ++ recordReadKeys init ++ recordReadKeys body
  | .int _ | .none | .bool _ | .string _ | .var _ | .enumCase .. | .tagValue _ => []

def recordReadKeysList : List IR.Expr → List IR.Expr
  | [] => []
  | e :: es => recordReadKeys e ++ recordReadKeysList es

def recordReadKeysFields : List (String × IR.Expr) → List IR.Expr
  | [] => []
  | (_, e) :: fs => recordReadKeys e ++ recordReadKeysFields fs

end

/-- The keys of the dynamic record reads in a body. -/
def recordBodyReadKeys : IR.Body → List IR.Expr
  | .handle a _ b => recordBodyReadKeys a ++ recordBodyReadKeys b
  | .value e | .exit e _ | .throw e => recordReadKeys e
  | .state _ | .yield .. | .done .. => []
  | .let _ e rest | .letTuple _ e rest => recordReadKeys e ++ recordBodyReadKeys rest
  | .letArray _ _ elems rest => recordReadKeysList elems ++ recordBodyReadKeys rest
  | .ite c a b => recordReadKeys c ++ recordBodyReadKeys a ++ recordBodyReadKeys b
  | .matchNull _ _ a b | .letState _ a b | .matchTag _ _ _ _ _ a b =>
    recordBodyReadKeys a ++ recordBodyReadKeys b
  | .fold _ _ body items rest _ =>
    recordBodyReadKeys body ++ recordReadKeys items ++ recordBodyReadKeys rest
  | .bind _ _ args rest | .letBorrow _ _ _ _ _ args rest =>
    recordReadKeysList args ++ recordBodyReadKeys rest
  | .letCall _ _ _ _ _ _ _ body args rest =>
    recordBodyReadKeys body ++ recordReadKeysList args ++ recordBodyReadKeys rest
  | .letLifted _ _ rest => recordBodyReadKeys rest

/-- The certificate lemma instances for the safe keys of a body.
`safeProof p` names a theorem that `p` is a safe prefix. The certificate
proves each prefix once: deciding it in every `simp` call that takes these
lemmas is slow enough to exhaust a proof's heartbeats. -/
def safeKeyLemmas (safeProof : String → String) (keys : List IR.Expr) : String :=
  let prefixes := (keys.filterMap safeRecordKey).eraseDups
  (if prefixes.isEmpty then "" else ", tolean.TypeScript.JSString.append_assoc") ++
  String.join (prefixes.flatMap fun p =>
    let lit := (repr p).pretty
    [s!", (tolean.TypeScript.Eval.getKey_encRecord_join_of_prefix {lit} {safeProof p})",
     s!", (tolean.TypeScript.Eval.getKey_encRecord_of_prefix {lit} {safeProof p})"])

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

/-- Whether `e` has a Record read that neither an `Object.hasOwn` guard in
`owners` nor a safe key prefix covers. It visits every child, as
`recordReadKeys` does, so a read inside an array, an object or a call
argument is judged by the same rule as a read on its own. Children under a
binder, such as a callback body, start with no guards. -/
def unguardedRecordExpr (owners : RecordOwners) : IR.Expr → Bool
  | .const _ => false
  | .ext op args =>
    let owned := match args with
      | [.var record, .var key] => owners.contains (record, key)
      | [_, key] => (safeRecordKey key).isSome
      | _ => false
    (dynamicRecordOp op && !owned) || unguardedRecordExprs owners args
  | .ite condition yes no =>
    unguardedRecordExpr owners condition ||
      unguardedRecordExpr (ownRecordGuard [] condition ++ owners) yes ||
      unguardedRecordExpr (ownRecordGuardElse [] condition ++ owners) no
  | .call _ args | .tuple args | .list args _ => unguardedRecordExprs owners args
  | .struct fields _ _ => unguardedRecordFields owners fields
  | .structUpdate base fields =>
    unguardedRecordExpr owners base || unguardedRecordFields owners fields
  | .field a _ _ | .propNot a | .not a | .neg a | .isNone a | .isSome a
  | .decide a | .push _ a | .update _ _ a | .inject _ _ a | .proj a _ _ | .ascribe a _ =>
    unguardedRecordExpr owners a
  | .matchNull _ whenNull whenValue _ =>
    unguardedRecordExpr owners whenNull || unguardedRecordExpr [] whenValue
  | .letIn _ value body =>
    unguardedRecordExpr owners value || unguardedRecordExpr [] body
  | .coalesce a b _ | .intOp _ a b | .order _ a b | .division _ a b
  | .eq a b | .ne a b | .propAnd a b | .propOr a b | .and a b | .or a b =>
    unguardedRecordExpr owners a || unguardedRecordExpr owners b
  | .listMethod _ items _ _ body _ =>
    unguardedRecordExpr owners items || unguardedRecordExpr [] body
  | .listFold items init _ _ _ body _ =>
    unguardedRecordExpr owners items || unguardedRecordExpr owners init ||
      unguardedRecordExpr [] body
  | .int _ | .none | .bool _ | .string _ | .var _ | .enumCase .. | .tagValue _ => false

def unguardedRecordExprs (owners : RecordOwners) : List IR.Expr → Bool
  | [] => false
  | head :: tail => unguardedRecordExpr owners head || unguardedRecordExprs owners tail

def unguardedRecordFields (owners : RecordOwners) : List (String × IR.Expr) → Bool
  | [] => false
  | (_, e) :: fs => unguardedRecordExpr owners e || unguardedRecordFields owners fs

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
  | .handle attempt _ handler =>
    unguardedRecordBody owners bound attempt || unguardedRecordBody [] [] handler
  | .letArray name _ elems rest =>
    unguardedRecordExprs owners elems ||
      unguardedRecordBody (owners.forget name) (bound.forget name) rest
  | .matchNull _ _ yes no | .matchTag _ _ _ _ _ yes no =>
    unguardedRecordBody [] [] yes || unguardedRecordBody [] [] no
  | .bind _ _ args rest | .letBorrow _ _ _ _ _ args rest =>
    unguardedRecordExprs owners args || unguardedRecordBody [] [] rest
  | .letCall _ _ _ _ _ _ _ body args rest =>
    unguardedRecordBody [] [] body || unguardedRecordExprs owners args ||
      unguardedRecordBody [] [] rest
  | .letLifted _ _ rest => unguardedRecordBody owners bound rest
  | .state _ | .yield .. | .done .. => false

end tolean.TypeScript.Certify
