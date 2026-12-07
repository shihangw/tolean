import tolean.TypeScript.IR

/-! Track match data through the translated program. Only a stored callback
result followed by another callback, or a callback nested on a match-fed
path, exceeds the current linking automation. Reads and loops are not
callback events. Nullable-only programs never enter the analysis. -/
namespace tolean.TypeScript.Certify.Match

def operation : IR.ExprExt → Bool
  | .stringMethod .regexpMatch _ => true
  | _ => false

structure Value where
  fed : Bool := false
  callback : Bool := false
  stored : Bool := false
deriving BEq, Inhabited

def Value.join (a b : Value) : Value :=
  ⟨a.fed || b.fed, a.callback || b.callback, a.stored || b.stored⟩

structure Summary where
  result : Value := {}
  callbacks : Bool := false
  fedCallbacks : Bool := false
  stores : Bool := false
deriving BEq, Inhabited

structure Context where
  scope : String
  bindings : List (String × String) := []
  inside : Bool := false
  insideFed : Bool := false

structure Flow where
  facts : List (String × Value) := []
  locals : List (String × Value) := []
  summaries : List (String × Summary) := []
  inCallback : List String := []
  inFedCallback : List String := []
  changed : Bool := false
  pending : Bool := false
  callbacks : Bool := false
  fedCallbacks : Bool := false
  stores : Bool := false
  failure : Option String := none
deriving Inhabited

def key (ctx : Context) (name : String) : String :=
  (ctx.bindings.lookup name).getD (ctx.scope ++ ":" ++ name)

def fact (k : String) : StateM Flow Value := do
  let s ← get
  return (s.locals.lookup k).getD ((s.facts.lookup k).getD {})

def putFact (k : String) (v : Value) : StateM Flow Unit := do
  let old := ((← get).facts.lookup k).getD {}
  let next := old.join v
  if next != old || !((← get).facts.any (fun p => p.1 == k)) then
    modify fun s => { s with
      facts := (k, next) :: s.facts.filter (fun p => p.1 != k), changed := true }

def putLocal (k : String) (v : Value) : StateM Flow Unit :=
  modify fun s => { s with locals := (k, v) :: s.locals.filter (fun p => p.1 != k) }

def readKey (k : String) : StateM Flow Value := do
  let v ← fact k
  if v.stored then modify fun s => { s with pending := true }
  return v

def read (ctx : Context) (name : String) : StateM Flow Value :=
  readKey (key ctx name)

/-- Only names written in the source introduce stored results. Compiler
temporaries for inline chains must not turn those chains into stored ones. -/
def bind (sourceNames : List String) (ctx : Context) (name : String) (v : Value) :
    StateM Flow Unit := do
  let stored := v.fed && v.callback && sourceNames.contains name
  if stored then modify fun s => { s with pending := true, stores := true }
  putLocal (key ctx name) { v with stored := v.stored || stored }

def mergeLocals (a b : List (String × Value)) : List (String × Value) :=
  b.foldl (fun acc (k, v) =>
    (k, v.join ((acc.lookup k).getD {})) :: acc.filter (fun p => p.1 != k)) a

/-- Branches share facts about calls, but not each other's local writes or
stored-result events. Their possible exit states join before the suffix. -/
def alternatives (a b : StateM Flow Value) : StateM Flow Value := do
  let entry ← get
  let va ← a
  let left ← get
  modify fun s => { s with locals := entry.locals, pending := entry.pending }
  let vb ← b
  modify fun s => { s with
    locals := mergeLocals left.locals s.locals, pending := left.pending || s.pending }
  return va.join vb

def sameLocals (a b : List (String × Value)) : Bool :=
  a.length == b.length && a.all (fun (k, v) => b.lookup k == some v)

def repeatLoop (fuel : Nat) (visit : StateM Flow Value) : StateM Flow Value := do
  match fuel with
  | 0 =>
    modify fun s => { s with failure := s.failure.or (some "loop flow did not stabilize") }
    return {}
  | fuel + 1 =>
    let entry ← get
    let out ← visit
    let after ← get
    let joined := mergeLocals entry.locals after.locals
    modify fun s => { s with locals := joined, pending := entry.pending || after.pending }
    if after.failure.isSome ||
        (sameLocals entry.locals joined && entry.pending == after.pending) then return out
    return out.join (← repeatLoop fuel visit)

def callback (ctx : Context) (fed : Bool) : StateM Flow Unit := do
  let s ← get
  let nested := ctx.inside && (ctx.insideFed || fed)
  let why := if nested then some "nested callback on a match-fed path"
    else if s.pending then some "stored match-fed callback result before another callback"
    else none
  modify fun s => { s with
    callbacks := true,
    fedCallbacks := s.fedCallbacks || fed || ctx.insideFed,
    failure := s.failure.or why }

def joinAll (vs : List Value) : Value := vs.foldl Value.join {}

def call (decls : List IR.Decl) (ctx : Context) (ref : tolean.DeclRef)
    (args : List Value) : StateM Flow Value := do
  let summary := ((← get).summaries.lookup ref.name).getD {}
  if let some (.function _ params _ _) := decls.find? (fun
      | .function n .. => n == ref.name
      | _ => false) then
    for (p, v) in params.zip args do putFact (ref.name ++ ":" ++ p.1) v
    if ctx.inside && !((← get).inCallback.contains ref.name) then
      modify fun s => { s with inCallback := ref.name :: s.inCallback, changed := true }
    if ctx.insideFed && !((← get).inFedCallback.contains ref.name) then
      modify fun s => { s with inFedCallback := ref.name :: s.inFedCallback, changed := true }
    if summary.callbacks then callback ctx summary.fedCallbacks
    if summary.stores then modify fun s => { s with pending := true, stores := true }
    return summary.result
  -- An unresolved call can retain any of its inputs.
  return joinAll args

def callbackContext (ctx : Context) (span : tolean.Span) (params : List (Nat × String × IR.Ty))
    (fed : Bool) : StateM Flow Context := do
  let scope := s!"{ctx.scope}@{span.start.line}:{span.start.col}-{span.stop.line}:{span.stop.col}"
  let bindings := params.map (fun p => (p.2.1, scope ++ ":" ++ p.2.1))
  for (_, k) in bindings do putLocal k { fed }
  return {
    scope, bindings := bindings ++ ctx.bindings,
    inside := true, insideFed := ctx.insideFed || fed }

mutual
def expr (decls : List IR.Decl) (sourceNames : List String)
    (ctx : Context) (e : IR.Expr) : StateM Flow Value := do
    match e with
    | .var n => read ctx n
    | .const r => readKey ("$:" ++ r.name)
    | .call r args => call decls ctx r (← exprs decls sourceNames ctx args)
    | .ext op args =>
      let vs ← exprs decls sourceNames ctx args
      if operation op then return { fed := true }
      return joinAll vs
    | .listMethod _ items ⟨params, innerBody⟩ info =>
      let v ← expr decls sourceNames ctx items
      callback ctx v.fed
      let inner ← callbackContext ctx info.span params v.fed
      let out ← expr decls sourceNames inner innerBody
      return { fed := v.fed || out.fed, callback := true }
    | .listFold items init ⟨params, innerBody⟩ info =>
      let v ← expr decls sourceNames ctx items
      let a ← expr decls sourceNames ctx init
      callback ctx (v.fed || a.fed)
      let inner ← callbackContext ctx info.span params (v.fed || a.fed)
      let out ← expr decls sourceNames inner innerBody
      return { fed := v.fed || a.fed || out.fed, callback := true }
    | .letIn n a b =>
      bind sourceNames ctx n (← expr decls sourceNames ctx a)
      expr decls sourceNames ctx b
    | .field a _ _ | .propNot a | .not a | .neg a | .isNone a | .isSome a | .decide a
    | .inject _ _ a | .ascribe a _ | .proj a _ _ =>
      expr decls sourceNames ctx a
    | .push n a | .update _ n a =>
      let v ← expr decls sourceNames ctx a
      let old ← read ctx n
      bind sourceNames ctx n (old.join v)
      return old.join v
    | .ite c a b =>
      -- Evaluate tests for callback/store effects, not as selected data.
      let _ ← expr decls sourceNames ctx c
      alternatives (expr decls sourceNames ctx a) (expr decls sourceNames ctx b)
    | .matchNull n a b _ =>
      let _ ← read ctx n
      alternatives (expr decls sourceNames ctx a) (expr decls sourceNames ctx b)
    | .coalesce a b _ | .intOp _ a b | .order _ a b | .division _ a b
    | .eq a b | .ne a b | .propAnd a b | .propOr a b | .and a b | .or a b =>
      let va ← expr decls sourceNames ctx a
      return va.join (← expr decls sourceNames ctx b)
    | .list es _ | .tuple es => return joinAll (← exprs decls sourceNames ctx es)
    | .struct fs _ _ => fields decls sourceNames ctx fs
    | .structUpdate a fs =>
      let v ← expr decls sourceNames ctx a
      return v.join (← fields decls sourceNames ctx fs)
    | .int _ | .none | .bool _ | .string _ | .enumCase .. | .tagValue _ => return {}

def exprs (decls : List IR.Decl) (sourceNames : List String)
    (ctx : Context) (es : List IR.Expr) : StateM Flow (List Value) := do
    match es with
    | [] => return []
    | e :: es =>
      let v ← expr decls sourceNames ctx e
      return v :: (← exprs decls sourceNames ctx es)

def fields (decls : List IR.Decl) (sourceNames : List String)
    (ctx : Context) (fs : List (String × IR.Expr)) : StateM Flow Value := do
  match fs with
  | [] => return {}
  | (_, e) :: fs =>
    let v ← expr decls sourceNames ctx e
    return v.join (← fields decls sourceNames ctx fs)
end

def readNames (ctx : Context) (names : List String) : StateM Flow Value := do
  return joinAll (← names.mapM (fun n => fact (key ctx n)))

def body (decls : List IR.Decl) (sourceNames : List String)
    (ctx : Context) (b : IR.Body) : StateM Flow Value := do
    match b with
    | .value e | .exit e _ | .throw e => expr decls sourceNames ctx e
    | .state ns | .yield ns _ | .done ns _ => readNames ctx ns
    | .let n e rest =>
      bind sourceNames ctx n (← expr decls sourceNames ctx e)
      body decls sourceNames ctx rest
    | .letTuple ns e rest =>
      let v ← expr decls sourceNames ctx e
      for n in ns do bind sourceNames ctx n v
      body decls sourceNames ctx rest
    | .letArray n _ es rest =>
      bind sourceNames ctx n (joinAll (← exprs decls sourceNames ctx es))
      body decls sourceNames ctx rest
    | .handle a _ b | .matchNull _ _ a b | .matchTag _ _ _ _ _ a b =>
      alternatives (body decls sourceNames ctx a) (body decls sourceNames ctx b)
    | .ite c a b =>
      let _ ← expr decls sourceNames ctx c
      alternatives (body decls sourceNames ctx a) (body decls sourceNames ctx b)
    | .letState ns a rest =>
      let v ← body decls sourceNames ctx a
      for n in ns do bind sourceNames ctx n v
      body decls sourceNames ctx rest
    | .fold _ n inner items rest _ =>
      let v ← expr decls sourceNames ctx items
      putLocal (key ctx n) { fed := v.fed }
      let entry ← get
      let out ← body decls sourceNames ctx inner
      let first ← get
      modify fun s => { s with
        locals := mergeLocals entry.locals first.locals, pending := entry.pending || first.pending }
      let more ← repeatLoop (3 * first.locals.length + 2) (body decls sourceNames ctx inner)
      return out.join (more.join (← body decls sourceNames ctx rest))
    | .bind n r args rest | .bindLift n r args _ rest =>
      let v ← call decls ctx r (← exprs decls sourceNames ctx args)
      bind sourceNames ctx n v
      body decls sourceNames ctx rest
    | .letBorrow _ result ns r _ args rest =>
      let v ← call decls ctx r (← exprs decls sourceNames ctx args)
      for n in result.toList ++ ns do bind sourceNames ctx n v
      body decls sourceNames ctx rest
    | .letCall ns r _ value ps _ _ inner args rest =>
      let captured ← expr decls sourceNames ctx value
      let vs ← exprs decls sourceNames ctx args
      let scope := ctx.scope ++ "#" ++ r.name
      let bindings := ps.map (fun p => (p.1, scope ++ ":" ++ p.1))
      for (p, i) in bindings.zipIdx do putLocal p.2 ((vs[i]?).getD captured)
      let out ← body decls sourceNames
        { ctx with scope, bindings := bindings ++ ctx.bindings } inner
      for n in ns do bind sourceNames ctx n out
      body decls sourceNames ctx rest
    | .letLifted n e rest =>
      let v ← expr decls sourceNames ctx e
      putLocal (key ctx n) { v with callback := false }
      body decls sourceNames ctx rest

def pass (decls : List IR.Decl) (sourceNames : List String) : StateM Flow Unit := do
  modify fun s => { s with changed := false }
  for d in decls do
    modify fun s => { s with
      locals := [], pending := false, callbacks := false,
      fedCallbacks := false, stores := false }
    match d with
    | .function name _ _ b =>
      let s ← get
      let ctx : Context := {
        scope := name,
        inside := s.inCallback.contains name, insideFed := s.inFedCallback.contains name }
      let result ← body decls sourceNames ctx b
      let s ← get
      let old := (s.summaries.lookup name).getD {}
      let next : Summary := {
        result := old.result.join result,
        callbacks := old.callbacks || s.callbacks,
        fedCallbacks := old.fedCallbacks || s.fedCallbacks, stores := old.stores || s.stores }
      if next != old then modify fun s => { s with
        changed := true,
        summaries := (name, next) :: s.summaries.filter (fun p => p.1 != name) }
    | .const name _ e =>
      let v ← expr decls sourceNames { scope := "$" } e
      putFact ("$:" ++ name) { v with stored := v.stored || (v.fed && v.callback) }
    | _ => pure ()

def close (fuel : Nat) (decls : List IR.Decl) (sourceNames : List String) (s : Flow) : Flow :=
  match fuel with
  | 0 => { s with failure := s.failure.or (some "match flow did not stabilize") }
  | fuel + 1 =>
    let next := ((pass decls sourceNames).run s).2
    if next.failure.isSome || !next.changed then next else close fuel decls sourceNames next

def check (decls : List IR.Decl) (sourceNames : List String) : Option String :=
  if decls.any (fun d => d.mentions (fun _ => false) operation) then
    let first := ((pass decls sourceNames).run {}).2
    (close (3 * first.facts.length + 9 * decls.length + 1) decls sourceNames first).failure
  else none

def reason (why : String) : String :=
  "match-fed callback certificate refused: " ++ why ++ " (see shihangw/tolean#482)"

end tolean.TypeScript.Certify.Match
