import Lean.Elab.Tactic
import tolean.Go.Certify.Loop
import tolean.Go.Certify.Link

/-!
The proof of a certificate for a long body: one statement at a time.

A body with many branches has a number of paths that grows with each one. The
lemmas here cut the proof at each statement that joins its branches: the
branch gives some value `t` of the locals that it changes, or a panic, and the
rest of the body is proved once, for any `t` and any environment that holds
it. The same cut joins a call and a loop with what follows them. The cost is
then linear in the number of statements (#481).

`go_join` applies the lemmas. It fails on a statement that it does not know,
and Lean's kernel checks the proof that it builds.
-/
namespace tolean.Go.Certify

open tolean.Go.Eval (Val Env)

/-- The value that the interpreter gives for a result of a function that can
panic: `.ok` of the encoded value, or `.error` of the panic. -/
def encExcept {α : Type} (enc : α → Eval.Val) : Except tolean.Go.Panic α → Except Eval.Val Eval.Val
  | .ok v => .ok (enc v)
  | .error m => .error (.panic m)

/-- What a function body must give for the printed result `x`: `.ok v` is a
return of `enc v`, and `.error m` the panic `m`. -/
def RetRan {α : Type} (enc : α → Val) (out : Option Eval.Outcome) : Except tolean.Go.Panic α → Prop
  | .ok v => out = some (.ret (enc v))
  | .error m => out = some (.panic (.panic m))

/-- The value of the local `m` after the assignments `ps`, in order. -/
def assigned (f : String → Option Val) (ps : List (String × Val)) (m : String) : Option Val :=
  match ps with
  | [] => f m
  | (n, v) :: ps => assigned (fun m => if m = n then some v else f m) ps m

theorem assigned_congr {f g : String → Option Val} (h : ∀ m, f m = g m) :
    ∀ (ps : List (String × Val)) (m : String), assigned f ps m = assigned g ps m := by
  have : f = g := funext h
  subst this
  exact fun _ _ => rfl

theorem lookup_set (n : String) (v : Val) (ρ : Env) (h : (ρ.lookup n).isSome) (m : String) :
    (ρ.set n v).lookup m = if m = n then some v else ρ.lookup m := by
  split
  · next e => subst e; exact lookup_set_self v ρ h
  · next e => exact lookup_set_ne v e ρ

theorem lookup_cons (n : String) (v : Val) (ρ : Env) (m : String) :
    List.lookup m ((n, v) :: ρ) = if m = n then some v else ρ.lookup m := by
  by_cases h : m = n
  · subst h; simp [List.lookup]
  · simp [List.lookup, beq_eq_false_iff_ne.mpr h, h]

/-- The environment after a joined branch: the locals of `names` have the
values of the branch, and the others keep theirs. -/
theorem bindState_after : ∀ (names : List String) (inner ρ : Env) (ws : List Val),
    names.mapM (fun n => inner.lookup n) = some ws →
      ∃ ρ', IR.bindState names inner ρ = some ρ' ∧
        ∀ m, ρ'.lookup m = assigned (fun m => ρ.lookup m) (names.zip ws) m
  | [], inner, ρ, ws, h => by
    simp at h; subst h
    exact ⟨ρ, rfl, fun _ => rfl⟩
  | n :: ns, inner, ρ, ws, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind] at h
    cases hn : inner.lookup n with
    | none => simp [hn] at h
    | some w =>
      cases hr : ns.mapM (fun n => inner.lookup n) with
      | none => simp [hn, hr] at h
      | some ws' =>
        simp [hn, hr] at h
        subst h
        rw [bindState_cons, hn]
        obtain ⟨ρ', h1, h2⟩ := bindState_after ns inner
          (if (ρ.lookup n).isSome then ρ.set n w else (n, w) :: ρ) ws' hr
        refine ⟨ρ', h1, fun m => ?_⟩
        rw [h2]
        refine assigned_congr (fun m => ?_) _ _
        split
        · next hs => exact lookup_set n w ρ hs m
        · exact lookup_cons n w ρ m

theorem after_setNames : ∀ (names : List String) (vals : List Val) (ρ : Env),
    (∀ n ∈ names, (ρ.lookup n).isSome) → ∀ m,
      (setNames ρ names vals).lookup m = assigned (fun m => ρ.lookup m) (names.zip vals) m
  | [], _, _, _, _ => by simp [setNames, assigned]
  | _ :: _, [], _, _, _ => by simp [setNames, assigned]
  | n :: ns, v :: vs, ρ, h, m => by
    show (setNames (ρ.set n v) ns vs).lookup m = _
    rw [after_setNames ns vs (ρ.set n v) (fun k hk => by
      rw [isSome_lookup_set]; exact h k (by simp [hk]))]
    exact assigned_congr (fun m => lookup_set n v ρ (h n (by simp)) m) _ _

section
variable {β : Type} {R : Option Eval.Outcome → Except tolean.Go.Panic β → Prop}
  {fs : List (DeclRef × List String × IR.Body)} {fuel : Nat} {ρ : Env}

/-- Only what an environment holds counts, not how it was built. -/
theorem join_env {P : Env → Prop} (ρ : Env)
    (h : ∀ ρ' : Env, (∀ m, ρ'.lookup m = ρ.lookup m) → P ρ') : P ρ :=
  h ρ fun _ => rfl

theorem join_let {n : String} {e : IR.Expr} {rest : IR.Body} {v : Val} {x : Except tolean.Go.Panic β}
    (he : IR.Expr.eval fs fuel ρ e = some v)
    (hk : ∀ ρ' : Env, (∀ m, ρ'.lookup m = if m = n then some v else ρ.lookup m) →
      R (IR.Body.exec fs fuel ρ' rest) x) :
    R (IR.Body.exec fs fuel ρ (.let n e rest)) x := by
  rw [IR.Body.exec.eq_6, he]
  exact hk _ (lookup_cons n v ρ)

theorem join_letTuple {names : List String} {e : IR.Expr} {rest : IR.Body} {v : Val}
    {vs : List Val} {x : Except tolean.Go.Panic β}
    (he : IR.Expr.eval fs fuel ρ e = some v) (hu : Eval.untuple names.length v = some vs)
    (hk : ∀ ρ' : Env, (∀ m, ρ'.lookup m = (Eval.pushAll (Eval.bindings names vs) ρ).lookup m) →
      R (IR.Body.exec fs fuel ρ' rest) x) :
    R (IR.Body.exec fs fuel ρ (.letTuple names e rest)) x := by
  rw [IR.Body.exec.eq_7, he]
  simp only [Option.bind_eq_bind, Option.bind_some, hu]
  exact hk _ fun _ => rfl

theorem join_ite {c : IR.Expr} {a b : IR.Body} {p : Prop} [Decidable p] {x y : Except tolean.Go.Panic β}
    (ht : p → IR.Expr.eval fs fuel ρ c = some (.bool true))
    (hf : ¬p → IR.Expr.eval fs fuel ρ c = some (.bool false))
    (ha : p → R (IR.Body.exec fs fuel ρ a) x) (hb : ¬p → R (IR.Body.exec fs fuel ρ b) y) :
    R (IR.Body.exec fs fuel ρ (.ite c a b)) (if p then x else y) := by
  rw [IR.Body.exec.eq_8]
  by_cases h : p
  · rw [ht h, if_pos h]; exact ha h
  · rw [hf h, if_neg h]; exact hb h

theorem join_ite_ok {c : IR.Expr} {a b : IR.Body} {p : Prop} [Decidable p] {x y : β}
    (ht : p → IR.Expr.eval fs fuel ρ c = some (.bool true))
    (hf : ¬p → IR.Expr.eval fs fuel ρ c = some (.bool false))
    (ha : p → R (IR.Body.exec fs fuel ρ a) (.ok x)) (hb : ¬p → R (IR.Body.exec fs fuel ρ b) (.ok y)) :
    R (IR.Body.exec fs fuel ρ (.ite c a b)) (.ok (if p then x else y)) := by
  rw [apply_ite Except.ok]
  exact join_ite ht hf ha hb

/-- The branch gives `x`, and the rest is proved for any value `t` of it. -/
theorem join_letState {τ : Type} (encT : τ → List Val) {names : List String}
    {branch rest : IR.Body} {x : Except tolean.Go.Panic τ} {k : τ → Except tolean.Go.Panic β}
    (hR : ∀ m, R (some (.panic (.panic m))) (.error m))
    (hb : FoldRanM names encT (IR.Body.exec fs fuel ρ branch) x)
    (hk : ∀ t (ρ' : Env),
      (∀ m, ρ'.lookup m = assigned (fun m => ρ.lookup m) (names.zip (encT t)) m) →
      R (IR.Body.exec fs fuel ρ' rest) (k t)) :
    R (IR.Body.exec fs fuel ρ (.letState names branch rest)) (Except.bind x k) := by
  rw [IR.Body.exec.eq_9]
  cases x with
  | error m => rw [show IR.Body.exec fs fuel ρ branch = _ from hb]; exact hR m
  | ok t =>
    obtain ⟨inner, h1, h2⟩ := hb
    obtain ⟨ρ', h3, h4⟩ := bindState_after names inner ρ _ h2
    rw [h1]
    simp only [Option.bind_eq_bind, Option.bind_some, h3]
    exact hk t ρ' h4

/-- The call gives `x`, and the rest is proved for any result `v` of it. -/
theorem join_bind {α : Type} (enc : α → Val) {n : String} {ref : DeclRef} {args : List IR.Expr}
    {rest body : IR.Body} {params : List String} {vs : List Val}
    {x : Except tolean.Go.Panic α} {k : α → Except tolean.Go.Panic β}
    (hR : ∀ m, R (some (.panic (.panic m))) (.error m))
    (ha : IR.Expr.evalList fs (fuel + 1) ρ args = some vs)
    (hf : fs.lookup ref = some (params, body)) (hl : (params.length != vs.length) = false)
    (hb : RetRan enc (IR.Body.exec fs fuel (params.zip vs).reverse body) x)
    (hk : ∀ v (ρ' : Env), (∀ m, ρ'.lookup m = if m = n then some (enc v) else ρ.lookup m) →
      R (IR.Body.exec fs (fuel + 1) ρ' rest) (k v)) :
    R (IR.Body.exec fs (fuel + 1) ρ (.bind n ref args rest)) (Except.bind x k) := by
  rw [IR.Body.exec.eq_10, ha]
  simp only [Option.bind_eq_bind, Option.bind_some, hf, hl, Bool.false_eq_true, if_false]
  cases x with
  | error m => rw [show IR.Body.exec fs fuel _ body = _ from hb]; exact hR m
  | ok v => rw [show IR.Body.exec fs fuel _ body = _ from hb]; exact hk v _ (lookup_cons n (enc v) ρ)

/-- The loop gives `x`, and the rest is proved for any final state of it. -/
theorem join_afterFold {τ : Type} {K : τ → Option Eval.Outcome} {x : Except tolean.Go.Panic τ}
    {k : τ → Except tolean.Go.Panic β} (hR : ∀ m, R (some (.panic (.panic m))) (.error m))
    (hk : ∀ t, R (K t) (k t)) : R (afterFold K x) (Except.bind x k) := by
  cases x with
  | error m => exact hR m
  | ok t => exact hk t

/-- The loop gives `x`, and the rest is proved for any final state of it. -/
theorem join_fold {τ : Type} (encT : τ → List Val) {names : List String} {rest : IR.Body}
    {x : τ} {k : τ → Except tolean.Go.Panic β}
    (hk : ∀ t (ρ' : Env), (∀ m, ρ'.lookup m = (setNames ρ names (encT t)).lookup m) →
      R (IR.Body.exec fs fuel ρ' rest) (k t)) :
    R (IR.Body.exec fs fuel (setNames ρ names (encT x)) rest) (Except.bind (.ok x) k) :=
  hk x _ fun _ => rfl

@[simp] theorem retRan_ok {α : Type} (enc : α → Val) (out : Option Eval.Outcome) (v : α) :
    RetRan enc out (.ok v) = (out = some (.ret (enc v))) := rfl
@[simp] theorem retRan_error {α : Type} (enc : α → Val) (out : Option Eval.Outcome) (m : tolean.Go.Panic) :
    RetRan enc out (.error m) = (out = some (.panic (.panic m))) := rfl

end

/-- A fold over the encoded values of a list is the fold over the list. -/
theorem foldlM_dec {α σ : Type} {enc : α → Val} {dec : Val → α} (h : ∀ a, dec (enc a) = a)
    (step : σ → α → Except tolean.Go.Panic σ) (xs : List α) (s : σ) :
    (xs.map enc).foldlM (fun s v => step s (dec v)) s = xs.foldlM step s := by
  simp [List.foldlM_map, h]

/-- `foldlM_dec` for a loop that cannot panic. -/
theorem foldl_dec {α σ : Type} {enc : α → Val} {dec : Val → α} (h : ∀ a, dec (enc a) = a)
    (step : σ → α → σ) (xs : List α) (s : σ) :
    (xs.map enc).foldl (fun s v => step s (dec v)) s = xs.foldl step s := by
  simp [List.foldl_map, h]

/-! A call that the simplifier unfolds can leave an `if` of two values. These
make it one value. -/

theorem ite_boolVal (c : Prop) [Decidable c] (a b : Bool) :
    (if c then Val.bool a else .bool b) = .bool (if c then a else b) := by split <;> rfl
theorem ite_strVal (c : Prop) [Decidable c] (a b : String) :
    (if c then Val.str a else .str b) = .str (if c then a else b) := by split <;> rfl
theorem ite_errVal (c : Prop) [Decidable c] (a b : tolean.Go.error) :
    (if c then Val.err a else .err b) = .err (if c then a else b) := by split <;> rfl
theorem ite_pairVal (c : Prop) [Decidable c] (a b x y : Val) :
    (if c then Val.pair a b else .pair x y) =
      .pair (if c then a else x) (if c then b else y) := by split <;> rfl

/-- `foldlM_dec` for a loop that a `break` can end. -/
theorem forIn_dec {m : Type → Type} [Monad m] [LawfulMonad m] {α σ : Type} {enc : α → Val}
    {dec : Val → α} (h : ∀ a, dec (enc a) = a) (step : α → σ → m (ForInStep σ)) (xs : List α)
    (s : σ) : forIn (xs.map enc) s (fun v s => step (dec v) s) = forIn xs s step := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.forIn_cons, h]
    congr; funext r
    cases r with
    | done => rfl
    | yield s => exact ih s

theorem runIn_ret {α : Type} {enc : α → Val} {fs : List (DeclRef × List String × IR.Body)}
    {key : DeclRef} {args : List Val} {params : List String} {body : IR.Body}
    {x : Except tolean.Go.Panic α} (hf : fs.lookup key = some (params, body))
    (hl : (params.length != args.length) = false)
    (h : RetRan enc (IR.Body.exec fs 64 (params.zip args).reverse body) x) :
    IR.runIn fs key args = some (encExcept enc x) := by
  unfold IR.runIn
  simp only [Option.bind_eq_bind, hf, Option.bind_some, hl, Bool.false_eq_true, if_false]
  cases x with
  | error m => rw [show IR.Body.exec fs 64 _ body = _ from h]; rfl
  | ok v => rw [show IR.Body.exec fs 64 _ body = _ from h]; rfl

/-! ### The tactic -/

namespace Join

open Lean Meta Elab Tactic

/-- A bound on the nesting of a body, far over what an output holds. Every
step uses one, so the tactic needs no `partial def`. -/
def maxDepth : Nat := 100000

/-- What the tactic knows at one statement. -/
structure State where
  /-- The rules that evaluate an expression. -/
  simp : Simp.Context
  procs : Simp.SimprocsArray
  /-- The printed functions, and the loop lemmas. -/
  natives : Array Name
  loops : Array Name
  /-- Also prove a short body. -/
  short : Bool := false
  /-- The conditions of the branches taken. -/
  path : Array FVarId := #[]
  /-- For each known local, that the environment holds its value. -/
  facts : Array (String × FVarId) := #[]

/-- How the printed code of a statement reads. -/
inductive View where
  /-- `if p then a else b`, or `.ok` of it with `pure` -/
  | ite (pure : Bool) (p inst a b : Expr)
  /-- `x >>= k` -/
  | bind (x k : Expr)
  | other (x : Expr)

def mkOk (β e : Expr) : Expr := mkApp3 (mkConst ``Except.ok [0, 0]) (mkConst ``tolean.Go.Panic) β e

/-- Read the printed code `e`. With `cut`, a `let` is a join: the bound value
is one `Except` result and the rest a function of it. Otherwise its value is
put in place. `wrap` holds the type of `e` under `Except.ok`. -/
def view (s : State) (cut : Bool) (wrap : Option Expr) (e : Expr) (depth : Nat := maxDepth) :
    MetaM View := do
  let depth + 1 := depth | throwError "go_join: too deep"
  let e := e.consumeMData
  if e.isHeadBetaTarget then return ← view s cut wrap e.headBeta depth
  let whole (e : Expr) : Expr := match wrap with
    | some β => mkOk β e
    | none => e
  if let .letE n ty v body _ := e then
    if cut then return .bind (mkOk ty v) (.lam n ty (whole body) .default)
    return ← view s cut wrap (body.instantiate1 v) depth
  let args := e.getAppArgs
  match e.getAppFn with
  | .const ``ite _ =>
    if args.size == 5 then
      return .ite wrap.isSome args[1]! args[2]! args[3]! args[4]!
  | .const ``Pure.pure _ =>
    if wrap.isNone && args.size == 4 then return ← view s cut (some args[2]!) args[3]! depth
  | .const ``Except.ok _ =>
    if wrap.isNone && args.size == 3 then return ← view s cut (some args[1]!) args[2]! depth
  | .const ``Bind.bind _ =>
    if wrap.isNone && args.size == 6 then return .bind args[4]! args[5]!
  | .const ``Except.bind _ =>
    if wrap.isNone && args.size == 5 then return .bind args[3]! args[4]!
  -- Unfolding a printed function can unfold `>>=` and `pure` to the
  -- projections of the instance (#625).
  | .proj ``Bind 0 _ =>
    if wrap.isNone && args.size == 4 then return .bind args[2]! args[3]!
  | .proj ``Pure 0 _ =>
    if wrap.isNone && args.size == 2 then return ← view s cut (some args[0]!) args[1]! depth
  | .const n _ =>
    if [``throw, ``throwThe, ``MonadExcept.throw, ``MonadExceptOf.throw].contains n then
      return .other (← whnfD e)
    if s.natives.contains n then
      if let some e ← unfoldDefinition? e then return ← view s cut wrap e depth
    if let some m ← matchMatcherApp? e then
      -- A tuple reduces by its projections too, so look for a constructor.
      if ← pure (!cut) <&&> m.discrs.allM fun d => return (← isConstructorApp? d).isSome || d.isFVar then
        if let .reduced e ← reduceMatcher? e then return ← view s cut wrap e depth
      if m.discrs.size == 1 && m.remaining.isEmpty then
        let discr := m.discrs[0]!
        if cut then
          let ty ← inferType discr
          let k ← withLocalDeclD `t ty fun t => do
            mkLambdaFVars #[t] (whole { m with discrs := #[t] }.toExpr)
          return .bind (mkOk ty discr) k
  | _ => pure ()
  return .other (whole e)

/-- The body of a printed function, when `e` starts with one. -/
def unfoldPrinted (s : State) (e : Expr) (depth : Nat := maxDepth) : MetaM Expr := do
  let depth + 1 := depth | throwError "go_join: too deep"
  let e := e.consumeMData
  if e.isHeadBetaTarget then return ← unfoldPrinted s e.headBeta depth
  match e.getAppFn with
  | .const ``Except.ok _ =>
    if e.getAppNumArgs == 3 then
      return mkOk (e.getArg! 1) (← unfoldPrinted s (e.getArg! 2) depth)
  | .const n _ =>
    if s.natives.contains n then
      if let some e ← unfoldDefinition? e then return ← unfoldPrinted s e depth
  | _ => pure ()
  return e

/-- `p`, written as a tuple of its `n` parts. -/
def parts (n : Nat) (p : Expr) : MetaM Expr := do
  match n with
  | n + 2 =>
    let τ ← whnfR (← inferType p)
    unless τ.isAppOfArity ``Prod 2 do throwError "go_join: not a tuple"
    let (a, b) ← if p.isAppOfArity ``Prod.mk 4 then pure (p.getArg! 2, p.getArg! 3)
      else pure (← mkAppM ``Prod.fst #[p], ← mkAppM ``Prod.snd #[p])
    mkAppM ``Prod.mk #[a, ← parts (n + 1) b]
  | _ => return p

/-- The body of a printed `match p with | (x, y) => body`, for `n` names, with
the parts of `p` in place. Code that starts with something else stays. -/
def openTuple (n : Nat) (e : Expr) (depth : Nat := maxDepth) : MetaM Expr := do
  let depth + 1 := depth | throwError "go_join: too deep"
  if n < 2 then return e
  let e := e.consumeMData
  if e.isHeadBetaTarget then return ← openTuple n e.headBeta depth
  match e.getAppFn with
  | .const ``Pure.pure _ =>
    if e.getAppNumArgs == 4 then
      return mkOk (e.getArg! 2) (← openTuple n (e.getArg! 3) depth)
  | .const ``Except.ok _ =>
    if e.getAppNumArgs == 3 then
      return mkOk (e.getArg! 1) (← openTuple n (e.getArg! 2) depth)
  | _ => pure ()
  let some m ← matchMatcherApp? e | return e
  unless m.discrs.size == 1 && m.remaining.isEmpty do return e
  let .reduced e ← reduceMatcher? { m with discrs := #[← parts n m.discrs[0]!] }.toExpr | return e
  return e

/-- The printed code after its first `let`, for a statement that is one. Code
that starts with something else stays as it is. -/
def afterLet (s : State) (e : Expr) (depth : Nat := maxDepth) : MetaM Expr := do
  let depth + 1 := depth | throwError "go_join: too deep"
  let e := e.consumeMData
  if e.isHeadBetaTarget then return ← afterLet s e.headBeta depth
  if let .letE _ _ v body _ := e then return body.instantiate1 v
  match e.getAppFn with
  | .const ``Pure.pure _ =>
    if e.getAppNumArgs == 4 then
      return mkOk (e.getArg! 2) (← afterLet s (e.getArg! 3) depth)
  | .const ``Except.ok _ =>
    if e.getAppNumArgs == 3 then
      return mkOk (e.getArg! 1) (← afterLet s (e.getArg! 2) depth)
  | .const n _ =>
    if s.natives.contains n then
      if let some e ← unfoldDefinition? e then return ← afterLet s e depth
  | _ => pure ()
  return e

/-- The constant among `rules` with the type `source → target`: the encoder or
the decoder that a certificate defines for a struct. No printed function takes
or returns a `Val`, so the type tells them apart. -/
def structCoder (rules : Array Name) (source target : Expr) : MetaM (Option Expr) := do
  let found ← rules.findM? fun n => do
    let .forallE _ d r _ := (← getConstInfo n).type | return false
    return d == source && r == target
  return found.map (mkConst ·)

/-- The interpreter's form of a value of the printed type `α`, or a failure
for a type that the join does not cover. -/
def encoder (rules : Array Name) (α : Expr) (depth : Nat := maxDepth) : MetaM Expr := do
  let depth + 1 := depth | throwError "go_join: too deep"
  let α ← whnfR α
  match α with
  | .const ``Int _ => return mkConst ``Val.int
  | .const ``Bool _ => return mkConst ``Val.bool
  | .const ``String _ => return mkConst ``Val.str
  | .app (.const ``Option _) (.const ``tolean.Go.GoError _) => return mkConst ``Val.err
  | .app (.const ``List _) β =>
    let f ← encoder rules β depth
    return .lam `xs α (mkApp (mkConst ``Val.slice)
      (mkApp4 (mkConst ``List.map [0, 0]) β (mkConst ``Val) f (.bvar 0))) .default
  | _ =>
    let some f ← structCoder rules α (mkConst ``Val) | throwError "go_join: no encoder for {α}"
    return f

def decoder (rules : Array Name) (α : Expr) (depth : Nat := maxDepth) : MetaM Expr := do
  let depth + 1 := depth | throwError "go_join: too deep"
  match ← whnfR α with
  | .const ``Int _ => return mkConst ``decInt
  | .const ``Bool _ => return mkConst ``decBool
  | .const ``String _ => return mkConst ``decStr
  | .app (.const ``Option _) (.const ``tolean.Go.GoError _) => return mkConst ``decErr
  | .app (.const ``List _) β => return mkApp2 (mkConst ``decSlice) β (← decoder rules β depth)
  | α =>
    let some f ← structCoder rules (mkConst ``Val) α | throwError "go_join: no decoder for {α}"
    return f

/-- The encoder of the `n` locals that a value of the type `τ` holds. -/
def stateEncoder (rules : Array Name) (n : Nat) (τ : Expr) : MetaM Expr :=
  withLocalDeclD `t τ fun t => do
    let rec go : Nat → Expr → Expr → MetaM (List Expr)
      | 0, _, _ => return []
      | 1, τ, t => return [(mkApp (← encoder rules τ) t).headBeta]
      | n + 1, τ, t => do
        let τ ← whnfR τ
        unless τ.isAppOfArity ``Prod 2 do throwError "go_join: not a state"
        return (mkApp (← encoder rules τ.appFn!.appArg!) (← mkAppM ``Prod.fst #[t])).headBeta ::
          (← go n τ.appArg! (← mkAppM ``Prod.snd #[t]))
    mkLambdaFVars #[t] (← mkListLit (mkConst ``Val) (← go n τ t))

/-- `e` simplified with what is known here, and with `rules`. -/
def reduceWith (s : State) (e : Expr) : MetaM Simp.Result := do
  let mut thms := s.simp.simpTheorems
  for h in s.path ++ s.facts.map (·.2) do
    thms ← thms.addTheorem (.fvar h) (mkFVar h)
  return (← simp e (s.simp.setSimpTheorems thms) s.procs).1

/-- `e` simplified with what is known here.

The rules can unfold `IR.functions ir`, the whole package, and `simp` would
then walk it in every call. So the functions stay a variable, unless the
result still needs them, as for a call in an expression (#623). -/
def reduce (s : State) (e : Expr) : MetaM Simp.Result := do
  let some fs := e.find? fun t => t.isAppOfArity ``IR.functions 1 && !t.hasLooseBVars
    | reduceWith s e
  let short ← withLocalDeclD `fs (← inferType fs) fun x => do
    let r ← reduceWith s ((← kabstract e fs).instantiate1 x)
    let expr ← instantiateMVars r.expr
    if expr.containsFVar x.fvarId! then return none
    let proof? ← r.proof?.mapM fun p => do
      return (← mkLambdaFVars #[x] (← instantiateMVars p)).beta #[fs]
    return some { r with expr, proof? }
  match short with
  | some r => return r
  | none => reduceWith s e

/-- `e = some v`, by simplification. -/
def reduceSome (s : State) (e : Expr) : MetaM (Expr × Expr) := do
  let r ← reduce s e
  let v := r.expr.consumeMData
  unless v.isAppOfArity ``Option.some 2 do throwError "go_join: no value for {e}: {v}"
  return (v.appArg!, ← r.getProof)

/-- A proof of an equation whose sides are the same by definition, or of a
conjunction of them. The state of a branch is an equation for each part of a
struct that holds a zero value. -/
def byDefinition (e : Expr) (depth : Nat := maxDepth) : MetaM (Option Expr) := do
  let depth + 1 := depth | return none
  if e.isAppOfArity ``And 2 then
    let some a ← byDefinition (e.getArg! 0) depth | return none
    let some b ← byDefinition (e.getArg! 1) depth | return none
    return some (← mkAppM ``And.intro #[a, b])
  let some (_, a, b) := e.eq? | return none
  if ← isDefEq a b then return some (← mkEqRefl a)
  return none

/-- Prove `e`, by simplification. -/
def prove (s : State) (g : MVarId) : MetaM Unit := g.withContext do
  let r ← reduce s (← instantiateMVars (← g.getType))
  if r.expr.isTrue then return ← g.assign (← mkOfEqTrue (← r.getProof))
  -- The simplifier does not use a condition such as `a → b` as it stands.
  for h in s.path do
    if ← isDefEq (← h.getType) r.expr then
      return ← g.assign (← mkEqMPR (← r.getProof) (mkFVar h))
  -- The printed zero of a struct and its `Inhabited` zero can differ in
  -- syntax only (#625).
  if let some h ← byDefinition r.expr then
    return ← g.assign (← mkEqMPR (← r.getProof) h)
  -- A condition `p ∨ q` that fails gives `x = y ∧ x ≤ 2`. The simplifier
  -- then writes `y` for `x`, so it no longer sees that `y ≤ 2`. `omega` does.
  let saved ← saveState
  try
    let k := (← mkFreshExprSyntheticOpaqueMVar r.expr).mvarId!
    let some no ← k.falseOrByContra | throwError "go_join: no goal"
    no.withContext do Omega.omega (← getLocalHyps).toList no
    g.assign (← mkEqMPR (← r.getProof) (.mvar k))
  catch _ =>
    saved.restore
    throwError "go_join: not proved: {r.expr}"

/-- After `∀ m, ρ'.lookup m = f m`, name what `ρ'` holds. -/
def learn (s : State) (g : MVarId) (h : FVarId) (names : List String) :
    MetaM (State × MVarId) := g.withContext do
  let mut facts := #[]
  let mut g := g
  for n in names.eraseDups do
    let pf := mkApp (mkFVar h) (toExpr n)
    let some (_, lhs, rhs) := (← instantiateForall (← instantiateMVars (← h.getType)) #[toExpr n]).eq?
      | throwError "go_join: no lookup"
    let r ← reduce s rhs.headBeta
    unless r.expr.isAppOfArity ``Option.some 2 do continue
    let pf ← mkEqTrans pf (← r.getProof)
    let (h, g') ← (← g.assert `hl (← mkEq lhs r.expr) pf).intro1P
    g := g'
    facts := facts.push (n, h)
  return ({ s with facts }, g)

/-- Introduce a value, and take the parts of a tuple. -/
def introParts (g : MVarId) : MetaM MVarId := do
  let (t, g) ← g.intro1
  let rec go (depth : Nat) (g : MVarId) (t : FVarId) : MetaM MVarId := g.withContext do
    let depth + 1 := depth | throwError "go_join: too deep"
    unless (← whnfR (← t.getType)).isAppOfArity ``Prod 2 do return g
    let #[r] ← g.cases t | throwError "go_join: not a pair"
    let some b := r.fields[1]? | return r.mvarId
    if b.isFVar then go depth r.mvarId b.fvarId! else return r.mvarId
  go maxDepth g t

/-- `openTuple` on the printed code of a goal `R out x`. -/
def openGoal (n : Nat) (g : MVarId) : MetaM MVarId := g.withContext do
  if n < 2 then return g
  let target := (← instantiateMVars (← g.getType)).consumeMData
  g.replaceTargetDefEq (mkApp target.appFn! (← openTuple n target.appArg!))

def stringList (e : Expr) : MetaM (List String) := do
  let some (_, es) := (← whnfR e).listLit? | throwError "go_join: names"
  es.mapM fun e => do
    let .lit (.strVal n) := e.consumeMData | throwError "go_join: name"
    return n

def newGoal (ty : Expr) : MetaM MVarId := return (← mkFreshExprSyntheticOpaqueMVar ty).mvarId!

/-- Prove `lhs = v` from `pre`, the value of `lhs` without the conditions of
this branch. The second proof of a condition then simplifies only that value,
not the expression again (#623). -/
def proveFrom (s : State) (pre : Simp.Result) (g : MVarId) : MetaM Unit := g.withContext do
  let saved ← saveState
  try
    let some (_, _, v) := (← instantiateMVars (← g.getType)).consumeMData.eq?
      | throwError "go_join: not an equation"
    let k ← newGoal (← mkEq pre.expr v)
    g.assign (← mkEqTrans (← pre.getProof) (mkMVar k))
    prove s k
  catch _ =>
    saved.restore
    prove s g

/-- The function `ref` of the output: its parameters and its body. -/
def findFunction (fs ref : Expr) : MetaM (List String × Expr) := do
  let fs ← instantiateMVars fs
  unless fs.isAppOfArity ``IR.functions 1 do throwError "go_join: functions"
  let .const ir _ := fs.appArg! | throwError "go_join: package"
  let some decls := (← unfoldDefinition? (mkConst ir)) | throwError "go_join: package"
  let some (_, decls) := decls.listLit? | throwError "go_join: package"
  let ref ← whnfR ref
  for d in decls do
    let args := d.getAppArgs
    if d.isAppOf ``tolean.IR.Decl.function then
      let n := args.size
      if args[n - 4]! == ref.appArg! then
        let some (_, ps) := args[n - 3]!.listLit? | throwError "go_join: parameters"
        let ps ← ps.mapM fun p => do
          let .lit (.strVal x) := p.getArg! 2 | throwError "go_join: parameter"
          return x
        return (ps, args[n - 1]!)
  throwError "go_join: no function {ref}"

/-- Apply the lemma `n` to the arguments `args`, `none` for one that the
others fix. All but the last `open` premises must be given; they become goals. -/
def useLemma (g : MVarId) (n : Name) (args : Array (Option Expr)) (open_ : Nat) :
    MetaM (Array MVarId) := do
  let target ← g.getType
  let (ms, _, ty) ← forallMetaTelescopeReducing (← inferType (mkConst n)) (args.size + open_)
  for m in ms, a in args do
    if let some a := a then
      unless ← isDefEq m a do throwError "go_join: {n} does not fit {a}"
  unless ← isDefEq ty target do throwError "go_join: {n} does not fit {target}"
  g.assign (← instantiateMVars (mkAppN (mkConst n) ms))
  let mut goals := #[]
  for m in ms.extract args.size ms.size do
    let k ← newGoal (← instantiateMVars (← inferType m)).headBeta
    m.mvarId!.assign (mkMVar k)
    goals := goals.push k
  return goals

/-- `R (some (.panic (.panic m))) (.error m)`, true by computation. -/
def panicRule : MetaM Expr :=
  withLocalDeclD `m (mkConst ``tolean.Go.Panic) fun m => do
    mkLambdaFVars #[m] (← mkEqRefl (← mkAppM ``Option.some
      #[mkApp (mkConst ``Eval.Outcome.panic) (mkApp (mkConst ``Val.panic) m)]))

/-- Take the condition of a branch as known. A branch that never runs has no
goal left. -/
def assume (s : State) (g : MVarId) : MetaM (Option (State × MVarId)) := do
  let (h, g) ← g.intro1
  g.withContext do
    let r ← reduce s (← instantiateMVars (← h.getType))
    if r.expr.isTrue then return some (s, g)
    if r.expr.isFalse then
      g.assign (← mkFalseElim (← g.getType) (← mkEqMP (← r.getProof) (mkFVar h)))
      return none
    let (h, g) ← (← g.assert `hp r.expr (← mkEqMP (← r.getProof) (mkFVar h))).intro1
    return some ({ s with path := s.path.push h }, g)

/-- `fold = native`, for the fold `fold` of a loop lemma over encoded values
and the printed fold `native`. -/
def foldEq (s : State) (fold native : Expr) : MetaM Expr := do
  -- What the loop lemma reads from the environment, as the printed code has it.
  let start := fold
  let mut fold ← Core.betaReduce fold
  let mut h ← mkEqRefl start
  while true do
    let some t := fold.find? fun t => t.isAppOfArity ``decAt 5 && !t.hasLooseBVars | break
    let r ← reduce s t
    if r.expr == t then throwError "go_join: no value for {t}"
    let f ← kabstract fold t
    h ← mkEqTrans h (← mkCongrArg (.lam `y (← inferType t) f .default) (← r.getProof))
    fold := f.instantiate1 r.expr
  let inner := if native.isAppOfArity ``Id.run 2 then native.appArg! else native
  let args := inner.getAppArgs
  let last (i : Nat) := args[args.size - i]!
  let found := match inner.getAppFn.constName? with
    | some ``List.foldl => some (``foldl_dec, last 1, last 2, last 3)
    | some ``List.foldlM => some (``foldlM_dec, last 1, last 2, last 3)
    | some ``ForIn.forIn => some (``forIn_dec, last 3, last 2, last 1)
    | _ => none
  let some (lemmaName, xs, init, f) := found | throwError "go_join: no loop in {native}"
  let α := (← whnfR (← inferType xs)).appArg!
  let enc ← encoder s.natives α
  let dec' ← decoder s.natives α
  let hdec ← newGoal (← withLocalDeclD `a α fun a => do
    mkForallFVars #[a] (← mkEq (mkApp dec' (mkApp enc a).headBeta).headBeta a))
  prove s hdec
  let hx ← if lemmaName == ``forIn_dec then
      mkAppOptM lemmaName #[some args[0]!, none, none, none, none, some enc, some dec',
        some (mkMVar hdec), some f, some xs, some init]
    else mkAppOptM lemmaName #[none, none, some enc, some dec', some (mkMVar hdec), some f,
      some xs, some init]
  let some (_, l, r) := (← inferType hx).eq? | throwError "go_join: loop"
  unless (← isDefEq fold l) && (← isDefEq r native) do throwError "go_join: another loop"
  mkEqTrans h hx

mutual

/-- Prove `R (exec fs fuel ρ body) x`, one statement at a time. -/
def step (depth : Nat) (s : State) (g : MVarId) : MetaM Unit := g.withContext do
  let depth + 1 := depth | throwError "go_join: too deep"
  checkSystem "go_join"
  let target := (← instantiateMVars (← g.getType)).consumeMData
  let x := target.appArg!
  let out := target.appFn!.appArg!
  let R := target.appFn!.appFn!
  unless out.isAppOfArity ``IR.Body.exec 4 do return ← prove s g
  let #[fs, fuel, ρ, body] := out.getAppArgs | throwError "go_join: exec"
  let body ← if body.getAppFn.isConst && (body.getAppFn.constName!.getPrefix == ``tolean.IR.Body)
    then pure body else whnfD body
  let args := body.getAppArgs
  let arg (i : Nat) := args[args.size - i]!
  let names := s.facts.toList.map (·.1)
  let exec (ρ body : Expr) := mkApp4 (mkConst ``IR.Body.exec) fs fuel ρ body
  match body.getAppFn.constName? with
  | some ``tolean.IR.Body.let =>
    let (_, he) ← reduceSome s (mkApp4 (mkConst ``IR.Expr.eval) fs fuel ρ (arg 2))
    let x ← afterLet s x
    let #[gk] ← useLemma g ``join_let #[none, some R, none, none, none, none, none, none, none, some x, some he] 1
      | throwError "go_join: let"
    let .lit (.strVal n) := arg 3 | throwError "go_join: name"
    enter depth s gk (n :: names)
  | some ``tolean.IR.Body.letTuple =>
    let ns ← stringList (arg 3)
    let (v, he) ← reduceSome s (mkApp4 (mkConst ``IR.Expr.eval) fs fuel ρ (arg 2))
    let (vs, hu) ← reduceSome s (mkApp2 (mkConst ``Eval.untuple) (← mkAppM ``List.length #[arg 3]) v)
    let x ← openTuple ns.length (← unfoldPrinted s x)
    let #[gk] ← useLemma g ``join_letTuple
        #[none, some R, some fs, some fuel, some ρ, some (arg 3), some (arg 2), some (arg 1), some v,
          some vs, some x, some he, some hu] 1
      | throwError "go_join: let"
    enter depth s gk (ns ++ names)
  | some ``tolean.IR.Body.ite =>
    let .ite pure p inst a b ← view s false none x | throwError "go_join: no branch in {x}"
    let cond := mkApp4 (mkConst ``IR.Expr.eval) fs fuel ρ (arg 3)
    let bool (b : Bool) := mkApp2 (mkConst ``Option.some [0]) (mkConst ``Val)
      (mkApp (mkConst ``Val.bool) (toExpr b))
    let β ← inferType a
    let whole (e : Expr) := if pure then mkOk β e else e
    let gt ← newGoal (← mkArrow p (← mkEq cond (bool true)))
    let gf ← newGoal (← mkArrow (mkNot p) (← mkEq cond (bool false)))
    let ga ← newGoal (← mkArrow p (mkApp2 R (exec ρ (arg 2)) (whole a)))
    let gb ← newGoal (← mkArrow (mkNot p) (mkApp2 R (exec ρ (arg 1)) (whole b)))
    let pf ← mkAppOptM (if pure then ``join_ite_ok else ``join_ite) #[none, some R, none, none, none, none, none, none, some p,
      some inst, none, none, some (mkMVar gt), some (mkMVar gf), some (mkMVar ga), some (mkMVar gb)]
    g.assign pf
    let value ← reduce s cond
    for (g, last) in [(gt, false), (gf, false), (ga, true), (gb, true)] do
      let some (s, g) ← assume s g | continue
      if last then step depth s g else proveFrom s value g
  | some ``tolean.IR.Body.letState =>
    let .bind x k ← view s true none x | throwError "go_join: no join in {x}"
    let ns ← stringList (arg 3)
    let τ := (← whnfR (← inferType x)).appArg!
    let enc ← stateEncoder s.natives ns.length τ
    let gb ← newGoal (← mkAppM ``FoldRanM #[arg 3, enc, exec ρ (arg 2), x])
    let pf ← mkAppOptM ``join_letState #[none, some R, none, none, none, none, some enc, none, none,
      some (arg 1), some x, some k, some (← panicRule), some (mkMVar gb)]
    let .forallE _ hk _ _ ← whnfR (← inferType pf) | throwError "go_join: join"
    let gk ← newGoal hk
    g.assign (mkApp pf (mkMVar gk))
    step depth s gb
    enter depth s (← introParts gk) (ns ++ names) ns.length
  | some ``tolean.IR.Body.bind =>
    let .bind x k ← view s true none x | throwError "go_join: no call in {x}"
    let α := (← whnfR (← inferType x)).appArg!
    let enc ← encoder s.natives α
    let fuel' ← match ← getNatValue? fuel with
      | some n => pure (mkNatLit (n - 1))
      | none => do
        let k ← mkFreshExprMVar (mkConst ``Nat)
        unless ← isDefEq (mkNatAdd k (mkNatLit 1)) fuel do throwError "go_join: fuel {fuel}"
        instantiateMVars k
    let (ps, body) ← findFunction fs (arg 3)
    let (vs, ha) ← reduceSome s (mkApp4 (mkConst ``IR.Expr.evalList) fs fuel ρ (arg 2))
    let some (_, es) := vs.listLit? | throwError "go_join: arguments"
    unless es.length == ps.length do throwError "go_join: arguments"
    let ps' ← mkListLit (mkConst ``String) (ps.map toExpr)
    let entry ← mkAppM ``Option.some #[← mkAppM ``Prod.mk #[ps', body]]
    let ρ' ← mkAppM ``List.reverse #[← mkAppM ``List.zip #[ps', vs]]
    let gb ← newGoal (← mkAppM ``RetRan #[enc, mkApp4 (mkConst ``IR.Body.exec) fs fuel' ρ' body, x])
    let pf ← mkAppOptM ``join_bind #[none, some R, some fs, some fuel', some ρ, some α, some enc,
      some (arg 4), some (arg 3), some (arg 2), some (arg 1), some body, some ps', some vs, some x,
      some k, some (← panicRule), some ha, some (← mkEqRefl entry), some (← mkEqRefl (mkConst ``false)),
      some (mkMVar gb)]
    let .forallE _ hk _ _ ← whnfR (← inferType pf) | throwError "go_join: call"
    let gk ← newGoal hk
    g.assign (mkApp pf (mkMVar gk))
    generalizeEnv depth s gb ps
    let .lit (.strVal n) := arg 4 | throwError "go_join: name"
    enter depth s (← introParts gk) (n :: names)
  | some ``tolean.IR.Body.fold =>
    let .bind x k ← view s true none x | throwError "go_join: no loop in {x}"
    let ns ← stringList (args[2]!)
    -- The loop lemma that proves this loop, with the locals it reads.
    let some thm ← s.loops.findM? (fun n => do
        let (_, _, ty) ← forallMetaTelescope (← inferType (mkConst n))
        return (← instantiateMVars ty).eq?.any fun (_, lhs, _) =>
          lhs.isAppOfArity ``IR.Body.exec 4 && (lhs.getArg! 3).isAppOf ``tolean.IR.Body.fold &&
            (lhs.getArg! 3).getAppArgs.extract 2 5 == body.getAppArgs.extract 2 5)
      | throwError "go_join: no loop lemma"
    let (ms, _, ty) ← forallMetaTelescope (← inferType (mkConst thm))
    let some (_, lhs, rhs) := ty.eq? | throwError "go_join: loop lemma"
    unless ← isDefEq lhs (exec ρ body) do throwError "go_join: loop lemma"
    for m in ms do
      let m := m.mvarId!
      unless ← m.isAssigned do
        let ty ← instantiateMVars (← m.getType)
        let g ← newGoal ty
        m.assign (mkMVar g)
        prove s g
    let rhs ← instantiateMVars rhs
    unless rhs.isAppOf ``Option.bind do throwError "go_join: loop items"
    let (vs, hi) ← reduceSome s rhs.appFn!.appArg!
    let run := (mkApp rhs.appArg! vs).headBeta
    let hrun ← mkCongrFun (← mkCongrArg (mkApp2 (mkConst ``Option.bind [0, 0])
      (rhs.getArg! 0) (rhs.getArg! 1)) hi) rhs.appArg!
    let hthm := mkAppN (mkConst thm) (← ms.mapM instantiateMVars)
    -- The goal for `new`, which equals `out` by `h`.
    let next (new h : Expr) (x : Expr) : MetaM MVarId := do
      let gn ← newGoal (mkApp2 R new (← mkAppM ``Except.bind #[x, k]))
      let motive ← withLocalDeclD `o (← inferType out) fun o => do
        mkLambdaFVars #[o] (mkApp2 R o target.appArg!)
      g.assign (← mkEqMPR (← mkCongrArg motive (← mkEqTrans hthm h)) (mkMVar gn))
      return gn
    if run.isAppOfArity ``afterFold 3 then
      let h ← foldEq s run.appArg! x
      let gn ← next (mkApp run.appFn! x) (← mkEqTrans hrun (← mkCongrArg run.appFn! h)) x
      let #[gk] ← useLemma gn ``join_afterFold
          #[none, some R, none, some run.appFn!.appArg!, some x, some k, some (← panicRule)] 1
        | throwError "go_join: loop"
      generalizeEnv depth s (← openGoal ns.length (← introParts gk)) names
    else
      -- `exec fs fuel (setNames ρ names (enc fold)) rest`
      unless run.isAppOfArity ``IR.Body.exec 4 && x.isAppOfArity ``Except.ok 3 do
        throwError "go_join: another kind of loop"
      let native := x.appArg!
      let some fold := run.find? fun t => !t.hasLooseBVars &&
          (t.isAppOf ``List.foldl || t.isAppOf ``Id.run)
        | throwError "go_join: another kind of loop"
      let h ← foldEq s fold native
      let motive := .lam `t (← inferType fold) (← kabstract run fold) .default
      let enc ← stateEncoder s.natives ns.length (← inferType native)
      let env := mkApp3 (mkConst ``setNames) ρ (args[2]!) (mkApp enc native)
      let new := mkApp4 (mkConst ``IR.Body.exec) fs fuel env (arg 2)
      let h ← mkEqTrans hrun (← mkCongrArg motive h)
      unless ← isDefEq (motive.beta #[native]) new do throwError "go_join: another state"
      let gn ← next new h x
      let #[gk] ← useLemma gn ``join_fold
          #[none, some R, some fs, some fuel, some ρ, none, some enc, some (args[2]!), some (arg 2),
            some native, some k] 1
        | throwError "go_join: loop"
      enter depth s (← introParts gk) (ns ++ names) ns.length
  | _ => prove s g

/-- Introduce the environment after a statement, and go on. The printed code
may first name the `parts` of a value. -/
def enter (depth : Nat) (s : State) (g : MVarId) (names : List String)
    (parts : Nat := 1) : MetaM Unit := do
  let depth + 1 := depth | throwError "go_join: too deep"
  let (_, g) ← g.intro1
  let (h, g) ← g.intro1
  let (s, g) ← learn s g h names
  step depth s (← openGoal parts g)

/-- Forget how the environment was built. -/
def generalizeEnv (depth : Nat) (s : State) (g : MVarId) (names : List String) :
    MetaM Unit := g.withContext do
  let depth + 1 := depth | throwError "go_join: too deep"
  let target ← instantiateMVars (← g.getType)
  let out := target.appFn!.appArg!
  let ρ := out.getArg! 2
  let P ← withLocalDeclD `ρ (mkConst ``Env) fun ρ' => do
    mkLambdaFVars #[ρ'] (mkApp2 target.appFn!.appFn!
      (mkApp4 out.getAppFn (out.getArg! 0) (out.getArg! 1) ρ' (out.getArg! 3)) target.appArg!)
  let pf := mkApp2 (mkConst ``join_env) P ρ
  let .forallE _ hk _ _ ← inferType pf | throwError "go_join: environment"
  let gk ← newGoal hk.headBeta
  g.assign (mkApp pf (mkMVar gk))
  let (_, gk) ← gk.intro1
  let (h, gk) ← gk.intro1
  gk.withContext do
    let ty ← instantiateMVars (← gk.getType)
    let gk ← gk.change ty.headBeta
    let (s, gk) ← learn s gk h names
    step depth s gk

end

/-- The hypotheses that give the value of a local in an environment. -/
def factsOf (lctx : LocalContext) : Array (String × FVarId) := Id.run do
  let mut facts := #[]
  for d in lctx do
    if d.isImplementationDetail then continue
    let some (_, lhs, _) := d.type.consumeMData.eq? | continue
    unless lhs.isAppOf ``List.lookup do continue
    let some (Expr.lit (.strVal n)) := lhs.getAppArgs[3]? | continue
    facts := facts.push (n, d.fvarId)
  return facts

/-- How many joins `e` holds. -/
def joins (e : Expr) : Nat := Id.run do
  let mut n := 0
  let mut todo := #[e]
  while h : 0 < todo.size do
    let e := todo.back
    todo := todo.pop
    match e with
    | .app f a =>
      if e.isAppOf ``tolean.IR.Body.letState && e.getAppNumArgs ≥ 3 then
        if f.getAppNumArgs == 4 then n := n + 1
      todo := (todo.push f).push a
    | .lam _ t b _ | .forallE _ t b _ => todo := (todo.push t).push b
    | .mdata _ e | .proj _ _ e => todo := todo.push e
    | _ => pure ()
  return n

/-- How many loops the function runs, outside loop bodies. -/
def loopsOf (e : Expr) : Nat :=
  match e with
  | .app f a =>
    -- `fold T E names element body`, without the rest of its arguments.
    if e.isAppOfArity ``tolean.IR.Body.fold 5 then 1 else loopsOf f + loopsOf a
  | .mdata _ e => loopsOf e
  | _ => 0

/-- Prove that a function of the output returns what the printed one does. -/
def runLink (s : State) (g : MVarId) (target : Expr) : MetaM Unit := do
  let some (_, lhs, rhs) := target.eq? | throwError "go_join: not a link"
  unless lhs.isAppOf ``IR.runIn && rhs.isAppOf ``Option.some &&
      (rhs.appArg!.isAppOfArity ``encExcept 3 ||
        rhs.appArg!.isAppOf ``Except.ok && rhs.appArg!.appArg!.isApp) do
    throwError "go_join: not a link"
  let fs := lhs.getArg! 0
  let ref := lhs.getArg! 1
  let (ps, body) ← findFunction fs ref
  if !s.short && loopsOf body < 2 && joins body < 3 then throwError "go_join: short"
  let ps' ← mkListLit (mkConst ``String) (ps.map toExpr)
  let entry ← mkAppM ``Option.some #[← mkAppM ``Prod.mk #[ps', body]]
  let result := rhs.appArg!
  let (enc, x) ← if result.isAppOfArity ``encExcept 3 then
      pure (result.getArg! 1, result.appArg!)
    else
      let v := result.appArg!.appArg!
      pure (result.appArg!.appFn!, mkOk (← inferType v) v)
  let pf ← mkAppOptM ``runIn_ret #[none, some enc, some fs, some ref,
    some (lhs.getArg! 2), some ps', some body, some x, some (← mkEqRefl entry),
    some (← mkEqRefl (mkConst ``false))]
  let .forallE _ h _ _ ← inferType pf | throwError "go_join: link"
  let gk ← newGoal h
  g.assign (mkApp pf (mkMVar gk))
  generalizeEnv maxDepth s gk ps

/-- State a goal for a loop body that cannot panic,
`∃ inner, out = some (.normal inner) ∧ … = some (enc x)`, as `FoldRanM`, and one
with a `break` as `ForInRanM`. -/
def foldRan (rules : Array Name) (g : MVarId) : MetaM MVarId := do
  let target := (← instantiateMVars (← g.getType)).consumeMData
  if target.isAppOfArity ``ForInRan 5 then
    let #[σ, names, enc, out, x] := target.getAppArgs | return g
    return ← g.change (mkApp5 (mkConst ``ForInRanM [0]) σ names enc out
      (mkOk (mkApp (mkConst ``ForInStep [0]) σ) x))
  unless target.isAppOfArity ``Exists 2 do return g
  let .lam _ _ body _ := target.appArg! | return g
  unless body.isAppOfArity ``And 2 do return g
  let some (_, out, _) := (body.getArg! 0).eq? | return g
  let some (_, vals, some') := (body.getArg! 1).eq? | return g
  if out.hasLooseBVars || some'.hasLooseBVars then return g
  let names := vals.appArg!
  let ns ← stringList names
  -- The first encoded local is `enc x`, or `enc x.1` when there are more.
  let some first := (← whnfD some'.appArg!).getAppArgs[1]? | return g
  let mut x := first.headBeta.appArg!
  if x.isAppOfArity ``List.map 4 then x := x.appArg!
  if ns.length > 1 then
    x := match x with
      | .proj _ 0 x => x
      | _ => x.appArg!
  let τ ← inferType x
  let enc ← stateEncoder rules ns.length τ
  g.change (← mkAppM ``FoldRanM #[names, enc, out, mkOk τ x])

/-- Prove a loop body of a certificate, one statement at a time, or fail. -/
def run (s : State) (g : MVarId) : MetaM Unit := g.withContext do
  let g ← foldRan s.natives g
  let target := (← instantiateMVars (← g.getType)).consumeMData
  if target.isEq then return ← runLink s g target
  unless [``FoldRanM, ``ForInRanM].any target.isAppOf do throwError "go_join: not a loop body"
  if !s.short && joins target < 3 then throwError "go_join: few joins"
  let facts := factsOf (← getLCtx)
  let s := { s with facts }
  let ρ := target.appFn!.appArg!.getArg! 2
  let mut names := facts.toList.map (·.1)
  if ρ.isAppOf ``List.cons then
    if let .lit (.strVal n) := (ρ.getArg! 1).getArg! 2 then names := n :: names
  generalizeEnv maxDepth s (← openGoal (← stringList (target.getArg! 1)).length g) names

end Join

open Lean Elab Tactic Meta in
/-- Run `Join.run` on the main goal with `rules`. With `short`, also on a
body with few joins. -/
def Join.tactic (short : Bool) (rules : Syntax.TSepArray `Lean.Parser.Tactic.simpLemma ",") :
    TacticM Unit := withMainContext do
  let stx ← `(tactic| simp [-List.foldlM_cons, assigned, setNames, lookup_set_self,
    lookup_set_ne, isSome_lookup_set, $rules,*])
  let { ctx, simprocs, .. } ← mkSimpContext stx (eraseLocal := false)
  let mut natives := #[]
  let mut loops := #[]
  for r in rules.getElems do
    let `(Lean.Parser.Tactic.simpLemma| $r:ident) := r | continue
    let some n ← try some <$> realizeGlobalConstNoOverload r catch _ => pure (none : Option Name) | continue
    match (← getEnv).find? n with
    | some (.defnInfo _) => natives := natives.push n
    | some (.thmInfo t) =>
      if t.levelParams.isEmpty && t.type.getForallBody.eq?.any fun (_, lhs, _) =>
          lhs.isAppOfArity ``IR.Body.exec 4 && (lhs.getArg! 3).isAppOf ``tolean.IR.Body.fold then
        loops := loops.push n
    | _ => pure ()
  let g ← getMainGoal
  Join.run { simp := ctx, procs := simprocs, natives, loops, short } g
  replaceMainGoal []

/-- Prove a link of a long body one statement at a time. The rules evaluate
expressions and unfold the printed functions. -/
elab "go_join" "[" rules:Lean.Parser.Tactic.simpLemma,* "]" : tactic => Join.tactic false rules

/-- `go_join` on a body of any length, for a proof that the other tactics
cannot close. -/
elab "go_join_short" "[" rules:Lean.Parser.Tactic.simpLemma,* "]" : tactic => Join.tactic true rules

end tolean.Go.Certify
