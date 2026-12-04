import tolean.Core.EStateM
import tolean.TypeScript.Translate
import tolean.TypeScript.IR.Eval
import tolean.TypeScript.Proof.Constants
import tolean.TypeScript.Spec.Lemmas.Eval

/-!
The translation of an expression means what the expression means.

`expr_sound` states it for the expression functions of the translator: when
the translator gives code for an expression, and the code evaluates to a
value in the IR's evaluator, the interpreter gives the same value for the
expression. The two environments must agree on every name, and a name outside
the translator's scope must be unbound, so that `NaN` and `Number` are the
globals.

A call runs the body of a function, which is a statement, so this file takes
the agreement of calls as a hypothesis, `CallsAgree`. The proof for
statements gives it.
-/
namespace tolean.TypeScript.Proof

open tolean.TypeScript tolean.TypeScript.Syntax tolean.TypeScript.Translate
open tolean.TypeScript.Eval (Val Outcome)

variable {N : Type} [JSNumber N] [IR.Constants N]

/-! ### The translator's monad -/

section Monad

variable {α β : Type}

-- `TM` is an `EStateM`, so the shared lemmas apply.
export EStateM (bind_ok map_ok ite_state pure_ok get_ok)
attribute [simp] EStateM.bind_ok EStateM.map_ok

@[simp] theorem reject_ne_ok (sp : Span) (r : String) (s s' : Ctx) (a : α) :
    (reject (A := α) sp r) s ≠ .ok a s' := by
  simp [reject, get, getThe, MonadStateOf.get, EStateM.get, throw, throwThe, MonadExceptOf.throw,
    EStateM.throw, bind, EStateM.bind]

@[simp] theorem orReject_ok (o : Option α) (sp : Span) (r : String) (s s' : Ctx) (a : α) :
    (orReject o sp r) s = .ok a s' ↔ o = some a ∧ s = s' := by
  cases o <;> simp [orReject]

@[simp] theorem tooDeep_ne_ok (s s' : Ctx) (a : α) : (tooDeep (A := α)) s ≠ .ok a s' := by
  simp [tooDeep, get, getThe, MonadStateOf.get, EStateM.get, throw, throwThe, MonadExceptOf.throw,
    EStateM.throw, bind, EStateM.bind]

theorem checkName_ok {sp : Span} {name r : String} {s s' : Ctx} {quoted : Bool} :
    checkName sp name quoted s = .ok r s' → r = name ∧ s' = s := by
  simp only [checkName, ite_state]
  split
  · simp
  · simp only [pure_bind, pure_ok]; rintro ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩

theorem checkLocalName_ok {sp : Span} {name r : String} {s s' : Ctx} {quoted : Bool}
    (h : checkLocalName sp name quoted s = .ok r s') : r = name ∧ s' = s := by
  simp only [checkLocalName, bind_ok, get_ok, ite_state] at h
  obtain ⟨c, s₁, ⟨rfl, rfl⟩, h⟩ := h
  split at h
  · simp at h
  · simp only [pure_bind, ite_state] at h
    split at h
    · simp at h
    · split at h
      · simp at h
      · split at h
        · simp at h
        · exact checkName_ok h

theorem declare_ok {env env' : Translate.Env} {sp : Span} {name : String} {b : Binding} {t : Ty}
    {s s' : Ctx} {quoted : Bool} (h : declare env sp name b t quoted s = .ok env' s') :
    env.has name = false ∧ env' = env.add { name, binding := b, type := t } ∧ s' = s := by
  simp only [declare, ite_state] at h
  split at h
  · simp at h
  · rename_i hn
    simp only [pure_bind, ite_state] at h
    split at h
    · simp at h
    · split at h
      · simp at h
      · simp only [bind_ok] at h
        obtain ⟨r, s₁, hr, h⟩ := h
        obtain ⟨-, rfl⟩ := checkLocalName_ok hr
        simp only [ite_state] at h
        split at h
        · simp at h
        · simp only [pure_ok] at h
          exact ⟨by simpa using hn, h.1.symm, h.2.symm⟩

/-- The check of a call of a function that can throw changes nothing. -/
theorem checkThrowingCall_ok {sp : Span} {name : String} {fn : FnInfo} {top : Bool} {s s' : Ctx} {u : Unit}
    (h : checkThrowingCall sp name fn top s = .ok u s') : s' = s := by
  simp only [checkThrowingCall, ite_state] at h
  split at h
  · simp at h
  simp only [pure_bind] at h
  split at h
  · simp only [bind_ok, get_ok] at h
    obtain ⟨_, _, ⟨rfl, rfl⟩, h⟩ := h
    split at h <;> (try split at h) <;> exact absurd h (reject_ne_ok _ _ _ _ _)
  · simp only [pure_ok] at h; exact h.2.symm

/-- The check of a call of a function of another file that can throw changes
nothing. -/
theorem checkCrossFileThrow_ok {sp : Span} {name : String} {fn : FnInfo} {s s' : Ctx} {u : Unit}
    (h : checkCrossFileThrow sp name fn s = .ok u s') : s' = s := by
  simp only [checkCrossFileThrow, bind_ok, get_ok] at h
  obtain ⟨_, _, ⟨rfl, rfl⟩, h⟩ := h
  simp only [ite_state] at h
  split at h
  · exact absurd h (reject_ne_ok _ _ _ _ _)
  · simp only [pure_ok] at h; exact h.2.symm

end Monad

/-! ### Environments and calls -/

/-- The interpreter's environment and the output's give every name the same
value. -/
def Agree (ρs ρo : Eval.Env N) : Prop := ∀ n, ρs.lookup n = ρo.lookup n

theorem has_add (env : Translate.Env) (l : Local) (x : String) :
    (env.add l).has x = (env.has x || l.name == x) := by
  simp only [Env.has, Env.lookup, Env.add, List.find?_append]
  cases env.locals.find? (·.name == x) <;> simp [List.find?]
  split <;> simp_all

/-- The error class `c` that the translator knows is the one the interpreter
makes errors of, in the file of `m`: its constructor has the same parameters,
with the same names and the same `readonly` marks, and the same runtime name.
Its name is not one that the interpreter reads as a global, such as `Map`.
Its fields use no reserved names that the interpreter does not model. -/
def ClassAgrees (m : Eval.Scope) (c : ClassInfo) : Prop :=
  ∃ ctor, Eval.errorClassIn m c.name = some ctor ∧
    (Eval.ctorParams ctor).map (fun p => (p.param.name, p.readonly)) = c.params.map (fun x => (x.1, x.2.2)) ∧
    Eval.ctorName ctor = c.runtimeName ∧ isGlobalName c.name = false ∧
    Eval.errorCtorSupported ctor = true

/-- Each function that a call may name is the one the interpreter calls: in
the file of `m`, a call of `f.name` runs `f`. Each string enum whose members
code may read is the one the interpreter reads: in the file of `m`, the name
`e.name` is the enum with the members `e.members`. Each error class that
a `throw` may make an error of is the one the interpreter makes. The
constant names agree independently of the initialized local bindings. -/
def Resolves (m : Eval.Scope) (env : Translate.Env) : Prop :=
  (∀ f ∈ env.functions, Eval.resolve m f.name = some f.ref) ∧
    (∀ e ∈ env.enums, Eval.resolveEnum m e.name = some e.members) ∧
    (∀ c ∈ env.classes, ClassAgrees m c) ∧
    (∀ name, isGlobalName name = true → Eval.errorClassIn m name = none) ∧
    ConstantNames m env

/-- The functions, string enums, error classes, local functions and module
constants that code may name. A branch or a loop body keeps them, and changes
only the locals. -/
def globals (env : Translate.Env) :
    List FnInfo × List EnumValue × List ClassInfo × List LocalFn × List ConstantInfo :=
  (env.functions, env.enums, env.classes, env.localFns, env.constants)

theorem Resolves.congr {m : Eval.Scope} {env env' : Translate.Env} (h : Resolves m env)
    (hg : globals env' = globals env) : Resolves m env' := by
  simp only [globals, Prod.mk.injEq] at hg
  exact ⟨fun f hf => h.1 f (hg.1 ▸ hf), fun e he => h.2.1 e (hg.2.1 ▸ he),
    fun c hc => h.2.2.1 c (hg.2.2.1 ▸ hc), h.2.2.2.1,
    h.2.2.2.2.congr hg.2.2.2.2 hg.2.1⟩

/-- A scope with the same globals has the same local functions, which change
the same locals. -/
theorem fnChanges_congr {env env' : Translate.Env} (hg : globals env' = globals env) :
    env'.fnChanges = env.fnChanges := by
  simp only [globals, Prod.mk.injEq] at hg
  simp [Env.fnChanges, hg.2.2]

/-- The interpreter's local environment binds exactly the translator's local
names. The module bindings resolve identically, and each visible constant's
source value agrees with its entry in the IR's immutable table. -/
def Scoped (m : Eval.Scope) (env : Translate.Env) (ρ : Eval.Env N) : Prop :=
  (∀ n, (ρ.lookup n).isSome = env.has n) ∧ Resolves m env ∧
    ConstantValues (N := N) m env

theorem Scoped.congr {m : Eval.Scope} {env env' : Translate.Env} {ρ : Eval.Env N}
    (h : Scoped m env ρ) (hg : globals env' = globals env)
    (hl : ∀ name, env'.has name = env.has name) : Scoped m env' ρ := by
  have hc : env'.constants = env.constants := by
    simp only [globals, Prod.mk.injEq] at hg
    exact hg.2.2.2.2
  exact ⟨fun name => by rw [hl]; exact h.1 name,
    Resolves.congr h.2.1 hg, ConstantValues.congr h.2.2 hc⟩

theorem Scoped.none {m : Eval.Scope} {env : Translate.Env} {ρ : Eval.Env N} (h : Scoped m env ρ)
    {n : String} (hn : env.has n = false) : ρ.lookup n = none := by
  have := h.1 n; rw [hn] at this; simpa using this

/-- The translator reserves a global name, and the local environment does
not hide it. Neither stage of the evaluator's binding resolution finds it. -/
theorem Scoped.unbound_global {m : Eval.Scope} {env : Translate.Env} {ρ : Eval.Env N}
    (h : Scoped m env ρ) {name : String} (hg : isGlobalName name = true)
    (hl : env.has name = false) :
    ρ.lookup name = Option.none ∧ Eval.resolveConstant m name = Option.none :=
  ⟨h.none hl, h.2.1.2.2.2.2.globals name hg⟩

theorem Scoped.some {m : Eval.Scope} {env : Translate.Env} {ρ : Eval.Env N} (h : Scoped m env ρ)
    {n : String} (hn : env.has n = true) : (ρ.lookup n).isSome := by
  rw [h.1 n]; exact hn

/-- A call of the function `key` of the program, as the interpreter runs it:
what it returns or throws. -/
def callS (p : Eval.Program) (fuel : Nat) (key : DeclRef) (vs : List (Val N)) :
    Option (Except (Val N) (Val N)) :=
  match fuel with
  | 0 => none
  | fuel + 1 => do
    let (params, body) ← (Eval.functionsOf p).lookup key
    if Eval.moduleTDZ (fun name => (Eval.resolveConstant ⟨p, key.file⟩ name).isSome) body then none
    if !Stmt.ownsChangesBorrow (Eval.borrowsOf ⟨p, key.file⟩) params body then none
    match ← Eval.execStmt ⟨p, key.file⟩ fuel (← Eval.bindArgs params vs) body with
    | .ret r => some r
    | .normal _ | .brk _ | .cont _ => none

/-- A call of the function `key` of the output, as its evaluator runs it:
what it returns or throws. -/
def callO (fs : List (DeclRef × List String × IR.Body)) (fuel : Nat) (key : DeclRef)
    (vs : List (Val N)) : Option (Except (Val N) (Val N)) :=
  match fuel with
  | 0 => none
  | fuel + 1 => do
    let (params, body) ← fs.lookup key
    if params.length != vs.length then none
    if body.returnedState.isSome then none
    match ← IR.Body.exec fs fuel (params.zip vs).reverse body with
    | .ret r => some r
    | .normal _ | .brk _ | .cont _ => none

/-- Every call that returns or throws in the output returns or throws the
same value in the interpreter. -/
structure CallsAgree (p : Eval.Program) (fs : List (DeclRef × List String × IR.Body)) (fuel : Nat) :
    Prop where
  ordinary : ∀ key vs r, callO (N := N) fs fuel key vs = some r → callS p fuel key vs = some r
  /-- A normal completion returns the selected maps through the parameter
  bindings, not through the ordinary result of the JavaScript call. -/
  borrow : ∀ k, fuel = k + 1 → ∀ key ps body indices params (vs : List (Val N)) after,
    fs.lookup key = some (ps, body) →
    indices.mapM (ps[·]?) = some params →
    body.returnedState = some params →
    ps.length = vs.length →
    IR.Body.exec fs k (ps.zip vs).reverse body = some (.normal after) →
    ∃ source afterS,
      (Eval.functionsOf p).lookup key = some (ps, source) ∧
      (Eval.borrowsOf ⟨p, key.file⟩).lookup key.name = some indices ∧
      Eval.execStmt ⟨p, key.file⟩ k (ps.zip vs).reverse source = some (.normal afterS) ∧
      ∀ q ∈ params, afterS.lookup q = after.lookup q
  /-- A throw out of a borrowing function throws the same value in the
  source. -/
  borrowError : ∀ k, fuel = k + 1 → ∀ key ps body indices params (vs : List (Val N)) t,
    fs.lookup key = some (ps, body) →
    indices.mapM (ps[·]?) = some params →
    body.returnedState = some params →
    ps.length = vs.length →
    IR.Body.exec fs k (ps.zip vs).reverse body = some (.ret (.error t)) →
    ∃ source,
      (Eval.functionsOf p).lookup key = some (ps, source) ∧
      (Eval.borrowsOf ⟨p, key.file⟩).lookup key.name = some indices ∧
      Eval.execStmt ⟨p, key.file⟩ k (ps.zip vs).reverse source = some (.ret (.error t))
  /-- A borrowing function that returns a value binds its variable `r` for
  it, which the body assigns, and returns `r` with the selected maps through
  a normal completion too. -/
  value : ∀ k, fuel = k + 1 → ∀ key ps body indices params r (vs : List (Val N)) after,
    fs.lookup key = some (ps, body) →
    indices.mapM (ps[·]?) = some params →
    body.returnedState = some (r :: params) →
    r ∉ ps →
    ps.length = vs.length →
    IR.Body.exec fs k ((r, .undefined) :: (ps.zip vs).reverse) body = some (.normal after) →
    ∃ source afterS,
      (Eval.functionsOf p).lookup key = some (ps, source) ∧
      (Eval.borrowsOf ⟨p, key.file⟩).lookup key.name = some indices ∧
      source.borrowResult? = some r ∧
      Stmt.ownsChangesBorrow (Eval.borrowsOf ⟨p, key.file⟩) ps source = false ∧
      Eval.execStmt ⟨p, key.file⟩ k ((r, .undefined) :: (ps.zip vs).reverse) source =
        some (.normal afterS) ∧
      ∀ q ∈ r :: params, afterS.lookup q = after.lookup q
  /-- A throw out of a borrowing function that returns a value throws the
  same value in the source. -/
  valueError : ∀ k, fuel = k + 1 → ∀ key ps body indices params r (vs : List (Val N)) t,
    fs.lookup key = some (ps, body) →
    indices.mapM (ps[·]?) = some params →
    body.returnedState = some (r :: params) →
    r ∉ ps →
    ps.length = vs.length →
    IR.Body.exec fs k ((r, .undefined) :: (ps.zip vs).reverse) body = some (.ret (.error t)) →
    ∃ source,
      (Eval.functionsOf p).lookup key = some (ps, source) ∧
      (Eval.borrowsOf ⟨p, key.file⟩).lookup key.name = some indices ∧
      source.borrowResult? = some r ∧
      Stmt.ownsChangesBorrow (Eval.borrowsOf ⟨p, key.file⟩) ps source = false ∧
      Eval.execStmt ⟨p, key.file⟩ k ((r, .undefined) :: (ps.zip vs).reverse) source =
        some (.ret (.error t))

instance : CoeFun (CallsAgree (N := N) p fs fuel)
    (fun _ => ∀ key vs r, callO (N := N) fs fuel key vs = some r → callS p fuel key vs = some r) :=
  ⟨CallsAgree.ordinary⟩

/-! ### The statement -/

variable (m : Eval.Scope) (fs : List (DeclRef × List String × IR.Body)) (fuel : Nat)

/-- The output code `out` means what the expression `e` means. -/
def Sim (env : Translate.Env) (e : Expr) (out : IR.Expr) : Prop :=
  ∀ (ρs ρo : Eval.Env N) v, Agree ρs ρo → Scoped m env ρs →
    IR.Expr.eval fs fuel ρo out = some v → Eval.eval m fuel ρs e = some v

/-- Environment refinement for a body runner. Parameter preparation depends
on its environment interface, not on whether the body began as an expression
or a statement block. -/
def RunSim (env : Translate.Env) (run : Eval.Env N → Option (Val N)) (out : IR.Expr) : Prop :=
  ∀ (ρs ρo : Eval.Env N) v, Agree ρs ρo → Scoped m env ρs →
    IR.Expr.eval fs fuel ρo out = some v → run ρs = some v

/-- When the output code `out` of a call of `callee` on `args` is a call of a
function of the output, `callee` is a name, and the output's call returns or
throws what the source's call returns or throws. A statement that passes on
the error of a call needs this, because `Sim` is only about the value. -/
def CallSim (env : Translate.Env) (callee : Expr) (args : List Expr) (out : IR.Expr) : Prop :=
  ∀ ref outs, out = .call ref outs → ∃ sp name, callee = .ident sp name ∧
    ∀ (ρs ρo : Eval.Env N) r, Agree ρs ρo → Scoped m env ρs →
      IR.Expr.evalCall fs fuel ρo ref outs = some r → Eval.evalCall m fuel ρs name args = some r

/-- The output codes `outs` mean what the expressions `es` mean. -/
def SimList (env : Translate.Env) (es : List Expr) (outs : List IR.Expr) : Prop :=
  ∀ (ρs ρo : Eval.Env N) vs, Agree ρs ρo → Scoped m env ρs →
    IR.Expr.evalList fs fuel ρo outs = some vs → Eval.evalList m fuel ρs es = some vs

theorem isInfinity_eq_true {e : Expr} (h : e.isInfinity = true) : ∃ s, e = .ident s "Infinity" := by
  unfold Expr.isInfinity at h
  split at h
  · next s => exact ⟨s, rfl⟩
  · simp at h

/-- The value of `-e`, from the value of `e`. -/
def negVal : Val N → Option (Val N)
  | .int i => some (.int (-i))
  | .num n => some (.num (JSNumber.neg n))
  | _ => none

omit [JSNumber N] [IR.Constants N] in
/-- A member's string, as the field of the enum's object. -/
theorem lookup_map_str {members : List (String × String)} {k v : String} (h : members.lookup k = some v) :
    (members.map fun (p : String × String) => (p.1, (Val.str p.2 : Val N))).lookup k = some (.str v) := by
  induction members with
  | nil => simp at h
  | cons p ps ih =>
    obtain ⟨a, b⟩ := p
    by_cases hk : k = a
    · subst hk; simp [List.lookup] at h ⊢; exact h
    · have hk' : (k == a) = false := by simpa using hk
      simp only [List.lookup, hk', List.map_cons] at h ⊢
      exact ih h

omit [IR.Constants N] in
/-- The interpreter negates the value of the operand, unless the operand is
the global `Infinity`, which it reads as `negInf`. -/
theorem eval_neg (sp : Span) (arg : Expr) (ρ : Eval.Env N) (v : Val N)
    (h : Eval.eval m fuel ρ arg = some v)
    (hInf : ∀ s, arg = .ident s "Infinity" → (ρ.lookup "Infinity").isSome) :
    Eval.eval m fuel ρ (.unary sp .neg arg) = negVal v := by
  cases arg with
  | ident s name =>
    by_cases hn : name = "Infinity"
    · subst hn
      obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (hInf s rfl)
      simp only [Eval.eval, hw] at h ⊢
      obtain rfl : w = v := by simpa using h
      cases w <;> simp [negVal]
    · rw [Eval.eval]
      all_goals first
        | (intro _ hc; cases hc; exact hn rfl)
        | (rw [h]; cases v <;> simp [negVal])
  | _ =>
    rw [Eval.eval]
    all_goals first
      | (intro _ hc; cases hc)
      | (rw [h]; cases v <;> simp [negVal])

/-! ### What the IR's evaluator says, one form at a time -/

section Inversion

variable {ρ : Eval.Env N} {v : Val N}

theorem out_not {p : IR.Expr} (h : IR.Expr.eval fs fuel ρ (.not p) = some v) :
    ∃ b, IR.Expr.eval fs fuel ρ p = some (.bool b) ∧ v = .bool !b := by
  simp only [IR.Expr.eval] at h
  cases hx : IR.Expr.eval fs fuel ρ p with
  | none => simp [hx] at h
  | some w => cases w <;> simp_all

theorem out_propNot {p : IR.Expr} (h : IR.Expr.eval fs fuel ρ (.propNot p) = some v) :
    ∃ b, IR.Expr.eval fs fuel ρ p = some (.bool b) ∧ v = .bool !b := by
  simp only [IR.Expr.eval] at h
  cases hx : IR.Expr.eval fs fuel ρ p with
  | none => simp [hx] at h
  | some w => cases w <;> simp_all

theorem out_neg {a : IR.Expr} (h : IR.Expr.eval fs fuel ρ (.neg a) = some v) :
    ∃ i, IR.Expr.eval fs fuel ρ a = some (.int i) ∧ v = .int (-i) := by
  simp only [IR.Expr.eval] at h
  cases hx : IR.Expr.eval fs fuel ρ a with
  | none => simp [hx] at h
  | some w => cases w <;> simp_all

theorem out_numberNeg {a : IR.Expr} (h : IR.Expr.eval fs fuel ρ (.numberNeg a) = some v) :
    ∃ n, IR.Expr.eval fs fuel ρ a = some (.num n) ∧ v = .num (JSNumber.neg n) := by
  simp only [IR.Expr.eval, IR.Expr.evalList] at h
  cases hx : IR.Expr.eval fs fuel ρ a with
  | none => simp [hx, IR.ExprExt.apply] at h
  | some w => cases w <;> simp_all [IR.ExprExt.apply]

theorem out_ite {c a b : IR.Expr} (h : IR.Expr.eval fs fuel ρ (.ite c a b) = some v) :
    ∃ t, IR.Expr.eval fs fuel ρ c = some (.bool t) ∧
      (if t then IR.Expr.eval fs fuel ρ a else IR.Expr.eval fs fuel ρ b) = some v := by
  simp only [IR.Expr.eval] at h
  cases hx : IR.Expr.eval fs fuel ρ c with
  | none => simp [hx] at h
  | some w => cases w <;> simp_all

theorem out_numberTest {t : IR.NumberTest} {a : IR.Expr}
    (h : IR.Expr.eval fs fuel ρ (.numberTest t a) = some v) :
    ∃ n, IR.Expr.eval fs fuel ρ a = some (.num n) ∧ v = .bool (t.apply n) := by
  simp only [IR.Expr.eval, IR.Expr.evalList] at h
  cases hx : IR.Expr.eval fs fuel ρ a with
  | none => simp [hx, IR.ExprExt.apply] at h
  | some w => cases w <;> simp_all [IR.ExprExt.apply]

theorem out_numberFn {f : IR.NumberFn} {a : IR.Expr}
    (h : IR.Expr.eval fs fuel ρ (.ext (.numberFn f) [a]) = some v) :
    ∃ n, IR.Expr.eval fs fuel ρ a = some (.num n) ∧ v = .num (f.apply n) := by
  simp only [IR.Expr.eval, IR.Expr.evalList] at h
  cases hx : IR.Expr.eval fs fuel ρ a with
  | none => simp [hx, IR.ExprExt.apply] at h
  | some w => cases w <;> simp_all [IR.ExprExt.apply]

theorem out_numberFold {isMax : Bool} {args : List IR.Expr}
    (h : IR.Expr.eval fs fuel ρ (.ext (.numberFold isMax) args) = some v) :
    ∃ vs xs, IR.Expr.evalList fs fuel ρ args = some vs ∧ Eval.numbers? vs = some xs ∧
      v = .num (if isMax then JSNumber.maximum xs else JSNumber.minimum xs) := by
  simp only [IR.Expr.eval] at h
  cases hx : IR.Expr.evalList fs fuel ρ args with
  | none => simp [hx] at h
  | some vs =>
    cases hn : Eval.numbers? vs with
    | none => simp [hx, hn, IR.ExprExt.apply] at h
    | some xs =>
      simp [hx, hn, IR.ExprExt.apply] at h
      exact ⟨vs, xs, rfl, hn, h.symm⟩

theorem out_intOp {op : IR.IntOp} {a b : IR.Expr}
    (h : IR.Expr.eval fs fuel ρ (.intOp op a b) = some v) :
    ∃ x y, IR.Expr.eval fs fuel ρ a = some (.int x) ∧ IR.Expr.eval fs fuel ρ b = some (.int y) ∧
      v = .int (op.apply x y) := by
  simp only [IR.Expr.eval] at h
  cases hx : IR.Expr.eval fs fuel ρ a with
  | none => simp [hx] at h
  | some w =>
    cases hy : IR.Expr.eval fs fuel ρ b with
    | none => cases w <;> simp_all
    | some u => cases w <;> cases u <;> simp_all

theorem out_order {op : IR.Order} {a b : IR.Expr}
    (h : IR.Expr.eval fs fuel ρ (.order op a b) = some v) :
    ∃ x y, IR.Expr.eval fs fuel ρ a = some (.int x) ∧ IR.Expr.eval fs fuel ρ b = some (.int y) ∧
      v = .bool (op.apply x y) := by
  simp only [IR.Expr.eval] at h
  cases hx : IR.Expr.eval fs fuel ρ a with
  | none => simp [hx] at h
  | some w =>
    cases hy : IR.Expr.eval fs fuel ρ b with
    | none => cases w <;> simp_all
    | some u => cases w <;> cases u <;> simp_all

theorem out_division {op : IR.Division} {a b : IR.Expr}
    (h : IR.Expr.eval fs fuel ρ (.division op a b) = some v) :
    ∃ x y, IR.Expr.eval fs fuel ρ a = some (.int x) ∧ IR.Expr.eval fs fuel ρ b = some (.int y) ∧
      v = .int (op.apply x y) := by
  simp only [IR.Expr.eval] at h
  cases hx : IR.Expr.eval fs fuel ρ a with
  | none => simp [hx] at h
  | some w =>
    cases hy : IR.Expr.eval fs fuel ρ b with
    | none => cases w <;> simp_all
    | some u => cases w <;> cases u <;> simp_all

omit [IR.Constants N] in
/-- `ExprExt.apply` on an operation of the number model, without the other
operations, so that a proof need not unfold them all. -/
theorem apply_numberOp (op : IR.NumberOp) (w u : Val N) :
    IR.ExprExt.apply (.numberOp op) [w, u] =
      match w, u with
      | .num a, .num b => some (op.apply a b)
      | _, _ => none := by
  cases w <;> cases u <;> rfl

omit [IR.Constants N] in
theorem apply_numberNe (w u : Val N) :
    IR.ExprExt.apply .numberNe [w, u] =
      match w, u with
      | .num a, .num b => some (.bool !(JSNumber.eq a b))
      | _, _ => none := by
  cases w <;> cases u <;> rfl

theorem out_numberOp {op : IR.NumberOp} {a b : IR.Expr}
    (h : IR.Expr.eval fs fuel ρ (.numberOp op a b) = some v) :
    ∃ x y, IR.Expr.eval fs fuel ρ a = some (.num x) ∧ IR.Expr.eval fs fuel ρ b = some (.num y) ∧
      v = op.apply x y := by
  simp only [IR.Expr.eval, IR.Expr.evalList] at h
  cases hx : IR.Expr.eval fs fuel ρ a with
  | none => simp [hx] at h
  | some w =>
    cases hy : IR.Expr.eval fs fuel ρ b with
    | none => simp [hx, hy] at h
    | some u =>
      simp only [hx, hy, Option.bind_eq_bind, Option.bind_some, Option.pure_def] at h
      rw [apply_numberOp] at h
      cases w <;> cases u <;> simp at h
      exact ⟨_, _, rfl, rfl, h.symm⟩

omit [IR.Constants N] in
/-- `ExprExt.apply` on an order of strings, without the other operations. -/
theorem apply_stringOrder (le : Bool) (w u : Val N) :
    IR.ExprExt.apply (.stringOrder le) [w, u] =
      match w, u with
      | .str a, .str b => some (.bool (if le then a.le b else a.lt b))
      | _, _ => none := by
  cases w <;> cases u <;> rfl

theorem out_stringOrder {le : Bool} {a b : IR.Expr}
    (h : IR.Expr.eval fs fuel ρ (.ext (.stringOrder le) [a, b]) = some v) :
    ∃ x y, IR.Expr.eval fs fuel ρ a = some (.str x) ∧ IR.Expr.eval fs fuel ρ b = some (.str y) ∧
      v = .bool (if le then x.le y else x.lt y) := by
  simp only [IR.Expr.eval, IR.Expr.evalList] at h
  cases hx : IR.Expr.eval fs fuel ρ a with
  | none => simp [hx] at h
  | some w =>
    cases hy : IR.Expr.eval fs fuel ρ b with
    | none => simp [hx, hy] at h
    | some u =>
      simp only [hx, hy, Option.bind_eq_bind, Option.bind_some, Option.pure_def] at h
      rw [apply_stringOrder] at h
      cases w <;> cases u <;> simp at h
      exact ⟨_, _, rfl, rfl, h.symm⟩

theorem out_stringAppend {left right : IR.StringPart} {a b : IR.Expr}
    (h : IR.Expr.eval fs fuel ρ (.ext (.stringAppend left right) [a, b]) = some v) :
    ∃ x y sx sy, IR.Expr.eval fs fuel ρ a = some x ∧ IR.Expr.eval fs fuel ρ b = some y ∧
      left.toStr x = some sx ∧ right.toStr y = some sy ∧ v = .str (sx ++ sy) := by
  simp only [IR.Expr.eval, IR.Expr.evalList] at h
  cases hx : IR.Expr.eval fs fuel ρ a with
  | none => simp [hx, IR.ExprExt.apply] at h
  | some w =>
    cases hy : IR.Expr.eval fs fuel ρ b with
    | none => simp_all [IR.ExprExt.apply]
    | some u =>
      cases h1 : left.toStr w <;> cases h2 : right.toStr u <;> simp_all [IR.ExprExt.apply]

theorem out_numberNe {a b : IR.Expr}
    (h : IR.Expr.eval fs fuel ρ (.numberNe a b) = some v) :
    ∃ x y, IR.Expr.eval fs fuel ρ a = some (.num x) ∧ IR.Expr.eval fs fuel ρ b = some (.num y) ∧
      v = .bool !(JSNumber.eq x y) := by
  simp only [IR.Expr.eval, IR.Expr.evalList] at h
  cases hx : IR.Expr.eval fs fuel ρ a with
  | none => simp [hx] at h
  | some w =>
    cases hy : IR.Expr.eval fs fuel ρ b with
    | none => simp [hx, hy] at h
    | some u =>
      simp only [hx, hy, Option.bind_eq_bind, Option.bind_some, Option.pure_def] at h
      rw [apply_numberNe] at h
      cases w <;> cases u <;> simp at h
      exact ⟨_, _, rfl, rfl, h.symm⟩

theorem out_eq {a b : IR.Expr} (h : IR.Expr.eval fs fuel ρ (.eq a b) = some v) :
    ∃ x y t, IR.Expr.eval fs fuel ρ a = some x ∧ IR.Expr.eval fs fuel ρ b = some y ∧
      IR.eqVal x y = some t ∧ v = .bool t := by
  simp only [IR.Expr.eval] at h
  cases hx : IR.Expr.eval fs fuel ρ a with
  | none => simp [hx] at h
  | some w =>
    cases hy : IR.Expr.eval fs fuel ρ b with
    | none => simp [hx, hy] at h
    | some u =>
      cases ht : IR.eqVal w u with
      | none => simp [hx, hy, ht] at h
      | some t => simp [hx, hy, ht] at h; exact ⟨w, u, t, rfl, rfl, ht, h.symm⟩

theorem out_ne {a b : IR.Expr} (h : IR.Expr.eval fs fuel ρ (.ne a b) = some v) :
    ∃ x y t, IR.Expr.eval fs fuel ρ a = some x ∧ IR.Expr.eval fs fuel ρ b = some y ∧
      IR.eqVal x y = some t ∧ v = .bool !t := by
  simp only [IR.Expr.eval] at h
  cases hx : IR.Expr.eval fs fuel ρ a with
  | none => simp [hx] at h
  | some w =>
    cases hy : IR.Expr.eval fs fuel ρ b with
    | none => simp [hx, hy] at h
    | some u =>
      cases ht : IR.eqVal w u with
      | none => simp [hx, hy, ht] at h
      | some t => simp [hx, hy, ht] at h; exact ⟨w, u, t, rfl, rfl, ht, h.symm⟩

theorem out_and {a b : IR.Expr}
    (h : IR.Expr.eval fs fuel ρ (.and a b) = some v ∨ IR.Expr.eval fs fuel ρ (.propAnd a b) = some v) :
    ∃ x y, IR.Expr.eval fs fuel ρ a = some (.bool x) ∧ IR.Expr.eval fs fuel ρ b = some (.bool y) ∧
      v = .bool (x && y) := by
  rcases h with h | h <;>
  · simp only [IR.Expr.eval] at h
    cases hx : IR.Expr.eval fs fuel ρ a with
    | none => simp [hx] at h
    | some w =>
      cases hy : IR.Expr.eval fs fuel ρ b with
      | none => cases w <;> simp_all
      | some u => cases w <;> cases u <;> simp_all

theorem out_or {a b : IR.Expr}
    (h : IR.Expr.eval fs fuel ρ (.or a b) = some v ∨ IR.Expr.eval fs fuel ρ (.propOr a b) = some v) :
    ∃ x y, IR.Expr.eval fs fuel ρ a = some (.bool x) ∧ IR.Expr.eval fs fuel ρ b = some (.bool y) ∧
      v = .bool (x || y) := by
  rcases h with h | h <;>
  · simp only [IR.Expr.eval] at h
    cases hx : IR.Expr.eval fs fuel ρ a with
    | none => simp [hx] at h
    | some w =>
      cases hy : IR.Expr.eval fs fuel ρ b with
      | none => cases w <;> simp_all
      | some u => cases w <;> cases u <;> simp_all

/-- Whether a value is `null`. -/
def isNullVal : Val N → Bool
  | .null => true
  | _ => false

theorem out_isNone {a : IR.Expr} (h : IR.Expr.eval fs fuel ρ (.isNone a) = some v) :
    ∃ w, IR.Expr.eval fs fuel ρ a = some w ∧ w ≠ .undefined ∧ v = .bool (isNullVal w) := by
  simp only [IR.Expr.eval] at h
  cases hx : IR.Expr.eval fs fuel ρ a with
  | none => simp [hx] at h
  | some w => cases w <;> simp_all [isNullVal]

theorem out_isSome {a : IR.Expr} (h : IR.Expr.eval fs fuel ρ (.isSome a) = some v) :
    ∃ w, IR.Expr.eval fs fuel ρ a = some w ∧ w ≠ .undefined ∧ v = .bool !(isNullVal w) := by
  simp only [IR.Expr.eval] at h
  cases hx : IR.Expr.eval fs fuel ρ a with
  | none => simp [hx] at h
  | some w => cases w <;> simp_all [isNullVal]

theorem out_coalesce {a b : IR.Expr} {nullable : Bool}
    (h : IR.Expr.eval fs fuel ρ (.coalesce a b nullable) = some v) :
    ∃ w, IR.Expr.eval fs fuel ρ a = some w ∧
      (((w = .null ∨ w = .undefined) ∧ IR.Expr.eval fs fuel ρ b = some v) ∨
        (isNullVal w = false ∧ w ≠ .undefined ∧ v = w)) := by
  simp only [IR.Expr.eval] at h
  cases hx : IR.Expr.eval fs fuel ρ a with
  | none => simp [hx] at h
  | some w =>
    refine ⟨w, rfl, ?_⟩
    cases w <;> simp [hx] at h <;> first | (subst h; simp [isNullVal]) | simp [isNullVal, h]

omit [IR.Constants N] in
/-- `ExprExt.apply` on an operation of `JSBigInt` on two bigints, without the
other operations. -/
theorem apply_bigintOp (op : IR.BigintOp) (w u : Val N) :
    IR.ExprExt.apply (.bigintOp op) [w, u] =
      match w, u with
      | .int a, .int b => some (.int (op.apply a b))
      | _, _ => none := by
  cases w <;> cases u <;> rfl

theorem out_bigintOp {op : IR.BigintOp} {a b : IR.Expr}
    (h : IR.Expr.eval fs fuel ρ (.ext (.bigintOp op) [a, b]) = some v) :
    ∃ x y, IR.Expr.eval fs fuel ρ a = some (.int x) ∧ IR.Expr.eval fs fuel ρ b = some (.int y) ∧
      v = .int (op.apply x y) := by
  simp only [IR.Expr.eval, IR.Expr.evalList] at h
  cases hx : IR.Expr.eval fs fuel ρ a with
  | none => simp [hx] at h
  | some w =>
    cases hy : IR.Expr.eval fs fuel ρ b with
    | none => simp [hx, hy] at h
    | some u =>
      simp only [hx, hy, Option.bind_eq_bind, Option.bind_some, Option.pure_def] at h
      rw [apply_bigintOp] at h
      cases w <;> cases u <;> simp at h
      exact ⟨_, _, rfl, rfl, h.symm⟩

theorem out_bigintNot {a : IR.Expr} (h : IR.Expr.eval fs fuel ρ (.ext .bigintNot [a]) = some v) :
    ∃ i, IR.Expr.eval fs fuel ρ a = some (.int i) ∧ v = .int (JSBigInt.bitNot i) := by
  simp only [IR.Expr.eval, IR.Expr.evalList] at h
  cases hx : IR.Expr.eval fs fuel ρ a with
  | none => simp [hx, IR.ExprExt.apply] at h
  | some w => cases w <;> simp_all [IR.ExprExt.apply]

theorem out_bigintPow {k : Nat} {a : IR.Expr}
    (h : IR.Expr.eval fs fuel ρ (.ext (.bigintPow k) [a]) = some v) :
    ∃ i, IR.Expr.eval fs fuel ρ a = some (.int i) ∧ v = .int (i ^ k) := by
  simp only [IR.Expr.eval, IR.Expr.evalList] at h
  cases hx : IR.Expr.eval fs fuel ρ a with
  | none => simp [hx, IR.ExprExt.apply] at h
  | some w => cases w <;> simp_all [IR.ExprExt.apply]

/-- The output's `a ^ (Int.toNat b)` gives a value only on two bigints. -/
theorem out_bigintPowInt {a b : IR.Expr}
    (h : IR.Expr.eval fs fuel ρ (.ext .bigintPowInt [a, b]) = some v) :
    ∃ x y, IR.Expr.eval fs fuel ρ a = some (.int x) ∧ IR.Expr.eval fs fuel ρ b = some (.int y) ∧
      v = .int (x ^ y.toNat) := by
  simp only [IR.Expr.eval, IR.Expr.evalList] at h
  cases hx : IR.Expr.eval fs fuel ρ a with
  | none => simp [hx] at h
  | some wa =>
    cases hy : IR.Expr.eval fs fuel ρ b with
    | none => simp [hx, hy] at h
    | some wb =>
      cases wa <;> cases wb <;> simp_all [IR.ExprExt.apply]

end Inversion

/-- The output fields `outs` mean what the properties `ps` mean. -/
def SimFields (env : Translate.Env) (ps : List Property) (outs : List (String × IR.Expr)) : Prop :=
  ∀ (ρs ρo : Eval.Env N) fvs, Agree ρs ρo → Scoped m env ρs →
    IR.Expr.evalFields fs fuel ρo outs = some fvs → Eval.evalProps m fuel ρs ps = some fvs

/-- The output field `(key, o)` means what the property `p` means: the
interpreter gives `(key, w)` for `p` when `o` has the value `w`. -/
def PropSim (env : Translate.Env) (p : Property) (key : String) (o : IR.Expr) : Prop :=
  ∀ (ρs ρo : Eval.Env N) w, Agree ρs ρo → Scoped m env ρs → IR.Expr.eval fs fuel ρo o = some w →
    ∀ rest, Eval.evalProps m fuel ρs (p :: rest) = (Eval.evalProps m fuel ρs rest).map ((key, w) :: ·)

/-- A fold that appends one field for each property, where each field means
what its property means, gives fields that mean what the properties mean. -/
theorem fold_sim {env : Translate.Env} {α : Type}
    {g : α × List (String × IR.Expr) → Property → TM (α × List (String × IR.Expr))}
    (hstep : ∀ a acc p ctx r ctx', g (a, acc) p ctx = .ok r ctx' →
      ∃ key o, r.2 = acc ++ [(key, o)] ∧ PropSim (N := N) m fs fuel env p key o) :
    ∀ (ps : List Property) (a : α) acc ctx r ctx', ps.foldlM g (a, acc) ctx = .ok r ctx' →
      ∃ new, r.2 = acc ++ new ∧ SimFields (N := N) m fs fuel env ps new := by
  intro ps
  induction ps with
  | nil =>
    intro a acc ctx r ctx' h
    simp [List.foldlM_nil] at h
    obtain ⟨rfl, -⟩ := h
    refine ⟨[], by simp, ?_⟩
    intro ρs ρo fvs _ _ hv
    simp [IR.Expr.evalFields] at hv
    subst hv; simp [Eval.evalProps]
  | cons p ps ih =>
    intro a acc ctx r ctx' h
    simp [List.foldlM_cons] at h
    obtain ⟨a₁, acc₁, s₁, h₁, h⟩ := h
    obtain ⟨key, o, hr₁, hp⟩ := hstep _ _ _ _ _ _ h₁
    simp only at hr₁
    subst hr₁
    obtain ⟨new, hnew, hsim⟩ := ih a₁ _ _ _ _ h
    refine ⟨(key, o) :: new, by simp [hnew], ?_⟩
    intro ρs ρo fvs ha hs hv
    simp only [IR.Expr.evalFields] at hv
    cases hx : IR.Expr.eval fs fuel ρo o with
    | none => simp [hx] at hv
    | some w =>
      cases hxs : IR.Expr.evalFields fs fuel ρo new with
      | none => simp [hx, hxs] at hv
      | some ws =>
        simp [hx, hxs] at hv
        subst hv
        rw [hp ρs ρo w ha hs hx ps, hsim ρs ρo ws ha hs hxs]
        rfl

theorem eval_value (c : Code) (ρ : Eval.Env N) :
    IR.Expr.eval fs fuel ρ c.value = IR.Expr.eval fs fuel ρ c.code := by
  unfold Code.value
  split <;> simp [IR.Expr.eval]

/-- An optional projection's conditional receiver has the same value with its
type annotation, because the IR evaluator ignores ascriptions. -/
theorem nullableConditionalReceiver_eval (e : Expr) (code : IR.Expr) (type : Ty)
    (ρ : Eval.Env N) :
    IR.Expr.eval fs fuel ρ (nullableConditionalReceiver e code type) =
      IR.Expr.eval fs fuel ρ code := by
  cases type with
  | optional inner =>
    cases inner with
    | nullable _ =>
      cases hcode : IR.Expr.eval fs fuel ρ code <;>
        simp [nullableConditionalReceiver, IR.Expr.eval, IR.Expr.evalList, IR.ExprExt.apply, hcode]
    | _ =>
      cases hstrip : e.stripParens <;>
        simp [nullableConditionalReceiver, Ty.isNullable, hstrip]
  | nullable _ =>
    cases hstrip : e.stripParens <;>
      simp [nullableConditionalReceiver, Ty.isNullable, hstrip] <;>
        first | rfl | simp only [IR.Expr.eval]
  | _ =>
    cases hstrip : e.stripParens <;>
      simp [nullableConditionalReceiver, Ty.isNullable, hstrip] <;>
        first | rfl | simp only [IR.Expr.eval]

omit [IR.Constants N] in
/-- An element that is not a spread holds its own value in an array literal. -/
theorem evalElems_cons {ρ : Eval.Env N} {e : Expr} {es : List Expr} (he : e.spreadArg? = none) :
    Eval.evalElems m fuel ρ (e :: es) =
      (do return (← Eval.eval m fuel ρ e) :: (← Eval.evalElems m fuel ρ es)) := by
  cases e <;> simp_all [Expr.spreadArg?, Eval.evalElems]

omit [IR.Constants N] in
/-- A spread is not a value on its own. -/
theorem eval_spreadElem {ρ : Eval.Env N} {sp : Span} {e : Expr} :
    Eval.eval m fuel ρ (.spread sp e) = none := by
  rw [Eval.eval] <;> simp

omit [IR.Constants N] in
/-- When each element of an array literal has a value, none is a spread, and
the literal holds those values. -/
theorem evalElems_of_evalList {ρ : Eval.Env N} :
    ∀ {es : List Expr} {vs : List (Val N)}, Eval.evalList m fuel ρ es = some vs →
      Eval.evalElems m fuel ρ es = some vs
  | [], vs, h => by simpa [Eval.evalList, Eval.evalElems] using h
  | e :: es, vs, h => by
    simp only [Eval.evalList] at h
    cases hx : Eval.eval m fuel ρ e with
    | none => simp [hx] at h
    | some x =>
      cases hxs : Eval.evalList m fuel ρ es with
      | none => simp [hx, hxs] at h
      | some xs =>
        simp only [hx, hxs, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
          Option.some.injEq] at h
        subst h
        cases hs : e.spreadArg? with
        | some p =>
          obtain ⟨sp, a⟩ := p
          cases e <;> simp [Expr.spreadArg?] at hs
          obtain ⟨rfl, rfl⟩ := hs
          rw [eval_spreadElem] at hx
          cases hx
        | none =>
          rw [evalElems_cons m fuel hs, hx, evalElems_of_evalList hxs]
          rfl

/-- When each element's translation means what the element means, the list of
their values means what the list of elements means. -/
theorem mapM_sim {env : Translate.Env} {f : Expr → TM Code}
    (hf : ∀ e ctx c ctx', f e ctx = .ok c ctx' → Sim (N := N) m fs fuel env e c.code) :
    ∀ (es : List Expr) (ctx : Ctx) (codes : List Code) (ctx' : Ctx),
      es.mapM f ctx = .ok codes ctx' → SimList (N := N) m fs fuel env es (codes.map (·.value)) := by
  intro es
  induction es with
  | nil =>
    intro ctx codes ctx' h
    simp [List.mapM_nil] at h
    obtain ⟨rfl, -⟩ := h
    intro ρs ρo vs _ _ hv
    simp [IR.Expr.evalList] at hv
    subst hv; simp [Eval.evalList]
  | cons e es ih =>
    intro ctx codes ctx' h
    simp [List.mapM_cons] at h
    obtain ⟨c, s₁, hc, cs, hcs, rfl⟩ := h
    intro ρs ρo vs ha hs hv
    simp only [List.map_cons, IR.Expr.evalList] at hv
    cases hx : IR.Expr.eval fs fuel ρo c.value with
    | none => simp [hx] at hv
    | some x =>
      cases hxs : IR.Expr.evalList fs fuel ρo (cs.map (·.value)) with
      | none => simp [hx, hxs] at hv
      | some xs =>
        simp [hx, hxs] at hv
        subst hv
        rw [eval_value] at hx
        have h1 := hf _ _ _ _ hc ρs ρo x ha hs hx
        have h2 := ih _ _ _ hcs ρs ρo xs ha hs hxs
        simp [Eval.evalList, h1, h2]

/-- When each argument's translation means what the argument means, the list
of their codes means what the list of arguments means. -/
theorem zip_sim {env : Translate.Env} {g : Expr × Ty → TM IR.Expr}
    (hg : ∀ x t ctx o ctx', g (x, t) ctx = .ok o ctx' → Sim (N := N) m fs fuel env x o) :
    ∀ (args : List Expr) (ps : List Ty) (ctx : Ctx) (vals : List IR.Expr) (ctx' : Ctx),
      args.length ≤ ps.length → (args.zip ps).mapM g ctx = .ok vals ctx' →
      SimList (N := N) m fs fuel env args vals := by
  intro args
  induction args with
  | nil =>
    intro ps ctx vals ctx' _ h
    simp [List.mapM_nil] at h
    obtain ⟨rfl, -⟩ := h
    intro ρs ρo vs _ _ hv
    simp [IR.Expr.evalList] at hv
    subst hv; simp [Eval.evalList]
  | cons x xs ih =>
    intro ps ctx vals ctx' hlen h
    cases ps with
    | nil => simp at hlen
    | cons t ts =>
      simp [List.mapM_cons] at h
      obtain ⟨o, s₁, ho, os, hos, rfl⟩ := h
      intro ρs ρo vs ha hs hv
      simp only [IR.Expr.evalList] at hv
      cases hx : IR.Expr.eval fs fuel ρo o with
      | none => simp [hx] at hv
      | some w =>
        cases hxs : IR.Expr.evalList fs fuel ρo os with
        | none => simp [hx, hxs] at hv
        | some ws =>
          simp [hx, hxs] at hv
          subst hv
          have h1 := hg _ _ _ _ _ ho ρs ρo w ha hs hx
          have h2 := ih ts _ _ _ (by simpa using hlen) hos ρs ρo ws ha hs hxs
          simp [Eval.evalList, h1, h2]

/-- The output's list of codes, then `none` for each optional parameter that
a call leaves out, evaluates to the values of the codes, then `undefined` for
each. -/
theorem evalList_append_undefined (ρ : Eval.Env N) (missing : List IR.Expr)
    (hm : ∀ e ∈ missing, IR.Expr.eval fs fuel ρ e = some .undefined) :
    ∀ vals : List IR.Expr, IR.Expr.evalList fs fuel ρ (vals ++ missing) =
      (IR.Expr.evalList fs fuel ρ vals).map (· ++ List.replicate missing.length .undefined)
  | [] => by
    have allUndefined (missing : List IR.Expr)
        (hm : ∀ e ∈ missing, IR.Expr.eval fs fuel ρ e = some .undefined) :
        IR.Expr.evalList fs fuel ρ missing = some (List.replicate missing.length .undefined) := by
      induction missing with
      | nil => simp [IR.Expr.evalList]
      | cons e es ih =>
        have he := hm e (by simp)
        have htail : ∀ x ∈ es, IR.Expr.eval fs fuel ρ x = some .undefined := by
          intro x hx
          exact hm x (by simp [hx])
        simp [IR.Expr.evalList, he, ih htail, List.replicate_succ]
    simp [IR.Expr.evalList, allUndefined missing hm]
  | v :: vals => by
    cases hv : IR.Expr.eval fs fuel ρ v <;>
      cases hvs : IR.Expr.evalList fs fuel ρ vals <;>
      simp [IR.Expr.evalList, hv, hvs, evalList_append_undefined ρ missing hm vals]

omit [IR.Constants N] in
/-- A call that gives a value when it passes `undefined` for its last
parameters gives the same value when it leaves them out. -/
theorem callS_append_undefined {p : Eval.Program} {fuel : Nat} {key : DeclRef} {vs : List (Val N)} {k : Nat}
    {v : Except (Val N) (Val N)} (h : callS p fuel key (vs ++ List.replicate k .undefined) = some v) :
    callS p fuel key vs = some v := by
  cases fuel with
  | zero => simp [callS] at h
  | succ fuel =>
    simp only [callS] at h ⊢
    cases hl : (Eval.functionsOf p).lookup key with
    | none => simp [hl] at h
    | some pb =>
      obtain ⟨params, body⟩ := pb
      cases hb : Eval.bindArgs params (vs ++ List.replicate k .undefined) with
      | none => simp [hl, hb] at h
      | some env =>
        simp only [hl, hb, Option.bind_eq_bind, Option.bind_some] at h
        simp only [Eval.bindArgs_append_undefined hb, Option.bind_eq_bind, Option.bind_some]
        exact h

/-- `zip_sim` for translations that give a `Code`, whose value the output
uses. -/
theorem zip_sim_value {env : Translate.Env} {g : Expr × Ty → TM Code}
    (hg : ∀ x t ctx o ctx', g (x, t) ctx = .ok o ctx' → Sim (N := N) m fs fuel env x o.value) :
    ∀ (args : List Expr) (ps : List Ty) (ctx : Ctx) (codes : List Code) (ctx' : Ctx),
      args.length ≤ ps.length → (args.zip ps).mapM g ctx = .ok codes ctx' →
      SimList (N := N) m fs fuel env args (codes.map Code.value) := by
  intro args
  induction args with
  | nil =>
    intro ps ctx codes ctx' _ h
    simp [List.mapM_nil] at h
    obtain ⟨rfl, -⟩ := h
    intro ρs ρo vs _ _ hv
    simp [IR.Expr.evalList] at hv
    subst hv; simp [Eval.evalList]
  | cons x xs ih =>
    intro ps ctx codes ctx' hlen h
    cases ps with
    | nil => simp at hlen
    | cons t ts =>
      simp [List.mapM_cons] at h
      obtain ⟨o, s₁, ho, os, hos, rfl⟩ := h
      intro ρs ρo vs ha hs hv
      simp only [List.map_cons, IR.Expr.evalList] at hv
      cases hx : IR.Expr.eval fs fuel ρo o.value with
      | none => simp [hx] at hv
      | some w =>
        cases hxs : IR.Expr.evalList fs fuel ρo (os.map Code.value) with
        | none => simp [hx, hxs] at hv
        | some ws =>
          simp [hx, hxs] at hv
          subst hv
          have h1 := hg _ _ _ _ _ ho ρs ρo w ha hs hx
          have h2 := ih ts _ _ _ (by simpa using hlen) hos ρs ρo ws ha hs hxs
          simp [Eval.evalList, h1, h2]

omit [JSNumber N] [IR.Constants N] in
/-- A result that `Except.toOption` takes a value from is that value. -/
@[simp] theorem bind_toOption {o : Option (Except (Val N) (Val N))} {v : Val N} :
    o.bind Except.toOption = some v ↔ o = some (.ok v) := by
  cases o with
  | none => simp
  | some r => cases r <;> simp [Except.toOption]

omit [IR.Constants N] in
theorem evalCall_eq (name : String) (args : List Expr) (ρ : Eval.Env N) (hn : name ≠ "Number")
    (hb : name ≠ "BigInt") (hl : ρ.lookup name = none) :
    Eval.evalCall m fuel ρ name args =
      (Eval.evalList m fuel ρ args).bind fun vs => (Eval.resolve m name).bind fun key =>
        callS m.program fuel key vs := by
  have hn' : (name == "Number") = false := by simpa using hn
  have hb' : (name == "BigInt") = false := by simpa using hb
  rw [Eval.evalCall]
  cases Eval.evalList m fuel ρ args <;> cases fuel <;> cases Eval.resolve m name <;>
    simp only [hn', hb', hl, Bool.false_and, Bool.false_eq_true, ↓reduceIte] <;> rfl

omit [IR.Constants N] in
theorem eval_call (sp sp' : Span) (name : String) (args : List Expr) (ρ : Eval.Env N)
    (hn : name ≠ "Number") (hb : name ≠ "BigInt") (hl : ρ.lookup name = none) :
    Eval.eval m fuel ρ (.call sp (.ident sp' name) args) =
      ((Eval.evalList m fuel ρ args).bind fun vs => (Eval.resolve m name).bind fun key =>
        callS m.program fuel key vs).bind Except.toOption := by
  rw [Eval.eval, ← evalCall_eq _ _ _ _ _ hn hb hl]; rfl

omit [IR.Constants N] in
/-- Where bigint `**` gives a value, the exponent is not negative, so
`powTop` gives the same value. -/
theorem powTop_of_binary {a b w : Val N} (h : Eval.binary .exp a b = some w) :
    Eval.powTop a b = some (.ok w) := by
  unfold Eval.powTop
  split
  · rename_i x y
    simp only [Eval.binary] at h
    split at h
    · simp at h
    · rename_i hy
      simp only [hy, ↓reduceIte]
      simp only [Option.some.injEq] at h
      rw [h]
  · rw [h]; rfl

omit [IR.Constants N] in
/-- An expression that gives a value gives it at the top of a declaration or
a `return` too. -/
theorem evalTop_ok {e : Expr} {ρ : Eval.Env N} {w : Val N} (h : Eval.eval m fuel ρ e = some w) :
    Eval.evalTop m fuel ρ e = some (.ok w) := by
  rw [Eval.evalTop.eq_def]
  split
  · rw [Eval.eval] at h
    simpa only [Option.bind_eq_bind, bind_toOption] using h
  · rename_i l r
    replace h : (do Eval.binary .exp (← Eval.eval m fuel ρ l) (← Eval.eval m fuel ρ r)) = some w := by
      rw [Eval.eval] at h
      · exact h
      all_goals first | (intro _ hc; cases hc) | (intro hc; cases hc)
    cases hl : Eval.eval m fuel ρ l with
    | none => simp [hl] at h
    | some a =>
      cases hr : Eval.eval m fuel ρ r with
      | none => simp [hl, hr] at h
      | some b =>
        simp only [hl, hr, Option.bind_eq_bind, Option.bind_some] at h ⊢
        exact powTop_of_binary h
  all_goals simp [h]

omit [IR.Constants N] in
/-- The implicit return of a concise arrow uses the statement evaluator. -/
theorem callbackReturn_ok {body : Expr} {ρ : Eval.Env N} {v : Val N}
    (h : Eval.eval m fuel ρ body = some v) :
    Eval.execStmt m fuel ρ (Eval.callbackReturn body) = some (.ret (.ok v)) := by
  have ht := evalTop_ok m fuel h
  simp [Eval.callbackReturn, Eval.execStmt, Eval.exec, Stmt.constAssignedIn_nil, ht]

omit [IR.Constants N] in
theorem evalCallback_of_eval {ρ : Eval.Env N} {params : List (Nat × Param)}
    {body : Expr} {args : List (Val N)} {v : Val N}
    (h : (do let bindings ← Eval.bindCallbackArgs params args
             Eval.eval m fuel (bindings ++ ρ) body) = some v) :
    Eval.evalCallback m fuel ρ params body args = some v := by
  cases hb : Eval.bindCallbackArgs params args with
  | none => simp [hb] at h
  | some bindings =>
    simp only [hb, Option.bind_eq_bind, Option.bind_some] at h
    simp [Eval.evalCallback, Eval.applyCallback, Eval.applyCallbackBody, hb,
      callbackReturn_ok m fuel h]

omit [IR.Constants N] in
/-- Bigint `**` at the top of a declaration or a `return` gives what
`powTop` gives on the values of its operands. -/
theorem evalTop_pow (sp : Span) (l r : Expr) (ρ : Eval.Env N) :
    Eval.evalTop m fuel ρ (.binary sp .exp l r) =
      (do Eval.powTop (← Eval.eval m fuel ρ l) (← Eval.eval m fuel ρ r)) := by
  rw [Eval.evalTop]

omit [IR.Constants N] in
/-- A call at the top of a declaration or a `return` gives what the call
returns or throws. -/
theorem evalTop_call (cs sp : Span) (name : String) (args : List Expr) (ρ : Eval.Env N) :
    Eval.evalTop m fuel ρ (.call cs (.ident sp name) args) = Eval.evalCall m fuel ρ name args := by
  rw [Eval.evalTop]

/-- `pure e`, which a function that can throw returns, has the value of `e`. -/
theorem eval_pureIf {p : Prop} [Decidable p] (e : IR.Expr) (ρ : Eval.Env N) :
    IR.Expr.eval fs fuel ρ (if p then IR.Expr.pure e else e) = IR.Expr.eval fs fuel ρ e := by
  split
  · simp only [IR.Expr.eval, IR.Expr.evalList]
    cases IR.Expr.eval fs fuel ρ e <;> rfl
  · rfl

omit [IR.Constants N] in
theorem eval_call_toOption (sp sp' : Span) (name : String) (args : List Expr) (ρ : Eval.Env N) :
    Eval.eval m fuel ρ (.call sp (.ident sp' name) args) =
      (Eval.evalCall m fuel ρ name args).bind Except.toOption := by
  rw [Eval.eval]; rfl

theorem out_call_toOption (key : DeclRef) (args : List IR.Expr) (ρ : Eval.Env N) :
    IR.Expr.eval fs fuel ρ (.call key args) = (IR.Expr.evalCall fs fuel ρ key args).bind Except.toOption := by
  rw [IR.Expr.eval]; rfl

theorem out_evalCall (key : DeclRef) (args : List IR.Expr) (ρ : Eval.Env N) :
    IR.Expr.evalCall fs fuel ρ key args = (IR.Expr.evalList fs fuel ρ args).bind (callO fs fuel key) := by
  rw [IR.Expr.evalCall]
  cases IR.Expr.evalList fs fuel ρ args <;> cases fuel <;> rfl

theorem out_call (key : DeclRef) (args : List IR.Expr) (ρ : Eval.Env N) :
    IR.Expr.eval fs fuel ρ (.call key args) =
      ((IR.Expr.evalList fs fuel ρ args).bind (callO fs fuel key)).bind Except.toOption := by
  rw [IR.Expr.eval, ← out_evalCall]; rfl

/-- An operator that evaluates both operands: not `&&`, `||` or `??`. -/
def _root_.tolean.TypeScript.Syntax.BinOp.strict : BinOp → Bool
  | .and | .or | .coalesce | .instanceof => false
  | _ => true

omit [IR.Constants N] in
theorem eval_binary (sp : Span) (op : BinOp) (l r : Expr) (ρ : Eval.Env N) (hop : op.strict = true) :
    Eval.eval m fuel ρ (.binary sp op l r) =
      (do Eval.binary op (← Eval.eval m fuel ρ l) (← Eval.eval m fuel ρ r)) := by
  cases op <;> simp [BinOp.strict] at hop <;> rw [Eval.eval] <;>
    first | rfl | (intro _ hc; cases hc) | (intro hc; cases hc)

/-- An operator that tests a value against `null` evaluates both operands. -/
theorem nullOp_strict {op : BinOp} {b : Bool} (h : nullOp? op = some b) : op.strict = true := by
  cases op <;> simp [nullOp?] at h <;> rfl

omit [IR.Constants N] in
/-- With `null` on one side, an operator that `nullOp?` names gives whether
the other value is `null`, or the negation. -/
theorem nullOp_binary {op : BinOp} {b : Bool} (h : nullOp? op = some b) (w : Val N) (hw : w ≠ .undefined) :
    Eval.binary op w .null = some (.bool (if b then isNullVal w else !isNullVal w)) ∧
      Eval.binary op .null w = some (.bool (if b then isNullVal w else !isNullVal w)) := by
  cases op <;> simp [nullOp?] at h <;> subst h <;> cases w <;>
    simp_all +decide [Eval.binary, Eval.strictEq, Eval.looseEq, isNullVal]

omit [JSNumber N] in
theorem isUndefinedName_eq {e : Expr} (h : e.isUndefinedName = true) : ∃ s, e = .ident s "undefined" := by
  unfold Expr.isUndefinedName at h
  split at h
  · exact ⟨_, rfl⟩
  · simp at h

omit [IR.Constants N] in
/-- Neither a local nor a module constant hides the global `undefined`. -/
theorem eval_undefined {ρ : Eval.Env N} (s : Span)
    (h : ρ.lookup "undefined" = none ∧ Eval.resolveConstant m "undefined" = none) :
    Eval.eval m fuel ρ (.ident s "undefined") = some .undefined := by
  simp [Eval.eval, h.1, h.2]

omit [IR.Constants N] in
/-- `===` with `undefined` tells whether the value is `undefined`. -/
theorem strictEq_undefined (w : Val N) :
    Eval.strictEq w .undefined = some (w matches .undefined) ∧
      Eval.strictEq .undefined w = some (w matches .undefined) := by
  cases w <;> simp [Eval.strictEq]

theorem isNull_eq_true {e : Expr} (h : e.isNull = true) : ∃ s, e = .null s := by
  cases e <;> simp [Expr.isNull] at h ⊢

omit [IR.Constants N] in
theorem eval_stripParens (e : Expr) (ρ : Eval.Env N) :
    Eval.eval m fuel ρ e.stripParens = Eval.eval m fuel ρ e := by
  induction e using Expr.stripParens.induct with
  | case1 sp inner ih => simp only [Expr.stripParens, ih]; simp only [Eval.eval]
  | case2 e he => cases e <;> simp_all [Expr.stripParens]

omit [JSNumber N] [IR.Constants N] in
/-- A read of one more property at the end of a path. -/
theorem getPath_append (f : String) : ∀ (fields : List (String × Val N)) (fs : List String), fs ≠ [] →
    Eval.getPath fields (fs ++ [f]) =
      (Eval.getPath fields fs).bind fun v => match v with
        | .obj inner => Eval.getProp inner f
        | _ => none
  | _, [], h => absurd rfl h
  | fields, [g], _ => by
    simp only [List.cons_append, List.nil_append, Eval.getPath]
    cases Eval.getProp fields g with
    | none => simp
    | some w => cases w <;> simp
  | fields, g :: h :: t, _ => by
    simp only [List.cons_append, Eval.getPath]
    cases Eval.getProp fields g with
    | none => simp
    | some w =>
      cases w with
      | obj inner =>
        have := getPath_append f inner (h :: t) (by simp)
        simp only [List.cons_append] at this
        simp [this]
      | _ => simp

omit [IR.Constants N] in
/-- An optional chain that reads `path` from `base`: a `?.` that meets `null`
or `undefined` skips the rest, and otherwise the chain reads the path. -/
theorem evalChain_optChain {ρ : Eval.Env N} : ∀ {e base : Expr} {path : List String},
    e.optChain? = some (base, path) → ∀ {v : Val N}, Eval.eval m fuel ρ base = some v →
    Eval.evalChain m fuel ρ e = (match v with
      | .null | .undefined => some none
      | .obj fields => (Eval.getPath fields path).map some
      | _ => none)
  | .optMember sp obj f, base, path, h, v, hb => by
    simp only [Expr.optChain?, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [Eval.evalChain]
    cases v <;> simp [hb, Eval.getPath]
  | .member sp o f, base, path, h, v, hb => by
    simp only [Expr.optChain?, Option.map_eq_some_iff] at h
    obtain ⟨⟨b, fs⟩, ho, heq⟩ := h
    simp only [Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl⟩ := heq
    have hne : fs ≠ [] := by
      intro hfs; subst hfs
      cases o <;> simp [Expr.optChain?] at ho
    have ih := evalChain_optChain (e := o) ho hb
    rw [Eval.evalChain, ih]
    cases v with
    | obj fields =>
      simp only [getPath_append f fields fs hne]
      cases Eval.getPath fields fs with
      | none => simp
      | some w => cases w <;> simp
    | _ => simp
  | .ident .., _, _, h, _, _ | .number .., _, _, h, _, _ | .bigint .., _, _, h, _, _
  | .string .., _, _, h, _, _ | .bool .., _, _, h, _, _ | .null _, _, _, h, _, _ | .array .., _, _, h, _, _
  | .object .., _, _, h, _, _ | .paren .., _, _, h, _, _ | .index .., _, _, h, _, _ | .call .., _, _, h, _, _
  | .unary .., _, _, h, _, _ | .prefix .., _, _, h, _, _ | .postfix .., _, _, h, _, _
  | .binary .., _, _, h, _, _ | .cond .., _, _, h, _, _ | .assign .., _, _, h, _, _
  | .arrow .., _, _, h, _, _ => by simp [Expr.optChain?] at h

omit [IR.Constants N] in
/-- A property read after an optional chain reads the chain's path, or gives
`undefined` where the `?.` meets `null` or `undefined`. -/
theorem eval_member_chain {ρ : Eval.Env N} {sp : Span} {obj base : Expr} {name : String} {path : List String}
    (hsp : obj.optSpine = true) (h : (Expr.member sp obj name).optChain? = some (base, path)) {v : Val N}
    (hb : Eval.eval m fuel ρ base = some v) :
    Eval.eval m fuel ρ (.member sp obj name) = (match v with
      | .null | .undefined => some .undefined
      | .obj fields => Eval.getPath fields path
      | _ => none) := by
  simp only [Expr.optChain?, Option.map_eq_some_iff] at h
  obtain ⟨⟨b, fs⟩, ho, heq⟩ := h
  simp only [Prod.mk.injEq] at heq
  obtain ⟨rfl, rfl⟩ := heq
  have hne : fs ≠ [] := by
    intro hfs; subst hfs
    cases obj <;> simp [Expr.optChain?] at ho
  rw [Eval.eval, if_pos hsp, evalChain_optChain m fuel ho hb]
  cases v with
  | obj fields =>
    simp only [getPath_append name fields fs hne]
    cases Eval.getPath fields fs with
    | none => simp
    | some w => cases w <;> simp
  | _ => simp

/-- Narrowing changes a type, not the names in scope. -/
theorem narrow_has (env : Translate.Env) (n : String) (t : Ty) (x : String) :
    (env.narrow n t).has x = env.has x := by
  simp only [Env.has, Env.lookup, Env.narrow, List.find?_map, Option.isSome_map]
  congr 2
  funext l
  simp only [Function.comp_apply]
  split <;> rfl

/-- The state tested by a null comparison. -/
def nullTestVal : IR.MatchNullKind → Val N → Bool
  | .nullish, .null | .nullish, .undefined => true
  | .nullish, _ => false
  | .strictUndefined, .undefined | .optional, .undefined => true
  | .strictUndefined, _ | .optional, _ => false
  | _, .null => true
  | _, _ => false

omit [IR.Constants N] in
/-- Comparing a value with `null` in either operand order tests the selected
null mode. Restrict the operator before splitting the value. -/
theorem nullTestVal_binary {op : BinOp} {isEq : Bool} {kind : IR.MatchNullKind}
    (w : Val N) (hop : nullOp? op = some isEq)
    (hclass : kind = .nullable ∨
      (kind = .nullish ∧ (op == BinOp.looseEq || op == BinOp.looseNe) = true) ∨
      (kind = .strictNull ∧ (op == BinOp.looseEq || op == BinOp.looseNe) = false))
    (hvalid : kind = .nullable → w ≠ .undefined) :
    Eval.binary op w .null =
        some (.bool (if isEq then nullTestVal kind w else !nullTestVal kind w)) ∧
      Eval.binary op .null w =
        some (.bool (if isEq then nullTestVal kind w else !nullTestVal kind w)) := by
  cases op <;> simp only [nullOp?, Option.some.injEq] at hop <;> try contradiction
  all_goals cases hop
  all_goals rcases hclass with hk | ⟨hk, hl⟩ | ⟨hk, hl⟩
  all_goals subst kind
  all_goals cases w <;> simp_all +decide [Eval.binary, Eval.strictEq, Eval.looseEq, nullTestVal]

/- A test that `nullTestOf` finds gives whether the local matches the mode. -/
theorem nullTestOf_eval {env : Translate.Env} {l : Expr} {name : String} {isNullTest : Bool}
    {value : Ty} {kind : IR.MatchNullKind}
    (h : nullTestOf env l = some (name, isNullTest, value, kind)) {ρ : Eval.Env N}
    (hs : Scoped m env ρ) :
    ∃ w, ρ.lookup name = some w ∧
      ((kind = .nullable → w ≠ .undefined) →
        Eval.eval m fuel ρ l = some (.bool (if isNullTest then nullTestVal kind w else !nullTestVal kind w))) := by
  unfold nullTestOf at h
  rw [← eval_stripParens]
  generalize l.stripParens = e at h ⊢
  cases e with
  | binary sp op a b =>
    simp only at h
    cases hop : nullOp? op with
    | none => simp [hop] at h
    | some isEq =>
      simp only [hop] at h
      rw [eval_binary m fuel sp op a b ρ (nullOp_strict hop)]
      split at h
      · rename_i s0 n0 hother
        have evalLocated {n1 : String} {b1 : Binding} {t1 : Ty}
            {mode : IR.MatchNullKind}
            (hloc : env.lookup n0 = some { name := n1, binding := b1, type := t1 })
            (hmode : mode = kind)
            (hclass : mode = .nullable ∨
              (mode = .nullish ∧ (op == BinOp.looseEq || op == BinOp.looseNe) = true) ∨
              (mode = .strictNull ∧ (op == BinOp.looseEq || op == BinOp.looseNe) = false)) :
            ∃ w, ρ.lookup n0 = some w ∧
              ((kind = .nullable → w ≠ .undefined) →
                Eval.eval m fuel ρ (.binary sp op a b) =
                  some (.bool (if isEq then nullTestVal kind w else !nullTestVal kind w))) := by
          have hhas : env.has n0 = true := by simp [Env.has, hloc]
          obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (hs.some hhas)
          have hid : Eval.eval m fuel ρ (.ident s0 n0) = some w := by simp [Eval.eval, hw]
          refine ⟨w, hw, fun hvalid => ?_⟩
          rw [eval_binary m fuel sp op a b ρ (nullOp_strict hop)]
          split at hother
          · rename_i hbn
            obtain ⟨sb, rfl⟩ := isNull_eq_true hbn
            simp only [Option.some.injEq] at hother
            subst hother
            have hresult : Eval.binary op w .null =
                some (.bool (if isEq then nullTestVal kind w else !nullTestVal kind w)) := by
              exact (nullTestVal_binary w hop (hmode ▸ hclass) hvalid).1
            simpa [Eval.eval, hid] using hresult
          · split at hother
            · rename_i _ ha
              obtain ⟨sa, rfl⟩ := isNull_eq_true ha
              simp only [Option.some.injEq] at hother
              subst hother
              have hresult : Eval.binary op .null w =
                  some (.bool (if isEq then nullTestVal kind w else !nullTestVal kind w)) := by
                exact (nullTestVal_binary w hop (hmode ▸ hclass) hvalid).2
              simpa [Eval.eval, hid] using hresult
            · simp at hother
        split at h
        · simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl, rfl⟩ := h
          simpa only [eval_binary m fuel sp op a b ρ (nullOp_strict hop)] using
            (evalLocated (by assumption) rfl (Or.inl rfl))
        · split at h
          · simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl, rfl⟩ := h
            simpa only [eval_binary m fuel sp op a b ρ (nullOp_strict hop)] using
              (evalLocated (by assumption) rfl (Or.inr (Or.inl ⟨rfl, by assumption⟩)))
          · simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl, rfl⟩ := h
            have hstrict : (op == BinOp.looseEq || op == BinOp.looseNe) = false := by
              simp only [Bool.not_eq_true] at *
              assumption
            simpa only [eval_binary m fuel sp op a b ρ (nullOp_strict hop)] using
              (evalLocated (by assumption) rfl (Or.inr (Or.inr ⟨rfl, hstrict⟩)))
        · simp at h
      · simp at h
  | _ => simp at h

/-- Whether a value is `undefined`. -/
def isUndefVal : Val N → Bool
  | .undefined => true
  | _ => false

/- What a test that `undefinedTestOf` finds evaluates to: whether the local
is `undefined`, or the negation. `===` with `undefined` is defined for every
value, so this holds whatever the local holds. -/
theorem undefinedTestOf_eval {env : Translate.Env} {l : Expr} {name : String} {isEq : Bool}
    {value : Ty} {kind : IR.MatchNullKind}
    (h : undefinedTestOf env l = some (name, isEq, value, kind)) {ρ : Eval.Env N}
    (hs : Scoped m env ρ) :
    ∃ w, ρ.lookup name = some w ∧
      Eval.eval m fuel ρ l = some (.bool (if isEq then isUndefVal w else !isUndefVal w)) := by
  unfold undefinedTestOf at h
  split at h
  · simp at h
  rename_i hu
  have hund := hs.unbound_global (name := "undefined") rfl (by simpa using hu)
  have hund' : ∀ s, Eval.eval m fuel ρ (.ident s "undefined") = some .undefined := by
    intro s
    exact eval_undefined m fuel s hund
  rw [← eval_stripParens]
  generalize l.stripParens = e at h ⊢
  cases e with
  | binary sp op a b =>
    simp only at h
    cases op <;> simp only at h <;> (try simp at h; done)
    all_goals
      rw [eval_binary m fuel sp _ a b ρ rfl]
      split at h
      · rename_i s0 n0 hother
        split at h <;> try contradiction
        all_goals
          rename_i hloc
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl, rfl⟩ := h
          have hhas : env.has n0 = true := by simp [Env.has, hloc]
          obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (hs.some hhas)
          have hid : Eval.eval m fuel ρ (.ident s0 n0) = some w := by simp [Eval.eval, hw]
          refine ⟨w, hw, ?_⟩
          split at hother
          · rename_i hbn
            obtain ⟨sb, rfl⟩ := isUndefinedName_eq hbn
            simp only [Option.some.injEq] at hother
            subst hother
            rw [hid, hund']
            simp [Eval.binary, (strictEq_undefined w).1, isUndefVal]
          · split at hother
            · rename_i _ ha
              obtain ⟨sa, rfl⟩ := isUndefinedName_eq ha
              simp only [Option.some.injEq] at hother
              subst hother
              rw [hid, hund']
              simp [Eval.binary, (strictEq_undefined w).2, isUndefVal]
            · simp at hother
      · simp at h
  | _ => simp at h

/-- A test of an absent local evaluates to the corresponding boolean. The
null test excludes undefined, as the nullable IR match does. -/
theorem noneTestOf_eval {env : Translate.Env} {l : Expr} {name : String}
    {isEq : Bool} {value : Ty} {kind : IR.MatchNullKind}
    (h : noneTestOf env l = some (name, isEq, value, kind)) {ρ : Eval.Env N}
    (hs : Scoped m env ρ) :
    ∃ w, ρ.lookup name = some w ∧
      ((kind = .nullable → w ≠ .undefined) →
        Eval.eval m fuel ρ l = some (.bool (if isEq then nullTestVal kind w else !nullTestVal kind w))) := by
  unfold noneTestOf at h
  split at h
  · rename_i n eq t hn
    simp only [Option.some.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    obtain ⟨w, hw, hl⟩ := nullTestOf_eval m fuel hn hs
    exact ⟨w, hw, hl⟩
  · have hu : undefinedTestOf env l = some (name, isEq, value, kind) := h
    obtain ⟨w, hw, hl⟩ := undefinedTestOf_eval m fuel hu hs
    refine ⟨w, hw, fun _ => ?_⟩
    have hk : kind = .optional ∨ kind = .strictUndefined := by
      unfold undefinedTestOf at hu
      split at hu
      · contradiction
      · generalize l.stripParens = e at hu
        cases e <;> simp only at hu <;> try contradiction
        rename_i sp op a b
        cases op <;> simp only at hu <;> try contradiction
        all_goals
          generalize hother :
            (if b.isUndefinedName then some a else if a.isUndefinedName then some b else none) = other at hu
          cases other with
          | none => contradiction
          | some e =>
            cases e <;> simp only at hu <;> try contradiction
            all_goals repeat' (split at hu <;> simp_all)
    rcases hk with rfl | rfl <;> cases w <;>
      simpa [nullTestVal, isUndefVal] using hl

/-- Negating an absent-value test reverses its two branches. -/
theorem optionTestOf_eval {env : Translate.Env} {l : Expr} {name : String}
    {isEq : Bool} {value : Ty} {kind : IR.MatchNullKind}
    (h : optionTestOf env l = some (name, isEq, value, kind)) {ρ : Eval.Env N}
    (hs : Scoped m env ρ) :
    ∃ w, ρ.lookup name = some w ∧
      ((kind = .nullable → w ≠ .undefined) →
        Eval.eval m fuel ρ l = some (.bool (if isEq then nullTestVal kind w else !nullTestVal kind w))) := by
  unfold optionTestOf at h
  split at h
  · rename_i sp inner he
    obtain ⟨⟨n, eq, t, k⟩, ht, heq⟩ := Option.map_eq_some_iff.mp h
    simp only [Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := heq
    obtain ⟨w, hw, hl⟩ := noneTestOf_eval m fuel ht hs
    refine ⟨w, hw, ?_⟩
    intro hvalid
    rw [← eval_stripParens, he, Eval.eval, hl hvalid]
    cases eq <;> simp [Val.truthy]
  · exact noneTestOf_eval m fuel h hs

omit [IR.Constants N] in
/-- The two sides that `tagSide` reads: a read of the tag of the local `n`,
as `n.kind` or `typeof n`, and the string `t`, in either order. The read
gives the tag that the IR's evaluator reads. -/
theorem tagSide_eval {l r : Expr} {n : String} {f : Option String} {t : String}
    (h : tagSide l r = some (n, f, t)) {ρ : Eval.Env N} {w : Val N} (hw : ρ.lookup n = some w)
    {k : JSString} (hk : IR.tagOf f w = some k) :
    (Eval.eval m fuel ρ l = some (.str k) ∧ Eval.eval m fuel ρ r = some (.str (.ofString t))) ∨
      (Eval.eval m fuel ρ l = some (.str (.ofString t)) ∧ Eval.eval m fuel ρ r = some (.str k)) := by
  have hfield : ∀ sp sp' field, f = some field →
      Eval.eval m fuel ρ (.member sp (.ident sp' n) field) = some (.str k) := by
    rintro sp sp' field rfl
    cases w with
    | obj fields =>
      simp only [IR.tagOf] at hk
      split at hk
      · rename_i k' hk'
        simp only [Option.some.injEq] at hk
        subst hk
        simp [Eval.eval, hw, Eval.getProp, hk', Expr.optSpine]
      · simp at hk
    | _ => simp [IR.tagOf] at hk
  have htype : ∀ sp sp', f = none →
      Eval.eval m fuel ρ (.unary sp .typeof (.ident sp' n)) = some (.str k) := by
    rintro sp sp' rfl
    simp only [IR.tagOf, Option.some.injEq] at hk
    subst hk
    simp [Eval.eval, hw]
  unfold tagSide at h
  split at h <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h
  all_goals obtain ⟨rfl, rfl, rfl⟩ := h
  · exact .inl ⟨hfield _ _ _ rfl, by simp [Eval.eval]⟩
  · exact .inr ⟨by simp [Eval.eval], hfield _ _ _ rfl⟩
  · exact .inl ⟨htype _ _ rfl, by simp [Eval.eval]⟩
  · exact .inr ⟨by simp [Eval.eval], htype _ _ rfl⟩

/-- A test that `tagTestOf` finds gives whether the local's tag is the one it
names, when the IR's evaluator reads a tag from the local. -/
theorem tagTestOf_eval {env : Translate.Env} {e : Expr} {t : TagTest}
    (h : tagTestOf env e = some t) {ρ : Eval.Env N} (hs : Scoped m env ρ) :
    ∃ w, ρ.lookup t.name = some w ∧ ∀ k, IR.tagOf t.field w = some k →
      Eval.eval m fuel ρ e =
        some (.bool (if t.isEq then k == .ofString t.tag else !(k == .ofString t.tag))) := by
  unfold tagTestOf at h
  rw [← eval_stripParens]
  generalize e.stripParens = e' at h ⊢
  cases e' with
  | binary sp op l r =>
    simp only [Option.bind_eq_bind] at h
    split at h
    · rename_i hop
      have hop' : op = .strictEq ∨ op = .strictNe := by
        revert hop; cases op <;> first | (intro; left; rfl) | (intro; right; rfl) | decide
      simp only [Option.pure_def, Option.bind_some, Option.bind_eq_some_iff] at h
      obtain ⟨⟨n, f, tg⟩, hside, loc, hloc, h⟩ := h
      split at h
      · rename_i ref tags hty
        try dsimp only at h hloc
        cases hu : List.find? (fun x => x.ref == ref) env.unions with
        | none => rw [hu] at h; simp at h
        | some u =>
        rw [hu] at h
        simp only [Option.bind_some] at h
        cases hm : List.lookup tg u.members with
        | none => rw [hm] at h; simp at h
        | some member =>
        rw [hm] at h
        simp only [Option.bind_some] at h
        split at h
        · simp only [Option.some.injEq] at h
          subst h
          have hhas : env.has n = true := by simp [Env.has, hloc]
          obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (hs.some hhas)
          refine ⟨w, hw, ?_⟩
          intro k hk
          rw [eval_binary m fuel sp op l r ρ (by rcases hop' with rfl | rfl <;> rfl)]
          rcases tagSide_eval m fuel hside hw hk with ⟨hl, hr⟩ | ⟨hl, hr⟩ <;>
            rcases hop' with rfl | rfl <;>
            simp +decide [hl, hr, Eval.binary, Eval.strictEq]
          all_goals by_cases hkt : k = .ofString tg
          all_goals first
            | (simp_all; done)
            | simp [hkt, show ¬ JSString.ofString tg = k from fun e => hkt e.symm]
        · simp at h
      · simp at h
    · simp at h
  | _ => simp at h

/-- A value that becomes a member of a union of primitive types keeps its
value: the evaluator gives a member's constructor the value inside.
Source type annotations before option widening also preserve the value. -/
theorem eval_into (unions : List UnionInfo) (c : Code) (expected : Option Ty) (ρ : Eval.Env N) :
    IR.Expr.eval fs fuel ρ (c.into unions expected).code = IR.Expr.eval fs fuel ρ c.code := by
  unfold Code.into
  repeat' split
  all_goals simp [IR.Expr.eval, eval_value]

theorem eval_into_value (unions : List UnionInfo) (c : Code) (expected : Option Ty) (ρ : Eval.Env N) :
    IR.Expr.eval fs fuel ρ (c.into unions expected).value = IR.Expr.eval fs fuel ρ c.value := by
  unfold Code.value Code.into
  repeat' split
  all_goals simp [IR.Expr.eval, eval_value]

omit [IR.Constants N] in
/-- A nonzero bigint literal has the same nonzero value in every environment. -/
theorem nonzero_literal (e : Expr) (h : isNonzeroBigintLiteral e = true) :
    ∃ y : Int, y ≠ 0 ∧ ∀ ρ : Eval.Env N, Eval.eval m fuel ρ e = some (.int y) := by
  induction e using isNonzeroBigintLiteral.induct with
  | case1 sp inner ih =>
    simp only [isNonzeroBigintLiteral] at h
    obtain ⟨y, hy, he⟩ := ih h
    exact ⟨y, hy, fun ρ => by rw [Eval.eval]; exact he ρ⟩
  | case2 sp inner ih =>
    simp only [isNonzeroBigintLiteral] at h
    obtain ⟨y, hy, he⟩ := ih h
    refine ⟨-y, by omega, fun ρ => ?_⟩
    rw [eval_neg m fuel sp inner ρ _ (he ρ) (fun s hs => by subst hs; simp [isNonzeroBigintLiteral] at h)]
    rfl
  | case3 sp text =>
    simp only [isNonzeroBigintLiteral, bigintValue?] at h
    cases hb : Eval.bigintLiteral text with
    | none => simp [hb] at h
    | some n =>
      simp [hb] at h
      exact ⟨n, h, fun ρ => by simp [Eval.eval, hb]⟩
  | case4 e h1 h2 h3 => simp [isNonzeroBigintLiteral] at h

/-- A bigint literal is never negative. -/
theorem bigintLiteral_nonneg {text : String} {n : Int} (h : Eval.bigintLiteral text = some n) :
    0 ≤ n := by
  unfold Eval.bigintLiteral at h
  simp only [Option.map_eq_some_iff] at h
  obtain ⟨k, -, rfl⟩ := h
  exact Int.ofNat_le.mpr (Nat.zero_le k)

omit [IR.Constants N] in
/-- A bigint literal that `bigintLiteralNat?` reads, in any parentheses,
evaluates to its value. -/
theorem bigintLiteralNat_eval (e : Expr) {k : Nat} (h : bigintLiteralNat? e = some k) :
    ∀ ρ : Eval.Env N, Eval.eval m fuel ρ e = some (.int k) := by
  induction e using bigintLiteralNat?.induct with
  | case1 sp inner ih =>
    simp only [bigintLiteralNat?] at h
    exact fun ρ => by rw [Eval.eval]; exact ih h ρ
  | case2 sp text =>
    simp only [bigintLiteralNat?, bigintValue?] at h
    cases hb : Eval.bigintLiteral text with
    | none => simp [hb] at h
    | some n =>
      simp only [hb, Option.map_some, Option.some.injEq] at h
      have := bigintLiteral_nonneg hb
      subst h
      intro ρ
      simp [Eval.eval, hb, Int.toNat_of_nonneg this]
  | case3 e h1 h2 => simp [bigintLiteralNat?] at h

omit [IR.Constants N] in
/-- `a ** k` on bigints, with a literal `k`: the interpreter raises the value
of `a` to the power `k`, which is not negative. -/
theorem binary_exp_literal {l r : Expr} {ρ : Eval.Env N} {k : Nat} {x : Int}
    (hk : bigintLiteralNat? r = some k) (hl : Eval.eval m fuel ρ l = some (.int x)) :
    (do Eval.binary .exp (← Eval.eval m fuel ρ l) (← Eval.eval m fuel ρ r)) =
      some (Val.int (x ^ k)) := by
  rw [hl, bigintLiteralNat_eval m fuel r hk ρ]
  have hk0 : ¬ ((k : Int) < 0) := by omega
  simp [Eval.binary, hk0]

@[simp] theorem requireFeature_ok (sp : Span) (f : Feature) (s s' : Ctx) (u : Unit) :
    (requireFeature sp f) s = .ok u s' ↔ s.target.supports f = true ∧ s' = s := by
  simp only [requireFeature, bind_ok, get_ok]
  cases ht : s.target.supports f
  · simp [ht]
  · simp only [true_and]
    constructor
    · rintro ⟨a, s₁, ⟨rfl, rfl⟩, h⟩
      simp [ht] at h
      exact h.symm
    · rintro rfl
      exact ⟨s', s', ⟨rfl, rfl⟩, by simp [ht]⟩

/-- A regular expression literal that the translator accepts is the literal
that `Syntax.RegExp.literal` reads, with its flags. -/
theorem regexpLiteral_code {s : Span} {source : String} {target : Edition} {flags : String}
    {fresh : Bool} {ctx ctx' : Ctx} {c : Code}
    (h : regexpLiteral s source target flags fresh ctx = .ok c ctx') :
    ∃ r, Syntax.RegExp.literal source target flags = .ok r ∧ c.code = .ext (.regexpLiteral r) [] := by
  have last : ∀ {s₂ : Ctx}, (match Syntax.RegExp.literal source target flags with
      | .error msg => reject s msg
      | .ok r => (pure ⟨.ext (.regexpLiteral r) [], false, .regexp⟩ : TM Code)) s₂ = .ok c ctx' →
      ∃ r, Syntax.RegExp.literal source target flags = .ok r ∧
        c.code = .ext (.regexpLiteral r) [] := by
    intro s₂ h
    cases hl : Syntax.RegExp.literal source target flags with
    | error _ => simp only [hl] at h; exact absurd h (reject_ne_ok _ _ _ _ _)
    | ok r =>
      simp only [hl, pure_ok] at h
      exact ⟨r, rfl, by rw [← h.1]⟩
  unfold regexpLiteral at h
  simp only [bind_ok, requireFeature_ok] at h
  obtain ⟨_, s₁, -, h⟩ := h
  split at h
  · simp only [bind_ok] at h
    obtain ⟨_, _, h, -⟩ := h
    exact absurd h (reject_ne_ok _ _ _ _ _)
  simp only [pure_bind] at h
  split at h <;> (try simp only [bind_ok, requireFeature_ok] at h) <;>
    (try simp only [pure_bind] at h) <;> (try obtain ⟨_, _, -, h⟩ := h) <;>
    split at h <;> (try simp only [bind_ok, requireFeature_ok] at h) <;>
    (try obtain ⟨_, _, -, h⟩ := h) <;> exact last h

/-- The code of an accepted regular expression literal gives the regular
expression that the interpreter gives. -/
theorem regexpLiteral_sim {env : Translate.Env} {s : Span} {source : String} {target : Edition}
    {flags : String} {fresh : Bool} {ctx ctx' : Ctx} {c : Code}
    (h : regexpLiteral s source target flags fresh ctx = .ok c ctx') :
    Sim (N := N) m fs fuel env (.regexp s source target flags) c.code := by
  obtain ⟨r, hl, hc⟩ := regexpLiteral_code h
  intro ρs ρo v _ _ hv
  rw [hc] at hv
  simp [IR.Expr.eval, IR.Expr.evalList, IR.ExprExt.apply] at hv
  subst v
  simp [Eval.eval, hl, Except.toOption]

omit [IR.Constants N] in
/-- The parts that `concatParts?` picks convert the operands as the
interpreter's rule for `+` does. -/
theorem concatParts?_binary {s t : Ty} {left right : IR.StringPart}
    (hp : concatParts? s t = some (left, right)) {x y : Val N} {sx sy : JSString}
    (hx : left.toStr x = some sx) (hy : right.toStr y = some sy) :
    Eval.binary .add x y = some (.str (sx ++ sy)) := by
  unfold concatParts? at hp
  split at hp <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at hp <;>
    obtain ⟨rfl, rfl⟩ := hp <;>
    cases x <;> cases y <;> simp_all [IR.StringPart.toStr, Eval.binary]

omit [JSNumber N] in
/-- `concatOperands` joins the operands with the parts that `concatParts?`
picks. -/
theorem concatOperands_ok {s : Span} {a b c : Code} {ctx ctx' : Ctx}
    (h : concatOperands s a b ctx = .ok c ctx') :
    ∃ left right, concatParts? a.type b.type = some (left, right) ∧
      c = ⟨.ext (.stringAppend left right) [a.value, b.value], false, .string⟩ := by
  unfold concatOperands at h
  cases hp : concatParts? a.type b.type with
  | none => simp [hp] at h
  | some p =>
    obtain ⟨left, right⟩ := p
    simp only [hp, pure_ok] at h
    exact ⟨left, right, rfl, h.1.symm⟩

/-- `a + b` with a string operand means what the interpreter's rule for `+`
means, when each operand's code means what the operand means. -/
theorem concat_sound {sp s : Span} {l r : Expr} {a b c : Code} {ctx ctx' : Ctx}
    {ρs ρo : Eval.Env N} {v : Val N}
    (h : concatOperands s a b ctx = .ok c ctx')
    (hl : ∀ w, IR.Expr.eval fs fuel ρo a.code = some w → Eval.eval m fuel ρs l = some w)
    (hr : ∀ w, IR.Expr.eval fs fuel ρo b.code = some w → Eval.eval m fuel ρs r = some w)
    (hv : IR.Expr.eval fs fuel ρo c.code = some v) :
    Eval.eval m fuel ρs (.binary sp .add l r) = some v := by
  obtain ⟨left, right, hp, rfl⟩ := concatOperands_ok h
  obtain ⟨x, y, sx, sy, hx, hy, hsx, hsy, rfl⟩ := out_stringAppend fs fuel hv
  rw [eval_value] at hx hy
  rw [eval_binary m fuel sp _ l r ρs rfl, hl _ hx, hr _ hy]
  exact concatParts?_binary hp hsx hsy

omit [IR.Constants N] in
/-- Equality on the scalar values admitted by the IR is strict equality in
the interpreter. Split the values once, outside the operator proof. -/
theorem eqVal_strictEq {x y : Val N} {t : Bool} (h : IR.eqVal x y = some t) :
    Eval.strictEq x y = some t := by
  cases x <;> cases y <;> simp_all [IR.eqVal, Eval.strictEq]

/-- The operator step means what the interpreter's rule for the operator
means, when each operand's code means what the operand means. -/
theorem applyOperator_sound {sp s : Span} {op : BinOp} {l r : Expr} {a b c : Code} {ctx ctx' : Ctx}
    {ρs ρo : Eval.Env N} {v : Val N}
    (h : applyOperator s op r a b ctx = .ok c ctx')
    (hl : ∀ w, IR.Expr.eval fs fuel ρo a.code = some w → Eval.eval m fuel ρs l = some w)
    (hr : ∀ w, IR.Expr.eval fs fuel ρo b.code = some w → Eval.eval m fuel ρs r = some w)
    (hv : IR.Expr.eval fs fuel ρo c.code = some v) :
    Eval.eval m fuel ρs (.binary sp op l r) = some v := by
  unfold applyOperator at h
  cases op
  all_goals simp only [ite_state] at h
  all_goals (repeat' split at h)
  -- `+` with a string operand.
  case add.isTrue => exact concat_sound m fs fuel h hl hr hv
  all_goals (simp at h)
  all_goals first | obtain ⟨rfl, -⟩ := h | obtain ⟨⟨-, -⟩, rfl⟩ := h
  all_goals try (exfalso; contradiction)
  all_goals simp only at hv
  -- `&&` and `||` short-circuit, so the interpreter's rule is not `Eval.binary`.
  case and.isTrue.isTrue.isTrue | and.isTrue.isFalse.isTrue =>
    first
      | obtain ⟨x, y, hx, hy, rfl⟩ := out_and fs fuel (.inr hv)
      | obtain ⟨x, y, hx, hy, rfl⟩ := out_and fs fuel (.inl hv)
    try simp only [eval_value] at hx hy
    rw [Eval.eval, hl _ hx]
    cases x <;> simp [Val.truthy, hr _ hy]
  case or.isTrue.isTrue.isFalse | or.isTrue.isFalse.isFalse =>
    first
      | obtain ⟨x, y, hx, hy, rfl⟩ := out_or fs fuel (.inr hv)
      | obtain ⟨x, y, hx, hy, rfl⟩ := out_or fs fuel (.inl hv)
    try simp only [eval_value] at hx hy
    rw [Eval.eval, hl _ hx]
    cases x <;> simp [Val.truthy, hr _ hy]
  all_goals rw [eval_binary m fuel sp _ l r ρs rfl]
  all_goals first
    | (obtain ⟨x, y, hx, hy, rfl⟩ := out_numberOp fs fuel hv
       rw [eval_value] at hx hy
       first
         | (rw [hl _ hx, hr _ hy]; rfl)
         | (rw [hl _ hy, hr _ hx]; rfl))
    | (obtain ⟨x, y, hx, hy, rfl⟩ := out_numberNe fs fuel hv
       rw [eval_value] at hx hy
       rw [hl _ hx, hr _ hy]; rfl)
    | (obtain ⟨x, y, hx, hy, rfl⟩ := out_stringOrder fs fuel hv
       rw [eval_value] at hx hy
       first
         | (rw [hl _ hx, hr _ hy]; rfl)
         | (rw [hl _ hy, hr _ hx]; rfl))
    | (obtain ⟨x, y, hx, hy, rfl⟩ := out_intOp fs fuel hv
       rw [eval_value] at hx hy
       rw [hl _ hx, hr _ hy]; rfl)
    | (obtain ⟨x, y, hx, hy, rfl⟩ := out_order fs fuel hv
       rw [eval_value] at hx hy
       rw [hl _ hx, hr _ hy]; rfl)
    | (obtain ⟨x, y, hx, hy, rfl⟩ := out_division fs fuel hv
       rw [eval_value] at hx hy
       have hnz : isNonzeroBigintLiteral r = true := by simp_all
       obtain ⟨y0, hy0, he⟩ := nonzero_literal m fuel (N := N) r hnz
       have hyr := hr _ hy
       rw [he ρs] at hyr
       obtain rfl : y0 = y := by simpa using hyr
       rw [hl _ hx, hr _ hy]
       simp [Eval.binary, hy0, IR.Division.apply])
    | (obtain ⟨x, y, hx, hy, rfl⟩ := out_bigintOp fs fuel hv
       rw [eval_value] at hx hy
       rw [hl _ hx, hr _ hy]; rfl)
    | (obtain ⟨x, hx, rfl⟩ := out_bigintPow fs fuel hv
       rw [eval_value] at hx
       exact binary_exp_literal m fuel (by assumption) (hl _ hx))
    | (obtain ⟨x, y, t, hx, hy, ht, rfl⟩ := out_eq fs fuel hv
       rw [eval_value] at hx hy
       rw [hl _ hx, hr _ hy]
       simp [Eval.binary, eqVal_strictEq ht])
    | (obtain ⟨x, y, t, hx, hy, ht, rfl⟩ := out_ne fs fuel hv
       rw [eval_value] at hx hy
       rw [hl _ hx, hr _ hy]
       simp [Eval.binary, eqVal_strictEq ht])

/-! ### Methods of a string -/

omit [IR.Constants N] in
/-- A method of a string that takes no callback: the interpreter evaluates
the receiver, then the arguments, and `stringMethod` gives the value from them
and from the integer literals that they are. `at` and `slice` reach the rules
that they share with arrays, and a call with one argument reaches the rule of
`get` and `has`. Each passes a string on to `stringMethod`. -/
theorem eval_stringCall (sp sp' : Span) (recv : Expr) (method : String) (args : List Expr)
    (hr : recv.namesGlobal = false) (harg : args.any (·.isArrow) = false) (ρ : Eval.Env N) {t : JSString}
    (hrecv : Eval.eval m fuel ρ recv = some (.str t)) :
    Eval.eval m fuel ρ (.call sp (.member sp' recv method) args) =
      (Eval.evalList m fuel ρ args).bind fun vs => Eval.stringMethod method t vs (args.map Eval.intLiteral?) := by
  have hr' : ∀ s, recv ≠ .ident s "Number" := by
    intro s h; subst h; simp [Expr.namesGlobal] at hr
  have hrM : ∀ s, recv ≠ .ident s "Math" := by
    intro s h; subst h; simp [Expr.namesGlobal] at hr
  have hrO : ∀ s, recv ≠ .ident s "Object" := by
    intro s h; subst h; simp [Expr.namesGlobal] at hr
  have hrD : ∀ s, recv ≠ .ident s "Date" := by
    intro s h; subst h; simp [Expr.namesGlobal] at hr
  have hj : ∀ s, recv ≠ .ident s "JSON" := by
    intro s h; subst h; simp [Expr.namesGlobal] at hr
  by_cases hat : method = "at"
  · subst hat
    rcases args with _ | ⟨a, _ | ⟨b, rest⟩⟩
    all_goals rw [Eval.eval]
    all_goals first
      | (rw [hrecv]
         first
           | rfl
           | (cases ha : Eval.eval m fuel ρ a <;> simp [Eval.evalList, ha]))
      | exact hr'
      | exact hrM
      | exact hrO
      | exact hrD
      | (intro _ h _; exact hrD _ h)
      | (intros; contradiction)
      | (intros; subst_vars; exact absurd rfl (hr' _))
      | (intros; subst_vars; exact absurd rfl (hj _))
      | (intros; subst_vars; exact absurd rfl (hrM _))
      | (intros; subst_vars; exact absurd rfl (hrO _))
      | (intros; subst_vars; exact absurd rfl (hrD _))
      | (clear hrecv; intros; simp_all [Expr.isArrow]; done)
  by_cases hsl : method = "slice"
  · subst hsl
    rcases args with _ | ⟨a, _ | ⟨b, rest⟩⟩
    all_goals rw [Eval.eval]
    all_goals first
      | (rw [hrecv]; rfl)
      | exact hr'
      | exact hrM
      | exact hrO
      | exact hrD
      | (intro _ h _; exact hrD _ h)
      | (intros; contradiction)
      | (intros; subst_vars; exact absurd rfl (hr' _))
      | (intros; subst_vars; exact absurd rfl (hj _))
      | (intros; subst_vars; exact absurd rfl (hrM _))
      | (intros; subst_vars; exact absurd rfl (hrO _))
      | (intros; subst_vars; exact absurd rfl (hrD _))
      | (clear hrecv; intros; simp_all [Expr.isArrow]; done)
  rcases args with _ | ⟨a, _ | ⟨b, rest⟩⟩
  all_goals rw [Eval.eval]
  all_goals first
    | (rw [hrecv]
       first
         | rfl
         | (cases ha : Eval.eval m fuel ρ a <;> simp [Eval.evalList, ha]))
    | exact hr'
    | exact hrM
    | exact hrO
    | exact hrD
    | (intro _ h _; exact hrD _ h)
    | (intros; contradiction)
    | (intros; subst_vars; exact absurd rfl (hr' _))
    | (intros; subst_vars; exact absurd rfl (hj _))
    | (intros; subst_vars; exact absurd rfl (hrM _))
    | (intros; subst_vars; exact absurd rfl (hrO _))
    | (intros; subst_vars; exact absurd rfl (hrD _))
    | (clear hrecv; intros; simp_all [Expr.isArrow]; done)
    | (intros; subst_vars; exact absurd rfl hat)
    | (intros; subst_vars; exact absurd rfl hsl)

omit [IR.Constants N] in
/-- The method that `stringMethod?` picks gives the value that the
interpreter's `stringMethod` gives. -/
theorem stringMethod_of {method : String} {sm : IR.StringMethod} (hm : stringMethod? method = some sm)
    (t : JSString) (vs : List (Val N)) (lits : List (Option Int)) :
    Eval.stringMethod method t vs lits = sm.apply t vs lits := by
  have hname : sm.name = method := by
    simpa using List.find?_some hm
  subst hname
  cases sm <;> simp [Eval.stringMethod, IR.StringMethod.apply, IR.StringMethod.name]

/-- The code of `stringCall` evaluates the receiver to a string and the
arguments, and its value is the one that `stringMethod` gives them. -/
theorem stringCall_sound {s : Span} {method : String} {str : Code} {args : List Code}
    {lits : List (Option Int)} {ctx ctx' : Ctx} {c : Code} (h : stringCall s method str args lits ctx = .ok c ctx')
    {ρ : Eval.Env N} {v : Val N} (hv : IR.Expr.eval fs fuel ρ c.code = some v) :
    ∃ t vs, IR.Expr.eval fs fuel ρ str.value = some (.str t) ∧
      IR.Expr.evalList fs fuel ρ (args.map Code.value) = some vs ∧
      Eval.stringMethod method t vs lits = some v := by
  unfold stringCall at h
  split at h
  · cases hm : stringMethod? method with
    | none => simp [hm] at h
    | some sm =>
      simp only [hm] at h
      split at h
      · split at h
        · simp at h
        split at h
        · simp at h
        · simp only [bind_ok, pure_ok] at h
          obtain ⟨_, _, -, rfl, -⟩ := h
          simp only [IR.Expr.eval, IR.Expr.evalList] at hv
          cases hx : IR.Expr.eval fs fuel ρ str.value with
          | none => simp [hx] at hv
          | some w =>
            cases hy : IR.Expr.evalList fs fuel ρ (args.map Code.value) with
            | none => simp [hx, hy] at hv
            | some vs =>
              simp only [hx, hy, Option.bind_eq_bind, Option.bind_some] at hv
              cases w <;> simp [IR.ExprExt.apply] at hv
              rename_i t
              exact ⟨t, vs, rfl, rfl, by rw [stringMethod_of hm]; exact hv⟩
      · simp at h
  · simp at h

omit [JSNumber N] in
/-- The code of `JSON.stringify(x)` applies the opaque function to the code
of `x`, with its type written out. -/
theorem jsonCall_code {span : Span} {a c : Code} {ctx ctx' : Ctx} (h : jsonCall span a ctx = .ok c ctx') :
    c.code = .ext .jsonStringify [.ascribe a.value a.type.lean] := by
  unfold jsonCall at h
  split at h
  · simp at h
    split at h
    · obtain ⟨_, _, -, rfl⟩ := EStateM.map_ok.mp h
      rfl
    · obtain ⟨rfl, -⟩ := EStateM.pure_ok.mp h
      rfl
  · obtain ⟨_, _, hr, -⟩ := EStateM.bind_ok.mp h
    simp at hr

/-- A string that becomes the constructor of a literal union has the same
value: the evaluator gives a constructor its string. -/
theorem enumOperand_code (known : List EnumInfo) (c : Code) (t : Ty) (ρ : Eval.Env N) :
    IR.Expr.eval fs fuel ρ (enumOperand known c t).code = IR.Expr.eval fs fuel ρ c.code := by
  unfold enumOperand
  split
  · rename_i m ref hc
    split
    · simp [hc, IR.Expr.eval]
    · rfl
  · rfl

/-- The operator step means what the interpreter's rule for the operator
means, when each operand's code means what the operand means. -/
theorem operator_sound {sp s : Span} {op : BinOp} {l r : Expr} {a b c : Code} {ctx ctx' : Ctx}
    {ρs ρo : Eval.Env N} {v : Val N}
    (h : translateOperator s op r a b ctx = .ok c ctx')
    (hl : ∀ w, IR.Expr.eval fs fuel ρo a.code = some w → Eval.eval m fuel ρs l = some w)
    (hr : ∀ w, IR.Expr.eval fs fuel ρo b.code = some w → Eval.eval m fuel ρs r = some w)
    (hv : IR.Expr.eval fs fuel ρo c.code = some v) :
    Eval.eval m fuel ρs (.binary sp op l r) = some v := by
  unfold translateOperator at h
  simp only [bind_ok, get_ok] at h
  obtain ⟨_, _, ⟨rfl, rfl⟩, h⟩ := h
  exact applyOperator_sound m fs fuel h
    (fun w hw => hl w (by rwa [enumOperand_code] at hw))
    (fun w hw => hr w (by rwa [enumOperand_code] at hw)) hv

omit [JSNumber N] in
/-- A successful narrowing fallback is a result of one of its two paths. -/
theorem narrowFallback_ok {A : Type} {x y : TM A} {s s' : Ctx} {a : A}
    (h : narrowFallback x y s = .ok a s') : x s = .ok a s' ∨ y s = .ok a s' := by
  unfold narrowFallback at h
  split at h
  · rename_i b sx hx
    cases h
    exact .inl hx
  · split at h
    · rename_i b sy hy
      cases h
      exact .inr hy
    · contradiction

/-- A caught error's `instanceof RangeError` test preserves its result. -/
theorem translateInstanceof_sound {F : Nat}
    (ihE : ∀ env exp e ctx c ctx', translateExpr F env exp e ctx = .ok c ctx' →
      Sim (N := N) m fs fuel env e c.code)
    {env sp l r ctx c ctx'}
    (h : translateBinary (F + 1) env sp .instanceof l r ctx = .ok c ctx') :
    Sim (N := N) m fs fuel env (.binary sp .instanceof l r) c.code := by
  unfold translateBinary at h
  simp only [show (BinOp.instanceof == BinOp.instanceof) = true from rfl, ↓reduceIte] at h
  split at h
  · simp only [ite_state] at h
    split at h
    · simp at h
    rename_i hR
    simp only [bind_ok] at h
    obtain ⟨_, s₀, h0, a, s₁, ha, h⟩ := h
    cases h0
    split at h
    rotate_left
    · simp at h
    simp only [bind_ok] at h
    obtain ⟨_, s₂, h2, h⟩ := h
    cases h2
    cases h
    intro ρs ρo v hag hs hv
    have hRn : ρs.lookup "RangeError" = none := hs.none (by simpa using hR)
    simp only [IR.Expr.eval, IR.Expr.evalList, eval_value] at hv
    cases hx : IR.Expr.eval fs fuel ρo a.code with
    | none => simp [hx] at hv
    | some x =>
      have hsrc := ihE _ _ _ _ _ _ ha ρs ρo x hag hs hx
      cases x <;> simp [hx, IR.ExprExt.apply] at hv
      subst hv
      simp [Eval.eval, hRn, hsrc]
  · simp at h

/-- A coalescing expression evaluates its right side only for an absent value. -/
theorem translateCoalesce_sound {F : Nat}
    (ihE : ∀ env exp e ctx c ctx', translateExpr F env exp e ctx = .ok c ctx' →
      Sim (N := N) m fs fuel env e c.code)
    {env sp l r ctx c ctx'}
    (h : translateBinary (F + 1) env sp .coalesce l r ctx = .ok c ctx') :
    Sim (N := N) m fs fuel env (.binary sp .coalesce l r) c.code := by
  simp only [translateBinary, show (BinOp.coalesce == BinOp.instanceof) = false from rfl,
    show (BinOp.coalesce == BinOp.coalesce) = true from rfl,
    Bool.false_eq_true, ↓reduceIte, pure_bind] at h
  simp only [bind_ok] at h
  obtain ⟨a, s₁, ha, h⟩ := h
  cases hty : a.type with
  | nullable value | optional value =>
    simp only [hty, bind_ok] at h
    obtain ⟨b, s₂, hb, h⟩ := h
    have hcode : ∃ nb, c.code = .coalesce a.coalesceValue b.value nb := by
      repeat' split at h
      all_goals simp at h
      all_goals first | exact ⟨_, (congrArg Code.code h.1).symm⟩ | simp_all
    obtain ⟨nb, hcode⟩ := hcode
    intro ρs ρo v hag hs hv
    rw [hcode] at hv
    obtain ⟨w, hw, hcase⟩ := out_coalesce fs fuel hv
    have hcv : IR.Expr.eval fs fuel ρo a.coalesceValue = IR.Expr.eval fs fuel ρo a.value := by
      unfold Code.coalesceValue
      split <;> simp [IR.Expr.eval]
    rw [hcv] at hw
    rw [eval_value] at hw
    rw [Eval.eval, ihE _ _ _ _ _ _ ha ρs ρo w hag hs hw]
    rcases hcase with ⟨hnu, hbv⟩ | ⟨hn, hu, hvw⟩
    · rw [eval_value] at hbv
      rcases hnu with rfl | rfl <;> exact ihE _ _ _ _ _ _ hb ρs ρo v hag hs hbv
    · rw [hvw]
      cases w <;> simp_all [isNullVal]
  | _ => simp [hty] at h

/-- Comparing an optional value with the unshadowed global `undefined`
preserves strict equality or inequality. -/
theorem translateUndefinedComparison_sound {F : Nat}
    (ihE : ∀ env exp e ctx c ctx', translateExpr F env exp e ctx = .ok c ctx' →
      Sim (N := N) m fs fuel env e c.code)
    {env sp op l r ctx c ctx'}
    (hside : l.isUndefinedName = true ∨ r.isUndefinedName = true)
    (hnu : env.has "undefined" = false) (hop : op = .strictEq ∨ op = .strictNe)
    (h : translateBinary (F + 1) env sp op l r ctx = .ok c ctx') :
    Sim (N := N) m fs fuel env (.binary sp op l r) c.code := by
  have hinst : (op == .instanceof) = false := by rcases hop with rfl | rfl <;> rfl
  have hco : (op == .coalesce) = false := by rcases hop with rfl | rfl <;> rfl
  have hund :
      ((l.isUndefinedName || r.isUndefinedName) && !env.has "undefined" &&
        (op == .strictEq || op == .strictNe)) = true := by
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true']
    exact ⟨⟨hside, hnu⟩, by rcases hop with rfl | rfl <;> decide⟩
  simp only [translateBinary, hinst, hco, hund, Bool.false_eq_true, ↓reduceIte, pure_bind] at h
  simp only [bind_ok] at h
  obtain ⟨o, s₁, ho, h⟩ := h
  cases hty : o.type <;> simp [hty] at h
  obtain ⟨rfl, -⟩ := h
  intro ρs ρo v hag hs hv
  have hstrict : op.strict = true := by rcases hop with rfl | rfl <;> rfl
  rw [eval_binary m fuel sp op l r ρs hstrict]
  have hlook := hs.unbound_global (name := "undefined") rfl hnu
  obtain ⟨w, hw, rfl⟩ : ∃ w, IR.Expr.eval fs fuel ρo o.code = some w ∧
      v = .bool (if op = .strictEq then (w matches .undefined) else !(w matches .undefined)) := by
    have he : (BinOp.strictEq == BinOp.strictEq) = true := rfl
    have hn : (BinOp.strictNe == BinOp.strictEq) = false := rfl
    cases hx : IR.Expr.eval fs fuel ρo o.code with
    | none =>
      rcases hop with rfl | rfl <;> simp [he, hn, IR.Expr.eval, IR.Expr.evalList, hx] at hv
    | some w =>
      refine ⟨w, rfl, ?_⟩
      rcases hop with rfl | rfl <;>
        simp [he, hn, IR.Expr.eval, IR.Expr.evalList, hx, IR.ExprExt.apply] at hv <;>
          (subst hv; cases w <;> rfl)
  have hw' := ihE _ _ _ _ _ _ ho ρs ρo w hag hs hw
  have hu := strictEq_undefined (N := N) w
  by_cases hl : l.isUndefinedName = true
  · obtain ⟨sl, rfl⟩ := isUndefinedName_eq hl
    simp only [hl, ↓reduceIte] at hw'
    rcases hop with rfl | rfl <;>
      simp [eval_undefined m fuel sl hlook, hw', Eval.binary, hu.2] <;> rfl
  · have hr : r.isUndefinedName = true := by simpa [hl] using hside
    obtain ⟨sr, rfl⟩ := isUndefinedName_eq hr
    simp only [hl, Bool.false_eq_true, ↓reduceIte] at hw'
    rcases hop with rfl | rfl <;>
      simp [eval_undefined m fuel sr hlook, hw', Eval.binary, hu.1] <;> rfl

/-- Either representation of a null test gives the selected boolean. -/
theorem out_nullTest {ρ : Eval.Env N} {e : IR.Expr} {w v : Val N}
    (loose isEq : Bool) (hx : IR.Expr.eval fs fuel ρ e = some w)
    (hv :
      IR.Expr.eval fs fuel ρ (if isEq then .isNone e else .isSome e) = some v ∨
      IR.Expr.eval fs fuel ρ
        (let test := IR.Expr.ext (if loose then .isNullish else .isNull) [e]
         if isEq then test else .not test) = some v) :
    v = .bool (if isEq then nullTestVal (if loose then .nullish else .strictNull) w
      else !nullTestVal (if loose then .nullish else .strictNull) w) := by
  cases loose <;> cases isEq <;> rcases hv with hv | hv <;> cases w <;>
    simp_all [IR.Expr.eval, IR.Expr.evalList, IR.ExprExt.apply, nullTestVal]

/-- A null comparison preserves the selected strict or nullish test. -/
theorem translateNullComparison_sound {F : Nat}
    (ihE : ∀ env exp e ctx c ctx', translateExpr F env exp e ctx = .ok c ctx' →
      Sim (N := N) m fs fuel env e c.code)
    {env sp op l r ctx c ctx'} {isEq : Bool}
    (hop : nullOp? op = some isEq) (hside : l.isNull = true ∨ r.isNull = true)
    (hund : ¬((l.isUndefinedName || r.isUndefinedName) && !env.has "undefined" &&
      (op == .strictEq || op == .strictNe)) = true)
    (h : translateBinary (F + 1) env sp op l r ctx = .ok c ctx') :
    Sim (N := N) m fs fuel env (.binary sp op l r) c.code := by
  have hinst : (op == .instanceof) = false := by
    cases op <;> simp [nullOp?] at hop <;> rfl
  have hco : (op == .coalesce) = false := by
    cases op <;> simp [nullOp?] at hop <;> rfl
  have hnull : ((nullOp? op).isSome && (l.isNull || r.isNull)) = true := by
    simp [hop, Bool.or_eq_true, hside]
  simp only [translateBinary, hinst, hco, hund, hnull, Bool.false_eq_true,
    ↓reduceIte, pure_bind] at h
  generalize hother : (if l.isNull = true then r else l) = other at h
  split at h
  · simp at h
  · simp only [bind_ok] at h
    obtain ⟨o, s₁, ho, h⟩ := h
    cases hty : o.type <;> simp [hty] at h
    all_goals
      try
        rename_i t
        have _hopt : o.type = .optional t := hty
        cases t <;> simp at h
      obtain ⟨rfl, -⟩ := h
      subst hother
      intro ρs ρo v hag hs hv
      have key := fun w hw => ihE _ _ _ _ _ _ ho ρs ρo w hag hs hw
      rw [eval_binary m fuel sp op l r ρs (nullOp_strict hop)]
      cases hx : IR.Expr.eval fs fuel ρo o.code with
      | none =>
        cases op <;> simp [nullOp?] at hop
        all_goals
          first
          | exact False.elim (by simpa using hop)
          | cases isEq <;> simp [nullOp?, IR.Expr.eval, IR.Expr.evalList, hx] at hv
      | some w =>
        have hw' := key w hx
        let kind : IR.MatchNullKind :=
          if op == .looseEq || op == .looseNe then .nullish else .strictNull
        have hbool : v = .bool (if isEq then nullTestVal kind w else !nullTestVal kind w) := by
          rw [hop] at hv
          apply out_nullTest fs fuel (op == .looseEq || op == .looseNe) isEq hx
          first
          | exact .inl (by simpa only [Option.some.injEq] using hv)
          | exact .inr (by simpa only [Option.some.injEq, Bool.or_eq_true] using hv)
        have hclass : kind = .nullable ∨
            (kind = .nullish ∧ (op == BinOp.looseEq || op == BinOp.looseNe) = true) ∨
            (kind = .strictNull ∧ (op == BinOp.looseEq || op == BinOp.looseNe) = false) := by
          cases hEq : (op == BinOp.looseEq || op == BinOp.looseNe) <;> simp [kind, hEq]
        have hvalid : kind = .nullable → w ≠ .undefined := by
          intro hk
          dsimp [kind] at hk
          split at hk <;> cases hk
        have ⟨hright, hleft⟩ := nullTestVal_binary w hop hclass hvalid
        by_cases hl : l.isNull = true
        · obtain ⟨sl, rfl⟩ := isNull_eq_true hl
          simp [Expr.isNull] at hw'
          simp [Eval.eval, hw', hleft, hbool]
        · have hr : r.isNull = true := by simpa [hl] using hside
          obtain ⟨sr, rfl⟩ := isNull_eq_true hr
          simp [hl] at hw'
          simp [Eval.eval, hw', hright, hbool]

/-- A boolean match reads its narrowed right operand in the same environment. -/
theorem translateBooleanMatch_sound {F : Nat}
    (ihE : ∀ env exp e ctx c ctx', translateExpr F env exp e ctx = .ok c ctx' →
      Sim (N := N) m fs fuel env e c.code)
    {env sp op l r ctx c ctx' name isNullTest value kind}
    (hn : optionTestOf env l = some (name, isNullTest, value, kind))
    (hcond : ((op == .or && isNullTest) || (op == .and && !isNullTest)) = true)
    (h : translateBooleanMatch (fun env => translateExpr F env none r)
      env name value kind op r.span ctx = .ok c ctx') :
    Sim (N := N) m fs fuel env (.binary sp op l r) c.code := by
  unfold translateBooleanMatch at h
  simp only [bind_ok, ite_state] at h
  obtain ⟨ws, s₁, hws, h⟩ := h
  split at h
  · simp at h
    obtain ⟨rfl, -⟩ := h
    intro ρs ρo v hag hs hv
    obtain ⟨w, hw, hl⟩ := optionTestOf_eval m fuel hn hs
    have hso : ρo.lookup name = some w := by rw [← hag]; exact hw
    have hvalid : kind = .nullable → w ≠ .undefined := by
      intro hk hu
      subst kind
      subst w
      simp [IR.Expr.eval, hso] at hv
    have hl := hl hvalid
    have hs' : Scoped m (env.narrow name value) ρs :=
      Scoped.congr hs rfl (fun x => narrow_has env name value x)
    have hr := fun u hu => ihE _ _ _ _ _ _ hws ρs ρo u hag hs' hu
    have hcases : (op = .or ∧ isNullTest = true) ∨ (op = .and ∧ isNullTest = false) := by
      revert hcond; cases op <;> cases isNullTest <;> simp +decide
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rw [Eval.eval, hl] <;>
      cases kind <;> cases w <;>
        simp +decide [IR.Expr.eval, hso, nullTestVal, Val.truthy, eval_value] at hv ⊢
    all_goals first | exact hr v hv | (subst hv; rfl) | (subst hv; simp +decide)
  · simp at h

/-- `translateBinary` is sound, when `translateExpr` is with one unit of fuel less. -/
theorem translateBinary_sound {F : Nat}
    (ihE : ∀ env exp e ctx c ctx', translateExpr F env exp e ctx = .ok c ctx' →
      Sim (N := N) m fs fuel env e c.code) :
    ∀ env sp op l r ctx c ctx', translateBinary (F + 1) env sp op l r ctx = .ok c ctx' →
      Sim (N := N) m fs fuel env (.binary sp op l r) c.code := by
  intro env sp op l r ctx c ctx' h
  have hwhole := h
  unfold translateBinary at h
  by_cases hinst : op = .instanceof
  · -- `e instanceof RangeError`, on a caught error.
    subst hinst
    exact translateInstanceof_sound m fs fuel ihE hwhole
  have hinst' : (op == .instanceof) = false := by
    cases op <;> first | exact absurd rfl hinst | rfl
  simp only [hinst', Bool.false_eq_true, ↓reduceIte, pure_bind, ite_state] at h
  -- The general path: both operands, then the operator.
  have general : ∀ {s₀ : Ctx}, (translateExpr F env none l >>= fun a => do
        let b ← translateExpr F env none r
        translateOperator sp op r a b) s₀ = .ok c ctx' →
      Sim (N := N) m fs fuel env (.binary sp op l r) c.code := by
    intro s₀ h
    simp only [bind_ok] at h
    obtain ⟨a, s₁, ha, b, s₂, hb, ho⟩ := h
    intro ρs ρo v hag hs hv
    exact operator_sound m fs fuel ho (fun w hw => ihE _ _ _ _ _ _ ha ρs ρo w hag hs hw)
      (fun w hw => ihE _ _ _ _ _ _ hb ρs ρo w hag hs hw) hv
  split at h
  · -- `a ?? b`: the value of `a`, unless it is `null`.
    rename_i hco
    obtain rfl : op = .coalesce := by cases op <;> first | rfl | exact absurd hco (by decide)
    exact translateCoalesce_sound m fs fuel ihE hwhole
  split at h
  · -- `x === undefined` and `x !== undefined`, on an optional value.
    rename_i hund
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hund
    obtain ⟨⟨hside, hnu⟩, hop⟩ := hund
    replace hop : op = .strictEq ∨ op = .strictNe := by
      revert hop; cases op <;> simp +decide
    exact translateUndefinedComparison_sound m fs fuel ihE hside hnu hop hwhole
  rename_i hund
  split at h
  · -- `x === null` and `x !== null`, or `==` and `!=`.
    rename_i hnull
    obtain ⟨isEq, hop⟩ := Option.isSome_iff_exists.mp ((Bool.and_eq_true _ _).mp hnull).1
    have hside : l.isNull = true ∨ r.isNull = true := by
      simpa using ((Bool.and_eq_true _ _).mp hnull).2
    exact translateNullComparison_sound m fs fuel ihE hop hside hund hwhole
  · clear hwhole
    cases hn : optionTestOf env l with
    | none =>
      simp only [hn] at h
      exact general h
    | some t =>
      obtain ⟨name, isNullTest, value, kind⟩ := t
      simp only [hn] at h
      split at h
      · -- `x === null || e` and `x !== null && e`: `e` sees `x` narrowed.
        rename_i hcond
        have narrowSound (h : translateBooleanMatch (fun env => translateExpr F env none r)
            env name value kind op r.span ctx = .ok c ctx') :
            Sim (N := N) m fs fuel env (.binary sp op l r) c.code := by
          exact translateBooleanMatch_sound m fs fuel ihE hn hcond h
        simp only [bind_pure] at h
        split at h
        · exact narrowSound h
        · rcases narrowFallback_ok h with hg | hn
          · exact general hg
          · exact narrowSound hn
      · exact general h

/-! ### Array methods with a callback -/

/-- The value of an array method with a callback, from the value of the array. -/
def methodVal (method : IR.ListMethod) (ρ : Eval.Env N) (p : Param) (body : Expr)
    (items : List (Val N)) : Option (Val N) :=
  match method with
  | .map => do return .list (← Eval.evalMap m fuel ρ p body items)
  | .filter => do return .list (← Eval.evalFilter m fuel ρ p body items)
  | .any => do return .bool (← Eval.evalFind m fuel ρ p body true items).isSome
  | .all => do return .bool (← Eval.evalFind m fuel ρ p body false items).isNone
  | .find => do return (← Eval.evalFind m fuel ρ p body true items).getD .undefined
  | .mapIdx index => do return .list (← Eval.evalMapIdx m fuel ρ p index body 0 items)
  | .findIndex => do
    return .num (JSNumber.ofSafeInt (((← Eval.evalFindIdx m fuel ρ p body 0 items).map Int.ofNat).getD (-1)))
  | .findLast => do return (← Eval.evalFind m fuel ρ p body true items.reverse).getD .undefined
  | .sortWith other => do return .list (← Eval.sortValues (Eval.evalCompare m fuel ρ p.name other body) items)

omit [IR.Constants N] in
theorem eval_arrayMethod (sp sp' sa : Span) (par : Bool) (recv : Expr) (name : String) (p : Param)
    (body : Expr) (method : IR.ListMethod) (hm : listMethod? name = some method)
    (hr : recv.namesGlobal = false) (ρ : Eval.Env N) :
    Eval.eval m fuel ρ (.call sp (.member sp' recv name) [.arrow sa par [p] body]) =
      (Eval.eval m fuel ρ recv).bind fun
        | .list items => methodVal m fuel method ρ p body items
        | _ => none := by
  have key : ∀ items : List (Val N),
      (if name = "map" then (Eval.evalMap m fuel ρ p body items).bind (fun r => some (Val.list r))
      else if name = "filter" then (Eval.evalFilter m fuel ρ p body items).bind (fun r => some (Val.list r))
      else if name = "some" then (Eval.evalFind m fuel ρ p body true items).bind (fun r => some (Val.bool r.isSome))
      else if name = "every" then (Eval.evalFind m fuel ρ p body false items).bind (fun r => some (Val.bool r.isNone))
      else if name = "find" then (Eval.evalFind m fuel ρ p body true items).bind (fun r => some (r.getD .undefined))
      else if name = "findIndex" then (Eval.evalFindIdx m fuel ρ p body 0 items).bind
        (fun r => some (Val.num (JSNumber.ofSafeInt ((r.map Int.ofNat).getD (-1)))))
      else if name = "findLast" then
        (Eval.evalFind m fuel ρ p body true items.reverse).bind (fun r => some (r.getD .undefined))
      else none) = methodVal m fuel method ρ p body items := by
    intro items
    unfold listMethod? at hm
    by_cases h1 : name = "map" <;> simp [h1] at hm ⊢
    · subst hm; rfl
    by_cases h2 : name = "filter" <;> simp [h2] at hm ⊢
    · subst hm; rfl
    by_cases h3 : name = "some" <;> simp [h3] at hm ⊢
    · subst hm; rfl
    by_cases h4 : name = "every" <;> simp [h4] at hm ⊢
    · subst hm; rfl
    by_cases h5 : name = "find" <;> simp [h5] at hm ⊢
    · subst hm; rfl
    by_cases h6 : name = "findIndex" <;> simp [h6] at hm ⊢
    · subst hm; rfl
    by_cases h7 : name = "findLast" <;> simp [h7] at hm ⊢
    subst hm; rfl
  have hr' : ∀ s, recv ≠ .ident s "Number" := by
    intro s h; subst h; simp [Expr.namesGlobal] at hr
  have hrM : ∀ s, recv ≠ .ident s "Math" := by
    intro s h; subst h; simp [Expr.namesGlobal] at hr
  have hrO : ∀ s, recv ≠ .ident s "Object" := by
    intro s h; subst h; simp [Expr.namesGlobal] at hr
  have hrD : ∀ s, recv ≠ .ident s "Date" := by
    intro s h; subst h; simp [Expr.namesGlobal] at hr
  have hj : ∀ s, recv ≠ .ident s "JSON" := by
    intro s h; subst h; simp [Expr.namesGlobal] at hr
  generalize hR : Eval.eval m fuel ρ recv = r
  rw [Eval.eval]
  · rw [hR]
    cases r with
    | none => rfl
    | some v =>
      cases v <;> simp only [Option.bind_some, Option.bind_eq_bind]
      all_goals first | rfl | (rw [← key]; simp)
  all_goals first | exact hr' | exact hrM | exact hrO | exact hrD | (intro _ h _; exact hrD _ h) | (intro s h; intros; exact absurd h (hrO s)) | (intro s h; intros; exact absurd h (hj s))

omit [IR.Constants N] in
/-- `xs.map((x, i) => e)`, from the value of the array. -/
theorem eval_mapIdx (sp sp' sa : Span) (par : Bool) (recv : Expr) (p q : Param) (body : Expr)
    (hr : recv.namesGlobal = false) (hq : q.pattern = none) (hpq : p.boundNames.contains q.name = false)
    (ρ : Eval.Env N) :
    Eval.eval m fuel ρ (.call sp (.member sp' recv "map") [.arrow sa par [p, q] body]) =
      (Eval.eval m fuel ρ recv).bind fun
        | .list items => methodVal m fuel (.mapIdx q.name) ρ p body items
        | _ => none := by
  have hr' : ∀ s, recv ≠ .ident s "Number" := by
    intro s h; subst h; simp [Expr.namesGlobal] at hr
  have hrM : ∀ s, recv ≠ .ident s "Math" := by
    intro s h; subst h; simp [Expr.namesGlobal] at hr
  have hrO : ∀ s, recv ≠ .ident s "Object" := by
    intro s h; subst h; simp [Expr.namesGlobal] at hr
  have hrD : ∀ s, recv ≠ .ident s "Date" := by
    intro s h; subst h; simp [Expr.namesGlobal] at hr
  have hj : ∀ s, recv ≠ .ident s "JSON" := by
    intro s h; subst h; simp [Expr.namesGlobal] at hr
  generalize hR : Eval.eval m fuel ρ recv = r
  rw [Eval.eval]
  · simp only [hq, hpq, Option.isSome_none, Bool.false_or, Bool.false_eq_true, ↓reduceIte, hR]
    cases r with
    | none => rfl
    | some v => cases v <;> simp [methodVal]
  all_goals first | exact hr' | exact hrM | exact hrO | exact hrD | (intro _ h _; exact hrD _ h) | decide | (intro s h; intros; exact absurd h (hrO s)) | (intro s h; intros; exact absurd h (hj s))

/-- The value of a `List` function with a callback in the output, from the
value of the list. -/
def outMethodVal (method : IR.ListMethod) (ρ : Eval.Env N) (name : String) (body : IR.Expr)
    (items : List (Val N)) : Option (Val N) :=
  match method with
  | .map => do return .list (← IR.Expr.evalMap fs fuel ρ name body items)
  | .filter => do return .list (← IR.Expr.evalFilter fs fuel ρ name body items)
  | .any => do return .bool (← IR.Expr.evalFind fs fuel ρ name body true items).isSome
  | .all => do return .bool (← IR.Expr.evalFind fs fuel ρ name body false items).isNone
  | .find => do return (← IR.Expr.evalFind fs fuel ρ name body true items).getD .undefined
  | .mapIdx index => do return .list (← IR.Expr.evalMapIdx fs fuel ρ name index body 0 items)
  | .findIndex => do
    return .num (JSNumber.ofSafeInt (((← IR.Expr.evalFindIdx fs fuel ρ name body 0 items).map Int.ofNat).getD (-1)))
  | .findLast => do return (← IR.Expr.evalFind fs fuel ρ name body true items.reverse).getD .undefined
  | .sortWith other => do return .list (← Eval.sortValues (IR.Expr.evalCompare fs fuel ρ name other body) items)

omit [JSNumber N] [IR.Constants N] in
theorem option_bind_map {α β : Type} (a : Option α) (f : α → β) :
    a.bind (fun x => some (f x)) = f <$> a := by
  cases a <;> rfl

theorem evalLambda_erase (ρ : Eval.Env N) (fn : tolean.IR.Lambda IR.Ty IR.Expr)
    (args : List (Val N)) :
    IR.Expr.evalLambda fs fuel ρ fn args =
      IR.Expr.evalCallback fs fuel ρ (fn.params.map (fun p => (p.1, p.2.1))) fn.body args := by
  simp [IR.Expr.evalLambda, IR.Expr.evalCallback, tolean.IR.Lambda.applyBound,
    tolean.IR.Lambda.bind, List.map_map, Function.comp_def]

theorem outMethodVal_run (method : IR.ListMethod) (ρ : Eval.Env N) (param : String)
    (body : IR.Expr) (xs : List (Val N)) :
    outMethodVal fs fuel method ρ param body xs =
      ArrayCallback.run Eval.arrayCallbackModel (IR.callbackOperation method)
        (IR.Expr.evalCallback fs fuel ρ (IR.callbackParameters param method) body) xs := by
  cases method <;>
    dsimp only [outMethodVal, IR.Expr.evalCompare] <;>
    simp [ArrayCallback.run, IR.callbackOperation, IR.callbackParameters,
      IR.Expr.evalMap, IR.Expr.evalFilter, IR.Expr.evalFind, IR.Expr.evalFindIdx,
      IR.Expr.evalMapIdx, ArrayCallback.map, ArrayCallback.filter,
      ArrayCallback.any, ArrayCallback.every, ArrayCallback.find, ArrayCallback.findPair,
      ArrayCallback.findIndex, ArrayCallback.findLast, ArrayCallback.sort,
      Eval.arrayCallbackModel, IR.Expr.evalCallback, Option.map_map, option_bind_map,
      Function.comp_def]
  all_goals first | rfl | (unfold IR.Expr.evalCompare; rfl)

theorem outMethodVal_lambda (method : IR.ListMethod) (ρ : Eval.Env N) (name : String)
    (fn : tolean.IR.Lambda IR.Ty IR.Expr) (xs : List (Val N))
    (hp : fn.params.map (fun p => (p.1, p.2.1)) = IR.callbackParameters name method) :
    outMethodVal fs fuel method ρ name fn.body xs =
      ArrayCallback.run Eval.arrayCallbackModel (IR.callbackOperation method)
        (IR.Expr.evalLambda fs fuel ρ fn) xs := by
  rw [outMethodVal_run]
  apply congrArg (fun apply => ArrayCallback.run Eval.arrayCallbackModel
    (IR.callbackOperation method) apply xs)
  funext args
  simp only [evalLambda_erase, hp]

theorem out_listMethod {method : IR.ListMethod} {items : IR.Expr}
    {callback : tolean.IR.Lambda IR.Ty IR.Expr} {ρ : Eval.Env N} {v : Val N}
    {info : IR.CallbackInfo IR.TyExt}
    (h : IR.Expr.eval fs fuel ρ (.listMethod method items callback info) = some v) :
    ∃ xs, IR.Expr.eval fs fuel ρ items = some (.list xs) ∧
      ArrayCallback.run Eval.arrayCallbackModel (IR.callbackOperation method)
        (IR.Expr.evalLambda fs fuel ρ callback) xs = some v := by
  simp only [IR.Expr.eval] at h
  cases hx : IR.Expr.eval fs fuel ρ items with
  | none => simp [hx] at h
  | some u =>
    cases u <;> simp [hx] at h
    rename_i xs
    refine ⟨xs, rfl, ?_⟩
    exact h

/-- The body of a callback means what the interpreter gives it, for every value
of the parameter `x`. -/
def BodyRunSim (ρs ρo : Eval.Env N) (x : String)
    (run : Eval.Env N → Option (Val N)) (code : IR.Expr) : Prop :=
  ∀ w v, IR.Expr.eval fs fuel ((x, w) :: ρo) code = some v →
    run ((x, w) :: ρs) = some v

abbrev BodySim (ρs ρo : Eval.Env N) (x : String) (body : Expr) (code : IR.Expr) : Prop :=
  BodyRunSim fs fuel ρs ρo x (fun ρ => Eval.eval m fuel ρ body) code

/-- The body of a callback whose parameter is `p` in the source and `x` in
the output means what the interpreter gives it, for every argument: the
interpreter binds the names of `p` from the argument, and the output binds
`x` to it. -/
def CallbackRunSim (ρs ρo : Eval.Env N) (p : Param) (x : String)
    (run : Eval.Env N → Option (Val N)) (code : IR.Expr) : Prop :=
  ∀ w v, IR.Expr.eval fs fuel ((x, w) :: ρo) code = some v →
    (Eval.callbackEnv ρs p w).bind run = some v

abbrev CallbackSim (ρs ρo : Eval.Env N) (p : Param) (x : String) (body : Expr) (code : IR.Expr) : Prop :=
  CallbackRunSim fs fuel ρs ρo p x (fun ρ => Eval.eval m fuel ρ body) code

omit [JSNumber N] [IR.Constants N] in
theorem callbackEnv_named {p : Param} (hp : p.pattern = none) (ρ : Eval.Env N) (w : Val N) :
    Eval.callbackEnv ρ p w = some ((p.name, w) :: ρ) := by
  simp [Eval.callbackEnv, Eval.callbackBindings, hp]

/-- A named parameter binds its argument as the output does. -/
theorem callbackSim_named {ρs ρo : Eval.Env N} {p : Param}
    {run : Eval.Env N → Option (Val N)} {code : IR.Expr}
    (hp : p.pattern = none) (hb : BodyRunSim fs fuel ρs ρo p.name run code) :
    CallbackRunSim fs fuel ρs ρo p p.name run code := by
  intro w v hv
  simp [callbackEnv_named hp, hb w v hv]

omit [JSNumber N] [IR.Constants N] in
theorem bind_callback {o : Option (Eval.Env N)} {f : Eval.Env N → Option (Val N)} {v : Val N}
    (h : o.bind f = some v) : ∃ inner, o = some inner ∧ f inner = some v := by
  cases o with
  | none => cases h
  | some inner => exact ⟨inner, rfl, h⟩

theorem callbackApply_refines {ρs ρo : Eval.Env N} {p : Param} {x : String}
    {body : Expr} {code : IR.Expr}
    (hb : CallbackSim m fs fuel ρs ρo p x body code) :
    Callback.Refines (IR.Expr.evalCallback fs fuel ρo [(0, x)] code)
      (Eval.evalCallback m fuel ρs [(0, p)] body) := by
  intro args v hv
  apply evalCallback_of_eval m fuel
  have h := hb (args[0]?.getD .undefined) v (by simpa [IR.Expr.evalCallback] using hv)
  simpa [Eval.bindCallbackArgs, Eval.callbackEnv, List.reverse_append,
    Option.bind_assoc] using h

theorem evalMap_sim {ρs ρo : Eval.Env N} {p : Param} {x : String} {body : Expr} {code : IR.Expr}
    (hb : CallbackSim m fs fuel ρs ρo p x body code) :
    ∀ xs vs, IR.Expr.evalMap fs fuel ρo x code xs = some vs →
      Eval.evalMap m fuel ρs p body xs = some vs := by
  intro xs
  simp only [IR.Expr.evalMap, Eval.evalMap]
  exact ArrayCallback.map_refines (callbackApply_refines m fs fuel hb) _ 0 xs

theorem evalFilter_sim {ρs ρo : Eval.Env N} {p : Param} {x : String} {body : Expr} {code : IR.Expr}
    (hb : CallbackSim m fs fuel ρs ρo p x body code) :
    ∀ xs vs, IR.Expr.evalFilter fs fuel ρo x code xs = some vs →
      Eval.evalFilter m fuel ρs p body xs = some vs := by
  intro xs
  simp only [IR.Expr.evalFilter, Eval.evalFilter]
  exact ArrayCallback.filter_refines (callbackApply_refines m fs fuel hb) _ _ xs

theorem evalFind_sim {ρs ρo : Eval.Env N} {p : Param} {x : String} {body : Expr} {code : IR.Expr}
    {want : Bool} (hb : CallbackSim m fs fuel ρs ρo p x body code) :
    ∀ xs r, IR.Expr.evalFind fs fuel ρo x code want xs = some r →
      Eval.evalFind m fuel ρs p body want xs = some r := by
  intro xs
  simp only [IR.Expr.evalFind, Eval.evalFind]
  exact ArrayCallback.find_refines (callbackApply_refines m fs fuel hb) _ _ want xs

theorem evalFindIdx_sim {ρs ρo : Eval.Env N} {p : Param} {x : String} {body : Expr} {code : IR.Expr}
    (hb : CallbackSim m fs fuel ρs ρo p x body code) :
    ∀ xs start r, IR.Expr.evalFindIdx fs fuel ρo x code start xs = some r →
      Eval.evalFindIdx m fuel ρs p body start xs = some r := by
  intro xs start
  simp only [IR.Expr.evalFindIdx, Eval.evalFindIdx]
  exact (ArrayCallback.search_refines (fun i w =>
    ((callbackApply_refines m fs fuel hb) [w, .num (JSNumber.ofSafeInt i)]).map Val.truthy)
    xs start).map (fun found => found.map Prod.fst)

theorem methodVal_sim {ρs ρo : Eval.Env N} {p : Param} {x : String} {body : Expr} {code : IR.Expr}
    (hb : CallbackSim m fs fuel ρs ρo p x body code) (method : IR.ListMethod) (hm : ∀ i, method ≠ .mapIdx i)
    (hso : ∀ o, method ≠ .sortWith o) (xs : List (Val N)) (v : Val N)
    (h : outMethodVal fs fuel method ρo x code xs = some v) :
    methodVal m fuel method ρs p body xs = some v := by
  cases method <;> simp only [outMethodVal, methodVal] at h ⊢
  · cases hr : IR.Expr.evalMap fs fuel ρo x code xs <;> simp [hr] at h
    simp [evalMap_sim m fs fuel hb xs _ hr, h]
  · cases hr : IR.Expr.evalFilter fs fuel ρo x code xs <;> simp [hr] at h
    simp [evalFilter_sim m fs fuel hb xs _ hr, h]
  all_goals
    first
    | (cases hr : IR.Expr.evalFind fs fuel ρo x code true xs <;> simp [hr] at h
       simp [evalFind_sim m fs fuel hb xs _ hr, h])
    | (cases hr : IR.Expr.evalFind fs fuel ρo x code false xs <;> simp [hr] at h
       simp [evalFind_sim m fs fuel hb xs _ hr, h])
    | (cases hr : IR.Expr.evalFind fs fuel ρo x code true xs.reverse <;> simp [hr] at h
       simp [evalFind_sim m fs fuel hb xs.reverse _ hr, h])
    | (cases hr : IR.Expr.evalFindIdx fs fuel ρo x code 0 xs <;> simp [hr] at h
       simp [evalFindIdx_sim m fs fuel hb xs 0 _ hr, h])
    | exact absurd rfl (hm _)
    | exact absurd rfl (hso _)

omit [JSNumber N] in
omit [IR.Constants N] in
theorem agree_cons {ρs ρo : Eval.Env N} (ha : Agree ρs ρo) (x : String) (w : Val N) :
    Agree ((x, w) :: ρs) ((x, w) :: ρo) := fun n => by
  simp only [List.lookup]; split
  · rfl
  · exact ha n

omit [JSNumber N] [IR.Constants N] in
theorem agree_bindings {ρs ρo : Eval.Env N} (ha : Agree ρs ρo) (bindings : Eval.Env N) :
    Agree (bindings.reverse ++ ρs) (bindings.reverse ++ ρo) := by
  induction bindings generalizing ρs ρo with
  | nil => exact ha
  | cons binding bindings ih =>
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
    exact ih (agree_cons ha binding.1 binding.2)

omit [JSNumber N] [IR.Constants N] in
theorem agree_bindings_shadow {ρs ρo : Eval.Env N} (ha : Agree ρs ρo)
    (bindings : Eval.Env N) (root : String) (argument : Val N)
    (hroot : root ∈ bindings.map Prod.fst) :
    Agree (bindings.reverse ++ ρs) (bindings.reverse ++ (root, argument) :: ρo) := by
  intro name
  rw [List.lookup_append, List.lookup_append]
  cases hlookup : bindings.reverse.lookup name with
  | some value => simp
  | none =>
    have hne : name ≠ root := by
      intro heq
      subst name
      obtain ⟨entry, hentry, hname⟩ := List.mem_map.mp hroot
      have h := List.lookup_eq_none_iff.mp hlookup entry (by simpa using hentry)
      simp [hname] at h
    have hneq : (name == root) = false := by simpa using hne
    simp [List.lookup, hneq, ha name]

theorem scoped_cons {env : Translate.Env} {ρs : Eval.Env N} (hs : Scoped m env ρs) (x : String)
    (b : Binding) (t : Ty) (w : Val N) :
    Scoped m (env.add { name := x, binding := b, type := t }) ((x, w) :: ρs) :=
  ⟨fun n => by
    rw [has_add, ← hs.1 n]
    simp only [List.lookup]
    by_cases hn : n = x
    · subst hn; simp
    · have h1 : (n == x) = false := by simpa using hn
      have h2 : (x == n) = false := by simpa using Ne.symm hn
      simp [h1, h2], hs.2.1.congr rfl, hs.2.2⟩

theorem scoped_bindings {m : Eval.Scope} {env : Translate.Env} {ρs : Eval.Env N}
    (hs : Scoped m env ρs) (bindings : Eval.Env N) (binding : Binding) (typeOf : String → Ty) :
    Scoped m
      (bindings.map Prod.fst |>.foldl (fun e n => e.add { name := n, binding, type := typeOf n }) env)
      (bindings.reverse ++ ρs) := by
  induction bindings generalizing env ρs with
  | nil => exact hs
  | cons entry bindings ih =>
    simp only [List.map_cons, List.foldl_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
    exact ih (scoped_cons m hs entry.1 binding (typeOf entry.1) entry.2)

omit [JSNumber N] [IR.Constants N] in
theorem callbackEnv_agree {ρs ρo : Eval.Env N} (ha : Agree ρs ρo)
    {p : Param} {argument : Val N} {source : Eval.Env N}
    (hsource : Eval.callbackEnv ρs p argument = some source) :
    ∃ output, Eval.callbackEnv ρo p argument = some output ∧ Agree source output := by
  cases hb : Eval.callbackBindings p argument with
  | none => simp [Eval.callbackEnv, hb] at hsource
  | some bindings =>
    rw [Eval.callbackEnv_of_bindings hb] at hsource
    cases hsource
    exact ⟨_, Eval.callbackEnv_of_bindings hb ρo, agree_bindings ha bindings⟩

/-- The output body runs after its projection lets have initialized the
same names as the callback parameter. -/
def PatternBodySim (ρs ρo : Eval.Env N) (p : Param)
    (body : Eval.Env N → Option (Val N)) (code : IR.Expr) : Prop :=
  ∀ argument bindings v, Eval.callbackBindings p argument = some bindings →
    IR.Expr.eval fs fuel (bindings.reverse ++ ρo) code = some v →
      (Eval.callbackEnv ρs p argument).bind body = some v

theorem patternBodySim_of {env : Translate.Env} {ρs ρo : Eval.Env N}
    {p : Param} {binding : Binding} {typeOf : String → Ty}
    {body : Eval.Env N → Option (Val N)} {code : IR.Expr}
    (hsim : RunSim (N := N) m fs fuel
      (p.boundNames.foldl (fun e n => e.add { name := n, binding, type := typeOf n }) env) body code)
    (ha : Agree ρs ρo) (hs : Scoped m env ρs) :
    PatternBodySim fs fuel ρs ρo p body code := by
  intro argument bindings v hb hv
  obtain ⟨output, houtput, hag⟩ := callbackEnv_agree ha (Eval.callbackEnv_of_bindings hb ρs)
  rw [Eval.callbackEnv_of_bindings hb ρo] at houtput
  cases houtput
  have hscope := scoped_bindings hs bindings binding typeOf
  rw [Eval.callbackBindings_names hb] at hscope
  have hbody := hsim _ _ v hag hscope hv
  simp [Eval.callbackEnv_of_bindings hb, hbody]

/-- A callback may use its last pattern name for the tuple argument. Its
last projection let shadows that argument before the body runs. -/
theorem patternBodySim_root_of {env : Translate.Env} {ρs ρo : Eval.Env N}
    {p : Param} {root : String} {binding : Binding} {typeOf : String → Ty}
    {body : Eval.Env N → Option (Val N)} {code : IR.Expr}
    (hsim : RunSim (N := N) m fs fuel
      (p.boundNames.foldl (fun e n => e.add { name := n, binding, type := typeOf n }) env) body code)
    (ha : Agree ρs ρo) (hs : Scoped m env ρs) (hroot : root ∈ p.boundNames) :
    ∀ argument bindings v, Eval.callbackBindings p argument = some bindings →
      IR.Expr.eval fs fuel (bindings.reverse ++ (root, argument) :: ρo) code = some v →
        (Eval.callbackEnv ρs p argument).bind body = some v := by
  intro argument bindings v hb hv
  have hnames := Eval.callbackBindings_names hb
  have hag := agree_bindings_shadow ha bindings root argument (by rwa [hnames])
  have hscope := scoped_bindings hs bindings binding typeOf
  rw [hnames] at hscope
  have hbody := hsim _ _ v hag hscope hv
  simp [Eval.callbackEnv_of_bindings hb, hbody]

/-- Tuple projections consume holes without binding them, and give each
name the value that IteratorBindingInitialization supplies. -/
theorem callbackTuplePlaces_sim {root : IR.Expr} {size : Nat} {ρo : Eval.Env N} {items : List (Val N)}
    (hroot : IR.Expr.eval fs fuel ρo root = some (.list items)) :
    ∀ (places : List (Option String)) (types : List Ty) (i : Nat) (values : List (Val N)),
      places.length ≤ types.length →
      IR.Expr.evalList fs fuel ρo ((tuplePlaces root size places types i).map (·.2.2)) = some values →
      Eval.placeBindings places (items.drop i) = ((tuplePlaces root size places types i).map (·.1)).zip values
  | [], _, i, values, _, h => by simp [tuplePlaces, Eval.placeBindings]
  | _ :: _, [], _, _, hl, _ => by simp at hl
  | none :: places, t :: types, i, values, hl, h => by
    simp only [tuplePlaces, Option.map_none, Option.toList_none, List.nil_append] at h ⊢
    simp only [Eval.placeBindings, Option.map_none, Option.toList_none, List.nil_append, List.tail_drop]
    exact callbackTuplePlaces_sim (size := size) hroot places types (i + 1) values (by simpa using hl) h
  | some name :: places, t :: types, i, values, hl, h => by
    simp only [tuplePlaces, Option.map_some, Option.toList_some, List.singleton_append, List.map_cons,
      IR.Expr.evalList] at h ⊢
    cases hw : IR.Expr.eval fs fuel ρo (.proj root i size) with
    | none => simp [hw] at h
    | some w =>
      cases hvalues : IR.Expr.evalList fs fuel ρo ((tuplePlaces root size places types (i + 1)).map (·.2.2)) with
      | none => simp [hw, hvalues] at h
      | some remaining =>
        simp only [hw, hvalues, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at h
        subst h
        have ih := callbackTuplePlaces_sim (size := size) hroot places types (i + 1) remaining
          (by simpa using hl) hvalues
        simp only [IR.Expr.eval, hroot, Option.bind_eq_bind, Option.bind_some] at hw
        simp only [Eval.placeBindings, Option.map_some, Option.toList_some, List.singleton_append,
          List.tail_drop, ih, List.zip_cons_cons]
        simp [List.headD_eq_head?_getD, List.head?_drop, hw]

/-- Tuple projections initialize the same names and values as the source
pattern. The body is checked in the environment after the projection lets. -/
theorem tuplePatternBodySim_of {env : Translate.Env} {ρs ρo ρread : Eval.Env N}
    {p : Param} {pattern : ArrayPattern} {root : IR.Expr} {types : List Ty} {size : Nat}
    {items values : List (Val N)} {body : Eval.Env N → Option (Val N)} {code : IR.Expr} {v : Val N}
    {binding : Binding} {typeOf : String → Ty}
    (hp : p.pattern = some pattern) (hr : pattern.rest = none)
    (hlen : pattern.elems.length ≤ types.length)
    (hroot : IR.Expr.eval fs fuel ρread root = some (.list items))
    (hreads : IR.Expr.evalList fs fuel ρread
      ((tuplePlaces root size pattern.elems types 0).map (·.2.2)) = some values)
    (hsim : RunSim (N := N) m fs fuel
      (p.boundNames.foldl (fun e n => e.add { name := n, binding, type := typeOf n }) env) body code)
    (ha : Agree ρs ρo) (hs : Scoped m env ρs)
    (hbody : IR.Expr.eval fs fuel
      ((((tuplePlaces root size pattern.elems types 0).map (·.1)).zip values).reverse ++ ρo) code = some v) :
    (Eval.callbackEnv ρs p (.list items)).bind body = some v := by
  have hplaces := callbackTuplePlaces_sim fs fuel hroot pattern.elems types 0 values hlen hreads
  have hb : Eval.callbackBindings p (.list items) =
      some (((tuplePlaces root size pattern.elems types 0).map (·.1)).zip values) := by
    simpa [Eval.callbackBindings, hp, Eval.iterValues, Eval.patternBindings, hr] using congrArg some hplaces
  exact patternBodySim_of m fs fuel hsim ha hs _ _ _ hb hbody

/-- The tuple-argument binding may remain below the projection lets because
the last pattern name shadows it in the body. -/
theorem tuplePatternBodySim_root_of {env : Translate.Env} {ρs ρo ρread : Eval.Env N}
    {p : Param} {pattern : ArrayPattern} {root : IR.Expr} {argName : String}
    {types : List Ty} {size : Nat} {items values : List (Val N)}
    {body : Eval.Env N → Option (Val N)} {code : IR.Expr} {v : Val N} {binding : Binding} {typeOf : String → Ty}
    (hp : p.pattern = some pattern) (hr : pattern.rest = none)
    (hlen : pattern.elems.length ≤ types.length) (hname : argName ∈ p.boundNames)
    (hroot : IR.Expr.eval fs fuel ρread root = some (.list items))
    (hreads : IR.Expr.evalList fs fuel ρread
      ((tuplePlaces root size pattern.elems types 0).map (·.2.2)) = some values)
    (hsim : RunSim (N := N) m fs fuel
      (p.boundNames.foldl (fun e n => e.add { name := n, binding, type := typeOf n }) env) body code)
    (ha : Agree ρs ρo) (hs : Scoped m env ρs)
    (hbody : IR.Expr.eval fs fuel
      ((((tuplePlaces root size pattern.elems types 0).map (·.1)).zip values).reverse ++
        (argName, .list items) :: ρo) code = some v) :
    (Eval.callbackEnv ρs p (.list items)).bind body = some v := by
  have hplaces := callbackTuplePlaces_sim fs fuel hroot pattern.elems types 0 values hlen hreads
  have hb : Eval.callbackBindings p (.list items) =
      some (((tuplePlaces root size pattern.elems types 0).map (·.1)).zip values) := by
    simpa [Eval.callbackBindings, hp, Eval.iterValues, Eval.patternBindings, hr] using congrArg some hplaces
  exact patternBodySim_root_of m fs fuel hsim ha hs hname _ _ _ hb hbody

omit [JSNumber N] in
theorem tuplePlaces_names {v : IR.Expr} {size : Nat} :
    ∀ (xs : List (Option String)) (tys : List Ty) (i : Nat), xs.length ≤ tys.length →
      (tuplePlaces v size xs tys i).map (·.1) = xs.filterMap id
  | [], _, _, _ => by simp [tuplePlaces]
  | _ :: _, [], _, hl => by simp at hl
  | none :: xs, _ :: ts, i, hl => by
    simp only [tuplePlaces, Option.map_none, Option.toList_none, List.nil_append]
    simpa using tuplePlaces_names (v := v) (size := size) xs ts (i + 1) (by simpa using hl)
  | some n :: xs, _ :: ts, i, hl => by
    simp [tuplePlaces, tuplePlaces_names (v := v) (size := size) xs ts (i + 1) (by simpa using hl)]


omit [JSNumber N] [IR.Constants N] in
theorem lookup_append_of_ne {root : String} {w : Val N} {ρo : Eval.Env N} :
    ∀ pre : Eval.Env N, (∀ x ∈ pre.map (·.1), x ≠ root) →
      (pre ++ (root, w) :: ρo).lookup root = some w
  | [], _ => by simp
  | (x, u) :: pre, h => by
    have hx : x ≠ root := h x (by simp)
    have ih := lookup_append_of_ne (w := w) (ρo := ρo) pre (fun y hy => h y (by simp [hy]))
    have : (root == x) = false := beq_eq_false_iff_ne.mpr (Ne.symm hx)
    rw [List.cons_append, List.lookup_cons, this]
    exact ih

/-- The projections of the reads of a pattern on the name `root` see only
`root`, so the lets before them do not change them. -/
theorem eval_proj_append {root : String} {w : Val N} {ρo pre : Eval.Env N} {i size : Nat}
    (h : ∀ x ∈ pre.map (·.1), x ≠ root) :
    IR.Expr.eval fs fuel (pre ++ (root, w) :: ρo) (.proj (.var root) i size) =
      IR.Expr.eval fs fuel ((root, w) :: ρo) (.proj (.var root) i size) := by
  simp only [IR.Expr.eval, lookup_append_of_ne pre h]
  simp [List.lookup]

/-- The lets of a pattern on the argument `root` evaluate the reads in the
scope of `root`, then the body with each name bound to its value. Every name
but the last is not `root`, so each read still sees the argument. -/
theorem eval_letsIn {root : String} {w : Val N} {ρo : Eval.Env N} {code : IR.Expr} {v : Val N} :
    ∀ (reads : List (String × Ty × IR.Expr)) (pre : Eval.Env N),
      (∀ r ∈ reads, ∃ i size, r.2.2 = .proj (.var root) i size) →
      (∀ x ∈ pre.map (·.1), x ≠ root) →
      (∀ x ∈ (reads.map (·.1)).dropLast, x ≠ root) →
      IR.Expr.eval fs fuel (pre ++ (root, w) :: ρo) (letsIn reads code) = some v →
      ∃ values, IR.Expr.evalList fs fuel ((root, w) :: ρo) (reads.map (·.2.2)) = some values ∧
        IR.Expr.eval fs fuel (((reads.map (·.1)).zip values).reverse ++ pre ++ (root, w) :: ρo) code =
          some v
  | [], pre, _, _, _, h => ⟨[], by simp [IR.Expr.evalList], by simpa [letsIn] using h⟩
  | (n, t, e) :: rs, pre, hr, hpre, hd, h => by
    obtain ⟨i, size, he⟩ := hr (n, t, e) (by simp)
    simp only at he
    simp only [letsIn, IR.Expr.eval] at h
    cases hx : IR.Expr.eval fs fuel (pre ++ (root, w) :: ρo) e with
    | none => simp [hx] at h
    | some x =>
      simp only [hx, Option.bind_eq_bind, Option.bind_some] at h
      have hx' : IR.Expr.eval fs fuel ((root, w) :: ρo) e = some x := by
        subst he; rw [← eval_proj_append fs fuel hpre]; exact hx
      cases rs with
      | nil =>
        refine ⟨[x], ?_, ?_⟩
        · simp [IR.Expr.evalList, hx']
        · simpa [letsIn] using h
      | cons r rs =>
        have hn : n ≠ root := hd n (by simp)
        obtain ⟨values, hl, hb⟩ := eval_letsIn (r :: rs) ((n, x) :: pre)
          (fun r' hr' => hr r' (by simp [hr']))
          (by intro y hy; simp only [List.map_cons, List.mem_cons] at hy
              rcases hy with rfl | hy
              · exact hn
              · exact hpre y hy)
          (fun y hy => hd y (by
            simp only [List.map_cons, List.dropLast_cons_cons] at hy ⊢
            exact List.mem_cons_of_mem _ hy))
          h
        refine ⟨x :: values, ?_, ?_⟩
        · generalize r :: rs = rs' at hl
          simp only [List.map_cons, IR.Expr.evalList, hx', hl]
          simp
        · simpa using hb

omit [JSNumber N] in
/-- Declaring the names of a pattern adds each in order: the names are new,
and no two are the same. -/
theorem declarePlaces_foldl {s : Span} {b : Binding} {quoted : Bool} :
    ∀ {env env' : Translate.Env} {reads : List (String × Ty × IR.Expr)} {ctx ctx' : Ctx},
      declarePlaces s b env reads quoted ctx = .ok env' ctx' →
      (∀ n ∈ reads.map (·.1), env.has n = false) ∧ (reads.map (·.1)).Nodup ∧
        env' = reads.foldl (fun e r => e.add { name := r.1, binding := b, type := r.2.1 }) env
  | env, env', [], ctx, ctx', h => by
    simp only [declarePlaces, pure_ok] at h
    obtain ⟨rfl, -⟩ := h
    simp
  | env, env', (n, t, e) :: reads, ctx, ctx', h => by
    simp only [declarePlaces, bind_ok] at h
    obtain ⟨env₁, s₁, hd, h⟩ := h
    obtain ⟨hn, rfl, -⟩ := declare_ok hd
    obtain ⟨hf, hnd, rfl⟩ := declarePlaces_foldl h
    refine ⟨?_, ?_, rfl⟩
    · intro x hx
      simp only [List.map_cons, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact hn
      · have := hf x hx
        rw [has_add] at this
        simp only [Bool.or_eq_false_iff] at this
        exact this.1
    · refine List.nodup_cons.mpr ⟨fun hm => ?_, hnd⟩
      have := hf n hm
      rw [has_add] at this
      simp at this

omit [JSNumber N] in
theorem foldl_reads_names {b : Binding} {typeOf : String → Ty} :
    ∀ (reads : List (String × Ty × IR.Expr)) (env : Translate.Env), (∀ r ∈ reads, typeOf r.1 = r.2.1) →
      reads.foldl (fun e r => e.add { name := r.1, binding := b, type := r.2.1 }) env =
        (reads.map (·.1)).foldl (fun e n => e.add { name := n, binding := b, type := typeOf n }) env
  | [], _, _ => rfl
  | r :: reads, env, h => by
    simp only [List.foldl_cons, List.map_cons]
    rw [h r (by simp)]
    exact foldl_reads_names reads _ (fun r' hr' => h r' (by simp [hr']))

omit [JSNumber N] in
theorem find_reads_of_nodup :
    ∀ (reads : List (String × Ty × IR.Expr)), (reads.map (·.1)).Nodup →
      ∀ r ∈ reads, reads.find? (·.1 == r.1) = some r
  | [], _, _, hr => by simp at hr
  | r' :: reads, hnd, r, hr => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [List.mem_cons] at hr
    rcases hr with rfl | hr
    · simp
    · have hne : (r'.1 == r.1) = false :=
        beq_eq_false_iff_ne.mpr fun he => hnd.1 (he ▸ List.mem_map_of_mem hr)
      simp [List.find?, hne, find_reads_of_nodup reads hnd.2 r hr]

/-- The callback `([a, b]) => body` on a tuple, as `fun x => let a := x.1;
let b := x.2; body`, where `x` is the last name of the pattern: the lets bind
what the interpreter binds from the argument. -/
theorem callbackSim_tuplePattern {env inner : Translate.Env} {ρs ρo : Eval.Env N}
    {p : Param} {pattern : ArrayPattern} {tys : List Ty} {root : String} {s : Span} {quoted : Bool}
    {ctx ctx' : Ctx} {body : Eval.Env N → Option (Val N)} {code : IR.Expr}
    (hp : p.pattern = some pattern) (hr : pattern.rest = none) (hlen : pattern.elems.length ≤ tys.length)
    (hlast : ((tuplePlaces (.var root) tys.length pattern.elems tys 0).map (·.1)).getLast? = some root)
    (hdecl : declarePlaces s .param env (tuplePlaces (.var root) tys.length pattern.elems tys 0) quoted ctx =
      .ok inner ctx')
    (hsim : RunSim (N := N) m fs fuel inner body code) (ha : Agree ρs ρo) (hs : Scoped m env ρs) :
    CallbackRunSim fs fuel ρs ρo p root body
      (letsIn (tuplePlaces (.var root) tys.length pattern.elems tys 0) code) := by
  intro w v hv
  have hproj : ∀ (xs : List (Option String)) (ts : List Ty) (i : Nat),
      ∀ r ∈ tuplePlaces (.var root) tys.length xs ts i, ∃ j size, r.2.2 = .proj (.var root) j size := by
    intro xs ts i
    induction xs generalizing ts i with
    | nil => simp [tuplePlaces]
    | cons x xs ih =>
      cases ts with
      | nil => simp [tuplePlaces]
      | cons t ts =>
        intro r hr
        simp only [tuplePlaces, List.mem_append] at hr
        rcases hr with hr | hr
        · cases x <;> simp at hr
          subst hr; exact ⟨_, _, rfl⟩
        · exact ih ts (i + 1) r hr
  have hp0 := hproj pattern.elems tys 0
  have hnames0 := tuplePlaces_names (v := .var root) (size := tys.length) pattern.elems tys 0 hlen
  generalize hreads : tuplePlaces (.var root) tys.length pattern.elems tys 0 = reads at hlast hdecl hp0 hnames0 hv ⊢
  have hdrop : ∀ x ∈ (reads.map (·.1)).dropLast, x ≠ root := by
    obtain ⟨-, hnd, -⟩ := declarePlaces_foldl hdecl
    intro x hx he
    subst he
    have hne : reads.map (·.1) ≠ [] := by intro h0; simp [h0] at hlast
    have hsplit := List.dropLast_concat_getLast hne
    rw [List.getLast?_eq_some_getLast hne] at hlast
    simp only [Option.some.injEq] at hlast
    rw [hlast] at hsplit
    rw [← hsplit] at hnd
    exact (List.nodup_append.mp hnd).2.2 _ hx _ (by simp) rfl
  obtain ⟨values, hl, hb⟩ := eval_letsIn fs fuel reads [] hp0 (by simp) hdrop (by simpa using hv)
  -- The first read is a projection of the argument, so the argument is a list.
  obtain ⟨items, rfl⟩ : ∃ items, w = .list items := by
    cases hr0 : reads with
    | nil => simp [hr0] at hlast
    | cons r rs =>
      obtain ⟨j, size, hj⟩ := hp0 r (by rw [hr0]; simp)
      rw [hr0] at hl
      simp only [List.map_cons, IR.Expr.evalList, hj, IR.Expr.eval] at hl
      cases w <;> simp [List.lookup] at hl
      exact ⟨_, rfl⟩
  obtain ⟨-, hnd, rfl⟩ := declarePlaces_foldl hdecl
  have hnames : reads.map (·.1) = p.boundNames := by
    rw [hnames0]
    simp [Param.boundNames, hp, ArrayPattern.names, hr]
  let typeOf : String → Ty := fun n => ((reads.find? (·.1 == n)).map (·.2.1)).getD .number
  have hsim' : RunSim (N := N) m fs fuel
      (p.boundNames.foldl (fun e n => e.add { name := n, binding := .param, type := typeOf n }) env) body code := by
    rw [← hnames, ← foldl_reads_names reads env (fun r hr => by simp [typeOf, find_reads_of_nodup reads hnd r hr])]
    exact hsim
  have hroot : root ∈ p.boundNames := by
    rw [← hnames]; exact List.mem_of_getLast? hlast
  subst hreads
  have := tuplePatternBodySim_root_of m fs fuel (ρread := (root, .list items) :: ρo) (root := .var root)
    (argName := root) (size := tys.length) (items := items) hp hr hlen hroot (by simp [IR.Expr.eval, List.lookup]) hl hsim' ha hs
    (by simpa using hb)
  simpa using this

theorem bodySim_of {env : Translate.Env} {ρs ρo : Eval.Env N} {x : String} {b : Binding} {t : Ty}
    {body : Eval.Env N → Option (Val N)} {code : IR.Expr}
    (hsim : RunSim (N := N) m fs fuel (env.add { name := x, binding := b, type := t }) body code)
    (ha : Agree ρs ρo) (hs : Scoped m env ρs) : BodyRunSim fs fuel ρs ρo x body code := by
  let p : Param := { span := noSpan, name := x, type := none }
  have hpattern := patternBodySim_of m fs fuel (p := p) (binding := b)
    (typeOf := fun _ => t) hsim ha hs
  intro w v hv
  have h := hpattern w [(x, w)] v rfl (by simpa using hv)
  simpa [Eval.callbackEnv, Eval.callbackBindings, p] using h

/-- The body of a callback of `map` that reads the index means what the
interpreter gives it, for every value of the element `x` and the index `i`. -/
def BodySimIdx (ρs ρo : Eval.Env N) (x i : String) (body : Expr) (code : IR.Expr) : Prop :=
  ∀ w k v, IR.Expr.eval fs fuel ((x, w) :: (i, .num k) :: ρo) code = some v →
    Eval.eval m fuel ((x, w) :: (i, .num k) :: ρs) body = some v

theorem bodySimIdx_of {env : Translate.Env} {ρs ρo : Eval.Env N} {x i : String} {elem : Ty}
    {body : Expr} {code : IR.Expr}
    (hsim : Sim (N := N) m fs fuel ((env.add { name := i, binding := .param, type := .number }).add
      { name := x, binding := .param, type := elem }) body code)
    (ha : Agree ρs ρo) (hs : Scoped m env ρs) : BodySimIdx m fs fuel ρs ρo x i body code := by
  intro w k v hv
  exact hsim _ _ v (agree_cons (agree_cons ha i _) x w)
    (scoped_cons m (scoped_cons m hs i .param .number _) x .param elem w) hv

/-- The body of a callback of `map` that reads the index, when its element
parameter is `p` in the source and `x` in the output. -/
def CallbackSimIdx (ρs ρo : Eval.Env N) (p : Param) (x i : String) (body : Expr) (code : IR.Expr) : Prop :=
  ∀ w k v, IR.Expr.eval fs fuel ((x, w) :: (i, .num k) :: ρo) code = some v →
    (Eval.callbackEnv ((i, .num k) :: ρs) p w).bind (fun inner => Eval.eval m fuel inner body) = some v

theorem callbackSimIdx_named {ρs ρo : Eval.Env N} {p : Param} {i : String} {body : Expr} {code : IR.Expr}
    (hp : p.pattern = none) (hb : BodySimIdx m fs fuel ρs ρo p.name i body code) :
    CallbackSimIdx m fs fuel ρs ρo p p.name i body code := by
  intro w k v hv
  simp [callbackEnv_named hp, hb w k v hv]

theorem evalMapIdx_sim {ρs ρo : Eval.Env N} {p : Param} {x i : String} {body : Expr} {code : IR.Expr}
    (hb : CallbackSimIdx m fs fuel ρs ρo p x i body code) :
    ∀ xs start vs, IR.Expr.evalMapIdx fs fuel ρo x i code start xs = some vs →
      Eval.evalMapIdx m fuel ρs p i body start xs = some vs := by
  intro xs start
  simp only [IR.Expr.evalMapIdx, Eval.evalMapIdx, ArrayCallback.map]
  apply ArrayCallback.collect_refines
  intro index w
  apply Callback.ResultRefines.map
  intro v hv
  apply evalCallback_of_eval m fuel
  have h := hb w (JSNumber.ofSafeInt index) v (by simpa [IR.Expr.evalCallback] using hv)
  simpa [Eval.bindCallbackArgs, Eval.callbackName, Eval.callbackBindings, Eval.callbackEnv,
    List.reverse_append, Option.bind_assoc] using h

/-- The element parameter of a callback, a name or a tuple pattern: its
names are new in the scope, and the output's parameter with the reads binds
what the interpreter binds from the argument. -/
theorem declareCallbackParam_sound {env inner : Translate.Env} {p : Param} {elem : Ty} {ctx ctx' : Ctx}
    {x : String} {reads : List (String × Ty × IR.Expr)}
    {body : Eval.Env N → Option (Val N)} {code : IR.Expr}
    (h : declareCallbackParam env p elem ctx = .ok (inner, x, reads) ctx')
    (hsim : RunSim (N := N) m fs fuel inner body code) :
    (∀ n ∈ p.boundNames, env.has n = false) ∧
      ∀ ρs ρo : Eval.Env N, Agree ρs ρo → Scoped m env ρs →
        CallbackRunSim fs fuel ρs ρo p x body (letsIn reads code) := by
  cases hpp : p.pattern with
  | none =>
    simp only [declareCallbackParam, hpp, bind_ok, pure_ok] at h
    obtain ⟨e, s₁, hd, he, -⟩ := h
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    obtain ⟨hn, rfl, -⟩ := declare_ok hd
    refine ⟨by simp [Param.boundNames, hpp, hn], fun ρs ρo ha hs => ?_⟩
    simpa [letsIn] using callbackSim_named fs fuel hpp (bodySim_of m fs fuel hsim ha hs)
  | some pattern =>
    simp only [declareCallbackParam, hpp, bind_ok, orReject_ok, ite_state] at h
    obtain ⟨tys, s₅, ⟨htys, rfl⟩, h⟩ := h
    split at h
    · simp only [bind_ok] at h
      obtain ⟨_, _, hrj, -⟩ := h
      exact absurd hrj (reject_ne_ok _ _ _ _ _)
    rename_i hrest
    have hr : pattern.rest = none := by simpa using hrest
    split at h
    · rename_i hlen
      simp only [bind_ok, orReject_ok, pure_ok] at h
      obtain ⟨_, _, ⟨-, rfl⟩, _, _, ⟨-, rfl⟩, root, s₆, ⟨hroot, rfl⟩, e, s₇, hdecl, he, -⟩ := h
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl, rfl⟩ := he
      refine ⟨?_, fun ρs ρo ha hs => callbackSim_tuplePattern m fs fuel hpp hr hlen
        (by rw [tuplePlaces_names _ _ _ hlen]; exact hroot) hdecl hsim ha hs⟩
      obtain ⟨hf, -, -⟩ := declarePlaces_foldl hdecl
      intro n hn
      apply hf
      rw [tuplePlaces_names _ _ _ hlen]
      simpa [Param.boundNames, hpp, ArrayPattern.names, hr] using hn
    · simp only [bind_ok, pure_ok] at h
      obtain ⟨_, _, ⟨-, rfl⟩, _, _, hrj, -⟩ := h
      exact absurd hrj (reject_ne_ok _ _ _ _ _)

omit [JSNumber N] in
theorem indexedCallbackOf_some {method : IR.ListMethod} {args : List Expr} {p q : Param} {body : Expr}
    (h : indexedCallbackOf method args = some (p, q, body)) :
    method = .map ∧ q.pattern = none ∧ ∃ sa par, args = [.arrow sa par [p, q] body] := by
  unfold indexedCallbackOf at h
  split at h
  · split at h
    · cases h; rename_i hq; simp only [Option.isNone_iff_eq_none] at hq
      exact ⟨rfl, hq, _, _, rfl⟩
    · cases h
  · cases h

omit [JSNumber N] in
theorem listMethod?_ne_mapIdx {name : String} {method : IR.ListMethod} (h : listMethod? name = some method)
    (i : String) : method ≠ .mapIdx i := by
  unfold listMethod? at h
  intro hm; subst hm
  repeat' split at h
  all_goals simp at h

omit [JSNumber N] in
theorem listMethod?_ne_sortWith {name : String} {method : IR.ListMethod} (h : listMethod? name = some method)
    (o : String) : method ≠ .sortWith o := by
  unfold listMethod? at h
  intro hm; subst hm
  repeat' split at h
  all_goals simp at h

omit [JSNumber N] in
theorem listMethod?_map {name : String} (h : listMethod? name = some .map) : name = "map" := by
  unfold listMethod? at h
  repeat' split at h
  all_goals first | (simp at h; done) | simp_all

omit [JSNumber N] in
theorem callbackOf_some {args : List Expr} {p : Param} {body : Expr}
    (h : callbackOf args = some (p, body)) : ∃ sa par, args = [.arrow sa par [p] body] := by
  unfold callbackOf at h
  split at h
  · cases h; exact ⟨_, _, rfl⟩
  · cases h

theorem translateArrayMethod_expression_sound {F : Nat}
    (ihE : ∀ env exp e ctx c ctx', translateExpr F env exp e ctx = .ok c ctx' →
      Sim (N := N) m fs fuel env e c.code)
    {env : Translate.Env} {exp : Option Ty} {s : Span} {recv : Expr} {method : IR.ListMethod}
    {args : List Expr} {ctx ctx' : Ctx} {c : Code}
    (hblock : blockCallbackOf args = none)
    (h : translateArrayMethod (F + 1) env exp s recv method args ctx = .ok c ctx')
    {sp : Span} {name : String} (hname : listMethod? name = some method) :
    Sim (N := N) m fs fuel env (.call s (.member sp recv name) args) c.code := by
  cases hidx : indexedCallbackOf method args with
  | some t =>
    obtain ⟨p, q, body⟩ := t
    obtain ⟨rfl, hqp, sa, par, rfl⟩ := indexedCallbackOf_some hidx
    have hn : name = "map" := listMethod?_map hname
    subst hn
    simp only [translateArrayMethod, hblock, hidx] at h
    split at h
    · simp at h
    rename_i hr
    simp only [pure_bind, bind_ok, orReject_ok] at h
    obtain ⟨xs, s₂, hxs, elem, s₃, ⟨helem, rfl⟩, -, s₄, -, -, s₅, -, withIndex, s₆, hd1, ⟨inner, x, reads⟩, s₇,
      hd2, b, s₈, hb, type, s₉, -, h⟩ := h
    simp only [pure_ok] at h
    obtain ⟨rfl, -⟩ := h
    obtain ⟨-, rfl, -⟩ := declare_ok hd1
    have hbody : Sim (N := N) m fs fuel _ body b.value := fun ρs ρo w ha hs hw =>
      ihE _ _ _ _ _ _ hb ρs ρo w ha hs (by rwa [eval_value] at hw)
    obtain ⟨hnew, hcb⟩ := declareCallbackParam_sound m fs fuel hd2 hbody
    -- The names of the element are new where the index is declared, so the
    -- index is not one of them.
    have hpq : p.boundNames.contains q.name = false := by
      cases hc : p.boundNames.contains q.name
      · rfl
      · have := hnew q.name (by simpa using hc)
        rw [has_add] at this; simp at this
    intro ρs ρo v ha hs hv
    obtain ⟨items, hitems, hval⟩ := out_listMethod fs fuel hv
    rw [← outMethodVal_lambda fs fuel (.mapIdx q.name) ρo x _ items rfl] at hval
    rw [eval_value] at hitems
    have hrecv := ihE _ _ _ _ _ _ hxs ρs ρo _ ha hs hitems
    rw [eval_mapIdx m fuel _ _ _ _ _ _ _ _ (by simpa using hr) hqp hpq, hrecv]
    simp only [outMethodVal] at hval
    simp only [Option.bind_some, methodVal]
    have hidx' : CallbackSimIdx m fs fuel ρs ρo p x q.name body (letsIn reads b.value) := fun w k v hv =>
      hcb ((q.name, .num k) :: ρs) ((q.name, .num k) :: ρo) (agree_cons ha _ _)
        (scoped_cons m hs q.name .param .number (.num k)) w v hv
    cases hr2 : IR.Expr.evalMapIdx fs fuel ρo x q.name (letsIn reads b.value) 0 items <;> simp [hr2] at hval
    simp [evalMapIdx_sim m fs fuel hidx' items 0 _ hr2, hval]
  | none =>
    simp only [translateArrayMethod, hblock, hidx, pure_bind, bind_ok, orReject_ok] at h
    obtain ⟨⟨p, body⟩, s₁, ⟨hcb, rfl⟩, h⟩ := h
    obtain ⟨sa, par, rfl⟩ := callbackOf_some hcb
    simp only [ite_state] at h
    split at h
    · simp at h
    rename_i hr
    simp only [bind_ok, orReject_ok] at h
    obtain ⟨xs, s₂, hxs, elem, s₃, ⟨helem, rfl⟩, -, s₄, -, h⟩ := h
    obtain ⟨⟨inner, x, reads⟩, s₅, hd, b, s₆, hb, type, s₇, -, h⟩ := h
    simp only [pure_ok] at h
    obtain ⟨rfl, -⟩ := h
    have hbody : Sim (N := N) m fs fuel _ body b.value := fun ρs ρo w ha hs hw =>
      ihE _ _ _ _ _ _ hb ρs ρo w ha hs (by rwa [eval_value] at hw)
    obtain ⟨-, hcb⟩ := declareCallbackParam_sound m fs fuel hd hbody
    intro ρs ρo v ha hs hv
    obtain ⟨items, hitems, hval⟩ := out_listMethod fs fuel hv
    have hparams : [(0, x)] = IR.callbackParameters x method := by
      have hi := listMethod?_ne_mapIdx hname
      have hs' := listMethod?_ne_sortWith hname
      cases method <;> simp_all [IR.callbackParameters]
    rw [← outMethodVal_lambda fs fuel method ρo x _ items (by simpa using hparams)] at hval
    rw [eval_value] at hitems
    have hrecv := ihE _ _ _ _ _ _ hxs ρs ρo _ ha hs hitems
    rw [eval_arrayMethod m fuel _ _ _ _ _ _ _ _ _ hname (by simpa using hr), hrecv]
    exact methodVal_sim m fs fuel (hcb ρs ρo ha hs) method (listMethod?_ne_mapIdx hname)
      (listMethod?_ne_sortWith hname) items v hval

/-! ### `reduce` -/

/-- The body of the callback of `reduce` means what the interpreter gives it,
for every value so far `a` and every element `x`. -/
def BodySim2 (ρs ρo : Eval.Env N) (a x : String) (body : Expr) (code : IR.Expr) : Prop :=
  ∀ u w v, IR.Expr.eval fs fuel ((x, w) :: (a, u) :: ρo) code = some v →
    Eval.eval m fuel ((x, w) :: (a, u) :: ρs) body = some v

theorem bodySim2_of {env : Translate.Env} {ρs ρo : Eval.Env N} {a x : String} {ta tx : Ty}
    {body : Expr} {code : IR.Expr}
    (hsim : Sim (N := N) m fs fuel ((env.add { name := a, binding := .param, type := ta }).add
      { name := x, binding := .param, type := tx }) body code)
    (ha : Agree ρs ρo) (hs : Scoped m env ρs) : BodySim2 m fs fuel ρs ρo a x body code := by
  intro u w v hv
  exact hsim _ _ v (agree_cons (agree_cons ha a _) x w)
    (scoped_cons m (scoped_cons m hs a .param ta _) x .param tx w) hv

/-- The body of the callback of `reduce`, when its element parameter is `p`
in the source and `x` in the output. -/
def CallbackSim2 (ρs ρo : Eval.Env N) (a : String) (p : Param) (x : String) (body : Expr) (code : IR.Expr) :
    Prop :=
  ∀ u w v, IR.Expr.eval fs fuel ((x, w) :: (a, u) :: ρo) code = some v →
    (Eval.callbackEnv ((a, u) :: ρs) p w).bind (fun inner => Eval.eval m fuel inner body) = some v

theorem callbackSim2_named {ρs ρo : Eval.Env N} {a : String} {p : Param} {body : Expr} {code : IR.Expr}
    (hp : p.pattern = none) (hb : BodySim2 m fs fuel ρs ρo a p.name body code) :
    CallbackSim2 m fs fuel ρs ρo a p p.name body code := by
  intro u w v hv
  simp [callbackEnv_named hp, hb u w v hv]

theorem callbackApply2_refines {ρs ρo : Eval.Env N} {a x : String} {p : Param}
    {body : Expr} {code : IR.Expr}
    (hb : CallbackSim2 m fs fuel ρs ρo a p x body code) :
    Callback.Refines (IR.Expr.evalCallback fs fuel ρo [(0, a), (1, x)] code)
      (Eval.evalCallback m fuel ρs [(0, Eval.callbackName a), (1, p)] body) := by
  intro args v hv
  apply evalCallback_of_eval m fuel
  have h := hb (args[0]?.getD .undefined) (args[1]?.getD .undefined) v
    (by simpa [IR.Expr.evalCallback] using hv)
  simpa [Eval.bindCallbackArgs, Eval.callbackName, Eval.callbackBindings, Eval.callbackEnv,
    List.reverse_append, Option.bind_assoc] using h

theorem evalReduce_sim {ρs ρo : Eval.Env N} {a : String} {p : Param} {x : String} {body : Expr}
    {code : IR.Expr} (hb : CallbackSim2 m fs fuel ρs ρo a p x body code) :
    ∀ xs u r, IR.Expr.evalReduce fs fuel ρo a x code u xs = some r →
      Eval.evalReduce m fuel ρs a p body u xs = some r := by
  intro xs u
  simp only [IR.Expr.evalReduce, Eval.evalReduce]
  exact ArrayCallback.reduce_refines (callbackApply2_refines m fs fuel hb) _ u xs

omit [JSNumber N] in
theorem reducerOf_some {args : List Expr} {a p : Param} {body init : Expr}
    (h : reducerOf args = some (a, p, body, init)) :
    a.pattern = none ∧ ∃ sa par, args = [.arrow sa par [a, p] body, init] := by
  unfold reducerOf at h
  split at h
  · split at h
    · cases h; rename_i ha; simp only [Option.isNone_iff_eq_none] at ha
      exact ⟨ha, _, _, rfl⟩
    · cases h
  · cases h

omit [IR.Constants N] in
/-- `xs.reduce((a, x) => e, init)`: the interpreter evaluates the array, then
the initial value, then the callback on each element. -/
theorem eval_reduce (sp sp' sa : Span) (par : Bool) (recv : Expr) (a p : Param) (body init : Expr)
    (hpa : a.pattern = none) (hap : p.boundNames.contains a.name = false) (hr : recv.namesGlobal = false)
    (ρ : Eval.Env N) :
    Eval.eval m fuel ρ (.call sp (.member sp' recv "reduce") [.arrow sa par [a, p] body, init]) =
      (Eval.eval m fuel ρ recv).bind fun
        | .list items => (Eval.eval m fuel ρ init).bind fun v =>
            Eval.evalReduce m fuel ρ a.name p body v items
        | _ => none := by
  have hrM : ∀ s, recv ≠ .ident s "Math" := by
    intro s h; subst h; simp [Expr.namesGlobal] at hr
  have hrO : ∀ s, recv ≠ .ident s "Object" := by
    intro s h; subst h; simp [Expr.namesGlobal] at hr
  have hrD : ∀ s, recv ≠ .ident s "Date" := by
    intro s h; subst h; simp [Expr.namesGlobal] at hr
  have hj : ∀ s, recv ≠ .ident s "JSON" := by
    intro s h; subst h; simp [Expr.namesGlobal] at hr
  rw [Eval.eval]
  · simp only [hpa, hap, Option.isSome_none, Bool.false_or, Bool.false_eq_true, if_false]
    generalize Eval.eval m fuel ρ recv = r
    cases r with
    | none => rfl
    | some w => cases w <;> simp [Option.bind_eq_bind]
  all_goals first | exact hrM | exact hrD | exact hj

theorem translateReduce_sound {F : Nat}
    (ihE : ∀ env exp e ctx c ctx', translateExpr F env exp e ctx = .ok c ctx' →
      Sim (N := N) m fs fuel env e c.code)
    {env : Translate.Env} {exp : Option Ty} {s : Span} {recv : Expr} {args : List Expr}
    {ctx ctx' : Ctx} {c : Code}
    (h : translateReduce (F + 1) env exp s recv args ctx = .ok c ctx') {sp : Span} :
    Sim (N := N) m fs fuel env (.call s (.member sp recv "reduce") args) c.code := by
  simp only [translateReduce, bind_ok, orReject_ok] at h
  obtain ⟨⟨a, p, body, init⟩, s₁, ⟨hcb, rfl⟩, h⟩ := h
  obtain ⟨hpa, sa, par, rfl⟩ := reducerOf_some hcb
  simp only [ite_state] at h
  split at h
  · simp only [bind_ok, reject_ne_ok, false_and, exists_false] at h
  rename_i hnn
  simp only [pure_bind, bind_ok, orReject_ok] at h
  obtain ⟨xs, s₂, hxs, elem, s₃, ⟨-, rfl⟩, i, s₄, hi, h⟩ := h
  simp only [ite_state] at h
  split at h
  · simp only [bind_ok, reject_ne_ok, false_and, exists_false] at h
  simp only [bind_ok] at h
  obtain ⟨-, s₅, -, -, s₆, -, withAcc, s₇, hdA, ⟨inner, x, reads⟩, s₈, hdP, b, s₉, hb, h⟩ := h
  simp only [ite_state] at h
  split at h
  · simp only [pure_ok] at h
    obtain ⟨rfl, -⟩ := h
    obtain ⟨-, rfl, -⟩ := declare_ok hdA
    have hbody : Sim (N := N) m fs fuel _ body b.value := fun ρs ρo w ha hs hw =>
      ihE _ _ _ _ _ _ hb ρs ρo w ha hs (by rwa [eval_value] at hw)
    obtain ⟨hnew, hcb⟩ := declareCallbackParam_sound m fs fuel hdP hbody
    -- The two parameters have different names, as the spec needs.
    have hap : p.boundNames.contains a.name = false := by
      cases hc : p.boundNames.contains a.name
      · rfl
      · have := hnew a.name (by simpa using hc)
        rw [has_add] at this; simp at this
    intro ρs ρo v ha hs hv
    simp only [IR.Expr.eval] at hv
    cases hx : IR.Expr.eval fs fuel ρo xs.value with
    | none => simp [hx] at hv
    | some w =>
      cases w with
      | list items =>
        cases hinit : IR.Expr.eval fs fuel ρo i.value with
        | none => simp [hx, hinit] at hv
        | some u =>
          simp only [hx, hinit, Option.bind_eq_bind, Option.bind_some] at hv
          rw [eval_value] at hx hinit
          have hrecv := ihE _ _ _ _ _ _ hxs ρs ρo _ ha hs hx
          have hini := ihE _ _ _ _ _ _ hi ρs ρo _ ha hs hinit
          rw [eval_reduce m fuel _ _ _ _ _ _ _ _ _ hpa hap (by simpa using hnn), hrecv]
          simp only [Option.bind_some, hini]
          apply evalReduce_sim m fs fuel (fun u w v hv => hcb ((a.name, u) :: ρs) ((a.name, u) :: ρo)
            (agree_cons ha _ _) (scoped_cons m hs a.name .param _ u) w v hv) items u v
          simpa [ArrayCallback.run, ArrayCallback.reduce, IR.Expr.evalReduce,
            IR.Expr.evalCallback, IR.Expr.evalLambda, tolean.IR.Lambda.applyBound, tolean.IR.Lambda.bind,
            Eval.arrayCallbackModel] using hv
      | _ => simp [hx] at hv
  · simp only [bind_ok, reject_ne_ok, false_and, exists_false] at h


/-! ### Sorting -/

/-- The comparator of the output gives a sign only where the interpreter's
gives the same one, for every pair of elements. -/
theorem evalCompare_sim {ρs ρo : Eval.Env N} {a x : String} {body : Expr} {code : IR.Expr}
    (hb : BodySim2 m fs fuel ρs ρo a x body code) (w u : Val N) (o : Ordering)
    (h : IR.Expr.evalCompare fs fuel ρo x a code w u = some o) :
    Eval.evalCompare m fuel ρs x a body w u = some o := by
  have hc : Callback.Refines
      (IR.Expr.evalCallback fs fuel ρo [(1, a), (0, x)] code)
      (Eval.evalCallback m fuel ρs [(1, Eval.callbackName a), (0, Eval.callbackName x)] body) := by
    intro args v hv
    apply evalCallback_of_eval m fuel
    have h := hb (args[1]?.getD .undefined) (args[0]?.getD .undefined) v
      (by simpa [IR.Expr.evalCallback] using hv)
    simpa [Eval.bindCallbackArgs, Eval.callbackName, Eval.callbackBindings,
      List.reverse_append, Option.bind_assoc] using h
  simp only [IR.Expr.evalCompare, Eval.evalCompare] at h ⊢
  exact ArrayCallback.compare_refines hc _ _ (w, u) o h

omit [JSNumber N] in
/-- `List.all` reads its test only on the elements. -/
theorem all_congr_mem {α : Type} {l : List α} {p q : α → Bool} (h : ∀ a ∈ l, p a = q a) :
    l.all p = l.all q := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.all_cons, h x List.mem_cons_self, ih (fun a ha => h a (List.mem_cons_of_mem _ ha))]

omit [JSNumber N] in
/-- `consistentOn` reads the comparator only on the elements. -/
theorem consistentOn_congr {α : Type} {c₁ c₂ : α → α → Option Ordering} {items : List α}
    (h : ∀ x ∈ items, ∀ y ∈ items, c₁ x y = c₂ x y) : Eval.consistentOn c₁ items = Eval.consistentOn c₂ items := by
  unfold Eval.consistentOn
  refine all_congr_mem fun a ha => all_congr_mem fun b hb => ?_
  have hin : (items.all fun c => !(c₁ a b != some .gt && c₁ b c != some .gt) || c₁ a c != some .gt) =
      (items.all fun c => !(c₂ a b != some .gt && c₂ b c != some .gt) || c₂ a c != some .gt) :=
    all_congr_mem fun c hc => by rw [h a ha b hb, h b hb c hc, h a ha c hc]
  rw [hin, h a ha b hb, h b hb a ha]

omit [JSNumber N] in
/-- A sort gives a value only where the interpreter's sort gives the same
one, when each sign of the first comparator on the elements is a sign of the
second. -/
theorem sortValues_sim {α : Type} {c₁ c₂ : α → α → Option Ordering} {items ys : List α}
    (hc : ∀ x ∈ items, ∀ y ∈ items, ∀ o, c₁ x y = some o → c₂ x y = some o)
    (h : Eval.sortValues c₁ items = some ys) : Eval.sortValues c₂ items = some ys := by
  unfold Eval.sortValues at h ⊢
  split at h
  · rename_i hcons
    cases h
    -- A consistent comparator gives a sign for every pair, so the two agree
    -- on the elements.
    have hsome : ∀ x ∈ items, ∀ y ∈ items, (c₁ x y).isSome = true := by
      intro x hx y hy
      unfold Eval.consistentOn at hcons
      rw [List.all_eq_true] at hcons
      have := hcons x hx
      rw [List.all_eq_true] at this
      have := this y hy
      simp only [Bool.and_eq_true] at this
      exact this.1.1
    have heq : ∀ x ∈ items, ∀ y ∈ items, c₁ x y = c₂ x y := by
      intro x hx y hy
      have hs := hsome x hx y hy
      cases h1 : c₁ x y with
      | none => rw [h1] at hs; cases hs
      | some o => exact (hc x hx y hy o h1).symm
    rw [← consistentOn_congr heq, if_pos hcons]
    have hm := List.map_mergeSort (f := id) (l := items) (r := fun a b => c₁ a b != some .gt)
      (s := fun a b => c₂ a b != some .gt) (fun a ha b hb => by
        show (c₁ a b != some .gt) = (c₂ a b != some .gt)
        rw [heq a ha b hb])
    simp only [List.map_id] at hm
    rw [hm]
  · cases h

omit [IR.Constants N] in
/-- `xs.toSorted((a, b) => e)` and `[...xs].sort((a, b) => e)`, from the value of
the array. -/
theorem eval_sort (sp sp' sa : Span) (par : Bool) (recv : Expr) (method : String) (p q : Param)
    (body : Expr) (hm : method = "toSorted" ∨ (method = "sort" ∧ recv.isArrayLiteral = true))
    (hr : recv.namesGlobal = false) (hp : p.pattern = none) (hq : q.pattern = none) (hpq : p.name ≠ q.name)
    (ρ : Eval.Env N) :
    Eval.eval m fuel ρ (.call sp (.member sp' recv method) [.arrow sa par [p, q] body]) =
      (Eval.eval m fuel ρ recv).bind fun
        | .list items => methodVal m fuel (.sortWith q.name) ρ p body items
        | _ => none := by
  have hr' : ∀ s, recv ≠ .ident s "Number" := by
    intro s h; subst h; simp [Expr.namesGlobal] at hr
  have hrM : ∀ s, recv ≠ .ident s "Math" := by
    intro s h; subst h; simp [Expr.namesGlobal] at hr
  have hrO : ∀ s, recv ≠ .ident s "Object" := by
    intro s h; subst h; simp [Expr.namesGlobal] at hr
  have hrD : ∀ s, recv ≠ .ident s "Date" := by
    intro s h; subst h; simp [Expr.namesGlobal] at hr
  have hj : ∀ s, recv ≠ .ident s "JSON" := by
    intro s h; subst h; simp [Expr.namesGlobal] at hr
  rcases hm with rfl | ⟨rfl, hlit⟩
  all_goals
    generalize hR : Eval.eval m fuel ρ recv = r
    rw [Eval.eval]
    · have hc : p.boundNames.contains q.name = false := by simp [Param.boundNames, hp, Ne.symm hpq]
      simp only [hq, hp, hc, Option.isSome_none, Bool.false_or, Bool.false_eq_true, ↓reduceIte, hR]
      cases r with
      | none => simp
      | some v => cases v <;> simp_all [methodVal]
    all_goals first | exact hr' | exact hrM | exact hrD | decide | (intro s h; intros; exact absurd h (hrO s)) | (intro s h; intros; exact absurd h (hj s))

omit [JSNumber N] in
theorem sortOf_some {callee recv : Expr} {method : String} (h : sortOf callee = some (recv, method)) :
    ∃ sp, callee = .member sp recv method ∧ (method = "toSorted" ∨ method = "sort") := by
  unfold sortOf at h
  split at h <;> simp at h
  all_goals obtain ⟨rfl, rfl⟩ := h
  all_goals exact ⟨_, rfl, by simp⟩

omit [JSNumber N] in
theorem checkNamedParam_ok {p : Param} {s s' : Ctx} {u : Unit} (h : checkNamedParam p s = .ok u s') :
    p.pattern = none := by
  unfold checkNamedParam at h
  cases hp : p.pattern with
  | none => rfl
  | some _ => simp [hp] at h

theorem translateSort_sound {F : Nat}
    (ihE : ∀ env exp e ctx c ctx', translateExpr F env exp e ctx = .ok c ctx' →
      Sim (N := N) m fs fuel env e c.code)
    {env : Translate.Env} {s : Span} {recv : Expr} {method : String} {args : List Expr}
    {ctx ctx' : Ctx} {c : Code}
    (h : translateSort (F + 1) env s recv method args ctx = .ok c ctx')
    (hmethod : method = "toSorted" ∨ method = "sort") {sp : Span} :
    Sim (N := N) m fs fuel env (.call s (.member sp recv method) args) c.code := by
  simp only [translateSort] at h
  split at h
  rotate_left
  · simp at h
  rename_i sa par p q body
  obtain ⟨u₀, s₀, hcp, h⟩ := bind_ok.mp h
  obtain ⟨u₁, s₀', hcq, h⟩ := bind_ok.mp h
  have hpp := checkNamedParam_ok hcp
  have hqp := checkNamedParam_ok hcq
  simp only [ite_state] at h
  split at h
  · simp at h
  rename_i hsortlit
  simp only [pure_bind, bind_ok, requireFeature_ok, ite_state] at h
  obtain ⟨-, s₁, -, h⟩ := h
  split at h
  · simp only [bind_ok, reject_ne_ok, false_and, exists_false] at h
  rename_i hr
  simp only [bind_ok, orReject_ok, ite_state] at h
  obtain ⟨xs, s₂, hxs, elem, s₃, ⟨-, rfl⟩, h⟩ := h
  split at h
  · simp only [bind_ok, reject_ne_ok, false_and, exists_false] at h
  simp only [bind_ok] at h
  obtain ⟨-, s₄, -, -, s₅, -, withQ, s₆, hdQ, inner, s₇, hdP, b, s₈, hb, h⟩ := h
  simp only [ite_state] at h
  split at h
  rotate_left
  · simp only [bind_ok, reject_ne_ok, false_and, exists_false] at h
  simp only [bind_ok, pure_ok] at h
  obtain ⟨-, s₉, -, -, s₁₀, -, rfl, -⟩ := h
  obtain ⟨-, rfl, -⟩ := declare_ok hdQ
  obtain ⟨hnp, rfl, -⟩ := declare_ok hdP
  have hpq : p.name ≠ q.name := by
    intro he; rw [has_add] at hnp; simp [he] at hnp
  have hm : method = "toSorted" ∨ (method = "sort" ∧ recv.isArrayLiteral = true) := by
    rcases hmethod with rfl | rfl
    · exact Or.inl rfl
    · refine Or.inr ⟨rfl, ?_⟩
      simpa using hsortlit
  intro ρs ρo v ha hs hv
  obtain ⟨items, hitems, hval⟩ := out_listMethod fs fuel hv
  rw [← outMethodVal_lambda fs fuel (.sortWith q.name) ρo p.name _ items rfl] at hval
  rw [eval_value] at hitems
  have hrecv := ihE _ _ _ _ _ _ hxs ρs ρo _ ha hs hitems
  have hbody : Sim (N := N) m fs fuel _ body b.value := fun ρs ρo w ha hs hw =>
    ihE _ _ _ _ _ _ hb ρs ρo w ha hs (by rwa [eval_value] at hw)
  have hb2 := bodySim2_of m fs fuel hbody ha hs
  rw [eval_sort m fuel _ _ _ _ _ _ _ _ _ hm (by simpa using hr) hpp hqp hpq, hrecv]
  simp only [outMethodVal] at hval
  simp only [Option.bind_some, methodVal]
  cases hys : Eval.sortValues (IR.Expr.evalCompare fs fuel ρo p.name q.name b.value) items with
  | none => rw [hys] at hval; cases hval
  | some ys =>
    rw [hys] at hval
    rw [sortValues_sim (fun x _ y _ o hxy => evalCompare_sim m fs fuel hb2 x y o hxy) hys]
    exact hval

/-! ### Arrays: length and indexes -/

omit [JSNumber N] in
theorem indexLiteral_ok {sp : Span} {text : String} {xs c : Code} {elem : Ty} {ctx ctx' : Ctx}
    (h : indexLiteral sp text xs elem ctx = .ok c ctx') :
    ∃ k, Eval.numberLiteral text = some k ∧ 0 ≤ k ∧
      c.code = .ascribe (.ext (.indexLit k.toNat) [xs.value]) (Ty.optional elem).lean := by
  simp only [indexLiteral, bind_ok, orReject_ok, ite_state] at h
  obtain ⟨k, s₁, ⟨hk, rfl⟩, h⟩ := h
  split at h
  · rename_i hpos
    simp only [pure_bind, pure_ok] at h
    exact ⟨k, hk, by simpa using hpos, by rw [← h.1]⟩
  · simp at h

omit [JSNumber N] in
theorem indexNumber_ok {sp : Span} {xs i c : Code} {elem : Ty} {ctx ctx' : Ctx}
    (h : indexNumber sp xs i elem ctx = .ok c ctx') :
    c.code = .ext .indexNumber [xs.value, i.value] := by
  simp only [indexNumber, ite_state] at h
  split at h
  · simp only [pure_bind, pure_ok] at h; rw [← h.1]
  · simp at h

omit [IR.Constants N] in
/-- `xs[i]` on an array: a number literal is the integer it names, and any
other number is its integer when it is a safe integer. -/
theorem eval_index_list {ρ : Eval.Env N} {sp : Span} {obj key : Expr} {items : List (Val N)}
    (h : Eval.eval m fuel ρ obj = some (.list items)) :
    Eval.eval m fuel ρ (.index sp obj key) =
      match Eval.numberText? key with
      | some text => (Eval.numberLiteral text).map fun k => Eval.elementAt items (some k)
      | none => (Eval.eval m fuel ρ key).bind fun
        | .num n => some (Eval.elementAt items (JSNumber.toSafeInt n))
        | _ => none := by
  simp only [Eval.eval, h, Option.bind_eq_bind, Option.bind_some]
  cases hk : Eval.numberText? key with
  | some text =>
    simp only
    generalize Eval.numberLiteral text = o
    cases o <;> rfl
  | none =>
    simp only
    cases Eval.eval m fuel ρ key with
    | none => simp
    | some w => cases w <;> simp

omit [IR.Constants N] in
/-- `xs.length` on an array. -/
theorem eval_length {ρ : Eval.Env N} {sp : Span} {obj : Expr} {items : List (Val N)}
    (hsp : obj.optSpine = false) (h : Eval.eval m fuel ρ obj = some (.list items)) :
    Eval.eval m fuel ρ (.member sp obj "length") = some (.num (JSNumber.ofSafeInt items.length)) := by
  simp [Eval.eval, hsp, h]

theorem length_sound {env : Translate.Env} {sp : Span} {obj : Expr} {o : IR.Expr}
    (hsp : obj.optSpine = false) (hobj : Sim (N := N) m fs fuel env obj o) :
    Sim (N := N) m fs fuel env (.member sp obj "length") (.ext .length [o]) := by
  intro ρs ρo v ha hs hv
  simp only [IR.Expr.eval, IR.Expr.evalList] at hv
  cases hx : IR.Expr.eval fs fuel ρo o with
  | none => simp [hx] at hv
  | some w =>
    simp only [hx, Option.bind_eq_bind, Option.bind_some, pure_bind] at hv
    cases w
    case list items =>
      simp only [IR.ExprExt.apply, Option.some.injEq] at hv
      rw [eval_length m fuel hsp (hobj ρs ρo _ ha hs hx), hv]
    all_goals simp [IR.ExprExt.apply] at hv

theorem translateArrayIndex_sound {F : Nat}
    (ihE : ∀ env exp e ctx c ctx', translateExpr F env exp e ctx = .ok c ctx' →
      Sim (N := N) m fs fuel env e c.code)
    {env : Translate.Env} {s : Span} {o : Code} {elem : Ty} {key : Expr} {ctx ctx' : Ctx} {c : Code}
    (h : translateArrayIndex (F + 1) env s o elem key ctx = .ok c ctx')
    {sp : Span} {obj : Expr} (hobj : Sim (N := N) m fs fuel env obj o.value) :
    Sim (N := N) m fs fuel env (.index sp obj key) c.code := by
  simp only [translateArrayIndex, ite_state] at h
  split at h
  · simp at h
  simp only [pure_bind] at h
  split at h
  · -- A number literal, which is the integer it names.
    rename_i sp' text
    obtain ⟨k, hk, hpos, hc⟩ := indexLiteral_ok h
    intro ρs ρo v ha hs hv
    rw [hc] at hv
    simp only [IR.Expr.eval, IR.Expr.evalList] at hv
    cases hx : IR.Expr.eval fs fuel ρo o.value with
    | none => simp [hx] at hv
    | some w =>
      cases w
      case list items =>
        simp only [hx, Option.bind_eq_bind, Option.bind_some, pure_bind, IR.ExprExt.apply,
          Option.some.injEq, Int.toNat_of_nonneg hpos] at hv
        rw [eval_index_list m fuel (hobj ρs ρo _ ha hs hx)]
        simp [Eval.numberText?, hk, hv]
      all_goals simp [hx, IR.ExprExt.apply] at hv
  · -- Any other number: its integer, when it is a safe integer.
    rename_i hnot
    simp only [bind_ok] at h
    obtain ⟨i, s₂, hi, h⟩ := h
    have hc := indexNumber_ok h
    have hnt : Eval.numberText? key = none := by
      cases key <;> simp [Eval.numberText?] at hnot ⊢
    intro ρs ρo v ha hs hv
    rw [hc] at hv
    simp only [IR.Expr.eval, IR.Expr.evalList, eval_value] at hv
    cases hx : IR.Expr.eval fs fuel ρo o.code with
    | none => simp [hx] at hv
    | some w =>
      cases hkey : IR.Expr.eval fs fuel ρo i.code with
      | none => simp [hx, hkey] at hv
      | some kv =>
        simp only [hx, hkey, Option.bind_eq_bind, Option.bind_some, pure_bind] at hv
        cases w
        case list items =>
          cases kv
          case num n =>
            simp only [IR.ExprExt.apply, Option.some.injEq] at hv
            rw [eval_index_list m fuel (hobj ρs ρo _ ha hs (by rw [eval_value]; exact hx)), hnt,
              ihE _ _ _ _ _ _ hi ρs ρo _ ha hs hkey]
            simp [hv]
          all_goals simp [IR.ExprExt.apply] at hv
        all_goals simp [IR.ExprExt.apply] at hv

/-! ### Array methods without a callback -/

omit [IR.Constants N] in
/-- A method of an array that takes no callback: the interpreter evaluates the
array, then the arguments, and `arrayMethod` gives the value. -/
theorem eval_arrayCall (sp sp' : Span) (recv : Expr) (method : String) (args : List Expr)
    (hr : recv.namesGlobal = false) (harg : args.any (·.isArrow) = false) (hat : method ≠ "at")
    (hsl : method ≠ "slice") (ρ : Eval.Env N) {items : List (Val N)} (hrecv : Eval.eval m fuel ρ recv = some (.list items)) :
    Eval.eval m fuel ρ (.call sp (.member sp' recv method) args) =
      (Eval.evalList m fuel ρ args).bind (Eval.arrayMethod method items) := by
  have hr' : ∀ s, recv ≠ .ident s "Number" := by
    intro s h; subst h; simp [Expr.namesGlobal] at hr
  have hrM : ∀ s, recv ≠ .ident s "Math" := by
    intro s h; subst h; simp [Expr.namesGlobal] at hr
  have hrO : ∀ s, recv ≠ .ident s "Object" := by
    intro s h; subst h; simp [Expr.namesGlobal] at hr
  have hrD : ∀ s, recv ≠ .ident s "Date" := by
    intro s h; subst h; simp [Expr.namesGlobal] at hr
  have hj : ∀ s, recv ≠ .ident s "JSON" := by
    intro s h; subst h; simp [Expr.namesGlobal] at hr
  -- One argument goes to the rule of `get` and `has`, which passes an array
  -- on to `arrayMethod`; any other number to the rule of #94.
  rcases args with _ | ⟨a, _ | ⟨b, rest⟩⟩
  all_goals rw [Eval.eval]
  all_goals first
    | (rw [hrecv]
       first
         | rfl
         | (cases ha : Eval.eval m fuel ρ a <;> simp [Eval.evalList, ha]))
    | exact hr'
    | exact hrM
    | exact hrO
    | exact hrD
    | (intro _ h _; exact hrD _ h)
    | (intros; contradiction)
    | (intros; subst_vars; exact absurd rfl (hr' _))
    | (intros; subst_vars; exact absurd rfl (hj _))
    | (intros; subst_vars; exact absurd rfl (hrM _))
    | (intros; subst_vars; exact absurd rfl (hrO _))
    | (intros; subst_vars; exact absurd rfl (hrD _))
    | (clear hrecv; intros; simp_all [Expr.isArrow]; done)
    | (intros; subst_vars; exact absurd rfl hat)
    | (intros; subst_vars; exact absurd rfl hsl)

omit [JSNumber N] in
/-- The integers of the arguments of `slice`, when each is a literal. -/
theorem sliceArgs_eq {args : List Expr} {bounds : List Int} {start : Int} {stop : Option Int}
    (hk : args.mapM Eval.intLiteral? = some bounds) (hb : sliceBounds bounds = some (start, stop)) :
    (args = [] ∧ start = 0 ∧ stop = none) ∨
      (∃ a, args = [a] ∧ Eval.intLiteral? a = some start ∧ stop = none) ∨
      (∃ a b e, args = [a, b] ∧ Eval.intLiteral? a = some start ∧ Eval.intLiteral? b = some e ∧
        stop = some e) := by
  rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
  · simp at hk; subst hk; simp [sliceBounds] at hb; exact Or.inl ⟨rfl, hb.1.symm, hb.2.symm⟩
  · cases ha : Eval.intLiteral? a <;> simp [ha] at hk
    subst hk; simp [sliceBounds] at hb
    exact Or.inr (Or.inl ⟨a, rfl, by rw [ha, hb.1], hb.2.symm⟩)
  · cases ha : Eval.intLiteral? a <;> cases hb' : Eval.intLiteral? b <;> simp [ha, hb'] at hk
    subst hk; simp [sliceBounds] at hb
    exact Or.inr (Or.inr ⟨a, b, _, rfl, by rw [ha, hb.1], hb', hb.2.symm⟩)
  · cases ha : Eval.intLiteral? a <;> cases hb' : Eval.intLiteral? b <;>
      cases hc : Eval.intLiteral? c <;> simp [ha, hb', hc] at hk
    cases hr : rest.mapM Eval.intLiteral? <;> simp [hr] at hk
    subst hk; simp [sliceBounds] at hb

omit [IR.Constants N] in
/-- A literal argument is the integer it names. -/
theorem evalInt_lit {ρ : Eval.Env N} {e : Expr} {k : Int} (h : Eval.intLiteral? e = some k) :
    Eval.evalInt m fuel ρ e = some k := by
  unfold Eval.evalInt; simp [h]

omit [IR.Constants N] in
/-- `xs.slice(start, end)` with integer literals: the interpreter evaluates
the array, and `sliceList` gives the elements. -/
theorem eval_slice (sp sp' : Span) (recv : Expr) (args : List Expr) {bounds : List Int} {start : Int}
    {stop : Option Int} (hk : args.mapM Eval.intLiteral? = some bounds)
    (hb : sliceBounds bounds = some (start, stop)) (hr : recv.namesGlobal = false) (ρ : Eval.Env N) :
    Eval.eval m fuel ρ (.call sp (.member sp' recv "slice") args) =
      (Eval.eval m fuel ρ recv).bind fun
        | .list items => some (.list (Eval.sliceList items start stop))
        | .str s => (Eval.evalList m fuel ρ args).bind fun vs =>
          Eval.stringMethod "slice" s vs (args.map Eval.intLiteral?)
        | _ => none := by
  have hcases := sliceArgs_eq hk hb
  rw [Eval.eval]
  · generalize Eval.eval m fuel ρ recv = r
    cases r with
    | none => rfl
    | some w =>
      cases w <;> simp only [Option.bind_eq_bind, Option.bind_some]
      all_goals try rfl
      case list items =>
        rcases hcases with ⟨rfl, rfl, rfl⟩ | ⟨a, rfl, ha, rfl⟩ | ⟨a, b, e, rfl, ha, hb', rfl⟩
        · rfl
        · simp [evalInt_lit m fuel ha]
        · simp [evalInt_lit m fuel ha, evalInt_lit m fuel hb']
  all_goals intros; simp_all [Expr.namesGlobal]
  all_goals rcases hcases with ⟨h, -⟩ | ⟨a, h, ha, -⟩ | ⟨a, b, e, h, ha, -⟩ <;> simp_all [Eval.intLiteral?]


omit [IR.Constants N] in
/-- `ExprExt.apply` on `slice` with integer literals, without the other
operations, so that a proof need not unfold them all. -/
theorem apply_slice (a : Int) (b : Option Int) (w : Val N) :
    IR.ExprExt.apply (.slice a b) [w] =
      match w with
      | .list xs => some (.list (Eval.sliceList xs a b))
      | _ => none := by
  cases w <;> rfl

omit [IR.Constants N] in
theorem apply_toIndexInt (u : Val N) :
    IR.ExprExt.apply .toIndexInt [u] =
      match u with
      | .num n => some (.int (JSNumber.toIndexInt n))
      | _ => none := by
  cases u <;> rfl

omit [IR.Constants N] in
theorem apply_atNumber (w u : Val N) :
    IR.ExprExt.apply .atNumber [w, u] =
      match w, u with
      | .list xs, .num n => some (Eval.atVal xs (JSNumber.toIndexInt n))
      | _, _ => none := by
  cases w <;> cases u <;> rfl

omit [IR.Constants N] in
theorem apply_sliceInt_one (w : Val N) (a : Int) :
    IR.ExprExt.apply .sliceInt [w, .int a] =
      match w with
      | .list xs => some (.list (JSNumber.sliceInt xs a none))
      | _ => none := by
  cases w <;> rfl

omit [IR.Constants N] in
theorem apply_sliceInt_two (w : Val N) (a b : Int) :
    IR.ExprExt.apply .sliceInt [w, .int a, .int b] =
      match w with
      | .list xs => some (.list (JSNumber.sliceInt xs a (some b)))
      | _ => none := by
  cases w <;> rfl

omit [JSNumber N] in
/-- The spec's `slice` is the function that the output calls. -/
theorem sliceList_eq_sliceInt {α : Type} (xs : List α) (a : Int) (b : Option Int) :
    Eval.sliceList xs a b = JSNumber.sliceInt xs a b := rfl

omit [IR.Constants N] in
/-- `xs.slice(a)` with any argument that is not an arrow function: the
interpreter evaluates the array, then the integer of `a`, and `sliceList`
gives the elements. -/
theorem eval_slice_one (sp sp' : Span) (recv a : Expr) (ha : a.isArrow = false)
    (hr : recv.namesGlobal = false) (ρ : Eval.Env N) :
    Eval.eval m fuel ρ (.call sp (.member sp' recv "slice") [a]) =
      (Eval.eval m fuel ρ recv).bind fun
        | .list items => (Eval.evalInt m fuel ρ a).map fun k => .list (Eval.sliceList items k none)
        | .str s => (Eval.evalList m fuel ρ [a]).bind fun vs =>
          Eval.stringMethod "slice" s vs [Eval.intLiteral? a]
        | _ => none := by
  rw [Eval.eval]
  · generalize Eval.eval m fuel ρ recv = r
    cases r with
    | none => rfl
    | some w =>
      cases w <;> simp only [Option.bind_eq_bind, Option.bind_some]
      all_goals try rfl
      case list items => cases Eval.evalInt m fuel ρ a <;> rfl
  all_goals intros; simp_all [Expr.namesGlobal, Expr.isArrow]

omit [IR.Constants N] in
/-- `xs.slice(a, b)` with any arguments: the interpreter evaluates the array,
then the integers of `a` and `b`, and `sliceList` gives the elements. -/
theorem eval_slice_two (sp sp' : Span) (recv a b : Expr) (hr : recv.namesGlobal = false)
    (ρ : Eval.Env N) :
    Eval.eval m fuel ρ (.call sp (.member sp' recv "slice") [a, b]) =
      (Eval.eval m fuel ρ recv).bind fun
        | .list items => (Eval.evalInt m fuel ρ a).bind fun k =>
            (Eval.evalInt m fuel ρ b).map fun e => .list (Eval.sliceList items k (some e))
        | .str s => (Eval.evalList m fuel ρ [a, b]).bind fun vs =>
          Eval.stringMethod "slice" s vs [Eval.intLiteral? a, Eval.intLiteral? b]
        | _ => none := by
  rw [Eval.eval]
  · generalize Eval.eval m fuel ρ recv = r
    cases r with
    | none => rfl
    | some w =>
      cases w <;> simp only [Option.bind_eq_bind, Option.bind_some]
      all_goals try rfl
      case list items =>
        cases Eval.evalInt m fuel ρ a <;> cases Eval.evalInt m fuel ρ b <;> rfl
  all_goals intros; simp_all [Expr.namesGlobal]

/-- The code of an integer gives that integer. -/
theorem eval_intCode (k : Int) (ρ : Eval.Env N) :
    IR.Expr.eval fs fuel ρ (intCode k) = some (.int k) := by
  unfold intCode
  split <;> simp [IR.Expr.eval]

/-- A bound of `slice` gives an integer, and it is the integer that the
interpreter reads from the argument. -/
theorem sliceBound_sim {env : Translate.Env} {tr : Expr → TM Code} {arg : Expr}
    (htr : ∀ ctx c ctx', tr arg ctx = .ok c ctx' → Sim (N := N) m fs fuel env arg c.code)
    {ctx ctx' : Ctx} {b : IR.Expr} (h : sliceBound tr arg ctx = .ok b ctx')
    (ρs ρo : Eval.Env N) (w : Val N) (ha : Agree ρs ρo) (hs : Scoped m env ρs)
    (hw : IR.Expr.eval fs fuel ρo b = some w) :
    ∃ k, w = .int k ∧ Eval.evalInt m fuel ρs arg = some k := by
  unfold sliceBound at h
  cases hk : Eval.intLiteral? arg with
  | some k =>
    simp only [hk, pure_ok] at h
    obtain ⟨rfl, -⟩ := h
    rw [eval_intCode] at hw
    exact ⟨k, (Option.some.inj hw).symm, evalInt_lit m fuel hk⟩
  | none =>
    simp only [hk, bind_ok, ite_state] at h
    obtain ⟨c, s₁, hc, h⟩ := h
    split at h
    rotate_left
    · simp at h
    simp only [pure_bind, pure_ok] at h
    obtain ⟨rfl, -⟩ := h
    simp only [IR.Expr.eval, IR.Expr.evalList] at hw
    cases hn : IR.Expr.eval fs fuel ρo c.value with
    | none => simp [hn] at hw
    | some u =>
      simp only [hn, Option.bind_eq_bind, Option.bind_some, Option.pure_def] at hw
      cases u with
      | num n =>
        simp only [apply_toIndexInt, Option.some.injEq] at hw
        subst hw
        rw [eval_value] at hn
        have harg := htr _ _ _ hc ρs ρo _ ha hs hn
        refine ⟨_, rfl, ?_⟩
        unfold Eval.evalInt
        simp [hk, harg]
      | _ => simp [apply_toIndexInt] at hw

omit [IR.Constants N] in
/-- `xs.at(i)` with an argument that is not an integer literal: the
interpreter evaluates the array, then the argument, and `atVal` gives the
element at the integer of the number. -/
theorem eval_atNumber (sp sp' : Span) (recv arg : Expr) (hk : Eval.intLiteral? arg = none)
    (harr : arg.isArrow = false) (hr : recv.namesGlobal = false) (ρ : Eval.Env N) :
    Eval.eval m fuel ρ (.call sp (.member sp' recv "at") [arg]) =
      (Eval.eval m fuel ρ recv).bind fun
        | .list items => (Eval.eval m fuel ρ arg).bind fun
            | .num n => some (Eval.atVal items (JSNumber.toIndexInt n))
            | _ => none
        | .str s => (Eval.eval m fuel ρ arg).bind fun v => Eval.stringMethod "at" s [v] [none]
        | _ => none := by
  rw [Eval.eval]
  · generalize Eval.eval m fuel ρ recv = r
    cases r with
    | none => rfl
    | some w =>
      cases w <;> simp only [Option.bind_eq_bind, Option.bind_some]
      case list items =>
        simp only [hk]
        generalize Eval.eval m fuel ρ arg = r'
        cases r' with
        | none => rfl
        | some u => cases u <;> rfl
      case str t => simp only [hk]
  all_goals intros; simp_all [Expr.namesGlobal, Expr.isArrow]

omit [IR.Constants N] in
/-- `xs.at(k)` with an integer literal: the interpreter evaluates the array,
and `atVal` gives the element. -/
theorem eval_at (sp sp' : Span) (recv arg : Expr) (k : Int) (hk : Eval.intLiteral? arg = some k)
    (hr : recv.namesGlobal = false) (ρ : Eval.Env N) :
    Eval.eval m fuel ρ (.call sp (.member sp' recv "at") [arg]) =
      (Eval.eval m fuel ρ recv).bind fun
        | .list items => some (Eval.atVal items k)
        | .str s => (Eval.eval m fuel ρ arg).bind fun v => Eval.stringMethod "at" s [v] [some k]
        | _ => none := by
  rw [Eval.eval]
  all_goals first
    | (generalize Eval.eval m fuel ρ recv = r
       cases r with
       | none => rfl
       | some w => cases w <;> simp [Option.bind_eq_bind, hk])
    | (intros; simp_all [Expr.namesGlobal, Eval.intLiteral?])

omit [JSNumber N] in
/-- `includes` becomes one of its two operations. -/
theorem includesOp_some {elem : Ty} {op : IR.ExprExt} (h : includesOp? elem = some op) :
    op = .includes ∨ op = .includesNumber := by
  unfold includesOp? at h
  split at h
  · cases h; exact Or.inr rfl
  · split at h
    · cases h; exact Or.inl rfl
    · cases h

/-- The code of `arrayCall` evaluates the array and the arguments, and its
value is the one that `arrayMethod` gives them. -/
theorem arrayCall_sound {s : Span} {method : String} {elem : Ty} {xs : Code} {args : List Code}
    {ctx ctx' : Ctx} {c : Code} (h : arrayCall s method elem xs args ctx = .ok c ctx')
    {ρ : Eval.Env N} {v : Val N} (hv : IR.Expr.eval fs fuel ρ c.code = some v) :
    ∃ items vs, IR.Expr.eval fs fuel ρ xs.value = some (.list items) ∧
      IR.Expr.evalList fs fuel ρ (args.map Code.value) = some vs ∧
      Eval.arrayMethod method items vs = some v := by
  simp only [arrayCall, ite_state] at h
  split at h
  · rename_i hm
    have hm' : method = "includes" := by simpa using hm
    subst hm'
    match args, h with
    | [x], h =>
      simp only [ite_state] at h
      split at h
      · simp only [pure_bind, bind_ok, requireFeature_ok, orReject_ok, pure_ok] at h
        obtain ⟨-, s₁, ⟨-, rfl⟩, op, s₂, ⟨hop, rfl⟩, rfl, -⟩ := h
        simp only [IR.Expr.eval, IR.Expr.evalList] at hv
        cases hx : IR.Expr.eval fs fuel ρ xs.value with
        | none => simp [hx] at hv
        | some w =>
          cases hy : IR.Expr.eval fs fuel ρ x.value with
          | none => simp [hx, hy] at hv
          | some u =>
            simp only [hx, hy, Option.bind_eq_bind, Option.bind_some, Option.pure_def] at hv
            cases w
            case list items =>
              refine ⟨items, [u], rfl, by simp [IR.Expr.evalList, hy], ?_⟩
              rcases includesOp_some hop with rfl | rfl <;>
                simpa [IR.ExprExt.apply, Eval.arrayMethod] using hv
            all_goals rcases includesOp_some hop with rfl | rfl <;> simp [IR.ExprExt.apply] at hv
      · simp at h
    | [], h => simp at h
    | _ :: _ :: _, h => simp at h
  · simp at h

theorem out_dateOfNumber {a : IR.Expr} {ρ : Eval.Env N} {v : Val N}
    (h : IR.Expr.eval fs fuel ρ (.ext .dateOfNumber [a]) = some v) :
    ∃ t, IR.Expr.eval fs fuel ρ a = some (.num t) ∧ v = .date (JSDate.timeClip t) := by
  simp only [IR.Expr.eval, IR.Expr.evalList] at h
  cases hx : IR.Expr.eval fs fuel ρ a with
  | none => simp [hx, IR.ExprExt.apply] at h
  | some w => cases w <;> simp_all [IR.ExprExt.apply]

theorem out_regexpTest {a b : IR.Expr} {ρ : Eval.Env N} {v : Val N}
    (h : IR.Expr.eval fs fuel ρ (.ext .regexpTest [a, b]) = some v) :
    ∃ r s, IR.Expr.eval fs fuel ρ a = some (.regexp r) ∧
      IR.Expr.eval fs fuel ρ b = some (.str s) ∧ r.flags.stateful = false ∧ v = .bool (r.test s) := by
  simp only [IR.Expr.eval, IR.Expr.evalList] at h
  cases ha : IR.Expr.eval fs fuel ρ a with
  | none => simp [ha] at h
  | some va =>
    cases hb : IR.Expr.eval fs fuel ρ b with
    | none => simp [ha, hb] at h
    | some vb =>
      simp [ha, hb] at h
      cases va with
      | regexp r =>
        cases vb <;> simp [IR.ExprExt.apply] at h
        exact ⟨r, _, rfl, rfl, by simp [h.1.1, h.1.2], h.2.symm⟩
      | _ => simp [IR.ExprExt.apply] at h

/-- `test` on a literal receiver, which may have `g` or `y`. -/
theorem out_regexpTestFresh {a b : IR.Expr} {ρ : Eval.Env N} {v : Val N}
    (h : IR.Expr.eval fs fuel ρ (.ext .regexpTestFresh [a, b]) = some v) :
    ∃ r s, IR.Expr.eval fs fuel ρ a = some (.regexp r) ∧
      IR.Expr.eval fs fuel ρ b = some (.str s) ∧ v = .bool (r.test s) := by
  simp only [IR.Expr.eval, IR.Expr.evalList] at h
  cases ha : IR.Expr.eval fs fuel ρ a with
  | none => simp [ha] at h
  | some va =>
    cases hb : IR.Expr.eval fs fuel ρ b with
    | none => simp [ha, hb] at h
    | some vb =>
      simp [ha, hb] at h
      cases va with
      | regexp r =>
        cases vb <;> simp [IR.ExprExt.apply] at h
        exact ⟨r, _, rfl, rfl, h.symm⟩
      | _ => simp [IR.ExprExt.apply] at h

omit [IR.Constants N] in
/-- `test` gives the model's answer when its receiver is a literal, a fresh
object, or has neither `g` nor `y`. -/
theorem eval_regexpCall (sp sp' : Span) (recv arg : Expr)
    (hr : recv.namesGlobal = false) (ρ : Eval.Env N) {r : JSRegExp.Regex} {s : JSString}
    (hrecv : Eval.eval m fuel ρ recv = some (.regexp r))
    (harg : Eval.eval m fuel ρ arg = some (.str s))
    (hg : recv.isRegexpLiteral = true ∨ r.flags.stateful = false) :
    Eval.eval m fuel ρ (.call sp (.member sp' recv "test") [arg]) = some (.bool (r.test s)) := by
  rw [Eval.eval]
  all_goals first
    | (rw [hrecv]
       rcases hg with hg | hg
       · simp [hg, harg]
       · simp only [JSRegExp.Flags.stateful, Bool.or_eq_false_iff] at hg
         simp [hg, harg])
    | (intros; subst_vars; simp [Expr.namesGlobal] at hr; done)
    | (intros; subst_vars; simp [Eval.eval] at harg; done)
    | simp

theorem out_dateMethod {name : String} {a : IR.Expr} {ρ : Eval.Env N} {v : Val N}
    (h : IR.Expr.eval fs fuel ρ (.ext (.dateMethod name) [a]) = some v) :
    ∃ t, IR.Expr.eval fs fuel ρ a = some (.date t) ∧ Eval.dateMethod name t [] = some v := by
  simp only [IR.Expr.eval, IR.Expr.evalList] at h
  cases hx : IR.Expr.eval fs fuel ρ a with
  | none => simp [hx, IR.ExprExt.apply] at h
  | some w => cases w <;> simp_all [IR.ExprExt.apply]

theorem out_dateUtc {args : List IR.Expr} {ρ : Eval.Env N} {v : Val N}
    (h : IR.Expr.eval fs fuel ρ (.ext .dateUtc args) = some v) :
    ∃ vs xs, IR.Expr.evalList fs fuel ρ args = some vs ∧ Eval.numbers? vs = some xs ∧
      v = .num (JSDate.utc xs) := by
  simp only [IR.Expr.eval] at h
  cases hx : IR.Expr.evalList fs fuel ρ args with
  | none => simp [hx] at h
  | some vs =>
    cases hn : Eval.numbers? vs with
    | none => simp [hx, hn, IR.ExprExt.apply] at h
    | some xs =>
      simp [hx, hn, IR.ExprExt.apply] at h
      exact ⟨vs, xs, rfl, hn, h.symm⟩

omit [IR.Constants N] in
/-- The interpreter's rule for `Date.UTC(args)`, where no variable hides
`Date`: the time value of the date that the numbers give. -/
theorem eval_dateUtc (sp sp' sp'' : Span) (args : List Expr) (ρ : Eval.Env N)
    (hnone : ρ.lookup "Date" = none) :
    Eval.eval m fuel ρ (.call sp (.member sp' (.ident sp'' "Date") "UTC") args) =
      (Eval.evalList m fuel ρ args).bind fun vs => (Eval.numbers? vs).map (.num ∘ JSDate.utc) := by
  rw [Eval.eval]
  · simp only [hnone, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    cases Eval.evalList m fuel ρ args <;> simp
    rename_i vs
    cases Eval.numbers? vs <;> rfl
  all_goals simp

/-- `translateDateUtc` means what the interpreter's rule for `Date.UTC` means,
when `tr` means what each argument means. Its code is no call. -/
theorem translateDateUtc_sound {tr : Expr → TM Code} {env : Translate.Env}
    (htr : ∀ e ctx c ctx', tr e ctx = .ok c ctx' → Sim (N := N) m fs fuel env e c.code)
    (hD : env.has "Date" = false) {sp sp' sp'' : Span} {args : List Expr}
    {ctx ctx' : Ctx} {c : Code} (h : translateDateUtc tr sp args ctx = .ok c ctx') :
    Sim (N := N) m fs fuel env (.call sp (.member sp' (.ident sp'' "Date") "UTC") args) c.code ∧
      ∀ ref outs, c.code ≠ .call ref outs := by
  unfold translateDateUtc at h
  simp at h
  split at h
  · simp at h
    obtain ⟨codes, s₁, hcodes, -, hcode⟩ := h
    have hargs := mapM_sim m fs fuel htr args ctx codes s₁ hcodes
    refine ⟨fun ρs ρo v ha hs hv => ?_, by rw [← hcode]; intro ref outs hc; cases hc⟩
    rw [← hcode] at hv
    obtain ⟨vs, xs, hvs, hxs, rfl⟩ := out_dateUtc fs fuel hv
    rw [eval_dateUtc m fuel _ _ _ _ _ (hs.none hD), hargs ρs ρo vs ha hs hvs]
    simp [hxs]
  · simp at h

/-- A recognized Date.parse literal has the same time value in both evaluators. -/
theorem translateDateParse_sound {env : Translate.Env}
    (hD : env.has "Date" = false) {sp sp' sp'' : Span} {args : List Expr}
    {ctx ctx' : Ctx} {c : Code} (h : translateDateParse sp args ctx = .ok c ctx') :
    Sim (N := N) m fs fuel env (.call sp (.member sp' (.ident sp'' "Date") "parse") args) c.code ∧
      ∀ ref outs, c.code ≠ .call ref outs := by
  unfold translateDateParse at h
  simp only [bind_ok] at h
  obtain ⟨_, s₁, _, h⟩ := h
  split at h
  · simp only [bind_ok] at h
    obtain ⟨time, s₂, ht, hc⟩ := h
    obtain ⟨ht', rfl⟩ := (orReject_ok _ _ _ _ _ _).mp ht
    simp only [pure_ok] at hc
    obtain ⟨rfl, rfl⟩ := hc
    refine ⟨fun ρs ρo v _ hs hv => ?_, by intros; simp⟩
    simp only [IR.Expr.eval, IR.Expr.evalList, IR.ExprExt.apply] at hv
    simp at hv
    rw [← hv]
    simp [Eval.eval, hs.none hD, Eval.dateParseArgs, ht']
  · simp at h

omit [IR.Constants N] in
/-- A method of a date that takes no arguments: the interpreter evaluates the
receiver, and `dateMethod` gives the value. -/
theorem eval_dateCall (sp sp' : Span) (recv : Expr) (method : String)
    (hr : recv.namesGlobal = false) (hsl : method ≠ "slice") (ρ : Eval.Env N) {t : Option Int}
    (hrecv : Eval.eval m fuel ρ recv = some (.date t)) :
    Eval.eval m fuel ρ (.call sp (.member sp' recv method) []) = Eval.dateMethod method t [] := by
  have hrM : ∀ s, recv ≠ .ident s "Math" := by
    intro s h; subst h; simp [Expr.namesGlobal] at hr
  have hrD : ∀ s, recv ≠ .ident s "Date" := by
    intro s h; subst h; simp [Expr.namesGlobal] at hr
  have hj : ∀ s, recv ≠ .ident s "JSON" := by
    intro s h; subst h; simp [Expr.namesGlobal] at hr
  rw [Eval.eval]
  · rw [hrecv]; simp [Eval.evalList]
  all_goals first
    | exact hrM | exact hj | exact hsl
    | (intro _ h _; exact hrD _ h)
    | (intros; subst_vars; exact absurd rfl (hrD _))
    | simp

omit [JSNumber N] in
/-- What `translateDateCall` accepts: a method that is not `at` or `slice`,
with no arguments. -/
theorem translateDateCall_ok {s : Span} {method : String} {d c : Code} {args : List Expr}
    {ctx ctx' : Ctx} (h : translateDateCall s method d args ctx = .ok c ctx') :
    method ≠ "at" ∧ method ≠ "slice" ∧ args = [] ∧
      c = ⟨.ext (.dateMethod method) [d.value], false, .number⟩ := by
  unfold translateDateCall at h
  split at h
  · rename_i hm
    split at h
    · rename_i hempty
      simp at h
      refine ⟨?_, ?_, by simpa using hempty, h.1.symm⟩ <;>
        (intro he; subst he; simp [JSDate.methodName?] at hm)
    · simp at h
  · simp at h

theorem translateArrayCall_sound {F : Nat}
    (ihE : ∀ env exp e ctx c ctx', translateExpr F env exp e ctx = .ok c ctx' →
      Sim (N := N) m fs fuel env e c.code)
    {env : Translate.Env} {s : Span} {recv : Expr} {method : String}
    {args : List Expr} {ctx ctx' : Ctx} {c : Code}
    (h : translateArrayCall (F + 1) env s recv method args ctx = .ok c ctx')
    {sp : Span} (hr : recv.namesGlobal = false) :
    Sim (N := N) m fs fuel env (.call s (.member sp recv method) args) c.code := by
  simp only [translateArrayCall, ite_state] at h
  split at h
  · simp only [bind_ok, reject_ne_ok, false_and, exists_false] at h
  rename_i harg
  simp only [pure_bind, bind_ok] at h
  obtain ⟨xs, s₁, hxs, h⟩ := h
  have hxsim : Sim (N := N) m fs fuel env recv xs.code := by
    unfold callRecv at hxs
    split at hxs
    · exact regexpLiteral_sim m fs fuel hxs
    · exact ihE _ _ _ _ _ _ hxs
  simp only [ite_state] at h
  split at h
  · -- A method of a string: the value that `stringMethod` gives.
    simp only [bind_ok] at h
    obtain ⟨codes, s₂, hcodes, h⟩ := h
    intro ρs ρo v ha hs hv
    obtain ⟨t, vs, ht, hvs, hval⟩ := stringCall_sound fs fuel h hv
    rw [eval_value] at ht
    have hrecv := hxsim ρs ρo _ ha hs ht
    have hargs := mapM_sim m fs fuel (fun e ctx c ctx' he => by
        split at he
        · exact regexpLiteral_sim m fs fuel he
        · exact ihE _ _ _ _ _ _ he) args _ codes _ hcodes
      ρs ρo vs ha hs hvs
    rw [eval_stringCall m fuel _ _ _ _ _ hr (by simpa using harg) _ hrecv]
    simp [hargs, hval]
  split at h
  · -- A method of a date, which takes no arguments.
    obtain ⟨-, hsl, rfl, rfl⟩ := translateDateCall_ok h
    intro ρs ρo v ha hs hv
    obtain ⟨t, ht, hval⟩ := out_dateMethod fs fuel hv
    rw [eval_value] at ht
    rw [eval_dateCall m fuel _ _ _ _ hr hsl _ (hxsim ρs ρo _ ha hs ht), hval]
  split at h
  · by_cases hm : method = "test"
    · subst method
      simp only [beq_self_eq_true, ↓reduceIte] at h
      rcases args with _ | ⟨arg, _ | ⟨_, _⟩⟩ <;> simp only at h <;> try (simp at h; done)
      simp only [bind_ok] at h
      obtain ⟨input, s₂, hinput, h⟩ := h
      simp only [ite_state] at h
      split at h <;> try (simp at h; done)
      split at h
      · rename_i hlit
        simp only [pure_ok] at h
        obtain ⟨rfl, -⟩ := h
        intro ρs ρo v ha hs hv
        obtain ⟨r, text, hregex, htext, rfl⟩ := out_regexpTestFresh fs fuel hv
        rw [eval_value] at hregex htext
        exact eval_regexpCall m fuel _ _ _ _ hr _
          (hxsim ρs ρo _ ha hs hregex)
          (ihE _ _ _ _ _ _ hinput ρs ρo _ ha hs htext) (.inl hlit)
      simp only [pure_ok] at h
      obtain ⟨rfl, -⟩ := h
      intro ρs ρo v ha hs hv
      obtain ⟨r, text, hregex, htext, hg, rfl⟩ := out_regexpTest fs fuel hv
      rw [eval_value] at hregex htext
      exact eval_regexpCall m fuel _ _ _ _ hr _
        (hxsim ρs ρo _ ha hs hregex)
        (ihE _ _ _ _ _ _ hinput ρs ρo _ ha hs htext) (.inr hg)
    · simp [hm] at h
  simp only [bind_ok, orReject_ok] at h
  obtain ⟨elem, s₂, ⟨-, rfl⟩, h⟩ := h
  simp only [ite_state] at h
  split at h
  · -- `xs.at(k)`: the element that `atVal` gives.
    rename_i hat
    have hat' : method = "at" := by simpa using hat
    subst hat'
    rcases args with _ | ⟨arg, _ | ⟨_, _⟩⟩
    · simp at h
    · simp only [bind_ok, requireFeature_ok, ite_state] at h
      obtain ⟨-, s₃, ⟨-, rfl⟩, h⟩ := h
      by_cases hm : elem.isMaybe = true
      · simp [hm] at h
      simp only [hm, Bool.false_eq_true, if_false] at h
      cases hk : Eval.intLiteral? arg with
      | some k =>
        -- An integer literal: the element that `atVal` gives at it.
        simp only [hk, pure_ok] at h
        obtain ⟨rfl, -⟩ := h
        intro ρs ρo v ha hs hv
        simp only [IR.Expr.eval, IR.Expr.evalList] at hv
        cases hx : IR.Expr.eval fs fuel ρo xs.value with
        | none => simp [hx] at hv
        | some w =>
          simp only [hx, Option.bind_eq_bind, Option.bind_some, Option.pure_def] at hv
          cases w with
          | list items =>
            simp [IR.ExprExt.apply] at hv
            rw [eval_value] at hx
            have hrecv := hxsim ρs ρo _ ha hs hx
            rw [eval_at m fuel _ _ _ _ _ hk hr, hrecv]
            simp [hv]
          | _ => simp [IR.ExprExt.apply] at hv
      | none =>
        -- Any other number: the element at the integer of `toIndexInt`.
        simp only [hk, bind_ok, ite_state] at h
        obtain ⟨i, s₄, hi, h⟩ := h
        split at h
        rotate_left
        · simp at h
        simp only [pure_ok] at h
        obtain ⟨rfl, -⟩ := h
        intro ρs ρo v ha hs hv
        simp only [IR.Expr.eval, IR.Expr.evalList] at hv
        cases hx : IR.Expr.eval fs fuel ρo xs.value with
        | none => simp [hx] at hv
        | some w =>
          cases hn : IR.Expr.eval fs fuel ρo i.value with
          | none => simp [hx, hn] at hv
          | some u =>
            simp only [hx, hn, Option.bind_eq_bind, Option.bind_some, Option.pure_def] at hv
            cases w with
            | list items =>
              cases u with
              | num n =>
                simp only [apply_atNumber, Option.some.injEq] at hv
                subst hv
                rw [eval_value] at hx hn
                have hrecv := hxsim ρs ρo _ ha hs hx
                have harg' := ihE _ _ _ _ _ _ hi ρs ρo _ ha hs hn
                rw [eval_atNumber m fuel _ _ _ _ hk (by simpa using harg) hr, hrecv]
                simp [harg']
              | _ => simp [apply_atNumber] at hv
            | _ => simp [apply_atNumber] at hv
    · simp at h
  rename_i hat
  split at h
  · -- `xs.slice(start, end)`: the elements that `sliceList` gives.
    rename_i hsl
    have hsl' : method = "slice" := by simpa using hsl
    subst hsl'
    cases hk : args.mapM Eval.intLiteral? with
    | some bounds =>
      -- Integer literals: the elements that `sliceList` gives between them.
      simp only [hk, bind_ok, orReject_ok] at h
      obtain ⟨⟨start, stop⟩, s₄, ⟨hb, rfl⟩, h⟩ := h
      simp only [pure_ok] at h
      obtain ⟨rfl, -⟩ := h
      intro ρs ρo v ha hs hv
      simp only [IR.Expr.eval, IR.Expr.evalList] at hv
      cases hx : IR.Expr.eval fs fuel ρo xs.value with
      | none => simp [hx] at hv
      | some w =>
        simp only [hx, Option.bind_eq_bind, Option.bind_some, Option.pure_def] at hv
        cases w with
        | list items =>
          simp only [apply_slice, Option.some.injEq] at hv
          subst hv
          rw [eval_value] at hx
          have hrecv := hxsim ρs ρo _ ha hs hx
          rw [eval_slice m fuel _ _ _ _ hk hb hr, hrecv]
          simp
        | _ => simp [apply_slice] at hv
    | none =>
      -- A bound that is not a literal: `sliceInt` on the integers of the
      -- bounds.
      simp only [hk, ite_state] at h
      split at h
      rotate_left
      · simp at h
      rename_i hlen
      simp only [bind_ok] at h
      obtain ⟨bounds, s₄, hbounds, h⟩ := h
      simp only [pure_ok] at h
      obtain ⟨rfl, -⟩ := h
      have hsb := fun a ctx c ctx' (hb : sliceBound (translateExpr F env none) a ctx = .ok c ctx') =>
        sliceBound_sim m fs fuel (fun _ _ _ he => ihE _ _ _ _ _ _ he) hb
      intro ρs ρo v ha hs hv
      rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
      · simp at hk
      · simp only [List.mapM_cons, List.mapM_nil, bind_ok, pure_bind, pure_ok] at hbounds
        obtain ⟨ba, s₅, hba, rfl, -⟩ := hbounds
        simp only [IR.Expr.eval, IR.Expr.evalList] at hv
        cases hx : IR.Expr.eval fs fuel ρo xs.value with
        | none => simp [hx] at hv
        | some w =>
          cases hn : IR.Expr.eval fs fuel ρo ba with
          | none => simp [hx, hn] at hv
          | some u =>
            obtain ⟨k, rfl, hka⟩ := hsb a _ _ _ hba ρs ρo u ha hs hn
            simp only [hx, hn, Option.bind_eq_bind, Option.bind_some, Option.pure_def] at hv
            cases w with
            | list items =>
              simp only [apply_sliceInt_one, Option.some.injEq] at hv
              subst hv
              rw [eval_value] at hx
              have hrecv := hxsim ρs ρo _ ha hs hx
              rw [eval_slice_one m fuel _ _ _ _ (by simpa using harg) hr, hrecv]
              simp [hka, sliceList_eq_sliceInt]
            | _ => simp [apply_sliceInt_one] at hv
      · simp only [List.mapM_cons, List.mapM_nil, bind_ok, pure_bind, pure_ok] at hbounds
        obtain ⟨ba, s₅, hba, _, s₆, ⟨bb, s₇, hbb, rfl, rfl⟩, rfl, -⟩ := hbounds
        simp only [IR.Expr.eval, IR.Expr.evalList] at hv
        cases hx : IR.Expr.eval fs fuel ρo xs.value with
        | none => simp [hx] at hv
        | some w =>
          cases hn : IR.Expr.eval fs fuel ρo ba with
          | none => simp [hx, hn] at hv
          | some u =>
            cases hn' : IR.Expr.eval fs fuel ρo bb with
            | none => simp [hx, hn, hn'] at hv
            | some u' =>
              obtain ⟨k, rfl, hka⟩ := hsb a _ _ _ hba ρs ρo u ha hs hn
              obtain ⟨e, rfl, hkb⟩ := hsb b _ _ _ hbb ρs ρo u' ha hs hn'
              simp only [hx, hn, hn', Option.bind_eq_bind, Option.bind_some, Option.pure_def] at hv
              cases w with
              | list items =>
                simp only [apply_sliceInt_two, Option.some.injEq] at hv
                subst hv
                rw [eval_value] at hx
                have hrecv := hxsim ρs ρo _ ha hs hx
                rw [eval_slice_two m fuel _ _ _ _ _ hr, hrecv]
                simp [hka, hkb, sliceList_eq_sliceInt]
              | _ => simp [apply_sliceInt_two] at hv
      · simp at hlen
  rename_i hsl
  simp only [bind_ok] at h
  obtain ⟨codes, s₃, hcodes, h⟩ := h
  intro ρs ρo v ha hs hv
  obtain ⟨items, vs, hitems, hvs, hval⟩ := arrayCall_sound fs fuel h hv
  rw [eval_value] at hitems
  have hrecv := hxsim ρs ρo _ ha hs hitems
  have hargs := mapM_sim m fs fuel (fun e ctx c ctx' he => ihE _ _ _ _ _ _ he) args _ codes _ hcodes
    ρs ρo vs ha hs hvs
  rw [eval_arrayCall m fuel _ _ _ _ _ hr (by simpa using harg) (by simpa using hat) (by simpa using hsl) _ hrecv]
  simp [hargs, hval]

/-! ### Object spread -/

omit [IR.Constants N] in
/-- `{ ...e, props }`: the interpreter evaluates `e`, then the properties after
it, and sets each of them in the object of `e`. -/
theorem eval_spread (s sp : Span) (e : Expr) (ps : List Property) (ρ : Eval.Env N) :
    Eval.eval m fuel ρ (.object s (.spread sp e :: ps)) =
      (Eval.eval m fuel ρ e).bind fun
        | .obj obj => (Eval.evalProps m fuel ρ ps).bind fun rest =>
            some (.obj (rest.foldl (fun acc (k, v) => Eval.setProp acc k v) obj))
        | _ => none := by
  rw [Eval.eval]
  generalize Eval.eval m fuel ρ e = r
  cases r with
  | none => rfl
  | some w => cases w <;> simp [Option.bind_eq_bind]

omit [JSNumber N] in
theorem spreadOf_some {props : List Property} {base : Expr} {rest : List Property}
    (h : spreadOf props = some (base, rest)) : ∃ sp, props = .spread sp base :: rest := by
  unfold spreadOf at h
  split at h
  · cases h; exact ⟨_, rfl⟩
  · cases h

omit [JSNumber N] in
theorem spreadFieldType_ok {name : String} {fields : List (String × Ty)} {seen : List String} {sp : Span}
    {key : String} {t : Ty} {ctx ctx' : Ctx} (h : spreadFieldType name fields seen sp key ctx = .ok t ctx') :
    ctx' = ctx := by
  simp only [spreadFieldType, bind_ok, orReject_ok, ite_state] at h
  obtain ⟨t', s₁, ⟨-, rfl⟩, h⟩ := h
  split at h
  · simp at h
  simp only [pure_bind, ite_state] at h
  split at h
  · simp at h
  simp only [pure_ok] at h
  exact h.2.symm

theorem translateSpread_sound {F : Nat}
    (ihE : ∀ env exp e ctx c ctx', translateExpr F env exp e ctx = .ok c ctx' →
      Sim (N := N) m fs fuel env e c.code)
    {env : Translate.Env} {s : Span} {base : Expr} {rest : List Property} {ctx ctx' : Ctx} {c : Code}
    (h : translateSpread (F + 1) env s base rest ctx = .ok c ctx') {sp : Span} :
    Sim (N := N) m fs fuel env (.object s (.spread sp base :: rest)) c.code := by
  simp only [translateSpread, bind_ok] at h
  obtain ⟨b, s₁, hb, h⟩ := h
  cases hst : b.type.structRef? with
  | none => simp [hst] at h
  | some ra =>
    obtain ⟨ref, args⟩ := ra
    simp only [hst, bind_ok, get_ok, orReject_ok] at h
    obtain ⟨_, _, ⟨rfl, rfl⟩, info, s₂, ⟨-, rfl⟩, ⟨seen, parts⟩, s₃, hfold, h⟩ := h
    simp only [pure_ok] at h
    obtain ⟨rfl, -⟩ := h
    have key := fold_sim (N := N) (env := env) m fs fuel ?hstep rest [] [] _ _ _ hfold
    · obtain ⟨new, hnew, hsim⟩ := key
      simp only [List.nil_append] at hnew
      subst hnew
      intro ρs ρo v ha hs hv
      simp only [IR.Expr.eval] at hv
      cases hx : IR.Expr.eval fs fuel ρo b.value with
      | none => simp [hx] at hv
      | some w =>
        cases w with
        | obj obj =>
          cases hfs : IR.Expr.evalFields fs fuel ρo parts with
          | none => simp [hx, hfs] at hv
          | some us =>
            simp only [hx, hfs, Option.bind_eq_bind, Option.bind_some] at hv
            rw [eval_value] at hx
            rw [eval_spread, ihE _ _ _ _ _ _ hb ρs ρo _ ha hs hx]
            simp only [hsim ρs ρo us ha hs hfs, Option.bind_some]
            simpa using hv
        | _ => simp [hx] at hv
    case hstep =>
      intro a acc p c₀ r c₁ hg
      cases p with
      | shorthand ps name =>
        simp only [bind_ok, pure_bind] at hg
        obtain ⟨fieldType, _, hft, v, _, hv, hg⟩ := hg
        obtain rfl := spreadFieldType_ok hft
        simp only [ite_state] at hg
        split at hg
        · simp only [pure_ok] at hg
          obtain ⟨rfl, -⟩ := hg
          refine ⟨name, v.value, rfl, ?_⟩
          intro ρs ρo w ha hs hw rest
          rw [eval_value] at hw
          have := ihE _ _ _ _ _ _ hv ρs ρo w ha hs hw
          simp [Eval.evalProps, this]
          cases Eval.evalProps m fuel ρs rest <;> rfl
        · simp at hg
      | spread ps v => simp at hg
      | keyValue ps key val =>
        cases key with
        | ident key =>
          by_cases hk : key = "__proto__"
          · subst hk; simp at hg
          simp only [hk, beq_iff_eq, if_false, bind_ok, pure_bind] at hg
          obtain ⟨fieldType, _, hft, v, _, hv, hg⟩ := hg
          obtain rfl := spreadFieldType_ok hft
          simp only [ite_state] at hg
          split at hg
          · simp only [pure_ok] at hg
            obtain ⟨rfl, -⟩ := hg
            refine ⟨key, v.value, rfl, ?_⟩
            intro ρs ρo w ha hs hw rest
            rw [eval_value] at hw
            have := ihE _ _ _ _ _ _ hv ρs ρo w ha hs hw
            simp [Eval.evalProps, this, hk]
            cases Eval.evalProps m fuel ρs rest <;> rfl
          · simp at hg
        | _ => simp at hg

omit [JSNumber N] in
/-- `firstFitting` gives a result of one of its two parsers, from the state it
starts from. -/
theorem firstFitting_ok {A : Type} {x y : TM A} {fits : A → Bool} {s s' : Ctx} {a : A}
    (h : firstFitting x y fits s = .ok a s') : x s = .ok a s' ∨ y s = .ok a s' := by
  simp only [firstFitting] at h
  split at h
  · rename_i b s₁ hx
    split at h
    · obtain ⟨rfl, rfl⟩ : b = a ∧ s₁ = s' := by simpa using h
      exact .inl hx
    · exact .inr h
  · exact .inr h

omit [JSNumber N] in
/-- Fixing the type of an `undefined` argument does not change its value. -/
theorem fixArgs_value (ps : List Ty) (cs : List Code) :
    (fixArgs ps cs).map Code.value = cs.map Code.value := by
  simp only [fixArgs, List.map_map]
  congr 1
  funext c
  simp only [Function.comp]
  split <;> rfl

/-- The type that `optArgs` writes on an argument does not change its value. -/
theorem fieldValue_eval (c : Code) (target : Ty) (ρ : Eval.Env N) :
    IR.Expr.eval fs fuel ρ (c.fieldValue target) = IR.Expr.eval fs fuel ρ c.value := by
  unfold Code.fieldValue
  split
  · cases hcode : IR.Expr.eval fs fuel ρ c.value <;>
      simp [IR.Expr.eval, IR.Expr.evalList, IR.ExprExt.apply, hcode]
  · rfl

theorem fieldValue_into_eval (unions : List UnionInfo) (c : Code) (target : Ty)
    (ρ : Eval.Env N) :
    IR.Expr.eval fs fuel ρ ((c.into unions (some target)).fieldValue target) =
      IR.Expr.eval fs fuel ρ c.value := by
  rw [fieldValue_eval]
  exact eval_into_value fs fuel unions c (some target) ρ

theorem evalList_into_value (unions : List UnionInfo) (expected : Option Ty) (ρ : Eval.Env N) :
    ∀ cs : List Code,
      IR.Expr.evalList fs fuel ρ (cs.map fun c => (c.into unions expected).value) =
        IR.Expr.evalList fs fuel ρ (cs.map Code.value)
  | [] => rfl
  | c :: cs => by
    simp only [List.map_cons, IR.Expr.evalList]
    rw [eval_into_value]
    rw [evalList_into_value unions expected ρ cs]

theorem evalList_optArgs (unions : List UnionInfo) (sol : List (String × Ty)) (ρ : Eval.Env N) :
    ∀ (cs : List Code) (ps : List Ty),
      IR.Expr.evalList fs fuel ρ (optArgs unions sol cs ps) = IR.Expr.evalList fs fuel ρ (cs.map Code.value)
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | c :: cs, p :: ps => by
    have hfirst : ∀ c : Code,
        IR.Expr.eval fs fuel ρ
          (if p matches .optional (.nullable _) then
            if c.value matches .undefined then IR.Expr.nullishUndefined
            else if c.type.isOptional then c.value else c.fieldValue (p.subst sol)
          else if p matches .optional _ && p.isGeneric then
            if c.type == .null || c.type == p.subst sol ||
                c.value matches .undefined || c.value matches .nullishUndefined then c.value
            else .ascribe c.value (p.subst sol).lean
          else c.value) =
          IR.Expr.eval fs fuel ρ c.value := by
      intro c
      by_cases hp : (p matches .optional (.nullable _)) = true
      · simp only [hp, ↓reduceIte]
        by_cases hu : (c.value matches .undefined) = true
        · simp only [hu, ↓reduceIte]
          have hvalue : c.value = .ext .undefined [] := by
            cases hcv : c.value with
            | ext op args => cases op <;> cases args <;> simp_all
            | _ => simp_all
          simp [hvalue, IR.Expr.eval, IR.Expr.evalList, IR.ExprExt.apply]
        · simp only [hu, Bool.false_eq_true, ↓reduceIte]
          by_cases ho : c.type.isOptional = true
          · simp only [ho, ↓reduceIte]
          · simp only [ho, Bool.false_eq_true, ↓reduceIte]
            exact fieldValue_eval fs fuel c _ ρ
      · simp only [hp, Bool.false_eq_true, ↓reduceIte]
        generalize hsub : p.subst sol = target
        cases p with
        | optional inner =>
          by_cases hg : (Ty.optional inner).isGeneric = true
          · simp only [hg]
            by_cases h : c.type == .null || c.type == target ||
              c.value matches .undefined || c.value matches .nullishUndefined
            · simp [h]
            · simp [h, IR.Expr.eval]
          · simp [hg]
        | _ => simp
    simp only [optArgs, List.map_cons, IR.Expr.evalList, evalList_optArgs unions sol ρ cs ps]
    exact congrArg
      (fun x : Option (Val N) =>
        x.bind fun v => (IR.Expr.evalList fs fuel ρ (cs.map Code.value)).bind fun vs => some (v :: vs))
      ((hfirst _).trans (eval_into_value fs fuel unions c (some (p.subst sol)) ρ))

end tolean.TypeScript.Proof
