import tolean.Go.Proof.RunEval

/-!
The two interpreters agree on basic expressions.

A basic expression (`Basic`) reads variables and package constants of the
types `int`, `int64`, `string` and `bool`, or of a type over one of them, and
constants without a type. It combines them with literals, the operators of the
proved subset and calls of functions. It has no index or field. When the variables have the same values in both
interpreters, and calls agree (`CallsAgree`), `Spec/Run.lean` gives the value
that `Spec/Eval.lean` gives, or both panic (`eval_agrees`). A call puts the
variables of the function in the store, after the objects that are there.
-/
namespace tolean.Go.Run

open tolean.Go.Syntax
open tolean.Go.Memory (Panic Store load)
open tolean.Go.Eval (BinOp intLit? stringLit?)

variable {p : Program} {m : Store}

/-! ### Runs with enough fuel -/

theorem Le.of_succ {α : Type} {x : Nat → M α} (h : ∀ n, Le (x n) (x (n + 1))) {n k : Nat}
    (le : n ≤ k) : Le (x n) (x k) := by
  induction le with
  | refl => exact .refl _
  | step _ ih => exact ih.trans (h _)

/-- More fuel keeps the results of `y`. -/
def Mono {α : Type} (y : Nat → M α) : Prop := ∀ {n k}, n ≤ k → Le (y n) (y k)

theorem eval_mono (R : Env) (e : Expr) : Mono (eval p · R e) :=
  Le.of_succ fun n => (grows p n).eval R e

/-- The step `y` ends as `x` does in `Spec/Eval.lean`: with values that `P`
relates, or with a panic. It keeps the objects of the store `m` and can add
others. When `x` has no result, because of its fuel, this says nothing. -/
def Runs {α β : Type} (P : α → β → Prop) (m : Store) (x : Core.Res Eval.Val α) (y : M β) :
    Prop :=
  match x with
  | some (.ok a) => ∃ b m', y m = some (.ok b, m') ∧ P a b ∧ m <+: m'
  | some (.error _) => ∃ e m', y m = some (.error e, m')
  | none => True

/-- `Runs` for expressions: the values are the same value of the kind `k`. -/
abbrev Evals (p : Program) (k : Kind) : Store → Core.Res Eval.Val Eval.Val → M TVal → Prop :=
  Runs fun v w => Has p k v w.1 w.2

theorem Agrees.evals {k : Kind} {x : Core.Res Eval.Val Eval.Val} {y : M TVal}
    (h : Agrees p k m x y) : Evals p k m x y := by
  rcases x with _ | e | v
  · trivial
  · obtain ⟨e, h⟩ := h
    exact ⟨e, m, h⟩
  · obtain ⟨w, t, hv, h⟩ := h
    exact ⟨(w, t), m, h, hv, List.prefix_refl _⟩

/-- Run a next step after two that agree. -/
theorem Runs.bind {α β γ δ : Type} {P : α → β → Prop} {Q : γ → δ → Prop}
    {x : Core.Res Eval.Val α} {y : Nat → M β} (h : ∃ n, Runs P m x (y n)) (hy : Mono y)
    {f : α → Core.Res Eval.Val γ} {g : Nat → β → M δ} (hg : ∀ b, Mono (g · b))
    (hf : ∀ a b m', m <+: m' → P a b → ∃ n, Runs Q m' (f a) (g n b)) :
    ∃ n, Runs Q m (x.andThen f) (y n >>= g n) := by
  obtain ⟨n, h⟩ := h
  rcases x with _ | e | a
  · exact ⟨0, trivial⟩
  · obtain ⟨e, m', h⟩ := h
    exact ⟨n, e, m', by simp [bind_apply, h]⟩
  · obtain ⟨b, m', h, hv, hm⟩ := h
    obtain ⟨n', h'⟩ := hf a b m' hm hv
    have h := hy (Nat.le_max_left n n') _ _ h
    have hg := hg b (Nat.le_max_right n n')
    refine ⟨max n n', ?_⟩
    simp only [Core.Res.andThen_ok]
    rcases hx : f a with _ | e | c <;> rw [hx] at h'
    · trivial
    · obtain ⟨e, m₂, h'⟩ := h'
      exact ⟨e, m₂, by rw [bind_apply, h]; exact hg _ _ h'⟩
    · obtain ⟨d, m₂, h', hv', hm'⟩ := h'
      exact ⟨d, m₂, by rw [bind_apply, h]; exact hg _ _ h', hv', hm.trans hm'⟩

/-- A run with its own fuel gives a run with a larger one. -/
theorem Runs.shift {α β : Type} {P : α → β → Prop} {x : Core.Res Eval.Val α} {y z : Nat → M β}
    (h : ∃ n, Runs P m x (y n)) (d : Nat) (e : ∀ n, z (n + d) = y n) :
    ∃ n, Runs P m x (z n) := by
  obtain ⟨n, h⟩ := h
  exact ⟨n + d, by rw [e]; exact h⟩

/-! ### Functions -/

/-- A variable of the kind `k` takes a value of the kind `k'`: one of its own
kind, or a constant when it is an integer. -/
def Takes (k k' : Kind) : Prop := k' = k ∨ k = .int ∧ k' = .const

/-- What code can use of the package. -/
structure Sigs where
  /-- The kinds of the parameters and of the result of each function. -/
  funcs : String → Option (List Kind × Kind)
  /-- The kinds of the constants, `true` and `false`. -/
  names : String → Option Kind := fun _ => none

/-- The values `vs` in `Spec/Eval.lean` and `ws` in `Spec/Run.lean` are the
same, and parameters of the kinds `ks` take them. -/
inductive Vals (p : Program) : List Kind → List Eval.Val → List TVal → Prop where
  | nil : Vals p [] [] []
  | cons {k k' : Kind} {v : Eval.Val} {w : Memory.Val} {t : Ty} {ks : List Kind}
      {vs : List Eval.Val} {ws : List TVal} :
    Takes k k' → Has p k' v w t → Vals p ks vs ws → Vals p (k :: ks) (v :: vs) ((w, t) :: ws)

/-- A call in `Spec/Eval.lean` of the function `g` with the values `vs`. -/
def applyFunc (q : Eval.Program) (f : Nat) (g : String) (vs : List Eval.Val) :
    Core.Res Eval.Val Eval.Val :=
  match f with
  | 0 => none
  | f + 1 =>
    match q.funcs.lookup g with
    | none => none
    | some (params, body) =>
      if params.length != vs.length then none
      else match Eval.execStmt q f (params.zip vs).reverse body with
        | some (.ret v) => .ok v
        | some (.panic x) => .fail x
        | _ => none

/-- A call in `Spec/Run.lean`. -/
def invokeOne (p : Program) (n : Nat) (fn : Func) (ws : List TVal) : M TVal := do
  match ← invoke p n fn ws false with
  | [v] => return v
  | _ => stuck

/-- Each name of `S` has the same value in both, unless a variable hides it.
Evaluating it changes nothing in the store. -/
def NamesAgree (p : Program) (q : Eval.Program) (S : Sigs) : Prop :=
  ∀ x k, S.names x = some k → ∃ v w t n, Eval.global q x = some v ∧ Has p k v w t ∧
    ∀ (s : Span) (R : Env) (m : Store), R.find x = none →
      eval p n R (.ident s x) m = some (.ok (w, t), m)

/-- The names of `S` agree, and its functions are functions of the package in
both, without state. Calls of them agree when `Spec/Eval.lean` has the fuel
`f`. -/
def CallsAgree (p : Program) (q : Eval.Program) (S : Sigs) (f : Nat) : Prop :=
  NamesAgree p q S ∧ ∀ g ks k, S.funcs g = some (ks, k) →
    Eval.builtin q g = none ∧ q.stateful.contains g = false ∧
    ∃ fn, p.funcs.lookup g = some fn ∧ ∀ vs ws m, Vals p ks vs ws →
      ∃ n, Evals p k m (applyFunc q f g vs) (invokeOne p n fn ws)

/-- `Basic S Γ e k`: the expression `e` is basic and has a value of the kind `k`,
where `Γ` gives the kind of each variable and `S` the functions and constants. An operator on
two integer constants is left out (`opKind`). -/
inductive Basic (S : Sigs) (Γ : String → Option Kind) : Expr → Kind → Prop where
  | var {s : Span} {x : String} {k : Kind} : Γ x = some k → Basic S Γ (.ident s x) k
  | name {s : Span} {x : String} {k : Kind} : S.names x = some k → Γ x = none →
    Basic S Γ (.ident s x) k
  | paren {s : Span} {e : Expr} {k : Kind} : Basic S Γ e k → Basic S Γ (.paren s e) k
  | int {s : Span} {raw : String} {i : Int} :
    intLit? raw = some i → InRange i → Basic S Γ (.lit s .int raw) .const
  | str {s : Span} {raw a : String} :
    stringLit? raw = some a → Basic S Γ (.lit s .string raw) .str
  | binary {s : Span} {op : String} {o : BinOp} {l r : Expr} {k₁ k₂ k : Kind} :
    BinOp.ofString? op = some o → opKind o k₁ k₂ = some k → Basic S Γ l k₁ → Basic S Γ r k₂ →
      Basic S Γ (.binary s op l r) k
  | and {s : Span} {l r : Expr} : Basic S Γ l .bool → Basic S Γ r .bool →
    Basic S Γ (.binary s "&&" l r) .bool
  | or {s : Span} {l r : Expr} : Basic S Γ l .bool → Basic S Γ r .bool →
    Basic S Γ (.binary s "||" l r) .bool
  | not {s : Span} {e : Expr} : Basic S Γ e .bool → Basic S Γ (.unary s "!" e) .bool
  | neg {s : Span} {e : Expr} : Basic S Γ e .int → Basic S Γ (.unary s "-" e) .int
  | call {s s' : Span} {g : String} {args : List Expr} {ks ks' : List Kind} {k : Kind} :
    S.funcs g = some (ks, k) → Γ g = none → args.length = ks.length → ks'.length = ks.length →
      (∀ i (h : i < args.length) (h' : i < ks'.length), Basic S Γ args[i] ks'[i]) →
      (∀ i (h : i < ks.length) (h' : i < ks'.length), Takes ks[i] ks'[i]) →
      Basic S Γ (.call s (.ident s' g) args false) k

/-- The variables that `Γ` has are in both environments, with the same values,
and there are no others. `m` is the store that holds those of
`Spec/Run.lean`. -/
def EnvAgrees (p : Program) (Γ : String → Option Kind) (m : Store) (E : Eval.Env) (R : Env) :
    Prop :=
  ∀ x, match Γ x with
    | some k => x ≠ "_" ∧ ∃ v w a t, E.lookup x = some v ∧ R.find x = some (a, t) ∧
        load m { addr := a } = some w ∧ Has p k v w t
    | none => E.lookup x = none ∧ R.find x = none

theorem load_prefix {m m' : Store} (h : m <+: m') {a : Nat} {w : Memory.Val}
    (hl : load m { addr := a } = some w) : load m' { addr := a } = some w := by
  obtain ⟨l, rfl⟩ := h
  unfold load at hl ⊢
  dsimp only at hl ⊢
  rcases ho : m[a]? with _ | o
  · simp [ho] at hl
  · rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp ho).1]
    exact hl

theorem EnvAgrees.mono {Γ : String → Option Kind} {m m' : Store} {E : Eval.Env} {R : Env}
    (h : EnvAgrees p Γ m E R) (hm : m <+: m') : EnvAgrees p Γ m' E R := by
  intro x
  have := h x
  split at this
  · obtain ⟨h1, v, w, a, t, h2, h3, h4, h5⟩ := this
    exact ⟨h1, v, w, a, t, h2, h3, load_prefix hm h4, h5⟩
  · exact this

theorem eval_binary (n : Nat) (R : Env) (s : Span) {op : String} (l r : Expr)
    (h : op ≠ "&&" ∧ op ≠ "||") : eval p (n + 2) R (.binary s op l r) =
      eval p n R l >>= fun a => eval p n R r >>= fun b => binary p op a b := by
  rw [eval, operand]
  simp [h.1, h.2, Operand.read]

/-- The value of `&&` and `||` when the second operand decides it, for a first
operand of the type `t`. -/
def second (t : Ty) : TVal → M TVal
  | (.bool b, s) => pure (.bool b, match t with | .untypedBool => s | _ => t)
  | _ => stuck

theorem second_bool {b : Bool} {t s : Ty} (ht : IsBool p t ∨ t = .untypedBool)
    (hs : IsBool p s ∨ s = .untypedBool) :
    ∃ u, second t (.bool b, s) m = some (.ok (.bool b, u), m) ∧
      Has p .bool (.bool b) (.bool b) u := by
  refine ⟨_, rfl, ?_⟩
  split
  · exact .bool hs
  · exact .bool ht

theorem eval_logic (n : Nat) (R : Env) (s : Span) {op : String} (l r : Expr)
    (h : op = "&&" ∨ op = "||") : eval p (n + 2) R (.binary s op l r) =
      eval p n R l >>= fun a => match a with
        | (.bool a, t) => if a == (op == "||") then pure (.bool a, t) else
          eval p n R r >>= second t
        | _ => stuck := by
  have h : (op == "&&" || op == "||") = true := by rcases h with rfl | rfl <;> rfl
  rw [eval, operand]
  simp only [h, if_true, bind_assoc]
  refine congrArg _ (funext fun a => ?_)
  obtain ⟨a, t⟩ := a
  cases a <;> try rfl
  dsimp only
  split
  · rfl
  · simp only [pure_bind, bind_assoc]
    refine congrArg _ (funext fun b => ?_)
    obtain ⟨b, s⟩ := b
    cases b <;> cases t <;> rfl

theorem callFunc_eq (q : Eval.Program) (f : Nat) (E : Eval.Env) (g : String) (args : List Expr)
    (h : q.stateful.contains g = false) :
    Eval.callFunc q f E g args = (Eval.evalList q f E args).andThen (applyFunc q f g) := by
  cases f <;> rw [Eval.callFunc] <;>
    simp only [Eval.stateNames, h, Bool.false_eq_true, if_false, Eval.evalIdents] <;> rfl

theorem eval_call (n : Nat) (R : Env) (s s' : Span) {g : String} (args : List Expr) {fn : Func}
    (hR : R.find g = none) (hg : p.funcs.lookup g = some fn) :
    eval p (n + 3) R (.call s (.ident s' g) args false) =
      evalMulti p n R args >>= fun ws => invokeOne p n fn ws := by
  rw [eval, operand, call]
  simp only [stripParens, hR, hg, Option.isSome_none, Bool.false_eq_true, if_false, invokeOne,
    bind_assoc, pure_bind]
  refine congrArg _ (funext fun ws => congrArg _ (funext fun r => ?_))
  rcases r with _ | ⟨_, _ | _⟩ <;> rfl

theorem eval_paren (n : Nat) (R : Env) (s : Span) (e : Expr) :
    eval p (n + 2) R (.paren s e) = eval p (n + 1) R e := by
  simp only [eval, operand]

/-- The value of an expression is the one value on the right of an assignment,
also when the expression is a call. -/
theorem multi_of_eval (R : Env) : ∀ (e : Expr) (n : Nat) (m : Store) (r : Except Panic TVal × Store),
    eval p n R e m = some r → ∃ n', evalMulti p n' R [e] m = some (r.1.map ([·]), r.2)
  | .paren s e, n, m, r, h => by
    match n with
    | 0 => cases h
    | 1 => cases h
    | n + 2 =>
      rw [eval_paren] at h
      obtain ⟨n', h'⟩ := multi_of_eval R e _ m r h
      refine ⟨n', ?_⟩
      cases n' with
      | zero => cases h'
      | succ n' =>
        rw [evalMulti] at h' ⊢
        exact h'
  | .call s g args dots, n, m, r, h => by
    match n with
    | 0 => cases h
    | 1 => cases h
    | n + 2 =>
      rw [eval, operand] at h
      refine ⟨n + 1, ?_⟩
      rw [evalMulti]
      simp only [stripParens]
      rw [bind_apply, bind_apply] at h
      rcases hc : call p n R (.call s g args dots) m with _ | ⟨e | vs, m'⟩ <;> rw [hc] at h
      · cases h
      · simp only [Option.some.injEq] at h
        subst h
        rfl
      · rcases vs with _ | ⟨⟨v, t⟩, _ | _⟩
        · cases h
        · simp only [pure_apply, Operand.read, Option.some.injEq] at h
          subst h
          rfl
        · cases h
  | .ident .., n, m, r, h | .lit .., n, m, r, h | .composite .., n, m, r, h
  | .keyValue .., n, m, r, h | .selector .., n, m, r, h | .index .., n, m, r, h
  | .sliceExpr .., n, m, r, h | .star .., n, m, r, h | .unary .., n, m, r, h
  | .binary .., n, m, r, h | .sliceType .., n, m, r, h | .arrayType .., n, m, r, h
  | .mapType .., n, m, r, h | .structType .., n, m, r, h | .interfaceType .., n, m, r, h
  | .funcType .., n, m, r, h | .ellipsis .., n, m, r, h | .typeAssert .., n, m, r, h
  | .funcLit .., n, m, r, h => by
    refine ⟨n + 1, ?_⟩
    rw [evalMulti]
    simp only [stripParens, bind_apply, h]
    obtain ⟨_ | _, _⟩ := r <;> rfl

theorem multi_of_list {R : Env} : ∀ {args : List Expr} {n : Nat} {m : Store}
    {r : Except Panic (List TVal) × Store}, evalList p n R args m = some r →
      ∃ n', evalMulti p n' R args m = some r
  | [], n, _, _, h => ⟨n + 1, by rw [evalMulti]; exact h; simp⟩
  | _ :: _ :: _, n, _, _, h => ⟨n + 1, by rw [evalMulti]; exact h; simp⟩
  | [e], n, m, r, h => by
    cases n with
    | zero => cases h
    | succ n =>
      rw [evalList, bind_apply] at h
      rcases he : eval p n R e m with _ | ⟨x | v, m'⟩ <;> rw [he] at h
      · cases h
      · obtain ⟨n', h'⟩ := multi_of_eval R e n m _ he
        exact ⟨n', h'.trans h⟩
      · obtain ⟨n', h'⟩ := multi_of_eval R e n m _ he
        cases n with
        | zero => cases he
        | succ n => exact ⟨n', h'.trans (by rw [← h, evalList]; rfl)⟩

/-- The arguments of a call. -/
theorem args_agree {q : Eval.Program} {Γ : String → Option Kind} {f : Nat} {E : Eval.Env}
    {R : Env} : ∀ {args : List Expr} {ks ks' : List Kind} {m : Store}, EnvAgrees p Γ m E R →
      args.length = ks.length → ks'.length = ks.length →
      (∀ i (h : i < args.length) (h' : i < ks'.length), ∀ {m : Store}, EnvAgrees p Γ m E R →
        ∃ n, Evals p ks'[i] m (Eval.eval q f E args[i]) (eval p n R args[i])) →
      (∀ i (h : i < ks.length) (h' : i < ks'.length), Takes ks[i] ks'[i]) →
      ∃ n, Runs (Vals p ks) m (Eval.evalList q f E args) (evalList p n R args)
  | [], [], _, m, _, _, _, _, _ => ⟨1, by
      rw [Eval.evalList, evalList]
      exact ⟨[], m, rfl, .nil, List.prefix_refl _⟩⟩
  | e :: es, k :: ks, k' :: ks', m, env, h1, h2, ih, ht => by
    rw [Eval.evalList]
    refine Runs.shift (y := fun n => eval p n R e >>= fun v => evalList p n R es >>= fun vs =>
      pure (v :: vs)) ?_ 1 fun n => by rw [evalList]
    refine Runs.bind (ih 0 (by simp) (by simp) env) (eval_mono R e)
      (fun _ _ _ le => .bind (Le.of_succ (fun n => (grows p n).evalList R es) le) fun _ =>
        .refl _) fun v w m' hm hv => ?_
    refine Runs.bind (args_agree (ks := ks) (ks' := ks') (env.mono hm) (by simpa using h1)
      (by simpa using h2)
      (fun i h h' => ih (i + 1) (by simpa using h) (by simpa using h'))
      (fun i h h' => ht (i + 1) (by simpa using h) (by simpa using h')))
      (Le.of_succ fun n => (grows p n).evalList R es) (fun _ _ _ _ => .refl _)
      fun vs ws m₂ _ hvs => ⟨0, w :: ws, m₂, rfl, ?_, List.prefix_refl _⟩
    exact .cons (ht 0 (by simp) (by simp)) hv hvs

theorem Runs.multi {α : Type} {P : α → List TVal → Prop} {x : Core.Res Eval.Val α} {R : Env}
    {args : List Expr} (h : ∃ n, Runs P m x (evalList p n R args)) :
    ∃ n, Runs P m x (evalMulti p n R args) := by
  obtain ⟨n, h⟩ := h
  rcases x with _ | e | a
  · exact ⟨0, trivial⟩
  · obtain ⟨e, m', h⟩ := h
    obtain ⟨n', h⟩ := multi_of_list h
    exact ⟨n', e, m', h⟩
  · obtain ⟨b, m', h, h'⟩ := h
    obtain ⟨n', h⟩ := multi_of_list h
    exact ⟨n', b, m', h, h'⟩

theorem eval_agrees {q : Eval.Program} {S : Sigs} {f : Nat} (calls : CallsAgree p q S f)
    {Γ : String → Option Kind} {E : Eval.Env} {R : Env} {e : Expr} {k : Kind}
    (h : Basic S Γ e k) : ∀ {m : Store}, EnvAgrees p Γ m E R →
      ∃ n, Evals p k m (Eval.eval q f E e) (eval p n R e) := by
  induction h with
  | @var s x k hx =>
    intro m env
    have := env x
    rw [hx] at this
    obtain ⟨ne, v, w, a, t, hv, ha, hl, hh⟩ := this
    rw [Eval.eval]
    simp only [Eval.evalIdent, hv, Core.Res.ok]
    refine ⟨2, (w, t), m, ?_, hh, List.prefix_refl _⟩
    rw [eval]
    unfold operand
    simp [ne, ha, bind_apply, Operand.read, Operand.locate, partOf, Part.steps, ofRes, reads,
      ofOption, hl]
  | @name s x k hx hΓ =>
    intro m env
    have hn := env x
    rw [hΓ] at hn
    obtain ⟨v, w, t, n, hv, hh, h⟩ := calls.1 x k hx
    rw [Eval.eval]
    simp only [Eval.evalIdent, hn.1, hv, Core.Res.lift]
    exact ⟨n, (w, t), m, h s R m hn.2, hh, List.prefix_refl _⟩
  | @paren s e k _ ih =>
    intro m env
    rw [Eval.eval]
    refine Runs.shift (y := fun n => eval p (n + 1) R e) ?_ 2 fun n => ?_
    · obtain ⟨n, h⟩ := ih env
      refine ⟨n, ?_⟩
      rcases hx : Eval.eval q f E e with _ | _ | _ <;> rw [hx] at h
      · trivial
      · obtain ⟨e, m', h⟩ := h
        exact ⟨e, m', eval_mono R _ (Nat.le_succ n) _ _ h⟩
      · obtain ⟨w, m', h, h'⟩ := h
        exact ⟨w, m', eval_mono R _ (Nat.le_succ n) _ _ h, h'⟩
    · exact eval_paren n R s e
  | @int s raw i hi hr =>
    intro m env
    rw [Eval.eval]
    simp only [hi, Core.Res.lift]
    refine ⟨2, (.int i, .untypedInt), m, ?_, .const hr, List.prefix_refl _⟩
    rw [eval, operand]
    simp [hi, Operand.read, ofOption]
  | @str s raw a ha =>
    intro m env
    rw [Eval.eval]
    simp only [ha, Core.Res.lift]
    refine ⟨2, (.str a, .untypedString), m, ?_, .str (.inr rfl), List.prefix_refl _⟩
    rw [eval, operand]
    simp [ha, Operand.read, ofOption]
  | @binary s op o l r k₁ k₂ k ho hk _ _ ihl ihr =>
    intro m env
    have ne : op ≠ "&&" ∧ op ≠ "||" := by
      constructor <;> rintro rfl <;> cases Option.some.inj ho <;> simp [opKind] at hk
    have hE : Eval.eval q f E (.binary s op l r) = (Eval.eval q f E l).andThen fun x =>
        (Eval.eval q f E r).andThen fun y => Eval.operate o x y := by
      rw [Eval.eval]
      cases o <;> simp_all [opKind]
    rw [hE]
    refine Runs.shift ?_ 2 fun n => eval_binary n R s l r ne
    refine Runs.bind (ihl env) (eval_mono R l)
      (fun _ _ _ le => .bind (eval_mono R r le) fun _ => .refl _) fun v₁ w₁ m₁ hm h₁ => ?_
    exact Runs.bind (ihr (env.mono hm)) (eval_mono R r) (fun _ _ _ _ => .refl _)
      fun v₂ w₂ m₂ _ h₂ => ⟨0, (binary_agrees ho hk h₁ h₂).evals⟩
  | @and s l r _ _ ihl ihr =>
    intro m env
    rw [Eval.eval]
    simp only [BinOp.ofString?]
    refine Runs.shift ?_ 2 fun n => eval_logic n R s l r (.inl rfl)
    refine Runs.bind (ihl env) (eval_mono R l) (fun a _ _ le => ?_) fun v₁ w₁ m₁ hm h₁ => ?_
    · dsimp only
      split
      · split
        · exact .refl _
        · exact .bind (eval_mono R r le) fun _ => .refl _
      · exact .refl _
    · obtain ⟨w₁, t₁⟩ := w₁
      cases h₁ with | @bool a _ h₁ =>
      cases a
      · exact ⟨0, (.bool false, t₁), m₁, by simp, .bool h₁, List.prefix_refl _⟩
      · refine Runs.shift (y := fun n => eval p n R r >>= second t₁) ?_ 0 fun n => by simp
        refine Runs.bind (ihr (env.mono hm)) (eval_mono R r) (fun _ _ _ _ => .refl _)
          fun v₂ w₂ m₂ _ h₂ => ?_
        obtain ⟨w₂, t₂⟩ := w₂
        cases h₂ with | @bool b _ h₂ =>
        obtain ⟨u, hu, hv⟩ := second_bool (m := m₂) (b := b) h₁ h₂
        exact ⟨0, _, m₂, hu, hv, List.prefix_refl _⟩
  | @or s l r _ _ ihl ihr =>
    intro m env
    rw [Eval.eval]
    simp only [BinOp.ofString?]
    refine Runs.shift ?_ 2 fun n => eval_logic n R s l r (.inr rfl)
    refine Runs.bind (ihl env) (eval_mono R l) (fun a _ _ le => ?_) fun v₁ w₁ m₁ hm h₁ => ?_
    · dsimp only
      split
      · split
        · exact .refl _
        · exact .bind (eval_mono R r le) fun _ => .refl _
      · exact .refl _
    · obtain ⟨w₁, t₁⟩ := w₁
      cases h₁ with | @bool a _ h₁ =>
      cases a
      · refine Runs.shift (y := fun n => eval p n R r >>= second t₁) ?_ 0 fun n => by simp
        refine Runs.bind (ihr (env.mono hm)) (eval_mono R r) (fun _ _ _ _ => .refl _)
          fun v₂ w₂ m₂ _ h₂ => ?_
        obtain ⟨w₂, t₂⟩ := w₂
        cases h₂ with | @bool b _ h₂ =>
        obtain ⟨u, hu, hv⟩ := second_bool (m := m₂) (b := b) h₁ h₂
        exact ⟨0, _, m₂, hu, hv, List.prefix_refl _⟩
      · exact ⟨0, (.bool true, t₁), m₁, by simp, .bool h₁, List.prefix_refl _⟩
  | @not s e _ ih =>
    intro m env
    have hE : Eval.eval q f E (.unary s "!" e) = (Eval.eval q f E e).andThen fun x =>
        Core.Res.lift (Eval.unary "!" x) := by rw [Eval.eval]
    rw [hE]
    refine Runs.shift (y := fun n => eval p n R e >>= fun a => unary p "!" a) ?_ 2 fun n => ?_
    · refine Runs.bind (ih env) (eval_mono R e) (fun _ _ _ _ => .refl _) fun v w m' _ h => ?_
      obtain ⟨w, t⟩ := w
      cases h with | @bool b _ h =>
      have : ∃ u, under p t = some u := by
        rcases h with h | rfl
        · exact ⟨_, h⟩
        · exact ⟨_, under_untypedBool⟩
      obtain ⟨u, hu⟩ := this
      exact ⟨0, (.bool !b, t), m', by simp [unary, ofOption, hu], .bool h, List.prefix_refl _⟩
    · rw [eval, operand]
      · simp [Operand.read]
      · simp
  | @neg s e _ ih =>
    intro m env
    have hE : Eval.eval q f E (.unary s "-" e) = (Eval.eval q f E e).andThen fun x =>
        Core.Res.lift (Eval.unary "-" x) := by rw [Eval.eval]
    rw [hE]
    refine Runs.shift (y := fun n => eval p n R e >>= fun a => unary p "-" a) ?_ 2 fun n => ?_
    · refine Runs.bind (ih env) (eval_mono R e) (fun _ _ _ _ => .refl _) fun v w m' _ h => ?_
      obtain ⟨w, t⟩ := w
      cases h with | @int i _ h _ =>
      obtain ⟨name, hu⟩ := id h
      exact ⟨0, (.int (wrap64 (-i)), t), m', by simp [unary, ofOption, hu, wrap_eq_wrap64],
        .int h (wrap64_inRange _), List.prefix_refl _⟩
    · rw [eval, operand]
      · simp [Operand.read]
      · simp
  | @call s s' g args ks ks' k hS hΓ h1 h2 _ ht ih =>
    intro m env
    obtain ⟨hb, hs, fn, hfn, hcall⟩ := calls.2 g ks k hS
    have hn := env g
    rw [hΓ] at hn
    have hE : Eval.eval q f E (.call s (.ident s' g) args false) =
        (Eval.evalList q f E args).andThen (applyFunc q f g) := by
      rw [Eval.eval]
      simp only [hn.1, hb, Option.isSome_none, Bool.false_eq_true, if_false]
      exact callFunc_eq q f E g args hs
    rw [hE]
    refine Runs.shift ?_ 3 fun n => eval_call n R s s' args hn.2 hfn
    exact Runs.bind (Runs.multi (args_agree env h1 h2 (fun i h h' => ih i h h') ht))
      (Le.of_succ fun n => (grows p n).evalMulti R args)
      (fun ws _ _ le => .bind (Le.of_succ (fun n => (grows p n).invoke fn ws false) le)
        fun _ => .refl _)
      fun vs ws m' _ hv => hcall vs ws m' hv

end tolean.Go.Run
