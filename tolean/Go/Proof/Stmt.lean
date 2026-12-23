import tolean.Go.Proof.Expr
import tolean.Go.Proof.Switch
import tolean.Go.Proof.LoopScope
import tolean.Go.Proof.Unused

/-!
The translation of a statement list means what the statements mean.

`stmts_sound` states it for `translateStmts`, with `StmtSim`. When the output
body returns a value, the interpreter returns the same value. When the output
body ends, as the body of a branch does, the interpreter ends too, and its
environment agrees with the output's.

The interpreter keeps one environment and changes a variable in place, while
the output binds a new name for each change. So the proof tracks where the
interpreter's environment differs from the one it started with. A `Frame`
says that the names are the same and in the same places, and that only the
names the statements may assign have new values. The bindings that a
statement list declares come in front, and the translator's `declare` makes
sure that none of them is a name already in scope.

The proof follows the one for TypeScript in `tolean/TypeScript/Proof/Stmt.lean`.
Calls are still the hypothesis `CallsAgree`, as in `Proof/Expr.lean`.
-/
namespace tolean.Go.Proof

open tolean.Go tolean.Go.Syntax tolean.Go.Pure
open tolean.Go.Eval (Val Outcome BinOp AssignKind)

/-! ### Environments -/

theorem lookup_cons_eq (x : String) (w : Val) (ρ : Eval.Env) :
    List.lookup x ((x, w) :: ρ) = some w := by
  simp [List.lookup]

theorem lookup_cons_ne {x n : String} (w : Val) (ρ : Eval.Env) (h : n ≠ x) :
    List.lookup n ((x, w) :: ρ) = List.lookup n ρ := by
  have : (n == x) = false := by simpa using h
  simp [List.lookup, this]

theorem Env.lookup_set_same : ∀ (ρ : Eval.Env) (n : String) (v : Val), (ρ.lookup n).isSome →
    (ρ.set n v).lookup n = some v
  | [], _, _, h => by simp at h
  | (k, w) :: rest, n, v, h => by
    simp only [Eval.Env.set]
    by_cases hk : k = n
    · subst hk; simp
    · have h1 : (k == n) = false := by simpa using hk
      simp only [h1, Bool.false_eq_true, ↓reduceIte, lookup_cons_ne _ _ (Ne.symm hk)]
      rw [lookup_cons_ne _ _ (Ne.symm hk)] at h
      exact Env.lookup_set_same rest n v h

theorem Env.lookup_set_ne : ∀ (ρ : Eval.Env) (n k : String) (v : Val), n ≠ k →
    (ρ.set n v).lookup k = ρ.lookup k
  | [], _, _, _, _ => rfl
  | (j, w) :: rest, n, k, v, h => by
    simp only [Eval.Env.set]
    by_cases hj : j = n
    · subst hj
      simp [lookup_cons_ne _ _ (Ne.symm h)]
    · have h1 : (j == n) = false := by simpa using hj
      simp only [h1, Bool.false_eq_true, ↓reduceIte]
      by_cases hk : k = j
      · subst hk; simp
      · rw [lookup_cons_ne _ _ hk, lookup_cons_ne _ _ hk]
        exact Env.lookup_set_ne rest n k v h

/-! ### Frames -/

/-- `ρ'` has the names of `ρ` in the same places, and the same value for each
name outside `changes`. -/
def Frame (changes : List String) : Eval.Env → Eval.Env → Prop
  | [], [] => True
  | p :: ρ', q :: ρ => p.1 = q.1 ∧ (p.1 ∉ changes → p.2 = q.2) ∧ Frame changes ρ' ρ
  | _, _ => False

variable {c c₁ c₂ : List String}

theorem Frame.refl (c : List String) : ∀ ρ : Eval.Env, Frame c ρ ρ
  | [] => trivial
  | _ :: ρ => ⟨rfl, fun _ => rfl, Frame.refl c ρ⟩

theorem Frame.length : ∀ {ρ' ρ : Eval.Env}, Frame c ρ' ρ → ρ'.length = ρ.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, ⟨_, _, h⟩ => by simp [h.length]
  | [], _ :: _, h | _ :: _, [], h => h.elim

theorem Frame.mono (hc : ∀ n, n ∈ c → n ∈ c₁) : ∀ {ρ' ρ : Eval.Env}, Frame c ρ' ρ → Frame c₁ ρ' ρ
  | [], [], _ => trivial
  | _ :: _, _ :: _, ⟨hk, hv, h⟩ => ⟨hk, fun hn => hv fun hn' => hn (hc _ hn'), h.mono hc⟩
  | [], _ :: _, h | _ :: _, [], h => h.elim

theorem Frame.trans : ∀ {ρ₂ ρ₁ ρ : Eval.Env}, Frame c₂ ρ₂ ρ₁ → Frame c₁ ρ₁ ρ → Frame (c₁ ++ c₂) ρ₂ ρ
  | [], [], [], _, _ => trivial
  | _ :: _, _ :: _, _ :: _, ⟨hk, hv, h⟩, ⟨hk', hv', h'⟩ =>
    ⟨hk.trans hk', fun hn => by
      simp only [List.mem_append, not_or] at hn
      rw [hv hn.2, hv' (hk ▸ hn.1)], h.trans h'⟩
  | [], _ :: _, _, h, _ | _ :: _, [], _, h, _ => h.elim
  | [], [], _ :: _, _, h | _ :: _, _ :: _, [], _, h => h.elim

theorem Frame.lookup {n : String} (hn : n ∉ c) :
    ∀ {ρ' ρ : Eval.Env}, Frame c ρ' ρ → ρ'.lookup n = ρ.lookup n
  | [], [], _ => rfl
  | (k, v) :: _, (k', v') :: _, ⟨hk, hv, h⟩ => by
    simp only at hk hv
    subst hk
    by_cases hnk : n = k
    · subst hnk; simp [hv hn]
    · rw [lookup_cons_ne _ _ hnk, lookup_cons_ne _ _ hnk]
      exact h.lookup hn
  | [], _ :: _, h | _ :: _, [], h => h.elim

theorem Frame.isSome (n : String) :
    ∀ {ρ' ρ : Eval.Env}, Frame c ρ' ρ → (ρ'.lookup n).isSome = (ρ.lookup n).isSome
  | [], [], _ => rfl
  | (k, v) :: _, (k', v') :: _, ⟨hk, _, h⟩ => by
    simp only at hk
    subst hk
    by_cases hnk : n = k
    · subst hnk; simp
    · rw [lookup_cons_ne _ _ hnk, lookup_cons_ne _ _ hnk]
      exact h.isSome n
  | [], _ :: _, h | _ :: _, [], h => h.elim

theorem Frame.set {n : String} {v : Val} (hn : n ∈ c) : ∀ ρ : Eval.Env, Frame c (ρ.set n v) ρ
  | [] => trivial
  | (k, w) :: ρ => by
    simp only [Eval.Env.set]
    split
    · rename_i hk
      have : k = n := by simpa using hk
      subst this
      exact ⟨rfl, fun h => absurd hn h, Frame.refl c ρ⟩
    · exact ⟨rfl, fun _ => rfl, Frame.set hn ρ⟩

theorem Frame.mem {p : String × Val} :
    ∀ {ρ' ρ : Eval.Env}, Frame c ρ' ρ → p ∈ ρ' → ∃ q ∈ ρ, p.1 = q.1
  | _ :: _, q :: _, ⟨hk, _, h⟩, hp => by
    rcases List.mem_cons.mp hp with rfl | hp
    · exact ⟨q, List.mem_cons_self .., hk⟩
    · obtain ⟨q', hq', hk'⟩ := Frame.mem h hp
      exact ⟨q', List.mem_cons_of_mem _ hq', hk'⟩
  | [], _, _, hp => by simp at hp
  | _ :: _, [], h, _ => h.elim

theorem Frame.split : ∀ {ρ' a b : Eval.Env}, Frame c ρ' (a ++ b) →
    ∃ ρ₁ ρ₂, ρ' = ρ₁ ++ ρ₂ ∧ Frame c ρ₁ a ∧ Frame c ρ₂ b
  | ρ', [], b, h => ⟨[], ρ', rfl, trivial, h⟩
  | p :: ρ', q :: a, b, ⟨hk, hv, h⟩ => by
    obtain ⟨ρ₁, ρ₂, rfl, h₁, h₂⟩ := Frame.split h
    exact ⟨p :: ρ₁, ρ₂, rfl, ⟨hk, hv, h₁⟩, h₂⟩
  | [], _ :: _, _, h => h.elim

theorem lookup_append_fresh {n : String} :
    ∀ {new : Eval.Env} (mod : Eval.Env), (∀ p ∈ new, p.1 ≠ n) → (new ++ mod).lookup n = mod.lookup n
  | [], _, _ => rfl
  | (k, v) :: new, mod, h => by
    have hk : n ≠ k := Ne.symm (h (k, v) (List.mem_cons_self ..))
    rw [List.cons_append, lookup_cons_ne _ _ hk]
    exact lookup_append_fresh mod fun p hp => h p (List.mem_cons_of_mem _ hp)

theorem bindState_lookup {inner : Eval.Env} :
    ∀ {names : List String} {outer ρ : Eval.Env}, IR.bindState names inner outer = some ρ →
      ∀ n, ρ.lookup n = if n ∈ names then inner.lookup n else outer.lookup n
  | [], outer, ρ, h, n => by
    simp [IR.bindState] at h; subst h; simp
  | k :: ks, outer, ρ, h, n => by
    simp only [IR.bindState, List.foldlM_cons] at h
    cases hk : inner.lookup k with
    | none => simp [hk] at h
    | some w =>
      simp only [hk] at h
      have hmid : ∀ m, (if (outer.lookup k).isSome then Eval.Env.set outer k w else (k, w) :: outer).lookup m =
          if m = k then some w else outer.lookup m := by
        intro m
        split
        · next hs =>
          by_cases hm : m = k
          · subst hm; simp [Env.lookup_set_same _ _ _ hs]
          · simp [hm, Env.lookup_set_ne _ _ _ _ (Ne.symm hm)]
        · by_cases hm : m = k
          · subst hm; simp
          · simp [hm, lookup_cons_ne _ _ hm]
      have := bindState_lookup (names := ks) (by simpa [IR.bindState] using h) n
      rw [this, hmid]
      by_cases hn : n = k
      · subst hn; by_cases hm : n ∈ ks <;> simp [hm, hk]
      · by_cases hm : n ∈ ks <;> simp [hm, hn]

/-! ### The translator's scope -/

theorem has_append (env : Pure.Env) (x : String) (ty : Ty) (n : String) :
    (env ++ [Local.mk x ty]).has n = (env.has n || x == n) := by
  simp only [Pure.Env.has, Pure.Env.lookup, List.find?_append]
  cases env.find? (·.name == n) <;> simp [List.find?]
  split <;> simp_all

theorem has_iff (env : Pure.Env) (n : String) : env.has n = true ↔ ∃ l ∈ env, l.name = n := by
  simp [Pure.Env.has, Pure.Env.lookup, List.find?_isSome]

theorem mem_changedNames {ss : List Stmt} {env : Pure.Env} {n : String} :
    n ∈ changedNames ss env ↔ env.has n = true ∧ n ∈ changesList ss := by
  rw [has_iff]
  simp only [changedNames, List.mem_map, List.mem_filter, List.contains_iff_mem]
  constructor
  · rintro ⟨l, ⟨hl, hc⟩, rfl⟩; exact ⟨⟨l, hl, rfl⟩, by simpa using hc⟩
  · rintro ⟨⟨l, hl, rfl⟩, hc⟩; exact ⟨l, ⟨hl, by simpa using hc⟩, rfl⟩

theorem changesList_append (a b : List Stmt) : changesList (a ++ b) = changesList a ++ changesList b := by
  induction a with
  | nil => simp [changesList]
  | cons s rest ih => simp [changesList, ih]

theorem changesList_block (t : Stmt) : changesList (blockStatements t) = stmtChanges t := by
  cases t <;> simp [blockStatements, changesList, stmtChanges]

theorem changesList_else (els : Option Stmt) : changesList (elseStatements els) = changesOption els := by
  cases els <;> simp [elseStatements, changesOption, changesList_block, changesList]

/-! ### The interpreter on statements -/

variable (p : Eval.Program) (fs : Funcs) (fuel : Nat)

theorem exec_nil (ρ : Eval.Env) : Eval.exec p fuel ρ [] = some (.normal ρ) := by
  rw [Eval.exec]

theorem exec_cons (s : Stmt) (rest : List Stmt) (ρ : Eval.Env) :
    Eval.exec p fuel ρ (s :: rest) = (Eval.execStmt p fuel ρ s).bind fun
      | .ret v => some (.ret v)
      | .panic x => some (.panic x)
      | .brk ρ' => some (.brk ρ')
      | .cont ρ' => some (.cont ρ')
      | .normal ρ' => Eval.exec p fuel ρ' rest := by
  rw [Eval.exec]; rfl

theorem exec_cons_normal {s : Stmt} {rest : List Stmt} {ρ ρ' : Eval.Env}
    (h : Eval.execStmt p fuel ρ s = some (.normal ρ')) :
    Eval.exec p fuel ρ (s :: rest) = Eval.exec p fuel ρ' rest := by
  rw [exec_cons, h]; rfl

theorem exec_cons_ret {s : Stmt} {rest : List Stmt} {ρ : Eval.Env} {v : Val}
    (h : Eval.execStmt p fuel ρ s = some (.ret v)) :
    Eval.exec p fuel ρ (s :: rest) = some (.ret v) := by
  rw [exec_cons, h]; rfl

theorem exec_cons_panic {s : Stmt} {rest : List Stmt} {ρ : Eval.Env} {x : Val}
    (h : Eval.execStmt p fuel ρ s = some (.panic x)) :
    Eval.exec p fuel ρ (s :: rest) = some (.panic x) := by
  rw [exec_cons, h]; rfl

/-- How statements end with an environment: they run to their end, or they
run `break` or `continue`. -/
inductive Jump where
  | next
  | brk
  | cont

/-- The outcome of statements that end the way `k` says. -/
def Jump.out : Jump → Eval.Env → Outcome
  | .next, e => .normal e
  | .brk, e => .brk e
  | .cont, e => .cont e

theorem leave_out (k : Jump) (ρ e : Eval.Env) :
    leave ρ (k.out e) = k.out (e.drop (e.length - ρ.length)) := by
  cases k <;> rfl

/-- A `break` or a `continue` skips the statements after it. -/
theorem exec_cons_stop {s : Stmt} {rest : List Stmt} {ρ e : Eval.Env} {k : Jump}
    (hk : k ≠ .next) (h : Eval.execStmt p fuel ρ s = some (k.out e)) :
    Eval.exec p fuel ρ (s :: rest) = some (k.out e) := by
  rw [exec_cons, h]
  cases k
  · exact absurd rfl hk
  · rfl
  · rfl

theorem exec_single (t : Stmt) (ρ : Eval.Env) : Eval.exec p fuel ρ [t] = Eval.execStmt p fuel ρ t := by
  rw [exec_cons]
  cases h : Eval.execStmt p fuel ρ t with
  | none => rfl
  | some o => cases o <;> simp [exec_nil]

theorem blockStatements_eq (t : Stmt) :
    blockStatements t = [t] ∨ ∃ sp body, t = .block sp body ∧ blockStatements t = body := by
  cases t <;> simp [blockStatements]

theorem exec_single_out {t : Stmt} {ρ e : Eval.Env} {k : Jump}
    (h : Eval.execStmt p fuel ρ t = some (k.out e)) : Eval.exec p fuel ρ [t] = some (k.out e) := by
  rw [exec_single, h]

theorem execStmt_block (sp : Span) (body : List Stmt) (ρ : Eval.Env) :
    Eval.execStmt p fuel ρ (.block sp body) = (Eval.exec p fuel ρ body).bind fun
      | .ret v => some (.ret v)
      | .panic x => some (.panic x)
      | .normal ρ' => some (.normal (ρ'.drop (ρ'.length - ρ.length)))
      | .brk ρ' => some (.brk (ρ'.drop (ρ'.length - ρ.length)))
      | .cont ρ' => some (.cont (ρ'.drop (ρ'.length - ρ.length))) := by
  rw [Eval.execStmt]; rfl

theorem block_ret (t : Stmt) {ρ : Eval.Env} {v : Val}
    (h : Eval.exec p fuel ρ (blockStatements t) = some (.ret v)) :
    Eval.execStmt p fuel ρ t = some (.ret v) := by
  rcases blockStatements_eq t with h1 | ⟨sp, body, rfl, h1⟩
  · rwa [h1, exec_single] at h
  · rw [h1] at h
    rw [execStmt_block, h]
    rfl

theorem block_panic (t : Stmt) {ρ : Eval.Env} {x : Val}
    (h : Eval.exec p fuel ρ (blockStatements t) = some (.panic x)) :
    Eval.execStmt p fuel ρ t = some (.panic x) := by
  rcases blockStatements_eq t with h1 | ⟨sp, body, rfl, h1⟩
  · rwa [h1, exec_single] at h
  · rw [h1] at h
    rw [execStmt_block, h]
    rfl

theorem block_jump (t : Stmt) {ρ new mod : Eval.Env} {c : List String} {k : Jump}
    (h : Eval.exec p fuel ρ (blockStatements t) = some (k.out (new ++ mod))) (hf : Frame c mod ρ) :
    ∃ e, Eval.execStmt p fuel ρ t = some (k.out e) ∧ e.drop (e.length - ρ.length) = mod := by
  have hlen := hf.length
  rcases blockStatements_eq t with h1 | ⟨sp, body, rfl, h1⟩
  · rw [h1, exec_single] at h
    refine ⟨new ++ mod, h, ?_⟩
    have : (new ++ mod).length - ρ.length = new.length := by simp [hlen]
    rw [this, List.drop_left]
  · rw [h1] at h
    refine ⟨mod, ?_, by simp [hlen]⟩
    rw [execStmt_block, h]
    cases k <;> simp [Jump.out, hlen]

theorem execStmt_if (sp : Span) (c : Expr) (t : Stmt) (els : Option Stmt) (ρ : Eval.Env) (b : Bool)
    (hc : Eval.eval p fuel ρ c = some (.ok (.bool b))) :
    Eval.execStmt p fuel ρ (.ifStmt sp none c t els) = (do
      let out ← if b then Eval.execStmt p fuel ρ t
        else match els with
          | some f => Eval.execStmt p fuel ρ f
          | none => some (.normal ρ)
      match out with
      | .ret v => some (.ret v)
      | .panic x => some (.panic x)
      | .normal ρ' => some (.normal (ρ'.drop (ρ'.length - ρ.length)))
      | .brk ρ' => some (.brk (ρ'.drop (ρ'.length - ρ.length)))
      | .cont ρ' => some (.cont (ρ'.drop (ρ'.length - ρ.length)))) := by
  rw [Eval.execStmt, hc]; rfl

/-- The statements of the branch that the test picks. -/
def branchOf (b : Bool) (t : Stmt) (els : Option Stmt) : List Stmt :=
  if b then blockStatements t else elseStatements els

theorem if_ret {sp : Span} {c : Expr} {t : Stmt} {els : Option Stmt} {ρ : Eval.Env} {b : Bool}
    {v : Val} (hc : Eval.eval p fuel ρ c = some (.ok (.bool b)))
    (hex : Eval.exec p fuel ρ (branchOf b t els) = some (.ret v)) :
    Eval.execStmt p fuel ρ (.ifStmt sp none c t els) = some (.ret v) := by
  rw [execStmt_if p fuel sp c t els ρ b hc]
  unfold branchOf at hex
  cases b
  · cases els with
    | none => simp [elseStatements, exec_nil] at hex
    | some f =>
      simp only [elseStatements, Bool.false_eq_true, ↓reduceIte] at hex ⊢
      simp [block_ret p fuel f hex]
  · simp only [↓reduceIte] at hex ⊢
    simp [block_ret p fuel t hex]

theorem if_panic {sp : Span} {c : Expr} {t : Stmt} {els : Option Stmt} {ρ : Eval.Env} {b : Bool}
    {x : Val} (hc : Eval.eval p fuel ρ c = some (.ok (.bool b)))
    (hex : Eval.exec p fuel ρ (branchOf b t els) = some (.panic x)) :
    Eval.execStmt p fuel ρ (.ifStmt sp none c t els) = some (.panic x) := by
  rw [execStmt_if p fuel sp c t els ρ b hc]
  unfold branchOf at hex
  cases b
  · cases els with
    | none => simp [elseStatements, exec_nil] at hex
    | some f =>
      simp only [elseStatements, Bool.false_eq_true, ↓reduceIte] at hex ⊢
      simp [block_panic p fuel f hex]
  · simp only [↓reduceIte] at hex ⊢
    simp [block_panic p fuel t hex]

theorem if_jump {sp : Span} {c : Expr} {t : Stmt} {els : Option Stmt} {ρ new mod : Eval.Env}
    {b : Bool} {cs : List String} {k : Jump} (hc : Eval.eval p fuel ρ c = some (.ok (.bool b)))
    (hex : Eval.exec p fuel ρ (branchOf b t els) = some (k.out (new ++ mod)))
    (hf : Frame cs mod ρ) :
    Eval.execStmt p fuel ρ (.ifStmt sp none c t els) = some (k.out mod) := by
  rw [execStmt_if p fuel sp c t els ρ b hc]
  unfold branchOf at hex
  have hlen := hf.length
  cases b
  · cases els with
    | none =>
      cases k <;> simp only [Jump.out, elseStatements, Bool.false_eq_true, ↓reduceIte, exec_nil,
        Option.some.injEq, Outcome.normal.injEq, reduceCtorEq] at hex
      have hl : new.length = 0 := by
        have := congrArg List.length hex
        simp only [List.length_append] at this
        omega
      rw [List.length_eq_zero_iff] at hl
      subst hl
      simp only [List.nil_append] at hex
      subst hex
      simp [Jump.out]
    | some f =>
      simp only [elseStatements, Bool.false_eq_true, ↓reduceIte] at hex ⊢
      obtain ⟨e', h1, h2⟩ := block_jump p fuel f hex hf
      cases k <;> simp_all [Jump.out]
  · simp only [↓reduceIte] at hex ⊢
    obtain ⟨e', h1, h2⟩ := block_jump p fuel t hex hf
    cases k <;> simp_all [Jump.out]

theorem if_normal {sp : Span} {c : Expr} {t : Stmt} {els : Option Stmt} {ρ new mod : Eval.Env}
    {b : Bool} {cs : List String} (hc : Eval.eval p fuel ρ c = some (.ok (.bool b)))
    (hex : Eval.exec p fuel ρ (branchOf b t els) = some (.normal (new ++ mod)))
    (hf : Frame cs mod ρ) :
    Eval.execStmt p fuel ρ (.ifStmt sp none c t els) = some (.normal mod) :=
  if_jump (k := .next) p fuel hc hex hf

/-! ### The output on bodies -/

theorem out_value {e : IR.Expr} {ρ : Eval.Env} {o : Outcome}
    (h : IR.Body.exec fs fuel ρ (.value e) = some o) :
    ∃ v, IR.Expr.eval fs fuel ρ e = some v ∧ o = .ret v := by
  simp only [IR.Body.exec] at h
  cases he : IR.Expr.eval fs fuel ρ e with
  | none => simp [he] at h
  | some v => simp [he] at h; exact ⟨v, rfl, h.symm⟩

theorem out_throw {e : IR.Expr} {ρ : Eval.Env} {o : Outcome}
    (h : IR.Body.exec fs fuel ρ (.throw e) = some o) :
    ∃ v, IR.Expr.eval fs fuel ρ e = some v ∧ o = .panic v := by
  simp only [IR.Body.exec] at h
  cases he : IR.Expr.eval fs fuel ρ e with
  | none => simp [he] at h
  | some v => simp [he] at h; exact ⟨v, rfl, h.symm⟩

theorem out_let {x : String} {e : IR.Expr} {rest : IR.Body} {ρ : Eval.Env} {o : Outcome}
    (h : IR.Body.exec fs fuel ρ (.let x e rest) = some o) :
    ∃ w, IR.Expr.eval fs fuel ρ e = some w ∧ IR.Body.exec fs fuel ((x, w) :: ρ) rest = some o := by
  simp only [IR.Body.exec] at h
  cases he : IR.Expr.eval fs fuel ρ e with
  | none => simp [he] at h
  | some w => simp [he] at h; exact ⟨w, rfl, h⟩

theorem out_ite {c : IR.Expr} {a b : IR.Body} {ρ : Eval.Env} {o : Outcome}
    (h : IR.Body.exec fs fuel ρ (.ite c a b) = some o) :
    ∃ t, IR.Expr.eval fs fuel ρ c = some (.bool t) ∧
      IR.Body.exec fs fuel ρ (if t then a else b) = some o := by
  simp only [IR.Body.exec] at h
  cases hc : IR.Expr.eval fs fuel ρ c with
  | none => simp [hc] at h
  | some w =>
    cases w <;> simp [hc] at h
    rename_i t
    exact ⟨t, rfl, by cases t <;> simpa using h⟩

theorem out_letState {names : List String} {br rest : IR.Body} {ρ : Eval.Env} {o : Outcome}
    (h : IR.Body.exec fs fuel ρ (.letState names br rest) = some o) :
    (∃ x, IR.Body.exec fs fuel ρ br = some (.panic x) ∧ o = .panic x) ∨
    ∃ inner ρ₁, IR.Body.exec fs fuel ρ br = some (.normal inner) ∧
      IR.bindState names inner ρ = some ρ₁ ∧ IR.Body.exec fs fuel ρ₁ rest = some o := by
  simp only [IR.Body.exec] at h
  cases hb : IR.Body.exec fs fuel ρ br with
  | none => simp [hb] at h
  | some r =>
    cases r with
    | ret v => simp [hb] at h
    | brk _ => simp [hb] at h
    | cont _ => simp [hb] at h
    | panic x => simp [hb] at h; exact .inl ⟨x, rfl, h.symm⟩
    | normal inner =>
      cases hs : IR.bindState names inner ρ with
      | none => simp [hb, hs] at h
      | some ρ₁ => simp [hb, hs] at h; exact .inr ⟨inner, ρ₁, rfl, hs, h⟩

theorem out_pure {a : IR.Expr} {ρ : Eval.Env} :
    IR.Expr.eval fs fuel ρ (IR.Expr.pure a) = IR.Expr.eval fs fuel ρ a := by
  simp only [IR.Expr.eval, IR.Expr.evalList]
  cases IR.Expr.eval fs fuel ρ a <;> rfl

/-- What `f a >>= fun x => rest` does: the call returns `w` and `rest` runs
with `x` bound to it, or the call panics and so does the body. -/
theorem out_bind {x : String} {ref : DeclRef} {args : List IR.Expr} {rest : IR.Body}
    {ρ : Eval.Env} {o : Outcome}
    (h : IR.Body.exec fs fuel ρ (.bind x ref args rest) = some o) :
    ∃ vs, IR.Expr.evalList fs fuel ρ args = some vs ∧
      ((∃ w, callR fs fuel ref vs = some (.ok w) ∧
          IR.Body.exec fs fuel ((x, w) :: ρ) rest = some o) ∨
        (∃ y, callR fs fuel ref vs = some (.error y) ∧ o = .panic y)) := by
  rw [IR.Body.exec] at h
  cases hvs : IR.Expr.evalList fs fuel ρ args with
  | none => simp [hvs] at h
  | some vs =>
    refine ⟨vs, rfl, ?_⟩
    cases fuel with
    | zero => simp [hvs] at h
    | succ fuel =>
      cases hl : fs.lookup ref with
      | none => simp [hvs, hl] at h
      | some x =>
        obtain ⟨ps, b⟩ := x
        by_cases hlen : ps.length = vs.length
        · cases hex : IR.Body.exec fs fuel (ps.zip vs).reverse b with
          | none => simp [hvs, hl, hlen, hex] at h
          | some r =>
            cases r with
            | normal _ => simp [hvs, hl, hlen, hex] at h
            | brk _ => simp [hvs, hl, hlen, hex] at h
            | cont _ => simp [hvs, hl, hlen, hex] at h
            | ret w =>
              simp only [hvs, hl, hlen, hex, Option.bind_eq_bind, Option.bind_some, bne_self_eq_false,
                Bool.false_eq_true, ↓reduceIte] at h
              exact .inl ⟨w, by simp [callR, hl, hlen, hex], by simpa using h⟩
            | panic y =>
              simp [hvs, hl, hlen, hex] at h
              exact .inr ⟨y, by simp [callR, hl, hlen, hex], h.symm⟩
        · simp [hvs, hl, hlen] at h

/-! ### Tests of divisors -/

theorem eqZero_eval {d : IR.Expr} {ρ : Eval.Env} {t : Bool}
    (h : IR.Expr.eval fs fuel ρ (.eq d (.int 0)) = some (.bool t)) :
    ∃ i, IR.Expr.eval fs fuel ρ d = some (.int i) ∧ (t = true ↔ i = 0) := by
  obtain ⟨x, y, r, hx, hy, he, hr⟩ := out_eq h
  simp only [IR.Expr.eval, Option.some.injEq] at hy
  subst hy
  cases hr
  cases x <;> simp [Eval.eqVal] at he
  subst he
  exact ⟨_, hx, by simp⟩

/-- Each value is an integer. -/
def Ints (vs : List Val) : Prop := ∀ d ∈ vs, ∃ i, d = .int i

theorem anyZero_eval {ρ : Eval.Env} :
    ∀ {ds : List IR.Expr} {t : Bool}, ds ≠ [] → IR.Expr.eval fs fuel ρ (anyZero ds) = some (.bool t) →
      ∃ vs, IR.Expr.evalList fs fuel ρ ds = some vs ∧ Ints vs ∧ (t = true ↔ Val.int 0 ∈ vs)
  | [], _, hne, _ => absurd rfl hne
  | [d], t, _, h => by
    simp only [anyZero, isZero, out_decide] at h
    obtain ⟨i, hi, ht⟩ := eqZero_eval fs fuel h
    refine ⟨[.int i], evalList_single hi, by simp [Ints], ?_⟩
    rw [ht]
    simp [eq_comm]
  | d :: d' :: rest, t, _, h => by
    simp only [anyZero] at h
    obtain ⟨x, y, hx, hy, ht⟩ := out_or h
    simp only [isZero, out_decide] at hx
    obtain ⟨i, hi, hxi⟩ := eqZero_eval fs fuel hx
    obtain ⟨vs, hvs, hint, hy'⟩ := anyZero_eval (ds := d' :: rest) (by simp) hy
    refine ⟨.int i :: vs, ?_, ?_, ?_⟩
    · simp [IR.Expr.evalList, hi, hvs]
    · intro d hd
      rcases List.mem_cons.mp hd with rfl | hd
      · exact ⟨i, rfl⟩
      · exact hint d hd
    · injection ht with ht
      subst ht
      rw [List.mem_cons, ← hy', Bool.or_eq_true, hxi]
      simp [eq_comm]

theorem zeroTest_eval {ρ : Eval.Env} {ds : List IR.Expr} {t : Bool} (hne : ds ≠ [])
    (h : IR.Expr.eval fs fuel ρ (zeroTest ds) = some (.bool t)) :
    ∃ vs, IR.Expr.evalList fs fuel ρ ds = some vs ∧ Ints vs ∧ (t = true ↔ Val.int 0 ∈ vs) := by
  match ds, hne, h with
  | [d], _, h =>
    simp only [zeroTest] at h
    obtain ⟨i, hi, ht⟩ := eqZero_eval fs fuel h
    refine ⟨[.int i], evalList_single hi, by simp [Ints], ?_⟩
    rw [ht]
    simp [eq_comm]
  | d :: d' :: rest, hne, h =>
    simp only [zeroTest] at h
    exact anyZero_eval fs fuel hne h

/-- The first check of integers that fails is a zero divisor. -/
theorem firstFault_ints : ∀ {vs : List Val}, Ints vs →
    firstFault vs = if Val.int 0 ∈ vs then some Eval.divideByZero else none
  | [], _ => by simp [firstFault]
  | d :: vs, h => by
    obtain ⟨i, rfl⟩ := h d (by simp)
    have ih := firstFault_ints (vs := vs) fun d hd => h d (by simp [hd])
    by_cases hi : i = 0
    · subst hi; simp [firstFault, fault]
    · have : Val.int i ≠ Val.int 0 := by simpa using hi
      simp [firstFault, fault, hi, ih, eq_comm, this]

theorem panicCode_eval (ρ : Eval.Env) : IR.Expr.eval fs fuel ρ panicCode = some Eval.divideByZero := by
  simp [panicCode, IR.Expr.eval, IR.Expr.evalList, IR.ExprExt.apply, Eval.divideByZero]

/-- The test of one check: whether it fails, and the panic when it does. -/
theorem failTest_eval {ρ : Eval.Env} {k : IR.Expr} {t : Bool}
    (h : IR.Expr.eval fs fuel ρ (failTest k) = some (.bool t)) :
    ∃ w, IR.Expr.eval fs fuel ρ k = some w ∧ (t = false ↔ fault w = none) ∧
      ∀ x, IR.Expr.eval fs fuel ρ (failPanic k) = some x → t = true → fault w = some x := by
  unfold failTest at h
  split at h
  · next hk =>
    obtain ⟨w, hw, happ⟩ := out_ext1 h
    cases w <;> simp only [IR.ExprExt.apply, reduceCtorEq, Option.some.injEq, Val.bool.injEq] at happ
    next m =>
    refine ⟨_, hw, by subst happ; cases m <;> simp [fault], fun x hx ht => ?_⟩
    subst happ
    unfold isIndexCheck at hk
    split at hk <;> first | (cases hk; done) | skip
    all_goals
      simp only [failPanic, IR.Expr.eval, IR.Expr.evalList, IR.ExprExt.apply, Option.bind_eq_bind,
        Option.bind_some, Option.some.injEq] at hx
      subst hx
      rw [IR.Expr.eval] at hw
      obtain ⟨vs, _, happ⟩ := Option.bind_eq_some_iff.mp hw
      unfold IR.ExprExt.apply at happ
      split at happ <;> first
        | contradiction
        | (cases happ
           simp only [indexFault, sliceFault, sliceFromFault] at ht ⊢
           split at ht
           · cases ht
           · next hn => simp [fault, hn])
  · next hk =>
    have hp : failPanic k = panicCode := by
      unfold failPanic
      split <;> simp_all [isIndexCheck]
    rw [hp]
    obtain ⟨i, hi, ht⟩ := eqZero_eval fs fuel h
    refine ⟨_, hi, ?_, fun x hx ht' => ?_⟩
    · by_cases h0 : i = 0 <;> cases t <;> simp_all [fault]
    · simp only [panicCode_eval, Option.some.injEq] at hx
      subst hx
      have := ht.mp ht'
      simp [fault, this, Eval.divideByZero]

/-- What the chain of checks does: it throws the panic of the first check
that fails, after `c` has a value, or every check passes and it runs
`body`. -/
theorem checkChain_cases {ρ : Eval.Env} {c : IR.Expr} {body : IR.Body} {o : Outcome} :
    ∀ {ks : List IR.Expr}, IR.Body.exec fs fuel ρ (checkChain c ks body) = some o →
      (∃ x w, o = .panic x ∧ IR.Expr.eval fs fuel ρ c = some w ∧
        ∀ vs, IR.Expr.evalList fs fuel ρ ks = some vs → firstFault vs = some x) ∨
      (∃ vs, IR.Expr.evalList fs fuel ρ ks = some vs ∧ firstFault vs = none ∧
        IR.Body.exec fs fuel ρ body = some o)
  | [], h => .inr ⟨[], evalList_nil, rfl, h⟩
  | k :: ks, h => by
    simp only [checkChain] at h
    obtain ⟨t, ht, hex⟩ := out_ite fs fuel h
    obtain ⟨w, hw, hpass, hfail⟩ := failTest_eval fs fuel ht
    cases t
    · have hf : fault w = none := hpass.mp rfl
      simp only [Bool.false_eq_true, ↓reduceIte] at hex
      rcases checkChain_cases hex with ⟨x, wc, ho, hc, hall⟩ | ⟨vs, hvs, hnone, hb⟩
      · refine .inl ⟨x, wc, ho, hc, fun vs hvs => ?_⟩
        simp only [IR.Expr.evalList, hw, Option.pure_def, Option.bind_eq_bind, Option.bind_some] at hvs
        cases hks : IR.Expr.evalList fs fuel ρ ks with
        | none => simp [hks] at hvs
        | some us =>
          simp only [hks, Option.bind_some, Option.some.injEq] at hvs
          subst hvs
          simp [firstFault, hf, hall us hks]
      · refine .inr ⟨w :: vs, by simp [IR.Expr.evalList, hw, hvs], by simp [firstFault, hf, hnone], hb⟩
    · simp only [↓reduceIte] at hex
      obtain ⟨m, hm', rfl⟩ := out_throw fs fuel hex
      obtain ⟨wc, m0, hc, hm, happ⟩ := out_ext2 hm'
      simp only [IR.ExprExt.apply, Option.some.injEq] at happ
      subst happ
      have hf := hfail m0 hm rfl
      refine .inl ⟨m0, wc, rfl, hc, fun vs hvs => ?_⟩
      simp only [IR.Expr.evalList, hw, Option.pure_def, Option.bind_eq_bind, Option.bind_some] at hvs
      cases hks : IR.Expr.evalList fs fuel ρ ks with
      | none => simp [hks] at hvs
      | some us =>
        simp only [hks, Option.bind_some, Option.some.injEq] at hvs
        subst hvs
        simp [firstFault, hf]

/-- No check of `c` fails. -/
def NoFault (c : IR.Expr) (ρo : Eval.Env) : Prop :=
  ∀ ds, IR.Expr.evalList fs fuel ρo (divisors c) = some ds → firstFault ds = none

theorem outcome_ok {α : Type} {ds : List Val} (h : firstFault ds = none) (v : α) :
    outcome ds v = .ok v := by
  simp [outcome, h]

theorem outcome_fault {α : Type} {ds : List Val} {x : Val} (h : firstFault ds = some x) (v : α) :
    outcome ds v = .error x := by
  simp [outcome, h]

/-! ### Statement lists -/

/-- How the output's body ends with an environment: it gives the state of a
branch or `ForInStep.yield`, or, with `true`, `ForInStep.done`. -/
def irEnd : Bool → Eval.Env → Outcome
  | false, e => .normal e
  | true, e => .brk e

/-- The ways in which the statements may end when the output's body ends as
`b` says. A branch's state is their end. In a loop's body, `yield` is their
end or a `continue`, and `done` is a `break`. In a switch that breaks, the
state is their end or a `break`. A tail that must not end allows no end. -/
def _root_.tolean.Go.Pure.Tail.Allows : Tail → Bool → Jump → Prop
  | .state _, false, k => k = .next
  | .loop _ c, false, k => (k = .next ∧ c = true) ∨ k = .cont
  | .loop _ _, true, k => k = .brk
  | .switch _ c, false, k => (k = .next ∧ c = true) ∨ k = .brk
  | _, _, _ => False

theorem Tail.allows_close {tail : Tail} {b : Bool} {k : Jump} (h : tail.close.Allows b k) :
    tail.Allows b k := by
  cases tail <;> cases b <;> simp_all [Tail.close, Tail.Allows]

theorem Tail.close_next {tail : Tail} {b : Bool} (hj : tail.jumps = true)
    (h : tail.close.Allows b .next) : False := by
  cases tail <;> cases b <;> simp_all [Tail.close, Tail.Allows, Tail.jumps]

/-- The names of `env` have the same values. -/
def AgreeOn (env : Pure.Env) (ρs ρo : Eval.Env) : Prop :=
  ∀ n, env.has n = true → ρs.lookup n = ρo.lookup n

/-- The output body `body` means what the statements `ss` mean, from the
environments `ρs` and `ρo`. A return gives the same value, and a panic the
same value. An end, which only a body for a branch or a loop has, is an end,
`break` or `continue` that the tail allows, and gives environments that agree
on the names of `env`. The interpreter's has new bindings in front, which
`env` does not have, and it changes only the names that `ss` may assign. -/
def SimAt (env : Pure.Env) (tail : Tail) (ss : List Stmt) (body : IR.Body) (ρs ρo : Eval.Env) : Prop :=
  (∀ v, IR.Body.exec fs fuel ρo body = some (.ret v) → Eval.exec p fuel ρs ss = some (.ret v)) ∧
  (∀ b ρo', IR.Body.exec fs fuel ρo body = some (irEnd b ρo') →
    ∃ k new mod, tail.Allows b k ∧ Eval.exec p fuel ρs ss = some (k.out (new ++ mod)) ∧
      AgreeOn env mod ρo' ∧ (∀ q ∈ new, env.has q.1 = false) ∧ Frame (changesList ss) mod ρs) ∧
  (∀ x, IR.Body.exec fs fuel ρo body = some (.panic x) → Eval.exec p fuel ρs ss = some (.panic x))

/-- The output body `body` means what the statements `ss` mean, from all
environments that agree. -/
def StmtSim (env : Pure.Env) (tail : Tail) (ss : List Stmt) (body : IR.Body) : Prop :=
  ∀ (ρs ρo : Eval.Env), Agree ρs ρo → Scoped env ρs → SimAt p fs fuel env tail ss body ρs ρo

theorem agree_cons {ρs ρo : Eval.Env} (ha : Agree ρs ρo) (x : String) (w : Val) :
    Agree ((x, w) :: ρs) ((x, w) :: ρo) := fun n => by
  by_cases hn : n = x
  · subst hn; simp
  · rw [lookup_cons_ne _ _ hn, lookup_cons_ne _ _ hn]; exact ha n

theorem scoped_cons {env : Pure.Env} {ρ : Eval.Env} (hs : Scoped env ρ) (x : String) (ty : Ty)
    (w : Val) : Scoped (env ++ [Local.mk x ty]) ((x, w) :: ρ) := fun n => by
  rw [has_append, ← hs n]
  by_cases hn : n = x
  · subst hn; simp
  · rw [lookup_cons_ne _ _ hn]
    have : (x == n) = false := by simpa using Ne.symm hn
    simp [this]

theorem agree_set {ρs ρo : Eval.Env} {n : String} {w : Val} (ha : Agree ρs ρo)
    (hn : (ρs.lookup n).isSome) : Agree (ρs.set n w) ((n, w) :: ρo) := by
  intro x
  by_cases hx : x = n
  · subst hx; rw [Env.lookup_set_same _ _ _ hn, lookup_cons_eq]
  · rw [Env.lookup_set_ne _ _ _ _ (Ne.symm hx), lookup_cons_ne _ _ hx]
    exact ha x

/-- A statement that declares the local `x` with the value `w`, which is new
in `env`, means what the source means, when the rest does, from the output
environments where `P` holds. -/
theorem push_sim {P : Eval.Env → Prop} {env : Pure.Env} {st : Stmt} {rest : List Stmt} {tail : Tail}
    {body rb : IR.Body} {x : String} {ty : Ty} (hfresh : env.has x = false)
    (hbody : ∀ (ρo : Eval.Env) (o : Outcome), P ρo → IR.Body.exec fs fuel ρo body = some o → (∃ w,
      (∀ ρs, Agree ρs ρo → Scoped env ρs → Eval.execStmt p fuel ρs st = some (.normal ((x, w) :: ρs))) ∧
        IR.Body.exec fs fuel ((x, w) :: ρo) rb = some o) ∨
      ∃ y, o = .panic y ∧
        ∀ ρs, Agree ρs ρo → Scoped env ρs → Eval.execStmt p fuel ρs st = some (.panic y))
    (hrest : StmtSim p fs fuel (env ++ [Local.mk x ty]) tail rest rb) :
    ∀ ρs ρo, Agree ρs ρo → Scoped env ρs → P ρo → SimAt p fs fuel env tail (st :: rest) body ρs ρo := by
  intro ρs ρo ha hs hP
  refine ⟨fun v hv => ?_, fun b ρo' hv => ?_, fun y hv => ?_⟩
  · obtain ⟨w, hw, hb⟩ | ⟨_, hy, -⟩ := hbody ρo _ hP hv
    rotate_left
    · cases hy
    rw [exec_cons_normal p fuel (hw ρs ha hs)]
    exact (hrest _ _ (agree_cons ha x w) (scoped_cons hs x ty w)).1 v hb
  · obtain ⟨w, hw, hb⟩ | ⟨_, hy, -⟩ := hbody ρo _ hP hv
    rotate_left
    · cases b <;> cases hy
    obtain ⟨k, new, mod, hk, hex, hag, hnew, hfr⟩ :=
      (hrest _ _ (agree_cons ha x w) (scoped_cons hs x ty w)).2.1 b ρo' hb
    obtain ⟨ρ₁, ρ₂, rfl, h₁, h₂⟩ := Frame.split (a := [(x, w)]) (b := ρs) hfr
    refine ⟨k, new ++ ρ₁, ρ₂, hk, ?_, ?_, ?_, ?_⟩
    · rw [exec_cons_normal p fuel (hw ρs ha hs), List.append_assoc]; exact hex
    · intro n hn
      have hnx : n ≠ x := fun h => by rw [h, hfresh] at hn; exact Bool.noConfusion hn
      rw [← hag n (by rw [has_append, hn]; rfl), lookup_append_fresh ρ₂ (fun q hq heq => by
        obtain ⟨q', hq', hk'⟩ := Frame.mem h₁ hq
        simp only [List.mem_singleton] at hq'
        subst hq'
        exact hnx (heq.symm.trans hk'))]
    · intro q hq
      rcases List.mem_append.mp hq with hq | hq
      · have := hnew q hq
        rw [has_append] at this
        simp only [Bool.or_eq_false_iff] at this
        exact this.1
      · obtain ⟨q', hq', hk⟩ := Frame.mem h₁ hq
        simp only [List.mem_singleton] at hq'
        subst hq'
        rw [hk]; exact hfresh
    · exact h₂.mono fun n hn => by simp [changesList, hn]
  · obtain ⟨w, hw, hb⟩ | ⟨_, hy, hst⟩ := hbody ρo _ hP hv
    rotate_left
    · cases hy; exact exec_cons_panic p fuel (hst ρs ha hs)
    rw [exec_cons_normal p fuel (hw ρs ha hs)]
    exact (hrest _ _ (agree_cons ha x w) (scoped_cons hs x ty w)).2.2 y hb

/-- A statement that gives the local `x` the value `w`, where `x` is in
scope, means what the source means, when the rest does, from the output
environments where `P` holds. -/
theorem set_sim {P : Eval.Env → Prop} {env : Pure.Env} {st : Stmt} {rest : List Stmt} {tail : Tail}
    {body rb : IR.Body} {x : String} (hx : env.has x = true) (hch : x ∈ stmtChanges st)
    (hbody : ∀ (ρo : Eval.Env) (o : Outcome), P ρo → IR.Body.exec fs fuel ρo body = some o → (∃ w,
      (∀ ρs, Agree ρs ρo → Scoped env ρs → Eval.execStmt p fuel ρs st = some (.normal (ρs.set x w))) ∧
        IR.Body.exec fs fuel ((x, w) :: ρo) rb = some o) ∨
      ∃ y, o = .panic y ∧
        ∀ ρs, Agree ρs ρo → Scoped env ρs → Eval.execStmt p fuel ρs st = some (.panic y))
    (hrest : StmtSim p fs fuel env tail rest rb) :
    ∀ ρs ρo, Agree ρs ρo → Scoped env ρs → P ρo → SimAt p fs fuel env tail (st :: rest) body ρs ρo := by
  intro ρs ρo ha hs hP
  have hsome : (ρs.lookup x).isSome := by rw [hs x]; exact hx
  have hset : ∀ w : Val, Frame [x] (ρs.set x w) ρs := fun w => Frame.set (by simp) ρs
  have hs' : ∀ w : Val, Scoped env (ρs.set x w) := fun w n => ((hset w).isSome n).trans (hs n)
  refine ⟨fun v hv => ?_, fun b ρo' hv => ?_, fun y hv => ?_⟩
  · obtain ⟨w, hw, hb⟩ | ⟨_, hy, -⟩ := hbody ρo _ hP hv
    rotate_left
    · cases hy
    rw [exec_cons_normal p fuel (hw ρs ha hs)]
    exact (hrest _ _ (agree_set ha hsome) (hs' w)).1 v hb
  · obtain ⟨w, hw, hb⟩ | ⟨_, hy, -⟩ := hbody ρo _ hP hv
    rotate_left
    · cases b <;> cases hy
    obtain ⟨k, new, mod, hk, hex, hag, hnew, hfr⟩ := (hrest _ _ (agree_set ha hsome) (hs' w)).2.1 b ρo' hb
    refine ⟨k, new, mod, hk, ?_, hag, hnew, ?_⟩
    · rw [exec_cons_normal p fuel (hw ρs ha hs)]; exact hex
    · exact (hfr.trans (hset w)).mono fun n hn => by
        simp only [List.mem_append, List.mem_singleton] at hn
        rcases hn with rfl | hn
        · simp [changesList, hch]
        · simp [changesList, hn]
  · obtain ⟨w, hw, hb⟩ | ⟨_, hy, hst⟩ := hbody ρo _ hP hv
    rotate_left
    · cases hy; exact exec_cons_panic p fuel (hst ρs ha hs)
    rw [exec_cons_normal p fuel (hw ρs ha hs)]
    exact (hrest _ _ (agree_set ha hsome) (hs' w)).2.2 y hb

/-! ### Several variables at once -/

theorem pushAll_eq : ∀ (bs : List (String × Val)) (ρ : Eval.Env), Eval.pushAll bs ρ = bs.reverse ++ ρ
  | [], _ => rfl
  | b :: bs, ρ => by
    have := pushAll_eq bs (b :: ρ)
    simp only [Eval.pushAll, List.foldl_cons] at this ⊢
    rw [this]; simp

theorem agree_append {ρs ρo : Eval.Env} (ha : Agree ρs ρo) :
    ∀ a : Eval.Env, Agree (a ++ ρs) (a ++ ρo)
  | [] => ha
  | (x, w) :: a => agree_cons (agree_append ha a) x w

theorem lookup_append_isSome (ρ : Eval.Env) (n : String) :
    ∀ a : Eval.Env, ((a ++ ρ).lookup n).isSome = (a.any (·.1 == n) || (ρ.lookup n).isSome)
  | [] => by simp
  | (x, w) :: a => by
    by_cases hn : n = x
    · subst hn; simp
    · rw [List.cons_append, lookup_cons_ne _ _ hn, lookup_append_isSome ρ n a]
      have : (x == n) = false := by simpa using Ne.symm hn
      simp [this]

theorem has_append_list (env ls : Pure.Env) (n : String) :
    (env ++ ls).has n = (env.has n || ls.any (·.name == n)) := by
  simp only [Pure.Env.has, Pure.Env.lookup, List.find?_append]
  cases h : env.find? (·.name == n) with
  | some _ => simp
  | none =>
    simp only [Option.none_or, Option.isSome_none, Bool.false_or]
    cases h' : ls.find? (·.name == n) with
    | some l =>
      have := List.find?_some h'
      have hm := List.mem_of_find?_eq_some h'
      simp only [Option.isSome_some]
      exact (List.any_eq_true.mpr ⟨l, hm, this⟩).symm
    | none =>
      simp only [Option.isSome_none]
      rw [List.find?_eq_none] at h'
      exact (List.any_eq_false.mpr fun l hl => by simpa using h' l hl).symm

theorem scoped_append {env ls : Pure.Env} {ρ : Eval.Env} (hs : Scoped env ρ) {a : Eval.Env}
    (hk : ∀ n, a.any (·.1 == n) = ls.any (·.name == n)) : Scoped (env ++ ls) (a ++ ρ) := fun n => by
  rw [lookup_append_isSome, has_append_list, hk n, hs n, Bool.or_comm]

/-- A statement that declares new locals with the values `a`, whose names are
the names of `ls`, means what the source means, when the rest does, as
`push_sim` says for one local. -/
theorem pushes_sim {P : Eval.Env → Prop} {env : Pure.Env} {st : Stmt} {rest : List Stmt} {tail : Tail}
    {body rb : IR.Body} {ls : Pure.Env} (hfresh : ∀ l ∈ ls, env.has l.name = false)
    (hbody : ∀ (ρo : Eval.Env) (o : Outcome), P ρo → IR.Body.exec fs fuel ρo body = some o →
      (∃ a : Eval.Env, (∀ n, a.any (·.1 == n) = ls.any (·.name == n)) ∧
        (∀ ρs, Agree ρs ρo → Scoped env ρs → Eval.execStmt p fuel ρs st = some (.normal (a ++ ρs))) ∧
        ∃ ρx : Eval.Env, (∀ n, ρx.lookup n = (a ++ ρo).lookup n) ∧ IR.Body.exec fs fuel ρx rb = some o) ∨
      ∃ y, o = .panic y ∧
        ∀ ρs, Agree ρs ρo → Scoped env ρs → Eval.execStmt p fuel ρs st = some (.panic y))
    (hrest : StmtSim p fs fuel (env ++ ls) tail rest rb) :
    ∀ ρs ρo, Agree ρs ρo → Scoped env ρs → P ρo → SimAt p fs fuel env tail (st :: rest) body ρs ρo := by
  intro ρs ρo ha hs hP
  refine ⟨fun v hv => ?_, fun b ρo' hv => ?_, fun y hv => ?_⟩
  · obtain ⟨a, hk, hw, ρx, hx, hb⟩ | ⟨_, hy, -⟩ := hbody ρo _ hP hv
    rotate_left
    · cases hy
    rw [exec_cons_normal p fuel (hw ρs ha hs)]
    exact (hrest _ ρx (fun n => (agree_append ha a n).trans (hx n).symm) (scoped_append hs hk)).1 v hb
  · obtain ⟨a, hk, hw, ρx, hx, hb⟩ | ⟨_, hy, -⟩ := hbody ρo _ hP hv
    rotate_left
    · cases b <;> cases hy
    obtain ⟨j, new, mod, hj, hex, hag, hnew, hfr⟩ :=
      (hrest _ ρx (fun n => (agree_append ha a n).trans (hx n).symm) (scoped_append hs hk)).2.1 b ρo' hb
    obtain ⟨ρ₁, ρ₂, rfl, h₁, h₂⟩ := Frame.split (a := a) (b := ρs) hfr
    refine ⟨j, new ++ ρ₁, ρ₂, hj, ?_, ?_, ?_, ?_⟩
    · rw [exec_cons_normal p fuel (hw ρs ha hs), List.append_assoc]; exact hex
    · intro n hn
      rw [← hag n (by rw [has_append_list, hn]; rfl), lookup_append_fresh ρ₂ (fun q hq heq => by
        obtain ⟨q', hq', hkq⟩ := Frame.mem h₁ hq
        have hany : a.any (·.1 == q'.1) = true := List.any_eq_true.mpr ⟨q', hq', by simp⟩
        rw [hk] at hany
        obtain ⟨l, hl, hln⟩ := List.any_eq_true.mp hany
        have hl' : l.name = q'.1 := by simpa using hln
        have h2 := hfresh l hl
        rw [hl', ← hkq, heq, hn] at h2
        exact Bool.noConfusion h2)]
    · intro q hq
      rcases List.mem_append.mp hq with hq | hq
      · have := hnew q hq
        rw [has_append_list] at this
        simp only [Bool.or_eq_false_iff] at this
        exact this.1
      · obtain ⟨q', hq', hkq⟩ := Frame.mem h₁ hq
        have hany : a.any (·.1 == q'.1) = true := List.any_eq_true.mpr ⟨q', hq', by simp⟩
        rw [hk] at hany
        obtain ⟨l, hl, hln⟩ := List.any_eq_true.mp hany
        have : l.name = q'.1 := by simpa using hln
        rw [hkq, ← this]; exact hfresh l hl
    · exact h₂.mono fun n hn => by simp [changesList, hn]
  · obtain ⟨a, hk, hw, ρx, hx, hb⟩ | ⟨_, hy, hst⟩ := hbody ρo _ hP hv
    rotate_left
    · cases hy; exact exec_cons_panic p fuel (hst ρs ha hs)
    rw [exec_cons_normal p fuel (hw ρs ha hs)]
    exact (hrest _ ρx (fun n => (agree_append ha a n).trans (hx n).symm) (scoped_append hs hk)).2.2 y hb

/-- A binding of `x` below bindings that already hold `x` changes no lookup. -/
theorem lookup_skip {x n : String} {w : Val} (hn : n ≠ x) :
    ∀ a ρ : Eval.Env, (a ++ (x, w) :: ρ).lookup n = (a ++ ρ).lookup n
  | [], ρ => by simp only [List.nil_append]; exact lookup_cons_ne _ _ hn
  | (k, v) :: a, ρ => by
    simp only [List.cons_append, List.lookup]
    split
    · rfl
    · exact lookup_skip hn a ρ

theorem lookup_shadow {x : String} {w : Val} :
    ∀ (a ρ : Eval.Env), x ∈ a.map (·.1) → ∀ n, (a ++ (x, w) :: ρ).lookup n = (a ++ ρ).lookup n
  | [], _, h, _ => by simp at h
  | (k, v) :: a, ρ, h, n => by
    simp only [List.cons_append, List.lookup]
    split
    · rfl
    · next hnk =>
      rcases List.mem_cons.mp h with hk | hm
      · have : n ≠ x := by
          intro hx; subst hx; simp_all
        exact lookup_skip this a ρ
      · exact lookup_shadow a ρ hm n

theorem setAll_agree : ∀ {bs : List (String × Val)} {ρs ρo ρs' : Eval.Env},
    Eval.setAll ρs bs = some ρs' → Agree ρs ρo → Agree ρs' (bs.reverse ++ ρo)
  | [], ρs, ρo, ρs', h, ha => by
    simp only [Eval.setAll, Option.some.injEq] at h; subst h; simpa using ha
  | (x, v) :: bs, ρs, ρo, ρs', h, ha => by
    simp only [Eval.setAll] at h
    cases hx : ρs.lookup x with
    | none => simp [hx] at h
    | some _ =>
      simp only [hx, Option.bind_eq_bind, Option.bind_some] at h
      have := setAll_agree h (agree_set (ρo := ρo) ha (n := x) (w := v) (by simp [hx]))
      simpa using this

theorem setAll_frame {c : List String} : ∀ {bs : List (String × Val)} {ρs ρs' : Eval.Env},
    (∀ b ∈ bs, b.1 ∈ c) → Eval.setAll ρs bs = some ρs' → Frame c ρs' ρs
  | [], ρs, ρs', _, h => by
    simp only [Eval.setAll, Option.some.injEq] at h; subst h; exact Frame.refl c ρs
  | (x, v) :: bs, ρs, ρs', hc, h => by
    simp only [Eval.setAll] at h
    cases hx : ρs.lookup x with
    | none => simp [hx] at h
    | some _ =>
      simp only [hx, Option.bind_eq_bind, Option.bind_some] at h
      have h₁ := setAll_frame (fun b hb => hc b (List.mem_cons_of_mem _ hb)) h
      have h₂ : Frame c (ρs.set x v) ρs := Frame.set (hc _ (List.mem_cons_self ..)) ρs
      exact (h₁.trans h₂).mono fun n hn => by rcases List.mem_append.mp hn with hn | hn <;> exact hn

theorem setAll_some : ∀ {bs : List (String × Val)} {ρs : Eval.Env},
    (∀ b ∈ bs, (ρs.lookup b.1).isSome) → ∃ ρs', Eval.setAll ρs bs = some ρs'
  | [], ρs, _ => ⟨ρs, rfl⟩
  | (x, v) :: bs, ρs, h => by
    obtain ⟨old, hold⟩ := Option.isSome_iff_exists.mp (h _ (List.mem_cons_self ..))
    have hf : Frame [x] (ρs.set x v) ρs := Frame.set (by simp) ρs
    obtain ⟨ρs', h'⟩ := setAll_some (ρs := ρs.set x v)
      (fun b hb => by rw [hf.isSome]; exact h b (List.mem_cons_of_mem _ hb))
    refine ⟨ρs', ?_⟩
    simp only [Eval.setAll, hold, Option.bind_eq_bind, Option.bind_some]
    exact h'

/-- A statement that assigns the locals of `bs` in order, which are in scope,
means what the source means, when the rest does, as `set_sim` says for one
local. -/
theorem sets_sim {P : Eval.Env → Prop} {env : Pure.Env} {st : Stmt} {rest : List Stmt} {tail : Tail}
    {body rb : IR.Body}
    (hbody : ∀ (ρo : Eval.Env) (o : Outcome), P ρo → IR.Body.exec fs fuel ρo body = some o →
      (∃ bs : List (String × Val), (∀ b ∈ bs, b.1 ∈ stmtChanges st) ∧
        (∀ ρs, Agree ρs ρo → Scoped env ρs → ∃ ρs', Eval.setAll ρs bs = some ρs' ∧
          Eval.execStmt p fuel ρs st = some (.normal ρs')) ∧
        ∃ ρx : Eval.Env, (∀ n, ρx.lookup n = (bs.reverse ++ ρo).lookup n) ∧
          IR.Body.exec fs fuel ρx rb = some o) ∨
      ∃ y, o = .panic y ∧
        ∀ ρs, Agree ρs ρo → Scoped env ρs → Eval.execStmt p fuel ρs st = some (.panic y))
    (hrest : StmtSim p fs fuel env tail rest rb) :
    ∀ ρs ρo, Agree ρs ρo → Scoped env ρs → P ρo → SimAt p fs fuel env tail (st :: rest) body ρs ρo := by
  intro ρs ρo ha hs hP
  have prep : ∀ bs : List (String × Val), (∀ b ∈ bs, b.1 ∈ stmtChanges st) → ∀ ρs',
      Eval.setAll ρs bs = some ρs' →
      Agree ρs' (bs.reverse ++ ρo) ∧ Scoped env ρs' ∧ Frame (stmtChanges st) ρs' ρs :=
    fun bs hc ρs' h => by
      have hf := setAll_frame hc h
      exact ⟨setAll_agree h ha, fun n => (hf.isSome n).trans (hs n), hf⟩
  refine ⟨fun v hv => ?_, fun b ρo' hv => ?_, fun y hv => ?_⟩
  · obtain ⟨bs, hc, hw, ρx, hx, hb⟩ | ⟨_, hy, -⟩ := hbody ρo _ hP hv
    rotate_left
    · cases hy
    obtain ⟨ρs', hset, hex⟩ := hw ρs ha hs
    obtain ⟨ha', hs', -⟩ := prep bs hc ρs' hset
    rw [exec_cons_normal p fuel hex]
    exact (hrest _ ρx (fun n => (ha' n).trans (hx n).symm) hs').1 v hb
  · obtain ⟨bs, hc, hw, ρx, hx, hb⟩ | ⟨_, hy, -⟩ := hbody ρo _ hP hv
    rotate_left
    · cases b <;> cases hy
    obtain ⟨ρs', hset, hex⟩ := hw ρs ha hs
    obtain ⟨ha', hs', hf⟩ := prep bs hc ρs' hset
    obtain ⟨j, new, mod, hj, hex', hag, hnew, hfr⟩ := (hrest _ ρx (fun n => (ha' n).trans (hx n).symm) hs').2.1 b ρo' hb
    refine ⟨j, new, mod, hj, ?_, hag, hnew, ?_⟩
    · rw [exec_cons_normal p fuel hex]; exact hex'
    · exact (hfr.trans hf).mono fun n hn => by
        simp only [List.mem_append] at hn
        rcases hn with hn | hn
        · simp [changesList, hn]
        · simp [changesList, hn]
  · obtain ⟨bs, hc, hw, ρx, hx, hb⟩ | ⟨_, hy, hst⟩ := hbody ρo _ hP hv
    rotate_left
    · cases hy; exact exec_cons_panic p fuel (hst ρs ha hs)
    obtain ⟨ρs', hset, hex⟩ := hw ρs ha hs
    obtain ⟨ha', hs', -⟩ := prep bs hc ρs' hset
    rw [exec_cons_normal p fuel hex]
    exact (hrest _ ρx (fun n => (ha' n).trans (hx n).symm) hs').2.2 y hb

/-- What the output of a guarded statement does: it panics, as the source's
statement does, or no check fails and it runs `body`. -/
theorem guarded_cases {env : Pure.Env} {c : IR.Expr} {st : Stmt} {body : IR.Body}
    {ρs ρo : Eval.Env} (ha : Agree ρs ρo) (hs : Scoped env ρs)
    (hz : ∀ ρs ρo v, Agree ρs ρo → Scoped env ρs → IR.Expr.eval fs fuel ρo c = some v →
      ∃ ds, IR.Expr.evalList fs fuel ρo (divisors c) = some ds ∧
        (∀ x, firstFault ds = some x → Eval.execStmt p fuel ρs st = some (.panic x)))
    {o : Outcome} (h : IR.Body.exec fs fuel ρo (guarded c body) = some o) :
    (∃ x, o = .panic x ∧ Eval.execStmt p fuel ρs st = some (.panic x)) ∨
      (NoFault fs fuel c ρo ∧ IR.Body.exec fs fuel ρo body = some o) := by
  unfold guarded at h
  split at h
  · next hd =>
    refine .inr ⟨fun ds hds => ?_, h⟩
    rw [List.isEmpty_iff.mp hd, evalList_nil] at hds
    cases hds
    rfl
  · split at h
    · rcases checkChain_cases fs fuel h with ⟨x, w, rfl, hw, hall⟩ | ⟨vs, hvs, hnone, hb⟩
      · obtain ⟨ds, hds, hpanic⟩ := hz ρs ρo w ha hs hw
        exact .inl ⟨x, rfl, hpanic x (hall ds hds)⟩
      · refine .inr ⟨fun ds hds => ?_, hb⟩
        rw [hvs] at hds
        cases hds
        exact hnone
    · next hd _ =>
      have hne : divisors c ≠ [] := fun h' => hd (by simp [h'])
      obtain ⟨t, ht, hex⟩ := out_ite fs fuel h
      obtain ⟨vs, hvs, hint, htv⟩ := zeroTest_eval fs fuel hne ht
      have hff := firstFault_ints hint
      cases t
      · refine .inr ⟨fun ds hds => ?_, by simpa using hex⟩
        rw [hvs] at hds
        cases hds
        have hm : Val.int 0 ∉ vs := fun hm => absurd (htv.mpr hm) (by simp)
        simp [hff, hm]
      · left
        simp only [↓reduceIte] at hex
        obtain ⟨w, hw, hthrow⟩ := out_let fs fuel hex
        obtain ⟨m, hm, rfl⟩ := out_throw fs fuel hthrow
        simp only [panicCode_eval, Option.some.injEq] at hm
        subst hm
        obtain ⟨ds, hds, hpanic⟩ := hz ρs ρo w ha hs hw
        rw [hvs] at hds
        cases hds
        refine ⟨_, rfl, hpanic _ ?_⟩
        simp [hff, htv.mp rfl, Eval.divideByZero]

/-- A statement whose checks the output tests means what the source means,
when the body after the test does from the environments where no check
fails. -/
theorem guarded_sim {env : Pure.Env} {tail : Tail} {c : IR.Expr} {st : Stmt} {rest : List Stmt}
    {body : IR.Body}
    (hz : ∀ ρs ρo v, Agree ρs ρo → Scoped env ρs → IR.Expr.eval fs fuel ρo c = some v →
      ∃ ds, IR.Expr.evalList fs fuel ρo (divisors c) = some ds ∧
        (∀ x, firstFault ds = some x → Eval.execStmt p fuel ρs st = some (.panic x)))
    (hb : ∀ ρs ρo, Agree ρs ρo → Scoped env ρs → NoFault fs fuel c ρo →
      SimAt p fs fuel env tail (st :: rest) body ρs ρo) :
    StmtSim p fs fuel env tail (st :: rest) (guarded c body) := by
  intro ρs ρo ha hs
  refine ⟨fun v hv => ?_, fun b ρo' hv => ?_, fun y hv => ?_⟩
  · rcases guarded_cases p fs fuel ha hs hz hv with ⟨_, h, -⟩ | ⟨hn, hex⟩
    · cases h
    · exact (hb ρs ρo ha hs hn).1 v hex
  · rcases guarded_cases p fs fuel ha hs hz hv with ⟨_, h, -⟩ | ⟨hn, hex⟩
    · cases b <;> cases h
    · exact (hb ρs ρo ha hs hn).2.1 b ρo' hex
  · rcases guarded_cases p fs fuel ha hs hz hv with ⟨x, h, hst⟩ | ⟨hn, hex⟩
    · cases h
      exact exec_cons_panic p fuel hst
    · exact (hb ρs ρo ha hs hn).2.2 y hex

/-- A statement that the interpreter runs as `b`, and that may assign what `b`
assigns, means what `b` means. -/
theorem sim_congr {env : Pure.Env} {tail : Tail} {a b : Stmt} {rest : List Stmt} {body : IR.Body}
    (h : ∀ ρ, Eval.execStmt p fuel ρ a = Eval.execStmt p fuel ρ b)
    (hch : ∀ k, k ∈ stmtChanges b → k ∈ stmtChanges a)
    (hs : StmtSim p fs fuel env tail (b :: rest) body) : StmtSim p fs fuel env tail (a :: rest) body := by
  intro ρs ρo ha hsc
  obtain ⟨h1, h2, h3⟩ := hs ρs ρo ha hsc
  rw [← exec_cons_congr p fuel h rest ρs] at h1 h2 h3
  refine ⟨h1, fun b ρo' hv => ?_, h3⟩
  obtain ⟨j, new, mod, ht, hex, hag, hnew, hfr⟩ := h2 b ρo' hv
  refine ⟨j, new, mod, ht, hex, hag, hnew, hfr.mono fun k hk => ?_⟩
  simp only [changesList, List.mem_append] at hk ⊢
  exact hk.imp_left (hch k)


/-! ### Condition-only loops -/

theorem whileIndex_ne (index : String) : Eval.whileIndex index ≠ index := by
  intro h
  have := congrArg String.length h
  simp [Eval.whileIndex] at this

theorem changes_mem {s : Stmt} : ∀ {ss : List Stmt}, s ∈ ss → ∀ k, k ∈ stmtChanges s → k ∈ changesList ss
  | [], hs, _, _ => by cases hs
  | t :: ss, hs, k, hk => by
    simp only [changesList, List.mem_append]
    rcases List.mem_cons.mp hs with rfl | hs
    · exact .inl hk
    · exact .inr (changes_mem hs k hk)

/-- Two loops whose steps agree run alike. -/
theorem execLoop_congr {σ v r : Type} {body body' : σ → Option (tolean.Core.Loop.Outcome σ r)}
    {bnd bnd' : v → σ → Option σ} {leave : σ → σ → Option σ}
    (h : ∀ x e, (bnd x e).bind body = (bnd' x e).bind body') :
    ∀ (env : σ) (xs : List v), tolean.Core.Loop.execLoop body bnd leave env xs =
      tolean.Core.Loop.execLoop body' bnd' leave env xs
  | _, [] => rfl
  | env, x :: xs => by
    have hx := h x env
    simp only [tolean.Core.Loop.execLoop, Bind.bind] at hx ⊢
    rw [← Option.bind_assoc, hx, Option.bind_assoc]
    congr 1
    funext a
    congr 1
    funext o
    cases o <;> simp [execLoop_congr h]

/-- The step of the interpreter's condition-only loop is the step of the
counted loop that `whileForm` gives: binding `i'` and then running
`i = i'` gives the binding of `i'` and the new `i` at once. -/
theorem while_step (p : Eval.Program) (fuel : Nat) (sp isp : Span) (index : String)
    (body : List Stmt) (x : Eval.Val) (e : Eval.Env) :
    (((e.lookup index).map fun _ => (Eval.whileIndex index, x) :: e.set index x).bind
        fun inner => (Eval.exec p fuel inner body).map Eval.Outcome.toLoop) =
      ((some ((Eval.whileIndex index, x) :: e)).bind fun inner =>
        (Eval.exec p fuel inner (.assign sp "=" [.ident isp index]
          [.ident isp (Eval.whileIndex index)] :: body)).map Eval.Outcome.toLoop) := by
  have hne := whileIndex_ne index
  have hne' : (Eval.whileIndex index == index) = false := by simp only [beq_eq_false_iff_ne, ne_eq]; exact hne
  have hne'' : (index == Eval.whileIndex index) = false := by simp only [beq_eq_false_iff_ne, ne_eq]; exact fun h => hne h.symm
  have hk : List.lookup (Eval.whileIndex index) ((Eval.whileIndex index, x) :: e) = some x := by
    simp [List.lookup]
  have hl : List.lookup index ((Eval.whileIndex index, x) :: e) = e.lookup index := by
    simp [List.lookup, hne'']
  have hs : Eval.Env.set ((Eval.whileIndex index, x) :: e) index x =
      (Eval.whileIndex index, x) :: e.set index x := by
    simp [Eval.Env.set, hne']
  have hv : Eval.eval p fuel ((Eval.whileIndex index, x) :: e) (.ident isp (Eval.whileIndex index)) =
      .ok x := by
    rw [Eval.eval, Eval.evalIdent, hk]
  rw [Option.bind_some, Eval.exec, Eval.execStmt]
  simp only [show Eval.AssignKind.ofString? "=" = some .assign from rfl, hv, Eval.withValue_ok, hl]
  cases e.lookup index <;> simp [hs]

/-- The interpreter's condition-only loop is the counted loop that
`whileForm` gives. -/
theorem execStmt_while (p : Eval.Program) (fuel : Nat) {sp bsp : Span} {init : Option Stmt}
    {cond : Option Expr} {post : Option Stmt} {ss : List Stmt} {d : Stmt}
    (hw : Eval.whileForm sp init cond post bsp ss = some d) (ρ : Eval.Env) :
    Eval.execStmt p fuel ρ (.forStmt sp init cond post (.block bsp ss)) =
      Eval.execStmt p fuel ρ d := by
  unfold Eval.whileForm at hw
  split at hw
  · rename_i csp isp index stop
    split at hw
    · rename_i lsp step hlast
      split at hw
      · cases hw
      · rename_i hok
        have hwf : Eval.whileForm sp none (some (.binary csp "<" (.ident isp index) stop)) none bsp ss =
            some d := by
          simp only [Eval.whileForm, hlast]; rw [if_neg hok]; exact hw
        have hstep : step = index := by
          exact Decidable.byContradiction fun hne => hok (by simp [hne])
        subst hstep
        cases hw
        have hne := whileIndex_ne step
        rw [Eval.execStmt, Eval.execStmt]
        simp only [hwf, Eval.countedHead, bne_self_eq_false, Bool.or_self, Bool.false_eq_true,
          ↓reduceIte, Eval.boundReads, bind, Option.bind, pure]
        cases hr : Eval.boundReads stop with
        | none => rfl
        | some reads =>
          by_cases hc : Eval.whileIndex step ∈ reads
          · simp [hc]
          · simp only [hc, List.elem_eq_mem, decide_false, Bool.false_eq_true, ↓reduceIte]
            simp only [execLoop_congr (fun x e => while_step p fuel sp isp step ss x e)]
    · cases hw
  · cases hw

theorem while_changes {sp bsp : Span} {init : Option Stmt} {cond : Option Expr}
    {post : Option Stmt} {ss : List Stmt} {d : Stmt}
    (hw : Eval.whileForm sp init cond post bsp ss = some d) :
    ∀ k, k ∈ stmtChanges d → k ∈ stmtChanges (.forStmt sp init cond post (.block bsp ss)) := by
  unfold Eval.whileForm at hw
  split at hw
  · rename_i csp isp index stop
    split at hw
    · rename_i lsp step hlast
      split at hw
      · cases hw
      · rename_i hok
        have hstep : step = index := by
          exact Decidable.byContradiction fun hne => hok (by simp [hne])
        subst hstep
        cases hw
        intro k hk
        simp only [stmtChanges, changesList, List.filterMap_cons, List.filterMap_nil,
          List.mem_append, List.mem_singleton] at hk ⊢
        rcases hk with rfl | hk
        · exact changes_mem (List.mem_of_getLast? hlast) _ (by simp [stmtChanges])
        · exact hk
    · cases hw
  · cases hw
/-- The changes of a switch's chain are those of its clauses. -/
theorem chain_changes {tag : Option Expr} {k : String} :
    ∀ (cs : List CaseClause) (dflt : Option (Span × List Stmt)) (d : Stmt),
      switchChain tag dflt cs = some d → k ∈ stmtChanges d →
        k ∈ changesClauses cs ∨ ∃ sp body, dflt = some (sp, body) ∧ k ∈ changesList body
  | [], none, d, h, _ => by simp [switchChain] at h
  | [], some (sp, body), d, h, hk => by
    simp only [switchChain, Option.some.injEq] at h
    subst h
    exact .inr ⟨sp, body, rfl, by simpa [stmtChanges] using hk⟩
  | .mk sp none body :: rest, dflt, d, h, hk => by
    simp only [switchChain] at h
    rcases chain_changes rest _ d h hk with hk | ⟨sp', body', he, hk⟩
    · exact .inl (by simp [changesClauses, hk])
    · simp only [Option.some.injEq, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact .inl (by simp [changesClauses, hk])
  | .mk sp (some es) body :: rest, dflt, d, h, hk => by
    simp only [switchChain] at h
    cases hc : caseCond sp tag es with
    | none =>
      simp only [hc] at h
      rcases chain_changes rest _ d h hk with hk | hk
      · exact .inl (by simp [changesClauses, hk])
      · exact .inr hk
    | some c =>
      simp only [hc, Option.some.injEq] at h
      subst h
      simp only [stmtChanges, changesOption, List.nil_append, List.mem_append] at hk
      rcases hk with hk | hk
      · exact .inl (by simp [changesClauses, hk])
      · cases hf : switchChain tag dflt rest with
        | none => simp [hf, changesOption] at hk
        | some f =>
          simp only [hf, changesOption] at hk
          rcases chain_changes rest _ f hf hk with hk | hk
          · exact .inl (by simp [changesClauses, hk])
          · exact .inr hk

/-- A statement that runs `body` in a scope of its own, and then maps the
outcome with `g`, means what `body` means as a branch, and then what the rest
means, with the locals that `body` changes. A block maps nothing, and a switch
turns a `break` into its end. -/
theorem scope_state_sim {env : Pure.Env} {tail T : Tail} {st : Stmt} {body rest : List Stmt}
    {inner rb : IR.Body} {g : Outcome → Outcome}
    (hst : ∀ ρ, Eval.execStmt p fuel ρ st = (Eval.exec p fuel ρ body).map fun o => g (leave ρ o))
    (hg : ∀ x, g (.panic x) = .panic x)
    (hT : ∀ b k e, T.Allows b k → b = false ∧ g (k.out e) = .normal e)
    (hch : ∀ k, k ∈ changesList body → k ∈ stmtChanges st)
    (simB : StmtSim p fs fuel env T body inner)
    (simR : StmtSim p fs fuel env tail rest rb) :
    StmtSim p fs fuel env tail (st :: rest) (.letState (changedNames body env) inner rb) := by
  intro ρs ρo ha hs
  have key : ∀ o, IR.Body.exec fs fuel ρo (.letState (changedNames body env) inner rb) = some o →
      (∃ x, o = .panic x ∧ Eval.execStmt p fuel ρs st = some (.panic x)) ∨
      ∃ mod ρ₁, Eval.execStmt p fuel ρs st = some (.normal mod) ∧
        Agree mod ρ₁ ∧ Scoped env mod ∧ Frame (stmtChanges st) mod ρs ∧
        IR.Body.exec fs fuel ρ₁ rb = some o := by
    intro o hv
    rcases out_letState fs fuel hv with ⟨x, hbr, rfl⟩ | ⟨inner', ρ₁, hbr, hbind, hrest⟩
    · refine .inl ⟨x, rfl, ?_⟩
      rw [hst, (simB ρs ρo ha hs).2.2 x hbr]
      simp [leave, hg]
    right
    obtain ⟨k, new, mod, hk, hexs, hag, hnew, hfr⟩ := (simB ρs ρo ha hs).2.1 false inner' hbr
    have hlen := hfr.length
    refine ⟨mod, ρ₁, ?_, ?_, ?_, ?_, hrest⟩
    · rw [hst, hexs]
      simp only [Option.map_some, leave_out, Option.some.injEq]
      rw [(hT false k _ hk).2]
      simp [hlen]
    · intro n
      rw [bindState_lookup hbind n]
      split
      · next hn =>
        exact hag n (mem_changedNames.mp hn).1
      · next hn =>
        rw [← ha n]
        by_cases hkc : n ∈ changesList body
        · have hkenv : env.has n = false := by
            cases h' : env.has n
            · rfl
            · exact absurd (mem_changedNames.mpr ⟨h', hkc⟩) hn
          have h1 := scoped_none hs hkenv
          have h2 := hfr.isSome n
          rw [h1] at h2 ⊢
          simpa using h2
        · exact hfr.lookup hkc
    · exact fun n => (hfr.isSome n).trans (hs n)
    · exact hfr.mono hch
  refine ⟨fun v hv => ?_, fun b ρo' hv => ?_, fun y hv => ?_⟩
  · rcases key _ hv with ⟨x, hx, -⟩ | ⟨mod, ρ₁, hb, ha', hs', -, hrest⟩
    · cases hx
    rw [exec_cons_normal p fuel hb]
    exact (simR mod ρ₁ ha' hs').1 v hrest
  · rcases key _ hv with ⟨x, hx, -⟩ | ⟨mod, ρ₁, hb, ha', hs', hfr, hrest⟩
    · cases b <;> cases hx
    obtain ⟨k, new', mod', hk, hex', hag', hnew', hfr'⟩ := (simR mod ρ₁ ha' hs').2.1 b ρo' hrest
    refine ⟨k, new', mod', hk, by rw [exec_cons_normal p fuel hb]; exact hex', hag', hnew', ?_⟩
    simpa [changesList] using hfr'.trans hfr
  · rcases key _ hv with ⟨x, hx, hb⟩ | ⟨mod, ρ₁, hb, ha', hs', -, hrest⟩
    · cases hx
      exact exec_cons_panic p fuel hb
    rw [exec_cons_normal p fuel hb]
    exact (simR mod ρ₁ ha' hs').2.2 y hrest

/-- A block that does not return means what its statements mean, and then
what the rest means, with the locals that it changes. -/
theorem block_state_sim {env : Pure.Env} {tail : Tail} {sp : Span} {body rest : List Stmt}
    {inner rb : IR.Body}
    (simB : StmtSim p fs fuel env (.state (changedNames body env)) body inner)
    (simR : StmtSim p fs fuel env tail rest rb) :
    StmtSim p fs fuel env tail (.block sp body :: rest) (.letState (changedNames body env) inner rb) :=
  scope_state_sim p fs fuel (g := id) (fun ρ => by rw [block_eq]; rfl) (fun _ => rfl)
    (fun b k e h => by cases b <;> simp_all [Tail.Allows, Jump.out]) (fun k hk => by simpa [stmtChanges] using hk)
    simB simR

/-! ### The translator on statements -/

theorem declare_ok {env env' : Pure.Env} {sp : Span} {x : String} {ty : Ty}
    (h : declare env sp x ty = .ok env') : env.has x = false ∧ env' = env ++ [Local.mk x ty] := by
  unfold declare at h
  split at h
  · exact absurd h reject_ne_ok
  · next hx =>
    split at h
    · exact absurd h reject_ne_ok
    · simp only [pure_ok] at h
      exact ⟨by simpa using hx, h.symm⟩

theorem zero_sound {ctx : Ctx} (hp : ctx.program = p) {te : Expr} {t : Ty}
    (ht : resolveType ctx te = some t) {ρ : Eval.Env} {w : Val}
    (hw : IR.Expr.eval fs fuel ρ (zeroCode t) = some w) : Eval.zeroOf p te = some w := by
  cases te with
  | ident sp name =>
    simp only [resolveType] at ht
    subst hp
    split at ht
    · -- A struct has no zero code.
      simp only [Option.some.injEq] at ht
      subst ht
      simp [zeroCode, IR.Expr.eval] at hw
    · next hs =>
      simp only [Eval.zeroOf]
      have : ctx.program.structs.lookup name = none := by
        cases h' : ctx.program.structs.lookup name
        · rfl
        · simp [h'] at hs
      rw [this]
      split at ht
      · next he =>
        simp only [Option.some.injEq] at ht
        subst ht
        simp [zeroCode, IR.Expr.eval, IR.Expr.evalList, IR.ExprExt.apply] at hw
        subst hw
        simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none, Bool.not_eq_true'] at he
        obtain ⟨⟨rfl, hl⟩, hn⟩ := he
        simpa [Eval.basicZeroOf, hl] using hn
      · exact basic_zero ht hw
  | sliceType sp elem =>
    simp only [resolveType] at ht
    obtain ⟨et, -, rfl⟩ := Option.map_eq_some_iff.mp ht
    simp [zeroCode, IR.Expr.eval, IR.Expr.evalList] at hw
    subst hw
    rfl
  | _ => simp [resolveType] at ht

theorem guarded_zeroCode (t : Ty) (b : IR.Body) : guarded (zeroCode t) b = b := by
  cases t <;> simp [guarded, zeroCode, divisors, divisors.divisorsList]

theorem guarded_elemZero (ctx : Ctx) (t : Ty) (b : IR.Body) : guarded (elemZero ctx t) b = b := by
  simp [guarded, elemZero_divisors]

/-- `var x T` without a value: the code of the zero value of `T`, a struct
of the zero values of its fields for a struct type, has the value that the
interpreter gives. -/
theorem elemZero_sound {ctx : Ctx} (hp : ctx.program = p) {te : Expr} {t : Ty}
    (ht : resolveType ctx te = some t) {ρ : Eval.Env} {w : Val}
    (hw : IR.Expr.eval fs fuel ρ (elemZero ctx t) = some w) : Eval.zeroOf p te = some w := by
  cases t with
  | strct name =>
    cases te with
    | ident sp n =>
      simp only [resolveType] at ht
      split at ht
      · simp only [Option.some.injEq, Ty.strct.injEq] at ht
        subst ht
        simp only [elemZero] at hw
        cases hst : structTys ctx n with
        | none => simp [hst, IR.Expr.eval] at hw
        | some tys =>
          obtain ⟨fields, hfl, -, hft⟩ := structTys_some hst
          simp only [hst, IR.Expr.eval, Option.bind_eq_bind] at hw
          cases hws : IR.Expr.evalFields fs fuel ρ (tys.map fun (f, t) => (f, zeroCode t)) with
          | none => simp [hws] at hw
          | some ws =>
            simp [hws] at hw
            subst hw
            obtain ⟨-, hm⟩ := zero_fields hft hws
            subst hp
            simp only [Eval.zeroOf, hfl]
            rw [show List.mapM (fun x : String × Expr => (fun x_1 => (x.fst, x_1)) <$>
                Eval.basicZeroOf ctx.program x.snd) fields = some ws from hm]
            rfl
      · exact absurd ht (by
          intro h'
          split at h'
          · simp at h'
          simp only [basicTypeOf] at h'
          split at h' <;> (try split at h') <;> (try simp only [basicType] at h') <;> (try split at h') <;> simp_all)
    | sliceType => simp [resolveType] at ht
    | _ => simp [resolveType] at ht
  | _ => exact zero_sound p fs fuel hp ht (by simpa [elemZero] using hw)

/-- The source's expression has the value of its code when no divisor of the
code is zero. -/
theorem expr_ok {ctx : Ctx} (hp : ctx.program = p) (hc : CallsAgree p fs fuel) {n : Nat}
    {env : Pure.Env} {e : Expr} {c : IR.Expr} {t : Ty} (h : translateExpr ctx env n e = .ok (c, t))
    {ρs ρo : Eval.Env} {v : Val} (ha : Agree ρs ρo) (hs : Scoped env ρs)
    (hv : IR.Expr.eval fs fuel ρo c = some v) (hn : NoFault fs fuel c ρo) :
    Eval.eval p fuel ρs e = some (.ok v) := by
  obtain ⟨ds, hds, -, he⟩ := expr_sound fs fuel p hp hc h ha hs hv
  rw [he, outcome_ok (hn ds hds)]

/-- The source's expression panics when a check of its code fails. -/
theorem expr_zero {ctx : Ctx} (hp : ctx.program = p) (hc : CallsAgree p fs fuel) {n : Nat}
    {env : Pure.Env} {e : Expr} {c : IR.Expr} {t : Ty} (h : translateExpr ctx env n e = .ok (c, t))
    {ρs ρo : Eval.Env} {v : Val} (ha : Agree ρs ρo) (hs : Scoped env ρs)
    (hv : IR.Expr.eval fs fuel ρo c = some v) :
    ∃ ds, IR.Expr.evalList fs fuel ρo (divisors c) = some ds ∧
      (∀ x, firstFault ds = some x → Eval.eval p fuel ρs e = some (.error x)) := by
  obtain ⟨ds, hds, -, he⟩ := expr_sound fs fuel p hp hc h ha hs hv
  exact ⟨ds, hds, fun x hm => by rw [he, outcome_fault hm]⟩

theorem compound_strict {op : String} {o : BinOp} (hk : AssignKind.ofString? op = some (.compound o)) :
    o ≠ .land ∧ o ≠ .lor := by
  unfold AssignKind.ofString? at hk
  split at hk <;> simp only [Option.some.injEq, reduceCtorEq, AssignKind.compound.injEq] at hk <;>
    subst hk <;> decide

theorem incDec_strict {op : String} {o : BinOp} (ho : Eval.incDecOp? op = some o) :
    o ≠ .land ∧ o ≠ .lor ∧ o ≠ .quo ∧ o ≠ .rem := by
  unfold Eval.incDecOp? at ho
  split at ho <;> simp only [Option.some.injEq, reduceCtorEq] at ho <;> subst ho <;> decide

/-! ### Calls that can panic -/

theorem panicCallee_some {ctx : Ctx} {env : Pure.Env} {e : Expr} {f : String} {args : List Expr}
    {sig : FnSig} (h : panicCallee? ctx env e = some (f, args, sig)) :
    env.has f = false ∧ Eval.builtin ctx.program f = none ∧
      ∃ csp fsp args₀, args = Eval.stateArgs ctx.program f args₀ ∧
        e = .call csp (.ident fsp f) args₀ false := by
  unfold panicCallee? at h
  split at h
  · next csp fsp g args' =>
    split at h
    · simp at h
    · next hg =>
      split at h
      · split at h
        · simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, -⟩ := h
          simp only [Bool.or_eq_true, Option.isSome_iff_ne_none, not_or, ne_eq,
            Decidable.not_not, Bool.not_eq_true] at hg
          exact ⟨by simpa using hg.1, hg.2, csp, fsp, args', rfl, rfl⟩
        · simp at h
      · simp at h
  · simp at h

/-- The statement forms that `bindCall?` finds, with the call `e`. -/
inductive BindShape : BindForm → Span → Expr → Stmt → Prop where
  | ret {sp e} : BindShape .ret sp e (.ret sp [e])
  | define {sp e xsp x} : BindShape (.define x) sp e (.assign sp ":=" [.ident xsp x] [e])
  | assign {sp e xsp x} : BindShape (.assign x) sp e (.assign sp "=" [.ident xsp x] [e])
  | var {sp e a b x te} :
    BindShape (.var x te) sp e (.decl sp (.mk a "var" [.value b [x] (some te) [e]]))
  | tuple {sp e op l₁ l₂ ls names} (hn : Eval.lhsNames (l₁ :: l₂ :: ls) = some names) :
    BindShape (.tuple op names) sp e (.assign sp op (l₁ :: l₂ :: ls) [e])

theorem bindCall_some {ctx : Ctx} {env : Pure.Env} {st : Stmt} {form : BindForm} {sp : Span}
    {f : String} {args : List Expr} {sig : FnSig}
    (h : bindCall? ctx env st = some (form, sp, f, args, sig)) :
    ∃ e, panicCallee? ctx env e = some (f, args, sig) ∧ BindShape form sp e st := by
  unfold bindCall? at h
  split at h
  all_goals first
    | (simp at h; done)
    | (obtain ⟨⟨f', args', sig'⟩, hc, he⟩ := Option.map_eq_some_iff.mp h
       simp only [Prod.mk.injEq] at he
       obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := he
       first
         | exact ⟨_, hc, .ret⟩
         | exact ⟨_, hc, .define⟩
         | exact ⟨_, hc, .assign⟩
         | exact ⟨_, hc, .var⟩)
    | (obtain ⟨names, hn, h⟩ := Option.bind_eq_some_iff.mp h
       obtain ⟨⟨f', args', sig'⟩, hc, he⟩ := Option.map_eq_some_iff.mp h
       simp only [Prod.mk.injEq] at he
       obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := he
       exact ⟨_, hc, .tuple hn⟩)

/-- The source's call of a function that can panic: its arguments, then the
call. -/
theorem eval_panicCall {ctx : Ctx} {env : Pure.Env} {e : Expr} {f : String} {args : List Expr}
    {sig : FnSig} (hp : ctx.program = p) (h : panicCallee? ctx env e = some (f, args, sig))
    {ρs : Eval.Env} (hs : Scoped env ρs) :
    Eval.eval p fuel ρs e = (Eval.evalList p fuel ρs args).andThen (callS p fuel f) := by
  obtain ⟨hf, hb, csp, fsp, args₀, rfl, rfl⟩ := panicCallee_some h
  rw [hp] at hb ⊢
  simp [eval_call p fuel ρs csp fsp f args₀ hb, scoped_none hs hf]

/-- The arguments of a call of a function that can panic: the source's
evaluate to the code's values, or panic when a divisor is zero. -/
theorem panicArgs {ctx : Ctx} (hp : ctx.program = p) (hc : CallsAgree p fs fuel)
    {env : Pure.Env} {e : Expr} {f : String} {args : List Expr} {sig : FnSig}
    {codes : List (IR.Expr × Ty)} (hcall : panicCallee? ctx env e = some (f, args, sig))
    (hargs : translateArgs ctx env exprFuel args = .ok codes) {ρs ρo : Eval.Env} {vs : List Val}
    (ha : Agree ρs ρo) (hs : Scoped env ρs)
    (hvs : IR.Expr.evalList fs fuel ρo (codes.map (·.1)) = some vs) :
    ∃ ds, IR.Expr.evalList fs fuel ρo (divisors (.call ⟨"", f⟩ (codes.map (·.1)))) = some ds ∧
      Eval.eval p fuel ρs e = tolean.Core.Res.andThen (some (outcome ds vs)) (callS p fuel f) := by
  obtain ⟨ds, hds, -, hev⟩ := (expr_sound_aux fs fuel p hp hc exprFuel).2 env args codes hargs
    ρs ρo vs ha hs hvs
  exact ⟨ds, by simpa [divisors] using hds, by rw [eval_panicCall p fuel hp hcall hs, hev]⟩

/-- The source's call panics when a check of an argument's code fails. -/
theorem call_zero {ctx : Ctx} (hp : ctx.program = p) (hc : CallsAgree p fs fuel)
    {env : Pure.Env} {e : Expr} {f : String} {args : List Expr} {sig : FnSig}
    {codes : List (IR.Expr × Ty)} (hcall : panicCallee? ctx env e = some (f, args, sig))
    (hargs : translateArgs ctx env exprFuel args = .ok codes) {ρs ρo : Eval.Env} {v : Val}
    (ha : Agree ρs ρo) (hs : Scoped env ρs)
    (hv : IR.Expr.eval fs fuel ρo (.ext .args (codes.map (·.1))) = some v) :
    ∃ ds, IR.Expr.evalList fs fuel ρo (divisors (.ext .args (codes.map (·.1)))) = some ds ∧
      (∀ x, firstFault ds = some x → Eval.eval p fuel ρs e = some (.error x)) := by
  simp only [IR.Expr.eval] at hv
  cases hvs : IR.Expr.evalList fs fuel ρo (codes.map (·.1)) with
  | none => simp [hvs] at hv
  | some vs =>
    obtain ⟨ds, hds, hev⟩ := panicArgs p fs fuel hp hc hcall hargs ha hs hvs
    exact ⟨ds, by simpa [divisors] using hds, fun x hm => by rw [hev, outcome_fault hm]; rfl⟩

/-- `f a >>= fun x => rest`, when no divisor of the arguments is zero: the
source's call returns the value that `rest` runs with, or panics as the
output does. -/
theorem call_bind {ctx : Ctx} (hp : ctx.program = p) (hc : CallsAgree p fs fuel)
    {env : Pure.Env} {e : Expr} {f : String} {args : List Expr} {sig : FnSig}
    {codes : List (IR.Expr × Ty)} (hcall : panicCallee? ctx env e = some (f, args, sig))
    (hargs : translateArgs ctx env exprFuel args = .ok codes) {ρo : Eval.Env}
    (hn : NoFault fs fuel (.ext .args (codes.map (·.1))) ρo) {x : String} {rb : IR.Body}
    {o : Outcome} (hv : IR.Body.exec fs fuel ρo (.bind x ⟨"", f⟩ (codes.map (·.1)) rb) = some o) :
    (∃ w, (∀ ρs, Agree ρs ρo → Scoped env ρs → Eval.eval p fuel ρs e = some (.ok w)) ∧
        IR.Body.exec fs fuel ((x, w) :: ρo) rb = some o) ∨
      (∃ y, o = .panic y ∧
        ∀ ρs, Agree ρs ρo → Scoped env ρs → Eval.eval p fuel ρs e = some (.error y)) := by
  obtain ⟨vs, hvs, hr⟩ := out_bind fs fuel hv
  have hev : ∀ ρs, Agree ρs ρo → Scoped env ρs → Eval.eval p fuel ρs e = callS p fuel f vs := by
    intro ρs ha hs
    obtain ⟨ds, hds, hev⟩ := panicArgs p fs fuel hp hc hcall hargs ha hs hvs
    rw [hev, outcome_ok (hn ds (by simpa [divisors] using hds))]; rfl
  rcases hr with ⟨w, hw, hb⟩ | ⟨y, hy, rfl⟩
  · exact .inl ⟨w, fun ρs ha hs => by rw [hev ρs ha hs]; exact hc.2 f vs _ hw, hb⟩
  · exact .inr ⟨y, rfl, fun ρs ha hs => by rw [hev ρs ha hs]; exact hc.2 f vs _ hy⟩

theorem declareAll_ok {sp : Span} : ∀ {xs : List (String × Ty)} {env env' : Pure.Env},
    declareAll env sp xs = .ok env' → ∃ ls : Pure.Env, env' = env ++ ls ∧
      ls.map (·.name) = (xs.map (·.1)).filter (· != "_") ∧ ∀ l ∈ ls, env.has l.name = false
  | [], env, env', h => by
    simp only [declareAll, pure_ok] at h
    exact ⟨[], by simp [h], rfl, by simp⟩
  | (x, t) :: xs, env, env', h => by
    simp only [declareAll] at h
    split at h
    · next hx =>
      obtain ⟨ls, rfl, hn, hf⟩ := declareAll_ok h
      have : x = "_" := by simpa using hx
      exact ⟨ls, rfl, by simp [hn, this], hf⟩
    · next hx =>
      tm_simp at h
      obtain ⟨env₁, hd, h⟩ := h
      obtain ⟨hfresh, rfl⟩ := declare_ok hd
      obtain ⟨ls, rfl, hn, hf⟩ := declareAll_ok h
      refine ⟨Local.mk x t.typed :: ls, by simp, ?_, ?_⟩
      · have : (x != "_") = true := by simpa using hx
        simp [hn, this]
      · intro l hl
        rcases List.mem_cons.mp hl with rfl | hl
        · exact hfresh
        · have := hf l hl
          rw [has_append] at this
          simp only [Bool.or_eq_false_iff] at this
          exact this.1

theorem untuple_tupleVal : ∀ vs : List Val, vs ≠ [] → Eval.untuple vs.length (Eval.tupleVal vs) = some vs
  | [], h => absurd rfl h
  | [_], _ => rfl
  | v :: w :: ws, _ => by
    have := untuple_tupleVal (w :: ws) (by simp)
    simp only [List.length_cons] at this ⊢
    simp [Eval.tupleVal, Eval.untuple, this]

theorem untuple_length : ∀ {n : Nat} {v : Val} {vs : List Val}, Eval.untuple n v = some vs → vs.length = n
  | 0, _, _, h => by simp [Eval.untuple] at h
  | 1, _, _, h => by simp [Eval.untuple] at h; subst h; rfl
  | n + 2, .pair a b, vs, h => by
    simp only [Eval.untuple] at h
    cases hb : Eval.untuple (n + 1) b with
    | none => simp [hb] at h
    | some ws =>
      simp [hb] at h
      subst h
      simp [untuple_length hb]
  | _ + 2, .int _, _, h | _ + 2, .bool _, _, h | _ + 2, .str _, _, h => by simp [Eval.untuple] at h

theorem bindings_fst : ∀ {names : List String} {vs : List Val}, vs.length = names.length →
    (Eval.bindings names vs).map (·.1) = names.filter (· != "_")
  | [], [], _ => rfl
  | x :: names, v :: vs, h => by
    have := bindings_fst (names := names) (vs := vs) (by simpa using h)
    simp only [Eval.bindings, List.zip_cons_cons, List.filter_cons] at this ⊢
    split <;> simp_all
  | [], _ :: _, h | _ :: _, [], h => by simp at h

theorem mem_bindings {names : List String} {vs : List Val} {b : String × Val}
    (h : b ∈ Eval.bindings names vs) : b.1 ∈ names ∧ b.1 ≠ "_" := by
  simp only [Eval.bindings, List.mem_filter] at h
  exact ⟨(List.of_mem_zip h.1).1, by simpa using h.2⟩

theorem lhsNames_changes {sp : Span} {op : String} {rhs : List Expr} :
    ∀ {lhs : List Expr} {names : List String}, Eval.lhsNames lhs = some names →
      ∀ x ∈ names, x ∈ stmtChanges (.assign sp op lhs rhs)
  | [], names, h, x, hx => by simp [Eval.lhsNames] at h; subst h; simp at hx
  | .ident _ y :: lhs, names, h, x, hx => by
    simp only [Eval.lhsNames] at h
    cases hl : Eval.lhsNames lhs with
    | none => simp [hl] at h
    | some ns =>
      simp [hl] at h
      subst h
      rcases List.mem_cons.mp hx with rfl | hx
      · simp [stmtChanges]
      · have := lhsNames_changes (sp := sp) (op := op) (rhs := rhs) hl x hx
        simp only [stmtChanges] at this ⊢
        simp [this]
  | .lit .. :: _, _, h, _, _ | .unary .. :: _, _, h, _, _ | .binary .. :: _, _, h, _, _
  | .call .. :: _, _, h, _, _ | .paren .. :: _, _, h, _, _ | .index .. :: _, _, h, _, _ => by
    simp [Eval.lhsNames] at h

theorem assignsFit_has : ∀ {env : Pure.Env} {names : List String} {ts : List Ty},
    assignsFit env (names.zip ts) = true → names.length ≤ ts.length →
      ∀ x ∈ names, x ≠ "_" → env.has x = true
  | _, [], _, _, _, x, hx, _ => by simp at hx
  | _, _ :: _, [], _, hl, _, _, _ => by simp at hl
  | env, y :: names, t :: ts, h, hl, x, hx, hne => by
    simp only [assignsFit, List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hx with rfl | hx
    · have := h.1
      cases hlk : env.lookup x with
      | none => simp [hlk, hne] at this
      | some l => exact env_has_of_lookup hlk
    · exact assignsFit_has (env := env) (ts := ts) h.2 (by simpa using hl) x hx hne

theorem lhsNames_length : ∀ {lhs : List Expr} {names : List String}, Eval.lhsNames lhs = some names →
    names.length = lhs.length
  | [], names, h => by simp [Eval.lhsNames] at h; subst h; rfl
  | .ident _ x :: lhs, names, h => by
    simp only [Eval.lhsNames] at h
    cases hl : Eval.lhsNames lhs with
    | none => simp [hl] at h
    | some ns =>
      simp [hl] at h
      subst h
      simp [lhsNames_length hl]
  | .lit .. :: _, _, h | .unary .. :: _, _, h | .binary .. :: _, _, h | .call .. :: _, _, h
  | .paren .. :: _, _, h | .index .. :: _, _, h => by simp [Eval.lhsNames] at h

theorem assignValues_many {p : Eval.Program} {fuel : Nat} {ρ : Eval.Env} {n : Nat} {es : List Expr}
    (h : ∀ e, es ≠ [e]) :
    Eval.assignValues p fuel ρ n es = if es.length = n then Eval.evalList p fuel ρ es else none := by
  match es, h with
  | [], _ => (rw [Eval.assignValues]) <;> simp
  | [e], h => exact absurd rfl (h e)
  | _ :: _ :: _, _ => (rw [Eval.assignValues]) <;> simp

/-- The values on the right of `a, b := …` or `a, b = …`: the code `c` that
the translator gives for them panics as the source does, or gives the values
that the source gives. -/
theorem values_sound {ctx : Ctx} (hp : ctx.program = p) (hc : CallsAgree p fs fuel)
    {env : Pure.Env} {rhs : List Expr} {c : IR.Expr} {ts : List Ty}
    {sp : Span} (h : translateValues ctx env sp rhs = .ok (c, ts))
    {ρs ρo : Eval.Env} {v : Val} (ha : Agree ρs ρo) (hs : Scoped env ρs)
    (hv : IR.Expr.eval fs fuel ρo c = some v) :
    ∃ ds, IR.Expr.evalList fs fuel ρo (divisors c) = some ds ∧
      (∀ x, firstFault ds = some x → Eval.assignValues p fuel ρs ts.length rhs = some (.error x)) ∧
      (firstFault ds = none → 2 ≤ ts.length →
        Eval.assignValues p fuel ρs ts.length rhs = tolean.Core.Res.lift (Eval.untuple ts.length v)) := by
  unfold translateValues at h
  split at h
  · next e =>
    tm_simp at h
    obtain ⟨⟨ce, te⟩, hce, h⟩ := h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨ds, hds, -, he⟩ := expr_sound fs fuel p hp hc (translateStmtExpr_ok hce) ha hs hv
    refine ⟨ds, hds, fun x hm => ?_, fun hm _ => ?_⟩
    · rw [Eval.assignValues, he, outcome_fault hm]; rfl
    · rw [Eval.assignValues, he, outcome_ok hm]; rfl
  · next _ hne =>
    tm_simp at h
    obtain ⟨codes, hcodes, -, h⟩ := h
    replace hcodes := translateTopArgs_ok hcodes
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp only [IR.Expr.eval] at hv
    cases hws : IR.Expr.evalList fs fuel ρo (codes.map (·.1)) with
    | none => simp [hws] at hv
    | some ws =>
      simp only [hws, Option.bind_eq_bind, Option.bind_some] at hv
      change some _ = some v at hv
      cases hv
      obtain ⟨ds, hds, -, he⟩ :=
        (expr_sound_aux fs fuel p hp hc exprFuel).2 env rhs codes hcodes ρs ρo ws ha hs hws
      have hlen : rhs.length = (codes.map (·.2)).length := by
        simp [translateArgs_length hcodes]
      refine ⟨ds, by simpa [divisors] using hds, fun x hm => ?_, fun hm h2 => ?_⟩
      · rw [assignValues_many hne, if_pos hlen, he, outcome_fault hm]
      · rw [assignValues_many hne, if_pos hlen, he, outcome_ok hm]
        have hwl : ws.length = (codes.map (·.2)).length := by
          rw [evalList_length hws]; simp
        rw [← hwl, untuple_tupleVal ws (by intro h0; rw [h0] at hwl; simp only [List.length_nil] at hwl; omega)]
        rfl

theorem evalList_counted (fs : Funcs) (fuel : Nat) (ρ : Eval.Env) :
    ∀ l : List Int, IR.Expr.evalList fs fuel ρ (l.map (valueCode ∘ Val.int)) =
      some (l.map Val.int)
  | [] => by simp [IR.Expr.evalList]
  | x :: l => by
    simp [IR.Expr.evalList, valueCode, IR.Expr.eval, evalList_counted fs fuel ρ l]

/-- The items of a counted loop are the values of `upTo` on the values of
its bounds. -/
theorem countedItems_items {ρ : Eval.Env} {lo hi : IR.Expr} {values : List Val}
    (h : IR.Expr.items fs fuel ρ (countedItems lo hi) = some values) :
    ∃ a b, IR.Expr.eval fs fuel ρ lo = some (.int a) ∧ IR.Expr.eval fs fuel ρ hi = some (.int b) ∧
      values = (upTo a b).map .int := by
  have hext : IR.Expr.items fs fuel ρ (.ext .upTo [lo, hi]) = some values →
      ∃ a b, IR.Expr.eval fs fuel ρ lo = some (.int a) ∧
        IR.Expr.eval fs fuel ρ hi = some (.int b) ∧ values = (upTo a b).map .int := by
    intro h
    rw [IR.Expr.items] at h
    cases hlo : IR.Expr.eval fs fuel ρ lo with
    | none => simp [hlo, bind] at h
    | some va =>
      cases hhi : IR.Expr.eval fs fuel ρ hi with
      | none => cases va <;> simp [hlo, hhi, bind] at h
      | some vb =>
        cases va <;> cases vb <;> simp [hlo, hhi, bind, pure] at h
        exact ⟨_, _, rfl, rfl, h.symm⟩
  unfold countedItems at h
  split at h
  · next a b =>
    split at h
    · rw [IR.Expr.items, evalList_counted] at h
      cases h
      exact ⟨a, b, by simp [IR.Expr.eval], by simp [IR.Expr.eval], rfl⟩
    · exact hext h
  · exact hext h

/-- The items of an expression that is not a counter list are the elements
of its value. -/
theorem items_eval {ρ : Eval.Env} {c : IR.Expr} {values : List Val} (hu : isUpTo c = false)
    (h : IR.Expr.items fs fuel ρ c = some values) :
    IR.Expr.eval fs fuel ρ c = some (.slice values) := by
  unfold IR.Expr.items at h
  split at h
  · next items _ =>
    cases he : IR.Expr.evalList fs fuel ρ items with
    | none => simp [he] at h
    | some vs => simp only [he, Option.some.injEq] at h; subst h; simp [IR.Expr.eval, he]
  · simp [isUpTo] at hu
  · next name =>
    cases hq : ρ.lookup name with
    | none => simp [hq, bind] at h
    | some w => cases w <;> simp [hq, bind, pure] at h; subst h; simp [IR.Expr.eval, hq]
  · cases hq : IR.Expr.eval fs fuel ρ c with
    | none => simp [hq, bind] at h
    | some w => cases w <;> simp [hq, bind, pure] at h; subst h; rfl

/-- The interpreter's loop over the values `values`, binding each to
`index` before the body `loopSS` runs. -/
def sourceLoop (p : Eval.Program) (fuel : Nat) (index : String) (loopSS : List Stmt)
    (s : Eval.Env) (values : List Val) : Option Eval.Outcome :=
  (tolean.Core.Loop.execLoop
    (fun inner => (Eval.exec p fuel inner loopSS).map Eval.Outcome.toLoop)
    (fun value outer => some ((index, value) :: outer))
    LoopScope.sourceLeave s values).bind Eval.Outcome.fromLoop

/-- What the proof of a loop gives: a statement `st` that runs `loopSS` over
the values of `items`, which the output folds over. `LoopFrame.lean` proves
it from the shared loop core, and it needs only `StmtSim` for the body and
the rest, so `stmts_sound_aux` takes it as a premise. -/
def LoopLaw : Prop :=
  ∀ (env : Pure.Env) (tail loopTail : Tail) (jumps : Bool) (sp : Span) (st : Stmt)
    (loopSS rest : List Stmt) (index : String) (ty : Ty) (items : IR.Expr)
    (loopBody next : IR.Body) (ρs ρo : Eval.Env),
    stmtChanges st = changesList loopSS →
    env.has index = false →
    Agree ρs ρo → Scoped env ρs →
    (∀ values, IR.Expr.items fs fuel ρo items = some values →
      Eval.execStmt p fuel ρs st = sourceLoop p fuel index loopSS ρs values) →
    (∀ b k, loopTail.Allows b k →
      (b = false ∧ (k = .next ∨ k = .cont)) ∨ (b = true ∧ k = .brk)) →
    StmtSim p fs fuel (env ++ [⟨index, ty⟩]) loopTail loopSS loopBody →
    StmtSim p fs fuel env tail rest next →
    SimAt p fs fuel env tail (st :: rest)
      (tolean.Core.Loop.lowerLoop sp
        ((env.filter fun l => (changesList loopSS).contains l.name).map
          fun l => (l.name, l.type.lean))
        index ty.lean loopBody items next jumps none) ρs ρo

/-- The interpreter's counted loop, once its bounds have values. -/
theorem execStmt_counted {s : Eval.Env} {sp bsp : Span}
    {init : Option Stmt} {cond : Option Expr} {post : Option Stmt} {loopSS : List Stmt}
    {index : String} {start stop : Expr} {reads : List String} {a b : Int}
    (head : Eval.countedHead init cond post = some (index, start, stop, reads))
    (safe : Eval.countedBodySafe (index :: reads) (.block bsp loopSS) = true)
    (hlen : Eval.lenBuiltin p reads = true)
    (hlo : Eval.eval p fuel s start = some (.ok (.int a)))
    (hhi : Eval.eval p fuel s stop = some (.ok (.int b))) :
    Eval.execStmt p fuel s (.forStmt sp init cond post (.block bsp loopSS)) =
      sourceLoop p fuel index loopSS s ((upTo a b).map .int) := by
  have head' := head
  clear head
  unfold Eval.countedHead at head'
  split at head'
  · simp only [bind, pure] at head'
    split at head'
    · simp at head'
    · rename_i sp1 sp2 index' start' sp3 sp4 test stop' sp5 sp6 step hne
      simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or, Decidable.not_not] at hne
      obtain ⟨rfl, rfl⟩ := hne
      cases hs : Eval.boundReads start' with
      | none => simp [hs] at head'
      | some r0 =>
        cases hr : Eval.boundReads stop' with
        | none => simp [hs, hr] at head'
        | some r =>
          by_cases hc : r.contains index' = true
          · simp [hs, hr] at head'
            exact absurd (by simpa using hc) head'.1
          · simp only [hs, hr, hc, Option.bind_some, Bool.false_eq_true, ↓reduceIte,
              Option.some.injEq, Prod.mk.injEq] at head'
            obtain ⟨rfl, rfl, rfl, rfl⟩ := head'
            rw [Eval.execStmt]
            simp only [Eval.countedHead, hs, hr, hc, bind, Option.bind, safe, bne_self_eq_false,
              Bool.or_self, Bool.false_eq_true, ↓reduceIte, Bool.not_true, hlen, hlo, hhi,
              Eval.withValue, pure, sourceLoop]
            first
              | rfl
              | (congr 1; funext o; rcases o with _ | ⟨_ | _⟩ | _ | _ <;> rfl)
  · simp at head'

/-- The end of the statements, where the tail allows it. -/
theorem nil_sim {env : Pure.Env} {tail : Tail} {body : IR.Body}
    (hb : ∀ ρ, IR.Body.exec fs fuel ρ body = some (.normal ρ)) (ht : tail.Allows false .next) :
    StmtSim p fs fuel env tail [] body := by
  intro ρs ρo ha hs
  refine ⟨fun v hv => (by rw [hb] at hv; cases hv), fun b ρo' hv => ?_,
    fun y hv => (by rw [hb] at hv; cases hv)⟩
  rw [hb] at hv
  cases b <;> simp [irEnd] at hv
  subst hv
  exact ⟨.next, [], ρs, ht, exec_nil p fuel ρs, fun n _ => ha n, by simp, Frame.refl _ ρs⟩

/-- `break` or `continue`, where the tail allows it. -/
theorem jump_sim {env : Pure.Env} {tail : Tail} {body : IR.Body} {st : Stmt} {k : Jump} {b : Bool}
    (hst : ∀ ρ, Eval.execStmt p fuel ρ st = some (k.out ρ))
    (hb : ∀ ρ, IR.Body.exec fs fuel ρ body = some (irEnd b ρ)) (ht : tail.Allows b k) :
    StmtSim p fs fuel env tail [st] body := by
  intro ρs ρo ha hs
  refine ⟨fun v hv => (by rw [hb] at hv; cases b <;> cases hv), fun b' ρo' hv => ?_,
    fun y hv => (by rw [hb] at hv; cases b <;> cases hv)⟩
  rw [hb] at hv
  cases b <;> cases b' <;> simp [irEnd] at hv
  all_goals
    subst hv
    exact ⟨k, [], ρs, ht, exec_single_out p fuel (hst ρs), fun n _ => ha n, by simp, Frame.refl _ ρs⟩

/-- An init statement `x := e` ends with `x` bound in front, or
returns or panics. -/
theorem initName_exec {s : Stmt} {x : String} (hn : initName? s = some x) (ρ : Eval.Env) :
    ∀ o, Eval.execStmt p fuel ρ s = some o →
      (∃ w, o = .normal ((x, w) :: ρ)) ∨ (∃ v, o = .ret v) ∨ (∃ v, o = .panic v) := by
  intro o ho
  unfold initName? at hn
  split at hn
  · cases hn
    rw [Eval.execStmt.eq_def] at ho
    simp only [AssignKind.ofString?] at ho
    unfold Eval.withValue at ho
    split at ho <;> simp at ho <;> simp [← ho]
  · cases hn

/-- Statements `ss` mean what `ss'` mean when they run alike but for a
binding of `x` that `ss'` keep below what they add. -/
theorem simAt_of_orel {env : Pure.Env} {tail : Tail} {ss ss' : List Stmt} {body : IR.Body}
    {ρs ρo : Eval.Env} {x : String}
    (hs : SimAt p fs fuel env tail ss' body ρs ρo)
    (hr : Unused.ORel x ρs.length (Eval.exec p fuel ρs ss) (Eval.exec p fuel ρs ss'))
    (hc : ∀ k, k ∈ changesList ss' → k ∈ changesList ss) :
    SimAt p fs fuel env tail ss body ρs ρo := by
  refine ⟨fun v hv => ?_, fun b ρo' hv => ?_, fun y hv => ?_⟩
  · rw [hs.1 v hv] at hr
    cases ho : Eval.exec p fuel ρs ss with
    | none => rw [ho] at hr; exact hr.elim
    | some o =>
      rw [ho] at hr
      cases o <;> simp only [Unused.ORel] at hr
      rw [hr]
  · obtain ⟨k, new, mod, hk, hex, hag, hnew, hfr⟩ := hs.2.1 b ρo' hv
    rw [hex] at hr
    have hlen := hfr.length
    have key : ∀ a, Unused.Ins x ρs.length a (new ++ mod) →
        ∃ pre, a = pre ++ mod ∧ ∀ q ∈ pre, q ∈ new := by
      rintro a ⟨pre, suf, w, rfl, hb, hl⟩
      rw [show pre ++ (x, w) :: suf = (pre ++ [(x, w)]) ++ suf by simp] at hb
      obtain ⟨h1, h2⟩ := List.append_inj' hb (by rw [hl, hlen])
      subst h1 h2
      exact ⟨pre, rfl, fun q hq => by simp [hq]⟩
    cases ho : Eval.exec p fuel ρs ss with
    | none => rw [ho] at hr; cases k <;> exact hr.elim
    | some o =>
      rw [ho] at hr
      cases k <;> cases o <;> simp only [Jump.out, Unused.ORel] at hr
      all_goals
        obtain ⟨pre, rfl, hpre⟩ := key _ hr
        exact ⟨_, pre, mod, hk, rfl, hag, fun q hq => hnew q (hpre q hq), hfr.mono hc⟩
  · rw [hs.2.2 y hv] at hr
    cases ho : Eval.exec p fuel ρs ss with
    | none => rw [ho] at hr; exact hr.elim
    | some o =>
      rw [ho] at hr
      cases o <;> simp only [Unused.ORel] at hr
      rw [hr]

/-- `stmts_sound` and its case for `if`, by induction on the translator's
fuel. -/
theorem stmts_sound_aux {ctx : Ctx} (hp : ctx.program = p) (hc : CallsAgree p fs fuel)
    (hl : LoopLaw p fs fuel) :
    ∀ n : Nat,
      (∀ env tail ss body, translateStmts ctx env tail n ss = .ok body →
        StmtSim p fs fuel env tail ss body) ∧
      (∀ env tail sp c t els rest body, translateIf ctx env tail n sp c t els rest = .ok body →
        StmtSim p fs fuel env tail (.ifStmt sp none c t els :: rest) body)
  | 0 => ⟨fun env tail ss body h => by simp [translateStmts] at h,
      fun env tail sp c t els rest body h => by simp [translateIf] at h⟩
  | n + 1 => by
    obtain ⟨ihs, ihi⟩ := stmts_sound_aux hp hc hl n
    refine ⟨fun env tail ss body h => ?_, fun env tail sp c t els rest body h => ?_⟩
    · cases ss with
      | nil =>
        cases tail with
        | ret r m => simp [translateStmts] at h
        | state names =>
          simp only [translateStmts, pure_ok] at h
          subst h
          exact nil_sim p fs fuel (fun ρ => by simp [IR.Body.exec]) rfl
        | loop names c =>
          cases c
          · simp [translateStmts] at h
          · simp only [translateStmts, pure_ok] at h
            subst h
            exact nil_sim p fs fuel (fun ρ => by simp [IR.Body.exec]) (.inl ⟨rfl, rfl⟩)
        | switch names c =>
          cases c
          · simp [translateStmts] at h
          · simp only [translateStmts, pure_ok] at h
            subst h
            exact nil_sim p fs fuel (fun ρ => by simp [IR.Body.exec]) (.inl ⟨rfl, rfl⟩)
      | cons st rest =>
        rw [translateStmts.eq_def] at h
        simp only at h
        split at h
        -- A call of a function that can panic, bound with `>>=`.
        · next form sp f args sig hbind =>
          obtain ⟨e, hcall, hshape⟩ := bindCall_some hbind
          rw [bind_ok] at h
          obtain ⟨codes, hargs, h⟩ := h
          have hz : ∀ (st : Stmt), (∀ ρs x, Eval.eval p fuel ρs e = some (.error x) →
              Eval.execStmt p fuel ρs st = some (.panic x)) →
              ∀ ρs ρo v, Agree ρs ρo → Scoped env ρs →
                IR.Expr.eval fs fuel ρo (.ext .args (codes.map (·.1))) = some v →
                ∃ ds, IR.Expr.evalList fs fuel ρo (divisors (.ext .args (codes.map (·.1)))) =
                  some ds ∧ (∀ x, firstFault ds = some x → Eval.execStmt p fuel ρs st =
                    some (.panic x)) := by
            intro st hst ρs ρo v ha hs hv
            obtain ⟨ds, hds, hzero⟩ := call_zero p fs fuel hp hc hcall (translateTopArgs_ok hargs) ha hs hv
            exact ⟨ds, hds, fun x hm => hst ρs x (hzero x hm)⟩
          cases hshape with
          | ret =>
            cases tail with
            | state names => tm_simp at h
            | loop names c => tm_simp at h
            | switch names c => tm_simp at h
            | ret result monadic =>
              cases rest with
              | cons _ _ => split at h <;> simp [reject, throw, throwThe, MonadExceptOf.throw, pure, Except.pure] at h
              | nil =>
                tm_simp at h
                obtain ⟨-, -, rfl⟩ := h
                refine guarded_sim p fs fuel
                  (hz _ fun ρs _ he => by rw [Eval.execStmt, he]; rfl) (fun ρs ρo ha hs hn => ?_)
                have hval : ∀ w o, IR.Body.exec fs fuel ((resultName, w) :: ρo)
                    (.value (if monadic then IR.Expr.pure (.var resultName) else .var resultName)) =
                      some o → o = .ret w := by
                  intro w o hv
                  obtain ⟨u, hu, rfl⟩ := out_value fs fuel hv
                  cases monadic <;> simp [out_pure, IR.Expr.eval] at hu <;> rw [hu]
                refine ⟨fun v hv => ?_, fun b ρo' hv => ?_, fun y hv => ?_⟩
                · rcases call_bind p fs fuel hp hc hcall (translateTopArgs_ok hargs) hn hv with ⟨w, he, hb⟩ | ⟨y, hy, -⟩
                  · cases hval w _ hb
                    rw [exec_single, Eval.execStmt, he ρs ha hs]; rfl
                  · cases hy
                · rcases call_bind p fs fuel hp hc hcall (translateTopArgs_ok hargs) hn hv with ⟨w, -, hb⟩ | ⟨y, hy, -⟩
                  · cases b <;> cases hval w _ hb
                  · cases b <;> cases hy
                · rcases call_bind p fs fuel hp hc hcall (translateTopArgs_ok hargs) hn hv with ⟨w, -, hb⟩ | ⟨y', hy, he⟩
                  · cases hval w _ hb
                  · cases hy
                    rw [exec_single, Eval.execStmt, he ρs ha hs]; rfl
          | define =>
            tm_simp at h
            obtain ⟨-, env', hdecl, rb, hrb, rfl⟩ := h
            obtain ⟨hfresh, rfl⟩ := declare_ok hdecl
            refine guarded_sim p fs fuel
              (hz _ fun ρs _ he => by rw [Eval.execStmt]; simp [AssignKind.ofString?, he])
              (push_sim p fs fuel hfresh (fun ρo o hn hv => ?_) (ihs _ tail rest rb hrb))
            rcases call_bind p fs fuel hp hc hcall (translateTopArgs_ok hargs) hn hv with ⟨w, he, hb⟩ | ⟨y, hy, he⟩
            · exact .inl ⟨w, fun ρs ha hs => by
                rw [Eval.execStmt]; simp [AssignKind.ofString?, he ρs ha hs], hb⟩
            · exact .inr ⟨y, hy, fun ρs ha hs => by
                rw [Eval.execStmt]; simp [AssignKind.ofString?, he ρs ha hs]⟩
          | @assign _ _ _ x =>
            cases hl : env.lookup x with
            | none => simp only [hl] at h; tm_simp at h
            | some l =>
              simp only [hl] at h
              tm_simp at h
              obtain ⟨-, -, rb, hrb, rfl⟩ := h
              have hold : ∀ ρs, Scoped env ρs → ∃ old, ρs.lookup x = some old := fun ρs hs =>
                Option.isSome_iff_exists.mp (by rw [hs x]; exact env_has_of_lookup hl)
              refine guarded_sim p fs fuel
                (hz _ fun ρs _ he => by rw [Eval.execStmt]; simp [AssignKind.ofString?, he])
                (set_sim p fs fuel (env_has_of_lookup hl) (by simp [stmtChanges])
                  (fun ρo o hn hv => ?_) (ihs _ tail rest rb hrb))
              rcases call_bind p fs fuel hp hc hcall (translateTopArgs_ok hargs) hn hv with ⟨w, he, hb⟩ | ⟨y, hy, he⟩
              · refine .inl ⟨w, fun ρs ha hs => ?_, hb⟩
                obtain ⟨old, hold⟩ := hold ρs hs
                rw [Eval.execStmt]; simp [AssignKind.ofString?, he ρs ha hs, hold]
              · exact .inr ⟨y, hy, fun ρs ha hs => by
                  rw [Eval.execStmt]; simp [AssignKind.ofString?, he ρs ha hs]⟩
          | @var _ _ _ _ x te =>
            cases ht : resolveType ctx te with
            | none => simp only [ht] at h; tm_simp at h
            | some ty =>
              simp only [ht] at h
              tm_simp at h
              obtain ⟨-, -, env', hdecl, rb, hrb, rfl⟩ := h
              obtain ⟨hfresh, rfl⟩ := declare_ok hdecl
              refine guarded_sim p fs fuel
                (hz _ fun ρs _ he => by rw [Eval.execStmt]; simp [he])
                (push_sim p fs fuel hfresh (fun ρo o hn hv => ?_) (ihs _ tail rest rb hrb))
              rcases call_bind p fs fuel hp hc hcall (translateTopArgs_ok hargs) hn hv with ⟨w, he, hb⟩ | ⟨y, hy, he⟩
              · exact .inl ⟨w, fun ρs ha hs => by rw [Eval.execStmt]; simp [he ρs ha hs], hb⟩
              · exact .inr ⟨y, hy, fun ρs ha hs => by rw [Eval.execStmt]; simp [he ρs ha hs]⟩
          | @tuple _ _ op l₁ l₂ ls names hn =>
            -- The source panics when the call does.
            have hpanic : ∀ kind, AssignKind.ofString? op = some kind → ∀ ρs y,
                Eval.eval p fuel ρs e = some (.error y) →
                Eval.execStmt p fuel ρs (.assign sp op (l₁ :: l₂ :: ls) [e]) = some (.panic y) := by
              intro kind hk ρs y he
              rw [Eval.execStmt]; simp [hn, hk, Eval.assignValues, he]
            -- The output binds the call's tuple to `x`, then each name.
            have hlet : ∀ x ρo w rb o,
                IR.Body.exec fs fuel ((x, w) :: ρo) (.letTuple names (.var x) rb) = some o →
                ∃ vs, Eval.untuple names.length w = some vs ∧
                  IR.Body.exec fs fuel (Eval.pushAll (Eval.bindings names vs) ((x, w) :: ρo)) rb = some o := by
              intro x ρo w rb o hb
              simp only [IR.Body.exec, IR.Expr.eval, lookup_cons_eq] at hb
              cases hu : Eval.untuple names.length w with
              | none => simp [hu] at hb
              | some vs => exact ⟨vs, rfl, by simpa [hu] using hb⟩
            tm_simp at h
            obtain ⟨-, hlen, h⟩ := h
            cases hx : names.find? (· != "_") with
            | none => simp only [hx] at h; exact absurd h reject_ne_ok
            | some x =>
              simp only [hx] at h
              have hxm : x ∈ names := List.mem_of_find?_eq_some hx
              have hxb : (x != "_") = true := by have := List.find?_some hx; exact this
              have hxin : ∀ vs : List Val, vs.length = names.length →
                  x ∈ ((Eval.bindings names vs).reverse).map (·.1) := by
                intro vs hvl
                rw [List.map_reverse, List.mem_reverse, bindings_fst hvl]
                exact List.mem_filter.mpr ⟨hxm, hxb⟩
              cases hk : AssignKind.ofString? op with
              | none => simp only [hk] at h; exact absurd h reject_ne_ok
              | some kind =>
                cases kind with
                | compound o => simp only [hk] at h; exact absurd h reject_ne_ok
                | define =>
                  simp only [hk] at h
                  tm_simp at h
                  obtain ⟨env', hdecl, rb, hrb, rfl⟩ := h
                  obtain ⟨lsd, rfl, hnames, hfresh⟩ := declareAll_ok hdecl
                  have hfst : (names.zip sig.result.parts).map (·.1) = names := List.map_fst_zip (by omega)
                  rw [hfst] at hnames
                  refine guarded_sim p fs fuel (hz _ (hpanic _ hk))
                    (pushes_sim p fs fuel hfresh (fun ρo o hnf hv => ?_) (ihs _ tail rest rb hrb))
                  rcases call_bind p fs fuel hp hc hcall (translateTopArgs_ok hargs) hnf hv with ⟨w, he, hb⟩ | ⟨y, hy, he⟩
                  · obtain ⟨vs, hu, hb⟩ := hlet x ρo w rb o hb
                    have hvl := untuple_length hu
                    refine .inl ⟨(Eval.bindings names vs).reverse, fun k => ?_, fun ρs ha hs => ?_, _,
                      fun m => ?_, hb⟩
                    · have e1 : ∀ l : List (String × Val), l.any (·.1 == k) = (l.map (·.1)).any (· == k) := by
                        intro l; simp [List.any_map, Function.comp_def]
                      have e2 : ∀ l : Pure.Env, l.any (·.name == k) = (l.map (·.name)).any (· == k) := by
                        intro l; simp [List.any_map, Function.comp_def]
                      rw [List.any_reverse, e1, e2, bindings_fst hvl, hnames]
                    · have hnone : names.any (fun z => z != "_" && (ρs.lookup z).isSome) = false := by
                        refine List.any_eq_false.mpr fun z hz hb' => ?_
                        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hb'
                        have hm : z ∈ lsd.map (·.name) := by
                          rw [hnames]; exact List.mem_filter.mpr ⟨hz, by simpa using hb'.1⟩
                        obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hm
                        have := hfresh l hl
                        rw [← hs] at this
                        rw [this] at hb'
                        exact absurd hb'.2 (by simp)
                      rw [Eval.execStmt]
                      simp [hn, hk, Eval.assignValues, he ρs ha hs, hu, hnone, pushAll_eq]
                    · rw [pushAll_eq]; exact lookup_shadow _ _ (hxin vs hvl) m
                  · exact .inr ⟨y, hy, fun ρs ha hs => hpanic _ hk ρs y (he ρs ha hs)⟩
                | assign =>
                  simp only [hk] at h
                  tm_simp at h
                  obtain ⟨-, hfit, rb, hrb, rfl⟩ := h
                  refine guarded_sim p fs fuel (hz _ (hpanic _ hk))
                    (sets_sim p fs fuel (fun ρo o hnf hv => ?_) (ihs _ tail rest rb hrb))
                  rcases call_bind p fs fuel hp hc hcall (translateTopArgs_ok hargs) hnf hv with ⟨w, he, hb⟩ | ⟨y, hy, he⟩
                  · obtain ⟨vs, hu, hb⟩ := hlet x ρo w rb o hb
                    have hvl := untuple_length hu
                    refine .inl ⟨Eval.bindings names vs, fun b hb' => ?_, fun ρs ha hs => ?_, _,
                      fun m => ?_, hb⟩
                    · exact lhsNames_changes hn _ (mem_bindings hb').1
                    · obtain ⟨ρs', hset⟩ := setAll_some (ρs := ρs) (bs := Eval.bindings names vs)
                        fun b hb' => by
                          obtain ⟨hm, hne⟩ := mem_bindings hb'
                          rw [hs]
                          exact assignsFit_has hfit (by omega) _ hm hne
                      refine ⟨ρs', hset, ?_⟩
                      rw [Eval.execStmt]
                      simp [hn, hk, Eval.assignValues, he ρs ha hs, hu, hset]
                    · rw [pushAll_eq]; exact lookup_shadow _ _ (hxin vs hvl) m
                  · exact .inr ⟨y, hy, fun ρs ha hs => hpanic _ hk ρs y (he ρs ha hs)⟩
        · next hbind =>
          split at h
          -- `return e`
          · next sp e =>
            cases tail with
            | state names => simp [reject, throw, throwThe, MonadExceptOf.throw] at h
            | loop names c => simp [reject, throw, throwThe, MonadExceptOf.throw] at h
            | switch names c => simp [reject, throw, throwThe, MonadExceptOf.throw] at h
            | ret result monadic =>
              cases rest with
              | cons _ _ => simp [reject, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
              | nil =>
                tm_simp at h
                obtain ⟨⟨ce, te⟩, hce, -, rfl⟩ := h
                refine guarded_sim p fs fuel (fun ρs ρo v ha hs hv => ?_) (fun ρs ρo ha hs hn => ?_)
                · obtain ⟨ds, hds, hz⟩ := expr_zero p fs fuel hp hc (translateStmtExpr_ok hce) ha hs hv
                  exact ⟨ds, hds, fun x hm => by rw [Eval.execStmt, hz x hm]; rfl⟩
                have hval : ∀ o, IR.Body.exec fs fuel ρo
                    (.value (if monadic then IR.Expr.pure ce else ce)) = some o →
                    ∃ w, IR.Expr.eval fs fuel ρo ce = some w ∧ o = .ret w := by
                  intro o hv
                  obtain ⟨w, hw, hwv⟩ := out_value fs fuel hv
                  refine ⟨w, ?_, hwv⟩
                  cases monadic
                  · simpa using hw
                  · simpa [out_pure] using hw
                refine ⟨fun v hv => ?_, fun b ρo' hv => ?_, fun y hv => ?_⟩
                · obtain ⟨w, hw, hwv⟩ := hval _ hv
                  cases hwv
                  have he := expr_ok p fs fuel hp hc (translateStmtExpr_ok hce) ha hs hw hn
                  rw [exec_single, Eval.execStmt, he]; rfl
                · obtain ⟨w, -, hwv⟩ := hval _ hv
                  cases b <;> cases hwv
                · obtain ⟨w, -, hwv⟩ := hval _ hv
                  cases hwv
          -- `return a, b`
          · next sp e₁ e₂ es =>
            cases tail with
            | state names => simp [reject, throw, throwThe, MonadExceptOf.throw] at h
            | loop names c => simp [reject, throw, throwThe, MonadExceptOf.throw] at h
            | switch names c => simp [reject, throw, throwThe, MonadExceptOf.throw] at h
            | ret result monadic =>
              cases rest with
              | cons _ _ => simp [reject, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
              | nil =>
                tm_simp at h
                obtain ⟨codes, hcodes, -, -, rfl⟩ := h
                replace hcodes := translateTopArgs_ok hcodes
                have key : ∀ ρs ρo v, Agree ρs ρo → Scoped env ρs →
                    IR.Expr.eval fs fuel ρo (.tuple (codes.map (·.1))) = some v →
                    ∃ ds ws, IR.Expr.evalList fs fuel ρo (divisors (.tuple (codes.map (·.1)))) = some ds ∧
                      v = Eval.tupleVal ws ∧
                      Eval.evalList p fuel ρs (e₁ :: e₂ :: es) = some (outcome ds ws) := by
                  intro ρs ρo v ha hs hv
                  simp only [IR.Expr.eval] at hv
                  cases hws : IR.Expr.evalList fs fuel ρo (codes.map (·.1)) with
                  | none => simp [hws] at hv
                  | some ws =>
                    simp only [hws, Option.bind_eq_bind, Option.bind_some] at hv
                    change some _ = some v at hv
                    cases hv
                    obtain ⟨ds, hds, -, he⟩ :=
                      (expr_sound_aux fs fuel p hp hc exprFuel).2 env _ codes hcodes ρs ρo ws ha hs hws
                    exact ⟨ds, ws, by simpa [divisors] using hds, rfl, he⟩
                refine guarded_sim p fs fuel (fun ρs ρo v ha hs hv => ?_) (fun ρs ρo ha hs hn => ?_)
                · obtain ⟨ds, ws, hds, -, he⟩ := key ρs ρo v ha hs hv
                  exact ⟨ds, hds, fun x hm => by rw [Eval.execStmt, he, outcome_fault hm]; rfl⟩
                have hval : ∀ o, IR.Body.exec fs fuel ρo
                    (.value (if monadic then IR.Expr.pure (.tuple (codes.map (·.1)))
                      else .tuple (codes.map (·.1)))) = some o →
                    ∃ w, IR.Expr.eval fs fuel ρo (.tuple (codes.map (·.1))) = some w ∧ o = .ret w := by
                  intro o hv
                  obtain ⟨w, hw, hwv⟩ := out_value fs fuel hv
                  refine ⟨w, ?_, hwv⟩
                  cases monadic
                  · simpa using hw
                  · simpa [out_pure] using hw
                refine ⟨fun v hv => ?_, fun b ρo' hv => ?_, fun y hv => ?_⟩
                · obtain ⟨w, hw, hwv⟩ := hval _ hv
                  cases hwv
                  obtain ⟨ds, ws, hds, rfl, he⟩ := key ρs ρo _ ha hs hw
                  rw [exec_single, Eval.execStmt, he, outcome_ok (hn ds hds)]; rfl
                · obtain ⟨w, -, hwv⟩ := hval _ hv
                  cases b <;> cases hwv
                · obtain ⟨w, -, hwv⟩ := hval _ hv
                  cases hwv
          -- `a, b := …` and `a, b = …`
          · next sp op l₁ l₂ ls rhs =>
            cases hn : Eval.lhsNames (l₁ :: l₂ :: ls) with
            | none => simp [hn, reject, throw, throwThe, MonadExceptOf.throw] at h
            | some names =>
              simp only [hn] at h
              tm_simp at h
              obtain ⟨⟨c, ts⟩, hvals, hlen, h⟩ := h
              simp only at hlen h
              have h2 : 2 ≤ ts.length := by
                have := lhsNames_length hn
                simp only [List.length_cons] at this
                omega
              have hfst : (names.zip ts).map (·.1) = names := List.map_fst_zip (by omega)
              -- What the output does once no check fails.
              have hout : ∀ ρo o rb, NoFault fs fuel c ρo →
                  IR.Body.exec fs fuel ρo (.letTuple names c rb) = some o → ∃ vs,
                    vs.length = names.length ∧
                    (∀ ρs, Agree ρs ρo → Scoped env ρs →
                      Eval.assignValues p fuel ρs names.length rhs = some (.ok vs)) ∧
                    IR.Body.exec fs fuel (Eval.pushAll (Eval.bindings names vs) ρo) rb = some o := by
                intro ρo o rb hnf hv
                simp only [IR.Body.exec] at hv
                cases hce : IR.Expr.eval fs fuel ρo c with
                | none => simp [hce] at hv
                | some v =>
                  cases hu : Eval.untuple names.length v with
                  | none => simp [hce, hu] at hv
                  | some vs =>
                    simp only [hce, hu, Option.bind_eq_bind, Option.bind_some] at hv
                    refine ⟨vs, untuple_length hu, fun ρs ha hs => ?_, hv⟩
                    obtain ⟨ds, hds, -, hok⟩ := values_sound p fs fuel hp hc hvals ha hs hce
                    rw [hlen] at hok
                    rw [hok (hnf ds hds) (by omega), hu]; rfl
              have hz : ∀ ρs ρo v, Agree ρs ρo → Scoped env ρs → IR.Expr.eval fs fuel ρo c = some v →
                  ∃ ds, IR.Expr.evalList fs fuel ρo (divisors c) = some ds ∧
                    (∀ x, firstFault ds = some x →
                      Eval.execStmt p fuel ρs (.assign sp op (l₁ :: l₂ :: ls) rhs) = some (.panic x)) := by
                intro ρs ρo v ha hs hv
                obtain ⟨ds, hds, hbad, -⟩ := values_sound p fs fuel hp hc hvals ha hs hv
                refine ⟨ds, hds, fun x hm => ?_⟩
                have hres := hbad x hm
                rw [hlen] at hres
                cases hk : AssignKind.ofString? op with
                | none => simp [hk, reject, throw, throwThe, MonadExceptOf.throw] at h
                | some kind => rw [Eval.execStmt]; simp [hn, hk, hres]
              cases hk : AssignKind.ofString? op with
              | none => simp only [hk] at h; exact absurd h reject_ne_ok
              | some kind =>
                cases kind with
                | compound o => simp only [hk] at h; exact absurd h reject_ne_ok
                | define =>
                  simp only [hk] at h
                  tm_simp at h
                  obtain ⟨-, env', hdecl, rb, hrb, rfl⟩ := h
                  obtain ⟨lsd, rfl, hnames, hfresh⟩ := declareAll_ok hdecl
                  rw [hfst] at hnames
                  refine guarded_sim p fs fuel hz
                    (pushes_sim p fs fuel hfresh (fun ρo o hnf hv => ?_) (ihs _ tail rest rb hrb))
                  obtain ⟨vs, hvl, hvals', hb⟩ := hout ρo o rb hnf hv
                  refine .inl ⟨(Eval.bindings names vs).reverse, fun k => ?_, fun ρs ha hs => ?_, ?_⟩
                  · have e1 : ∀ l : List (String × Val), l.any (·.1 == k) = (l.map (·.1)).any (· == k) := by
                      intro l; simp [List.any_map, Function.comp_def]
                    have e2 : ∀ l : Pure.Env, l.any (·.name == k) = (l.map (·.name)).any (· == k) := by
                      intro l; simp [List.any_map, Function.comp_def]
                    rw [List.any_reverse, e1, e2, bindings_fst hvl, hnames]
                  · have hnone : names.any (fun x => x != "_" && (ρs.lookup x).isSome) = false := by
                      refine List.any_eq_false.mpr fun x hx hb' => ?_
                      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hb'
                      have hm : x ∈ lsd.map (·.name) := by
                        rw [hnames]; exact List.mem_filter.mpr ⟨hx, by simpa using hb'.1⟩
                      obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hm
                      have := hfresh l hl
                      rw [← hs] at this
                      rw [this] at hb'
                      exact absurd hb'.2 (by simp)
                    rw [Eval.execStmt]
                    simp [hn, hk, hvals' ρs ha hs, hnone, pushAll_eq]
                  · exact ⟨_, fun n => by rw [pushAll_eq], hb⟩
                | assign =>
                  simp only [hk] at h
                  split at h
                  · split at h
                    · next _ hfit =>
                      tm_simp at h
                      obtain ⟨rb, hrb, rfl⟩ := h
                      refine guarded_sim p fs fuel hz
                        (sets_sim p fs fuel (fun ρo o hnf hv => ?_) (ihs _ tail rest rb hrb))
                      obtain ⟨vs, hvl, hvals', hb⟩ := hout ρo o rb hnf hv
                      refine .inl ⟨Eval.bindings names vs, fun b hb' => ?_, fun ρs ha hs => ?_, ?_⟩
                      · exact lhsNames_changes hn _ (mem_bindings hb').1
                      · obtain ⟨ρs', hset⟩ := setAll_some (ρs := ρs) (bs := Eval.bindings names vs)
                          fun b hb' => by
                            obtain ⟨hm, hne⟩ := mem_bindings hb'
                            rw [hs]
                            exact assignsFit_has hfit (by omega) _ hm hne
                        refine ⟨ρs', hset, ?_⟩
                        rw [Eval.execStmt]
                        simp [hn, hk, hvals' ρs ha hs, hset]
                      · exact ⟨_, fun n => by rw [pushAll_eq], hb⟩
                    · tm_simp at h
                  · tm_simp at h
          -- `x := e`, `x = e` and `x op= e`
          · next sp op sp' x e =>
            cases hk : AssignKind.ofString? op with
            | none => simp [hk, reject, throw, throwThe, MonadExceptOf.throw] at h
            | some kind =>
              simp only [hk] at h
              split at h
              · tm_simp at h
              simp only [pure_bind, bind_ok] at h
              obtain ⟨⟨ce, te⟩, hce, h⟩ := h
              cases kind with
              | define =>
                simp only [bind_ok, pure_ok] at h
                obtain ⟨env', hdecl, rb, hrb, rfl⟩ := h
                obtain ⟨hfresh, rfl⟩ := declare_ok hdecl
                refine guarded_sim p fs fuel (fun ρs ρo v ha hs hv => ?_)
                  (push_sim p fs fuel hfresh (fun ρo o hn hv => ?_) (ihs _ tail rest rb hrb))
                · obtain ⟨ds, hds, hz⟩ := expr_zero p fs fuel hp hc (translateStmtExpr_ok hce) ha hs hv
                  exact ⟨ds, hds, fun x hm => by rw [Eval.execStmt]; simp [hk, hz x hm]⟩
                obtain ⟨w, hw, hb⟩ := out_let fs fuel hv
                refine .inl ⟨w, fun ρs ha hs => ?_, hb⟩
                have he := expr_ok p fs fuel hp hc (translateStmtExpr_ok hce) ha hs hw hn
                rw [Eval.execStmt]; simp [hk, he]
              | assign =>
                cases hl : env.lookup x with
                | none => simp [hl, reject, throw, throwThe, MonadExceptOf.throw] at h
                | some l =>
                  simp only [hl] at h
                  tm_simp at h
                  obtain ⟨-, rb, hrb, rfl⟩ := h
                  refine guarded_sim p fs fuel (fun ρs ρo v ha hs hv => ?_)
                    (set_sim p fs fuel (env_has_of_lookup hl) (by simp [stmtChanges])
                      (fun ρo o hn hv => ?_) (ihs _ tail rest rb hrb))
                  · obtain ⟨ds, hds, hz⟩ := expr_zero p fs fuel hp hc (translateStmtExpr_ok hce) ha hs hv
                    exact ⟨ds, hds, fun x hm => by rw [Eval.execStmt]; simp [hk, hz x hm]⟩
                  obtain ⟨w, hw, hb⟩ := out_let fs fuel hv
                  refine .inl ⟨w, fun ρs ha hs => ?_, hb⟩
                  have he := expr_ok p fs fuel hp hc (translateStmtExpr_ok hce) ha hs hw hn
                  have hsome : (ρs.lookup x).isSome := by rw [hs x]; exact env_has_of_lookup hl
                  obtain ⟨old, hold⟩ := Option.isSome_iff_exists.mp hsome
                  rw [Eval.execStmt]; simp [hk, he, hold]
              | compound o =>
                cases hl : env.lookup x with
                | none => simp [hl, reject, throw, throwThe, MonadExceptOf.throw] at h
                | some l =>
                  simp only [hl] at h
                  tm_simp at h
                  obtain ⟨⟨cb, tb⟩, hbin, -, rb, hrb, rfl⟩ := h
                  obtain ⟨hl', hr'⟩ := compound_strict hk
                  -- The source's `x op= e` gives what the code `cb` gives, or
                  -- the panic.
                  have key : ∀ ρs ρo w, Agree ρs ρo → Scoped env ρs →
                      IR.Expr.eval fs fuel ρo cb = some w → ∃ ds old,
                        IR.Expr.evalList fs fuel ρo (divisors cb) = some ds ∧ ρs.lookup x = some old ∧
                        ((Eval.eval p fuel ρs e).andThen fun v => Eval.operate o old v) =
                          some (outcome ds w) := by
                    intro ρs ρo w ha hs hw
                    obtain ⟨va, vb, hva, hvb, hout⟩ := translateBinary_out hbin hw
                    simp only [IR.Expr.eval] at hva
                    obtain ⟨db, hdb, hib, he⟩ := expr_sound fs fuel p hp hc (translateStmtExpr_ok hce) ha hs hvb
                    obtain ⟨ds, hds, -, hres⟩ :=
                      hout [] db (by simp [divisors, IR.Expr.evalList]) checkVals_nil hdb hib
                    refine ⟨ds, va, hds, by rw [ha x]; exact hva, ?_⟩
                    rw [binaryRes_strict hl' hr', outcome_nil, tolean.Core.Res.andThen_ok, ← he] at hres
                    exact hres
                  refine guarded_sim p fs fuel (fun ρs ρo v ha hs hv => ?_)
                    (set_sim p fs fuel (env_has_of_lookup hl) (by simp [stmtChanges])
                      (fun ρo o' hn hv => ?_) (ihs _ tail rest rb hrb))
                  · obtain ⟨ds, old, hds, hold, hres⟩ := key ρs ρo v ha hs hv
                    refine ⟨ds, hds, fun x hm => ?_⟩
                    rw [outcome_fault hm] at hres
                    rw [Eval.execStmt]; simp [hk, hold, hres]
                  obtain ⟨w, hw, hb⟩ := out_let fs fuel hv
                  refine .inl ⟨w, fun ρs ha hs => ?_, hb⟩
                  obtain ⟨ds, old, hds, hold, hres⟩ := key ρs ρo w ha hs hw
                  rw [outcome_ok (hn ds hds)] at hres
                  rw [Eval.execStmt]; simp [hk, hold, hres]
          -- `x.f = e`
          · next sp sp1 sp2 x f e =>
            cases hl : env.lookup x with
            | none => simp [hl, reject, throw, throwThe, MonadExceptOf.throw] at h
            | some l =>
              simp only [hl] at h
              cases hlt : l.type with
              | strct name =>
                simp only [hlt] at h
                cases hst : structTys ctx name with
                | none => simp [hst, reject, throw, throwThe, MonadExceptOf.throw] at h
                | some tys =>
                  simp only [hst] at h
                  cases hft : tys.lookup f with
                  | none => simp [hft, reject, throw, throwThe, MonadExceptOf.throw] at h
                  | some ft =>
                    simp only [hft] at h
                    tm_simp at h
                    obtain ⟨⟨ce, te⟩, hce, -, rb, hrb, rfl⟩ := h
                    -- The update evaluates exactly when the value does and `x`
                    -- holds a struct with the field `f`.
                    have key : ∀ ρo v, IR.Expr.eval fs fuel ρo (.structUpdate (.var x) [(f, ce)]) = some v →
                        ∃ old u, ρo.lookup x = some old ∧ IR.Expr.eval fs fuel ρo ce = some u ∧
                          Eval.setField old f u = some v := by
                      intro ρo v hv
                      simp only [IR.Expr.eval, IR.Expr.evalFields, Option.bind_eq_bind] at hv
                      cases hx : ρo.lookup x with
                      | none => simp [hx] at hv
                      | some old =>
                        cases old with
                        | strct olds =>
                          cases hu : IR.Expr.eval fs fuel ρo ce with
                          | none => simp [hx, hu] at hv
                          | some u =>
                            refine ⟨_, u, rfl, rfl, ?_⟩
                            simp only [hx, hu] at hv
                            simp only [Eval.setField]
                            simp only [Option.bind_some] at hv
                            by_cases hf : (olds.lookup f).isSome = true
                            · simp only [hf, ↓reduceIte, Option.some.injEq]
                              simp [hf] at hv
                              rw [← hv]
                              congr 1
                              refine List.map_congr_left (fun ⟨g, w⟩ _ => ?_)
                              by_cases hg : g = f
                              · subst hg; simp [List.lookup]
                              · have : (g == f) = false := by simpa using hg
                                simp [List.lookup, this]
                            · simp [hf] at hv
                        | _ => simp [hx] at hv
                    have hdiv : divisors (.structUpdate (.var x) [(f, ce)]) = divisors ce := by
                      simp [divisors, divisors.divisorsFields]
                    refine guarded_sim p fs fuel (fun ρs ρo v ha hs hv => ?_)
                      (set_sim p fs fuel (env_has_of_lookup hl) (by simp [stmtChanges])
                        (fun ρo o hn hv => ?_) (ihs _ tail rest rb hrb))
                    · obtain ⟨old, u, -, hu, -⟩ := key ρo v hv
                      obtain ⟨ds, hds, hz⟩ := expr_zero p fs fuel hp hc (translateStmtExpr_ok hce) ha hs hu
                      exact ⟨ds, by rw [hdiv]; exact hds,
                        fun y hm => by rw [Eval.execStmt]; simp [hz y hm, Eval.withValue]⟩
                    obtain ⟨w, hw, hb⟩ := out_let fs fuel hv
                    refine .inl ⟨w, fun ρs ha hs => ?_, hb⟩
                    obtain ⟨old, u, hold, hu, hset⟩ := key ρo w hw
                    have hn' : NoFault fs fuel ce ρo := by
                      intro ds hds; exact hn ds (by rw [hdiv]; exact hds)
                    have he := expr_ok p fs fuel hp hc (translateStmtExpr_ok hce) ha hs hu hn'
                    rw [Eval.execStmt]; simp [he, Eval.withValue, ha x, hold, hset]
              | _ => simp [hlt, reject, throw, throwThe, MonadExceptOf.throw] at h
          -- `x[i] = e`
          · next sp sp1 sp2 x i e =>
            cases hl : env.lookup x with
            | none => simp [hl, reject, throw, throwThe, MonadExceptOf.throw] at h
            | some l =>
              simp only [hl] at h
              cases hlt : l.type with
              | slice et =>
                simp only [hlt] at h
                split at h
                · next hfirst =>
                  rw [hp] at hfirst
                  tm_simp at h
                  obtain ⟨codes, hcodes, h⟩ := h
                  rcases codes with _ | ⟨⟨ci, ti⟩, _ | ⟨⟨ce, te⟩, _ | ⟨_, _⟩⟩⟩
                  all_goals try (simp [reject, throw, throwThe, MonadExceptOf.throw] at h; done)
                  tm_simp at h
                  obtain ⟨-, -, rb, hrb, rfl⟩ := h
                  have hargs := translateIndexFirst_ok hcodes
                  refine guarded_sim p fs fuel (fun ρs ρo v ha hs hv => ?_)
                    (set_sim p fs fuel (env_has_of_lookup hl) (by simp [stmtChanges])
                      (fun ρo o' hn hv => ?_) (ihs _ tail rest rb hrb))
                  · obtain ⟨ds, old, hds, -, hold, hres⟩ := setIndex_first_sound fs fuel p hp hc hargs ha hs hv
                    refine ⟨ds, hds, fun y hm => ?_⟩
                    rw [outcome_fault hm] at hres
                    rw [Eval.execStmt]; simp only [hold, hfirst, ↓reduceIte]
                    exact (congrArg (fun r => Eval.withValue r fun w => some (Outcome.normal (ρs.set x w))) hres).trans rfl
                  obtain ⟨w, hw, hb⟩ := out_let fs fuel hv
                  refine .inl ⟨w, fun ρs ha hs => ?_, hb⟩
                  obtain ⟨ds, old, hds, -, hold, hres⟩ := setIndex_first_sound fs fuel p hp hc hargs ha hs hw
                  rw [outcome_ok (hn ds hds)] at hres
                  rw [Eval.execStmt]; simp only [hold, hfirst, ↓reduceIte]
                  exact (congrArg (fun r => Eval.withValue r fun w => some (Outcome.normal (ρs.set x w))) hres).trans rfl
                · next hfirst =>
                  rw [hp] at hfirst
                  tm_simp at h
                  obtain ⟨codes, hcodes, h⟩ := h
                  rcases codes with _ | ⟨⟨ce, te⟩, _ | ⟨⟨ci, ti⟩, _ | ⟨_, _⟩⟩⟩
                  all_goals try (simp [reject, throw, throwThe, MonadExceptOf.throw] at h; done)
                  tm_simp at h
                  obtain ⟨-, -, -, rb, hrb, rfl⟩ := h
                  have hargs := translateTopArgs_ok hcodes
                  refine guarded_sim p fs fuel (fun ρs ρo v ha hs hv => ?_)
                    (set_sim p fs fuel (env_has_of_lookup hl) (by simp [stmtChanges])
                      (fun ρo o' hn hv => ?_) (ihs _ tail rest rb hrb))
                  · obtain ⟨ds, old, hds, -, hold, hres⟩ := setIndex_sound fs fuel p hp hc hargs ha hs hv
                    refine ⟨ds, hds, fun y hm => ?_⟩
                    rw [outcome_fault hm] at hres
                    rw [Eval.execStmt]; simp only [hold, hfirst]
                    exact (congrArg (fun r => Eval.withValue r fun w => some (Outcome.normal (ρs.set x w))) hres).trans rfl
                  obtain ⟨w, hw, hb⟩ := out_let fs fuel hv
                  refine .inl ⟨w, fun ρs ha hs => ?_, hb⟩
                  obtain ⟨ds, old, hds, -, hold, hres⟩ := setIndex_sound fs fuel p hp hc hargs ha hs hw
                  rw [outcome_ok (hn ds hds)] at hres
                  rw [Eval.execStmt]; simp only [hold, hfirst]
                  exact (congrArg (fun r => Eval.withValue r fun w => some (Outcome.normal (ρs.set x w))) hres).trans rfl
              | _ => simp [hlt, reject, throw, throwThe, MonadExceptOf.throw] at h
          -- `x++` and `x--`
          · next sp op sp' x =>
            cases ho : Eval.incDecOp? op with
            | none => simp [ho, reject, throw, throwThe, MonadExceptOf.throw] at h
            | some o =>
              cases hl : env.lookup x with
              | none => simp [ho, hl, reject, throw, throwThe, MonadExceptOf.throw] at h
              | some l =>
                simp only [ho, hl] at h
                tm_simp at h
                obtain ⟨⟨cb, tb⟩, hbin, -, rb, hrb, rfl⟩ := h
                obtain ⟨hl', hr', hq', hm'⟩ := incDec_strict ho
                intro ρs ρo ha hs
                refine set_sim (P := fun _ => True) p fs fuel (env_has_of_lookup hl)
                  (by simp [stmtChanges]) (fun ρo o' _ hv => ?_) (ihs _ tail rest rb hrb) ρs ρo ha hs
                  trivial
                obtain ⟨w, hw, hb⟩ := out_let fs fuel hv
                refine .inl ⟨w, fun ρs ha hs => ?_, hb⟩
                obtain ⟨va, vb, hva, hvb, hout⟩ := translateBinary_out hbin hw
                simp only [IR.Expr.eval, Option.some.injEq] at hva hvb
                subst hvb
                obtain ⟨ds, -, -, hres⟩ := hout [] [] (by simp [divisors, IR.Expr.evalList]) checkVals_nil
                  (by simp [divisors, IR.Expr.evalList]) checkVals_nil
                rw [binaryRes_strict hl' hr', outcome_nil, outcome_nil, tolean.Core.Res.andThen_ok,
                  tolean.Core.Res.andThen_ok, operate_binary hq' hm'] at hres
                cases hbw : Eval.binary o va (.int 1) with
                | none => rw [hbw] at hres; simp at hres
                | some u =>
                  rw [hbw] at hres
                  simp only [tolean.Core.Res.lift_some, Option.some.injEq] at hres
                  have := outcome_eq_ok hres.symm
                  subst this
                  rw [Eval.execStmt]; simp [ho, ha x, hva, hbw]
          -- `var x T = e` and `var x T`
          · next sp sp' sp'' x te values =>
            cases ht : resolveType ctx te with
            | none => simp [ht, reject, throw, throwThe, MonadExceptOf.throw] at h
            | some ty =>
              simp only [ht] at h
              match values, h with
              | [], h =>
                tm_simp at h
                obtain ⟨env', hdecl, rb, hrb, rfl⟩ := h
                obtain ⟨hfresh, rfl⟩ := declare_ok hdecl
                rw [guarded_elemZero]
                intro ρs ρo ha hs
                refine push_sim (P := fun _ => True) p fs fuel hfresh (fun ρo o _ hv => ?_)
                  (ihs _ tail rest rb hrb) ρs ρo ha hs trivial
                obtain ⟨w, hw, hb⟩ := out_let fs fuel hv
                refine .inl ⟨w, fun ρs ha hs => ?_, hb⟩
                have hz := elemZero_sound p fs fuel hp ht hw
                rw [Eval.execStmt]; simp [hz]
              | [e], h =>
                tm_simp at h
                obtain ⟨⟨c', t'⟩, hc', -, env', hdecl, rb, hrb, rfl⟩ := h
                obtain ⟨hfresh, rfl⟩ := declare_ok hdecl
                refine guarded_sim p fs fuel (fun ρs ρo v ha hs hv => ?_)
                  (push_sim p fs fuel hfresh (fun ρo o hn hv => ?_) (ihs _ tail rest rb hrb))
                · obtain ⟨ds, hds, hz⟩ := expr_zero p fs fuel hp hc (translateStmtExpr_ok hc') ha hs hv
                  exact ⟨ds, hds, fun x hm => by rw [Eval.execStmt]; simp [hz x hm]⟩
                obtain ⟨w, hw, hb⟩ := out_let fs fuel hv
                refine .inl ⟨w, fun ρs ha hs => ?_, hb⟩
                have he := expr_ok p fs fuel hp hc (translateStmtExpr_ok hc') ha hs hw hn
                rw [Eval.execStmt]; simp [he]
              | _ :: _ :: _, h => simp [reject, throw, throwThe, MonadExceptOf.throw] at h
          -- `if`
          · next sp c t els => exact ihi env tail sp c t els rest body h
          -- a counted loop
          · next sp init cond post bsp loopSS =>
            cases hw : Eval.whileForm sp init cond post bsp loopSS with
            | some d =>
              simp only [hw] at h
              have h' : translateStmts ctx env tail n (d :: rest) = .ok body := by
                revert h; cases translateStmts ctx env tail n (d :: rest) <;> simp
              exact sim_congr p fs fuel (fun ρ => execStmt_while p fuel hw ρ) (while_changes hw)
                (ihs env tail _ body h')
            | none =>
            simp only [hw] at h
            cases head : Eval.countedHead init cond post with
            | none => simp [head, reject, throw, throwThe, MonadExceptOf.throw] at h
            | some q =>
              obtain ⟨index, start, stop, reads⟩ := q
              simp only [head] at h
              tm_simp at h
              obtain ⟨safe, hlen, ⟨lo, tlo⟩, hlo, ⟨hi, thi⟩, hhi, -, hdiv, inner, declared, loopBody,
                hbody, next, hnext, rfl⟩ := h
              obtain ⟨freshIndex, rfl⟩ := declare_ok declared
              simp only [Bool.and_eq_true, List.isEmpty_iff] at hdiv
              refine fun ρs ρo ha hs => hl env tail _ _ sp _ loopSS rest index .int _
                loopBody next ρs ρo rfl freshIndex ha hs (fun values hv => ?_)
                (fun b k hk => by split at hk <;> cases b <;> simp_all [Tail.Allows])
                (ihs _ _ _ _ hbody) (ihs _ _ _ _ hnext)
              obtain ⟨a, b, ha', hb', rfl⟩ := countedItems_items fs fuel hv
              obtain ⟨da, hda, -, hea⟩ := expr_sound fs fuel p hp hc hlo ha hs ha'
              obtain ⟨db, hdb, -, heb⟩ := expr_sound fs fuel p hp hc hhi ha hs hb'
              rw [hdiv.1, evalList_nil] at hda
              rw [hdiv.2, evalList_nil] at hdb
              cases hda
              cases hdb
              exact execStmt_counted p fuel head safe (hp ▸ hlen) (by rw [hea, outcome_nil])
                (by rw [heb, outcome_nil])
          -- a range loop over a local slice
          · next sp _ _ x _ s bsp loopSS =>
            by_cases hx : (x == "_" || x == s) = true
            · simp [hx, reject, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
            simp only [hx, Bool.false_eq_true, ↓reduceIte] at h
            tm_simp at h
            simp only [Bool.not_eq_true] at hx
            obtain ⟨safe, h⟩ := h
            cases hls : env.lookup s with
            | none => simp [hls, reject, throw, throwThe, MonadExceptOf.throw] at h
            | some l =>
              cases ht : l.type with
              | slice t =>
                simp only [hls, ht] at h
                tm_simp at h
                obtain ⟨inner, declared, loopBody, hbody, next, hnext, rfl⟩ := h
                obtain ⟨freshIndex, rfl⟩ := declare_ok declared
                refine fun ρs ρo ha hs => hl env tail _ _ sp _ loopSS rest x t _ loopBody next ρs ρo rfl freshIndex ha hs
                  (fun values hv => ?_)
                  (fun b k hk => by split at hk <;> cases b <;> simp_all [Tail.Allows])
                  (ihs _ _ _ _ hbody) (ihs _ _ _ _ hnext)
                have hv' : ρo.lookup s = some (.slice values) := by
                  rw [IR.Expr.items] at hv
                  cases hq : ρo.lookup s with
                  | none => simp [hq, bind] at hv
                  | some w =>
                    cases w <;> simp [hq, bind, pure] at hv
                    rw [hv]
                have hsrc : ρs.lookup s = some (.slice values) := by rw [ha s]; exact hv'
                rw [Eval.execStmt]
                simp only [Eval.Expr.idents, List.contains_cons, List.contains_nil, Bool.or_false]
                simp only [hx, safe, Bool.not_true, Bool.or_false, Bool.false_eq_true, ↓reduceIte,
                  Eval.eval, Eval.evalIdent, hsrc, Eval.withValue, sourceLoop]
                simp only [bind, pure, Option.bind_some]
                congr 1
              | _ => simp [hls, ht, reject, throw, throwThe, MonadExceptOf.throw] at h
          -- a range loop over the indices and elements of a local slice
          · next sp isp x xsp y ssp s bsp b0 body0 hne =>
            by_cases hx : (x == "_" || y == "_" || x == s || y == s || x == y) = true
            · simp [hx, reject, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
            simp only [hx, Bool.false_eq_true, ↓reduceIte] at h
            tm_simp at h
            simp only [Bool.not_eq_true] at hx
            obtain ⟨safe, h⟩ := h
            cases hls : env.lookup s with
            | none => simp [hls, reject, throw, throwThe, MonadExceptOf.throw] at h
            | some l =>
              cases ht : l.type with
              | slice t =>
                simp only [hls, ht] at h
                tm_simp at h
                obtain ⟨inner, declared, loopBody, hbody, next, hnext, rfl⟩ := h
                obtain ⟨freshIndex, rfl⟩ := declare_ok declared
                refine fun ρs ρo ha hs => hl env tail _ _ sp _ _ rest x .int _ loopBody next ρs ρo
                  (by simp [stmtChanges, changesList]) freshIndex ha hs
                  (fun values hv => ?_)
                  (fun b k hk => by split at hk <;> cases b <;> simp_all [Tail.Allows])
                  (ihs _ _ _ _ hbody) (ihs _ _ _ _ hnext)
                obtain ⟨vs, hv', rfl⟩ : ∃ vs, ρo.lookup s = some (.slice vs) ∧
                    values = (upTo 0 (sliceLen vs)).map .int := by
                  simp only [IR.Expr.items, IR.Expr.eval, IR.Expr.evalList, bind, Option.bind,
                    pure] at hv
                  cases hq : ρo.lookup s with
                  | none => simp [hq] at hv
                  | some w =>
                    cases w <;> simp [hq, IR.ExprExt.apply] at hv
                    exact ⟨_, rfl, hv.symm⟩
                have hsrc : ρs.lookup s = some (.slice vs) := by rw [ha s]; exact hv'
                rw [Eval.execStmt]
                simp only [hx, safe, Bool.not_true, Bool.or_false, Bool.false_eq_true, ↓reduceIte,
                  Eval.eval, Eval.evalIdent, hsrc, Eval.withValue, sourceLoop, Eval.pairRunner_eq]
                simp only [bind, pure, Option.bind_some]
                congr 1
                all_goals exact hne
              | _ => simp [hls, ht, reject, throw, throwThe, MonadExceptOf.throw] at h
          -- a range loop over another expression of a slice
          · next sp sp1 sp2 x e bsp loopSS _ =>
            by_cases hx : (x == "_" || (Eval.Expr.idents e).contains x) = true
            · simp only [Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at hx
              simp [hx, reject, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
            have hx' : ¬ (x = "_" ∨ x ∈ Eval.Expr.idents e) := by
              simpa [Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] using hx
            try simp only [hx', ↓reduceIte] at h
            tm_simp at h
            try simp only [Bool.not_eq_true] at hx
            obtain ⟨-, safe, ⟨c, te⟩, hce, h⟩ := h
            cases te with
            | slice t =>
              simp only at h
              by_cases hup : isUpTo c = true
              · simp [hup, reject, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
              simp only [hup, Bool.false_eq_true, ↓reduceIte] at h
              tm_simp at h
              obtain ⟨inner, declared, loopBody, hbody, next, hnext, rfl⟩ := h
              obtain ⟨freshIndex, rfl⟩ := declare_ok declared
              have hst : ∀ ρs w, Eval.eval p fuel ρs e = some (.ok w) →
                  Eval.execStmt p fuel ρs (.range sp (some ":=") (some (.ident sp1 "_"))
                    (some (.ident sp2 x)) e (.block bsp loopSS)) =
                  (match w with
                    | .slice vs => sourceLoop p fuel x loopSS ρs vs
                    | _ => none) := by
                intro ρs w hw
                rw [Eval.execStmt]
                simp only [hx, safe, Bool.not_true, Bool.or_false, Bool.false_eq_true, ↓reduceIte,
                  hw, Eval.withValue, sourceLoop]
                cases w <;> rfl
              refine guarded_sim p fs fuel (fun ρs ρo v ha hs hv => ?_)
                (fun ρs ρo ha hs hn => hl env tail _ _ sp _ loopSS rest x t _ loopBody next ρs ρo
                  rfl freshIndex ha hs (fun values hv => ?_)
                  (fun b k hk => by split at hk <;> cases b <;> simp_all [Tail.Allows])
                  (ihs _ _ _ _ hbody) (ihs _ _ _ _ hnext))
              · obtain ⟨ds, hds, hz⟩ := expr_zero p fs fuel hp hc (translateStmtExpr_ok hce) ha hs hv
                refine ⟨ds, hds, fun y hm => ?_⟩
                rw [Eval.execStmt]
                simp only [hx, safe, Bool.not_true, Bool.or_false, Bool.false_eq_true, ↓reduceIte,
                  hz y hm, Eval.withValue]
                rfl
              · have hv' := items_eval fs fuel (by simpa using hup) hv
                rw [hst ρs _ (expr_ok p fs fuel hp hc (translateStmtExpr_ok hce) ha hs hv' hn)]
            | _ => simp [reject, throw, throwThe, MonadExceptOf.throw] at h
          -- a range loop over the indices of a local slice
          · next _ sp _ x _ s bsp loopSS =>
            by_cases hx : (x == "_" || x == s) = true
            · simp [hx, reject, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
            simp only [hx, Bool.false_eq_true, ↓reduceIte] at h
            tm_simp at h
            simp only [Bool.not_eq_true] at hx
            obtain ⟨safe, h⟩ := h
            cases hls : env.lookup s with
            | none => simp [hls, reject, throw, throwThe, MonadExceptOf.throw] at h
            | some l =>
              cases ht : l.type with
              | slice t =>
                simp only [hls, ht] at h
                tm_simp at h
                obtain ⟨inner, declared, loopBody, hbody, next, hnext, rfl⟩ := h
                obtain ⟨freshIndex, rfl⟩ := declare_ok declared
                refine fun ρs ρo ha hs => hl env tail _ _ sp _ loopSS rest x .int _ loopBody next ρs ρo rfl freshIndex ha hs
                  (fun values hv => ?_)
                  (fun b k hk => by split at hk <;> cases b <;> simp_all [Tail.Allows])
                  (ihs _ _ _ _ hbody) (ihs _ _ _ _ hnext)
                obtain ⟨vs, hv', rfl⟩ : ∃ vs, ρo.lookup s = some (.slice vs) ∧
                    values = (upTo 0 (sliceLen vs)).map .int := by
                  simp only [IR.Expr.items, IR.Expr.eval, IR.Expr.evalList, bind, Option.bind,
                    pure] at hv
                  cases hq : ρo.lookup s with
                  | none => simp [hq] at hv
                  | some w =>
                    cases w <;> simp [hq, IR.ExprExt.apply] at hv
                    exact ⟨_, rfl, hv.symm⟩
                have hsrc : ρs.lookup s = some (.slice vs) := by rw [ha s]; exact hv'
                rw [Eval.execStmt]
                simp only [hx, safe, Bool.not_true, Bool.or_false, Bool.false_eq_true, ↓reduceIte,
                  Eval.eval, Eval.evalIdent, hsrc, Eval.withValue, sourceLoop]
                simp only [bind, pure, Option.bind_some]
                congr 1
              | _ => simp [hls, ht, reject, throw, throwThe, MonadExceptOf.throw] at h
          -- `if s; c { … }`, as the block `{ s; if c { … } }`
          · next sp s c t els =>
            refine sim_congr p fs fuel (fun ρ => execStmt_ifInit p fuel sp s c t els ρ)
              (fun k hk => ?_) (ihs env tail _ body h)
            simp only [stmtChanges, changesList, changesOption, List.nil_append, List.append_nil,
              List.mem_append] at hk ⊢
            rcases hk with hk | hk | hk <;> simp [hk]
          -- `switch`, as a chain of `if` statements
          · next sp init tag bsp clauses =>
            by_cases hbad : (tag.isSome && !hasCase clauses) = true
            · simp [hbad, reject, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
            have hcase : tag.isSome = true → hasCase clauses = true := by
              intro hs; simpa [hs] using hbad
            simp only [hbad, Bool.false_eq_true, ↓reduceIte, pure_bind] at h
            cases hd : switchChain tag none clauses with
            | none => simp [hd, reject, throw, throwThe, MonadExceptOf.throw] at h
            | some d =>
              simp only [hd] at h
              have hch := fun (k : String) (hk : k ∈ stmtChanges d) => chain_changes clauses none d hd hk
              by_cases hcb : clausesBreak clauses = true
              · simp only [hcb, ↓reduceIte] at h
                cases init with
                | some s =>
                  refine sim_congr p fs fuel (fun ρ => execStmt_switchInit p fuel sp s tag bsp clauses ρ)
                    (fun k hk => ?_) (ihs env tail _ body h)
                  simpa [stmtChanges, changesList, changesOption] using hk
                | none =>
                  tm_simp at h
                  obtain ⟨-, inner, hinner, rb, hrb, rfl⟩ := h
                  refine scope_state_sim p fs fuel (g := catchBrk) (fun ρ => ?_) (fun _ => rfl)
                    (fun b k e hk => ?_) (fun k hk => ?_) (ihs env _ [d] inner hinner)
                    (ihs env tail rest rb hrb)
                  · rw [execStmt_switch_chain p fuel hcase hd, exec_single]
                    conv => lhs; rw [← chain_leave p fuel clauses none d hd ρ]
                    rw [Option.map_map]
                    rfl
                  · cases b <;> cases k <;> simp_all [Tail.Allows, catchBrk, Jump.out]
                  · simp only [changesList, List.append_nil] at hk
                    rcases hch k hk with hk | ⟨_, _, he, _⟩
                    · simpa [stmtChanges, changesOption] using hk
                    · cases he
              · have hnb : breaks d = false :=
                  chain_noBreak clauses none d (by simpa using hcb) (fun _ _ he => by cases he) hd
                have hsw := execStmt_switch_chain_noBrk p fuel (sp := sp) (bsp := bsp) hcase hd hnb
                simp only [hcb, Bool.false_eq_true, ↓reduceIte] at h
                cases init with
                | none =>
                  refine sim_congr p fs fuel hsw (fun k hk => ?_) (ihs env tail _ body h)
                  rcases hch k hk with hk | ⟨_, _, he, _⟩
                  · simpa [stmtChanges, changesOption] using hk
                  · cases he
                | some s =>
                  refine sim_congr p fs fuel (fun ρ => ?_) (fun k hk => ?_) (ihs env tail _ body h)
                  · rw [execStmt_switchInit, block_eq, block_eq, exec_cons_eq, exec_cons_eq]
                    congr 2
                    funext o
                    cases o with
                    | normal ρ₁ => exact exec_cons_congr p fuel hsw [] ρ₁
                    | _ => rfl
                  · simp only [stmtChanges, changesList, changesOption, List.append_nil,
                      List.mem_append] at hk ⊢
                    rcases hk with hk | hk
                    · exact .inl hk
                    · rcases hch k hk with hk | ⟨_, _, he, _⟩
                      · exact .inr hk
                      · cases he
          -- `break` and `continue`
          · next sp =>
            cases rest with
            | cons _ _ => simp [reject, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
            | nil =>
              cases tail with
              | loop names c =>
                tm_simp at h
                subst h
                exact jump_sim p fs fuel (k := .brk) (b := true) (fun ρ => by rw [Eval.execStmt]; rfl)
                  (fun ρ => by simp [IR.Body.exec, irEnd]) rfl
              | switch names c =>
                tm_simp at h
                subst h
                exact jump_sim p fs fuel (k := .brk) (b := false) (fun ρ => by rw [Eval.execStmt]; rfl)
                  (fun ρ => by simp [IR.Body.exec, irEnd]) (.inr rfl)
              | _ => simp [reject, throw, throwThe, MonadExceptOf.throw] at h
          · next sp =>
            cases rest with
            | cons _ _ => simp [reject, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
            | nil =>
              cases tail with
              | loop names c =>
                tm_simp at h
                subst h
                exact jump_sim p fs fuel (k := .cont) (b := false) (fun ρ => by rw [Eval.execStmt]; rfl)
                  (fun ρ => by simp [IR.Body.exec, irEnd]) (.inr rfl)
              | _ => simp [reject, throw, throwThe, MonadExceptOf.throw] at h
          -- a block
          · next sp bbody =>
            split at h
            · cases rest with
              | cons r rs =>
                tm_simp at h
                obtain ⟨-, ⟨hne, -⟩ | ⟨-, hm, h⟩⟩ := h
                · simp at hne
                rw [hp] at hm
                have sim := ihs env tail _ body h
                rcases bbody with _ | ⟨s, _ | ⟨st, _ | ⟨_, _⟩⟩⟩
                all_goals try (simp [initScopeEnds] at hm; done)
                cases hn : initName? s with
                | none => simp [initScopeEnds, hn] at hm
                | some x =>
                  simp only [initScopeEnds, hn, Bool.and_eq_true, Bool.not_eq_true'] at hm
                  obtain ⟨⟨hst, hrest⟩, hvar⟩ := hm
                  have hrest' : x ∉ Eval.stmtsIdents (r :: rs) := by simpa using hrest
                  have hns : Unused.NoState p x := by
                    intro g hg
                    unfold Eval.stateNames at hg
                    split at hg
                    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hg
                      have := List.any_eq_false.mp hvar q hq
                      simp at this
                    · simp at hg
                  have hkeep : ∀ ρ1, Unused.OKeep ρ1 (Eval.execStmt p fuel ρ1 st) := by
                    intro ρ1
                    split at hst
                    · exact Unused.if_keep p fuel ρ1 _ _ _ _
                    · exact Unused.switch_keep p fuel ρ1 _ _ _ _
                    · simp at hst
                  intro ρs ρo ha hsc
                  refine simAt_of_orel p fs fuel (sim ρs ρo ha hsc)
                    (Unused.merge_rel p fuel x hns hrest' (initName_exec p fuel hn ρs) hkeep) ?_
                  intro k hk
                  simpa [changesList, stmtChanges, List.append_assoc] using hk
              | nil =>
                tm_simp at h
                obtain ⟨-, h⟩ := h
                have sim := ihs env tail bbody body h
                intro ρs ρo ha hs
                refine ⟨fun v hv => ?_, fun b ρo' hv => ?_, fun x hv => ?_⟩
                · exact exec_cons_ret p fuel (block_ret p fuel (.block sp bbody)
                    (by simpa [blockStatements] using (sim ρs ρo ha hs).1 v hv))
                · obtain ⟨k, new, mod, hk, hex, hag, hnew, hfr⟩ := (sim ρs ρo ha hs).2.1 b ρo' hv
                  have hlen := hfr.length
                  refine ⟨k, [], mod, hk, exec_single_out p fuel ?_, hag, by simp, ?_⟩
                  · rw [block_eq, hex, Option.map_some, leave_out]
                    simp [hlen]
                  · simpa [changesList, stmtChanges] using hfr
                · exact exec_cons_panic p fuel (block_panic p fuel (.block sp bbody)
                    (by simpa [blockStatements] using (sim ρs ρo ha hs).2.2 x hv))
            · tm_simp at h
              obtain ⟨-, inner, hinner, rb, hrb, rfl⟩ := h
              exact block_state_sim p fs fuel (ihs env _ bbody inner hinner) (ihs env tail rest rb hrb)
          · exact absurd h reject_ne_ok
    · simp only [translateIf] at h
      rw [bind_ok] at h
      obtain ⟨⟨cond, ct⟩, hcond, h⟩ := h
      rw [ite_ok] at h
      simp only [pure_bind, bind_ok, reject_ne_ok, false_and, and_false, exists_false, or_false] at h
      obtain ⟨-, h⟩ := h
      have hz : ∀ ρs ρo v, Agree ρs ρo → Scoped env ρs → IR.Expr.eval fs fuel ρo cond = some v →
          ∃ ds, IR.Expr.evalList fs fuel ρo (divisors cond) = some ds ∧
            (∀ x, firstFault ds = some x → Eval.execStmt p fuel ρs (.ifStmt sp none c t els) =
              some (.panic x)) := by
        intro ρs ρo v ha hs hv
        obtain ⟨ds, hds, hz⟩ := expr_zero p fs fuel hp hc (translateStmtExpr_ok hcond) ha hs hv
        exact ⟨ds, hds, fun x hm => by rw [Eval.execStmt, hz x hm]; rfl⟩
      split at h
      -- A branch returns, breaks or continues: the rest joins the other branch.
      · tm_simp at h
        obtain ⟨hjumps, hnot, wt, hwt, wf, hwf, rfl⟩ := h
        have simT := ihs env _ (blockStatements t) wt hwt
        have simF := ihs env tail (elseStatements els ++ rest) wf hwf
        refine guarded_sim p fs fuel hz (fun ρs ρo ha hs hn => ?_)
        -- The statements after the if, when the test is false.
        have hfalse : ∀ {o : Outcome}, Eval.eval p fuel ρs c = some (.ok (.bool false)) →
            Eval.exec p fuel ρs (elseStatements els ++ rest) = some o → (∀ ρ', o ≠ .normal ρ') →
            (∀ ρ', o ≠ .brk ρ') → (∀ ρ', o ≠ .cont ρ') →
            Eval.exec p fuel ρs (.ifStmt sp none c t els :: rest) = some o := by
          intro o hcb hr hno hnb hnc
          cases els with
          | none =>
            simp only [elseStatements, List.nil_append] at hr
            have hif : Eval.execStmt p fuel ρs (.ifStmt sp none c t none) = some (.normal ρs) :=
              if_normal (new := []) p fuel hcb (by simp [branchOf, elseStatements, exec_nil])
                (Frame.refl [] ρs)
            rw [exec_cons_normal p fuel hif]; exact hr
          | some f =>
            have hrest : rest = [] := by
              simpa using hnot
            subst hrest
            simp only [List.append_nil] at hr
            cases o with
            | normal ρ' => exact absurd rfl (hno ρ')
            | brk ρ' => exact absurd rfl (hnb ρ')
            | cont ρ' => exact absurd rfl (hnc ρ')
            | ret v => exact exec_cons_ret p fuel (if_ret p fuel hcb (by simpa [branchOf] using hr))
            | panic x =>
              exact exec_cons_panic p fuel (if_panic p fuel hcb (by simpa [branchOf] using hr))
        -- An if that ends with an environment, before the rest.
        have hthen : ∀ {b : Bool} {k : Jump} {mod : Eval.Env},
            (if rest.isEmpty = true then tail else tail.close).Allows b k →
            Eval.execStmt p fuel ρs (.ifStmt sp none c t els) = some (k.out mod) →
            tail.Allows b k ∧ Eval.exec p fuel ρs (.ifStmt sp none c t els :: rest) = some (k.out mod) := by
          intro b k mod hk hif
          cases rest with
          | nil => exact ⟨by simpa using hk, exec_single_out p fuel hif⟩
          | cons r rs =>
            simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] at hk
            refine ⟨Tail.allows_close hk, exec_cons_stop p fuel (fun h => ?_) hif⟩
            subst h
            exact Tail.close_next hjumps hk
        refine ⟨fun v hv => ?_, fun b' ρo' hv => ?_, fun y hv => ?_⟩
        · obtain ⟨b, hb, hex⟩ := out_ite fs fuel hv
          have hcb := expr_ok p fs fuel hp hc (translateStmtExpr_ok hcond) ha hs hb hn
          cases b
          · simp only [Bool.false_eq_true, ↓reduceIte] at hex
            exact hfalse hcb ((simF ρs ρo ha hs).1 v hex) (fun _ h => by cases h)
              (fun _ h => by cases h) (fun _ h => by cases h)
          · simp only [↓reduceIte] at hex
            have hr := (simT ρs ρo ha hs).1 v hex
            exact exec_cons_ret p fuel (if_ret p fuel hcb (by simpa [branchOf] using hr))
        · obtain ⟨b, hb, hex⟩ := out_ite fs fuel hv
          have hcb := expr_ok p fs fuel hp hc (translateStmtExpr_ok hcond) ha hs hb hn
          cases b
          · simp only [Bool.false_eq_true, ↓reduceIte] at hex
            obtain ⟨k, new, mod, hk, hexs, hag, hnew, hfr⟩ := (simF ρs ρo ha hs).2.1 b' ρo' hex
            cases els with
            | none =>
              have hif : Eval.execStmt p fuel ρs (.ifStmt sp none c t none) = some (.normal ρs) :=
                if_normal (new := []) p fuel hcb (by simp [branchOf, elseStatements, exec_nil])
                  (Frame.refl [] ρs)
              refine ⟨k, new, mod, hk, ?_, hag, hnew, ?_⟩
              · rw [exec_cons_normal p fuel hif]; simpa [elseStatements] using hexs
              · exact hfr.mono fun n hn => by simp [changesList, elseStatements] at hn ⊢; simp [hn]
            | some f =>
              have hrest : rest = [] := by
                simpa using hnot
              subst hrest
              have hif := if_jump p fuel (sp := sp) (t := t) hcb
                (by simpa [branchOf] using hexs) hfr
              refine ⟨k, [], mod, hk, exec_single_out p fuel hif, hag, by simp, ?_⟩
              refine hfr.mono fun n hn => ?_
              simp only [List.append_nil, changesList_else] at hn
              simp [changesList, stmtChanges, changesOption] at hn ⊢
              exact .inr hn
          · simp only [↓reduceIte] at hex
            obtain ⟨k, new, mod, hk, hexs, hag, hnew, hfr⟩ := (simT ρs ρo ha hs).2.1 b' ρo' hex
            have hif := if_jump p fuel (sp := sp) (els := els) hcb
              (by simpa [branchOf] using hexs) hfr
            obtain ⟨hk', hexec⟩ := hthen hk hif
            refine ⟨k, [], mod, hk', hexec, hag, by simp, ?_⟩
            refine hfr.mono fun n hn => ?_
            simp only [changesList_block] at hn
            simp [changesList, stmtChanges, hn]
        · obtain ⟨b, hb, hex⟩ := out_ite fs fuel hv
          have hcb := expr_ok p fs fuel hp hc (translateStmtExpr_ok hcond) ha hs hb hn
          cases b
          · simp only [Bool.false_eq_true, ↓reduceIte] at hex
            exact hfalse hcb ((simF ρs ρo ha hs).2.2 y hex) (fun _ h => by cases h)
              (fun _ h => by cases h) (fun _ h => by cases h)
          · simp only [↓reduceIte] at hex
            have hr := (simT ρs ρo ha hs).2.2 y hex
            exact exec_cons_panic p fuel (if_panic p fuel hcb (by simpa [branchOf] using hr))
      -- No branch returns: the branches give the locals they change.
      · tm_simp at h
        obtain ⟨-, wt, hwt, wf, hwf, rb, hrb, rfl⟩ := h
        have simT := ihs env _ (blockStatements t) wt hwt
        have simF := ihs env _ (elseStatements els) wf hwf
        have simR := ihs env tail rest rb hrb
        refine guarded_sim p fs fuel hz (fun ρs ρo ha hs hn => ?_)
        have key : ∀ o, IR.Body.exec fs fuel ρo
            (.letState (changedNames (blockStatements t ++ elseStatements els) env) (.ite cond wt wf) rb) =
              some o →
            (∃ x, o = .panic x ∧
              Eval.execStmt p fuel ρs (.ifStmt sp none c t els) = some (.panic x)) ∨
            ∃ mod ρ₁, Eval.execStmt p fuel ρs (.ifStmt sp none c t els) = some (.normal mod) ∧
              Agree mod ρ₁ ∧ Scoped env mod ∧
              Frame (stmtChanges (.ifStmt sp none c t els)) mod ρs ∧
              IR.Body.exec fs fuel ρ₁ rb = some o := by
          intro o hv
          have simB : ∀ b, StmtSim p fs fuel env
              (.state (changedNames (blockStatements t ++ elseStatements els) env))
              (branchOf b t els) (if b then wt else wf) := by
            intro b
            cases b
            · simpa [branchOf] using simF
            · simpa [branchOf] using simT
          rcases out_letState fs fuel hv with ⟨x, hbr, rfl⟩ | ⟨inner, ρ₁, hbr, hbind, hrest⟩
          · left
            obtain ⟨b, hb, hex⟩ := out_ite fs fuel hbr
            have hcb := expr_ok p fs fuel hp hc (translateStmtExpr_ok hcond) ha hs hb hn
            exact ⟨x, rfl, if_panic p fuel hcb ((simB b ρs ρo ha hs).2.2 x hex)⟩
          right
          obtain ⟨b, hb, hex⟩ := out_ite fs fuel hbr
          have hcb := expr_ok p fs fuel hp hc (translateStmtExpr_ok hcond) ha hs hb hn
          obtain ⟨k, new, mod, hk, hexs, hag, hnew, hfr⟩ := (simB b ρs ρo ha hs).2.1 false inner hex
          simp only [Tail.Allows] at hk
          subst hk
          have hchB : ∀ k, k ∈ changesList (branchOf b t els) →
              k ∈ changesList (blockStatements t ++ elseStatements els) := by
            intro k hk
            rw [changesList_append]
            cases b
            · exact List.mem_append_right _ (by simpa [branchOf] using hk)
            · exact List.mem_append_left _ (by simpa [branchOf] using hk)
          refine ⟨mod, ρ₁, if_normal p fuel hcb hexs hfr, ?_, ?_, ?_, hrest⟩
          · intro k
            rw [bindState_lookup hbind k]
            split
            · next hk =>
              exact hag k (mem_changedNames.mp hk).1
            · next hk =>
              rw [← ha k]
              by_cases hkc : k ∈ changesList (branchOf b t els)
              · have hkenv : env.has k = false := by
                  cases h' : env.has k
                  · rfl
                  · exact absurd (mem_changedNames.mpr ⟨h', hchB k hkc⟩) hk
                have h1 := scoped_none hs hkenv
                have h2 := hfr.isSome k
                rw [h1] at h2 ⊢
                simpa using h2
              · exact hfr.lookup hkc
          · exact fun k => (hfr.isSome k).trans (hs k)
          · refine hfr.mono fun k hk => ?_
            simp only [stmtChanges, changesOption, List.nil_append, List.mem_append]
            cases b
            · right; simpa [branchOf, changesList_else] using hk
            · left; simpa [branchOf, changesList_block] using hk
        refine ⟨fun v hv => ?_, fun b ρo' hv => ?_, fun y hv => ?_⟩
        · rcases key _ hv with ⟨x, h, -⟩ | ⟨mod, ρ₁, hif, ha', hs', -, hrest⟩
          · cases h
          rw [exec_cons_normal p fuel hif]
          exact (simR mod ρ₁ ha' hs').1 v hrest
        · rcases key _ hv with ⟨x, h, -⟩ | ⟨mod, ρ₁, hif, ha', hs', hfr, hrest⟩
          · cases b <;> cases h
          obtain ⟨k, new', mod', hk, hex', hag', hnew', hfr'⟩ := (simR mod ρ₁ ha' hs').2.1 b ρo' hrest
          refine ⟨k, new', mod', hk, by rw [exec_cons_normal p fuel hif]; exact hex', hag', hnew', ?_⟩
          simpa [changesList] using hfr'.trans hfr
        · rcases key _ hv with ⟨x, h, hif⟩ | ⟨mod, ρ₁, hif, ha', hs', -, hrest⟩
          · cases h
            exact exec_cons_panic p fuel hif
          rw [exec_cons_normal p fuel hif]
          exact (simR mod ρ₁ ha' hs').2.2 y hrest

/-- The body that the translator gives for a statement list means what the
statements mean. -/
theorem stmts_sound {ctx : Ctx} (hp : ctx.program = p) (hc : CallsAgree p fs fuel)
    (hl : LoopLaw p fs fuel) {n : Nat}
    {env : Pure.Env} {tail : Tail} {ss : List Stmt} {body : IR.Body}
    (h : translateStmts ctx env tail n ss = .ok body) : StmtSim p fs fuel env tail ss body :=
  (stmts_sound_aux p fs fuel hp hc hl n).1 env tail ss body h

end tolean.Go.Proof
