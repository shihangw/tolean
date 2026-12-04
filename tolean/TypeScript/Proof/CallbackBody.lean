import tolean.TypeScript.Proof.ExprBase

namespace tolean.TypeScript.Proof
open tolean tolean.TypeScript Syntax Translate
open tolean.TypeScript.Eval (Val Outcome)
variable {N : Type} [JSNumber N] [IR.Constants N]
variable (m : Eval.Scope) (fs : List (DeclRef × List String × IR.Body)) (fuel : Nat)

omit [JSNumber N] [IR.Constants N] in
theorem callbackAgree_set {ρs ρo : Eval.Env N} {n : String} {w : Val N}
    (ha : Agree ρs ρo) (hn : (ρs.lookup n).isSome) :
    Agree (ρs.set n w) ((n, w) :: ρo) := by
  intro x
  by_cases hx : x = n
  · subst hx; rw [Eval.Env.lookup_set_same _ _ _ hn]; simp
  · rw [Eval.Env.lookup_set_ne _ _ _ _ (Ne.symm hx)]
    have hb : (x == n) = false := by simpa using hx
    simp [List.lookup, hb, ha x]

theorem callbackScoped_set {env : Translate.Env} {ρ : Eval.Env N} (hs : Scoped m env ρ)
    {n : String} (hn : env.has n = true) (w : Val N) :
    Scoped m env (ρ.set n w) := by
  refine ⟨?_, hs.2⟩
  intro x
  by_cases hx : x = n
  · subst hx; rw [Eval.Env.lookup_set_same _ _ _ (hs.some hn)]; exact hn.symm
  · rw [Eval.Env.lookup_set_ne _ _ _ _ (Ne.symm hx)]; exact hs.1 x

omit [IR.Constants N] in
theorem callbackAssignment_exec {e value : Expr} {name : String} {s : Span}
    (ha : callbackAssignment e = some (name, value)) {ρ : Eval.Env N} {w : Val N}
    (hn : (ρ.lookup name).isSome) (hv : Eval.eval m fuel ρ value = some w) :
    Eval.execStmt m fuel ρ (.exprStmt s e) = some (.normal (ρ.set name w)) := by
  cases e <;> simp only [callbackAssignment] at ha <;> try contradiction
  case assign sp op lhs rhs =>
    cases lhs <;> try contradiction
    rename_i ns n
    cases op <;> simp only [Option.some.injEq, Prod.mk.injEq] at ha <;> try contradiction
    all_goals obtain ⟨rfl, rfl⟩ := ha
    · obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp hn
      simp [Eval.execStmt, hu, hv]
    all_goals
      simp only [Eval.eval] at hv
      cases hu : ρ.lookup n with
      | none => simp [hu] at hn
      | some u =>
        simp only [hu, Option.bind_eq_bind, Option.bind_some] at hv
        cases hr : Eval.eval m fuel ρ rhs with
        | none => simp [hr] at hv
        | some r =>
          simp only [hr, Option.bind_some] at hv
          simp [Eval.execStmt, hu, hr, hv]

theorem compileCallbackUpdate_sound
    {tr : Translate.Env → Option Ty → Expr → TM Code}
    (htr : ∀ env exp e ctx c ctx', tr env exp e ctx = .ok c ctx' →
      Sim (N := N) m fs fuel env e c.code)
    {env : Translate.Env} {sp : Span} {e : Expr} {ctx ctx' : Ctx} {name : String} {c : Code}
    (h : compileCallbackUpdate tr env sp e ctx = .ok (name, c) ctx') :
    env.has name = true ∧
    ∀ (ρs ρo : Eval.Env N) w, Agree ρs ρo → Scoped m env ρs →
      IR.Expr.eval fs fuel ρo c.value = some w →
      Eval.execStmt m fuel ρs (.exprStmt sp e) = some (.normal (ρs.set name w)) := by
  simp only [compileCallbackUpdate, bind_ok, orReject_ok] at h
  obtain ⟨⟨n, value⟩, s₁, ⟨ha, rfl⟩, loc, s₂, ⟨hl, rfl⟩, h⟩ := h
  simp only [ite_state] at h
  split at h <;> try { simp at h }
  simp only [pure_bind, bind_ok] at h
  obtain ⟨b, s₃, hb, h⟩ := h
  simp only [ite_state] at h
  split at h <;> simp only [bind_ok, pure_ok, reject_ne_ok, false_and, exists_false] at h
  obtain ⟨heq, rfl⟩ := h
  cases heq
  have hn : env.has name = true := by simp [Env.has, hl]
  refine ⟨hn, ?_⟩
  intro ρs ρo w hag hs hw
  exact callbackAssignment_exec m fuel ha (hs.some hn)
    (htr _ _ _ _ _ _ hb ρs ρo w hag hs (by rwa [eval_value] at hw))

/-- An updating callback fragment preserves its source scope. The expression
continuation sees exactly the updated bindings, including shadowed IR lets. -/
def CallbackChangesSim (env : Translate.Env)
    (run : Eval.Env N → Option (Outcome N)) (k c : Code) : Prop :=
  ∀ (ρs ρo : Eval.Env N) v, Agree ρs ρo → Scoped m env ρs →
    IR.Expr.eval fs fuel ρo c.value = some v →
    ∃ after output, run ρs = some (.normal after) ∧ after.length = ρs.length ∧
      Agree after output ∧ Scoped m env after ∧ IR.Expr.eval fs fuel output k.value = some v

theorem compileCallbackChanges_sound
    {tr : Translate.Env → Option Ty → Expr → TM Code}
    (htr : ∀ env exp e ctx c ctx', tr env exp e ctx = .ok c ctx' →
      Sim (N := N) m fs fuel env e c.code) (F : Nat) :
    (∀ env sp stmt k ctx c ctx',
      compileCallbackChanges F tr env sp stmt k ctx = .ok c ctx' →
      CallbackChangesSim (N := N) m fs fuel env (fun ρ => Eval.execStmt m fuel ρ stmt) k c) ∧
    (∀ env sp ss k ctx c ctx',
      compileCallbackChangesList F tr env sp ss k ctx = .ok c ctx' →
      CallbackChangesSim (N := N) m fs fuel env (fun ρ => Eval.exec m fuel ρ ss) k c) := by
  induction F with
  | zero =>
    constructor
    · intro env sp stmt k ctx c ctx' h; simp [compileCallbackChanges] at h
    · intro env sp ss k ctx c ctx' h; simp [compileCallbackChangesList] at h
  | succ F ih =>
    obtain ⟨ihS, ihL⟩ := ih
    constructor
    · intro env sp stmt k ctx c ctx' h ρs ρo v ha hs hv
      cases stmt with
      | empty ep =>
        simp only [compileCallbackChanges, pure_ok] at h
        obtain ⟨rfl, -⟩ := h
        exact ⟨ρs, ρo, by simp [Eval.execStmt], rfl, ha, hs, hv⟩
      | exprStmt ep e =>
        simp only [compileCallbackChanges, bind_ok, pure_ok] at h
        obtain ⟨⟨name, a⟩, st, hup, rfl, -⟩ := h
        change IR.Expr.eval fs fuel ρo (.letIn name a.value k.value) = some v at hv
        simp only [IR.Expr.eval] at hv
        cases hw : IR.Expr.eval fs fuel ρo a.value with
        | none => simp [hw] at hv
        | some w =>
          simp only [hw] at hv
          obtain ⟨hn, hex⟩ := compileCallbackUpdate_sound m fs fuel htr hup
          exact ⟨ρs.set name w, (name, w) :: ρo, hex _ _ _ ha hs hw,
            Eval.Env.length_set _ _ _, callbackAgree_set ha (hs.some hn),
            callbackScoped_set m hs hn w, hv⟩
      | block bp ss =>
        simp only [compileCallbackChanges] at h
        obtain ⟨after, output, hex, hlen, hag, hsc, hv⟩ :=
          ihL _ _ _ _ _ _ _ h _ _ _ ha hs hv
        exact ⟨after, output, by simp [Eval.execStmt, hex, hlen], hlen, hag, hsc, hv⟩
      | ifStmt ip test t f =>
        simp only [compileCallbackChanges, bind_ok] at h
        obtain ⟨a, s₁, ht, h⟩ := h
        simp only [ite_state] at h
        split at h <;> try { simp at h }
        simp only [pure_bind, bind_ok, pure_ok] at h
        obtain ⟨ct, s₂, hct, cf, s₃, hcf, rfl, -⟩ := h
        change IR.Expr.eval fs fuel ρo (.ite a.value ct.value cf.value) = some v at hv
        simp only [IR.Expr.eval] at hv
        cases hw : IR.Expr.eval fs fuel ρo a.value with
        | none => simp [hw] at hv
        | some w =>
          cases w <;> simp only [hw, Option.bind_eq_bind, Option.bind_some] at hv
          all_goals try contradiction
          rename_i b
          have he := htr _ _ _ _ _ _ ht ρs ρo (.bool b) ha hs (by rwa [eval_value] at hw)
          cases b with
          | true =>
            obtain ⟨after, output, hex, hlen, hag, hsc, hkv⟩ :=
              ihS _ _ _ _ _ _ _ hct _ _ _ ha hs hv
            exact ⟨after, output, by simp [Eval.execStmt, he, Val.truthy, hex, hlen],
              hlen, hag, hsc, hkv⟩
          | false =>
            obtain ⟨after, output, hex, hlen, hag, hsc, hkv⟩ :=
              ihS _ _ _ _ _ _ _ hcf _ _ _ ha hs hv
            refine ⟨after, output, ?_, hlen, hag, hsc, hkv⟩
            cases f with
            | some f =>
              change Eval.execStmt m fuel ρs f = some (.normal after) at hex
              simp [Eval.execStmt, he, Val.truthy, hex, hlen]
            | none =>
              simp [Eval.execStmt] at hex
              subst after
              simp [Eval.execStmt, he, Val.truthy]
      | _ => simp [compileCallbackChanges] at h
    · intro env sp ss k ctx c ctx' h ρs ρo v ha hs hv
      cases ss with
      | nil =>
        simp only [compileCallbackChangesList, pure_ok] at h
        obtain ⟨rfl, -⟩ := h
        exact ⟨ρs, ρo, by simp [Eval.exec], rfl, ha, hs, hv⟩
      | cons stmt rest =>
        simp only [compileCallbackChangesList, ite_state] at h
        split at h
        · simp at h
        rename_i hc
        simp only [pure_bind, bind_ok] at h
        obtain ⟨tail, st, hrest, hstmt⟩ := h
        obtain ⟨mid, midOut, hex1, hlen1, hag1, hsc1, hv1⟩ :=
          ihS _ _ _ _ _ _ _ hstmt _ _ _ ha hs hv
        obtain ⟨after, output, hex2, hlen2, hag2, hsc2, hkv⟩ :=
          ihL _ _ _ _ _ _ _ hrest _ _ _ hag1 hsc1 hv1
        exact ⟨after, output, by simp [Eval.exec, hc, hex1, hex2],
          hlen2.trans hlen1, hag2, hsc2, hkv⟩

omit [IR.Constants N] in
theorem callbackSingleton_ret (stmt : Stmt) {ρ : Eval.Env N} {v : Val N}
    (h : Eval.exec m fuel ρ [stmt] = some (.ret (.ok v))) :
    Eval.execStmt m fuel ρ stmt = some (.ret (.ok v)) := by
  simp only [Eval.exec, Stmt.constAssignedIn_nil, Bool.false_eq_true, ↓reduceIte, pure_bind] at h
  cases he : Eval.execStmt m fuel ρ stmt with
  | none => simp [he] at h
  | some out => cases out <;> simp [he] at h ⊢; exact h

omit [IR.Constants N] in
theorem callbackBlock_ret (stmt : Stmt) {ρ : Eval.Env N} {v : Val N}
    (h : Eval.exec m fuel ρ (blockStatements stmt) = some (.ret (.ok v))) :
    Eval.execStmt m fuel ρ stmt = some (.ret (.ok v)) := by
  cases stmt with
  | block sp ss => simp only [blockStatements] at h; simp [Eval.execStmt, h]
  | _ => exact callbackSingleton_ret m fuel _ h

def callbackArmResult (ρ : Eval.Env N) (stmt : Stmt) (rest : List Stmt) : Option (Outcome N) := do
  match ← Eval.execStmt m fuel ρ stmt with
  | .ret r => some (.ret r)
  | .normal after => Eval.exec m fuel (after.drop (after.length - ρ.length)) rest
  | _ => none

/-- The generated callback expression refines the original statement evaluator.
In particular, guards do not run their continuation after a return. -/
theorem compileCallbackBody_sound
    {tr : Translate.Env → Option Ty → Expr → TM Code}
    (htr : ∀ env exp e ctx c ctx', tr env exp e ctx = .ok c ctx' →
      Sim (N := N) m fs fuel env e c.code) (F : Nat) :
    (∀ ss env expected sp ctx c ctx',
      compileCallbackBody F tr env expected sp ss ctx = .ok c ctx' →
      ∀ (ρs ρo : Eval.Env N) (v : Val N), Agree ρs ρo → Scoped m env ρs →
        IR.Expr.eval fs fuel ρo c.value = some v →
        Eval.exec m fuel ρs ss = some (.ret (.ok v))) ∧
    (∀ stmt rest env expected sp ctx c ctx',
      compileCallbackArm F tr env expected sp stmt rest ctx = .ok c ctx' →
      ∀ (ρs ρo : Eval.Env N) (v : Val N), Agree ρs ρo → Scoped m env ρs →
        IR.Expr.eval fs fuel ρo c.value = some v →
        callbackArmResult m fuel ρs stmt rest = some (.ret (.ok v))) := by
  induction F with
  | zero =>
    constructor
    · intro ss env exp sp ctx c ctx' h; simp [compileCallbackBody] at h
    · intro stmt rest env exp sp ctx c ctx' h; simp [compileCallbackArm] at h
  | succ F ih =>
    obtain ⟨ihB, ihA⟩ := ih
    have ihC := (compileCallbackChanges_sound m fs fuel htr F).1
    constructor
    · intro ss env exp sp ctx c ctx' h ρs ρo v ha hs hv
      cases ss with
      | nil => simp [compileCallbackBody] at h
      | cons stmt rest =>
        simp only [compileCallbackBody, ite_state] at h
        split at h
        · simp at h
        rename_i hc
        simp only [pure_bind] at h
        have fallback : ∀ stmt, ¬stmt.constAssignedIn rest = true →
            (match callbackChangesUnsupported stmt with
             | some (s, construct) =>
               reject s s!"{construct} in a callback branch that continues is not supported"
             | none => do let k ← compileCallbackBody F tr env exp sp rest
                          compileCallbackChanges F tr env sp stmt k) ctx = .ok c ctx' →
            Eval.exec m fuel ρs (stmt :: rest) = some (.ret (.ok v)) := by
          intro stmt hconst h
          cases hi : callbackChangesUnsupported stmt with
          | some issue => obtain ⟨s, construct⟩ := issue; simp [hi] at h
          | none =>
            simp only [hi, bind_ok] at h
            obtain ⟨k, st, hk, hstmt⟩ := h
            obtain ⟨after, output, hex, _, hag, hsc, hkv⟩ := ihC _ _ _ _ _ _ _ hstmt _ _ _ ha hs hv
            have hrest := ihB _ _ _ _ _ _ _ hk _ _ _ hag hsc hkv
            simp [Eval.exec, hconst, hex, hrest]
        cases stmt with
        | returnStmt rp value =>
          cases value with
          | none => exact fallback _ hc h
          | some e =>
            cases rest with
            | cons _ _ => simp at h
            | nil =>
              simp only [List.isEmpty_nil, ↓reduceIte] at h
              have he := htr _ _ _ _ _ _ h ρs ρo v ha hs (by rwa [eval_value] at hv)
              simp [Eval.exec, Eval.execStmt, evalTop_ok m fuel he]
        | varDecl ds d =>
          simp only [bind_ok, orReject_ok] at h
          obtain ⟨init, s₁, ⟨hi, rfl⟩, declared, s₂, _, a, s₃, hinit, h⟩ := h
          simp only [ite_state] at h
          split at h <;> simp only [bind_ok, pure_ok, reject_ne_ok, false_and, exists_false] at h
          obtain ⟨inner, s₄, hd, b, s₅, hb, rfl, -⟩ := h
          obtain ⟨-, rfl, -⟩ := declare_ok hd
          change IR.Expr.eval fs fuel ρo (.letIn d.name a.value b.value) = some v at hv
          simp only [IR.Expr.eval] at hv
          cases hw : IR.Expr.eval fs fuel ρo a.value with
          | none => simp [hw] at hv
          | some w =>
            simp only [hw] at hv
            have he := htr _ _ _ _ _ _ hinit ρs ρo w ha hs (by rwa [eval_value] at hw)
            have hr := ihB _ _ _ _ _ _ _ hb ((d.name, w) :: ρs) ((d.name, w) :: ρo) v
              (agree_cons ha _ _) (scoped_cons m hs _ _ _ _) hv
            have hstep : Eval.execStmt m fuel ρs (.varDecl ds d) =
                some (.normal ((d.name, w) :: ρs)) := by
              obtain ⟨kind, name, ty, init?⟩ := d
              simp only at hi ⊢
              subst hi
              simp [Eval.execStmt, evalTop_ok m fuel he]
            simp [Eval.exec, hc, hstep, hr]
        | ifStmt ip test t f =>
          simp only [bind_ok] at h
          obtain ⟨a, s₁, ht, h⟩ := h
          simp only [ite_state] at h
          split at h <;> try { simp at h }
          simp only [bind_ok] at h
          obtain ⟨ct, s₂, hct, cf, s₃, hcf, h⟩ := h
          simp only [ite_state] at h
          split at h <;> simp only [bind_ok, pure_ok, reject_ne_ok, false_and, exists_false] at h
          obtain ⟨rfl, -⟩ := h
          change IR.Expr.eval fs fuel ρo (.ite a.value ct.value cf.value) = some v at hv
          simp only [IR.Expr.eval] at hv
          cases hw : IR.Expr.eval fs fuel ρo a.value with
          | none => simp [hw] at hv
          | some w =>
            cases w <;> simp only [hw, Option.bind_eq_bind, Option.bind_some] at hv
            all_goals try contradiction
            rename_i b
            have he := htr _ _ _ _ _ _ ht ρs ρo (.bool b) ha hs (by rwa [eval_value] at hw)
            cases b with
            | true =>
              have hresult := ihA _ _ _ _ _ _ _ _ hct _ _ _ ha hs hv
              cases hex : Eval.execStmt m fuel ρs t with
              | none => simp [callbackArmResult, hex] at hresult
              | some out =>
                cases out <;> simp only [callbackArmResult, hex, Option.bind_eq_bind, Option.bind_some] at hresult
                all_goals first
                  | contradiction
                  | simpa [Eval.exec, Eval.execStmt, he, Val.truthy, hex] using hresult
            | false =>
              have hresult := ihA _ _ _ _ _ _ _ _ hcf _ _ _ ha hs hv
              cases f with
              | some f =>
                change callbackArmResult m fuel ρs f rest = some (.ret (.ok v)) at hresult
                cases hex : Eval.execStmt m fuel ρs f with
                | none => simp [callbackArmResult, hex] at hresult
                | some out =>
                  cases out <;> simp only [callbackArmResult, hex, Option.bind_eq_bind, Option.bind_some] at hresult
                  all_goals first
                    | contradiction
                    | simpa [Eval.exec, Eval.execStmt, he, Val.truthy, hex] using hresult
              | none =>
                simp [callbackArmResult, Eval.execStmt] at hresult
                simpa [Eval.exec, Eval.execStmt, he, Val.truthy] using hresult
        | _ => exact fallback _ hc h
    · intro stmt rest env exp sp ctx c ctx' h ρs ρo v ha hs hv
      simp only [compileCallbackArm, ite_state] at h
      split at h
      · have hbody := ihB _ _ _ _ _ _ _ h _ _ _ ha hs hv
        have hex := callbackBlock_ret m fuel stmt hbody
        simp [callbackArmResult, hex]
      · cases hi : callbackChangesUnsupported stmt with
        | some issue => obtain ⟨s, construct⟩ := issue; simp [hi] at h
        | none =>
          simp only [hi, bind_ok] at h
          obtain ⟨k, st, hk, hstmt⟩ := h
          obtain ⟨after, output, hex, hlen, hag, hsc, hkv⟩ := ihC _ _ _ _ _ _ _ hstmt _ _ _ ha hs hv
          have hrest := ihB _ _ _ _ _ _ _ hk _ _ _ hag hsc hkv
          simp [callbackArmResult, hex, hlen, hrest]

end tolean.TypeScript.Proof
