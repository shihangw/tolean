import tolean.TypeScript.Proof.ExprBase

/-!
Expression-valued statement lists in array callbacks. The statement proof
takes expression soundness as a premise, so nested callbacks use the
expression translator's decreasing fuel.
-/
namespace tolean.TypeScript.Proof

open tolean tolean.TypeScript Syntax Translate
open tolean.TypeScript.Eval (Val Outcome)

variable {N : Type} [JSNumber N] [IR.Constants N]
variable (m : Eval.Scope) (fs : List (DeclRef × List String × IR.Body)) (fuel : Nat)

theorem translateCallbackStatements_sound
    {tr : Translate.Env → Option Ty → Expr → TM Code}
    (htr : ∀ env exp e ctx c ctx', tr env exp e ctx = .ok c ctx' →
      Sim (N := N) m fs fuel env e c.code) :
    ∀ ss env expected sp ctx c ctx',
      translateCallbackStatements tr env expected sp ss ctx = .ok c ctx' →
      ∀ (ρs ρo : Eval.Env N) (v : Val N), Agree ρs ρo → Scoped m env ρs →
        IR.Expr.eval fs fuel ρo c.value = some v →
        Eval.exec m fuel ρs ss = some (.ret (.ok v)) := by
  intro ss
  induction ss with
  | nil => intro env exp sp ctx c ctx' h; simp [translateCallbackStatements] at h
  | cons stmt rest ih =>
    intro env exp sp ctx c ctx' h ρs ρo v ha hs hv
    cases stmt with
    | returnStmt rp e =>
      cases e with
      | none => simp [translateCallbackStatements] at h
      | some e =>
        cases rest with
        | cons _ _ => simp [translateCallbackStatements] at h
        | nil =>
          simp only [translateCallbackStatements] at h
          have he := htr _ _ _ _ _ _ h ρs ρo v ha hs (by rwa [eval_value] at hv)
          simp [Eval.exec, Eval.execStmt, evalTop_ok m fuel he, Stmt.constAssignedIn]
    | varDecl ds d =>
      simp only [translateCallbackStatements, ite_state] at h
      split at h
      · simp at h
      rename_i hc
      simp only [pure_bind, bind_ok, orReject_ok] at h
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
        have hr := ih _ _ _ _ _ _ hb ((d.name, w) :: ρs) ((d.name, w) :: ρo) v
          (agree_cons ha _ _) (scoped_cons m hs _ _ _ _) hv
        have hstep : Eval.execStmt m fuel ρs (.varDecl ds d) =
            some (.normal ((d.name, w) :: ρs)) := by
          obtain ⟨kind, name, ty, init?⟩ := d
          simp only at hi ⊢
          subst hi
          simp [Eval.execStmt, evalTop_ok m fuel he]
        simp [Eval.exec, hc, hstep, hr]
    | _ => simp [translateCallbackStatements] at h

def blockMethodName : IR.ListMethod → String
  | .map => "map" | .filter => "filter" | .any => "some"
  | .all => "every" | .find => "find" | _ => ""

theorem blockMethodVal_sim {ρs ρo : Eval.Env N} {p : Param} {body : Stmt} {code : IR.Expr}
    (hb : ∀ w v, IR.Expr.eval fs fuel ((p.name, w) :: ρo) code = some v →
      (do let inner ← Eval.callbackEnv ρs p w
          Eval.execStmt m fuel inner body) = some (.ret (.ok v))) :
    ∀ (xs : List (Val N)) (method : IR.ListMethod) (v : Val N),
      (method = .map ∨ method = .filter ∨ method = .any ∨ method = .all ∨ method = .find) →
      outMethodVal fs fuel method ρo p.name code xs = some v →
      Eval.evalBlockArray m fuel ρs p body (blockMethodName method) xs = some v := by
  intro xs
  induction xs with
  | nil =>
    intro method v hm h
    cases method <;> simp [outMethodVal, IR.Expr.evalMap, IR.Expr.evalFilter, IR.Expr.evalFind,
      Eval.evalBlockArray, blockMethodName] at hm h ⊢ <;> exact h
  | cons w xs ih =>
    intro method v hm h
    cases hc : IR.Expr.eval fs fuel ((p.name, w) :: ρo) code with
    | none =>
      cases method <;> simp [outMethodVal, IR.Expr.evalMap, IR.Expr.evalFilter, IR.Expr.evalFind, hc] at hm h
    | some u =>
      have hs := hb w u hc
      cases he : Eval.callbackEnv ρs p w with
      | none => simp [he] at hs
      | some inner =>
        simp only [he, Option.bind_eq_bind, Option.bind_some] at hs
        cases method with
        | map =>
          simp only [outMethodVal, IR.Expr.evalMap, hc] at h
          cases hr : IR.Expr.evalMap fs fuel ρo p.name code xs with
          | none => simp [hr] at h
          | some vs =>
            simp [hr] at h
            subst v
            have ht := ih .map (.list vs) (by simp) (by simp [outMethodVal, hr])
            change Eval.evalBlockArray m fuel ρs p body "map" xs = some (.list vs) at ht
            simp [Eval.evalBlockArray, he, hs, blockMethodName, ht]
        | filter =>
          cases u <;> simp [outMethodVal, IR.Expr.evalFilter, hc] at h
          rename_i b
          cases hr : IR.Expr.evalFilter fs fuel ρo p.name code xs with
          | none => simp [hr] at h
          | some vs =>
            simp [hr] at h
            subst v
            have ht := ih .filter (.list vs) (by simp) (by simp [outMethodVal, hr])
            change Eval.evalBlockArray m fuel ρs p body "filter" xs = some (.list vs) at ht
            cases b <;> simp [Eval.evalBlockArray, he, hs, blockMethodName, Val.truthy, ht]
        | any =>
          cases u <;> simp [outMethodVal, IR.Expr.evalFind, hc] at h
          rename_i b
          cases b with
          | false =>
            have ht := ih .any v (by simp) (by simpa [outMethodVal] using h)
            simpa [Eval.evalBlockArray, he, hs, blockMethodName, Val.truthy] using ht
          | true => simpa [Eval.evalBlockArray, he, hs, blockMethodName, Val.truthy] using h
        | all =>
          cases u <;> simp [outMethodVal, IR.Expr.evalFind, hc] at h
          rename_i b
          cases b with
          | true =>
            have ht := ih .all v (by simp) (by simpa [outMethodVal] using h)
            simpa [Eval.evalBlockArray, he, hs, blockMethodName, Val.truthy] using ht
          | false => simpa [Eval.evalBlockArray, he, hs, blockMethodName, Val.truthy] using h
        | find =>
          cases u <;> simp [outMethodVal, IR.Expr.evalFind, hc] at h
          rename_i b
          cases b with
          | false =>
            have ht := ih .find v (by simp) (by simpa [outMethodVal] using h)
            simpa [Eval.evalBlockArray, he, hs, blockMethodName, Val.truthy] using ht
          | true => simpa [Eval.evalBlockArray, he, hs, blockMethodName, Val.truthy] using h
        | _ => simp at hm

omit [JSNumber N] [IR.Constants N] in
theorem lookup_isSome_of_mem {β : Type} {k : String} {v : β} :
    ∀ {l : List (String × β)}, (k, v) ∈ l → (l.lookup k).isSome
  | (j, w) :: l, h => by
    by_cases hj : k = j
    · subst hj; simp
    · have : (k == j) = false := by simpa using hj
      simp only [List.lookup_cons, this]
      rcases List.mem_cons.mp h with h | h
      · simp at h; exact absurd h.1 hj
      · exact lookup_isSome_of_mem h

theorem changesCaptured_false_of_scoped {env : Translate.Env} {ρ : Eval.Env N}
    {body : Stmt} (hs : Scoped m env ρ)
    (hc : env.locals.all (fun l => !body.changesName l.name) = true) (params : List String) :
    Eval.changesCaptured ρ params body = false := by
  apply List.any_eq_false.mpr
  intro p hp
  obtain ⟨hp, -⟩ := List.mem_filter.mp hp
  have hhas : env.has p.1 = true := by
    rw [← hs.1 p.1]
    exact lookup_isSome_of_mem hp
  simp only [Translate.Env.has, Translate.Env.lookup, Option.isSome_iff_exists] at hhas
  obtain ⟨l, hl⟩ := hhas
  have hln : l.name = p.1 := by simpa using List.find?_some hl
  have hh := List.all_eq_true.mp hc l (List.mem_of_find?_eq_some hl)
  simpa [hln] using hh

omit [IR.Constants N] in
theorem eval_blockArrayMethod (sp sp' sa : Span) (par : Bool) (recv : Expr) (name : String) (p : Param)
    (body : Stmt) (hr : recv.namesGlobal = false) (ρ : Eval.Env N)
    (hc : Eval.changesCaptured ρ p.boundNames body = false) :
    Eval.eval m fuel ρ (.call sp (.member sp' recv name) [.arrowBlock sa par [p] body]) =
      (Eval.eval m fuel ρ recv).bind fun
        | .list items => Eval.evalBlockArray m fuel ρ p body name items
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
  · rw [hR]
    cases r with
    | none => rfl
    | some v => cases v <;> simp [hc]
  all_goals first | exact hr' | exact hrM | exact hrO | exact hrD |
    (intro _ h _; exact hrD _ h) | (intro s h; intros; exact absurd h (hrO s)) |
    (intro s h; intros; exact absurd h (hj s))

theorem translateBlockArrayMethod_sound
    {tr : Translate.Env → Option Ty → Expr → TM Code}
    (htr : ∀ env exp e ctx c ctx', tr env exp e ctx = .ok c ctx' →
      Sim (N := N) m fs fuel env e c.code)
    {env : Translate.Env} {exp : Option Ty} {s : Span} {recv : Expr} {method : IR.ListMethod}
    {p : Param} {bs : Span} {ss : List Stmt} {ctx ctx' : Ctx} {c : Code}
    (h : translateBlockArrayMethod tr env exp s recv method p bs ss ctx = .ok c ctx')
    {sp sa : Span} {par : Bool} {name : String} (hname : listMethod? name = some method) :
    Sim (N := N) m fs fuel env
      (.call s (.member sp recv name) [.arrowBlock sa par [p] (.block bs ss)]) c.code := by
  simp only [translateBlockArrayMethod, ite_state] at h
  split at h <;> simp only [pure_bind, bind_ok, reject_ne_ok, false_and, exists_false] at h
  rename_i hm
  obtain ⟨_, s₁, hp, h⟩ := h
  have hpattern := checkNamedParam_ok hp
  simp only [ite_state] at h
  split at h <;> try { simp only [bind_ok, reject_ne_ok, false_and, exists_false] at h }
  rename_i hchanges
  split at h
  · simp at h
  rename_i hr
  simp only [bind_ok, orReject_ok] at h
  obtain ⟨xs, s₂, hxs, elem, s₃, ⟨_, rfl⟩, _, s₄, _, inner, s₅, hd,
    b, s₆, hb, type, s₇, _, h⟩ := h
  simp only [pure_ok] at h
  obtain ⟨rfl, -⟩ := h
  obtain ⟨-, rfl, -⟩ := declare_ok hd
  have hm' : method = .map ∨ method = .filter ∨ method = .any ∨ method = .all ∨ method = .find := by
    cases method <;> simp_all [BEq.beq, tolean.IR.instBEqListMethod.beq]
  have hn : name = blockMethodName method := by
    unfold listMethod? at hname
    repeat' split at hname
    all_goals try simp only [Option.some.injEq] at hname
    all_goals cases hname
    all_goals simp_all [blockMethodName]
  intro ρs ρo v ha hs hv
  obtain ⟨items, hitems, hval⟩ := out_listMethod fs fuel hv
  rw [eval_value] at hitems
  have hrecv := htr _ _ _ _ _ _ hxs ρs ρo _ ha hs hitems
  have hc := changesCaptured_false_of_scoped m hs (by simpa using hchanges) p.boundNames
  rw [eval_blockArrayMethod m fuel _ _ _ _ _ _ _ _ (by simpa using hr) _ hc, hrecv]
  simp only [Option.bind_some]
  rw [hn]
  apply blockMethodVal_sim m fs fuel (code := b.value) ?_ items method v hm' hval
  intro w u hu
  have hbody := translateCallbackStatements_sound m fs fuel htr _ _ _ _ _ _ _ hb
    ((p.name, w) :: ρs) ((p.name, w) :: ρo) u (agree_cons ha _ _)
    (scoped_cons m hs _ _ _ _) hu
  simp [callbackEnv_named hpattern, Eval.execStmt, hbody]

omit [JSNumber N] [IR.Constants N] in
theorem blockCallbackOf_some {args : List Expr} {p : Param} {bs : Span} {ss : List Stmt}
    (h : blockCallbackOf args = some (p, bs, ss)) :
    ∃ sa par, args = [.arrowBlock sa par [p] (.block bs ss)] := by
  unfold blockCallbackOf at h
  split at h
  · cases h; exact ⟨_, _, rfl⟩
  · cases h

theorem translateArrayMethod_sound {F : Nat}
    (ihE : ∀ env exp e ctx c ctx', translateExpr F env exp e ctx = .ok c ctx' →
      Sim (N := N) m fs fuel env e c.code)
    {env : Translate.Env} {exp : Option Ty} {s : Span} {recv : Expr} {method : IR.ListMethod}
    {args : List Expr} {ctx ctx' : Ctx} {c : Code}
    (h : translateArrayMethod (F + 1) env exp s recv method args ctx = .ok c ctx')
    {sp : Span} {name : String} (hname : listMethod? name = some method) :
    Sim (N := N) m fs fuel env (.call s (.member sp recv name) args) c.code := by
  cases hblock : blockCallbackOf args with
  | none => exact translateArrayMethod_expression_sound m fs fuel ihE hblock h hname
  | some result =>
    obtain ⟨p, bs, ss⟩ := result
    obtain ⟨sa, par, rfl⟩ := blockCallbackOf_some hblock
    simp only [translateArrayMethod, hblock, bind_ok, pure_ok] at h
    obtain ⟨c', st, hb, rfl, rfl⟩ := h
    exact translateBlockArrayMethod_sound m fs fuel ihE hb hname

end tolean.TypeScript.Proof
