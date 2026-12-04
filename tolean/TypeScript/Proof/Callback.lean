import tolean.TypeScript.Proof.CallbackBody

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
  intro ss env exp sp ctx c ctx' h
  change compileCallbackBody ctx.fuel tr env exp sp ss ctx = .ok c ctx' at h
  exact (compileCallbackBody_sound m fs fuel htr ctx.fuel).1 ss env exp sp ctx c ctx' h

theorem translateCallback_return
    (tr : Translate.Env → Option Ty → Expr → TM Code)
    (env : Translate.Env) (expected : Option Ty)
    (params : List (Nat × String × IR.Ty)) (reads : List (String × Ty × IR.Expr)) (e : Expr) :
    translateCallback tr env expected params reads (Eval.callbackReturn e) =
      (do let b ← tr env expected e; pure (b, ⟨params, letsIn reads b.value⟩)) := rfl

omit [JSNumber N] [IR.Constants N] in
theorem callbackExpression?_block_some {bs : Span} {ss : List Stmt} {e : Expr}
    (h : callbackExpression? (.block bs ss) = some e) :
    ∃ rs, ss = [.returnStmt rs (some e)] := by
  simp only [callbackExpression?, blockStatements] at h
  split at h
  · cases h; exact ⟨_, rfl⟩
  · cases h

theorem translateCallback_body_sound
    {tr : Translate.Env → Option Ty → Expr → TM Code}
    (htr : ∀ env exp e ctx c ctx', tr env exp e ctx = .ok c ctx' →
      Sim (N := N) m fs fuel env e c.code)
    {env : Translate.Env} {exp : Option Ty} {params : List (Nat × String × IR.Ty)}
    {reads : List (String × Ty × IR.Expr)} {bs : Span} {ss : List Stmt}
    {ctx ctx' : Ctx} {b : Code} {callback : tolean.IR.Lambda IR.Ty IR.Expr}
    (h : translateCallback tr env exp params reads (.block bs ss) ctx = .ok (b, callback) ctx') :
    callback = ⟨params, letsIn reads b.value⟩ ∧
      ∀ (ρs ρo : Eval.Env N) (v : Val N), Agree ρs ρo → Scoped m env ρs →
        IR.Expr.eval fs fuel ρo b.value = some v →
        Eval.exec m fuel ρs ss = some (.ret (.ok v)) := by
  cases hsingle : callbackExpression? (.block bs ss) with
  | none =>
    simp only [translateCallback, hsingle, bind_ok, pure_ok] at h
    obtain ⟨c, st, hc, he, -⟩ := h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    exact ⟨rfl, translateCallbackStatements_sound m fs fuel htr _ _ _ _ _ _ _ hc⟩
  | some e =>
    simp only [translateCallback, hsingle, bind_ok, pure_ok] at h
    obtain ⟨c, st, hc, he, -⟩ := h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    refine ⟨rfl, ?_⟩
    obtain ⟨rs, rfl⟩ := callbackExpression?_block_some hsingle
    intro ρs ρo v ha hs hv
    have he := htr _ _ _ _ _ _ hc ρs ρo v ha hs (by rwa [eval_value] at hv)
    simp [Eval.exec, Eval.execStmt, Stmt.constAssignedIn_nil, evalTop_ok m fuel he]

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
    simp only [translateArrayMethod, hblock, hidx, translateCallback_return, bind_assoc, pure_bind] at h
    split at h
    · simp at h
    rename_i hr
    simp only [bind_ok, orReject_ok] at h
    obtain ⟨xs, s₂, hxs, elem, s₃, ⟨helem, rfl⟩, -, s₄, -, -, s₅, -, withIndex, s₆, hd1, ⟨inner, x, reads⟩, s₇,
      hd2, b, s₈, hb, type, s₉, -, h⟩ := h
    simp only [pure_ok] at h
    obtain ⟨rfl, -⟩ := h
    obtain ⟨-, rfl, -⟩ := declare_ok hd1
    have hbody : Sim (N := N) m fs fuel _ body b.value := fun ρs ρo w ha hs hw =>
      ihE _ _ _ _ _ _ hb ρs ρo w ha hs (by rwa [eval_value] at hw)
    obtain ⟨hnew, hcb⟩ := declareCallbackParam_sound m fs fuel hd2 hbody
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
    simp only [translateArrayMethod, hblock, hidx, translateCallback_return, bind_assoc,
      pure_bind, bind_ok, orReject_ok] at h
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

theorem translateReduce_sound {F : Nat}
    (ihE : ∀ env exp e ctx c ctx', translateExpr F env exp e ctx = .ok c ctx' →
      Sim (N := N) m fs fuel env e c.code)
    {env : Translate.Env} {exp : Option Ty} {s : Span} {recv : Expr} {args : List Expr}
    {ctx ctx' : Ctx} {c : Code}
    (h : translateReduce (F + 1) env exp s recv args ctx = .ok c ctx') {sp : Span} :
    Sim (N := N) m fs fuel env (.call s (.member sp recv "reduce") args) c.code := by
  simp only [translateReduce, translateCallback_return, bind_assoc, pure_bind,
    bind_ok, orReject_ok] at h
  obtain ⟨⟨a, p, body, init⟩, s₁, ⟨hcb, rfl⟩, h⟩ := h
  obtain ⟨hpa, sa, par, rfl⟩ := reducerOf_some hcb
  simp only [ite_state] at h
  split at h
  · simp only [bind_ok, reject_ne_ok, false_and, exists_false] at h
  rename_i hnn
  simp only [bind_ok, orReject_ok] at h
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

theorem translateSort_sound {F : Nat}
    (ihE : ∀ env exp e ctx c ctx', translateExpr F env exp e ctx = .ok c ctx' →
      Sim (N := N) m fs fuel env e c.code)
    {env : Translate.Env} {s : Span} {recv : Expr} {method : String} {args : List Expr}
    {ctx ctx' : Ctx} {c : Code}
    (h : translateSort (F + 1) env s recv method args ctx = .ok c ctx')
    (hmethod : method = "toSorted" ∨ method = "sort") {sp : Span} :
    Sim (N := N) m fs fuel env (.call s (.member sp recv method) args) c.code := by
  simp only [translateSort, translateCallback_return, bind_assoc, pure_bind] at h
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
  simp only [bind_ok, requireFeature_ok, ite_state] at h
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
  simp only [outMethodVal, letsIn] at hval
  simp only [Option.bind_some, methodVal]
  cases hys : Eval.sortValues (IR.Expr.evalCompare fs fuel ρo p.name q.name b.value) items with
  | none => rw [hys] at hval; cases hval
  | some ys =>
    rw [hys] at hval
    rw [sortValues_sim (fun x _ y _ o hxy => evalCompare_sim m fs fuel hb2 x y o hxy) hys]
    exact hval

def blockMethodName : IR.ListMethod → String
  | .map => "map" | .filter => "filter" | .any => "some"
  | .all => "every" | .find => "find" | _ => ""

theorem callbackBlockApply_refines {ρs ρo : Eval.Env N} {p : Param}
    {body : Stmt} {code : IR.Expr}
    (hb : ∀ w v, IR.Expr.eval fs fuel ((p.name, w) :: ρo) code = some v →
      (do let inner ← Eval.callbackEnv ρs p w
          Eval.execStmt m fuel inner body) = some (.ret (.ok v))) :
    Callback.Refines (IR.Expr.evalCallback fs fuel ρo [(0, p.name)] code)
      (Eval.applyCallback m fuel ρs (Eval.bindCallbackArgs [(0, p)]) body) := by
  intro args v hv
  have hh := hb (args[0]?.getD .undefined) v (by simpa [IR.Expr.evalCallback] using hv)
  have hc : Eval.applyCallbackBody m fuel ρs (Eval.bindCallbackArgs [(0, p)]) body args =
      some (.ret (.ok v)) := by
    simpa [Eval.applyCallbackBody, Eval.bindCallbackArgs, Eval.callbackEnv,
      List.reverse_append, Option.bind_assoc] using hh
  simp [Eval.applyCallback, hc]

theorem blockMethodVal_sim {ρs ρo : Eval.Env N} {p : Param} {body : Stmt} {code : IR.Expr}
    (hb : ∀ w v, IR.Expr.eval fs fuel ((p.name, w) :: ρo) code = some v →
      (do let inner ← Eval.callbackEnv ρs p w
          Eval.execStmt m fuel inner body) = some (.ret (.ok v))) :
    ∀ (xs : List (Val N)) (method : IR.ListMethod) (v : Val N),
      (method = .map ∨ method = .filter ∨ method = .any ∨ method = .all ∨ method = .find) →
      outMethodVal fs fuel method ρo p.name code xs = some v →
      Eval.evalBlockArray m fuel ρs p body (blockMethodName method) xs = some v := by
  intro xs method v hm h
  have hp : IR.callbackParameters p.name method = [(0, p.name)] := by
    cases method <;> simp_all [IR.callbackParameters]
  have hn : Eval.callbackMethod? (blockMethodName method) = some (IR.callbackOperation method) := by
    cases method <;> simp_all [Eval.callbackMethod?, blockMethodName, IR.callbackOperation]
  rw [outMethodVal_run, hp] at h
  simp only [Eval.evalBlockArray, hn, Option.bind_some]
  exact ArrayCallback.run_refines (callbackBlockApply_refines m fs fuel hb) _ _ xs none
    (fun hc _ hs => sortValues_sim hc hs) v h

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
    ⟨b, callback⟩, s₆, hb, type, s₇, _, h⟩ := h
  simp only [pure_ok] at h
  obtain ⟨rfl, -⟩ := h
  obtain ⟨rfl, hbody⟩ := translateCallback_body_sound m fs fuel htr hb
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
  have hparams : [(0, p.name)] = IR.callbackParameters p.name method := by
    cases method <;> simp_all [IR.callbackParameters]
  rw [← outMethodVal_lambda fs fuel method ρo p.name _ items (by simpa using hparams)] at hval
  rw [eval_value] at hitems
  have hrecv := htr _ _ _ _ _ _ hxs ρs ρo _ ha hs hitems
  have hc := changesCaptured_false_of_scoped m hs (by simpa using hchanges) p.boundNames
  rw [eval_blockArrayMethod m fuel _ _ _ _ _ _ _ _ (by simpa using hr) _ hc, hrecv]
  simp only [Option.bind_some]
  rw [hn]
  apply blockMethodVal_sim m fs fuel (code := b.value) ?_ items method v hm' hval
  intro w u hu
  have hbody := hbody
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
