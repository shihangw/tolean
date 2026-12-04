import tolean.TypeScript.Proof.Callable

/-!
Syntax-to-closure array calls. Application is proved in Callable; methods
use the generic callback refinement theorem, independently of body form.
-/
namespace tolean.TypeScript.Proof

open tolean tolean.TypeScript Syntax Translate
open tolean.TypeScript.Eval (Val Outcome)

variable {N : Type} [JSNumber N] [IR.Constants N]
variable (m : Eval.Scope) (fs : List (DeclRef × List String × IR.Body)) (fuel : Nat)

theorem translateCallback_return
    (tr : Translate.Env → Option Ty → Expr → TM Code)
    (env : Translate.Env) (expected : Option Ty)
    (params : List (Nat × String × IR.Ty)) (reads : List (String × Ty × IR.Expr)) (e : Expr) :
    translateCallback tr env expected params reads (Eval.callbackReturn e) =
      (do let b ← tr env expected e; pure (b, ⟨params, letsIn reads b.value⟩)) := rfl

omit [JSNumber N] [IR.Constants N] in
theorem callbackListMethod?_operation {method : ArrayCallback.Method}
    {callback : tolean.IR.Lambda IR.Ty IR.Expr} {op : IR.ListMethod}
    (h : callbackListMethod? method callback = some op) :
    IR.callbackOperation op = method := by
  cases method <;> simp only [callbackListMethod?] at h
  all_goals first
    | (cases h; rfl)
    | contradiction
    | (split at h <;> cases h <;> rfl)
    | (cases hp : callback.param? 1 <;> simp [hp] at h
       cases h; rfl)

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
theorem eval_callbackMethod (sp sp' : Span) (recv arrow : Expr) (tail : List Expr)
    (name : String) (method : ArrayCallback.Method) (params : List Param) (body : Stmt)
    (hr : recv.namesGlobal = false)
    (hn : Eval.callbackMethod? name = some method)
    (ha : Eval.arrowClosure? arrow = some (params, body))
    (ρ : Eval.Env N) (items : List (Val N))
    (hx : Eval.eval m fuel ρ recv = some (.list items)) :
    Eval.eval m fuel ρ (.call sp (.member sp' recv name) (arrow :: tail)) =
      (do let layout ← Eval.callbackLayout? method params
          if Eval.changesCaptured ρ (params.flatMap Param.boundNames) body then none
          if name == "sort" && !recv.isArrayLiteral then none
          let init ← match method, tail with
            | .reduce, [initial] => some <$> Eval.eval m fuel ρ initial
            | .reduce, _ => none
            | _, [] => some none
            | _, _ => none
          ArrayCallback.run Eval.arrayCallbackModel method
            (Eval.applyCallback m fuel ρ (Eval.bindCallbackArgs layout) body) items init) := by
  rw [Eval.eval]
  · simp only [hx, hn, Option.bind_eq_bind, Option.bind_some]
    split
    · simp_all
    · rename_i ps b hclose
      have hp : (params, body) = (ps, b) := by simpa [ha] using hclose
      cases hp
      cases method <;> rcases tail with _ | ⟨_, _ | ⟨_, _⟩⟩ <;> rfl
  all_goals intros; subst_vars; simp_all [Expr.namesGlobal, Eval.callbackMethod?]

omit [JSNumber N] [IR.Constants N] in
theorem callbackCheck_ok {s : Span} {ok : Bool} {message : String} {ctx ctx' : Ctx}
    {u : Unit} (h : callbackCheck s ok message ctx = .ok u ctx') : ok = true := by
  unfold callbackCheck at h
  split at h
  · assumption
  · simp at h

omit [JSNumber N] [IR.Constants N] in
theorem checkCallbackSort_ok {s : Span} {recv : Expr} {method : ArrayCallback.Method}
    {name : String} {ctx ctx' : Ctx} {u : Unit}
    (h : checkCallbackSort s recv method name ctx = .ok u ctx')
    (hn : Eval.callbackMethod? name = some method) :
    (name == "sort" && !recv.isArrayLiteral) = false := by
  by_cases hm : method = .sort
  · subst method
    change ((callbackCheck s (!(name == "sort" && !recv.isArrayLiteral))
      "'sort' changes the array that it sorts, so it may sort only a new array, such as [...xs].sort(cmp); use xs.toSorted(cmp)" >>=
        fun _ => requireFeature s (if name == "sort" then .stableSort else .arrayToSorted)) ctx) =
        .ok u ctx' at h
    obtain ⟨_, st, hc, _⟩ := bind_ok.mp h
    have hh := callbackCheck_ok hc
    cases hg : (name == "sort" && !recv.isArrayLiteral) with
    | false => rfl
    | true => rw [hg] at hh; cases hh
  · have hns : name ≠ "sort" := by
      intro he
      subst name
      simp only [Eval.callbackMethod?, Option.some.injEq] at hn
      exact hm hn.symm
    simp [hns]

omit [JSNumber N] [IR.Constants N] in
theorem callbackInitial_cases {tr : Translate.Env → Option Ty → Expr → TM Code}
    {env : Translate.Env} {exp : Option Ty} {s : Span} {method : ArrayCallback.Method}
    {name : String} {tail : List Expr} {initial : Option Code} {ctx ctx' : Ctx}
    (h : callbackInitial tr env exp s method name tail ctx = .ok initial ctx') :
    (method = .reduce ∧ ∃ e b, tail = [e] ∧ initial = some b ∧
      tr env exp e ctx = .ok b ctx') ∨
    (method ≠ .reduce ∧ tail = [] ∧ initial = none) := by
  by_cases hm : method = .reduce
  · subst method
    cases tail with
    | nil => simp [callbackInitial] at h
    | cons e rest =>
      cases rest with
      | nil =>
        simp only [callbackInitial, map_ok] at h
        obtain ⟨b, hb, rfl⟩ := h
        exact .inl ⟨rfl, e, b, rfl, rfl, hb⟩
      | cons _ _ => simp [callbackInitial] at h
  · cases method <;> try contradiction
    all_goals
      cases tail with
      | nil =>
        simp only [callbackInitial, pure_ok] at h
        obtain ⟨rfl, -⟩ := h
        exact .inr ⟨by decide, rfl, rfl⟩
      | cons _ _ => simp [callbackInitial] at h

theorem out_listFold {items init : IR.Expr}
    {callback : tolean.IR.Lambda IR.Ty IR.Expr} {info : IR.CallbackInfo IR.TyExt}
    {ρ : Eval.Env N} {v : Val N}
    (h : IR.Expr.eval fs fuel ρ (.listFold items init callback info) = some v) :
    ∃ xs initial, IR.Expr.eval fs fuel ρ items = some (.list xs) ∧
      IR.Expr.eval fs fuel ρ init = some initial ∧
      ArrayCallback.run Eval.arrayCallbackModel .reduce
        (IR.Expr.evalLambda fs fuel ρ callback) xs (some initial) = some v := by
  simp only [IR.Expr.eval] at h
  cases hx : IR.Expr.eval fs fuel ρ items with
  | none => simp [hx] at h
  | some w =>
    cases w <;> simp [hx] at h
    rename_i xs
    cases hi : IR.Expr.eval fs fuel ρ init with
    | none => simp [hi] at h
    | some initial =>
      simp only [hi, Option.bind_some] at h
      exact ⟨xs, initial, rfl, rfl, h⟩

theorem translateCallbackMethod_sound
    {tr : Translate.Env → Option Ty → Expr → TM Code}
    (htr : ∀ env exp e ctx c ctx', tr env exp e ctx = .ok c ctx' →
      Sim (N := N) m fs fuel env e c.code)
    {env : Translate.Env} {exp : Option Ty} {s : Span} {recv : Expr}
    {method : ArrayCallback.Method} {name : String} {args : List Expr}
    {ctx ctx' : Ctx} {c : Code}
    (h : translateCallbackMethod tr env exp s recv method name args ctx = .ok c ctx')
    (hn : Eval.callbackMethod? name = some method) {sp : Span} :
    Sim (N := N) m fs fuel env (.call s (.member sp recv name) args) c.code := by
  cases args with
  | nil => simp [translateCallbackMethod] at h
  | cons arrow tail =>
    rw [translateCallbackMethod] at h
    simp only [bind_ok, orReject_ok] at h
    obtain ⟨⟨params, body⟩, st₀, ⟨hArrow, rfl⟩, layout, st₁, ⟨hLayout, rfl⟩, h⟩ := h
    obtain ⟨_, st₂, hCapture, _, st₃, hSort, _, st₄, hGlobal,
      xs, st₅, hRecv, elem, st₆, ⟨hElem, rfl⟩, _, st₇, hMaybe,
      initial, st₈, hInitial, _, st₉, hInitialType,
      ⟨inner, binders, reads⟩, st₁₀, hPrep, ⟨b, callback⟩, st₁₁, hLower, h⟩ := h
    have hGlobalFalse : recv.namesGlobal = false := by
      have hh := callbackCheck_ok hGlobal
      simpa using hh
    have hCapAll := callbackCheck_ok hCapture
    have hSortFalse := checkCallbackSort_ok hSort hn
    have hFinish (ρs ρo : Eval.Env N) (v : Val N) (items : List (Val N)) (iv : Option (Val N))
        (ha : Agree ρs ρo) (hs : Scoped m env ρs)
        (hx : IR.Expr.eval fs fuel ρo xs.value = some (.list items))
        (hi : (match method, tail with
          | .reduce, [initial] => some <$> Eval.eval m fuel ρs initial
          | .reduce, _ => none
          | _, [] => some none
          | _, _ => none) = some iv)
        (hv : ArrayCallback.run Eval.arrayCallbackModel method
          (IR.Expr.evalLambda fs fuel ρo callback) items iv = some v) :
        Eval.eval m fuel ρs (.call s (.member sp recv name) (arrow :: tail)) = some v := by
      have hx' := htr _ _ _ _ _ _ hRecv ρs ρo (.list items) ha hs
        (by rwa [eval_value] at hx)
      have hCaptured := changesCaptured_false_of_scoped m hs hCapAll (params.flatMap Param.boundNames)
      rw [eval_callbackMethod m fuel s sp recv arrow tail name method params body hGlobalFalse hn hArrow _ _ hx']
      simp only [hLayout, Option.bind_eq_bind, Option.bind_some, hCaptured, hSortFalse,
        Bool.false_eq_true, ↓reduceIte, pure_bind]
      have hApp := callable_refines m fs fuel htr hPrep hLower ha hs
      have hApp' : Callback.Refines (IR.Expr.evalLambda fs fuel ρo callback)
          (Eval.applyCallback m fuel ρs (Eval.bindCallbackArgs layout) body) := by
        have he : (fun x : Nat × Param => (x.fst, x.snd)) = id := by
          funext x; cases x; rfl
        simpa only [List.map_map, Function.comp_def, he, List.map_id] using hApp
      have hrun := ArrayCallback.run_refines hApp' _ _ _ _
        (fun hcmp _ hsorted => sortValues_sim hcmp hsorted) v hv
      cases method <;> rcases tail with _ | ⟨_, _ | ⟨_, _⟩⟩
      all_goals first
        | (cases hi; exact hrun)
        | (simpa only [hi, Option.bind_some] using hrun)
    rcases callbackInitial_cases hInitial with
      ⟨rfl, e, init, rfl, rfl, hInit⟩ | ⟨hNotReduce, rfl, rfl⟩
    · simp only [bind_ok, pure_ok] at h
      obtain ⟨_, st, _, hCode, -⟩ := h
      cases hCode
      intro ρs ρo v ha hs hv
      obtain ⟨items, iv, hx, hi, hrun⟩ := out_listFold fs fuel hv
      have hi' := htr _ _ _ _ _ _ hInit ρs ρo iv ha hs (by rwa [eval_value] at hi)
      exact hFinish ρs ρo v items (some iv) ha hs hx (by simp [hi']) hrun
    · cases method <;> try contradiction
      all_goals
        simp only [bind_ok, orReject_ok, pure_ok] at h
        obtain ⟨lm, st, ⟨hMethod, rfl⟩, result, st', _, hCode, -⟩ := h
        cases hCode
        intro ρs ρo v ha hs hv
        obtain ⟨items, hx, hrun⟩ := out_listMethod fs fuel hv
        rw [callbackListMethod?_operation hMethod] at hrun
        exact hFinish ρs ρo v items none ha hs hx rfl hrun

omit [JSNumber N] [IR.Constants N] in
theorem listMethod?_callback {name : String} {method : IR.ListMethod}
    (h : listMethod? name = some method) :
    name = callbackMethodName method ∧
      Eval.callbackMethod? name = some (IR.callbackOperation method) := by
  unfold listMethod? at h
  repeat' split at h
  all_goals first
    | (simp at h; done)
    | (simp only [Option.some.injEq] at h
       subst method
       simp_all [callbackMethodName, Eval.callbackMethod?, IR.callbackOperation])

theorem translateArrayMethod_sound {F : Nat}
    (ihE : ∀ env exp e ctx c ctx', translateExpr F env exp e ctx = .ok c ctx' →
      Sim (N := N) m fs fuel env e c.code)
    {env : Translate.Env} {exp : Option Ty} {s : Span} {recv : Expr} {method : IR.ListMethod}
    {args : List Expr} {ctx ctx' : Ctx} {c : Code}
    (h : translateArrayMethod (F + 1) env exp s recv method args ctx = .ok c ctx')
    {sp : Span} {name : String} (hname : listMethod? name = some method) :
    Sim (N := N) m fs fuel env (.call s (.member sp recv name) args) c.code := by
  obtain ⟨rfl, hn⟩ := listMethod?_callback hname
  exact translateCallbackMethod_sound m fs fuel ihE h hn

theorem translateReduce_sound {F : Nat}
    (ihE : ∀ env exp e ctx c ctx', translateExpr F env exp e ctx = .ok c ctx' →
      Sim (N := N) m fs fuel env e c.code)
    {env : Translate.Env} {exp : Option Ty} {s : Span} {recv : Expr} {args : List Expr}
    {ctx ctx' : Ctx} {c : Code}
    (h : translateReduce (F + 1) env exp s recv args ctx = .ok c ctx') {sp : Span} :
    Sim (N := N) m fs fuel env (.call s (.member sp recv "reduce") args) c.code :=
  translateCallbackMethod_sound m fs fuel ihE h rfl

theorem translateSort_sound {F : Nat}
    (ihE : ∀ env exp e ctx c ctx', translateExpr F env exp e ctx = .ok c ctx' →
      Sim (N := N) m fs fuel env e c.code)
    {env : Translate.Env} {s : Span} {recv : Expr} {method : String} {args : List Expr}
    {ctx ctx' : Ctx} {c : Code}
    (h : translateSort (F + 1) env s recv method args ctx = .ok c ctx')
    (hmethod : method = "toSorted" ∨ method = "sort") {sp : Span} :
    Sim (N := N) m fs fuel env (.call s (.member sp recv method) args) c.code := by
  exact translateCallbackMethod_sound m fs fuel ihE h
    (by rcases hmethod with rfl | rfl <;> rfl)

end tolean.TypeScript.Proof
