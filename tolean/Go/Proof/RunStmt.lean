import tolean.Go.Proof.RunWriter
import tolean.Go.Proof.RunWhile
import tolean.Go.Proof.RunHeld

/-!
The two interpreters agree on basic statements.

When basic code (`BasicCode`) starts in related states and calls agree,
each outcome of `Spec/Eval.lean` has a match in `Spec/Run.lean` with some fuel.
The runs end in related states with related results, or both have the same panic
(`code_agrees`). By `grows`, every larger fuel gives the same end.
-/
namespace tolean.Go.Run

open tolean.Go.Syntax
open tolean.Go.Memory (Store load store alloc)
open tolean.Go.Eval (BinOp AssignKind)

variable {p : Program} {O : Nat → Prop} {S : Sigs} {b : Base p S.start} {m : Store} {E : Eval.Env} {κ : List Kind}

theorem runCode_mono (R : Env) (c : Code) : Mono (runCode p · R c) := fun le => runCode_le le R c

theorem evalMulti_mono (R : Env) (es : List Expr) : Mono (evalMulti p · R es) :=
  Le.of_succ fun n => (grows p n).evalMulti R es

/-- A step that does not depend on the fuel. -/
theorem const_mono {α : Type} (x : M α) : Mono fun _ => x := fun _ => .refl _

/-- The rest of a list of statements after the first one. -/
def rest (p : Program) (n : Nat) (ss : List Stmt) : Flow × Env → M (Flow × Env)
  | (.normal, R) => execList p n R ss
  | r => pure r

theorem execList_eq (n : Nat) (R : Env) (st : Stmt) (ss : List Stmt) :
    execList p (n + 1) R (st :: ss) = exec p n R st >>= rest p n ss := by
  rw [execList]
  refine congrArg _ (funext fun r => ?_)
  obtain ⟨_ | _, _⟩ := r <;> rfl

theorem rest_mono (ss : List Stmt) (r : Flow × Env) : Mono (rest p · ss r) := by
  intro n k le
  obtain ⟨_ | _ | _ | _, R⟩ := r
  · exact Le.of_succ (fun n => (grows p n).execList R ss) le
  all_goals exact .refl _

theorem exec_assign (n : Nat) (R : Env) (sp : Span) (l e : Expr) :
    exec p (n + 1) R (.assign sp "=" [l] [e]) = operands p n R [l] >>= fun os =>
      evalMulti p n R [e] >>= fun vs => assignAll p R "=" [l] os vs := by
  rw [exec]
  simp

theorem operands_ident {R : Env} {x : String} {a : Nat} {t : Ty} (hx : x ≠ "_")
    (hR : R.flatten.lookup x = some (a, t)) (s : Span) :
    operands p 2 R [.ident s x] m = some (.ok [.place { addr := a } [] t], m) := by
  have : operand p 1 R (.ident s x) = pure (.place { addr := a } [] t) := by
    unfold operand
    simp [hx, find_eq, hR]
  simp [operands, this]

/-- Assign to a variable. -/
theorem assign_place {a : Nat} {t s : Ty} {w w' : Memory.Val} {m' : Store}
    (h : assignable p t (w, s) = some w') (hs : store m { addr := a } w' = some m') :
    Operand.assign p (.place { addr := a } [] t) (w, s) m = some (.ok (), m') := by
  simp [Operand.assign, Operand.locate, partOf, Part.steps, ofRes, writes, ofOption, bind_apply, h, hs]
  rfl

/-- Assign to an element of a slice. -/
theorem assign_elem {r : Option Memory.SliceRef} {i : Int} {l : Memory.Place} {t s : Ty}
    {w w' : Memory.Val} {m' : Store} (h : assignable p t (w, s) = some w')
    (hl : Memory.elemPlace r i = .ok l) (hs : store m l w' = some m') :
    Operand.assign p (.elem r i [] t) (w, s) m = some (.ok (), m') := by
  simp [Operand.assign, Operand.locate, partOf, Part.steps, ofRes, writes, ofOption, bind_apply, h, hs, hl]
  rfl

theorem operands_elem {n : Nat} {R : Env} {x : String} {a : Nat} {t u : Ty} {r : Option Memory.SliceRef}
    {i : Expr} {sl sx : Span} (hx : x ≠ "_") (hR : R.flatten.lookup x = some (a, t))
    (hl : load m { addr := a } = some (.slice r)) (hu : under p t = some (.slice u)) :
    operands p (n + 3) R [.index sl (.ident sx x) i] m =
      (eval p (n + 1) R i >>= fun v => asInt v >>= fun j => pure [.elem r j [] u]) m := by
  have h1 : operand p (n + 1) R (.ident sx x) = pure (.place { addr := a } [] t) := by
    unfold operand
    simp [hx, find_eq, hR]
  have h2 : (Operand.place { addr := a } [] t).read p m = some (.ok (.slice r, t), m) := by
    simp [Operand.read, Operand.locate, partOf, Part.steps, ofRes, reads, ofOption, bind_apply, hl]
  rw [operands, operand, h1]
  simp only [Operand.type, pure_bind, ofOption, hu, bind_assoc, operands]
  rw [bind_apply, h2]
  simp only [bind_assoc, pure_bind]

/-- A call of `append` in `Spec/Run.lean`. -/
theorem eval_append_call {n : Nat} {R : Env} {x : String} {a : Nat} {t u : Ty} {r : Option Memory.SliceRef}
    {es : List Expr} {z : Memory.Val} {sc sf sx : Span} (hw : p.impl.width = 64)
    (hf : p.funcs.lookup "append" = none) (hT : p.types.lookup "append" = none)
    (hN : p.names.contains "append" = false) (hG : R.find "append" = none)
    (hx : x ≠ "_") (hR : R.flatten.lookup x = some (a, t)) (hl : load m { addr := a } = some (.slice r))
    (hu : under p t = some (.slice u)) (hz : zero p u = some z) :
    eval p (n + 6) R (.call sc (.ident sf "append") (.ident sx x :: es) false) m =
      (evalList p (n + 2) R es >>= fun vs => ofOption (vs.mapM (Run.assignable p u)) >>= fun us =>
        get >>= fun m => ofOption (Memory.append m z (p.impl.spare m) r us) >>= fun (r, m) =>
          set m >>= fun _ => pure (.slice r, t)) m := by
  have hty : typeOf p (.ident sf "append") = none := by
    simp only [typeOf, typeFuel, typeAt, hT, hN]; rfl
  have h1 : eval p (n + 2) R (.ident sx x) m = some (.ok (.slice r, t), m) := by
    rw [eval]
    unfold operand
    simp [hx, find_eq, hR, Operand.read, Operand.locate, partOf, Part.steps, ofRes, reads, ofOption,
      bind_apply, hl]
  rw [eval, operand, call]
  simp only [stripParens, hG, hf, hty, hN, Option.isSome_none, Bool.false_eq_true, if_false]
  rw [builtin]
  simp only [hw, basicType, ofOption, pure_bind, bind_assoc]
  rw [bind_apply, h1]
  simp only [hu, hz, pure_bind, Operand.read]
  simp only [bind_assoc, pure_bind]

theorem exec_compound (n : Nat) (R : Env) (sp : Span) {op : String} (l e : Expr)
    (h1 : op ≠ ":=") (h2 : op ≠ "=") :
    exec p (n + 1) R (.assign sp op [l] [e]) = operand p n R l >>= fun o => o.read p >>= fun old =>
      (eval p n R e >>= fun v => binary p (op.dropEnd 1).toString old v) >>= fun w =>
        o.assign p w >>= fun _ => pure (.normal, R) := by
  rw [exec]
  simp [h1, h2, bind_assoc]

theorem operand_mono (R : Env) (e : Expr) : Mono (operand p · R e) :=
  Le.of_succ fun n => (grows p n).operand R e

/-- The field of a struct that a variable points to, in both interpreters. -/
theorem State.pointField {q : Eval.Program} {fuel : Nat} {Γ : Ctx} {R : Env} (s : State p b O m Γ E R) {x f T : String}
    {ks : List (String × Kind)} {ac : Access} {k : Kind} (hx : Γ.flatten.lookup x = some (.point T ks ac))
    (hf : ks.lookup f = some k) (sl sx : Span) :
    ∃ a t c ts u v w, R.flatten.lookup x = some (a, t) ∧ load m { addr := a } = some (.ptr (some { addr := c })) ∧
      under p (.named T) = some (.strct ts) ∧ ts.lookup f = some u ∧
      operand p 2 R (.selector sl (.ident sx x) f) m = some (.ok (.target (some { addr := c }) [.field f] u), m) ∧
      (Operand.target (some { addr := c }) [.field f] u).read p m = some (.ok (w, u), m) ∧
      Eval.eval q fuel E (.selector sl (.ident sx x) f) = some (.ok v) ∧ Has p O m k v w u := by
  obtain ⟨vs, ws, ts, a, c, hE, hR, hl, h1, hu, hc, hfs, hO, _⟩ := s.pointed hx
  obtain ⟨v, w, u, hv, hw, ht, _, hh⟩ := hfs.lookup hf
  refine ⟨a, _, c, ts, u, v, w, hR, hl, hu, ht, ?_, ?_, ?_, hh⟩
  · have hx : operand p 1 R (.ident sx x) = pure (.place { addr := a } [] (.ptr (.named T))) := by
      unfold operand
      simp [h1, find_eq, hR]
    rw [operand, hx]
    simp [Operand.type, Operand.read, Operand.locate, partOf, Part.steps, ofRes, reads, ofOption, bind_apply,
      hl, hu, ht, under_ptr]
  · have hr : load m { addr := c, path := [.field f] } = some w := by
      simp [load, hc, Memory.Val.get, Memory.Val.child, hw]
    simp [Operand.read, Operand.locate, partOf, Part.steps, ofRes, reads, ofOption, bind_apply, hr, Core.Res.andThen]
  · have : Eval.eval q fuel E (.ident sx x) = some (.ok (.strct vs)) := by
      eval_left
      simp only [Eval.evalIdent, hE]
    eval_left
    simp only [this, Core.Res.andThen, Eval.fieldOf, hv, Core.Res.lift]

/-- The field `f` of the struct of `x`, as a place. It stays the same place while a call
changes the variables `ss`. -/
theorem State.settable (q : Eval.Program) {Γ : Ctx} {R : Env} (s : State p b O m Γ E R) {x f T : String} {fs : List (String × Kind)}
    {k : Kind} (hx : S.Settable (Γ.flatten.lookup ·) x T fs) (hd : (fs.map (·.1)).Nodup) (hf : fs.lookup f = some k)
    (sl sx : Span) :
    ∃ o, operands p 3 R [.selector sl (.ident sx x) f] m = some (.ok [o], m) ∧
      ∀ {m' : Store} {Γ' : Ctx} {E' : Eval.Env}, State p b O m' Γ' E' R →
        Γ'.flatten.lookup x = Γ.flatten.lookup x → Steady Γ R m m' →
        ∀ {k' : Kind} {v : Eval.Val} {w : Memory.Val} {u : Ty}, Has p O m' k' v w u → Takes k k' →
          ∃ vs m₂, E'.lookup x = some (.strct vs) ∧ (vs.lookup f).isSome ∧
            o.assign p (w, u) m' = some (.ok (), m₂) ∧
            State p b O m₂ Γ' (E'.set x (.strct (vs.map fun (g, u) => (g, if g == f then v else u)))) R := by
  rcases hx with ⟨ac, hx, hac⟩ | ⟨hx, hw⟩
  · dsimp only at hx
    obtain ⟨a, t, c, ts, u, _, _, hR, hl, hu, ht, hop, _⟩ := s.pointField (q := q) (fuel := 0) hx hf sl sx
    refine ⟨.target (some { addr := c }) [.field f] u, ?_, fun s' hΓ hst => fun hv hk => ?_⟩
    · rw [operands, bind_apply, hop]
      simp [operands]
    obtain ⟨vs, ts', u', m₂, hE', hs', hu', ht', hm, s'⟩ := s'.assignPoint (hΓ.trans hx) hac hd hf hR
      ((hst x T fs ac _ hx hR).trans hl) hv hk
    obtain rfl : ts = ts' := by simpa [hu] using hu'
    obtain rfl : u = u' := by simpa [ht] using ht'
    exact ⟨vs, m₂, hE', hs', hm, s'⟩
  · dsimp only at hx
    obtain ⟨vs, a, ts, t, _, _, hR, T', hu, hT, _⟩ := s.assignField (k' := k) hx hw hd hf
    refine ⟨.place { addr := a } [.field f] T', ?_, fun s' hΓ _ => fun {k'} _ _ _ hv hk => ?_⟩
    · have h1 : x ≠ "_" := (s.vars.find hx (by simp)).1
      have hx : operand p 1 R (.ident sx x) = pure (.place { addr := a } [] t) := by
        unfold operand
        simp [h1, find_eq, hR]
      rw [operands, operand, hx]
      simp [Operand.type, Operand.part, hu, hT, ofOption, operands]
    · obtain ⟨vs', a', ts', t', hE, hs, hR', T'', hu', hT', h⟩ := s'.assignField (k' := k') (hΓ.trans hx) hw hd hf
      obtain ⟨rfl, rfl⟩ : a = a' ∧ t = t' := by simpa [hR] using hR'
      obtain rfl : ts = ts' := by simpa [hu] using hu'
      obtain rfl : T' = T'' := by simpa [hT] using hT'
      obtain ⟨m₂, hm, s'⟩ := h hv hk
      exact ⟨vs', m₂, hE, hs, hm, s'⟩

theorem hide_lookup {x : String} : ∀ {ts : List String} {Γ : Ctx}, x ∉ ts →
    (Γ.hide ts).flatten.lookup x = Γ.flatten.lookup x
  | [], _, _ => rfl
  | t :: ts, Γ, h => by
    rw [List.mem_cons, not_or] at h
    rw [Ctx.hide, hide_lookup h.2, Ctx.declare_flatten, List.lookup_cons, beq_eq_false_iff_ne.mpr h.1]

theorem pushAll_lookup {x : String} : ∀ {bs : List (String × Eval.Val)} {E : Eval.Env}, x ∉ bs.map (·.1) →
    (Eval.pushAll bs E).lookup x = E.lookup x
  | [], _, _ => rfl
  | (y, v) :: bs, E, h => by
    rw [List.map_cons, List.mem_cons, not_or] at h
    change (Eval.pushAll bs ((y, v) :: E)).lookup x = _
    rw [pushAll_lookup h.2, List.lookup_cons, beq_eq_false_iff_ne.mpr h.1]

/-- `x.f = g(…)`. -/
theorem field_writer {q : Eval.Program} {fuel : Nat} (calls : CallsAgree p q S fuel) {Γ : Ctx} {R : Env}
    (s : State p b O m Γ E R) {sp s₁ sl sx : Span} {x f T r : String} {e : Expr} {fs : List (String × Kind)}
    {k k' : Kind} {ts V : List String} (hx : S.Settable (Γ.flatten.lookup ·) x T fs) (hd : (fs.map (·.1)).Nodup)
    (hf : fs.lookup f = some k) (hk : Takes k k') (hr : r ≠ "_") (hrs : S.start.shared.lookup r = none)
    (hxr : x ∉ r :: ts) (hh : S.Hides V [r] ts) (h : ChangingCall S (Γ.flatten.lookup ·) e V [k']) :
    ∃ n, Ends p b κ Γ (Γ.hide (r :: ts)) R
      (Eval.exec q fuel E (.assign sp ":=" ([r].map (.ident s₁) ++ ts.map (.ident s₁)) [e] ::
        (backs s₁ V ts ++ [.assign sp "=" [.selector sl (.ident sx x) f] [.ident s₁ r]])))
      (exec p n R (.assign sp "=" [.selector sl (.ident sx x) f] [e]) m) := by
  have hshared : ∀ t ∈ r :: ts, S.start.shared.lookup t = none := by
    rintro t (_ | ⟨_, ht⟩)
    · exact hrs
    · exact (hh.2.2.2.1 t ht).2.2
  have hcall := changing_agrees calls s h
  have hpos' := List.length_pos_iff.mpr h.nonempty
  have h2 : 2 ≤ ([r] ++ ts).length := by
    rw [List.length_append, hh.1, List.length_singleton]
    omega
  obtain ⟨o, hos, hset⟩ := s.settable q hx hd hf sl sx
  refine run_shift ?_ 1 fun n => exec_assign n R sp _ e
  refine run_step Ends.stable (Le.of_succ fun n => (grows p n).operands R _)
    (fun _ _ _ le => .bind (evalMulti_mono R _ le) fun _ => .refl _) ⟨3, hos⟩ ?_
  refine Called.ends hcall (xs := [r] ++ ts) (F := fun vs =>
      if ([r] ++ ts).any (fun x => x != "_" && (E.lookup x).isSome) then none
      else Eval.exec q fuel (Eval.pushAll (Eval.bindings ([r] ++ ts) vs) E)
        (backs s₁ V ts ++ [.assign sp "=" [.selector sl (.ident sx x) f] [.ident s₁ r]]))
    (by simp) (by simp [hh.1, Nat.add_comm]) ?_ (fun _ => fun _ => .refl _)
    fun us m' vs ss E' hres hs hread h1 s' hst => ?_
  · rw [Eval.exec, eval_defineAll q fuel E sp _ (lhsNames_append (lhsNames_idents s₁ [r]) (lhsNames_idents s₁ _)) h2]
    rcases Eval.assignValues q fuel E _ _ with _ | _ | vs
    · rfl
    · rfl
    · simp only [Eval.withValues]
      split <;> rfl
  · cases hres with | @cons _ v w t _ _ _ hv hres =>
    cases hres
    dsimp only
    split
    · exact ⟨0, trivial⟩
    rw [exec_append, define_backs q fuel s₁ hs hread hh rfl h1]
    dsimp only
    have hlen : ts.length = (ss.map (·.2)).length := by
      have := congrArg List.length hs
      simp only [List.length_map] at this ⊢
      rw [hh.1, this]
    have hfst : (ts.zip (ss.map (·.2))).map (·.1) = ts := List.map_fst_zip (by omega)
    have hb : Eval.bindings [r] [v] = [(r, v)] := by simp [Eval.bindings, hr]
    have hrt : r ∉ ts := fun ht => (hh.2.2.2.1 r ht).1 (by simp)
    have hrv : (Eval.pushAll (ts.zip (ss.map (·.2))) (Eval.pushAll (Eval.bindings [r] [v]) E')).lookup r = some v := by
      rw [pushAll_lookup (by rw [hfst]; exact hrt), hb]
      simp [Eval.pushAll]
    have s'' := s'.hideAll (bs := (r, v) :: ts.zip (ss.map (·.2))) (by rw [List.map_cons, hfst]; exact hshared)
    rw [List.map_cons, hfst] at s''
    rw [exec_setField q fuel sp sl sx s₁ hrv hv.readable, hb]
    obtain ⟨us, m₂, hE, hsome, ha, s₂⟩ := hset s'' (hide_lookup hxr) hst hv hk
    refine ⟨0, ?_⟩
    have hE : (Eval.pushAll (ts.zip (ss.map (·.2))) (Eval.pushAll [(r, v)] E')).lookup x = some (.strct us) := hE
    simp only [Eval.setField, hE, Option.bind_eq_bind, Option.bind_some, hsome, if_true, Option.map_some]
    exact ⟨R, m₂, by simp [assignAll, map_apply, ha], ⟨_, s₂⟩, hide_extends⟩

/-- `x.f = x.f + e` in `Spec/Eval.lean` does what `x.f += e` does. `y` gives the value of `e`. -/
theorem compound_point {q : Eval.Program} {fuel : Nat} {Γ : Ctx} {R : Env} (hs : State p b O m Γ E R) {x f T sym : String}
    {ks : List (String × Kind)} {ac : Access} {k k' : Kind} {o : BinOp}
    (hx : Γ.flatten.lookup x = some (.point T ks ac)) (hac : ac ≠ .read)
    (hd : (ks.map (·.1)).Nodup) (hf : ks.lookup f = some k) (ho : BinOp.ofString? sym = some o)
    (hk : opKind o k k' = some k) {sp sb sl sx : Span} {e : Expr} {y : Nat → M TVal}
    (hb : ∃ n, Evals p O k' m (Eval.eval q fuel E e) (y n)) (hy : Mono y) :
    ∃ n, Ends p b κ Γ Γ R (Eval.execStmt q fuel E (.assign sp "=" [.selector sl (.ident sx x) f]
        [.binary sb sym (.selector sl (.ident sx x) f) e]))
      ((operand p n R (.selector sl (.ident sx x) f) >>= fun o => o.read p >>= fun old =>
        (y n >>= fun v => binary p sym old v) >>= fun w => o.assign p w >>= fun _ => pure (.normal, R)) m) := by
  obtain ⟨a, t, c, ts, u, v₀, w₀, hR, hl, hu, ht, hop, hr, hE, h₀⟩ := hs.pointField (q := q) (fuel := fuel) hx hf sl sx
  rw [Eval.execStmt, Eval.eval_strict q fuel E sb ho (by rintro rfl; simp [opKind] at hk)
    (by rintro rfl; simp [opKind] at hk), hE]
  refine run_step Ends.stable (operand_mono R _) (fun _ _ _ le => .bind (.refl _) fun _ =>
    .bind (.bind (hy le) fun _ => .refl _) fun _ => .refl _) ⟨2, hop⟩ ?_
  refine run_step Ends.stable (const_mono _) (fun _ _ _ le =>
    .bind (.bind (hy le) fun _ => .refl _) fun _ => .refl _) ⟨0, hr⟩ ?_
  have hrun : ∃ n, Evals p O k m
      ((Eval.eval q fuel E e).andThen fun v => Eval.operate o v₀ v) (y n >>= fun v => binary p sym (w₀, u) v) :=
    Runs.bind (g := fun _ v => binary p sym (w₀, u) v) hb hy (fun _ => const_mono _)
      fun v w m' hm hv => ⟨0, (binary_agrees ho hk (h₀.mono (.of_prefix hm)) hv).evals⟩
  refine Ends.value hrun (fun le => .bind (hy le) fun _ => .refl _) (fun _ => const_mono _)
    fun v w m' hm hv => ?_
  obtain ⟨vs, ts', u', m₂, hE', hs', hu', ht', hm, s'⟩ :=
    (hs.grow hm).assignPoint hx hac hd hf hR (load_prefix hm hl) hv (.inl rfl)
  obtain rfl : ts = ts' := by simpa [hu] using hu'
  obtain rfl : u = u' := by simpa [ht] using ht'
  refine ⟨0, ?_⟩
  simp only [hE', Eval.setField, hs', Option.bind_eq_bind, Option.bind_some, if_true]
  exact ⟨R, m₂, by simp [map_apply, hm], ⟨_, s'⟩, .refl _ _⟩

theorem exec_var (n : Nat) (R : Env) (sp sg sv : Span) (x : String) {te : Expr} (e : Expr)
    {t : Ty} (hT : typeOf p te = some t) :
    exec p (n + 2) R (.decl sp (.mk sg "var" [.value sv [x] (some te) [e]])) =
      evalMulti p n R [e] >>= fun vs => (if vs.length != 1 then stuck else pure ()) >>= fun _ =>
        ([x].zip vs).foldlM (init := R) (fun env (x, v) => do
          declare env x (← ofOption (assignable p t v)) t) >>= fun R' =>
          declareVars p n R' [] >>= fun R' => pure (.normal, R') := by
  rw [exec, declareVars]
  simp only [hT, ofOption, map_pure, pure_bind, bind_assoc]
  refine congrArg _ (funext fun vs => ?_)
  by_cases h : vs.length = 1 <;> simp [h]

/-- Evaluating an argument list produces one value per expression. -/
theorem evalList_count {q : Eval.Program} {f : Nat} {es : List Expr} {vs : List Eval.Val}
    (h : Eval.evalList q f E es = .ok vs) : vs.length = es.length := by
  induction es generalizing vs with
  | nil => rw [Eval.evalList] at h; cases h; rfl
  | cons e es ih =>
    rw [Eval.evalList_cons] at h
    rcases he : Eval.eval q f E e with _ | _ | _ <;> rw [he] at h <;> try cases h
    rcases ht : Eval.evalList q f E es with _ | _ | ws <;> rw [ht] at h <;> cases h
    simp [ih ht]

/-- The append rule can use the interpreter's limit or a bound established
by the preceding statement. Both give the same store proof. -/
private theorem append_agrees {q : Eval.Program} {f : Nat} (calls : CallsAgree p q S f)
    {Γ : Ctx} {R : Env} (s : State p b O m Γ E R) {sp sx sc sf sx' : Span}
    {x : String} {es : List Expr} {k : Kind} {ks' : List Kind}
    (hx : Γ.flatten.lookup x = some (.owned k)) (builtin : AppendBuiltin p q)
    (hΓ : Γ.flatten.lookup "append" = none) (hlen : ks'.length = es.length)
    (hb : ∀ i (h : i < es.length) (h' : i < ks'.length), Basic S (Γ.flatten.lookup ·) es[i] ks'[i])
    (ht : ∀ i (h' : i < ks'.length), Takes k ks'[i])
    (bound : q.lengthLimit = some (2 ^ 63 - 1) ∨
      ∀ vs, E.lookup x = some (.slice vs) → vs.length + es.length ≤ 2 ^ 63 - 1) :
    let st := Stmt.assign sp "=" [.ident sx x] [.call sc (.ident sf "append") (.ident sx' x :: es) false]
    ∃ n, Ends p b κ Γ Γ R (Eval.execStmt q f E st) (exec p n R st m) := by
    intro st
    dsimp only [st]
    obtain ⟨vs, ws, r, a, t, u, hE, hR, hl, hne, hu, hk, _⟩ := s.owned hx
    obtain ⟨hw', hbi, hf, hT, hN, hG⟩ := builtin
    have hn := s.env.2.1 "append"
    simp only [hΓ] at hn
    rw [Eval.execStmt]
    simp only [AssignKind.ofString?]
    have hcall : Eval.eval q f E (.call sc (.ident sf "append") (.ident sx' x :: es) false) =
        (Eval.evalList q f E es).andThen fun ws => Core.Res.lift (Eval.appendVals q.lengthLimit (.slice vs) ws) := by
      eval_left
      simp only [hn.1, hbi, Option.isSome_none, Bool.false_eq_true, if_false]
      rw [Eval.eval, Eval.evalIdent, hE]
      rfl
    rw [hcall]
    refine run_shift ?_ 1 fun n => exec_assign n R sp _ _
    refine run_step Ends.stable (Le.of_succ fun n => (grows p n).operands R _)
      (fun _ _ _ le => .bind (evalMulti_mono R _ le) fun _ => .refl _) ⟨2, operands_ident hne hR sx⟩ ?_
    obtain ⟨z, hz, _⟩ := zero_has (O := O) (m := m) hk.holds
    have hrun := fun n => eval_append_call (n := n) (es := es) (sc := sc) (sf := sf) (sx := sx') hw' hf hT hN
      (hn.2.trans hG) hne hR hl hu hz
    have hlist : Mono fun n => evalList p n R es := Le.of_succ fun n => (grows p n).evalList R es
    obtain ⟨n, h⟩ := Runs.up (Runs.up (args_agree s.env (ks := List.replicate es.length k) (by simp) (by simpa using hlen)
      (fun i h h' _ env => eval_agrees calls (hb i h h') env)
      (fun i h h' => by simpa using ht i h')) hlist) (y := fun n => evalList p (n + 1) R es)
      fun le => hlist (Nat.succ_le_succ le)
    have hmulti := fun r (h : eval p (n + 6) R (.call sc (.ident sf "append") (.ident sx' x :: es) false) m = some r) =>
      multi_of_eval R _ _ _ _ h
    rcases hx' : Eval.evalList q f E es with _ | e | vs' <;> rw [hx'] at h
    · exact ⟨0, trivial⟩
    · obtain ⟨e, m', h, hp⟩ := h
      exact run_error (hmulti (.error e, m') (by rw [hrun, bind_apply, h])) ⟨e, m', rfl, hp⟩
    · obtain ⟨us, m', h, hv, hm⟩ := h
      simp only [Core.Res.andThen, Eval.appendVals]
      split
      · next hr =>
        have hr : vs.length + vs'.length ≤ 2 ^ 63 - 1 := by
          rcases bound with hlim | hlim
          · simpa [hlim] using hr
          · rw [evalList_count hx']
            exact hlim vs hE
        obtain ⟨us', ha, hes⟩ := hv.elems hk
        have s := s.grow hm
        obtain ⟨r', m₁, m₂, h1, h2, s'⟩ := s.append hx hE hR (load_prefix hm hl) hu hes
          (by simp only [InRange, List.length_append]; omega) z (p.impl.spare m')
        refine run_step Ends.stable (evalMulti_mono R _) (fun _ => const_mono _)
          (hmulti (.ok (.slice r', t), m₁) (by
            rw [hrun, bind_apply, h]
            simp [ha, ofOption, bind_apply, h1]
            rfl)) ⟨0, ?_⟩
        have hty : assignable p t (.slice r', t) = some (.slice r') :=
          assignable_typed hu (by simp) (by rintro rfl; simp at hu) (by rintro rfl; simp at hu)
        simp only [Core.Res.lift, Eval.withValue, hE]
        exact ⟨R, m₂, by simp [assignAll, map_apply, assign_place hty h2], s', .refl _ _⟩
      · exact ⟨0, trivial⟩

/-- The next step may use what the preceding statement established on a normal exit. -/
private theorem cons_agrees {q : Eval.Program} {f : Nat} {Γ Γ₁ Γ₂ : Ctx} {R : Env}
    {st st' : Stmt} {ss ss' : List Stmt}
    (head : ∃ n, Ends p b κ Γ Γ₁ R (Eval.execStmt q f E st) (exec p n R st' m))
    (tail : ∀ {E' : Eval.Env} {O' : Nat → Prop} {m' : Store} {R' : Env}, Eval.execStmt q f E st = some (.normal E') →
      State p b O' m' Γ₁ E' R' → ∃ n, Ends p b κ Γ₁ Γ₂ R' (Eval.exec q f E' ss) (execList p n R' ss' m')) :
    ∃ n, Ends p b κ Γ Γ₂ R (Eval.exec q f E (st :: ss)) (execList p n R (st' :: ss') m) := by
    obtain ⟨n₁, h₁⟩ := head
    rw [Eval.exec]
    refine run_shift ?_ 1 fun n => execList_eq n R st' ss'
    rcases hx : Eval.execStmt q f E st with _ | ⟨E' | v | v | E' | E'⟩ <;> rw [hx] at h₁
    · exact ⟨0, trivial⟩
    · obtain ⟨R', m', h₁, ⟨_, s'⟩, he⟩ := h₁
      refine run_step Ends.stable (exec_mono R st') (rest_mono ss') ⟨n₁, h₁⟩ ?_
      obtain ⟨n₂, h₂⟩ := tail hx s'
      exact ⟨n₂, h₂.after he⟩
    · obtain ⟨R', m', ws, h₁, hv⟩ := h₁
      exact run_step Ends.stable (exec_mono R st') (rest_mono ss') ⟨n₁, h₁⟩ ⟨0, R', m', ws, rfl, hv⟩
    · obtain ⟨e, m', h₁, hp⟩ := h₁
      exact run_error ⟨n₁, h₁⟩ ⟨e, m', rfl, hp⟩
    · obtain ⟨R', m', h₁, hi⟩ := h₁
      exact run_step Ends.stable (exec_mono R st') (rest_mono ss') ⟨n₁, h₁⟩ ⟨0, R', m', rfl, hi⟩
    · obtain ⟨R', m', h₁, hi⟩ := h₁
      exact run_step Ends.stable (exec_mono R st') (rest_mono ss') ⟨n₁, h₁⟩ ⟨0, R', m', rfl, hi⟩

/-- From related states, basic code ends in the store interpreter as it does in
`Spec/Eval.lean`. `int` has 64 bits, as it does there. -/
theorem code_agrees (hw : p.impl.width = 64) {q : Eval.Program} {f : Nat}
    (calls : CallsAgree p q S f) {Γ Γ' : Ctx} {c c' : Code}
    (h : BasicCode p q S κ Γ c c' Γ') :
    ∀ {O : Nat → Prop} {b : Base p S.start} {m : Store} {E : Eval.Env} {R : Env}, State p b O m Γ E R →
      ∃ n, Ends p b κ Γ Γ' R (evalCode q f E c) (runCode p n R c' m) := by
  induction h with
  | nil =>
    intro O b m E R s
    exact ⟨1, by rw [evalCode, Eval.exec]; exact ⟨R, m, by simp [runCode, execList], ⟨_, s⟩, .refl _ _⟩⟩
  | @cons Γ Γ₁ Γ₂ st st' ss ss' _ _ ih₁ ih₂ =>
    intro O b m E R s
    exact cons_agrees (ih₁ s) fun _ s' => ih₂ s'
  | @boundedAppend Γ Δ Γ₂ st st' sp sx sc sf sy x es k ks ss ss' _ bound bi hx hg hl hb ht _ ih₁ ih₂ =>
    intro O b m E R s
    refine cons_agrees (ih₁ s) fun he s' => ?_
    exact cons_agrees (append_agrees calls s' hx bi hg hl hb ht (.inr fun vs => bound f E _ vs he))
      fun _ s'' => ih₂ s''
  | @defineCall Γ Γ₂ sp s₁ ls e names ts V ks ss ss' hl h0 hk hc hd hn hh h _ ih =>
    intro O b m E R s
    obtain ⟨n₁, h₁⟩ := define_writer (κ := κ) hw calls s hl h0 hk hc hd hn hh h sp s₁
    simp only [evalCode, runCode] at ih ⊢
    rw [← List.cons_append, exec_append]
    refine run_shift ?_ 1 fun n => execList_eq n R _ ss'
    rcases hx : Eval.exec q f E (.assign sp ":=" (ls ++ ts.map (.ident s₁)) [e] ::
      backs s₁ V ts) with _ | o <;> rw [hx]
    · exact ⟨0, trivial⟩
    · rw [hx] at h₁
      rcases define_ends q f sp s₁ e (lhsNames_append hl (lhsNames_idents s₁ ts))
        (two_names h0 h hh.1) _ ts hx with ⟨E', rfl⟩ | ⟨v, rfl⟩
      · obtain ⟨R', m', h₁, ⟨_, s'⟩, he⟩ := h₁
        refine run_step Ends.stable (exec_mono R _) (rest_mono ss') ⟨n₁, h₁⟩ ?_
        obtain ⟨n₂, h₂⟩ := ih s'
        exact ⟨n₂, h₂.after he⟩
      · obtain ⟨e, m', h₁, hp⟩ := h₁
        exact run_error ⟨n₁, h₁⟩ ⟨e, m', rfl, hp⟩
  | @fieldCall Γ Γ₂ sp s₁ sl sx x g T r e fs k k' ts V ss ss' hx hd hf hk hr hrs hxr hh h _ ih =>
    intro O b m E R s
    obtain ⟨n₁, h₁⟩ := field_writer (κ := κ) (sp := sp) (s₁ := s₁) (sl := sl) (sx := sx) calls s hx hd hf hk hr hrs hxr hh h
    simp only [evalCode, runCode] at ih ⊢
    rw [← append_one, ← List.cons_append, exec_append]
    refine run_shift ?_ 1 fun n => execList_eq n R _ ss'
    rcases hx : Eval.exec q f E (.assign sp ":=" ([r].map (.ident s₁) ++ ts.map (.ident s₁)) [e] ::
      (backs s₁ V ts ++ [.assign sp "=" [.selector sl (.ident sx x) g] [.ident s₁ r]])) with _ | o <;> rw [hx]
    · exact ⟨0, trivial⟩
    · rw [hx] at h₁
      rcases field_ends q f sp s₁ sl sx (two_names (names := [r]) (by simp) h hh.1) hx with ⟨E', rfl⟩ | ⟨v, rfl⟩
      · obtain ⟨R', m', h₁, ⟨_, s'⟩, he⟩ := h₁
        refine run_step Ends.stable (exec_mono R _) (rest_mono ss') ⟨n₁, h₁⟩ ?_
        obtain ⟨n₂, h₂⟩ := ih s'
        exact ⟨n₂, h₂.after he⟩
      · obtain ⟨e, m', h₁, hp⟩ := h₁
        exact run_error ⟨n₁, h₁⟩ ⟨e, m', rfl, hp⟩
  | @retCall Γ sp s₁ e rs ts V W ks ss ss' h0 hk hd hbl hh h hT hW hfree =>
    intro O b m E R s
    obtain ⟨n₁, h₁⟩ := ret_writer (κ := κ) calls s h0 hk hd hbl hh h hT hW hfree sp s₁ ss
    simp only [evalCode, runCode]
    refine run_shift ?_ 1 fun n => execList_eq n R _ ss'
    rcases hx : Eval.exec q f E (.assign sp ":=" (rs.map (.ident s₁) ++ ts.map (.ident s₁)) [e] ::
        (backs s₁ V ts ++ .ret sp (rs.map (.ident s₁) ++ W.map (.ident s₁)) :: ss)) with _ | o <;> rw [hx]
    · exact ⟨0, trivial⟩
    · rw [hx] at h₁
      rcases retCall_ends q f sp s₁ e (lhsNames_append (lhsNames_idents s₁ rs) (lhsNames_idents s₁ ts))
        (two_names h0 h hh.1) _ ts (by simp [h0]) ss hx with ⟨v, rfl⟩ | ⟨v, rfl⟩
      · obtain ⟨R', m', ws, h₁, hv⟩ := h₁
        exact run_step Ends.stable (exec_mono R _) (rest_mono ss') ⟨n₁, h₁⟩ ⟨0, R', m', ws, rfl, hv⟩
      · obtain ⟨e, m', h₁, hp⟩ := h₁
        exact run_error ⟨n₁, h₁⟩ ⟨e, m', rfl, hp⟩
  | none => intro O b m E R s; exact ⟨0, R, m, rfl, ⟨_, s⟩, .refl _ _⟩
  | some _ ih => exact ih
  | @block Γ Γ₁ sp ss ss' _ ih =>
    intro O b m E R s
    obtain ⟨n, h⟩ := ih s.block
    refine ⟨n + 1, ?_⟩
    simp only [evalCode, eval_block, runCode] at h ⊢
    rw [exec]
    have := (h.leave (Γ := Γ) (R := R) ⟨[], [], rfl, rfl, rfl⟩ ⟨m, s⟩).ends
    simpa [bind_assoc] using this
  | @ret Γ sp e k k' hr hκ hb hk =>
    intro O b m E R s
    simp only [evalCode, runCode]
    rw [Eval.execStmt]
    refine run_shift (y := fun n => evalMulti p n R [e] >>= fun vs => pure (.ret vs, R)) ?_ 1
      fun n => by rw [exec]
    refine Ends.value (evalMulti_agrees calls s.frozen hb) (evalMulti_mono R _)
      (fun _ => const_mono _) fun v ws m' hm hv => ?_
    obtain ⟨w, t, rfl, hv⟩ := hv
    exact ⟨0, R, m', _, rfl, s.base.grow hm, b.kept O m, [v], [], fun _ => .inl, rfl, hκ ▸ .cons hk hv .nil, Base.given_empty hr⟩
  | @rets Γ sp es ks hr h ht' =>
    intro O b m E R s
    simp only [evalCode, runCode]
    refine run_shift (y := fun n => evalMulti p n R es >>= fun vs => pure (.ret vs, R)) ?_ 1
      fun n => by rw [exec]
    cases h with
    | list h0 h1 hb =>
      match es, h0 with
      | e₁ :: e₂ :: es, _ =>
        rw [Eval.execStmt]
        exact Ends.values (Runs.multi (list_agrees s.frozen h1
            fun i h h' _ env => eval_agrees calls (hb i h h') env)) (evalMulti_mono R _)
          (fun _ => const_mono _) fun vs ws m' hm hv =>
            ⟨0, R, m', ws, rfl, s.base.grow hm, b.kept O m, vs, [], fun _ => .inl, by simp, hv.take ht'.1 ht'.2, Base.given_empty hr⟩
    | call h0 hS hC hΓ h1 h2 ha ht =>
      rw [Eval.execStmt]
      refine Ends.value (results_agree calls s.frozen hS hC hΓ h1 h2 ha ht) (evalMulti_mono R _)
        (fun _ => const_mono _) fun v ws m' hm hv => ?_
      obtain ⟨vs, rfl, hv⟩ := hv
      exact ⟨0, R, m', ws, rfl, s.base.grow hm, b.kept O m, vs, [], fun _ => .inl, by simp, hv.take ht'.1 ht'.2, Base.given_empty hr⟩
    | method h0 hS hC hr' hx h1 h2 ha ht =>
      rw [Eval.execStmt]
      refine Ends.value (method_results calls s.frozen hS hC hr' hx h1 h2 ha ht) (evalMulti_mono R _)
        (fun _ => const_mono _) fun v ws m' hm hv => ?_
      obtain ⟨vs, rfl, hv⟩ := hv
      exact ⟨0, R, m', ws, rfl, s.base.grow hm, b.kept O m, vs, [], fun _ => .inl, by simp, hv.take ht'.1 ht'.2, Base.given_empty hr⟩
    | reader h0 hS hC hx h1 h2 ha ht =>
      rw [Eval.execStmt]
      refine Ends.value (reader_results calls s.frozen hS hC hx h1 h2 ha ht) (evalMulti_mono R _)
        (fun _ => const_mono _) fun v ws m' hm hv => ?_
      obtain ⟨vs, rfl, hv⟩ := hv
      exact ⟨0, R, m', ws, rfl, s.base.grow hm, b.kept O m, vs, [], fun _ => .inl, by simp, hv.take ht'.1 ht'.2, Base.given_empty hr⟩
  | @retState Γ sp s' es ks hr hret hl hb ht =>
    intro O b m E R s
    simp only [evalCode, runCode]
    refine run_shift (y := fun n => evalMulti p n R es >>= fun vs => pure (.ret vs, R)) ?_ 1
      fun n => by rw [exec]
    obtain ⟨ss, hss, hsh⟩ := s.env.state q hret.1 hret.2.1
    rw [eval_ret_state q f sp s' (by simpa using hr) hss es]
    exact Ends.values (Runs.multi (list_agrees s.frozen hl
        fun i h h' _ env => eval_agrees calls (hb i h h') env)) (evalMulti_mono R _)
      (fun _ => const_mono _) fun vs ws m' hm hv =>
        ⟨0, R, m', ws, rfl, s.base.grow hm, b.kept O m, vs, ss, fun _ => .inl, rfl, hv.take ht.1 ht.2, (Base.given hret.2.2).mpr ((hsh hm).fewer s.kept_fewer)⟩
  | @retLent Γ sp s' es ks r T fs hr hmk hx hl hb ht =>
    intro O b m E R s
    simp only [evalCode, runCode]
    refine run_shift (y := fun n => evalMulti p n R es >>= fun vs => pure (.ret vs, R)) ?_ 1
      fun n => by rw [exec]
    obtain ⟨us, _, _, _, _, hE, _⟩ := s.pointed hx
    have hss : Eval.evalIdents q E [r] = some (.ok (([(r, .strct us)] : Eval.Env).map (·.2))) := by
      simp [Eval.evalIdents, Eval.evalIdent, hE, Core.Res.andThen]
    rw [show [Expr.ident s' r] = [r].map (.ident s') from rfl, eval_ret_state q f sp s' (by simp) hss es]
    refine Ends.values (Runs.multi (list_agrees s.frozen hl
        fun i h h' _ env => eval_agrees calls (hb i h h') env)) (evalMulti_mono R _)
      (fun _ => const_mono _) fun vs ws m' hm hv => ?_
    obtain ⟨us', ws', ts', a, c, hE', _, _, _, hu, hc, hf, hO, hm⟩ := (s.grow hm).pointed hx
    obtain rfl : us' = us := by simpa [hE] using hE'.symm
    exact ⟨0, R, m', ws, rfl, s.base.grow ‹_›, b.kept O m, vs, _, fun _ => .inl, rfl, hv.take ht.1 ht.2, by
      rw [Base.Given, hmk, hr]
      exact ⟨c, r, us', hm, rfl, ws', ts', hu, hc, hf.any _⟩⟩
  | @retPoint Γ sp s' x T fs hmk hκ hx =>
    intro O b m E R s
    simp only [evalCode, runCode]
    obtain ⟨us, ws, ts, a, c, hE, hR, hl, _, hu, hc, hf, hO, hmine⟩ := s.pointed hx
    obtain ⟨_, _, a', t', _, hR', _, _, ho, hr⟩ := s.find hx (by simp) s' 0
    obtain ⟨rfl, rfl⟩ : a = a' ∧ .ptr (.named T) = t' := by simpa [hR] using hR'
    have hw := load_var.mp hl
    refine ⟨4, ?_⟩
    rw [Eval.execStmt]
    eval_left
    simp only [Eval.evalIdent, hE]
    refine ⟨R, m, [(.ptr (some { addr := c }), .ptr (.named T))], ?_, s.base, O, [.strct us], [], s.own.outer, rfl,
      hκ ▸ .cons (.inl rfl) (.point rfl hu hc hf hO) .nil, ?_⟩
    · simp [exec, evalMulti, stripParens, eval, ho, bind_apply, Operand.read, Operand.locate, partOf, Part.steps, ofRes,
        reads, ofOption, hl]
    · rw [Base.Given, hmk]
      exact ⟨rfl, hκ, c, hmine, rfl⟩
  | @retNew Γ sp e e' T fs hmk hκ h =>
    intro O b m E R s
    simp only [evalCode, runCode]
    rw [Eval.execStmt]
    refine run_shift (y := fun n => evalMulti p n R [e'] >>= fun vs => pure (.ret vs, R)) ?_ 1
      fun n => by rw [exec]
    refine Ends.value (struct_agrees calls s.frozen h) (evalMulti_mono R _)
      (fun _ => const_mono _) fun v ws m' hm hv => ?_
    obtain ⟨c, us, h1, rfl, rfl, ws, ts, hu, hc, hf⟩ := hv
    refine ⟨0, R, m', _, rfl, s.base.grow hm, fun a => b.outer a ∨ a = c, [.strct us], [], fun _ => .inl, rfl,
      hκ ▸ .cons (.inl rfl) (.point rfl hu hc (hf.any _) (.inr rfl)) .nil, ?_⟩
    rw [Base.Given, hmk]
    exact ⟨rfl, hκ, c, Nat.le_trans s.base.1.length_le h1, rfl⟩
  | @defineAll Γ sp ls es names ks hl hk hc hd hn h =>
    intro O b m E R s
    simp only [evalCode, runCode]
    rw [eval_defineAll q f E sp es hl (hk ▸ h.two), hk]
    refine run_shift ?_ 1 fun n => exec_defineAll n R sp ls h
    refine Ends.values (several_agree calls s.env h) (evalMulti_mono R _)
      (fun _ => const_mono _) fun vs ws m' hm hv => ?_
    split
    · exact ⟨0, trivial⟩
    · obtain ⟨h1, R', m₂, h2, s', he⟩ := define_all hw hl hk hc hd hn hv (s.grow hm)
      refine ⟨0, R', m₂, ?_, ⟨_, s'⟩, he⟩
      have h2 : List.foldlM (defineOne p) R (ls.zip ws) m' = _ := h2
      simp only [assignAll, beq_self_eq_true, if_true, h1, bne_self_eq_false, Bool.false_eq_true,
        if_false, pure_bind]
      rw [bind_apply]
      erw [h2]
      rfl
  | @assignAll Γ sp ls es names ks ks' hl hk hn h ht =>
    intro O b m E R s
    simp only [evalCode, runCode]
    rw [eval_assignAll q f E sp es hl (hk ▸ ht.1 ▸ h.two), hk, ← ht.1]
    obtain ⟨os, ho, hp⟩ := places s hl (targets hk hn)
    refine run_shift ?_ 1 fun n => exec_assignAll n R sp ls h
    refine run_step Ends.stable (Le.of_succ fun n => (grows p n).operands R _)
      (fun _ _ _ le => .bind (evalMulti_mono R _ le) fun _ => .refl _) ⟨_, ho⟩ ?_
    refine Ends.values (several_agree calls s.env h) (evalMulti_mono R _)
      (fun _ => const_mono _) fun vs ws m' hm hv => ?_
    obtain ⟨h1, m₂, E', h2, h3, s'⟩ := assign_all hp (targets hk hn) (hv.take ht.1 ht.2) (s.grow hm)
    refine ⟨0, ?_⟩
    rw [h3]
    refine ⟨R, m₂, ?_, ⟨_, s'⟩, .refl _ _⟩
    have hop : ("=" == ":=") = false := by decide
    simp only [assignAll, hop, h1, bne_self_eq_false, Bool.false_eq_true, if_false, pure_bind]
    rw [bind_apply, h2]
    rfl
  | @assignCall Γ sp s₁ ls e names V ks ks' hl h0 hk hn hd h ht =>
    intro O b m E R s
    exact assign_writer calls s hl h0 hk (targets hk hn) hd h ht sp s₁
  | @exprCall Γ sp s₁ e V ks h =>
    intro O b m E R s
    exact expr_writer calls s h sp s₁
  | brk =>
    intro O b m E R s
    exact ⟨1, by rw [evalCode, Eval.execStmt]; exact ⟨R, m, by simp [runCode, exec], s.inner⟩⟩
  | cont =>
    intro O b m E R s
    exact ⟨1, by rw [evalCode, Eval.execStmt]; exact ⟨R, m, by simp [runCode, exec], s.inner⟩⟩
  | @define Γ sp sx x e k h1 h2 hn hb hk =>
    intro O b m E R s
    simp only [evalCode, runCode]
    rw [Eval.execStmt]
    simp only [AssignKind.ofString?]
    refine run_shift (y := fun n => evalMulti p n R [e] >>= fun vs =>
      assignAll p R ":=" [.ident sx x] [] vs) ?_ 1 fun n => by rw [exec]; simp
    refine Ends.value (s.uses_multi calls hb) (evalMulti_mono R _)
      (fun _ => const_mono _) fun v ws m' hm hv => ?_
    obtain ⟨w, t, rfl, hv⟩ := hv
    have s := s.grow hm
    obtain ⟨u, hu, ht⟩ := hv.defaultType hw hk
    obtain ⟨R', m₂, hd, s', he⟩ := s.declare h1 h2 (hv.first (Kind.copies.ne_nil hk) ht).2 ht
    refine ⟨0, R', m₂, ?_, ⟨_, s'⟩, he⟩
    simp [assignAll, s.head hn, hu, (hv.first (Kind.copies.ne_nil hk) ht).1, ofOption, map_apply, hd]
  | @assign Γ sp sx x e k k' hx hkn hb hk hwr =>
    intro O b m E R s
    obtain ⟨v₀, w₀, a, t, hE, hR, _, _, ho, _⟩ := s.find hx (Kind.copies.ne_nil hkn) sx 0
    simp only [evalCode, runCode]
    rw [Eval.execStmt]
    simp only [AssignKind.ofString?]
    have hos : operands p 2 R [.ident sx x] m = some (.ok [.place { addr := a } [] t], m) := by
      simp [operands, ho]
    refine run_shift ?_ 1 fun n => exec_assign n R sp _ e
    refine run_step Ends.stable (Le.of_succ fun n => (grows p n).operands R _)
      (fun _ _ _ le => .bind (evalMulti_mono R _ le) fun _ => .refl _) ⟨2, hos⟩ ?_
    refine Ends.value (s.uses_multi calls hb) (evalMulti_mono R _)
      (fun _ => const_mono _) fun v ws m' hm hv => ?_
    obtain ⟨w, u, rfl, hv⟩ := hv
    obtain ⟨m₂, hm, s'⟩ := (s.grow hm).assign hx hkn hwr hv hk hR
    refine ⟨0, Ends.normal ?_ s' hE⟩
    simp [assignAll, map_apply, hm]
  | @assignField Γ sp sl sx x f T e ks k k' hx hd hf hb hk hwr =>
    intro O b m E R s
    simp only [evalCode, runCode]
    rw [Eval.execStmt]
    obtain ⟨vs, a, ts, t, _, _, hR, T, hu, hT, _⟩ := s.assignField (k' := k') hx hwr hd hf
    have hos : operands p 3 R [.selector sl (.ident sx x) f] m =
        some (.ok [.place { addr := a } [.field f] T], m) := by
      have h1 : x ≠ "_" := (s.vars.find hx (by simp)).1
      have hx : operand p 1 R (.ident sx x) = pure (.place { addr := a } [] t) := by
        unfold operand
        simp [h1, find_eq, hR]
      rw [operands, operand, hx]
      simp [Operand.type, Operand.part, hu, hT, ofOption, operands]
    refine run_shift ?_ 1 fun n => exec_assign n R sp _ e
    refine run_step Ends.stable (Le.of_succ fun n => (grows p n).operands R _)
      (fun _ _ _ le => .bind (evalMulti_mono R _ le) fun _ => .refl _) ⟨3, hos⟩ ?_
    refine Ends.value (s.uses_multi calls hb) (evalMulti_mono R _)
      (fun _ => const_mono _) fun v ws m' hm hv => ?_
    obtain ⟨w, u, rfl, hv⟩ := hv
    obtain ⟨vs', a', ts', t', hE, hs, hR', T', hu', hT', h⟩ :=
      (s.grow hm).assignField (k' := k') hx hwr hd hf
    obtain ⟨rfl, rfl⟩ : a = a' ∧ t = t' := by simpa [hR] using hR'
    obtain rfl : ts = ts' := by simpa [hu] using hu'
    obtain rfl : T = T' := by simpa [hT] using hT'
    obtain ⟨m₂, hm, s'⟩ := h hv hk
    refine ⟨0, ?_⟩
    simp only [hE, Eval.setField, hs, Option.bind_eq_bind, Option.bind_some, if_true]
    exact ⟨R, m₂, by simp [assignAll, map_apply, hm], ⟨_, s'⟩, .refl _ _⟩
  | @assignPoint Γ ac sp sl sx x g T e ks k k' hx hac hd hf hb hk =>
    intro O b m E R s
    simp only [evalCode, runCode]
    rw [Eval.execStmt]
    obtain ⟨a, t, c, ts, u, _, _, hR, hl, hu, ht, hop, _⟩ := s.pointField (q := q) (fuel := f) hx hf sl sx
    have hos : operands p 3 R [.selector sl (.ident sx x) g] m =
        some (.ok [.target (some { addr := c }) [.field g] u], m) := by
      rw [operands, bind_apply, hop]
      simp [operands]
    refine run_shift ?_ 1 fun n => exec_assign n R sp _ e
    refine run_step Ends.stable (Le.of_succ fun n => (grows p n).operands R _)
      (fun _ _ _ le => .bind (evalMulti_mono R _ le) fun _ => .refl _) ⟨3, hos⟩ ?_
    refine Ends.value (s.uses_multi calls hb) (evalMulti_mono R _)
      (fun _ => const_mono _) fun v ws m' hm hv => ?_
    obtain ⟨w, u₁, rfl, hv⟩ := hv
    obtain ⟨vs, ts', u', m₂, hE', hs', hu', ht', hm, s'⟩ :=
      (s.grow hm).assignPoint hx hac hd hf hR (load_prefix hm hl) hv hk
    obtain rfl : ts = ts' := by simpa [hu] using hu'
    obtain rfl : u = u' := by simpa [ht] using ht'
    refine ⟨0, ?_⟩
    simp only [hE', Eval.setField, hs', Option.bind_eq_bind, Option.bind_some, if_true]
    exact ⟨R, m₂, by simp [assignAll, map_apply, hm], ⟨_, s'⟩, .refl _ _⟩
  | @compoundPoint Γ ac sp sb sl sx op x g T o e ks k k' hop hx hac hd hf hb hk =>
    intro O b m E R s
    obtain ⟨n1, n2, hop'⟩ := compound_op hop
    simp only [evalCode, runCode]
    refine run_shift ?_ 1 fun n => exec_compound n R sp _ e n1 n2
    exact compound_point s hx hac hd hf hop' hk (s.uses calls hb) (eval_mono R e)
  | @incDecPoint Γ ac sp sb sn sl sx op x g T raw ks hop hraw hx hac hd hf =>
    intro O b m E R s
    simp only [evalCode, runCode]
    have key : ∀ {sym : String} {o : BinOp}, BinOp.ofString? sym = some o → opKind o .int .const = some .int →
        (op.dropEnd 1).toString = sym → (if op == "++" then "+" else "-") = sym →
        ∃ n, Ends p b κ Γ Γ R (Eval.execStmt q f E (.assign sp "=" [.selector sl (.ident sx x) g]
          [.binary sb (op.dropEnd 1).toString (.selector sl (.ident sx x) g) (.lit sn .int raw)]))
          (exec p n R (.incDec sp op (.selector sl (.ident sx x) g)) m) := by
      intro sym o h1 h2 h3 h4
      rw [h3]
      refine run_shift (y := fun n => operand p n R (.selector sl (.ident sx x) g) >>= fun o => o.read p >>= fun old =>
        ((pure (.int 1, .untypedInt) : M TVal) >>= fun v => binary p sym old v) >>= fun w =>
          o.assign p w >>= fun _ => pure (.normal, R)) ?_ 1 fun n => by rw [exec]; simp [← h4]
      refine compound_point s hx hac hd hf h1 h2 ⟨0, ?_⟩ (const_mono _)
      eval_left
      simp only [hraw]
      exact ⟨_, m, rfl, .const (by simp [InRange]), List.prefix_refl _⟩
    rcases hop with rfl | rfl
    · exact key (sym := "+") (o := .add) rfl rfl (drop_one (b := "+") (by decide)) rfl
    · exact key (sym := "-") (o := .sub) rfl rfl (drop_one (b := "-") (by decide)) rfl
  | @definePoint Γ sp sx x T e e' ks h1 h2 hn hb =>
    intro O b m E R s
    simp only [evalCode, runCode]
    rw [Eval.execStmt]
    simp only [AssignKind.ofString?]
    refine run_shift (y := fun n => evalMulti p n R [e'] >>= fun vs =>
      assignAll p R ":=" [.ident sx x] [] vs) ?_ 1 fun n => by rw [exec]; simp
    refine Ends.value (struct_agrees calls s.env hb) (evalMulti_mono R _)
      (fun _ => const_mono _) fun v ws m' hm hv => ?_
    obtain ⟨c, us, h3, rfl, rfl, ws, ts, hu, hc, hf⟩ := hv
    have hnew := s.unused hm h3
    have s := s.adopt hm h3 (List.getElem?_eq_some_iff.mp hc).1
    have hv := Has.point (ac := .made) (O := fun a => O a ∨ a = c) (t := .ptr (.named T)) rfl hu hc (hf.any _) (.inr rfl)
    obtain ⟨R', m₂, hd, s', he⟩ := s.declareAny (k := .point T ks .made) h1 h2 hv ⟨rfl, rfl, _, hu, hf.typed⟩ (by
      intro d hd
      obtain rfl : d = (c, .struct .made) := by simpa [ownRef] using hd
      exact ⟨.inr rfl, hnew.2.1, fun _ => hnew.2.2, hnew.1⟩)
    refine ⟨0, R', m₂, ?_, ⟨_, s'⟩, he⟩
    simp [assignAll, s.head hn, Run.defaultType, assignable, under_ptr, ofOption, map_apply, hd]
  | @defineNew Γ sp sx x e k h1 h2 hn hm hb =>
    intro O b m E R s
    simp only [evalCode, runCode]
    rw [Eval.execStmt]
    simp only [AssignKind.ofString?]
    refine run_shift (y := fun n => evalMulti p n R [e] >>= fun vs =>
      assignAll p R ":=" [.ident sx x] [] vs) ?_ 1 fun n => by rw [exec]; simp
    refine Ends.value (made_agrees calls s.env hm hb) (evalMulti_mono R _)
      (fun _ => const_mono _) fun v ws m' hm hv => ?_
    obtain ⟨⟨w, t⟩, rfl, hv⟩ := hv
    obtain ⟨u, _, ht⟩ := hv.1.defaultType hw rfl
    obtain ⟨r, rfl, hr₁, hr₂, h⟩ := hv.owned
    obtain ⟨hd, _, _⟩ := h ht
    have ht : Holds p (.slice k) t := by
      cases hv.1 with | slice hu hk => exact ⟨_, hu, hk⟩
    obtain ⟨_, ha, hv⟩ := h ht
    have hnew := s.unused hm hr₁
    have s := s.adopt hm hr₁ hr₂
    obtain ⟨R', m₂, hd', s', he⟩ := s.declareAny (k := .owned k) h1 h2 hv ht (by
      intro c hc
      obtain rfl : c = (r.array.addr, .slice) := by simpa [ownRef] using hc
      exact ⟨.inr rfl, hnew.2.1, fun _ => hnew.2.2, hnew.1⟩)
    refine ⟨0, R', m₂, ?_, ⟨_, s'⟩, he⟩
    simp [assignAll, s.head hn, hd, ha, ofOption, map_apply, hd']
  | @assignNew Γ sp sx x e k hx hm hb =>
    intro O b m E R s
    obtain ⟨vs, ws, r, a, t, u, hE, hR, hl, hne, hu, hk, _⟩ := s.owned hx
    simp only [evalCode, runCode]
    rw [Eval.execStmt]
    simp only [AssignKind.ofString?]
    refine run_shift ?_ 1 fun n => exec_assign n R sp _ e
    refine run_step Ends.stable (Le.of_succ fun n => (grows p n).operands R _)
      (fun _ _ _ le => .bind (evalMulti_mono R _ le) fun _ => .refl _) ⟨2, operands_ident hne hR sx⟩ ?_
    refine Ends.value (made_agrees calls s.env hm hb) (evalMulti_mono R _)
      (fun _ => const_mono _) fun v ws m' hm hv => ?_
    obtain ⟨⟨w, t'⟩, rfl, hv⟩ := hv
    obtain ⟨r', rfl, h1, h2, h⟩ := hv.owned
    obtain ⟨_, ha, hv⟩ := h (t := t) ⟨u, hu, hk⟩
    obtain ⟨m₂, hst, s'⟩ := s.replace hm hx hR h1 h2 hv
    refine ⟨0, ?_⟩
    simp only [hE]
    exact ⟨R, m₂, by simp [assignAll, map_apply, assign_place ha hst], s', .refl _ _⟩
  | @append Γ sp sx sc sf sx' x es k ks' hx hS hΓ hlen hb ht =>
    intro O b m E R s
    obtain ⟨hw', hbi, hf, hT, hN, hG, hlim⟩ := calls.2.2.2.2.1.2.2 hS
    exact append_agrees calls s hx ⟨hw', hbi, hf, hT, hN, hG⟩ hΓ hlen hb ht (.inl hlim)
  | @assignElem Γ sp sl sx x i e k ki k' hx hi hki he hk' =>
    intro O b m E R s
    obtain ⟨vs, ws, r, a, t, u, hE, hR, hl, hne, hu, hk, _⟩ := s.owned hx
    simp only [evalCode, runCode]
    have hev : Eval.execStmt q f E (.assign sp "=" [.index sl (.ident sx x) i] [e]) =
        Eval.withValue ((Eval.eval q f E i).andThen fun j =>
            (Eval.eval q f E e).andThen fun v => Eval.setIndex (.slice vs) j v) fun w => some (.normal (E.set x w)) := by
      rw [Eval.execStmt, hE]
      simp only [Eval.evalList_cons, Eval.evalList]
      rcases Eval.eval q f E i with _ | _ | _ <;> rcases Eval.eval q f E e with _ | _ | _ <;> rfl
    rw [hev]
    refine run_shift ?_ 1 fun n => exec_assign n R sp _ e
    have hops := fun n => operands_elem (n := n) (i := i) (sl := sl) (sx := sx) hne hR hl hu
    obtain ⟨n, h⟩ := Runs.up (eval_agrees calls hi s.env) (eval_mono R i)
    rcases hxi : Eval.eval q f E i with _ | v | v <;> rw [hxi] at h
    · exact ⟨0, trivial⟩
    · obtain ⟨e', m', h, hp⟩ := h
      exact run_error ⟨n + 3, by rw [hops, bind_apply, h]⟩ ⟨_, _, rfl, hp⟩
    · obtain ⟨w, m₁, h, hh, hm⟩ := h
      obtain ⟨j, rfl, hj⟩ := hh.index hki
      have s := s.grow hm
      refine run_step Ends.stable (Le.of_succ fun n => (grows p n).operands R _)
        (fun _ _ _ le => .bind (evalMulti_mono R _ le) fun _ => .refl _)
        (a := [.elem r j [] u]) (m' := m₁)
        ⟨n + 3, by rw [hops, bind_apply, h]; simp [asInt, hj]⟩ ?_
      have hval : Eval.withValue ((Eval.eval q f E e).andThen fun v => Eval.setIndex (.slice vs) (.int j) v)
          (fun w => some (.normal (E.set x w))) = Eval.withValue (Eval.eval q f E e) fun v =>
            Eval.withValue (Eval.setIndex (.slice vs) (.int j) v) fun w => some (.normal (E.set x w)) := by
        rcases Eval.eval q f E e with _ | _ | _ <;> rfl
      erw [hval]
      refine Ends.value (s.uses_multi calls he) (evalMulti_mono R _)
        (g := fun _ vs => assignAll p R "=" [.index sl (.ident sx x) i] [.elem r j [] u] vs)
        (fun _ => const_mono _) fun v ws m₂ hm₂ hv => ?_
      refine ⟨0, ?_⟩
      obtain ⟨w, t', rfl, hv⟩ := hv
      obtain ⟨ha, hv⟩ := hv.assignable hk' hk.holds
      obtain ⟨h1, h2⟩ := (s.grow hm₂).setElem hx hE hR (load_prefix hm₂ (load_prefix hm hl)) hu hv j
      by_cases hr : 0 ≤ j ∧ j.toNat < vs.length
      · obtain ⟨l, m₃, h3, h4, s'⟩ := h1 hr
        simp only [Eval.setIndex, if_pos hr]
        exact ⟨R, m₃, by simp [assignAll, map_apply, assign_elem ha h3 h4], ⟨_, s'⟩, .refl _ _⟩
      · simp only [Eval.setIndex, if_neg hr]
        exact ⟨.indexOutOfRange, m₂, by
          simp [assignAll, Operand.assign, Operand.locate, h2 hr, ofRes], rfl⟩
  | @varOwned Γ sp sg sv x te t k h1 h2 hT ht hz =>
    intro O b m E R s
    obtain ⟨u, hu, hk⟩ := ht
    have hz' : zero p t = some (.slice none) := by
      show zeroAt p 64 t = _
      rw [zeroAt]
      simp [hu]
    obtain ⟨R', m', hd, s', he⟩ := s.declareAny (k := .owned k) (w := .slice none) (v := .slice []) (t := t) h1 h2
      (.owned hu hk rfl (by simp [InRange]) .nil (by simp [Whole])) ⟨u, hu, hk⟩ (by simp [ownRef])
    refine ⟨3, ?_⟩
    simp only [evalCode, runCode]
    rw [Eval.execStmt, exec, declareVars]
    simp only [Eval.inOrder_toProgram, hz]
    refine ⟨R', m', ?_, ⟨_, s'⟩, he⟩
    have ha : assignable p t (.slice none, t) = some (.slice none) :=
      assignable_typed hu (by simp) (by rintro rfl; simp at hu) (by rintro rfl; simp at hu)
    simp [hT, hz', ha, ofOption, bind_apply, hd, declareVars]
  | @compound Γ sp sx op o x e k k' hop hwr hx hb hk =>
    intro O b m E R s
    have hkn : k.copies := by
      cases k <;> first | rfl | (cases o <;> cases k' <;> simp [opKind, opKind.ints] at hk)
    obtain ⟨v₀, w₀, a, t, hE, hR, h₀, _, ho, hr⟩ := s.find hx (Kind.copies.ne_nil hkn) sx 0
    obtain ⟨n1, n2, hop'⟩ := compound_op hop
    simp only [evalCode, runCode]
    rw [Eval.execStmt]
    simp only [hop, hE]
    refine run_shift ?_ 1 fun n => exec_compound n R sp _ e n1 n2
    refine run_step Ends.stable (operand_mono R _) (fun _ _ _ le => .bind (.refl _) fun _ =>
      .bind (.bind (eval_mono R e le) fun _ => .refl _) fun _ => .refl _) ⟨1, by rw [ho]; rfl⟩ ?_
    refine run_step Ends.stable (const_mono _) (fun _ _ _ le =>
      .bind (.bind (eval_mono R e le) fun _ => .refl _) fun _ => .refl _) ⟨0, hr⟩ ?_
    have hrun : ∃ n, Evals p O k m
        ((Eval.eval q f E e).andThen fun v => Eval.operate o v₀ v)
        (eval p n R e >>= fun v => binary p (op.dropEnd 1).toString (w₀, t) v) :=
      Runs.bind (g := fun _ v => binary p (op.dropEnd 1).toString (w₀, t) v)
        (s.uses calls hb) (eval_mono R e) (fun _ => const_mono _)
        fun v w m' hm hv => ⟨0, (binary_agrees hop' hk (h₀.mono (.of_prefix hm)) hv).evals⟩
    refine Ends.value hrun
      (fun le => .bind (eval_mono R e le) fun _ => .refl _) (fun _ => const_mono _)
      fun v w m' hm hv => ?_
    obtain ⟨m₂, hm, s'⟩ := (s.grow hm).assign hx hkn hwr hv (.inl rfl) hR
    exact ⟨0, R, m₂, by simp [map_apply, hm], ⟨_, s'⟩, .refl _ _⟩
  | @incDec Γ sp sx op x hop hx hwr =>
    intro O b m E R s
    obtain ⟨v₀, w₀, a, t, hE, hR, h₀, _, ho, hr⟩ := s.find hx (by simp) sx 0
    refine ⟨2, ?_⟩
    simp only [evalCode, runCode]
    rw [Eval.execStmt, exec]
    simp only [ho, pure_bind]
    rw [bind_apply, hr]
    cases h₀ with | @int i _ ht hi =>
    have one : Has p O m .const (.int 1) (.int 1) .untypedInt := .const (by simp [InRange])
    have key : ∀ {o : BinOp} {sym : String} {j : Int}, BinOp.ofString? sym = some o →
        opKind o .int .const = some .int → Eval.operate o (.int i) (.int 1) = some (.ok (.int j)) →
        ∃ m', (binary p sym (.int i, t) (.int 1, .untypedInt) >>= fun v =>
          Operand.assign p (.place { addr := a } [] t) v) m = some (.ok (), m') ∧
          State p b O m' Γ (E.set x (.int j)) R := by
      intro o sym j h1 h2 h3
      have := binary_agrees (m := m) h1 h2 (Has.int ht hi) one
      rw [h3] at this
      obtain ⟨w, u, hv, h⟩ := this
      obtain ⟨m', hm, s'⟩ := s.assign hx (by simp) hwr hv (.inl rfl) hR
      exact ⟨m', by rw [bind_apply, h]; exact hm, s'⟩
    rcases hop with rfl | rfl
    · obtain ⟨m', hm, s'⟩ := key (o := .add) (sym := "+") rfl rfl rfl
      simp only [Eval.incDecOp?, hE, Eval.binary, Option.bind_eq_bind, Option.bind_some]
      refine ⟨R, m', ?_, ⟨_, s'⟩, .refl _ _⟩
      change (binary p "+" _ _ >>= fun v => Operand.assign p _ v >>= fun _ => pure _) m = _
      rw [← bind_assoc, bind_apply, hm]
      rfl
    · obtain ⟨m', hm, s'⟩ := key (o := .sub) (sym := "-") rfl rfl rfl
      simp only [Eval.incDecOp?, hE, Eval.binary, Option.bind_eq_bind, Option.bind_some]
      refine ⟨R, m', ?_, ⟨_, s'⟩, .refl _ _⟩
      change (binary p "-" _ _ >>= fun v => Operand.assign p _ v >>= fun _ => pure _) m = _
      rw [← bind_assoc, bind_apply, hm]
      rfl
  | @var Γ sp sg sv x te e t k k' h1 h2 hT ht hb hk =>
    intro O b m E R s
    simp only [evalCode, runCode]
    rw [Eval.execStmt]
    refine run_shift ?_ 2 fun n => exec_var n R sp sg sv x e hT
    refine Ends.value (s.uses_multi calls hb) (evalMulti_mono R _)
      (fun _ _ _ le => .bind (.refl _) fun _ => .bind (.refl _) fun R' =>
        .bind (Le.of_succ (fun n => (grows p n).declareVars R' []) le) fun _ => .refl _)
      fun v ws m' hm hv => ?_
    obtain ⟨w, u, rfl, hv⟩ := hv
    obtain ⟨R', m₂, hd, s', he⟩ := (s.grow hm).declare h1 h2 (hv.assignable hk ht).2 ht
    refine ⟨1, R', m₂, ?_, ⟨_, s'⟩, he⟩
    simp [(hv.assignable hk ht).1, ofOption, bind_apply, map_apply, hd, declareVars]
  | @varZero Γ sp sg sv x te t k h1 h2 hT ht hz =>
    intro O b m E R s
    obtain ⟨w, hz', hv⟩ := zero_has ht
    obtain ⟨R', m', hd, s', he⟩ := s.declare h1 h2 hv ht
    refine ⟨3, ?_⟩
    simp only [evalCode, runCode]
    rw [Eval.execStmt, exec, declareVars]
    simp only [Eval.inOrder_toProgram, hz]
    refine ⟨R', m', ?_, ⟨_, s'⟩, he⟩
    have ha : assignable p t (w, t) = some w := (hv.same ht).1
    simp [hT, hz', ha, ofOption, bind_apply, hd, declareVars]
  | @ite Γ Γ₁ Γ₂ Γ₃ sp i els els' c body body' hs hi hc hb he ihi ihb ihe =>
    intro O b m E R s
    have hx : Eval.execStmt q f E (.ifStmt sp i c body els) = match evalCode q f E (.opt i) with
        | some (.normal E₁) => leave E (Eval.execStmt q f E₁ (.ifStmt sp none c body els))
        | x => leave E x := by
      cases i with
      | none => exact (eval_if_leave ..).symm
      | some i => exact eval_if_init ..
    have rest : ∀ {O : Nat → Prop} {m₁ : Store} {E₁ : Eval.Env} {R₁ : Env}, State p b O m₁ Γ₁ E₁ R₁ → ∃ n,
        Closed p b κ Γ₁ R₁ (Eval.execStmt q f E₁ (.ifStmt sp none c body els))
          (branch p n R₁ c body' els' m₁) := by
      intro O m₁ E₁ R₁ s₁
      rw [eval_if]
      refine Closed.value (g := fun n v => match v with
        | (.bool c, _) => if c then runCode p n R₁ (.stmt body') >>= fun r => pure r.1
          else runCode p n R₁ (.opt els') >>= fun r => pure r.1
        | _ => stuck) (s₁.uses calls hc) (eval_mono R₁ c) (fun v n k le => ?_)
        fun v w m₂ hm hv => ?_
      · dsimp only
        split
        · split
          · exact .bind (runCode_le le _ _) fun _ => .refl _
          · exact .bind (runCode_le le _ _) fun _ => .refl _
        · exact .refl _
      · obtain ⟨w, t⟩ := w
        have s₁ := s₁.grow hm
        cases hv with | @bool d =>
        cases d
        · obtain ⟨n, h⟩ := ihe s₁
          exact ⟨n, h.leave (.refl _ _) ⟨m₂, s₁⟩⟩
        · obtain ⟨n, h⟩ := ihb s₁
          exact ⟨n, h.leave (.refl _ _) ⟨m₂, s₁⟩⟩
    obtain ⟨n, h⟩ := init_agrees s hs hi (ihi s.block)
      (X := fun E => Eval.execStmt q f E (.ifStmt sp none c body els))
      (Y := fun n R => branch p n R c body' els') (fun R => branch_mono R c body' els') rest
    refine ⟨n + 1, ?_⟩
    change Ends p b κ Γ Γ R (Eval.execStmt q f E (.ifStmt sp i c body els))
      (exec p (n + 1) R (.ifStmt sp i c body' els') m)
    rw [hx, exec_if, ← bind_assoc]
    exact h.ends
  | @switch Γ Γ₁ sp bsp i tag k cs cs' hs hi ht _ ihi ihc =>
    intro O b m E R s
    have rest : ∀ {O : Nat → Prop} {m₁ : Store} {E₁ : Eval.Env} {R₁ : Env}, State p b O m₁ Γ₁ E₁ R₁ → ∃ n,
        Closed p b κ Γ₁ R₁ (Eval.execStmt q f E₁ (.switchStmt sp none tag bsp cs))
          (choose p n R₁ tag cs' m₁) := by
      intro O m₁ E₁ R₁ s₁
      rw [eval_switch]
      refine Closed.value (tag_agrees hw calls s₁.env ht) (tagValue_mono R₁ tag)
        (fun v _ _ le => .bind (Le.of_succ (fun n => (grows p n).execClauses R₁ v cs' none) le)
          fun _ => .refl _) fun v w m₂ hm hv => ?_
      have s₁ := s₁.grow hm
      have hk : k.ofVar.flat := by
        cases tag with
        | none => obtain rfl : k = .bool := ht; rfl
        | some _ => exact flat_ofVar ht.2.2
      obtain ⟨n, h⟩ := ihc v w.1 w.2 (hv.1.flat hk) hv.2 s₁
      have h := h.leave (.refl _ _) ⟨m₂, s₁⟩
      simp only [evalCode, runCode, leave_leave, map_eq_pure_bind, bind_assoc, pure_bind,
        bind_pure] at h
      exact ⟨n, h.catch⟩
    obtain ⟨n, h⟩ := init_agrees s hs hi (ihi s.block)
      (X := fun E => Eval.execStmt q f E (.switchStmt sp none tag bsp cs))
      (Y := fun n R => choose p n R tag cs') (fun R => choose_mono tag cs' R) rest
    refine ⟨n + 1, ?_⟩
    change Ends p b κ Γ Γ R (Eval.execStmt q f E (.switchStmt sp i tag bsp cs))
      (exec p (n + 1) R (.switchStmt sp i tag bsp cs') m)
    rw [eval_switch_init, exec_switch]
    exact h.ends
  | @count Γ sp sb init post sc sx x start stop k reads ss ss' hh safe hl _ hb hk _ _ ihi ihp ihb =>
    intro O b m E R s
    obtain ⟨n₁, h₁⟩ := ihi s.block
    simp only [evalCode, runCode] at h₁ ihp ihb ⊢
    rw [eval_count hh safe hl]
    have hlen := len_none calls hl
    obtain ⟨⟨s₁, s₂, rfl⟩, ⟨s₃, s₄, rfl⟩, hr, hx⟩ := countedHead_inv hh
    have hi : Eval.execStmt q f E (.assign s₁ ":=" [.ident s₂ x] [start]) =
        Eval.withValue (Eval.eval q f E start) fun v => some (.normal ((x, v) :: E)) := by
      rw [Eval.execStmt]
      rfl
    rw [hi] at h₁
    have hinit : ∀ {r}, exec p n₁ ([] :: R) (.assign s₁ ":=" [.ident s₂ x] [start]) m = some r →
        execInit p (n₁ + 1) ([] :: R) (some (.assign s₁ ":=" [.ident s₂ x] [start])) m =
          some (r.1.map (·.2), r.2) := by
      intro r h
      rw [execInit_eq, bind_apply]
      simp only [runCode, h]
      obtain ⟨_ | _, _⟩ := r <;> rfl
    suffices h : ∃ n, Closed p b κ Γ R _ ((execInit p n ([] :: R)
        (some (.assign s₁ ":=" [.ident s₂ x] [start])) >>= fun inner =>
          loop p n inner (some (.binary sc "<" (.ident sx x) stop))
            (some (.incDec s₃ "++" (.ident s₄ x))) (.block sb ss')) m) by
      obtain ⟨n, h⟩ := h
      exact ⟨n + 1, by rw [exec_for]; exact h.ends⟩
    have hmono : Mono (execInit p · ([] :: R) (some (.assign s₁ ":=" [.ident s₂ x] [start]))) :=
      Le.of_succ fun n => (grows p n).execInit _ _
    rcases hlo : Eval.eval q f E start with _ | v | v <;> rw [hlo] at h₁
    · exact ⟨0, trivial⟩
    · obtain ⟨e, m₁, h₁, hp⟩ := h₁
      exact run_error ⟨n₁ + 1, hinit h₁⟩ ⟨e, m₁, rfl, hp⟩
    · obtain ⟨R₁, m₁, h₁, ⟨_, s₁⟩, Δ, D, hlen', hΔ, hD⟩ := h₁
      obtain ⟨lo, rfl⟩ : ∃ i, v = .int i := by
        obtain ⟨_, _, _, _, _, _, e, _, _, hv, _⟩ := s₁.vars.find (x := x) (k := .int)
          (by simp) (by simp)
        obtain rfl := Option.some.inj ((List.lookup_cons_self ..).symm.trans e)
        cases hv
        exact ⟨_, rfl⟩
      obtain ⟨a, t, rfl⟩ : ∃ a t, R₁ = [(x, a, t)] :: R := by
        have hd : (visible Δ).length = 1 := by
          obtain rfl : Δ = [(x, .int)] :=
            List.append_cancel_right (bs := Γ.flatten) (show Δ ++ _ = [(x, .int)] ++ _ from
              by simpa using hΔ.symm)
          simp [visible_cons]
        obtain ⟨⟨y, a, t⟩, rfl⟩ := List.length_eq_one_iff.mp (hlen'.trans hd)
        have hy : y = x := by
          have := s₁.vars
          rw [hD] at this
          obtain ⟨_, _, _, _, _, _, e, _⟩ := this.uncons (by simp) (by simpa using s.names.globals)
          exact congrArg Prod.fst e
        subst hy
        exact ⟨a, t, s₁.names.ext (.cons (.cons .empty (by simp) _) s.names) (by simp [hD])⟩
      have hcong : Eval.eval q f E stop = Eval.eval q f ((x, .int lo) :: E) stop := by
        refine bound_congr hb hr hlen (fun n hn => ?_) fun n k hk he _ => ?_
        · have : n ≠ x := fun e => hx (e ▸ hn)
          simp [List.lookup_cons, beq_eq_false_iff_ne.mpr this]
        · have : n ≠ x := by
            intro e
            obtain rfl : Kind.int = k := by simpa [e] using hk
            exact he.ne_int rfl
          exact .inl (by simp [List.lookup_cons, beq_eq_false_iff_ne.mpr this])
      simp only [Eval.withValue_ok]
      rw [hcong]
      refine run_step Closed.stable hmono
        (fun R' => Le.of_succ fun n => (grows p n).loop R' _ _ _) ⟨n₁ + 1, hinit h₁⟩ ?_
      obtain ⟨n, hN⟩ := eval_agrees calls hb s₁.env
      rcases hhi : Eval.eval q f ((x, .int lo) :: E) stop with _ | v | v <;> rw [hhi] at hN
      · exact ⟨0, trivial⟩
      · -- The bound panics, so the first test panics.
        have hc : Basic S (([(x, .int)] :: Γ).flatten.lookup ·)
            (.binary sc "<" (.ident sx x) stop) .bool := .binary rfl hk (.var (by simp) (by simp)) hb
        obtain ⟨n₂, h₂⟩ := eval_agrees calls hc s₁.env
        have he : Eval.eval q f ((x, .int lo) :: E) (.binary sc "<" (.ident sx x) stop) =
            some (.error v) := by
          eval_left
          simp only [BinOp.ofString?]
          rw [Eval.eval, hhi]
          simp [Eval.evalIdent]
        rw [he] at h₂
        obtain ⟨e, m₂, h₂, hp⟩ := h₂
        exact run_shift (run_error ⟨n₂, h₂⟩ ⟨e, m₂, rfl, hp⟩) 1 fun n => loop_eq n ..
      · obtain ⟨⟨w, u⟩, _, _, hw', _⟩ := hN
        obtain ⟨hi, rfl, hhr⟩ : ∃ i, v = .int i ∧ InRange i := by
          cases hw' <;> simp [opKind, opKind.ints] at hk <;> exact ⟨_, rfl, by assumption⟩
        exact loop_agrees calls (sc := sc) (sx := sx) hr hx hlen s.names safe hb hk ihp ihb hhr _ rfl s₁ hhi
  | @«while» Γ sp sb sc sx x stop k reads ss ss' hf hr hk' safe hl hn hs hx hb hk hbody ihb =>
    intro O b m E R s
    have blocks := s.names
    simp only [evalCode, runCode] at ihb ⊢
    rw [eval_while hf hr hk' safe hl]
    obtain ⟨v, w, a, t, hE, _, hv, _⟩ := s.find hx (by simp) sx 0
    simp only [Eval.evalIdent, hE, Eval.withValue_ok]
    cases hv with | @int i _ _ hi =>
    suffices h : ∃ n, Closed p b κ Γ R _ ((execInit p n ([] :: R) none >>= fun inner =>
        loop p n inner (some (.binary sc "<" (.ident sx x) stop)) none (.block sb ss')) m) by
      obtain ⟨n, h⟩ := h
      exact ⟨n + 1, by rw [exec_for]; exact h.ends⟩
    refine run_step Closed.stable (Le.of_succ fun n => (grows p n).execInit _ _)
      (fun R' => Le.of_succ fun n => (grows p n).loop R' _ _ _) ⟨1, rfl⟩ ?_
    have s := s.block
    obtain ⟨n, hN⟩ := eval_agrees calls (Γ := (Γ.flatten.lookup ·)) hb s.env
    rcases hhi : Eval.eval q f E stop with _ | v | v <;> rw [hhi] at hN
    · exact ⟨0, trivial⟩
    · -- The bound panics, so the first test panics.
      have hc : Basic S (Γ.flatten.lookup ·) (.binary sc "<" (.ident sx x) stop) .bool :=
        .binary rfl hk (.var hx (by simp)) hb
      obtain ⟨n₂, h₂⟩ := eval_agrees calls hc s.env
      have he : Eval.eval q f E (.binary sc "<" (.ident sx x) stop) = some (.error v) := by
        eval_left
        simp only [BinOp.ofString?]
        rw [Eval.eval, hhi]
        simp [Eval.evalIdent, hE]
      rw [he] at h₂
      obtain ⟨e, m₂, h₂, hp⟩ := h₂
      exact run_shift (run_error ⟨n₂, h₂⟩ ⟨e, m₂, rfl, hp⟩) 1 fun n => loop_eq n ..
    · obtain ⟨⟨w, u⟩, _, _, hw', _⟩ := hN
      obtain ⟨hi', rfl, hhr⟩ : ∃ i, v = .int i ∧ InRange i := by
        cases hw' <;> simp [opKind, opKind.ints] at hk <;> exact ⟨_, rfl, by assumption⟩
      have hsafe : Eval.countedStatementsSafe (Eval.whileIndex x :: reads) ss := by
        simp only [Eval.countedBodySafe, Eval.countedStatementsSafe, Bool.and_eq_true] at safe
        exact safe.2
      obtain ⟨_, _, _, _, _, hcont⟩ := whileForm_inv hf
      refine while_agrees calls hf hr hsafe (len_none calls hl) blocks hn hs hx hb hk ?_ ihb hhr _ rfl s
        hE hi hhi
      intro E E' h
      refine no_continue (f := f) hbody (v := .int 0) (E := E) (E' := E'.drop (E'.length - E.length))
        (by simpa [Code.continues, Eval.stmtContinues] using hcont) ?_
      simp [Code.on, evalCode, eval_block, h, leave]
  | @rangeElem Γ sp s₁ sx sb x e k ss ss' h1 h2 hx safe he _ ihb =>
    intro O b m E R s
    simp only [evalCode, runCode] at ihb ⊢
    rw [eval_rangeElem q f E sp s₁ sx sb h1 hx safe]
    exact range_agrees calls hw he (by simp) (items := id) (fun _ => rfl)
      (Q := fun _ _ => True) (fun _ => trivial) [(x, k)]
      (fun src _ _ hi _ _ _ s _ => start_elem ⟨"int", rfl⟩ h1 h2 src hi s) ihb
      (fun _ _ _ _ _ => trivial) s
  | @rangeIndex Γ sp s₁ sy sb y s ks k ss ss' h1 h2 hy safe hs hks _ ihb =>
    intro O b m E R st
    simp only [evalCode, runCode] at ihb ⊢
    rw [eval_rangeIndex q f E sp sy s₁ sb h1 hy safe]
    exact range_agrees calls hw (hks.over hs s₁) (fun _ => st.constLen hs hks.elems s₁)
      (items := fun vs => (upTo 0 vs.length).map .int) (fun vs => by simp [upTo])
      (Q := fun _ _ => True) (fun _ => trivial) [(y, .int)]
      (fun src _ _ hi _ _ _ s _ => by
        obtain ⟨rfl, hlt⟩ := index_item hi
        exact start_index ⟨"int", rfl⟩ h1 h2 src hlt s) ihb
      (fun _ _ _ _ _ => trivial) st
  | @rangeBoth Γ sp s₁ sy sx sb y x s ks k t ss ss' h1 h2 h3 h4 hy hx hyx safe hs hks _ ihb =>
    intro O b m E R st
    simp only [evalCode, runCode] at ihb ⊢
    rw [eval_rangeBoth q f E sp sy sx s₁ sb h1 h3 hy hx hyx safe]
    have hsafe : Eval.countedStatementsSafe [y, s] (t :: ss) := by
      simpa [Eval.countedBodySafe] using safe
    refine range_agrees calls hw (hks.over hs s₁) (by simp)
      (items := fun vs => (upTo 0 vs.length).map .int) (fun vs => by simp [upTo])
      (Q := fun vs E => E.lookup s = some (.slice vs) ∧ Readable (.slice vs)) (fun h => by
        obtain ⟨_, _, v, _, _, _, hE, _, _, hv, _⟩ := st.vars.find hs hks.elems.ne_nil
        have he := eval_slice h (by simp [hE])
        exact ⟨he, Option.some.inj (hE.symm.trans he) ▸ hv.readable⟩) [(x, k), (y, .int)]
      (fun src _ _ hi _ _ _ st hE => by
        obtain ⟨rfl, hlt⟩ := index_item hi
        exact start_both ⟨"int", rfl⟩ h1 h2 h3 h4 hyx hy src hlt st hE.1) ihb
      (fun hi E E' hE h => ?_) st
    obtain ⟨rfl, hlt⟩ := index_item hi
    rw [bothBody_eq q f sb sp sy sx s₁ _ hy hE.1 hE.2 (List.getElem?_eq_getElem hlt)] at h
    exact ⟨(keep_slice (pre := [(x, _), (y, _)]) (by simp) (by simp [hx, hy]) hsafe h).trans hE.1, hE.2⟩
  | hold hx hs hb ih =>
    intro O b m E R s
    exact hold_agrees hx hs hb (fun r _ s => ih r s) s
  | noClause =>
    intro O b m E R s
    refine ⟨1, ?_⟩
    simp only [evalCode, runCode]
    rw [Eval.execClauses]
    exact ⟨R, m, by simp [execClauses], ⟨_, by simpa [leave] using s⟩, .refl _ _⟩
  | @runDefault Γ Γ₁ v w body body' _ ih =>
    intro O b m E R s
    obtain ⟨n, h⟩ := ih s.block
    refine ⟨n + 1, ?_⟩
    simp only [evalCode, runCode] at h ⊢
    rw [Eval.execClauses, execClauses]
    have := (h.leave (Γ := Γ) (R := R) ⟨[], [], rfl, rfl, rfl⟩ ⟨m, s⟩).ends
    simpa using this
  | @default Γ v w sp body body' cs cs' dflt dflt' _ ih =>
    intro O b m E R s
    obtain ⟨n, h⟩ := ih s
    refine ⟨n + 1, ?_⟩
    simp only [evalCode, runCode] at h ⊢
    rw [Eval.execClauses, execClauses]
    exact h
  | @case Γ Γ₁ v w t k sp es body body' cs cs' dflt dflt' hv he _ _ ihb ihc =>
    intro O b m E R s
    simp only [evalCode, runCode] at ihb ihc ⊢
    rw [Eval.execClauses]
    refine run_shift (y := fun n => matches? p n R (w, t) es >>= fun d =>
      if d then execList p n ([] :: R) body' >>= fun r => pure (r.1, R)
      else (·, R) <$> execClauses p n R (w, t) cs' dflt') ?_ 1 fun n => ?_
    · obtain ⟨n, hN⟩ := matches_agree calls hv s.env he
      have hmono : ∀ d : Bool, Mono fun n => (if d then execList p n ([] :: R) body' >>= fun r =>
          pure (r.1, R) else (·, R) <$> execClauses p n R (w, t) cs' dflt' : M (Flow × Env)) := by
        intro d n k le
        cases d
        · exact runCode_le le R (.clauses v (w, t) cs' dflt')
        · exact .bind (runCode_le le _ (.list body')) fun _ => .refl _
      rcases hm : Eval.matchAny q f E v es with _ | x | d <;> rw [hm] at hN
      · exact ⟨0, trivial⟩
      · obtain ⟨e, m', hN, hp⟩ := hN
        exact run_error ⟨n, hN⟩ ⟨e, m', rfl, hp⟩
      · obtain ⟨d', m', hN, rfl, hm'⟩ := hN
        refine run_step Ends.stable (Le.of_succ fun n => (grows p n).matchesAny R (w, t) es) hmono
          ⟨n, hN⟩ ?_
        have s := s.grow hm'
        cases d
        · exact ihc s
        · obtain ⟨n₁, h₁⟩ := ihb s.block
          refine ⟨n₁, ?_⟩
          have := (h₁.leave (Γ := Γ) (R := R) ⟨[], [], rfl, rfl, rfl⟩ ⟨m', s⟩).ends
          simpa [bind_assoc] using this
    · rw [execClauses, map_eq_pure_bind, bind_assoc]
      refine congrArg _ (funext fun d => ?_)
      cases d
      · rfl
      · simp only [if_true, bind_assoc, pure_bind]

end tolean.Go.Run
