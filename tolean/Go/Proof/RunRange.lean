import tolean.Go.Proof.RunLoop
import tolean.Go.Proof.RunOwned

/-!
The two interpreters agree on `range` loops over a slice.

Both evaluate the slice once and run the body once for each element.
`Spec/Eval.lean` goes over the list of the elements or of the indexes.
`Spec/Run.lean` counts, and reads each element from the array when its
iteration starts. They agree because the body does not change the array of the slice
(`Source.apart`).
-/
namespace tolean.Go.Run

open tolean.Go.Syntax
open tolean.Go.Memory (Store load)

variable {p : Program} {O : Nat → Prop} {S : Sigs} {b : Base p S.start} {m m₀ : Store} {E : Eval.Env} {κ : List Kind}

/-- The iterations of a `range` loop in `Spec/Eval.lean`. Each binds `y` to an
item and runs `body`. -/
def rangeLoop (body : Eval.Env → Option Eval.Outcome) (y : String) (E : Eval.Env)
    (items : List Eval.Val) : Option Eval.Outcome :=
  loopOut (Core.Loop.execLoop (fun inner => (body inner).map Eval.Outcome.toLoop)
    (fun v outer => some ((y, v) :: outer))
    (fun outer inner => some (inner.drop (inner.length - outer.length))) E items)

theorem rangeLoop_cons (body : Eval.Env → Option Eval.Outcome) (y : String) (E : Eval.Env)
    (v : Eval.Val) (items : List Eval.Val) : rangeLoop body y E (v :: items) =
      match leave E (body ((y, v) :: E)) with
      | some (.brk E') => some (.normal E')
      | some (.normal E') | some (.cont E') => rangeLoop body y E' items
      | x => x := by
  unfold rangeLoop
  rw [Core.Loop.execLoop]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rcases body ((y, v) :: E) with _ | ⟨_ | _ | _ | _ | _⟩ <;> rfl

theorem loopOut_eq (o : Option (Core.Loop.Outcome Eval.Env (Except Eval.Val Eval.Val))) :
    (o.bind fun
      | .normal inner => some (.normal inner)
      | .ret (.ok value) => some (.ret value)
      | .ret (.error value) => some (.panic value)
      | _ => none) = loopOut o := by
  rcases o with _ | ⟨_ | (_ | _) | _ | _⟩ <;> rfl

/-- The variables of the iteration `i` in `Spec/Run.lean`. `k` and `v` are the
variables of the loop, and `src` is the slice with the type of its elements. -/
def roundHead (p : Program) (R : Env) (k v : Option Expr) (keyType : Ty) (src : Option (Memory.Val × Ty))
    (i : Nat) : M Env :=
  (match v, src with
    | none, _ => pure []
    | some _, some (.slice s, t) => do
      pure [(← ofRes (Memory.index (← get) s i), t)]
    | some _, some (.array xs, t) => do pure [(← ofOption xs[i]?, t)]
    | _, _ => stuck) >>= fun vs =>
  assignAll p ([] :: R) ":=" (k.toList ++ v.toList) []
    ((k.toList.map fun _ => (.int i, keyType)) ++ vs) >>= fun r => pure r.2

/-- What follows the body of the iteration `i`. -/
def nextRound (p : Program) (n : Nat) (R : Env) (k v : Option Expr) (body : Stmt) (keyType : Ty)
    (src : Option (Memory.Val × Ty)) (i hi : Nat) : Flow → M Flow
  | .brk => pure .normal
  | .ret vs => pure (.ret vs)
  | _ => rounds p n R (some ":=") k v body keyType src (i + 1) hi

theorem rounds_eq (n : Nat) (R : Env) (k v : Option Expr) (body : Stmt) (keyType : Ty)
    (src : Option (Memory.Val × Ty)) (i hi : Nat) :
    rounds p (n + 1) R (some ":=") k v body keyType src i hi =
      if i ≥ hi then pure .normal else roundHead p R k v keyType src i >>= fun inner =>
        (exec p n inner body >>= fun r => pure r.1) >>= nextRound p n R k v body keyType src i hi := by
  rw [rounds]
  split
  · rfl
  · have tail : ∀ inner : Env, (exec p n inner body >>= fun r => match r.1 with
        | .brk => pure .normal
        | .ret vs => pure (.ret vs)
        | _ => rounds p n R (some ":=") k v body keyType src (i + 1) hi) =
        (exec p n inner body >>= fun r => pure r.1) >>= nextRound p n R k v body keyType src i hi := by
      intro inner
      rw [bind_assoc]
      refine congrArg _ (funext fun r => ?_)
      obtain ⟨_ | _ | _ | _, _⟩ := r <;> rfl
    simp only [roundHead, bind_assoc, ← tail]
    rcases v with _ | v
    · rfl
    · have hop : (some ":=" == some "=") = false := rfl
      rcases src with _ | ⟨_ | _, _⟩ <;>
        simp only [hop, Bool.false_eq_true, if_false, pure_bind, bind_assoc] <;> rfl

theorem nextRound_mono (R : Env) (k v : Option Expr) (body : Stmt) (keyType : Ty)
    (src : Option (Memory.Val × Ty)) (i hi : Nat) (fl : Flow) :
    Mono (nextRound p · R k v body keyType src i hi fl) := fun le => by
  cases fl
  case brk | ret => exact .refl _
  all_goals exact Le.of_succ (fun n => (grows p n).rounds R _ k v body keyType src _ hi) le

theorem leave_drop {E E₁ : Eval.Env} (h : E.length ≤ E₁.length) (x : Option Eval.Outcome) :
    leave E (leave E₁ x) = leave E x := by
  rcases x with _ | ⟨_ | _ | _ | _ | _⟩ <;> simp [leave] <;> omega

/-- The state at the start of the body of an iteration. -/
structure Round (p : Program) {S : Sigs} (b : Base p S.start) (κ : List Kind) (q : Eval.Program) (f : Nat) (Γ : Ctx) (R : Env)
    (head : M Env) (x : Option Eval.Outcome) (sb : Span) (ss : List Stmt) (m : Store)
    (E : Eval.Env) (Δ : List (String × Kind)) (D : List (String × Nat × Ty)) (E₁ : Eval.Env)
    (m₁ : Store) : Prop where
  head : head m = some (.ok (D :: R), m₁)
  state : Reaches p b m₁ (Δ :: Γ) E₁ (D :: R)
  length : E.length ≤ E₁.length ∧ D.length = (visible Δ).length
  body : x = Eval.exec q f E₁ ss

/-- The iterations of a `range` loop from `i` on. `Q` is what the body keeps in
the environment of `Spec/Eval.lean`. -/
theorem rounds_agree {q : Eval.Program} {f : Nat} {Γ : Ctx} {R : Env} {sb : Span} {ss : List Stmt} {body' : Stmt}
    {k v : Option Expr} {keyType : Ty} {src : Option (Memory.Val × Ty)} {y : String}
    (body : Eval.Env → Option Eval.Outcome) (items : List Eval.Val) (Q : Eval.Env → Prop)
    (Δ : List (String × Kind))
    (start : ∀ {i item}, items[i]? = some item → ∀ {O : Nat → Prop} {m E}, State p b O m Γ E R → Q E →
      ∃ D E₁ m₁, Round p b κ q f Γ R (roundHead p R k v keyType src i) (body ((y, item) :: E)) sb ss
        m E Δ D E₁ m₁)
    (run : ∀ {O : Nat → Prop} {m E R'}, State p b O m (Δ :: Γ) E R' → ∃ n, Ends p b κ (Δ :: Γ) (Δ :: Γ) R'
      (Eval.execStmt q f E (.block sb ss)) (exec p n R' body' m))
    (keep : ∀ {i : Nat} {item}, items[i]? = some item → ∀ {E E'}, Q E →
      body ((y, item) :: E) = some (.normal E') ∨ body ((y, item) :: E) = some (.cont E') →
      Q (E'.drop (E'.length - E.length))) :
    ∀ (d : Nat) {O : Nat → Prop} {i : Nat} {m : Store} {E : Eval.Env}, items.length - i = d → State p b O m Γ E R → Q E →
      ∃ n, Closed p b κ Γ R (rangeLoop body y E (items.drop i))
        (rounds p n R (some ":=") k v body' keyType src i items.length m) := by
  intro d
  induction d with
  | zero =>
    intro O i m E hd s _
    have hi : items.length ≤ i := by omega
    refine ⟨1, ?_⟩
    rw [rounds_eq, if_pos hi, List.drop_of_length_le hi]
    exact ⟨m, rfl, _, s⟩
  | succ d ih =>
    intro O i m E hd s hQ
    have hi : i < items.length := by omega
    refine run_shift (y := fun n => roundHead p R k v keyType src i >>= fun inner =>
      (exec p n inner body' >>= fun r => pure r.1) >>=
        nextRound p n R k v body' keyType src i items.length) ?_ 1
      fun n => by rw [rounds_eq, if_neg (by omega)]
    obtain ⟨D, E₁, m₁, h⟩ := start (List.getElem?_eq_getElem hi) s hQ
    have hm : ∀ inner, Mono fun n => exec p n inner body' >>= fun r => pure r.1 :=
      fun inner _ _ le => .bind (exec_mono inner _ le) fun _ => .refl _
    refine run_step Closed.stable (fun _ => .refl _)
      (fun inner _ _ le => .bind (hm inner le) fun fl => nextRound_mono R k v _ keyType src i _ fl le)
      ⟨0, h.head⟩ ?_
    obtain ⟨_, hst⟩ := h.state
    obtain ⟨n, hn⟩ := run hst
    have hc := hn.leave (Γ := Γ) (R := R) (E := E) ⟨Δ, D, h.length.2, rfl, rfl⟩ ⟨m, s⟩
    rw [eval_block, leave_drop h.length.1, ← h.body] at hc
    rw [List.drop_eq_getElem_cons hi, rangeLoop_cons]
    have next : ∀ {O : Nat → Prop} {E' m'}, State p b O m' Γ (E'.drop (E'.length - E.length)) R →
        (body ((y, items[i]) :: E) = some (.normal E') ∨ body ((y, items[i]) :: E) = some (.cont E')) →
        ∃ n, Closed p b κ Γ R (rangeLoop body y (E'.drop (E'.length - E.length)) (items.drop (i + 1)))
          (rounds p n R (some ":=") k v body' keyType src (i + 1) items.length m') :=
      fun s h => ih (by omega) s (keep (List.getElem?_eq_getElem hi) hQ h)
    have go := fun {P : Option (Except Panic Flow × Store) → Prop} (st : Stable P) {fl : Flow}
      {m' : Store} (h : (exec p n (D :: R) body' >>= fun r => pure r.1) m₁ =
        some (.ok fl, m')) =>
      run_step st (hm (D :: R)) (nextRound_mono (p := p) R k v body' keyType src i
        items.length) ⟨n, h⟩
    rcases hx : body ((y, items[i]) :: E) with _ | ⟨E' | w | w | E' | E'⟩ <;> rw [hx] at hc next
    · exact ⟨0, trivial⟩
    · obtain ⟨m', h, _, s⟩ := hc
      exact go Closed.stable h (next s (.inl rfl))
    · obtain ⟨m', ws, h, hv⟩ := hc
      exact go Closed.stable h ⟨0, m', ws, rfl, hv⟩
    · obtain ⟨e, m', h, hp⟩ := hc
      exact run_error ⟨n, h⟩ ⟨e, m', rfl, hp⟩
    · obtain ⟨m', h, _, s⟩ := hc
      exact go Closed.stable h ⟨0, m', rfl, _, s⟩
    · obtain ⟨m', h, _, s⟩ := hc
      exact go Closed.stable h (next s (.inr rfl))

/-! ### The start of an iteration -/

theorem State.block {Γ : Ctx} {R : Env} (h : State p b O m Γ E R) :
    State p b O m ([] :: Γ) E ([] :: R) :=
  ⟨h.vars, .cons .empty h.names, h.base, by
    rw [h.names.dropLast]
    intro d hd r hr
    rcases List.mem_cons.mp hd with rfl | hd
    · cases hr
    · exact h.above d hd r hr, h.own⟩

/-- A new variable in the innermost block. -/
theorem State.new {Γ : Ctx} {c : List (String × Kind)} {d : List (String × Nat × Ty)} {R : Env}
    (s : State p b O m (c :: Γ) E (d :: R)) {x : String} {k : Kind} (h1 : x ≠ "_") (h2 : S.start.Fresh x)
    {v : Eval.Val} {w : Memory.Val} {t : Ty} (hv : Has p O m k v w t) (ht : Holds p k t) :
    Run.declare (d :: R) x w t m = some (.ok (((x, m.length, t) :: d) :: R), m ++ [.var w]) ∧
      State p b O (m ++ [.var w]) (((x, k) :: c) :: Γ) ((x, v) :: E) (((x, m.length, t) :: d) :: R) := by
  obtain ⟨R', m', h, s', _⟩ := s.declare h1 h2 hv ht
  have hd : Run.declare (d :: R) x w t m =
      some (.ok (((x, m.length, t) :: d) :: R), m ++ [.var w]) := by
    simp [Run.declare, h1, h2.1, allocate, Memory.alloc, bind_apply]
    rfl
  rw [hd] at h
  simp only [Option.some.injEq, Prod.mk.injEq, Except.ok.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨hd, s'⟩

/-- What both interpreters know of the slice of the loop at its start. The arrays of `O` belong
to variables, and the code can change those of `L`. -/
structure Source (p : Program) (L O : Nat → Prop) (m : Store) (k : Kind) (u : Ty) (vs : List Eval.Val)
    (ws : List Memory.Val) (r : Option Memory.SliceRef) : Prop where
  elem : HoldsElem p k u
  backing : Backing m r ws
  range : InRange vs.length
  elems : HasElems p O m k u vs ws
  apart : Apart L r
  loose : ∀ a, L a → O a

/-- The element `i`, read at the start of its iteration. -/
theorem Source.read {L O' : Nat → Prop} {k : Kind} {u : Ty} {vs : List Eval.Val} {ws : List Memory.Val}
    {r : Option Memory.SliceRef} (h : Source p L O m₀ k u vs ws r) (hm : ArraysBut L m₀ m)
    (ho : ∀ a, O' a → a < m₀.length → O a) {i : Nat}
    {v : Eval.Val} (hi : vs[i]? = some v) :
    ∃ w, Memory.index m r i = .ok w ∧ Has p O' m k v w u ∧ i < vs.length := by
  obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp hi
  obtain ⟨hl, hg⟩ := (h.elems.share h.elem (O' := O') (m' := m) fun a es hn ha =>
    ⟨fun h' => hn (ho a h' (List.getElem?_eq_some_iff.mp ha).1), hm a es (fun h' => hn (h.loose a h')) ha⟩).get
  obtain ⟨w, hw, hv⟩ := hg i hlt
  obtain ⟨l, h1, h2⟩ := ((h.backing.but h.apart hm).index i).1 (by omega)
  refine ⟨w, ?_, hv, hlt⟩
  simp only [Memory.index, h1]
  simp [Core.Res.ok, Core.Res.andThen, h2, hw, Core.Res.lift]

theorem defaultType_scalar {k : Kind} {u : Ty} (h : HoldsElem p k u) : defaultType p u = some u := by
  cases u <;> first | rfl | (cases k <;> simp_all [HoldsElem, HoldsScalar, IsInt64, IsByte, IsBool, IsString])

theorem assignable_index {int : Ty} (h : IsInt64 p int) (i : Int) :
    assignable p int (.int i, int) = some (.int i) := by
  obtain ⟨_, h⟩ := h
  exact assignable_typed h (by simp) (by rintro rfl; simp at h) (by rintro rfl; simp at h)

theorem start_elem {q : Eval.Program} {f : Nat} {Γ : Ctx} {R : Env} {sb s₁ sx : Span}
    {ss : List Stmt} {x : String} {k : Kind} {u int : Ty} {vs : List Eval.Val}
    {ws : List Memory.Val} {r : Option Memory.SliceRef} (hint : IsInt64 p int)
    (h1 : x ≠ "_") (h2 : S.start.Fresh x) (h : Source p b.loose b.owned b.arrays k u vs ws r) {i : Nat} {item : Eval.Val}
    (hi : vs[i]? = some item) (s : State p b O m Γ E R) :
    ∃ D E₁ m₁, Round p b κ q f Γ R
      (roundHead p R (some (.ident s₁ "_")) (some (.ident sx x)) int (some (.slice r, u)) i)
      (Eval.exec q f ((x, item) :: E) ss) sb ss m E [(x, k)] D E₁ m₁ := by
  obtain ⟨w, hw, hv, _⟩ := h.read s.base.2 s.own.older hi
  obtain ⟨hd, s'⟩ := s.block.new h1 h2 hv h.elem.holds
  refine ⟨_, _, _, ?_, ⟨_, s'⟩, by simp [visible_cons h.elem.holds.ne_nil], rfl⟩
  have hdi : defaultType p int = some int := defaultType_scalar (k := .int) hint
  have hai := assignable_index hint i
  have hae := (hv.same h.elem.holds).1
  simp [roundHead, bind_apply, hw, ofRes, assignAll, hdi, hai, ofOption, declare, hae,
    defaultType_scalar h.elem] at hd ⊢
  exact hd

theorem start_index {q : Eval.Program} {f : Nat} {Γ : Ctx} {R : Env} {sb sy : Span}
    {ss : List Stmt} {y : String} {k : Kind} {u int : Ty} {vs : List Eval.Val}
    {ws : List Memory.Val} {r : Option Memory.SliceRef} (hint : IsInt64 p int)
    (h1 : y ≠ "_") (h2 : S.start.Fresh y) (h : Source p b.loose b.owned b.arrays k u vs ws r) {i : Nat}
    (hi : i < vs.length) (s : State p b O m Γ E R) :
    ∃ D E₁ m₁, Round p b κ q f Γ R
      (roundHead p R (some (.ident sy y)) none int (some (.slice r, u)) i)
      (Eval.exec q f ((y, .int i) :: E) ss) sb ss m E [(y, .int)] D E₁ m₁ := by
  have hv : Has p O m .int (.int i) (.int i) int :=
    .int hint (by have := h.range; unfold InRange at *; omega)
  obtain ⟨hd, s'⟩ := s.block.new h1 h2 hv (HoldsScalar.holds (k := .int) hint)
  refine ⟨_, _, _, ?_, ⟨_, s'⟩, by simp [visible_cons], rfl⟩
  simp [roundHead, bind_apply, assignAll, defaultType_scalar (k := .int) hint,
    assignable_index hint, ofOption, declare] at hd ⊢
  exact hd

/-- `x := s[i]` and then the body, as `Spec/Eval.lean` runs an iteration of
`for i, x := range s`. -/
def bothBody (q : Eval.Program) (f : Nat) (sb sr sy sx s₁ : Span) (y x s : String) (ss : List Stmt)
    (inner : Eval.Env) : Option Eval.Outcome := do
  match ← Eval.execStmt q f inner
      (.assign sb ":=" [.ident sx x] [.index sr (.ident s₁ s) (.ident sy y)]) with
  | .ret v => some (.ret v)
  | .panic x => some (.panic x)
  | .brk env' => some (.brk env')
  | .cont env' => some (.cont env')
  | .normal env' => Eval.exec q f env' ss

theorem bothBody_eq (q : Eval.Program) (f : Nat) (sb sr sy sx s₁ : Span) {y x s : String}
    (ss : List Stmt) (hy : y ≠ s) {vs : List Eval.Val} (hE : E.lookup s = some (.slice vs))
    (hr : Readable (.slice vs)) {i : Nat}
    {v : Eval.Val} (hi : vs[i]? = some v) :
    bothBody q f sb sr sy sx s₁ y x s ss ((y, .int i) :: E) =
      Eval.exec q f ((x, v) :: (y, .int i) :: E) ss := by
  obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp hi
  unfold bothBody
  rw [Eval.execStmt]
  simp only [Eval.AssignKind.ofString?]
  rw [Eval.eval, Eval.inOrder_late, Eval.both_then, Eval.eval, Eval.eval]
  have he : (List.lookup s ((y, Eval.Val.int i) :: E)) = some (.slice vs) := by
    simp [List.lookup_cons, beq_eq_false_iff_ne.mpr (Ne.symm hy), hE]
  rw [Eval.inOrder_toProgram, hr.evalIdent q he]
  simp [Eval.evalIdent, Core.Res.ok, Core.Res.andThen, Eval.indexString, hlt, Eval.withValue]

theorem start_both {q : Eval.Program} {f : Nat} {Γ : Ctx} {R : Env} {sb sr sy sx s₁ : Span}
    {ss : List Stmt} {y x s : String} {k : Kind} {u int : Ty} {vs : List Eval.Val}
    {ws : List Memory.Val} {r : Option Memory.SliceRef} (hint : IsInt64 p int)
    (h1 : y ≠ "_") (h2 : S.start.Fresh y) (h3 : x ≠ "_") (h4 : S.start.Fresh x) (hyx : y ≠ x) (hys : y ≠ s)
    (h : Source p b.loose b.owned b.arrays k u vs ws r) {i : Nat} (hi : i < vs.length) (st : State p b O m Γ E R)
    (hE : E.lookup s = some (.slice vs)) :
    ∃ D E₁ m₁, Round p b κ q f Γ R
      (roundHead p R (some (.ident sy y)) (some (.ident sx x)) int (some (.slice r, u)) i)
      (bothBody q f sb sr sy sx s₁ y x s ss ((y, .int i) :: E)) sb ss m E [(x, k), (y, .int)]
      D E₁ m₁ := by
  have hv : Has p O m .int (.int i) (.int i) int :=
    .int hint (by have := h.range; unfold InRange at *; omega)
  obtain ⟨w, hw, hx, _⟩ := h.read st.base.2 st.own.older (List.getElem?_eq_getElem hi)
  obtain ⟨hd, s'⟩ := st.block.new h1 h2 hv (HoldsScalar.holds (k := .int) hint)
  obtain ⟨hd', s''⟩ := s'.new h3 h4 (hx.mono (.of_prefix (List.prefix_append _ _))) h.elem.holds
  refine ⟨_, _, _, ?_, ⟨_, s''⟩, by simp [visible_cons h.elem.holds.ne_nil, visible_cons]; omega,
    bothBody_eq q f sb sr sy sx s₁ ss hys hE (.slice h.elems.readable) (List.getElem?_eq_getElem hi)⟩
  have hae := (hx.same h.elem.holds).1
  simp [roundHead, hw, ofRes, bind_apply, assignAll, defaultType_scalar (k := .int) hint, assignable_index hint,
    ofOption, hd, hd', hae, defaultType_scalar h.elem, List.lookup_cons,
    beq_eq_false_iff_ne.mpr (Ne.symm hyx), map_apply]

/-- The body keeps the slice of the loop. -/
theorem keep_slice {q : Eval.Program} {f : Nat} {K : List String} {pre E E' : Eval.Env} {s : String}
    {ss : List Stmt} (hK : K.contains s) (hs : ∀ b ∈ pre, b.1 ≠ s)
    (safe : Eval.countedStatementsSafe K ss)
    (h : Eval.exec q f (pre ++ E) ss = some (.normal E') ∨
      Eval.exec q f (pre ++ E) ss = some (.cont E')) :
    (E'.drop (E'.length - E.length)).lookup s = E.lookup s := by
  have step : Proof.Bound.Step K (pre ++ E) (pre ++ E) E' := by
    rcases h with h | h <;>
      exact Proof.Bound.stmts_ok q f K (pre ++ E) ss _ _ safe (Proof.Bound.keep_refl _ _) h
  obtain ⟨new, mid, rfl, hm, _, hk⟩ := step
  have hl : mid.length = pre.length + E.length := by simpa using congrArg List.length hm
  have hd : (new ++ mid).drop ((new ++ mid).length - E.length) = mid.drop pre.length := by
    rw [show (new ++ mid).length - E.length = new.length + pre.length by simp; omega,
      List.drop_append]
    simp
  have ht : (mid.take pre.length).map Prod.fst = pre.map Prod.fst := by
    rw [List.map_take, hm]
    simp
  have key := (hk s).1 hK
  rw [Proof.Bound.lookup_append_of_not_mem _ _ hs, ← List.take_append_drop pre.length mid,
    Proof.Bound.lookup_append_of_not_mem] at key
  · rw [hd, key]
  · intro b hb e
    have : b.1 ∈ pre.map Prod.fst := ht ▸ List.mem_map_of_mem hb
    obtain ⟨c, hc, e'⟩ := List.mem_map.mp this
    exact hs c hc (e'.trans e)

/-- The items of a loop over the indexes. -/
theorem index_item {n i : Nat} {item : Eval.Val} (h : ((upTo 0 n).map Eval.Val.int)[i]? = some item) :
    item = .int i ∧ i < n := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp h
  simp only [upTo, List.length_map, List.length_range] at hi
  exact ⟨by simp [upTo], by omega⟩

theorem eval_slice {q : Eval.Program} {f : Nat} {s₁ : Span} {s : String} {vs : List Eval.Val}
    (h : Eval.eval q f E (.ident s₁ s) = some (.ok (.slice vs))) (hs : (E.lookup s).isSome) :
    E.lookup s = some (.slice vs) := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hs
  rw [Eval.eval] at h
  simp only [Eval.evalIdent, hv, Core.Res.ok, Option.some.injEq, Except.ok.injEq] at h
  rw [hv, h]

theorem State.constLen {Γ : Ctx} {R : Env} (st : State p b O m Γ E R) {s : String} {k : Kind}
    {ks : Kind} (hs : Γ.flatten.lookup s = some ks) (hk : ks.Elems k) (s₁ : Span) :
    Run.constLen p R (.ident s₁ s) = pure none := by
  obtain ⟨_, _, _, w, a, t, _, hR, _, hh, _⟩ := st.vars.find hs hk.ne_nil
  obtain ⟨_, _, _, _, _, _, hu, _⟩ := hh.elems hk
  exact constLen_slice s₁ (by rw [find_eq, hR]) hu

/-! ### The loops -/

theorem eval_rangeElem (q : Eval.Program) (f : Nat) (E : Eval.Env) (sp s₁ sx sb : Span) {x : String}
    {e : Expr} {ss : List Stmt} (h1 : x ≠ "_") (h2 : (Eval.Expr.idents e).contains x = false)
    (safe : Eval.countedBodySafe (x :: Eval.Expr.idents e) (.block sb ss)) :
    Eval.execStmt q f E (.range sp (some ":=") (some (.ident s₁ "_")) (some (.ident sx x)) e
      (.block sb ss)) = Eval.withValue (Eval.eval q f E e) fun
        | .slice vs => rangeLoop (Eval.exec q f · ss) x E vs
        | _ => none := by
  rw [Eval.execStmt]
  simp only [beq_eq_false_iff_ne.mpr h1, h2, safe, Bool.not_true, Bool.or_self, Bool.false_eq_true,
    if_false, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
  refine congrArg _ (funext fun v => ?_)
  cases v <;> try rfl
  simp only [rangeLoop]
  rcases Core.Loop.execLoop _ _ _ _ _ with _ | ⟨_ | (_ | _) | _ | _⟩ <;> rfl

theorem eval_rangeIndex (q : Eval.Program) (f : Nat) (E : Eval.Env) (sp sy s₁ sb : Span)
    {y s : String} {ss : List Stmt} (h1 : y ≠ "_") (h2 : y ≠ s)
    (safe : Eval.countedBodySafe [y, s] (.block sb ss)) :
    Eval.execStmt q f E (.range sp (some ":=") (some (.ident sy y)) none (.ident s₁ s)
      (.block sb ss)) = Eval.withValue (Eval.eval q f E (.ident s₁ s)) fun
        | .slice vs => rangeLoop (Eval.exec q f · ss) y E ((upTo 0 vs.length).map .int)
        | _ => none := by
  rw [Eval.execStmt]
  simp only [beq_eq_false_iff_ne.mpr h1, beq_eq_false_iff_ne.mpr h2, safe, Bool.not_true,
    Bool.or_self, Bool.false_eq_true, if_false, Option.bind_eq_bind, Option.bind_some,
    Option.pure_def]
  refine congrArg _ (funext fun v => ?_)
  cases v <;> try rfl
  simp only [rangeLoop, sliceLen]
  rcases Core.Loop.execLoop _ _ _ _ _ with _ | ⟨_ | (_ | _) | _ | _⟩ <;> rfl

theorem eval_rangeBoth (q : Eval.Program) (f : Nat) (E : Eval.Env) (sp sy sx s₁ sb : Span)
    {y x s : String} {st : Stmt} {ss : List Stmt} (h1 : y ≠ "_") (h2 : x ≠ "_") (h3 : y ≠ s)
    (h4 : x ≠ s) (h5 : y ≠ x) (safe : Eval.countedBodySafe [y, s] (.block sb (st :: ss))) :
    Eval.execStmt q f E (.range sp (some ":=") (some (.ident sy y)) (some (.ident sx x))
      (.ident s₁ s) (.block sb (st :: ss))) = Eval.withValue (Eval.eval q f E (.ident s₁ s)) fun
        | .slice vs => rangeLoop (bothBody q f sb sp sy sx s₁ y x s (st :: ss)) y E
            ((upTo 0 vs.length).map .int)
        | _ => none := by
  rw [Eval.execStmt]
  · simp only [beq_eq_false_iff_ne.mpr h1, beq_eq_false_iff_ne.mpr h2, beq_eq_false_iff_ne.mpr h3,
      beq_eq_false_iff_ne.mpr h4, beq_eq_false_iff_ne.mpr h5, safe, Bool.not_true, Bool.or_self,
      Bool.false_eq_true, if_false, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
    refine congrArg _ (funext fun v => ?_)
    cases v <;> try rfl
    exact loopOut_eq _
  · exact fun h => h1 h

/-- The arrays that the code can change: they belong to variables that no loop reads. -/
def State.Loose (m : Store) (Γ : Ctx) (R : Env) (a : Nat) : Prop :=
  (a, .slice) ∈ owners m Γ.flatten R.flatten

/-- `b` with the arrays of the store `m`. Those of `L` can change, and those of `O` belong to
variables. -/
def Base.at (b : Base p S.start) (L O : Nat → Prop) (m : Store) : Base p S.start :=
  { b with arrays := m, loose := L, owned := O }

theorem State.at {Γ : Ctx} {R : Env} (h : State p b O m Γ E R) : State p (b.at (State.Loose m Γ R) O m) O m Γ E R :=
  ⟨h.vars, h.names, ⟨h.base.1, fun _ _ _ h => h⟩, h.above,
    ⟨h.own.outer, h.own.fits, fun _ h _ => h, Nat.le_refl _, h.own.nodup, h.own.mine, fun _ h _ => h, h.own.apart⟩⟩

/-- What a loop keeps in the store, when it also keeps the arrays that were
there at its start and that belong to no variable. -/
theorem Closed.weaken {L O₁ : Nat → Prop} {Γ : Ctx} {R : Env} {x : Option Eval.Outcome}
    {y : Option (Except Panic Flow × Store)} (hm : b.In m)
    (hl : ∀ a, L a → a < b.arrays.length → b.loose a)
    (ho₁ : ∀ a, O₁ a → a < b.arrays.length → b.owned a) (hg : b.arrays.length ≤ m.length)
    (h : Closed p (b.at L O₁ m) κ Γ R x y) : Closed p b κ Γ R x y := by
  have grow : ∀ {m'}, (b.at L O₁ m).In m' → b.In m' := fun h =>
    ⟨h.1, fun a es ho ha => h.2 a es
      (fun h => ho (hl a h (List.getElem?_eq_some_iff.mp ha).1)) (hm.2 a es ho ha)⟩
  have st : ∀ {m' E}, Reaches p (b.at L O₁ m) m' Γ E R → Reaches p b m' Γ E R := fun ⟨O', h⟩ =>
    ⟨O', h.vars, h.names, grow h.base, h.above, h.own.outer, h.own.fits,
      fun a ha hn => hl a (h.own.loose a ha (Nat.lt_of_lt_of_le hn hg)) hn,
      Nat.le_trans hg h.own.grown, h.own.nodup, h.own.mine,
      fun a ha hn => ho₁ a (h.own.older a ha (Nat.lt_of_lt_of_le hn hg)) hn, h.own.apart⟩
  rcases x with _ | ⟨E' | v | v | E' | E'⟩
  · trivial
  · obtain ⟨m', h, s⟩ := h; exact ⟨m', h, st s⟩
  · obtain ⟨m', ws, h, hb, hv⟩ := h; exact ⟨m', ws, h, grow hb, hv⟩
  · exact h
  · obtain ⟨m', h, s⟩ := h; exact ⟨m', h, st s⟩
  · obtain ⟨m', h, s⟩ := h; exact ⟨m', h, st s⟩

/-- A `range` loop after the evaluation of its slice. -/
def overSlice (p : Program) (n : Nat) (R : Env) (k v : Option Expr) (body : Stmt) (int : Ty) :
    TVal → M Flow := fun (x, t) => do
  match x, ← ofOption (under p t) with
  | .int hi, _ =>
    let t ← ofOption (defaultType p t)
    rounds p n R (some ":=") k v body t none 0 hi.toNat
  | .slice s, .slice e =>
    rounds p n R (some ":=") k v body int (some (.slice s, e)) 0 (Memory.sliceLen s)
  | .array vs, .array _ e =>
    rounds p n R (some ":=") k v body int (some (.array vs, e)) 0 vs.length
  | _, _ => stuck

theorem overSlice_mono (R : Env) (k v : Option Expr) (body : Stmt) (int : Ty) (w : TVal) :
    Mono (overSlice p · R k v body int w) := fun le => by
  have hr := fun t src hi => Le.of_succ (fun n => (grows p n).rounds R (some ":=") k v body t src 0 hi) le
  obtain ⟨x, t⟩ := w
  refine .bind (.refl _) fun u => ?_
  cases x
  case int => exact .bind (.refl _) fun _ => hr _ _ _
  case slice => cases u <;> first | exact hr _ _ _ | exact .refl _
  case array => cases u <;> first | exact hr _ _ _ | exact .refl _
  all_goals exact .refl _

theorem exec_range (hw : p.impl.width = 64) (n : Nat) (R : Env) (sp : Span) (k v : Option Expr)
    (e : Expr) (body : Stmt) (h : v.isNone → constLen p R e = pure none) :
    exec p (n + 2) R (.range sp (some ":=") k v e body) =
      (eval p n R e >>= overSlice p n R k v body (.num "int" true 64)) >>= fun fl => pure (fl, R) := by
  have hi : basicType p.impl.width "int" = some (.num "int" true 64) := by rw [hw]; rfl
  rw [exec, execRange, hi]
  cases v with
  | none =>
    rw [h rfl]
    simp only [ofOption, pure_bind, Option.isNone_none, if_true]
    rfl
  | some v => rfl

/-- The code can change an array, or it cannot. -/
theorem one_flag {l : List (Nat × Hold)} (hn : (l.map (·.1)).Nodup) {a : Nat} (h1 : (a, .slice) ∈ l)
    (h2 : (a, .held) ∈ l) : False := by
  induction l with
  | nil => cases h1
  | cons c l ih =>
    simp only [List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.mp h1 with e1 | h1 <;> rcases List.mem_cons.mp h2 with e2 | h2
    · rw [← e1] at e2; cases e2
    · exact hn.1 (List.mem_map.mpr ⟨_, h2, by rw [← e1]⟩)
    · exact hn.1 (List.mem_map.mpr ⟨_, h1, by rw [← e2]⟩)
    · exact ih hn.2 h1 h2

/-- A `range` loop agrees when its iterations do. -/
theorem range_agrees {q : Eval.Program} {f : Nat} (calls : CallsAgree p q S f)
    (hw : p.impl.width = 64) {Γ : Ctx} {R : Env} {sp sb : Span} {ss : List Stmt} {body' : Stmt} {k v : Option Expr}
    {e : Expr} {ke : Kind} (he : Over S (Γ.flatten.lookup ·) e ke)
    (hc : v.isNone → constLen p R e = pure none) {y : String} {body : Eval.Env → Option Eval.Outcome}
    {items : List Eval.Val → List Eval.Val} (hitems : ∀ vs, (items vs).length = vs.length)
    {Q : List Eval.Val → Eval.Env → Prop} (hQ : ∀ {vs}, Eval.eval q f E e = some (.ok (.slice vs)) → Q vs E)
    (Δ : List (String × Kind))
    (start : ∀ {b : Base p S.start} {u vs ws r}, Source p b.loose b.owned b.arrays ke u vs ws r → ∀ {i item},
      (items vs)[i]? = some item → ∀ {O : Nat → Prop} {m E}, State p b O m Γ E R → Q vs E →
      ∃ D E₁ m₁, Round p b κ q f Γ R
        (roundHead p R k v (.num "int" true 64) (some (.slice r, u)) i) (body ((y, item) :: E)) sb ss
        m E Δ D E₁ m₁)
    (run : ∀ {O : Nat → Prop} {b : Base p S.start} {m E R'}, State p b O m (Δ :: Γ) E R' → ∃ n, Ends p b κ (Δ :: Γ) (Δ :: Γ) R'
      (Eval.execStmt q f E (.block sb ss)) (exec p n R' body' m))
    (keep : ∀ {vs} {i : Nat} {item}, (items vs)[i]? = some item → ∀ {E E'}, Q vs E →
      body ((y, item) :: E) = some (.normal E') ∨ body ((y, item) :: E) = some (.cont E') →
      Q vs (E'.drop (E'.length - E.length)))
    (s : State p b O m Γ E R) :
    ∃ n, Ends p b κ Γ Γ R (Eval.withValue (Eval.eval q f E e) fun
        | .slice vs => rangeLoop body y E (items vs)
        | _ => none)
      (exec p n R (.range sp (some ":=") k v e body') m) := by
  suffices h : ∃ n, Closed p b κ Γ R (Eval.withValue (Eval.eval q f E e) fun
        | .slice vs => rangeLoop body y E (items vs)
        | _ => none)
      ((eval p n R e >>= overSlice p n R k v body' (.num "int" true 64)) m) by
    obtain ⟨n, h⟩ := h
    exact ⟨n + 2, by rw [exec_range hw n R sp k v e _ hc]; exact h.ends⟩
  -- The value of `e`, and what both know of it.
  have hN : ∃ n, Runs (fun m' v w => m <+: m' → ∃ vs ws r u t, v = .slice vs ∧ w = (.slice r, t) ∧
      under p t = some (.slice u) ∧ Source p (State.Loose m' Γ R) O m' ke u vs ws r) m
      (Eval.eval q f E e) (eval p n R e) := by
    rcases he with he | ⟨sx, x, r, hs, he⟩
    · obtain ⟨n, hN⟩ := eval_agrees calls he s.env
      refine ⟨n, ?_⟩
      rcases hx : Eval.eval q f E e with _ | x | x <;> rw [hx] at hN
      · trivial
      · exact hN
      · obtain ⟨⟨w, t⟩, m', h, hv, hm⟩ := hN
        refine ⟨_, m', h, fun hm => ?_, hm⟩
        cases hv with | @slice _ vs ws r _ u hu hk hb hr hes hap =>
        exact ⟨vs, ws, r, u, t, rfl, rfl, hu, hk, hb, hr, hes,
          fun c hc hl => hap c hc ((s.grow hm).own.mine _ hl).1, fun a h => ((s.grow hm).own.mine _ h).1⟩
    · obtain ⟨h1, _, v, w, a, t, hE, hR, hl, hh, _⟩ := s.vars.find hs (by simp)
      have hv : Runs (IsSlice p O ke (· = r)) m (Eval.eval q f E (.ident sx x)) (typed p (.slice ke) 1 R (.ident sx x)) := by
        eval_left
        simp only [Eval.evalIdent, hE]
        cases hh with | @held _ vs ws _ _ u hu hk hb hr hes hw =>
        refine ⟨(.slice r, t), m, ?_, ⟨vs, ws, r, u, t, rfl, rfl, hu, hk, hb, hr, hes, r, rfl, fun _ h => h⟩, List.prefix_refl _⟩
        have hx : operand p 1 R (.ident sx x) = pure (.place { addr := a } [] t) := by
          unfold operand
          simp [h1, find_eq, hR]
        rw [typed, hx]
        simp only [Operand.type, pure_bind, ofOption, if_pos (show (Kind.slice ke).fits p t from ⟨u, hu⟩)]
        simp [Operand.read, Operand.locate, partOf, Part.steps, ofRes, reads, ofOption, bind_apply, hl]
      have hv' : ∃ n, Runs (IsSlice p O ke (· = r)) m (Eval.eval q f E e) (eval p n R e) := by
        rcases he with rfl | ⟨s', low, rfl, hi⟩
        · exact ⟨2, hv.le (typed_eval _ 1 R _)⟩
        · cases low with
          | none =>
            eval_left
            exact slice_agrees (x := some (.ok (.int 0))) ⟨1, hv⟩ fun {m'} _ =>
              ⟨1, none, m', by rw [evalOpt]; rfl, rfl, List.prefix_refl _⟩
          | some i =>
            obtain ⟨ki, hki, hi⟩ := hi i rfl
            eval_left
            exact slice_agrees ⟨1, hv⟩ fun hm => Runs.up_opt ((eval_agrees calls hi (s.env.mono hm)).imp
              fun _ h => h.imp fun _ _ _ h => h.index hki)
      refine hv'.imp fun _ h => h.imp fun m' _ _ ⟨vs, ws, r', u, t, h1, h2, hu, hk, hb, hr, hes, _, e, hap⟩ hm => ?_
      subst e
      refine ⟨vs, ws, r', u, t, h1, h2, hu, hk, hb, hr, hes, hap _ ?_, fun a h => ((s.grow hm).own.mine _ h).1⟩
      rintro c rfl hc
      obtain rfl : w = .slice (some c) := by cases hh; rfl
      have h2 : (c.array.addr, .held) ∈ owners m' Γ.flatten R.flatten :=
        owners_mem (s.grow hm).vars hs hR (by simp [load_prefix hm hl, ownRef])
      exact one_flag (s.grow hm).own.nodup hc h2
  obtain ⟨n, hN⟩ := hN
  rcases hx : Eval.eval q f E e with _ | x | x <;> rw [hx] at hN
  · exact ⟨0, trivial⟩
  · obtain ⟨x, m', h, hp⟩ := hN
    exact run_error ⟨n, h⟩ ⟨x, m', rfl, hp⟩
  · obtain ⟨_, m', h, hv, hm⟩ := hN
    obtain ⟨vs, ws, r, u, t, rfl, rfl, hu, src⟩ := hv hm
    have s' := s.grow hm
    refine run_step Closed.stable (eval_mono R e) (overSlice_mono R k v _ _) ⟨n, h⟩ ?_
    have hlen : Memory.sliceLen r = (items vs).length := by rw [src.backing.length, hitems, src.elems.get.1]
    obtain ⟨n', h'⟩ := rounds_agree (b := b.at (State.Loose m' Γ R) O m') (κ := κ) body (items vs) (Q vs) Δ
      (start src) run (fun h => keep h) _ (i := 0) rfl
      s'.at (hQ hx)
    refine ⟨n', ?_⟩
    simp only [overSlice, hu, ofOption, pure_bind, hlen]
    exact h'.weaken s'.base s'.own.loose s'.own.older s'.own.grown

end tolean.Go.Run
