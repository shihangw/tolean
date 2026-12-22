import tolean.Go.Proof.Expr

/-! A binding that the code never names changes nothing.

`Ins x d a b` says that the environment `b` is `a` with one more binding of
`x`, placed above the `d` innermost-last entries of `a`. Code that does not
mention `x`, and calls no function whose state includes `x`, gives the same
values from `a` and `b`, and the environments it gives stay related. -/

namespace tolean.Go.Proof.Unused

open tolean.Go.Syntax tolean.Go.Eval

variable (p : Eval.Program) (fuel : Nat) (x : String)

/-- The names other than `x` have the same values. -/
def Same (a b : Env) : Prop := ∀ n, n ≠ x → a.lookup n = b.lookup n

/-- No function's state includes `x`. -/
def NoState : Prop := ∀ f, x ∉ stateNames p f

theorem evalIdent_same {a b : Env} (h : Same x a b) {n : String} (hn : n ≠ x) :
    evalIdent p a n = evalIdent p b n := by
  simp [evalIdent, h n hn]

theorem evalIdents_same {a b : Env} (h : Same x a b) :
    ∀ ns : List String, x ∉ ns → evalIdents p a ns = evalIdents p b ns
  | [], _ => rfl
  | n :: ns, hx => by
    simp only [List.mem_cons, not_or] at hx
    simp only [evalIdents, evalIdent_same p x h (Ne.symm hx.1), evalIdents_same h ns hx.2]

mutual

theorem eval_same {a b : Env} (h : Same x a b) (hs : NoState p x) :
    ∀ e : Expr, x ∉ Eval.Expr.idents e → eval p fuel a e = eval p fuel b e
  | .ident _ n, hx => by
    simp only [Expr.idents, List.mem_singleton] at hx
    simp only [eval, evalIdent_same p x h (Ne.symm hx)]
  | .lit _ k _, _ => by cases k <;> simp only [eval]
  | .paren _ e, hx => by
    simp only [Expr.idents] at hx
    simp only [eval, eval_same h hs e hx]
  | .unary _ _ e, hx => by
    simp only [Expr.idents] at hx
    simp only [eval, eval_same h hs e hx]
  | .binary _ _ l r, hx => by
    simp only [Expr.idents, List.mem_append, not_or] at hx
    simp only [eval, eval_same h hs l hx.1, eval_same h hs r hx.2]
  | .index _ s i, hx => by
    simp only [Expr.idents, List.mem_append, not_or] at hx
    simp only [eval, eval_same h hs s hx.1, eval_same h hs i hx.2]
  | .selector _ o _, hx => by
    simp only [Expr.idents] at hx
    simp only [eval, eval_same h hs o hx]
  | .composite _ (some (.ident _ t)) elts, hx => by
    simp only [Expr.idents, optExprIdents, List.mem_append, not_or] at hx
    simp only [eval, evalElems_same h hs elts hx.2]
  | .composite _ (some (.sliceType sp te)) elts, hx => by
    simp only [Expr.idents, optExprIdents, List.mem_append, not_or] at hx
    simp only [eval, evalList_same h hs elts hx.2, evalElems_same h hs elts hx.2]
  | .call _ (.ident _ g) args false, hx => by
    simp only [Expr.idents, List.mem_append, List.mem_singleton, not_or] at hx
    have hg : a.lookup g = b.lookup g := h g (Ne.symm hx.1)
    simp only [eval, hg]
    split
    · rfl
    · split
      · next bi hb =>
        split
        · next a0 es =>
          simp only [exprsIdents, List.mem_append, not_or] at hx
          rw [eval_same h hs a0 hx.2.1, evalList_same h hs es hx.2.2]
        · next te sizes =>
          simp only [exprsIdents, Expr.idents, List.mem_append, not_or] at hx
          rw [evalList_same h hs sizes hx.2.2]
        · next a0 _ _ =>
          simp only [exprsIdents, List.mem_append, not_or] at hx
          rw [eval_same h hs a0 hx.2.1]
        · rfl
      · exact callFunc_same h hs g args hx.2
  | .call _ (.selector _ o m) args false, hx => by
    simp only [Expr.idents, List.mem_append, not_or] at hx
    have hpc : pkgCall p a o m args = pkgCall p b o m args := by
      cases o with
      | ident _ n =>
        simp only [Expr.idents, List.mem_singleton] at hx
        simp only [pkgCall, h n (Ne.symm hx.1)]
      | _ => rfl
    rw [eval, eval, hpc, evalList_same h hs args hx.2]
    split
    · rfl
    · rfl
    · split
      · split
        · rfl
        · exact callFunc_same h hs _ (o :: args) (by simp [exprsIdents, hx.1, hx.2])
      · rfl
  | .composite _ none _, _ => by simp [eval]
  | .composite _ (some (.lit ..)) _, _ => by simp [eval]
  | .composite _ (some (.composite ..)) _, _ => by simp [eval]
  | .composite _ (some (.keyValue ..)) _, _ => by simp [eval]
  | .composite _ (some (.paren ..)) _, _ => by simp [eval]
  | .composite _ (some (.selector ..)) _, _ => by simp [eval]
  | .composite _ (some (.index ..)) _, _ => by simp [eval]
  | .composite _ (some (.sliceExpr ..)) _, _ => by simp [eval]
  | .composite _ (some (.call ..)) _, _ => by simp [eval]
  | .composite _ (some (.star ..)) _, _ => by simp [eval]
  | .composite _ (some (.unary ..)) _, _ => by simp [eval]
  | .composite _ (some (.binary ..)) _, _ => by simp [eval]
  | .composite _ (some (.arrayType ..)) _, _ => by simp [eval]
  | .composite _ (some (.mapType ..)) _, _ => by simp [eval]
  | .composite _ (some (.structType ..)) _, _ => by simp [eval]
  | .composite _ (some (.interfaceType ..)) _, _ => by simp [eval]
  | .composite _ (some (.funcType ..)) _, _ => by simp [eval]
  | .composite _ (some (.ellipsis ..)) _, _ => by simp [eval]
  | .composite _ (some (.typeAssert ..)) _, _ => by simp [eval]
  | .composite _ (some (.funcLit ..)) _, _ => by simp [eval]
  | .keyValue .., _ => by simp [eval]
  | .sliceExpr _ s (some l) none, hx => by
    simp only [Expr.idents, optExprIdents, List.mem_append, not_or] at hx
    simp only [eval, eval_same h hs s hx.1.1, eval_same h hs l hx.1.2]
  | .sliceExpr _ s none none, hx => by
    simp only [Expr.idents, optExprIdents, List.mem_append, not_or] at hx
    simp only [eval, eval_same h hs s hx.1.1]
  | .sliceExpr _ _ _ (some _), _ => by simp [eval]
  | .call _ _ _ true, _ => by simp [eval]
  | .call _ (.lit ..) _ false, _ => by simp [eval]
  | .call _ (.composite ..) _ false, _ => by simp [eval]
  | .call _ (.keyValue ..) _ false, _ => by simp [eval]
  | .call _ (.paren ..) _ false, _ => by simp [eval]
  | .call _ (.index ..) _ false, _ => by simp [eval]
  | .call _ (.sliceExpr ..) _ false, _ => by simp [eval]
  | .call _ (.call ..) _ false, _ => by simp [eval]
  | .call _ (.star ..) _ false, _ => by simp [eval]
  | .call _ (.unary ..) _ false, _ => by simp [eval]
  | .call _ (.binary ..) _ false, _ => by simp [eval]
  | .call _ (.sliceType ..) _ false, _ => by simp [eval]
  | .call _ (.arrayType ..) _ false, _ => by simp [eval]
  | .call _ (.mapType ..) _ false, _ => by simp [eval]
  | .call _ (.structType ..) _ false, _ => by simp [eval]
  | .call _ (.interfaceType ..) _ false, _ => by simp [eval]
  | .call _ (.funcType ..) _ false, _ => by simp [eval]
  | .call _ (.ellipsis ..) _ false, _ => by simp [eval]
  | .call _ (.typeAssert ..) _ false, _ => by simp [eval]
  | .call _ (.funcLit ..) _ false, _ => by simp [eval]
  | .star .., _ => by simp [eval]
  | .sliceType .., _ => by simp [eval]
  | .arrayType .., _ => by simp [eval]
  | .mapType .., _ => by simp [eval]
  | .structType .., _ => by simp [eval]
  | .interfaceType .., _ => by simp [eval]
  | .funcType .., _ => by simp [eval]
  | .ellipsis .., _ => by simp [eval]
  | .typeAssert .., _ => by simp [eval]
  | .funcLit .., _ => by simp [eval]
termination_by e => (sizeOf e, 0)

theorem evalList_same {a b : Env} (h : Same x a b) (hs : NoState p x) :
    ∀ es : List Expr, x ∉ exprsIdents es → evalList p fuel a es = evalList p fuel b es
  | [], _ => by simp only [evalList]
  | e :: es, hx => by
    simp only [exprsIdents, List.mem_append, not_or] at hx
    simp only [evalList, eval_same h hs e hx.1, evalList_same h hs es hx.2]
termination_by es => (sizeOf es, 0)

theorem evalElems_same {a b : Env} (h : Same x a b) (hs : NoState p x) :
    ∀ es : List Expr, x ∉ exprsIdents es → evalElems p fuel a es = evalElems p fuel b es
  | [], _ => by simp only [evalElems]
  | e :: es, hx => by
    simp only [exprsIdents, List.mem_append, not_or] at hx
    rw [evalElems.eq_def, evalElems.eq_def]
    split
    · contradiction
    · next _ k v es' heq =>
      injection heq with h1 h2
      subst h1 h2
      simp only [Expr.idents, List.mem_append, not_or] at hx
      simp only [eval_same h hs v hx.1.2, evalElems_same h hs es hx.2]
    · next _ _ _ _ heq =>
      injection heq with h1 h2
      subst h1 h2
      rw [eval_same h hs _ hx.1, evalElems_same h hs _ hx.2]
termination_by es => (sizeOf es, 0)

theorem callFunc_same {a b : Env} (h : Same x a b) (hs : NoState p x) (f : String) :
    ∀ args : List Expr, x ∉ exprsIdents args → callFunc p fuel a f args = callFunc p fuel b f args
  | args, hx => by
    simp only [callFunc, evalIdents_same p x h _ (hs f), evalList_same h hs args hx]
termination_by args => (sizeOf args, 1)

end

/-! ### Environments with one more binding -/

/-- `b` is `a` with a binding of `x` above its `d` outermost entries. -/
def Ins (d : Nat) (a b : Env) : Prop :=
  ∃ pre suf w, a = pre ++ suf ∧ b = pre ++ (x, w) :: suf ∧ suf.length = d

theorem lookup_ins {d : Nat} {a b : Env} (h : Ins x d a b) : Same x a b := by
  obtain ⟨pre, suf, w, rfl, rfl, -⟩ := h
  intro n hn
  induction pre with
  | nil =>
    have : (n == x) = false := by simpa using hn
    simp [List.lookup, this]
  | cons q pre ih =>
    obtain ⟨m, v⟩ := q
    simp only [List.cons_append, List.lookup]
    split <;> simp_all

theorem Ins.cons {d : Nat} {a b : Env} (h : Ins x d a b) (q : String × Val) :
    Ins x d (q :: a) (q :: b) := by
  obtain ⟨pre, suf, w, rfl, rfl, hl⟩ := h
  exact ⟨q :: pre, suf, w, rfl, rfl, hl⟩

theorem Ins.length {d : Nat} {a b : Env} (h : Ins x d a b) : b.length = a.length + 1 ∧ d ≤ a.length := by
  obtain ⟨pre, suf, w, rfl, rfl, rfl⟩ := h
  simp; omega

theorem Ins.set {d : Nat} {a b : Env} (h : Ins x d a b) {n : String} (hn : n ≠ x) (v : Val) :
    Ins x d (a.set n v) (b.set n v) := by
  obtain ⟨pre, suf, w, rfl, rfl, hl⟩ := h
  induction pre with
  | nil =>
    refine ⟨[], suf.set n v, w, rfl, ?_, ?_⟩
    · have : (x == n) = false := by simpa using Ne.symm hn
      simp [Env.set, this]
    · subst hl
      clear hn
      induction suf with
      | nil => rfl
      | cons q suf ih =>
        obtain ⟨m, u⟩ := q
        simp only [Env.set]
        split <;> simp [ih]
  | cons q pre ih =>
    obtain ⟨m, u⟩ := q
    simp only [List.cons_append, Env.set]
    split
    · exact ⟨(m, v) :: pre, suf, w, rfl, rfl, hl⟩
    · obtain ⟨pre', suf', w', h1, h2, h3⟩ := ih
      exact ⟨(m, u) :: pre', suf', w', by simp [h1], by simp [h2], h3⟩

theorem Ins.pushAll {d : Nat} : ∀ (bs : List (String × Val)) {a b : Env}, Ins x d a b →
    Ins x d (Eval.pushAll bs a) (Eval.pushAll bs b)
  | [], _, _, h => h
  | q :: bs, _, _, h => Ins.pushAll bs (h.cons x q)

theorem Ins.setAll {d : Nat} : ∀ (bs : List (String × Val)) {a b : Env}, Ins x d a b →
    (∀ q ∈ bs, q.1 ≠ x) →
    (Eval.setAll a bs = none ∧ Eval.setAll b bs = none) ∨
      ∃ a' b', Eval.setAll a bs = some a' ∧ Eval.setAll b bs = some b' ∧ Ins x d a' b'
  | [], a, b, h, _ => .inr ⟨a, b, rfl, rfl, h⟩
  | (n, v) :: bs, a, b, h, hb => by
    have hn : n ≠ x := hb (n, v) (by simp)
    simp only [Eval.setAll, lookup_ins x h n hn]
    cases b.lookup n with
    | none => exact .inl ⟨rfl, rfl⟩
    | some _ =>
      exact Ins.setAll bs (h.set x hn v) fun q hq => hb q (List.mem_cons_of_mem _ hq)

theorem Ins.leave {d : Nat} {a b a' b' : Env} (h : Ins x d a b) (h' : Ins x d a' b') :
    Ins x d (a'.drop (a'.length - a.length)) (b'.drop (b'.length - b.length)) := by
  obtain ⟨hb, hd⟩ := h.length
  obtain ⟨pre, suf, w, rfl, rfl, rfl⟩ := h'
  rw [hb]
  simp only [List.length_append, List.length_cons]
  have hk : pre.length + suf.length - a.length ≤ pre.length := by omega
  have e1 : pre.length + (suf.length + 1) - (a.length + 1) = pre.length + suf.length - a.length := by omega
  rw [e1, List.drop_append_of_le_length hk, List.drop_append_of_le_length hk]
  exact ⟨_, suf, w, rfl, rfl, rfl⟩

/-- The outcomes from `a` and `b` match. -/
def ORel (d : Nat) : Option Outcome → Option Outcome → Prop
  | none, none => True
  | some (.ret v), some (.ret w) => v = w
  | some (.panic v), some (.panic w) => v = w
  | some (.normal a), some (.normal b) => Ins x d a b
  | some (.brk a), some (.brk b) => Ins x d a b
  | some (.cont a), some (.cont b) => Ins x d a b
  | _, _ => False

theorem assignValues_same {a b : Env} (h : Same x a b) (hs : NoState p x) (n : Nat) (es : List Expr)
    (hx : x ∉ exprsIdents es) : assignValues p fuel a n es = assignValues p fuel b n es := by
  rw [assignValues.eq_def, assignValues.eq_def]
  split
  · next e => simp only [exprsIdents, List.append_nil] at hx; rw [eval_same p fuel x h hs e hx]
  · rw [evalList_same p fuel x h hs es hx]

theorem lhsNames_mem : ∀ {ls : List Expr} {names : List String}, lhsNames ls = some names →
    ∀ n ∈ names, n ∈ exprsIdents ls
  | [], names, h, n, hn => by simp [lhsNames] at h; subst h; simp at hn
  | .ident _ y :: rest, names, h, n, hn => by
    simp only [lhsNames, bind, Option.bind] at h
    cases hr : lhsNames rest with
    | none => simp [hr] at h
    | some ns =>
      simp only [hr, pure, Option.some.injEq] at h
      subst h
      simp only [List.mem_cons] at hn
      simp only [exprsIdents, Expr.idents, List.mem_append, List.mem_singleton]
      rcases hn with rfl | hn
      · exact .inl rfl
      · exact .inr (lhsNames_mem hr n hn)
  | .lit .. :: _, _, h, _, _ | .composite .. :: _, _, h, _, _ | .keyValue .. :: _, _, h, _, _
  | .paren .. :: _, _, h, _, _ | .selector .. :: _, _, h, _, _ | .index .. :: _, _, h, _, _
  | .sliceExpr .. :: _, _, h, _, _ | .call .. :: _, _, h, _, _ | .star .. :: _, _, h, _, _
  | .unary .. :: _, _, h, _, _ | .binary .. :: _, _, h, _, _ | .sliceType .. :: _, _, h, _, _
  | .arrayType .. :: _, _, h, _, _ | .mapType .. :: _, _, h, _, _ | .structType .. :: _, _, h, _, _
  | .interfaceType .. :: _, _, h, _, _ | .funcType .. :: _, _, h, _, _ | .ellipsis .. :: _, _, h, _, _
  | .typeAssert .. :: _, _, h, _, _ | .funcLit .. :: _, _, h, _, _ => by simp [lhsNames] at h

theorem ORel.bind {d : Nat} {o o' : Option Outcome} (h : ORel x d o o')
    {k k' : Outcome → Option Outcome}
    (hk : ∀ u u', ORel x d (some u) (some u') → ORel x d (k u) (k' u')) :
    ORel x d (o >>= k) (o' >>= k') := by
  cases o with
  | none => cases o' <;> simp_all [ORel]
  | some u => cases o' with
    | none => cases u <;> simp_all [ORel]
    | some u' => exact hk u u' h

theorem withValue_rel {d : Nat} (r : Core.Res Val Val) {k k' : Val → Option Outcome}
    (hk : ∀ v, ORel x d (k v) (k' v)) : ORel x d (withValue r k) (withValue r k') := by
  unfold withValue
  split
  · trivial
  · rfl
  · exact hk _

theorem withValues_rel {d : Nat} (r : Core.Res Val (List Val)) {k k' : List Val → Option Outcome}
    (hk : ∀ v, ORel x d (k v) (k' v)) : ORel x d (withValues r k) (withValues r k') := by
  unfold withValues
  split
  · trivial
  · rfl
  · exact hk _

theorem ORel.refl_none {d : Nat} : ORel x d none none := trivial

/-- Leaving a scope: the outcomes, with what the scope declared dropped. -/
def leaveOut (a : Env) : Outcome → Option Outcome
  | .ret v => some (.ret v)
  | .panic y => some (.panic y)
  | .normal e => some (.normal (e.drop (e.length - a.length)))
  | .brk e => some (.brk (e.drop (e.length - a.length)))
  | .cont e => some (.cont (e.drop (e.length - a.length)))

theorem leave_rel {d : Nat} {a b : Env} (h : Ins x d a b) (u u' : Outcome)
    (hu : ORel x d (some u) (some u')) : ORel x d (leaveOut a u) (leaveOut b u') := by
  cases u <;> cases u' <;> simp only [ORel, leaveOut] at hu ⊢ <;> first | exact hu | exact Ins.leave x h hu

def leaveSwitch (a : Env) : Outcome → Option Outcome
  | .ret v => some (.ret v)
  | .panic y => some (.panic y)
  | .normal e => some (.normal (e.drop (e.length - a.length)))
  | .brk e => some (.normal (e.drop (e.length - a.length)))
  | .cont e => some (.cont (e.drop (e.length - a.length)))

theorem leave_switch_rel {d : Nat} {a b : Env} (h : Ins x d a b) (u u' : Outcome)
    (hu : ORel x d (some u) (some u')) : ORel x d (leaveSwitch a u) (leaveSwitch b u') := by
  cases u <;> cases u' <;> simp only [ORel, leaveSwitch] at hu ⊢ <;> first | exact hu | exact Ins.leave x h hu

theorem stmt_sizeOf_pos (s : Stmt) : 0 < sizeOf s := by
  cases s <;> simp <;> omega

theorem matchAny_same {a b : Env} (h : Same x a b) (hs : NoState p x) (v : Val) :
    ∀ es : List Expr, x ∉ exprsIdents es → matchAny p fuel a v es = matchAny p fuel b v es
  | [], _ => by simp [matchAny]
  | e :: es, hx => by
    simp only [exprsIdents, List.mem_append, not_or] at hx
    rw [matchAny.eq_def, matchAny.eq_def]
    simp only [eval_same p fuel x h hs e hx.1, matchAny_same h hs v es hx.2]

/-- The outcomes of a loop from a and b match. -/
def LRel (d : Nat) : Option (Core.Loop.Outcome Env (Except Val Val)) →
    Option (Core.Loop.Outcome Env (Except Val Val)) → Prop
  | none, none => True
  | some (.ret v), some (.ret w) => v = w
  | some (.normal a), some (.normal b) => Ins x d a b
  | some (.brk a), some (.brk b) => Ins x d a b
  | some (.cont a), some (.cont b) => Ins x d a b
  | _, _ => False

theorem execLoop_ins {d : Nat} {α : Type} (bA bB : Env → Option Outcome)
    (bindA bindB : α → Env → Option Env)
    (hbind : ∀ v a b, Ins x d a b → (bindA v a = none ∧ bindB v b = none) ∨
      ∃ a' b', bindA v a = some a' ∧ bindB v b = some b' ∧ Ins x d a' b')
    (hbody : ∀ a b, Ins x d a b → ORel x d (bA a) (bB b)) :
    ∀ (items : List α) (a b : Env), Ins x d a b →
      LRel x d
        (Core.Loop.execLoop (fun i => (bA i).map Outcome.toLoop) bindA
          (fun o i => some (i.drop (i.length - o.length))) a items)
        (Core.Loop.execLoop (fun i => (bB i).map Outcome.toLoop) bindB
          (fun o i => some (i.drop (i.length - o.length))) b items)
  | [], a, b, h => by simpa [Core.Loop.execLoop, LRel] using h
  | v :: vs, a, b, h => by
    simp only [Core.Loop.execLoop]
    rcases hbind v a b h with ⟨h1, h2⟩ | ⟨a', b', h1, h2, h3⟩
    · simp [h1, h2, LRel]
    · have hb := hbody a' b' h3
      cases ha : bA a' <;> cases hb' : bB b' <;> rw [ha, hb'] at hb <;> simp only [ORel] at hb
      · simp [h1, h2, ha, hb', LRel]
      · next u u' =>
        cases u <;> cases u' <;> simp only at hb
        all_goals simp only [h1, h2, ha, hb', bind, Option.bind, Option.map, Outcome.toLoop, pure]
        all_goals first
          | (subst hb; simp [LRel])
          | exact execLoop_ins bA bB bindA bindB hbind hbody vs _ _ (Ins.leave x h hb)
          | (simp only [LRel]; exact Ins.leave x h hb)

theorem LRel.finish {d : Nat} {o o' : Option (Core.Loop.Outcome Env (Except Val Val))}
    (h : LRel x d o o') :
    ORel x d
      (o >>= fun out => match out with
        | .normal inner => some (.normal inner)
        | .ret (.ok value) => some (.ret value)
        | .ret (.error value) => some (.panic value)
        | _ => none)
      (o' >>= fun out => match out with
        | .normal inner => some (.normal inner)
        | .ret (.ok value) => some (.ret value)
        | .ret (.error value) => some (.panic value)
        | _ => none) := by
  rcases o with _ | ⟨u⟩ <;> rcases o' with _ | ⟨u'⟩ <;> simp only [LRel] at h
  · trivial
  all_goals try contradiction
  all_goals (cases u <;> cases u' <;> simp only at h)
  all_goals first
    | contradiction
    | (simp only [bind, Option.bind, ORel]; exact h)
    | (subst h; rename_i r; cases r <;> simp [ORel])
    | (simp [ORel])

/-- `exec` of `st :: rest` from related scopes, from the statement and the
rest. -/
theorem exec_cons_ins {d : Nat} {a b : Env} (st : Stmt) (rest : List Stmt)
    (h1 : ORel x d (execStmt p fuel a st) (execStmt p fuel b st))
    (h2 : ∀ {d' : Nat} {a' b' : Env}, Ins x d' a' b' →
      ORel x d' (exec p fuel a' rest) (exec p fuel b' rest)) :
    ORel x d (exec p fuel a (st :: rest)) (exec p fuel b (st :: rest)) := by
  rw [exec.eq_def, exec.eq_def]
  simp only
  refine ORel.bind x h1 fun u u' hu => ?_
  cases u <;> cases u' <;> simp only [ORel] at hu ⊢
  all_goals first
    | exact hu
    | exact h2 hu

mutual

theorem execStmt_ins {d : Nat} {a b : Env} (h : Ins x d a b) (hs : NoState p x) :
    ∀ s : Stmt, x ∉ Stmt.idents s → ORel x d (execStmt p fuel a s) (execStmt p fuel b s)
  | s, hx => by
    have hS := lookup_ins x h
    generalize hs0 : s = s0 at hx ⊢
    rw [execStmt.eq_def, execStmt.eq_def]
    split
    · next e =>
      simp only [Stmt.idents, exprsIdents, List.append_nil] at hx
      rw [eval_same p fuel x hS hs e hx]
      exact withValue_rel x _ fun v => rfl
    · next e₁ e₂ es =>
      simp only [Stmt.idents] at hx
      rw [evalList_same p fuel x hS hs _ hx]
      exact withValues_rel x _ fun v => rfl
    · next op l₁ l₂ ls rhs =>
      simp only [Stmt.idents, List.mem_append, not_or] at hx
      cases hn : lhsNames (l₁ :: l₂ :: ls) with
      | none => simp [ORel]
      | some names =>
      have hnames : ∀ n ∈ names, n ≠ x := fun n hm heq => hx.1 (heq ▸ lhsNames_mem hn n hm)
      cases hk : AssignKind.ofString? op with
      | none => simp [ORel]
      | some kind =>
      simp only [bind, Option.bind]
      rw [assignValues_same p fuel x hS hs _ _ hx.2]
      refine withValues_rel x _ fun vs => ?_
      have hany : (names.any fun n => n != "_" && (List.lookup n a).isSome) =
          (names.any fun n => n != "_" && (List.lookup n b).isSome) := by
        rw [List.any_eq, List.any_eq]
        congr 1
        exact propext ⟨fun ⟨n, hn, h1⟩ => ⟨n, hn, by rw [← hS n (hnames n hn)]; exact h1⟩,
          fun ⟨n, hn, h1⟩ => ⟨n, hn, by rw [hS n (hnames n hn)]; exact h1⟩⟩
      have hb : ∀ q ∈ bindings names vs, q.1 ≠ x := by
        intro q hq
        exact hnames _ (List.of_mem_zip (List.mem_filter.mp hq).1).1
      split
      · rw [hany]
        by_cases hc : (names.any fun n => n != "_" && (List.lookup n b).isSome) = true
        · simp only [hc, if_true]; trivial
        · simp only [hc, Bool.false_eq_true, if_false]; exact Ins.pushAll x _ h
      · rcases Ins.setAll x (bindings names vs) h hb with ⟨h1, h2⟩ | ⟨a', b', h1, h2, h3⟩
        · simp [h1, h2, ORel]
        · simp [h1, h2, ORel, h3]
      · trivial
    · next op sp y e =>
      simp only [Stmt.idents, exprsIdents, Expr.idents, List.append_nil, List.cons_append,
        List.nil_append, List.mem_cons, not_or] at hx
      have hy : y ≠ x := Ne.symm hx.1
      rw [eval_same p fuel x hS hs e hx.2]
      split
      · exact withValue_rel x _ fun v => Ins.cons x h _
      · refine withValue_rel x _ fun v => ?_
        simp only [bind, Option.bind, hS y hy]
        cases b.lookup y with
        | none => trivial
        | some _ => exact Ins.set x h hy v
      · rw [hS y hy]
        cases b.lookup y with
        | none => trivial
        | some old => exact withValue_rel x _ fun w => Ins.set x h hy w
      · trivial
    · next sp sp' y fld e =>
      simp only [Stmt.idents, exprsIdents, Expr.idents, List.append_nil, List.cons_append,
        List.nil_append, List.mem_cons, not_or] at hx
      have hy : y ≠ x := Ne.symm hx.1
      rw [eval_same p fuel x hS hs e hx.2]
      refine withValue_rel x _ fun v => ?_
      simp only [bind, Option.bind, hS y hy]
      cases b.lookup y with
      | none => trivial
      | some old =>
        cases hf : setField old fld v <;> simp [hf, ORel, Ins.set x h hy]
    · next _ _ _ y i e =>
      have hy : y ≠ x := fun he => hx (by simp [Stmt.idents, exprsIdents, Expr.idents, he])
      have hie : x ∉ exprsIdents [e, i] := fun hm => hx (by
        simp only [exprsIdents, List.append_nil, List.mem_append] at hm
        rcases hm with hm | hm <;> simp [Stmt.idents, exprsIdents, Expr.idents, hm])
      rw [hS y hy]
      cases b.lookup y with
      | none => trivial
      | some old =>
        dsimp only
        by_cases hf : indexFirst p i e = true <;> simp only [hf, ↓reduceIte]
        · have hie' : x ∉ exprsIdents [i, e] := by
            simpa [exprsIdents, List.mem_append, or_comm] using hie
          rw [evalList_same p fuel x hS hs _ hie']
          exact withValue_rel x _ fun w => Ins.set x h hy w
        · rw [evalList_same p fuel x hS hs _ hie]
          exact withValue_rel x _ fun w => Ins.set x h hy w
    · next op sp y =>
      simp only [Stmt.idents, Expr.idents, List.mem_singleton] at hx
      have hy : y ≠ x := Ne.symm hx
      simp only [bind, Option.bind, hS y hy]
      cases incDecOp? op with
      | none => trivial
      | some o =>
        cases b.lookup y with
        | none => trivial
        | some old =>
          cases hb : binary o old (.int 1) <;> simp [hb, ORel, Ins.set x h hy]
    · next sp sp' sp'' y type values =>
      split
      · next e =>
        have he : x ∉ Expr.idents e := fun hm => hx (by simp [Stmt.idents, specsIdents, exprsIdents, hm])
        rw [eval_same p fuel x hS hs e he]
        exact withValue_rel x _ fun v => Ins.cons x h _
      · simp only [bind, Option.bind]
        cases zeroOf p type with
        | none => trivial
        | some z => exact Ins.cons x h _
      · trivial
    · next sp st c t els =>
      simp only [Stmt.idents, optStmtIdents, List.mem_append, not_or] at hx
      refine ORel.bind x (execStmt_ins h hs st hx.1.1.1) fun u u' hu => ?_
      cases u <;> cases u' <;> simp only [ORel] at hu ⊢
      all_goals first
        | exact hu
        | exact Ins.leave x h hu
        | skip
      next e1 e1' =>
      refine ORel.bind x (execStmt_ins hu hs (.ifStmt sp none c t els)
        (by simp only [Stmt.idents, optStmtIdents, List.mem_append, not_or, List.nil_append]
            exact ⟨⟨hx.1.1.2, hx.1.2⟩, hx.2⟩)) fun v v' hv => leave_rel x h v v' hv
    · next c t els =>
      simp only [Stmt.idents, optStmtIdents, List.mem_append, not_or, List.nil_append] at hx
      rw [eval_same p fuel x hS hs c hx.1.1]
      refine withValue_rel x _ fun v => ?_
      split
      · next bv =>
        split
        · exact ORel.bind x (execStmt_ins h hs t hx.1.2) fun u u' hu => leave_rel x h u u' hu
        · split
          · next fs =>
            simp only [optStmtIdents] at hx
            exact ORel.bind x (execStmt_ins h hs fs hx.2) fun u u' hu => leave_rel x h u u' hu
          · exact leave_rel x h _ _ (show ORel x d (some (.normal a)) (some (.normal b)) from h)
      · trivial
    · next sp st tag bsp cs =>
      simp only [Stmt.idents, optStmtIdents, List.mem_append, not_or] at hx
      refine ORel.bind x (execStmt_ins h hs st hx.1.1) fun u u' hu => ?_
      cases u <;> cases u' <;> simp only [ORel] at hu ⊢
      all_goals first
        | exact hu
        | exact Ins.leave x h hu
        | skip
      refine ORel.bind x (execStmt_ins hu hs (.switchStmt sp none tag bsp cs)
        (by simp only [Stmt.idents, optStmtIdents, List.mem_append, not_or, List.nil_append]
            exact ⟨hx.1.2, hx.2⟩)) fun v v' hv => leave_rel x h v v' hv
    · next _ tag _ cs =>
      simp only [Stmt.idents, optStmtIdents, List.mem_append, not_or, List.nil_append] at hx
      rcases tag with _ | e <;> simp only [optExprIdents] at hx <;> simp only
      rotate_left
      rw [eval_same p fuel x hS hs e hx.1]
      all_goals exact withValue_rel x _ fun v =>
        ORel.bind x (execClauses_ins h hs v cs none hx.2 nofun) fun u u' hu =>
          leave_switch_rel x h u u' hu
    · next body =>
      simp only [Stmt.idents] at hx
      exact ORel.bind x (exec_ins h hs body hx) fun u u' hu => leave_rel x h u u' hu
    · exact h
    · exact h
    · next _ _ _ _ start _ _ _ stop post _ body =>
      have hst : x ∉ Expr.idents start := fun hm => hx (by simp [Stmt.idents, optStmtIdents, exprsIdents, hm])
      have hsp : x ∉ Expr.idents stop := fun hm => hx (by simp [Stmt.idents, optExprIdents, Expr.idents, hm])
      have hb : x ∉ stmtsIdents body := fun hm => hx (by simp [Stmt.idents, hm])
      cases countedHead _ _ _ with
      | none => trivial
      | some q =>
        obtain ⟨index, _, _, reads⟩ := q
        simp only [bind, Option.bind]
        split
        · trivial
        rw [eval_same p fuel x hS hs start hst, eval_same p fuel x hS hs stop hsp]
        refine withValue_rel x _ fun lo => withValue_rel x _ fun hi => ?_
        split
        · split
          · exact LRel.finish x (execLoop_ins x _ _ (fun value outer => some ((index, value) :: outer))
              (fun value outer => some ((index, value) :: outer))
              (fun v _ _ h' => .inr ⟨_, _, rfl, rfl, Ins.cons x h' (index, v)⟩)
              (fun _ _ h' => exec_ins h' hs body hb) _ a b h)
          · trivial
        · trivial
    · next sp span isp index stop bsp body =>
      have hi : index ≠ x := fun e => hx (by simp [Stmt.idents, optExprIdents, Expr.idents, e])
      have hie : x ∉ Expr.idents (.ident isp index) := by simpa [Expr.idents] using Ne.symm hi
      have hsp : x ∉ Expr.idents stop := fun hm => hx (by simp [Stmt.idents, optExprIdents, Expr.idents, hm])
      have hb : x ∉ stmtsIdents body := fun hm => hx (by simp [Stmt.idents, optStmtIdents, hm])
      simp only [bind, Option.bind]
      cases whileForm sp none (some (Expr.binary span "<" (Expr.ident isp index) stop)) none bsp body
      · trivial
      cases boundReads stop
      · trivial
      simp only
      split
      · trivial
      split
      · trivial
      rw [eval_same p fuel x hS hs _ hie, eval_same p fuel x hS hs stop hsp]
      refine withValue_rel x _ fun lo => withValue_rel x _ fun hi' => ?_
      split
      · split
        · exact LRel.finish x (execLoop_ins x _ _
            (fun value outer => (outer.lookup index).map fun _ =>
              (whileIndex index, value) :: outer.set index value)
            (fun value outer => (outer.lookup index).map fun _ =>
              (whileIndex index, value) :: outer.set index value)
            (fun v a' b' h' => by
              simp only
              rw [lookup_ins x h' index hi]
              cases b'.lookup index with
              | none => exact .inl ⟨rfl, rfl⟩
              | some _ => exact .inr ⟨_, _, rfl, rfl, Ins.cons x (Ins.set x h' hi v) _⟩)
            (fun _ _ h' => exec_ins h' hs body hb) _ a b h)
        · trivial
      · trivial
    · next _ _ _ xv se bsp body =>
      have hse : x ∉ Expr.idents se := fun hm => hx (by simp [Stmt.idents, hm])
      have hb : x ∉ stmtsIdents body := fun hm => hx (by simp [Stmt.idents, hm])
      simp only [bind, Option.bind]
      split
      · trivial
      rw [eval_same p fuel x hS hs _ hse]
      refine withValue_rel x _ fun v => ?_
      split
      · exact LRel.finish x (execLoop_ins x _ _
          (fun value outer => some ((xv, value) :: outer))
          (fun value outer => some ((xv, value) :: outer))
          (fun v _ _ h' => .inr ⟨_, _, rfl, rfl, Ins.cons x h' (xv, v)⟩)
          (fun _ _ h' => exec_ins h' hs body hb) _ a b h)
      · trivial
    · next rsp isp iv xsp xv ssp sv bsp b0 body _ =>
      have hse : x ∉ Expr.idents (.ident ssp sv) := fun hm => hx (by
        simp only [Expr.idents, List.mem_singleton] at hm; simp [Stmt.idents, Expr.idents, hm])
      have ha : x ∉ Stmt.idents
          (.assign bsp ":=" [.ident xsp xv] [.index rsp (.ident ssp sv) (.ident isp iv)]) :=
        fun hm => hx (by
          simp only [Stmt.idents, exprsIdents, Expr.idents, List.mem_append,
            List.mem_cons, List.append_nil, List.not_mem_nil, or_false] at hm
          rcases hm with h | h | h <;> simp [Stmt.idents, optExprIdents, Expr.idents, h])
      have hb : x ∉ stmtsIdents (b0 :: body) := fun hm => hx (by simp [Stmt.idents, hm])
      simp only [pairRunner_eq]
      simp only [bind, Option.bind]
      split
      · trivial
      rw [eval_same p fuel x hS hs _ hse]
      refine withValue_rel x _ fun v => ?_
      split
      · exact LRel.finish x (execLoop_ins x _ _
          (fun value outer => some ((iv, value) :: outer))
          (fun value outer => some ((iv, value) :: outer))
          (fun v _ _ h' => .inr ⟨_, _, rfl, rfl, Ins.cons x h' (iv, v)⟩)
          (fun _ _ h' => exec_cons_ins (x := x) (p := p) (fuel := fuel) _ _ (execStmt_ins h' hs _ ha)
            fun h'' => exec_ins h'' hs _ hb) _ a b h)
      · trivial
    · next _ _ _ xv ssp sv bsp body =>
      have hse : x ∉ Expr.idents (.ident ssp sv) := fun hm => hx (by
        simp only [Expr.idents, List.mem_singleton] at hm; simp [Stmt.idents, Expr.idents, hm])
      have hb : x ∉ stmtsIdents body := fun hm => hx (by simp [Stmt.idents, hm])
      simp only [bind, Option.bind]
      split
      · trivial
      rw [eval_same p fuel x hS hs _ hse]
      refine withValue_rel x _ fun v => ?_
      split
      · exact LRel.finish x (execLoop_ins x _ _
          (fun value outer => some ((xv, value) :: outer))
          (fun value outer => some ((xv, value) :: outer))
          (fun v _ _ h' => .inr ⟨_, _, rfl, rfl, Ins.cons x h' (xv, v)⟩)
          (fun _ _ h' => exec_ins h' hs body hb) _ a b h)
      · trivial
    · trivial
termination_by s => (sizeOf s, 0)
decreasing_by
  all_goals first
    | decreasing_tactic
    | (apply Prod.Lex.left; subst hs0; simp; first | omega | exact stmt_sizeOf_pos _)
    | (apply Prod.Lex.left; subst hs0
       simp only [Stmt.assign.sizeOf_spec, Stmt.range.sizeOf_spec, Stmt.block.sizeOf_spec,
         Expr.ident.sizeOf_spec, Expr.index.sizeOf_spec, List.cons.sizeOf_spec,
         List.nil.sizeOf_spec, Option.some.sizeOf_spec]
       have := stmt_sizeOf_pos ‹Stmt›
       omega)
    | (apply Prod.Lex.right; omega)

theorem execClauses_ins {d : Nat} {a b : Env} (h : Ins x d a b) (hs : NoState p x) (v : Val) :
    ∀ (cs : List CaseClause) (dflt : Option (List Stmt)), x ∉ clausesIdents cs →
      (∀ bd, dflt = some bd → x ∉ stmtsIdents bd) →
      ORel x d (execClauses p fuel a v cs dflt) (execClauses p fuel b v cs dflt)
  | [], none, _, _ => by simpa [execClauses, ORel] using h
  | [], some bd, _, hd => by
    rw [execClauses.eq_def, execClauses.eq_def]
    exact exec_ins h hs bd (hd bd rfl)
  | .mk _ none body :: rest, _, hc, _ => by
    simp only [clausesIdents, List.nil_append, List.mem_append, not_or] at hc
    rw [execClauses.eq_def, execClauses.eq_def]
    exact execClauses_ins h hs v rest (some body) hc.2 fun bd e => by cases e; exact hc.1
  | .mk _ (some es) body :: rest, dflt, hc, hd => by
    simp only [clausesIdents, List.mem_append, not_or] at hc
    rw [execClauses.eq_def, execClauses.eq_def]
    simp only
    rw [matchAny_same p fuel x (lookup_ins x h) hs v es hc.1.1]
    split
    · trivial
    · rfl
    · exact exec_ins h hs body hc.1.2
    · exact execClauses_ins h hs v rest dflt hc.2 hd
termination_by cs dflt => (sizeOf cs + sizeOf dflt, 0)

theorem exec_ins {d : Nat} {a b : Env} (h : Ins x d a b) (hs : NoState p x) :
    ∀ ss : List Stmt, x ∉ stmtsIdents ss → ORel x d (exec p fuel a ss) (exec p fuel b ss)
  | [], _ => by simpa [exec, ORel] using h
  | st :: rest, hx => by
    simp only [stmtsIdents, List.mem_append, not_or] at hx
    rw [exec.eq_def, exec.eq_def]
    simp only
    refine ORel.bind x (execStmt_ins h hs st hx.1) fun u u' hu => ?_
    cases u <;> cases u' <;> simp only [ORel] at hu ⊢
    all_goals first
      | exact hu
      | exact exec_ins hu hs rest hx.2
termination_by ss => (sizeOf ss, 0)

end

/-! ### Where the bindings of a scope end up

A statement keeps the names of the environment it starts from, in their
places, below what it adds. -/

/-- `e` has the names of `ρ`, in their places, below new bindings. -/
def Shape (ρ e : Env) : Prop :=
  ρ.length ≤ e.length ∧ (e.map Prod.fst).drop (e.length - ρ.length) = ρ.map Prod.fst

def OShape (ρ : Env) : Option Outcome → Prop
  | some (.normal e) => Shape ρ e
  | some (.brk e) => Shape ρ e
  | some (.cont e) => Shape ρ e
  | _ => True

theorem Shape.refl (ρ : Env) : Shape ρ ρ := by simp [Shape]

theorem Shape.cons {ρ e : Env} (h : Shape ρ e) (q : String × Val) : Shape ρ (q :: e) := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨by simp; omega, ?_⟩
  have : (q :: e).length - ρ.length = (e.length - ρ.length) + 1 := by simp; omega
  rw [this, List.map_cons, List.drop_succ_cons, h2]

theorem set_fst : ∀ (e : Env) (n : String) (v : Val),
    (e.set n v).map Prod.fst = e.map Prod.fst ∧ (e.set n v).length = e.length
  | [], _, _ => by simp [Env.set]
  | (m, u) :: e, n, v => by
    simp only [Env.set]
    split
    · simp
    · have := set_fst e n v; simp [this.1, this.2]

theorem Shape.set {ρ e : Env} (h : Shape ρ e) (n : String) (v : Val) : Shape ρ (e.set n v) := by
  obtain ⟨h1, h2⟩ := set_fst e n v
  unfold Shape; rw [h1, h2]; exact h

theorem Shape.pushAll : ∀ (bs : List (String × Val)) {ρ e : Env}, Shape ρ e →
    Shape ρ (Eval.pushAll bs e)
  | [], _, _, h => h
  | q :: bs, _, _, h => Shape.pushAll bs (h.cons q)

theorem Shape.setAll : ∀ (bs : List (String × Val)) {ρ e e' : Env}, Shape ρ e →
    Eval.setAll e bs = some e' → Shape ρ e'
  | [], _, _, _, h, he => by simp [Eval.setAll] at he; exact he ▸ h
  | (n, v) :: bs, _, e, _, h, he => by
    simp only [Eval.setAll, bind, Option.bind] at he
    cases hl : e.lookup n with
    | none => simp [hl] at he
    | some _ => simp only [hl] at he; exact Shape.setAll bs (h.set n v) he

theorem Shape.trans {ρ e e' : Env} (h : Shape ρ e) (h' : Shape e e') : Shape ρ e' := by
  obtain ⟨h1, h2⟩ := h
  obtain ⟨h1', h2'⟩ := h'
  refine ⟨by omega, ?_⟩
  have : e'.length - ρ.length = (e'.length - e.length) + (e.length - ρ.length) := by omega
  rw [this, ← List.drop_drop, h2', h2]

theorem Shape.leave {ρ e : Env} (h : Shape ρ e) : Shape ρ (e.drop (e.length - ρ.length)) := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨by simp; omega, ?_⟩
  have : (e.drop (e.length - ρ.length)).length - ρ.length = 0 := by simp; omega
  rw [this, List.drop_zero, List.map_drop, h2]

theorem Shape.leave_eq {ρ e : Env} (h : Shape ρ e) :
    (e.drop (e.length - ρ.length)).map Prod.fst = ρ.map Prod.fst ∧
      (e.drop (e.length - ρ.length)).length = ρ.length := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨by rw [List.map_drop, h2], by simp; omega⟩

theorem withValue_shape {ρ : Env} (r : Core.Res Val Val) {k : Val → Option Outcome}
    (hk : ∀ v, OShape ρ (k v)) : OShape ρ (withValue r k) := by
  unfold withValue; split <;> first | trivial | exact hk _

theorem withValues_shape {ρ : Env} (r : Core.Res Val (List Val)) {k : List Val → Option Outcome}
    (hk : ∀ v, OShape ρ (k v)) : OShape ρ (withValues r k) := by
  unfold withValues; split <;> first | trivial | exact hk _

theorem bind_shape {ρ : Env} {o : Option Outcome} {k : Outcome → Option Outcome}
    (hk : ∀ u, o = some u → OShape ρ (k u)) : OShape ρ (o >>= k) := by
  cases o with
  | none => trivial
  | some u => exact hk u rfl

theorem leave_shape {ρ ρ' : Env} (hρ : Shape ρ ρ') (u : Outcome) (hu : OShape ρ' (some u)) :
    OShape ρ (leaveOut ρ u) := by
  cases u <;> simp only [leaveOut, OShape] at hu ⊢ <;> exact (hρ.trans hu).leave

theorem leave_switch_shape {ρ : Env} (u : Outcome) (hu : OShape ρ (some u)) :
    OShape ρ (leaveSwitch ρ u) := by
  cases u <;> simp only [leaveSwitch, OShape] at hu ⊢ <;> exact hu.leave

def LShape (ρ : Env) : Option (Core.Loop.Outcome Env (Except Val Val)) → Prop
  | some (.normal e) => Shape ρ e
  | _ => True

theorem execLoop_shape {α : Type} (bA : Env → Option Outcome) (bindA : α → Env → Option Env)
    (hbind : ∀ v e e', bindA v e = some e' → Shape e e')
    (hbody : ∀ e, OShape e (bA e)) :
    ∀ (items : List α) (ρ e : Env), Shape ρ e →
      LShape ρ (Core.Loop.execLoop (fun i => (bA i).map Outcome.toLoop) bindA
          (fun o i => some (i.drop (i.length - o.length))) e items)
  | [], ρ, e, h => by simpa [Core.Loop.execLoop, LShape] using h
  | v :: vs, ρ, e, h => by
    simp only [Core.Loop.execLoop]
    cases hb : bindA v e with
    | none => simp [LShape]
    | some e' =>
      have he' := hbind v e e' hb
      have hbo := hbody e'
      cases ho : bA e' with
      | none => simp [ho, LShape]
      | some u =>
        rw [ho] at hbo
        cases u <;> simp only [OShape] at hbo <;>
          simp only [ho, bind, Option.bind, Option.map, Outcome.toLoop, pure, LShape]
        · exact execLoop_shape bA bindA hbind hbody vs ρ _ (h.trans (he'.trans hbo).leave)
        · exact h.trans (he'.trans hbo).leave
        · exact execLoop_shape bA bindA hbind hbody vs ρ _ (h.trans (he'.trans hbo).leave)

theorem LShape.finish {ρ : Env} {o : Option (Core.Loop.Outcome Env (Except Val Val))}
    (h : LShape ρ o) :
    OShape ρ
      (o >>= fun out => match out with
        | .normal inner => some (.normal inner)
        | .ret (.ok value) => some (.ret value)
        | .ret (.error value) => some (.panic value)
        | _ => none) := by
  rcases o with _ | ⟨u⟩
  · trivial
  · cases u with
    | normal e => exact h
    | ret r => cases r <;> trivial
    | _ => trivial

/-- `exec` of `st :: rest` keeps the shape of its scope, from the statement
and the rest. -/
theorem exec_cons_shape (ρ : Env) (st : Stmt) (rest : List Stmt)
    (h1 : OShape ρ (execStmt p fuel ρ st))
    (h2 : ∀ e, OShape e (exec p fuel e rest)) : OShape ρ (exec p fuel ρ (st :: rest)) := by
  rw [exec.eq_def]
  simp only
  refine bind_shape fun u hu => ?_
  rw [hu] at h1
  cases u <;> simp only [OShape] at h1 ⊢
  all_goals first
    | trivial
    | exact h1
    | skip
  next e1 =>
  have h2 := h2 e1
  cases hr : exec p fuel e1 rest with
  | none => trivial
  | some w =>
    rw [hr] at h2
    cases w <;> simp only [OShape] at h2 ⊢ <;> first | trivial | exact h1.trans h2

mutual

theorem execStmt_shape (ρ : Env) (s : Stmt) : OShape ρ (execStmt p fuel ρ s) := by
    generalize hs0 : s = s0
    rw [execStmt.eq_def]
    split
    · exact withValue_shape _ fun _ => trivial
    · exact withValues_shape _ fun _ => trivial
    · next op l₁ l₂ ls rhs =>
      cases lhsNames (l₁ :: l₂ :: ls) with
      | none => trivial
      | some names =>
      cases AssignKind.ofString? op with
      | none => trivial
      | some kind =>
      simp only [bind, Option.bind]
      refine withValues_shape _ fun vs => ?_
      split
      · split
        · trivial
        · exact Shape.pushAll _ (.refl ρ)
      · cases he : setAll ρ (bindings names vs) with
        | none => trivial
        | some e => exact Shape.setAll _ (.refl ρ) he
      · trivial
    · split
      · exact withValue_shape _ fun _ => (Shape.refl ρ).cons _
      · refine withValue_shape _ fun v => ?_
        simp only [bind, Option.bind]
        cases ρ.lookup _ with
        | none => trivial
        | some _ => exact (Shape.refl ρ).set _ _
      · split
        · trivial
        · exact withValue_shape _ fun w => (Shape.refl ρ).set _ _
      · trivial
    · next _ _ _ _ fld _ =>
      refine withValue_shape _ fun v => ?_
      simp only [bind, Option.bind]
      cases ρ.lookup _ with
      | none => trivial
      | some old =>
        cases hf : setField old fld v <;> simp [hf, OShape, (Shape.refl ρ).set]
    · cases ρ.lookup _ with
      | none => trivial
      | some old =>
        dsimp only
        split <;> exact withValue_shape _ fun w => (Shape.refl ρ).set _ _
    · simp only [bind, Option.bind]
      cases incDecOp? _ with
      | none => trivial
      | some o =>
        cases ρ.lookup _ with
        | none => trivial
        | some old =>
          cases hb : binary o old (.int 1) <;> simp [hb, OShape, (Shape.refl ρ).set]
    · split
      · exact withValue_shape _ fun _ => (Shape.refl ρ).cons _
      · simp only [bind, Option.bind]
        cases zeroOf p _ with
        | none => trivial
        | some z => exact (Shape.refl ρ).cons _
      · trivial
    · next sp st c t els =>
      refine bind_shape fun u hu => ?_
      have h1 := execStmt_shape ρ st
      rw [hu] at h1
      cases u <;> simp only [OShape] at h1 ⊢
      all_goals first
        | trivial
        | exact h1.leave
        | skip
      next e1 =>
      exact bind_shape fun v hv => by
        have h2 := execStmt_shape e1 (.ifStmt sp none c t els)
        rw [hv] at h2
        exact leave_shape h1 v h2
    · next c t els =>
      refine withValue_shape _ fun v => ?_
      split
      · split
        · exact bind_shape fun u hu => by
            have h1 := execStmt_shape ρ t
            rw [hu] at h1
            exact leave_shape (.refl ρ) u h1
        · split
          · next fs =>
            exact bind_shape fun u hu => by
              have h1 := execStmt_shape ρ fs
              rw [hu] at h1
              exact leave_shape (.refl ρ) u h1
          · exact leave_shape (.refl ρ) (.normal ρ) (Shape.refl ρ)
      · trivial
    · next sp st tag bsp cs =>
      refine bind_shape fun u hu => ?_
      have h1 := execStmt_shape ρ st
      rw [hu] at h1
      cases u <;> simp only [OShape] at h1 ⊢
      all_goals first
        | trivial
        | exact h1.leave
        | skip
      next e1 =>
      exact bind_shape fun v hv => by
        have h2 := execStmt_shape e1 (.switchStmt sp none tag bsp cs)
        rw [hv] at h2
        exact leave_shape h1 v h2
    · next _ tag _ cs =>
      refine withValue_shape _ fun v => bind_shape fun u hu => ?_
      have h1 := execClauses_shape ρ v cs none
      rw [hu] at h1
      exact leave_switch_shape u h1
    · next body =>
      refine bind_shape fun u hu => ?_
      have h1 := exec_shape ρ body
      rw [hu] at h1
      exact leave_shape (.refl ρ) u h1
    · exact Shape.refl ρ
    · exact Shape.refl ρ
    · next _ _ _ _ start _ _ _ stop post _ body =>
      cases countedHead _ _ _ with
      | none => trivial
      | some q =>
        obtain ⟨index, _, _, reads⟩ := q
        simp only [bind, Option.bind]
        split
        · trivial
        refine withValue_shape _ fun lo => withValue_shape _ fun hi => ?_
        split
        · split
          · exact LShape.finish (execLoop_shape _
              (fun value outer => some ((index, value) :: outer))
              (fun v e e' he => by cases he; exact (Shape.refl e).cons _)
              (fun e => exec_shape e body) _ ρ ρ (.refl ρ))
          · trivial
        · trivial
    · next sp span isp index stop bsp body =>
      simp only [bind, Option.bind]
      cases whileForm sp none (some (Expr.binary span "<" (Expr.ident isp index) stop)) none bsp body
      · trivial
      cases boundReads stop
      · trivial
      simp only
      split
      · trivial
      split
      · trivial
      refine withValue_shape _ fun lo => withValue_shape _ fun hi' => ?_
      split
      · split
        · exact LShape.finish (execLoop_shape _
            (fun value outer => (outer.lookup index).map fun _ =>
              (whileIndex index, value) :: outer.set index value)
            (fun v e e' he => by
              simp only at he
              cases hl : e.lookup index with
              | none => simp [hl] at he
              | some _ =>
                simp only [hl, Option.map_some, Option.some.injEq] at he
                subst he
                exact ((Shape.refl e).set _ _).cons _)
            (fun e => exec_shape e body) _ ρ ρ (.refl ρ))
        · trivial
      · trivial
    · next _ _ _ xv se bsp body =>
      simp only [bind, Option.bind]
      split
      · trivial
      refine withValue_shape _ fun v => ?_
      split
      · exact LShape.finish (execLoop_shape _
          (fun value outer => some ((xv, value) :: outer))
          (fun v e e' he => by cases he; exact (Shape.refl e).cons _)
          (fun e => exec_shape e body) _ ρ ρ (.refl ρ))
      · trivial
    · next rsp isp iv xsp xv ssp sv bsp b0 body _ =>
      simp only [pairRunner_eq]
      simp only [bind, Option.bind]
      split
      · trivial
      refine withValue_shape _ fun v => ?_
      split
      · exact LShape.finish (execLoop_shape _
          (fun value outer => some ((iv, value) :: outer))
          (fun v e e' he => by cases he; exact (Shape.refl e).cons _)
          (fun e => exec_cons_shape (p := p) (fuel := fuel) e _ _ (execStmt_shape e _) fun e1 => exec_shape e1 _)
          _ ρ ρ (.refl ρ))
      · trivial
    · next _ _ _ xv ssp sv bsp body =>
      simp only [bind, Option.bind]
      split
      · trivial
      refine withValue_shape _ fun v => ?_
      split
      · exact LShape.finish (execLoop_shape _
          (fun value outer => some ((xv, value) :: outer))
          (fun v e e' he => by cases he; exact (Shape.refl e).cons _)
          (fun e => exec_shape e body) _ ρ ρ (.refl ρ))
      · trivial
    · trivial
termination_by (sizeOf s, 0)
decreasing_by
  all_goals first
    | decreasing_tactic
    | (apply Prod.Lex.left; subst hs0; simp; first | omega | exact stmt_sizeOf_pos _)
    | (apply Prod.Lex.left; subst hs0
       simp only [Stmt.assign.sizeOf_spec, Stmt.range.sizeOf_spec, Stmt.block.sizeOf_spec,
         Expr.ident.sizeOf_spec, Expr.index.sizeOf_spec, List.cons.sizeOf_spec,
         List.nil.sizeOf_spec, Option.some.sizeOf_spec]
       have := stmt_sizeOf_pos ‹Stmt›
       omega)
    | (apply Prod.Lex.right; omega)

theorem execClauses_shape (ρ : Env) (v : Val) :
    ∀ (cs : List CaseClause) (dflt : Option (List Stmt)),
      OShape ρ (execClauses p fuel ρ v cs dflt)
  | [], none => by simpa [execClauses, OShape] using Shape.refl ρ
  | [], some bd => by
    rw [execClauses.eq_def]
    exact exec_shape ρ bd
  | .mk _ none body :: rest, _ => by
    rw [execClauses.eq_def]
    exact execClauses_shape ρ v rest (some body)
  | .mk _ (some es) body :: rest, dflt => by
    rw [execClauses.eq_def]
    simp only
    split
    · trivial
    · trivial
    · exact exec_shape ρ body
    · exact execClauses_shape ρ v rest dflt
termination_by cs dflt => (sizeOf cs + sizeOf dflt, 0)

theorem exec_shape (ρ : Env) : ∀ ss : List Stmt, OShape ρ (exec p fuel ρ ss)
  | [] => by simpa [exec, OShape] using Shape.refl ρ
  | st :: rest => by
    rw [exec.eq_def]
    simp only
    refine bind_shape fun u hu => ?_
    have h1 := execStmt_shape ρ st
    rw [hu] at h1
    cases u <;> simp only [OShape] at h1 ⊢
    all_goals first
      | trivial
      | exact h1
      | skip
    next e1 =>
    have h2 := exec_shape e1 rest
    cases hr : exec p fuel e1 rest with
    | none => trivial
    | some w =>
      rw [hr] at h2
      cases w <;> simp only [OShape] at h2 ⊢ <;> first | trivial | exact h1.trans h2
termination_by ss => (sizeOf ss, 0)

end

/-! ### An init statement whose scope is the rest

An `if` or `switch` with an init statement is the block `{ s; st }`. When
nothing after it reads the name that `s` declares, the block and the
statements `s; st; rest` run alike: the binding stays in scope, unused. -/

/-- `e` has the names of `ρ` and no more. -/
def OKeep (ρ : Env) : Option Outcome → Prop
  | some (.normal e) => e.map Prod.fst = ρ.map Prod.fst
  | some (.brk e) => e.map Prod.fst = ρ.map Prod.fst
  | some (.cont e) => e.map Prod.fst = ρ.map Prod.fst
  | _ => True

theorem leave_keep {ρ : Env} (u : Outcome) (hu : OShape ρ (some u)) : OKeep ρ (leaveOut ρ u) := by
  cases u <;> simp only [leaveOut, OShape, OKeep] at hu ⊢ <;> exact hu.leave_eq.1

theorem leave_switch_keep {ρ : Env} (u : Outcome) (hu : OShape ρ (some u)) :
    OKeep ρ (leaveSwitch ρ u) := by
  cases u <;> simp only [leaveSwitch, OShape, OKeep] at hu ⊢ <;> exact hu.leave_eq.1

theorem withValue_keep {ρ : Env} (r : Core.Res Val Val) {k : Val → Option Outcome}
    (hk : ∀ v, OKeep ρ (k v)) : OKeep ρ (withValue r k) := by
  unfold withValue; split <;> first | trivial | exact hk _

theorem bind_keep {ρ : Env} {o : Option Outcome} {k : Outcome → Option Outcome}
    (hk : ∀ u, o = some u → OKeep ρ (k u)) : OKeep ρ (o >>= k) := by
  cases o with
  | none => trivial
  | some u => exact hk u rfl

theorem if_keep (ρ : Env) (sp : Span) (c : Expr) (t : Stmt) (els : Option Stmt) :
    OKeep ρ (execStmt p fuel ρ (.ifStmt sp none c t els)) := by
  rw [execStmt.eq_def]
  simp only
  refine withValue_keep _ fun v => ?_
  split
  · split
    · exact bind_keep fun u hu => by
        have h1 := execStmt_shape p fuel ρ t
        rw [hu] at h1
        exact leave_keep u h1
    · split
      · next fs =>
        exact bind_keep fun u hu => by
          have h1 := execStmt_shape p fuel ρ fs
          rw [hu] at h1
          exact leave_keep u h1
      · exact leave_keep (.normal ρ) (Shape.refl ρ)
  · trivial

theorem switch_keep (ρ : Env) (sp : Span) (tag : Option Expr) (bsp : Span) (cs : List CaseClause) :
    OKeep ρ (execStmt p fuel ρ (.switchStmt sp none tag bsp cs)) := by
  rw [execStmt.eq_def]
  simp only
  refine withValue_keep _ fun v => bind_keep fun u hu => ?_
  have h1 := execClauses_shape p fuel ρ v cs none
  rw [hu] at h1
  exact leave_switch_keep u h1

theorem keep_cons {x : String} {w : Val} {ρ e : Env} (h : e.map Prod.fst = ((x, w) :: ρ).map Prod.fst) :
    ∃ w' e0, e = (x, w') :: e0 ∧ e0.length = ρ.length := by
  cases e with
  | nil => simp at h
  | cons q e0 =>
    obtain ⟨n, w'⟩ := q
    simp only [List.map_cons, List.cons.injEq] at h
    obtain ⟨rfl, h2⟩ := h
    exact ⟨w', e0, rfl, by simpa using congrArg List.length h2⟩

theorem execStmt_block_eq (ρ : Env) (sp : Span) (body : List Stmt) :
    execStmt p fuel ρ (.block sp body) = (exec p fuel ρ body).bind (leaveOut ρ) := by
  rw [execStmt.eq_def]
  simp only
  cases exec p fuel ρ body with
  | none => rfl
  | some u => cases u <;> rfl

theorem exec_nil_eq (ρ : Env) : exec p fuel ρ [] = some (.normal ρ) := by
  rw [exec.eq_def]

theorem exec_cons_eq (ρ : Env) (st : Stmt) (rest : List Stmt) :
    exec p fuel ρ (st :: rest) = (execStmt p fuel ρ st).bind fun
      | .normal e => exec p fuel e rest
      | o => some o := by
  rw [exec.eq_def]
  simp only
  cases execStmt p fuel ρ st with
  | none => rfl
  | some u => cases u <;> rfl

/-- The block `{ s; st }`, then `rest`, against `s; st; rest`. -/
theorem merge_rel {ρ : Env} {s st : Stmt} {rest : List Stmt} {sp : Span}
    (hs : NoState p x) (hrest : x ∉ stmtsIdents rest)
    (hinit : ∀ o, execStmt p fuel ρ s = some o →
      (∃ w, o = .normal ((x, w) :: ρ)) ∨ (∃ v, o = .ret v) ∨ (∃ v, o = .panic v))
    (hkeep : ∀ ρ1, OKeep ρ1 (execStmt p fuel ρ1 st)) :
    ORel x ρ.length (exec p fuel ρ (.block sp [s, st] :: rest)) (exec p fuel ρ (s :: st :: rest)) := by
  rw [exec_cons_eq, execStmt_block_eq, exec_cons_eq, exec_cons_eq]
  cases h1 : execStmt p fuel ρ s with
  | none => trivial
  | some o =>
    rcases hinit o h1 with ⟨w, rfl⟩ | ⟨v, rfl⟩ | ⟨v, rfl⟩
    · simp only [Option.bind_some, exec_cons_eq]
      have hk := hkeep ((x, w) :: ρ)
      cases h2 : execStmt p fuel ((x, w) :: ρ) st with
      | none => trivial
      | some u =>
        rw [h2] at hk
        cases u with
        | ret v => simp [leaveOut, ORel]
        | panic v => simp [leaveOut, ORel]
        | normal e =>
          obtain ⟨w', e0, rfl, hl⟩ := keep_cons hk
          have hd : ((x, w') :: e0).length - ρ.length = 1 := by simp [hl]
          simp only [Option.bind_some, exec_nil_eq, leaveOut, hd, List.drop_succ_cons, List.drop_zero]
          exact exec_ins p fuel x (show Ins x ρ.length e0 ((x, w') :: e0) from ⟨[], e0, w', rfl, rfl, hl⟩)
            hs rest hrest
        | brk e =>
          obtain ⟨w', e0, rfl, hl⟩ := keep_cons hk
          have hd : ((x, w') :: e0).length - ρ.length = 1 := by simp [hl]
          simp only [Option.bind_some, leaveOut, hd, List.drop_succ_cons, List.drop_zero, ORel]
          exact ⟨[], e0, w', rfl, rfl, hl⟩
        | cont e =>
          obtain ⟨w', e0, rfl, hl⟩ := keep_cons hk
          have hd : ((x, w') :: e0).length - ρ.length = 1 := by simp [hl]
          simp only [Option.bind_some, leaveOut, hd, List.drop_succ_cons, List.drop_zero, ORel]
          exact ⟨[], e0, w', rfl, rfl, hl⟩
    · simp [leaveOut, ORel]
    · simp [leaveOut, ORel]

end tolean.Go.Proof.Unused
