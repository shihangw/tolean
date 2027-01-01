import tolean.Go.Proof.RunRange
import tolean.Go.Proof.RunWriter

/-!
The two interpreters agree on condition-only loops.

`Spec/Eval.lean` runs `for x < b { …; x++ }` as a counted loop: it takes the
values of `x` from a list and keeps each one in a variable that the code does
not name. `Spec/Run.lean` tests the condition before each iteration. Both give
the same result (`while_agrees`), because the body has no `continue`, ends with
`x++`, and changes neither `x` before that nor what `b` reads.
-/
namespace tolean.Go.Run

open tolean.Go.Syntax
open tolean.Go.Memory (Store load)
open tolean.Go.Eval (BinOp)

variable {p : Program} {O : Nat → Prop} {S : Sigs} {b : Base p S.start} {m : Store} {E : Eval.Env} {κ : List Kind}

/-! ### `continue` -/

/-- `Eval.stmtContinues` for code. -/
def Code.continues : Code → Bool
  | .stmt s => Eval.stmtContinues s
  | .list ss => Eval.stmtsContinue ss
  | .opt s => Eval.optStmtContinues s
  | .clauses _ _ cs dflt => Eval.clausesContinue cs || dflt.any Eval.stmtsContinue

theorem leave_cont {E E' : Eval.Env} {x : Option Eval.Outcome} (h : leave E x = some (.cont E')) :
    ∃ E'', x = some (.cont E'') := by
  rcases x with _ | ⟨_ | _ | _ | _ | _⟩ <;> simp [leave] at h ⊢

theorem catchBrk_cont {E' : Eval.Env} {x : Option Eval.Outcome}
    (h : catchBrk x = some (.cont E')) : x = some (.cont E') := by
  rcases x with _ | ⟨_ | _ | _ | _ | _⟩ <;> simp [catchBrk] at h ⊢
  exact h

theorem withValue_cont {E' : Eval.Env} {x : Core.Res Eval.Val Eval.Val}
    {f : Eval.Val → Option Eval.Outcome} (h : Eval.withValue x f = some (.cont E')) :
    ∃ v, f v = some (.cont E') := by
  rcases x with _ | v | v
  · cases h
  · cases h
  · exact ⟨v, h⟩

theorem loopOut_cont {E' : Eval.Env} {x} : loopOut x ≠ some (.cont E') := by
  rcases x with _ | ⟨_ | (_ | _) | _ | _⟩ <;> simp [loopOut]

/-! ### A loop in `Spec/Eval.lean` -/

/-- The iterations of a condition-only loop with the values `is` of `x`. -/
def whileLoop (q : Eval.Program) (f : Nat) (x : String) (ss : List Stmt) (E : Eval.Env)
    (is : List Int) : Option Eval.Outcome :=
  loopOut (Core.Loop.execLoop (fun inner => (Eval.exec q f inner ss).map Eval.Outcome.toLoop)
    (fun v outer => (outer.lookup x).map fun _ => (Eval.whileIndex x, v) :: outer.set x v)
    (fun outer inner => some (inner.drop (inner.length - outer.length))) E (is.map .int))

theorem eval_while {q : Eval.Program} {f : Nat} {sp sb sc sx : Span} {x : String} {stop : Expr}
    {reads : List String} {ss : List Stmt}
    (hf : (Eval.whileForm sp none (some (.binary sc "<" (.ident sx x) stop)) none sb ss).isSome)
    (hr : Eval.boundReads stop = some reads) (hk : Eval.whileIndex x ∉ reads)
    (safe : Eval.countedBodySafe (Eval.whileIndex x :: reads)
      (.block sb (.assign sp "=" [.ident sx x] [.ident sx (Eval.whileIndex x)] :: ss)))
    (hl : Eval.lenBuiltin q reads) :
    Eval.execStmt q f E (.forStmt sp none (some (.binary sc "<" (.ident sx x) stop)) none
      (.block sb ss)) =
      Eval.withValue (Eval.evalIdent q E x) fun lo =>
        Eval.withValue (Eval.eval q f E stop) fun hi =>
          match lo, hi with
          | .int lo, .int hi => whileLoop q f x ss E (upTo lo hi)
          | _, _ => none := by
  obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp hf
  rw [Eval.execStmt]
  simp only [Eval.inOrder_toProgram, hd, hr, safe, hl, hk, List.contains_eq_mem, decide_false, Bool.not_true,
    Bool.or_self, Bool.false_eq_true, if_false, Option.bind_eq_bind, Option.bind_some,
    Option.pure_def]
  eval_left
  refine congrArg _ (funext fun lo => congrArg _ (funext fun hi => ?_))
  cases lo <;> try rfl
  cases hi <;> try rfl
  simp only [whileLoop]
  rcases Core.Loop.execLoop _ _ _ _ _ with _ | ⟨_ | (_ | _) | _ | _⟩ <;> rfl

/-- Clauses on another value of the switch expression. -/
def Code.on (v : Eval.Val) : Code → Code
  | .clauses _ w cs dflt => .clauses v w cs dflt
  | c => c

/-- Each kind of a switch expression has a type and a value. -/
theorem kind_value (p : Program) {k : Kind} (hk : k.scalar ∨ k.flat ∧ ∃ t, Holds p k t) :
    ∃ v w t, (∀ O m, Has p O m k.ofVar v w t) ∧ Holds p k.ofVar t := by
  have h : ∃ t, Holds p k.ofVar t := by
    cases k with
    | int | const => exact ⟨.num "int" true 64, "int", rfl⟩
    | bool => exact ⟨.bool, rfl⟩
    | str => exact ⟨.string, rfl⟩
    | byte => exact ⟨.num "uint8" false 8, "uint8", rfl⟩
    | err | nil => exact ⟨.error, rfl⟩
    | strct => exact hk.elim (fun h => by cases h) (·.2)
    | slice | owned | held | point => exact absurd hk (by simp [Kind.scalar, Kind.flat])
  obtain ⟨t, ht⟩ := h
  obtain ⟨w, _, hv⟩ := zero_has (O := fun _ => False) (m := []) ht
  exact ⟨_, w, t, hv.flat (flat_ofVar hk), ht⟩

theorem no_continue {q : Eval.Program} {f : Nat} {Γ Γ' : Ctx} {c c' : Code}
    (h : BasicCode p q S κ Γ c c' Γ') : c.continues = false → ∀ {v : Eval.Val} {E E' : Eval.Env},
      evalCode q f E (c.on v) ≠ some (.cont E') := by
  induction h with
  | nil => intro _ _ E E' h; simp only [Code.on] at h; rw [evalCode, Eval.exec] at h; cases h
  | @defineCall _ _ sp s ls e names ts V ks ss ss' h1 h0 hk _ _ _ hh hW _ ih =>
    intro hc _ E E' h
    have hcont : ∀ (xs ts : List String), Eval.stmtsContinue (backs s xs ts ++ ss) = Eval.stmtsContinue ss := by
      intro xs
      induction xs with
      | nil => intro ts; rfl
      | cons x xs ih =>
        intro ts
        cases ts with
        | nil => rfl
        | cons t ts => simp [backs, Eval.stmtsContinue, Eval.stmtContinues, ih]
    simp only [Code.continues, Eval.stmtsContinue, Bool.or_eq_false_iff, hcont] at hc ih
    simp only [Code.on, evalCode] at h ih
    rw [← List.cons_append, exec_append] at h
    rcases hx : Eval.exec q f E (.assign sp ":=" (ls ++ ts.map (.ident s)) [e] ::
      backs s V ts) with _ | o <;> rw [hx] at h
    · cases h
    · rcases define_ends q f sp s e (lhsNames_append h1 (lhsNames_idents s ts))
        (two_names h0 hW hh.1) _ ts hx with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact ih (v := .int 0) hc.2 h
      · cases h
  | @fieldCall _ _ sp s sl sx x g T r e fs k k' ts V ss ss' _ _ _ _ _ _ _ hh hW _ ih =>
    intro hc _ E E' h
    have hcont : ∀ (xs ts : List String), Eval.stmtsContinue (backs s xs ts ++
        .assign sp "=" [.selector sl (.ident sx x) g] [.ident s r] :: ss) = Eval.stmtsContinue ss := by
      intro xs
      induction xs with
      | nil => intro ts; simp [backs, Eval.stmtsContinue, Eval.stmtContinues]
      | cons x xs ih =>
        intro ts
        cases ts with
        | nil => simp [backs, Eval.stmtsContinue, Eval.stmtContinues]
        | cons t ts => simp [backs, Eval.stmtsContinue, Eval.stmtContinues, ih]
    simp only [Code.continues, Eval.stmtsContinue, Bool.or_eq_false_iff, hcont] at hc ih
    simp only [Code.on, evalCode] at h ih
    rw [← append_one, ← List.cons_append, exec_append] at h
    rcases hx : Eval.exec q f E (.assign sp ":=" ([r].map (.ident s) ++ ts.map (.ident s)) [e] ::
      (backs s V ts ++ [.assign sp "=" [.selector sl (.ident sx x) g] [.ident s r]])) with _ | o <;> rw [hx] at h
    · cases h
    · rcases field_ends q f sp s sl sx (two_names (names := [r]) (by simp) hW hh.1) hx with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact ih (v := .int 0) hc.2 h
      · cases h
  | @retCall _ sp s e rs ts V W ks ss ss' h0 _ _ _ hh hW _ _ _ =>
    intro _ _ E E' h
    simp only [Code.on, evalCode] at h
    rcases retCall_ends q f sp s e (lhsNames_append (lhsNames_idents s rs) (lhsNames_idents s ts))
      (two_names h0 hW hh.1) _ ts (by simp [h0]) ss h with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
  | @boundedAppend _ _ _ st _ sp sx sc sf sy x es _ _ _ _ _ _ _ _ _ _ _ _ _ ih₁ ih₂ =>
    intro hc _ E E' h
    simp only [Code.continues, Eval.stmtsContinue, Bool.or_eq_false_iff] at hc ih₁ ih₂
    simp only [Code.on, evalCode] at h ih₁ ih₂
    rw [Eval.exec] at h
    rcases hx : Eval.execStmt q f E st with _ | ⟨E₁ | _ | _ | _ | _⟩ <;> simp [hx] at h
    · rw [Eval.exec] at h
      rcases hy : Eval.execStmt q f E₁ (.assign sp "=" [.ident sx x]
        [.call sc (.ident sf "append") (.ident sy x :: es) false]) with _ | ⟨_ | _ | _ | _ | _⟩ <;> simp [hy] at h
      · exact ih₂ (v := .int 0) hc.2.2 h
      · rw [Eval.execStmt] at hy
        obtain ⟨_, h⟩ := withValue_cont hy
        cases hb : E₁.lookup x <;> simp [hb] at h
    · exact ih₁ (v := .int 0) hc.1 hx
  | @cons _ _ _ st _ ss _ _ _ ih₁ ih₂ =>
    intro hc _ E E' h
    simp only [Code.continues, Eval.stmtsContinue, Bool.or_eq_false_iff] at hc ih₁ ih₂
    simp only [Code.on, evalCode] at h ih₁ ih₂
    rw [Eval.exec] at h
    rcases hx : Eval.execStmt q f E st with _ | ⟨_ | _ | _ | _ | _⟩ <;> simp [hx] at h
    · exact ih₂ (v := .int 0) hc.2 h
    · exact ih₁ (v := .int 0) hc.1 hx
  | none => intro _ _ E E' h; cases h
  | some _ ih => exact ih
  | block _ ih =>
    intro hc _ E E' h
    simp only [Code.on, evalCode, eval_block] at h
    obtain ⟨_, h⟩ := leave_cont h
    exact ih (v := .int 0) hc h
  | ret =>
    intro _ _ E E' h
    simp only [Code.on] at h
    rw [evalCode, Eval.execStmt] at h
    obtain ⟨_, h⟩ := withValue_cont h
    cases h
  | @rets _ _ es _ _ h _ =>
    intro _ _ E E' h'
    simp only [Code.on] at h'
    rw [evalCode] at h'
    cases h with
    | list h0 =>
      match es, h0 with
      | e₁ :: e₂ :: es, _ =>
        rw [Eval.execStmt] at h'
        unfold Eval.withValues at h'
        split at h' <;> cases h'
    | call | method | reader =>
      rw [Eval.execStmt] at h'
      obtain ⟨_, h'⟩ := withValue_cont h'
      cases h'
  | assignCall h1 h2 h3 h4 h5 h6 h7 =>
    intro _ _ E E' h
    rcases simple_ends (p := p) (q := q) (S := S) (κ := κ) rfl
      (.some (.assignCall h1 h2 h3 h4 h5 h6 h7)) f E h with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
  | @exprCall _ sp s _ _ _ h =>
    intro _ _ E E' h'
    rcases simple_ends (p := p) (q := q) (S := S) (κ := κ) rfl
      (.some (.exprCall (sp := sp) (s := s) h)) f E h' with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
  | defineAll h1 h2 h3 h4 h5 h6 =>
    intro _ _ E E' h
    rcases simple_ends (p := p) (q := q) (S := S) (κ := κ) rfl
      (.some (.defineAll h1 h2 h3 h4 h5 h6)) f E h with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
  | assignAll h1 h2 h3 h4 h5 =>
    intro _ _ E E' h
    rcases simple_ends (p := p) (q := q) (S := S) (κ := κ) rfl
      (.some (.assignAll h1 h2 h3 h4 h5)) f E h with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
  | @retState _ sp s es _ hr _ _ =>
    intro _ _ E E' h
    simp only [Code.on] at h
    rw [evalCode] at h
    rcases ret_cases q f sp (es := es ++ (S.start.returned.map (·.1)).map (.ident s))
      (by simp [hr]) h with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
  | @retLent _ sp s es _ r =>
    intro _ _ E E' h
    simp only [Code.on] at h
    rw [evalCode] at h
    rcases ret_cases q f sp (es := es ++ [.ident s r]) (by simp) h with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
  | retPoint | retNew =>
    intro _ _ E E' h
    simp only [Code.on] at h
    rw [evalCode, Eval.execStmt] at h
    obtain ⟨_, h⟩ := withValue_cont h
    cases h
  | brk => intro _ _ E E' h; simp only [Code.on] at h; rw [evalCode, Eval.execStmt] at h; cases h
  | cont => intro hc; cases hc
  | define =>
    intro _ _ E E' h
    rcases simple_ends (p := p) (q := q) (S := S) (κ := κ) rfl (.some (.define ‹_› ‹_› ‹_› ‹_› ‹_›)) f E h with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
  | assign h1 h2 h3 h4 h5 =>
    intro _ _ E E' h
    rcases simple_ends (p := p) (q := q) (S := S) (κ := κ) rfl (.some (.assign h1 h2 h3 h4 h5)) f E h with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
  | assignField h1 h2 h3 h4 h5 h6 =>
    intro _ _ E E' h
    rcases simple_ends (p := p) (q := q) (S := S) (κ := κ) rfl (.some (.assignField h1 h2 h3 h4 h5 h6)) f E h with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
  | assignPoint h1 h2 h3 h4 h5 h6 =>
    intro _ _ E E' h
    rcases simple_ends (p := p) (q := q) (S := S) (κ := κ) rfl (.some (.assignPoint h1 h2 h3 h4 h5 h6)) f E h with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
  | @compoundPoint _ _ sp _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7 =>
    intro _ _ E E' h
    rcases simple_ends (p := p) (q := q) (S := S) (κ := κ) rfl
      (.some (.compoundPoint (sp := sp) h1 h2 h3 h4 h5 h6 h7)) f E h with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
  | @incDecPoint _ _ sp _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 =>
    intro _ _ E E' h
    rcases simple_ends (p := p) (q := q) (S := S) (κ := κ) rfl
      (.some (.incDecPoint (sp := sp) h1 h2 h3 h4 h5 h6)) f E h with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
  | @definePoint _ sp _ _ _ _ _ _ h1 h2 h3 h4 =>
    intro _ _ E E' h
    rcases simple_ends (p := p) (q := q) (S := S) (κ := κ) rfl
      (.some (.definePoint (sp := sp) h1 h2 h3 h4)) f E h with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
  | defineNew =>
    intro _ _ E E' h
    rcases simple_ends (p := p) (q := q) (S := S) (κ := κ) rfl (.some (.defineNew ‹_› ‹_› ‹_› ‹_› ‹_›)) f E h with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
  | assignNew h1 h2 h3 =>
    intro _ _ E E' h
    rcases simple_ends (p := p) (q := q) (S := S) (κ := κ) rfl (.some (.assignNew h1 h2 h3)) f E h with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
  | append h1 h2 h3 h4 h5 h6 =>
    intro _ _ E E' h
    rcases simple_ends (p := p) (q := q) (S := S) (κ := κ) rfl (.some (.append h1 h2 h3 h4 h5 h6)) f E h with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
  | assignElem h1 h2 h3 h4 h5 =>
    intro _ _ E E' h
    rcases simple_ends (p := p) (q := q) (S := S) (κ := κ) rfl (.some (.assignElem h1 h2 h3 h4 h5)) f E h with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
  | compound h1 h2 h3 h4 h5 =>
    intro _ _ E E' h
    rcases simple_ends (p := p) (q := q) (S := S) (κ := κ) rfl (.some (.compound h1 h2 h3 h4 h5)) f E h with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
  | incDec h1 h2 h3 =>
    intro _ _ E E' h
    rcases simple_ends (p := p) (q := q) (S := S) (κ := κ) rfl (.some (.incDec h1 h2 h3)) f E h with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
  | var =>
    intro _ _ E E' h
    simp only [Code.on] at h
    rw [evalCode, Eval.execStmt] at h
    obtain ⟨_, h⟩ := withValue_cont h
    cases h
  | varZero _ _ _ _ hz | varOwned _ _ _ _ hz =>
    intro _ _ E E' h
    simp only [Code.on] at h
    rw [evalCode, Eval.execStmt] at h
    simp [hz] at h
  | @ite _ _ _ _ sp i els _ c body _ hs hi _ _ _ _ ihb ihe =>
    intro hc _ E E' h
    simp only [Code.continues, Eval.stmtContinues, Bool.or_eq_false_iff] at hc ihb ihe
    have main : ∀ {E E'}, Eval.execStmt q f E (.ifStmt sp none c body els) ≠ some (.cont E') := by
      intro E E' h
      rw [eval_if] at h
      obtain ⟨v, h⟩ := withValue_cont h
      cases v with
      | bool d =>
        obtain ⟨_, h⟩ := leave_cont h
        cases d
        · exact ihe (v := .int 0) hc.2 h
        · exact ihb (v := .int 0) hc.1 h
      | _ => cases h
    cases i with
    | none => exact main h
    | some i =>
      simp only [Code.on, evalCode, eval_if_init] at h
      rcases ho : Eval.execStmt q f E i with _ | o <;> rw [ho] at h
      · cases h
      · rcases simple_ends hs hi f E ho with ⟨_, rfl⟩ | ⟨_, rfl⟩
        · obtain ⟨_, h⟩ := leave_cont h
          exact main h
        · cases h
  | @switch _ _ sp bsp i tag k cs _ hs hi ht hb _ ihc =>
    intro hc _ E E' h
    simp only [Code.on, evalCode] at h
    rw [eval_switch_init] at h
    rcases ho : evalCode q f E (.opt i) with _ | o <;> rw [ho] at h
    · cases h
    · rcases simple_ends hs hi f E ho with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · obtain ⟨_, h⟩ := leave_cont h
        rw [eval_switch] at h
        obtain ⟨v, h⟩ := withValue_cont h
        obtain ⟨_, h⟩ := leave_cont (catchBrk_cont h)
        obtain ⟨_, _, _, hv, ht'⟩ := kind_value p (k := k) (by
          cases tag with
          | none => obtain rfl : k = .bool := ht; exact .inl rfl
          | some _ => exact ht.2.2)
        exact ihc _ _ _ hv ht' (by simpa [Code.continues] using hc) (congrArg (leave _) h)
      · cases h
  | count hh safe hl =>
    intro _ _ E E' h
    simp only [Code.on] at h
    rw [evalCode, eval_count hh safe hl] at h
    obtain ⟨lo, h⟩ := withValue_cont h
    obtain ⟨hi, h⟩ := withValue_cont h
    split at h
    · exact loopOut_cont h
    · cases h
  | «while» hf hr hk safe hl =>
    intro _ _ E E' h
    simp only [Code.on] at h
    rw [evalCode, eval_while hf hr hk safe hl] at h
    obtain ⟨lo, h⟩ := withValue_cont h
    obtain ⟨hi, h⟩ := withValue_cont h
    split at h
    · exact loopOut_cont h
    · cases h
  | rangeElem h1 _ h2 safe =>
    intro _ _ E E' h
    simp only [Code.on] at h
    rw [evalCode, eval_rangeElem q f _ _ _ _ _ h1 h2 safe] at h
    obtain ⟨v, h⟩ := withValue_cont h
    split at h
    · exact loopOut_cont h
    · cases h
  | rangeIndex h1 _ h2 safe =>
    intro _ _ E E' h
    simp only [Code.on] at h
    rw [evalCode, eval_rangeIndex q f _ _ _ _ _ h1 h2 safe] at h
    obtain ⟨v, h⟩ := withValue_cont h
    split at h
    · exact loopOut_cont h
    · cases h
  | rangeBoth h1 _ h2 _ h3 h4 h5 safe =>
    intro _ _ E E' h
    simp only [Code.on] at h
    rw [evalCode, eval_rangeBoth q f _ _ _ _ _ _ h1 h2 h3 h4 h5 safe] at h
    obtain ⟨v, h⟩ := withValue_cont h
    split at h
    · exact loopOut_cont h
    · cases h
  | hold _ hr _ ih => exact ih none
  | noClause => intro _ _ E E' h; simp only [Code.on, evalCode, Eval.execClauses, leave] at h; cases h
  | runDefault _ ih =>
    intro hc _ E E' h
    simp only [Code.on, evalCode, Eval.execClauses] at h ih
    obtain ⟨_, h⟩ := leave_cont h
    exact ih (v := .int 0) (by simpa [Code.continues, Eval.clausesContinue] using hc) h
  | default _ ih =>
    intro hc _ E E' h
    simp only [Code.on, evalCode, Eval.execClauses] at h ih
    simp only [Code.continues, Eval.clausesContinue, Bool.or_eq_false_iff] at hc
    exact ih (by simp [Code.continues, hc]) h
  | @case _ _ _ _ _ _ _ es body _ cs _ dflt _ _ _ _ _ ihb ihc =>
    intro hc v E E' h
    simp only [Code.continues, Eval.clausesContinue, Bool.or_eq_false_iff] at hc ihb ihc
    simp only [Code.on, evalCode] at h ihb ihc
    rw [Eval.execClauses] at h
    rcases hm : Eval.matchAny q f E v es with _ | _ | d <;> simp only [hm] at h
    · cases h
    · cases h
    · cases d
      · exact ihc ⟨hc.1.2, hc.2⟩ h
      · obtain ⟨_, h⟩ := leave_cont h
        exact ihb (v := v) hc.1.1 h

/-! ### The iterations -/

theorem set_same {x : String} {v : Eval.Val} (h : E.lookup x = some v) : E.set x v = E := by
  induction E with
  | nil => rfl
  | cons r E ih =>
    obtain ⟨y, w⟩ := r
    by_cases e : y = x
    · subst e
      simp_all [Eval.Env.set]
    · have e' : (x == y) = false := by simpa using Ne.symm e
      rw [List.lookup_cons, e'] at h
      simp [Eval.Env.set, e, ih h]

theorem lookup_set {x : String} {v w : Eval.Val} (h : E.lookup x = some v) :
    (E.set x w).lookup x = some w := by
  induction E with
  | nil => cases h
  | cons r E ih =>
    obtain ⟨y, u⟩ := r
    by_cases e : y = x
    · subst e
      simp [Eval.Env.set]
    · have e' : (x == y) = false := by simpa using Ne.symm e
      rw [List.lookup_cons, e'] at h
      simp [Eval.Env.set, e, List.lookup_cons, e', ih h]

theorem set_append {x : String} {w : Eval.Val} {A B : Eval.Env} (h : ∀ r ∈ A, r.1 ≠ x) :
    Eval.Env.set (A ++ B) x w = A ++ Eval.Env.set B x w := by
  induction A with
  | nil => rfl
  | cons r A ih =>
    have := h r List.mem_cons_self
    simp [Eval.Env.set, this, ih fun r hr => h r (List.mem_cons_of_mem _ hr)]

theorem ins_drop {x : String} {E E₁ E₂ : Eval.Env}
    (h : Proof.Unused.Ins x E.length E₁ E₂) :
    E₂.drop (E₂.length - E.length) = E₁.drop (E₁.length - E.length) := by
  obtain ⟨pre, suf, w, rfl, rfl, hl⟩ := h
  have h1 : (pre ++ (x, w) :: suf).length - E.length = (pre ++ [(x, w)]).length := by
    simp; omega
  have h2 : (pre ++ suf).length - E.length = pre.length := by simp; omega
  rw [h1, h2, show pre ++ (x, w) :: suf = (pre ++ [(x, w)]) ++ suf by simp,
    List.drop_left, List.drop_left]

theorem whileLoop_cons (q : Eval.Program) (f : Nat) {x : String} {ss : List Stmt} {E : Eval.Env}
    {i : Int} (is : List Int) (h : E.lookup x = some (.int i))
    (hn : Proof.Unused.NoState q (Eval.whileIndex x))
    (hs : Eval.whileIndex x ∉ Eval.stmtsIdents ss) : whileLoop q f x ss E (i :: is) =
      match Eval.exec q f E ss with
      | none => none
      | some (.ret v) => some (.ret v)
      | some (.panic v) => some (.panic v)
      | some (.brk E') => some (.normal (E'.drop (E'.length - E.length)))
      | some (.normal E') | some (.cont E') =>
        whileLoop q f x ss (E'.drop (E'.length - E.length)) is := by
  have hins : Proof.Unused.Ins (Eval.whileIndex x) E.length E ((Eval.whileIndex x, .int i) :: E) :=
    ⟨[], E, .int i, rfl, rfl, rfl⟩
  have := Proof.Unused.exec_ins q f (Eval.whileIndex x) hins hn ss hs
  unfold whileLoop
  rw [List.map_cons, Core.Loop.execLoop]
  simp only [Option.bind_eq_bind, h, Option.map_some, Option.bind_some, set_same h]
  rcases h₁ : Eval.exec q f E ss with _ | ⟨E₁ | _ | _ | E₁ | E₁⟩ <;>
    rcases h₂ : Eval.exec q f ((Eval.whileIndex x, .int i) :: E) ss with
      _ | ⟨E₂ | _ | _ | E₂ | E₂⟩ <;>
    simp only [h₁, h₂, Proof.Unused.ORel] at this <;> try subst this
  all_goals try rfl
  all_goals simp [Eval.Outcome.toLoop, loopOut, ins_drop this]

/-- The conditions of `whileForm` on the body. -/
theorem whileForm_inv {sp sb sc sx : Span} {x : String} {stop : Expr} {ss : List Stmt}
    (h : (Eval.whileForm sp none (some (.binary sc "<" (.ident sx x) stop)) none sb ss).isSome) :
    ∃ as s₁ s₂, ss = as ++ [.incDec s₁ "++" (.ident s₂ x)] ∧ Eval.countedStatementsSafe [x] as ∧
      Eval.stmtsContinue ss = false := by
  simp only [Eval.whileForm] at h
  split at h
  · next s₁ s₂ step hl =>
    split at h
    · cases h
    · next hc =>
      simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_eq_eq_not, Bool.not_true, not_or,
        Decidable.not_not, Bool.not_eq_false, Bool.not_eq_true] at hc
      obtain ⟨⟨rfl, h1⟩, h2⟩ := hc
      obtain ⟨as, rfl⟩ := List.getLast?_eq_some_iff.mp hl
      exact ⟨as, s₁, s₂, rfl, by simpa using h1, h2⟩
  · cases h

/-- After the body, `x` has the next value. -/
theorem body_next {q : Eval.Program} {f : Nat} {x : String} {as : List Stmt} {s₁ s₂ : Span}
    {i : Int} (safe : Eval.countedStatementsSafe [x] as) (h : E.lookup x = some (.int i))
    (hw : wrap64 (i + 1) = i + 1) {E' : Eval.Env}
    (hx : Eval.exec q f E (as ++ [.incDec s₁ "++" (.ident s₂ x)]) = some (.normal E')) :
    (E'.drop (E'.length - E.length)).lookup x = some (.int (i + 1)) := by
  rw [exec_append] at hx
  rcases h₁ : Eval.exec q f E as with _ | ⟨E₁ | _ | _ | _ | _⟩ <;> simp [h₁] at hx
  have := Proof.Bound.stmts_ok q f [x] E as E _ safe (Proof.Bound.keep_refl _ _) h₁
  obtain ⟨new, mid, rfl, hm, hn, hkeep⟩ := this
  have hlen : mid.length = E.length := by simpa using congrArg List.length hm
  have hv : mid.lookup x = some (.int i) := by rw [(hkeep x).1 (by simp), h]
  have hne : ∀ r ∈ new, r.1 ≠ x := fun r hr => Proof.Bound.ne_of_free (hn r hr) (.inl (by simp))
  have hv' : (new ++ mid).lookup x = some (.int i) := by
    rw [Proof.Bound.lookup_append_of_not_mem _ _ hne, hv]
  rw [Eval.exec, Eval.execStmt] at hx
  simp [Eval.incDecOp?, hv', Eval.binary, hw, Eval.exec] at hx
  subst hx
  rw [set_append hne]
  have : (new ++ mid.set x (.int (i + 1))).length - E.length = new.length := by
    simp [Proof.Unused.set_fst, hlen]
  rw [this, List.drop_left, lookup_set hv]

theorem State.unblock {Γ : Ctx} {R : Env} (h : State p b O m ([] :: Γ) E ([] :: R))
    (hn : Blocks p S.start Γ R) :
    State p b O m Γ E R :=
  ⟨h.vars, hn, h.base, fun d hd => h.above d (by
    rw [hn.dropLast]; exact List.mem_cons_of_mem _ hd), h.own⟩

theorem fresh_empty (R : Env) : freshCopies ([] :: R) = pure ([] :: R) := by
  simp [freshCopies]

/-- The iterations of `for x < stop { …; x++ }` from `x = i`. -/
theorem while_agrees {q : Eval.Program} {f : Nat} (calls : CallsAgree p q S f) {Γ : Ctx} {R : Env}
    {x : String} {stop : Expr} {k : Kind} {reads : List String} {ss : List Stmt} {body' : Stmt}
    {sb sc sx sp : Span}
    (hf : (Eval.whileForm sp none (some (.binary sc "<" (.ident sx x) stop)) none sb ss).isSome)
    (hr : Eval.boundReads stop = some reads)
    (safe : Eval.countedStatementsSafe (Eval.whileIndex x :: reads) ss)
    (hlen : LenBuiltin q S reads) (blocks : Blocks p S.start Γ R)
    (hn : Proof.Unused.NoState q (Eval.whileIndex x))
    (hs : Eval.whileIndex x ∉ Eval.stmtsIdents ss) (hΓ : Γ.flatten.lookup x = some .int)
    (hb : Basic S (Γ.flatten.lookup ·) stop k) (hk : opKind .lt .int k = some .bool)
    (hc : ∀ {E E' : Eval.Env}, Eval.exec q f E ss ≠ some (.cont E'))
    (body : ∀ {O : Nat → Prop} {m : Store} {E : Eval.Env} {R : Env}, State p b O m ([] :: Γ) E R → ∃ n,
      Ends p b κ ([] :: Γ) ([] :: Γ) R (Eval.execStmt q f E (.block sb ss))
        (exec p n R body' m))
    {hi : Int} (hhi : InRange hi) : ∀ (d : Nat) {O : Nat → Prop} {i : Int} {m : Store} {E : Eval.Env},
      (hi - i).toNat = d → State p b O m ([] :: Γ) E ([] :: R) → E.lookup x = some (.int i) →
      InRange i → Eval.eval q f E stop = some (.ok (.int hi)) →
      ∃ n, Closed p b κ Γ R (whileLoop q f x ss E (upTo i hi))
        (loop p n ([] :: R) (some (.binary sc "<" (.ident sx x) stop)) none body' m) := by
  have test : ∀ {O : Nat → Prop} {i : Int} {m : Store} {E : Eval.Env}, State p b O m ([] :: Γ) E ([] :: R) →
      E.lookup x = some (.int i) → Eval.eval q f E stop = some (.ok (.int hi)) →
      ∃ t m', m <+: m' ∧ ∃ n, eval p n ([] :: R) (.binary sc "<" (.ident sx x) stop) m =
        some (.ok (.bool (decide (i < hi)), t), m') := by
    intro O i m E s hx hs
    have hc : Basic S (Γ.flatten.lookup ·) (.binary sc "<" (.ident sx x) stop) .bool :=
      .binary rfl hk (.var hΓ (by simp)) hb
    have he : Eval.eval q f E (.binary sc "<" (.ident sx x) stop) =
        some (.ok (.bool (decide (i < hi)))) := by
      eval_left
      simp only [BinOp.ofString?]
      rw [Eval.eval, hs]
      simp [Eval.evalIdent, hx, Eval.operate, Eval.binary, Core.Res.lift]
    obtain ⟨n, h⟩ := eval_agrees calls hc s.env
    rw [he] at h
    obtain ⟨⟨w, t⟩, m', h, hv, hm⟩ := h
    cases hv
    exact ⟨t, m', hm, n, h⟩
  intro d
  induction d with
  | zero =>
    intro O i m E hd s hx _ hs
    have hlt : ¬i < hi := by omega
    obtain ⟨u, m', hm, hc⟩ := test s hx hs
    simp only [hlt, decide_false] at hc
    refine run_shift ?_ 1 fun n => loop_eq n ..
    refine run_step Closed.stable (eval_mono _ _) (iteration_mono _ _ _ _) hc ⟨0, ?_⟩
    rw [upTo_end hlt]
    exact ⟨m', rfl, _, (s.grow hm).unblock blocks⟩
  | succ d ih =>
    intro O i m E hd s hx hir hst
    have hlt : i < hi := by omega
    obtain ⟨u, m₀, hm, htest⟩ := test s hx hst
    simp only [hlt, decide_true] at htest
    refine run_shift ?_ 1 fun n => loop_eq n ..
    refine run_step Closed.stable (eval_mono _ _) (iteration_mono _ _ _ _) htest ?_
    have s := s.grow hm
    obtain ⟨n₁, h₁⟩ := body s
    have hcl := h₁.leave (.refl _ _) ⟨m₀, s⟩
    rw [upTo_next hlt, whileLoop_cons q f _ hx hn hs]
    rw [eval_block] at h₁ hcl
    rw [leave_leave] at hcl
    simp only [iteration]
    have go := fun {P : Option (Except Panic Flow × Store) → Prop} (st : Stable P)
      {r : Flow × Env} {m₁ : Store}
      (h : exec p n₁ ([] :: R) body' m₀ = some (.ok r, m₁)) =>
      run_step st (exec_mono ([] :: R) body')
        (after_mono (p := p) ([] :: R) (.binary sc "<" (.ident sx x) stop) none
          body') ⟨n₁, h⟩
    rcases hx' : Eval.exec q f E ss with _ | ⟨E' | v | v | E' | E'⟩ <;> rw [hx'] at h₁ hcl
    · exact ⟨0, trivial⟩
    · obtain ⟨R', m₁, h₁, _⟩ := h₁
      obtain ⟨m₁', hcl, _, s₁⟩ := hcl
      obtain rfl : m₁ = m₁' := by simpa [map_apply, h₁] using hcl
      refine go Closed.stable h₁ ?_
      have hkeep := Proof.Bound.step_keep (Proof.Bound.step_drop
        (Proof.Bound.stmts_ok q f _ E ss E _ safe (Proof.Bound.keep_refl _ _) hx'))
      have hw : wrap64 (i + 1) = i + 1 := wrap64_eq (by unfold InRange at *; omega)
      have hst' : Eval.eval q f (E'.drop (E'.length - E.length)) stop = some (.ok (.int hi)) := by
        rw [← hst]
        exact (bound_congr hb hr hlen (fun n hn' => ((hkeep n).1 (by simp [hn'])).symm)
          fun n _ _ _ hn' => (hkeep n).2 (by simp [hn'])).symm
      have hnext : (E'.drop (E'.length - E.length)).lookup x = some (.int (i + 1)) := by
        obtain ⟨as, s₁', s₂', he, hsafe, _⟩ := whileForm_inv hf
        rw [he] at hx'
        exact body_next hsafe hx hw hx'
      refine run_step Closed.stable (y := fun _ => freshCopies ([] :: R))
        (fun _ => .refl _) (fun R' => next_mono R' _ _ _) ⟨0, by rw [fresh_empty]; rfl⟩ ?_
      refine run_step Closed.stable (Le.of_succ fun n => (grows p n).execInit _ _)
        (fun R' => Le.of_succ fun n => (grows p n).loop R' _ _ _) ⟨1, rfl⟩
        (ih (by omega) s₁ hnext (by unfold InRange at *; omega) hst')
    · obtain ⟨R', m₁, ws, h₁, hv⟩ := h₁
      exact go Closed.stable h₁ ⟨0, m₁, ws, rfl, hv⟩
    · obtain ⟨e, m₁, h₁, hp⟩ := h₁
      exact run_error ⟨n₁, h₁⟩ ⟨e, m₁, rfl, hp⟩
    · obtain ⟨R', m₁, h₁, _⟩ := h₁
      obtain ⟨m₁', hcl, _, s₁⟩ := hcl
      obtain rfl : m₁ = m₁' := by simpa [map_apply, h₁] using hcl
      exact go Closed.stable h₁ ⟨0, m₁, rfl, _, s₁.unblock blocks⟩
    · exact absurd hx' hc

end tolean.Go.Run
