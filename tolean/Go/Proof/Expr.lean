import tolean.Go.Translate.Pure
import tolean.Go.IR.Eval

/-!
The translation of an expression means what the expression means.

`expr_sound` states it for `translateExpr`: when the translator gives code
for an expression, and the code evaluates to a value in the IR's evaluator,
the interpreter gives the same value for the expression, unless a divisor of
the code is zero. Then the interpreter panics. The code divides without a
panic, as Lean does, and the statement that holds the expression tests the
divisors first (`Pure.guarded`). The two
environments must agree on every name, and the interpreter's must bind
exactly the names of the translator's scope, so that `true` is the
predeclared name and a call finds a function.

A call runs the body of a function, which is a statement, so this file takes
the agreement of calls as a hypothesis, `CallsAgree`. `Proof/Package.lean`
proves it.
-/
namespace tolean.Go.Proof

open tolean.Go tolean.Go.Syntax tolean.Go.Pure
open tolean.Go.Eval (Val Outcome BinOp)
open tolean.Core (Res)

/-! ### The translator's monad -/

section Monad

variable {ε α β : Type}

@[simp] theorem bind_ok {x : Except ε α} {f : α → Except ε β} {b : β} :
    (x >>= f) = .ok b ↔ ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x <;> simp [bind, Except.bind]

@[simp] theorem pure_ok {a b : α} : (pure a : Except ε α) = .ok b ↔ a = b := by
  simp [pure, Except.pure]

@[simp] theorem throw_ne_ok {e : ε} {a : α} : (throw e : Except ε α) ≠ .ok a := by
  simp [throw, throwThe, MonadExceptOf.throw]

@[simp] theorem reject_ne_ok {sp : Span} {r : String} {a : α} : reject sp r ≠ .ok a := by
  simp [reject]

theorem ite_ok {c : Prop} [Decidable c] {x y : Except ε α} {b : α} :
    (if c then x else y) = .ok b ↔ (c ∧ x = .ok b) ∨ (¬c ∧ y = .ok b) := by
  split <;> simp_all

end Monad

/-- Take apart a translator step that gave a value: each bind gives a value,
and each test that would refuse passed. -/
macro "tm_simp" " at " h:ident : tactic =>
  `(tactic| simp only [bind_ok, ite_ok, pure_bind, pure_ok, reject_ne_ok, throw_ne_ok, false_and,
    and_false, or_false, false_or, exists_false, exists_const, and_true, true_and, not_false_eq_true,
    not_true_eq_false, eq_self_iff_true, List.isEmpty_nil, Bool.false_eq_true, ↓reduceIte] at $h:ident)


/-! ### Environments and calls -/

/-- The interpreter's environment and the output's give every name the same
value. -/
def Agree (ρs ρo : Eval.Env) : Prop := ∀ n, ρs.lookup n = ρo.lookup n

/-- The interpreter binds exactly the names of the translator's scope. -/
def Scoped (env : Pure.Env) (ρ : Eval.Env) : Prop := ∀ n, (ρ.lookup n).isSome = env.has n

theorem Agree.refl (ρ : Eval.Env) : Agree ρ ρ := fun _ => rfl

/-- The functions of the output, as the IR's evaluator finds them. -/
abbrev Funcs := List (DeclRef × List String × IR.Body)

/-- A call of the function `f` of the program, as the interpreter runs it. -/
def callS (p : Eval.Ordered) (fuel : Nat) (f : String) (vs : List Val) : Res Val Val :=
  match fuel with
  | 0 => none
  | fuel + 1 =>
    match p.funcs.lookup f with
    | none => none
    | some (params, body) =>
      if params.length != vs.length then none
      else match Eval.execStmt p fuel (params.zip vs).reverse body with
        | some (.ret v) => .ok v
        | some (.panic x) => .fail x
        | _ => none

/-- A call of the function `ref` of the output, as the IR's evaluator runs
it. -/
def callO (fs : Funcs) (fuel : Nat) (ref : DeclRef) (vs : List Val) : Option Val :=
  match fuel with
  | 0 => none
  | fuel + 1 => do
    let (params, body) ← fs.lookup ref
    if params.length != vs.length then none
    match ← IR.Body.exec fs fuel (params.zip vs).reverse body with
    | .ret v => some v
    | _ => none

/-- A call of the function `ref` of the output, as `Body.bind` runs it: `.ok`
of the value it returns, or `.error` of its panic. -/
def callR (fs : Funcs) (fuel : Nat) (ref : DeclRef) (vs : List Val) : Option (Except Val Val) :=
  match fuel with
  | 0 => none
  | fuel + 1 => do
    let (params, body) ← fs.lookup ref
    if params.length != vs.length then none
    match ← IR.Body.exec fs fuel (params.zip vs).reverse body with
    | .ret v => some (.ok v)
    | .panic x => some (.error x)
    | _ => none

/-- Each call of the output that returns a value or panics is a call that
returns the same value or panics the same way in the interpreter. The interpreter
has no limit for `append`, because the output has none. -/
def CallsAgree (p : Eval.Ordered) (fs : Funcs) (fuel : Nat) : Prop :=
  p.lengthLimit = none ∧ ∀ f vs r, callR fs fuel ⟨"", f⟩ vs = some r → callS p fuel f vs = some r

theorem callR_of_callO {fs : Funcs} {fuel : Nat} {ref : DeclRef} {vs : List Val} {v : Val}
    (h : callO fs fuel ref vs = some v) : callR fs fuel ref vs = some (.ok v) := by
  cases fuel with
  | zero => simp [callO] at h
  | succ fuel =>
    simp only [callO] at h
    simp only [callR]
    cases hl : fs.lookup ref with
    | none => simp [hl] at h
    | some x =>
      obtain ⟨ps, b⟩ := x
      by_cases hlen : ps.length = vs.length
      · cases hex : IR.Body.exec fs fuel (ps.zip vs).reverse b with
        | none => simp [hl, hlen, hex] at h
        | some o => cases o <;> simp [hl, hlen, hex] at h ⊢; exact h
      · simp [hl, hlen] at h

theorem andThen_assoc {ε α β γ : Type} (x : Res ε α) (f : α → Res ε β) (g : β → Res ε γ) :
    (x.andThen f).andThen g = x.andThen fun a => (f a).andThen g := by
  rcases x with _ | _ | _ <;> rfl

theorem andThen_ok_right {ε α : Type} (x : Res ε α) : x.andThen (fun a => .ok a) = x := by
  rcases x with _ | _ | _ <;> rfl

/-- An operand that gives a value has no effect on the other one. -/
theorem both_ok {α β : Type} (late : Bool) (a : α) (y : Res Val β) :
    Eval.both late (Res.ok a) y = y.andThen fun b => Res.ok (a, b) := by
  cases late <;> rfl

theorem both_none {α β : Type} (late : Bool) (y : Res Val β) :
    Eval.both late (none : Res Val α) y = none := by
  cases late <;> rfl

theorem both_nil {α β : Type} (late : Bool) (x : Res Val α) (b : β) :
    Eval.both late x (Res.ok b) = x.andThen fun a => Res.ok (a, b) := by
  rcases x with _ | _ | _ <;> cases late <;> rfl

/-- The names of state in front of a call's arguments evaluate first, each
to its value. -/
theorem evalList_idents (p : Eval.Ordered) (fuel : Nat) (ρ : Eval.Env) (args : List Expr) :
    ∀ xs : List String, Eval.evalList p fuel ρ (xs.map (.ident default) ++ args) =
      (Eval.evalIdents p ρ xs).andThen fun ss =>
        (Eval.evalList p fuel ρ args).andThen fun vs => .ok (ss ++ vs)
  | [] => by
    simp only [List.map_nil, List.nil_append, Eval.evalIdents, Res.andThen_ok, List.nil_append]
    exact (andThen_ok_right _).symm
  | x :: xs => by
    simp only [List.map_cons, List.cons_append]
    rw [Eval.evalList, Eval.evalIdents, evalList_idents p fuel ρ args xs]
    have he : Eval.eval p fuel ρ (.ident default x) = Eval.evalIdent p ρ x := by rw [Eval.eval]
    rw [he]
    have hne : ∀ w, Eval.evalIdent p ρ x ≠ some (.error w) := by
      intro w hw
      unfold Eval.evalIdent at hw
      split at hw
      · cases hw
      · cases hg : Eval.global p x <;> rw [hg] at hw <;> cases hw
    rcases hi : Eval.evalIdent p ρ x with _ | w | v
    · rw [both_none]; rfl
    · exact absurd hi (hne w)
    · change (Eval.both _ (Res.ok v) _).andThen _ = _
      rw [both_ok]
      simp only [Res.andThen_ok, andThen_assoc, List.cons_append]

theorem eval_call (p : Eval.Ordered) (fuel : Nat) (ρ : Eval.Env) (sp sp' : Span) (f : String)
    (args : List Expr) (hb : Eval.builtin p f = none) :
    Eval.eval p fuel ρ (.call sp (.ident sp' f) args false) =
      if (ρ.lookup f).isSome then none
      else (Eval.evalList p fuel ρ (Eval.stateArgs p f args)).andThen (callS p fuel f) := by
  rw [Eval.eval]
  split
  · rfl
  · rw [hb]
    simp only
    rw [Eval.callFunc, Eval.stateArgs, evalList_idents, andThen_assoc]
    congr 1
    funext ss
    rw [andThen_assoc]
    rfl

theorem eval_method (p : Eval.Ordered) (fuel : Nat) (ρ : Eval.Env) (sp sp' : Span) (x : Expr)
    (m f : String) (args : List Expr) (hm : p.methods.lookup m = some f)
    (hs : p.stateful.contains f = false) (hw : p.writers.contains f = false)
    (hx : Eval.pkgName x = false) :
    Eval.eval p fuel ρ (.call sp (.selector sp' x m) args false) =
      (Eval.evalList p fuel ρ (x :: args)).andThen (callS p fuel f) := by
  have hw' : f ∉ p.writers := by simpa using hw
  have e1 : Eval.eval p fuel ρ (.call sp (.selector sp' x m) args false) =
      Eval.callFunc p fuel ρ f (x :: args) := by
    have hpc : Eval.pkgCall p ρ x m args = none := by
      cases x <;> simp_all [Eval.pkgCall, Eval.pkgName]
    rw [Eval.eval, hpc]
    simp [hm, hw']
  rw [e1, Eval.callFunc, Eval.stateNames, if_neg (by simpa using hs), Eval.evalIdents]
  rfl

theorem eval_errorsNew (p : Eval.Ordered) (fuel : Nat) (ρ : Eval.Env) (sp sp' xsp : Span)
    (a : Expr) (hl : ρ.lookup "errors" = none) (hi : p.imports.contains "errors" = true) :
    Eval.eval p fuel ρ (.call sp (.selector sp' (.ident xsp "errors") "New") [a] false) =
      (Eval.eval p fuel ρ a).andThen fun
        | .str s => .ok (.err (tolean.Go.errorsNew s))
        | _ => none := by
  have hpc : Eval.pkgCall p ρ (.ident xsp "errors") "New" [a] = some .errorsNew := by
    simpa [Eval.pkgCall, hl] using hi
  rw [Eval.eval, hpc]
  simp only [Eval.evalList, both_nil]
  rcases Eval.eval p fuel ρ a with _ | _ | w
  · rfl
  · rfl
  · cases w <;> rfl

theorem errorfFormat_eval {p : Eval.Ordered} {fuel : Nat} {ρ : Eval.Env} {f : Expr}
    (hf : Eval.errorfFormat f = true) : ∃ s, Eval.eval p fuel ρ f = some (.ok (.str s)) := by
  unfold Eval.errorfFormat at hf
  split at hf
  · next raw =>
    cases h : Eval.stringLit? raw with
    | none => simp [h] at hf
    | some s => exact ⟨s, by simp [Eval.eval, h, Res.lift]⟩
  · simp at hf

theorem eval_errorf (p : Eval.Ordered) (fuel : Nat) (ρ : Eval.Env) (sp sp' xsp : Span)
    (f a : Expr) (hl : ρ.lookup "fmt" = none) (hi : p.imports.contains "fmt" = true)
    (hf : Eval.errorfFormat f = true) :
    Eval.eval p fuel ρ (.call sp (.selector sp' (.ident xsp "fmt") "Errorf") [f, a] false) =
      (Eval.eval p fuel ρ a).andThen fun
        | .err e => .ok (.err (tolean.Go.errorf e))
        | _ => none := by
  have hpc : Eval.pkgCall p ρ (.ident xsp "fmt") "Errorf" [f, a] = some .errorf := by
    simpa [Eval.pkgCall, hl, hf] using hi
  obtain ⟨s, hs⟩ := errorfFormat_eval (p := p) (fuel := fuel) (ρ := ρ) hf
  rw [Eval.eval, hpc]
  simp only [Eval.evalList, both_nil, hs]
  change ((Eval.both _ (Res.ok _) _).andThen _).andThen _ = _
  rw [both_ok]
  rcases Eval.eval p fuel ρ a with _ | _ | w
  · rfl
  · rfl
  · cases w <;> rfl

theorem eval_builtin (p : Eval.Ordered) (fuel : Nat) (ρ : Eval.Env) (sp sp' : Span) (f : String)
    (a : Expr) {b : Eval.Builtin} (hb : Eval.builtin p f = some b) (hl : ρ.lookup f = none)
    (hap : b ≠ .append) (hmk : b ≠ .make) :
    Eval.eval p fuel ρ (.call sp (.ident sp' f) [a] false) =
      (Eval.eval p fuel ρ a).andThen fun x => Res.lift (Eval.applyBuiltin p.lengthLimit b x) := by
  rw [Eval.eval, hl, hb]
  cases b <;> first | rfl | contradiction

theorem eval_append (p : Eval.Ordered) (fuel : Nat) (ρ : Eval.Env) (sp sp' : Span) (f : String)
    (a : Expr) (es : List Expr) (hb : Eval.builtin p f = some .append) (hl : ρ.lookup f = none) :
    Eval.eval p fuel ρ (.call sp (.ident sp' f) (a :: es) false) =
      (Eval.both (p.late a) (Eval.eval p fuel ρ a) (Eval.evalList p fuel ρ es)).andThen fun (x, ws) =>
        Res.lift (Eval.appendVals p.lengthLimit x ws) := by
  rw [Eval.eval, hl, hb]
  rfl

theorem eval_make (p : Eval.Ordered) (fuel : Nat) (ρ : Eval.Env) (sp sp' tsp : Span) (f : String)
    (te : Expr) (sizes : List Expr) (hb : Eval.builtin p f = some .make) (hl : ρ.lookup f = none) :
    Eval.eval p fuel ρ (.call sp (.ident sp' f) (.sliceType tsp te :: sizes) false) =
      (Eval.evalList p fuel ρ sizes).andThen fun ns => Eval.makeSlice p te ns := by
  rw [Eval.eval, hl, hb]
  rfl

theorem out_call (fs : Funcs) (fuel : Nat) (ρ : Eval.Env) (ref : DeclRef) (args : List IR.Expr) :
    IR.Expr.eval fs fuel ρ (.call ref args) = (IR.Expr.evalList fs fuel ρ args).bind (callO fs fuel ref) := by
  rw [IR.Expr.eval]
  cases fuel <;> rfl

/-! ### The output's operations -/

variable {fs : Funcs} {fuel : Nat} {ρ : Eval.Env} {v : Val}

theorem out_wrap64 {a : IR.Expr} (h : IR.Expr.eval fs fuel ρ (.wrap64 a) = some v) :
    ∃ i, IR.Expr.eval fs fuel ρ a = some (.int i) ∧ v = .int (wrap64 i) := by
  simp only [IR.Expr.wrap64, IR.Expr.eval, IR.Expr.evalList] at h
  cases ha : IR.Expr.eval fs fuel ρ a with
  | none => simp [ha] at h
  | some w =>
    cases w <;> simp [ha, IR.ExprExt.apply] at h
    exact ⟨_, rfl, h.symm⟩

theorem out_append {a b : IR.Expr} (h : IR.Expr.eval fs fuel ρ (.append a b) = some v) :
    ∃ x y, IR.Expr.eval fs fuel ρ a = some (.str x) ∧ IR.Expr.eval fs fuel ρ b = some (.str y) ∧
      v = .str (x ++ y) := by
  simp only [IR.Expr.append, IR.Expr.eval, IR.Expr.evalList] at h
  cases ha : IR.Expr.eval fs fuel ρ a with
  | none => simp [ha] at h
  | some wa =>
    cases hb : IR.Expr.eval fs fuel ρ b with
    | none => simp [ha, hb] at h
    | some wb =>
      cases wa <;> cases wb <;> simp [ha, hb, IR.ExprExt.apply] at h
      exact ⟨_, _, rfl, rfl, h.symm⟩

/-- An operation of two arguments. -/
theorem out_ext2 {op : IR.ExprExt} {a b : IR.Expr} (h : IR.Expr.eval fs fuel ρ (.ext op [a, b]) = some v) :
    ∃ x y, IR.Expr.eval fs fuel ρ a = some x ∧ IR.Expr.eval fs fuel ρ b = some y ∧
      op.apply [x, y] = some v := by
  simp only [IR.Expr.eval, IR.Expr.evalList] at h
  cases ha : IR.Expr.eval fs fuel ρ a with
  | none => simp [ha] at h
  | some wa =>
    cases hb : IR.Expr.eval fs fuel ρ b with
    | none => simp [ha, hb] at h
    | some wb => simp [ha, hb] at h; exact ⟨_, _, rfl, rfl, h⟩

/-- An operation of three arguments. -/
theorem out_ext3 {op : IR.ExprExt} {a b c : IR.Expr}
    (h : IR.Expr.eval fs fuel ρ (.ext op [a, b, c]) = some v) :
    ∃ x y z, IR.Expr.eval fs fuel ρ a = some x ∧ IR.Expr.eval fs fuel ρ b = some y ∧
      IR.Expr.eval fs fuel ρ c = some z ∧ op.apply [x, y, z] = some v := by
  simp only [IR.Expr.eval, IR.Expr.evalList] at h
  cases ha : IR.Expr.eval fs fuel ρ a with
  | none => simp [ha] at h
  | some wa =>
    cases hb : IR.Expr.eval fs fuel ρ b with
    | none => simp [ha, hb] at h
    | some wb =>
      cases hc : IR.Expr.eval fs fuel ρ c with
      | none => simp [ha, hb, hc] at h
      | some wc => simp [ha, hb, hc] at h; exact ⟨_, _, _, rfl, rfl, rfl, h⟩

/-- An operation of one argument. -/
theorem out_ext1 {op : IR.ExprExt} {a : IR.Expr} (h : IR.Expr.eval fs fuel ρ (.ext op [a]) = some v) :
    ∃ x, IR.Expr.eval fs fuel ρ a = some x ∧ op.apply [x] = some v := by
  simp only [IR.Expr.eval, IR.Expr.evalList] at h
  cases ha : IR.Expr.eval fs fuel ρ a with
  | none => simp [ha] at h
  | some wa => simp [ha] at h; exact ⟨_, rfl, h⟩

/-- `Go.isNil x` on an error. -/
theorem out_isNil {x : IR.Expr} (h : IR.Expr.eval fs fuel ρ (.ext .isNil [x]) = some v) :
    ∃ e, IR.Expr.eval fs fuel ρ x = some (.err e) ∧ v = .bool (tolean.Go.isNil e) := by
  obtain ⟨w, hw, hap⟩ := out_ext1 h
  cases w <;> simp [IR.ExprExt.apply] at hap
  exact ⟨_, hw, hap.symm⟩

theorem errNil_eval : IR.Expr.eval fs fuel ρ (.ext .errNil []) = some (.err none) := by
  simp [IR.Expr.eval, IR.Expr.evalList, IR.ExprExt.apply]

theorem nilOther_cases {a b x : IR.Expr} (h : nilOther a b = some x) :
    (a = .ext .errNil [] ∧ x = b) ∨ (b = .ext .errNil [] ∧ x = a) := by
  unfold nilOther at h
  split at h <;> simp_all

theorem out_neg {a : IR.Expr} (h : IR.Expr.eval fs fuel ρ (.neg a) = some v) :
    ∃ i, IR.Expr.eval fs fuel ρ a = some (.int i) ∧ v = .int (-i) := by
  simp only [IR.Expr.eval] at h
  cases ha : IR.Expr.eval fs fuel ρ a with
  | none => simp [ha] at h
  | some w => cases w <;> simp [ha] at h; exact ⟨_, rfl, h.symm⟩

theorem out_not {a : IR.Expr} (h : IR.Expr.eval fs fuel ρ (.not a) = some v) :
    ∃ b, IR.Expr.eval fs fuel ρ a = some (.bool b) ∧ v = .bool !b := by
  simp only [IR.Expr.eval] at h
  cases ha : IR.Expr.eval fs fuel ρ a with
  | none => simp [ha] at h
  | some w => cases w <;> simp [ha] at h; exact ⟨_, rfl, h.symm⟩

theorem out_intOp {op : tolean.IR.IntOp} {a b : IR.Expr}
    (h : IR.Expr.eval fs fuel ρ (.intOp op a b) = some v) :
    ∃ x y, IR.Expr.eval fs fuel ρ a = some (.int x) ∧ IR.Expr.eval fs fuel ρ b = some (.int y) ∧
      v = .int (op.apply x y) := by
  simp only [IR.Expr.eval] at h
  cases ha : IR.Expr.eval fs fuel ρ a with
  | none => simp [ha] at h
  | some wa =>
    cases hb : IR.Expr.eval fs fuel ρ b with
    | none => cases wa <;> simp [ha, hb] at h
    | some wb => cases wa <;> cases wb <;> simp [ha, hb] at h; exact ⟨_, _, rfl, rfl, h.symm⟩

theorem out_order {op : tolean.IR.Order} {a b : IR.Expr}
    (h : IR.Expr.eval fs fuel ρ (.order op a b) = some v) :
    ∃ x y, IR.Expr.eval fs fuel ρ a = some (.int x) ∧ IR.Expr.eval fs fuel ρ b = some (.int y) ∧
      v = .bool (op.apply x y) := by
  simp only [IR.Expr.eval] at h
  cases ha : IR.Expr.eval fs fuel ρ a with
  | none => simp [ha] at h
  | some wa =>
    cases hb : IR.Expr.eval fs fuel ρ b with
    | none => cases wa <;> simp [ha, hb] at h
    | some wb => cases wa <;> cases wb <;> simp [ha, hb] at h; exact ⟨_, _, rfl, rfl, h.symm⟩

theorem out_division {op : tolean.IR.Division} {a b : IR.Expr}
    (h : IR.Expr.eval fs fuel ρ (.division op a b) = some v) :
    ∃ x y, IR.Expr.eval fs fuel ρ a = some (.int x) ∧ IR.Expr.eval fs fuel ρ b = some (.int y) ∧
      v = .int (op.apply x y) := by
  simp only [IR.Expr.eval] at h
  cases ha : IR.Expr.eval fs fuel ρ a with
  | none => simp [ha] at h
  | some wa =>
    cases hb : IR.Expr.eval fs fuel ρ b with
    | none => cases wa <;> simp [ha, hb] at h
    | some wb => cases wa <;> cases wb <;> simp [ha, hb] at h; exact ⟨_, _, rfl, rfl, h.symm⟩

theorem out_eq {a b : IR.Expr} (h : IR.Expr.eval fs fuel ρ (.eq a b) = some v) :
    ∃ x y r, IR.Expr.eval fs fuel ρ a = some x ∧ IR.Expr.eval fs fuel ρ b = some y ∧
      Eval.eqVal x y = some r ∧ v = .bool r := by
  simp only [IR.Expr.eval] at h
  cases ha : IR.Expr.eval fs fuel ρ a with
  | none => simp [ha] at h
  | some wa =>
    cases hb : IR.Expr.eval fs fuel ρ b with
    | none => simp [ha, hb] at h
    | some wb =>
      cases he : Eval.eqVal wa wb with
      | none => simp [ha, hb, he] at h
      | some r => simp [ha, hb, he] at h; exact ⟨_, _, _, rfl, rfl, he, h.symm⟩

theorem out_ne {a b : IR.Expr} (h : IR.Expr.eval fs fuel ρ (.ne a b) = some v) :
    ∃ x y r, IR.Expr.eval fs fuel ρ a = some x ∧ IR.Expr.eval fs fuel ρ b = some y ∧
      Eval.eqVal x y = some r ∧ v = .bool !r := by
  simp only [IR.Expr.eval] at h
  cases ha : IR.Expr.eval fs fuel ρ a with
  | none => simp [ha] at h
  | some wa =>
    cases hb : IR.Expr.eval fs fuel ρ b with
    | none => simp [ha, hb] at h
    | some wb =>
      cases he : Eval.eqVal wa wb with
      | none => simp [ha, hb, he] at h
      | some r => simp [ha, hb, he] at h; exact ⟨_, _, _, rfl, rfl, he, h.symm⟩

theorem out_and {a b : IR.Expr} (h : IR.Expr.eval fs fuel ρ (.and a b) = some v) :
    ∃ x y, IR.Expr.eval fs fuel ρ a = some (.bool x) ∧ IR.Expr.eval fs fuel ρ b = some (.bool y) ∧
      v = .bool (x && y) := by
  simp only [IR.Expr.eval] at h
  cases ha : IR.Expr.eval fs fuel ρ a with
  | none => simp [ha] at h
  | some wa =>
    cases hb : IR.Expr.eval fs fuel ρ b with
    | none => cases wa <;> simp [ha, hb] at h
    | some wb => cases wa <;> cases wb <;> simp [ha, hb] at h; exact ⟨_, _, rfl, rfl, h.symm⟩

theorem out_or {a b : IR.Expr} (h : IR.Expr.eval fs fuel ρ (.or a b) = some v) :
    ∃ x y, IR.Expr.eval fs fuel ρ a = some (.bool x) ∧ IR.Expr.eval fs fuel ρ b = some (.bool y) ∧
      v = .bool (x || y) := by
  simp only [IR.Expr.eval] at h
  cases ha : IR.Expr.eval fs fuel ρ a with
  | none => simp [ha] at h
  | some wa =>
    cases hb : IR.Expr.eval fs fuel ρ b with
    | none => cases wa <;> simp [ha, hb] at h
    | some wb => cases wa <;> cases wb <;> simp [ha, hb] at h; exact ⟨_, _, rfl, rfl, h.symm⟩

theorem out_decide {a : IR.Expr} : IR.Expr.eval fs fuel ρ (.decide a) = IR.Expr.eval fs fuel ρ a := by
  simp [IR.Expr.eval]

/-! ### Divisors -/

/-- `d` is a value of the check `k`: an integer when `k` is a divisor, and
otherwise the result of the test of an index, whose panic has the kind of `k`. -/
def CheckVal (k : IR.Expr) (d : Val) : Prop :=
  (∃ i, d = .int i ∧ kindOf k = .divideByZero) ∨ ∃ m, d = .fault m ∧ ∀ x, m = some x → x = kindOf k

/-- `ds` are values of the checks `ks`, in the same order. -/
def CheckVals : List IR.Expr → List Val → Prop
  | [], [] => True
  | k :: ks, d :: ds => CheckVal k d ∧ CheckVals ks ds
  | _, _ => False

/-- The panic that a check with the value `d` causes: a divisor panics when it
is zero, and the test of an index when it finds a panic. -/
def fault : Val → Option Val
  | .int i => if i = 0 then some Eval.divideByZero else none
  | .fault m => m.map .panic
  | .str _ | .bool _ | .strct _ => none
  | .pair .. | .slice _ | .err _ => none

/-- The panic of the first check of `ds` that fails. -/
def firstFault : List Val → Option Val
  | [] => none
  | d :: ds => (fault d).or (firstFault ds)

/-- What the interpreter gives for an expression whose code has the value
`v`, when the checks of the code have the values `ds`: the panic of the first
check that fails, and `v` when none does. -/
def outcome {α : Type} (ds : List Val) (v : α) : Except Val α :=
  match firstFault ds with
  | some x => .error x
  | none => .ok v

theorem checkVals_nil : CheckVals [] [] := trivial

theorem checkVals_append : ∀ {ka kb : List IR.Expr} {a b : List Val}, CheckVals ka a → CheckVals kb b →
    CheckVals (ka ++ kb) (a ++ b)
  | [], _, [], _, _, hb => hb
  | _ :: _, _, _ :: _, _, ha, hb => ⟨ha.1, checkVals_append ha.2 hb⟩
  | [], _, _ :: _, _, ha, _ => ha.elim
  | _ :: _, _, [], _, ha, _ => ha.elim

/-- A code with an integer value is a divisor rather than the test of an index. -/
theorem kindOf_int {k : IR.Expr} {i : Int} (h : IR.Expr.eval fs fuel ρ k = some (.int i)) :
    kindOf k = .divideByZero := by
  unfold kindOf
  split
  all_goals first
    | rfl
    | (simp only [IR.Expr.eval, Option.bind_eq_bind] at h
       cases hs : IR.Expr.evalList fs fuel ρ ‹_› <;> simp only [hs, Option.bind_none, Option.bind_some, reduceCtorEq] at h
       unfold IR.ExprExt.apply at h
       split at h <;> simp_all)

theorem checkVals_int {k : IR.Expr} {i : Int} (h : IR.Expr.eval fs fuel ρ k = some (.int i)) :
    CheckVals [k] [.int i] := ⟨.inl ⟨i, rfl, kindOf_int h⟩, trivial⟩

theorem checkVals_index (args : List IR.Expr) (s : String) (i : Int) :
    CheckVals [.ext .indexFault args] [.fault (indexFault s i)] :=
  ⟨.inr ⟨_, rfl, fun x h => by unfold indexFault at h; split at h <;> cases h; rfl⟩, trivial⟩

theorem checkVals_slice (args : List IR.Expr) (vs : List Val) (i : Int) :
    CheckVals [.ext .sliceFault args] [.fault (sliceFault vs i)] :=
  ⟨.inr ⟨_, rfl, fun x h => by unfold sliceFault at h; split at h <;> cases h; rfl⟩, trivial⟩

theorem checkVals_from (args : List IR.Expr) (vs : List Val) (a : Int) :
    CheckVals [.ext .sliceFromFault args] [.fault (sliceFromFault vs a)] :=
  ⟨.inr ⟨_, rfl, fun x h => by unfold sliceFromFault at h; split at h <;> cases h; rfl⟩, trivial⟩

/-- A check that fails gives a panic of its kind. -/
theorem checkVals_first : ∀ {ks : List IR.Expr} {ds : List Val} {v : Val}, CheckVals ks ds →
    firstFault ds = some v → ∃ k ∈ ks, v = .panic (kindOf k)
  | [], [], _, _, h => by simp [firstFault] at h
  | k :: ks, d :: ds, v, hc, h => by
    simp only [firstFault] at h
    cases hd : fault d with
    | none =>
      rw [hd, Option.none_or] at h
      obtain ⟨k', hk', hv⟩ := checkVals_first hc.2 h
      exact ⟨k', List.mem_cons_of_mem _ hk', hv⟩
    | some w =>
      rw [hd, Option.some_or] at h
      cases h
      refine ⟨k, List.mem_cons_self, ?_⟩
      rcases hc.1 with ⟨i, rfl, hk⟩ | ⟨m, rfl, hm⟩
      · simp only [fault] at hd
        split at hd <;> cases hd
        rw [hk]; rfl
      · cases m with
        | none => simp [fault] at hd
        | some x => simp only [fault, Option.map_some, Option.some.injEq] at hd; rw [← hd, hm x rfl]
  | [], _ :: _, _, hc, _ => hc.elim
  | _ :: _, [], _, hc, _ => hc.elim

theorem firstFault_append : ∀ (a b : List Val), firstFault (a ++ b) = (firstFault a).or (firstFault b)
  | [], b => by simp [firstFault]
  | d :: a, b => by
    simp only [List.cons_append, firstFault, firstFault_append a b, Option.or_assoc]

theorem outcome_nil {α : Type} (v : α) : outcome [] v = .ok v := by simp [outcome, firstFault]

/-- The sizes that the translator accepts make an empty slice. -/
theorem make_sizes (p : Eval.Ordered) (fuel : Nat) (ρ : Eval.Env) (te : Expr) {sizes : List Expr}
    (h : sizesOK sizes = true) :
    ((Eval.evalList p fuel ρ sizes).andThen fun ns => Eval.makeSlice p te ns) =
      some (outcome [] (.slice [])) := by
  unfold sizesOK at h
  split at h
  · simp only [beq_iff_eq] at h
    simp [Eval.evalList, both_nil, Eval.eval, h, Res.lift, Res.andThen, Eval.makeSlice, outcome_nil]
  · next rc =>
    simp only [smallLit, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨h0, hc⟩ := h
    cases hk : Eval.intLit? rc with
    | none => simp [hk] at hc
    | some k =>
      simp only [hk, decide_eq_true_eq] at hc
      have : ¬ k < 0 := by omega
      have hb : ∀ (late : Bool) (a : Val) (y : Res Val (List Val)),
          Eval.both late (some (.ok a)) y = y.andThen fun b => Res.ok (a, b) := both_ok
      simp [Eval.evalList, hb, Eval.eval, h0, hk, Res.lift, Res.andThen, Eval.makeSlice, outcome_nil, this]
  · simp at h


theorem andThen_outcome {α β : Type} (ds : List Val) (a : α) (f : α → Res Val β) :
    Res.andThen (some (outcome ds a)) f =
      match firstFault ds with
      | some x => some (.error x)
      | none => f a := by
  unfold outcome
  split <;> rfl

theorem outcome_some {α : Type} (ds : List Val) (v : α) :
    (match firstFault ds with
      | some x => some (.error x)
      | none => some (.ok v)) = some (outcome ds v) := by
  unfold outcome
  split <;> rfl

/-- Two steps, each with its checks, are one step with the checks of both. -/
theorem outcome_bind {α β : Type} (da db : List Val) (a : α) (f : α → β) :
    Res.andThen (some (outcome da a)) (fun x => some (outcome db (f x))) =
      some (outcome (da ++ db) (f a)) := by
  unfold outcome
  rw [firstFault_append]
  cases firstFault da <;> cases firstFault db <;> rfl

/-- A step with its checks, then a step that gives a value with its own. -/
theorem outcome_then {α β : Type} {da db : List Val} {a : α} {w : β} {g : α → Res Val β}
    (hg : g a = some (outcome db w)) :
    Res.andThen (some (outcome da a)) g = some (outcome (da ++ db) w) := by
  unfold outcome at *
  rw [firstFault_append]
  cases firstFault da with
  | some x => rfl
  | none => simpa using hg

/-- Two operands whose checks `commute` give the same value or the same panic
in both orders. -/
theorem both_outcome {α β : Type} {ka kb : List IR.Expr} {da db : List Val} {late : Bool}
    (hk : late = true → commute ka kb = true) (ha : CheckVals ka da) (hb : CheckVals kb db) (a : α) (b : β) :
    Eval.both late (some (outcome da a)) (some (outcome db b)) = some (outcome (da ++ db) (a, b)) := by
  cases late with
  | false =>
    unfold Eval.both outcome
    rw [firstFault_append]
    cases firstFault da <;> cases firstFault db <;> rfl
  | true =>
  replace hk := hk rfl
  have hsame : ∀ v w, firstFault da = some v → firstFault db = some w → v = w := by
    intro v w hv hw
    obtain ⟨x, hx, rfl⟩ := checkVals_first ha hv
    obtain ⟨y, hy, rfl⟩ := checkVals_first hb hw
    simp only [commute, Bool.or_eq_true, List.isEmpty_iff, List.all_eq_true, beq_iff_eq] at hk
    rcases hk with (rfl | rfl) | hk
    · cases hx
    · cases hy
    · rw [hk x hx y hy]
  unfold Eval.both outcome
  rw [firstFault_append]
  cases hda : firstFault da <;> cases hdb : firstFault db <;> try rfl
  rw [hsame _ _ hda hdb]; rfl

theorem outcome_map {α β : Type} (d : List Val) (a : α) (f : α → β) :
    Res.andThen (some (outcome d a)) (fun x => Res.ok (f x)) = some (outcome d (f a)) := by
  unfold outcome
  cases firstFault d <;> rfl

/-- `s[i]` gives the byte at `i`, unless the test of the index fails. -/
theorem index_outcome (s : String) (i : Int) :
    Eval.indexString (.str s) (.int i) = some (outcome [.fault (indexFault s i)] (.int (byteAt s i))) := by
  have hlen : byteLen s = ((Eval.strBytes s).length : Int) := by rw [byteLen_eq]; rfl
  unfold Eval.indexString outcome indexFault
  by_cases hb : 0 ≤ i ∧ i.toNat < (Eval.strBytes s).length
  · have hb' : 0 ≤ i ∧ i < byteLen s := by rw [hlen]; omega
    simp only [hb, hb', firstFault, fault, Option.or_none, Option.map]
    have h2 : i.toNat < s.toByteArray.toList.length := hb.2
    simp [byteAt, bytes, Eval.strBytes, List.getElem?_eq_getElem h2]
  · have hb' : ¬ (0 ≤ i ∧ i < byteLen s) := by rw [hlen]; omega
    simp only [hb, hb', dite_false, if_false, firstFault, fault, Option.or_none, Option.map]

/-- `xs[i]` on a slice gives the element at `i`, unless the test of the index
fails. -/
theorem slice_outcome (vs : List Val) (i : Int) (z : Val) :
    Eval.indexString (.slice vs) (.int i) =
      some (outcome [.fault (sliceFault vs i)] (sliceAt vs i z)) := by
  unfold Eval.indexString outcome sliceFault
  by_cases hb : 0 ≤ i ∧ i.toNat < vs.length
  · have hb' : 0 ≤ i ∧ i < sliceLen vs := by unfold sliceLen; omega
    simp only [hb, hb', firstFault, fault, Option.or_none, Option.map]
    simp [sliceAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb.2]
  · have hb' : ¬ (0 ≤ i ∧ i < sliceLen vs) := by unfold sliceLen; omega
    simp only [hb, hb', dite_false, if_false, firstFault, fault, Option.or_none, Option.map]

/-- `xs[a:]` on a slice gives the elements from `a` on, unless the test of
the bound fails. -/
theorem sliceFrom_outcome (vs : List Val) (a : Int) :
    Eval.sliceFromVal (.slice vs) (.int a) =
      some (outcome [.fault (sliceFromFault vs a)] (Val.slice (sliceFrom vs a))) := by
  unfold Eval.sliceFromVal outcome sliceFromFault
  by_cases hb : 0 ≤ a ∧ a.toNat ≤ vs.length
  · have hb' : 0 ≤ a ∧ a ≤ sliceLen vs := by unfold sliceLen; omega
    simp only [hb, hb', and_self, if_true, firstFault, fault, Option.or_none, Option.map]
    simp [sliceFrom]
  · have hb' : ¬ (0 ≤ a ∧ a ≤ sliceLen vs) := by unfold sliceLen; omega
    simp only [hb, hb', if_false, firstFault, fault, Option.or_none, Option.map]

theorem outcome_eq_ok {α : Type} {ds : List Val} {v u : α} (h : outcome ds v = .ok u) : v = u := by
  unfold outcome at h
  split at h
  · cases h
  · injection h

theorem evalList_append {ρ : Eval.Env} :
    ∀ {a b : List IR.Expr} {da db : List Val}, IR.Expr.evalList fs fuel ρ a = some da →
      IR.Expr.evalList fs fuel ρ b = some db → IR.Expr.evalList fs fuel ρ (a ++ b) = some (da ++ db)
  | [], b, da, db, ha, hb => by
    simp only [IR.Expr.evalList, Option.some.injEq] at ha
    subst ha
    simpa using hb
  | e :: es, b, da, db, ha, hb => by
    simp only [IR.Expr.evalList] at ha
    cases he : IR.Expr.eval fs fuel ρ e with
    | none => simp [he] at ha
    | some w =>
      cases hes : IR.Expr.evalList fs fuel ρ es with
      | none => simp [he, hes] at ha
      | some ws =>
        simp only [he, hes, Option.pure_def, Option.bind_eq_bind, Option.bind_some,
          Option.some.injEq] at ha
        subst ha
        simp [IR.Expr.evalList, he, evalList_append hes hb]

theorem evalList_single {ρ : Eval.Env} {d : IR.Expr} {w : Val}
    (h : IR.Expr.eval fs fuel ρ d = some w) : IR.Expr.evalList fs fuel ρ [d] = some [w] := by
  simp [IR.Expr.evalList, h]

theorem evalList_nil {ρ : Eval.Env} : IR.Expr.evalList fs fuel ρ [] = some [] := by
  simp [IR.Expr.evalList]

/-- The divisor that the output tests, when it is not a literal other than
zero. -/
theorem tested_eval {ρ : Eval.Env} {b : IR.Expr} {y : Int}
    (hy : IR.Expr.eval fs fuel ρ b = some (.int y)) :
    ∃ ks, IR.Expr.evalList fs fuel ρ (tested b) = some ks ∧ CheckVals (tested b) ks ∧
      firstFault ks = if y = 0 then some Eval.divideByZero else none := by
  unfold tested
  split
  · next n =>
    simp only [IR.Expr.eval, Option.some.injEq, Val.int.injEq] at hy
    subst hy
    split
    · next h0 => exact ⟨[.int n], evalList_single (by simp [IR.Expr.eval]), checkVals_int (fs := fs) (fuel := fuel) (ρ := ρ) (by simp [IR.Expr.eval]),
        by simp [h0, firstFault, fault]⟩
    · exact ⟨[], evalList_nil, checkVals_nil, by simp [*, firstFault]⟩
  · exact ⟨[.int y], evalList_single hy, checkVals_int hy, by
      by_cases h0 : y = 0 <;> simp [h0, firstFault, fault]⟩

/-- The divisors of the code of a binary operator, from those of its
operands. -/
theorem divisors_pair (ds : List Val) {ρ : Eval.Env} {a b : IR.Expr} {da db : List Val}
    (ha : IR.Expr.evalList fs fuel ρ (divisors a) = some da) (hia : CheckVals (divisors a) da)
    (hb : IR.Expr.evalList fs fuel ρ (divisors b) = some db) (hib : CheckVals (divisors b) db)
    (hds : ds = da ++ db) :
    IR.Expr.evalList fs fuel ρ (divisors a ++ divisors b) = some ds ∧
      CheckVals (divisors a ++ divisors b) ds := by
  subst hds
  exact ⟨evalList_append ha hb, checkVals_append hia hib⟩

/-! ### Operators -/

/-- What the interpreter gives for `l op r`, from what it gives for `l` and
`r`. `&&` and `||` look at `r` only when `l` does not decide. -/
def binaryRes (o : BinOp) (late : Bool) (x y : Res Val Val) : Res Val Val :=
  match o with
  | .land =>
    x.andThen fun
      | .bool true => y.andThen fun
        | .bool b => .ok (.bool b)
        | _ => none
      | .bool false => .ok (.bool false)
      | _ => none
  | .lor =>
    x.andThen fun
      | .bool true => .ok (.bool true)
      | .bool false => y.andThen fun
        | .bool b => .ok (.bool b)
        | _ => none
      | _ => none
  | o => (Eval.both late x y).andThen fun (a, b) => Eval.operate o a b

theorem eval_binary {p : Eval.Ordered} {ρ : Eval.Env} {sp : Span} {op : String} {o : BinOp}
    {l r : Expr} (ho : BinOp.of op = some o) :
    Eval.eval p fuel ρ (.binary sp op l r) =
      binaryRes o (op != Eval.caseEq && p.late l) (Eval.eval p fuel ρ l) (Eval.eval p fuel ρ r) := by
  rw [Eval.eval, ho]
  cases o <;> rfl

/-- Every operator but `&&` and `||` evaluates both operands, then applies
`operate`. -/
theorem binaryRes_strict {o : BinOp} (hl : o ≠ .land) (hr : o ≠ .lor) (late : Bool) (x y : Res Val Val) :
    binaryRes o late x y = (Eval.both late x y).andThen fun (a, b) => Eval.operate o a b := by
  cases o <;> first | rfl | exact absurd rfl hl | exact absurd rfl hr

theorem operate_binary {o : BinOp} (hq : o ≠ .quo) (hr : o ≠ .rem) (a b : Val) :
    Eval.operate o a b = Res.lift (Eval.binary o a b) := by
  cases o <;> first | exact absurd rfl hq | exact absurd rfl hr | (cases a <;> cases b <;> rfl)

variable {sp : Span} {a b c : IR.Expr} {ta tb t : Ty}

/-- The conclusion of `translateBinary_out`: once the operands' divisors have
values, so do the result's, and the interpreter's `binaryRes` gives what the
result's code gives, or the panic. -/
def BinaryOut (fs : Funcs) (fuel : Nat) (ρ : Eval.Env) (o : BinOp) (a b c : IR.Expr)
    (va vb v : Val) : Prop :=
  ∀ da db, IR.Expr.evalList fs fuel ρ (divisors a) = some da → CheckVals (divisors a) da →
    IR.Expr.evalList fs fuel ρ (divisors b) = some db → CheckVals (divisors b) db →
    ∃ ds, IR.Expr.evalList fs fuel ρ (divisors c) = some ds ∧ CheckVals (divisors c) ds ∧
      ∀ late, (late = true → commute (divisors a) (divisors b) = true) → binaryRes o late (some (outcome da va)) (some (outcome db vb)) = some (outcome ds v)

/-- A strict operator whose code divides by nothing new and whose value is
what `binary` gives. -/
theorem binaryOut_plain {o : BinOp} (hl : o ≠ .land) (hr : o ≠ .lor) (hq : o ≠ .quo)
    (hm : o ≠ .rem) {va vb : Val} (hbin : Eval.binary o va vb = some v)
    (hdiv : divisors c = divisors a ++ divisors b) :
    BinaryOut fs fuel ρ o a b c va vb v := by
  intro da db ha hia hb hib
  refine ⟨da ++ db, by rw [hdiv]; exact evalList_append ha hb, by rw [hdiv]; exact checkVals_append hia hib,
    fun late hk => ?_⟩
  rw [binaryRes_strict hl hr, both_outcome hk hia hib]
  simp only [operate_binary hq hm]
  unfold outcome
  cases firstFault (da ++ db) <;> simp [hbin]

theorem arith_out {op : tolean.IR.IntOp} (h : arith sp op a ta b tb = .ok (c, t))
    (hv : IR.Expr.eval fs fuel ρ c = some v) :
    ∃ x y, IR.Expr.eval fs fuel ρ a = some (.int x) ∧ IR.Expr.eval fs fuel ρ b = some (.int y) ∧
      v = .int (wrap64 (op.apply x y)) ∧ divisors c = divisors a ++ divisors b := by
  unfold arith at h
  split at h
  · split at h
    · simp only [pure_ok, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      obtain ⟨i, hi, rfl⟩ := out_wrap64 hv
      obtain ⟨x, y, hx, hy, hxy⟩ := out_intOp hi
      cases hxy
      exact ⟨x, y, hx, hy, rfl, by simp [divisors, divisors.divisorsList]⟩
    · exact absurd h reject_ne_ok
  · exact absurd h reject_ne_ok

/-- The operator of the interpreter for an order. -/
def orderOp : tolean.IR.Order → BinOp
  | .lt => .lt
  | .le => .le
  | .gt => .gt
  | .ge => .ge

theorem compare_out {op : tolean.IR.Order} (h : Pure.compare sp op a ta b tb = .ok (c, t))
    (hv : IR.Expr.eval fs fuel ρ c = some v) :
    ∃ x y, IR.Expr.eval fs fuel ρ a = some x ∧ IR.Expr.eval fs fuel ρ b = some y ∧
      Eval.binary (orderOp op) x y = some v ∧ divisors c = divisors a ++ divisors b := by
  unfold Pure.compare at h
  split at h
  · simp only [pure_ok, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    obtain ⟨x, y, hx, hy, happ⟩ := out_ext2 hv
    refine ⟨x, y, hx, hy, ?_, by cases op <;> simp [strOrder, divisors, divisors.divisorsList]⟩
    cases op <;> cases x <;> cases y <;>
      simp_all [strOrder, IR.ExprExt.apply, orderOp, Eval.binary, strLt, strLe, strGt, strGe,
        Eval.strBytes, bytes]
  · split at h
    · split at h
      · simp only [pure_ok, Prod.mk.injEq] at h
        obtain ⟨rfl, -⟩ := h
        rw [out_decide] at hv
        obtain ⟨x, y, hx, hy, rfl⟩ := out_order hv
        exact ⟨_, _, hx, hy, by cases op <;> simp [orderOp, Eval.binary, tolean.IR.Order.apply],
          by simp [divisors]⟩
      · exact absurd h reject_ne_ok
    · exact absurd h reject_ne_ok

/-- `a / b` and `a % b`: the code divides by `b` too, and the interpreter
panics when `b` is zero. -/
theorem divide_out {op : tolean.IR.Division} {o : BinOp}
    (ho : o = (match op with | .tdiv => .quo | .tmod => .rem))
    (h : divide sp op a ta b tb = .ok (c, t)) (hv : IR.Expr.eval fs fuel ρ c = some v) :
    ∃ va vb, IR.Expr.eval fs fuel ρ a = some va ∧ IR.Expr.eval fs fuel ρ b = some vb ∧
      BinaryOut fs fuel ρ o a b c va vb v := by
  unfold divide at h
  split at h
  · split at h
    · exact absurd h reject_ne_ok
    · split at h
      · exact absurd h reject_ne_ok
      · cases op with
        | tdiv =>
          simp only [pure_ok, Prod.mk.injEq] at h
          obtain ⟨rfl, -⟩ := h
          obtain ⟨i, hi, rfl⟩ := out_wrap64 hv
          obtain ⟨x, y, hx, hy, hxy⟩ := out_division hi
          cases hxy
          subst ho
          refine ⟨_, _, hx, hy, fun da db ha hia hb hib => ?_⟩
          obtain ⟨ks, hks, hik, hiff⟩ := tested_eval hy
          refine ⟨da ++ db ++ ks ++ [], ?_, ?_, fun late hk => ?_⟩
          · simp only [divisors, divisors.divisorsList]
            exact evalList_append (evalList_append (evalList_append ha hb) hks) evalList_nil
          · simp only [divisors, divisors.divisorsList]
            exact checkVals_append (checkVals_append (checkVals_append hia hib) hik) checkVals_nil
          · simp only [binaryRes, Eval.operate, both_outcome hk hia hib]
            unfold outcome
            simp only [firstFault_append, hiff, firstFault, Option.or_none]
            cases firstFault da <;> cases firstFault db <;> by_cases h3 : y = 0 <;>
              simp [h3, tolean.IR.Division.apply]
        | tmod =>
          simp only [pure_ok, Prod.mk.injEq] at h
          obtain ⟨rfl, -⟩ := h
          obtain ⟨x, y, hx, hy, rfl⟩ := out_division hv
          subst ho
          refine ⟨_, _, hx, hy, fun da db ha hia hb hib => ?_⟩
          obtain ⟨ks, hks, hik, hiff⟩ := tested_eval hy
          refine ⟨da ++ db ++ ks, ?_, ?_, fun late hk => ?_⟩
          · simp only [divisors]
            exact evalList_append (evalList_append ha hb) hks
          · simp only [divisors]
            exact checkVals_append (checkVals_append hia hib) hik
          · simp only [binaryRes, Eval.operate, both_outcome hk hia hib]
            unfold outcome
            simp only [firstFault_append, hiff]
            cases firstFault da <;> cases firstFault db <;> by_cases h3 : y = 0 <;>
              simp [h3, tolean.IR.Division.apply]
  · exact absurd h reject_ne_ok

/-- The typed operand marker changes only the check-order analysis. -/
theorem structOperand_eval (a : IR.Expr) :
    IR.Expr.eval fs fuel ρ (.ext .structOperand [a]) = IR.Expr.eval fs fuel ρ a := by
  simp only [IR.Expr.eval, IR.Expr.evalList]
  cases IR.Expr.eval fs fuel ρ a <;> rfl

/-- The code of a binary operator gives what the interpreter gives on the
values of the operands, or the interpreter panics on a zero divisor. -/
theorem translateBinary_out {o : BinOp} (h : translateBinary sp o a ta b tb = .ok (c, t))
    (hv : IR.Expr.eval fs fuel ρ c = some v) :
    ∃ va vb, IR.Expr.eval fs fuel ρ a = some va ∧ IR.Expr.eval fs fuel ρ b = some vb ∧
      BinaryOut fs fuel ρ o a b c va vb v := by
  cases o <;> simp only [translateBinary] at h
  case add =>
    split at h
    · simp only [pure_ok, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      obtain ⟨x, y, hx, hy, rfl⟩ := out_append hv
      exact ⟨_, _, hx, hy, binaryOut_plain (by decide) (by decide) (by decide) (by decide)
        rfl (by simp [divisors, divisors.divisorsList])⟩
    · obtain ⟨x, y, hx, hy, rfl, hd⟩ := arith_out h hv
      exact ⟨_, _, hx, hy, binaryOut_plain (by decide) (by decide) (by decide) (by decide)
        rfl hd⟩
  case sub | mul =>
    obtain ⟨x, y, hx, hy, rfl, hd⟩ := arith_out h hv
    exact ⟨_, _, hx, hy, binaryOut_plain (by decide) (by decide) (by decide) (by decide)
      rfl hd⟩
  case quo => exact divide_out rfl h hv
  case rem => exact divide_out rfl h hv
  case lt | le | gt | ge =>
    obtain ⟨x, y, hx, hy, hbin, hd⟩ := compare_out h hv
    exact ⟨_, _, hx, hy, binaryOut_plain (by decide) (by decide) (by decide) (by decide)
      hbin hd⟩
  case eq =>
    split at h
    · exact absurd h reject_ne_ok
    · split at h
      · next hn =>
        simp only [pure_ok, Prod.mk.injEq] at h
        obtain ⟨rfl, -⟩ := h
        obtain ⟨e, hx, rfl⟩ := out_isNil hv
        rcases nilOther_cases hn with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨_, _, errNil_eval, hx, binaryOut_plain (by decide) (by decide) (by decide)
            (by decide) (by simp [Eval.binary, Eval.eqVal, tolean.Go.isNil])
            (by simp [divisors, divisors.divisorsList])⟩
        · exact ⟨_, _, hx, errNil_eval, binaryOut_plain (by decide) (by decide) (by decide)
            (by decide) (by simp [Eval.binary, Eval.eqVal, tolean.Go.isNil])
            (by simp [divisors, divisors.divisorsList])⟩
      · exact absurd h reject_ne_ok
    · simp only [pure_ok, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      rw [out_decide] at hv
      obtain ⟨x, y, r, hx, hy, he, rfl⟩ := out_eq hv
      rw [structOperand_eval] at hx hy
      exact ⟨_, _, hx, hy, binaryOut_plain (by decide) (by decide) (by decide) (by decide)
        (by simp [Eval.binary, he]) (by simp [divisors, divisors.divisorsList])⟩
    · simp only [pure_ok, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      rw [out_decide] at hv
      obtain ⟨x, y, r, hx, hy, he, rfl⟩ := out_eq hv
      exact ⟨_, _, hx, hy, binaryOut_plain (by decide) (by decide) (by decide) (by decide)
        (by simp [Eval.binary, he]) (by simp [divisors])⟩
    · exact absurd h reject_ne_ok
  case ne =>
    split at h
    · exact absurd h reject_ne_ok
    · split at h
      · next hn =>
        simp only [pure_ok, Prod.mk.injEq] at h
        obtain ⟨rfl, -⟩ := h
        obtain ⟨r, hr, rfl⟩ := out_not hv
        obtain ⟨e, hx, he⟩ := out_isNil hr
        cases he
        rcases nilOther_cases hn with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨_, _, errNil_eval, hx, binaryOut_plain (by decide) (by decide) (by decide)
            (by decide) (by simp [Eval.binary, Eval.eqVal, tolean.Go.isNil])
            (by simp [divisors, divisors.divisorsList])⟩
        · exact ⟨_, _, hx, errNil_eval, binaryOut_plain (by decide) (by decide) (by decide)
            (by decide) (by simp [Eval.binary, Eval.eqVal, tolean.Go.isNil])
            (by simp [divisors, divisors.divisorsList])⟩
      · exact absurd h reject_ne_ok
    · simp only [pure_ok, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      rw [out_decide] at hv
      obtain ⟨x, y, r, hx, hy, he, rfl⟩ := out_ne hv
      rw [structOperand_eval] at hx hy
      exact ⟨_, _, hx, hy, binaryOut_plain (by decide) (by decide) (by decide) (by decide)
        (by simp [Eval.binary, he]) (by simp [divisors, divisors.divisorsList])⟩
    · simp only [pure_ok, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      rw [out_decide] at hv
      obtain ⟨x, y, r, hx, hy, he, rfl⟩ := out_ne hv
      exact ⟨_, _, hx, hy, binaryOut_plain (by decide) (by decide) (by decide) (by decide)
        (by simp [Eval.binary, he]) (by simp [divisors])⟩
    · exact absurd h reject_ne_ok
  case land =>
    split at h
    · exact absurd h reject_ne_ok
    · next hb =>
      split at h
      · simp only [pure_ok, Prod.mk.injEq] at h
        obtain ⟨rfl, -⟩ := h
        obtain ⟨x, y, hx, hy, rfl⟩ := out_and hv
        refine ⟨_, _, hx, hy, fun da db ha hia hb' hib => ?_⟩
        have hnil : divisors b = [] := by simpa using hb
        rw [hnil, evalList_nil] at hb'
        cases hb'
        refine ⟨da ++ [], by simpa [divisors, hnil] using ha, by simpa [divisors, hnil] using hia, fun late _ => ?_⟩
        simp only [binaryRes, andThen_outcome, outcome_nil, List.append_nil]
        unfold outcome
        cases firstFault da <;> cases x <;> simp
      · exact absurd h reject_ne_ok
  case lor =>
    split at h
    · exact absurd h reject_ne_ok
    · next hb =>
      split at h
      · simp only [pure_ok, Prod.mk.injEq] at h
        obtain ⟨rfl, -⟩ := h
        obtain ⟨x, y, hx, hy, rfl⟩ := out_or hv
        refine ⟨_, _, hx, hy, fun da db ha hia hb' hib => ?_⟩
        have hnil : divisors b = [] := by simpa using hb
        rw [hnil, evalList_nil] at hb'
        cases hb'
        refine ⟨da ++ [], by simpa [divisors, hnil] using ha, by simpa [divisors, hnil] using hia, fun late _ => ?_⟩
        simp only [binaryRes, andThen_outcome, outcome_nil, List.append_nil]
        unfold outcome
        cases firstFault da <;> cases x <;> simp
      · exact absurd h reject_ne_ok

/-! ### Expressions -/

theorem scoped_none {env : Pure.Env} {ρ : Eval.Env} {n : String} (hs : Scoped env ρ)
    (h : env.has n = false) : ρ.lookup n = none := by
  have := hs n
  rw [h] at this
  simpa using this

theorem env_has_of_lookup {env : Pure.Env} {n : String} {l : Local} (h : env.lookup n = some l) :
    env.has n = true := by
  simp [Pure.Env.has, h]

theorem env_lookup_none {env : Pure.Env} {n : String} (h : env.lookup n = none) :
    env.has n = false := by
  simp [Pure.Env.has, h]

/-- An expression whose code divides by nothing. -/
theorem plain_out {ρ : Eval.Env} {c : IR.Expr} (hd : divisors c = []) :
    IR.Expr.evalList fs fuel ρ (divisors c) = some [] ∧ CheckVals (divisors c) [] :=
  ⟨by rw [hd]; exact evalList_nil, by rw [hd]; trivial⟩

/-! ### Structs -/

theorem structTys_some {ctx : Ctx} {depth : Nat} {name : String} {tys : List (String × Ty)}
    (h : structTysAt ctx (depth + 1) name = some tys) :
    ∃ fields, ctx.program.structs.lookup name = some fields ∧ (fields.map (·.1)).Nodup ∧
      fieldTys ctx (acceptedStructs ctx depth []).contains fields = some tys := by
  rw [structTysAt, structFields] at h
  cases hl : ctx.program.structs.lookup name with
  | none => simp [hl] at h
  | some fields =>
    simp only [hl, Option.bind_eq_bind, Option.bind_some] at h
    split at h
    · next hc => simp only [Bool.and_eq_true, decide_eq_true_eq] at hc; exact ⟨fields, rfl, hc.2, h⟩
    · simp at h

theorem fieldTys_names {ctx : Ctx} {nested : String → Bool} :
    ∀ {fields : List (String × Expr)} {tys : List (String × Ty)},
      fieldTys ctx nested fields = some tys → tys.map (·.1) = fields.map (·.1)
  | [], tys, h => by simp [fieldTys] at h; subst h; rfl
  | (f, te) :: rest, tys, h => by
    simp only [fieldTys] at h
    cases hb : fieldTy ctx nested te with
    | none => simp [hb] at h
    | some t =>
      cases hr : fieldTys ctx nested rest with
      | none => simp [hb, hr] at h
      | some rtys =>
        simp only [hb, hr, Option.bind_eq_bind, Option.bind_some] at h
        split at h
        · simp at h; subst h; simp [fieldTys_names hr]
        · simp at h

theorem zero_basic {u : String} {t : Ty} (ht : basicType u = some t) {ρ : Eval.Env} {w : Val}
    (hw : IR.Expr.eval fs fuel ρ (zeroCode t) = some w) : Eval.zeroOfBasic u = some w := by
  unfold basicType at ht
  split at ht <;> simp only [Option.some.injEq, reduceCtorEq] at ht <;> subst ht <;>
    simp only [zeroCode, IR.Expr.eval, Option.some.injEq] at hw <;> subst hw <;> rfl

theorem basic_zero {ctx : Ctx} {te : Expr} {t : Ty} (ht : basicTypeOf ctx te = some t) {ρ : Eval.Env}
    {w : Val} (hw : IR.Expr.eval fs fuel ρ (zeroCode t) = some w) : Eval.basicZeroOf ctx.program te = some w := by
  cases te with
  | ident sp name =>
    simp only [basicTypeOf] at ht
    simp only [Eval.basicZeroOf]
    cases hl : ctx.program.types.lookup name with
    | some u =>
      simp only [hl] at ht
      exact zero_basic (fs := fs) (fuel := fuel) ht hw
    | none =>
      simp only [hl] at ht
      split at ht
      · simp at ht
      · next hn =>
        simp only [hn, Bool.false_eq_true, ↓reduceIte]
        have := zero_basic (fs := fs) (fuel := fuel) ht hw
        unfold Eval.zeroOfBasic at this
        split at this <;> simp_all
  | _ => simp [basicTypeOf] at ht

/-- A field type is a predeclared type, or a struct type of the package that
`basicZeroOf` has no value for. -/
theorem fieldTy_some {ctx : Ctx} {nested : String → Bool} {te : Expr} {t : Ty}
    (h : fieldTy ctx nested te = some t) :
    basicTypeOf ctx te = some t ∨ ∃ s name fields, te = .ident s name ∧ t = .strct name ∧
      ctx.program.structs.lookup name = some fields ∧ Eval.basicZeroOf ctx.program te = none := by
  unfold fieldTy at h
  cases hb : basicTypeOf ctx te with
  | some u => simp only [hb] at h; exact .inl h
  | none =>
    cases te with
    | ident s name =>
      simp only [hb] at h
      split at h
      · next hc =>
        simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hc
        obtain ⟨fields, hf⟩ := Option.isSome_iff_exists.mp hc.1.1
        exact .inr ⟨s, name, fields, rfl, (Option.some.inj h).symm, hf, hc.2⟩
      · simp at h
    | _ => simp [hb] at h

theorem zeroAt_basic {ctx : Ctx} {te : Expr} {t : Ty} (h : basicTypeOf ctx te = some t) (n : Nat) :
    zeroAt ctx n t = zeroCode t := by
  have : ∀ name, t ≠ .strct name := by
    rintro name rfl
    have key : ∀ u, basicType u ≠ some (.strct name) := by
      intro u hu
      unfold basicType at hu
      split at hu <;> simp at hu
    cases te with
    | ident _ x =>
      simp only [basicTypeOf] at h
      split at h
      · exact key _ h
      · split at h
        · simp at h
        · exact key _ h
    | _ => simp [basicTypeOf] at h
  cases n with
  | zero => simp [zeroAt]
  | succ n =>
    cases t with
    | strct name => exact absurd rfl (this name)
    | _ => simp [zeroAt]

theorem zeroCode_divisors (t : Ty) : divisors (zeroCode t) = [] := by
  cases t <;> simp [zeroCode, divisors, divisors.divisorsList]

theorem zeroFields_divisors {zero : Ty → IR.Expr} (h : ∀ t, divisors (zero t) = []) :
    ∀ tys : List (String × Ty), divisors.divisorsFields (tys.map fun (f, t) => (f, zero t)) = []
  | [] => by simp [divisors.divisorsFields]
  | (_, t) :: tys => by
    simp only [List.map_cons, divisors.divisorsFields, h t, zeroFields_divisors h tys, List.append_nil]

theorem zeroAt_divisors (ctx : Ctx) : ∀ (n : Nat) (t : Ty), divisors (zeroAt ctx n t) = []
  | 0, t => by simpa [zeroAt] using zeroCode_divisors t
  | n + 1, t => by
    cases t with
    | strct name =>
      simp only [zeroAt]
      split
      · simp [divisors, zeroFields_divisors (zeroAt_divisors ctx n)]
      · simp [divisors]
    | _ => simpa [zeroAt] using zeroCode_divisors _

theorem elemZero_divisors (ctx : Ctx) (t : Ty) : divisors (elemZero ctx t) = [] :=
  zeroAt_divisors ctx _ t

/-- The zero values of the fields of a struct, given that of each field. -/
theorem zeroFields_sound {ctx : Ctx} {ρ : Eval.Env} {nested : String → Bool} {zero : Ty → IR.Expr}
    {z : Expr → Option Val}
    (hz : ∀ te t w, fieldTy ctx nested te = some t → IR.Expr.eval fs fuel ρ (zero t) = some w →
      z te = some w) :
    ∀ {fields : List (String × Expr)} {tys : List (String × Ty)} {vs : List (String × Val)},
      fieldTys ctx nested fields = some tys →
      IR.Expr.evalFields fs fuel ρ (tys.map fun (f, t) => (f, zero t)) = some vs →
      fields.mapM (fun (f, te) => (f, ·) <$> z te) = some vs
  | [], tys, vs, h, hv => by
    simp [fieldTys] at h; subst h
    simp [IR.Expr.evalFields] at hv; subst hv
    rfl
  | (f, te) :: rest, tys, vs, h, hv => by
    simp only [fieldTys] at h
    cases hb : fieldTy ctx nested te with
    | none => simp [hb] at h
    | some t =>
      cases hr : fieldTys ctx nested rest with
      | none => simp [hb, hr] at h
      | some rtys =>
        simp only [hb, hr, Option.bind_eq_bind, Option.bind_some] at h
        split at h
        · simp at h; subst h
          simp only [List.map_cons, IR.Expr.evalFields, Option.bind_eq_bind] at hv
          cases hw : IR.Expr.eval fs fuel ρ (zero t) with
          | none => simp [hw] at hv
          | some w =>
            cases hws : IR.Expr.evalFields fs fuel ρ (rtys.map fun (f, t) => (f, zero t)) with
            | none => simp [hw, hws] at hv
            | some ws =>
              simp [hw, hws] at hv
              subst hv
              have ih := zeroFields_sound (z := z) hz hr hws
              rw [List.mapM_cons, ih]
              simp [hz te t w hb hw]
        · simp at h

/-- The code of a zero value that nests `n` struct types has the value that
the interpreter gives with at least that depth. -/
theorem zeroAt_sound {ctx : Ctx} {ρ : Eval.Env} :
    ∀ (n : Nat) (nested : String → Bool) (te : Expr) (t : Ty) (w : Val),
      fieldTy ctx nested te = some t → IR.Expr.eval fs fuel ρ (zeroAt ctx n t) = some w →
      ∀ m, n ≤ m → Eval.fieldZero ctx.program m te = some w := by
  intro n
  induction n with
  | zero =>
    intro nested te t w ht hw m _
    rcases fieldTy_some ht with hb | ⟨s, name, fields, rfl, rfl, -, -⟩
    · exact Eval.fieldZero_basic (basic_zero hb (by simpa [zeroAt] using hw)) m
    · simp [zeroAt, zeroCode, IR.Expr.eval] at hw
  | succ n ih =>
    intro nested te t w ht hw m hm
    rcases fieldTy_some ht with hb | ⟨s, name, fields, rfl, rfl, hf, hnone⟩
    · rw [zeroAt_basic hb] at hw
      exact Eval.fieldZero_basic (basic_zero hb hw) m
    · obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      simp only [zeroAt] at hw
      split at hw
      · next tys hst =>
        obtain ⟨fields', hfl, -, hft⟩ := structTys_some hst
        obtain rfl : fields = fields' := Option.some.inj (hf.symm.trans hfl)
        simp only [IR.Expr.eval, Option.bind_eq_bind] at hw
        cases hws : IR.Expr.evalFields fs fuel ρ (tys.map fun (f, t) => (f, zeroAt ctx n t)) with
        | none => simp [hws] at hw
        | some ws =>
          simp [hws] at hw
          subst hw
          have := zeroFields_sound (z := Eval.fieldZero ctx.program m)
            (fun te t w h h' => ih _ te t w h h' m (by omega)) hft hws
          simp only [Eval.fieldZero, hnone, hf, this]
          rfl
      · simp [IR.Expr.eval] at hw

/-- `S{}`: each field's zero value. -/
theorem zero_struct {ctx : Ctx} {ρ : Eval.Env} {name : String} {tys : List (String × Ty)}
    {fields : List (String × Expr)} {v : Val}
    (hst : structTys ctx name = some tys) (hfl : ctx.program.structs.lookup name = some fields)
    (hv : IR.Expr.eval fs fuel ρ (elemZero ctx (.strct name)) = some v) :
    ∃ ws, v = .strct ws ∧
      fields.mapM (fun (f, te) => (f, ·) <$> Eval.fieldZero ctx.program Eval.structDepth te) = some ws := by
  have hst' : structTysAt ctx (63 + 1) name = some tys := hst
  obtain ⟨fields', hfl', -, hft⟩ := structTys_some hst'
  obtain rfl : fields = fields' := Option.some.inj (hfl.symm.trans hfl')
  have : elemZero ctx (.strct name) =
      .struct (tys.map fun (f, t) => (f, zeroAt ctx 63 t)) ⟨"", name⟩ [] := by
    show zeroAt ctx (63 + 1) (.strct name) = _
    simp only [zeroAt, hst']
  rw [this] at hv
  simp only [IR.Expr.eval, Option.bind_eq_bind] at hv
  cases hws : IR.Expr.evalFields fs fuel ρ (tys.map fun (f, t) => (f, zeroAt ctx 63 t)) with
  | none => simp [hws] at hv
  | some ws =>
    simp [hws] at hv
    exact ⟨ws, hv.symm, zeroFields_sound
      (fun te t w h h' => zeroAt_sound 63 _ te t w h h' _ (by decide)) hft hws⟩

theorem evalFields_zip {ρ : Eval.Env} :
    ∀ {names : List String} {cs : List IR.Expr} {ws : List (String × Val)},
      names.length = cs.length → IR.Expr.evalFields fs fuel ρ (names.zip cs) = some ws →
      ∃ vs, IR.Expr.evalList fs fuel ρ cs = some vs ∧ ws = names.zip vs
  | [], [], ws, _, h => by simp [IR.Expr.evalFields] at h; subst h; exact ⟨[], by simp [IR.Expr.evalList], rfl⟩
  | [], _ :: _, _, hl, _ | _ :: _, [], _, hl, _ => by simp at hl
  | n :: ns, c :: cs, ws, hl, h => by
    simp only [List.zip_cons_cons, IR.Expr.evalFields, Option.bind_eq_bind] at h
    cases hw : IR.Expr.eval fs fuel ρ c with
    | none => simp [hw] at h
    | some w =>
      cases hws : IR.Expr.evalFields fs fuel ρ (ns.zip cs) with
      | none => simp [hw, hws] at h
      | some rest =>
        simp [hw, hws] at h; subst h
        obtain ⟨vs, hvs, rfl⟩ := evalFields_zip (by simpa using hl) hws
        exact ⟨w :: vs, by simp [IR.Expr.evalList, hw, hvs], rfl⟩

theorem evalList_length {ρ : Eval.Env} :
    ∀ {cs : List IR.Expr} {vs : List Val}, IR.Expr.evalList fs fuel ρ cs = some vs → vs.length = cs.length
  | [], vs, h => by simp [IR.Expr.evalList] at h; subst h; rfl
  | c :: cs, vs, h => by
    simp only [IR.Expr.evalList, Option.bind_eq_bind] at h
    cases hc : IR.Expr.eval fs fuel ρ c with
    | none => simp [hc] at h
    | some w =>
      cases hcs : IR.Expr.evalList fs fuel ρ cs with
      | none => simp [hc, hcs] at h
      | some ws =>
        simp [hc, hcs] at h; subst h
        simp [evalList_length hcs]

theorem divisorsFields_zip :
    ∀ {names : List String} {cs : List IR.Expr}, names.length = cs.length →
      divisors.divisorsFields (names.zip cs) = divisors.divisorsList cs
  | [], [], _ => by simp [divisors.divisorsFields, divisors.divisorsList]
  | [], _ :: _, hl | _ :: _, [], hl => by simp at hl
  | n :: ns, c :: cs, hl => by
    simp [divisors.divisorsFields, divisors.divisorsList, divisorsFields_zip (by simpa using hl : ns.length = cs.length)]

theorem translateArgs_length {ctx : Ctx} {env : Pure.Env} :
    ∀ {n : Nat} {es : List Expr} {cs : List (IR.Expr × Ty)},
      translateArgs ctx env n es = .ok cs → cs.length = es.length
  | _, [], cs, h => by
    simp only [translateArgs, pure_ok] at h; subst h; rfl
  | 0, _ :: _, _, h => by simp only [translateArgs] at h; exact absurd h reject_ne_ok
  | n + 1, _ :: es, cs, h => by
    simp only [translateArgs] at h
    tm_simp at h
    obtain ⟨a, -, b, hb, _, -, rfl⟩ := h
    simp [translateArgs_length hb]

theorem evalList_replicate_append {ρ : Eval.Env} {z : IR.Expr} {w : Val}
    (hz : IR.Expr.eval fs fuel ρ z = some w) :
    ∀ (k : Nat) (l : List IR.Expr), IR.Expr.evalList fs fuel ρ (List.replicate k z ++ l) =
      (IR.Expr.evalList fs fuel ρ l).map (List.replicate k w ++ ·)
  | 0, l => by cases h : IR.Expr.evalList fs fuel ρ l <;> simp [h]
  | k + 1, l => by
    rw [List.replicate_succ, List.cons_append, IR.Expr.evalList, hz,
      evalList_replicate_append hz k l]
    cases IR.Expr.evalList fs fuel ρ l <;> simp [List.replicate_succ, bind, Option.bind]

theorem evalList_placeAt {ρ : Eval.Env} {z : IR.Expr} {w : Val}
    (hz : IR.Expr.eval fs fuel ρ z = some w) :
    ∀ (n : Nat) (ps : List Nat) (cs : List IR.Expr), ps.length = cs.length →
      IR.Expr.evalList fs fuel ρ (Eval.placeAt z n ps cs) =
        (IR.Expr.evalList fs fuel ρ cs).map (Eval.placeAt w n ps)
  | _, [], [], _ => by simp [Eval.placeAt, IR.Expr.evalList]
  | _, [], _ :: _, h => by simp at h
  | _, _ :: _, [], h => by simp at h
  | n, q :: ps, c :: cs, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    simp only [Eval.placeAt]
    rw [evalList_replicate_append hz, IR.Expr.evalList, evalList_placeAt hz (q + 1) ps cs h,
      IR.Expr.evalList]
    cases IR.Expr.eval fs fuel ρ c <;> cases IR.Expr.evalList fs fuel ρ cs <;> simp [Eval.placeAt]

theorem divisorsList_placeAt {z : IR.Expr} (hz : divisors z = []) :
    ∀ (n : Nat) (ps : List Nat) (cs : List IR.Expr),
      divisors.divisorsList (Eval.placeAt z n ps cs) = divisors.divisorsList (cs.take ps.length)
  | _, [], cs => by simp [Eval.placeAt, divisors.divisorsList]
  | _, _ :: _, [] => by simp [Eval.placeAt, divisors.divisorsList]
  | n, q :: ps, c :: cs => by
    have rep : ∀ (k : Nat) (l : List IR.Expr),
        divisors.divisorsList (List.replicate k z ++ l) = divisors.divisorsList l := by
      intro k l
      induction k with
      | zero => simp
      | succ k ih => simp [List.replicate_succ, divisors.divisorsList, hz, ih]
    simp only [Eval.placeAt, rep, divisors.divisorsList, List.length_cons, List.take_succ_cons,
      divisorsList_placeAt hz (q + 1) ps cs]

theorem slicePositions_length (elts : List Expr) :
    ∀ (n : Nat) (ps : List Nat), Eval.slicePositions n elts = some ps →
      ps.length = elts.length := by
  induction elts with
  | nil => intro n ps h; simp [Eval.slicePositions] at h; subst h; rfl
  | cons e es ih =>
    intro n ps h
    cases e
    case keyValue sp k v =>
      cases k
      case lit sp' kind raw =>
        cases kind
        case int =>
          simp only [Eval.slicePositions, Option.bind_eq_bind] at h
          cases hr : Eval.intLit? raw with
          | none => simp [hr] at h
          | some m =>
            simp only [hr, Option.bind_some] at h
            split at h
            · simp at h
            · obtain ⟨rest, hrest, rfl⟩ := Option.map_eq_some_iff.mp h
              simp [ih _ rest hrest]
        all_goals simp [Eval.slicePositions] at h
      all_goals simp [Eval.slicePositions] at h
    all_goals
      simp only [Eval.slicePositions] at h
      obtain ⟨rest, hrest, rfl⟩ := Option.map_eq_some_iff.mp h
      simp [ih _ rest hrest]

theorem evalElems_eq (p : Eval.Ordered) (fuel : Nat) (env : Eval.Env) :
    ∀ elts : List Expr, Eval.evalElems p fuel env elts = Eval.evalList p fuel env (elts.map Eval.elemValue)
  | [] => by simp [Eval.evalElems, Eval.evalList]
  | e :: es => by
    cases e <;> simp [Eval.evalElems, Eval.evalList, Eval.elemValue, evalElems_eq p fuel env es]

theorem mapM_of_map {α β : Type} {g : α → Option β} :
    ∀ {l : List α} {r : List β}, l.map g = r.map some → l.mapM g = some r
  | [], [], _ => rfl
  | [], _ :: _, h | _ :: _, [], h => by simp at h
  | a :: l, b :: r, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    simp [List.mapM_cons, h.1, mapM_of_map h.2]

theorem lookup_zip_mem :
    ∀ {names : List String} {vs : List Val} {f : String} {v : Val}, names.Nodup →
      (f, v) ∈ names.zip vs → (names.zip vs).lookup f = some v
  | [], _, _, _, _, h => by simp at h
  | _ :: _, [], _, _, _, h => by simp at h
  | n :: ns, w :: ws, f, v, hn, h => by
    simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at h
    simp only [List.nodup_cons] at hn
    rcases h with ⟨rfl, rfl⟩ | h
    · simp
    · have hf : f ∈ ns := (List.of_mem_zip h).1
      have hne : (f == n) = false := by
        simpa using (fun e : f = n => hn.1 (e ▸ hf))
      simp [List.lookup, hne, lookup_zip_mem hn.2 h]

theorem mapM_given {p : Eval.Ordered} (L : List (String × Val)) :
    ∀ {fields : List (String × Expr)} {vs : List Val}, vs.length = fields.length →
      (∀ f v, (f, v) ∈ (fields.map (·.1)).zip vs → L.lookup f = some v) →
      fields.mapM (fun (f, t) => match L.lookup f with
        | some v => some (f, v)
        | none => (f, ·) <$> Eval.fieldZero p Eval.structDepth t) = some ((fields.map (·.1)).zip vs)
  | [], [], _, _ => rfl
  | [], _ :: _, hl, _ | _ :: _, [], hl, _ => by simp at hl
  | (f, t) :: fs, v :: vs, hl, hL => by
    have h1 : L.lookup f = some v := hL f v (by simp)
    have h2 := mapM_given (p := p) L (fields := fs) (vs := vs) (by simpa using hl)
      (fun g w hm => hL g w (by simp [hm]))
    simp only [List.mapM_cons, h1, h2]
    rfl

/-- `S{}` gives each field its zero value. -/
theorem structLit_empty (p : Eval.Ordered) (fields : List (String × Expr)) :
    Eval.structLit p fields [] [] =
      (fields.mapM fun (x : String × Expr) =>
        (x.1, ·) <$> Eval.fieldZero p Eval.structDepth x.2).map .strct := by
  unfold Eval.structLit
  simp only [List.any_nil]
  split <;> simp_all <;> cases (fields.mapM fun (x : String × Expr) => Option.map (fun y => (x.1, y)) (Eval.fieldZero p Eval.structDepth x.2)) <;> rfl

/-- A struct literal whose elements give every field in order, with keys or
without. -/
theorem structLit_all (p : Eval.Ordered) (fields : List (String × Expr)) (elts : List Expr) (vs : List Val)
    (hne : elts ≠ []) (hn : (fields.map (·.1)).Nodup) (hl : vs.length = fields.length)
    (hk : elts.any (Eval.keyName? · |>.isSome) = true → elts.map Eval.keyName? = fields.map (some ·.1)) :
    Eval.structLit p fields elts vs = some (.strct ((fields.map (·.1)).zip vs)) := by
  unfold Eval.structLit
  cases hany : elts.any (Eval.keyName? · |>.isSome) with
  | false =>
    have hall : elts.all (Eval.keyName? · |>.isSome) = false := by
      obtain ⟨e, es, rfl⟩ := List.exists_cons_of_ne_nil hne
      simp only [List.any_cons, Bool.or_eq_false_iff] at hany
      simp [hany.1]
    simp [hall, hl]
  | true =>
    have hm := hk hany
    have hall : elts.all (Eval.keyName? · |>.isSome) = true := by
      rw [List.all_eq_true]
      intro e he
      have : Eval.keyName? e ∈ elts.map Eval.keyName? := List.mem_map_of_mem he
      rw [hm] at this
      obtain ⟨⟨f, _⟩, -, h⟩ := List.mem_map.mp this
      simp [← h]
    have hkeys : elts.mapM Eval.keyName? = some (fields.map (·.1)) := mapM_of_map (by simpa using hm)
    have hin : (fields.map (·.1)).all (fields.lookup · |>.isSome) = true := by
      rw [List.all_eq_true]
      intro k hk'
      obtain ⟨⟨f, t⟩, hf, rfl⟩ := List.mem_map.mp hk'
      exact List.lookup_isSome_iff.mpr ⟨(f, t), hf, by simp⟩
    simp only [hall, hkeys, ↓reduceIte]
    have := mapM_given (p := p) ((fields.map (·.1)).zip vs) (fields := fields) hl
      (fun f v hm => lookup_zip_mem hn hm)
    have this' : fields.mapM (fun x => match List.lookup x.fst ((fields.map (·.1)).zip vs) with
        | some v => some (x.fst, v)
        | none => Option.map (fun y => (x.fst, y)) (Eval.fieldZero p Eval.structDepth x.snd)) =
        some ((fields.map (·.1)).zip vs) := by
      rw [← this]; congr 1
    simp [hn, hin]
    erw [this']
    rfl

theorem lookup_zip_none {f : String} :
    ∀ {ks : List String} {vs : List Val}, f ∉ ks → (ks.zip vs).lookup f = none
  | [], _, _ => by simp
  | _ :: _, [], _ => by simp
  | k :: ks, v :: vs, h => by
    simp only [List.mem_cons, not_or] at h
    have hk : (f == k) = false := by simpa using h.1
    simp [List.lookup, hk, lookup_zip_none h.2]

theorem mapM_keys_all :
    ∀ {elts : List Expr} {keys : List String}, elts.mapM Eval.keyName? = some keys →
      elts.all (Eval.keyName? · |>.isSome) = true
  | [], _, _ => rfl
  | e :: es, keys, h => by
    simp only [List.mapM_cons, bind, Option.bind] at h
    cases he : Eval.keyName? e with
    | none => simp [he] at h
    | some k =>
      cases hes : es.mapM Eval.keyName? with
      | none => simp [he, hes] at h
      | some ks => simp [he, mapM_keys_all hes]

/-- A struct literal whose elements all have keys, which name distinct
fields: each named field has its element's value, and the others their zero
value. -/
theorem structLit_keyed (p : Eval.Ordered) (fields : List (String × Expr)) (elts : List Expr)
    (vs : List Val) {keys : List String} (hks : elts.mapM Eval.keyName? = some keys)
    (hnd : keys.Nodup) (hsub : ∀ k ∈ keys, k ∈ fields.map (·.1)) :
    Eval.structLit p fields elts vs = Val.strct <$> fields.mapM (fun x =>
      match (keys.zip vs).lookup x.1 with
      | some v => some (x.1, v)
      | none => Option.map (fun y => (x.1, y)) (Eval.fieldZero p Eval.structDepth x.2)) := by
  unfold Eval.structLit
  have hin : keys.all (fields.lookup · |>.isSome) = true := by
    rw [List.all_eq_true]
    intro k hk'
    obtain ⟨⟨f, t⟩, hf, rfl⟩ := List.mem_map.mp (hsub k hk')
    exact List.lookup_isSome_iff.mpr ⟨(f, t), hf, by simp⟩
  simp only [mapM_keys_all hks, hks, ↓reduceIte]
  simp [hnd, hin]
  have key : ∀ o : Option (List (String × Val)), (o.bind fun l => some (Val.strct l)) = o.map Val.strct :=
    fun o => by cases o <;> rfl
  exact key _

/-- A keyed struct literal that leaves out fields: its fields evaluate the
elements' codes in order, with the zero code of each field that no key
names, and give the struct that the interpreter builds. -/
theorem fillKeyed_sound {ctx : Ctx} {ρ : Eval.Env} {nested : String → Bool} :
    ∀ {fields : List (String × Expr)} {tys : List (String × Ty)} {ks : List String}
      {cs : List (IR.Expr × Ty)} {fl : List (String × IR.Expr)} {ws : List (String × Val)},
      fieldTys ctx nested fields = some tys → (fields.map (·.1)).Nodup →
      fillKeyed (zeroAt ctx 63) tys ks cs = some fl → IR.Expr.evalFields fs fuel ρ fl = some ws →
      ∃ vs, IR.Expr.evalList fs fuel ρ (cs.map (·.1)) = some vs ∧
        divisors.divisorsFields fl = divisors.divisorsList (cs.map (·.1)) ∧
        ks.Sublist (fields.map (·.1)) ∧
        ∀ L : String → Option Val, (∀ f ∈ fields.map (·.1), L f = (ks.zip vs).lookup f) →
          fields.mapM (fun x => match L x.1 with
            | some v => some (x.1, v)
            | none => Option.map (fun y => (x.1, y))
              (Eval.fieldZero ctx.program Eval.structDepth x.2)) = some ws
  | [], tys, ks, cs, fl, ws, ht, _, hf, hw => by
    simp only [fieldTys, Option.some.injEq] at ht
    subst ht
    match ks, cs, hf with
    | [], [], hf =>
      simp only [fillKeyed, Option.some.injEq] at hf
      subst hf
      simp only [IR.Expr.evalFields, Option.some.injEq] at hw
      subst hw
      exact ⟨[], by simp [IR.Expr.evalList], by simp [divisors.divisorsFields, divisors.divisorsList],
        by simp, fun _ _ => rfl⟩
    | [], _ :: _, hf => simp [fillKeyed] at hf
    | _ :: _, _, hf => simp [fillKeyed] at hf
  | (f, te) :: rest, tys, ks, cs, fl, ws, ht, hn, hf, hw => by
    simp only [fieldTys] at ht
    cases hb : fieldTy ctx nested te with
    | none => simp [hb] at ht
    | some t =>
    cases hr : fieldTys ctx nested rest with
    | none => simp [hb, hr] at ht
    | some rtys =>
    simp only [hb, hr, Option.bind_eq_bind, Option.bind_some] at ht
    split at ht
    · simp at ht
      subst ht
      simp only [List.map_cons, List.nodup_cons] at hn
      have hrn := fieldTys_names hr
      match ks, cs with
      | [], [] =>
        simp only [fillKeyed, Option.map_eq_map, Option.map_eq_some_iff] at hf
        obtain ⟨fl', hf', rfl⟩ := hf
        simp only [IR.Expr.evalFields, Option.bind_eq_bind] at hw
        cases hz : IR.Expr.eval fs fuel ρ (zeroAt ctx 63 t) with
        | none => simp [hz] at hw
        | some w0 =>
        cases hws : IR.Expr.evalFields fs fuel ρ fl' with
        | none => simp [hz, hws] at hw
        | some ws' =>
        simp [hz, hws] at hw
        subst hw
        obtain ⟨vs, hvs, hd, hsub, hm⟩ := fillKeyed_sound hr hn.2 hf' hws
        have hnot : f ∉ ([] : List String) := fun hm' => hn.1 (hsub.subset hm')
        refine ⟨vs, hvs, ?_, hsub.trans (List.sublist_cons_self _ _), fun L hL => ?_⟩
        · simp [divisors.divisorsFields, hd, zeroAt_divisors]
        · have hLf : L f = none := by rw [hL f (by simp)]; exact lookup_zip_none hnot
          simp only [List.mapM_cons, hLf, zeroAt_sound 63 _ _ _ _ hb hz Eval.structDepth (by decide)]
          rw [hm L (fun g hg => hL g (by simp [hg]))]
          rfl
      | [], _ :: _ => simp [fillKeyed] at hf
      | _ :: _, [] => simp [fillKeyed] at hf
      | k :: ks, c :: cs =>
        simp only [fillKeyed] at hf
        by_cases hkf : (k == f) = true
        · have hk : k = f := by simpa using hkf
          subst hk
          simp only [hkf, ↓reduceIte] at hf
          split at hf
          · simp only [Option.map_eq_map, Option.map_eq_some_iff] at hf
            obtain ⟨fl', hf', rfl⟩ := hf
            simp only [IR.Expr.evalFields, Option.bind_eq_bind] at hw
            cases hc : IR.Expr.eval fs fuel ρ c.1 with
            | none => simp [hc] at hw
            | some v =>
            cases hws : IR.Expr.evalFields fs fuel ρ fl' with
            | none => simp [hc, hws] at hw
            | some ws' =>
            simp [hc, hws] at hw
            subst hw
            obtain ⟨vs, hvs, hd, hsub, hm⟩ := fillKeyed_sound hr hn.2 hf' hws
            refine ⟨v :: vs, by simp [IR.Expr.evalList, hc, hvs], ?_, hsub.cons_cons _, fun L hL => ?_⟩
            · simp [divisors.divisorsFields, divisors.divisorsList, hd]
            · have hLf : L k = some v := by rw [hL k (by simp)]; simp
              simp only [List.mapM_cons, hLf]
              rw [hm L (fun g hg => by
                rw [hL g (by simp [hg])]
                have hgk : (g == k) = false := by
                  simp only [beq_eq_false_iff_ne]; rintro rfl; exact hn.1 (by simpa [hrn] using hg)
                simp [List.lookup, hgk])]
              rfl
          · simp at hf
        · simp only [hkf, Bool.false_eq_true, ↓reduceIte, Option.map_eq_map, Option.map_eq_some_iff] at hf
          obtain ⟨fl', hf', rfl⟩ := hf
          simp only [IR.Expr.evalFields, Option.bind_eq_bind] at hw
          cases hz : IR.Expr.eval fs fuel ρ (zeroAt ctx 63 t) with
          | none => simp [hz] at hw
          | some w0 =>
          cases hws : IR.Expr.evalFields fs fuel ρ fl' with
          | none => simp [hz, hws] at hw
          | some ws' =>
          simp [hz, hws] at hw
          subst hw
          obtain ⟨vs, hvs, hd, hsub, hm⟩ := fillKeyed_sound hr hn.2 hf' hws
          have hnot : f ∉ (k :: ks) := fun hm' => hn.1 (hsub.subset hm')
          refine ⟨vs, hvs, ?_, hsub.trans (List.sublist_cons_self _ _), fun L hL => ?_⟩
          · simp [divisors.divisorsFields, hd, zeroAt_divisors]
          · have hLf : L f = none := by rw [hL f (by simp)]; exact lookup_zip_none hnot
            simp only [List.mapM_cons, hLf, zeroAt_sound 63 _ _ _ _ hb hz Eval.structDepth (by decide)]
            rw [hm L (fun g hg => hL g (by simp [hg]))]
            rfl
    · simp at ht
termination_by fields => fields.length

theorem lookup_inFieldOrder {ks : List String} {cs : List (IR.Expr × Ty)} {f : String} :
    ∀ {tys : List (String × Ty)}, f ∈ tys.map (·.1) →
      (inFieldOrder tys ks cs).lookup f = (ks.zip cs).lookup f
  | (g, t) :: tys, h => by
    unfold inFieldOrder
    by_cases e : f = g
    · subst e
      cases hl : (ks.zip cs).lookup f with
      | some c => simp [hl]
      | none =>
        simp only [List.filterMap_cons, hl, Option.map_none]
        rw [List.lookup_eq_none_iff]
        intro r hr
        obtain ⟨⟨g', _⟩, _, hg⟩ := List.mem_filterMap.mp hr
        cases hl' : (ks.zip cs).lookup g' with
        | none => simp [hl'] at hg
        | some c =>
          simp only [hl', Option.map_some, Option.some.injEq] at hg
          subst hg
          refine bne_iff_ne.mpr ?_
          rintro rfl
          simp [hl] at hl'
    · have h' : f ∈ tys.map (·.1) := by simpa [e] using h
      have ih := lookup_inFieldOrder (ks := ks) (cs := cs) h'
      unfold inFieldOrder at ih
      cases hl : (ks.zip cs).lookup g with
      | some c => simp [hl, List.lookup_cons, beq_eq_false_iff_ne.mpr e, ih]
      | none => simp [hl, ih]

theorem lookup_evalList {fs : Funcs} {fuel : Nat} {ρ : Eval.Env} {f : String} :
    ∀ {ps : List (String × IR.Expr × Ty)} {vs : List Val},
      IR.Expr.evalList fs fuel ρ (ps.map (·.2.1)) = some vs →
      ((ps.map (·.1)).zip vs).lookup f = (ps.lookup f).bind fun c => IR.Expr.eval fs fuel ρ c.1
  | [], _, _ => by simp
  | (k, c) :: ps, vs, h => by
    simp only [List.map_cons, IR.Expr.evalList, Option.bind_eq_bind] at h
    cases hc : IR.Expr.eval fs fuel ρ c.1 with
    | none => simp [hc] at h
    | some v =>
    cases hr : IR.Expr.evalList fs fuel ρ (ps.map (·.2.1)) with
    | none => simp [hc, hr] at h
    | some ws =>
      simp only [hc, hr, Option.bind_some, pure, Option.some.injEq] at h
      subst h
      have ih := lookup_evalList (f := f) hr
      by_cases e : f = k
      · subst e; simp [hc]
      · simp [List.lookup_cons, beq_eq_false_iff_ne.mpr e, ih]

theorem evalList_all {fs : Funcs} {fuel : Nat} {ρ : Eval.Env} : ∀ {es : List IR.Expr},
    (∀ e ∈ es, (IR.Expr.eval fs fuel ρ e).isSome) → ∃ vs, IR.Expr.evalList fs fuel ρ es = some vs
  | [], _ => ⟨[], by simp [IR.Expr.evalList]⟩
  | e :: es, h => by
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (h e (by simp))
    obtain ⟨vs, hvs⟩ := evalList_all fun e he => h e (List.mem_cons_of_mem _ he)
    exact ⟨v :: vs, by simp [IR.Expr.evalList, hv, hvs]⟩

theorem evalList_some {fs : Funcs} {fuel : Nat} {ρ : Eval.Env} : ∀ {es : List IR.Expr} {vs : List Val},
    IR.Expr.evalList fs fuel ρ es = some vs → ∀ e ∈ es, (IR.Expr.eval fs fuel ρ e).isSome
  | [], _, _ => by simp
  | e :: es, vs, h => by
    simp only [IR.Expr.evalList, Option.bind_eq_bind] at h
    cases hc : IR.Expr.eval fs fuel ρ e with
    | none => simp [hc] at h
    | some v =>
    cases hr : IR.Expr.evalList fs fuel ρ es with
    | none => simp [hc, hr] at h
    | some ws =>
      intro e' he'
      rcases List.mem_cons.mp he' with rfl | he'
      · simp [hc]
      · exact evalList_some hr e' he'

theorem lookup_mem {β : Type} {k : String} {c : β} : ∀ {as : List (String × β)}, (as.map (·.1)).Nodup →
    (k, c) ∈ as → as.lookup k = some c
  | (y, b) :: as, hn, hm => by
    simp only [List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.mp hm with h | h
    · cases h; simp
    · have : k ≠ y := by rintro rfl; exact hn.1 (List.mem_map.mpr ⟨_, h, rfl⟩)
      simp [List.lookup_cons, beq_eq_false_iff_ne.mpr this, lookup_mem hn.2 h]

/-- The elements of a keyed struct literal have the same values in the order of the fields. -/
theorem inFieldOrder_sound {fs : Funcs} {fuel : Nat} {ρ : Eval.Env} {tys : List (String × Ty)}
    {ks : List String} {cs : List (IR.Expr × Ty)} {ws : List Val} (hl : ks.length = cs.length)
    (hn : ks.Nodup) (hin : ∀ k ∈ ks, k ∈ tys.map (·.1))
    (hw : IR.Expr.evalList fs fuel ρ ((inFieldOrder tys ks cs).map (·.2.1)) = some ws) :
    ∃ vs, IR.Expr.evalList fs fuel ρ (cs.map (·.1)) = some vs ∧
      ∀ f ∈ tys.map (·.1), (((inFieldOrder tys ks cs).map (·.1)).zip ws).lookup f = (ks.zip vs).lookup f := by
  have h2 : (ks.zip cs).map (·.2.1) = cs.map (·.1) := by
    rw [show (fun x : String × IR.Expr × Ty => x.2.1) = (·.1) ∘ (·.2) from rfl, ← List.map_map,
      List.map_snd_zip (by omega)]
  have h1 : (ks.zip cs).map (·.1) = ks := List.map_fst_zip (by omega)
  obtain ⟨vs, hvs⟩ : ∃ vs, IR.Expr.evalList fs fuel ρ (cs.map (·.1)) = some vs := by
    refine evalList_all fun e he => ?_
    rw [← h2] at he
    obtain ⟨⟨k, c⟩, hm, rfl⟩ := List.mem_map.mp he
    refine evalList_some hw _ (List.mem_map.mpr ⟨(k, c), ?_, rfl⟩)
    have hk := hin k (List.of_mem_zip hm).1
    obtain ⟨⟨f, t⟩, hf, rfl⟩ := List.mem_map.mp hk
    refine List.mem_filterMap.mpr ⟨(f, t), hf, ?_⟩
    have := lookup_mem (by rw [h1]; exact hn) hm
    simp [this]
  refine ⟨vs, hvs, fun f hf => ?_⟩
  rw [lookup_evalList hw, lookup_inFieldOrder hf]
  have := lookup_evalList (f := f) (ps := ks.zip cs) (by rw [h2]; exact hvs)
  rw [h1] at this
  exact this.symm
theorem mem_lookup {β : Type} {k : String} {c : β} : ∀ {as : List (String × β)}, as.lookup k = some c →
    (k, c) ∈ as
  | (y, b) :: as, h => by
    by_cases e : k = y
    · subst e; simp at h; simp [h]
    · simp only [List.lookup_cons, beq_eq_false_iff_ne.mpr e] at h
      exact List.mem_cons_of_mem _ (mem_lookup h)

theorem divisorsList_nil : ∀ {es : List IR.Expr}, (∀ e ∈ es, divisors e = []) → divisors.divisorsList es = []
  | [], _ => by simp [divisors.divisorsList]
  | e :: es, h => by
    simp [divisors.divisorsList, h e (by simp), divisorsList_nil fun e he => h e (List.mem_cons_of_mem _ he)]

theorem divisorsList_mem : ∀ {es : List IR.Expr}, divisors.divisorsList es = [] → ∀ e ∈ es, divisors e = []
  | e :: es, h, e', he => by
    simp only [divisors.divisorsList, List.append_eq_nil_iff] at h
    rcases List.mem_cons.mp he with rfl | he
    · exact h.1
    · exact divisorsList_mem h.2 e' he

/-- The elements that `orderKeyed` gives have the values of the source, by name, and
the same checks. -/
theorem orderKeyed_sound {tys : List (String × Ty)} {ks ks' : List String}
    {cs cs' : List (IR.Expr × Ty)} {ws : List Val} (ho : orderKeyed tys ks cs = (ks', cs'))
    (hw : IR.Expr.evalList fs fuel ρ (cs'.map (·.1)) = some ws)
    (hd' : ks'.Nodup) (hs : ∀ k ∈ ks', k ∈ tys.map (·.1)) :
    ∃ vs, IR.Expr.evalList fs fuel ρ (cs.map (·.1)) = some vs ∧ ks.Nodup ∧ (∀ k ∈ ks, k ∈ tys.map (·.1)) ∧
      (∀ f ∈ tys.map (·.1), (ks'.zip ws).lookup f = (ks.zip vs).lookup f) ∧
      divisors.divisorsList (cs'.map (·.1)) = divisors.divisorsList (cs.map (·.1)) := by
  unfold orderKeyed at ho
  split at ho
  · next h =>
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true, List.contains_iff_mem,
      List.isEmpty_iff] at h
    obtain ⟨⟨⟨hl, hn⟩, hin⟩, hz⟩ := h
    simp only [Prod.mk.injEq] at ho
    obtain ⟨rfl, rfl⟩ := ho
    rw [List.map_map] at hw
    obtain ⟨vs, hvs, h⟩ := inFieldOrder_sound hl hn hin hw
    refine ⟨vs, hvs, hn, hin, h, ?_⟩
    rw [hz]
    refine divisorsList_nil fun e he => ?_
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp he
    obtain ⟨⟨k, c'⟩, hm, rfl⟩ := List.mem_map.mp hc
    obtain ⟨⟨f, t⟩, _, hf⟩ := List.mem_filterMap.mp hm
    cases hq : (ks.zip cs).lookup f with
    | none => simp [hq] at hf
    | some c =>
      simp only [hq, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hf
      obtain ⟨rfl, rfl⟩ := hf
      exact divisorsList_mem hz _ (List.mem_map.mpr ⟨c, (List.of_mem_zip (mem_lookup hq)).2, rfl⟩)
  · simp only [Prod.mk.injEq] at ho
    obtain ⟨rfl, rfl⟩ := ho
    exact ⟨ws, hw, hd', hs, fun _ _ => rfl, rfl⟩

variable (p : Eval.Ordered) (fs) (fuel)

/-- `expr_sound` and its case for argument lists, by induction on the
translator's fuel. -/
theorem anyOrder_ok {sp : Span} {a b : List IR.Expr} {u : Unit} (h : anyOrder sp a b = .ok u) :
    commute a b = true := by
  unfold anyOrder at h
  split at h
  · assumption
  · exact absurd h reject_ne_ok

theorem expr_sound_aux {ctx : Ctx} (hp : ctx.program = p.toProgram) (hc : CallsAgree p fs fuel) :
    ∀ n : Nat,
      (∀ (env : Pure.Env) (e : Expr) (c : IR.Expr) (t : Ty), translateExpr ctx env n e = .ok (c, t) →
        ∀ ρs ρo v, Agree ρs ρo → Scoped env ρs → IR.Expr.eval fs fuel ρo c = some v →
          ∃ ds, IR.Expr.evalList fs fuel ρo (divisors c) = some ds ∧ CheckVals (divisors c) ds ∧
            Eval.eval p fuel ρs e = some (outcome ds v)) ∧
      (∀ (env : Pure.Env) (es : List Expr) (cs : List (IR.Expr × Ty)),
        translateArgs ctx env n es = .ok cs →
        ∀ ρs ρo vs, Agree ρs ρo → Scoped env ρs →
          IR.Expr.evalList fs fuel ρo (cs.map (·.1)) = some vs →
          ∃ ds, IR.Expr.evalList fs fuel ρo (divisors.divisorsList (cs.map (·.1))) = some ds ∧
            CheckVals (divisors.divisorsList (cs.map (·.1))) ds ∧ Eval.evalList p fuel ρs es = some (outcome ds vs))
  | 0 => by
    refine ⟨fun env e c t h => by simp [translateExpr] at h, fun env es cs h => ?_⟩
    cases es with
    | nil =>
      simp only [translateArgs, pure_ok] at h
      subst h
      intro ρs ρo vs _ _ hv
      simp [IR.Expr.evalList] at hv
      subst hv
      exact ⟨[], by simp [divisors.divisorsList, IR.Expr.evalList], checkVals_nil,
        by simp [Eval.evalList, outcome_nil]⟩
    | cons e es => simp [translateArgs] at h
  | n + 1 => by
    obtain ⟨ihe, iha⟩ := expr_sound_aux hp hc n
    refine ⟨fun env e c t h => ?_, fun env es cs h => ?_⟩
    · intro ρs ρo v ha hs hv
      rw [translateExpr.eq_def] at h
      simp only at h
      split at h
      -- A name: a local, or `true` or `false`.
      · next sp name =>
        split at h
        · next l hl =>
          simp only [pure_ok, Prod.mk.injEq] at h
          obtain ⟨rfl, -⟩ := h
          simp only [IR.Expr.eval] at hv
          refine ⟨[], by simp [divisors, IR.Expr.evalList], checkVals_nil, ?_⟩
          rw [Eval.eval, Eval.evalIdent, ha name, hv, outcome_nil]
        · next hl =>
          split at h
          -- A constant of the package.
          · next te w hw =>
            split at h
            · next t' ht =>
              simp only [pure_ok, Prod.mk.injEq] at h
              obtain ⟨rfl, -⟩ := h
              -- No constant is a pair, a struct or a slice.
              have hnot : ∀ a b, w ≠ .pair a b := by
                rintro a b rfl; cases te <;> simp [constType] at ht
              have hnot' : ∀ fs', w ≠ .strct fs' := by
                rintro fs' rfl; cases te <;> simp [constType] at ht
              have hnot'' : ∀ vs, w ≠ .slice vs := by
                rintro vs rfl; cases te <;> simp [constType] at ht
              have hnote : ∀ e, w ≠ .err e := by
                rintro e rfl; cases te <;> simp [constType] at ht
              have hnotf : ∀ p, w ≠ .fault p := by
                rintro p rfl; cases te <;> simp [constType] at ht
              have hv' : v = w := by
                cases w with
                | pair a b => exact absurd rfl (hnot a b)
                | strct fs' => exact absurd rfl (hnot' fs')
                | slice vs => exact absurd rfl (hnot'' vs)
                | err e => exact absurd rfl (hnote e)
                | fault p => exact absurd rfl (hnotf p)
                | _ => (simp [valueCode, IR.Expr.eval] at hv) <;> exact hv.symm
              subst hv'
              have hd : divisors (valueCode v) = [] := by
                cases v with
                | pair a b => exact absurd rfl (hnot a b)
                | strct fs' => exact absurd rfl (hnot' fs')
                | slice vs => exact absurd rfl (hnot'' vs)
                | err e => exact absurd rfl (hnote e)
                | fault p => exact absurd rfl (hnotf p)
                | _ => simp [valueCode, divisors]
              refine ⟨[], ?_, by rw [hd]; trivial, ?_⟩
              · cases v with
                | pair a b => exact absurd rfl (hnot a b)
                | strct fs' => exact absurd rfl (hnot' fs')
                | slice vs => exact absurd rfl (hnot'' vs)
                | err e => exact absurd rfl (hnote e)
                | fault p => exact absurd rfl (hnotf p)
                | _ => simp [valueCode, divisors, IR.Expr.evalList]
              · rw [Eval.eval, Eval.evalIdent, scoped_none hs (env_lookup_none hl), ← hp]
                simp [Eval.global, hw, outcome_nil, Res.lift]
            · exact absurd h reject_ne_ok
          -- `true` or `false`.
          · next hc =>
            split at h
            · next b hb =>
              simp only [pure_ok, Prod.mk.injEq] at h
              obtain ⟨rfl, -⟩ := h
              simp only [IR.Expr.eval, Option.some.injEq] at hv
              subst hv
              refine ⟨[], by simp [divisors, IR.Expr.evalList], checkVals_nil, ?_⟩
              rw [Eval.eval, Eval.evalIdent, scoped_none hs (env_lookup_none hl), ← hp]
              simp [Eval.global, hc, hb, outcome_nil, Res.lift]
            · next hb =>
              simp only [pure_ok, Prod.mk.injEq] at h
              obtain ⟨rfl, -⟩ := h
              rw [errNil_eval, Option.some.injEq] at hv
              subst hv
              refine ⟨[], by simp [divisors, divisors.divisorsList, IR.Expr.evalList],
                checkVals_nil, ?_⟩
              rw [Eval.eval, Eval.evalIdent, scoped_none hs (env_lookup_none hl), ← hp]
              simp [Eval.global, hc, hb, outcome_nil, Res.lift]
            · exact absurd h reject_ne_ok
      -- An integer literal.
      · next sp raw =>
        split at h
        · next k hk =>
          split at h
          · simp only [pure_ok, Prod.mk.injEq] at h
            obtain ⟨rfl, -⟩ := h
            simp only [IR.Expr.eval, Option.some.injEq] at hv
            subst hv
            refine ⟨[], by simp [divisors, IR.Expr.evalList], checkVals_nil, ?_⟩
            simp [Eval.eval, hk, outcome_nil]
          · exact absurd h reject_ne_ok
        · exact absurd h reject_ne_ok
      -- A string literal.
      · next sp raw =>
        split at h
        · next s hs' =>
          simp only [pure_ok, Prod.mk.injEq] at h
          obtain ⟨rfl, -⟩ := h
          simp only [IR.Expr.eval, Option.some.injEq] at hv
          subst hv
          refine ⟨[], by simp [divisors, IR.Expr.evalList], checkVals_nil, ?_⟩
          simp [Eval.eval, hs', outcome_nil]
        · exact absurd h reject_ne_ok
      -- Parentheses.
      · next sp inner =>
        rw [Eval.eval]
        exact ihe env inner c t h ρs ρo v ha hs hv
      -- A unary operator.
      · next sp op arg =>
        rw [bind_ok] at h
        obtain ⟨⟨ca, tc⟩, hca, h⟩ := h
        split at h
        · split at h
          · simp only [pure_ok, Prod.mk.injEq] at h
            obtain ⟨rfl, -⟩ := h
            obtain ⟨i, hi, rfl⟩ := out_wrap64 hv
            obtain ⟨j, hj, hij⟩ := out_neg hi
            injection hij with hij
            subst hij
            obtain ⟨ds, hds, hint, he⟩ := ihe env arg ca tc hca ρs ρo _ ha hs hj
            refine ⟨ds ++ [], by simpa [divisors, divisors.divisorsList] using hds,
              by simpa [divisors, divisors.divisorsList] using hint, ?_⟩
            rw [Eval.eval, he, andThen_outcome, List.append_nil, ← outcome_some]
            rfl
          · exact absurd h reject_ne_ok
        · split at h
          · simp only [pure_ok, Prod.mk.injEq] at h
            obtain ⟨rfl, -⟩ := h
            obtain ⟨b, hb, rfl⟩ := out_not hv
            obtain ⟨ds, hds, hint, he⟩ := ihe env arg ca tc hca ρs ρo _ ha hs hb
            refine ⟨ds, by simpa [divisors] using hds, by simpa [divisors] using hint, ?_⟩
            rw [Eval.eval, he, andThen_outcome, ← outcome_some]
            rfl
          · exact absurd h reject_ne_ok
        · exact absurd h reject_ne_ok
      -- A binary operator.
      · next sp op l r =>
        cases ho : BinOp.of op with
        | none => simp [ho] at h
        | some o =>
          simp only [ho, bind_ok] at h
          obtain ⟨⟨a, ta⟩, hla, ⟨b, tb⟩, hrb, _, hk, h⟩ := h
          have hk : (op != Eval.caseEq && p.late l) = true → commute (divisors a) (divisors b) = true := by
            intro hl
            simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hl
            unfold binaryOrder at hk
            rw [if_neg (by simpa using hl.1)] at hk
            exact anyOrder_ok hk
          split at h
          · exact absurd h reject_ne_ok
          obtain ⟨va, vb, hva, hvb, hout⟩ := translateBinary_out h hv
          obtain ⟨da, hda, hia, hl⟩ := ihe env l a ta hla ρs ρo va ha hs hva
          obtain ⟨db, hdb, hib, hr⟩ := ihe env r b tb hrb ρs ρo vb ha hs hvb
          obtain ⟨ds, hds, hint, hres⟩ := hout da db hda hia hdb hib
          refine ⟨ds, hds, hint, ?_⟩
          rw [eval_binary ho, hl, hr, hres _ hk]
      -- An index of a string or a slice.
      · next sp str idx =>
        simp only [bind_ok] at h
        obtain ⟨⟨cs, ts⟩, hcs, ⟨ci, ti⟩, hci, _, hk, h⟩ := h
        have hk := anyOrder_ok hk
        cases ts with
        | string =>
          by_cases hti : ti.isNum = true
          · simp only [hti, ↓reduceIte, pure_bind, pure_ok,
              Prod.mk.injEq] at h
            obtain ⟨rfl, -⟩ := h
            obtain ⟨x, y, hx, hy, happ⟩ := out_ext2 hv
            obtain ⟨da, hda, hia, hs1⟩ := ihe env str cs _ hcs ρs ρo x ha hs hx
            obtain ⟨db, hdb, hib, hs2⟩ := ihe env idx ci ti hci ρs ρo y ha hs hy
            cases x <;> cases y <;> simp [IR.ExprExt.apply] at happ
            next text k =>
            subst happ
            have hfault : IR.Expr.eval fs fuel ρo (.ext .indexFault [cs, ci]) =
                some (.fault (indexFault text k)) := by
              simp [IR.Expr.eval, IR.Expr.evalList, hx, hy, IR.ExprExt.apply]
            refine ⟨da ++ (db ++ [.fault (indexFault text k)]), ?_, ?_, ?_⟩
            · have hd : divisors (.ext .byteAt [cs, ci]) =
                  divisors cs ++ (divisors ci ++ [.ext .indexFault [cs, ci]]) := by
                simp [divisors, divisors.divisorsList]
              rw [hd]
              exact evalList_append hda (evalList_append hdb (evalList_single hfault))
            · simpa [divisors, divisors.divisorsList] using checkVals_append hia (checkVals_append hib (checkVals_index [cs, ci] text k))
            · rw [Eval.eval, hs1, hs2, both_outcome (fun _ => hk) hia hib, ← List.append_assoc]
              exact outcome_then (index_outcome text k)
          · simp [hti, reject, throw, throwThe, MonadExceptOf.throw, bind,
              Except.bind] at h
        | slice et =>
          by_cases hti : ti.isNum = true
          · simp only [hti, ↓reduceIte, pure_bind] at h
            split at h
            · simp [reject, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
            simp only [Bool.false_eq_true, ↓reduceIte, pure_ok, Prod.mk.injEq] at h
            obtain ⟨rfl, -⟩ := h
            obtain ⟨x, y, z, hx, hy, hz, happ⟩ := out_ext3 hv
            obtain ⟨da, hda, hia, hs1⟩ := ihe env str cs _ hcs ρs ρo x ha hs hx
            obtain ⟨db, hdb, hib, hs2⟩ := ihe env idx ci ti hci ρs ρo y ha hs hy
            cases x <;> cases y <;> simp [IR.ExprExt.apply] at happ
            next vs k =>
            subst happ
            have hfault : IR.Expr.eval fs fuel ρo (.ext .sliceFault [cs, ci]) =
                some (.fault (sliceFault vs k)) := by
              simp [IR.Expr.eval, IR.Expr.evalList, hx, hy, IR.ExprExt.apply]
            have hzd := elemZero_divisors ctx et
            refine ⟨da ++ (db ++ [.fault (sliceFault vs k)]), ?_, ?_, ?_⟩
            · have hd : divisors (.ext .sliceAt [cs, ci, elemZero ctx et]) =
                  divisors cs ++ (divisors ci ++ [.ext .sliceFault [cs, ci]]) := by
                simp [divisors, divisors.divisorsList, hzd]
              rw [hd]
              exact evalList_append hda (evalList_append hdb (evalList_single hfault))
            · simpa [divisors, divisors.divisorsList, hzd] using checkVals_append hia (checkVals_append hib (checkVals_slice [cs, ci] vs k))
            · rw [Eval.eval, hs1, hs2, both_outcome (fun _ => hk) hia hib, ← List.append_assoc]
              exact outcome_then (slice_outcome vs k z)
          · simp [hti, reject, throw, throwThe, MonadExceptOf.throw, bind,
              Except.bind] at h
        | _ =>
          simp [reject, throw, throwThe, MonadExceptOf.throw] at h
      -- `xs[a:]` and `xs[:]` on a slice.
      · next sp s lo =>
        cases lo with
        | some lo =>
          simp only [bind_ok] at h
          obtain ⟨⟨cs, ts⟩, hcs, ⟨ci, ti⟩, hci, _, hk, h⟩ := h
          have hk := anyOrder_ok hk
          cases ts with
          | slice et =>
            by_cases hti : ti.isNum = true
            · simp only [hti, ↓reduceIte, pure_bind, pure_ok, Prod.mk.injEq] at h
              obtain ⟨rfl, -⟩ := h
              obtain ⟨x, y, hx, hy, happ⟩ := out_ext2 hv
              obtain ⟨da, hda, hia, hs1⟩ := ihe env s cs _ hcs ρs ρo x ha hs hx
              obtain ⟨db, hdb, hib, hs2⟩ := ihe env lo ci ti hci ρs ρo y ha hs hy
              cases x <;> cases y <;> simp [IR.ExprExt.apply] at happ
              next vs k =>
              subst happ
              have hfault : IR.Expr.eval fs fuel ρo (.ext .sliceFromFault [cs, ci]) =
                  some (.fault (sliceFromFault vs k)) := by
                simp [IR.Expr.eval, IR.Expr.evalList, hx, hy, IR.ExprExt.apply]
              refine ⟨da ++ (db ++ [.fault (sliceFromFault vs k)]), ?_, ?_, ?_⟩
              · have hd : divisors (.ext .sliceFrom [cs, ci]) =
                    divisors cs ++ (divisors ci ++ [.ext .sliceFromFault [cs, ci]]) := by
                  simp [divisors, divisors.divisorsList]
                rw [hd]
                exact evalList_append hda (evalList_append hdb (evalList_single hfault))
              · simpa [divisors, divisors.divisorsList] using checkVals_append hia (checkVals_append hib (checkVals_from [cs, ci] vs k))
              · rw [Eval.eval, hs1, hs2, both_outcome (fun _ => hk) hia hib, ← List.append_assoc]
                exact outcome_then (sliceFrom_outcome vs k)
            · simp [hti, reject, throw, throwThe, MonadExceptOf.throw, bind,
                Except.bind] at h
          | _ =>
            simp [reject, throw, throwThe, MonadExceptOf.throw] at h
        | none =>
          simp only [bind_ok] at h
          obtain ⟨⟨cs, ts⟩, hcs, ⟨ci, ti⟩, hci, _, -, h⟩ := h
          simp only [pure_ok, Prod.mk.injEq] at hci
          obtain ⟨rfl, rfl⟩ := hci
          cases ts with
          | slice et =>
            simp only [Ty.isNum, ↓reduceIte, pure_bind, pure_ok, Prod.mk.injEq] at h
            obtain ⟨rfl, -⟩ := h
            obtain ⟨x, y, hx, hy, happ⟩ := out_ext2 hv
            obtain ⟨da, hda, hia, hs1⟩ := ihe env s cs _ hcs ρs ρo x ha hs hx
            simp only [IR.Expr.eval, Option.some.injEq] at hy
            subst hy
            cases x <;> simp [IR.ExprExt.apply] at happ
            next vs =>
            subst happ
            have hfault : IR.Expr.eval fs fuel ρo (.ext .sliceFromFault [cs, .int 0]) =
                some (.fault (sliceFromFault vs 0)) := by
              simp [IR.Expr.eval, IR.Expr.evalList, hx, IR.ExprExt.apply]
            refine ⟨da ++ [.fault (sliceFromFault vs 0)], ?_, ?_, ?_⟩
            · have hd : divisors (.ext .sliceFrom [cs, .int 0]) =
                  divisors cs ++ [.ext .sliceFromFault [cs, .int 0]] := by
                simp [divisors, divisors.divisorsList]
              rw [hd]
              exact evalList_append hda (evalList_single hfault)
            · simpa [divisors, divisors.divisorsList] using checkVals_append hia (checkVals_from [cs, .int 0] vs 0)
            · rw [Eval.eval, hs1]
              exact outcome_then (sliceFrom_outcome vs 0)
          | _ =>
            simp [reject, throw, throwThe, MonadExceptOf.throw] at h
      -- A call of `len`, a conversion, or a translated function.
      · next sp sp' f args =>
        cases hf : env.has f with
        | true => simp [hf] at h
        | false =>
        have hl : ρs.lookup f = none := scoped_none hs hf
        cases hbi : Eval.builtin ctx.program f with
        | some bi =>
          rw [hp] at hbi
          by_cases hap : bi = .append
          · subst hap
            simp only [hf, hp, hbi, Bool.false_eq_true, ↓reduceIte] at h
            match args, h with
            | [], h => exact absurd h reject_ne_ok
            | a :: es, h =>
              simp only [pure_bind, bind_ok] at h
              obtain ⟨⟨ca, ta⟩, hca, h⟩ := h
              cases ta with
              | slice et =>
                simp only [bind_ok] at h
                obtain ⟨codes, hcodes, _, hk, h⟩ := h
                have hk := anyOrder_ok hk
                tm_simp at h
                obtain ⟨-, rfl, -⟩ := h
                obtain ⟨x, y, hx, hy, happ⟩ := out_ext2 hv
                simp only [IR.Expr.eval, Option.bind_eq_bind] at hy
                cases hws : IR.Expr.evalList fs fuel ρo (codes.map (·.1)) with
                | none => simp [hws] at hy
                | some ws =>
                  simp [hws] at hy
                  subst hy
                  cases x <;> simp [IR.ExprExt.apply] at happ
                  subst happ
                  obtain ⟨da, hda, hia, hea⟩ := ihe env a ca _ hca ρs ρo _ ha hs hx
                  obtain ⟨db, hdb, hib, heb⟩ := iha env es codes hcodes ρs ρo ws ha hs hws
                  refine ⟨da ++ (db ++ []), ?_, by
                    simp only [divisors, divisors.divisorsList]
                    exact checkVals_append hia (checkVals_append hib checkVals_nil), ?_⟩
                  · simp only [divisors, divisors.divisorsList]
                    exact evalList_append hda (evalList_append hdb evalList_nil)
                  · rw [eval_append p fuel ρs sp sp' f a es hbi hl, hea, heb, both_outcome (fun _ => hk) hia hib, ← List.append_assoc]
                    exact outcome_then (by simp [Eval.appendVals, hc.1, Res.lift, outcome_nil])
              | _ => exact absurd h reject_ne_ok
          by_cases hmk : bi = .make
          · subst hmk
            simp only [hf, hp, hbi, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, pure_bind] at h
            match args, h with
            | e :: sizes, h =>
              cases e <;> try exact absurd h reject_ne_ok
              rename_i tsp te
              cases hbt : basicTypeOf ctx te with
              | none => simp [hbt] at h
              | some et =>
                simp only [hbt] at h
                tm_simp at h
                obtain ⟨hsz, rfl, -⟩ := h
                simp [IR.Expr.eval, IR.Expr.evalList] at hv
                subst hv
                refine ⟨[], by simp [divisors, divisors.divisorsList, IR.Expr.evalList], checkVals_nil, ?_⟩
                rw [eval_make p fuel ρs sp sp' tsp f te sizes hbi hl]
                exact make_sizes p fuel ρs te hsz
            | [], h => exact absurd h reject_ne_ok
          match args, h with
          | [arg], h =>
            have hev := eval_builtin p fuel ρs sp sp' f arg hbi hl hap hmk
            simp only [hf, hp, hbi, hap, hmk, Bool.false_eq_true, ↓reduceIte, bind_ok, pure_bind] at h
            obtain ⟨⟨ca, tc⟩, hca, h⟩ := h
            cases bi with
            | len =>
              cases tc with
              | string | slice _ =>
                simp only [pure_ok, Prod.mk.injEq] at h
                obtain ⟨rfl, -⟩ := h
                obtain ⟨x, hx, happ⟩ := out_ext1 hv
                obtain ⟨ds, hds, hint, he⟩ := ihe env arg ca _ hca ρs ρo x ha hs hx
                cases x <;> simp [IR.ExprExt.apply] at happ
                subst happ
                refine ⟨ds ++ [], by simpa [divisors, divisors.divisorsList] using hds,
                  by simpa [divisors, divisors.divisorsList] using hint, ?_⟩
                rw [hev, he]
                exact outcome_then (by simp [Eval.applyBuiltin, hc.1, outcome_nil, sliceLen, byteLen_eq]; try rfl)
              | _ => simp [reject, throw, throwThe, MonadExceptOf.throw] at h
            | toInt | toInt64 =>
              by_cases htc : tc.isNum = true
              · simp only [htc, ↓reduceIte, pure_ok, Prod.mk.injEq] at h
                obtain ⟨rfl, -⟩ := h
                obtain ⟨ds, hds, hint, he⟩ := ihe env arg ca tc hca ρs ρo v ha hs hv
                refine ⟨ds ++ [], by simpa using hds, by simpa [divisors, divisors.divisorsList] using hint, ?_⟩
                rw [hev, he]
                exact outcome_then (by simp [Eval.applyBuiltin, outcome_nil])
              · simp [htc] at h
            | convert u =>
              by_cases hbs : basicType u = some .string
              · -- A conversion to a type over `string` keeps a string.
                have hu : u = "string" := by
                  revert hbs; unfold basicType; split <;> simp
                simp only [hbs] at h
                split at h
                · simp only [pure_ok, Prod.mk.injEq] at h
                  obtain ⟨rfl, -⟩ := h
                  obtain ⟨x, hx, happ⟩ := out_ext1 hv
                  obtain ⟨ds, hds, hint, he⟩ := ihe env arg ca _ hca ρs ρo x ha hs hx
                  cases x <;> simp [IR.ExprExt.apply] at happ
                  subst happ
                  refine ⟨ds ++ [], by simpa [divisors, divisors.divisorsList] using hds,
                    by simpa [divisors, divisors.divisorsList] using hint, ?_⟩
                  rw [hev, he]
                  exact outcome_then (by simp [Eval.applyBuiltin, hu, outcome_nil])
                · exact absurd h reject_ne_ok
              -- A conversion to a type of the package over `int`, `int64`
              -- or `bool` keeps the value.
              have hu : u ≠ "string" → Eval.applyBuiltin p.lengthLimit (.convert u) v = some v := by
                intro hu; simp [Eval.applyBuiltin, hu]
              have hok : ∀ t', (match basicType u with
                  | some .int => if tc.isNum then pure (ca, Ty.int) else reject sp "the subset converts only integers to an integer type"
                  | some .int64 => if tc.isNum then pure (ca, Ty.int64) else reject sp "the subset converts only integers to an integer type"
                  | some .bool => if tc = .bool then pure (ca, Ty.bool) else reject sp "the subset converts only a bool to a bool type"
                  | some .string =>
                    if tc = .string then pure (.ext .asString [ca], .string)
                    else reject sp "the subset converts only a string to a string type"
                  | _ => reject sp s!"the subset leaves out conversions to '{f}'" : TM (IR.Expr × Ty)) = .ok (c, t') →
                  c = ca ∧ u ≠ "string" := by
                intro t' h'
                cases hb : basicType u with
                | none => simp [hb] at h'
                | some bt =>
                  have hs : u ≠ "string" := by
                    rintro rfl; exact hbs (by simp [basicType])
                  cases bt <;> simp [hb] at h' <;> (try split at h') <;>
                    simp_all [pure_ok]
              obtain ⟨rfl, hus⟩ := hok t h
              obtain ⟨ds, hds, hint, he⟩ := ihe env arg c tc hca ρs ρo v ha hs hv
              refine ⟨ds ++ [], by simpa using hds, by simpa [divisors, divisors.divisorsList] using hint, ?_⟩
              rw [hev, he]
              exact outcome_then (by simp [hu hus, outcome_nil])
            | append => exact absurd rfl hap
            | make => exact absurd rfl hmk
          | [], h => simp [hf, hp, hbi, hap, hmk] at h
          | _ :: _ :: _, h => simp [hf, hp, hbi, hap, hmk] at h
        | none =>
          cases hsig : ctx.known.find? (·.name == f) with
          | none => simp [hf, hbi, hsig] at h
          | some sig =>
            simp only [hf, hbi, hsig, Bool.false_eq_true, ↓reduceIte, bind_ok] at h
            obtain ⟨_, -, h⟩ := h
            cases hpanic : sig.panics
            · simp only [hpanic, Bool.false_eq_true, ↓reduceIte, pure_bind] at h
              simp only [bind_ok] at h
              obtain ⟨codes, hcodes, h⟩ := h
              cases hfit : argsFit codes sig.params
              · simp [hfit, reject, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
              simp only [hfit, ↓reduceIte, pure, Except.pure, Except.ok.injEq,
                Prod.mk.injEq] at h
              obtain ⟨hc', -⟩ := h
              subst hc'
              rw [out_call] at hv
              cases hvs : IR.Expr.evalList fs fuel ρo (codes.map (·.1)) with
              | none => simp [hvs] at hv
              | some vs =>
                simp only [hvs, Option.bind_some] at hv
                obtain ⟨ds, hds, hint, hargs⟩ := iha env _ codes hcodes ρs ρo vs ha hs hvs
                refine ⟨ds, by simpa [divisors] using hds, by simpa [divisors] using hint, ?_⟩
                rw [hp] at hbi hargs
                rw [eval_call p fuel ρs sp sp' f args hbi, hl]
                try simp only [Bool.false_eq_true, ↓reduceIte]
                rw [hargs]
                simp only [andThen_outcome, hc.2 f vs _ (callR_of_callO hv)]
                exact outcome_some ds v
            · simp [hpanic, reject, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
      -- `errors.New(s)`.
      · rename_i a
        split at h
        · exact absurd h reject_ne_ok
        · next hpk =>
          simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at hpk
          simp only [bind_ok] at h
          obtain ⟨⟨ca, ta⟩, hca, h⟩ := h
          cases ta <;> simp only [pure_ok, Prod.mk.injEq] at h <;> try exact absurd h reject_ne_ok
          obtain ⟨rfl, -⟩ := h
          obtain ⟨x, hx, hap⟩ := out_ext1 hv
          obtain ⟨ds, hds, hint, he⟩ := ihe env a ca _ hca ρs ρo x ha hs hx
          cases x <;> simp [IR.ExprExt.apply] at hap
          subst hap
          refine ⟨ds, by simpa [divisors, divisors.divisorsList] using hds, by simpa [divisors, divisors.divisorsList] using hint, ?_⟩
          rw [eval_errorsNew (hl := scoped_none hs (by simpa [Pure.Env.has] using hpk.1))
            (hi := by rw [← hp]; simpa using hpk.2), he]
          unfold outcome
          cases firstFault ds <;> rfl
      -- `fmt.Errorf(f, e)`.
      · rename_i f a
        split at h
        · exact absurd h reject_ne_ok
        · next hpk =>
          simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at hpk
          simp only [bind_ok] at h
          obtain ⟨⟨ca, ta⟩, hca, h⟩ := h
          cases ta <;> simp only [pure_ok, Prod.mk.injEq] at h <;> try exact absurd h reject_ne_ok
          obtain ⟨rfl, -⟩ := h
          obtain ⟨x, hx, hap⟩ := out_ext1 hv
          obtain ⟨ds, hds, hint, he⟩ := ihe env a ca _ hca ρs ρo x ha hs hx
          cases x <;> simp [IR.ExprExt.apply] at hap
          subst hap
          refine ⟨ds, by simpa [divisors, divisors.divisorsList] using hds, by simpa [divisors, divisors.divisorsList] using hint, ?_⟩
          rw [eval_errorf (hl := scoped_none hs (by simpa [Pure.Env.has] using hpk.1.1))
            (hi := by rw [← hp]; simpa using hpk.1.2) (hf := hpk.2), he]
          unfold outcome
          cases firstFault ds <;> rfl
      -- `x.M(…)`: a call of the method's function with `x` first.
      · next sp x m args _ _ =>
        split at h
        · exact absurd h reject_ne_ok
        next hpx =>
        simp only [Bool.not_eq_true] at hpx
        simp only [bind_ok] at h
        obtain ⟨codes, hcodes, h⟩ := h
        cases hhd : codes.head? with
        | none => simp [hhd, reject, throw, throwThe, MonadExceptOf.throw] at h
        | some hd =>
          obtain ⟨cx, tx⟩ := hd
          cases tx with
          | strct t =>
            simp only [hhd] at h
            cases hm : (List.lookup m ctx.program.methods == some (Eval.methodName t m))
            · simp [hm, reject, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
            have hm' : p.methods.lookup m = some (Eval.methodName t m) := by
              rw [← hp]; simpa using hm
            simp only [hm, ↓reduceIte, pure_bind] at h
            cases hsig : ctx.known.find? (·.name == Eval.methodName t m) with
            | none => simp [hsig, reject, throw, throwThe, MonadExceptOf.throw] at h
            | some sig =>
              simp only [hsig] at h
              cases hpanic : sig.panics
              · simp only [hpanic, Bool.false_eq_true, ↓reduceIte] at h
                by_cases hst : Eval.methodName t m ∈ ctx.program.stateful ∨
                    Eval.methodName t m ∈ ctx.program.writers
                · simp [hst] at h
                have hst' : p.stateful.contains (Eval.methodName t m) = false ∧
                    p.writers.contains (Eval.methodName t m) = false := by
                  rw [← hp]; simpa using hst
                rw [if_neg (by simpa using hst)] at h
                cases hfit : argsFit codes sig.params
                · simp [hfit, reject, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
                simp only [hfit, ↓reduceIte, pure, Except.pure, Except.ok.injEq,
                  Prod.mk.injEq] at h
                obtain ⟨hc', -⟩ := h
                subst hc'
                rw [out_call] at hv
                cases hvs : IR.Expr.evalList fs fuel ρo (codes.map (·.1)) with
                | none => simp [hvs] at hv
                | some vs =>
                  simp only [hvs, Option.bind_some] at hv
                  obtain ⟨ds, hds, hint, hargs⟩ := iha env (x :: args) codes hcodes ρs ρo vs ha hs hvs
                  refine ⟨ds, by simpa [divisors] using hds, by simpa [divisors] using hint, ?_⟩
                  rw [eval_method p fuel ρs _ _ x m _ args hm' hst'.1 hst'.2 hpx, hargs]
                  simp only [andThen_outcome, hc.2 _ vs _ (callR_of_callO hv)]
                  exact outcome_some ds v
              · simp [hpanic, reject, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
          | _ => simp [hhd, reject, throw, throwThe, MonadExceptOf.throw] at h
      -- `x.f`: a field of a struct.
      · next sp x f =>
        simp only [bind_ok] at h
        obtain ⟨⟨cx, tx⟩, hcx, h⟩ := h
        cases tx with
        | strct name =>
          cases hst : structTys ctx name with
          | none => simp [hst] at h
          | some tys =>
            cases hft : tys.lookup f with
            | none => simp [hst, hft] at h
            | some ft =>
              simp only [hst, hft, pure_ok, Prod.mk.injEq] at h
              obtain ⟨rfl, -⟩ := h
              simp only [IR.Expr.eval, Option.bind_eq_bind] at hv
              cases hw : IR.Expr.eval fs fuel ρo cx with
              | none => simp [hw] at hv
              | some w =>
                simp only [hw, Option.bind_some] at hv
                obtain ⟨ds, hds, hint, he⟩ := ihe env x cx _ hcx ρs ρo w ha hs hw
                refine ⟨ds, by simpa [divisors] using hds, by simpa [divisors] using hint, ?_⟩
                rw [Eval.eval, he]
                have := outcome_then (da := ds) (db := []) (a := w) (w := v)
                  (g := fun u => Res.lift (Eval.fieldOf u f)) (by simp [Res.lift, hv, outcome_nil])
                simpa using this
        | _ => simp at h
      -- `S{…}`: a struct literal.
      · next sp tsp name elts =>
        cases hst : structTys ctx name with
        | none => simp [hst] at h
        | some tys =>
          obtain ⟨fields, hfl, hnd, hft⟩ := structTys_some (depth := 63) hst
          have hnames := fieldTys_names hft
          simp only [hst] at h
          rw [hp] at hfl
          by_cases he : elts = []
          · subst he
            simp only [List.isEmpty_nil, ↓reduceIte, pure_ok, Prod.mk.injEq] at h
            obtain ⟨rfl, -⟩ := h
            obtain ⟨ws, rfl, hm⟩ := zero_struct hst (by rw [hp]; exact hfl) hv
            rw [hp] at hm
            have hd := elemZero_divisors ctx (.strct name)
            refine ⟨[], by simp [hd, IR.Expr.evalList], by simp [hd, checkVals_nil], ?_⟩
            rw [Eval.eval]
            simp only [hfl, Eval.evalElems, Res.andThen_ok, structLit_empty, hm]
            rfl
          · have he' : elts.isEmpty = false := List.isEmpty_eq_false_iff.mpr he
            simp only [he', Bool.false_eq_true, ↓reduceIte] at h
            by_cases hpart : (elts.any (Eval.keyName? · |>.isSome) &&
                !keysInOrder elts (tys.map (·.1))) = true
            · simp only [hpart, ↓reduceIte] at h
              cases hks : elts.mapM Eval.keyName? with
              | none => simp [hks, reject, throw, throwThe, MonadExceptOf.throw] at h
              | some keys =>
              simp only [hks] at h
              tm_simp at h
              obtain ⟨codes, hcodes, h⟩ := h
              obtain ⟨keys', codes', hok⟩ : ∃ ks cs, orderKeyed tys keys codes = (ks, cs) := ⟨_, _, rfl⟩
              simp only [hok] at h
              rw [show Eval.structDepth - 1 = 63 from rfl] at h
              cases hfk : fillKeyed (zeroAt ctx 63) tys keys' codes' with
              | none => simp [hfk, reject, throw, throwThe, MonadExceptOf.throw] at h
              | some fl =>
              simp only [hfk, pure_ok, Prod.mk.injEq] at h
              obtain ⟨rfl, -⟩ := h
              simp only [IR.Expr.eval, Option.bind_eq_bind] at hv
              cases hws : IR.Expr.evalFields fs fuel ρo fl with
              | none => simp [hws] at hv
              | some ws =>
              simp [hws] at hv
              subst hv
              obtain ⟨vs', hvs', hd', hsub, hm⟩ := fillKeyed_sound hft hnd hfk hws
              obtain ⟨vs, hvs, hkn, hin, hlk, hde⟩ := orderKeyed_sound hok hvs' (hsub.nodup hnd)
                (by rw [hnames]; exact fun k hk => hsub.subset hk)
              have hd := hd'.trans hde
              obtain ⟨ds, hds, hint, hargs⟩ := iha env _ codes hcodes ρs ρo vs ha hs hvs
              refine ⟨ds, by simpa [divisors, hd] using hds, by simpa [divisors, hd] using hint, ?_⟩
              have hm' := hm (fun f => (keys.zip vs).lookup f)
                (fun f hf => (hlk f (by rw [hnames]; exact hf)).symm)
              rw [hp] at hm'
              rw [Eval.eval]
              simp only [hfl]
              rw [evalElems_eq, hargs]
              have := outcome_then (da := ds) (db := []) (a := vs) (w := Val.strct ws)
                (g := fun us => Res.lift (Eval.structLit p fields elts us))
                (by simp [Res.lift, structLit_keyed p fields elts vs hks hkn (by rw [← hnames]; exact hin), hm', outcome_nil])
              simpa using this
            simp only [hpart, Bool.false_eq_true, ↓reduceIte] at h
            tm_simp at h
            obtain ⟨hko, codes, hcodes, hfit, rfl, -⟩ := h
            have hk : elts.any (Eval.keyName? · |>.isSome) = true →
                elts.map Eval.keyName? = fields.map (some ·.1) := by
              intro hany
              simp only [keysInOrder, hany, Bool.not_true, Bool.false_or, beq_iff_eq] at hko
              rw [hko, hnames, List.map_map]; rfl
            have hlen : codes.length = tys.length := by
              simp only [argsFit, Bool.and_eq_true, beq_iff_eq] at hfit
              simpa using hfit.1
            have hlen' : (tys.map (·.1)).length = (codes.map (·.1)).length := by simp [hlen]
            simp only [IR.Expr.eval, Option.bind_eq_bind] at hv
            cases hws : IR.Expr.evalFields fs fuel ρo ((tys.map (·.1)).zip (codes.map (·.1))) with
            | none => simp [hws] at hv
            | some ws =>
              simp [hws] at hv
              subst hv
              obtain ⟨vs, hvs, rfl⟩ := evalFields_zip hlen' hws
              obtain ⟨ds, hds, hint, hargs⟩ := iha env _ codes hcodes ρs ρo vs ha hs hvs
              refine ⟨ds, ?_, by simpa [divisors, divisorsFields_zip hlen'] using hint, ?_⟩
              · simpa [divisors, divisorsFields_zip hlen'] using hds
              · have hvl : vs.length = fields.length := by
                  have h1 := evalList_length hvs
                  have h2 := congrArg List.length hnames
                  simp only [List.length_map] at h1 h2
                  omega
                rw [Eval.eval]
                simp only [hfl]
                rw [evalElems_eq, hargs]
                rw [hnames]
                have := outcome_then (da := ds) (db := []) (a := vs)
                  (w := Val.strct ((fields.map (·.1)).zip vs))
                  (g := fun us => Res.lift (Eval.structLit p fields elts us))
                  (by simp [Res.lift, structLit_all p fields elts vs he hnd hvl hk, outcome_nil])
                simpa using this
      -- `[]T{…}`: a slice literal.
      · next sp tsp te elts =>
        cases hbt : elemTypeOf ctx te with
        | none => simp [hbt, reject, throw, throwThe, MonadExceptOf.throw] at h
        | some et =>
          simp only [hbt] at h
          split at h
          · next hkeyed =>
            cases hps : Eval.slicePositions 0 elts with
            | none => simp [hps, reject, throw, throwThe, MonadExceptOf.throw] at h
            | some ps =>
            simp only [hps] at h
            split at h
            · simp [reject, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
            · simp [reject, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
            next hns hnsl =>
            tm_simp at h
            obtain ⟨codes, hcodes, hfit, rfl, -⟩ := h
            have hbasic : basicTypeOf ctx te = some et ∧ Eval.zeroOf p te = Eval.basicZeroOf p te := by
              cases te with
              | ident _ name =>
                simp only [elemTypeOf] at hbt
                split at hbt
                · simp at hbt; subst hbt; exact absurd rfl (hns _)
                · next hs =>
                  refine ⟨hbt, ?_⟩
                  have : p.structs.lookup name = none := by
                    rw [← hp]; cases h' : ctx.program.structs.lookup name
                    · rfl
                    · simp [h'] at hs
                  simp [Eval.zeroOf, this]
              | sliceType _ e =>
                simp only [elemTypeOf, Option.map_eq_map, Option.map_eq_some_iff] at hbt
                obtain ⟨_, -, rfl⟩ := hbt
                exact absurd rfl (hnsl _)
              | _ => simp [elemTypeOf] at hbt
            obtain ⟨w0, hw0⟩ : ∃ w0, IR.Expr.eval fs fuel ρo (zeroCode et) = some w0 := by
              have hb : ∀ u, basicType u = some et → ∃ w0, IR.Expr.eval fs fuel ρo (zeroCode et) = some w0 := by
                intro u hu
                unfold basicType at hu
                split at hu <;> simp only [Option.some.injEq, reduceCtorEq] at hu <;> subst hu <;>
                  simp [zeroCode, IR.Expr.eval]
              have h1 := hbasic.1
              unfold basicTypeOf at h1
              split at h1
              · split at h1
                · exact hb _ h1
                · split at h1
                  · simp at h1
                  · exact hb _ h1
              · simp at h1
            have hz := basic_zero hbasic.1 hw0
            rw [hp] at hz
            have hlen : ps.length = (codes.map (·.1)).length := by
              rw [slicePositions_length elts 0 ps hps, List.length_map, translateArgs_length hcodes,
                List.length_map]
            simp only [IR.Expr.eval, Option.bind_eq_bind] at hv
            rw [evalList_placeAt hw0 0 ps _ hlen] at hv
            cases hvs : IR.Expr.evalList fs fuel ρo (codes.map (·.1)) with
            | none => simp [hvs] at hv
            | some vs =>
              simp [hvs] at hv
              subst hv
              obtain ⟨ds, hds, hint, hargs⟩ := iha env _ codes hcodes ρs ρo vs ha hs hvs
              have hzd : divisors (zeroCode et) = [] := by
                cases et <;> simp [zeroCode, divisors, divisors.divisorsList]
              refine ⟨ds, ?_, ?_, ?_⟩
              · simp only [divisors]
                rw [divisorsList_placeAt hzd, hlen, List.take_length]
                exact hds
              · simp only [divisors]
                rw [divisorsList_placeAt hzd, hlen, List.take_length]
                exact hint
              · rw [Eval.eval]
                simp only [hkeyed, ↓reduceIte, hps, hbasic.2, hz, evalElems_eq, hargs]
                exact outcome_map ds vs _
          next hkey =>
          tm_simp at h
          obtain ⟨codes, hcodes, hfit, rfl, -⟩ := h
          simp only [IR.Expr.eval, Option.bind_eq_bind] at hv
          cases hvs : IR.Expr.evalList fs fuel ρo (codes.map (·.1)) with
          | none => simp [hvs] at hv
          | some vs =>
            simp [hvs] at hv
            subst hv
            obtain ⟨ds, hds, hint, hargs⟩ := iha env elts codes hcodes ρs ρo vs ha hs hvs
            refine ⟨ds, by simpa [divisors] using hds, by simpa [divisors] using hint, ?_⟩
            rw [Eval.eval]
            simp only [Bool.not_eq_true] at hkey
            simp only [hkey, Bool.false_eq_true, ↓reduceIte, hargs]
            exact outcome_map ds vs Val.slice
      · exact absurd h reject_ne_ok
    · cases es with
      | nil =>
        simp only [translateArgs, pure_ok] at h
        subst h
        intro ρs ρo vs _ _ hv
        simp [IR.Expr.evalList] at hv
        subst hv
        exact ⟨[], by simp [divisors.divisorsList, IR.Expr.evalList], checkVals_nil,
          by simp [Eval.evalList, outcome_nil]⟩
      | cons e es =>
        simp only [translateArgs] at h
        rw [bind_ok] at h
        obtain ⟨⟨c, t⟩, hc', h⟩ := h
        rw [bind_ok] at h
        obtain ⟨cs', hcs, h⟩ := h
        rw [bind_ok] at h
        obtain ⟨_, hk, h⟩ := h
        have hk := anyOrder_ok hk
        simp only [pure_ok] at h
        subst h
        intro ρs ρo vs ha hs hv
        simp only [List.map_cons, IR.Expr.evalList] at hv
        cases hw : IR.Expr.eval fs fuel ρo c with
        | none => simp [hw] at hv
        | some w =>
          cases hws : IR.Expr.evalList fs fuel ρo (cs'.map (·.1)) with
          | none => simp [hw, hws] at hv
          | some ws =>
            simp [hw, hws] at hv
            subst hv
            obtain ⟨d1, hd1, hi1, he1⟩ := ihe env e c t hc' ρs ρo w ha hs hw
            obtain ⟨d2, hd2, hi2, he2⟩ := iha env es cs' hcs ρs ρo ws ha hs hws
            refine ⟨d1 ++ d2, ?_, checkVals_append hi1 hi2, ?_⟩
            · simp only [List.map_cons, divisors.divisorsList]
              exact evalList_append hd1 hd2
            · rw [Eval.evalList, he1, he2, both_outcome (fun _ => hk) hi1 hi2]
              exact outcome_map _ (w, ws) fun x => x.1 :: x.2

/-- The code that the translator gives for an expression gives a value only
when the interpreter gives the same value for the expression, or panics
because a divisor of the code is zero. -/
theorem expr_sound {ctx : Ctx} (hp : ctx.program = p.toProgram) (hc : CallsAgree p fs fuel) {n : Nat}
    {env : Pure.Env} {e : Expr} {c : IR.Expr} {t : Ty} (h : translateExpr ctx env n e = .ok (c, t))
    {ρs ρo : Eval.Env} {v : Val} (ha : Agree ρs ρo) (hs : Scoped env ρs)
    (hv : IR.Expr.eval fs fuel ρo c = some v) :
    ∃ ds, IR.Expr.evalList fs fuel ρo (divisors c) = some ds ∧ CheckVals (divisors c) ds ∧
      Eval.eval p fuel ρs e = some (outcome ds v) :=
  (expr_sound_aux fs fuel p hp hc n).1 env e c t h ρs ρo v ha hs hv

/-- `xs[i] = v` on a slice gives the list with `v` at `i`, unless the test of
the index fails. -/
theorem setIndex_outcome (vs : List Val) (i : Int) (v : Val) :
    Eval.setIndex (.slice vs) (.int i) v =
      some (outcome [.fault (sliceFault vs i)] (Val.slice (sliceSet vs i v))) := by
  unfold Eval.setIndex outcome sliceFault
  by_cases hb : 0 ≤ i ∧ i.toNat < vs.length
  · have hb' : 0 ≤ i ∧ i < sliceLen vs := by unfold sliceLen; omega
    simp only [hb, hb', and_self, if_true, firstFault, fault, Option.or_none, Option.map]
    simp [sliceSet, hb.1]
  · have hb' : ¬ (0 ≤ i ∧ i < sliceLen vs) := by unfold sliceLen; omega
    simp only [hb, hb', if_false, firstFault, fault, Option.or_none, Option.map]

/-- The code of `x[i] = e` gives a slice only when the interpreter evaluates
the index and the value to the same slice, or panics because a check of
the code fails. -/
theorem setIndex_sound {ctx : Ctx} (hp : ctx.program = p.toProgram) (hc : CallsAgree p fs fuel)
    {env : Pure.Env} {i e : Expr} {ci ce : IR.Expr} {ti te : Ty}
    (h : translateArgs ctx env exprFuel [i, e] = .ok [(ci, ti), (ce, te)])
    {ρs ρo : Eval.Env} {x : String} {w : Val} (ha : Agree ρs ρo) (hs : Scoped env ρs)
    (hv : IR.Expr.eval fs fuel ρo (.ext .sliceSet [.var x, ci, ce]) = some w) :
    ∃ ds old, IR.Expr.evalList fs fuel ρo (divisors (.ext .sliceSet [.var x, ci, ce])) = some ds ∧
      CheckVals (divisors (.ext .sliceSet [.var x, ci, ce])) ds ∧ ρs.lookup x = some old ∧
      ((Eval.evalList p fuel ρs [i, e]).andThen fun
          | [vi, ve] => Eval.setIndex old vi ve
          | _ => none) = some (outcome ds w) := by
  obtain ⟨a, y, z, hx, hy, hz, happ⟩ := out_ext3 hv
  simp only [IR.Expr.eval] at hx
  have hl : IR.Expr.evalList fs fuel ρo ([(ci, ti), (ce, te)].map (·.1)) = some [y, z] := by
    simp [IR.Expr.evalList, hy, hz]
  obtain ⟨ds, hds, hck, hev⟩ := (expr_sound_aux fs fuel p hp hc exprFuel).2 env _ _ h ρs ρo _ ha hs hl
  cases a <;> cases y <;> simp [IR.ExprExt.apply] at happ
  next vs k =>
  subst happ
  have hfault : IR.Expr.eval fs fuel ρo (.ext .sliceFault [.var x, ci]) =
      some (.fault (sliceFault vs k)) := by
    simp [IR.Expr.eval, IR.Expr.evalList, hx, hy, IR.ExprExt.apply]
  refine ⟨ds ++ [.fault (sliceFault vs k)], .slice vs, ?_, ?_, ?_, ?_⟩
  · have hd : divisors (.ext .sliceSet [.var x, ci, ce]) =
        divisors.divisorsList ([(ci, ti), (ce, te)].map (·.1)) ++ [.ext .sliceFault [.var x, ci]] := by
      simp [divisors, divisors.divisorsList]
    rw [hd]
    exact evalList_append hds (evalList_single hfault)
  · simpa [divisors, divisors.divisorsList] using checkVals_append hck (checkVals_slice [.var x, ci] vs k)
  · rw [ha x]; exact hx
  · rw [hev]
    exact outcome_then (setIndex_outcome vs k z)

end tolean.Go.Proof
