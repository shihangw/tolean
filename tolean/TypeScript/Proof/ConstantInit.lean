import tolean.TypeScript.Proof.ExprBase

/-!
The value of a module constant's initializer. The IR evaluates the output of
each initializer once, in program order, in a table of the constants before
it. `constAgrees` ties that output to the source initializer, and this file
shows that the value it gives is the one `Eval.constantExpr` gives.
-/
namespace tolean.TypeScript.Proof

open tolean.TypeScript tolean.TypeScript.Syntax tolean.TypeScript.Translate
open tolean.TypeScript.Eval (Val)

variable {N : Type} [JSNumber N]

theorem eval_stripAscribe [IR.Constants N] (fs : List (DeclRef × List String × IR.Body)) (fuel : Nat)
    (ρ : Eval.Env N) (x : IR.Expr) :
    IR.Expr.eval fs fuel ρ (stripAscribe x) = IR.Expr.eval fs fuel ρ x := by
  cases x
  case ascribe x t => rw [stripAscribe, IR.Expr.eval, eval_stripAscribe fs fuel ρ x]
  case decide x => rw [stripAscribe, IR.Expr.eval, eval_stripAscribe fs fuel ρ x]
  all_goals rfl

omit [JSNumber N] in
theorem numberOpOf_binary [JSNumber N] {op : BinOp} {nop : IR.NumberOp} {swap : Bool}
    (h : numberOpOf op = some (nop, swap)) (a b : N) :
    Eval.binary op (.num a) (.num b) = some (if swap then nop.apply b a else nop.apply a b) := by
  cases op <;> simp [numberOpOf] at h <;> obtain ⟨rfl, rfl⟩ := h <;> rfl

omit [JSNumber N] in
theorem intOpIs_binary [JSNumber N] {op : BinOp} {iop : IR.IntOp} (h : intOpIs op iop = true) (a b : Int) :
    Eval.binary (N := N) op (.int a) (.int b) = some (.int (iop.apply a b)) := by
  cases op <;> cases iop <;> simp [intOpIs] at h <;> rfl

omit [JSNumber N] in
theorem orderIs_binary [JSNumber N] {op : BinOp} {o : IR.Order} (h : orderIs op o = true) (a b : Int) :
    Eval.binary (N := N) op (.int a) (.int b) = some (.bool (o.apply a b)) := by
  cases op <;> cases o <;> simp [orderIs] at h <;> rfl

omit [JSNumber N] in
theorem bigintOpOf_binary [JSNumber N] {op : BinOp} {b : IR.BigintOp} (h : bigintOpOf op = some b) (x y : Int) :
    Eval.binary (N := N) op (.int x) (.int y) = some (.int (b.apply x y)) := by
  cases op <;> simp [bigintOpOf] at h <;> subst h <;> rfl

omit [JSNumber N] in
theorem stringOrderOf_binary [JSNumber N] {op : BinOp} {le swap : Bool} (h : stringOrderOf op = some (le, swap))
    (a b : JSString) :
    Eval.binary (N := N) op (.str a) (.str b) =
      some (.bool (if swap then (if le then b.le a else b.lt a) else (if le then a.le b else a.lt b))) := by
  cases op <;> simp [stringOrderOf] at h <;> obtain ⟨rfl, rfl⟩ := h <;> rfl

omit [JSNumber N] in
theorem concatPair_binary [JSNumber N] {left right : IR.StringPart} (hp : concatPair left right = true)
    {x y : Val N} {sx sy : JSString}
    (hx : left.toStr x = some sx) (hy : right.toStr y = some sy) :
    Eval.binary .add x y = some (.str (sx ++ sy)) := by
  cases left <;> cases right <;> simp [concatPair] at hp <;>
    cases x <;> cases y <;> simp_all [IR.StringPart.toStr, Eval.binary]

/-- The operators that `constantExpr` applies through `binary`. -/
def BinaryOp (op : BinOp) : Prop := op ≠ .and ∧ op ≠ .or ∧ op ≠ .coalesce ∧ op ≠ .instanceof

theorem numberOpOf_op {op : BinOp} {p : IR.NumberOp × Bool} (h : numberOpOf op = some p) : BinaryOp op := by
  cases op <;> simp [numberOpOf, BinaryOp] at h ⊢

theorem intOpIs_op {op : BinOp} {iop : IR.IntOp} (h : intOpIs op iop = true) : BinaryOp op := by
  cases op <;> cases iop <;> simp [intOpIs, BinaryOp] at h ⊢

theorem orderIs_op {op : BinOp} {o : IR.Order} (h : orderIs op o = true) : BinaryOp op := by
  cases op <;> cases o <;> simp [orderIs, BinaryOp] at h ⊢

theorem bigintOpOf_op {op : BinOp} {b : IR.BigintOp} (h : bigintOpOf op = some b) : BinaryOp op := by
  cases op <;> simp [bigintOpOf, BinaryOp] at h ⊢

theorem stringOrderOf_op {op : BinOp} {p : Bool × Bool} (h : stringOrderOf op = some p) : BinaryOp op := by
  cases op <;> simp [stringOrderOf, BinaryOp] at h ⊢

omit [JSNumber N] in
theorem divisionIs_binary [JSNumber N] {op : BinOp} {d : IR.Division} (h : divisionIs op d = true)
    {x y : Int} (hy : y ≠ 0) : Eval.binary (N := N) op (.int x) (.int y) = some (.int (d.apply x y)) := by
  cases op <;> cases d <;> simp [divisionIs] at h <;> simp [Eval.binary, hy, IR.Division.apply]

theorem divisionIs_op {op : BinOp} {d : IR.Division} (h : divisionIs op d = true) : BinaryOp op := by
  cases op <;> cases d <;> simp [divisionIs, BinaryOp] at h ⊢

omit [JSNumber N] in
/-- A nonzero bigint literal, perhaps negated or in parentheses, has a
nonzero value. -/
theorem constantExpr_nonzero [JSNumber N] {read : String → Option (Val N)} (r : Expr) {q : Int}
    (h : isNonzeroBigintLiteral r = true) (hv : Eval.constantExpr read r = some (.int q)) : q ≠ 0 := by
  cases r with
  | paren _ e =>
    simp only [isNonzeroBigintLiteral, Eval.constantExpr] at h hv
    exact constantExpr_nonzero e h hv
  | unary _ op e =>
    cases op with
    | neg =>
      simp only [isNonzeroBigintLiteral, Eval.constantExpr] at h hv
      cases he : Eval.constantExpr read e with
      | none => simp [he] at hv
      | some w =>
        cases w <;> simp [he] at hv
        subst hv
        have := constantExpr_nonzero e h he
        omega
    | _ => simp [isNonzeroBigintLiteral] at h
  | bigint _ text =>
    simp only [isNonzeroBigintLiteral, Eval.constantExpr, bigintValue?] at h hv
    simp only [Option.map_eq_some_iff, Val.int.injEq] at hv
    obtain ⟨i, hi, rfl⟩ := hv
    simpa [hi] using h
  | _ => simp [isNonzeroBigintLiteral] at h

omit [JSNumber N] in
/-- A bigint literal, perhaps in parentheses, has the value that
`bigintLiteralNat?` reads. -/
theorem constantExpr_bigintLiteralNat [JSNumber N] {read : String → Option (Val N)} (r : Expr) {k : Nat}
    (h : bigintLiteralNat? r = some k) : Eval.constantExpr read r = some (.int k) := by
  cases r with
  | paren _ e =>
    simp only [bigintLiteralNat?, Eval.constantExpr] at h ⊢
    exact constantExpr_bigintLiteralNat e h
  | bigint _ text =>
    simp only [bigintLiteralNat?, bigintValue?, Option.map_eq_some_iff] at h
    obtain ⟨i, hi, rfl⟩ := h
    have := bigintLiteral_nonneg hi
    simp [Eval.constantExpr, hi]
    omega
  | _ => simp [bigintLiteralNat?] at h

omit [JSNumber N] in
/-- An operator other than `&&`, `||`, `??` and `instanceof` evaluates both
operands, then applies `binary`. -/
theorem constantExpr_binary [JSNumber N] {read : String → Option (Val N)} {sp : Span} {op : BinOp}
    {l r : Expr} (hop : op ≠ .and ∧ op ≠ .or ∧ op ≠ .coalesce ∧ op ≠ .instanceof) :
    Eval.constantExpr read (.binary sp op l r) =
      (do Eval.binary op (← Eval.constantExpr read l) (← Eval.constantExpr read r)) := by
  cases op <;> simp_all [Eval.constantExpr]

omit [JSNumber N] in
theorem bigintBinary_op {op : BinOp} {a b k : Int} (h : bigintBinary op a b = some k) : BinaryOp op := by
  cases op <;> simp [bigintBinary, BinaryOp] at h ⊢

omit [JSNumber N] in
theorem bigintBinary_binary [JSNumber N] {op : BinOp} {a b k : Int} (h : bigintBinary op a b = some k) :
    Eval.binary (N := N) op (.int a) (.int b) = some (.int k) := by
  cases op <;> simp [bigintBinary] at h <;> simp_all [Eval.binary]

omit [JSNumber N] in
/-- When the bigint arithmetic of `bigintValueOf` gives `k`, the interpreter
gives `k` too, provided each name that `values` gives a value has that
value in `read`. -/
theorem bigintValueOf_eval [JSNumber N] {values : String → Option Int} {read : String → Option (Val N)}
    (hvals : ∀ n k, values n = some k → ∀ w, read n = some w → w = .int k) (e : Expr) {k : Int}
    {w : Val N} (h : bigintValueOf values e = some k) (hw : Eval.constantExpr read e = some w) :
    w = .int k := by
  cases e with
  | bigint _ text =>
    simp only [bigintValueOf] at h
    simp [Eval.constantExpr, h] at hw
    exact hw.symm
  | ident _ name => exact hvals name k h w hw
  | paren _ a =>
    simp only [bigintValueOf, Eval.constantExpr] at h hw
    exact bigintValueOf_eval hvals a h hw
  | asConst _ a =>
    simp only [bigintValueOf, Eval.constantExpr] at h hw
    exact bigintValueOf_eval hvals a h hw
  | unary _ op a =>
    cases op with
    | neg =>
      simp only [bigintValueOf, Option.map_eq_some_iff] at h
      obtain ⟨k', hk', rfl⟩ := h
      simp only [Eval.constantExpr] at hw
      cases ha : Eval.constantExpr read a with
      | none => simp [ha] at hw
      | some u =>
        rw [bigintValueOf_eval hvals a hk' ha] at ha
        simp [ha] at hw
        exact hw.symm
    | _ => simp [bigintValueOf] at h
  | binary _ op l r =>
    cases ha : bigintValueOf values l with
    | none => simp [bigintValueOf, ha] at h
    | some a =>
    cases hb : bigintValueOf values r with
    | none => simp [bigintValueOf, ha, hb] at h
    | some b =>
    have hk : bigintBinary op a b = some k := by simpa [bigintValueOf, ha, hb] using h
    have hne := bigintBinary_op hk
    rw [constantExpr_binary hne] at hw
    cases hu : Eval.constantExpr read l with
    | none => simp [hu] at hw
    | some u =>
    cases hu' : Eval.constantExpr read r with
    | none => simp [hu, hu'] at hw
    | some u' =>
    rw [bigintValueOf_eval hvals l ha hu] at hu
    rw [bigintValueOf_eval hvals r hb hu'] at hu'
    simp [hu, hu', bigintBinary_binary hk] at hw
    exact hw.symm
  | _ => simp [bigintValueOf] at h

/-- Two tables of the same names in the same order, where each bigint value
in the first is the value in the second. -/
def BigintAgrees : List (String × Option Int) → List (String × Option (Val N)) → Prop
  | [], [] => True
  | p :: t, p' :: t' =>
    p.1 = p'.1 ∧ (∀ k w, p.2 = some k → p'.2 = some w → w = .int k) ∧ BigintAgrees t t'
  | _, _ => False

omit [JSNumber N] in
theorem BigintAgrees.lookup [JSNumber N] : ∀ {t : List (String × Option Int)} {t' : List (String × Option (Val N))},
    BigintAgrees t t' → ∀ n k, (t.lookup n).join = some k → ∀ w, (t'.lookup n).join = some w → w = .int k
  | [], [], _, n, k, h, _, _ => by simp at h
  | p :: t, p' :: t', ⟨hp, hv, ht⟩, n, k, h, w, hw => by
    simp only [List.lookup] at h hw
    rw [hp] at h
    split at h
    · rename_i heq
      simp only [heq, Option.join_some] at h hw
      exact hv k w h hw
    · rename_i heq
      simp only [heq] at hw
      exact BigintAgrees.lookup ht n k h w hw
  | [], _ :: _, h, _, _, _, _, _ | _ :: _, [], h, _, _, _, _, _ => h.elim

omit [JSNumber N] in
theorem BigintAgrees.append [JSNumber N] : ∀ {t : List (String × Option Int)} {t' : List (String × Option (Val N))}
    {p : String × Option Int} {p' : String × Option (Val N)},
    BigintAgrees t t' → BigintAgrees [p] [p'] → BigintAgrees (t ++ [p]) (t' ++ [p'])
  | [], [], _, _, _, h => h
  | _ :: _, _ :: _, _, _, ⟨hp, hv, ht⟩, h => ⟨hp, hv, BigintAgrees.append ht h⟩
  | [], _ :: _, _, _, h, _ | _ :: _, [], _, _, h, _ => h.elim

omit [JSNumber N] in
theorem bigintTable_fold [JSNumber N] : ∀ (ds : List Decl) (t : List (String × Option Int))
    (t' : List (String × Option (Val N))), BigintAgrees t t' →
    BigintAgrees
      (ds.foldl (fun table d => match d with
        | .exportedVar _ c | .stmt (.varDecl _ c) =>
          if c.kind == .const then
            table ++ [(c.name, c.init.bind (bigintValueOf fun n => (table.lookup n).join))]
          else table
        | _ => table) t)
      (ds.foldl (fun table d => match d with
        | .exportedVar _ c | .stmt (.varDecl _ c) =>
          if c.kind == .const then
            table ++ [(c.name, c.init.bind (Eval.constantExpr fun n => (table.lookup n).join))]
          else table
        | _ => table) t')
  | [], _, _, h => h
  | d :: ds, t, t', h => by
    simp only [List.foldl_cons]
    apply bigintTable_fold ds
    have step : ∀ c : VarDecl, BigintAgrees
        (if c.kind == .const then
          t ++ [(c.name, c.init.bind (bigintValueOf fun n => (t.lookup n).join))] else t)
        (if c.kind == .const then
          t' ++ [(c.name, c.init.bind (Eval.constantExpr fun n => (t'.lookup n).join))] else t') := by
      intro c
      split
      · refine BigintAgrees.append h ⟨rfl, ?_, trivial⟩
        intro k w hk hw
        cases hi : c.init with
        | none => simp [hi] at hk
        | some e =>
          simp only [hi, Option.bind_some] at hk hw
          exact bigintValueOf_eval (BigintAgrees.lookup h) e hk hw
      · exact h
    cases d with
    | exportedVar _ c => exact step c
    | stmt st =>
      cases st with
      | varDecl _ c => exact step c
      | _ => exact h
    | _ => exact h

omit [JSNumber N] in
/-- Each bigint value in `bigintTable` is the interpreter's value of the
constant. -/
theorem bigintTable_agrees [JSNumber N] (ds : List Decl) :
    ∀ n k, ((bigintTable ds).lookup n).join = some k →
      ∀ w, ((Eval.constantTable (N := N) ds).lookup n).join = some w → w = .int k :=
  BigintAgrees.lookup (bigintTable_fold ds [] [] trivial)

variable [IR.Constants N]

section
variable {file : String} {earlier : List String} {big : List (String × Option Int)}
  {read : String → Option (Val N)}

mutual

/-- The output of a checked initializer gives the value that the source
initializer gives, when each earlier constant that it reads has the same
value in the IR's table as `read` gives. -/
theorem constAgrees_eval
    (hr : ∀ name, earlier.contains name = true → ∀ w,
    IR.Constants.values.lookup (⟨file, name⟩ : DeclRef) = some w → read name = some w)
    (hbig : ∀ n k, (big.lookup n).join = some k → ∀ w, read n = some w → w = .int k) :
    ∀ (e : Expr) (x : IR.Expr) (v : Val N), constAgrees file earlier big e x = true →
      IR.Expr.eval [] 0 [] x = some v → Eval.constantExpr read e = some v
  | e, x, v, h, hv => by
    have hv0 := hv
    rw [← eval_stripAscribe] at hv
    unfold constAgrees at h
    have ih := fun a y w (ha : constAgrees file earlier big a y = true)
        (hy : IR.Expr.eval [] 0 [] y = some w) (_ : sizeOf a < sizeOf e) =>
      constAgrees_eval hr hbig a y w ha hy
    generalize stripAscribe x = y at h hv
    split at h
    all_goals try simp only [Bool.and_eq_true, beq_iff_eq] at h
    -- Literals.
    next => clear ih; simp_all [IR.Expr.eval, IR.Expr.evalList, IR.ExprExt.apply, Eval.constantExpr]
    next => clear ih; simp_all [IR.Expr.eval, Eval.constantExpr]
    next => clear ih; simp_all [IR.Expr.eval, Eval.constantExpr]
    next => clear ih; simp_all [IR.Expr.eval, Eval.constantExpr]
    next => clear ih; simp_all [IR.Expr.eval, Eval.constantExpr]
    next => clear ih; simp_all [IR.Expr.eval, Eval.constantExpr]
    next => clear ih; simp_all [IR.Expr.eval, Eval.constantExpr]
    -- An earlier constant.
    next =>
      obtain ⟨rfl, hc⟩ := h
      simp only [IR.Expr.eval] at hv
      simp only [Eval.constantExpr]
      exact hr _ hc _ hv
    -- Parentheses and `as const`.
    next => simp only [Eval.constantExpr]; exact ih _ _ _ h hv0 (by simp <;> omega)
    next => simp only [Eval.constantExpr]; exact ih _ _ _ h hv0 (by simp <;> omega)
    -- Negation and `!`.
    next =>
      obtain ⟨n, hn, rfl⟩ := out_numberNeg [] 0 hv
      simp [Eval.constantExpr, ih _ _ _ h hn (by simp <;> omega)]
    next =>
      obtain ⟨n, hn, rfl⟩ := out_neg [] 0 hv
      simp [Eval.constantExpr, ih _ _ _ h hn (by simp <;> omega)]
    next =>
      obtain ⟨n, hn, rfl⟩ := out_not [] 0 hv
      simp [Eval.constantExpr, Eval.Val.truthy, ih _ _ _ h hn (by simp <;> omega)]
    next =>
      obtain ⟨n, hn, rfl⟩ := out_propNot [] 0 hv
      simp [Eval.constantExpr, Eval.Val.truthy, ih _ _ _ h hn (by simp <;> omega)]
    -- An operation of the number model.
    next sp op l r nop y z =>
      obtain ⟨p, q, hp, hq, rfl⟩ := out_numberOp [] 0 hv
      split at h <;> try simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      next nop' hop =>
        obtain ⟨⟨rfl, hl⟩, hr'⟩ := h
        have hne := numberOpOf_op hop
        rw [constantExpr_binary hne, ih _ _ _ hl hp (by simp <;> omega), ih _ _ _ hr' hq (by simp <;> omega)]
        simpa using numberOpOf_binary hop p q
      next nop' hop =>
        obtain ⟨⟨rfl, hl⟩, hr'⟩ := h
        have hne := numberOpOf_op hop
        rw [constantExpr_binary hne, ih _ _ _ hl hq (by simp <;> omega), ih _ _ _ hr' hp (by simp <;> omega)]
        simpa using numberOpOf_binary hop q p
      all_goals simp at h
    -- `!==` on numbers.
    next sp l r y z =>
      obtain ⟨p, q, hp, hq, rfl⟩ := out_numberNe [] 0 hv
      rw [constantExpr_binary (by simp), ih _ _ _ h.1 hp (by simp <;> omega), ih _ _ _ h.2 hq (by simp <;> omega)]
      simp [Eval.binary, Eval.strictEq]
    -- Operations on bigints.
    next sp op l r iop y z =>
      obtain ⟨⟨hop, hl⟩, hr'⟩ := h
      obtain ⟨p, q, hp, hq, rfl⟩ := out_intOp [] 0 hv
      have hne := intOpIs_op hop
      rw [constantExpr_binary hne, ih _ _ _ hl hp (by simp <;> omega), ih _ _ _ hr' hq (by simp <;> omega)]
      simpa using intOpIs_binary hop p q
    next sp op l r o y z =>
      obtain ⟨⟨hop, hl⟩, hr'⟩ := h
      obtain ⟨p, q, hp, hq, rfl⟩ := out_order [] 0 hv
      have hne := orderIs_op hop
      rw [constantExpr_binary hne, ih _ _ _ hl hp (by simp <;> omega), ih _ _ _ hr' hq (by simp <;> omega)]
      simpa using orderIs_binary hop p q
    next sp op l r b y z =>
      simp only [decide_eq_true_eq] at h
      obtain ⟨⟨hop, hl⟩, hr'⟩ := h
      obtain ⟨p, q, hp, hq, rfl⟩ := out_bigintOp [] 0 hv
      have hne := bigintOpOf_op hop
      rw [constantExpr_binary hne, ih _ _ _ hl hp (by simp <;> omega), ih _ _ _ hr' hq (by simp <;> omega)]
      simpa using bigintOpOf_binary hop p q
    -- Bigint `/` and `%`, by a divisor that is not 0n.
    next sp op l r d y z =>
      simp only [Bool.or_eq_true] at h
      obtain ⟨⟨⟨hop, hnz⟩, hl⟩, hr'⟩ := h
      obtain ⟨p, q, hp, hq, rfl⟩ := out_division [] 0 hv
      have hne := divisionIs_op hop
      have hq' := ih _ _ _ hr' hq (by simp <;> omega)
      rw [constantExpr_binary hne, ih _ _ _ hl hp (by simp <;> omega), hq']
      have hq0 : q ≠ 0 := by
        rcases hnz with hnz | hnz
        · exact constantExpr_nonzero r hnz hq'
        · simp only [Option.any_eq_true, bne_iff_ne] at hnz
          obtain ⟨k, hk, hk0⟩ := hnz
          have := bigintValueOf_eval hbig r hk hq'
          simp only [Val.int.injEq] at this
          rwa [this]
      simpa using divisionIs_binary hop hq0
    -- Bigint `**`, by a literal exponent.
    next sp l r k y =>
      obtain ⟨hk, hl⟩ := h
      obtain ⟨p, hp, rfl⟩ := out_bigintPow [] 0 hv
      rw [constantExpr_binary (by simp), ih _ _ _ hl hp (by simp <;> omega),
        constantExpr_bigintLiteralNat r (by simpa using hk)]
      simp [Eval.binary]
    -- Bigint `**`, by an exponent that is not negative.
    next sp l r y z =>
      obtain ⟨⟨hk, hl⟩, hr'⟩ := h
      obtain ⟨p, q, hp, hq, rfl⟩ := out_bigintPowInt [] 0 hv
      have hq' := ih _ _ _ hr' hq (by simp <;> omega)
      simp only [Option.any_eq_true, decide_eq_true_eq] at hk
      obtain ⟨k, hk, hk0⟩ := hk
      have hqk := bigintValueOf_eval hbig r hk hq'
      simp only [Val.int.injEq] at hqk
      subst hqk
      rw [constantExpr_binary (by simp), ih _ _ _ hl hp (by simp <;> omega), hq']
      simp [Eval.binary, Int.not_lt.mpr hk0]
    -- An order on strings.
    next sp op l r le y z =>
      obtain ⟨p, q, hp, hq, rfl⟩ := out_stringOrder [] 0 hv
      split at h <;> try simp only [Bool.and_eq_true, beq_iff_eq] at h
      next le' hop =>
        obtain ⟨⟨rfl, hl⟩, hr'⟩ := h
        have hne := stringOrderOf_op hop
        rw [constantExpr_binary hne, ih _ _ _ hl hp (by simp <;> omega), ih _ _ _ hr' hq (by simp <;> omega)]
        simpa using stringOrderOf_binary hop p q
      next le' hop =>
        obtain ⟨⟨rfl, hl⟩, hr'⟩ := h
        have hne := stringOrderOf_op hop
        rw [constantExpr_binary hne, ih _ _ _ hl hq (by simp <;> omega), ih _ _ _ hr' hp (by simp <;> omega)]
        simpa using stringOrderOf_binary hop q p
      all_goals simp at h
    -- `+` on strings.
    next sp l r left right y z =>
      obtain ⟨⟨hop, hl⟩, hr'⟩ := h
      obtain ⟨p, q, sp', sq, hp, hq, hsp, hsq, rfl⟩ := out_stringAppend [] 0 hv
      rw [constantExpr_binary (by simp), ih _ _ _ hl hp (by simp <;> omega), ih _ _ _ hr' hq (by simp <;> omega)]
      simpa using concatPair_binary hop hsp hsq
    -- `===` and `!==`.
    next sp l r y z =>
      obtain ⟨p, q, t, hp, hq, ht, rfl⟩ := out_eq [] 0 hv
      rw [constantExpr_binary (by simp), ih _ _ _ h.1 hp (by simp <;> omega), ih _ _ _ h.2 hq (by simp <;> omega)]
      simp [Eval.binary, eqVal_strictEq ht]
    next sp l r y z =>
      obtain ⟨p, q, t, hp, hq, ht, rfl⟩ := out_ne [] 0 hv
      rw [constantExpr_binary (by simp), ih _ _ _ h.1 hp (by simp <;> omega), ih _ _ _ h.2 hq (by simp <;> omega)]
      simp [Eval.binary, eqVal_strictEq ht]
    -- `&&` and `||` on booleans.
    next sp l r y z =>
      obtain ⟨p, q, hp, hq, rfl⟩ := out_and [] 0 (.inl hv)
      have := ih _ _ _ h.2 hq (by simp <;> omega)
      cases p <;> simp [Eval.constantExpr, ih _ _ _ h.1 hp (by simp <;> omega), Eval.Val.truthy, this]
    next sp l r y z =>
      obtain ⟨p, q, hp, hq, rfl⟩ := out_and [] 0 (.inr hv)
      have := ih _ _ _ h.2 hq (by simp <;> omega)
      cases p <;> simp [Eval.constantExpr, ih _ _ _ h.1 hp (by simp <;> omega), Eval.Val.truthy, this]
    next sp l r y z =>
      obtain ⟨p, q, hp, hq, rfl⟩ := out_or [] 0 (.inl hv)
      have := ih _ _ _ h.2 hq (by simp <;> omega)
      cases p <;> simp [Eval.constantExpr, ih _ _ _ h.1 hp (by simp <;> omega), Eval.Val.truthy, this]
    next sp l r y z =>
      obtain ⟨p, q, hp, hq, rfl⟩ := out_or [] 0 (.inr hv)
      have := ih _ _ _ h.2 hq (by simp <;> omega)
      cases p <;> simp [Eval.constantExpr, ih _ _ _ h.1 hp (by simp <;> omega), Eval.Val.truthy, this]
    -- `?:`.
    next sp t a b c y z =>
      obtain ⟨⟨ht, ha⟩, hb⟩ := h
      obtain ⟨p, hc, hy⟩ := out_ite [] 0 hv
      have htv := ih _ _ _ ht hc (by simp <;> omega)
      cases p
      · simp only [Bool.false_eq_true, ↓reduceIte] at hy
        simp [Eval.constantExpr, htv, Eval.Val.truthy, ih _ _ _ hb hy (by simp <;> omega)]
      · simp only [↓reduceIte] at hy
        simp [Eval.constantExpr, htv, Eval.Val.truthy, ih _ _ _ ha hy (by simp <;> omega)]
    -- Array literals, as lists and tuples.
    next sp elems ys t =>
      simp only [IR.Expr.eval] at hv
      cases hs : IR.Expr.evalList (N := N) [] 0 [] ys with
      | none => simp [hs] at hv
      | some ws =>
        simp [hs] at hv
        subst hv
        simp [Eval.constantExpr, constAgreesList_eval hr hbig elems ys ws h hs]
    next sp elems ys =>
      simp only [IR.Expr.eval] at hv
      cases hs : IR.Expr.evalList (N := N) [] 0 [] ys with
      | none => simp [hs] at hv
      | some ws =>
        simp [hs] at hv
        subst hv
        simp [Eval.constantExpr, constAgreesList_eval hr hbig elems ys ws h hs]
    -- Object literals.
    next sp props fields ref args =>
      simp only [IR.Expr.eval] at hv
      cases hs : IR.Expr.evalFields (N := N) [] 0 [] fields with
      | none => simp [hs] at hv
      | some ws =>
        simp [hs] at hv
        subst hv
        simp [Eval.constantExpr, constAgreesProps_eval hr hbig props fields ws h hs]
    all_goals simp at h
termination_by e => sizeOf e

/-- `constAgrees_eval` on the elements of an array literal. -/
theorem constAgreesList_eval
    (hr : ∀ name, earlier.contains name = true → ∀ w,
    IR.Constants.values.lookup (⟨file, name⟩ : DeclRef) = some w → read name = some w)
    (hbig : ∀ n k, (big.lookup n).join = some k → ∀ w, read n = some w → w = .int k) :
    ∀ (es : List Expr) (ys : List IR.Expr) (vs : List (Val N)), constAgreesList file earlier big es ys = true →
      IR.Expr.evalList [] 0 [] ys = some vs → Eval.constantElems read es = some vs
  | es, ys, vs, h, hv => by
    unfold constAgreesList at h
    split at h
    next => simp_all [IR.Expr.evalList, Eval.constantElems]
    next => simp at h
    next e es y ys hns =>
      simp only [Bool.and_eq_true] at h
      simp only [IR.Expr.evalList] at hv
      cases hy : IR.Expr.eval (N := N) [] 0 [] y with
      | none => simp [hy] at hv
      | some w =>
        cases hys : IR.Expr.evalList (N := N) [] 0 [] ys with
        | none => simp [hy, hys] at hv
        | some ws =>
          simp [hy, hys] at hv
          subst hv
          have h1 := constAgrees_eval hr hbig e y w h.1 hy
          have h2 := constAgreesList_eval hr hbig es ys ws h.2 hys
          unfold Eval.constantElems
          split
          next => simp at *
          next => simp_all
          next => simp_all
    next => simp at h
termination_by es => sizeOf es

/-- `constAgrees_eval` on the properties of an object literal. -/
theorem constAgreesProps_eval
    (hr : ∀ name, earlier.contains name = true → ∀ w,
    IR.Constants.values.lookup (⟨file, name⟩ : DeclRef) = some w → read name = some w)
    (hbig : ∀ n k, (big.lookup n).join = some k → ∀ w, read n = some w → w = .int k) :
    ∀ (ps : List Property) (fs : List (String × IR.Expr)) (vs : List (String × Val N)),
      constAgreesProps file earlier big ps fs = true →
      IR.Expr.evalFields [] 0 [] fs = some vs → Eval.constantProps read ps = some vs
  | ps, fs, vs, h, hv => by
    unfold constAgreesProps at h
    split at h
    next => simp_all [IR.Expr.evalFields, Eval.constantProps]
    next sp name ps k y fs =>
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨⟨rfl, hc⟩, hy⟩, hps⟩ := h
      simp only [IR.Expr.evalFields] at hv
      cases hw : IR.Expr.eval (N := N) [] 0 [] y with
      | none => simp [hw] at hv
      | some w =>
        cases hws : IR.Expr.evalFields (N := N) [] 0 [] fs with
        | none => simp [hw, hws] at hv
        | some ws =>
          simp [hw, hws] at hv
          subst hv
          rw [← eval_stripAscribe] at hw
          generalize stripAscribe y = y' at hy hw
          cases y' <;> simp at hy
          rename_i ref
          cases ref
          obtain ⟨h1, h2⟩ := hy
          simp only at h1 h2
          rw [h1, h2] at hw
          simp only [IR.Expr.eval] at hw
          simp [Eval.constantProps, hr _ hc _ hw, constAgreesProps_eval hr hbig ps fs ws hps hws]
    next sp key v ps k y fs =>
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at h
      obtain ⟨⟨⟨rfl, hkey⟩, hv'⟩, hps⟩ := h
      simp only [IR.Expr.evalFields] at hv
      cases hw : IR.Expr.eval (N := N) [] 0 [] y with
      | none => simp [hw] at hv
      | some w =>
        cases hws : IR.Expr.evalFields (N := N) [] 0 [] fs with
        | none => simp [hw, hws] at hv
        | some ws =>
          simp [hw, hws] at hv
          subst hv
          simp [Eval.constantProps, hkey, constAgrees_eval hr hbig v y w hv' hw,
            constAgreesProps_eval hr hbig ps fs ws hps hws]
    next => simp at h
termination_by ps => sizeOf ps

end

end
