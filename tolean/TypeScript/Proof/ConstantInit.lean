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
theorem BigintAgrees.appendList [JSNumber N] : ∀ {t u : List (String × Option Int)}
    {t' u' : List (String × Option (Val N))},
    BigintAgrees t t' → BigintAgrees u u' → BigintAgrees (t ++ u) (t' ++ u')
  | [], _, [], _, _, h => h
  | _ :: _, _, _ :: _, _, ⟨hp, hv, ht⟩, h => ⟨hp, hv, BigintAgrees.appendList ht h⟩
  | [], _, _ :: _, _, h, _ | _ :: _, _, [], _, h, _ => h.elim

omit [JSNumber N] in
theorem BigintAgrees.none_map [JSNumber N] {f : String → Option (Val N)} :
    ∀ (names : List String), BigintAgrees (names.map (·, none)) (names.map fun n => (n, f n))
  | [] => trivial
  | _ :: names => ⟨rfl, fun _ _ h _ => by simp at h, BigintAgrees.none_map names⟩

omit [JSNumber N] in
theorem bigintDeclValues_agrees [JSNumber N] {readB : String → Option Int} {read : String → Option (Val N)}
    (hr : ∀ n k, readB n = some k → ∀ w, read n = some w → w = .int k) (d : Decl) :
    BigintAgrees (bigintDeclValues readB d) (Eval.declValues read d) := by
  have step : ∀ c : VarDecl, BigintAgrees
      (if c.kind == .const then [(c.name, c.init.bind (bigintValueOf readB))] else [])
      (if c.kind == .const then [(c.name, c.init.bind (Eval.constantExpr read))] else []) := by
    intro c
    split
    · refine ⟨rfl, ?_, trivial⟩
      intro k w hk hw
      cases hi : c.init with
      | none => simp [hi] at hk
      | some e =>
        simp only [hi, Option.bind_some] at hk hw
        exact bigintValueOf_eval hr e hk hw
    · trivial
  cases d with
  | exportedVar _ c => exact step c
  | stmt st =>
    cases st with
    | varDecl _ c => exact step c
    | destructure _ kind p _ _ =>
      simp only [bigintDeclValues, Eval.declNames, Eval.declValues]
      split
      · exact BigintAgrees.none_map _
      · trivial
    | objectDestructure _ kind p _ _ =>
      simp only [bigintDeclValues, Eval.declNames, Eval.declValues]
      split
      · exact BigintAgrees.none_map _
      · trivial
    | _ => exact trivial
  | _ => exact trivial

omit [JSNumber N] in
theorem bigintTable_fold [JSNumber N] : ∀ (ds : List Decl) (t : List (String × Option Int))
    (t' : List (String × Option (Val N))), BigintAgrees t t' →
    BigintAgrees
      (ds.foldl (fun table d => table ++ bigintDeclValues (fun n => (table.lookup n).join) d) t)
      (ds.foldl (fun table d => table ++ Eval.declValues (fun n => (table.lookup n).join) d) t')
  | [], _, _, h => h
  | d :: ds, t, t', h => by
    simp only [List.foldl_cons]
    exact bigintTable_fold ds _ _ (BigintAgrees.appendList h
      (bigintDeclValues_agrees (BigintAgrees.lookup h) d))

omit [JSNumber N] in
/-- Each bigint value in `bigintTable` is the interpreter's value of the
constant. -/
theorem bigintTable_agrees [JSNumber N] (ds : List Decl) :
    ∀ n k, ((bigintTable ds).lookup n).join = some k →
      ∀ w, ((Eval.constantTable (N := N) ds).lookup n).join = some w → w = .int k :=
  BigintAgrees.lookup (bigintTable_fold ds [] [] trivial)

variable [IR.Constants N]

/-- An operation on one argument whose code is a list literal: the
operation applies to the values of the list's elements. -/
theorem out_ofList {op : IR.ExprExt} {y : IR.Expr} {ys : List IR.Expr} {t : IR.Ty} {v : Val N}
    (hv : IR.Expr.eval [] 0 [] (.ext op [y]) = some v) (hy : stripAscribe y = .list ys t)
    (hop : ∀ p f q b c, op ≠ .lam p f q b c) (happ : op ≠ .applyFn) :
    ∃ ws, IR.Expr.evalList [] 0 [] ys = some ws ∧ op.apply [.list ws] = some v := by
  have hy' := eval_stripAscribe (N := N) [] 0 [] y
  rw [hy] at hy'
  rw [eval_ext_ne hop happ] at hv
  simp only [IR.Expr.eval, IR.Expr.evalList] at hv hy'
  cases hw : IR.Expr.evalList (N := N) [] 0 [] ys with
  | none => simp [hw, ← hy'] at hv
  | some ws => exact ⟨ws, rfl, by simpa [hw, ← hy'] using hv⟩

section
variable {file : String} {earlier : List String} {big : List (String × Option Int)}
  {read : String → Option (Val N)}

/-- A table constant's output gives the table that the interpreter builds,
when each checked list of elements gives the interpreter's values. -/
theorem table_eval {sp : Span} {ctor : String} {ta : List TypeExpr} {args : List Expr} {op : IR.ExprExt}
    {ys : List IR.Expr} {v : Val N}
    (h : (match args, ys with
      | [], [] => tableEmptyOp ctor op
      | [.array _ elems], [y] =>
        tableListOp ctor op && match stripAscribe y with
          | .list zs _ => constAgreesList file earlier big elems zs
          | _ => false
      | _, _ => false) = true)
    (hv : IR.Expr.eval [] 0 [] (.ext op ys) = some v)
    (hl : ∀ elems zs ws, constAgreesList file earlier big elems zs = true →
      IR.Expr.evalList [] 0 [] zs = some ws → sizeOf elems < sizeOf args → Eval.constantElems read elems = some ws) :
    Eval.constantExpr read (.new sp ctor ta args) = some v := by
  split at h
  · unfold tableEmptyOp at h
    split at h
    all_goals simp_all [IR.Expr.eval, IR.Expr.evalList, IR.ExprExt.apply, Eval.constantExpr]
  · rename_i sp' elems y
    simp only [Bool.and_eq_true] at h
    obtain ⟨hop, h⟩ := h
    split at h
    · rename_i zs t hy
      obtain ⟨ws, hws, hv'⟩ := out_ofList hv hy (by rintro _ _ _ _ _ rfl; simp [tableListOp] at hop)
        (by rintro rfl; simp [tableListOp] at hop)
      have he := hl elems zs ws h hws (by simp; omega)
      unfold tableListOp at hop
      split at hop
      · cases hm : Eval.mapOfItems ws with
        | none => simp [hm, IR.ExprExt.apply] at hv'
        | some es => simp_all [IR.ExprExt.apply, Eval.constantExpr]
      · cases hm : Eval.setOfItems ws with
        | none => simp [hm, IR.ExprExt.apply] at hv'
        | some es => simp_all [IR.ExprExt.apply, Eval.constantExpr]
      · cases hop
    · cases h
  · cases h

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
    -- `new Map(...)` and `new Set(...)`.
    next sp ctor ta args op ys =>
      clear ih
      exact table_eval h hv fun elems zs ws h1 h2 hs =>
        have : sizeOf elems < sizeOf (Expr.new sp ctor ta args) := by simp; omega
        constAgreesList_eval hr hbig elems zs ws h1 h2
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

omit [JSNumber N] [IR.Constants N] in
/-- The first place of `n` in an array pattern binds `n` to the value in that
place. -/
theorem placeBindings_lookup {n : String} :
    ∀ (elems : List (Option String)) (vs : List (Val N)) (j : Nat) (w : Val N),
      placeIndex n elems = some j → vs[j]? = some w → (Eval.placeBindings elems vs).lookup n = some w
  | [], _, _, _, h, _ => by simp [placeIndex] at h
  | x :: xs, vs, j, w, h, hw => by
    unfold placeIndex at h
    by_cases hx : x = some n
    · subst hx
      simp only [beq_self_eq_true, ite_true, Option.some.injEq] at h
      subst h
      cases vs with
      | nil => simp at hw
      | cons v vs =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hw
        subst hw
        simp [Eval.placeBindings]
    · have hx' : (x == some n) = false := by simpa using hx
      rw [hx'] at h
      simp only [Bool.false_eq_true, ite_false, Option.map_eq_some_iff] at h
      obtain ⟨j', hj', rfl⟩ := h
      have ih := placeBindings_lookup xs vs.tail j' w hj' (by cases vs <;> simp_all)
      cases x with
      | none => simpa [Eval.placeBindings] using ih
      | some m =>
        have hm : (n == m) = false := by
          simp only [beq_eq_false_iff_ne]
          exact fun e => hx (by rw [e])
        simp [Eval.placeBindings, List.lookup, hm, ih]

theorem lookup_map_self {α : Type} {f : String → α} :
    ∀ {l : List String} {n : String}, n ∈ l → (l.map fun k => (k, f k)).lookup n = some (f n)
  | k :: l, n, h => by
    by_cases hk : n = k
    · subst hk; simp
    · have hne : (n == k) = false := beq_eq_false_iff_ne.mpr hk
      simp only [List.map_cons, List.lookup, hne]
      exact lookup_map_self (by simpa [hk] using h)


section
variable {file : String} {earlier : List String} {read : String → Option (Val N)}

/-- The output value of a name of a module declaration, which
`bindingAgrees` checked, gives the value that the interpreter's table gives
the name. -/
theorem bindingAgrees_eval
    (hr : ∀ name, earlier.contains name = true → ∀ w,
    IR.Constants.values.lookup (⟨file, name⟩ : DeclRef) = some w → read name = some w)
    {big : List (String × Option Int)}
    (hbig : ∀ n k, (big.lookup n).join = some k → ∀ w, read n = some w → w = .int k)
    {n : String} {x : IR.Expr} {v : Val N} {d : Decl}
    (hn : n ∈ Eval.declNames d) (h : bindingAgrees file earlier big n x d = true)
    (hv : IR.Expr.eval [] 0 [] x = some v) :
    ((Eval.declValues read d).lookup n).join = some v := by
  rw [← eval_stripAscribe] at hv
  cases d with
  | exportedVar sp c =>
    by_cases hk : (c.kind == .const) = true
    · simp only [Eval.declNames, hk, ite_true, List.mem_singleton] at hn
      subst hn
      simp only [bindingAgrees] at h
      split at h
      · rename_i e he
        rw [eval_stripAscribe] at hv
        simp [Eval.declValues, hk, he, constAgrees_eval hr hbig e x v h hv]
      · cases h
    · simp [Eval.declNames, hk] at hn
  | stmt st =>
    cases st with
    | varDecl sp c =>
      by_cases hk : (c.kind == .const) = true
      · simp only [Eval.declNames, hk, ite_true, List.mem_singleton] at hn
        subst hn
        simp only [bindingAgrees] at h
        split at h
        · rename_i e he
          rw [eval_stripAscribe] at hv
          simp [Eval.declValues, hk, he, constAgrees_eval hr hbig e x v h hv]
        · cases h
      · simp [Eval.declNames, hk] at hn
    | destructure sp kind p ty init =>
      by_cases hk : (kind == .const) = true
      · simp only [Eval.declNames, hk, ite_true] at hn
        simp only [Eval.declValues, hk, ite_true]
        rw [lookup_map_self hn, Option.join_some]
        simp only [bindingAgrees] at h
        generalize stripAscribe x = x' at h hv
        cases x' <;> simp only [Bool.false_eq_true] at h
        rename_i y j size
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨hj, hy⟩ := h
        simp only [IR.Expr.eval] at hv
        cases hyv : IR.Expr.eval (N := N) [] 0 [] y with
        | none => simp [hyv] at hv
        | some u =>
          rw [hyv] at hv
          cases u <;> simp only [Option.bind_eq_bind, Option.bind_some, reduceCtorEq] at hv
          all_goals try (simp at hv; done)
          rename_i items
          have hi := constAgrees_eval hr hbig init y _ hy hyv
          simp only [hi, Option.bind_some, Eval.iterValues, Eval.patternBindings]
          rw [List.lookup_append, placeBindings_lookup p.elems items j v hj (by simpa using hv)]
          rfl
      · simp [Eval.declNames, hk] at hn
    | objectDestructure sp kind p ty init =>
      by_cases hk : (kind == .const) = true
      · simp only [Eval.declNames, hk, ite_true] at hn
        simp only [Eval.declValues, hk, ite_true]
        rw [lookup_map_self hn, Option.join_some]
        simp only [bindingAgrees] at h
        generalize stripAscribe x = x' at h hv
        cases x' <;> simp only [Bool.false_eq_true] at h
        rename_i y wrap key
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨hkey, hy⟩ := h
        simp only [IR.Expr.eval] at hv
        cases hyv : IR.Expr.eval (N := N) [] 0 [] y with
        | none => simp [hyv] at hv
        | some u =>
          rw [hyv] at hv
          cases u <;> simp only [Option.bind_eq_bind, Option.bind_some, reduceCtorEq] at hv
          all_goals try (simp at hv; done)
          rename_i fields
          have hi := constAgrees_eval hr hbig init y _ hy hyv
          rw [hi]
          obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp hkey
          simp only [hb, Option.bind_some]
          simpa using hv
      · simp [Eval.declNames, hk] at hn
    | _ => simp [Eval.declNames] at hn
  | _ => simp [Eval.declNames] at hn

end

end tolean.TypeScript.Proof
