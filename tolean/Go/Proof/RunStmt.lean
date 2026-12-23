import tolean.Go.Proof.RunExpr

/-!
The two interpreters agree on basic statements.

Basic code (`BasicCode`) declares and assigns variables of the types `int`,
`int64`, `string` and `bool`, or of a type over one of them, tests them with
`if`, and returns one value. It has `break` and `continue`, but no loop,
`switch` or call yet. The environment of `Spec/Eval.lean` holds values, and
that of `Spec/Run.lean` holds addresses in a store. `State` relates the two:
each variable has its own object, with the same value. When basic code starts
in related states, `Spec/Run.lean` has a fuel with which it ends as
`Spec/Eval.lean` does, in related states and with the same value returned, or
both panic (`code_agrees`). By `grows`, every larger fuel gives the same end.
-/
namespace tolean.Go.Run

open tolean.Go.Syntax
open tolean.Go.Memory (Panic Store load store alloc)
open tolean.Go.Eval (BinOp AssignKind)

/-! ### Variables -/

/-- A variable of the type `t` holds values of the kind `k`. No variable has
an untyped constant. -/
def Holds (p : Program) : Kind → Ty → Prop
  | .int, t => IsInt64 p t
  | .bool, t => IsBool p t
  | .str, t => IsString p t
  | .const, _ => False

/-- `Vars p m Γ E R`: the variables `R` of the store interpreter have in the
store `m` the values that `E` has, in the same order, and the kinds of `Γ`.
No two have the same address, so an assignment changes one of them. -/
inductive Vars (p : Program) (m : Store) :
    List (String × Kind) → Eval.Env → List (String × Nat × Ty) → Prop where
  | nil : Vars p m [] [] []
  | cons {x : String} {k : Kind} {v : Eval.Val} {w : Memory.Val} {a : Nat} {t : Ty}
    {Γ : List (String × Kind)} {E : Eval.Env} {R : List (String × Nat × Ty)} :
    x ≠ "_" → x ≠ "" → load m { addr := a } = some w → Has p k v w t → Holds p k t →
      (∀ r ∈ R, r.2.1 ≠ a) → Vars p m Γ E R → Vars p m ((x, k) :: Γ) ((x, v) :: E) ((x, a, t) :: R)

variable {p : Program} {m m' : Store} {Γ : List (String × Kind)} {E : Eval.Env}
  {R : List (String × Nat × Ty)}

theorem mem_of_lookup {R : List (String × Nat × Ty)} {x : String} {q : Nat × Ty}
    (h : R.lookup x = some q) : (x, q) ∈ R := by
  induction R with
  | nil => cases h
  | cons r R ih =>
    obtain ⟨y, q'⟩ := r
    simp only [List.lookup_cons] at h
    by_cases e : x = y
    · subst e
      simp only [beq_self_eq_true, Option.some.injEq] at h
      exact h ▸ List.mem_cons_self
    · simp only [beq_eq_false_iff_ne.mpr e] at h
      exact List.mem_cons_of_mem _ (ih h)

theorem find_eq (R : Env) (x : String) : R.find x = R.flatten.lookup x := by
  unfold Env.find
  induction R with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.findSome?_cons, List.flatten_cons, List.lookup_append, ih]
    cases b.lookup x <;> rfl

theorem Vars.length (h : Vars p m Γ E R) : E.length = Γ.length ∧ R.length = Γ.length := by
  induction h with
  | nil => exact ⟨rfl, rfl⟩
  | cons _ _ _ _ _ _ _ ih => simp [ih.1, ih.2]

/-- What `Vars` says about one variable. -/
theorem Vars.find (h : Vars p m Γ E R) {x : String} {k : Kind} (hx : Γ.lookup x = some k) :
    x ≠ "_" ∧ x ≠ "" ∧ ∃ v w a t, E.lookup x = some v ∧ R.lookup x = some (a, t) ∧
      load m { addr := a } = some w ∧ Has p k v w t ∧ Holds p k t := by
  induction h with
  | nil => cases hx
  | @cons y k' v w a t _ _ _ h1 h2 hl hv ht _ _ ih =>
    simp only [List.lookup_cons] at hx ⊢
    by_cases e : x = y
    · subst e
      simp only [beq_self_eq_true, Option.some.injEq] at hx ⊢
      subst hx
      exact ⟨h1, h2, _, _, _, _, rfl, rfl, hl, hv, ht⟩
    · simp only [beq_eq_false_iff_ne.mpr e] at hx ⊢
      exact ih hx

theorem Vars.env {R : Env} (h : Vars p m Γ E R.flatten) : EnvAgrees p (Γ.lookup ·) m E R := by
  intro x k hx
  obtain ⟨h1, _, v, w, a, t, hv, ha, hl, hh, _⟩ := h.find hx
  exact ⟨h1, v, w, a, t, hv, by rw [find_eq, ha], hl, hh⟩

/-- A step that leaves the objects of the variables as they are. -/
theorem Vars.mono (h : Vars p m Γ E R)
    (hm : ∀ r ∈ R, load m' { addr := r.2.1 } = load m { addr := r.2.1 }) : Vars p m' Γ E R := by
  induction h with
  | nil => exact .nil
  | cons h1 h2 hl hv ht ha _ ih =>
    refine .cons h1 h2 ?_ hv ht ha (ih fun r hr => hm r (List.mem_cons_of_mem _ hr))
    rw [hm _ List.mem_cons_self]
    exact hl

theorem Vars.addr (h : Vars p m Γ E R) : ∀ r ∈ R, r.2.1 < m.length := by
  induction h with
  | nil => simp
  | cons _ _ hl _ _ _ _ ih =>
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · unfold load at hl
      split at hl
      · next h => exact (List.getElem?_eq_some_iff.mp h).1
      · cases hl
    · exact ih r hr

/-- Declare a variable. -/
theorem Vars.declare (h : Vars p m Γ E R) {x : String} {k : Kind} {v : Eval.Val} {w : Memory.Val}
    {t : Ty} (h1 : x ≠ "_") (h2 : x ≠ "") (hv : Has p k v w t) (ht : Holds p k t) :
    Vars p (m ++ [.var w]) ((x, k) :: Γ) ((x, v) :: E) ((x, m.length, t) :: R) := by
  have ha := h.addr
  refine .cons h1 h2 (by simp [load, Memory.Val.get]) hv ht (fun r hr => Nat.ne_of_lt (ha r hr))
    (h.mono fun r hr => ?_)
  simp [load, List.getElem?_append_left (ha r hr)]

/-- Assign to a variable. -/
theorem Vars.assign (h : Vars p m Γ E R) {x : String} {k : Kind} (hx : Γ.lookup x = some k)
    {v : Eval.Val} {w : Memory.Val} (hv : ∀ t, Holds p k t → Has p k v w t) :
    ∃ a t m', R.lookup x = some (a, t) ∧ Holds p k t ∧ store m { addr := a } w = some m' ∧
      Vars p m' Γ (E.set x v) R := by
  have key : ∀ {a : Nat} {w₀ : Memory.Val}, load m { addr := a } = some w₀ →
      store m { addr := a } w = some (m.set a (.var w)) ∧
        load (m.set a (.var w)) { addr := a } = some w ∧
        ∀ b, b ≠ a → load (m.set a (.var w)) { addr := b } = load m { addr := b } := by
    intro a w₀ hl
    unfold load at hl
    split at hl
    · next u hu =>
      have lt := (List.getElem?_eq_some_iff.mp hu).1
      refine ⟨by simp [store, hu, Memory.Val.put], by simp [load, lt, Memory.Val.get], ?_⟩
      intro b hb
      simp [load, List.getElem?_set_ne (Ne.symm hb)]
    · cases hl
  induction h with
  | nil => cases hx
  | @cons y k' u w₀ a t _ E R h1 h2 hl hu ht ha h ih =>
    simp only [List.lookup_cons] at hx ⊢
    by_cases e : x = y
    · subst e
      simp only [beq_self_eq_true, Option.some.injEq] at hx ⊢
      subst hx
      obtain ⟨hs, hl', other⟩ := key hl
      refine ⟨a, t, _, rfl, ht, hs, ?_⟩
      simp only [Eval.Env.set, beq_self_eq_true, if_true]
      exact .cons h1 h2 hl' (hv t ht) ht ha (h.mono fun r hr => other _ (ha r hr))
    · simp only [beq_eq_false_iff_ne.mpr e] at hx ⊢
      obtain ⟨b, s, m', hb, hs, hm, h'⟩ := ih hx
      refine ⟨b, s, m', hb, hs, hm, ?_⟩
      have hne : a ≠ b := fun e => ha _ (mem_of_lookup hb) e.symm
      have : ∃ w₁, load m { addr := b } = some w₁ := by
        unfold store at hm
        unfold load
        split at hm
        · next u h => exact ⟨u, by simp [Memory.Val.get]⟩
        · cases hm
      obtain ⟨w₁, hw₁⟩ := this
      obtain ⟨hs', _, other⟩ := key hw₁
      have : m' = m.set b (.var w) := by rw [hs'] at hm; exact (Option.some.inj hm).symm
      subst this
      simp only [Eval.Env.set, beq_eq_false_iff_ne.mpr (Ne.symm e)]
      exact .cons h1 h2 (by rw [other a hne]; exact hl) hu ht ha h'

/-- Leave the innermost variables. -/
theorem Vars.drop {Δ : List (String × Kind)} {S : List (String × Nat × Ty)}
    (h : Vars p m (Δ ++ Γ) E (S ++ R)) (hl : S.length = Δ.length) :
    Vars p m Γ (E.drop Δ.length) R := by
  induction Δ generalizing E S with
  | nil =>
    obtain rfl : S = [] := List.eq_nil_of_length_eq_zero hl
    exact h
  | cons d Δ ih =>
    cases S with
    | nil => cases hl
    | cons s S =>
      cases h with
      | cons _ _ _ _ _ _ h => exact ih h (by simpa using hl)

/-! ### Values of variables -/

/-- A variable of the kind `k` takes a value of the kind `k'`: one of its own
kind, or a constant when it is an integer. -/
def Takes (k k' : Kind) : Prop := k' = k ∨ k = .int ∧ k' = .const

/-- The kind of a variable that gets its type from its first value. -/
def Kind.ofVar : Kind → Kind
  | .const => .int
  | k => k

theorem ofVar_takes (k : Kind) : Takes k.ofVar k := by
  cases k <;> simp [Takes, Kind.ofVar]

theorem Has.typed {k : Kind} {v : Eval.Val} {w : Memory.Val} {t s : Ty}
    (h : Has p k v w s) (ht : Holds p k t) : Has p k v w t := by
  cases h with
  | int _ hr => exact .int ht hr
  | const => exact ht.elim
  | bool => exact .bool (.inl ht)
  | str => exact .str (.inl ht)

theorem Has.assignable {k k' : Kind} {v : Eval.Val} {w : Memory.Val} {t s : Ty}
    (h : Has p k' v w s) (hk : Takes k k') (ht : Holds p k t) :
    assignable p t (w, s) = some w ∧ Has p k v w t := by
  rcases hk with rfl | ⟨rfl, rfl⟩
  · refine ⟨?_, h.typed ht⟩
    have hs : k' ≠ .const → s ≠ .untypedInt ∧ s ≠ .untypedNil := by
      intro _
      cases h with
      | int h =>
        obtain ⟨_, h⟩ := h
        constructor <;> rintro rfl <;> simp at h
      | const => contradiction
      | bool h | str h =>
        rcases h with h | rfl
        · constructor <;> rintro rfl <;> simp [IsBool, IsString] at h
        · simp
    cases k' with
    | const => exact ht.elim
    | int => obtain ⟨_, ht⟩ := ht; exact assignable_typed ht (by simp) (hs (by simp)).1 (hs (by simp)).2
    | bool => exact assignable_typed (u := .bool) ht (by simp) (hs (by simp)).1 (hs (by simp)).2
    | str => exact assignable_typed (u := .string) ht (by simp) (hs (by simp)).1 (hs (by simp)).2
  · cases h with | const hr => exact ⟨assignable_int ht hr, .int ht hr⟩

theorem Has.defaultType {k : Kind} {v : Eval.Val} {w : Memory.Val} {s : Ty}
    (hw : p.impl.width = 64) (h : Has p k v w s) :
    ∃ t, defaultType p s = some t ∧ Holds p k.ofVar t := by
  cases h with
  | int h =>
    refine ⟨s, ?_, h⟩
    obtain ⟨_, h⟩ := h
    cases s <;> simp_all [Run.defaultType]
  | const =>
    exact ⟨.num "int" true 64, by simp [Run.defaultType, basicType, hw], "int",
      by simp [under, under.go, typeFuel]⟩
  | bool h =>
    rcases h with h | rfl
    · refine ⟨s, ?_, h⟩
      cases s <;> simp_all [Run.defaultType, IsBool]
    · exact ⟨.bool, rfl, by simp [Kind.ofVar, Holds, IsBool, under, under.go, typeFuel]⟩
  | str h =>
    rcases h with h | rfl
    · refine ⟨s, ?_, h⟩
      cases s <;> simp_all [Run.defaultType, IsString]
    · exact ⟨.string, rfl, by simp [Kind.ofVar, Holds, IsString, under, under.go, typeFuel]⟩

/-! ### Basic statements -/

/-- The kinds of the variables in each block, innermost first. -/
abbrev Ctx := List (List (String × Kind))

def Ctx.declare (Γ : Ctx) (x : String) (k : Kind) : Ctx :=
  match Γ with
  | [] => [[(x, k)]]
  | b :: bs => ((x, k) :: b) :: bs

theorem Ctx.declare_flatten (Γ : Ctx) (x : String) (k : Kind) :
    (Γ.declare x k).flatten = (x, k) :: Γ.flatten := by
  cases Γ <;> rfl

/-- A statement, a list of statements, a part of an `if` that can be missing,
or the clauses of a `switch`. -/
inductive Code where
  | stmt (s : Stmt)
  | list (ss : List Stmt)
  | opt (s : Option Stmt)
  /-- The clauses `cs` on the value of the switch expression, `v` in
  `Spec/Eval.lean` and `w` in `Spec/Run.lean`. `dflt` is the body of a
  `default` clause before them. -/
  | clauses (v : Eval.Val) (w : TVal) (cs : List CaseClause) (dflt : Option (List Stmt))

/-- Each case expression is basic, and `==` compares it with a value of the
kind `k`. -/
def BasicCases (K : String → Option Kind) (k : Kind) (es : List Expr) : Prop :=
  ∀ e ∈ es, ∃ k', Basic K e k' ∧ opKind .eq k k' = some .bool

/-- The switch expression has the kind `k`. A missing one is `true`. -/
def BasicTag (K : String → Option Kind) : Option Expr → Kind → Prop
  | none, k => k = .bool
  | some e, k => Basic K e k

/-- An assignment to a variable or a declaration: a statement that can start an
`if`, and that ends normally or panics. -/
def simple : Option Stmt → Bool
  | none | some (.assign ..) | some (.incDec ..) => true
  | _ => false

/-- The zero value of a kind, in `Spec/Eval.lean`. -/
def Kind.zero : Kind → Eval.Val
  | .int | .const => .int 0
  | .bool => .bool false
  | .str => .str ""

/-- `BasicCode p q Γ c Γ'`: the code `c` declares, assigns and tests variables
of basic types, and it returns one value. The variables are those of `Γ`
before it and those of `Γ'` after it. `p` and `q` are the declarations for
`Spec/Run.lean` and for `Spec/Eval.lean`. -/
inductive BasicCode (p : Program) (q : Eval.Program) : Ctx → Code → Ctx → Prop where
  | nil {Γ : Ctx} : BasicCode p q Γ (.list []) Γ
  | cons {Γ Γ₁ Γ₂ : Ctx} {s : Stmt} {ss : List Stmt} :
    BasicCode p q Γ (.stmt s) Γ₁ → BasicCode p q Γ₁ (.list ss) Γ₂ →
      BasicCode p q Γ (.list (s :: ss)) Γ₂
  | none {Γ : Ctx} : BasicCode p q Γ (.opt none) Γ
  | some {Γ Γ₁ : Ctx} {s : Stmt} :
    BasicCode p q Γ (.stmt s) Γ₁ → BasicCode p q Γ (.opt (some s)) Γ₁
  | block {Γ Γ₁ : Ctx} {sp : Span} {ss : List Stmt} :
    BasicCode p q ([] :: Γ) (.list ss) Γ₁ → BasicCode p q Γ (.stmt (.block sp ss)) Γ
  | ret {Γ : Ctx} {sp : Span} {e : Expr} {k : Kind} :
    Basic (Γ.flatten.lookup ·) e k → BasicCode p q Γ (.stmt (.ret sp [e])) Γ
  | brk {Γ : Ctx} {sp : Span} : BasicCode p q Γ (.stmt (.brk sp)) Γ
  | cont {Γ : Ctx} {sp : Span} : BasicCode p q Γ (.stmt (.cont sp)) Γ
  /-- `x := e`. The innermost block does not have `x` yet: Go refuses the
  statement when it declares nothing. -/
  | define {Γ : Ctx} {sp sx : Span} {x : String} {e : Expr} {k : Kind} :
    x ≠ "_" → x ≠ "" → Γ.head?.bind (·.lookup x) = none → Basic (Γ.flatten.lookup ·) e k →
      BasicCode p q Γ (.stmt (.assign sp ":=" [.ident sx x] [e])) (Γ.declare x k.ofVar)
  | assign {Γ : Ctx} {sp sx : Span} {x : String} {e : Expr} {k k' : Kind} :
    Γ.flatten.lookup x = some k → Basic (Γ.flatten.lookup ·) e k' → Takes k k' →
      BasicCode p q Γ (.stmt (.assign sp "=" [.ident sx x] [e])) Γ
  | compound {Γ : Ctx} {sp sx : Span} {op : String} {o : BinOp} {x : String} {e : Expr}
      {k k' : Kind} :
    AssignKind.ofString? op = some (.compound o) → Γ.flatten.lookup x = some k →
      Basic (Γ.flatten.lookup ·) e k' → opKind o k k' = some k →
      BasicCode p q Γ (.stmt (.assign sp op [.ident sx x] [e])) Γ
  | incDec {Γ : Ctx} {sp sx : Span} {op : String} {x : String} :
    op = "++" ∨ op = "--" → Γ.flatten.lookup x = some .int →
      BasicCode p q Γ (.stmt (.incDec sp op (.ident sx x))) Γ
  | var {Γ : Ctx} {sp sg sv : Span} {x : String} {te e : Expr} {t : Ty} {k k' : Kind} :
    x ≠ "_" → x ≠ "" → typeOf p te = some t → Holds p k t → Basic (Γ.flatten.lookup ·) e k' →
      Takes k k' →
      BasicCode p q Γ (.stmt (.decl sp (.mk sg "var" [.value sv [x] (some te) [e]]))) (Γ.declare x k)
  | varZero {Γ : Ctx} {sp sg sv : Span} {x : String} {te : Expr} {t : Ty} {k : Kind} :
    x ≠ "_" → x ≠ "" → typeOf p te = some t → Holds p k t → Eval.zeroOf q te = some k.zero →
      BasicCode p q Γ (.stmt (.decl sp (.mk sg "var" [.value sv [x] (some te) []]))) (Γ.declare x k)
  | ite {Γ Γ₁ Γ₂ Γ₃ : Ctx} {sp : Span} {i els : Option Stmt} {c : Expr} {body : Stmt} :
    simple i → BasicCode p q ([] :: Γ) (.opt i) Γ₁ → Basic (Γ₁.flatten.lookup ·) c .bool →
      BasicCode p q Γ₁ (.stmt body) Γ₂ → BasicCode p q Γ₁ (.opt els) Γ₃ →
      BasicCode p q Γ (.stmt (.ifStmt sp i c body els)) Γ
  /-- The clauses are basic whatever the value of the switch expression is. -/
  | switch {Γ Γ₁ : Ctx} {sp bsp : Span} {i : Option Stmt} {tag : Option Expr} {k : Kind}
      {cs : List CaseClause} :
    simple i → BasicCode p q ([] :: Γ) (.opt i) Γ₁ → BasicTag (Γ₁.flatten.lookup ·) tag k →
      (∀ v w t, Has p k.ofVar v w t → Holds p k.ofVar t →
        BasicCode p q Γ₁ (.clauses v (w, t) cs none) Γ₁) →
      BasicCode p q Γ (.stmt (.switchStmt sp i tag bsp cs)) Γ
  | noClause {Γ : Ctx} {v : Eval.Val} {w : TVal} : BasicCode p q Γ (.clauses v w [] none) Γ
  | runDefault {Γ Γ₁ : Ctx} {v : Eval.Val} {w : TVal} {body : List Stmt} :
    BasicCode p q ([] :: Γ) (.list body) Γ₁ → BasicCode p q Γ (.clauses v w [] (some body)) Γ
  | default {Γ : Ctx} {v : Eval.Val} {w : TVal} {sp : Span} {body : List Stmt}
      {cs : List CaseClause} {dflt : Option (List Stmt)} :
    BasicCode p q Γ (.clauses v w cs (some body)) Γ →
      BasicCode p q Γ (.clauses v w (.mk sp none body :: cs) dflt) Γ
  | case {Γ Γ₁ : Ctx} {v : Eval.Val} {w : Memory.Val} {t : Ty} {k : Kind} {sp : Span}
      {es : List Expr} {body : List Stmt} {cs : List CaseClause} {dflt : Option (List Stmt)} :
    Has p k v w t → BasicCases (Γ.flatten.lookup ·) k es → BasicCode p q ([] :: Γ) (.list body) Γ₁ →
      BasicCode p q Γ (.clauses v (w, t) cs dflt) Γ →
      BasicCode p q Γ (.clauses v (w, t) (.mk sp (some es) body :: cs) dflt) Γ

/-- The outcome after a block that starts with the variables `E`: those of the
block are gone. -/
def leave (E : Eval.Env) : Option Eval.Outcome → Option Eval.Outcome
  | some (.normal E') => some (.normal (E'.drop (E'.length - E.length)))
  | some (.brk E') => some (.brk (E'.drop (E'.length - E.length)))
  | some (.cont E') => some (.cont (E'.drop (E'.length - E.length)))
  | x => x

/-- A run of code in `Spec/Eval.lean`. -/
def evalCode (q : Eval.Program) (f : Nat) (E : Eval.Env) : Code → Option Eval.Outcome
  | .stmt s | .opt (some s) => Eval.execStmt q f E s
  | .list ss => Eval.exec q f E ss
  | .opt none => some (.normal E)
  | .clauses v _ cs dflt => leave E (Eval.execClauses q f E v cs dflt)

/-- A run of code in `Spec/Run.lean`. -/
def runCode (p : Program) (n : Nat) (R : Env) : Code → M (Flow × Env)
  | .stmt s | .opt (some s) => exec p n R s
  | .list ss => execList p n R ss
  | .opt none => pure (.normal, R)
  | .clauses _ w cs dflt => (·, R) <$> execClauses p n R w cs dflt

/-! ### Agreement -/

/-- The variables of both interpreters at one point of the code. -/
structure State (p : Program) (m : Store) (Γ : Ctx) (E : Eval.Env) (R : Env) : Prop where
  vars : Vars p m Γ.flatten E R.flatten
  /-- The blocks of both have the same names. -/
  names : R.map (·.map (·.1)) = Γ.map (·.map (·.1))

/-- The variables `E` have those of `R` at the end, after some of inner
blocks. -/
def Inner (p : Program) (m : Store) (Γ : Ctx) (E : Eval.Env) (R : Env) : Prop :=
  ∃ Δ S, S.length = Δ.length ∧ Vars p m (Δ ++ Γ.flatten) E (S ++ R.flatten)

/-- `Γ'` and `R'` add variables to `Γ` and `R`. -/
def Extends (Γ Γ' : Ctx) (R R' : Env) : Prop :=
  ∃ Δ S, S.length = Δ.length ∧ Γ'.flatten = Δ ++ Γ.flatten ∧ R'.flatten = S ++ R.flatten

theorem Extends.refl (Γ : Ctx) (R : Env) : Extends Γ Γ R R := ⟨[], [], rfl, rfl, rfl⟩

theorem Extends.trans {Γ Γ₁ Γ₂ : Ctx} {R R₁ R₂ : Env} (h : Extends Γ Γ₁ R R₁)
    (k : Extends Γ₁ Γ₂ R₁ R₂) : Extends Γ Γ₂ R R₂ := by
  obtain ⟨Δ, S, h1, h2, h3⟩ := h
  obtain ⟨Δ', S', k1, k2, k3⟩ := k
  exact ⟨Δ' ++ Δ, S' ++ S, by simp [h1, k1], by rw [k2, h2, List.append_assoc],
    by rw [k3, h3, List.append_assoc]⟩

theorem Inner.trans {Γ Γ₁ : Ctx} {R R₁ : Env} (h : Extends Γ Γ₁ R R₁)
    (k : Inner p m Γ₁ E R₁) : Inner p m Γ E R := by
  obtain ⟨Δ, S, h1, h2, h3⟩ := h
  obtain ⟨Δ', S', k1, k2⟩ := k
  exact ⟨Δ' ++ Δ, S' ++ S, by simp [h1, k1], by simpa [h2, h3, List.append_assoc] using k2⟩

/-- A run from the variables `Γ` and `R` ends in the store interpreter as it
does in `Spec/Eval.lean`: in the same way, with the same values in the
variables and the same value returned, or both panic. -/
def Ends (p : Program) (Γ Γ' : Ctx) (R : Env) (x : Option Eval.Outcome)
    (y : Option (Except Panic (Flow × Env) × Store)) : Prop :=
  match x with
  | some (.normal E) => ∃ R' m, y = some (.ok (.normal, R'), m) ∧ State p m Γ' E R' ∧
      Extends Γ Γ' R R'
  | some (.brk E) => ∃ R' m, y = some (.ok (.brk, R'), m) ∧ Inner p m Γ E R
  | some (.cont E) => ∃ R' m, y = some (.ok (.cont, R'), m) ∧ Inner p m Γ E R
  | some (.ret v) => ∃ R' m k w t, y = some (.ok (.ret [(w, t)], R'), m) ∧ Has p k v w t
  | some (.panic _) => ∃ e m, y = some (.error e, m)
  | none => False

theorem Le.of_succ {α : Type} {x : Nat → M α} (h : ∀ n, Le (x n) (x (n + 1))) {n k : Nat}
    (le : n ≤ k) : Le (x n) (x k) := by
  induction le with
  | refl => exact .refl _
  | step _ ih => exact ih.trans (h _)

theorem runCode_le {n k : Nat} (le : n ≤ k) (R : Env) (c : Code) :
    Le (runCode p n R c) (runCode p k R c) := by
  cases c with
  | stmt s => exact Le.of_succ (fun n => (grows p n).exec R s) le
  | list ss => exact Le.of_succ (fun n => (grows p n).execList R ss) le
  | opt s =>
    cases s with
    | none => exact .refl _
    | some s => exact Le.of_succ (fun n => (grows p n).exec R s) le
  | clauses _ w cs dflt =>
    exact .bind (Le.of_succ (fun n => (grows p n).execClauses R w cs dflt) le) fun _ => .refl _

theorem Ends.le {Γ Γ' : Ctx} {R : Env} {x : Option Eval.Outcome} {a b : M (Flow × Env)}
    (h : Ends p Γ Γ' R x (a m)) (le : Le a b) : Ends p Γ Γ' R x (b m) := by
  cases ha : a m with
  | none =>
    rw [ha] at h
    unfold Ends at h
    split at h <;> simp at h
  | some r => rw [le m r ha, ← ha]; exact h

/-- Use the value of an expression. -/
theorem Ends.value {Γ Γ' : Ctx} {R : Env} {k : Kind} {x : Core.Res Eval.Val Eval.Val} {y : M TVal}
    (h : Agrees p k m x y) {f : Eval.Val → Option Eval.Outcome} {g : TVal → M (Flow × Env)}
    (hf : ∀ v w t, Has p k v w t → Ends p Γ Γ' R (f v) (g (w, t) m)) :
    Ends p Γ Γ' R (Eval.withValue x f) ((y >>= g) m) := by
  rcases x with _ | e | v
  · exact h.elim
  · obtain ⟨e, h⟩ := h
    exact ⟨e, m, by simp [bind_apply, h]⟩
  · obtain ⟨w, t, hv, h⟩ := h
    simpa [bind_apply, h] using hf v w t hv

theorem Basic.strip {K : String → Option Kind} {e : Expr} {k : Kind} (h : Basic K e k)
    (q : Eval.Program) (f : Nat) (E : Eval.Env) :
    Basic K (stripParens e) k ∧ Eval.eval q f E (stripParens e) = Eval.eval q f E e ∧
      ∀ sp g args dots, stripParens e ≠ .call sp g args dots := by
  induction h with
  | paren _ ih =>
    refine ⟨ih.1, ?_, ih.2.2⟩
    rw [stripParens, ih.2.1, Eval.eval]
  | var h => exact ⟨.var h, rfl, by simp [stripParens]⟩
  | int h k => exact ⟨.int h k, rfl, by simp [stripParens]⟩
  | str h => exact ⟨.str h, rfl, by simp [stripParens]⟩
  | binary h k l r => exact ⟨.binary h k l r, rfl, by simp [stripParens]⟩
  | and l r => exact ⟨.and l r, rfl, by simp [stripParens]⟩
  | or l r => exact ⟨.or l r, rfl, by simp [stripParens]⟩
  | not h => exact ⟨.not h, rfl, by simp [stripParens]⟩
  | neg h => exact ⟨.neg h, rfl, by simp [stripParens]⟩

/-- The value on the right of an assignment or a `return`. -/
theorem evalMulti_agrees {K : String → Option Kind} {R : Env} (env : EnvAgrees p K m E R)
    {e : Expr} {k : Kind} (h : Basic K e k) (q : Eval.Program) (f : Nat) :
    ∃ N, ∀ n, N ≤ n → ∃ y, evalMulti p (n + 1) R [e] = y >>= (fun v => pure [v]) ∧
      Agrees p k m (Eval.eval q f E e) y := by
  obtain ⟨hb, he, hc⟩ := h.strip q f E
  obtain ⟨N, hN⟩ := eval_agrees (q := q) env hb
  refine ⟨N, fun n hn => ⟨eval p n R (stripParens e), ?_, he ▸ hN n hn f⟩⟩
  unfold evalMulti
  dsimp only
  split
  · next h => exact absurd h (hc _ _ _ _)
  · rfl

theorem State.find {Γ : Ctx} {R : Env} (h : State p m Γ E R) {x : String} {k : Kind}
    (hx : Γ.flatten.lookup x = some k) (s : Span) (n : Nat) :
    ∃ v w a t, E.lookup x = some v ∧ R.flatten.lookup x = some (a, t) ∧ Has p k v w t ∧ Holds p k t ∧
      operand p (n + 1) R (.ident s x) = pure (.place { addr := a } [] t) ∧
      Operand.read p (.place { addr := a } [] t) m = some (.ok (w, t), m) := by
  obtain ⟨h1, _, v, w, a, t, hv, ha, hl, hh, ht⟩ := h.vars.find hx
  refine ⟨v, w, a, t, hv, ha, hh, ht, ?_, ?_⟩
  · unfold operand
    simp [h1, find_eq, ha]
  · simp [Operand.read, Operand.locate, partOf, Part.steps, ofRes, reads, ofOption, bind_apply, hl]

/-- Assign to a variable in both interpreters. -/
theorem State.assign {Γ : Ctx} {R : Env} (h : State p m Γ E R) {x : String} {k k' : Kind}
    (hx : Γ.flatten.lookup x = some k) {v : Eval.Val} {w : Memory.Val} {s : Ty}
    (hv : Has p k' v w s) (hk : Takes k k') {a : Nat} {t : Ty}
    (ha : R.flatten.lookup x = some (a, t)) :
    ∃ m', Operand.assign p (.place { addr := a } [] t) (w, s) m = some (.ok (), m') ∧
      State p m' Γ (E.set x v) R := by
  obtain ⟨b, u, m', hb, hu, hm, h'⟩ := h.vars.assign hx (v := v) (w := w)
    fun t ht => (hv.assignable hk ht).2
  obtain ⟨rfl, rfl⟩ : a = b ∧ t = u := by simpa [ha] using hb
  refine ⟨m', ?_, h', h.names⟩
  simp [Operand.assign, Operand.locate, partOf, Part.steps, ofRes, writes, ofOption, bind_apply,
    (hv.assignable hk hu).1, hm]
  rfl

/-- Declare a variable in both interpreters. -/
theorem State.declare {Γ : Ctx} {R : Env} (h : State p m Γ E R) {x : String} {k : Kind}
    (h1 : x ≠ "_") (h2 : x ≠ "") {v : Eval.Val} {w : Memory.Val} {t : Ty} (hv : Has p k v w t)
    (ht : Holds p k t) :
    ∃ R' m', Run.declare R x w t m = some (.ok R', m') ∧
      State p m' (Γ.declare x k) ((x, v) :: E) R' ∧ Extends Γ (Γ.declare x k) R R' := by
  have hd := h.vars.declare h1 h2 hv ht
  have hn := h.names
  cases R with
  | nil =>
    cases Γ with
    | cons => simp at hn
    | nil =>
      exact ⟨[[(x, m.length, t)]], _, by simp [Run.declare, h1, h2, allocate, alloc, bind_apply]; rfl,
        ⟨hd, rfl⟩, [(x, k)], [(x, m.length, t)], rfl, rfl, rfl⟩
  | cons b R =>
    cases Γ with
    | nil => simp at hn
    | cons c Γ =>
      simp only [List.map_cons, List.cons.injEq] at hn
      exact ⟨((x, m.length, t) :: b) :: R, _,
        by simp [Run.declare, h1, h2, allocate, alloc, bind_apply]; rfl,
        ⟨hd, by simp [Ctx.declare, hn.1, hn.2]⟩, [(x, k)], [(x, m.length, t)], rfl, rfl, rfl⟩

/-- The innermost block of both has the same names. -/
theorem State.head {Γ : Ctx} {R : Env} (h : State p m Γ E R) {x : String}
    (hx : Γ.head?.bind (·.lookup x) = none) : R.head?.bind (·.lookup x) = none := by
  have key : ∀ {α β : Type} (b : List (String × α)) (c : List (String × β)),
      b.map (·.1) = c.map (·.1) → c.lookup x = none → b.lookup x = none := by
    intro α β b
    induction b with
    | nil => intros; rfl
    | cons r b ih =>
      intro c hn hc
      cases c with
      | nil => cases hn
      | cons s c =>
        simp only [List.map_cons, List.cons.injEq] at hn
        obtain ⟨y, r⟩ := r
        obtain ⟨z, s⟩ := s
        obtain ⟨rfl, hn⟩ := hn
        simp only [List.lookup_cons] at hc ⊢
        split
        · next e => simp [e] at hc
        · next e => exact ih c hn (by simpa [e] using hc)
  have hn := h.names
  cases R with
  | nil => rfl
  | cons b R =>
    cases Γ with
    | nil => cases hn
    | cons c Γ => exact key b c (List.cons.inj hn).1 hx

theorem State.inner {Γ : Ctx} {R : Env} (h : State p m Γ E R) : Inner p m Γ E R :=
  ⟨[], [], rfl, h.vars⟩

/-- Leave a block, after which its variables are gone. -/
theorem Inner.leave {Γ : Ctx} {R : Env} {E' : Eval.Env} (h : Inner p m Γ E' R)
    (hl : E.length = Γ.flatten.length) (hn : R.map (·.map (·.1)) = Γ.map (·.map (·.1))) :
    State p m Γ (E'.drop (E'.length - E.length)) R := by
  obtain ⟨Δ, S, hs, hv⟩ := h
  have : E'.length - E.length = Δ.length := by
    have := hv.length.1
    simp only [List.length_append] at this
    omega
  rw [this]
  exact ⟨hv.drop hs, hn⟩

/-! ### Blocks -/

/-- `Ends` for a run after which the variables are those before it. -/
def Closed (p : Program) (Γ : Ctx) (R : Env) (x : Option Eval.Outcome)
    (y : Option (Except Panic Flow × Store)) : Prop :=
  match x with
  | some (.normal E) => ∃ m, y = some (.ok .normal, m) ∧ State p m Γ E R
  | some (.brk E) => ∃ m, y = some (.ok .brk, m) ∧ State p m Γ E R
  | some (.cont E) => ∃ m, y = some (.ok .cont, m) ∧ State p m Γ E R
  | some (.ret v) => ∃ m k w t, y = some (.ok (.ret [(w, t)]), m) ∧ Has p k v w t
  | some (.panic _) => ∃ e m, y = some (.error e, m)
  | none => False

theorem Closed.le {Γ : Ctx} {R : Env} {x : Option Eval.Outcome} {a b : M Flow}
    (h : Closed p Γ R x (a m)) (le : Le a b) : Closed p Γ R x (b m) := by
  cases ha : a m with
  | none =>
    rw [ha] at h
    unfold Closed at h
    split at h <;> simp at h
  | some r => rw [le m r ha, ← ha]; exact h

/-- Leave a block. -/
theorem Ends.leave {Γ Γ₁ Γ' : Ctx} {R R₁ : Env} {x : Option Eval.Outcome} {y : M (Flow × Env)}
    (h : Ends p Γ₁ Γ' R₁ x (y m)) (he : Extends Γ Γ₁ R R₁) (s : ∃ m, State p m Γ E R) :
    Closed p Γ R (Run.leave E x) ((y >>= fun r => pure r.1) m) := by
  obtain ⟨m₀, s⟩ := s
  have hl := s.vars.length.1
  rcases x with _ | ⟨E' | v | v | E' | E'⟩
  · exact h.elim
  · obtain ⟨R', m', h, hs, hx⟩ := h
    exact ⟨m', by simp [bind_apply, h], (hs.inner.trans (he.trans hx)).leave hl s.names⟩
  · obtain ⟨R', m', k, w, t, h, hv⟩ := h
    exact ⟨m', k, w, t, by simp [bind_apply, h], hv⟩
  · obtain ⟨e, m', h⟩ := h
    exact ⟨e, m', by simp [bind_apply, h]⟩
  · obtain ⟨R', m', h, hi⟩ := h
    exact ⟨m', by simp [bind_apply, h], (hi.trans he).leave hl s.names⟩
  · obtain ⟨R', m', h, hi⟩ := h
    exact ⟨m', by simp [bind_apply, h], (hi.trans he).leave hl s.names⟩

theorem Closed.ends {Γ : Ctx} {R : Env} {x : Option Eval.Outcome} {y : M Flow}
    (h : Closed p Γ R x (y m)) : Ends p Γ Γ R x ((y >>= fun fl => pure (fl, R)) m) := by
  rcases x with _ | ⟨E' | v | v | E' | E'⟩
  · exact h.elim
  · obtain ⟨m', h, hs⟩ := h
    exact ⟨R, m', by simp [bind_apply, h], hs, .refl _ _⟩
  · obtain ⟨m', k, w, t, h, hv⟩ := h
    exact ⟨R, m', k, w, t, by simp [bind_apply, h], hv⟩
  · obtain ⟨e, m', h⟩ := h
    exact ⟨e, m', by simp [bind_apply, h]⟩
  · obtain ⟨m', h, hs⟩ := h
    exact ⟨R, m', by simp [bind_apply, h], hs.inner⟩
  · obtain ⟨m', h, hs⟩ := h
    exact ⟨R, m', by simp [bind_apply, h], hs.inner⟩

/-- Leave a second block around the first. -/
theorem Closed.leave {Γ Γ₁ : Ctx} {R R₁ : Env} {x : Option Eval.Outcome} {y : M Flow}
    (h : Closed p Γ₁ R₁ x (y m)) (he : Extends Γ Γ₁ R R₁) (s : ∃ m, State p m Γ E R) :
    Closed p Γ R (Run.leave E x) (y m) := by
  have := h.ends.leave he s
  simpa [bind_assoc] using this

/-- An `if` after its init statement. -/
def branch (p : Program) (n : Nat) (R : Env) (c : Expr) (body : Stmt) (els : Option Stmt) :
    M Flow := do
  let (.bool b, _) ← eval p n R c | stuck
  if b then return (← runCode p n R (.stmt body)).1
  else return (← runCode p n R (.opt els)).1

theorem exec_if (n : Nat) (R : Env) (sp : Span) (i : Option Stmt) (c : Expr) (body : Stmt)
    (els : Option Stmt) : exec p (n + 1) R (.ifStmt sp i c body els) =
      execInit p n ([] :: R) i >>= fun inner => branch p n inner c body els >>= fun fl =>
        pure (fl, R) := by
  rw [exec]
  refine congrArg _ (funext fun inner => ?_)
  unfold branch
  rw [bind_assoc]
  refine congrArg _ (funext fun v => ?_)
  obtain ⟨v, t⟩ := v
  cases v with
  | bool b => cases b <;> cases els <;> simp [runCode]
  | _ => rfl

theorem execInit_eq (n : Nat) (R : Env) (i : Option Stmt) :
    execInit p (n + 1) R i = runCode p n R (.opt i) >>= fun r => pure r.2 := by
  cases i <;> simp [execInit, runCode]

theorem eval_block (q : Eval.Program) (f : Nat) (E : Eval.Env) (sp : Span) (ss : List Stmt) :
    Eval.execStmt q f E (.block sp ss) = leave E (Eval.exec q f E ss) := by
  rw [Eval.execStmt]
  rcases Eval.exec q f E ss with _ | ⟨_ | _ | _ | _ | _⟩ <;> rfl

theorem eval_if (q : Eval.Program) (f : Nat) (E : Eval.Env) (sp : Span) (c : Expr) (body : Stmt)
    (els : Option Stmt) : Eval.execStmt q f E (.ifStmt sp none c body els) =
      Eval.withValue (Eval.eval q f E c) fun
        | .bool b => leave E (evalCode q f E (if b then .stmt body else .opt els))
        | _ => none := by
  rw [Eval.execStmt]
  refine congrArg _ (funext fun v => ?_)
  cases v with
  | bool b =>
    cases b
    · cases els with
      | none => rfl
      | some s =>
        simp only [evalCode, Bool.false_eq_true, if_false]
        rcases Eval.execStmt q f E s with _ | ⟨_ | _ | _ | _ | _⟩ <;> rfl
    · simp only [evalCode, if_true]
      rcases Eval.execStmt q f E body with _ | ⟨_ | _ | _ | _ | _⟩ <;> rfl
  | _ => rfl

theorem eval_if_init (q : Eval.Program) (f : Nat) (E : Eval.Env) (sp : Span) (i : Stmt) (c : Expr)
    (body : Stmt) (els : Option Stmt) : Eval.execStmt q f E (.ifStmt sp (some i) c body els) =
      match Eval.execStmt q f E i with
      | some (.normal E₁) => leave E (Eval.execStmt q f E₁ (.ifStmt sp none c body els))
      | x => leave E x := by
  rw [Eval.execStmt]
  rcases Eval.execStmt q f E i with _ | ⟨E₁ | _ | _ | _ | _⟩ <;> try rfl
  dsimp only [Option.bind_eq_bind, Option.bind_some]
  rcases Eval.execStmt q f E₁ (.ifStmt sp none c body els) with _ | ⟨_ | _ | _ | _ | _⟩ <;> rfl

theorem leave_leave (E : Eval.Env) (x : Option Eval.Outcome) : leave E (leave E x) = leave E x := by
  rcases x with _ | ⟨_ | _ | _ | _ | _⟩ <;> simp [leave] <;> omega

theorem eval_if_leave (q : Eval.Program) (f : Nat) (E : Eval.Env) (sp : Span) (c : Expr)
    (body : Stmt) (els : Option Stmt) :
    leave E (Eval.execStmt q f E (.ifStmt sp none c body els)) =
      Eval.execStmt q f E (.ifStmt sp none c body els) := by
  rw [eval_if]
  rcases Eval.eval q f E c with _ | v | v
  · rfl
  · rfl
  · cases v with
    | bool b => exact leave_leave _ _
    | _ => rfl

theorem branch_le {n k : Nat} (le : n ≤ k) (R : Env) (c : Expr) (body : Stmt)
    (els : Option Stmt) : Le (branch p n R c body els) (branch p k R c body els) := by
  unfold branch
  refine .bind (Le.of_succ (fun n => (grows p n).eval R c) le) fun v => ?_
  split
  · split
    · exact .bind (runCode_le le _ _) fun _ => .refl _
    · exact .bind (runCode_le le _ _) fun _ => .refl _
  · exact .refl _

theorem Ends.normal {Γ Γ' : Ctx} {R : Env} {x : String} {v₀ v : Eval.Val}
    {y : Option (Except Panic (Flow × Env) × Store)} {m' : Store}
    (h : y = some (.ok (.normal, R), m')) (s : State p m' Γ (E.set x v) R)
    (hE : E.lookup x = some v₀) (hΓ : Γ = Γ' := by rfl) :
    Ends p Γ Γ' R (do let _ ← E.lookup x; return .normal (E.set x v)) y := by
  subst hΓ
  rw [hE]
  exact ⟨R, m', h, s, .refl _ _⟩

/-- Code after other code. -/
theorem Ends.after {Γ Γ₁ Γ₂ : Ctx} {R R₁ : Env} {x : Option Eval.Outcome}
    {y : Option (Except Panic (Flow × Env) × Store)} (he : Extends Γ Γ₁ R R₁)
    (h : Ends p Γ₁ Γ₂ R₁ x y) : Ends p Γ Γ₂ R x y := by
  rcases x with _ | ⟨E' | v | v | E' | E'⟩
  · exact h
  · obtain ⟨R', m', h, hs, hx⟩ := h
    exact ⟨R', m', h, hs, he.trans hx⟩
  · exact h
  · exact h
  · obtain ⟨R', m', h, hi⟩ := h
    exact ⟨R', m', h, hi.trans he⟩
  · obtain ⟨R', m', h, hi⟩ := h
    exact ⟨R', m', h, hi.trans he⟩

theorem zero_has {k : Kind} {t : Ty} (h : Holds p k t) :
    ∃ w, zero p t = some w ∧ Has p k k.zero w t := by
  cases k with
  | const => exact h.elim
  | int =>
    obtain ⟨name, hu⟩ := id h
    exact ⟨.int 0, by show zeroAt p 64 t = _; rw [zeroAt]; simp [hu], .int h (by simp [InRange])⟩
  | bool =>
    have hu : under p t = some .bool := h
    exact ⟨.bool false, by show zeroAt p 64 t = _; rw [zeroAt]; simp [hu], .bool (.inl h)⟩
  | str =>
    have hu : under p t = some .string := h
    exact ⟨.str "", by show zeroAt p 64 t = _; rw [zeroAt]; simp [hu], .str (.inl h)⟩

theorem drop_one {a b : String} (h : a.toList.take (a.length - 1) = b.toList) :
    (a.dropEnd 1).toString = b :=
  String.toList_inj.mp (String.toList_copy_dropEnd.trans h)

/-- `op` without its `=` is the operator of `op`. -/
theorem compound_op {op : String} {o : BinOp} (h : AssignKind.ofString? op = some (.compound o)) :
    op ≠ ":=" ∧ op ≠ "=" ∧ BinOp.ofString? (op.dropEnd 1).toString = some o := by
  unfold AssignKind.ofString? at h
  split at h <;> simp at h <;> subst h <;> refine ⟨by decide, by decide, ?_⟩
  · rw [drop_one (b := "+") (by decide)]; rfl
  · rw [drop_one (b := "-") (by decide)]; rfl
  · rw [drop_one (b := "*") (by decide)]; rfl
  · rw [drop_one (b := "/") (by decide)]; rfl
  · rw [drop_one (b := "%") (by decide)]; rfl

/-! ### The theorem -/

/-- The init statement of an `if` ends normally or panics. -/
theorem simple_ends {q : Eval.Program} {Γ Γ' : Ctx} {i : Option Stmt} (hs : simple i)
    (h : BasicCode p q Γ (.opt i) Γ') (f : Nat) (E : Eval.Env) {o : Eval.Outcome}
    (ho : evalCode q f E (.opt i) = some o) : (∃ E', o = .normal E') ∨ ∃ v, o = .panic v := by
  have value : ∀ {x : Core.Res Eval.Val Eval.Val} {K : Eval.Val → Option Eval.Outcome},
      (∀ v o, K v = some o → ∃ E', o = .normal E') → Eval.withValue x K = some o →
        (∃ E', o = .normal E') ∨ ∃ v, o = .panic v := by
    intro x K hK hx
    rcases x with _ | v | v
    · cases hx
    · exact .inr ⟨v, (Option.some.inj hx).symm⟩
    · exact .inl (hK v o hx)
  cases h with
  | none => exact .inl ⟨E, (Option.some.inj ho).symm⟩
  | some h =>
    simp only [evalCode] at ho
    cases h with
    | define =>
      rw [Eval.execStmt] at ho
      exact value (fun v o h => ⟨_, (Option.some.inj h).symm⟩) ho
    | @assign _ _ _ x =>
      rw [Eval.execStmt] at ho
      refine value (fun v o h => ?_) ho
      cases hE : E.lookup x <;> simp [hE] at h
      exact ⟨_, h.symm⟩
    | @compound _ _ _ _ _ x _ _ _ hop =>
      rw [Eval.execStmt] at ho
      · simp only [hop] at ho
        cases hE : E.lookup x <;> simp only [hE, reduceCtorEq] at ho
        exact value (fun v o h => ⟨_, (Option.some.inj h).symm⟩) ho
    | @incDec _ _ _ op x =>
      rw [Eval.execStmt] at ho
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at ho
      obtain ⟨_, _, _, _, _, _, h⟩ := ho
      exact .inl ⟨_, (Option.some.inj h).symm⟩
    | _ => cases hs

/-- Run the init statement of an `if` or a `switch`, then the rest `Y`, which
does what `X` does in `Spec/Eval.lean`. -/
theorem init_agrees {q : Eval.Program} {Γ Γ₁ : Ctx} {i : Option Stmt} {f : Nat} {R : Env}
    (s : State p m Γ E R) (hs : simple i) (hi : BasicCode p q ([] :: Γ) (.opt i) Γ₁)
    (h : ∃ n, Ends p ([] :: Γ) Γ₁ ([] :: R) (evalCode q f E (.opt i))
      (runCode p n ([] :: R) (.opt i) m))
    {X : Eval.Env → Option Eval.Outcome} {Y : Nat → Env → M Flow}
    (le : ∀ {n k}, n ≤ k → ∀ R, Le (Y n R) (Y k R))
    (rest : ∀ {m E R}, State p m Γ₁ E R → ∃ n, Closed p Γ₁ R (X E) (Y n R m)) :
    ∃ n, Closed p Γ R
      (match evalCode q f E (.opt i) with
        | some (.normal E₁) => leave E (X E₁)
        | x => leave E x)
      ((execInit p (n + 1) ([] :: R) i >>= fun R' => Y (n + 1) R') m) := by
  obtain ⟨n₁, h₁⟩ := h
  have hs := fun o => simple_ends (o := o) hs hi f E
  rcases ho : evalCode q f E (.opt i) with _ | o <;> rw [ho] at h₁
  · exact h₁.elim
  rcases hs _ ho with ⟨E₁, rfl⟩ | ⟨v, rfl⟩
  · obtain ⟨R₁, m₁, h₁, s₁, he⟩ := h₁
    obtain ⟨n₂, h₂⟩ := rest s₁
    refine ⟨max n₁ n₂, ?_⟩
    have h₁' := runCode_le (Nat.le_max_left n₁ n₂) ([] :: R) (.opt i) m _ h₁
    have h₂' := h₂.le (le (Nat.le_succ_of_le (Nat.le_max_right n₁ n₂)) R₁)
    have he : Extends Γ Γ₁ R R₁ := he
    rw [execInit_eq, bind_apply, bind_apply, h₁']
    exact h₂'.leave he ⟨m, s⟩
  · obtain ⟨e, m₁, h₁⟩ := h₁
    refine ⟨n₁, e, m₁, ?_⟩
    rw [execInit_eq]
    simp [bind_apply, map_apply, h₁]

/-! ### `switch` -/

/-- The type and the value that the clauses compare with. -/
def tagValue (p : Program) (n : Nat) (R : Env) : Option Expr → M TVal
  | some e => do
    let (v, t) ← eval p n R e
    let t ← ofOption (Run.defaultType p t)
    pure (← ofOption (Run.assignable p t (v, t)), t)
  | none => pure (.bool true, .bool)

/-- The value of a switch expression in `Spec/Eval.lean`. -/
def evalTag (q : Eval.Program) (f : Nat) (E : Eval.Env) : Option Expr → Core.Res Eval.Val Eval.Val
  | none => Core.Res.ok (.bool true)
  | some e => Eval.eval q f E e

/-- `break` ends a `switch`. -/
def catchBrk : Option Eval.Outcome → Option Eval.Outcome
  | some (.brk E) => some (.normal E)
  | x => x

/-- A `switch` after its init statement. -/
def choose (p : Program) (n : Nat) (R : Env) (tag : Option Expr) (cs : List CaseClause) :
    M Flow := do
  let v ← tagValue p n R tag
  match ← execClauses p n R v cs none with
  | .brk => return .normal
  | f => return f

theorem exec_switch (n : Nat) (R : Env) (sp bsp : Span) (i : Option Stmt) (tag : Option Expr)
    (cs : List CaseClause) : exec p (n + 1) R (.switchStmt sp i tag bsp cs) =
      (execInit p n ([] :: R) i >>= fun inner => choose p n inner tag cs) >>= fun fl =>
        pure (fl, R) := by
  rw [exec, bind_assoc]
  refine congrArg _ (funext fun inner => ?_)
  cases tag <;> simp only [choose, tagValue, bind_assoc, pure_bind]
  · refine congrArg _ (funext fun r => ?_)
    cases r <;> rfl
  · refine congrArg _ (funext fun _ => congrArg _ (funext fun _ => congrArg _ (funext fun _ =>
      congrArg _ (funext fun r => ?_))))
    cases r <;> rfl

theorem eval_switch (q : Eval.Program) (f : Nat) (E : Eval.Env) (sp bsp : Span)
    (tag : Option Expr) (cs : List CaseClause) :
    Eval.execStmt q f E (.switchStmt sp none tag bsp cs) =
      Eval.withValue (evalTag q f E tag) fun v =>
          catchBrk (leave E (Eval.execClauses q f E v cs none)) := by
  rw [Eval.execStmt.eq_def]
  change Eval.withValue (evalTag q f E tag) _ = _
  refine congrArg _ (funext fun v => ?_)
  rcases Eval.execClauses q f E v cs none with _ | ⟨_ | _ | _ | _ | _⟩ <;> rfl

theorem eval_switch_leave (q : Eval.Program) (f : Nat) (E : Eval.Env) (sp bsp : Span)
    (tag : Option Expr) (cs : List CaseClause) :
    leave E (Eval.execStmt q f E (.switchStmt sp none tag bsp cs)) =
      Eval.execStmt q f E (.switchStmt sp none tag bsp cs) := by
  rw [eval_switch]
  rcases evalTag q f E tag with _ | v | v
  · rfl
  · rfl
  · have : ∀ x, leave E (catchBrk x) = catchBrk (leave E x) := by
      rintro (_ | ⟨_ | _ | _ | _ | _⟩) <;> rfl
    simp only [Eval.withValue_ok, this, leave_leave]

theorem eval_switch_init (q : Eval.Program) (f : Nat) (E : Eval.Env) (sp bsp : Span)
    (i : Option Stmt) (tag : Option Expr) (cs : List CaseClause) :
    Eval.execStmt q f E (.switchStmt sp i tag bsp cs) =
      match evalCode q f E (.opt i) with
      | some (.normal E₁) => leave E (Eval.execStmt q f E₁ (.switchStmt sp none tag bsp cs))
      | x => leave E x := by
  cases i with
  | none => exact (eval_switch_leave ..).symm
  | some i =>
    simp only [evalCode]
    rw [Eval.execStmt]
    rcases Eval.execStmt q f E i with _ | ⟨E₁ | _ | _ | _ | _⟩ <;> try rfl
    dsimp only [Option.bind_eq_bind, Option.bind_some]
    rcases Eval.execStmt q f E₁ (.switchStmt sp none tag bsp cs) with
      _ | ⟨_ | _ | _ | _ | _⟩ <;> rfl

theorem tagValue_le {n k : Nat} (le : n ≤ k) (R : Env) (tag : Option Expr) :
    Le (tagValue p n R tag) (tagValue p k R tag) := by
  cases tag with
  | none => exact .refl _
  | some e => exact .bind (Le.of_succ (fun n => (grows p n).eval R e) le) fun _ => .refl _

/-- The value of a switch expression, which has its default type. -/
theorem tag_agrees (hw : p.impl.width = 64) {K : String → Option Kind} {R : Env}
    (env : EnvAgrees p K m E R) {k : Kind} {tag : Option Expr} (h : BasicTag K tag k)
    (q : Eval.Program) (f : Nat) : ∃ n,
      match evalTag q f E tag with
      | some (.ok v) => ∃ w t, Has p k.ofVar v w t ∧ Holds p k.ofVar t ∧
          tagValue p n R tag m = some (.ok (w, t), m)
      | some (.error _) => ∃ e, tagValue p n R tag m = some (.error e, m)
      | none => False := by
  cases tag with
  | none =>
    obtain rfl : k = .bool := h
    have ht : IsBool p .bool := by simp [IsBool, under, under.go, typeFuel]
    exact ⟨0, .bool true, .bool, .bool (.inl ht), ht, rfl⟩
  | some e =>
    obtain ⟨n, hn⟩ := eval_agrees (q := q) env h
    have hn := hn n (Nat.le_refl _) f
    refine ⟨n, ?_⟩
    simp only [evalTag, tagValue]
    rcases hx : Eval.eval q f E e with _ | x | x <;> rw [hx] at hn
    · exact hn
    · obtain ⟨e, hn⟩ := hn
      exact ⟨e, by simp [bind_apply, hn]⟩
    · obtain ⟨w, t, hv, hn⟩ := hn
      obtain ⟨u, hd, hu⟩ := hv.defaultType hw
      have hv := (hv.assignable (ofVar_takes k) hu).2
      refine ⟨w, u, hv, hu, ?_⟩
      simp [bind_apply, hn, hd, ofOption, (hv.assignable (.inl rfl) hu).1]

theorem Closed.catch {Γ : Ctx} {R : Env} {x : Option Eval.Outcome} {y : M Flow}
    (h : Closed p Γ R x (y m)) : Closed p Γ R (catchBrk x) ((y >>= fun
      | .brk => return .normal
      | f => return f) m) := by
  rcases x with _ | ⟨E' | v | v | E' | E'⟩
  · exact h.elim
  · obtain ⟨m', h, hs⟩ := h
    exact ⟨m', by simp [bind_apply, h], hs⟩
  · obtain ⟨m', k, w, t, h, hv⟩ := h
    exact ⟨m', k, w, t, by simp [bind_apply, h], hv⟩
  · obtain ⟨e, m', h⟩ := h
    exact ⟨e, m', by simp [bind_apply, h]⟩
  · obtain ⟨m', h, hs⟩ := h
    exact ⟨m', by simp [bind_apply, h], hs⟩
  · obtain ⟨m', h, hs⟩ := h
    exact ⟨m', by simp [bind_apply, h], hs⟩

theorem choose_le {n k : Nat} (le : n ≤ k) (tag : Option Expr) (cs : List CaseClause) (R : Env) :
    Le (choose p n R tag cs) (choose p k R tag cs) := by
  exact .bind (tagValue_le le R tag) fun v =>
    .bind (Le.of_succ (fun n => (grows p n).execClauses R v cs none) le) fun _ => .refl _

/-- The comparison of a switch expression with a case expression. -/
theorem equal_agrees {k k' : Kind} {v v' : Eval.Val} {w w' : Memory.Val} {t t' : Ty}
    (h : Has p k v w t) (h' : Has p k' v' w' t') (hk : opKind .eq k k' = some .bool) :
    ∃ b, Eval.eqVal v v' = some b ∧ reads (equal p · (w, t) (w', t')) m = some (.ok b, m) := by
  have := binary_agrees (m := m) (op := "==") (o := .eq) rfl hk h h'
  have hb : binary p "==" (w, t) (w', t') =
      reads (equal p · (w, t) (w', t')) >>= fun b => pure (.bool b, .untypedBool) := rfl
  rw [hb] at this
  rcases hv : Eval.eqVal v v' with _ | b
  · simp [Eval.operate, Eval.binary, hv, Agrees, Core.Res.lift] at this
  · refine ⟨b, rfl, ?_⟩
    simp only [Eval.operate, Eval.binary, hv, Option.map_some, Core.Res.lift, Agrees,
      bind_apply] at this
    obtain ⟨w₁, t₁, hw, this⟩ := this
    cases hw
    rcases hr : reads (equal p · (w, t) (w', t')) m with _ | ⟨_ | _, _⟩ <;> rw [hr] at this <;>
      simp_all

theorem matches_agree {K : String → Option Kind} {R : Env} (env : EnvAgrees p K m E R) {k : Kind}
    {v : Eval.Val} {w : Memory.Val} {t : Ty} (hv : Has p k v w t) (q : Eval.Program) (f : Nat) :
    ∀ {es : List Expr}, BasicCases K k es → ∃ N, ∀ n, N ≤ n →
      match Eval.matchAny q f E v es with
      | some (.ok b) => matches? p n R (w, t) es m = some (.ok b, m)
      | some (.error _) => ∃ e, matches? p n R (w, t) es m = some (.error e, m)
      | none => False
  | [], _ => ⟨1, fun n hn => by
      obtain ⟨n, rfl⟩ : ∃ i, n = i + 1 := ⟨n - 1, by omega⟩
      rw [Eval.matchAny]
      simp [matches?]⟩
  | e :: es, h => by
    obtain ⟨k', hb, hk⟩ := h e List.mem_cons_self
    obtain ⟨N₁, h₁⟩ := eval_agrees (q := q) env hb
    obtain ⟨N₂, h₂⟩ := matches_agree env hv q f fun e he => h e (List.mem_cons_of_mem _ he)
    refine ⟨N₁ + N₂ + 1, fun n hn => ?_⟩
    obtain ⟨n, rfl⟩ : ∃ i, n = i + 1 := ⟨n - 1, by omega⟩
    have h₁ := h₁ n (by omega) f
    have h₂ := h₂ n (by omega)
    rw [Eval.matchAny, matches?]
    rcases hx : Eval.eval q f E e with _ | x | x <;> rw [hx] at h₁
    · exact h₁.elim
    · obtain ⟨e, h₁⟩ := h₁
      exact ⟨e, by simp [bind_apply, h₁]⟩
    · obtain ⟨w', t', hx', h₁⟩ := h₁
      obtain ⟨b, he, hr⟩ := equal_agrees (m := m) hv hx' hk
      simp only [Core.Res.andThen_ok, he]
      cases b
      · simpa [bind_apply, h₁, hr] using h₂
      · simp [bind_apply, h₁, hr]

/-- From related states, basic code ends in the store interpreter as it does in
`Spec/Eval.lean`. `int` has 64 bits, as it does there. -/
theorem code_agrees (hw : p.impl.width = 64) {q : Eval.Program} {Γ Γ' : Ctx} {c : Code}
    (h : BasicCode p q Γ c Γ') : ∀ {m : Store} {E : Eval.Env} {R : Env}, State p m Γ E R →
      ∀ f, ∃ n, Ends p Γ Γ' R (evalCode q f E c) (runCode p n R c m) := by
  induction h with
  | nil =>
    intro m E R s f
    exact ⟨1, by rw [evalCode, Eval.exec]; exact ⟨R, m, by simp [runCode, execList], s, .refl _ _⟩⟩
  | @cons Γ Γ₁ Γ₂ st ss _ _ ih₁ ih₂ =>
    intro m E R s f
    obtain ⟨n₁, h₁⟩ := ih₁ s f
    simp only [evalCode] at h₁ ih₂ ⊢
    rw [Eval.exec]
    have run : ∀ n, runCode p (n + 1) R (.list (st :: ss)) = runCode p n R (.stmt st) >>= fun
        | (.normal, R') => runCode p n R' (.list ss)
        | r => pure r := by
      intro n
      simp only [runCode]
      rw [execList]
      refine congrArg _ (funext fun r => ?_)
      obtain ⟨_ | _, _⟩ := r <;> rfl
    rcases hx : Eval.execStmt q f E st with _ | ⟨E' | v | v | E' | E'⟩ <;> rw [hx] at h₁
    · exact h₁.elim
    · obtain ⟨R', m', h₁, s', he⟩ := h₁
      obtain ⟨n₂, h₂⟩ := ih₂ s' f
      refine ⟨max n₁ n₂ + 1, ?_⟩
      have h₁' := runCode_le (Nat.le_max_left n₁ n₂) R (.stmt st) m _ h₁
      have h₂' := h₂.le (runCode_le (Nat.le_max_right n₁ n₂) R' (.list ss))
      rw [run]
      rw [bind_apply, h₁']
      exact h₂'.after he
    · obtain ⟨R', m', k, w, t, h₁, hv⟩ := h₁
      exact ⟨n₁ + 1, R', m', k, w, t, by rw [run]; simp [bind_apply, h₁], hv⟩
    · obtain ⟨e, m', h₁⟩ := h₁
      exact ⟨n₁ + 1, e, m', by rw [run]; simp [bind_apply, h₁]⟩
    · obtain ⟨R', m', h₁, hi⟩ := h₁
      exact ⟨n₁ + 1, R', m', by rw [run]; simp [bind_apply, h₁], hi⟩
    · obtain ⟨R', m', h₁, hi⟩ := h₁
      exact ⟨n₁ + 1, R', m', by rw [run]; simp [bind_apply, h₁], hi⟩
  | none => intro m E R s f; exact ⟨0, R, m, rfl, s, .refl _ _⟩
  | some _ ih => exact ih
  | @block Γ Γ₁ sp ss _ ih =>
    intro m E R s f
    obtain ⟨n, h⟩ := ih (R := [] :: R) ⟨s.vars, by simp [s.names]⟩ f
    refine ⟨n + 1, ?_⟩
    simp only [evalCode, eval_block, runCode] at h ⊢
    rw [exec]
    have := (h.leave (Γ := Γ) (R := R) ⟨[], [], rfl, rfl, rfl⟩ ⟨m, s⟩).ends
    simpa [bind_assoc] using this
  | @ret Γ sp e k hb =>
    intro m E R s f
    obtain ⟨n, hn⟩ := evalMulti_agrees s.vars.env hb q f
    obtain ⟨y, hy, ha⟩ := hn n (Nat.le_refl _)
    refine ⟨n + 2, ?_⟩
    simp only [evalCode, runCode]
    rw [Eval.execStmt, exec, hy, bind_assoc]
    exact .value ha fun v w t hv => ⟨R, m, k, w, t, rfl, hv⟩
  | brk =>
    intro m E R s f
    exact ⟨1, by rw [evalCode, Eval.execStmt]; exact ⟨R, m, by simp [runCode, exec], s.inner⟩⟩
  | cont =>
    intro m E R s f
    exact ⟨1, by rw [evalCode, Eval.execStmt]; exact ⟨R, m, by simp [runCode, exec], s.inner⟩⟩
  | @define Γ sp sx x e k h1 h2 hn hb =>
    intro m E R s f
    obtain ⟨n, hN⟩ := evalMulti_agrees s.vars.env hb q f
    obtain ⟨y, hy, ha⟩ := hN n (Nat.le_refl _)
    refine ⟨n + 2, ?_⟩
    simp only [evalCode, runCode]
    rw [Eval.execStmt, exec]
    simp only [AssignKind.ofString?, beq_self_eq_true, if_true, hy, bind_assoc]
    refine .value ha fun v w t hv => ?_
    obtain ⟨u, hu, ht⟩ := hv.defaultType hw
    obtain ⟨R', m', hd, s', he⟩ := s.declare h1 h2 (hv.assignable (ofVar_takes k) ht).2 ht
    refine ⟨R', m', ?_, s', he⟩
    simp [assignAll, s.head hn, hu, (hv.assignable (ofVar_takes k) ht).1, ofOption, map_apply, hd]
  | @assign Γ sp sx x e k k' hx hb hk =>
    intro m E R s f
    obtain ⟨n, hN⟩ := evalMulti_agrees s.vars.env hb q f
    obtain ⟨y, hy, ha⟩ := hN (n + 1) (Nat.le_succ _)
    refine ⟨n + 3, ?_⟩
    obtain ⟨v₀, w₀, a, t, hE, hR, _, _, ho, _⟩ := s.find hx sx n
    simp only [evalCode, runCode]
    rw [Eval.execStmt, exec]
    have hos : operands p (n + 2) R [.ident sx x] = pure [.place { addr := a } [] t] := by
      simp [operands, ho]
    simp only [AssignKind.ofString?, hos, hy, bind_assoc, pure_bind, String.reduceBEq,
      Bool.false_eq_true, if_false, beq_self_eq_true, if_true]
    refine .value ha fun v w u hv => ?_
    obtain ⟨m', hm, s'⟩ := s.assign hx hv hk hR
    refine Ends.normal ?_ s' hE
    simp [assignAll, map_apply, hm]
  | @compound Γ sp sx op o x e k k' hop hx hb hk =>
    intro m E R s f
    obtain ⟨n, hN⟩ := eval_agrees (q := q) s.vars.env hb
    obtain ⟨v₀, w₀, a, t, hE, hR, h₀, _, ho, hr⟩ := s.find hx sx n
    obtain ⟨n1, n2, hop'⟩ := compound_op hop
    refine ⟨n + 2, ?_⟩
    simp only [evalCode, runCode]
    rw [Eval.execStmt, exec]
    simp only [hop, hE, beq_eq_false_iff_ne.mpr n1, beq_eq_false_iff_ne.mpr n2, ho, pure_bind,
      Bool.false_eq_true, if_false]
    rw [bind_apply, hr]
    refine (congrArg (fun z : M _ => Ends p Γ Γ R _ (z m)) (bind_assoc _ _ _)).mp (Ends.value
      ((hN (n + 1) (Nat.le_succ _) f).bind fun v w u hv => binary_agrees hop' hk h₀ hv)
      fun v w u hv => ?_)
    obtain ⟨m', hm, s'⟩ := s.assign hx hv (.inl rfl) hR
    exact ⟨R, m', by simp [map_apply, hm], s', .refl _ _⟩
  | @incDec Γ sp sx op x hop hx =>
    intro m E R s f
    obtain ⟨v₀, w₀, a, t, hE, hR, h₀, _, ho, hr⟩ := s.find hx sx 0
    refine ⟨2, ?_⟩
    simp only [evalCode, runCode]
    rw [Eval.execStmt, exec]
    simp only [ho, pure_bind]
    rw [bind_apply, hr]
    cases h₀ with | @int i _ ht hi =>
    have one : Has p .const (.int 1) (.int 1) .untypedInt := .const (by simp [InRange])
    have key : ∀ {o : BinOp} {sym : String} {j : Int}, BinOp.ofString? sym = some o →
        opKind o .int .const = some .int → Eval.operate o (.int i) (.int 1) = some (.ok (.int j)) →
        ∃ m', (binary p sym (.int i, t) (.int 1, .untypedInt) >>= fun v =>
          Operand.assign p (.place { addr := a } [] t) v) m = some (.ok (), m') ∧
          State p m' Γ (E.set x (.int j)) R := by
      intro o sym j h1 h2 h3
      have := binary_agrees (m := m) h1 h2 (Has.int ht hi) one
      rw [h3] at this
      obtain ⟨w, u, hv, h⟩ := this
      obtain ⟨m', hm, s'⟩ := s.assign hx hv (.inl rfl) hR
      exact ⟨m', by rw [bind_apply, h]; exact hm, s'⟩
    rcases hop with rfl | rfl
    · obtain ⟨m', hm, s'⟩ := key (o := .add) (sym := "+") rfl rfl rfl
      simp only [Eval.incDecOp?, hE, Eval.binary, Option.bind_eq_bind, Option.bind_some]
      refine ⟨R, m', ?_, s', .refl _ _⟩
      change (binary p "+" _ _ >>= fun v => Operand.assign p _ v >>= fun _ => pure _) m = _
      rw [← bind_assoc, bind_apply, hm]
      rfl
    · obtain ⟨m', hm, s'⟩ := key (o := .sub) (sym := "-") rfl rfl rfl
      simp only [Eval.incDecOp?, hE, Eval.binary, Option.bind_eq_bind, Option.bind_some]
      refine ⟨R, m', ?_, s', .refl _ _⟩
      change (binary p "-" _ _ >>= fun v => Operand.assign p _ v >>= fun _ => pure _) m = _
      rw [← bind_assoc, bind_apply, hm]
      rfl
  | @var Γ sp sg sv x te e t k k' h1 h2 hT ht hb hk =>
    intro m E R s f
    obtain ⟨n, hN⟩ := evalMulti_agrees s.vars.env hb q f
    obtain ⟨y, hy, ha⟩ := hN n (Nat.le_refl _)
    refine ⟨n + 3, ?_⟩
    simp only [evalCode, runCode]
    rw [Eval.execStmt, exec, declareVars]
    simp only [hT, ofOption, map_pure, pure_bind, hy, bind_assoc]
    refine .value ha fun v w u hv => ?_
    obtain ⟨R', m', hd, s', he⟩ := s.declare h1 h2 (hv.assignable hk ht).2 ht
    refine ⟨R', m', ?_, s', he⟩
    simp [(hv.assignable hk ht).1, bind_apply, hd, declareVars]
  | @varZero Γ sp sg sv x te t k h1 h2 hT ht hz =>
    intro m E R s f
    obtain ⟨w, hz', hv⟩ := zero_has ht
    obtain ⟨R', m', hd, s', he⟩ := s.declare h1 h2 hv ht
    refine ⟨3, ?_⟩
    simp only [evalCode, runCode]
    rw [Eval.execStmt, exec, declareVars]
    simp only [hz]
    refine ⟨R', m', ?_, s', he⟩
    have ha : assignable p t (w, t) = some w := (hv.assignable (.inl rfl) ht).1
    simp [hT, hz', ha, ofOption, bind_apply, hd, declareVars]
  | @ite Γ Γ₁ Γ₂ Γ₃ sp i els c body hs hi hc hb he ihi ihb ihe =>
    intro m E R s f
    have s₀ : State p m ([] :: Γ) E ([] :: R) := ⟨s.vars, by simp [s.names]⟩
    have hx : Eval.execStmt q f E (.ifStmt sp i c body els) = match evalCode q f E (.opt i) with
        | some (.normal E₁) => leave E (Eval.execStmt q f E₁ (.ifStmt sp none c body els))
        | x => leave E x := by
      cases i with
      | none => exact (eval_if_leave ..).symm
      | some i => exact eval_if_init ..
    have rest : ∀ {m₁ : Store} {E₁ : Eval.Env} {R₁ : Env}, State p m₁ Γ₁ E₁ R₁ → ∃ n,
        Closed p Γ₁ R₁ (Eval.execStmt q f E₁ (.ifStmt sp none c body els))
          (branch p n R₁ c body els m₁) := by
      intro m₁ E₁ R₁ s₁
      rw [eval_if]
      obtain ⟨n₂, hN⟩ := eval_agrees (q := q) s₁.vars.env hc
      have hN := fun n hn => hN n hn f
      rcases hv : Eval.eval q f E₁ c with _ | v | v <;> rw [hv] at hN
      · exact (hN n₂ (Nat.le_refl _)).elim
      · obtain ⟨e, h⟩ := hN n₂ (Nat.le_refl _)
        exact ⟨n₂, e, m₁, by simp [branch, bind_apply, h]⟩
      · obtain ⟨_, _, hh, _⟩ := hN n₂ (Nat.le_refl _)
        cases hh with | @bool b =>
        have : ∃ n₃ Γ', Ends p Γ₁ Γ' R₁
            (evalCode q f E₁ (if b then .stmt body else .opt els))
            (runCode p n₃ R₁ (if b then .stmt body else .opt els) m₁) := by
          cases b
          · obtain ⟨n₃, h⟩ := ihe s₁ f
            exact ⟨n₃, _, h⟩
          · obtain ⟨n₃, h⟩ := ihb s₁ f
            exact ⟨n₃, _, h⟩
        obtain ⟨n₃, Γ', h₃⟩ := this
        obtain ⟨_, _, hh, h⟩ := hN (max n₂ n₃) (Nat.le_max_left _ _)
        cases hh
        refine ⟨max n₂ n₃, ?_⟩
        have := (h₃.le (runCode_le (Nat.le_max_right n₂ n₃) R₁ _)).leave (.refl _ _) ⟨m₁, s₁⟩
        simp only [Eval.withValue_ok, branch]
        rw [bind_apply, h]
        cases b <;> exact this
    obtain ⟨n, h⟩ := init_agrees s hs hi (ihi s₀ f)
      (X := fun E => Eval.execStmt q f E (.ifStmt sp none c body els))
      (Y := fun n R => branch p n R c body els) (fun le R => branch_le le R c body els) rest
    refine ⟨n + 2, ?_⟩
    change Ends p Γ Γ R (Eval.execStmt q f E (.ifStmt sp i c body els))
      (exec p (n + 2) R (.ifStmt sp i c body els) m)
    rw [hx, exec_if, ← bind_assoc]
    exact h.ends
  | @switch Γ Γ₁ sp bsp i tag k cs hs hi ht _ ihi ihc =>
    intro m E R s f
    have s₀ : State p m ([] :: Γ) E ([] :: R) := ⟨s.vars, by simp [s.names]⟩
    have rest : ∀ {m₁ : Store} {E₁ : Eval.Env} {R₁ : Env}, State p m₁ Γ₁ E₁ R₁ → ∃ n,
        Closed p Γ₁ R₁ (Eval.execStmt q f E₁ (.switchStmt sp none tag bsp cs))
          (choose p n R₁ tag cs m₁) := by
      intro m₁ E₁ R₁ s₁
      rw [eval_switch]
      obtain ⟨n₁, h₁⟩ := tag_agrees hw s₁.vars.env ht q f
      rcases hv : evalTag q f E₁ tag with _ | v | v <;> rw [hv] at h₁
      · exact h₁.elim
      · obtain ⟨e, h₁⟩ := h₁
        exact ⟨n₁, e, m₁, by simp [choose, bind_apply, h₁]⟩
      · obtain ⟨w, t, hv, hu, h₁⟩ := h₁
        obtain ⟨n₂, h₂⟩ := ihc v w t hv hu s₁ f
        refine ⟨max n₁ n₂, ?_⟩
        have h₁' := tagValue_le (Nat.le_max_left n₁ n₂) R₁ tag m₁ _ h₁
        have h₂' := (h₂.le (runCode_le (Nat.le_max_right n₁ n₂) R₁ _)).leave (.refl _ _) ⟨m₁, s₁⟩
        simp only [evalCode, runCode, leave_leave, map_eq_pure_bind, bind_assoc, pure_bind,
          bind_pure] at h₂'
        simp only [Eval.withValue_ok]
        unfold choose
        rw [bind_apply, h₁']
        exact h₂'.catch
    obtain ⟨n, h⟩ := init_agrees s hs hi (ihi s₀ f)
      (X := fun E => Eval.execStmt q f E (.switchStmt sp none tag bsp cs))
      (Y := fun n R => choose p n R tag cs) (fun le R => choose_le le tag cs R) rest
    refine ⟨n + 2, ?_⟩
    change Ends p Γ Γ R (Eval.execStmt q f E (.switchStmt sp i tag bsp cs))
      (exec p (n + 2) R (.switchStmt sp i tag bsp cs) m)
    rw [eval_switch_init, exec_switch]
    exact h.ends
  | noClause =>
    intro m E R s f
    refine ⟨1, ?_⟩
    simp only [evalCode, runCode]
    rw [Eval.execClauses]
    exact ⟨R, m, by simp [execClauses], by simpa [leave] using s, .refl _ _⟩
  | @runDefault Γ Γ₁ v w body _ ih =>
    intro m E R s f
    obtain ⟨n, h⟩ := ih (R := [] :: R) ⟨s.vars, by simp [s.names]⟩ f
    refine ⟨n + 1, ?_⟩
    simp only [evalCode, runCode] at h ⊢
    rw [Eval.execClauses, execClauses]
    have := (h.leave (Γ := Γ) (R := R) ⟨[], [], rfl, rfl, rfl⟩ ⟨m, s⟩).ends
    simpa using this
  | @default Γ v w sp body cs dflt _ ih =>
    intro m E R s f
    obtain ⟨n, h⟩ := ih s f
    refine ⟨n + 1, ?_⟩
    simp only [evalCode, runCode] at h ⊢
    rw [Eval.execClauses, execClauses]
    exact h
  | @case Γ Γ₁ v w t k sp es body cs dflt hv he _ _ ihb ihc =>
    intro m E R s f
    obtain ⟨N, hN⟩ := matches_agree s.vars.env hv q f he
    obtain ⟨n₁, h₁⟩ := ihb (R := [] :: R) ⟨s.vars, by simp [s.names]⟩ f
    obtain ⟨n₂, h₂⟩ := ihc s f
    refine ⟨N + n₁ + n₂ + 1, ?_⟩
    have hN := hN (N + n₁ + n₂) (by omega)
    have h₁ := h₁.le (runCode_le (show n₁ ≤ N + n₁ + n₂ by omega) _ _)
    have h₂ := h₂.le (runCode_le (show n₂ ≤ N + n₁ + n₂ by omega) _ _)
    simp only [evalCode, runCode] at h₁ h₂ ⊢
    rw [Eval.execClauses, execClauses]
    rcases hm : Eval.matchAny q f E v es with _ | x | b <;> rw [hm] at hN
    · exact hN.elim
    · obtain ⟨e, hN⟩ := hN
      exact ⟨e, m, by simp [bind_apply, map_apply, hN]⟩
    · simp only at hN
      cases b
      · simpa [bind_apply, map_apply, hN] using h₂
      · have := (h₁.leave (Γ := Γ) (R := R) ⟨[], [], rfl, rfl, rfl⟩ ⟨m, s⟩).ends
        simpa [bind_apply, map_apply, hN] using this

end tolean.Go.Run
