import tolean.Go.Proof.RunCall
import tolean.Go.Translate.Pointers

/-! Check the bodies that the pointer pass actually writes. Each successful check
carries a proof. The public Boolean only asks whether that proof exists.

The check accepts one struct of scalar fields and branching bodies with
integer, Boolean and string arguments. It rejects a declaration it cannot
classify. For each body, `code` builds a candidate in the owner form together
with a `BasicCode` derivation. `output` compares that candidate with the body
in `Eval.program (Pointers.lower decls)`. This checks the result, not the
algorithm that inferred ownership. The kernel repeats this check in each
pointer certificate. -/
namespace tolean.Go.Run.PointerPass
open tolean.Go.Syntax

private abbrev Check (P : Prop) := Option (PLift P)

private def test (P : Prop) [Decidable P] : Check P :=
  if h : P then some ⟨h⟩ else none

/-! ### Comparing the two bodies -/

-- Compare only syntax in the checked fragment. In particular, compare the spans
-- that BasicCode shares between the two programs.
mutual

private def sameExpr : (a b : Expr) → Check (a = b)
  | .ident s x, .ident t y => do
    let ⟨h⟩ ← test (s = t ∧ x = y)
    return ⟨by rw [h.1, h.2]⟩
  | .lit s .int x, .lit t .int y => do
    let ⟨h⟩ ← test (s = t ∧ x = y)
    return ⟨by rw [h.1, h.2]⟩
  | .lit s .string x, .lit t .string y => do
    let ⟨h⟩ ← test (s = t ∧ x = y)
    return ⟨by rw [h.1, h.2]⟩
  | .paren s e, .paren t f => do
    let ⟨h⟩ ← test (s = t)
    let ⟨he⟩ ← sameExpr e f
    return ⟨by rw [h, he]⟩
  | .unary s x e, .unary t y f => do
    let ⟨h⟩ ← test (s = t ∧ x = y)
    let ⟨he⟩ ← sameExpr e f
    return ⟨by rw [h.1, h.2, he]⟩
  | .index s e i, .index t f j => do
    let ⟨h⟩ ← test (s = t)
    let ⟨he⟩ ← sameExpr e f
    let ⟨hi⟩ ← sameExpr i j
    return ⟨by rw [h, he, hi]⟩
  | .selector s e x, .selector t f y => do
    let ⟨h⟩ ← test (s = t ∧ x = y)
    let ⟨he⟩ ← sameExpr e f
    return ⟨by rw [h.1, h.2, he]⟩
  | .binary s x a b, .binary t y c d => do
    let ⟨h⟩ ← test (s = t ∧ x = y)
    let ⟨ha⟩ ← sameExpr a c
    let ⟨hb⟩ ← sameExpr b d
    return ⟨by rw [h.1, h.2, ha, hb]⟩
  | .call s e es false, .call t f fs false => do
    let ⟨h⟩ ← test (s = t)
    let ⟨he⟩ ← sameExpr e f
    let ⟨ha⟩ ← sameExprs es fs
    return ⟨by rw [h, he, ha]⟩
  | .sliceType s e, .sliceType t f => do
    let ⟨h⟩ ← test (s = t)
    let ⟨he⟩ ← sameExpr e f
    return ⟨by rw [h, he]⟩
  | .composite s (some e) es, .composite t (some f) fs => do
    let ⟨ha⟩ ← sameExprs es fs
    let ⟨h⟩ ← test (s = t)
    let ⟨he⟩ ← sameExpr e f
    return ⟨by rw [h, he, ha]⟩
  | _, _ => none

private def sameExprs : (as bs : List Expr) → Check (as = bs)
  | [], [] => some ⟨rfl⟩
  | a :: as, b :: bs => do
    let ⟨ha⟩ ← sameExpr a b
    let ⟨hs⟩ ← sameExprs as bs
    return ⟨by rw [ha, hs]⟩
  | _, _ => none

end

mutual

private def sameStmt : (a b : Stmt) → Check (a = b)
  | .block s as, .block t bs => do
    let ⟨h⟩ ← test (s = t)
    let ⟨hs⟩ ← sameStmts as bs
    return ⟨by rw [h, hs]⟩
  | .ifStmt s i c body els, .ifStmt t j c' body' els' => do
    let ⟨h⟩ ← test (s = t)
    let ⟨hi⟩ ← sameOptional i j
    let ⟨hc⟩ ← sameExpr c c'
    let ⟨hb⟩ ← sameStmt body body'
    let ⟨he⟩ ← sameOptional els els'
    return ⟨by rw [h, hi, hc, hb, he]⟩
  | .forStmt s i (some c) p b, .forStmt t j (some d) q a => do
    let ⟨h⟩ ← test (s = t)
    let ⟨hi⟩ ← sameOptional i j
    let ⟨hc⟩ ← sameExpr c d
    let ⟨hp⟩ ← sameOptional p q
    let ⟨hb⟩ ← sameStmt b a
    return ⟨by rw [h, hi, hc, hp, hb]⟩
  | .brk s, .brk t | .cont s, .cont t => do
    let ⟨h⟩ ← test (s = t)
    return ⟨by rw [h]⟩
  | .assign s op l r, .assign t op' l' r' => do
    let ⟨h⟩ ← test (s = t ∧ op = op')
    let ⟨hl⟩ ← sameExprs l l'
    let ⟨hr⟩ ← sameExprs r r'
    return ⟨by rw [h.1, h.2, hl, hr]⟩
  | .incDec s op x, .incDec t op' y => do
    let ⟨h⟩ ← test (s = t ∧ op = op')
    let ⟨he⟩ ← sameExpr x y
    return ⟨by rw [h.1, h.2, he]⟩
  | .ret s es, .ret t fs => do
    let ⟨h⟩ ← test (s = t)
    let ⟨he⟩ ← sameExprs es fs
    return ⟨by rw [h, he]⟩
  | _, _ => none

private def sameStmts : (as bs : List Stmt) → Check (as = bs)
  | [], [] => some ⟨rfl⟩
  | a :: as, b :: bs => do
    let ⟨ha⟩ ← sameStmt a b
    let ⟨hs⟩ ← sameStmts as bs
    return ⟨by rw [ha, hs]⟩
  | _, _ => none

private def sameOptional : (a b : Option Stmt) → Check (a = b)
  | none, none => some ⟨rfl⟩
  | some a, some b => do
    let ⟨h⟩ ← sameStmt a b
    return ⟨by rw [h]⟩
  | _, _ => none

end

/-! ### Signatures and expressions -/

/-- One struct with scalar fields. A lender either returns one scalar or
only the updated receiver. A reader may also have no result. -/
structure Shape where
  name : String
  fs : List (String × Kind)
  updates : List String := []
  changes : List String := []
  reads : List String := []
  observes : List String := []
  makes : List String := []
  roots : List String := []
  inputs : List (String × List Kind) := []
  bools : List String := []
  outputs : List (String × Kind) := []
  castInt : Bool := false
  sliceLen : Bool := false

/-- The ordinary result of a function or method with one scalar result. -/
def Shape.result (d : Shape) (g : String) : Kind := (d.outputs.lookup g).getD .int

/-- The receiver is separate from the ordinary arguments. -/
def Shape.params (d : Shape) (g : String) : List Kind := (d.inputs.lookup g).getD []

def Shape.sigs (d : Shape) : Sigs := {
  structs := fun t => if t = d.name then some d.fs else none
  len := d.sliceLen
  elems := fun e => match e with
    | .ident _ "int" => if d.castInt then some .int else none
    | _ => none
  convs := fun x => if x = "int" ∧ d.castInt then some .int else none
  names := fun x => if x ∈ d.bools then some .bool else none
  funcs := fun g => if g ∈ d.roots then some (d.params g, [d.result g]) else none
  makers := fun g => if g ∈ d.makes then some (d.params g, d.name, d.fs) else none
  lenders := fun t g => if t ≠ d.name then none else
    if g ∈ d.updates then some (d.fs, d.params g, []) else
    if g ∈ d.changes then some (d.fs, d.params g, [d.result g]) else none
  readers := fun t g => if t ≠ d.name then none else
    if g ∈ d.reads then some (d.fs, d.params g, [d.result g]) else
    if g ∈ d.observes then some (d.fs, d.params g, []) else none }

private def sameScalar : (a b : Kind) → Check (a = b)
  | .int, .int | .bool, .bool | .str, .str => some ⟨rfl⟩
  | _, _ => none

private def sameFields : (xs ys : List (String × Kind)) → Check (xs = ys)
  | [], [] => some ⟨rfl⟩
  | (x, k) :: xs, (y, l) :: ys => do
    let ⟨h⟩ ← test (x = y)
    let ⟨hk⟩ ← sameScalar k l
    let ⟨ht⟩ ← sameFields xs ys
    return ⟨by rw [h, hk, ht]⟩
  | _, _ => none

private def point (d : Shape) (k : Option Kind) :
    Option {a : Access // k = some (.point d.name d.fs a)} :=
  match k with
  | some (.point t fs a) => do
    let ⟨ht⟩ ← test (t = d.name)
    let ⟨hf⟩ ← sameFields fs d.fs
    return ⟨a, by rw [ht, hf]⟩
  | _ => none

private def field (d : Shape) (x : String) : Option {k : Kind // d.fs.lookup x = some k} :=
  match d.fs.lookup x with
  | some k => some ⟨k, rfl⟩
  | _ => none

private def intField (d : Shape) (x : String) : Check (d.fs.lookup x = some .int) :=
  match d.fs.lookup x with
  | some .int => some ⟨rfl⟩
  | _ => none

private def writable (a : Access) : Check (a ≠ .read) :=
  match a with
  | .read => none
  | .lent | .made => some ⟨by intro h; cases h⟩

private inductive Mode where
  | plain (result : Kind)
  | observe
  | update (receiver : String)
  | change (receiver : String) (result : Kind)
  | maker

private def Mode.results (d : Shape) : Mode → List Kind
  | .plain k | .change _ k => [k]
  | .update _ | .observe => []
  | .maker => [.point d.name d.fs .made]

private def active (d : Shape) (b : Mode) : Sigs :=
  { d.sigs with start := { fixed := true
                           makes := match b with | .maker => some (d.name, d.fs) | _ => none
                           lends := match b with | .update _ | .change .. => some (d.name, d.fs) | _ => none } }

private theorem callable (d : Shape) (b : Mode) (g : String) : (active d b).Callable g :=
  ⟨.nil, by intro x k h; cases h⟩

private def absent {α : Type} (v : Option α) : Check (v = none) :=
  match v with
  | none => some ⟨rfl⟩
  | some _ => none

private def takes : (target actual : Kind) → Check (Takes target actual)
  | .int, .int | .bool, .bool | .str, .str => some ⟨.inl rfl⟩
  | .int, .const => some ⟨.inr (.inl ⟨rfl, rfl⟩)⟩
  | _, _ => none

private def Args (S : Sigs) (K : String → Option Kind) (es : List Expr) (ks as : List Kind) : Prop :=
  es.length = ks.length ∧ as.length = ks.length ∧
  (∀ i (h : i < es.length) (h' : i < as.length), Basic S K es[i] as[i]) ∧
  ∀ i (h : i < ks.length) (h' : i < as.length), Takes ks[i] as[i]

private theorem Args.cons {S : Sigs} {K : String → Option Kind} {es : List Expr} {ks as : List Kind}
    {e : Expr} {k a : Kind} (tail : Args S K es ks as) (he : Basic S K e a) (ht : Takes k a) :
    Args S K (e :: es) (k :: ks) (a :: as) := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := tail
  refine ⟨by simp [h₁], by simp [h₂], ?_, ?_⟩
  · rintro (_ | i) h h'
    · exact he
    · exact h₃ i (Nat.lt_of_succ_lt_succ h) (Nat.lt_of_succ_lt_succ h')
  · rintro (_ | i) h h'
    · exact ht
    · exact h₄ i (Nat.lt_of_succ_lt_succ h) (Nat.lt_of_succ_lt_succ h')

private def constant (S : Sigs) (K : String → Option Kind) :
    (e : Expr) → Option {i : Int // Const S K e i}
  | .lit _ .int raw => do
    match h : Eval.intLit? raw with
    | some i =>
      let ⟨hi⟩ ← test (-2 ^ 63 ≤ i ∧ i < (2 : Int) ^ 63)
      return ⟨i, .lit h hi⟩
    | none => none
  | .paren _ e => do
    let ⟨i, hi⟩ ← constant S K e
    return ⟨i, .paren hi⟩
  | .unary _ "-" e => do
    let ⟨i, hi⟩ ← constant S K e
    let ⟨hr⟩ ← test (-2 ^ 63 ≤ -i ∧ -i < (2 : Int) ^ 63)
    return ⟨-i, .neg hi hr⟩
  | _ => none

private def byteValue (S : Sigs) (K : String → Option Kind) (e : Expr) : (k : Kind) → Check (Bytes S K e k)
  | .byte => some ⟨.inl rfl⟩
  | .const => do
    let ⟨i, hi⟩ ← constant S K e
    let ⟨hr⟩ ← test (0 ≤ i ∧ i < 256)
    return ⟨.inr ⟨rfl, i, hi, hr⟩⟩
  | _ => none

private def hasByte : (a b : Kind) → Check (a = .byte ∨ b = .byte)
  | .byte, _ => some ⟨.inl rfl⟩
  | _, .byte => some ⟨.inr rfl⟩
  | _, _ => none

private def binary (S : Sigs) (K : String → Option Kind) (s : Span) (op : String) (l r : Expr)
    (a b : Kind) (hl : Basic S K l a) (hr : Basic S K r b) :
    Option {k : Kind // Basic S K (.binary s op l r) k} := do
  match h : Eval.BinOp.ofString? op with
  | none => none
  | some o =>
    match hk : opKind o a b with
    | some k => return ⟨k, .binary h hk hl hr⟩
    | none =>
      match hc : opKind o .int .int with
      | some .bool =>
        let ⟨hb⟩ ← hasByte a b
        let ⟨ha⟩ ← byteValue S K l a
        let ⟨hb'⟩ ← byteValue S K r b
        return ⟨.bool, .compareByte h hc hl hr ha hb' hb⟩
      | _ => none

mutual

private def expression (d : Shape) (b : Mode) (K : String → Option Kind) :
    (e : Expr) → Option {k : Kind // Basic (active d b) K e k}
  | .ident _ x => do
    match h : K x with
    | some k =>
      let ⟨hc⟩ ← test (k.copies = true)
      return ⟨k, .var h hc⟩
    | none =>
      let ⟨hx⟩ ← test (x ∈ d.bools)
      return ⟨.bool, .name (by simp [active, Shape.sigs, hx]) h⟩
  | .lit _ .int raw => do
    match h : Eval.intLit? raw with
    | some i =>
      let ⟨hi⟩ ← test (-2 ^ 63 ≤ i ∧ i < (2 : Int) ^ 63)
      return ⟨.const, .int h hi⟩
    | none => none
  | .lit _ .string raw =>
    match h : Eval.stringLit? raw with
    | some _ => some ⟨.str, .str h⟩
    | none => none
  | .paren _ e => do
    let ⟨k, he⟩ ← expression d b K e
    return ⟨k, .paren he⟩
  | .unary _ "!" e => do
    let ⟨.bool, he⟩ ← expression d b K e | none
    return ⟨.bool, .not he⟩
  | .unary _ "-" e => do
    let ⟨k, he⟩ ← expression d b K e
    match k with
    | .int => return ⟨.int, .neg he⟩
    | .const =>
      let ⟨i, hi⟩ ← constant (active d b) K e
      let ⟨hr⟩ ← test (-2 ^ 63 ≤ -i ∧ -i < (2 : Int) ^ 63)
      return ⟨.const, .negConst hi hr⟩
    | _ => none
  | .binary _ "&&" l r => do
    let ⟨.bool, hl⟩ ← expression d b K l | none
    let ⟨.bool, hr⟩ ← expression d b K r | none
    return ⟨.bool, .and hl hr⟩
  | .binary _ "||" l r => do
    let ⟨.bool, hl⟩ ← expression d b K l | none
    let ⟨.bool, hr⟩ ← expression d b K r | none
    return ⟨.bool, .or hl hr⟩
  | .binary s op l r => do
    let ⟨kl, hl⟩ ← expression d b K l
    let ⟨kr, hr⟩ ← expression d b K r
    binary (active d b) K s op l r kl kr hl hr
  | .index _ e i => do
    let ⟨k, hi⟩ ← expression d b K i
    let ⟨ht⟩ ← takes .int k
    match e with
    | .ident _ x =>
      match h : K x with
      | some (.owned t) => return ⟨t, .index h (.inr (.inl rfl)) ht hi⟩
      | some (.slice t) => return ⟨t, .index h (.inl rfl) ht hi⟩
      | some .str => return ⟨.byte, .byteAt (.var h rfl) ht hi⟩
      | _ => none
    | e =>
      let ⟨.str, he⟩ ← expression d b K e | none
      return ⟨.byte, .byteAt he ht hi⟩
  | .selector _ (.ident _ x) f => do
    let ⟨_, hp⟩ ← point d (K x)
    let ⟨k, hf⟩ ← field d f
    return ⟨k, .pointField hp hf⟩
  | .call _ (.selector _ (.ident _ x) g) es false => do
    let ⟨a, hp⟩ ← point d (K x)
    let ⟨hg⟩ ← test (g ∈ d.reads)
    let ⟨as, ha⟩ ← arguments d b K es (d.params g)
    return ⟨d.result g, .reader (ks := d.params g) (ks' := as) (T := d.name) (fs := d.fs)
      (by simp [active, Shape.sigs, hg]) (callable ..) (.inl ⟨a, hp⟩)
      ha.1 ha.2.1 ha.2.2.1 ha.2.2.2⟩
  | .call _ (.ident _ "int") [e] false => do
    let ⟨hc⟩ ← test (d.castInt = true)
    let ⟨hk⟩ ← absent (K "int")
    let ⟨k, he⟩ ← expression d b K e
    match k with
    | .byte => return ⟨.int, .convert (by simp [active, Shape.sigs, hc]) hk he (.inr ⟨rfl, rfl⟩)⟩
    | k =>
      let ⟨ht⟩ ← takes .int k
      return ⟨.int, .convert (by simp [active, Shape.sigs, hc]) hk he (.inl ht)⟩
  | .call _ (.ident _ g) es false => do
    if h : g = "len" ∧ d.sliceLen = true then
      let ⟨hn⟩ ← absent (K "len")
      match es with
      | [.ident _ x] =>
        match hx : K x with
        | some (.owned k) => return ⟨.int, by
            rw [h.1]; exact .len h.2 hn hx (.inr ⟨k, .inr (.inl rfl)⟩)⟩
        | some (.slice k) => return ⟨.int, by
            rw [h.1]; exact .len h.2 hn hx (.inr ⟨k, .inl rfl⟩)⟩
        | _ => none
      | _ => none
    else
      let ⟨hg⟩ ← test (g ∈ d.roots)
      let ⟨hk⟩ ← absent (K g)
      let ⟨as, ha⟩ ← arguments d b K es (d.params g)
      return ⟨d.result g, .call (ks := d.params g) (ks' := as) (by simp [active, Shape.sigs, hg])
        (callable ..) hk ha.1 ha.2.1 ha.2.2.1 ha.2.2.2⟩
  | _ => none

private def arguments (d : Shape) (b : Mode) (K : String → Option Kind) :
    (es : List Expr) → (ks : List Kind) → Option {as : List Kind // Args (active d b) K es ks as}
  | [], [] => some ⟨[], rfl, rfl, (by intro i h; cases h), (by intro i h; cases h)⟩
  | e :: es, k :: ks => do
    let ⟨a, he⟩ ← expression d b K e
    let ⟨ht⟩ ← takes k a
    let ⟨as, ha⟩ ← arguments d b K es ks
    return ⟨a :: as, ha.cons he ht⟩
  | _, _ => none

end

private def value (d : Shape) (b : Mode) (K : String → Option Kind) (e : Expr) (target : Kind) :
    Option {k : Kind // Basic (active d b) K e k ∧ Takes target k} := do
  let ⟨k, he⟩ ← expression d b K e
  let ⟨ht⟩ ← takes target k
  return ⟨k, he, ht⟩

private def fresh (d : Shape) (b : Mode) (K : String → Option Kind) :
    (e : Expr) → Option {v : Expr // MakesStruct (active d b) K v e d.name d.fs}
  | .unary _ "&" (.composite s (some (.ident t n)) []) => do
    let ⟨hn⟩ ← test (n = d.name)
    return ⟨.composite s (some (.ident t n)) [], by
      subst n
      exact .lit (.keyed (ks' := []) (by simp [active, Shape.sigs]) .nil .nil rfl rfl
        (by intro i h; cases h) (by intro i h; cases h))⟩
  | .call s (.ident t g) es false => do
    let ⟨hg⟩ ← test (g ∈ d.makes)
    let ⟨hk⟩ ← absent (K g)
    let ⟨as, ha⟩ ← arguments d b K es (d.params g)
    return ⟨.call s (.ident t g) es false, .call (as := d.params g) (as' := as)
      (by simp [active, Shape.sigs, hg]) (callable ..) hk ha.1 ha.2.1 ha.2.2.1 ha.2.2.2⟩
  | _ => none

private def lender (d : Shape) (b : Mode) (Γ : Ctx) (s t u : Span) (x g : String) (es : List Expr) (rs : List Kind)
    (hg : d.sigs.lenders d.name g = some (d.fs, d.params g, rs)) :
    Check (ChangingCall (active d b) (Γ.flatten.lookup ·)
      (.call s (.selector t (.ident u x) g) es false) [x] rs) := do
  let ⟨a, hp⟩ ← point d (Γ.flatten.lookup x)
  let ⟨hw⟩ ← writable a
  let ⟨hx⟩ ← test (x ≠ "_")
  let ⟨as, ha⟩ ← arguments d b (Γ.flatten.lookup ·) es (d.params g)
  return ⟨.lender ⟨s, t, u, g, d.name, es, d.fs, d.params g, as, rfl, hg, callable ..,
    .inl ⟨a, hp, hw⟩, hx, ha⟩⟩

/-! ### The statement relation -/

private abbrev CodeFor (p : Program) (q : Eval.Program) (d : Shape) (b : Mode) :=
  BasicCode p q (active d b) (Mode.results d b)

private def atEnd (p : Program) (q : Eval.Program) (d : Shape) (Γ : Ctx) (s : Span) :
    (b : Mode) → (es : List Expr) → Option {vs : List Expr //
      CodeFor p q d b Γ (.stmt (.ret s vs)) (.stmt (.ret s es)) Γ}
  | .plain result, [e] => do
    let ⟨_, he, ht⟩ ← value d (.plain result) Γ.frozen e result
    return ⟨[e], .ret ⟨rfl, rfl, rfl⟩ rfl he ht⟩
  | .maker, [.ident t x] => do
    let ⟨a, hp⟩ ← point d (Γ.flatten.lookup x)
    match a with
    | .made => return ⟨[.ident t x], .retPoint rfl rfl hp⟩
    | _ => none
  | .maker, [e] => do
    let ⟨v, hv⟩ ← fresh d .maker Γ.frozen e
    return ⟨[v], .retNew rfl rfl hv⟩
  | .update r, [] => do
    let ⟨a, hp⟩ ← point d (Γ.flatten.lookup r)
    match a with
    | .lent => return ⟨[.ident s r], .retLent (ks := []) (es := []) rfl rfl hp rfl
        (by intro i h; cases h) ⟨rfl, by intro i h; cases h⟩⟩
    | _ => none
  | .change r result, [e] => do
    let ⟨k, he, ht⟩ ← value d (.change r result) Γ.frozen e result
    let ⟨a, hp⟩ ← point d (Γ.flatten.lookup r)
    match a with
    | .lent => return ⟨[e, .ident s r], .retLent (ks := [k]) (es := [e]) rfl rfl hp rfl
        (by intro i h _; cases i with | zero => exact he | succ i => simp at h)
        ⟨rfl, by intro i h _; cases i with | zero => exact ht | succ i => simp [Mode.results] at h⟩⟩
    | _ => none
  | _, _ => none

private def distinctFields (d : Shape) : Check ((d.fs.map (·.1)).Nodup) :=
  test ((d.fs.map (·.1)).Nodup)

private def updateField (p : Program) (q : Eval.Program) (d : Shape) (b : Mode) (Γ : Ctx)
    (s t u : Span) (x f op : String) (e : Expr) : Option {out : Stmt //
      CodeFor p q d b Γ (.stmt out) (.stmt (.assign s op [.selector t (.ident u x) f] [e])) Γ} := do
  let ⟨a, hp⟩ ← point d (Γ.flatten.lookup x)
  let ⟨hw⟩ ← writable a
  let ⟨hn⟩ ← distinctFields d
  let ⟨target, hf⟩ ← field d f
  let ⟨k, he, ht⟩ ← value d b (Γ.flatten.lookup ·) e target
  let lhs := Expr.selector t (.ident u x) f
  if h : op = "=" then
    return ⟨.assign s "=" [lhs] [e], by subst op; exact .assignPoint hp hw hn hf he.uses ht⟩
  else
    match h : Eval.AssignKind.ofString? op with
    | some (.compound o) =>
      match hk : opKind o target k with
      | some result =>
        let ⟨heq⟩ ← sameScalar result target
        return ⟨.assign s "=" [lhs] [.binary s (op.dropEnd 1).toString lhs e],
          .compoundPoint h hp hw hn hf he.uses (by rw [hk, heq])⟩
      | _ => none
    | _ => none

/-- A literal creates a fresh array. Check the elements as arguments of
one type, without allowing the slice itself as an argument. -/
private def intLiteral (d : Shape) (b : Mode) (K : String → Option Kind) (s t u : Span)
    (es : List Expr) : Check (Basic (active d b) K
      (.composite s (some (.sliceType t (.ident u "int"))) es) (.slice .int)) := do
  let ⟨hc⟩ ← test (d.castInt = true)
  let ⟨hr⟩ ← test (-2 ^ 63 ≤ (es.length : Int) ∧ (es.length : Int) < 2 ^ 63)
  let ⟨as, h⟩ ← arguments d b K es (List.replicate es.length .int)
  return ⟨by
    refine .slice (ks' := as) (by simp [active, Shape.sigs, hc]) hr (h.2.1.trans h.1.symm) h.2.2.1 ?_
    intro i hi
    have ht := h.2.2.2 i (by rw [← h.2.1]; exact hi) hi
    rw [List.getElem_replicate] at ht
    exact ht⟩

private def one (p : Program) (q : Eval.Program) (d : Shape) (b : Mode) (Γ : Ctx) :
    (s : Stmt) → Option {r : Stmt × Ctx // CodeFor p q d b Γ (.stmt r.1) (.stmt s) r.2}
  | .incDec s op (.selector t (.ident u x) f) => do
    let ⟨ho⟩ ← test (op = "++" ∨ op = "--")
    let ⟨a, hp⟩ ← point d (Γ.flatten.lookup x)
    let ⟨hw⟩ ← writable a
    let ⟨hn⟩ ← distinctFields d
    let ⟨hf⟩ ← intField d f
    let lhs := Expr.selector t (.ident u x) f
    return ⟨(.assign s "=" [lhs] [.binary s (op.dropEnd 1).toString lhs (.lit s .int "1")], Γ),
      .incDecPoint ho rfl hp hw hn hf⟩
  | .assign s op [.selector t (.ident u x) f] [e] => do
    let ⟨out, h⟩ ← updateField p q d b Γ s t u x f op e
    return ⟨(out, Γ), h⟩
  | .assign s ":=" [.ident t x] [.composite u (some (.sliceType v (.ident w "int"))) es] => do
    let ⟨hx⟩ ← test (x ≠ "_" ∧ x ≠ "")
    let ⟨hn⟩ ← absent (Γ.head?.bind (·.lookup x))
    let ⟨he⟩ ← intLiteral d b (Γ.flatten.lookup ·) u v w es
    let e := Expr.composite u (some (.sliceType v (.ident w "int"))) es
    return ⟨(.assign s ":=" [.ident t x] [e], Γ.declare x (.owned .int)),
      .defineNew hx.1 ⟨hx.2, rfl⟩ hn rfl he⟩
  | .assign s "=" [.index t (.ident u x) i] [e] => do
    match h : Γ.flatten.lookup x with
    | some (.owned k) =>
      let ⟨_, hi, hti⟩ ← value d b (Γ.flatten.lookup ·) i .int
      let ⟨_, he, hte⟩ ← value d b (Γ.flatten.lookup ·) e k
      return ⟨(.assign s "=" [.index t (.ident u x) i] [e], Γ), .assignElem h hi hti he.uses hte⟩
    | _ => none
  | .assign s ":=" [.ident t x] [e] => do
    let ⟨hx⟩ ← test (x ≠ "_" ∧ x ≠ "")
    let ⟨hn⟩ ← absent (Γ.head?.bind (·.lookup x))
    match fresh d b (Γ.flatten.lookup ·) e with
    | some ⟨v, hv⟩ =>
      return ⟨(.assign s ":=" [.ident t x] [v], Γ.declare x (.point d.name d.fs .made)),
        .definePoint hx.1 ⟨hx.2, rfl⟩ hn hv⟩
    | none =>
      let ⟨k, he⟩ ← expression d b (Γ.flatten.lookup ·) e
      let ⟨hc⟩ ← test (k.copies = true)
      return ⟨(.assign s ":=" [.ident t x] [e], Γ.declare x k.ofVar),
        .define hx.1 ⟨hx.2, rfl⟩ hn he.uses hc⟩
  | .assign s "=" [.ident t x] [e] => do
    match h : Γ.flatten.lookup x with
    | some k =>
      let ⟨hc⟩ ← test (k.copies = true)
      let ⟨k', he⟩ ← expression d b (Γ.flatten.lookup ·) e
      let ⟨ht⟩ ← takes k k'
      return ⟨(.assign s "=" [.ident t x] [e], Γ), .assign h hc he.uses ht (.inr rfl)⟩
    | _ => none
  | .incDec s op (.ident t x) => do
    let ⟨ho⟩ ← test (op = "++" ∨ op = "--")
    match h : Γ.flatten.lookup x with
    | some .int => return ⟨(.incDec s op (.ident t x), Γ), .incDec ho h (.inr rfl)⟩
    | _ => none
  | .expr s (.call sc (.selector t (.ident u x) g) es false) => do
    let ⟨hg⟩ ← test (g ∈ d.updates)
    let ⟨hc⟩ ← lender d b Γ sc t u x g es [] (by simp [Shape.sigs, hg])
    return ⟨(.assign s "=" [.ident s x] [.call sc (.selector t (.ident u x) g) es false], Γ),
      .exprCall (s := s) hc⟩
  | _ => none

-- BasicCode.ite takes the same initializer in both bodies. Check that the
-- pass did not need to rewrite it, then keep its variables in scope for both arms.
private def initializer (p : Program) (q : Eval.Program) (d : Shape) (b : Mode) (Γ : Ctx) :
    (i : Option Stmt) → Option {Δ : Ctx // simple i ∧ CodeFor p q d b Γ (.opt i) (.opt i) Δ}
  | none => some ⟨Γ, rfl, .none⟩
  | some st => do
    let ⟨hi⟩ ← test (simple (some st) = true)
    let ⟨(o, Δ), ho⟩ ← one p q d b Γ st
    let ⟨he⟩ ← sameStmt o st
    return ⟨Δ, hi, .some (by subst o; exact ho)⟩

private def below (d : Shape) (b : Mode) (Γ : Ctx) (stop : Expr) :
    Check (∃ k, Basic (active d b) (Γ.flatten.lookup ·) stop k ∧ opKind .lt .int k = some .bool) := do
  let ⟨k, h⟩ ← expression d b (Γ.flatten.lookup ·) stop
  match hk : opKind .lt .int k with
  | some .bool => return ⟨⟨k, h, hk⟩⟩
  | _ => none

-- A short declaration gives the counter type int, including for a constant start.
private def counter (p : Program) (q : Eval.Program) (d : Shape) (b : Mode) (Γ : Ctx)
    (s t : Span) (x : String) (start : Expr) :
    Check (CodeFor p q d b ([] :: Γ) (.stmt (.assign s ":=" [.ident t x] [start]))
      (.stmt (.assign s ":=" [.ident t x] [start])) ([(x, .int)] :: Γ)) := do
  let ⟨hx⟩ ← test (x ≠ "_" ∧ x ≠ "")
  let ⟨k, he⟩ ← expression d b (([] :: Γ).flatten.lookup ·) start
  match k with
  | .int | .const => return ⟨.define hx.1 ⟨hx.2, rfl⟩ rfl he.uses rfl⟩
  | _ => none

private def appendBuiltin (p : Program) (q : Eval.Program) : Check (AppendBuiltin p q) := do
  let ⟨hw⟩ ← test (p.impl.width = 64 ∧ p.names.contains "append" = false)
  let ⟨hf⟩ ← absent (p.funcs.lookup "append")
  let ⟨ht⟩ ← absent (p.types.lookup "append")
  let ⟨hg⟩ ← absent (p.globals.lookup "append")
  match hb : Eval.builtin q "append" with
  | some .append => return ⟨⟨hw.1, hb, hf, ht, hw.2, hg⟩⟩
  | _ => none

/-- On a normal exit an unkeyed literal has exactly one element per expression. -/
private theorem literalLength (q : Eval.Program) (f : Nat) (E E' : Eval.Env) (vs : List Eval.Val)
    (s t u v : Span) (x : String) (te : Expr) (es : List Expr) (hk : es.any Eval.isKeyed = false)
    (he : Eval.execStmt q f E (.assign s ":=" [.ident t x] [.composite u (some (.sliceType v te)) es]) =
      some (.normal E')) (hv : E'.lookup x = some (.slice vs)) : vs.length = es.length := by
  rw [Eval.execStmt] at he
  simp only [Eval.AssignKind.ofString?, Eval.eval, hk, Bool.false_eq_true, if_false] at he
  rcases h : Eval.evalList q f E es with _ | _ | ws <;> rw [h] at he <;> cases he
  simp at hv
  exact hv ▸ evalList_count h

private def noState (q : Eval.Program) (x : String) : Check (Proof.Unused.NoState q x) := do
  let ⟨h⟩ ← test (x ∉ q.vars.map (·.1))
  return ⟨by intro f; unfold Eval.stateNames; split <;> simp [h]⟩

mutual

private def branch (p : Program) (q : Eval.Program) (d : Shape) (b : Mode) (inside : Bool) (Γ : Ctx) :
    (s : Stmt) → Option {r : Stmt × Ctx // CodeFor p q d b Γ (.stmt r.1) (.stmt s) r.2}
  | .block s ss => do
    let ⟨(os, _), h⟩ ← code p q d b inside ([] :: Γ) ss
    return ⟨(.block s os, Γ), .block h⟩
  | .ifStmt s i c body els => do
    let ⟨Δ, hi, hinit⟩ ← initializer p q d b ([] :: Γ) i
    let ⟨.bool, hc⟩ ← expression d b (Δ.flatten.lookup ·) c | none
    let ⟨(body', _), hb⟩ ← branch p q d b inside Δ body
    let ⟨(els', _), he⟩ ← optionalBranch p q d b inside Δ els
    return ⟨(.ifStmt s i c body' els', Γ), .ite hi hinit hc.uses hb he⟩
  | .forStmt s (some (.assign si ":=" [.ident ti x] [start]))
      (some (.binary sc "<" (.ident tc y) stop)) (some (.incDec sp "++" (.ident tp z))) (.block sb ss) => do
    let ⟨hn⟩ ← test (x = y ∧ x = z)
    let ⟨hi⟩ ← counter p q d b Γ si ti x start
    let ⟨ht⟩ ← below d b ([(x, .int)] :: Γ) stop
    match ha : Eval.boundReads start, hb : Eval.boundReads stop with
    | some _, some reads =>
      let ⟨hr⟩ ← test (x ∉ reads ∧ Eval.lenBuiltin q reads = true)
      let ⟨(os, _), hc⟩ ← code p q d b true ([] :: [(x, .int)] :: Γ) ss
      let ⟨hs⟩ ← test (Eval.countedBodySafe (x :: reads) (.block sb os) = true)
      let init := Stmt.assign si ":=" [.ident ti x] [start]
      let cond := Expr.binary sc "<" (.ident tc y) stop
      let post := Stmt.incDec sp "++" (.ident tp z)
      return ⟨(.forStmt s (some init) (some cond) (some post) (.block sb os), Γ), by
        obtain ⟨rfl, rfl⟩ := hn
        obtain ⟨k, he, hk⟩ := ht
        exact .count (start := start) (reads := reads)
          (by simp [init, post, Eval.countedHead, ha, hb, hr.1]) hs hr.2 hi he hk
          (.incDec (.inl rfl) (by simp) (.inr rfl)) (.block hc)⟩
    | _, _ => none
  | .forStmt s none (some (.binary sc "<" (.ident sx x) stop)) none (.block sb ss) => do
    let cond := Expr.binary sc "<" (.ident sx x) stop
    let index := Eval.whileIndex x
    let ⟨ht⟩ ← below d b Γ stop
    let ⟨hn⟩ ← noState q index
    match hx : Γ.flatten.lookup x, hb : Eval.boundReads stop with
    | some .int, some reads =>
      let ⟨(os, _), hc⟩ ← code p q d b true ([] :: [] :: Γ) ss
      let ⟨hw⟩ ← test ((Eval.whileForm s none (some cond) none sb os).isSome = true)
      let ⟨hr⟩ ← test (index ∉ reads ∧ Eval.lenBuiltin q reads = true ∧ index ∉ Eval.stmtsIdents os)
      let ⟨hs⟩ ← test (Eval.countedBodySafe (index :: reads)
        (.block sb (.assign s "=" [.ident sx x] [.ident sx index] :: os)) = true)
      return ⟨(.forStmt s none (some cond) none (.block sb os), Γ), by
        obtain ⟨k, he, hk⟩ := ht
        exact .while hw hb hr.1 hs hr.2.1 hn hr.2.2 hx he hk (.block hc)⟩
    | _, _ => none
  | .brk s => if inside then some ⟨(.brk s, Γ), .brk⟩ else none
  | .cont s => if inside then some ⟨(.cont s, Γ), .cont⟩ else none
  | .ret s es => do
    let ⟨vs, h⟩ ← atEnd p q d Γ s b es
    return ⟨(.ret s vs, Γ), h⟩
  | st => one p q d b Γ st

private def optionalBranch (p : Program) (q : Eval.Program) (d : Shape) (b : Mode) (inside : Bool) (Γ : Ctx) :
    (s : Option Stmt) → Option {r : Option Stmt × Ctx // CodeFor p q d b Γ (.opt r.1) (.opt s) r.2}
  | none => some ⟨(none, Γ), .none⟩
  | some st => do
    let ⟨(o, Δ), h⟩ ← branch p q d b inside Γ st
    return ⟨(some o, Δ), .some h⟩

private def code (p : Program) (q : Eval.Program) (d : Shape) (b : Mode) (inside : Bool) :
    (Γ : Ctx) → (ss : List Stmt) → Option {r : List Stmt × Ctx //
      CodeFor p q d b Γ (.list r.1) (.list ss) r.2}
  | Γ, [] => some ⟨([], Γ), .nil⟩
  | Γ, .assign s ":=" [.ident t x] [.composite u (some (.sliceType v (.ident w "int"))) items] ::
      .assign sp "=" [.ident sx y] [.call sc (.ident sf "append") (.ident sy z :: es) false] :: ss => do
    -- A package may instead declare an ordinary function named append.
    if x ≠ y ∨ x ≠ z then
      let ⟨(o, Δ), h⟩ ← one p q d b Γ (.assign s ":=" [.ident t x]
        [.composite u (some (.sliceType v (.ident w "int"))) items])
      let ⟨(os, Ω), ho⟩ ← code p q d b inside Δ (.assign sp "=" [.ident sx y]
        [.call sc (.ident sf "append") (.ident sy z :: es) false] :: ss)
      return ⟨(o :: os, Ω), .cons h ho⟩
    let ⟨hx⟩ ← test (x = y ∧ x = z ∧ x ≠ "_" ∧ x ≠ "")
    let ⟨hb⟩ ← test (items.any Eval.isKeyed = false ∧ items.length + es.length ≤ 2 ^ 63 - 1)
    let ⟨hn⟩ ← absent (Γ.head?.bind (·.lookup x))
    let ⟨he⟩ ← intLiteral d b (Γ.flatten.lookup ·) u v w items
    let Δ := Γ.declare x (.owned .int)
    let ⟨bi⟩ ← appendBuiltin p q
    let ⟨hg⟩ ← absent (Δ.flatten.lookup "append")
    let ⟨ks, ha⟩ ← arguments d b (Δ.flatten.lookup ·) es (List.replicate es.length .int)
    let ⟨(os, Ω), ho⟩ ← code p q d b inside Δ ss
    let lit := Expr.composite u (some (.sliceType v (.ident w "int"))) items
    return ⟨(.assign s ":=" [.ident t x] [lit] :: .assign sp "=" [.ident sx x]
        [.call sc (.ident sf "append") (.ident sy x :: es) false] :: os, Ω), by
      obtain ⟨rfl, rfl, h1, h2⟩ := hx
      refine .boundedAppend (k := .int) (ks := ks) (.defineNew h1 ⟨h2, rfl⟩ hn rfl he)
        ?_ bi (by simp [Ctx.declare_flatten]) hg (ha.2.1.trans ha.1.symm) ha.2.2.1 ?_ ho
      · intro f E E' vs hn hv
        rw [literalLength q f E E' vs s t u v x _ items hb.1 hn hv]
        exact hb.2
      · intro i hi
        have ht := ha.2.2.2 i (by rw [← ha.2.1]; exact hi) hi
        rw [List.getElem_replicate] at ht
        exact ht⟩
  | Γ, .assign s "=" [.selector sl (.ident sx y) f]
      [.call sc (.selector t (.ident u x) g) es false] :: ss => do
    if g ∈ d.reads then
      let ⟨o, ho⟩ ← updateField p q d b Γ s sl sx y f "=" (.call sc (.selector t (.ident u x) g) es false)
      let ⟨(os, Δ), h⟩ ← code p q d b inside Γ ss
      return ⟨(o :: os, Δ), .cons ho h⟩
    let ⟨target, hf⟩ ← field d f
    let ⟨ht⟩ ← takes target (d.result g)
    let ⟨hg⟩ ← test (g ∈ d.changes ∧ g ∉ d.updates)
    let ⟨hc⟩ ← lender d b Γ sc t u x g es [d.result g] (by simp [Shape.sigs, hg.1, hg.2])
    let ⟨a, hp⟩ ← point d (Γ.flatten.lookup y)
    let ⟨hw⟩ ← writable a
    let ⟨hn⟩ ← distinctFields d
    let r := Pointers.resultName 0 s
    let z := Pointers.newName x s
    let ⟨hr⟩ ← test (r ≠ "_" ∧ y ∉ [r,z] ∧ z ≠ "_" ∧ z ≠ r ∧ z ≠ x ∧ r ≠ x)
    have hh : (active d b).Hides [x] [r] [z] := by
      rcases hr with ⟨_, _, hz, hzr, hzx, hrx⟩
      simp [Sigs.Hides, active, Ne.symm hz, hzr, hzx, hrx]
    let ⟨(os, Δ), h⟩ ← code p q d b inside (Γ.hide [r,z]) ss
    let call := Expr.call sc (.selector t (.ident u x) g) es false
    return ⟨(.assign s ":=" [.ident s r, .ident s z] [call] ::
      .assign s "=" [.ident s x] [.ident s z] ::
      .assign s "=" [.selector sl (.ident sx y) f] [.ident s r] :: os, Δ),
      .fieldCall (s := s) (T := d.name) (fs := d.fs) (.inl ⟨a, hp, hw⟩) hn hf ht
        hr.1 rfl hr.2.1 hh hc h⟩
  | Γ, s :: ss => do
    let ⟨(o, Γ'), ho⟩ ← branch p q d b inside Γ s
    let ⟨(os, Δ), h⟩ ← code p q d b inside Γ' ss
    return ⟨(o :: os, Δ), .cons ho h⟩

end

mutual

-- For a function with a result, require a return at the end of every arm.
private def returns : Stmt → Bool
  | .ret .. => true
  | .block _ ss => returnsList ss
  | .ifStmt _ _ _ t (some e) => returns t && returns e
  | _ => false

private def returnsList : List Stmt → Bool
  | [] => false
  | [s] => returns s
  | _ :: ss => returnsList ss

end

/-! ### Functions and methods -/

private def output (q : Eval.Program) (name : String) (args : List String) (ss : List Stmt) :
    Check (∃ sp, q.funcs.lookup name = some (args, .block sp ss)) := do
  match h : q.funcs.lookup name with
  | some (xs, .block sp body) =>
    let ⟨hx⟩ ← test (xs = args)
    let ⟨hb⟩ ← sameStmts body ss
    return ⟨⟨sp, by rw [hx, hb]⟩⟩
  | _ => none

private def pointerType (t : String) : (u : Option Ty) → Check (u = some (.ptr (.named t)))
  | some (.ptr (.named n)) => do
    let ⟨h⟩ ← test (n = t)
    return ⟨by rw [h]⟩
  | _ => none

private def scalarType (p : Program) : (e : Expr) → (k : Kind) →
    Check (∃ t, typeOf p e = some t ∧ Holds p k t)
  | e, .int => do
    match typeOf p e with
    | some (.num n true w) =>
      let ⟨hn⟩ ← test (n = "int" ∧ w = 64)
      return ⟨⟨_, rfl, by rw [hn.1, hn.2]; exact ⟨"int", rfl⟩⟩⟩
    | _ => none
  | e, .bool =>
    match typeOf p e with
    | some .bool => some ⟨⟨_, rfl, rfl⟩⟩
    | _ => none
  | e, .str =>
    match typeOf p e with
    | some .string => some ⟨⟨_, rfl, rfl⟩⟩
    | _ => none
  | _, _ => none

private def scalarResult (p : Program) (k : Kind) : (ps : List Param) →
    Check (ResultVars ps [] ∧ ∃ t, BasicResults p ps [k] [t])
  | [(x, e)] => do
    let ⟨hx⟩ ← test (x = "_")
    let ⟨ht⟩ ← scalarType p e k
    return ⟨by
      obtain ⟨t, h, hk⟩ := ht
      subst x
      exact ⟨.blank .nil, t, .cons h hk .nil⟩⟩
  | _ => none

private def parameters (p : Program) : (ps : List Param) → (ks : List Kind) → Check (BasicParams p ps ks)
  | [], [] => some ⟨.nil⟩
  | (x, e) :: ps, k :: ks => do
    let ⟨ht⟩ ← scalarType p e k
    let ⟨hp⟩ ← parameters p ps ks
    let ⟨hx⟩ ← test (x ≠ "")
    return ⟨by
      obtain ⟨t, h, hk⟩ := ht
      by_cases hb : x = "_"
      · subst x; exact .blank h hk hp
      · exact .cons hb hx h hk hp⟩
  | _, _ => none

private def receiver (p : Program) (d : Shape) (g : String) : (ps : List Param) →
    Option {x : Param // ps = x :: ps.tail ∧ typeOf p x.2 = some (.ptr (.named d.name)) ∧
      x.1 ≠ "_" ∧ x.1 ≠ "" ∧ BasicParams p ps.tail (d.params g)}
  | (x, e) :: ps => do
    let ⟨h⟩ ← pointerType d.name (typeOf p e)
    let ⟨hx⟩ ← test (x ≠ "_" ∧ x ≠ "")
    let ⟨hp⟩ ← parameters p ps (d.params g)
    return ⟨(x, e), rfl, h, hx.1, hx.2, hp⟩
  | _ => none

private def empty {α : Type} : (xs : List α) → Check (xs = [])
  | [] => some ⟨rfl⟩
  | _ => none

private def methodInfo (p : Program) (q : Eval.Program) (d : Shape) (g : String) :
    Option {fn : Func // q.methods.lookup g = some (Eval.methodName d.name g) ∧
      q.writers.contains (Eval.methodName d.name g) = false ∧ Eval.stateNames q (Eval.methodName d.name g) = [] ∧
      p.methods.lookup (d.name, g) = some (true, fn) ∧ fn.variadic = false} := do
  let name := Eval.methodName d.name g
  let ⟨h⟩ ← test (q.methods.lookup g = some name ∧ q.writers.contains name = false ∧ Eval.stateNames q name = [])
  match p.methods.lookup (d.name, g) with
  | some (true, fn) =>
    let ⟨hv⟩ ← test (fn.variadic = false)
    return ⟨fn, h.1, h.2.1, h.2.2, rfl, hv⟩
  | _ => none

private def finalReturn : (ss : List Stmt) → Check (∃ pre s, ss = pre ++ [.ret s []])
  | [.ret s []] => some ⟨⟨[], s, rfl⟩⟩
  | s :: ss => do
    let ⟨h⟩ ← finalReturn ss
    return ⟨by obtain ⟨pre, sp, rfl⟩ := h; exact ⟨s :: pre, sp, rfl⟩⟩
  | _ => none

private def lent (d : Shape) (Γ : Ctx) (r : String) :
    Check (Γ.flatten.lookup r = some (.point d.name d.fs .lent)) := do
  let ⟨a, ha⟩ ← point d (Γ.flatten.lookup r)
  match a with
  | .lent => return ⟨ha⟩
  | _ => none

private def update (p : Program) (q : Eval.Program) (d : Shape) (g : String) :
    Check (BasicLender p q d.sigs d.name g d.fs (d.params g) []) := do
  let ⟨fn, h₁, h₂, h₃, hm, hv⟩ ← methodInfo p q d g
  let ⟨(r, te), hp, ht, hx, hy, hps⟩ ← receiver p d g fn.params
  let ⟨hr⟩ ← empty fn.results
  let ⟨(os, Δ), hc⟩ ← code p q d (.update r) false
    (paramCtx [[(r, .point d.name d.fs .lent)], []] fn.params.tail (d.params g)) fn.body
  match finalReturn fn.body with
  | some ⟨he⟩ =>
    let ⟨ho⟩ ← output q (Eval.methodName d.name g) (fn.params.map (·.1)) os
    return ⟨by
      obtain ⟨sp, ho⟩ := ho
      exact ⟨h₁, h₂, h₃, fn, r, te, fn.params.tail, os, [], [], [], sp, Δ, hm, hp, ht, hx, hy,
        hr.symm ▸ .nil, by rw [List.append_nil]; exact ho, .inl ⟨.inr he, rfl⟩, hv,
        hr.symm ▸ .nil, hps, fun _ _ => rfl, hc⟩⟩
  | none =>
    let last := [Stmt.ret default [.ident default r]]
    let ⟨ho⟩ ← output q (Eval.methodName d.name g) (fn.params.map (·.1)) (os ++ last)
    let ⟨hl⟩ ← lent d Δ r
    return ⟨by
      obtain ⟨sp, ho⟩ := ho
      exact ⟨h₁, h₂, h₃, fn, r, te, fn.params.tail, os, last, [], [], sp, Δ, hm, hp, ht, hx, hy,
        hr.symm ▸ .nil, ho, .inr ⟨rfl, ⟨default, default, rfl⟩, hl⟩, hv,
        hr.symm ▸ .nil, hps, fun _ _ => rfl, hc⟩⟩

private def change (p : Program) (q : Eval.Program) (d : Shape) (g : String) :
    Check (BasicLender p q d.sigs d.name g d.fs (d.params g) [d.result g]) := do
  let ⟨fn, h₁, h₂, h₃, hm, hv⟩ ← methodInfo p q d g
  let ⟨(r, te), hp, ht, hx, hy, hps⟩ ← receiver p d g fn.params
  let ⟨hr, hresult⟩ ← scalarResult p (d.result g) fn.results
  guard (returnsList fn.body)
  let ⟨(os, Δ), hc⟩ ← code p q d (.change r (d.result g)) false
    (paramCtx [[(r, .point d.name d.fs .lent)], []] fn.params.tail (d.params g)) fn.body
  let ⟨ho⟩ ← output q (Eval.methodName d.name g) (fn.params.map (·.1)) os
  return ⟨by
    obtain ⟨sp, ho⟩ := ho
    obtain ⟨_, hi⟩ := hresult
    exact ⟨h₁, h₂, h₃, fn, r, te, fn.params.tail, os, [], [], _, sp, Δ, hm, hp, ht, hx, hy,
      hr, by rw [List.append_nil]; exact ho, .inl ⟨.inl (by simp), rfl⟩, hv,
      hi, hps, fun _ _ => rfl, hc⟩⟩

private def read (p : Program) (q : Eval.Program) (d : Shape) (g : String) :
    Check (BasicReader p q d.sigs d.name g d.fs (d.params g) [d.result g]) := do
  let ⟨fn, h₁, h₂, h₃, hm, hv⟩ ← methodInfo p q d g
  let ⟨(r, te), hp, ht, hx, hy, hps⟩ ← receiver p d g fn.params
  let ⟨hr, hresult⟩ ← scalarResult p (d.result g) fn.results
  guard (returnsList fn.body)
  let ⟨(os, Δ), hc⟩ ← code p q d (.plain (d.result g)) false
    (paramCtx [[(r, .point d.name d.fs .read)], []] fn.params.tail (d.params g)) fn.body
  let ⟨ho⟩ ← output q (Eval.methodName d.name g) (fn.params.map (·.1)) os
  return ⟨by
    obtain ⟨sp, ho⟩ := ho
    obtain ⟨_, hi⟩ := hresult
    exact ⟨h₁, h₂, h₃, fn, r, te, fn.params.tail, os, [], _, sp, Δ, hm, hp, ht, hx, hy,
      hr, ho, hv, hi, hps, fun _ _ => rfl, hc⟩⟩

private def observe (p : Program) (q : Eval.Program) (d : Shape) (g : String) :
    Check (BasicReader p q d.sigs d.name g d.fs (d.params g) []) := do
  let ⟨fn, h₁, h₂, h₃, hm, hv⟩ ← methodInfo p q d g
  let ⟨(r, te), hp, ht, hx, hy, hps⟩ ← receiver p d g fn.params
  let ⟨hr⟩ ← empty fn.results
  let ⟨(os, Δ), hc⟩ ← code p q d .observe false
    (paramCtx [[(r, .point d.name d.fs .read)], []] fn.params.tail (d.params g)) fn.body
  let ⟨ho⟩ ← output q (Eval.methodName d.name g) (fn.params.map (·.1)) os
  return ⟨by
    obtain ⟨sp, ho⟩ := ho
    exact ⟨h₁, h₂, h₃, fn, r, te, fn.params.tail, os, [], [], sp, Δ, hm, hp, ht, hx, hy,
      hr.symm ▸ .nil, ho, hv, hr.symm ▸ .nil, hps, fun _ _ => rfl, hc⟩⟩

private def functionInfo (p : Program) (q : Eval.Program) (g : String) :
    Option {fn : Func // Eval.builtin q g = none ∧ Eval.stateNames q g = [] ∧
      p.globals.lookup g = none ∧ p.funcs.lookup g = some fn ∧ fn.variadic = false} := do
  let ⟨hb⟩ ← absent (Eval.builtin q g)
  let ⟨hs⟩ ← empty (Eval.stateNames q g)
  let ⟨hg⟩ ← absent (p.globals.lookup g)
  match p.funcs.lookup g with
  | some fn =>
    let ⟨hv⟩ ← test (fn.variadic = false)
    guard (returnsList fn.body)
    return ⟨fn, hb, hs, hg, rfl, hv⟩
  | _ => none

private def makerResult (p : Program) (d : Shape) : (ps : List Param) →
    Check (∃ te, ps = [("_", te)] ∧ typeOf p te = some (.ptr (.named d.name)))
  | [(x, te)] => do
    let ⟨hx⟩ ← test (x = "_")
    let ⟨ht⟩ ← pointerType d.name (typeOf p te)
    return ⟨⟨te, by rw [hx], ht⟩⟩
  | _ => none

private def maker (p : Program) (q : Eval.Program) (d : Shape) (g : String) :
    Check (BasicMaker p q d.sigs g (d.params g) d.name d.fs) := do
  let ⟨fn, hb, hs, hg, hf, hv⟩ ← functionInfo p q g
  let ⟨hp⟩ ← parameters p fn.params (d.params g)
  let ⟨hr⟩ ← makerResult p d fn.results
  let ⟨(os, Δ), hc⟩ ← code p q d .maker false (paramCtx [[], []] fn.params (d.params g)) fn.body
  let ⟨ho⟩ ← output q g (fn.params.map (·.1)) os
  return ⟨by
    obtain ⟨sp, ho⟩ := ho
    obtain ⟨te, he, ht⟩ := hr
    exact ⟨hb, hs, hg, fn, te, os, sp, Δ, hf, he, ht, ho, hv, hp,
      fun _ _ => rfl, hc⟩⟩

private theorem identType (p : Program) (x : String) (s : Span) :
    typeOf p (.ident s x) = typeOf p (.ident default x) := rfl

private def root (p : Program) (q : Eval.Program) (d : Shape) (g : String) :
    Check (BasicFunc p q d.sigs g (d.params g) [d.result g]) := do
  let ⟨fn, hb, hs, hg, hf, hv⟩ ← functionInfo p q g
  let ⟨hp⟩ ← parameters p fn.params (d.params g)
  let ⟨ht⟩ ← absent (typeOf p (.ident default g))
  let ⟨hr, hresult⟩ ← scalarResult p (d.result g) fn.results
  let ⟨(os, Δ), hc⟩ ← code p q d (.plain (d.result g)) false (paramCtx [[], []] fn.params (d.params g)) fn.body
  let ⟨ho⟩ ← output q g (fn.params.map (·.1)) os
  return ⟨by
    obtain ⟨sp, ho⟩ := ho
    obtain ⟨_, hi⟩ := hresult
    exact ⟨hb, hs, hg, fun s => (identType p g s).trans ht, fn, hf, os, [], _, sp, Δ, hr, ho, hv,
      hi, by simp, hp, fun _ _ => rfl, hc⟩⟩

/-! ### Checking the whole package -/

private def fieldType (p : Program) : (k : Kind) → (t : Ty) → Check (HoldsScalar p k t)
  | .int, .num n true w => do
    let ⟨h⟩ ← test (n = "int" ∧ w = 64)
    return ⟨by rw [h.1, h.2]; exact ⟨"int", rfl⟩⟩
  | .bool, .bool | .str, .string => some ⟨rfl⟩
  | _, _ => none

private def fieldTypes (p : Program) : (xs : List (String × Kind)) → (ts : List (String × Ty)) →
    Check (FieldTypes p xs ts)
  | [], [] => some ⟨.nil⟩
  | (x, k) :: xs, (y, t) :: ts => do
    let ⟨h⟩ ← test (x = y)
    let ⟨hk⟩ ← fieldType p k t
    let ⟨ht⟩ ← fieldTypes p xs ts
    return ⟨by rw [h]; exact .cons hk ht⟩
  | _, _ => none

private def structInfo (p : Program) (q : Eval.Program) (d : Shape) : Check (StructsAgree p q d.sigs) := do
  let ⟨hn⟩ ← distinctFields d
  match hq : q.structs.lookup d.name with
  | some fs =>
    let ⟨he⟩ ← test (fs.map (·.1) = d.fs.map (·.1) ∧
      fs.map (fun f => Eval.basicZeroOf q f.2) = d.fs.map fun f => some f.2.zeroScalar)
    match ht : typeOf p (.ident default d.name), hu : under p (.named d.name) with
    | some (.named n), some (.strct ts) =>
      let ⟨hx⟩ ← test (n = d.name)
      let ⟨hf⟩ ← fieldTypes p d.fs ts
      return ⟨by
        intro t ks h
        simp [Shape.sigs] at h
        obtain ⟨rfl, rfl⟩ := h
        rw [hx] at ht
        exact ⟨hn, ⟨fs, hq, he⟩, fun s => ⟨_, (identType p d.name s).trans ht, rfl, ts, hu, hf⟩⟩⟩
    | _, _ => none
  | _ => none

private def every {P : String → Prop} (check : (x : String) → Check (P x)) :
    (xs : List String) → Check (∀ x ∈ xs, P x)
  | [] => some ⟨by intro x h; cases h⟩
  | x :: xs => do
    let ⟨h⟩ ← check x
    let ⟨hs⟩ ← every check xs
    return ⟨by
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact h
      · exact hs y hy⟩

private def inputKind : Param → Option Kind
  | (_, .ident _ "int") => some .int
  | (_, .ident _ "bool") => some .bool
  | (_, .ident _ "string") => some .str
  | _ => none

private def withResult (d : Shape) (g : String) (e : Expr) : Option Shape := do
  let k ← inputKind ("_", e)
  return { d with outputs := (g, k) :: d.outputs }

private def withParams (d : Shape) (g : String) (ps : List Field) : Option Shape := do
  let ks ← (ps.flatMap paramsOf).mapM inputKind
  return { d with inputs := (g, ks) :: d.inputs }

/-- Infer a role for every declaration. A method that changes its receiver
has one extra result after lowering. We still check its entire body below. -/
private def classify (q : Eval.Program) (d : Shape) : Decl → Option Shape
  | .gen (.mk _ "type" [.type _ t (.structType ..) false]) =>
    if t = d.name then some d else none
  | .func _ none g ps (some [.mk _ [] (.star ..) _]) _ =>
    withParams { d with makes := g :: d.makes } g ps
  | .func _ none g ps (some [.mk _ [] e _]) _ => do
    withResult (← withParams { d with roots := g :: d.roots } g ps) g e
  | .func _ (some [.mk _ [_] (.star _ (.ident _ t)) _]) g ps results _ => do
    let d ← withParams d g ps
    guard (t = d.name)
    let n ← q.arities.lookup (Eval.methodName t g)
    match results, n with
    | none, 0 => return { d with observes := g :: d.observes }
    | none, 1 => return { d with updates := g :: d.updates }
    | some [.mk _ [] e _], 1 => withResult { d with reads := g :: d.reads } g e
    | some [.mk _ [] e _], 2 => withResult { d with changes := g :: d.changes } g e
    | _, _ => none
  | _ => none

/-- The table covers the whole package, not just the declarations the pass changed. -/
def infer (decls : List Decl) : Option Shape := do
  let q := Eval.program (Pointers.lower decls)
  let [(t, fs)] := q.structs | none
  guard (fs.all fun f => f.1 != "_")
  let bools := ["true", "false"].filter fun x => !(program {} decls).names.contains x && !q.names.contains x
  let castInt := !(program {} decls).names.contains "int" && !q.names.contains "int"
  let sliceLen := !(program {} decls).names.contains "len" && !q.names.contains "len"
  let fields ← fs.mapM fun f => do return (f.1, ← inputKind f)
  let d ← decls.foldlM (classify q) ({ name := t, fs := fields, bools, castInt, sliceLen } : Shape)
  guard (!(d.updates ++ d.changes ++ d.reads ++ d.observes ++ d.makes).isEmpty)
  return d

private theorem startEmpty (p : Program) (hv : p.vars = []) (hi : p.inits = []) :
    start p 0 [] = some (.ok p, []) := by
  cases p
  simp only at hv hi
  subst_vars
  rfl

private def boolName (p : Program) (q : Eval.Program) (d : Shape) (x : String) :
    Check (x ≠ "_" ∧ BasicName p q d.sigs.start x .bool) := do
  let ⟨h⟩ ← test (x ≠ "_" ∧ (x = "true" ∨ x = "false") ∧ p.names.contains x = false ∧ q.names.contains x = false)
  let ⟨hc⟩ ← absent (p.consts.lookup x)
  let ⟨hc'⟩ ← absent (q.consts.lookup x)
  let ⟨hg⟩ ← absent (p.globals.lookup x)
  return ⟨by
    refine ⟨h.1, ?_⟩
    rcases h.2.1 with hx | hx
    · exact .bool (d := true) hx h.2.2.1 h.2.2.2 hc hc' hg
    · exact .bool (d := false) hx h.2.2.1 h.2.2.2 hc hc' hg⟩

private def conversions (p : Program) (q : Eval.Program) (d : Shape) : Check (ConvertsAgree p q d.sigs) := do
  if hc : d.castInt = true then
    let ⟨hg⟩ ← absent (p.globals.lookup "int")
    let ⟨hf⟩ ← absent (p.funcs.lookup "int")
    let ⟨ht⟩ ← scalarType p (.ident default "int") .int
    match hb : Eval.builtin q "int" with
    | some .toInt =>
      return ⟨by
        intro t k h
        simp [Shape.sigs, hc] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨u, hu, hk⟩ := ht
        exact ⟨hg, hf, fun s => ⟨u, (identType p "int" s).trans hu, hk⟩, by simp, _, hb, .inl rfl⟩⟩
    | _ => none
  else return ⟨by intro t k h; simp [Shape.sigs, hc] at h⟩

private def lengths (p : Program) (q : Eval.Program) (d : Shape) : Check (LenAgrees p q d.sigs) := do
  if h : d.sliceLen = true then
    let ⟨hw⟩ ← test (p.impl.width = 64 ∧ p.names.contains "len" = false)
    let ⟨hf⟩ ← absent (p.funcs.lookup "len")
    let ⟨ht⟩ ← absent (p.types.lookup "len")
    let ⟨hg⟩ ← absent (p.globals.lookup "len")
    match hb : Eval.builtin q "len" with
    | some .len => return ⟨fun _ => ⟨hw.1, hb, hf, ht, hw.2, hg, by intro h'; cases h'⟩⟩
    | _ => none
  else return ⟨fun he => absurd he h⟩

private def slices (p : Program) (q : Eval.Program) (d : Shape) : Check (SlicesAgree p q d.sigs) := do
  if hc : d.castInt = true then
    let ⟨hz⟩ ← test (Eval.zeroOf q (.ident default "int") = some (.int 0))
    match ht : typeOf p (.sliceType default (.ident default "int")) with
    | some (.slice t) =>
      let ⟨hk⟩ ← fieldType p .int t
      return ⟨by
        refine ⟨?_, (by intro h; cases h), (by intro h; cases h)⟩
        intro te k h
        simp only [Shape.sigs, hc, if_true] at h
        split at h
        · cases h
          exact ⟨hz, fun _ => ⟨t, ht, hk⟩⟩
        · cases h⟩
    | _ => none
  else return ⟨by
    refine ⟨?_, (by intro h; cases h), (by intro h; cases h)⟩
    intro te k h
    simp only [Shape.sigs, if_neg hc] at h
    split at h <;> cases h⟩

private def Valid (p : Program) (q : Eval.Program) (d : Shape) : Prop :=
  (∀ f, CallsAgree p q d.sigs f) ∧ start p 0 [] = some (.ok p, []) ∧
  ∀ g ∈ d.roots, BasicFunc p q d.sigs g (d.params g) [d.result g]

private def verify (decls : List Decl) (d : Shape) :
    Check (Valid (program {} decls) (Eval.program (Pointers.lower decls)) d) := do
  let p := program {} decls
  let q := Eval.program (Pointers.lower decls)
  let ⟨hv⟩ ← empty p.vars
  let ⟨hi⟩ ← empty p.inits
  let ⟨hcast⟩ ← conversions p q d
  let ⟨hsl⟩ ← slices p q d
  let ⟨hlen⟩ ← lengths p q d
  let ⟨hb⟩ ← every (boolName p q d) d.bools
  let ⟨hs⟩ ← structInfo p q d
  let ⟨hu⟩ ← every (update p q d) d.updates
  let ⟨hc⟩ ← every (change p q d) d.changes
  let ⟨hr⟩ ← every (read p q d) d.reads
  let ⟨ho⟩ ← every (observe p q d) d.observes
  let ⟨hm⟩ ← every (maker p q d) d.makes
  let ⟨hf⟩ ← every (root p q d) d.roots
  return ⟨by
    refine ⟨?_, startEmpty p hv hi, hf⟩
    apply calls_agree rfl
    · intro a h; cases h
    · intro x y r u h; cases h
    · intro r h; cases h
    · intro x k h
      simp [Shape.sigs] at h
      obtain ⟨hx, rfl⟩ := h
      exact hb x hx
    · intro x i h; cases h
    · exact hs
    · exact hlen
    · intro x h; cases h
    · exact hsl
    · exact hcast
    · intro g ks rs h
      simp [Shape.sigs] at h
      obtain ⟨hg, rfl, rfl⟩ := h
      exact hf g hg
    · intro t g ks rs h; cases h
    · intro a h; cases h
    · intro x r h; cases h
    · intro g ks rs h; cases h
    · intro t g fs ks rs h
      simp only [Shape.sigs] at h
      split at h
      · cases h
      next ht =>
        obtain rfl : t = d.name := by simpa using ht
        split at h
        next h' => cases h; exact hu g h'
        split at h
        next h' => cases h; exact hc g h'
        cases h
    · intro t g fs ks rs h
      simp only [Shape.sigs] at h
      split at h
      · cases h
      next ht =>
        obtain rfl : t = d.name := by simpa using ht
        split at h
        next h' => cases h; exact hr g h'
        split at h
        next h' => cases h; exact ho g h'
        cases h
    · intro g ks t fs h
      simp [Shape.sigs] at h
      obtain ⟨hg, rfl, rfl, rfl⟩ := h
      exact hm g hg⟩

/-- Can the kernel check the source against this particular output of the pass? -/
def check (decls : List Decl) : Bool :=
  match infer decls with
  | none => false
  | some d => (verify decls d).isSome

/-- If the check succeeds, every call in the inferred table agrees, for every
amount of fuel available to the value interpreter. -/
theorem lower_agrees {decls : List Decl} (h : check decls = true) :
    ∃ d, infer decls = some d ∧ ∀ f,
      CallsAgree (program {} decls) (Eval.program (Pointers.lower decls)) d.sigs f := by
  unfold check at h
  split at h
  · cases h
  next d hd =>
    obtain ⟨⟨hv⟩, _⟩ := Option.isSome_iff_exists.mp h
    exact ⟨d, hd, hv.1⟩

/-- A checked entry point needs no additional hypotheses about the bodies,
the initial store or the relationship between the programs. -/
theorem run_lower_agrees {decls : List Decl} (h : check decls = true)
    {d : Shape} (hd : infer decls = some d) {g : String} (hg : g ∈ d.roots)
    {vs : List Eval.Val} {ws : List TVal}
    (args : Vals (program {} decls) (fun _ => False) [] (d.params g) vs ws) (f : Nat) :
    ∃ n, match applyFunc (Eval.program (Pointers.lower decls)) f g vs with
      | some (.ok v) => ∃ us m, run (program {} decls) n g ws = some (.ok us, m) ∧
          Returns (program {} decls) (fun _ => False) [d.result g] m v us
      | some (.error v) => ∃ e m, run (program {} decls) n g ws = some (.error e, m) ∧ v = .panic e
      | none => True := by
  simp only [check, hd] at h
  obtain ⟨⟨calls, hs, hf⟩, _⟩ := Option.isSome_iff_exists.mp h
  exact run_agrees calls hs (by simp [Shape.sigs, hg]) (hf g hg) (ss := [])
    ⟨rfl, .nil, by intro x k hk; cases hk⟩ (vs := vs) args f

end tolean.Go.Run.PointerPass
