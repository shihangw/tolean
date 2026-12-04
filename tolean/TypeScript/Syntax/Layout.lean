import tolean.TypeScript.Syntax.Source

/-!
How the tokens of printed lines lie: which tokens touch, and where a line
break comes. The proofs about the parser read tokens that `Laid` describes,
and `lexChars_render` in `Syntax/RoundTripLex.lean` shows that the lexer gives
such tokens for the printed source.
-/
namespace tolean.TypeScript.Syntax

-- The derived `==` on token kinds is equality, so that a proof can read the
-- parser's tests such as `isPunct`.
deriving instance ReflBEq, LawfulBEq for TokenKind

/-- A probe can inspect the token kind, the preceding line break and whether
the next token touches this one without retaining absolute positions.
Identifier text remains intact, so contextual words remain distinct. -/
structure TokenObservation where
  kind : TokenKind
  newlineBefore : Bool
  touchesNext : Bool
deriving BEq, Repr

/-- The first token after a prefix supplies its right boundary. If that
suffix is empty, the caller's boundary still applies. -/
def observationBoundary (ts : List Token) (boundary : Option tolean.Pos) : Option tolean.Pos :=
  match ts with
  | [] => boundary
  | t :: _ => some t.span.start

def Token.observe (t : Token) (next : Option tolean.Pos) : TokenObservation :=
  ⟨t.kind, t.newlineBefore, next.any (· == t.span.stop)⟩

/-- Observe a fragment with its right boundary. Use `none` only when no token
follows it. In particular, observing two fragments separately must not lose
whether the last `>` of the first touches the first `=` of the second. -/
def observations (ts : List Token) (boundary : Option tolean.Pos := none) : List TokenObservation :=
  match ts with
  | [] => []
  | t :: rest => t.observe (observationBoundary rest boundary) :: observations rest boundary

theorem observationBoundary_append (a b : List Token) (boundary : Option tolean.Pos) :
    observationBoundary (a ++ b) boundary =
      observationBoundary a (observationBoundary b boundary) := by
  cases a <;> rfl

theorem observations_append (a b : List Token) (boundary : Option tolean.Pos) :
    observations (a ++ b) boundary =
      observations a (observationBoundary b boundary) ++ observations b boundary := by
  induction a with
  | nil => rfl
  | cons t a ih =>
    simp only [List.cons_append, observations, observationBoundary_append, ih]

theorem observations_kinds (ts : List Token) (boundary : Option tolean.Pos := none) :
    (observations ts boundary).map (·.kind) = ts.map (·.kind) := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    rw [show t :: ts = [t] ++ ts from rfl, observations_append, List.map_append, ih]
    rfl

/-- Replacing a prefix cannot change the probe, even when tokens precede or
follow that prefix. Unlike an equality at one initial state, this relation
can be used inside a larger expression. -/
def ProbePrefixEquiv {α β : Type} (probe : List α → β) (a b : List α) : Prop :=
  ∀ before after, probe (before ++ a ++ after) = probe (before ++ b ++ after)

/-- Every prefix that the source permits is also permitted before the
printed suffix. A false probe result means that the scan permits it. -/
def ProbeFollows {α : Type} (probe : List α → Bool) (source printed : List α) : Prop :=
  ∀ before, probe (before ++ source) = false → probe (before ++ printed) = false

theorem ProbePrefixEquiv.of_eq {α β : Type} {probe : List α → β} {a b : List α}
    (h : a = b) : ProbePrefixEquiv probe a b := by
  subst b
  intro before after
  rfl

theorem ProbePrefixEquiv.append {α β : Type} {probe : List α → β} {a b c d : List α}
    (hab : ProbePrefixEquiv probe a b) (hcd : ProbePrefixEquiv probe c d) :
    ProbePrefixEquiv probe (a ++ c) (b ++ d) := by
  intro before after
  calc
    probe (before ++ (a ++ c) ++ after) = probe (before ++ (b ++ c) ++ after) := by
      simpa only [List.append_assoc] using hab before (c ++ after)
    _ = probe (before ++ (b ++ d) ++ after) := by
      simpa only [List.append_assoc] using hcd (before ++ b) after

theorem ProbeFollows.prefix {α : Type} {probe : List α → Bool} {source printed a b : List α}
    (h : ProbeFollows probe source printed) (hp : ProbePrefixEquiv probe a b) :
    ProbeFollows probe (a ++ source) (b ++ printed) := by
  intro before hbefore
  have hp' := (ProbePrefixEquiv.of_eq (probe := probe) (rfl : before = before)).append hp
  have heq := hp' [] source
  simp only [List.nil_append] at heq
  have hs : probe ((before ++ b) ++ source) = false := by
    rw [← heq]
    simpa only [List.append_assoc] using hbefore
  simpa only [List.append_assoc] using h (before ++ b) hs

/-- No line break comes before `y`, unless `y` is a `(`. Inside a line, the
printer puts a line break only before the `(` of a call of `async`, so that
`tsc` reads a call (`Syntax/Source.lean`). Most proofs read only whether a
line break comes before a token that is not a `(`, so this is all that they
need. Where a proof reads it before a `(`, after `async` or after `return`,
`Touching` states it exactly. -/
abbrev NoBreak (y : Token) : Prop := y.kind ≠ .punct "(" → y.newlineBefore = false

/-- No line break comes right after a `>` in `ts`. The checks after a node
read whether a line break comes before a token only there and at the first
token after the node. The callback printer omits a line break after `>`
inside a printed word list. -/
def GtOK (ts : List Token) : Prop :=
  ∀ l₁ x y l₂, ts = l₁ ++ x :: y :: l₂ → x.kind = .punct ">" → y.newlineBefore = false

theorem GtOK.nil : GtOK [] := fun l₁ _ _ _ h _ => by cases l₁ <;> simp at h

theorem GtOK.of_tail {ts : List Token} (h : ∀ y ∈ ts.tail, y.newlineBefore = false) : GtOK ts := by
  intro l₁ x y l₂ he _
  subst he
  cases l₁ <;> simp_all

theorem GtOK.sub {a b c : List Token} (h : GtOK (a ++ b ++ c)) : GtOK b := by
  intro l₁ x y l₂ he hx
  exact h (a ++ l₁) x y (l₂ ++ c) (by simp [he]) hx

theorem GtOK.left {a b : List Token} (h : GtOK (a ++ b)) : GtOK a :=
  GtOK.sub (a := []) (c := b) (by simpa using h)

theorem GtOK.right {a b : List Token} (h : GtOK (a ++ b)) : GtOK b :=
  GtOK.sub (a := a) (c := []) (by simpa using h)

theorem GtOK.tail {x : Token} {a : List Token} (h : GtOK (x :: a)) : GtOK a :=
  GtOK.right (a := [x]) h

theorem GtOK.cons_cons {x y : Token} {r : List Token} (h : GtOK (x :: y :: r)) (hx : x.kind = .punct ">") :
    y.newlineBefore = false :=
  h [] x y r rfl hx

theorem GtOK.cons_iff {x : Token} {ts : List Token} :
    GtOK (x :: ts) ↔ (∀ y ∈ ts.head?, x.kind = .punct ">" → y.newlineBefore = false) ∧ GtOK ts := by
  constructor
  · intro h
    refine ⟨?_, h.tail⟩
    cases ts with
    | nil => simp
    | cons y ts => simpa using h.cons_cons
  · rintro ⟨hh, ht⟩ l₁ a b l₂ he ha
    cases l₁ with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact hh b rfl ha
    | cons z l₁ =>
      simp only [List.cons_append, List.cons.injEq] at he
      exact ht l₁ a b l₂ he.2 ha

theorem GtOK.append {a b : List Token} (ha : GtOK a) (hb : GtOK b)
    (hj : ∀ x ∈ a.getLast?, x.kind = .punct ">" → ∀ y ∈ b.head?, y.newlineBefore = false) :
    GtOK (a ++ b) := by
  induction a with
  | nil => exact hb
  | cons x a ih =>
    rw [List.cons_append, GtOK.cons_iff]
    obtain ⟨hh, ht⟩ := GtOK.cons_iff.mp ha
    cases a with
    | nil => exact ⟨fun y hy hx => hj x rfl hx y hy, hb⟩
    | cons z a =>
      exact ⟨hh, ih ht (by simpa using hj)⟩

/-- Each token of `ts` after the first starts where the one before it stops. -/
def Chained : List Token → Prop
  | x :: y :: r => y.span.start = x.span.stop ∧ Chained (y :: r)
  | _ => True

/-- How the tokens `a` of the word `w` stand, when the words `ws` and their
tokens `b` follow: the tokens of a word touch with no line break between them,
and the next token starts a new line after a `lineBreak` and after no other word. -/
def Placed : Word → List Word → List Token → List Token → Prop
  | [], _, _, b => ∀ y ∈ b.head?, y.newlineBefore = true
  | _ :: _, ws, a, b => Chained a ∧ (∀ y ∈ a.tail, y.newlineBefore = false) ∧
      ∀ v ∈ ws.head?, v ≠ [] → ∀ y ∈ b.head?, y.newlineBefore = false

/-- `ts` are the tokens of `words`, in order, and the tokens of each word
touch. The lexer gives that for the printed source: a word such as `>=` has no
space in it. A line break comes before the token after a `lineBreak`, and
before no other token after the first. -/
def Touching : List Token → List Word → Prop
  | ts, [] => ts = []
  | ts, w :: ws => ∃ a b, ts = a ++ b ∧ a.map (·.kind) = w ∧ Placed w ws a b ∧ Touching b ws

/-- A callback can omit a line boundary after a closing `>`. Other
statement lines remain separated by a newline. -/
def LineBoundary (line : List Word) (ts : List Token) : Prop :=
  ∀ y ∈ ts.head?, y.newlineBefore = true ∨ line.getLast?.bind List.getLast? = some (.punct ">")

/-- `ts` are the tokens of the word lists `ls`, in order. `Touching`
describes each list internally. `LineBoundary` permits callback printing
to keep a generic function's body on its signature line. Inside each list,
no line break comes right after a `>`. -/
def Laid : List Token → List (List Word) → Prop
  | ts, [] => ts = []
  | ts, l :: ls => ∃ a b, ts = a ++ b ∧ Touching a l ∧ GtOK a ∧ LineBoundary l b ∧ Laid b ls

theorem Touching.kinds : ∀ {ts : List Token} {ws : List Word}, Touching ts ws → ts.map (·.kind) = ws.flatten
  | ts, [], h => by simp [Touching] at h; simp [h]
  | ts, w :: ws, h => by
    obtain ⟨a, b, rfl, ha, _, hb⟩ := h
    simp [ha, hb.kinds]


/-- When no word is a `lineBreak`, no line break comes before any token
after the first. -/
theorem Touching.tail_noBreak : ∀ {ts : List Token} {ws : List Word}, Touching ts ws → (∀ w ∈ ws, w ≠ []) →
    ∀ y ∈ ts.tail, y.newlineBefore = false
  | ts, [], h, _ => by simp [Touching] at h; simp [h]
  | _, w :: ws, h, hne => by
    obtain ⟨a, b, rfl, ha, hp, hb⟩ := h
    have ih := Touching.tail_noBreak hb (fun x hx => hne x (by simp [hx]))
    match w, hne w (by simp), hp with
    | k :: w', _, ⟨_, hin, hnext⟩ =>
      intro y hy
      cases a with
      | nil => simp at ha
      | cons x a' =>
        simp only [List.cons_append, List.tail_cons, List.mem_append] at hy
        rcases hy with hy | hy
        · exact hin y (by simpa using hy)
        · cases b with
          | nil => simp at hy
          | cons z b' =>
            simp only [List.mem_cons] at hy
            rcases hy with rfl | hy
            · cases ws with
              | nil => simp [Touching] at hb
              | cons v ws => exact hnext v rfl (hne v (by simp)) y rfl
            · exact ih y (by simpa using hy)

end tolean.TypeScript.Syntax
