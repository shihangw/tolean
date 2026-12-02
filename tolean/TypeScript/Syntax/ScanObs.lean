import tolean.TypeScript.Syntax.Scan

/-!
The parser's guard before a `<` runs `Parse.possibleTypeArgumentClose`,
which `closeObs` mirrors on token kinds and newline flags. Unlike the old
scan, it reads the tokens after each `>`, so the printed tokens need not
give the same answer as the source tokens. They only need to pass wherever
the source passes (`ObsLE`). Printing drops newlines, and a newline after a
`>` can only make the scan find a close, so printed tokens on one line pass
wherever their source passes.
-/

namespace tolean.TypeScript.Syntax

open tolean

/-- `b` passes the scan (gives `false`) in every context where `a` passes. -/
def ObsLE (a b : List (TokenKind × Bool)) : Prop :=
  ∀ before after, closeObs 0 (before ++ a ++ after) = false → closeObs 0 (before ++ b ++ after) = false

theorem ObsLE.refl (a : List (TokenKind × Bool)) : ObsLE a a := fun _ _ h => h

theorem ObsLE.of_eq {a b : List (TokenKind × Bool)} (h : a = b) : ObsLE a b := h ▸ ObsLE.refl a

theorem ObsLE.trans {a b c : List (TokenKind × Bool)} (h₁ : ObsLE a b) (h₂ : ObsLE b c) : ObsLE a c :=
  fun before after h => h₂ before after (h₁ before after h)

theorem ObsLE.append {a b c d : List (TokenKind × Bool)} (h₁ : ObsLE a b) (h₂ : ObsLE c d) :
    ObsLE (a ++ c) (b ++ d) := by
  intro before after h
  have h' := h₁ before (c ++ after) (by simpa only [List.append_assoc] using h)
  simpa only [List.append_assoc] using h₂ (before ++ b) after (by simpa only [List.append_assoc] using h')

theorem ObsLE.cons {a b : List (TokenKind × Bool)} (x : TokenKind × Bool) (h : ObsLE a b) :
    ObsLE (x :: a) (x :: b) :=
  (ObsLE.refl [x]).append h

/-- The source passes before `rest`, so the printed tokens pass before `after`. -/
def ObsFollows (rest after : List (TokenKind × Bool)) : Prop :=
  ProbeFollows (closeObs 0) rest after

theorem ObsFollows.prefix {a b rest after : List (TokenKind × Bool)} (h : ObsFollows rest after)
    (hab : ObsLE a b) : ObsFollows (a ++ rest) (b ++ after) := by
  intro before hb
  have h' := hab before rest (by simpa only [List.append_assoc] using hb)
  simpa only [List.append_assoc] using h (before ++ b) (by simpa only [List.append_assoc] using h')

theorem ObsFollows.of_obsLE {rest after : List (TokenKind × Bool)} (h : ObsLE rest after) :
    ObsFollows rest after := by
  intro before hb
  simpa using h before [] (by simpa using hb)

/-! ### Clearing newline flags -/

/-- `b` has the kinds of `a`, and a newline flag only where `a` has one. -/
inductive FlagLE : List (TokenKind × Bool) → List (TokenKind × Bool) → Prop
  | nil : FlagLE [] []
  | cons {x y : TokenKind × Bool} {a b : List (TokenKind × Bool)} :
      x.1 = y.1 ∧ (y.2 = true → x.2 = true) → FlagLE a b → FlagLE (x :: a) (y :: b)

theorem FlagLE.fst {a b : List (TokenKind × Bool)} (h : FlagLE a b) : a.map Prod.fst = b.map Prod.fst := by
  induction h with
  | nil => rfl
  | cons hxy _ ih => simp [hxy.1, ih]

theorem followObs_flagLE {a b : List (TokenKind × Bool)} (h : FlagLE a b) :
    followObs b = true → followObs a = true := by
  cases h with
  | nil => exact id
  | @cons x y a b hxy hr =>
    obtain ⟨k, nl⟩ := x
    obtain ⟨k', nl'⟩ := y
    obtain ⟨rfl, hnl⟩ := hxy
    simp only at hnl
    have hf := hr.fst
    simp only [followObs, hf]
    split
    all_goals first
      | exact id
      | (intro hb; cases nl' <;> cases nl <;> simp_all)

theorem closeObs_flagLE {a b : List (TokenKind × Bool)} :
    FlagLE a b → ∀ d, closeObs d b = true → closeObs d a = true := by
  intro h
  induction h with
  | nil => intro d; exact id
  | @cons x y a b hxy hr ih =>
    intro d
    obtain ⟨k, nl⟩ := x
    obtain ⟨k', nl'⟩ := y
    obtain ⟨rfl, -⟩ := hxy
    have hf := followObs_flagLE hr
    simp only [closeObs]
    split <;> simp_all <;> grind

theorem FlagLE.refl : ∀ a : List (TokenKind × Bool), FlagLE a a
  | [] => FlagLE.nil
  | _ :: a => FlagLE.cons ⟨rfl, id⟩ (FlagLE.refl a)

theorem FlagLE.append {a b c d : List (TokenKind × Bool)} (h₁ : FlagLE a b) (h₂ : FlagLE c d) :
    FlagLE (a ++ c) (b ++ d) := by
  induction h₁ with
  | nil => exact h₂
  | cons hxy _ ih => exact FlagLE.cons hxy ih

theorem ObsLE.of_flagLE {a b : List (TokenKind × Bool)} (h : FlagLE a b) : ObsLE a b := by
  intro before after ha
  cases hb : closeObs 0 (before ++ b ++ after)
  · rfl
  · rw [closeObs_flagLE (((FlagLE.refl before).append h).append (FlagLE.refl after)) 0 hb] at ha
    exact ha

theorem flagLE_sameLine (a : List (TokenKind × Bool)) : FlagLE a (sameLine (a.map Prod.fst)) := by
  induction a with
  | nil => exact FlagLE.nil
  | cons x a ih => exact FlagLE.cons ⟨rfl, by simp⟩ ih

/-- Source tokens printed on one line pass wherever the source passes. -/
theorem obsLE_sameLine (src : List Token) : ObsLE (src.map Token.seen) (sameLine (src.map (·.kind))) := by
  have h := ObsLE.of_flagLE (flagLE_sameLine (src.map Token.seen))
  simpa using h

/-! ### A `;` printed where the source has none

The printer ends every field of an object type with `;`. The source may
omit it before a `}` or a line break, where TypeScript's follow-token test
already answers `true`, so the inserted `;` cannot make the scan pass less. -/

theorem startsExpression_next {k : TokenKind} (hk : k ≠ .keyword "import") (a b : Option TokenKind) :
    Parse.typeArgumentFollowStartsExpression k a = Parse.typeArgumentFollowStartsExpression k b := by
  unfold Parse.typeArgumentFollowStartsExpression
  split <;> simp_all

/-- After a `>`, a token `x` that already makes the follow-token test answer
`true` may be replaced by any tokens without making it answer `true` less. -/
theorem followObs_replace {x : TokenKind × Bool} (hx : ∀ r, followObs (x :: r) = true)
    (himp : Parse.typeArgumentFollowStartsExpression (.keyword "import") (some x.1) = false)
    (y : TokenKind × Bool) (ys : List (TokenKind × Bool)) :
    ∀ (bs after : List (TokenKind × Bool)), followObs (bs ++ x :: after) = false →
      followObs (bs ++ y :: ys) = false
  | [], after, h => by rw [List.nil_append, hx after] at h; exact absurd h (by simp)
  | [(k, nl)], after, h => by
    by_cases hk : k = .keyword "import"
    · subst hk
      simp_all [followObs, Parse.typeArgumentFollowStartsExpression, Parse.typeArgumentFollowBinary]
    · simp only [List.cons_append, List.nil_append, followObs, List.map_cons, List.head?_cons] at h ⊢
      rw [startsExpression_next hk _ (some x.1)]
      exact h
  | (k, nl) :: c :: bs, after, h => by
    rw [List.cons_append, followObs_cons (b := (c :: bs) ++ x :: after) (by simp)]
    exact h

theorem closeObs_insertSemi {x : TokenKind × Bool} (hx : ∀ r, followObs (x :: r) = true)
    (himp : Parse.typeArgumentFollowStartsExpression (.keyword "import") (some x.1) = false) :
    ∀ (before : List (TokenKind × Bool)) (d : Nat) (after : List (TokenKind × Bool)),
      closeObs d (before ++ x :: after) = false →
      closeObs d (before ++ (.punct ";", false) :: (x.1, false) :: after) = false
  | [], d, after, h => by
    have hle : FlagLE (x :: after) ((x.1, false) :: after) :=
      FlagLE.cons ⟨rfl, by simp⟩ (FlagLE.refl after)
    have hx' : closeObs d ((x.1, false) :: after) = false := by
      cases hc : closeObs d ((x.1, false) :: after)
      · rfl
      · rw [List.nil_append, closeObs_flagLE hle d hc] at h; exact h
    have e : ∀ rest, closeObs d ((.punct ";", false) :: rest) = (if d == 0 then false else closeObs d rest) := by
      intro rest; simp [closeObs]
    rw [List.nil_append, e]
    split <;> simp_all
  | (k, nl) :: bs, d, after, h => by
    have ih := fun d' => closeObs_insertSemi hx himp bs d' after
    have hf := followObs_replace hx himp (.punct ";", false) ((x.1, false) :: after) bs after
    simp only [List.cons_append, closeObs] at h ⊢
    split <;> simp_all

/-- A field printed with `;` passes wherever its source passes without one,
when the next token is on a new line or closes the type. -/
theorem ObsLE.insertSemi {x : TokenKind × Bool} (hx : ∀ r, followObs (x :: r) = true)
    (himp : Parse.typeArgumentFollowStartsExpression (.keyword "import") (some x.1) = false) :
    ObsLE [x] [(.punct ";", false), (x.1, false)] := by
  intro before after h
  simpa using closeObs_insertSemi hx himp before 0 after (by simpa using h)

/-- A `,` between fields, printed as `;`, keeps the scan passing. -/
theorem closeObs_comma (nl : Bool) :
    ∀ (before : List (TokenKind × Bool)) (d : Nat) (after : List (TokenKind × Bool)),
      closeObs d (before ++ (.punct ",", nl) :: after) = false →
      closeObs d (before ++ (.punct ";", false) :: after) = false
  | [], d, after, h => by
    have e : ∀ rest, closeObs d ((.punct ";", false) :: rest) = (if d == 0 then false else closeObs d rest) := by
      intro rest; simp [closeObs]
    rw [List.nil_append, e]
    simp only [List.nil_append, closeObs] at h
    split <;> simp_all
  | (k, nl') :: bs, d, after, h => by
    have ih := fun d' => closeObs_comma nl bs d' after
    have hf := followObs_replace (x := (.punct ",", nl))
      (fun r => by simp [followObs, Parse.typeArgumentFollowBinary, Parse.typeArgumentFollowStartsExpression])
      (by simp [Parse.typeArgumentFollowStartsExpression]) (.punct ";", false) after bs after
    simp only [List.cons_append, closeObs] at h ⊢
    split <;> simp_all

theorem ObsLE.comma (nl : Bool) : ObsLE [(.punct ",", nl)] [(.punct ";", false)] := by
  intro before after h
  simpa using closeObs_comma nl before 0 after (by simpa using h)


/-- A field's `;` that the source omits, printed before the token `x` that
the source has instead. -/
theorem closeObs_insertSemiBefore {x : TokenKind × Bool} (hx : ∀ r, followObs (x :: r) = true)
    (himp : Parse.typeArgumentFollowStartsExpression (.keyword "import") (some x.1) = false) :
    ∀ (before : List (TokenKind × Bool)) (d : Nat) (after : List (TokenKind × Bool)),
      closeObs d (before ++ x :: after) = false →
      closeObs d (before ++ (.punct ";", false) :: x :: after) = false
  | [], d, after, h => by
    have e : ∀ rest, closeObs d ((.punct ";", false) :: rest) = (if d == 0 then false else closeObs d rest) := by
      intro rest; simp [closeObs]
    rw [List.nil_append, e]
    split <;> simp_all
  | (k, nl) :: bs, d, after, h => by
    have ih := fun d' => closeObs_insertSemiBefore hx himp bs d' after
    have hf := followObs_replace hx himp (.punct ";", false) (x :: after) bs after
    simp only [List.cons_append, closeObs] at h ⊢
    split <;> simp_all

theorem ObsLE.insertSemiBefore {x : TokenKind × Bool} (hx : ∀ r, followObs (x :: r) = true)
    (himp : Parse.typeArgumentFollowStartsExpression (.keyword "import") (some x.1) = false) :
    ObsLE [x] [(.punct ";", false), x] := by
  intro before after h
  simpa using closeObs_insertSemiBefore hx himp before 0 after (by simpa using h)

/-- A token that the scan passes over and that makes the follow-token test
answer `true`, such as a leading `|`, may be dropped before another token. -/
theorem closeObs_drop {x : TokenKind × Bool} (hx : ∀ r, followObs (x :: r) = true)
    (himp : Parse.typeArgumentFollowStartsExpression (.keyword "import") (some x.1) = false)
    (hskip : ∀ d r, closeObs d (x :: r) = closeObs d r) (y : TokenKind × Bool) :
    ∀ (before : List (TokenKind × Bool)) (d : Nat) (after : List (TokenKind × Bool)),
      closeObs d (before ++ x :: y :: after) = false → closeObs d (before ++ y :: after) = false
  | [], d, after, h => by rw [List.nil_append, hskip] at h; exact h
  | (k, nl) :: bs, d, after, h => by
    have ih := fun d' => closeObs_drop hx himp hskip y bs d' after
    have hf := followObs_replace hx himp y after bs (y :: after)
    simp only [List.cons_append, closeObs] at h ⊢
    split <;> simp_all

theorem ObsLE.drop {x : TokenKind × Bool} (hx : ∀ r, followObs (x :: r) = true)
    (himp : Parse.typeArgumentFollowStartsExpression (.keyword "import") (some x.1) = false)
    (hskip : ∀ d r, closeObs d (x :: r) = closeObs d r) (y : TokenKind × Bool) :
    ObsLE [x, y] [y] := by
  intro before after h
  simpa using closeObs_drop hx himp hskip y before 0 after (by simpa using h)

/-- A leading `|` of a union, which the printer drops. -/
theorem ObsLE.dropBar (nl : Bool) (y : TokenKind × Bool) : ObsLE [(.punct "|", nl), y] [y] :=
  ObsLE.drop (fun r => by simp [followObs, Parse.typeArgumentFollowBinary])
    (by simp [Parse.typeArgumentFollowStartsExpression]) (fun d r => by simp [closeObs]) y

end tolean.TypeScript.Syntax
