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

end tolean.TypeScript.Syntax
