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

/-! ### Balanced groups

At positive depth the probe only reads brackets. It ignores `>` candidates
and their follow-token flags, so a block's contents need no standalone
depth-zero observation contract.
-/

theorem closeObs_above_brackets {tokens : List (TokenKind × Bool)} {base finish : Nat}
    (h : bracketDepth base (tokens.map Prod.fst) = some finish) (offset : Nat)
    (after : List (TokenKind × Bool)) :
    closeObs (offset + base + 1) (tokens ++ after) =
      closeObs (offset + finish + 1) after := by
  induction tokens generalizing base with
  | nil =>
    simp only [List.map_nil, bracketDepth, Option.some.injEq] at h
    simp [h]
  | cons token tokens ih =>
    obtain ⟨k, nl⟩ := token
    simp only [List.map_cons, bracketDepth] at h
    simp only [List.cons_append, closeObs]
    split at h <;> split <;> simp_all
    all_goals first
      | exact ih h
      | (have heq : offset + (base - 1) + 1 = offset + base := by omega
         simpa only [heq] using ih h.2)

theorem BracketBalanced.closeObs {tokens : List (TokenKind × Bool)}
    (h : BracketBalanced (tokens.map Prod.fst)) (depth : Nat)
    (after : List (TokenKind × Bool)) :
    closeObs (depth + 1) (tokens ++ after) = closeObs (depth + 1) after := by
  simpa only [Nat.add_zero] using closeObs_above_brackets (h 0) depth after

/-- Balanced contents may change freely inside a group, including their
newline flags. The opener's flag stays fixed because a preceding `>` can
read it before the probe enters the group. -/
theorem closeObs_enclosed {a b : List (TokenKind × Bool)}
    (ha : BracketBalanced (a.map Prod.fst)) (hb : BracketBalanced (b.map Prod.fst))
    {o c : String} (ho : o = "(" ∨ o = "[" ∨ o = "{")
    (hc : c = ")" ∨ c = "]" ∨ c = "}")
    (nl nlc nlc' : Bool) (before after : List (TokenKind × Bool)) (depth : Nat) :
    closeObs depth (before ++ (.punct o, nl) :: a ++ (.punct c, nlc) :: after) =
      closeObs depth (before ++ (.punct o, nl) :: b ++ (.punct c, nlc') :: after) := by
  have hf : ∀ pre, followObs (pre ++ (.punct o, nl) :: a ++ (.punct c, nlc) :: after) =
      followObs (pre ++ (.punct o, nl) :: b ++ (.punct c, nlc') :: after) := by
    intro pre
    simp only [List.append_assoc, List.cons_append]
    apply followObs_append (x := pre) (by simp)
    rcases ho with rfl | rfl | rfl <;> rfl
  induction before generalizing depth with
  | nil =>
    simp only [List.nil_append]
    rcases ho with rfl | rfl | rfl <;> rcases hc with rfl | rfl | rfl
    all_goals simp only [List.cons_append, closeObs, ha.closeObs, hb.closeObs]
  | cons token before ih =>
    obtain ⟨k, flag⟩ := token
    simp only [List.cons_append, closeObs]
    split <;> simp_all

theorem ObsLE.enclosed {a b : List (TokenKind × Bool)}
    (ha : BracketBalanced (a.map Prod.fst)) (hb : BracketBalanced (b.map Prod.fst))
    {o c : String} (ho : o = "(" ∨ o = "[" ∨ o = "{")
    (hc : c = ")" ∨ c = "]" ∨ c = "}") (nl nlc nlc' : Bool) :
    ObsLE ((.punct o, nl) :: a ++ [(.punct c, nlc)])
      ((.punct o, false) :: b ++ [(.punct c, nlc')]) := by
  have hflag : FlagLE ((.punct o, nl) :: a ++ [(.punct c, nlc)])
      ((.punct o, false) :: a ++ [(.punct c, nlc)]) :=
    .cons ⟨rfl, by simp⟩ (FlagLE.refl _)
  apply (ObsLE.of_flagLE hflag).trans
  intro before after h
  have heq := closeObs_enclosed ha hb ho hc false nlc nlc' before after 0
  simp only [List.append_assoc, List.cons_append, List.nil_append] at h heq ⊢
  rw [← heq]
  exact h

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

/-- `import` ends `l` only after a `.` or a `?.`, as in `a.import`. The
parser's follow-token test reads one token past `import`, so the end lemmas
below need that no `>` comes right before a final `import`. -/
def EndsOK (l : List TokenKind) : Prop :=
  ∀ p, l = p ++ [.keyword "import"] → p.getLast? = some (.punct ".") ∨ p.getLast? = some (.punct "?.")

theorem EndsOK.of_getLast {l : List TokenKind} (h : l.getLast? ≠ some (.keyword "import")) : EndsOK l := by
  intro p hp; rw [hp] at h; simp at h

theorem EndsOK.append (a : List TokenKind) {s : List TokenKind} (h : EndsOK s) (hs : s ≠ []) :
    EndsOK (a ++ s) := by
  intro p hp
  obtain ⟨s', rfl⟩ : ∃ s', s = s' ++ [.keyword "import"] := by
    obtain ⟨s', x, rfl⟩ := List.eq_nil_or_concat s |>.resolve_left hs
    have := congrArg List.getLast? hp
    simp at this; exact ⟨s', by rw [this, List.concat_eq_append]⟩
  have hp' : p = a ++ s' := by
    have := congrArg List.dropLast hp; simpa using this.symm
  subst hp'
  rcases h s' rfl with h | h
  · left; cases s' with
    | nil => simp at h
    | cons _ _ => rw [List.getLast?_append]; simp_all
  · right; cases s' with
    | nil => simp at h
    | cons _ _ => rw [List.getLast?_append]; simp_all

/-- A member name after `.` or `?.`, which may be the keyword `import`. -/
theorem EndsOK.of_word {a : List TokenKind} {d : String} (hd : d = "." ∨ d = "?.") (n : String) :
    EndsOK (a ++ .punct d :: propertyName n) := by
  intro p hp
  have hp' : (a ++ [.punct d]) ++ propertyName n = p ++ [.keyword "import"] := by simpa using hp
  unfold propertyName at hp'
  split at hp' <;> simp only [keywordWord, identWord] at hp'
  · have h1 := congrArg List.dropLast hp'
    rw [List.dropLast_concat, List.dropLast_concat] at h1
    rw [← h1]; rcases hd with rfl | rfl <;> simp
  · have := congrArg List.getLast? hp'; simp at this

theorem joined_getLast_ne {sep : String} {k : TokenKind} (hk : TokenKind.punct sep ≠ k) :
    ∀ (xs : List (List TokenKind)), (∀ x ∈ xs, x.getLast? ≠ some k) → (joined sep xs).getLast? ≠ some k
  | [], _ => by simp [joined]
  | [x], h => by simpa [joined] using h x (by simp)
  | x :: y :: ys, h => by
    have ih := joined_getLast_ne hk (y :: ys) (fun z hz => h z (by simp [hz]))
    simp only [joined, List.getLast?_append, List.getLast?_cons]
    cases hj : (joined sep (y :: ys)).getLast? with
    | none => simpa using hk
    | some j => rw [hj] at ih; simpa using ih

/-- No printed type ends in `import`. -/
theorem TypeExpr.getLast_ne_import : ∀ t : TypeExpr, t.tokens.getLast? ≠ some (.keyword "import")
  | .predicate _ p target => by
    have := TypeExpr.getLast_ne_import target
    simp only [TypeExpr.tokens, TypeExpr.words, List.flatten_cons, identWord] at this ⊢
    simp only [List.cons_append, List.nil_append, List.getLast?_cons]
    cases h : target.words.flatten.getLast? <;> simp_all
  | .keyword _ n => by
    simp only [TypeExpr.tokens, TypeExpr.words]; split <;> simp [keywordWord, identWord] <;> grind
  | .null _ => by simp [TypeExpr.tokens, TypeExpr.words, keywordWord]
  | .literal _ l => by
    cases l <;> simp [TypeExpr.tokens, TypeExpr.words, LitType.words, keywordWord] <;> split <;> simp
  | .ref _ n [] => by simp [TypeExpr.tokens, TypeExpr.words, identWord]
  | .ref _ n (a :: as) => by
    simp [TypeExpr.tokens, TypeExpr.words, punctWord, List.getLast?_cons, List.getLast?_append]
  | .array _ e => by simp [TypeExpr.tokens, TypeExpr.words, punctWord, List.getLast?_cons, List.getLast?_append]
  | .indexed _ r k => by
    simp [TypeExpr.tokens, TypeExpr.words, punctWord, List.getLast?_cons, List.getLast?_append]
  | .paren _ i => by simp [TypeExpr.tokens, TypeExpr.words, punctWord, List.getLast?_cons, List.getLast?_append]
  | .tuple _ ro es => by
    simp [TypeExpr.tokens, TypeExpr.words, punctWord, List.getLast?_cons, List.getLast?_append]
  | .object _ fs => by
    simp [TypeExpr.tokens, TypeExpr.words, punctWord, List.getLast?_cons, List.getLast?_append]
  | .union _ [] => by simp [TypeExpr.tokens, TypeExpr.words, separated, TypeExpr.wordsOf]
  | .union _ [m] => by
    have := TypeExpr.getLast_ne_import m
    simp only [TypeExpr.tokens, TypeExpr.words, List.flatten_cons, punctWord] at this ⊢
    simp only [List.cons_append, List.nil_append, List.getLast?_cons]
    cases h : m.words.flatten.getLast? <;> simp_all
  | .union _ (m :: m' :: ms) => by
    have hw : ∀ l : List TypeExpr, TypeExpr.wordsOf l = l.map TypeExpr.words := by
      intro l; induction l with
      | nil => rfl
      | cons _ _ ih => simp [TypeExpr.wordsOf, ih]
    simp only [TypeExpr.tokens, TypeExpr.words, separated_flatten, hw, List.map_map]
    refine joined_getLast_ne (by simp) _ ?_
    intro x hx
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
    exact TypeExpr.getLast_ne_import u
termination_by t => sizeOf t
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (have := List.sizeOf_lt_of_mem hu; simp at this ⊢; omega)

/-- No `>` comes right before a final `import`. Unlike `EndsOK`, it holds
for every suffix of a list that has it. -/
def NoGtImport (l : List TokenKind) : Prop :=
  ∀ p, l ≠ p ++ [.punct ">", .keyword "import"]

theorem EndsOK.noGtImport {l : List TokenKind} (h : EndsOK l) : NoGtImport l := by
  intro p hp
  rcases h (p ++ [.punct ">"]) (by simpa using hp) with h | h <;> simp at h

theorem NoGtImport.tail {k : TokenKind} {l : List TokenKind} (h : NoGtImport (k :: l)) : NoGtImport l :=
  fun p hp => h (k :: p) (by rw [hp]; rfl)

/-- After a `>` at the end of `bs`, a token sees only its own kind, unless it
is an `import` right after the `>`; so the source token `x` can be swapped
for the printed end `c`. -/
theorem followObs_end {last : TokenKind} {x c : TokenKind × Bool}
    {r : List (TokenKind × Bool)} (hgt : last = .punct ">" → followObs (x :: r) = true) :
    ∀ (bs : List (TokenKind × Bool)),
      ((bs.map Prod.fst).getLast? = some last ∧ NoGtImport (.punct ">" :: bs.map Prod.fst)) ∨ bs = [] →
      last = .punct ">" ∨ bs ≠ [] → followObs (bs ++ x :: r) = false → followObs (bs ++ [c]) = false
  | [], _, hb, h => by
    rcases hb with hb | hb
    · rw [List.nil_append, hgt hb] at h; exact absurd h (by simp)
    · exact absurd rfl hb
  | [(k, nl)], hl, _, h => by
    obtain ⟨hl, hni⟩ := hl.resolve_right (by simp)
    have hk : k = last := by simpa using hl
    subst hk
    have himp : k ≠ .keyword "import" := by
      rintro rfl; exact hni [] rfl
    simp only [List.cons_append, List.nil_append, followObs, List.map_cons, List.head?_cons] at h ⊢
    rw [startsExpression_next himp _ (some x.1)]
    exact h
  | (k, nl) :: c' :: bs, _, _, h => by
    rw [List.cons_append, followObs_cons (b := (c' :: bs) ++ x :: r) (by simp)]
    exact h

/-- The source's scan passes with `x` after a node whose printed tokens end
in `last`, so it passes with the printed end `c` there. -/
theorem closeObs_end {last : TokenKind} {x c : TokenKind × Bool}
    {r : List (TokenKind × Bool)} (hgt : last = .punct ">" → followObs (x :: r) = true)
    (hc : ∀ d, closeObs d [c] = false) :
    ∀ (before : List (TokenKind × Bool)) (d : Nat),
      ((before.map Prod.fst).getLast? = some last ∧ NoGtImport (before.map Prod.fst)) ∨ before = [] →
      closeObs d (before ++ x :: r) = false → closeObs d (before ++ [c]) = false
  | [], d, _, _ => by simpa using hc d
  | (k, nl) :: bs, d, hl, h => by
    obtain ⟨hl, hni⟩ := hl.resolve_right (by simp)
    have hl' : ((bs.map Prod.fst).getLast? = some last ∧ NoGtImport (bs.map Prod.fst)) ∨ bs = [] := by
      cases bs with
      | nil => exact .inr rfl
      | cons b bs => left; exact ⟨by simpa [List.getLast?_cons_cons] using hl, NoGtImport.tail hni⟩
    have hgk : k = .punct ">" → last = .punct ">" ∨ bs ≠ [] := by
      intro hk
      cases bs with
      | nil => left; simp at hl; rcases hl with hl | hl <;> simp_all
      | cons _ _ => exact .inr (by simp)
    have hgb : k = .punct ">" →
        ((bs.map Prod.fst).getLast? = some last ∧ NoGtImport (.punct ">" :: bs.map Prod.fst)) ∨ bs = [] := by
      intro hk
      cases bs with
      | nil => exact .inr rfl
      | cons b bs =>
        left; refine ⟨by simpa [List.getLast?_cons_cons] using hl, ?_⟩
        subst hk; simpa using hni
    have ih := fun d' => closeObs_end hgt hc bs d' hl'
    have hf := fun hk => followObs_end (c := c) hgt bs (hgb hk) (hgk hk)
    simp only [List.cons_append, closeObs] at h ⊢
    split <;> simp_all

/-- `ObsFollows` for the scans whose tokens before `rest` end in `last`, the
last printed token of the node that `rest` follows, and end in `import` only
after a `.` or `?.`; `none` asks it for every scan. -/
def ObsFollowsAt (last : Option TokenKind) (rest after : List (TokenKind × Bool)) : Prop :=
  ∀ before, (last = none ∨ ((before.map Prod.fst).getLast? = last ∧ EndsOK (before.map Prod.fst))) →
    closeObs 0 (before ++ rest) = false → closeObs 0 (before ++ after) = false

theorem ObsFollowsAt.of_none {last : Option TokenKind} {rest after : List (TokenKind × Bool)}
    (h : ObsFollowsAt none rest after) : ObsFollowsAt last rest after :=
  fun before _ => h before (.inl rfl)

/-- Tokens printed before `after` that pass wherever their source passes, with
`rest` after both, keep `ObsFollowsAt`, for any last token before them. -/
theorem ObsFollowsAt.prefix {last : Option TokenKind} {a b rest after : List (TokenKind × Bool)}
    (h : ObsFollowsAt last rest after) (hab : ObsLE (a ++ rest) (b ++ rest))
    (hl : last = none ∨ ((b.map Prod.fst).getLast? = last ∧ EndsOK (b.map Prod.fst)))
    (last' : Option TokenKind) : ObsFollowsAt last' (a ++ rest) (b ++ after) := by
  intro before _ hb
  have h' := hab before [] (by simpa only [List.append_assoc, List.append_nil] using hb)
  simp only [List.append_nil] at h'
  have hl' : last = none ∨ (((before ++ b).map Prod.fst).getLast? = last ∧
      EndsOK ((before ++ b).map Prod.fst)) := by
    rcases hl with hl | ⟨hl, he⟩
    · exact .inl hl
    · cases hb' : b.map Prod.fst with
      | nil => rw [hb'] at hl; exact .inl (by simpa using hl.symm)
      | cons k ks =>
        right; rw [List.map_append, hb', List.getLast?_append]; rw [hb'] at hl he
        exact ⟨by simpa using hl, he.append _ (by simp)⟩
  simpa only [List.append_assoc] using h (before ++ b) hl' (by simpa only [List.append_assoc] using h')

/-- The printed end `c` of a statement or a group, such as `;` or `)`,
after a node whose printed tokens end in `last`, where the source has `x`. -/
theorem ObsFollowsAt.end_ {last : TokenKind} {x c : TokenKind × Bool}
    {r : List (TokenKind × Bool)} (hgt : last = .punct ">" → followObs (x :: r) = true)
    (hc : ∀ d, closeObs d [c] = false) : ObsFollowsAt (some last) (x :: r) [c] := by
  intro before hl hb
  rcases hl with hl | ⟨hl, he⟩
  · exact absurd hl (by simp)
  · exact closeObs_end hgt hc before 0 (.inl ⟨hl, he.noGtImport⟩) hb

theorem followObs_insertEnd {last : TokenKind} {x : TokenKind × Bool}
    {r : List (TokenKind × Bool)} (hgt : last = .punct ">" → followObs (x :: r) = true) :
    ∀ (bs : List (TokenKind × Bool)),
      ((bs.map Prod.fst).getLast? = some last ∧ NoGtImport (.punct ">" :: bs.map Prod.fst)) ∨ bs = [] →
      last = .punct ">" ∨ bs ≠ [] →
      followObs (bs ++ x :: r) = false →
      followObs (bs ++ (.punct ";", false) :: x :: r) = false
  | [], _, hb, h => by
    rcases hb with hb | hb
    · rw [List.nil_append, hgt hb] at h
      exact absurd h (by simp)
    · exact absurd rfl hb
  | [(k, nl)], hl, _, h => by
    obtain ⟨hl, hni⟩ := hl.resolve_right (by simp)
    have hk : k = last := by simpa using hl
    subst hk
    have himp : k ≠ .keyword "import" := by
      rintro rfl
      exact hni [] rfl
    simp only [List.cons_append, List.nil_append, followObs, List.map_cons, List.head?_cons] at h ⊢
    rw [startsExpression_next himp (some (.punct ";")) (some x.1)]
    exact h
  | (k, nl) :: c' :: bs, _, _, h => by
    rw [List.cons_append, followObs_cons (b := (c' :: bs) ++ x :: r) (by simp)]
    exact h

theorem closeObs_insertEnd {last : TokenKind} {x : TokenKind × Bool}
    {r : List (TokenKind × Bool)} (hgt : last = .punct ">" → followObs (x :: r) = true) :
    ∀ (before : List (TokenKind × Bool)) (d : Nat),
      ((before.map Prod.fst).getLast? = some last ∧ NoGtImport (before.map Prod.fst)) ∨ before = [] →
      closeObs d (before ++ x :: r) = false →
      closeObs d (before ++ (.punct ";", false) :: x :: r) = false
  | [], d, _, h => by
    change (if d == 0 then false else closeObs d (x :: r)) = false
    split <;> simp_all
  | (k, nl) :: bs, d, hl, h => by
    obtain ⟨hl, hni⟩ := hl.resolve_right (by simp)
    have hl' : ((bs.map Prod.fst).getLast? = some last ∧ NoGtImport (bs.map Prod.fst)) ∨ bs = [] := by
      cases bs with
      | nil => exact .inr rfl
      | cons b bs => exact .inl ⟨by simpa using hl, hni.tail⟩
    have hgk : k = .punct ">" → last = .punct ">" ∨ bs ≠ [] := by
      intro hk
      cases bs with
      | nil => left; simpa using (show k = last by simpa using hl).symm.trans hk
      | cons _ _ => exact .inr (by simp)
    have hgb : k = .punct ">" →
        ((bs.map Prod.fst).getLast? = some last ∧ NoGtImport (.punct ">" :: bs.map Prod.fst)) ∨ bs = [] := by
      intro hk
      cases bs with
      | nil => exact .inr rfl
      | cons b bs =>
        left
        refine ⟨by simpa [List.getLast?_cons_cons] using hl, ?_⟩
        subst hk
        simpa using hni
    have ih := fun d' => closeObs_insertEnd hgt bs d' hl'
    have hf := fun hk => followObs_insertEnd hgt bs (hgb hk) (hgk hk)
    simp only [List.cons_append, closeObs] at h ⊢
    split <;> simp_all

/-- A printed semicolon preserves observations after a nonempty node.
Only a final `>` needs a follow test; a final property named `import` is safe
because `EndsOK` records the preceding member operator. -/
theorem ObsLE.insertSemiAfter {print : List TokenKind} {x : TokenKind × Bool}
    {r : List (TokenKind × Bool)} (hne : print ≠ []) (he : EndsOK print)
    (hgt : print.getLast? = some (.punct ">") → ∀ tail, followObs (x :: tail) = true) :
    ObsLE (sameLine print ++ x :: r) (sameLine print ++ (.punct ";", false) :: x :: r) := by
  obtain ⟨pre, last, hp⟩ := (List.eq_nil_or_concat print).resolve_left hne
  have hlast : print.getLast? = some last := by rw [hp]; simp
  intro before after h
  have hEnds : EndsOK ((before ++ sameLine print).map Prod.fst) := by
    simpa only [List.map_append, sameLine_fst] using he.append (before.map Prod.fst) hne
  have hb : ((before ++ sameLine print).map Prod.fst).getLast? = some last ∧
      NoGtImport ((before ++ sameLine print).map Prod.fst) := by
    refine ⟨?_, hEnds.noGtImport⟩
    simp only [List.map_append, sameLine_fst]
    simp [List.getLast?_append, hlast]
  have hout := closeObs_insertEnd (last := last) (r := r ++ after)
    (fun hl => hgt (by rw [hlast, hl]) _) (before ++ sameLine print) 0 (.inl hb)
    (by simpa only [List.append_assoc, List.cons_append] using h)
  simpa only [List.append_assoc, List.cons_append] using hout

end tolean.TypeScript.Syntax
