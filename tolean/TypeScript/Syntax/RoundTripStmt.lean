import tolean.TypeScript.Syntax.RoundTripReturn

/-!
The parser's round trip for statements, on tokens: the parser reads the
tokens that `Syntax/Source.lean` prints for a statement as the same
statement, apart from spans.

The printer writes a statement as lists of words. `Laid ts lines` states that
the tokens `ts` are those lists, and the tokens of each word touch.
`LineBoundary` normally requires a newline between lists, but permits the
callback printer to omit it after a closing `>`. Inside a list, line breaks
come only where the printer puts them: between callback statements and before
the `(` of a call of `async`. `Stmt.wf T fn loop st` is the condition under which
the proofs here show that `parseStatement` reads `st`: the target edition is
`T`, and the statement is in a function if `fn` holds and in a loop if `loop`
holds. An `if` with an `else` needs a branch that does not end with an `if`
without `else`, since that `if` would take the `else`.

`stmts_read` proves the round trip by induction on the parser's fuel. A
statement needs fuel for how deep its statements nest (`Stmt.need`).
-/
namespace tolean.TypeScript.Syntax

open tolean

variable {blk : ParseM Stmt}
variable {depth : Nat}

/-- `parseArrow` reads the arrow functions with a block body, with the blocks that
`parseStatement` gives it at fuel `f`. -/
abbrev BlocksRead (T : Edition) (f depth : Nat) : Prop :=
  ArrowBlocksRead (Parse.inFunctionBody (Parse.parseBlock f)) T depth

/-! ### Lines of tokens -/

/-- The words of each line of a statement. They do not depend on how far in
the statement is. -/
def Stmt.wordLines (st : Stmt) : List (List Word) := (st.lines 0).map Prod.snd

mutual

theorem Stmt.lines_words : ∀ (st : Stmt) (d : Nat), (st.lines d).map Prod.snd = (st.lines 0).map Prod.snd
  | .ifStmt _ test t none, d => by simp [Stmt.lines, Stmt.lines_words t (d + 1), Stmt.lines_words t 1]
  | .ifStmt _ test t (some e), d => by
    simp [Stmt.lines, Stmt.lines_words t (d + 1), Stmt.lines_words t 1, Stmt.lines_words e (d + 1),
      Stmt.lines_words e 1]
  | .forOfStmt _ _ _ _ body, d => by simp [Stmt.lines, Stmt.lines_words body (d + 1), Stmt.lines_words body 1]
  | .forOfPattern _ _ _ _ body, d => by simp [Stmt.lines, Stmt.lines_words body (d + 1), Stmt.lines_words body 1]
  | .forStmt _ _ _ _ body, d => by simp [Stmt.lines, Stmt.lines_words body (d + 1), Stmt.lines_words body 1]
  | .whileStmt _ _ body, d => by simp [Stmt.lines, Stmt.lines_words body (d + 1), Stmt.lines_words body 1]
  | .block _ body, d => by simp [Stmt.lines, Stmt.linesOf_words body (d + 1), Stmt.linesOf_words body 1]
  | .switchStmt _ _ cs, d => by
    simp [Stmt.lines, Stmt.clauseLines_words cs (d + 1), Stmt.clauseLines_words cs 1]
  | .funDecl _ _ _ _ _ body, d => by simp [Stmt.lines, Stmt.lines_words body d]
  | .tryCatch _ b _ h, d => by simp [Stmt.lines, Stmt.lines_words b d, Stmt.lines_words h d]
  | .varDecl .., _ | .destructure .., _ | .objectDestructure .., _ | .exprStmt .., _ | .returnStmt _ none, _ | .returnStmt _ (some _), _
  | .breakStmt _, _ | .continueStmt _, _ | .empty _, _ | .throwStmt .., _ => by simp [Stmt.lines]

theorem Stmt.linesOf_words : ∀ (ss : List Stmt) (d : Nat),
    (Stmt.linesOf d ss).map Prod.snd = (Stmt.linesOf 0 ss).map Prod.snd
  | [], _ => rfl
  | s :: ss, d => by simp [Stmt.linesOf, Stmt.lines_words s d, Stmt.linesOf_words ss d]

theorem Stmt.clauseLines_words : ∀ (cs : List (Option Expr × List Stmt)) (d : Nat),
    (Stmt.clauseLines d cs).map Prod.snd = (Stmt.clauseLines 0 cs).map Prod.snd
  | [], _ => rfl
  | (_, b) :: cs, d => by
    simp [Stmt.clauseLines, Stmt.linesOf_words b (d + 1), Stmt.linesOf_words b 1, Stmt.clauseLines_words cs d]

end

theorem Laid.append : ∀ {ts : List Token} {l₁ l₂ : List (List Word)}, Laid ts (l₁ ++ l₂) →
    ∃ a b, ts = a ++ b ∧ Laid a l₁ ∧ Laid b l₂ ∧ (l₁ ≠ [] → LineBoundary (l₁.getLastD []) b)
  | ts, [], l₂, h => ⟨[], ts, rfl, rfl, h, fun h => absurd rfl h⟩
  | ts, l :: l₁, l₂, h => by
    obtain ⟨a, b, rfl, ha, hn, hb, h'⟩ := h
    obtain ⟨b₁, b₂, rfl, h₁, h₂, h₃⟩ := Laid.append h'
    refine ⟨a ++ b₁, b₂, by simp, ⟨a, b₁, rfl, ha, hn, ?_, h₁⟩, h₂, fun _ => ?_⟩
    · intro y hy
      exact hb y (by cases b₁ <;> simp_all)
    · cases l₁ with
      | nil =>
        simp [Laid] at h₁; subst h₁; simpa using hb
      | cons _ _ => simpa [List.getLastD] using h₃ (by simp)

/-- One line, which a line break or nothing follows. -/
theorem Laid.one {ts : List Token} {l : List Word} (h : Laid ts [l]) :
    Touching ts l ∧ GtOK ts := by
  obtain ⟨a, b, rfl, ha, hn, _, hb⟩ := h
  simp [Laid] at hb; subst hb; simpa using ⟨ha, hn⟩

/-- A line, and the lines after it. -/
theorem Laid.cons {ts : List Token} {l : List Word} {ls : List (List Word)} (h : Laid ts (l :: ls)) :
    ∃ a b, ts = a ++ b ∧ Touching a l ∧ GtOK a ∧
      LineBoundary l b ∧ Laid b ls := h



/-! ### Declarations of variables -/

theorem endStatement_semi {s : ParseState} {x : Token} {r : List Token} (hs : s.rest = x :: r) (hr : r ≠ [])
    (hx : x.kind = .punct ";") :
    Parse.endStatement s = .ok () { s with rest := r, left := s.left - 1, lastStop := x.span.stop } := by
  simp only [Parse.endStatement]
  rw [Parse.bind_eq (Parse.peek_eq hs)]
  simp only [Token.isPunct, hx, beq_self_eq_true, ↓reduceIte]
  exact Parse.discard_eq (Parse.advance_cons hs hr)

/-- The token of `const` or `let`. -/
def VarKind.token : VarKind → TokenKind
  | .const => .keyword "const"
  | .«let» => .ident "let"

theorem VarKind.word_eq (k : VarKind) : k.word = [k.token] := by cases k <;> rfl

/-- A type in a declaration ends before `=` or `;`. -/
theorem followsType_eq_semi {u : Token} {r : List Token} (hu : u.kind = .punct "=" ∨ u.kind = .punct ";") :
    FollowsType (u :: r) := by
  rcases hu with hu | hu <;> exact followsType_punct hu (by simp)

/-- `const x: T = e;` or `let x: T = e;`. -/
theorem varDecl_ss {T : Edition} (hB : ArrowBlocksRead blk T depth) (kind : VarKind) (name : String) (t : TypeExpr) (e : Expr)
    (hd : VarDecl.wf T ⟨kind, name, some t, some e⟩ = true)
    (hdepth : e.blockDepth ≤ depth)
    (s : ParseState) (ts rest : List Token) (hT : s.target = T) (hP : s.blockArrowProbes = []) (hs : s.rest = ts ++ rest)
    (hl : s.left = s.rest.length) (ht : Touching ts (VarDecl.words ⟨kind, name, some t, some e⟩))
    (hn : GtOK ts) :
    ∃ d' s' ts' semi, ts = ts' ++ [semi] ∧ semi.kind = .punct ";" ∧ Parse.parseDeclaration blk s = .ok d' s' ∧
      d'.erase = VarDecl.erase ⟨kind, name, some t, some e⟩ ∧ Leaves s s' (semi :: rest) := by
  simp only [VarDecl.wf, Bool.and_eq_true] at hd
  obtain ⟨⟨hname, hwt⟩, hwe, hae⟩ := hd
  have hname' : name ∉ Parse.refusedNames := by simpa [exprName] using hname
  simp only [VarDecl.words, VarKind.word_eq] at ht
  obtain ⟨kw, ts₁, rfl, hkw, h₁⟩ := Touching.cons_one (by simpa using ht)
  obtain ⟨nm, ts₂, rfl, hnm, h₂⟩ := Touching.cons_one (by simpa [identWord] using h₁)
  obtain ⟨colon, ts₃, rfl, hcolon, h₃, htf⟩ := Touching.cons_one' (by simpa [punctWord] using h₂)
    (by
      intro v hv he
      cases hw : t.words with
      | nil => simp [hw] at hv; simp_all [punctWord]
      | cons w ws =>
        simp at hv
        have hm : v ∈ t.words := by simp [hw, ← hv]
        exact t.no_lineBreak (he ▸ hm))
  obtain ⟨tts, ts₄, rfl, htt, h₄⟩ := Touching.append_split h₃
  obtain ⟨eq, ts₅, rfl, heq, h₅⟩ := Touching.cons_one (by simpa [punctWord] using h₄)
  obtain ⟨ets, ts₆, rfl, het, h₆⟩ := Touching.append_split h₅
  obtain ⟨semi, ts₇, rfl, hsemi, h₇⟩ := Touching.cons_one (by simpa [punctWord] using h₆)
  simp [Touching] at h₇; subst h₇
  have hs' : s.rest = kw :: nm :: colon :: (tts ++ eq :: (ets ++ semi :: rest)) := by simpa using hs
  let s₁ := past s kw (nm :: (colon :: (tts ++ eq :: (ets ++ semi :: rest))))
  let s₂ := past s₁ nm (colon :: (tts ++ eq :: (ets ++ semi :: rest)))
  let s₃ : ParseState := { s₂ with rest := tts ++ eq :: (ets ++ semi :: rest), left := s₂.left - 1, lastStop := colon.span.stop }
  have hl₃ : s₃.left = s₃.rest.length := by simp [s₃, s₂, s₁, hl, hs']
  obtain ⟨t', s₄, hpt, het', hL₄⟩ := parseType_budget t hwt s₃ tts (eq :: (ets ++ semi :: rest)) rfl hl₃
    htt.kinds (Touching.noBreak_all htt (fun w hw he => t.no_lineBreak (he ▸ hw))
      (fun y hy => htf y (by cases tts <;> simp_all))) (by simp) (followsType_eq_semi (.inl heq))
  have hs₄ : s₄.rest = eq :: (ets ++ semi :: rest) := hL₄.rest_eq
  have hl₄ : s₄.left = s₄.rest.length := by rw [hL₄.left_eq, hL₄.rest_eq]
  let s₅ : ParseState := { s₄ with rest := ets ++ semi :: rest, left := s₄.left - 1, lastStop := eq.span.stop }
  have hl₅ : s₅.left = s₅.rest.length := by simp [s₅, hl₄, hs₄]
  have hT₅ : s₅.target = T := by simp [s₅, hL₄.target_eq, s₃, s₂, s₁, hT]
  obtain ⟨e', s₆, hpe, he', hL₆⟩ := parseAssign_budget e hwe hB hdepth s₅ ets (semi :: rest) hT₅
    (hL₄.probes_eq.trans hP) rfl hl₅ het
    hn.tail.tail.tail.right.tail.left (by simp)
    (endsAssign_separator hsemi (by simp [separators])) (afterOK_semicolon_seen hae hsemi _)
  have hs₆ : s₆.rest = semi :: rest := hL₆.rest_eq
  have hnot : nm.kind ≠ .punct "[" ∧ nm.kind ≠ .punct "{" := by rw [hnm]; simp
  refine ⟨⟨kind, name, some t', some e'⟩, s₆, kw :: nm :: colon :: (tts ++ eq :: ets), semi, by simp, hsemi, ?_,
    by simp [VarDecl.erase, het', he'], ?_⟩
  · simp only [Parse.parseDeclaration]
    rw [Parse.bind_eq (Parse.advance_eq hs'), Parse.bind_eq (Parse.peek_eq (s := s₁) rfl)]
    rw [Parse.ite_guard (fun h => by simp [Token.isPunct, hnot] at h)]
    rw [Parse.bind_eq (readName_ok (s := s₁) rfl hnm hname'), Parse.bind_eq (Parse.peek_eq (s := s₂) rfl)]
    simp (config := { decide := true }) only [Token.isPunct, Token.isKeyword, beq_self_eq_true, ↓reduceIte, beq_iff_eq,
      Bool.false_eq_true, Option.isNone_some,
      Option.isNone_none, Bool.and_false, Bool.and_true, hcolon]
    rw [Parse.bind_eq (Parse.discard_eq (Parse.advance_cons (s := s₂) rfl (by simp))),
      Parse.bind_eq (Parse.budget_eq _), Parse.bind_eq hpt, Parse.pure_bind, Parse.bind_eq (Parse.peek_eq hs₄)]
    simp (config := { decide := true }) only [beq_self_eq_true, ↓reduceIte, beq_iff_eq,
      heq]
    rw [Parse.bind_eq (Parse.discard_eq (Parse.advance_cons hs₄ (by simp))),
      Parse.bind_eq (Parse.budget_eq _), Parse.bind_eq hpe, Parse.pure_bind, Parse.bind_eq (Parse.peek_eq hs₆)]
    simp (config := { decide := true }) only [↓reduceIte, beq_iff_eq,
      TokenKind.punct.injEq, Parse.pure_bind,
      hsemi]
    cases kind <;> simp [hkw, VarKind.token, pure, EStateM.pure]
  · exact leaves_trans (leaves_advance hs' hl) (leaves_trans (leaves_advance (s := s₁) rfl (by simp [s₁, hl, hs']))
      (leaves_trans (leaves_advance (s := s₂) rfl (by simp [s₂, s₁, hl, hs'])) (leaves_trans hL₄
        (leaves_trans (leaves_advance hs₄ hl₄) hL₆))))

/-- `const x = e;` or `let x = e;`. -/
theorem varDecl_ns {T : Edition} (hB : ArrowBlocksRead blk T depth) (kind : VarKind) (name : String) (e : Expr)
    (hd : VarDecl.wf T ⟨kind, name, none, some e⟩ = true)
    (hdepth : e.blockDepth ≤ depth)
    (s : ParseState) (ts rest : List Token) (hT : s.target = T) (hP : s.blockArrowProbes = []) (hs : s.rest = ts ++ rest)
    (hl : s.left = s.rest.length) (ht : Touching ts (VarDecl.words ⟨kind, name, none, some e⟩))
    (hn : GtOK ts) :
    ∃ d' s' ts' semi, ts = ts' ++ [semi] ∧ semi.kind = .punct ";" ∧ Parse.parseDeclaration blk s = .ok d' s' ∧
      d'.erase = VarDecl.erase ⟨kind, name, none, some e⟩ ∧ Leaves s s' (semi :: rest) := by
  simp only [VarDecl.wf, Bool.and_eq_true] at hd
  obtain ⟨⟨hname, -⟩, hwe, hae⟩ := hd
  have hname' : name ∉ Parse.refusedNames := by simpa [exprName] using hname
  simp only [VarDecl.words, VarKind.word_eq] at ht
  obtain ⟨kw, ts₁, rfl, hkw, h₁⟩ := Touching.cons_one (by simpa using ht)
  obtain ⟨nm, ts₂, rfl, hnm, h₂⟩ := Touching.cons_one (by simpa [identWord] using h₁)
  obtain ⟨eq, ts₅, rfl, heq, h₅⟩ := Touching.cons_one (by simpa [punctWord] using h₂)
  obtain ⟨ets, ts₆, rfl, het, h₆⟩ := Touching.append_split h₅
  obtain ⟨semi, ts₇, rfl, hsemi, h₇⟩ := Touching.cons_one (by simpa [punctWord] using h₆)
  simp [Touching] at h₇; subst h₇
  have hs' : s.rest = kw :: nm :: eq :: (ets ++ semi :: rest) := by simpa using hs
  let s₁ := past s kw (nm :: (eq :: (ets ++ semi :: rest)))
  let s₂ := past s₁ nm (eq :: (ets ++ semi :: rest))
  let s₅ : ParseState := { s₂ with rest := ets ++ semi :: rest, left := s₂.left - 1, lastStop := eq.span.stop }
  have hl₅ : s₅.left = s₅.rest.length := by simp [s₅, s₂, s₁, hl, hs']
  obtain ⟨e', s₆, hpe, he', hL₆⟩ := parseAssign_budget e hwe hB hdepth s₅ ets (semi :: rest) hT hP rfl hl₅ het
    hn.tail.tail.tail.left (by simp)
    (endsAssign_separator hsemi (by simp [separators])) (afterOK_semicolon_seen hae hsemi _)
  have hs₆ : s₆.rest = semi :: rest := hL₆.rest_eq
  have hnot : nm.kind ≠ .punct "[" ∧ nm.kind ≠ .punct "{" := by rw [hnm]; simp
  refine ⟨⟨kind, name, none, some e'⟩, s₆, kw :: nm :: eq :: ets, semi, by simp, hsemi, ?_,
    by simp [VarDecl.erase, he'], ?_⟩
  · simp only [Parse.parseDeclaration]
    rw [Parse.bind_eq (Parse.advance_eq hs'), Parse.bind_eq (Parse.peek_eq (s := s₁) rfl)]
    rw [Parse.ite_guard (fun h => by simp [Token.isPunct, hnot] at h)]
    rw [Parse.bind_eq (readName_ok (s := s₁) rfl hnm hname'), Parse.bind_eq (Parse.peek_eq (s := s₂) rfl)]
    simp (config := { decide := true }) only [Token.isPunct, Token.isKeyword, ↓reduceIte, beq_iff_eq,
      TokenKind.punct.injEq, Bool.false_eq_true, Parse.pure_bind, Option.isNone_some,
      Option.isNone_none, Bool.and_false, Bool.and_true, heq]
    rw [Parse.bind_eq (Parse.peek_eq (s := s₂) rfl)]
    simp (config := { decide := true }) only [beq_self_eq_true, ↓reduceIte, beq_iff_eq,
      heq]
    rw [Parse.bind_eq (Parse.discard_eq (Parse.advance_cons (s := s₂) rfl (by simp))),
      Parse.bind_eq (Parse.budget_eq _), Parse.bind_eq hpe, Parse.pure_bind, Parse.bind_eq (Parse.peek_eq hs₆)]
    simp (config := { decide := true }) only [↓reduceIte, beq_iff_eq,
      TokenKind.punct.injEq, Parse.pure_bind,
      hsemi]
    cases kind <;> simp [hkw, VarKind.token, pure, EStateM.pure]
  · exact leaves_trans (leaves_advance hs' hl) (leaves_trans (leaves_advance (s := s₁) rfl (by simp [s₁, hl, hs']))
      (leaves_trans (leaves_advance (s := s₂) rfl (by simp [s₂, s₁, hl, hs'])) hL₆))

/-- `let x: T;`. -/
theorem varDecl_sn {T : Edition} (kind : VarKind) (name : String) (t : TypeExpr)
    (hd : VarDecl.wf T ⟨kind, name, some t, none⟩ = true)
    (s : ParseState) (ts rest : List Token) (hs : s.rest = ts ++ rest)
    (hl : s.left = s.rest.length) (ht : Touching ts (VarDecl.words ⟨kind, name, some t, none⟩))
    (_hn : GtOK ts) :
    ∃ d' s' ts' semi, ts = ts' ++ [semi] ∧ semi.kind = .punct ";" ∧ Parse.parseDeclaration blk s = .ok d' s' ∧
      d'.erase = VarDecl.erase ⟨kind, name, some t, none⟩ ∧ Leaves s s' (semi :: rest) := by
  simp only [VarDecl.wf, Bool.and_eq_true] at hd
  obtain ⟨⟨hname, hwt⟩, hlet⟩ := hd
  cases kind
  · exact absurd hlet (by decide)
  have hname' : name ∉ Parse.refusedNames := by simpa [exprName] using hname
  simp only [VarDecl.words, VarKind.word_eq] at ht
  obtain ⟨kw, ts₁, rfl, hkw, h₁⟩ := Touching.cons_one (by simpa using ht)
  obtain ⟨nm, ts₂, rfl, hnm, h₂⟩ := Touching.cons_one (by simpa [identWord] using h₁)
  obtain ⟨colon, ts₃, rfl, hcolon, h₃, htf⟩ := Touching.cons_one' (by simpa [punctWord] using h₂)
    (by
      intro v hv he
      cases hw : t.words with
      | nil => simp [hw] at hv; simp_all [punctWord]
      | cons w ws =>
        simp at hv
        have hm : v ∈ t.words := by simp [hw, ← hv]
        exact t.no_lineBreak (he ▸ hm))
  obtain ⟨tts, ts₄, rfl, htt, h₄⟩ := Touching.append_split h₃
  obtain ⟨semi, ts₇, rfl, hsemi, h₇⟩ := Touching.cons_one (by simpa [punctWord] using h₄)
  simp [Touching] at h₇; subst h₇
  simp only [VarKind.token] at hkw
  have hs' : s.rest = kw :: nm :: colon :: (tts ++ semi :: rest) := by simpa using hs
  let s₁ := past s kw (nm :: (colon :: (tts ++ semi :: rest)))
  let s₂ := past s₁ nm (colon :: (tts ++ semi :: rest))
  let s₃ : ParseState := { s₂ with rest := tts ++ semi :: rest, left := s₂.left - 1, lastStop := colon.span.stop }
  have hl₃ : s₃.left = s₃.rest.length := by simp [s₃, s₂, s₁, hl, hs']
  obtain ⟨t', s₄, hpt, het', hL₄⟩ := parseType_budget t hwt s₃ tts (semi :: rest) rfl hl₃
    htt.kinds (Touching.noBreak_all htt (fun w hw he => t.no_lineBreak (he ▸ hw))
      (fun y hy => htf y (by cases tts <;> simp_all))) (by simp) (followsType_eq_semi (.inr hsemi))
  have hs₄ : s₄.rest = semi :: rest := hL₄.rest_eq
  have hnot : nm.kind ≠ .punct "[" ∧ nm.kind ≠ .punct "{" := by rw [hnm]; simp
  refine ⟨⟨.«let», name, some t', none⟩, s₄, kw :: nm :: colon :: tts, semi, by simp, hsemi, ?_,
    by simp [VarDecl.erase, het'], ?_⟩
  · simp only [Parse.parseDeclaration]
    rw [Parse.bind_eq (Parse.advance_eq hs'), Parse.bind_eq (Parse.peek_eq (s := s₁) rfl)]
    rw [Parse.ite_guard (fun h => by simp [Token.isPunct, hnot] at h)]
    rw [Parse.bind_eq (readName_ok (s := s₁) rfl hnm hname'), Parse.bind_eq (Parse.peek_eq (s := s₂) rfl)]
    simp (config := { decide := true }) only [Token.isPunct, Token.isKeyword, beq_self_eq_true, ↓reduceIte, beq_iff_eq,
      Bool.false_eq_true, Option.isNone_some,
      Option.isNone_none, Bool.and_false, Bool.and_true, hcolon]
    rw [Parse.bind_eq (Parse.discard_eq (Parse.advance_cons (s := s₂) rfl (by simp))),
      Parse.bind_eq (Parse.budget_eq _), Parse.bind_eq hpt, Parse.pure_bind, Parse.bind_eq (Parse.peek_eq hs₄)]
    simp (config := { decide := true }) only [↓reduceIte, beq_iff_eq,
      TokenKind.punct.injEq, Parse.pure_bind,
      hsemi]
    rw [Parse.bind_eq (Parse.peek_eq hs₄)]
    simp (config := { decide := true }) only [↓reduceIte, beq_iff_eq,
      TokenKind.punct.injEq, Parse.pure_bind,
      reduceCtorEq, hsemi, hkw]
    simp [pure, EStateM.pure]
  · exact leaves_trans (leaves_advance hs' hl) (leaves_trans (leaves_advance (s := s₁) rfl (by simp [s₁, hl, hs']))
      (leaves_trans (leaves_advance (s := s₂) rfl (by simp [s₂, s₁, hl, hs'])) hL₄))

/-- `let x;`. -/
theorem varDecl_nn {T : Edition} (kind : VarKind) (name : String)
    (hd : VarDecl.wf T ⟨kind, name, none, none⟩ = true)
    (s : ParseState) (ts rest : List Token) (hs : s.rest = ts ++ rest)
    (hl : s.left = s.rest.length) (ht : Touching ts (VarDecl.words ⟨kind, name, none, none⟩)) :
    ∃ d' s' ts' semi, ts = ts' ++ [semi] ∧ semi.kind = .punct ";" ∧ Parse.parseDeclaration blk s = .ok d' s' ∧
      d'.erase = VarDecl.erase ⟨kind, name, none, none⟩ ∧ Leaves s s' (semi :: rest) := by
  simp only [VarDecl.wf, Bool.and_eq_true] at hd
  obtain ⟨⟨hname, -⟩, hlet⟩ := hd
  cases kind
  · exact absurd hlet (by decide)
  have hname' : name ∉ Parse.refusedNames := by simpa [exprName] using hname
  simp only [VarDecl.words, VarKind.word_eq] at ht
  obtain ⟨kw, ts₁, rfl, hkw, h₁⟩ := Touching.cons_one (by simpa using ht)
  obtain ⟨nm, ts₂, rfl, hnm, h₂⟩ := Touching.cons_one (by simpa [identWord] using h₁)
  obtain ⟨semi, ts₇, rfl, hsemi, h₇⟩ := Touching.cons_one (by simpa [punctWord] using h₂)
  simp [Touching] at h₇; subst h₇
  simp only [VarKind.token] at hkw
  have hs' : s.rest = kw :: nm :: semi :: rest := by simpa using hs
  let s₁ := past s kw (nm :: (semi :: rest))
  let s₂ := past s₁ nm (semi :: rest)
  have hnot : nm.kind ≠ .punct "[" ∧ nm.kind ≠ .punct "{" := by rw [hnm]; simp
  refine ⟨⟨.«let», name, none, none⟩, s₂, [kw, nm], semi, by simp, hsemi, ?_, rfl, ?_⟩
  · simp only [Parse.parseDeclaration]
    rw [Parse.bind_eq (Parse.advance_eq hs'), Parse.bind_eq (Parse.peek_eq (s := s₁) rfl)]
    rw [Parse.ite_guard (fun h => by simp [Token.isPunct, hnot] at h)]
    rw [Parse.bind_eq (readName_ok (s := s₁) rfl hnm hname'), Parse.bind_eq (Parse.peek_eq (s := s₂) rfl)]
    simp (config := { decide := true }) only [Token.isPunct, Token.isKeyword, ↓reduceIte, beq_iff_eq,
      TokenKind.punct.injEq, Bool.false_eq_true, Parse.pure_bind, Option.isNone_some,
      Option.isNone_none, Bool.and_false, Bool.and_true, hsemi]
    rw [Parse.bind_eq (Parse.peek_eq (s := s₂) rfl)]
    simp (config := { decide := true }) only [↓reduceIte, beq_iff_eq,
      TokenKind.punct.injEq, Parse.pure_bind,
      hsemi]
    rw [Parse.bind_eq (Parse.peek_eq (s := s₂) rfl)]
    simp (config := { decide := true }) only [↓reduceIte, beq_iff_eq,
      TokenKind.punct.injEq, Parse.pure_bind,
      reduceCtorEq, hsemi, hkw]
    simp [pure, EStateM.pure]
  · exact leaves_trans (leaves_advance hs' hl) (leaves_advance (s := s₁) rfl (by simp [s₁, hl, hs']))

/-- `const` or `let`, a name, and a type, a value, both or neither, up to the
`;` that the printer puts after it. -/
theorem parseDeclaration_reads {T : Edition} (hB : ArrowBlocksRead blk T depth) (d : VarDecl) (hd : d.wf T = true)
    (hdepth : d.blockDepth ≤ depth) :
    ∀ (s : ParseState) (ts rest : List Token), s.target = T → s.blockArrowProbes = [] → s.rest = ts ++ rest → s.left = s.rest.length →
      Touching ts d.words → GtOK ts →
      ∃ d' s' ts' semi, ts = ts' ++ [semi] ∧ semi.kind = .punct ";" ∧ Parse.parseDeclaration blk s = .ok d' s' ∧
        d'.erase = d.erase ∧ Leaves s s' (semi :: rest) := by
  intro s ts rest hT hP hs hl ht hn
  obtain ⟨kind, name, type, init⟩ := d
  rcases type with _ | t <;> rcases init with _ | e
  · exact varDecl_nn kind name hd s ts rest hs hl ht
  · exact varDecl_ns hB kind name e hd hdepth s ts rest hT hP hs hl ht hn
  · exact varDecl_sn kind name t hd s ts rest hs hl ht hn
  · exact varDecl_ss hB kind name t e hd hdepth s ts rest hT hP hs hl ht hn

/-- A declaration and its `;`. -/
theorem parseVarDecl_reads {T : Edition} (hB : ArrowBlocksRead blk T depth) (d : VarDecl) (hd : d.wf T = true)
    (hdepth : d.blockDepth ≤ depth) :
    ∀ (s : ParseState) (ts rest : List Token), s.target = T → s.blockArrowProbes = [] → s.rest = ts ++ rest → s.left = s.rest.length →
      Touching ts d.words → GtOK ts → rest ≠ [] →
      ∃ d' s', Parse.parseVarDecl blk s = .ok d' s' ∧ d'.erase = d.erase ∧ Leaves s s' rest := by
  intro s ts rest hT hP hs hl ht hn hr
  obtain ⟨d', s', ts', semi, -, hsemi, hp, hd', hL⟩ := parseDeclaration_reads hB d hd hdepth s ts rest hT hP hs hl ht hn
  refine ⟨d', { s' with rest := rest, left := s'.left - 1, lastStop := semi.span.stop }, ?_, hd',
    leaves_trans hL (leaves_advance hL.rest_eq (by rw [hL.left_eq, hL.rest_eq]))⟩
  simp only [Parse.parseVarDecl]
  rw [Parse.bind_eq (show (get : ParseM ParseState) s = .ok s s from rfl), Parse.bind_eq hp]
  rw [Parse.bind_eq (Parse.diagnoseArrowDefault_ok.mpr (endStatement_semi hL.rest_eq hr hsemi))]
  rfl

/-! ### Reading a statement -/

/-- `p` reads the tokens of the lines of `st`, followed by any rest, as `st`
apart from spans, and leaves the rest. The state is in a function if `fn`
holds and in a loop if `loop` holds. No earlier type-argument probe is
pending. When `st` ends with an `if` without
`else`, no `else` comes next. -/
def ReadsS (T : Edition) (fn loop : Bool) (p : ParseM Stmt) (st : Stmt) : Prop :=
  ∀ (s : ParseState) (ts rest : List Token), s.target = T → s.blockArrowProbes = [] → s.inFunction = fn →
    (loop = true → s.loopDepth ≠ 0) → s.rest = ts ++ rest → s.left = s.rest.length →
    Laid ts st.wordLines → rest ≠ [] → (st.openIf = true → ∀ u ∈ rest.head?, u.kind ≠ .keyword "else") →
    ∃ st' s', p s = .ok st' s' ∧ st'.erase = st.erase ∧ Leaves s s' rest

theorem stmt_empty {T : Edition} {fn loop : Bool} (f : Nat) (sp : Span) :
    ReadsS T fn loop (Parse.parseStatement (f + 1)) (.empty sp) := by
  intro s ts rest _ _ _ _ hs hl ht hr _
  simp only [Stmt.wordLines, Stmt.lines, List.map_cons, List.map_nil] at ht
  obtain ⟨h1, _⟩ := Laid.one ht
  obtain ⟨semi, ts', rfl, hsemi, h'⟩ := Touching.cons_one (by simpa [punctWord] using h1)
  simp [Touching] at h'; subst h'
  have hs' : s.rest = semi :: rest := by simpa using hs
  refine ⟨.empty semi.span, _, ?_, rfl, leaves_advance hs' hl⟩
  simp only [Parse.parseStatement]
  rw [Parse.bind_eq (Parse.peek_eq hs')]
  simp only [hsemi]
  rw [Parse.bind_eq (Parse.discard_eq (Parse.advance_cons hs' hr))]
  rfl

theorem stmt_jump {T : Edition} {fn : Bool} (f : Nat) (st : Stmt) (word : String)
    (hst : st.wordLines = [[keywordWord word, punctWord ";"]] ∧ (word = "break" ∨ word = "continue"))
    (hshape : ∀ sp, (if word = "break" then Stmt.breakStmt sp else Stmt.continueStmt sp).erase = st.erase) :
    ReadsS T fn true (Parse.parseStatement (f + 1)) st := by
  intro s ts rest _ _ _ hL hs hl ht hr _
  rw [hst.1] at ht
  obtain ⟨h1, hn⟩ := Laid.one ht
  obtain ⟨kw, ts', rfl, hkw, h'⟩ := Touching.cons_one (by simpa [keywordWord] using h1)
  obtain ⟨semi, ts'', rfl, hsemi, h''⟩ := Touching.cons_one (by simpa [punctWord] using h')
  simp [Touching] at h''; subst h''
  have hs' : s.rest = kw :: semi :: rest := by simpa using hs
  let s₁ := past s kw (semi :: rest)
  have hd : s₁.loopDepth ≠ 0 := hL rfl
  refine ⟨_, { s₁ with rest := rest, left := s₁.left - 1, lastStop := semi.span.stop }, ?_, hshape ⟨kw.span.start, semi.span.stop⟩,
    leaves_trans (leaves_advance hs' hl) (leaves_advance (s := s₁) rfl (by simp [s₁, hl, hs']))⟩
  simp only [Parse.parseStatement]
  rw [Parse.bind_eq (Parse.peek_eq hs')]
  rcases hst.2 with rfl | rfl <;> simp only [hkw] <;>
    rw [Parse.bind_eq (Parse.discard_eq (Parse.advance_eq hs'))] <;>
    simp [s₁, hd, Parse.peek_eq (s := s₁) rfl, hsemi, Token.isAnyIdent, Token.isKeyword, hkw,
      endStatement_semi (s := s₁) rfl hr hsemi, Parse.spanFrom_eq, get, getThe, MonadStateOf.get, EStateM.get,
      bind, EStateM.bind, pure, EStateM.pure]


theorem stmt_return_none {T : Edition} {loop : Bool} (f : Nat) (sp : Span) :
    ReadsS T true loop (Parse.parseStatement (f + 1)) (.returnStmt sp none) := by
  intro s ts rest _ _ hF _ hs hl ht hr _
  simp only [Stmt.wordLines, Stmt.lines, List.map_cons, List.map_nil] at ht
  obtain ⟨h1, hn⟩ := Laid.one ht
  obtain ⟨kw, ts', rfl, hkw, h'⟩ := Touching.cons_one (by simpa [keywordWord] using h1)
  obtain ⟨semi, ts'', rfl, hsemi, h''⟩ := Touching.cons_one (by simpa [punctWord] using h')
  simp [Touching] at h''; subst h''
  have hs' : s.rest = kw :: semi :: rest := by simpa using hs
  let s₁ := past s kw (semi :: rest)
  have hF₁ : s₁.inFunction = true := hF
  refine ⟨.returnStmt ⟨kw.span.start, semi.span.stop⟩ none,
    { s₁ with rest := rest, left := s₁.left - 1, lastStop := semi.span.stop }, ?_, rfl,
    leaves_trans (leaves_advance hs' hl) (leaves_advance (s := s₁) rfl (by simp [s₁, hl, hs']))⟩
  simp only [Parse.parseStatement]
  rw [Parse.bind_eq (Parse.peek_eq hs')]
  simp only [hkw]
  rw [Parse.bind_eq (Parse.discard_eq (Parse.advance_eq hs'))]
  have hg : (get : ParseM ParseState) s₁ = .ok s₁ s₁ := rfl
  rw [Parse.bind_eq hg]
  simp only [hF₁, ↓reduceIte, Parse.pure_bind]
  rw [Parse.bind_eq (Parse.peek_eq (s := s₁) rfl)]
  simp only [Token.isPunct, hsemi, beq_self_eq_true, Bool.true_or, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    Parse.pure_bind]
  rw [Parse.bind_eq (endStatement_semi (s := s₁) rfl hr hsemi), Parse.bind_eq (Parse.spanFrom_eq _ _)]
  simp [hF₁, pure, EStateM.pure]

/-- The first word of an expression has tokens: no `lineBreak` starts it. -/
theorem Expr.firstWord : ∀ e : Expr, ∃ w ws, e.words = w :: ws ∧ w ≠ []
  | .ident _ n => ⟨_, _, by simp only [Expr.words]; exact rfl, by simp [identWord]⟩
  | .number _ t => ⟨_, _, by simp only [Expr.words]; exact rfl, by simp⟩
  | .bigint _ t => ⟨_, _, by simp only [Expr.words]; exact rfl, by simp⟩
  | .string _ v => ⟨_, _, by simp only [Expr.words]; exact rfl, by simp⟩
  | .regexp _ v target _ => ⟨_, _, by simp only [Expr.words]; exact rfl, by simp⟩
  | .bool _ b => ⟨_, _, by simp only [Expr.words]; exact rfl, by simp [keywordWord]⟩
  | .null _ => ⟨_, _, by simp only [Expr.words]; exact rfl, by simp [keywordWord]⟩
  | .this _ => ⟨_, _, by simp only [Expr.words]; exact rfl, by simp [keywordWord]⟩
  | .array _ es => ⟨_, _, by simp only [Expr.words, enclose]; exact rfl, by simp [punctWord]⟩
  | .object _ ps => ⟨_, _, by simp only [Expr.words, enclose]; exact rfl, by simp [punctWord]⟩
  | .paren _ i => ⟨_, _, by simp only [Expr.words]; exact rfl, by simp [punctWord]⟩
  | .new .. => ⟨_, _, by simp only [Expr.words]; exact rfl, by simp [keywordWord]⟩
  | .spread .. => ⟨_, _, by simp only [Expr.words]; exact rfl, by simp [punctWord]⟩
  | .arrow _ parens ps _ => by
    rcases arrowParams_cases parens ps with ⟨p, _, _, h⟩ | h
    · exact ⟨_, _, by simp only [Expr.words, h]; exact rfl, by simp [identWord]⟩
    · exact ⟨_, _, by simp only [Expr.words, h, enclose]; exact rfl, by simp [punctWord]⟩
  | .arrowBlock _ parens ps _ => by
    rcases arrowParams_cases parens ps with ⟨p, _, _, h⟩ | h
    · exact ⟨_, _, by simp only [Expr.words, h]; exact rfl, by simp [identWord]⟩
    · exact ⟨_, _, by simp only [Expr.words, h, enclose]; exact rfl, by simp [punctWord]⟩
  | .unary _ op a => by
    obtain ⟨k, hk, _⟩ := unaryOp_symbol op
    exact ⟨_, _, by simp only [Expr.words]; exact rfl, by simp [hk]⟩
  | .prefix _ op a => ⟨_, _, by simp only [Expr.words]; exact rfl, by simp [punctWord]⟩
  | .member _ o _ => by
    obtain ⟨w, ws, h, hw⟩ := Expr.firstWord o
    exact ⟨w, _, by simp only [Expr.words, h, List.cons_append]; exact rfl, hw⟩
  | .optMember _ o _ => by
    obtain ⟨w, ws, h, hw⟩ := Expr.firstWord o
    exact ⟨w, _, by simp only [Expr.words, h, List.cons_append]; exact rfl, hw⟩
  | .index _ o _ | .optIndex _ o _ => by
    obtain ⟨w, ws, h, hw⟩ := Expr.firstWord o
    exact ⟨w, _, by simp only [Expr.words, h, List.cons_append]; exact rfl, hw⟩
  | .call _ c _ => by
    obtain ⟨w, ws, h, hw⟩ := Expr.firstWord c
    exact ⟨w, _, by simp only [Expr.words, h, List.cons_append]; exact rfl, hw⟩
  | .postfix _ _ a => by
    obtain ⟨w, ws, h, hw⟩ := Expr.firstWord a
    exact ⟨w, _, by simp only [Expr.words, h, List.cons_append]; exact rfl, hw⟩
  | .binary _ _ l _ => by
    obtain ⟨w, ws, h, hw⟩ := Expr.firstWord l
    exact ⟨w, _, by simp only [Expr.words, h, List.cons_append]; exact rfl, hw⟩
  | .cond _ t _ _ => by
    obtain ⟨w, ws, h, hw⟩ := Expr.firstWord t
    exact ⟨w, _, by simp only [Expr.words, h, List.cons_append]; exact rfl, hw⟩
  | .assign _ _ t _ => by
    obtain ⟨w, ws, h, hw⟩ := Expr.firstWord t
    exact ⟨w, _, by simp only [Expr.words, h, List.cons_append]; exact rfl, hw⟩
  | .asConst _ l => by
    obtain ⟨w, ws, h, hw⟩ := Expr.firstWord l
    exact ⟨w, _, by simp only [Expr.words, h, List.cons_append]; exact rfl, hw⟩
  | .satisfies _ l _ => by
    obtain ⟨w, ws, h, hw⟩ := Expr.firstWord l
    exact ⟨w, _, by simp only [Expr.words, h, List.cons_append]; exact rfl, hw⟩

/-- No line break comes before the token after a word of one token, when a
word with tokens follows that word. -/
theorem Touching.after_one {k : TokenKind} {v : Word} {ws : List Word} {x₀ x : Token} {r : List Token}
    (h : Touching (x₀ :: x :: r) ([k] :: v :: ws)) (hv : v ≠ []) : x.newlineBefore = false := by
  obtain ⟨a, b, hab, ha, hp, _⟩ := h
  match a, ha with
  | [y], _ =>
    simp at hab
    obtain ⟨rfl, rfl⟩ := hab
    exact Placed.next (by simp) hv hp

theorem stmt_return_some {T : Edition} {loop : Bool} (f : Nat) (hB : BlocksRead T f depth) (sp : Span) (e : Expr)
    (he : e.wfAt T .assign = true) (ha : e.afterOK [(.punct ";", false)] = true)
    (hdepth : e.blockDepth ≤ depth) :
    ReadsS T true loop (Parse.parseStatement (f + 1)) (.returnStmt sp (some e)) := by
  intro s ts rest hT hP hF _ hs hl ht hr _
  simp only [Stmt.wordLines, Stmt.lines, List.map_cons, List.map_nil] at ht
  obtain ⟨h1, hn⟩ := Laid.one ht
  obtain ⟨kw, ts', rfl, hkw, h'⟩ := Touching.cons_one (by simpa [keywordWord] using h1)
  obtain ⟨ets, ts'', rfl, het, h''⟩ := Touching.append_split h'
  obtain ⟨semi, ts₃, rfl, hsemi, h₃⟩ := Touching.cons_one (by simpa [punctWord] using h'')
  simp [Touching] at h₃; subst h₃
  obtain ⟨x, ets', rfl, hx⟩ := Touching.head het
  have hs' : s.rest = kw :: x :: (ets' ++ semi :: rest) := by simpa using hs
  let s₁ := past s kw (x :: (ets' ++ semi :: rest))
  have hF₁ : s₁.inFunction = true := hF
  have hl₁ : s₁.left = s₁.rest.length := by simp [s₁, hl, hs']
  obtain ⟨w₀, ws₀, hw₀, hne₀⟩ := Expr.firstWord e
  have h1' : Touching (kw :: x :: (ets' ++ [semi])) ([.keyword "return"] :: w₀ :: (ws₀ ++ [punctWord ";"])) := by
    simpa [keywordWord, hw₀] using h1
  -- `return` reads no value after a line break, as ECMA-262 states.
  have hxn : x.newlineBefore = false := Touching.after_one h1' hne₀
  have hx1 : x.kind ≠ .punct ";" := fun h => by rw [h] at hx; simp [startsExpr] at hx
  have hx2 : x.kind ≠ .punct "}" := fun h => by rw [h] at hx; simp [startsExpr] at hx
  have hx3 : x.kind ≠ .eof := fun h => by rw [h] at hx; simp [startsExpr] at hx
  obtain ⟨e', s₂, hp, he', hL₂⟩ := parseExpression_budget e he hB hdepth s₁ (x :: ets') (semi :: rest) hT hP (by simp [s₁])
    hl₁ het hn.tail.left (by simp)
    ⟨endsAssign_separator hsemi (by simp [separators]), fun u hu => by
      simp at hu; subst hu; rw [hsemi]; exact punct_ne (by decide)⟩
    (afterOK_semicolon_seen ha hsemi _)
  have hs₂ : s₂.rest = semi :: rest := hL₂.rest_eq
  refine ⟨.returnStmt ⟨kw.span.start, semi.span.stop⟩ (some e'),
    { s₂ with rest := rest, left := s₂.left - 1, lastStop := semi.span.stop }, ?_, by simp [Stmt.erase, he'],
    leaves_trans (leaves_advance hs' hl) (leaves_trans hL₂ (leaves_advance hs₂ (by rw [hL₂.left_eq, hs₂])))⟩
  simp only [Parse.parseStatement]
  rw [Parse.bind_eq (Parse.peek_eq hs')]
  simp only [hkw]
  rw [Parse.bind_eq (Parse.discard_eq (Parse.advance_eq hs'))]
  have hg : (get : ParseM ParseState) s₁ = .ok s₁ s₁ := rfl
  rw [Parse.bind_eq hg]
  simp only [hF₁, ↓reduceIte, Parse.pure_bind]
  rw [Parse.bind_eq (Parse.peek_eq (s := s₁) rfl)]
  have hb1 : (x.kind == .punct ";") = false := by simp [hx1]
  have hb2 : (x.kind == .punct "}") = false := by simp [hx2]
  have hb3 : (x.kind == .eof) = false := by simp [hx3]
  simp only [Token.isPunct, Token.isEof, hb1, hb2, hb3, hxn, Bool.or_false, Bool.not_false, ↓reduceIte]
  rw [Parse.bind_eq (Parse.budget_eq _), Parse.bind_eq hp, Parse.pure_bind, Parse.bind_eq (endStatement_semi hs₂ hr hsemi),
    Parse.bind_eq (Parse.spanFrom_eq _ _)]
  rfl

/-- `throw e;`. No line break may come after `throw`, so the parser reads the
value on the same line. -/
theorem stmt_throw {T : Edition} {fn loop : Bool} (f : Nat) (hB : BlocksRead T f depth) (sp : Span) (e : Expr)
    (he : e.wfAt T .assign = true) (ha : e.afterOK [(.punct ";", false)] = true)
    (hdepth : e.blockDepth ≤ depth) :
    ReadsS T fn loop (Parse.parseStatement (f + 1)) (.throwStmt sp e) := by
  intro s ts rest hT hP _ _ hs hl ht hr _
  simp only [Stmt.wordLines, Stmt.lines, List.map_cons, List.map_nil] at ht
  obtain ⟨h1, hn⟩ := Laid.one ht
  obtain ⟨kw, ts', rfl, hkw, h'⟩ := Touching.cons_one (by simpa [keywordWord] using h1)
  obtain ⟨ets, ts'', rfl, het, h''⟩ := Touching.append_split h'
  obtain ⟨semi, ts₃, rfl, hsemi, h₃⟩ := Touching.cons_one (by simpa [punctWord] using h'')
  simp [Touching] at h₃; subst h₃
  obtain ⟨x, ets', rfl, hx⟩ := Touching.head het
  have hs' : s.rest = kw :: x :: (ets' ++ semi :: rest) := by simpa using hs
  let s₁ := past s kw (x :: (ets' ++ semi :: rest))
  have hl₁ : s₁.left = s₁.rest.length := by simp [s₁, hl, hs']
  obtain ⟨w₀, ws₀, hw₀, hne₀⟩ := Expr.firstWord e
  have h1' : Touching (kw :: x :: (ets' ++ [semi])) ([.keyword "throw"] :: w₀ :: (ws₀ ++ [punctWord ";"])) := by
    simpa [keywordWord, hw₀] using h1
  have hxn : x.newlineBefore = false := Touching.after_one h1' hne₀
  obtain ⟨e', s₂, hp, he', hL₂⟩ := parseExpression_budget e he hB hdepth s₁ (x :: ets') (semi :: rest) hT hP (by simp [s₁])
    hl₁ het hn.tail.left (by simp)
    ⟨endsAssign_separator hsemi (by simp [separators]), fun u hu => by
      simp at hu; subst hu; rw [hsemi]; exact punct_ne (by decide)⟩
    (afterOK_semicolon_seen ha hsemi _)
  have hs₂ : s₂.rest = semi :: rest := hL₂.rest_eq
  refine ⟨.throwStmt ⟨kw.span.start, semi.span.stop⟩ e',
    { s₂ with rest := rest, left := s₂.left - 1, lastStop := semi.span.stop }, ?_, by simp [Stmt.erase, he'],
    leaves_trans (leaves_advance hs' hl) (leaves_trans hL₂ (leaves_advance hs₂ (by rw [hL₂.left_eq, hs₂])))⟩
  simp only [Parse.parseStatement]
  rw [Parse.bind_eq (Parse.peek_eq hs')]
  simp only [hkw]
  rw [Parse.bind_eq (Parse.discard_eq (Parse.advance_eq hs'))]
  rw [Parse.bind_eq (Parse.peek_eq (s := s₁) rfl)]
  simp only [hxn, Bool.false_eq_true, ↓reduceIte, Parse.pure_bind]
  rw [Parse.bind_eq (Parse.budget_eq _), Parse.bind_eq hp, Parse.bind_eq (endStatement_semi hs₂ hr hsemi),
    Parse.bind_eq (Parse.spanFrom_eq _ _)]
  rfl


/-- `parseStatement` hands an expression statement to `parseExpressionStatement`. -/
theorem parseStatement_expr {f : Nat} {s : ParseState} {x : Token} {r : List Token} (hs : s.rest = x :: r)
    (hx : startsExpr x.kind = true) (hk : startsExprStmt (some x.kind) = true) :
    Parse.parseStatement (f + 1) s = Parse.parseExpressionStatement f s := by
  simp only [Parse.parseStatement]
  rw [Parse.bind_eq (Parse.peek_eq hs)]
  generalize x.kind = k at hx hk ⊢
  cases k with
  | ident n =>
    have hn : n ≠ "let" := by rintro rfl; simp [startsExprStmt] at hk
    simp [hn]
  | keyword w =>
    simp [startsExprStmt] at hk
    rcases hk with (((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl <;> rfl
  | punct p =>
    have h1 : p ≠ "{" := by rintro rfl; simp [startsExprStmt] at hk
    have h2 : p ≠ ";" := by rintro rfl; simp [startsExpr] at hx
    simp [h1, h2]
  | _ => rfl


/-- An expression and its `;`. -/
theorem stmt_expr {T : Edition} {fn loop : Bool} (g : Nat) (hB : BlocksRead T g depth) (sp : Span) (e : Expr)
    (hw : (Stmt.exprStmt sp e).wf T fn loop = true) (hdepth : e.blockDepth ≤ depth) :
    ReadsS T fn loop (Parse.parseStatement (g + 1 + 1)) (.exprStmt sp e) := by
  intro s ts rest hT hP _ _ hs hl ht hr _
  simp only [Stmt.wf, Bool.and_eq_true] at hw
  obtain ⟨⟨he, ha⟩, hk⟩ := hw
  simp only [Stmt.wordLines, Stmt.lines, List.map_cons, List.map_nil] at ht
  obtain ⟨h1, hn⟩ := Laid.one ht
  obtain ⟨ets, ts', rfl, het, h'⟩ := Touching.append_split h1
  obtain ⟨semi, ts'', rfl, hsemi, h''⟩ := Touching.cons_one (by simpa [punctWord] using h')
  simp [Touching] at h''; subst h''
  obtain ⟨x, ets', rfl, hx⟩ := Touching.head het
  have hxk : startsExprStmt (some x.kind) = true := by
    have : e.tokens.head? = some x.kind := by
      have := het.kinds; simp only [Expr.tokens, ← this]; simp
    rw [← this]; exact hk
  have hs' : s.rest = x :: (ets' ++ semi :: rest) := by simpa using hs
  obtain ⟨e', s₂, hp, he', hL₂⟩ := parseExpression_budget e he hB hdepth s (x :: ets') (semi :: rest) hT hP (by simp [hs'])
    hl het hn.left (by simp)
    ⟨endsAssign_separator hsemi (by simp [separators]), fun u hu => by
      simp at hu; subst hu; rw [hsemi]; exact punct_ne (by decide)⟩
    (afterOK_semicolon_seen ha hsemi _)
  have hs₂ : s₂.rest = semi :: rest := hL₂.rest_eq
  refine ⟨.exprStmt ⟨x.span.start, semi.span.stop⟩ e',
    { s₂ with rest := rest, left := s₂.left - 1, lastStop := semi.span.stop }, ?_, by simp [Stmt.erase, he'],
    leaves_trans hL₂ (leaves_advance hs₂ (by rw [hL₂.left_eq, hs₂]))⟩
  rw [parseStatement_expr hs' hx hxk]
  simp only [Parse.parseExpressionStatement]
  rw [Parse.bind_eq (Parse.peek_eq hs'), Parse.bind_eq (Parse.budget_eq _), Parse.bind_eq hp,
    Parse.bind_eq (endStatement_semi hs₂ hr hsemi), Parse.bind_eq (Parse.spanFrom_eq _ _)]
  rfl

/-! ### A local function written as an arrow function

`localArrowHead` reads ahead for `const g = (…): T => {`. These lemmas show
that it finds nothing, and leaves the state as it was, wherever a declaration
of a variable reads. -/

theorem fail_bind_ne_ok {α β : Type} {t : Token} {m : String} {k : α → ParseM β} {s s' : ParseState} {b : β} :
    (Parse.failAt (A := α) t m >>= k) s ≠ .ok b s' := by
  intro h
  rw [Parse.bind_ok] at h
  obtain ⟨_, _, h, -⟩ := h
  exact Parse.failAt_ne_ok _ _ _ _ _ h

theorem parseParam_pattern_none {ok field : Bool} {s s' : ParseState} {p : Param}
    (h : Parse.parseParam ok field s = .ok p s') : p.pattern = none := by
  simp only [Parse.parseParam] at h
  repeat first
    | rw [Parse.bind_ok] at h
      obtain ⟨_, _, _, h⟩ := h
    | split at h
    | exact (fail_bind_ne_ok h).elim
    | rw [Parse.pure_bind] at h
    | rw [Parse.pure_ok] at h
      obtain ⟨rfl, _⟩ := h
      rfl

theorem iterate_preserves {α : Type} {step : α → ParseM (α × Bool)} {P : α → Prop}
    (hstep : ∀ a s b again s', P a → step a s = .ok (b, again) s' → P b) :
    ∀ fuel a s b s', P a → Parse.iterate fuel a step s = .ok b s' → P b
  | 0, _, _, _, _, _, h => by
    exact (Parse.failAt_ne_ok _ _ _ _ _ h).elim
  | fuel + 1, a, s, b, s', ha, h => by
    rw [Parse.iterate_succ, Parse.bind_ok] at h
    obtain ⟨⟨a', again⟩, s₁, hs, h⟩ := h
    have ha' := hstep a s a' again s₁ ha hs
    dsimp only at h
    cases again with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Parse.pure_ok] at h
      obtain ⟨rfl, _⟩ := h
      exact ha'
    | true => exact iterate_preserves hstep fuel a' s₁ b s' ha' h

theorem listStep_preserves {α : Type} {close : String} {refuse : Token → ParseM Unit} {p : ParseM α}
    {P : α → Prop} (hp : ∀ s a s', p s = .ok a s' → P a)
    {items res : Array α} {s s' : ParseState} {again : Bool}
    (hi : ∀ a ∈ items.toList, P a)
    (h : Parse.listStep close refuse p items s = .ok (res, again) s') :
    ∀ a ∈ res.toList, P a := by
  simp only [Parse.listStep] at h
  rw [Parse.bind_ok] at h
  obtain ⟨t, s₁, _, h⟩ := h
  split at h
  · simp only [Parse.pure_ok, Prod.mk.injEq] at h
    obtain ⟨⟨rfl, _⟩, _⟩ := h
    exact hi
  · rw [Parse.bind_ok] at h
    obtain ⟨_, _, _, h⟩ := h
    rw [Parse.bind_ok] at h
    obtain ⟨_, _, _, h⟩ := h
    rw [Parse.bind_ok] at h
    obtain ⟨_, s₂, _, h⟩ := h
    rw [Parse.bind_ok] at h
    obtain ⟨a, s₃, hpa, h⟩ := h
    rw [Parse.diagnoseArrowDefault_ok, Parse.bind_ok] at h
    obtain ⟨_, _, _, h⟩ := h
    have hres : res = items.push a := by
      repeat first
        | split at h
        | rw [Parse.bind_ok] at h
          obtain ⟨_, _, _, h⟩ := h
        | simp only [Parse.pure_ok, Prod.mk.injEq] at h
          exact h.1.1.symm
    subst res
    intro x hx
    simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hx
    exact hx.elim (hi x) (fun he => he ▸ hp _ _ _ hpa)

theorem parseArrowParams_pattern_none {s s' : ParseState} {ps : List Param}
    (h : Parse.parseArrowParams s = .ok ps s') :
    ps.all (fun p => p.pattern.isNone) = true := by
  simp only [Parse.parseArrowParams] at h
  rw [Parse.bind_ok] at h
  obtain ⟨_, _, _, h⟩ := h
  split at h
  · rw [Parse.bind_ok] at h
    obtain ⟨_, _, _, h⟩ := h
    rw [Parse.pure_ok] at h
    obtain ⟨rfl, _⟩ := h
    rfl
  · rw [Parse.bind_ok] at h
    obtain ⟨_, _, _, h⟩ := h
    rw [Parse.bind_ok] at h
    obtain ⟨_, _, _, h⟩ := h
    rw [Parse.bind_ok] at h
    obtain ⟨_, _, _, h⟩ := h
    rw [Parse.bind_ok] at h
    obtain ⟨items, _, hit, h⟩ := h
    have hall : ∀ p ∈ items.toList, p.pattern = none :=
      iterate_preserves
        (fun _ _ _ _ _ hi hs =>
          listStep_preserves (fun _ _ _ hp => parseParam_pattern_none hp) hi hs)
        _ _ _ _ _ (by simp) hit
    rw [Parse.bind_ok] at h
    obtain ⟨_, _, _, h⟩ := h
    rw [Parse.pure_ok] at h
    obtain ⟨rfl, _⟩ := h
    exact List.all_eq_true.mpr fun p hp => by simp [hall p hp]

theorem peek_self (s : ParseState) : Parse.peek s = .ok (s.rest[0]?.getD s.eof) s := Parse.peekAt_rest s 0

/-- Where `parseParam` reads a parameter of an arrow function,
`parseCallbackParam` reads the same: its first token is not a `[` or a `{`. -/
theorem parseCallbackParam_of_param {s s' : ParseState} {p : Param}
    (h : Parse.parseParam false false s = .ok p s') : Parse.parseCallbackParam s = .ok p s' := by
  have h0 := h
  simp only [Parse.parseParam] at h
  simp only [Parse.parseCallbackParam]
  rw [Parse.bind_eq (peek_self s)] at h ⊢
  by_cases hd : (s.rest[0]?.getD s.eof).isPunct "..." = true
  · rw [if_pos hd] at h; exact absurd h fail_bind_ne_ok
  rw [Parse.ite_guard (fun h' => absurd h' hd)] at h
  by_cases hb : ((s.rest[0]?.getD s.eof).isPunct "[" || (s.rest[0]?.getD s.eof).isPunct "{") = true
  · rw [if_pos hb] at h; exact absurd h fail_bind_ne_ok
  simp only [Bool.or_eq_true, not_or] at hb
  rw [Parse.ite_guard (fun h' => absurd h' hb.2), if_pos (by simp [hb.1]), Parse.bind_eq h0]
  rfl

/-- `listStep` with an item parser that reads at least what `p` reads. -/
theorem listStep_mono {α : Type} {close : String} {refuse : Token → ParseM Unit} {p q : ParseM α}
    (hpq : ∀ s a s', p s = .ok a s' → q s = .ok a s') {items : Array α} {s s' : ParseState}
    {r : Array α × Bool} (h : Parse.listStep close refuse p items s = .ok r s') :
    Parse.listStep close refuse q items s = .ok r s' := by
  simp only [Parse.listStep] at h ⊢
  rw [Parse.bind_eq (peek_self s)] at h ⊢
  by_cases hc : (s.rest[0]?.getD s.eof).isPunct close = true
  · rw [if_pos hc] at h ⊢; exact h
  rw [if_neg hc] at h ⊢
  rw [Parse.bind_ok] at h; obtain ⟨_, s₁, h1, h⟩ := h; rw [Parse.bind_eq h1]; try dsimp only at h ⊢
  rw [Parse.bind_ok] at h; obtain ⟨_, s₂, h2, h⟩ := h; rw [Parse.bind_eq h2]; try dsimp only at h ⊢
  rw [Parse.bind_ok] at h; obtain ⟨_, s₃, h3, h⟩ := h; rw [Parse.bind_eq h3]; try dsimp only at h ⊢
  rw [Parse.bind_ok] at h; obtain ⟨a, s₄, h4, h⟩ := h
  rw [Parse.bind_eq (hpq _ _ _ h4)]; exact h

theorem iterate_listStep_mono {α : Type} {close : String} {refuse : Token → ParseM Unit} {p q : ParseM α}
    (hpq : ∀ s a s', p s = .ok a s' → q s = .ok a s') :
    ∀ (fuel : Nat) (acc : Array α) (s s' : ParseState) (r : Array α),
      Parse.iterate fuel acc (Parse.listStep close refuse p) s = .ok r s' →
      Parse.iterate fuel acc (Parse.listStep close refuse q) s = .ok r s'
  | 0, _, _, _, _, h => by
    simp only [Parse.iterate, Parse.outOfFuel] at h
    exact absurd h (Parse.failAt_ne_ok _ _ _ _ _)
  | n + 1, acc, s, s', r, h => by
    rw [Parse.iterate_succ] at h ⊢
    rw [Parse.bind_ok] at h; obtain ⟨⟨acc', again⟩, s₁, hs, h⟩ := h
    rw [Parse.bind_eq (listStep_mono hpq hs)]
    cases again with
    | false => exact h
    | true => exact iterate_listStep_mono hpq n acc' s₁ s' r h

/-- `parseCallbackParams` reads whatever `parseArrowParams` reads. -/
theorem parseCallbackParams_of_arrowParams {s s' : ParseState} {ps : List Param}
    (h : Parse.parseArrowParams s = .ok ps s') : Parse.parseCallbackParams s = .ok ps s' := by
  simp only [Parse.parseArrowParams] at h
  simp only [Parse.parseCallbackParams]
  rw [Parse.bind_eq (peek_self s)] at h ⊢
  by_cases hp : (s.rest[0]?.getD s.eof).isPunct "(" = true
  · simp only [hp, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Parse.pure_bind] at h ⊢
    rw [Parse.bind_ok] at h; obtain ⟨_, s₁, hadv, h⟩ := h; rw [Parse.bind_eq hadv]
    rw [Parse.bind_ok] at h; obtain ⟨f, s₂, hb, h⟩ := h; rw [Parse.bind_eq hb]
    rw [Parse.bind_ok] at h; obtain ⟨items, s₃, hit, h⟩ := h
    rw [Parse.bind_eq (iterate_listStep_mono (fun _ _ _ h => parseCallbackParam_of_param h) _ _ _ _ _ hit)]
    exact h
  · simp only [Bool.not_eq_true] at hp
    simp only [hp, Bool.not_false, ↓reduceIte] at h ⊢
    exact h

/-- A callback parameter without a pattern is a named parameter. -/
theorem parseParam_of_callbackParam {s s' : ParseState} {p : Param}
    (h : Parse.parseCallbackParam s = .ok p s') (hp : p.pattern = none) :
    Parse.parseParam false false s = .ok p s' := by
  simp only [Parse.parseCallbackParam] at h
  rw [Parse.bind_eq (peek_self s)] at h
  split at h
  · exact (fail_bind_ne_ok h).elim
  · rw [Parse.pure_bind] at h
    split at h
    · rw [Parse.bind_ok] at h
      obtain ⟨q, sq, hq, h⟩ := h
      simp only [Parse.pure_ok] at h
      obtain ⟨rfl, rfl⟩ := h
      exact hq
    · rw [Parse.pure_bind] at h
      repeat first
        | rw [Parse.bind_ok] at h
          obtain ⟨_, _, _, h⟩ := h
        | split at h
        | exact (fail_bind_ne_ok h).elim
        | rw [Parse.pure_bind] at h
        | rw [Parse.pure_ok] at h
          obtain ⟨rfl, _⟩ := h
          cases hp

theorem listStep_reflect {α : Type} {close : String} {refuse : Token → ParseM Unit}
    {p q : ParseM α} {P : α → Prop}
    (hpq : ∀ s a s', p s = .ok a s' → P a → q s = .ok a s')
    {acc res : Array α} {s s' : ParseState} {again : Bool}
    (h : Parse.listStep close refuse p acc s = .ok (res, again) s')
    (hP : ∀ a ∈ res.toList, P a) :
    (∀ a ∈ acc.toList, P a) ∧ Parse.listStep close refuse q acc s = .ok (res, again) s' := by
  simp only [Parse.listStep] at h ⊢
  rw [Parse.bind_ok] at h
  obtain ⟨t, s₁, ht, h⟩ := h
  rw [Parse.bind_eq ht]
  by_cases hc : t.isPunct close = true
  · rw [if_pos hc] at h ⊢
    have he : res = acc := by
      have hh := h
      simp only [Parse.pure_ok, Prod.mk.injEq] at hh
      exact hh.1.1.symm
    exact ⟨by simpa [he] using hP, h⟩
  · rw [if_neg hc, Parse.pure_bind] at h ⊢
    rw [Parse.bind_ok] at h
    obtain ⟨_, s₂, h₂, h⟩ := h
    rw [Parse.bind_eq h₂]
    rw [Parse.bind_ok] at h
    obtain ⟨head, s₃, h₃, h⟩ := h
    rw [Parse.bind_eq h₃]
    rw [Parse.bind_ok] at h
    obtain ⟨a, s₄, ha, h⟩ := h
    have he : res = acc.push a := by
      have hh := h
      rw [Parse.diagnoseArrowDefault_ok, Parse.bind_ok] at hh
      obtain ⟨_, _, _, hh⟩ := hh
      repeat first
        | split at hh
        | rw [Parse.bind_ok] at hh
          obtain ⟨_, _, _, hh⟩ := hh
        | simp only [Parse.pure_ok, Prod.mk.injEq] at hh
          exact hh.1.1.symm
    have hPa : P a := hP a (by simp [he])
    refine ⟨fun x hx => hP x (by simp [he, hx]), ?_⟩
    rw [Parse.bind_eq (hpq _ _ _ ha hPa)]
    exact h

theorem iterate_listStep_reflect {α : Type} {close : String} {refuse : Token → ParseM Unit}
    {p q : ParseM α} {P : α → Prop}
    (hpq : ∀ s a s', p s = .ok a s' → P a → q s = .ok a s') :
    ∀ (fuel : Nat) (acc : Array α) (s s' : ParseState) (res : Array α),
      Parse.iterate fuel acc (Parse.listStep close refuse p) s = .ok res s' →
      (∀ a ∈ res.toList, P a) →
      (∀ a ∈ acc.toList, P a) ∧
        Parse.iterate fuel acc (Parse.listStep close refuse q) s = .ok res s'
  | 0, _, _, _, _, h, _ => by
    exact (Parse.failAt_ne_ok _ _ _ _ _ h).elim
  | n + 1, acc, s, s', res, h, hP => by
    rw [Parse.iterate_succ, Parse.bind_ok] at h
    obtain ⟨⟨acc', again⟩, s₁, hs, h⟩ := h
    cases again with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Parse.pure_ok] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨hacc, hq⟩ := listStep_reflect hpq hs hP
      exact ⟨hacc, by rw [Parse.iterate_false hq]⟩
    | true =>
      obtain ⟨hacc', hq⟩ := iterate_listStep_reflect hpq n acc' s₁ s' res h hP
      obtain ⟨hacc, hqs⟩ := listStep_reflect hpq hs hacc'
      exact ⟨hacc, by rw [Parse.iterate_true hqs]; exact hq⟩

/-- The two parameter readers agree whenever the callback reader gives only
named parameters. This holds on source tokens, without a printer premise. -/
theorem parseArrowParams_of_callbackParams {s s' : ParseState} {ps : List Param}
    (h : Parse.parseCallbackParams s = .ok ps s')
    (hp : ps.all (fun p => p.pattern.isNone) = true) :
    Parse.parseArrowParams s = .ok ps s' := by
  simp only [Parse.parseCallbackParams] at h
  simp only [Parse.parseArrowParams]
  rw [Parse.bind_eq (peek_self s)] at h ⊢
  by_cases hc : (s.rest[0]?.getD s.eof).isPunct "(" = true
  · simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Parse.pure_bind] at h ⊢
    rw [Parse.bind_ok] at h
    obtain ⟨_, s₁, hadv, h⟩ := h
    rw [Parse.bind_eq hadv]
    rw [Parse.bind_ok] at h
    obtain ⟨f, s₂, hb, h⟩ := h
    rw [Parse.bind_eq hb]
    rw [Parse.bind_ok] at h
    obtain ⟨items, s₃, hit, h⟩ := h
    have hitems : ∀ p ∈ items.toList, p.pattern = none := by
      have hh := h
      rw [Parse.bind_ok] at hh
      obtain ⟨_, _, _, hh⟩ := hh
      simp only [Parse.pure_ok] at hh
      obtain ⟨rfl, _⟩ := hh
      intro p hp'
      have := (List.all_eq_true.mp hp) p hp'
      simpa using this
    rw [Parse.bind_eq (iterate_listStep_reflect
      (fun _ _ _ h hp => parseParam_of_callbackParam h hp) _ _ _ _ _ hit hitems).2]
    exact h
  · have hc' : (s.rest[0]?.getD s.eof).isPunct "(" = false := by simpa using hc
    simp only [hc', Bool.not_false, ↓reduceIte] at h ⊢
    exact h

/-- A parsed block arrow classified as a local function makes the source
probe succeed, even when its source spans several lines. -/
theorem localArrowRest_of_arrow {fuel : Nat} {s s' : ParseState} {e : Expr}
    (h : Parse.parseArrow blk fuel s = .ok e s') (he : e.isLocalArrow = true) :
    (s.rest[0]?.getD s.eof).isPunct "(" = true ∧
      ∃ ps st, Parse.localArrowRest s = .ok (some (ps, none)) st := by
  cases fuel with
  | zero => exact (Parse.failAt_ne_ok _ _ _ _ _ h).elim
  | succ fuel =>
    simp only [Parse.parseArrow] at h
    rw [Parse.bind_eq (peek_self s), Parse.bind_ok] at h
    obtain ⟨ps, s₁, hps, h⟩ := h
    rw [Parse.bind_eq (peek_self s₁)] at h
    by_cases hc : (s₁.rest[0]?.getD s₁.eof).isPunct ":" = true
    · rw [if_pos hc] at h
      exact (fail_bind_ne_ok h).elim
    rw [if_neg hc, Parse.pure_bind] at h
    by_cases ha : (!(s₁.rest[0]?.getD s₁.eof).isPunct "=>") = true
    · rw [if_pos ha] at h
      exact (fail_bind_ne_ok h).elim
    rw [if_neg ha, Parse.pure_bind, Parse.bind_ok] at h
    obtain ⟨ar, s₂, har, h⟩ := h
    by_cases hn : ar.newlineBefore = true
    · rw [if_pos hn] at h
      exact (fail_bind_ne_ok h).elim
    rw [if_neg hn, Parse.pure_bind, Parse.bind_eq (peek_self s₂)] at h
    by_cases hb : (s₂.rest[0]?.getD s₂.eof).isPunct "{" = true
    · rw [if_pos hb, Parse.bind_ok] at h
      obtain ⟨_, s₂', hguard, h⟩ := h
      obtain ⟨hstate, _⟩ := Parse.refuseProbedBlockArrow_ok_iff.mp hguard
      subst s₂'
      rw [Parse.bind_ok] at h
      obtain ⟨body, s₃, hbody, h⟩ := h
      rw [Parse.bind_eq (Parse.spanFrom_eq _ _), Parse.pure_ok] at h
      obtain ⟨rfl, rfl⟩ := h
      simp only [Expr.isLocalArrow, Bool.and_eq_true] at he
      refine ⟨he.1, ps, s₂, ?_⟩
      simp only [Parse.localArrowRest]
      rw [Parse.bind_eq (parseArrowParams_of_callbackParams hps he.2),
        Parse.bind_eq (peek_self s₁), if_neg hc, Parse.pure_bind,
        Parse.bind_eq har, if_neg hn, Parse.pure_bind,
        Parse.bind_eq (peek_self s₂), if_pos hb, Parse.pure_bind]
      rfl
    · rw [if_neg hb, Parse.pure_bind, Parse.bind_ok] at h
      obtain ⟨body, s₃, hbody, h⟩ := h
      rw [Parse.bind_eq (Parse.spanFrom_eq _ _), Parse.pure_ok] at h
      obtain ⟨rfl, rfl⟩ := h
      simp [Expr.isLocalArrow] at he

theorem localArrowRest_of_assign {fuel : Nat} {s s' : ParseState} {e : Expr}
    (hC : ∀ f lhs st, Parse.parseConditional blk f s = .ok lhs st → lhs.isLocalArrow = false)
    (h : Parse.parseAssign blk fuel s = .ok e s') (he : e.isLocalArrow = true) :
    Parse.arrowStart (s.rest.map (·.kind)) = true ∧
      (s.rest[0]?.getD s.eof).isPunct "(" = true ∧
      ∃ ps st, Parse.localArrowRest s = .ok (some (ps, none)) st := by
  cases fuel with
  | zero => exact (Parse.failAt_ne_ok _ _ _ _ _ h).elim
  | succ fuel =>
    simp only [Parse.parseAssign] at h
    rw [Parse.bind_eq (show (get : ParseM ParseState) s = .ok s s from rfl),
      Parse.bind_eq (Parse.startsArrow_eq s)] at h
    by_cases hs : Parse.arrowStart (s.rest.map (·.kind)) = true
    · rw [if_pos hs, Parse.bind_ok] at h
      obtain ⟨a, st, ha, h⟩ := h
      rw [Parse.pure_ok] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨hs, localArrowRest_of_arrow ha he⟩
    rw [if_neg hs, Parse.pure_bind, Parse.bind_eq (peek_self s), Parse.bind_ok] at h
    obtain ⟨lhs, s₁, hlhs, h⟩ := h
    have hnot := hC _ _ _ hlhs
    rw [Parse.bind_eq (peek_self s₁)] at h
    split at h
    · rw [Parse.bind_ok] at h
      obtain ⟨_, _, hf, _⟩ := h
      rw [Parse.diagnoseArrowDefault_ok] at hf
      exact (Parse.failAt_ne_ok _ _ _ _ _ hf).elim
    rw [Parse.pure_bind, Parse.bind_ok] at h
    obtain ⟨op, s₂, hop, h⟩ := h
    cases op with
    | none =>
      rw [Parse.pure_ok] at h
      obtain ⟨rfl, rfl⟩ := h
      simp [hnot] at he
    | some ow =>
      obtain ⟨op, width⟩ := ow
      dsimp only at h
      split at h
      · rw [Parse.pure_bind] at h
        cases op <;> dsimp only at h <;>
          repeat first
            | rw [Parse.bind_ok] at h
              obtain ⟨_, _, _, h⟩ := h
            | rw [Parse.pure_bind] at h
            | rw [Parse.pure_ok] at h
              obtain ⟨rfl, _⟩ := h
              simp [Expr.isLocalArrow] at he
      · exact (fail_bind_ne_ok h).elim

/-- Whether an expression is an arrow function with a body in braces. -/
def Expr.isArrowBlock : Expr → Bool
  | .arrowBlock .. => true
  | _ => false

theorem Expr.isArrowBlock_erase (e : Expr) : e.erase.isArrowBlock = e.isArrowBlock := by
  cases e <;> rfl

/-- Where `localArrowRest` finds a `{`, `parseArrow` reads an arrow function
with a body in braces from the same state. -/
theorem localArrowRest_arrow {c : Nat} {s s₁ s₂ : ParseState} {e : Expr} {r : List Param × Option TypeExpr}
    (hp : (s.rest[0]?.getD s.eof).isPunct "(" = true)
    (ha : Parse.parseArrow blk c s = .ok e s₁) (hr : Parse.localArrowRest s = .ok (some r) s₂) :
    e.isLocalArrow = true := by
  cases c with
  | zero =>
    simp only [Parse.parseArrow, Parse.outOfFuel] at ha
    rw [Parse.bind_ok] at ha
    obtain ⟨_, _, _, ha⟩ := ha
    exact (Parse.failAt_ne_ok _ _ _ _ _ ha).elim
  | succ c =>
  simp only [Parse.parseArrow] at ha
  rw [Parse.bind_eq (peek_self s)] at ha
  simp only [Parse.localArrowRest] at hr
  rw [Parse.bind_ok] at hr
  obtain ⟨ps, t₁, hps, hr⟩ := hr
  have hall := parseArrowParams_pattern_none hps
  rw [Parse.bind_eq (parseCallbackParams_of_arrowParams hps), Parse.bind_eq (peek_self t₁)] at ha
  rw [Parse.bind_eq (peek_self t₁)] at hr
  by_cases hc : (t₁.rest[0]?.getD t₁.eof).isPunct ":" = true
  · rw [if_pos hc] at ha
    exact (fail_bind_ne_ok ha).elim
  rw [if_neg hc] at ha hr
  simp only [Parse.pure_bind] at ha hr
  rw [Parse.bind_ok] at hr
  obtain ⟨arrow, t₂, harr, hr⟩ := hr
  have har : (t₁.rest[0]?.getD t₁.eof).isPunct "=>" = true := by
    simp only [Parse.expectPunct] at harr
    rw [Parse.bind_eq (peek_self t₁)] at harr
    by_cases h : (t₁.rest[0]?.getD t₁.eof).isPunct "=>" = true
    · exact h
    · rw [if_neg h] at harr; exact absurd harr (Parse.unexpected_ne_ok _ _ _ _ _)
  rw [if_neg (by simp [har]), Parse.pure_bind, Parse.bind_eq harr] at ha
  by_cases hn : arrow.newlineBefore = true
  · rw [if_pos hn] at hr
    simp at hr
  rw [if_neg hn, Parse.pure_bind, Parse.bind_eq (peek_self t₂)] at ha
  simp only [hn, Bool.false_eq_true, ↓reduceIte, Parse.pure_bind, Parse.bind_eq (peek_self t₂)] at hr
  by_cases hb : (t₂.rest[0]?.getD t₂.eof).isPunct "{" = true
  · rw [if_pos hb, Parse.bind_ok] at ha
    obtain ⟨_, _, _, ha⟩ := ha
    rw [Parse.bind_ok] at ha
    obtain ⟨_, _, _, ha⟩ := ha
    cases ha
    simp [Expr.isLocalArrow, hp, hall]
  · simp [hb] at hr


theorem startsArrow_self (s : ParseState) :
    Parse.startsArrow s = .ok (Parse.arrowStart (s.rest.map (·.kind))) s := by
  exact Parse.startsArrow_eq s

/-- Where an arrow function starts, `parseAssign` reads it with `parseArrow`,
so where `localArrowRest` finds a `{`, it reads a body in braces. -/
theorem localArrowRest_assign {b : Nat} {s s₁ s₂ : ParseState} {e : Expr} {r : List Param × Option TypeExpr}
    (hp : (s.rest[0]?.getD s.eof).isPunct "(" = true)
    (hst : Parse.arrowStart (s.rest.map (·.kind)) = true)
    (ha : Parse.parseAssign blk b s = .ok e s₁) (hr : Parse.localArrowRest s = .ok (some r) s₂) :
    e.isLocalArrow = true := by
  cases b with
  | zero =>
    simp only [Parse.parseAssign, Parse.outOfFuel] at ha
    rw [Parse.bind_ok] at ha
    obtain ⟨_, _, _, ha⟩ := ha
    exact (Parse.failAt_ne_ok _ _ _ _ _ ha).elim
  | succ b =>
  simp only [Parse.parseAssign] at ha
  rw [Parse.bind_eq (show (get : ParseM ParseState) s = .ok s s from rfl)] at ha
  rw [Parse.bind_eq (startsArrow_self s), if_pos hst, Parse.bind_ok] at ha
  obtain ⟨e', s', ha', ha⟩ := ha
  cases ha
  exact localArrowRest_arrow hp ha' hr

/-- The local-function probe cannot succeed on a canonical variable
declaration. The predicate includes the declaration kind, annotation,
parentheses and parameter patterns that the probe checks. -/
theorem localArrowHeadTry_decl {s s₁ s₂ : ParseState} {d : VarDecl} {h : String × List Param × Option TypeExpr}
    (hd : Parse.parseDeclaration blk s = .ok d s₁) (hne : d.isLocalArrow s.inFunction = false)
    (hh : Parse.localArrowHeadTry s = .ok (some h) s₂) : False := by
  simp only [Parse.localArrowHeadTry] at hh
  have hg : (get : ParseM ParseState) s = .ok s s := rfl
  rw [Parse.bind_eq hg] at hh
  by_cases hf : s.inFunction = true
  rotate_left
  · rw [if_neg hf] at hh; simp at hh
  rw [if_pos hf, Parse.pure_bind, Parse.bind_ok] at hh
  obtain ⟨t, s₃, hadv, hh⟩ := hh
  by_cases hk : t.isKeyword "const" = true
  rotate_left
  · rw [if_neg hk] at hh; simp at hh
  rw [if_pos hk, Parse.pure_bind, Parse.bind_ok] at hh
  obtain ⟨name, s₄, hname, hh⟩ := hh
  rw [Parse.bind_eq (peek_self s₄)] at hh
  by_cases he : (s₄.rest[0]?.getD s₄.eof).isPunct "=" = true
  rotate_left
  · rw [if_neg he] at hh; simp at hh
  rw [if_pos he, Parse.pure_bind, Parse.bind_ok] at hh
  obtain ⟨_, s₅, hadv₂, hh⟩ := hh
  rw [Parse.bind_eq (peek_self s₅), Parse.bind_eq (startsArrow_self s₅)] at hh
  by_cases hst : ((s₅.rest[0]?.getD s₅.eof).isPunct "(" && Parse.arrowStart (s₅.rest.map (·.kind))) = true
  rotate_left
  · rw [if_neg hst] at hh; simp at hh
  rw [if_pos hst, Parse.pure_bind, Parse.bind_ok] at hh
  obtain ⟨res, s₆, hrest, hh⟩ := hh
  cases res with
  | none => simp at hh
  | some r =>
  simp only [Parse.parseDeclaration] at hd
  rw [Parse.bind_eq hadv, Parse.bind_eq (peek_self s₃)] at hd
  by_cases hb : ((s₃.rest[0]?.getD s₃.eof).isPunct "[" || (s₃.rest[0]?.getD s₃.eof).isPunct "{") = true
  · rw [if_pos hb] at hd
    exact fail_bind_ne_ok hd
  rw [if_neg hb, Parse.pure_bind, Parse.bind_eq hname, Parse.bind_eq (peek_self s₄)] at hd
  have hcol : ¬ ((s₄.rest[0]?.getD s₄.eof).isPunct ":" = true) := by
    have : (s₄.rest[0]?.getD s₄.eof).kind = .punct "=" := by simpa [Token.isPunct] using he
    simp [Token.isPunct, this]
  rw [if_neg hcol, Parse.pure_bind, Parse.bind_eq (peek_self s₄), if_pos he, Parse.bind_eq hadv₂,
    Parse.bind_eq (Parse.budget_eq _), Parse.bind_ok] at hd
  obtain ⟨e, s₇, hae, hd⟩ := hd
  simp only [Bool.and_eq_true] at hst
  have heLocal := localArrowRest_assign hst.1 hst.2 hae hrest
  rw [Parse.pure_bind, Parse.bind_eq (peek_self s₇)] at hd
  split at hd
  · exact fail_bind_ne_ok hd
  rw [Parse.pure_bind] at hd
  split at hd
  · exact fail_bind_ne_ok hd
  rw [Parse.pure_bind] at hd
  cases hd
  simp [VarDecl.isLocalArrow, hf, heLocal] at hne

/-- A successful local-function probe classifies the declaration by the
same predicate that statement well-formedness excludes. -/
theorem localArrowHeadTry_decl_isLocalArrow {s s₁ s₂ : ParseState} {d : VarDecl}
    {h : String × List Param × Option TypeExpr}
    (hd : Parse.parseDeclaration blk s = .ok d s₁)
    (hh : Parse.localArrowHeadTry s = .ok (some h) s₂) :
    d.isLocalArrow s.inFunction = true := by
  cases he : d.isLocalArrow s.inFunction with
  | false => exact (localArrowHeadTry_decl hd he hh).elim
  | true => rfl

/-- The local-function probe reads a printed parenthesized arrow head with
named parameters and stops before its opening brace. -/
theorem localArrowHeadTry_reads {T : Edition} (name : String) (ps : List Param)
    (hname : exprName name = true) (hps : ∀ p ∈ ps, p.wf = true)
    (hopt : ∀ p ∈ ps, p.optional = false)
    (s : ParseState) (ts rest : List Token) (lb : Token)
    (hT : s.target = T) (hP : s.blockArrowProbes = []) (hfn : s.inFunction = true)
    (hs : s.rest = ts ++ lb :: rest) (hl : s.left = s.rest.length)
    (ht : Touching ts (keywordWord "const" :: identWord name :: punctWord "=" ::
      (enclose "(" ")" (ps.map Param.words) ++ [punctWord "=>"])))
    (hn : GtOK ts) (hlb : lb.kind = .punct "{") :
    ∃ ps' s', Parse.localArrowHeadTry s = .ok (some (name, ps', none)) s' ∧
      ps'.map Param.erase = ps.map Param.erase ∧ Leaves s s' (lb :: rest) := by
  obtain ⟨kw, ts₁, rfl, hkw, ht₁⟩ := Touching.cons_one (by simpa [keywordWord] using ht)
  obtain ⟨nm, ts₂, rfl, hnm, ht₂⟩ := Touching.cons_one (by simpa [identWord] using ht₁)
  obtain ⟨eq, ts₃, rfl, heq, ht₃⟩ := Touching.cons_one (by simpa [punctWord] using ht₂)
  obtain ⟨pts, ats, rfl, hpts, hats, hflag⟩ := Touching.junction ht₃
    (WordsEnd.enclosed (a := []) "(" ")" (ps.map Param.words)) (by simp)
  obtain ⟨ar, ats', rfl, har, hats'⟩ := Touching.cons_one hats
  simp [Touching] at hats'; subst ats'
  have har' : ar.newlineBefore = false := hflag ar rfl
  have hstart : Parse.arrowStart ((pts ++ ar :: lb :: rest).map (·.kind)) = true := by
    have hpw : ps.map Param.bindingWords = ps.map Param.words := List.map_congr_left fun p hp => by
      have hw := hps p hp
      have hpat : p.pattern = none := by
        cases he : p.pattern <;> simp_all [Param.wf]
      simp [Param.bindingWords, hpat]
    have h := arrowStart_params true ps [.punct "{"] (rest.map (·.kind)) hopt
    simpa [List.map_append, hpts.kinds, arrowParams, hpw, har, hlb] using h
  obtain ⟨lp, its, rp, rfl, hlp, hits, hrp⟩ := Touching.enclosed hpts
  have hs' : s.rest = kw :: nm :: eq :: lp :: (its ++ rp :: ar :: lb :: rest) := by
    simpa [List.append_assoc] using hs
  let s₁ := past s kw (nm :: eq :: lp :: (its ++ rp :: ar :: lb :: rest))
  let s₂ := past s₁ nm (eq :: lp :: (its ++ rp :: ar :: lb :: rest))
  let s₃ := past s₂ eq (lp :: (its ++ rp :: ar :: lb :: rest))
  have hl₁ : s₁.left = s₁.rest.length := by simp [s₁, hl, hs']
  have hl₂ : s₂.left = s₂.rest.length := by simp [s₂, s₁, hl, hs']
  have hl₃ : s₃.left = s₃.rest.length := by simp [s₃, s₂, s₁, hl, hs']
  have hn' : GtOK its := GtOK.sub (a := [kw, nm, eq, lp]) (c := [rp, ar]) (by simpa using hn)
  obtain ⟨ps', s₄, hpp, hep, hL₄⟩ := parseArrowParams_reads ps hps hopt s₃ lp rp its (ar :: lb :: rest)
    hT hP rfl hl₃ hlp hrp hits hn' (by simp)
  have hs₄ : s₄.rest = ar :: lb :: rest := hL₄.rest_eq
  have hl₄ : s₄.left = s₄.rest.length := by rw [hL₄.left_eq, hL₄.rest_eq]
  let s₅ := past s₄ ar (lb :: rest)
  have hrn : Parse.readName s₁ = .ok name s₂ := by
    apply readName_ok rfl hnm
    simpa [exprName] using hname
  have hrest : Parse.localArrowRest s₃ = .ok (some (ps', none)) s₅ := by
    simp only [Parse.localArrowRest]
    rw [Parse.bind_eq hpp, Parse.bind_eq (Parse.peek_eq hs₄)]
    rw [if_neg (by simp [Token.isPunct, har]), Parse.pure_bind]
    rw [Parse.bind_eq (Parse.expectPunct_ok hs₄ (by simp) har)]
    rw [if_neg (by simp [har']), Parse.pure_bind, Parse.bind_eq (Parse.peek_eq (s := s₅) rfl)]
    rw [if_pos (by simp [Token.isPunct, hlb]), Parse.pure_bind]
    rfl
  refine ⟨ps', s₅, ?_, hep,
    leaves_trans (leaves_advance hs' hl) (leaves_trans (leaves_advance (s := s₁) rfl hl₁)
      (leaves_trans (leaves_advance (s := s₂) rfl hl₂)
        (leaves_trans hL₄ (leaves_advance hs₄ hl₄))))⟩
  simp only [Parse.localArrowHeadTry]
  rw [Parse.bind_eq (show (get : ParseM ParseState) s = .ok s s from rfl)]
  rw [if_pos hfn, Parse.pure_bind, Parse.bind_eq (Parse.advance_eq hs')]
  rw [if_pos (by simp [Token.isKeyword, hkw]), Parse.pure_bind, Parse.bind_eq hrn,
    Parse.bind_eq (Parse.peek_eq (s := s₂) rfl)]
  rw [if_pos (by simp [Token.isPunct, heq]), Parse.pure_bind,
    Parse.bind_eq (Parse.discard_eq (Parse.advance_eq (s := s₂) rfl)),
    Parse.bind_eq (Parse.peek_eq (s := s₃) rfl), Parse.bind_eq (startsArrow_self s₃)]
  rw [if_pos (by simpa [Token.isPunct, hlp, s₃, List.append_assoc] using hstart), Parse.pure_bind, Parse.bind_eq hrest]
  rfl

/-- Every printed well-formed declaration classified as a local arrow makes
the local-function probe succeed. -/
theorem localArrowHeadTry_printed {T : Edition} (d : VarDecl) (hw : d.wf T = true)
    (s : ParseState) (ts rest : List Token) (hT : s.target = T) (hP : s.blockArrowProbes = [])
    (hs : s.rest = ts ++ rest) (hl : s.left = s.rest.length)
    (ht : Touching ts d.words) (hn : GtOK ts) (hc : d.isLocalArrow s.inFunction = true) :
    ∃ head s', Parse.localArrowHeadTry s = .ok (some head) s' := by
  obtain ⟨kind, name, ty, init⟩ := d
  cases kind <;> cases ty <;> cases init <;>
    simp only [VarDecl.isLocalArrow, Bool.false_eq_true] at hc
  all_goals try contradiction
  rename_i e
  cases e <;> simp only [Expr.isLocalArrow, Bool.and_false, Bool.false_eq_true] at hc
  all_goals try contradiction
  rename_i sp parens ps body
  obtain ⟨hfn, hc⟩ := Bool.and_eq_true_iff.mp hc
  obtain ⟨rfl, hnamed⟩ := Bool.and_eq_true_iff.mp hc
  simp only [VarDecl.wf, Expr.wfAt, Bool.true_or, Bool.true_and, Bool.and_eq_true] at hw
  have hname := hw.1.1
  have hall := hw.2.1.1.1
  have hblock := hw.2.1.1.2
  have hps : ∀ p ∈ ps, p.wf = true := by
    intro p hp
    have ha : p.arrowWf = true := List.all_eq_true.mp hall p hp
    have hpnone : p.pattern = none := by
      have hh := List.all_eq_true.mp hnamed p hp
      cases he : p.pattern <;> simp_all
    simp only [Param.arrowWf, hpnone, Bool.and_eq_true] at ha
    exact ha.2
  have hopt : ∀ p ∈ ps, p.optional = false := by
    intro p hp
    have ha := List.all_eq_true.mp hall p hp
    simp only [Param.arrowWf, Bool.and_eq_true, Bool.not_eq_true'] at ha
    exact ha.1
  cases body <;> simp only [Stmt.isBlock, Bool.false_eq_true] at hblock
  all_goals try contradiction
  rename_i bsp bs
  have hpw : ps.map Param.bindingWords = ps.map Param.words := List.map_congr_left fun p hp => by
    have hh := List.all_eq_true.mp hnamed p hp
    have hpnone : p.pattern = none := by cases he : p.pattern <;> simp_all
    simp [Param.bindingWords, hpnone]
  have ht' : Touching ts
      ((keywordWord "const" :: identWord name :: punctWord "=" ::
        (enclose "(" ")" (ps.map Param.words) ++ [punctWord "=>"])) ++
        ((Stmt.block bsp bs).blockWords ++ [punctWord ";"])) := by
    simpa [VarDecl.words, VarKind.word, typeAnnotation, Expr.words, arrowParams, hpw,
      List.append_assoc] using ht
  obtain ⟨headts, bts, rfl, hhead, hbody⟩ := Touching.append_split ht'
  obtain ⟨lb, bts', rfl, hlb, _⟩ := Touching.cons_one (by
    simpa [Stmt.blockWords, punctWord, List.append_assoc] using hbody)
  obtain ⟨ps', s', hh, _⟩ := localArrowHeadTry_reads name ps hname hps hopt s headts (bts' ++ rest) lb
    hT hP hfn (by simpa [List.append_assoc] using hs) hl hhead (GtOK.left hn) hlb
  exact ⟨(name, ps', none), s', hh⟩

/-- On printed well-formed declarations, the probe and the canonicality
predicate agree whenever the declaration reader returns the printed tree
apart from spans. -/
theorem localArrowHeadTry_printed_iff {T : Edition} (d : VarDecl) (hw : d.wf T = true)
    (s : ParseState) (ts rest : List Token) (hT : s.target = T) (hP : s.blockArrowProbes = [])
    (hs : s.rest = ts ++ rest) (hl : s.left = s.rest.length)
    (ht : Touching ts d.words) (hn : GtOK ts)
    {d' : VarDecl} {s₁ : ParseState} (hd : Parse.parseDeclaration blk s = .ok d' s₁)
    (he : d'.erase = d.erase) :
    (∃ head s', Parse.localArrowHeadTry s = .ok (some head) s') ↔ d.isLocalArrow s.inFunction = true := by
  constructor
  · rintro ⟨head, s', hh⟩
    have hc := localArrowHeadTry_decl_isLocalArrow hd hh
    rw [← VarDecl.isLocalArrow_erase, he, VarDecl.isLocalArrow_erase] at hc
    exact hc
  · exact localArrowHeadTry_printed d hw s ts rest hT hP hs hl ht hn

/-- So where a declaration of a variable reads, `localArrowHead` gives
nothing and keeps the state. -/
theorem localArrowHead_decl {s s₁ : ParseState} {d : VarDecl} (hd : Parse.parseDeclaration blk s = .ok d s₁)
    (hne : d.isLocalArrow s.inFunction = false) :
    Parse.localArrowHead s = .ok none s := by
  simp only [Parse.localArrowHead]
  split
  · rename_i hh
    have hc := localArrowHeadTry_decl_isLocalArrow hd hh
    simp [hne] at hc
  · rfl

/-- A declaration of a variable. -/
theorem stmt_varDecl {T : Edition} {fn loop : Bool} (f : Nat) (hB : BlocksRead T f depth) (sp : Span) (d : VarDecl)
    (hw : (Stmt.varDecl sp d).wf T fn loop = true) (hdepth : d.blockDepth ≤ depth) :
    ReadsS T fn loop (Parse.parseStatement (f + 1)) (.varDecl sp d) := by
  intro s ts rest hT hP hF _ hs hl ht hr _
  simp only [Stmt.wf, Bool.and_eq_true, Bool.not_eq_true'] at hw
  obtain ⟨hw, hc⟩ := hw
  simp only [Stmt.wordLines, Stmt.lines, List.map_cons, List.map_nil] at ht
  obtain ⟨h1, hn⟩ := Laid.one ht
  obtain ⟨d', s', hp, hd', hL⟩ :=
    parseVarDecl_reads (blk := Parse.inFunctionBody (Parse.parseBlock f)) hB d hw hdepth s ts rest hT hP hs hl h1 hn hr
  have hdecl : ∃ s₀, Parse.parseDeclaration (Parse.inFunctionBody (Parse.parseBlock f)) s = .ok d' s₀ := by
    simp only [Parse.parseVarDecl] at hp
    rw [Parse.bind_eq (show (get : ParseM ParseState) s = .ok s s from rfl)] at hp
    rw [Parse.bind_ok] at hp
    obtain ⟨d₀, s₀, h₀, hp⟩ := hp
    rw [Parse.bind_ok] at hp
    obtain ⟨_, _, _, hp⟩ := hp
    cases hp
    exact ⟨s₀, h₀⟩
  obtain ⟨s₀, hd₀⟩ := hdecl
  have hne : d'.isLocalArrow s.inFunction = false := by
    rw [hF, ← VarDecl.isLocalArrow_erase, hd', VarDecl.isLocalArrow_erase]
    exact hc
  have h1' := h1
  simp only [VarDecl.words, VarKind.word_eq] at h1'
  obtain ⟨kw, ts', rfl, hkw, h2⟩ := Touching.cons_one (by simpa using h1')
  obtain ⟨nm, ts'', rfl, hnm, _⟩ := Touching.cons_one (by simpa [identWord] using h2)
  have hs' : s.rest = kw :: nm :: (ts'' ++ rest) := by simpa using hs
  -- A name follows the keyword, so the statement is not a destructuring.
  have hnb : ¬ ((s.rest[1]?.getD s.eof).isPunct "[" = true) := by simp [hs', Token.isPunct, hnm]
  have hno : ¬ ((s.rest[1]?.getD s.eof).isPunct "{" = true) := by simp [hs', Token.isPunct, hnm]
  refine ⟨.varDecl ⟨kw.span.start, s'.lastStop⟩ d', s', ?_, by simp [Stmt.erase, hd'], hL⟩
  simp only [Parse.parseStatement]
  rw [Parse.bind_eq (Parse.peek_eq hs')]
  rcases hk : d.kind <;> rw [hk] at hkw <;> simp only [VarKind.token] at hkw <;> simp only [hkw] <;>
    rw [Parse.bind_eq (Parse.peekAt_rest _ _), if_neg hnb,
      Parse.bind_eq (Parse.peekAt_rest _ _), if_neg hno] <;> simp only [Parse.parseDeclStatement] <;>
    rw [Parse.bind_eq (localArrowHead_decl hd₀ hne)] <;>
    simp only [] <;> rw [Parse.bind_eq hp, Parse.bind_eq (Parse.spanFrom_eq _ _)] <;>
    rfl

/-- The type of a destructuring, if it has one, which the `=` follows. -/
theorem readAnnotation_reads (type : Option TypeExpr) (hw : (match type with | some t => t.wf | none => true) = true)
    (s : ParseState) (ts : List Token) (u : Token) (rest : List Token) (hs : s.rest = ts ++ u :: rest)
    (hl : s.left = s.rest.length) (ht : Touching ts (typeAnnotation type))
    (hu : u.kind = .punct "=") :
    ∃ type' s', Parse.readAnnotation s = .ok type' s' ∧ type'.map TypeExpr.erase = type.map TypeExpr.erase ∧
      Leaves s s' (u :: rest) := by
  cases type with
  | none =>
    simp [typeAnnotation, Touching] at ht; subst ht
    have hs' : s.rest = u :: rest := by simpa using hs
    refine ⟨none, s, ?_, rfl, Leaves.refl hs' (by simp [hl, hs'])⟩
    simp only [Parse.readAnnotation]
    rw [Parse.bind_eq (Parse.peek_eq hs')]
    rw [if_pos (show (!u.isPunct ":") = true by simp [Token.isPunct, hu])]
    rfl
  | some t =>
    simp only at hw
    simp only [typeAnnotation] at ht
    obtain ⟨colon, tts, rfl, hcolon, htt, htf⟩ := Touching.cons_one' (by simpa [punctWord] using ht)
      (fun w hw he => t.no_lineBreak (he ▸ List.mem_of_mem_head? hw))
    have hs' : s.rest = colon :: (tts ++ u :: rest) := by simpa using hs
    let s₁ := past s colon (tts ++ u :: rest)
    have hl₁ : s₁.left = s₁.rest.length := by simp [s₁, hl, hs']
    obtain ⟨t', s₂, hpt, het, hL₂⟩ := parseType_budget t hw s₁ tts (u :: rest) rfl hl₁ htt.kinds
      (Touching.noBreak_all htt (fun w hw he => t.no_lineBreak (he ▸ hw)) htf)
      (by simp) (followsType_eq_semi (.inl hu))
    refine ⟨some t', s₂, ?_, by simp [het], leaves_trans (leaves_advance hs' hl) hL₂⟩
    simp only [Parse.readAnnotation]
    rw [Parse.bind_eq (Parse.peek_eq hs')]
    rw [if_neg (show ¬ ((!colon.isPunct ":") = true) by simp [Token.isPunct, hcolon]), Parse.pure_bind]
    rw [Parse.bind_eq (Parse.discard_eq (Parse.advance_cons hs' (by simp))), Parse.bind_eq (Parse.budget_eq _),
      Parse.bind_eq hpt]
    rfl

/-- `const [a, , ...r]: T = e;`, which `parseStatement` hands to
`parseDestructure`. -/
theorem parseDestructure_reads {T : Edition} (hB : ArrowBlocksRead blk T depth) (start : Pos) (kind : VarKind) (p : ArrayPattern)
    (type : Option TypeExpr) (init : Expr) (hp : p.wf = true)
    (htw : (match type with | some t => t.wf | none => true) = true) (he : init.wfAt T .assign = true)
    (ha : init.afterOK [(.punct ";", false)] = true) (hdepth : init.blockDepth ≤ depth)
    (s : ParseState) (ts rest : List Token) (hT : s.target = T) (hP : s.blockArrowProbes = [])
    (hs : s.rest = ts ++ rest) (hl : s.left = s.rest.length) (ht : Touching ts (destructureWords kind p type init))
    (hn : GtOK ts) (hr : rest ≠ []) :
    ∃ type' init' s', Parse.parseDestructure blk start s = .ok (.destructure ⟨start, s'.lastStop⟩ kind p type' init') s' ∧
      type'.map TypeExpr.erase = type.map TypeExpr.erase ∧ init'.erase = init.erase ∧ Leaves s s' rest := by
  simp only [destructureWords, VarKind.word_eq] at ht
  obtain ⟨kw, ts₁, rfl, hkw, h₁⟩ := Touching.cons_one (by simpa using ht)
  obtain ⟨pts, ts₂, rfl, hpt, h₂⟩ := Touching.append_split h₁
  rw [ArrayPattern.words_open] at hpt
  obtain ⟨lb, pts', rfl, -, hpt'⟩ := Touching.cons_one hpt
  obtain ⟨tts, ts₃, rfl, htt, h₃⟩ := Touching.append_split h₂
  obtain ⟨eq, ts₄, rfl, heq, h₄⟩ := Touching.cons_one (by simpa [punctWord] using h₃)
  obtain ⟨ets, ts₅, rfl, het, h₅⟩ := Touching.append_split h₄
  obtain ⟨semi, ts₆, rfl, hsemi, h₆⟩ := Touching.cons_one (by simpa [punctWord] using h₅)
  simp [Touching] at h₆; subst h₆
  have hs' : s.rest = kw :: lb :: (pts' ++ (tts ++ eq :: (ets ++ semi :: rest))) := by simpa using hs
  let s₁ := past s kw (lb :: (pts' ++ (tts ++ eq :: (ets ++ semi :: rest))))
  have hl₁ : s₁.left = s₁.rest.length := by simp [s₁, hl, hs']
  obtain ⟨s₅, hrp, hL₅⟩ := readPattern_reads p hp s₁ lb pts' (tts ++ eq :: (ets ++ semi :: rest)) rfl hl₁
    (by simp) hpt'
  have hl₅ : s₅.left = s₅.rest.length := by rw [hL₅.left_eq, hL₅.rest_eq]
  obtain ⟨type', s₆, hty, hte, hL₆⟩ := readAnnotation_reads type htw s₅ tts eq (ets ++ semi :: rest)
    hL₅.rest_eq hl₅ htt heq
  have hs₆ : s₆.rest = eq :: (ets ++ semi :: rest) := hL₆.rest_eq
  have hl₆ : s₆.left = s₆.rest.length := by rw [hL₆.left_eq, hL₆.rest_eq]
  let s₇ := past s₆ eq (ets ++ semi :: rest)
  have hl₇ : s₇.left = s₇.rest.length := by simp [s₇, hl₆, hs₆]
  have hT₇ : s₇.target = T := by simp [s₇, hL₆.target_eq, hL₅.target_eq, s₁, hT]
  obtain ⟨init', s₈, hpe, hie, hL₈⟩ := parseAssign_budget init he hB hdepth s₇ ets (semi :: rest) hT₇
    (hL₆.probes_eq.trans (hL₅.probes_eq.trans hP)) rfl hl₇ het
    hn.tail.tail.right.right.tail.left (by simp)
    (endsAssign_separator hsemi (by simp [separators])) (afterOK_semicolon_seen ha hsemi _)
  have hs₈ : s₈.rest = semi :: rest := hL₈.rest_eq
  let s₉ : ParseState := { s₈ with rest := rest, left := s₈.left - 1, lastStop := semi.span.stop }
  refine ⟨type', init', s₉, ?_, hte, hie, ?_⟩
  · simp only [Parse.parseDestructure]
    rw [Parse.bind_eq (Parse.advance_eq hs'), Parse.bind_eq hrp,
      Parse.bind_eq hty, Parse.bind_eq (Parse.peek_eq hs₆),
      if_pos (show eq.isPunct "=" = true by simp [Token.isPunct, heq]), Parse.pure_bind,
      Parse.bind_eq (Parse.discard_eq (Parse.advance_cons hs₆ (by simp))), Parse.bind_eq (Parse.budget_eq _),
      Parse.bind_eq hpe, Parse.bind_eq (Parse.peek_eq hs₈),
      Parse.ite_guard (fun h => by simp [Token.isPunct, hsemi] at h),
      Parse.bind_eq (endStatement_semi hs₈ hr hsemi), Parse.bind_eq (Parse.spanFrom_eq _ _)]
    cases kind <;> simp [s₉, hkw, VarKind.token, Token.isKeyword, pure, EStateM.pure]
  · exact leaves_trans (leaves_advance hs' hl) (leaves_trans hL₅ (leaves_trans hL₆
      (leaves_trans (leaves_advance hs₆ hl₆) (leaves_trans hL₈ (leaves_advance hs₈ (by rw [hL₈.left_eq, hs₈]))))))

/-- An array destructuring. -/
theorem stmt_destructure {T : Edition} {fn loop : Bool} (f : Nat) (hB : BlocksRead T f depth) (sp : Span) (kind : VarKind) (p : ArrayPattern)
    (type : Option TypeExpr) (init : Expr) (hw : (Stmt.destructure sp kind p type init).wf T fn loop = true)
    (hdepth : init.blockDepth ≤ depth) :
    ReadsS T fn loop (Parse.parseStatement (f + 1)) (.destructure sp kind p type init) := by
  intro s ts rest hT hP _ _ hs hl ht hr _
  have hw : ((p.wf = true ∧ type.elim true TypeExpr.wf = true) ∧
      init.wfAt T .assign = true) ∧ init.afterOK [(.punct ";", false)] = true := by
    cases type <;> simpa only [Stmt.wf, Option.elim, Bool.and_eq_true] using hw
  obtain ⟨⟨⟨hp, htw⟩, he⟩, ha⟩ := hw
  simp only [Stmt.wordLines, Stmt.lines, List.map_cons, List.map_nil] at ht
  obtain ⟨h1, hn⟩ := Laid.one ht
  have h1' := h1
  simp only [destructureWords, VarKind.word_eq] at h1'
  obtain ⟨kw, ts', rfl, hkw, h2⟩ := Touching.cons_one (by simpa using h1')
  obtain ⟨pts, ts'', rfl, hpt, _⟩ := Touching.append_split h2
  rw [ArrayPattern.words_open] at hpt
  obtain ⟨lb, pts', rfl, hlb, _⟩ := Touching.cons_one hpt
  have hs' : s.rest = kw :: lb :: (pts' ++ (ts'' ++ rest)) := by simpa using hs
  -- A `[` after the keyword starts a destructuring.
  have hb : (s.rest[1]?.getD s.eof).isPunct "[" = true := by simp [hs', Token.isPunct, hlb]
  obtain ⟨type', init', s', hp', hte, hie, hL⟩ := parseDestructure_reads hB kw.span.start kind p type init hp
    (by cases type with
        | none => rfl
        | some t => simpa only [Option.elim] using htw) he ha hdepth
    s _ rest hT hP hs hl h1 hn hr
  refine ⟨.destructure ⟨kw.span.start, s'.lastStop⟩ kind p type' init', s', ?_, by simp [Stmt.erase, hte, hie], hL⟩
  simp only [Parse.parseStatement]
  rw [Parse.bind_eq (Parse.peek_eq hs')]
  cases kind <;> simp only [VarKind.token] at hkw <;> simp only [hkw] <;>
    rw [Parse.bind_eq (Parse.peekAt_rest _ _), if_pos hb] <;> exact hp'



theorem parseObjectDestructure_reads {T : Edition} (hB : ArrowBlocksRead blk T depth) (start : Pos) (kind : VarKind) (p : Expr)
    (type : Option TypeExpr) (init : Expr) (hp : p.isObjectPattern = true) (hpw : p.wfAt T .primary = true)
    (htw : (match type with | some t => t.wf | none => true) = true) (he : init.wfAt T .assign = true)
    (ha : init.afterOK [(.punct ";", false)] = true) (hdepth : max p.blockDepth init.blockDepth ≤ depth)
    (s : ParseState) (ts rest : List Token) (hT : s.target = T) (hP : s.blockArrowProbes = [])
    (hs : s.rest = ts ++ rest) (hl : s.left = s.rest.length)
    (ht : Touching ts (objectDestructureWords kind p type init))
    (hn : GtOK ts) (hr : rest ≠ []) :
    ∃ p' type' init' s', Parse.parseObjectDestructure blk start s =
        .ok (.objectDestructure ⟨start, s'.lastStop⟩ kind p' type' init') s' ∧
      p'.erase = p.erase ∧ type'.map TypeExpr.erase = type.map TypeExpr.erase ∧
      init'.erase = init.erase ∧ Leaves s s' rest := by
  simp only [objectDestructureWords, VarKind.word_eq] at ht
  obtain ⟨kw, ts₁, rfl, hkw, h₁⟩ := Touching.cons_one (by simpa using ht)
  obtain ⟨pts, ts₂, rfl, hpt, h₂⟩ := Touching.append_split h₁
  obtain ⟨tts, ts₃, rfl, htt, h₃⟩ := Touching.append_split h₂
  obtain ⟨eq, ts₄, rfl, heq, h₄⟩ := Touching.cons_one (by simpa [punctWord] using h₃)
  obtain ⟨ets, ts₅, rfl, het, h₅⟩ := Touching.append_split h₄
  obtain ⟨semi, ts₆, rfl, hsemi, h₆⟩ := Touching.cons_one (by simpa [punctWord] using h₅)
  simp [Touching] at h₆; subst h₆
  have hs' : s.rest = kw :: (pts ++ (tts ++ eq :: (ets ++ semi :: rest))) := by simpa using hs
  let s₁ := past s kw (pts ++ (tts ++ eq :: (ets ++ semi :: rest)))
  have hl₁ : s₁.left = s₁.rest.length := by simp [s₁, hl, hs']
  obtain ⟨p', s₅, hrp, hpe, hL₅⟩ := parseObjectPattern_budget p hp hpw hB (by omega)
    s₁ pts (tts ++ eq :: (ets ++ semi :: rest)) (by simpa [s₁] using hT) hP rfl hl₁ hpt
    hn.tail.left (by simp)
  have hp' : p'.isObjectPattern = true := by
    rw [← Expr.isObjectPattern_erase p', hpe, Expr.isObjectPattern_erase p, hp]
  have hl₅ : s₅.left = s₅.rest.length := by rw [hL₅.left_eq, hL₅.rest_eq]
  obtain ⟨type', s₆, hty, hte, hL₆⟩ := readAnnotation_reads type htw s₅ tts eq (ets ++ semi :: rest)
    hL₅.rest_eq hl₅ htt heq
  have hs₆ : s₆.rest = eq :: (ets ++ semi :: rest) := hL₆.rest_eq
  have hl₆ : s₆.left = s₆.rest.length := by rw [hL₆.left_eq, hL₆.rest_eq]
  let s₇ := past s₆ eq (ets ++ semi :: rest)
  have hl₇ : s₇.left = s₇.rest.length := by simp [s₇, hl₆, hs₆]
  have hT₇ : s₇.target = T := by simp [s₇, hL₆.target_eq, hL₅.target_eq, s₁, hT]
  obtain ⟨init', s₈, hpi, hie, hL₈⟩ := parseAssign_budget init he hB (by omega) s₇ ets (semi :: rest) hT₇
    (hL₆.probes_eq.trans (hL₅.probes_eq.trans hP)) rfl hl₇ het
    hn.tail.right.right.tail.left (by simp)
    (endsAssign_separator hsemi (by simp [separators])) (afterOK_semicolon_seen ha hsemi _)
  have hs₈ : s₈.rest = semi :: rest := hL₈.rest_eq
  let s₉ : ParseState := { s₈ with rest := rest, left := s₈.left - 1, lastStop := semi.span.stop }
  refine ⟨p', type', init', s₉, ?_, hpe, hte, hie, ?_⟩
  · simp only [Parse.parseObjectDestructure]
    rw [Parse.bind_eq (Parse.advance_cons hs' (by simp)), Parse.bind_eq (Parse.budget_eq _),
      Parse.bind_eq hrp, if_pos hp', Parse.pure_bind,
      Parse.bind_eq hty, Parse.bind_eq (Parse.peek_eq hs₆),
      if_pos (show eq.isPunct "=" = true by simp [Token.isPunct, heq]), Parse.pure_bind,
      Parse.bind_eq (Parse.discard_eq (Parse.advance_cons hs₆ (by simp))), Parse.bind_eq (Parse.budget_eq _),
      Parse.bind_eq hpi, Parse.bind_eq (Parse.peek_eq hs₈),
      Parse.ite_guard (fun h => by simp [Token.isPunct, hsemi] at h),
      Parse.bind_eq (endStatement_semi hs₈ hr hsemi), Parse.bind_eq (Parse.spanFrom_eq _ _)]
    cases kind <;> simp [s₉, hkw, VarKind.token, Token.isKeyword, pure, EStateM.pure]
  · exact leaves_trans (leaves_advance hs' hl) (leaves_trans hL₅ (leaves_trans hL₆
      (leaves_trans (leaves_advance hs₆ hl₆) (leaves_trans hL₈ (leaves_advance hs₈ (by rw [hL₈.left_eq, hs₈]))))))

theorem stmt_objectDestructure {T : Edition} {fn loop : Bool} (f : Nat) (hB : BlocksRead T f depth) (sp : Span) (kind : VarKind) (p : Expr)
    (type : Option TypeExpr) (init : Expr) (hw : (Stmt.objectDestructure sp kind p type init).wf T fn loop = true)
    (hdepth : max p.blockDepth init.blockDepth ≤ depth) :
    ReadsS T fn loop (Parse.parseStatement (f + 1)) (.objectDestructure sp kind p type init) := by
  intro s ts rest hT hP _ _ hs hl ht hr _
  have hw : (((p.isObjectPattern = true ∧ p.wfAt T .primary = true) ∧
      type.elim true TypeExpr.wf = true) ∧ init.wfAt T .assign = true) ∧
      init.afterOK [(.punct ";", false)] = true := by
    cases type <;> simpa only [Stmt.wf, Option.elim, Bool.and_eq_true] using hw
  obtain ⟨⟨⟨⟨hp, hpw⟩, htw⟩, he⟩, ha⟩ := hw
  simp only [Stmt.wordLines, Stmt.lines, List.map_cons, List.map_nil] at ht
  obtain ⟨h1, hn⟩ := Laid.one ht
  have h1' := h1
  simp only [objectDestructureWords, VarKind.word_eq] at h1'
  obtain ⟨kw, ts', rfl, hkw, h2⟩ := Touching.cons_one (by simpa using h1')
  obtain ⟨pts, ts'', rfl, hpt, _⟩ := Touching.append_split h2
  have hopen : p.words = punctWord "{" :: p.words.tail := by
    cases p <;> simp_all [Expr.isObjectPattern, Expr.words, enclose]
  rw [hopen] at hpt
  obtain ⟨lb, pts', rfl, hlb, _⟩ := Touching.cons_one hpt
  have hs' : s.rest = kw :: lb :: (pts' ++ (ts'' ++ rest)) := by simpa using hs
  have hb : ¬ (s.rest[1]?.getD s.eof).isPunct "[" = true := by simp [hs', Token.isPunct, hlb]
  have ho : (s.rest[1]?.getD s.eof).isPunct "{" = true := by simp [hs', Token.isPunct, hlb]
  obtain ⟨p', type', init', s', hp', hpe, hte, hie, hL⟩ := parseObjectDestructure_reads hB
    kw.span.start kind p type init hp hpw
    (by cases type with
        | none => rfl
        | some t => simpa only [Option.elim] using htw) he ha hdepth s _ rest hT hP hs hl h1 hn hr
  refine ⟨.objectDestructure ⟨kw.span.start, s'.lastStop⟩ kind p' type' init', s', ?_,
    by simp [Stmt.erase, hpe, hte, hie], hL⟩
  simp only [Parse.parseStatement]
  rw [Parse.bind_eq (Parse.peek_eq hs')]
  cases kind <;> simp only [VarKind.token] at hkw <;> simp only [hkw] <;>
    rw [Parse.bind_eq (Parse.peekAt_rest _ _), if_neg hb, Parse.bind_eq (Parse.peekAt_rest _ _), if_pos ho] <;>
    exact hp'

theorem Laid.kinds : ∀ {ts : List Token} {ls : List (List Word)}, Laid ts ls → ts.map (·.kind) = ls.flatten.flatten
  | ts, [], h => by simp [Laid] at h; simp [h]
  | _, l :: ls, ⟨a, b, rfl, ha, _, _, hb⟩ => by simp [ha.kinds, Laid.kinds hb]

/-- What a well-formed statement starts with: not what ends a block or a
clause of a `switch`. -/
def StartsStmt (k : TokenKind) (decl : Bool) : Prop :=
  k ≠ .punct "}" ∧ k ≠ .eof ∧ k ≠ .keyword "else" ∧
    (decl = false → k ≠ .keyword "const" ∧ k ≠ .ident "let" ∧ k ≠ .keyword "function") ∧
    k ≠ .keyword "case" ∧ k ≠ .keyword "default"

theorem Stmt.first {T : Edition} {fn loop : Bool} (st : Stmt) (hw : st.wf T fn loop = true) :
    ∃ k, st.wordLines.flatten.flatten.head? = some k ∧ StartsStmt k st.isDecl := by
  cases st with
  | varDecl sp d =>
    refine ⟨d.kind.token, ?_, ?_⟩
    · simp [Stmt.wordLines, Stmt.lines, VarDecl.words, VarKind.word_eq]
    · cases d.kind <;> simp [StartsStmt, VarKind.token, Stmt.isDecl]
  | destructure sp kind p type init =>
    refine ⟨kind.token, ?_, ?_⟩
    · simp [Stmt.wordLines, Stmt.lines, destructureWords, VarKind.word_eq]
    · cases kind <;> simp [StartsStmt, VarKind.token, Stmt.isDecl]
  | objectDestructure sp kind p type init =>
    refine ⟨kind.token, ?_, ?_⟩
    · simp [Stmt.wordLines, Stmt.lines, objectDestructureWords, VarKind.word_eq]
    · cases kind <;> simp [StartsStmt, VarKind.token, Stmt.isDecl]
  | exprStmt sp e =>
    simp only [Stmt.wf, Bool.and_eq_true] at hw
    obtain ⟨k, hk, hs⟩ := Expr.first e
    have hk' : startsExprStmt (some k) = true := hk ▸ hw.2
    refine ⟨k, ?_, ?_⟩
    · simp only [Stmt.wordLines, Stmt.lines, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
        List.append_nil, List.flatten_append]
      exact head_append_of hk
    · refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun _ => ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩, fun h => ?_,
        fun h => ?_⟩ <;> subst h <;> simp [startsExpr, startsExprStmt] at hs hk'
  | returnStmt sp v =>
    refine ⟨.keyword "return", ?_, by simp [StartsStmt]⟩
    cases v <;> simp [Stmt.wordLines, Stmt.lines, keywordWord]
  | ifStmt sp test t e =>
    refine ⟨.keyword "if", ?_, by simp [StartsStmt]⟩
    cases e <;> simp [Stmt.wordLines, Stmt.lines, keywordWord]
  | forOfStmt _ _ _ _ _ => exact ⟨.keyword "for", by simp [Stmt.wordLines, Stmt.lines, keywordWord], by simp [StartsStmt]⟩
  | forOfPattern _ _ _ _ _ =>
    exact ⟨.keyword "for", by simp [Stmt.wordLines, Stmt.lines, keywordWord], by simp [StartsStmt]⟩
  | forStmt _ _ _ _ _ => exact ⟨.keyword "for", by simp [Stmt.wordLines, Stmt.lines, keywordWord], by simp [StartsStmt]⟩
  | whileStmt _ _ _ => exact ⟨.keyword "while", by simp [Stmt.wordLines, Stmt.lines, keywordWord], by simp [StartsStmt]⟩
  | block _ _ => exact ⟨.punct "{", by simp [Stmt.wordLines, Stmt.lines, punctWord], by simp [StartsStmt]⟩
  | breakStmt _ => exact ⟨.keyword "break", by simp [Stmt.wordLines, Stmt.lines, keywordWord], by simp [StartsStmt]⟩
  | continueStmt _ =>
    exact ⟨.keyword "continue", by simp [Stmt.wordLines, Stmt.lines, keywordWord], by simp [StartsStmt]⟩
  | empty _ => exact ⟨.punct ";", by simp [Stmt.wordLines, Stmt.lines, punctWord], by simp [StartsStmt]⟩
  | switchStmt _ _ _ =>
    exact ⟨.keyword "switch", by simp [Stmt.wordLines, Stmt.lines, keywordWord], by simp [StartsStmt]⟩
  | throwStmt _ _ =>
    exact ⟨.keyword "throw", by simp [Stmt.wordLines, Stmt.lines, keywordWord], by simp [StartsStmt]⟩
  | tryCatch _ _ _ _ =>
    exact ⟨.keyword "try", by simp [Stmt.wordLines, Stmt.lines, keywordWord], by simp [StartsStmt]⟩
  | funDecl _ _ _ _ _ _ =>
    exact ⟨.keyword "function", by simp [Stmt.wordLines, Stmt.lines, keywordWord], by simp [StartsStmt, Stmt.isDecl]⟩

/-- The first token of a statement's tokens. -/
theorem Laid.first {T : Edition} {fn loop : Bool} {st : Stmt} {ts : List Token} (hw : st.wf T fn loop = true)
    (h : Laid ts st.wordLines) : ∃ x ts', ts = x :: ts' ∧ StartsStmt x.kind st.isDecl := by
  obtain ⟨k, hk, hs⟩ := Stmt.first st hw
  have hk' : (ts.map (·.kind)).head? = some k := by rw [h.kinds]; exact hk
  cases ts with
  | nil => simp at hk'
  | cons x ts' => simp at hk'; exact ⟨x, ts', rfl, hk' ▸ hs⟩

/-- The body of `if`, `else`, `for` or `while`. -/
theorem parseBranch_reads {T : Edition} {fn loop : Bool} (g : Nat) (st : Stmt) (hd : st.isDecl = false)
    (hw : st.wf T fn loop = true) (h : ReadsS T fn loop (Parse.parseStatement g) st) :
    ReadsS T fn loop (Parse.parseBranch (g + 1)) st := by
  intro s ts rest hT hP hF hL hs hl ht hr he
  obtain ⟨x, ts', rfl, hx⟩ := Laid.first hw ht
  obtain ⟨st', s', hp, hst, hL'⟩ := h s _ rest hT hP hF hL hs hl ht hr he
  refine ⟨st', s', ?_, hst, hL'⟩
  obtain ⟨-, -, -, hx', -⟩ := hx
  obtain ⟨h1, h2, h3⟩ := hx' hd
  simp only [Parse.parseBranch]
  rw [Parse.bind_eq (Parse.peek_eq (by simpa using hs))]
  have : Parse.refuseDeclaration x s = .ok () s := by
    simp [Parse.refuseDeclaration, Token.isKeyword, Token.isIdent, h1, h2, h3, pure, EStateM.pure]
  rw [Parse.bind_eq this]
  exact hp

/-! ### Type parameters -/

/-- The loop over the type parameters of a function reads names that
`typeName` allows, with `,` between them, which `>` follows. -/
theorem typeParams_loop : ∀ (names : List String) (fuel : Nat) (acc : Array String) (s : ParseState)
    (ts rest : List Token), names ≠ [] → names.length ≤ fuel → (∀ n ∈ names, typeName n = true) →
    s.rest = ts ++ rest → s.left = s.rest.length →
    ts.map (·.kind) = joined "," (names.map fun n => [TokenKind.ident n]) →
    (∃ u r, rest = u :: r ∧ u.kind = .punct ">") →
    ∃ res s', Parse.iterate fuel acc Parse.typeParamStep s = .ok res s' ∧ res.toList = acc.toList ++ names ∧
      Leaves s s' rest := by
  intro names
  induction names with
  | nil => intro _ _ _ _ _ h; exact absurd rfl h
  | cons n names ih =>
    intro fuel acc s ts rest _ hlen hok hs hl hk hgt
    obtain ⟨f', rfl⟩ : ∃ f', fuel = f' + 1 := ⟨fuel - 1, by simp at hlen; omega⟩
    obtain ⟨u, r, rfl, hu⟩ := hgt
    have hn : (n ∉ Parse.keywordTypes ∧ n ∉ Parse.typeOperatorWords) ∧ n ∉ Parse.refusedNames := by
      simpa [typeName] using hok n (by simp)
    have hue : u.kind ≠ .keyword "extends" := by rw [hu]; simp
    cases names with
    | nil =>
      obtain ⟨x, rfl, hx⟩ : ∃ x, ts = [x] ∧ x.kind = .ident n := by
        cases ts with
        | nil => simp [joined] at hk
        | cons x ts' =>
          cases ts' with
          | nil => exact ⟨x, rfl, by simpa [joined] using hk⟩
          | cons _ _ => simp [joined] at hk
      have hs' : s.rest = x :: u :: r := by simpa using hs
      refine ⟨acc.push n, past s x (u :: r), ?_, by simp, leaves_advance hs' hl⟩
      rw [Parse.iterate_succ]
      simp [Parse.typeParamStep, bind, EStateM.bind, Parse.advance_eq hs', hx, hn.1.1, hn.1.2, hn.2,
        Parse.peek_eq (s := past s x (u :: r)) rfl, Token.isKeyword, Token.isPunct, hu, pure, EStateM.pure]
    | cons m more =>
      obtain ⟨x, c, ts', rfl, hx, hc, hk'⟩ : ∃ x c ts', ts = x :: c :: ts' ∧ x.kind = .ident n ∧
          c.kind = .punct "," ∧ ts'.map (·.kind) = joined "," ((m :: more).map fun n => [TokenKind.ident n]) := by
        cases ts with
        | nil => simp [joined] at hk
        | cons x ts₁ =>
          cases ts₁ with
          | nil => simp [joined] at hk
          | cons c ts' => simp [joined] at hk; exact ⟨x, c, ts', rfl, hk.1, hk.2.1, by simpa [joined] using hk.2.2⟩
      have hs' : s.rest = x :: c :: (ts' ++ u :: r) := by simpa using hs
      let s₁ := past s x (c :: (ts' ++ u :: r))
      let s₂ : ParseState := { s₁ with rest := ts' ++ u :: r, left := s₁.left - 1, lastStop := c.span.stop }
      have hl₂ : s₂.left = s₂.rest.length := by simp [s₂, s₁, hl, hs']
      obtain ⟨res, s', hit, hres, hL⟩ := ih f' (acc.push n) s₂ ts' (u :: r) (by simp) (by simp only [List.length_cons] at hlen ⊢; omega)
        (fun k hk => hok k (List.mem_cons_of_mem _ hk)) rfl hl₂ hk' ⟨u, r, rfl, hu⟩
      have hce : c.kind ≠ .keyword "extends" := by rw [hc]; simp
      refine ⟨res, s', ?_, by simp [hres], leaves_trans (leaves_advance hs' hl)
        (leaves_trans (leaves_advance (s := s₁) rfl (by simp [s₁, hl, hs'])) hL)⟩
      rw [Parse.iterate_succ]
      simp only [s₂, s₁] at hit
      simp [Parse.typeParamStep, bind, EStateM.bind, Parse.advance_eq hs', hx, hn.1.1, hn.1.2, hn.2,
        Parse.peek_eq (s := past s x (c :: (ts' ++ u :: r))) rfl, Token.isKeyword, Token.isPunct, hc,
        Parse.advance_cons (s := past s x (c :: (ts' ++ u :: r))) rfl (by simp), discard, Functor.mapConst,
        EStateM.map, hit, pure, EStateM.pure]

/-- `parseTypeParams` reads `<A, B>`, or nothing, before the `(` of the
parameters. -/
theorem parseTypeParams_reads (names : List String) (hok : ∀ n ∈ names, typeName n = true)
    (s : ParseState) (ts rest : List Token) (hs : s.rest = ts ++ rest) (hl : s.left = s.rest.length)
    (ht : Touching ts (typeParamWords names)) (hr : ∃ u r, rest = u :: r ∧ u.kind ≠ .punct "<") :
    ∃ s', Parse.parseTypeParams s = .ok names s' ∧ Leaves s s' rest := by
  obtain ⟨u, r, rfl, hu⟩ := hr
  cases names with
  | nil =>
    simp [typeParamWords, Touching] at ht; subst ht
    have hs₀ : s.rest = u :: r := by simpa using hs
    refine ⟨s, ?_, Leaves.refl hs₀ (by simp [hl, hs₀])⟩
    simp [Parse.parseTypeParams, bind, EStateM.bind, Parse.peek_eq hs₀, Token.isPunct, hu, pure, EStateM.pure]
  | cons n more =>
    obtain ⟨lt, its, gt, rfl, hlt, hits, hgt⟩ := Touching.enclosed (by simpa [typeParamWords, enclose] using ht)
    have hk : its.map (·.kind) = joined "," ((n :: more).map fun n => [TokenKind.ident n]) := by
      rw [hits.kinds, separated_flatten]
      simp [identWord, Function.comp_def]
    have hs₀ : s.rest = lt :: (its ++ gt :: u :: r) := by simpa using hs
    let s₁ : ParseState := { s with rest := its ++ gt :: u :: r, left := s.left - 1, lastStop := lt.span.stop }
    have hl₁ : s₁.left = s₁.rest.length := by simp [s₁, hl, hs₀]
    obtain ⟨res, s₂, hit, hres, hL⟩ := typeParams_loop (n :: more) (10 * (s₁.left + 1)) #[] s₁ its (gt :: u :: r)
      (by simp)
      (by
        have h1 := congrArg List.length hk
        have h2 := length_joined "," ((n :: more).map fun n => [TokenKind.ident n])
        simp at h1 h2
        simp [s₁, hl, hs₀]; omega)
      hok rfl hl₁ hk ⟨gt, u :: r, rfl, hgt⟩
    have hs₂ : s₂.rest = gt :: u :: r := hL.rest_eq
    simp at hres
    refine ⟨{ s₂ with rest := u :: r, left := s₂.left - 1, lastStop := gt.span.stop }, ?_,
      leaves_trans (leaves_advance hs₀ hl) (leaves_trans hL (leaves_advance hs₂ (by rw [hL.left_eq, hs₂])))⟩
    simp only [s₁] at hit
    simp [Parse.parseTypeParams, bind, EStateM.bind, Parse.peek_eq hs₀, Token.isPunct, hlt,
      Parse.advance_cons hs₀ (by simp), discard, Functor.mapConst, EStateM.map, Parse.budget_eq, hit,
      Parse.expectPunct_ok hs₂ (by simp) hgt, hres, pure, EStateM.pure]

/-! ### Function declarations -/

/-- `function`, a name, type parameters or none, `( params )` and a return
type or none, which a `{` follows: `parseSignature` reads them and stops at
the `{`. -/
theorem parseSignature_reads {T : Edition} (name : String) (typeParams : List String) (params : List Param)
    (rt : Option TypeExpr) (hname : exprName name = true) (htps : ∀ n ∈ typeParams, typeName n = true)
    (hps : ∀ p ∈ params, p.wf = true) (hrt : ∀ t ∈ rt, t.returnWF = true) :
    ∀ (s : ParseState) (ts : List Token) (lb : Token) (rest : List Token), s.target = T → s.blockArrowProbes = [] →
      s.rest = ts ++ lb :: rest → s.left = s.rest.length →
      Touching ts (keywordWord "function" :: identWord name :: typeParamWords typeParams ++
        enclose "(" ")" (params.map Param.words) ++ typeAnnotation rt) →
      GtOK ts → lb.kind = .punct "{" →
      ∃ ps' rt' s', Parse.parseSignature s = .ok (name, typeParams, ps', rt') s' ∧
        ps'.map Param.erase = params.map Param.erase ∧ rt'.map TypeExpr.erase = rt.map TypeExpr.erase ∧
        Leaves s s' (lb :: rest) := by
  intro s ts lb rest hT hP hs hl ht hn hlb
  have hname' : name ∉ Parse.refusedNames := by simpa [exprName] using hname
  obtain ⟨fk, ts₁, rfl, hfk, h₁⟩ := Touching.cons_one (by simpa [keywordWord] using ht)
  obtain ⟨nm, ts₂, rfl, hnm, h₂⟩ := Touching.cons_one (by simpa [identWord] using h₁)
  obtain ⟨gts, ts₃, rfl, hgts, h₃⟩ := Touching.append_split h₂
  obtain ⟨pts, rts, rfl, hpts, hrts⟩ := Touching.append_split h₃
  obtain ⟨lp, its, rp, rfl, hlp, hits, hrp⟩ := Touching.enclosed (by simpa [enclose] using hpts)
  have hnot1 : nm.kind ≠ .punct "*" := by rw [hnm]; simp
  have hn' : GtOK its := hn.tail.tail.right.left.tail.left
  cases rt with
  | none =>
    simp [typeAnnotation, Touching] at hrts; subst hrts
    have hs' : s.rest = fk :: nm :: (gts ++ lp :: (its ++ rp :: (lb :: rest))) := by simpa using hs
    let s₁ := past s fk (nm :: (gts ++ lp :: (its ++ rp :: (lb :: rest))))
    let s₂ := past s₁ nm (gts ++ lp :: (its ++ rp :: (lb :: rest)))
    obtain ⟨s₂', hgp, hLg⟩ := parseTypeParams_reads typeParams htps s₂ gts
      (lp :: (its ++ rp :: (lb :: rest))) rfl (by simp [s₂, s₁, hl, hs']) hgts
      ⟨lp, _, rfl, by rw [hlp]; exact punct_ne (by decide)⟩
    have hs₂' : s₂'.rest = lp :: (its ++ rp :: (lb :: rest)) := hLg.rest_eq
    have hrn : Parse.readName s₁ = .ok name s₂ := by
      obtain ⟨u, r', hur⟩ := List.exists_cons_of_ne_nil
        (show gts ++ lp :: (its ++ rp :: (lb :: rest)) ≠ [] by simp)
      show Parse.readName s₁ = .ok name (past s₁ nm _)
      rw [hur]; exact readName_ok (by simp only [s₁]; rw [hur]) hnm hname'
    let s₃ : ParseState :=
      { s₂' with rest := its ++ rp :: (lb :: rest), left := s₂'.left - 1, lastStop := lp.span.stop }
    have hl₃ : s₃.left = s₃.rest.length := by simp only [s₃]; rw [hLg.left_eq]; simp
    obtain ⟨res, s₄, hit, hes, hL₄⟩ := params_reads (T := T) (ok := true) params hps (fun _ _ _ => rfl) s₃ its
      (lb :: rest) rp (by simp [s₃, hLg.target_eq, s₂, s₁, hT]) (hLg.probes_eq.trans hP) rfl hrp hl₃ hits hn'
    have hs₄ : s₄.rest = rp :: (lb :: rest) := hL₄.rest_eq
    let s₅ : ParseState := { s₄ with rest := lb :: rest, left := s₄.left - 1, lastStop := rp.span.stop }
    have hs₅ : s₅.rest = lb :: rest := rfl
    have hc : lb.kind ≠ .punct ":" := by rw [hlb]; exact punct_ne (by decide)
    refine ⟨res.toList, none, s₅, ?_, hes, rfl, ?_⟩
    · simp only [Parse.parseSignature]
      rw [Parse.bind_eq (Parse.discard_eq (Parse.advance_eq hs')), Parse.bind_eq (Parse.peek_eq (s := s₁) rfl)]
      rw [Parse.ite_guard (fun h => by simp [Token.isPunct, hnot1] at h)]
      rw [Parse.bind_eq hrn, Parse.bind_eq hgp]
      rw [Parse.bind_eq (Parse.expectPunct_ok hs₂' (by simp) hlp), Parse.bind_eq (Parse.budget_eq _),
        Parse.bind_eq hit, Parse.bind_eq (Parse.expectPunct_ok hs₄ (by simp) hrp),
        Parse.bind_eq (Parse.peek_eq hs₅)]
      rw [if_neg (by simp [Token.isPunct, hc]), Parse.pure_bind, Parse.bind_eq (Parse.peek_eq hs₅)]
      rw [if_pos (by simp [Token.isPunct, hlb]), Parse.pure_bind]
      rfl
    · exact leaves_trans (leaves_advance hs' hl) (leaves_trans (leaves_advance (s := s₁) rfl (by simp [s₁, hl, hs']))
        (leaves_trans hLg (leaves_trans (leaves_advance hs₂' (by rw [hLg.left_eq, hs₂'])) (leaves_trans hL₄
          (leaves_advance hs₄ (by rw [hL₄.left_eq, hs₄]))))))
  | some t =>
    have htw : t.returnWF = true := hrt t rfl
    obtain ⟨colon, tts, rfl, hcolon, htt, htf⟩ :=
      Touching.cons_one' (by simpa [typeAnnotation, punctWord] using hrts)
        (fun w hw he => t.no_lineBreak (he ▸ List.mem_of_mem_head? hw))
    have hs' : s.rest = fk :: nm :: (gts ++ lp :: (its ++ rp :: (colon :: (tts ++ (lb :: rest))))) := by
      simpa using hs
    let s₁ := past s fk (nm :: (gts ++ lp :: (its ++ rp :: (colon :: (tts ++ (lb :: rest))))))
    let s₂ := past s₁ nm (gts ++ lp :: (its ++ rp :: (colon :: (tts ++ (lb :: rest)))))
    obtain ⟨s₂', hgp, hLg⟩ := parseTypeParams_reads typeParams htps s₂ gts
      (lp :: (its ++ rp :: (colon :: (tts ++ (lb :: rest))))) rfl (by simp [s₂, s₁, hl, hs']) hgts
      ⟨lp, _, rfl, by rw [hlp]; exact punct_ne (by decide)⟩
    have hs₂' : s₂'.rest = lp :: (its ++ rp :: (colon :: (tts ++ (lb :: rest)))) := hLg.rest_eq
    have hrn : Parse.readName s₁ = .ok name s₂ := by
      obtain ⟨u, r', hur⟩ := List.exists_cons_of_ne_nil
        (show gts ++ lp :: (its ++ rp :: (colon :: (tts ++ (lb :: rest)))) ≠ [] by simp)
      show Parse.readName s₁ = .ok name (past s₁ nm _)
      rw [hur]; exact readName_ok (by simp only [s₁]; rw [hur]) hnm hname'
    let s₃ : ParseState := { s₂' with rest := its ++ rp :: (colon :: (tts ++ (lb :: rest))), left := s₂'.left - 1, lastStop := lp.span.stop }
    have hl₃ : s₃.left = s₃.rest.length := by simp only [s₃]; rw [hLg.left_eq]; simp
    obtain ⟨res, s₄, hit, hes, hL₄⟩ := params_reads (T := T) (ok := true) params hps (fun _ _ _ => rfl) s₃ its
      (colon :: (tts ++ (lb :: rest))) rp (by simp [s₃, hLg.target_eq, s₂, s₁, hT])
      (hLg.probes_eq.trans hP) rfl hrp hl₃ hits hn'
    have hs₄ : s₄.rest = rp :: (colon :: (tts ++ (lb :: rest))) := hL₄.rest_eq
    let s₅ : ParseState :=
      { s₄ with rest := colon :: (tts ++ (lb :: rest)), left := s₄.left - 1, lastStop := rp.span.stop }
    let s₅' : ParseState := { s₅ with rest := tts ++ (lb :: rest), left := s₅.left - 1, lastStop := colon.span.stop }
    have hl₅' : s₅'.left = s₅'.rest.length := by simp [s₅', s₅, hL₄.left_eq]
    obtain ⟨t', s₆, hpt, het, hL₆⟩ := parseReturnType_reads t htw s₅' tts (lb :: rest) rfl hl₅' htt.kinds
      (Touching.noBreak_all htt (fun w hw he => t.no_lineBreak (he ▸ hw)) htf)
      (by simp) (followsType_punct hlb (by simp))
      (by simp [Token.isIdent, hlb])
    have hs₆ : s₆.rest = lb :: rest := by simpa using hL₆.rest_eq
    refine ⟨res.toList, some t', s₆, ?_, hes, by simp [het], ?_⟩
    · simp only [Parse.parseSignature]
      rw [Parse.bind_eq (Parse.discard_eq (Parse.advance_eq hs')), Parse.bind_eq (Parse.peek_eq (s := s₁) rfl)]
      rw [Parse.ite_guard (fun h => by simp [Token.isPunct, hnot1] at h)]
      rw [Parse.bind_eq hrn, Parse.bind_eq hgp]
      rw [Parse.bind_eq (Parse.expectPunct_ok hs₂' (by simp) hlp), Parse.bind_eq (Parse.budget_eq _),
        Parse.bind_eq hit, Parse.bind_eq (Parse.expectPunct_ok hs₄ (by simp) hrp),
        Parse.bind_eq (Parse.peek_eq (s := s₅) rfl)]
      rw [if_pos (by simp [Token.isPunct, hcolon])]
      rw [Parse.bind_eq (Parse.discard_eq (Parse.advance_cons (s := s₅) rfl (by simp))),
        Parse.bind_eq hpt, Parse.pure_bind, Parse.bind_eq (Parse.peek_eq hs₆)]
      rw [if_pos (by simp [Token.isPunct, hlb]), Parse.pure_bind]
      rfl
    · exact leaves_trans (leaves_advance hs' hl) (leaves_trans (leaves_advance (s := s₁) rfl (by simp [s₁, hl, hs']))
        (leaves_trans hLg (leaves_trans (leaves_advance hs₂' (by rw [hLg.left_eq, hs₂'])) (leaves_trans hL₄
          (leaves_trans (leaves_advance hs₄ (by rw [hL₄.left_eq, hs₄]))
            (leaves_trans (leaves_advance (s := s₅) rfl (by simp [s₅, hL₄.left_eq])) hL₆))))))

theorem Parse.inFunctionBody_ok {α : Type} {body : ParseM α} {s s' : ParseState} {a : α}
    (h : body { s with inFunction := true, loopDepth := 0 } = .ok a s') :
    Parse.inFunctionBody body s = .ok a { s' with inFunction := s.inFunction, loopDepth := s.loopDepth } := by
  simp [Parse.inFunctionBody, get, getThe, MonadStateOf.get, EStateM.get, modify, modifyGet,
    MonadStateOf.modifyGet, EStateM.modifyGet, bind, EStateM.bind, h, pure, EStateM.pure]

theorem leaves_inFunctionBody {s s' : ParseState} {r : List Token}
    (h : Leaves { s with inFunction := true, loopDepth := 0 } s' r) :
    Leaves s { s' with inFunction := s.inFunction, loopDepth := s.loopDepth } r where
  rest_eq := h.rest_eq
  left_eq := h.left_eq
  eof_eq := h.eof_eq
  inFunction_eq := rfl
  loopDepth_eq := rfl
  target_eq := h.target_eq
  probes_mono := h.probes_mono
  probes_eq := h.probes_eq

theorem ReadsS.inFunctionBody {T : Edition} {p : ParseM Stmt} {b : Stmt}
    (hb : ReadsS T true false p b) (hblk : b.isBlock = true) :
    ReadsB T (Parse.inFunctionBody p) b := by
  intro s ts rest hT hP hs hl ht hn hr _ _
  have hopen : b.openIf = false := by
    cases b <;> simp_all [Stmt.isBlock, Stmt.openIf]
  obtain ⟨b', s', hp, he, hL⟩ := hb { s with inFunction := true, loopDepth := 0 } ts rest hT hP rfl
    (by simp) hs hl (ht.laid_blockWords hn) hr (by simp [hopen])
  exact ⟨b', _, Parse.inFunctionBody_ok hp, he, leaves_inFunctionBody hL⟩

theorem arrowBlocksRead_of_body {T : Edition} {depth : Nat} {p : ParseM Stmt}
    (hb : ∀ b : Stmt, b.depth < depth → b.isBlock = true → b.wf T true false = true →
      ReadsS T true false p b) :
    ArrowBlocksRead (Parse.inFunctionBody p) T depth := by
  intro g sp parens ps b hd hw
  simp only [Expr.wfAt, Bool.and_eq_true, List.all_eq_true] at hw
  obtain ⟨⟨⟨hshape, hps⟩, hblk⟩, hbw⟩ := hw
  have hbr := (hb b hd hblk hbw).inFunctionBody hblk
  cases b with
  | block bsp bs => exact parseArrowBlock_reads g sp parens ps bsp bs hshape hps hbr
  | _ => simp [Stmt.isBlock] at hblk

/-- A function declaration in a block: `parseLocalFunction` reads its head
with `parseSignature`, and then its body with `parseBlock`, in a function and
outside any loop. -/
theorem stmt_funDecl {T : Edition} {fn loop : Bool} (g : Nat) (sp : Span) (name : String) (tps : List String)
    (params : List Param) (rt : Option TypeExpr) (bsp : Span) (bs : List Stmt)
    (hw : (Stmt.funDecl sp name tps params rt (.block bsp bs)).wf T fn loop = true)
    (hb : ReadsS T true false (Parse.parseBlock g) (.block bsp bs)) :
    ReadsS T fn loop (Parse.parseStatement (g + 1)) (.funDecl sp name tps params rt (.block bsp bs)) := by
  intro s ts rest hT hP hF _ hs hl hlaid hr _
  have hw : ((((((fn = true ∧ exprName name = true) ∧ (∀ n ∈ tps, typeName n = true)) ∧
      (∀ p ∈ params, p.wf = true)) ∧ rt.elim true TypeExpr.returnWF = true) ∧
      (Stmt.block bsp bs).isBlock = true) ∧ Stmt.wf T true false (.block bsp bs) = true) := by
    cases rt <;> simpa only [Stmt.wf, Option.elim, Bool.and_eq_true, List.all_eq_true] using hw
  obtain ⟨⟨⟨⟨⟨⟨hfn, hname⟩, htps⟩, hps⟩, hrt⟩, -⟩, -⟩ := hw
  have hF' : s.inFunction = true := hF.trans hfn
  simp only [Stmt.wordLines, Stmt.lines, List.map_cons] at hlaid
  obtain ⟨a, b, rfl, ha, hna, _, hbl⟩ := Laid.cons hlaid
  obtain ⟨ba, bb, rfl, hba, _⟩ := Laid.cons hbl
  obtain ⟨lb, ba', rfl, hlb, _⟩ := Touching.cons_one (by simpa [punctWord] using hba)
  obtain ⟨fk, a', rfl, hfk, _⟩ := Touching.cons_one (by simpa [keywordWord] using ha)
  have hs' : s.rest = fk :: (a' ++ lb :: (ba' ++ bb ++ rest)) := by simpa using hs
  obtain ⟨ps', rt', s₁, hsig, hes, het, hL₁⟩ := parseSignature_reads name tps params rt hname htps hps
    (fun t ht => by cases rt <;> simp_all) s (fk :: a') lb (ba' ++ bb ++ rest) hT hP (by simpa using hs) hl ha hna hlb
  let s₂ : ParseState := { s₁ with inFunction := true, loopDepth := 0 }
  obtain ⟨body', s₃, hpb, heb, hL₃⟩ := hb s₂ (lb :: ba' ++ bb) rest (by simp [s₂, hL₁.target_eq, hT])
    (hL₁.probes_eq.trans hP) rfl
    (fun h => by cases h) (by simp [s₂, hL₁.rest_eq]) (by simp [s₂, hL₁.left_eq, hL₁.rest_eq])
    (by simpa [Stmt.wordLines, Stmt.lines] using hbl) hr (fun h => by simp [Stmt.openIf] at h)
  refine ⟨.funDecl ⟨fk.span.start, s₃.lastStop⟩ name tps ps' rt' body',
    { s₃ with inFunction := s₁.inFunction, loopDepth := s₁.loopDepth }, ?_, ?_,
    leaves_trans hL₁ (leaves_inFunctionBody hL₃)⟩
  · simp only [Parse.parseStatement]
    rw [Parse.bind_eq (Parse.peek_eq hs')]
    simp only [hfk]
    simp only [Parse.parseLocalFunction]
    rw [Parse.bind_eq (Parse.peek_eq hs')]
    have hg : (get : ParseM ParseState) s = .ok s s := rfl
    rw [Parse.bind_eq hg]
    simp only [hF', ↓reduceIte, Parse.pure_bind]
    rw [Parse.bind_eq hsig, Parse.bind_eq (Parse.inFunctionBody_ok hpb), Parse.bind_eq (Parse.spanFrom_eq _ _)]
    rfl
  · simp [Stmt.erase, hes, het, heb]

/-! ### Blocks -/

theorem Stmt.linesOf_wordLines (ss : List Stmt) (d : Nat) :
    (Stmt.linesOf d ss).map Prod.snd = (ss.map Stmt.wordLines).flatten := by
  induction ss with
  | nil => rfl
  | cons st ss ih =>
    simp only [Stmt.linesOf, List.map_append, ih, List.map_cons, List.flatten_cons]
    rw [Stmt.lines_words]; rfl

/-- After the statements of a block comes the next statement or the `}`, and no `else`. -/
theorem next_not_else {T : Edition} {fn loop : Bool} {c : Token} {rest : List Token} (hc : c.kind = .punct "}") :
    ∀ {body : List Stmt} {b : List Token}, (∀ st ∈ body, st.wf T fn loop = true) →
      Laid b (body.map Stmt.wordLines).flatten → ∀ u ∈ (b ++ c :: rest).head?, u.kind ≠ .keyword "else"
  | [], b, _, hb => by
    simp [Laid] at hb; subst hb; intro u hu; simp at hu; subst hu; rw [hc]; simp
  | st :: body, b, hw, hb => by
    obtain ⟨a, b', rfl, ha, _, _⟩ := Laid.append (by simpa using hb)
    obtain ⟨x, a', rfl, hx⟩ := Laid.first (hw st (by simp)) ha
    intro u hu; simp at hu; subst hu; exact hx.2.2.1

theorem Laid.length_le {T : Edition} {fn loop : Bool} :
    ∀ {body : List Stmt} {ts : List Token}, (∀ st ∈ body, st.wf T fn loop = true) →
      Laid ts (body.map Stmt.wordLines).flatten → body.length ≤ ts.length
  | [], _, _, _ => by simp
  | st :: body, ts, hw, h => by
    obtain ⟨a, b, rfl, ha, hb, _⟩ := Laid.append (by simpa using h)
    obtain ⟨x, a', rfl, _⟩ := Laid.first (hw st (by simp)) ha
    have := Laid.length_le (fun s hs => hw s (by simp [hs])) hb
    simp; omega

/-- The loop that `Parse.blockStep p` runs reads items, the lines of each after the lines of the one
before, which a `}` follows. `Inv` holds in each state between two items. `hread` states that `p` reads
an item `x`, which the lines of the items `later` follow, and that a token other than `}` and the end of
the file starts `x`. -/
theorem blockStep_loop {α : Type} {p : ParseM α} {erase : α → α} {lines : α → List (List Word)}
    {Inv : ParseState → Prop} (hInv : ∀ {s s' : ParseState} {r : List Token}, Inv s → Leaves s s' r → Inv s')
    {items : List α} {rest : List Token} {c : Token}
    (hread : ∀ x ∈ items, ∀ later : List α, (∀ y ∈ later, y ∈ items) →
      ∀ (s : ParseState) (a b : List Token), Inv s → s.rest = a ++ (b ++ c :: rest) →
        s.left = s.rest.length → Laid a (lines x) → Laid b (later.map lines).flatten →
        ∃ x' s' k a', a = k :: a' ∧ k.kind ≠ .punct "}" ∧ k.kind ≠ .eof ∧
          p s = .ok x' s' ∧ erase x' = erase x ∧ Leaves s s' (b ++ c :: rest))
    (hc : c.kind = .punct "}") :
    ∀ (later : List α), (∀ y ∈ later, y ∈ items) → ∀ (fuel : Nat) (acc : Array α) (s : ParseState)
      (ts : List Token), later.length < fuel → Inv s → s.rest = ts ++ c :: rest → s.left = s.rest.length →
      Laid ts (later.map lines).flatten →
      ∃ res s', Parse.iterate fuel acc (Parse.blockStep p) s = .ok res s' ∧
        res.toList.map erase = (acc.toList ++ later).map erase ∧ Leaves s s' (c :: rest) := by
  intro later
  induction later with
  | nil =>
    intro _ fuel acc s ts hlen _ hs hl ht
    obtain ⟨f', rfl⟩ : ∃ f', fuel = f' + 1 := ⟨fuel - 1, by simp at hlen; omega⟩
    simp [Laid] at ht; subst ht
    have hs' : s.rest = c :: rest := by simpa using hs
    refine ⟨acc, s, Parse.iterate_false ?_, by simp, Leaves.refl hs' (by simp [hl, hs'])⟩
    simp only [Parse.blockStep]
    rw [Parse.bind_eq (Parse.peek_eq hs')]
    simp [Token.isPunct, hc, pure, EStateM.pure]
  | cons x later ih =>
    intro hsub fuel acc s ts hlen hI hs hl ht
    obtain ⟨f', rfl⟩ : ∃ f', fuel = f' + 1 := ⟨fuel - 1, by simp at hlen; omega⟩
    obtain ⟨a, b, rfl, ha, hb, _⟩ := Laid.append (by simpa using ht)
    obtain ⟨x', s₁, k, a', rfl, hk1, hk2, hp, he, hL₁⟩ := hread x (hsub x (by simp)) later
      (fun y hy => hsub y (by simp [hy])) s _ b hI (by simpa using hs) hl ha hb
    have hs' : s.rest = k :: (a' ++ (b ++ c :: rest)) := by simpa using hs
    have hl₁ : s₁.left = s₁.rest.length := by rw [hL₁.left_eq, hL₁.rest_eq]
    obtain ⟨res, s', hit, he', hL'⟩ := ih (fun y hy => hsub y (by simp [hy])) f' (acc.push x') s₁ b
      (by simp at hlen; omega) (hInv hI hL₁) hL₁.rest_eq hl₁ hb
    refine ⟨res, s', ?_, by rw [he']; simp [he], leaves_trans hL₁ hL'⟩
    rw [Parse.iterate_true (acc' := acc.push x') (s' := s₁)]
    · exact hit
    · have hb1 : (k.kind == .punct "}") = false := by simp [hk1]
      have hb2 : (k.kind == .eof) = false := by simp [hk2]
      simp only [Parse.blockStep]
      rw [Parse.bind_eq (Parse.peek_eq hs')]
      simp only [Token.isPunct, Token.isEof, hb1, hb2, Bool.false_eq_true, ↓reduceIte, Parse.pure_bind]
      rw [Parse.bind_eq hp]
      rfl

/-- The loop of `parseBlock` reads the statements of a block, which a `}` follows. -/
theorem block_loop {T : Edition} {fn loop : Bool} {p : ParseM Stmt} :
    ∀ (body : List Stmt) (fuel : Nat) (acc : Array Stmt) (s : ParseState) (ts rest : List Token) (c : Token),
      (∀ st ∈ body, st.wf T fn loop = true ∧ ReadsS T fn loop p st) → body.length < fuel →
      s.target = T → s.blockArrowProbes = [] → s.inFunction = fn → (loop = true → s.loopDepth ≠ 0) →
      s.rest = ts ++ c :: rest → c.kind = .punct "}" → s.left = s.rest.length →
      Laid ts (body.map Stmt.wordLines).flatten →
      ∃ res s', Parse.iterate fuel acc (Parse.blockStep p) s = .ok res s' ∧
        res.toList.map Stmt.erase = (acc.toList ++ body).map Stmt.erase ∧ Leaves s s' (c :: rest) := by
  intro body fuel acc s ts rest c hrd hlen hT hP hF hL hs hc hl ht
  refine blockStep_loop (Inv := fun s => s.target = T ∧ s.blockArrowProbes = [] ∧
    s.inFunction = fn ∧ (loop = true → s.loopDepth ≠ 0))
    (fun hI hL' => ⟨hL'.target_eq.trans hI.1, hL'.probes_eq.trans hI.2.1,
      hL'.inFunction_eq.trans hI.2.2.1,
      fun h => by rw [hL'.loopDepth_eq]; exact hI.2.2.2 h⟩) ?_ hc body (fun y hy => hy) fuel acc s ts hlen
    ⟨hT, hP, hF, hL⟩ hs hl ht
  intro st hst later hlater s a b hI hs hl ha hb
  obtain ⟨hw, hrs⟩ := hrd st hst
  obtain ⟨k, a', rfl, hk⟩ := Laid.first hw ha
  obtain ⟨h1, h2, -, -, -⟩ := hk
  obtain ⟨st', s₁, hp, he, hL₁⟩ := hrs s (k :: a') (b ++ c :: rest) hI.1 hI.2.1 hI.2.2.1 hI.2.2.2 hs hl ha (by simp)
    (fun _ => next_not_else hc (fun t ht => (hrd t (hlater t ht)).1) hb)
  exact ⟨st', s₁, k, a', rfl, h1, h2, hp, he, hL₁⟩

theorem Stmt.eraseAll_eq (ss : List Stmt) : Stmt.eraseAll ss = ss.map Stmt.erase := by
  induction ss with
  | nil => rfl
  | cons st ss ih => simp [Stmt.eraseAll, ih]

/-- `{`, the statements of a block, and `}`. -/
theorem parseBlock_reads {T : Edition} {fn loop : Bool} (g : Nat) (sp : Span) (body : List Stmt)
    (hrd : ∀ st ∈ body, st.wf T fn loop = true ∧ ReadsS T fn loop (Parse.parseStatement g) st) :
    ReadsS T fn loop (Parse.parseBlock (g + 1)) (.block sp body) := by
  intro s ts rest hT hP hF hL hs hl ht hr _
  simp only [Stmt.wordLines, Stmt.lines, List.map_cons, List.map_append, Stmt.linesOf_wordLines,
    List.map_nil] at ht
  obtain ⟨a, b, rfl, ha, _, _, hb⟩ := Laid.cons ht
  obtain ⟨lb, a', rfl, hlb, h'⟩ := Touching.cons_one (by simpa [punctWord] using ha)
  simp [Touching] at h'; subst h'
  obtain ⟨b₁, b₂, rfl, hb₁, hb₂, _⟩ := Laid.append hb
  obtain ⟨hrb, _⟩ := Laid.one hb₂
  obtain ⟨rb, b₂', rfl, hrbk, h''⟩ := Touching.cons_one (by simpa [punctWord] using hrb)
  simp [Touching] at h''; subst h''
  have hs' : s.rest = lb :: (b₁ ++ rb :: rest) := by simpa using hs
  let s₁ : ParseState := { s with rest := b₁ ++ rb :: rest, left := s.left - 1, lastStop := lb.span.stop }
  have hl₁ : s₁.left = s₁.rest.length := by simp [s₁, hl, hs']
  have hlen := Laid.length_le (fun st h => (hrd st h).1) hb₁
  obtain ⟨res, s₂, hit, he, hL₂⟩ := block_loop body (10 * (s₁.left + 1)) #[] s₁ b₁ rest rb hrd
    (by have : s₁.left = b₁.length + rest.length + 1 := by simp [s₁, hl, hs']; omega
        omega) hT hP hF hL rfl hrbk hl₁ hb₁
  have hs₂ : s₂.rest = rb :: rest := hL₂.rest_eq
  refine ⟨.block ⟨lb.span.start, rb.span.stop⟩ res.toList,
    { s₂ with rest := rest, left := s₂.left - 1, lastStop := rb.span.stop }, ?_, ?_,
    leaves_trans (leaves_advance hs' hl) (leaves_trans hL₂ (leaves_advance hs₂ (by rw [hL₂.left_eq, hs₂])))⟩
  · simp only [Parse.parseBlock]
    rw [Parse.bind_eq (Parse.expectPunct_ok hs' (by simp) hlb), Parse.bind_eq (Parse.budget_eq _),
      Parse.bind_eq hit, Parse.bind_eq (Parse.expectPunct_ok hs₂ hr hrbk), Parse.bind_eq (Parse.spanFrom_eq _ _)]
    rfl
  · simpa [Stmt.erase, Stmt.eraseAll_eq] using he

/-- `parseStatement` reads a block with `parseBlock`. -/
theorem stmt_block {T : Edition} {fn loop : Bool} (f : Nat) (sp : Span) (body : List Stmt)
    (h : ReadsS T fn loop (Parse.parseBlock f) (.block sp body)) :
    ReadsS T fn loop (Parse.parseStatement (f + 1)) (.block sp body) := by
  intro s ts rest hT hP hF hL hs hl ht hr he
  obtain ⟨st', s', hp, hst, hL'⟩ := h s ts rest hT hP hF hL hs hl ht hr he
  refine ⟨st', s', ?_, hst, hL'⟩
  simp only [Stmt.wordLines, Stmt.lines] at ht
  obtain ⟨a, b, rfl, ha, _⟩ := Laid.cons ht
  obtain ⟨lb, a', rfl, hlb, _⟩ := Touching.cons_one (by simpa [punctWord] using ha)
  simp only [Parse.parseStatement]
  rw [Parse.bind_eq (Parse.peek_eq (by simpa using hs))]
  simp only [hlb]
  exact hp

/-- The try reader keeps both blocks and the required catch binding. -/
theorem parseTry_reads {T : Edition} {fn loop : Bool} (sp : Span) (b h : Stmt) (name : String)
    (p : ParseM Stmt) (hn : exprName name = true)
    (hbo : b.openIf = false) (hho : h.openIf = false)
    (hb : ReadsS T fn loop p b) (hh : ReadsS T fn loop p h) :
    ReadsS T fn loop (Parse.parseTry p) (.tryCatch sp b name h) := by
  intro s ts rest hT hP hF hL hs hl hlaid hr _
  simp only [Stmt.wordLines, Stmt.lines, List.map_cons, List.map_append] at hlaid
  obtain ⟨ks, tail, rfl, hks, _, _, htail⟩ := Laid.cons hlaid
  obtain ⟨k, ks', rfl, _, hnil⟩ := Touching.cons_one (by simpa [keywordWord] using hks)
  simp [Touching] at hnil; subst hnil
  obtain ⟨bs, after, rfl, hbs, hafter, _⟩ := Laid.append htail
  obtain ⟨cs, hs', rfl, hcs, _, _, hhs⟩ := Laid.cons hafter
  obtain ⟨ck, cs₁, rfl, hck, hc₁⟩ := Touching.cons_one (by simpa [keywordWord] using hcs)
  obtain ⟨lp, cs₂, rfl, hlp, hc₂⟩ := Touching.cons_one (by simpa [punctWord] using hc₁)
  obtain ⟨nm, cs₃, rfl, hnm, hc₃⟩ := Touching.cons_one (by simpa [identWord] using hc₂)
  obtain ⟨rp, cs₄, rfl, hrp, hc₄⟩ := Touching.cons_one (by simpa [punctWord] using hc₃)
  simp [Touching] at hc₄; subst hc₄
  have hs₀ : s.rest = k :: (bs ++ ck :: lp :: nm :: rp :: (hs' ++ rest)) := by simpa using hs
  let s₁ := past s k (bs ++ ck :: lp :: nm :: rp :: (hs' ++ rest))
  obtain ⟨b', s₂, hpb, heb, hB⟩ := hb s₁ bs (ck :: lp :: nm :: rp :: (hs' ++ rest))
    hT hP hF hL rfl (by simp [s₁, hl, hs₀]) hbs (by simp) (by simp [hbo])
  have hs₂ : s₂.rest = ck :: lp :: nm :: rp :: (hs' ++ rest) := hB.rest_eq
  let s₃ := past s₂ ck (lp :: nm :: rp :: (hs' ++ rest))
  let s₄ := past s₃ lp (nm :: rp :: (hs' ++ rest))
  let s₅ := past s₄ nm (rp :: (hs' ++ rest))
  let s₆ := past s₅ rp (hs' ++ rest)
  have hl₂ : s₂.left = s₂.rest.length := by rw [hB.left_eq, hs₂]
  have hl₃ : s₃.left = s₃.rest.length := by simp [s₃, hl₂, hs₂]
  have hl₄ : s₄.left = s₄.rest.length := by simp [s₄, s₃, hl₂, hs₂]
  have hl₅ : s₅.left = s₅.rest.length := by simp [s₅, s₄, s₃, hl₂, hs₂]
  have hl₆ : s₆.left = s₆.rest.length := by simp [s₆, s₅, s₄, s₃, hl₂, hs₂]
  obtain ⟨h', s₇, hph, heh, hH⟩ := hh s₆ hs' rest (hB.target_eq.trans hT)
    (hB.probes_eq.trans hP)
    (hB.inFunction_eq.trans hF)
    (fun h => by change s₂.loopDepth ≠ 0; rw [hB.loopDepth_eq]; exact hL h)
    rfl hl₆ hhs hr (by simp [hho])
  refine ⟨.tryCatch ⟨k.span.start, s₇.lastStop⟩ b' name h', s₇, ?_,
    by simp [Stmt.erase, heb, heh],
    leaves_trans (leaves_advance hs₀ hl) (leaves_trans hB
      (leaves_trans (leaves_advance hs₂ hl₂)
        (leaves_trans (leaves_advance (s := s₃) rfl hl₃)
          (leaves_trans (leaves_advance (s := s₄) rfl hl₄)
            (leaves_trans (leaves_advance (s := s₅) rfl hl₅) hH)))))⟩
  simp only [Parse.parseTry]
  rw [Parse.bind_eq (Parse.advance_cons hs₀ (by simp)), Parse.bind_eq hpb,
    Parse.bind_eq (Parse.advance_cons hs₂ (by simp))]
  simp only [Token.isKeyword, hck, beq_self_eq_true, ↓reduceIte, Parse.pure_bind]
  rw [Parse.bind_eq (Parse.expectPunct_ok (s := s₃) rfl (by simp) hlp),
    Parse.bind_eq (readName_ok (s := s₄) rfl hnm (by simpa [exprName] using hn)),
    Parse.bind_eq (Parse.expectPunct_ok (s := s₅) rfl (by simp [hr]) hrp),
    Parse.bind_eq hph, Parse.bind_eq (Parse.spanFrom_eq _ _)]
  rfl

theorem stmt_try {T : Edition} {fn loop : Bool} (f : Nat) (sp : Span) (b h : Stmt) (name : String)
    (hrd : ReadsS T fn loop (Parse.parseTry (Parse.parseBlock f)) (.tryCatch sp b name h)) :
    ReadsS T fn loop (Parse.parseStatement (f + 1)) (.tryCatch sp b name h) := by
  intro s ts rest hT hP hF hL hs hl ht hr he
  obtain ⟨st', s', hp, hst, hL'⟩ := hrd s ts rest hT hP hF hL hs hl ht hr he
  refine ⟨st', s', ?_, hst, hL'⟩
  simp only [Stmt.wordLines, Stmt.lines, List.map_cons, List.map_append] at ht
  obtain ⟨a, b, rfl, ha, _⟩ := Laid.cons ht
  obtain ⟨kw, a', rfl, hkw, _⟩ := Touching.cons_one (by simpa [keywordWord] using ha)
  simp only [Parse.parseStatement]
  rw [Parse.bind_eq (Parse.peek_eq (by simpa using hs))]
  simp only [hkw]
  exact hp

theorem afterOK_closer {e : Expr} (h : e.afterOK [(.punct ")", false)] = true) (b : Bool)
    (x : List (TokenKind × Bool)) : e.afterOK ((.punct ")", b) :: x) = true := by
  rw [Expr.afterOK_congr e (a := (.punct ")", b) :: x) (b := [(.punct ")", false)])
    ⟨rfl, by simp [followObs, Parse.typeArgumentFollowBinary, Parse.typeArgumentFollowStartsExpression],
      by simp [closeObs]⟩]
  exact h

/-- `afterOK_closer` on the tokens after an expression. -/
theorem afterOK_closer_seen {e : Expr} (h : e.afterOK [(.punct ")", false)] = true) {c : Token}
    (hc : c.kind = .punct ")") (rest : List Token) : e.afterOK ((c :: rest).map Token.seen) = true := by
  rw [List.map_cons, Token.seen, hc]; exact afterOK_closer h _ _

/-- A `)` ends an expression. -/
theorem EndsExpr.closer {rp : Token} {r : List Token} (h : rp.kind = .punct ")") : EndsExpr (rp :: r) :=
  ⟨endsAssign_separator h (by simp [separators]), fun u hu => by
    simp at hu; subst hu; rw [h]; exact punct_ne (by decide)⟩


/-- The first line of `if ( test )` or `while ( test )`: the keyword, `(`, the test and `)`. -/
theorem Touching.keywordParen {ts : List Token} {kw : String} {test : Expr}
    (h : Touching ts (keywordWord kw :: punctWord "(" :: test.words ++ [punctWord ")"])) :
    ∃ k lp tts rp, ts = k :: lp :: (tts ++ [rp]) ∧ k.kind = .keyword kw ∧ lp.kind = .punct "(" ∧
      Touching tts test.words ∧ rp.kind = .punct ")" := by
  obtain ⟨k, ts₁, rfl, hk, h₁⟩ := Touching.cons_one (by simpa [keywordWord] using h)
  obtain ⟨lp, ts₂, rfl, hlp, h₂⟩ := Touching.cons_one (by simpa [punctWord] using h₁)
  obtain ⟨tts, ts₃, rfl, htt, h₃⟩ := Touching.append_split h₂
  obtain ⟨rp, ts₄, rfl, hrp, h₄⟩ := Touching.cons_one (by simpa [punctWord] using h₃)
  simp [Touching] at h₄; subst h₄
  exact ⟨k, lp, tts, rp, rfl, hk, hlp, htt, hrp⟩

/-- `if ( test )` and a branch, which `parseBranch` reads, with no `else`. -/
theorem stmt_if_none {T : Edition} {fn loop : Bool} (g : Nat) (hB : BlocksRead T (g + 1) depth) (sp : Span) (test : Expr) (t : Stmt)
    (hw : (Stmt.ifStmt sp test t none).wf T fn loop = true)
    (hdepth : test.blockDepth ≤ depth)
    (ht : ReadsS T fn loop (Parse.parseBranch (g + 1)) t) :
    ReadsS T fn loop (Parse.parseStatement (g + 1 + 1)) (.ifStmt sp test t none) := by
  intro s ts rest hT hP hF hL hs hl hlaid hr hopen
  simp only [Stmt.wf, Bool.and_eq_true, Expr.wfParen] at hw
  obtain ⟨⟨⟨hwe, hae⟩, -⟩, -⟩ := hw
  simp only [Stmt.wordLines, Stmt.lines, List.map_cons] at hlaid
  rw [Stmt.lines_words t 1] at hlaid
  obtain ⟨a, b, rfl, ha, hna, _, hb⟩ := Laid.cons hlaid
  obtain ⟨k, lp, tts, rp, rfl, hk, hlp, htt, hrp⟩ := Touching.keywordParen ha
  have hs' : s.rest = k :: lp :: (tts ++ rp :: (b ++ rest)) := by simpa using hs
  let s₁ := past s k (lp :: (tts ++ rp :: (b ++ rest)))
  let s₂ : ParseState := { s₁ with rest := tts ++ rp :: (b ++ rest), left := s₁.left - 1, lastStop := lp.span.stop }
  have hl₂ : s₂.left = s₂.rest.length := by simp [s₂, s₁, hl, hs']
  obtain ⟨test', s₃, hpt, het, hL₃⟩ := parseExpression_budget test hwe hB hdepth s₂ tts (rp :: (b ++ rest)) hT hP rfl hl₂ htt
    hna.tail.tail.left (by simp) (EndsExpr.closer hrp)
    (afterOK_closer_seen hae hrp _)
  have hs₃ : s₃.rest = rp :: (b ++ rest) := hL₃.rest_eq
  let s₄ : ParseState := { s₃ with rest := b ++ rest, left := s₃.left - 1, lastStop := rp.span.stop }
  have hl₄ : s₄.left = s₄.rest.length := by simp [s₄, hL₃.left_eq]
  obtain ⟨t', s₅, hpb, het', hL₅⟩ := ht s₄ b rest (hL₃.target_eq.trans hT) (hL₃.probes_eq.trans hP) (hL₃.inFunction_eq.trans hF)
    (fun h => by simp only [s₄]; rw [hL₃.loopDepth_eq]; exact hL h) rfl hl₄ hb hr (fun _ => hopen rfl)
  obtain ⟨u, r, rfl⟩ := List.exists_cons_of_ne_nil hr
  have hu : u.kind ≠ .keyword "else" := hopen rfl u rfl
  have hs₅ : s₅.rest = u :: r := hL₅.rest_eq
  refine ⟨.ifStmt ⟨k.span.start, s₅.lastStop⟩ test' t' none, s₅, ?_,
    by simp [Stmt.erase, Stmt.eraseOpt, het, het'],
    leaves_trans (leaves_advance hs' hl) (leaves_trans (leaves_advance (s := s₁) rfl (by simp [s₁, hl, hs']))
      (leaves_trans hL₃ (leaves_trans (leaves_advance hs₃ (by rw [hL₃.left_eq, hs₃])) hL₅)))⟩
  simp only [Parse.parseStatement]
  rw [Parse.bind_eq (Parse.peek_eq hs')]
  simp only [hk]
  rw [Parse.bind_eq (Parse.discard_eq (Parse.advance_eq hs')),
    Parse.bind_eq (Parse.expectPunct_ok (s := s₁) rfl (by simp) hlp), Parse.bind_eq (Parse.budget_eq _),
    Parse.bind_eq hpt, Parse.bind_eq (Parse.expectPunct_ok hs₃ (by simp [hr]) hrp), Parse.bind_eq hpb,
    Parse.bind_eq (Parse.peek_eq hs₅)]
  have hb' : (u.kind == .keyword "else") = false := by simp [hu]
  simp only [Token.isKeyword, hb', Bool.false_eq_true, ↓reduceIte, Parse.pure_bind]
  rw [Parse.bind_eq (Parse.spanFrom_eq _ _)]
  rfl

/-- `if ( test )`, a branch, `else` and a branch, which `parseBranch` reads. -/
theorem stmt_if_some {T : Edition} {fn loop : Bool} (g : Nat) (hB : BlocksRead T (g + 1) depth) (sp : Span) (test : Expr) (t e : Stmt)
    (hw : (Stmt.ifStmt sp test t (some e)).wf T fn loop = true)
    (hdepth : test.blockDepth ≤ depth)
    (ht : ReadsS T fn loop (Parse.parseBranch (g + 1)) t)
    (he : ReadsS T fn loop (Parse.parseBranch (g + 1)) e) :
    ReadsS T fn loop (Parse.parseStatement (g + 1 + 1)) (.ifStmt sp test t (some e)) := by
  intro s ts rest hT hP hF hL hs hl hlaid hr hopen
  simp only [Stmt.wf, Bool.and_eq_true, Expr.wfParen, Bool.not_eq_true'] at hw
  obtain ⟨⟨⟨⟨⟨⟨hwe, hae⟩, -⟩, -⟩, hto⟩, -⟩, -⟩ := hw
  simp only [Stmt.wordLines, Stmt.lines, List.map_cons, List.map_append] at hlaid
  rw [Stmt.lines_words t 1, Stmt.lines_words e 1] at hlaid
  obtain ⟨a, b, rfl, ha, hna, _, hb⟩ := Laid.cons hlaid
  obtain ⟨k, lp, tts, rp, rfl, hk, hlp, htt, hrp⟩ := Touching.keywordParen ha
  obtain ⟨b₁, b₂, rfl, hb₁, hb₂, _⟩ := Laid.append hb
  obtain ⟨el, b₃, rfl, hel, _, _, hb₃⟩ := Laid.cons hb₂
  obtain ⟨ek, el', rfl, hek, h'⟩ := Touching.cons_one (by simpa [keywordWord] using hel)
  simp [Touching] at h'; subst h'
  have hs' : s.rest = k :: lp :: (tts ++ rp :: (b₁ ++ ek :: (b₃ ++ rest))) := by simpa using hs
  let s₁ := past s k (lp :: (tts ++ rp :: (b₁ ++ ek :: (b₃ ++ rest))))
  let s₂ : ParseState := { s₁ with rest := tts ++ rp :: (b₁ ++ ek :: (b₃ ++ rest)), left := s₁.left - 1, lastStop := lp.span.stop }
  have hl₂ : s₂.left = s₂.rest.length := by simp [s₂, s₁, hl, hs']
  obtain ⟨test', s₃, hpt, het, hL₃⟩ := parseExpression_budget test hwe hB hdepth s₂ tts (rp :: (b₁ ++ ek :: (b₃ ++ rest)))
    hT hP rfl hl₂ htt hna.tail.tail.left (by simp) (EndsExpr.closer hrp)
    (afterOK_closer_seen hae hrp _)
  have hs₃ : s₃.rest = rp :: (b₁ ++ ek :: (b₃ ++ rest)) := hL₃.rest_eq
  let s₄ : ParseState := { s₃ with rest := b₁ ++ ek :: (b₃ ++ rest), left := s₃.left - 1, lastStop := rp.span.stop }
  have hl₄ : s₄.left = s₄.rest.length := by simp [s₄, hL₃.left_eq]
  obtain ⟨t', s₅, hpb, het', hL₅⟩ := ht s₄ b₁ (ek :: (b₃ ++ rest)) (hL₃.target_eq.trans hT)
    (hL₃.probes_eq.trans hP)
    (hL₃.inFunction_eq.trans hF) (fun h => by simp only [s₄]; rw [hL₃.loopDepth_eq]; exact hL h) rfl hl₄ hb₁
    (by simp) (fun h => by rw [hto] at h; cases h)
  have hs₅ : s₅.rest = ek :: (b₃ ++ rest) := hL₅.rest_eq
  let s₆ : ParseState := { s₅ with rest := b₃ ++ rest, left := s₅.left - 1, lastStop := ek.span.stop }
  have hl₆ : s₆.left = s₆.rest.length := by simp [s₆, hL₅.left_eq]
  obtain ⟨e', s₇, hpe, hee, hL₇⟩ := he s₆ b₃ rest (hL₅.target_eq.trans (hL₃.target_eq.trans hT))
    (hL₅.probes_eq.trans (hL₃.probes_eq.trans hP))
    (hL₅.inFunction_eq.trans (hL₃.inFunction_eq.trans hF))
    (fun h => by simp only [s₆]; rw [hL₅.loopDepth_eq, hL₃.loopDepth_eq]; exact hL h) rfl hl₆ hb₃ hr
    (fun h => hopen h)
  refine ⟨.ifStmt ⟨k.span.start, s₇.lastStop⟩ test' t' (some e'), s₇, ?_,
    by simp [Stmt.erase, Stmt.eraseOpt, het, het', hee],
    leaves_trans (leaves_advance hs' hl) (leaves_trans (leaves_advance (s := s₁) rfl (by simp [s₁, hl, hs']))
      (leaves_trans hL₃ (leaves_trans (leaves_advance hs₃ (by rw [hL₃.left_eq, hs₃])) (leaves_trans hL₅
        (leaves_trans (leaves_advance hs₅ (by rw [hL₅.left_eq, hs₅])) hL₇)))))⟩
  simp only [Parse.parseStatement]
  rw [Parse.bind_eq (Parse.peek_eq hs')]
  simp only [hk]
  rw [Parse.bind_eq (Parse.discard_eq (Parse.advance_eq hs')),
    Parse.bind_eq (Parse.expectPunct_ok (s := s₁) rfl (by simp) hlp), Parse.bind_eq (Parse.budget_eq _),
    Parse.bind_eq hpt, Parse.bind_eq (Parse.expectPunct_ok hs₃ (by simp) hrp), Parse.bind_eq hpb,
    Parse.bind_eq (Parse.peek_eq hs₅)]
  simp only [Token.isKeyword, hek, beq_self_eq_true, ↓reduceIte]
  rw [Parse.bind_eq (Parse.discard_eq (Parse.advance_cons hs₅ (by simp [hr]))), Parse.bind_eq hpe,
    Parse.pure_bind, Parse.bind_eq (Parse.spanFrom_eq _ _)]
  rfl


theorem Parse.withLoop_ok {α : Type} {body : ParseM α} {s s' : ParseState} {a : α}
    (h : body { s with loopDepth := s.loopDepth + 1 } = .ok a s') :
    Parse.withLoop body s = .ok a { s' with loopDepth := s'.loopDepth - 1 } := by
  simp [Parse.withLoop, modify, modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet, bind, EStateM.bind, h,
    pure, EStateM.pure]

theorem leaves_withLoop {s s' : ParseState} {r : List Token}
    (h : Leaves { s with loopDepth := s.loopDepth + 1 } s' r) :
    Leaves s { s' with loopDepth := s'.loopDepth - 1 } r where
  rest_eq := h.rest_eq
  left_eq := h.left_eq
  eof_eq := h.eof_eq
  inFunction_eq := h.inFunction_eq
  loopDepth_eq := by simp [h.loopDepth_eq]
  target_eq := h.target_eq
  probes_mono := h.probes_mono
  probes_eq := h.probes_eq

/-- `while ( test )` and a body, which `parseBranch` reads in a loop. -/
theorem stmt_while {T : Edition} {fn loop : Bool} (g : Nat) (hB : BlocksRead T (g + 1) depth) (sp : Span) (test : Expr) (body : Stmt)
    (hw : (Stmt.whileStmt sp test body).wf T fn loop = true)
    (hdepth : test.blockDepth ≤ depth)
    (hb : ReadsS T fn true (Parse.parseBranch (g + 1)) body) :
    ReadsS T fn loop (Parse.parseStatement (g + 1 + 1)) (.whileStmt sp test body) := by
  intro s ts rest hT hP hF _ hs hl hlaid hr hopen
  simp only [Stmt.wf, Bool.and_eq_true, Expr.wfParen] at hw
  obtain ⟨⟨⟨hwe, hae⟩, -⟩, -⟩ := hw
  simp only [Stmt.wordLines, Stmt.lines, List.map_cons] at hlaid
  rw [Stmt.lines_words body 1] at hlaid
  obtain ⟨a, b, rfl, ha, hna, _, hbl⟩ := Laid.cons hlaid
  obtain ⟨k, lp, tts, rp, rfl, hk, hlp, htt, hrp⟩ := Touching.keywordParen ha
  have hs' : s.rest = k :: lp :: (tts ++ rp :: (b ++ rest)) := by simpa using hs
  let s₁ := past s k (lp :: (tts ++ rp :: (b ++ rest)))
  let s₂ : ParseState := { s₁ with rest := tts ++ rp :: (b ++ rest), left := s₁.left - 1, lastStop := lp.span.stop }
  have hl₂ : s₂.left = s₂.rest.length := by simp [s₂, s₁, hl, hs']
  obtain ⟨test', s₃, hpt, het, hL₃⟩ := parseExpression_budget test hwe hB hdepth s₂ tts (rp :: (b ++ rest)) hT hP rfl hl₂ htt
    hna.tail.tail.left (by simp) (EndsExpr.closer hrp)
    (afterOK_closer_seen hae hrp _)
  have hs₃ : s₃.rest = rp :: (b ++ rest) := hL₃.rest_eq
  let s₄ : ParseState := { s₃ with rest := b ++ rest, left := s₃.left - 1, lastStop := rp.span.stop }
  let s₄' : ParseState := { s₄ with loopDepth := s₄.loopDepth + 1 }
  have hl₄ : s₄'.left = s₄'.rest.length := by simp [s₄', s₄, hL₃.left_eq]
  obtain ⟨body', s₅, hpb, heb, hL₅⟩ := hb s₄' b rest (hL₃.target_eq.trans hT) (hL₃.probes_eq.trans hP) (hL₃.inFunction_eq.trans hF)
    (fun _ => by simp [s₄']) rfl hl₄ hbl hr (fun h => hopen h)
  refine ⟨.whileStmt ⟨k.span.start, s₅.lastStop⟩ test' body', { s₅ with loopDepth := s₅.loopDepth - 1 }, ?_,
    by simp [Stmt.erase, het, heb],
    leaves_trans (leaves_advance hs' hl) (leaves_trans (leaves_advance (s := s₁) rfl (by simp [s₁, hl, hs']))
      (leaves_trans hL₃ (leaves_trans (leaves_advance hs₃ (by rw [hL₃.left_eq, hs₃])) (leaves_withLoop hL₅))))⟩
  simp only [Parse.parseStatement]
  rw [Parse.bind_eq (Parse.peek_eq hs')]
  simp only [hk]
  rw [Parse.bind_eq (Parse.discard_eq (Parse.advance_eq hs')),
    Parse.bind_eq (Parse.expectPunct_ok (s := s₁) rfl (by simp) hlp), Parse.bind_eq (Parse.budget_eq _),
    Parse.bind_eq hpt, Parse.bind_eq (Parse.expectPunct_ok hs₃ (by simp [hr]) hrp),
    Parse.bind_eq (Parse.withLoop_ok hpb), Parse.bind_eq (Parse.spanFrom_eq _ _)]
  rfl


/-- `for ( const x of e )` or `for ( let x of e )`, and a body, which `parseBranch` reads in a loop. -/
theorem parseForOf_reads {T : Edition} {fn loop : Bool} (h : Nat) (hB : BlocksRead T h depth) (sp : Span) (kind : VarKind) (name : String)
    (it : Expr) (body : Stmt) (hw : (Stmt.forOfStmt sp kind name it body).wf T fn loop = true)
    (hdepth : it.blockDepth ≤ depth)
    (hb : ReadsS T fn true (Parse.parseBranch h) body) :
    ReadsS T fn loop (Parse.parseForOf (h + 1)) (.forOfStmt sp kind name it body) := by
  intro s ts rest hT hP hF _ hs hl hlaid hr hopen
  simp only [Stmt.wf, Bool.and_eq_true, Expr.wfParen] at hw
  obtain ⟨⟨⟨hname, hwe, hae⟩, -⟩, -⟩ := hw
  have hname' : name ∉ Parse.refusedNames := by simpa [exprName] using hname
  simp only [Stmt.wordLines, Stmt.lines, List.map_cons] at hlaid
  rw [Stmt.lines_words body 1] at hlaid
  obtain ⟨a, b, rfl, ha, hna, _, hbl⟩ := Laid.cons hlaid
  simp only [VarKind.word_eq] at ha
  obtain ⟨fk, a₁, rfl, hfk, h₁⟩ := Touching.cons_one (by simpa [keywordWord] using ha)
  obtain ⟨lp, a₂, rfl, hlp, h₂⟩ := Touching.cons_one (by simpa [punctWord] using h₁)
  obtain ⟨kk, a₃, rfl, hkk, h₃⟩ := Touching.cons_one h₂
  obtain ⟨nm, a₄, rfl, hnm, h₄⟩ := Touching.cons_one (by simpa [identWord] using h₃)
  obtain ⟨ofk, a₅, rfl, hofk, h₅⟩ := Touching.cons_one (by simpa [identWord] using h₄)
  obtain ⟨its, a₆, rfl, hit, h₆⟩ := Touching.append_split h₅
  obtain ⟨rp, a₇, rfl, hrp, h₇⟩ := Touching.cons_one (by simpa [punctWord] using h₆)
  simp [Touching] at h₇; subst h₇
  have hs' : s.rest = fk :: lp :: kk :: nm :: ofk :: (its ++ rp :: (b ++ rest)) := by simpa using hs
  let s₁ := past s fk (lp :: (kk :: nm :: ofk :: (its ++ rp :: (b ++ rest))))
  let s₂ := past s₁ lp (kk :: (nm :: ofk :: (its ++ rp :: (b ++ rest))))
  let s₃ := past s₂ kk (nm :: (ofk :: (its ++ rp :: (b ++ rest))))
  let s₄ := past s₃ nm (ofk :: (its ++ rp :: (b ++ rest)))
  let s₅ : ParseState := { s₄ with rest := its ++ rp :: (b ++ rest), left := s₄.left - 1, lastStop := ofk.span.stop }
  have hl₅ : s₅.left = s₅.rest.length := by simp [s₅, s₄, s₃, s₂, s₁, hl, hs']
  obtain ⟨it', s₆, hpi, hei, hL₆⟩ := parseAssign_budget it hwe hB hdepth s₅ its (rp :: (b ++ rest)) hT hP rfl hl₅ hit
    hna.tail.tail.tail.tail.tail.left (by simp)
    (endsAssign_separator hrp (by simp [separators])) (afterOK_closer_seen hae hrp _)
  have hs₆ : s₆.rest = rp :: (b ++ rest) := hL₆.rest_eq
  let s₇ : ParseState := { s₆ with rest := b ++ rest, left := s₆.left - 1, lastStop := rp.span.stop }
  let s₇' : ParseState := { s₇ with loopDepth := s₇.loopDepth + 1 }
  have hl₇ : s₇'.left = s₇'.rest.length := by simp [s₇', s₇, hL₆.left_eq]
  obtain ⟨body', s₈, hpb, heb, hL₈⟩ := hb s₇' b rest (hL₆.target_eq.trans hT) (hL₆.probes_eq.trans hP) (hL₆.inFunction_eq.trans hF)
    (fun _ => by simp [s₇']) rfl hl₇ hbl hr (fun h => hopen h)
  have hlp' : lp.kind ≠ .ident "await" := by rw [hlp]; simp
  refine ⟨.forOfStmt ⟨fk.span.start, s₈.lastStop⟩ kind name it' body', { s₈ with loopDepth := s₈.loopDepth - 1 },
    ?_, by simp [Stmt.erase, hei, heb], ?_⟩
  · simp only [Parse.parseForOf]
    rw [Parse.bind_eq (Parse.advance_eq hs'), Parse.bind_eq (Parse.peek_eq (s := s₁) rfl)]
    rw [Parse.ite_guard (fun h => by simp [Token.isIdent, hlp'] at h)]
    rw [Parse.bind_eq (Parse.expectPunct_ok (s := s₁) rfl (by simp) hlp), Parse.bind_eq (Parse.peek_eq (s := s₂) rfl)]
    cases kind <;> simp only [VarKind.token] at hkk <;>
    simp (config := { decide := true }) only [Token.isPunct, Token.isKeyword, Token.isIdent, beq_self_eq_true, ↓reduceIte, beq_iff_eq,
      Parse.pure_bind, reduceCtorEq, hkk] <;>
    rw [Parse.bind_eq (Parse.discard_eq (Parse.advance_eq (s := s₂) rfl)), Parse.bind_eq (Parse.peek_eq (s := s₃) rfl)] <;>
    simp (config := { decide := true }) only [hnm, reduceCtorEq, beq_iff_eq, ↓reduceIte] <;>
    rw [Parse.pure_bind] <;>
    rw [Parse.bind_eq (readName_ok (s := s₃) rfl hnm hname'), Parse.bind_eq (Parse.peek_eq (s := s₄) rfl)] <;>
    simp (config := { decide := true }) only [beq_self_eq_true, ↓reduceIte,
      Parse.pure_bind, hofk] <;>
    rw [Parse.bind_eq (Parse.discard_eq (Parse.advance_cons (s := s₄) rfl (by simp))), Parse.bind_eq (Parse.budget_eq _),
      Parse.bind_eq hpi, Parse.bind_eq (Parse.expectPunct_ok hs₆ (by simp [hr]) hrp),
      Parse.bind_eq (Parse.withLoop_ok hpb), Parse.bind_eq (Parse.spanFrom_eq _ _)] <;> rfl
  · exact leaves_trans (leaves_advance hs' hl) (leaves_trans (leaves_advance (s := s₁) rfl (by simp [s₁, hl, hs']))
      (leaves_trans (leaves_advance (s := s₂) rfl (by simp [s₂, s₁, hl, hs']))
        (leaves_trans (leaves_advance (s := s₃) rfl (by simp [s₃, s₂, s₁, hl, hs']))
          (leaves_trans (leaves_advance (s := s₄) rfl (by simp [s₄, s₃, s₂, s₁, hl, hs']))
            (leaves_trans hL₆ (leaves_trans (leaves_advance hs₆ (by rw [hL₆.left_eq, hs₆])) (leaves_withLoop hL₈)))))))

/-- `countedFor` looks at the third, fourth and fifth tokens and reads nothing. -/
theorem Parse.countedFor_eq (s : ParseState) :
    Parse.countedFor s = .ok ((s.rest[2]?.getD s.eof).isPunct ";" ||
      (((s.rest[2]?.getD s.eof).isKeyword "const" || (s.rest[2]?.getD s.eof).isIdent "let") &&
        !(s.rest[3]?.getD s.eof).isPunct "[" &&
        !(s.rest[4]?.getD s.eof).isIdent "of" && !(s.rest[4]?.getD s.eof).isKeyword "in")) s := by
  simp only [Parse.countedFor]
  rw [Parse.bind_eq (Parse.peekAt_rest s 2), Parse.bind_eq (Parse.peekAt_rest s 3),
    Parse.bind_eq (Parse.peekAt_rest s 4)]
  rfl

/-- `parseStatement` reads `for … of` with `parseForOf`. -/
theorem stmt_for {T : Edition} {fn loop : Bool} (f : Nat) (sp : Span) (kind : VarKind) (name : String)
    (it : Expr) (body : Stmt) (h : ReadsS T fn loop (Parse.parseForOf f) (.forOfStmt sp kind name it body)) :
    ReadsS T fn loop (Parse.parseStatement (f + 1)) (.forOfStmt sp kind name it body) := by
  intro s ts rest hT hP hF hL hs hl ht hr he
  obtain ⟨st', s', hp, hst', hL'⟩ := h s ts rest hT hP hF hL hs hl ht hr he
  refine ⟨st', s', ?_, hst', hL'⟩
  simp only [Stmt.wordLines, Stmt.lines, List.map_cons] at ht
  obtain ⟨a, b, rfl, ha, _⟩ := Laid.cons ht
  simp only [VarKind.word_eq] at ha
  obtain ⟨fk, a₁, rfl, hfk, h₁⟩ := Touching.cons_one (by simpa [keywordWord] using ha)
  obtain ⟨lp, a₂, rfl, -, h₂⟩ := Touching.cons_one (by simpa [punctWord] using h₁)
  obtain ⟨kk, a₃, rfl, hkk, h₃⟩ := Touching.cons_one h₂
  obtain ⟨nm, a₄, rfl, hnm, h₄⟩ := Touching.cons_one (by simpa [identWord] using h₃)
  obtain ⟨ofk, a₅, rfl, hofk, -⟩ := Touching.cons_one (by simpa [identWord] using h₄)
  have hs' : s.rest = fk :: lp :: kk :: nm :: ofk :: (a₅ ++ (b ++ rest)) := by simpa using hs
  simp only [Parse.parseStatement]
  rw [Parse.bind_eq (Parse.peek_eq hs')]
  simp only [hfk]
  rw [Parse.bind_eq (Parse.countedFor_eq s)]
  simp only [hs', List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
  cases kind <;> simp only [VarKind.token] at hkk <;>
    simp (config := { decide := true }) only [Token.isPunct, Token.isKeyword, Token.isIdent, hkk, hnm, hofk] <;>
      exact hp

/-- The rest of `for ( const [a, , ...r] of e ) body` from the `[`, which
`parseForOfPattern` reads, with `parseBody` reading the body in the loop. -/
theorem parseForOfPattern_reads {T : Edition} (hB : ArrowBlocksRead blk T depth) {fn : Bool} {parseBody : ParseM Stmt} (start : Pos)
    (kind : VarKind) (p : ArrayPattern) (it : Expr) (body : Stmt) (hp : p.wf = true)
    (hwe : it.wfAt T .assign = true) (hae : it.afterOK [(.punct ")", false)] = true)
    (hdepth : it.blockDepth ≤ depth) (hb : ReadsS T fn true parseBody body)
    (s : ParseState) (lb ofk rp : Token) (pts its b rest : List Token) (hT : s.target = T)
    (hP : s.blockArrowProbes = []) (hF : s.inFunction = fn)
    (hs : s.rest = lb :: (pts ++ ofk :: (its ++ rp :: (b ++ rest)))) (hl : s.left = s.rest.length)
    (hpt : Touching pts p.words.tail) (hofk : ofk.kind = .ident "of") (hit : Touching its it.words)
    (hn : GtOK its) (hrp : rp.kind = .punct ")") (hbl : Laid b body.wordLines) (hr : rest ≠ [])
    (hopen : body.openIf = true → ∀ u ∈ rest.head?, u.kind ≠ .keyword "else") :
    ∃ it' body' s', Parse.parseForOfPattern blk parseBody start kind s =
        .ok (.forOfPattern ⟨start, s'.lastStop⟩ kind p it' body') s' ∧
      it'.erase = it.erase ∧ body'.erase = body.erase ∧ Leaves s s' rest := by
  obtain ⟨s₁, hrd, hL₁⟩ := readPattern_reads p hp s lb pts (ofk :: (its ++ rp :: (b ++ rest))) hs hl (by simp) hpt
  have hs₁ : s₁.rest = ofk :: (its ++ rp :: (b ++ rest)) := hL₁.rest_eq
  have hl₁ : s₁.left = s₁.rest.length := by rw [hL₁.left_eq, hL₁.rest_eq]
  let s₂ := past s₁ ofk (its ++ rp :: (b ++ rest))
  have hl₂ : s₂.left = s₂.rest.length := by simp [s₂, hl₁, hs₁]
  have hT₂ : s₂.target = T := by simp [s₂, hL₁.target_eq, hT]
  obtain ⟨it', s₃, hpi, hei, hL₃⟩ := parseAssign_budget it hwe hB hdepth s₂ its (rp :: (b ++ rest)) hT₂
    (hL₁.probes_eq.trans hP) rfl hl₂ hit
    hn (by simp)
    (endsAssign_separator hrp (by simp [separators])) (afterOK_closer_seen hae hrp _)
  have hs₃ : s₃.rest = rp :: (b ++ rest) := hL₃.rest_eq
  let s₄ : ParseState := { s₃ with rest := b ++ rest, left := s₃.left - 1, lastStop := rp.span.stop }
  let s₄' : ParseState := { s₄ with loopDepth := s₄.loopDepth + 1 }
  have hl₄ : s₄'.left = s₄'.rest.length := by simp [s₄', s₄, hL₃.left_eq]
  obtain ⟨body', s₅, hpb, heb, hL₅⟩ := hb s₄' b rest (hL₃.target_eq.trans hT₂)
    (hL₃.probes_eq.trans (hL₁.probes_eq.trans hP))
    (hL₃.inFunction_eq.trans (by simp [s₂, hL₁.inFunction_eq, hF])) (fun _ => by simp [s₄']) rfl hl₄ hbl hr hopen
  refine ⟨it', body', { s₅ with loopDepth := s₅.loopDepth - 1 }, ?_, hei, heb, ?_⟩
  · simp only [Parse.parseForOfPattern]
    rw [Parse.bind_eq hrd, Parse.bind_eq (Parse.peek_eq hs₁),
      if_pos (show ofk.isIdent "of" = true by simp [Token.isIdent, hofk]), Parse.pure_bind,
      Parse.bind_eq (Parse.discard_eq (Parse.advance_cons hs₁ (by simp))), Parse.bind_eq (Parse.budget_eq _),
      Parse.bind_eq hpi, Parse.bind_eq (Parse.expectPunct_ok hs₃ (by simp [hr]) hrp),
      Parse.bind_eq (Parse.withLoop_ok hpb), Parse.bind_eq (Parse.spanFrom_eq _ _)]
    rfl
  · exact leaves_trans hL₁ (leaves_trans (leaves_advance hs₁ hl₁) (leaves_trans hL₃
      (leaves_trans (leaves_advance hs₃ (by rw [hL₃.left_eq, hs₃])) (leaves_withLoop hL₅))))

/-- `for ( const [a, , ...r] of e )` or the same with `let`, and a body, which
`parseBranch` reads in a loop. -/
theorem parseForOf_pattern_reads {T : Edition} {fn loop : Bool} (h : Nat) (hB : BlocksRead T h depth) (sp : Span) (kind : VarKind)
    (p : ArrayPattern) (it : Expr) (body : Stmt) (hw : (Stmt.forOfPattern sp kind p it body).wf T fn loop = true)
    (hdepth : it.blockDepth ≤ depth)
    (hb : ReadsS T fn true (Parse.parseBranch h) body) :
    ReadsS T fn loop (Parse.parseForOf (h + 1)) (.forOfPattern sp kind p it body) := by
  intro s ts rest hT hP hF _ hs hl hlaid hr hopen
  simp only [Stmt.wf, Bool.and_eq_true, Expr.wfParen] at hw
  obtain ⟨⟨⟨hp, hwe, hae⟩, -⟩, -⟩ := hw
  simp only [Stmt.wordLines, Stmt.lines, List.map_cons] at hlaid
  rw [Stmt.lines_words body 1] at hlaid
  obtain ⟨a, b, rfl, ha, hna, _, hbl⟩ := Laid.cons hlaid
  simp only [VarKind.word_eq] at ha
  obtain ⟨fk, a₁, rfl, hfk, h₁⟩ := Touching.cons_one (by simpa [keywordWord] using ha)
  obtain ⟨lp, a₂, rfl, hlp, h₂⟩ := Touching.cons_one (by simpa [punctWord] using h₁)
  obtain ⟨kk, a₃, rfl, hkk, h₃⟩ := Touching.cons_one h₂
  obtain ⟨pts, a₄, rfl, hpt, h₄⟩ := Touching.append_split h₃
  rw [ArrayPattern.words_open] at hpt
  obtain ⟨lb, pts', rfl, hlb, hpt'⟩ := Touching.cons_one hpt
  obtain ⟨ofk, a₅, rfl, hofk, h₅⟩ := Touching.cons_one (by simpa [identWord] using h₄)
  obtain ⟨its, a₆, rfl, hit, h₆⟩ := Touching.append_split h₅
  obtain ⟨rp, a₇, rfl, hrp, h₇⟩ := Touching.cons_one (by simpa [punctWord] using h₆)
  simp [Touching] at h₇; subst h₇
  have hs' : s.rest = fk :: lp :: kk :: lb :: (pts' ++ ofk :: (its ++ rp :: (b ++ rest))) := by simpa using hs
  let s₁ := past s fk (lp :: kk :: lb :: (pts' ++ ofk :: (its ++ rp :: (b ++ rest))))
  let s₂ := past s₁ lp (kk :: lb :: (pts' ++ ofk :: (its ++ rp :: (b ++ rest))))
  let s₃ := past s₂ kk (lb :: (pts' ++ ofk :: (its ++ rp :: (b ++ rest))))
  have hl₃ : s₃.left = s₃.rest.length := by simp [s₃, s₂, s₁, hl, hs']
  obtain ⟨it', body', s', hpp, hei, heb, hL'⟩ := parseForOfPattern_reads hB fk.span.start kind p it body hp hwe hae hdepth hb
    s₃ lb ofk rp pts' its b rest hT hP hF rfl hl₃ hpt' hofk hit hna.tail.tail.tail.tail.right.tail.left hrp hbl hr hopen
  have hlp' : lp.kind ≠ .ident "await" := by rw [hlp]; simp
  refine ⟨.forOfPattern ⟨fk.span.start, s'.lastStop⟩ kind p it' body', s', ?_, by simp [Stmt.erase, hei, heb], leaves_trans (leaves_advance hs' hl)
    (leaves_trans (leaves_advance (s := s₁) rfl (by simp [s₁, hl, hs']))
      (leaves_trans (leaves_advance (s := s₂) rfl (by simp [s₂, s₁, hl, hs'])) hL'))⟩
  simp only [Parse.parseForOf]
  rw [Parse.bind_eq (Parse.advance_eq hs'), Parse.bind_eq (Parse.peek_eq (s := s₁) rfl)]
  rw [Parse.ite_guard (fun h => by simp [Token.isIdent, hlp'] at h)]
  rw [Parse.bind_eq (Parse.expectPunct_ok (s := s₁) rfl (by simp) hlp), Parse.bind_eq (Parse.peek_eq (s := s₂) rfl)]
  cases kind <;> simp only [VarKind.token] at hkk <;>
    simp (config := { decide := true }) only [Token.isPunct, Token.isKeyword, Token.isIdent, beq_self_eq_true,
      ↓reduceIte, beq_iff_eq, Parse.pure_bind, reduceCtorEq, hkk] <;>
    rw [Parse.bind_eq (Parse.discard_eq (Parse.advance_eq (s := s₂) rfl)), Parse.bind_eq (Parse.peek_eq (s := s₃) rfl)] <;>
    simp only [hlb] <;> exact hpp

/-- `parseStatement` reads `for` and a pattern before `of` with `parseForOf`:
`countedFor` sees the `[` after `const` or `let`. -/
theorem stmt_forPattern {T : Edition} {fn loop : Bool} (f : Nat) (sp : Span) (kind : VarKind) (p : ArrayPattern)
    (it : Expr) (body : Stmt) (h : ReadsS T fn loop (Parse.parseForOf f) (.forOfPattern sp kind p it body)) :
    ReadsS T fn loop (Parse.parseStatement (f + 1)) (.forOfPattern sp kind p it body) := by
  intro s ts rest hT hP hF hL hs hl ht hr he
  obtain ⟨st', s', hp, hst', hL'⟩ := h s ts rest hT hP hF hL hs hl ht hr he
  refine ⟨st', s', ?_, hst', hL'⟩
  simp only [Stmt.wordLines, Stmt.lines, List.map_cons] at ht
  obtain ⟨a, b, rfl, ha, _⟩ := Laid.cons ht
  simp only [VarKind.word_eq] at ha
  obtain ⟨fk, a₁, rfl, hfk, h₁⟩ := Touching.cons_one (by simpa [keywordWord] using ha)
  obtain ⟨lp, a₂, rfl, -, h₂⟩ := Touching.cons_one (by simpa [punctWord] using h₁)
  obtain ⟨kk, a₃, rfl, hkk, h₃⟩ := Touching.cons_one h₂
  obtain ⟨pts, a₄, rfl, hpt, -⟩ := Touching.append_split h₃
  rw [ArrayPattern.words_open] at hpt
  obtain ⟨lb, pts', rfl, hlb, -⟩ := Touching.cons_one hpt
  have hs' : s.rest = fk :: lp :: kk :: lb :: (pts' ++ (a₄ ++ (b ++ rest))) := by simpa using hs
  simp only [Parse.parseStatement]
  rw [Parse.bind_eq (Parse.peek_eq hs')]
  simp only [hfk]
  rw [Parse.bind_eq (Parse.countedFor_eq s)]
  simp only [hs', List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
  cases kind <;> simp only [VarKind.token] at hkk <;>
    simp (config := { decide := true }) only [Token.isPunct, Token.isKeyword, Token.isIdent, hkk, hlb] <;>
      exact hp

/-- `p`, when the next token is not `stop`. -/
theorem Parse.unlessPunct_some {α : Type} {stop : String} {p : ParseM α} {s s' : ParseState} {x : Token}
    {r : List Token} {a : α} (hs : s.rest = x :: r) (hx : x.kind ≠ .punct stop) (hp : p s = .ok a s') :
    Parse.unlessPunct stop p s = .ok (some a) s' := by
  simp only [Parse.unlessPunct]
  rw [Parse.bind_eq (Parse.peek_eq hs)]
  have hb : x.isPunct stop = false := by simp [Token.isPunct, hx]
  simp only [hb, Bool.false_eq_true, ↓reduceIte, Parse.pure_bind]
  rw [Parse.bind_eq hp]
  rfl

/-- Nothing, when the next token is `stop`. -/
theorem Parse.unlessPunct_none {α : Type} {stop : String} {p : ParseM α} {s : ParseState} {x : Token}
    {r : List Token} (hs : s.rest = x :: r) (hx : x.kind = .punct stop) :
    Parse.unlessPunct stop p s = .ok none s := by
  simp only [Parse.unlessPunct]
  rw [Parse.bind_eq (Parse.peek_eq hs)]
  simp only [Token.isPunct, hx, beq_self_eq_true, ↓reduceIte]
  rfl

mutual

theorem Expr.inFree_erase : ∀ e : Expr, e.erase.inFree = e.inFree
  | .regexp .. => rfl
  | .arrowBlock .. => rfl
  | .ident .. | .number .. | .bigint .. | .string .. | .bool .. | .null _ | .this _ | .object .. | .paren ..
  | .new .. => rfl
  | .array _ es => by simp only [Expr.erase, Expr.inFree]; exact Expr.inFreeList_eraseAll es
  | .member _ e _ => by simp only [Expr.erase, Expr.inFree]; exact Expr.inFree_erase e
  | .optMember _ e _ => by simp only [Expr.erase, Expr.inFree]; exact Expr.inFree_erase e
  | .index _ e _ | .optIndex _ e _ => by simp only [Expr.erase, Expr.inFree]; exact Expr.inFree_erase e
  | .call _ e _ => by simp only [Expr.erase, Expr.inFree]; exact Expr.inFree_erase e
  | .unary _ _ e => by simp only [Expr.erase, Expr.inFree]; exact Expr.inFree_erase e
  | .prefix _ _ e => by simp only [Expr.erase, Expr.inFree]; exact Expr.inFree_erase e
  | .postfix _ _ e => by simp only [Expr.erase, Expr.inFree]; exact Expr.inFree_erase e
  | .arrow _ _ _ e => by simp only [Expr.erase, Expr.inFree]; exact Expr.inFree_erase e
  | .cond _ a _ c => by simp only [Expr.erase, Expr.inFree, Expr.inFree_erase a, Expr.inFree_erase c]
  | .assign _ _ a b => by simp only [Expr.erase, Expr.inFree, Expr.inFree_erase a, Expr.inFree_erase b]
  | .binary _ _ l r => by simp only [Expr.erase, Expr.inFree, Expr.inFree_erase l, Expr.inFree_erase r]
  | .asConst _ e => by simp only [Expr.erase, Expr.inFree]; exact Expr.inFree_erase e
  | .satisfies _ e _ => by simp only [Expr.erase, Expr.inFree]; exact Expr.inFree_erase e
  | .spread _ e => by simp only [Expr.erase, Expr.inFree]; exact Expr.inFree_erase e

theorem Expr.inFreeList_eraseAll : ∀ es : List Expr, Expr.inFreeList (Expr.eraseAll es) = Expr.inFreeList es
  | [] => rfl
  | e :: es => by simp only [Expr.eraseAll, Expr.inFreeList, Expr.inFree_erase e, Expr.inFreeList_eraseAll es]

end

theorem VarDecl.inFree_erase (d : VarDecl) : d.erase.inFree = d.inFree := by
  obtain ⟨kind, name, type, init⟩ := d
  cases init <;> simp [VarDecl.erase, VarDecl.inFree, Expr.inFree_erase]

/-- The tokens of a declaration: `const` or `let`, the name, and then `:`, `=` or `;`. -/
theorem VarDecl.three_tokens {ts : List Token} (d : VarDecl) (h : Touching ts d.words) :
    ∃ kw nm x ts', ts = kw :: nm :: x :: ts' ∧ kw.kind = d.kind.token ∧ nm.kind = .ident d.name ∧
      (x.kind = .punct ":" ∨ x.kind = .punct "=" ∨ x.kind = .punct ";") := by
  have hk := h.kinds
  obtain ⟨kind, name, type, init⟩ := d
  have hw : ∃ x ws, (VarDecl.words ⟨kind, name, type, init⟩).flatten = kind.token :: .ident name :: x :: ws ∧
      (x = .punct ":" ∨ x = .punct "=" ∨ x = .punct ";") := by
    rcases type with _ | t <;> rcases init with _ | e <;>
      simp [VarDecl.words, VarKind.word_eq, typeAnnotation, identWord, punctWord]
  obtain ⟨x, ws, hx, hxk⟩ := hw
  rw [hx] at hk
  match ts, hk with
  | [_], hk | [_, _], hk => simp at hk
  | a :: b :: c :: ts', hk =>
    simp only [List.map_cons, List.cons.injEq] at hk
    exact ⟨a, b, c, ts', rfl, hk.1, hk.2.1, hk.2.2.1 ▸ hxk⟩

/-- The declaration at the start of a counted `for`, up to its `;`. -/
theorem parseForDeclaration_reads {T : Edition} (hB : ArrowBlocksRead blk T depth) (d : VarDecl) (hd : d.wf T = true) (hi : d.inFree = true)
    (hdepth : d.blockDepth ≤ depth)
    (s : ParseState) (ts rest : List Token) (hT : s.target = T) (hP : s.blockArrowProbes = []) (hs : s.rest = ts ++ rest)
    (hl : s.left = s.rest.length) (ht : Touching ts d.words) (hn : GtOK ts) :
    ∃ d' s' ts' semi, ts = ts' ++ [semi] ∧ semi.kind = .punct ";" ∧ Parse.parseForDeclaration blk s = .ok d' s' ∧
      d'.erase = d.erase ∧ Leaves s s' (semi :: rest) := by
  obtain ⟨d', s', ts', semi, hts, hsemi, hp, hd', hL⟩ := parseDeclaration_reads hB d hd hdepth s ts rest hT hP hs hl ht hn
  refine ⟨d', s', ts', semi, hts, hsemi, ?_, hd', hL⟩
  have hi' : d'.inFree = true := by rw [← VarDecl.inFree_erase, hd', VarDecl.inFree_erase]; exact hi
  obtain ⟨kw, nm, x, ts'', hts', hkw, -, -⟩ := VarDecl.three_tokens d ht
  have hs' : s.rest = kw :: (nm :: x :: ts'' ++ rest) := by rw [hs, hts']; simp
  have hk : (kw.isKeyword "const" || kw.isIdent "let") = true := by
    simp only [Token.isKeyword, Token.isIdent, hkw]; cases d.kind <;> simp [VarKind.token]
  simp only [Parse.parseForDeclaration]
  rw [Parse.bind_eq (Parse.peek_eq hs'), if_pos hk, Parse.pure_bind, Parse.bind_eq hp,
    Parse.ite_guard (fun h => absurd h (by simp [hi']))]
  rfl

/-- The first part of a counted `for` and its `;`: nothing, or a declaration. -/
theorem forInit_reads {T : Edition} (hB : ArrowBlocksRead blk T depth) (init : Option VarDecl) (hw : VarDecl.forWF T init = true)
    (hdepth : VarDecl.blockDepthOpt init ≤ depth)
    (s : ParseState) (ts rest : List Token) (hT : s.target = T) (hP : s.blockArrowProbes = []) (hs : s.rest = ts ++ rest)
    (hl : s.left = s.rest.length) (ht : Touching ts (forInitWords init)) (hn : GtOK ts)
    (hr : rest ≠ []) :
    ∃ i' s₁ semi s₂, Parse.unlessPunct ";" (Parse.parseForDeclaration blk) s = .ok i' s₁ ∧
      Parse.expectPunct ";" s₁ = .ok semi s₂ ∧ i'.map VarDecl.erase = init.map VarDecl.erase ∧
      Leaves s s₂ rest := by
  cases init with
  | none =>
    obtain ⟨semi, ts', rfl, hsemi, h'⟩ := Touching.cons_one (by simpa [forInitWords, punctWord] using ht)
    simp [Touching] at h'; subst h'
    have hs' : s.rest = semi :: rest := by simpa using hs
    exact ⟨none, s, semi, _, Parse.unlessPunct_none hs' hsemi, Parse.expectPunct_ok hs' hr hsemi, rfl,
      leaves_advance hs' hl⟩
  | some d =>
    simp only [VarDecl.forWF, Bool.and_eq_true] at hw
    simp only [forInitWords] at ht
    obtain ⟨d', s', ts', semi, rfl, hsemi, hp, hd', hL⟩ :=
      parseForDeclaration_reads hB d hw.1 hw.2 hdepth s ts rest hT hP hs hl ht hn
    obtain ⟨kw, nm, x, ts'', hts, hkw, -, -⟩ := VarDecl.three_tokens d ht
    have hkw' : kw.kind ≠ .punct ";" := by rw [hkw]; cases d.kind <;> simp [VarKind.token]
    have hs' : s.rest = kw :: (nm :: x :: ts'' ++ rest) := by rw [hs, hts]; simp
    exact ⟨some d', s', semi, _, Parse.unlessPunct_some hs' hkw' hp, Parse.expectPunct_ok hL.rest_eq hr hsemi,
      by simp [hd'], leaves_trans hL (leaves_advance hL.rest_eq (by rw [hL.left_eq, hL.rest_eq]))⟩

/-- The test or the update of a counted `for`, or nothing, before the `;` or
`)` that `stop` names. -/
theorem forPart_reads {T : Edition} (hB : ArrowBlocksRead blk T depth) {stop : String} (hstop : stop = ";" ∨ stop = ")") (o : Option Expr)
    (hw : Expr.optWF T stop o = true) (hdepth : Expr.blockDepthOpt o ≤ depth)
    (s : ParseState) (ts : List Token) (c : Token) (rest : List Token)
    (hT : s.target = T) (hP : s.blockArrowProbes = []) (hs : s.rest = ts ++ c :: rest) (hl : s.left = s.rest.length)
    (ht : Touching ts (optWords o)) (hn : GtOK ts) (hc : c.kind = .punct stop) :
    ∃ o' s', Parse.unlessPunct stop (do Parse.parseExpression blk (← Parse.budget)) s = .ok o' s' ∧
      o'.map Expr.erase = o.map Expr.erase ∧ Leaves s s' (c :: rest) := by
  cases o with
  | none =>
    simp [optWords, Touching] at ht; subst ht
    have hs' : s.rest = c :: rest := by simpa using hs
    exact ⟨none, s, Parse.unlessPunct_none hs' hc, rfl, Leaves.refl hs' (by rw [hl, hs'])⟩
  | some e =>
    simp only [Expr.optWF, Bool.and_eq_true] at hw
    simp only [optWords] at ht
    obtain ⟨x, ts', rfl, hx⟩ := Touching.head ht
    have hxs : x.kind ≠ .punct stop := fun h => by
      rw [h] at hx; rcases hstop with rfl | rfl <;> simp [startsExpr] at hx
    have hE : EndsExpr (c :: rest) := ⟨endsAssign_separator hc (by rcases hstop with rfl | rfl <;> simp [separators]),
      fun u hu => by simp at hu; subst hu; rw [hc]; rcases hstop with rfl | rfl <;> exact punct_ne (by decide)⟩
    have ha : e.afterOK ((c :: rest).map Token.seen) = true := by
      rcases hstop with rfl | rfl
      · exact afterOK_semicolon_seen hw.2 hc _
      · exact afterOK_closer_seen hw.2 hc _
    have hs' : s.rest = x :: (ts' ++ c :: rest) := by simpa using hs
    obtain ⟨e', s', hp, he', hL⟩ := parseExpression_budget e hw.1 hB hdepth s (x :: ts') (c :: rest) hT hP hs hl ht hn
      (by simp) hE ha
    refine ⟨some e', s', Parse.unlessPunct_some hs' hxs ?_, by simp [he'], hL⟩
    rw [Parse.bind_eq (Parse.budget_eq _)]
    exact hp

/-- `for ( init ; test ; update )` and a body, which `parseBranch` reads in a loop. -/
theorem parseFor_reads {T : Edition} {fn loop : Bool} (h : Nat) (hB : BlocksRead T h depth) (sp : Span) (init : Option VarDecl)
    (test update : Option Expr) (body : Stmt) (hw : (Stmt.forStmt sp init test update body).wf T fn loop = true)
    (hdepth : max (VarDecl.blockDepthOpt init)
      (max (Expr.blockDepthOpt test) (Expr.blockDepthOpt update)) ≤ depth)
    (hb : ReadsS T fn true (Parse.parseBranch h) body) :
    ReadsS T fn loop (Parse.parseFor (h + 1)) (.forStmt sp init test update body) := by
  intro s ts rest hT hP hF _ hs hl hlaid hr hopen
  simp only [Stmt.wf, Bool.and_eq_true] at hw
  obtain ⟨⟨⟨⟨hwi, hwt⟩, hwu⟩, -⟩, -⟩ := hw
  simp only [Stmt.wordLines, Stmt.lines, List.map_cons] at hlaid
  rw [Stmt.lines_words body 1] at hlaid
  obtain ⟨a, b, rfl, ha, hna, _, hbl⟩ := Laid.cons hlaid
  simp only [List.append_assoc, List.cons_append] at ha
  obtain ⟨fk, a₁, rfl, hfk, h₁⟩ := Touching.cons_one (by simpa [keywordWord] using ha)
  obtain ⟨lp, a₂, rfl, hlp, h₂⟩ := Touching.cons_one (by simpa [punctWord] using h₁)
  obtain ⟨its, a₃, rfl, hit, h₃⟩ := Touching.append_split h₂
  obtain ⟨tts, a₄, rfl, htt, h₄⟩ := Touching.append_split h₃
  obtain ⟨semi, a₅, rfl, hsemi, h₅⟩ := Touching.cons_one (by simpa [punctWord] using h₄)
  obtain ⟨uts, a₆, rfl, hut, h₆⟩ := Touching.append_split h₅
  obtain ⟨rp, a₇, rfl, hrp, h₇⟩ := Touching.cons_one (by simpa [punctWord] using h₆)
  simp [Touching] at h₇; subst h₇
  have hs' : s.rest = fk :: lp :: (its ++ (tts ++ semi :: (uts ++ rp :: (b ++ rest)))) := by simpa using hs
  let s₁ := past s fk (lp :: (its ++ (tts ++ semi :: (uts ++ rp :: (b ++ rest)))))
  let s₂ := past s₁ lp (its ++ (tts ++ semi :: (uts ++ rp :: (b ++ rest))))
  have hl₂ : s₂.left = s₂.rest.length := by simp [s₂, s₁, hl, hs']
  obtain ⟨i', s₃, semi₁, s₄, hpi, hps₁, hei, hL₄⟩ := forInit_reads hB init hwi (by omega) s₂ its
    (tts ++ semi :: (uts ++ rp :: (b ++ rest))) hT hP rfl hl₂ hit hna.tail.tail.left
    (by simp)
  have hl₄ : s₄.left = s₄.rest.length := by rw [hL₄.left_eq, hL₄.rest_eq]
  obtain ⟨t', s₅, hpt, het, hL₅⟩ := forPart_reads hB (.inl rfl) test hwt (by omega) s₄ tts semi (uts ++ rp :: (b ++ rest))
    (hL₄.target_eq.trans hT) (hL₄.probes_eq.trans hP) hL₄.rest_eq hl₄ htt hna.tail.tail.right.left hsemi
  have hs₅ : s₅.rest = semi :: (uts ++ rp :: (b ++ rest)) := hL₅.rest_eq
  let s₆ : ParseState := { s₅ with rest := uts ++ rp :: (b ++ rest), left := s₅.left - 1, lastStop := semi.span.stop }
  have hl₆ : s₆.left = s₆.rest.length := by simp [s₆, hL₅.left_eq]
  obtain ⟨u', s₇, hpu, heu, hL₇⟩ := forPart_reads hB (.inr rfl) update hwu (by omega) s₆ uts rp (b ++ rest)
    (hL₅.target_eq.trans (hL₄.target_eq.trans hT)) (hL₅.probes_eq.trans (hL₄.probes_eq.trans hP)) rfl hl₆ hut
    hna.tail.tail.right.right.tail.left hrp
  have hs₇ : s₇.rest = rp :: (b ++ rest) := hL₇.rest_eq
  let s₈ : ParseState := { s₇ with rest := b ++ rest, left := s₇.left - 1, lastStop := rp.span.stop }
  let s₈' : ParseState := { s₈ with loopDepth := s₈.loopDepth + 1 }
  have hl₈ : s₈'.left = s₈'.rest.length := by simp [s₈', s₈, hL₇.left_eq]
  have hK₇ : Kept s₂ s₇ := ((hL₄.toKept.trans hL₅.toKept).trans (Kept.past _ _ _)).trans hL₇.toKept
  obtain ⟨body', s₉, hpb, heb, hL₉⟩ := hb s₈' b rest (hK₇.target_eq.trans hT)
    (hL₇.probes_eq.trans (hL₅.probes_eq.trans (hL₄.probes_eq.trans hP))) (hK₇.inFunction_eq.trans hF)
    (fun _ => by simp [s₈']) rfl hl₈ hbl hr (fun h => hopen h)
  refine ⟨.forStmt ⟨fk.span.start, s₉.lastStop⟩ i' t' u' body', { s₉ with loopDepth := s₉.loopDepth - 1 }, ?_,
    by simp [Stmt.erase, hei, het, heu, heb], ?_⟩
  · simp only [Parse.parseFor]
    rw [Parse.bind_eq (Parse.advance_eq hs'), Parse.bind_eq (Parse.expectPunct_ok (s := s₁) rfl (by simp) hlp),
      Parse.bind_eq hpi, Parse.bind_eq hps₁, Parse.bind_eq hpt,
      Parse.bind_eq (Parse.expectPunct_ok hs₅ (by simp) hsemi), Parse.bind_eq hpu,
      Parse.bind_eq (Parse.expectPunct_ok hs₇ (by simp [hr]) hrp), Parse.bind_eq (Parse.withLoop_ok hpb),
      Parse.bind_eq (Parse.spanFrom_eq _ _)]
    rfl
  · exact leaves_trans (leaves_advance hs' hl) (leaves_trans (leaves_advance (s := s₁) rfl (by simp [s₁, hl, hs']))
      (leaves_trans hL₄ (leaves_trans hL₅ (leaves_trans (leaves_advance hs₅ (by rw [hL₅.left_eq, hs₅]))
        (leaves_trans hL₇ (leaves_trans (leaves_advance hs₇ (by rw [hL₇.left_eq, hs₇])) (leaves_withLoop hL₉)))))))

/-- `parseStatement` reads a counted `for` with `parseFor`. -/
theorem stmt_counted {T : Edition} {fn loop : Bool} (f : Nat) (sp : Span) (init : Option VarDecl)
    (test update : Option Expr) (body : Stmt)
    (h : ReadsS T fn loop (Parse.parseFor f) (.forStmt sp init test update body)) :
    ReadsS T fn loop (Parse.parseStatement (f + 1)) (.forStmt sp init test update body) := by
  intro s ts rest hT hP hF hL hs hl ht hr he
  obtain ⟨st', s', hp, hst', hL'⟩ := h s ts rest hT hP hF hL hs hl ht hr he
  refine ⟨st', s', ?_, hst', hL'⟩
  simp only [Stmt.wordLines, Stmt.lines, List.map_cons] at ht
  obtain ⟨a, b, rfl, ha, _⟩ := Laid.cons ht
  simp only [List.append_assoc, List.cons_append] at ha
  obtain ⟨fk, a₁, rfl, hfk, h₁⟩ := Touching.cons_one (by simpa [keywordWord] using ha)
  obtain ⟨lp, a₂, rfl, -, h₂⟩ := Touching.cons_one (by simpa [punctWord] using h₁)
  obtain ⟨its, a₃, rfl, hit, -⟩ := Touching.append_split h₂
  have hc : Parse.countedFor s = .ok true s := by
    rw [Parse.countedFor_eq s]
    cases init with
    | none =>
      obtain ⟨semi, ts', rfl, hsemi, h'⟩ := Touching.cons_one (by simpa [forInitWords, punctWord] using hit)
      simp [Touching] at h'; subst h'
      have hs' : s.rest = fk :: lp :: semi :: (a₃ ++ (b ++ rest)) := by simpa using hs
      simp [hs', Token.isPunct, hsemi]
    | some d =>
      obtain ⟨kw, nm, x, ts', rfl, hkw, hnm, hx⟩ := VarDecl.three_tokens d (by simpa [forInitWords] using hit)
      have hs' : s.rest = fk :: lp :: kw :: nm :: x :: (ts' ++ (a₃ ++ (b ++ rest))) := by simpa using hs
      simp only [hs', List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
      simp only [Token.isPunct, Token.isKeyword, Token.isIdent, hkw, hnm]
      rcases hx with hx | hx | hx <;> cases d.kind <;> simp [VarKind.token, hx]
  have hs' : s.rest = fk :: (lp :: (its ++ a₃) ++ (b ++ rest)) := by simpa using hs
  simp only [Parse.parseStatement]
  rw [Parse.bind_eq (Parse.peek_eq hs')]
  simp only [hfk]
  rw [Parse.bind_eq hc]
  simp only [↓reduceIte]
  exact hp


/-! ### `switch` -/

mutual

theorem Expr.lessFree_erase : ∀ e : Expr, e.erase.lessFree = e.lessFree
  | .regexp .. => rfl
  | .arrowBlock .. => rfl
  | .ident .. | .number .. | .bigint .. | .string .. | .bool .. | .null _ | .this _ => rfl
  | .array _ es => by simp only [Expr.erase, Expr.lessFree]; exact Expr.lessFreeList_eraseAll es
  | .object _ ps => by simp only [Expr.erase, Expr.lessFree]; exact Property.lessFreeList_eraseAll ps
  | .paren _ e => by simp only [Expr.erase, Expr.lessFree]; exact Expr.lessFree_erase e
  | .member _ e _ => by simp only [Expr.erase, Expr.lessFree]; exact Expr.lessFree_erase e
  | .optMember _ e _ => by simp only [Expr.erase, Expr.lessFree]; exact Expr.lessFree_erase e
  | .arrow _ _ _ e => by simp only [Expr.erase, Expr.lessFree]; exact Expr.lessFree_erase e
  | .unary _ _ e => by simp only [Expr.erase, Expr.lessFree]; exact Expr.lessFree_erase e
  | .prefix _ _ e => by simp only [Expr.erase, Expr.lessFree]; exact Expr.lessFree_erase e
  | .postfix _ _ e => by simp only [Expr.erase, Expr.lessFree]; exact Expr.lessFree_erase e
  | .index _ a b | .optIndex _ a b => by simp only [Expr.erase, Expr.lessFree, Expr.lessFree_erase a, Expr.lessFree_erase b]
  | .assign _ _ a b => by simp only [Expr.erase, Expr.lessFree, Expr.lessFree_erase a, Expr.lessFree_erase b]
  | .call _ c as => by
    simp only [Expr.erase, Expr.lessFree, Expr.lessFree_erase c, Expr.lessFreeList_eraseAll as]
  | .new _ _ _ as => by simp only [Expr.erase, Expr.lessFree]; exact Expr.lessFreeList_eraseAll as
  | .cond _ a b c => by
    simp only [Expr.erase, Expr.lessFree, Expr.lessFree_erase a, Expr.lessFree_erase b, Expr.lessFree_erase c]
  | .binary _ _ l r => by simp only [Expr.erase, Expr.lessFree, Expr.lessFree_erase l, Expr.lessFree_erase r]
  | .asConst _ e => by simp only [Expr.erase, Expr.lessFree]; exact Expr.lessFree_erase e
  | .satisfies _ e _ => by simp only [Expr.erase, Expr.lessFree]; exact Expr.lessFree_erase e
  | .spread _ e => by simp only [Expr.erase, Expr.lessFree]; exact Expr.lessFree_erase e

theorem Expr.lessFreeList_eraseAll : ∀ es : List Expr, Expr.lessFreeList (Expr.eraseAll es) = Expr.lessFreeList es
  | [] => rfl
  | e :: es => by
    simp only [Expr.eraseAll, Expr.lessFreeList, Expr.lessFree_erase e, Expr.lessFreeList_eraseAll es]

theorem Property.lessFreeList_eraseAll : ∀ ps : List Property,
    Property.lessFreeList (Property.eraseAll ps) = Property.lessFreeList ps
  | [] => rfl
  | .shorthand _ _ :: ps => by
    simp only [Property.eraseAll, Property.erase, Property.lessFreeList, Property.lessFreeList_eraseAll ps]
  | .keyValue _ _ v :: ps => by
    simp only [Property.eraseAll, Property.erase, Property.lessFreeList, Expr.lessFree_erase v,
      Property.lessFreeList_eraseAll ps]
  | .spread _ v :: ps => by
    simp only [Property.eraseAll, Property.erase, Property.lessFreeList, Expr.lessFree_erase v,
      Property.lessFreeList_eraseAll ps]

end

mutual

/-- Without a `<` or `<<`, what the parser checks after an expression depends
only on the first token after it. -/
theorem Expr.afterOK_head : ∀ (e : Expr) {a b : List (TokenKind × Bool)}, e.lessFree = true →
    (a.map Prod.fst).head? = (b.map Prod.fst).head? →
    e.afterOK a = e.afterOK b
  | .regexp .., _, _, _, _ => rfl
  | .this .., _, _, _, _ => rfl
  | .binary _ op l r, a, b, hf, h => by
    simp only [Expr.lessFree, Bool.and_eq_true, bne_iff_ne, ne_eq] at hf
    obtain ⟨⟨⟨h1, h2⟩, hl⟩, hr⟩ := hf
    obtain ⟨k, ks, hk, _⟩ := binOp_head op
    have hop : (op == .lt || op == .shl) = false := by simp [h1, h2]
    simp only [Expr.afterOK, hop, Bool.false_eq_true, ↓reduceIte, Bool.true_and]
    congr 1
    · exact Expr.afterOK_head l hl (by simp [hk])
    · exact Expr.afterOK_head r hr h
  | .paren _ i, a, b, hf, h => by
    simp only [Expr.lessFree] at hf
    simp only [Expr.afterOK, notFirst, h, Expr.afterOK_head i (a := (.punct ")", false) :: a) (b := (.punct ")", false) :: b) hf rfl]
  | .member _ o _, _, _, hf, _ => by
    simp only [Expr.lessFree] at hf
    simp only [Expr.afterOK]; exact Expr.afterOK_head o hf rfl
  | .optMember _ o _, _, _, hf, _ => by
    simp only [Expr.lessFree] at hf
    simp only [Expr.afterOK]; exact Expr.afterOK_head o hf rfl
  | .arrow _ _ _ b, _, _, hf, h => by
    simp only [Expr.lessFree] at hf; simp only [Expr.afterOK]; exact Expr.afterOK_head b hf h
  | .index _ o i, a, b, hf, h | .optIndex _ o i, a, b, hf, h => by
    simp only [Expr.lessFree, Bool.and_eq_true] at hf
    simp only [Expr.afterOK]
    congr 1
    · exact Expr.afterOK_head o hf.1 (by simp)
    · exact Expr.afterOK_head i hf.2 rfl
  | .call _ c as, a, b, hf, h => by
    simp only [Expr.lessFree, Bool.and_eq_true] at hf
    simp only [Expr.afterOK]
    congr 1
    · exact Expr.afterOK_head c hf.1 (by simp [enclose, punctWord])
    · exact Expr.afterOKList_head as hf.2 rfl
  | .new _ _ _ as, _, _, hf, _ => by
    simp only [Expr.lessFree] at hf; simp only [Expr.afterOK]; exact Expr.afterOKList_head as hf rfl
  | .unary _ _ x, _, _, hf, h => by
    simp only [Expr.lessFree] at hf; simp only [Expr.afterOK]; exact Expr.afterOK_head x hf h
  | .prefix _ _ x, _, _, hf, h => by
    simp only [Expr.lessFree] at hf; simp only [Expr.afterOK]; exact Expr.afterOK_head x hf h
  | .postfix _ _ x, _, _, hf, _ => by
    simp only [Expr.lessFree] at hf; simp only [Expr.afterOK]; exact Expr.afterOK_head x hf rfl
  | .asConst _ x, a, b, hf, h => by
    simp only [Expr.lessFree] at hf; simp only [Expr.afterOK]
    rw [Expr.afterOK_head x (a := (.ident "as", false) :: (.keyword "const", false) :: a)
      (b := (.ident "as", false) :: (.keyword "const", false) :: b) hf rfl]
  | .satisfies _ x t, a, b, hf, h => by
    simp only [Expr.lessFree] at hf; simp only [Expr.afterOK]
    rw [Expr.afterOK_head x (a := sameLine (.ident "satisfies" :: t.tokens) ++ a)
      (b := sameLine (.ident "satisfies" :: t.tokens) ++ b) hf rfl]
  | .spread _ x, a, b, hf, h => by
    simp only [Expr.lessFree] at hf; simp only [Expr.afterOK]; exact Expr.afterOK_head x hf h
  | .cond _ t x y, _, _, hf, h => by
    simp only [Expr.lessFree, Bool.and_eq_true] at hf
    obtain ⟨⟨ht, hx⟩, hy⟩ := hf
    simp only [Expr.afterOK]
    congr 1
    · congr 1
      · exact Expr.afterOK_head t ht (by simp)
      · exact Expr.afterOK_head x hx (by simp)
    · exact Expr.afterOK_head y hy h
  | .assign _ op t v, _, _, hf, h => by
    simp only [Expr.lessFree, Bool.and_eq_true] at hf
    obtain ⟨k, ks, hk, _⟩ := assignOp_head op
    simp only [Expr.afterOK]
    congr 1
    · exact Expr.afterOK_head t hf.1 (by simp [hk])
    · exact Expr.afterOK_head v hf.2 h
  | .array _ es, a, b, hf, _ => by
    simp only [Expr.lessFree] at hf
    simp only [Expr.afterOK]
    exact Expr.afterOKList_head es (c := (.punct "]", false) :: a) (c' := (.punct "]", false) :: b) hf rfl
  | .object _ ps, a, b, hf, _ => by
    simp only [Expr.lessFree] at hf
    simp only [Expr.afterOK]
    exact Property.afterOKList_head ps (c := (.punct "}", false) :: a) (c' := (.punct "}", false) :: b) hf rfl
  | .ident .., _, _, _, _ | .number .., _, _, _, _ | .bigint .., _, _, _, _ | .string .., _, _, _, _
  | .bool .., _, _, _, _ | .null _, _, _, _, _ => rfl

theorem Expr.afterOKList_head : ∀ (es : List Expr) {c c' : List (TokenKind × Bool)}, Expr.lessFreeList es = true →
    (c.map Prod.fst).head? = (c'.map Prod.fst).head? → Expr.afterOKList c es = Expr.afterOKList c' es
  | [], _, _, _, _ => rfl
  | [e], _, _, hf, h => by
    simp only [Expr.lessFreeList, Bool.and_true] at hf
    simp only [Expr.afterOKList]; exact Expr.afterOK_head e hf h
  | e :: f :: es, c, c', hf, h => by
    have hrest : Expr.lessFreeList (f :: es) = true := by
      simp only [Expr.lessFreeList, Bool.and_eq_true] at hf ⊢; exact hf.2
    simp only [Expr.lessFreeList, Bool.and_eq_true] at hf
    simp only [Expr.afterOKList]
    congr 1
    · exact Expr.afterOK_head e hf.1 (by simp)
    · exact Expr.afterOKList_head (f :: es) hrest h

theorem Property.afterOKList_head : ∀ (ps : List Property) {c c' : List (TokenKind × Bool)},
    Property.lessFreeList ps = true → (c.map Prod.fst).head? = (c'.map Prod.fst).head? → Property.afterOKList c ps = Property.afterOKList c' ps
  | [], _, _, _, _ => rfl
  | [.shorthand ..], _, _, _, _ => rfl
  | [.keyValue _ _ v], _, _, hf, h => by
    simp only [Property.lessFreeList, Bool.and_true] at hf
    simp only [Property.afterOKList, Property.afterOK]; exact Expr.afterOK_head v hf h
  | [.spread _ v], _, _, hf, h => by
    simp only [Property.lessFreeList, Bool.and_true] at hf
    simp only [Property.afterOKList, Property.afterOK]; exact Expr.afterOK_head v hf h
  | .shorthand sp n :: r :: ps, c, c', hf, h => by
    simp only [Property.lessFreeList] at hf
    simp only [Property.afterOKList, Property.afterOK, Bool.true_and]
    exact Property.afterOKList_head (r :: ps) hf h
  | .keyValue sp k v :: r :: ps, c, c', hf, h => by
    simp only [Property.lessFreeList, Bool.and_eq_true] at hf
    simp only [Property.afterOKList, Property.afterOK]
    congr 1
    · exact Expr.afterOK_head v hf.1 (by simp)
    · exact Property.afterOKList_head (r :: ps) hf.2 h
  | .spread sp v :: r :: ps, c, c', hf, h => by
    simp only [Property.lessFreeList, Bool.and_eq_true] at hf
    simp only [Property.afterOKList, Property.afterOK]
    congr 1
    · exact Expr.afterOK_head v hf.1 (by simp)
    · exact Property.afterOKList_head (r :: ps) hf.2 h

end

/-- A `:` ends an expression. -/
theorem EndsExpr.colon {u : Token} {r : List Token} (h : u.kind = .punct ":") : EndsExpr (u :: r) :=
  ⟨endsAssign_separator h (by simp [separators]), fun v hv => by
    simp at hv; subst hv; rw [h]; exact punct_ne (by decide)⟩

/-- The words of each line of a clause of a `switch`. -/
def clauseWordLines (c : Option Expr × List Stmt) : List (List Word) :=
  clauseHead c.1 :: (c.2.map Stmt.wordLines).flatten

theorem Stmt.clauseLines_wordLines (cs : List (Option Expr × List Stmt)) (d : Nat) :
    (Stmt.clauseLines d cs).map Prod.snd = (cs.map clauseWordLines).flatten := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    obtain ⟨t, b⟩ := c
    simp [Stmt.clauseLines, ih, Stmt.linesOf_wordLines, clauseWordLines]

/-- A clause apart from spans. -/
def clauseErase (c : Option Expr × List Stmt) : Option Expr × List Stmt :=
  (c.1.map Expr.erase, c.2.map Stmt.erase)

theorem Stmt.eraseClauses_eq (cs : List (Option Expr × List Stmt)) :
    Stmt.eraseClauses cs = cs.map clauseErase := by
  induction cs with
  | nil => rfl
  | cons c cs ih => obtain ⟨t, b⟩ := c; simp [Stmt.eraseClauses, ih, clauseErase, Stmt.eraseAll_eq]

theorem defaultCount_erase : ∀ cs : List (Option Expr × List Stmt),
    Parse.defaultCount (cs.map clauseErase) = Parse.defaultCount cs
  | [] => rfl
  | (t, b) :: cs => by
    have ih := defaultCount_erase cs
    simp only [Parse.defaultCount] at ih ⊢
    cases t <;> simp [clauseErase, ih]

theorem Stmt.clausesWF_mem {T : Edition} {fn loop : Bool} :
    ∀ {cs : List (Option Expr × List Stmt)} {c : Option Expr × List Stmt}, Stmt.clausesWF T fn loop cs = true →
      c ∈ cs → Expr.caseWF T c.1 = true ∧ Stmt.allClauseWF T fn loop c.2 = true
  | (t, b) :: cs, c, h, hc => by
    simp only [Stmt.clausesWF, Bool.and_eq_true] at h
    simp only [List.mem_cons] at hc
    rcases hc with rfl | hc
    · exact ⟨h.1.1, h.1.2⟩
    · exact Stmt.clausesWF_mem h.2 hc

/-- What comes after the statements of a clause: the next clause, or the `}` of
the `switch`. -/
def ClauseEnd (k : TokenKind) : Prop := k = .punct "}" ∨ k = .keyword "case" ∨ k = .keyword "default"

theorem ClauseEnd.not_else {k : TokenKind} (h : ClauseEnd k) : k ≠ .keyword "else" := by
  rcases h with rfl | rfl | rfl <;> simp

theorem Stmt.allClauseWF_iff {T : Edition} {fn loop : Bool} :
    ∀ {ss : List Stmt}, Stmt.allClauseWF T fn loop ss = true ↔
      ∀ st ∈ ss, st.isBreak = true ∨ st.wf T fn loop = true
  | [] => by simp [Stmt.allClauseWF]
  | st :: ss => by simp [Stmt.allClauseWF, Stmt.allClauseWF_iff]

/-- Only a `break` starts with `break`. -/
theorem Stmt.first_break {T : Edition} {fn loop : Bool} (st : Stmt) (hw : st.wf T fn loop = true)
    (h : st.wordLines.flatten.flatten.head? = some (.keyword "break")) : st.isBreak = true := by
  cases st with
  | exprStmt sp e =>
    simp only [Stmt.wf, Bool.and_eq_true] at hw
    obtain ⟨k, hk, _⟩ := Expr.first e
    simp only [Stmt.wordLines, Stmt.lines, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
      List.append_nil, List.flatten_append] at h
    have hk' : startsExprStmt (some k) = true := hk ▸ hw.2
    rw [show (e.words.flatten ++ punctWord ";").head? = some k from head_append_of hk] at h
    simp only [Option.some.injEq] at h
    subst h
    simp [startsExprStmt] at hk'
  | varDecl sp d =>
    cases hk : d.kind <;> simp [Stmt.wordLines, Stmt.lines, VarDecl.words, hk, VarKind.word, keywordWord,
      identWord] at h
  | destructure sp kind p type init =>
    cases kind <;> simp [Stmt.wordLines, Stmt.lines, destructureWords, VarKind.word, keywordWord, identWord] at h
  | objectDestructure sp kind p type init =>
    cases kind <;> simp [Stmt.wordLines, Stmt.lines, objectDestructureWords, VarKind.word, keywordWord, identWord] at h
  | returnStmt sp v => cases v <;> simp [Stmt.wordLines, Stmt.lines, keywordWord] at h
  | ifStmt sp t a e => cases e <;> simp [Stmt.wordLines, Stmt.lines, keywordWord] at h
  | breakStmt _ => rfl
  | forOfStmt _ _ _ _ _ => simp [Stmt.wordLines, Stmt.lines, keywordWord] at h
  | forOfPattern _ _ _ _ _ => simp [Stmt.wordLines, Stmt.lines, keywordWord] at h
  | forStmt _ _ _ _ _ => simp [Stmt.wordLines, Stmt.lines, keywordWord] at h
  | whileStmt _ _ _ => simp [Stmt.wordLines, Stmt.lines, keywordWord] at h
  | continueStmt _ => simp [Stmt.wordLines, Stmt.lines, keywordWord] at h
  | switchStmt _ _ _ => simp [Stmt.wordLines, Stmt.lines, keywordWord] at h
  | throwStmt _ _ => simp [Stmt.wordLines, Stmt.lines, keywordWord] at h
  | tryCatch _ _ _ _ => simp [Stmt.wordLines, Stmt.lines, keywordWord] at h
  | block _ _ => simp [Stmt.wordLines, Stmt.lines, punctWord] at h
  | empty _ => simp [Stmt.wordLines, Stmt.lines, punctWord] at h
  | funDecl _ _ _ _ _ _ => simp [Stmt.wordLines, Stmt.lines, keywordWord] at h

/-- What a statement of a clause starts with: not what ends the clause, and
`break` only for a `break`. -/
theorem Laid.itemFirst {T : Edition} {fn loop : Bool} {st : Stmt} {ts : List Token}
    (hw : st.isBreak = true ∨ st.wf T fn loop = true) (h : Laid ts st.wordLines) :
    ∃ x ts', ts = x :: ts' ∧ x.kind ≠ .punct "}" ∧ x.kind ≠ .eof ∧ x.kind ≠ .keyword "else" ∧
      x.kind ≠ .keyword "case" ∧ x.kind ≠ .keyword "default" ∧
      (x.kind = .keyword "break" → st.isBreak = true) := by
  by_cases hb : st.isBreak = true
  · cases st <;> simp [Stmt.isBreak] at hb
    have hk := h.kinds
    cases ts with
    | nil => simp [Stmt.wordLines, Stmt.lines, keywordWord, punctWord] at hk
    | cons x ts' =>
      refine ⟨x, ts', rfl, ?_⟩
      simp [Stmt.wordLines, Stmt.lines, keywordWord, punctWord] at hk
      simp [hk.1, Stmt.isBreak]
  · have hw' : st.wf T fn loop = true := by simpa [hb] using hw
    obtain ⟨x, ts', rfl, h1, h2, h3, -, h5, h6⟩ := Laid.first hw' h
    refine ⟨x, ts', rfl, h1, h2, h3, h5, h6, fun hk => Stmt.first_break st hw' ?_⟩
    have := h.kinds
    rw [← hk]
    cases hl : st.wordLines.flatten.flatten with
    | nil => rw [hl] at this; simp at this
    | cons y ys => rw [hl] at this; simp at this; simp [this.1]

theorem Laid.items_length_le {T : Edition} {fn loop : Bool} :
    ∀ {body : List Stmt} {ts : List Token}, (∀ st ∈ body, st.isBreak = true ∨ st.wf T fn loop = true) →
      Laid ts (body.map Stmt.wordLines).flatten → body.length ≤ ts.length
  | [], _, _, _ => by simp
  | st :: body, ts, hw, h => by
    obtain ⟨a, b, rfl, ha, hb, _⟩ := Laid.append (by simpa using h)
    obtain ⟨x, a', rfl, _⟩ := Laid.itemFirst (hw st (by simp)) ha
    have := Laid.items_length_le (fun s hs => hw s (by simp [hs])) hb
    simp; omega

/-- `parseClauseBreak` reads `break ;`. -/
theorem parseClauseBreak_reads {s : ParseState} {kw semi : Token} {rest : List Token}
    (hs : s.rest = kw :: semi :: rest) (hl : s.left = s.rest.length) (hr : rest ≠ [])
    (hsemi : semi.kind = .punct ";") :
    ∃ s', Parse.parseClauseBreak s = .ok (.breakStmt ⟨kw.span.start, semi.span.stop⟩) s' ∧ Leaves s s' rest := by
  let s₁ := past s kw (semi :: rest)
  refine ⟨{ s₁ with rest := rest, left := s₁.left - 1, lastStop := semi.span.stop }, ?_,
    leaves_trans (leaves_advance hs hl) (leaves_advance (s := s₁) rfl (by simp [s₁, hl, hs]))⟩
  simp only [Parse.parseClauseBreak]
  rw [Parse.bind_eq (Parse.advance_eq hs)]
  simp [s₁, Parse.peek_eq (s := s₁) rfl, hsemi, Token.isAnyIdent, endStatement_semi (s := s₁) rfl hr hsemi,
    Parse.spanFrom_eq, bind, EStateM.bind, pure, EStateM.pure]

/-- After the statements of a clause comes a statement or the end of the clause, and no `else`. -/
theorem clause_not_else {T : Edition} {fn loop : Bool} {c : Token} {rest : List Token} (hc : ClauseEnd c.kind) :
    ∀ {body : List Stmt} {b : List Token}, (∀ st ∈ body, st.isBreak = true ∨ st.wf T fn loop = true) →
      Laid b (body.map Stmt.wordLines).flatten → ∀ u ∈ (b ++ c :: rest).head?, u.kind ≠ .keyword "else"
  | [], b, _, hb => by
    simp [Laid] at hb; subst hb; intro u hu; simp at hu; subst hu; exact hc.not_else
  | st :: body, b, hw, hb => by
    obtain ⟨a, b', rfl, ha, _, _⟩ := Laid.append (by simpa using hb)
    obtain ⟨x, a', rfl, hx⟩ := Laid.itemFirst (hw st (by simp)) ha
    intro u hu; simp at hu; subst hu; exact hx.2.2.1

/-- The loop of `parseClause` reads the statements of a clause, which the next
clause or the `}` follows. -/
theorem clause_loop {T : Edition} {fn loop : Bool} {p : ParseM Stmt} :
    ∀ (body : List Stmt) (fuel : Nat) (acc : Array Stmt) (s : ParseState) (ts rest : List Token) (c : Token),
      (∀ st ∈ body, st.isBreak = true ∨ (st.wf T fn loop = true ∧ ReadsS T fn loop p st)) →
      body.length < fuel → s.target = T → s.blockArrowProbes = [] → s.inFunction = fn → (loop = true → s.loopDepth ≠ 0) →
      s.rest = ts ++ c :: rest → ClauseEnd c.kind → s.left = s.rest.length →
      Laid ts (body.map Stmt.wordLines).flatten →
      ∃ res s', Parse.iterate fuel acc (Parse.clauseStep p) s = .ok res s' ∧
        res.toList.map Stmt.erase = (acc.toList ++ body).map Stmt.erase ∧ Leaves s s' (c :: rest)
  | [], fuel, acc, s, ts, rest, c, _, hlen, _, _, _, _, hs, hc, hl, ht => by
    obtain ⟨f', rfl⟩ : ∃ f', fuel = f' + 1 := ⟨fuel - 1, by simp at hlen; omega⟩
    simp [Laid] at ht; subst ht
    have hs' : s.rest = c :: rest := by simpa using hs
    refine ⟨acc, s, Parse.iterate_false ?_, by simp, Leaves.refl hs' (by simp [hl, hs'])⟩
    simp only [Parse.clauseStep]
    rw [Parse.bind_eq (Parse.peek_eq hs')]
    rcases hc with h | h | h <;> simp [Token.isPunct, Token.isKeyword, h, pure, EStateM.pure]
  | st :: body, fuel, acc, s, ts, rest, c, hrd, hlen, hT, hP, hF, hL, hs, hc, hl, ht => by
    obtain ⟨f', rfl⟩ : ∃ f', fuel = f' + 1 := ⟨fuel - 1, by simp at hlen; omega⟩
    obtain ⟨a, b, rfl, ha, hb, _⟩ := Laid.append (by simpa using ht)
    have hitem : ∀ t ∈ body, t.isBreak = true ∨ t.wf T fn loop = true := fun t ht =>
      (hrd t (by simp [ht])).imp id (·.1)
    -- The statement, as the parser reads it: `parseClauseBreak` for a `break`,
    -- and `p` for any other.
    obtain ⟨st', s₁, k, a', rfl, hk1, hk2, hk5, hk6, hstep, he, hL₁⟩ : ∃ st' s₁ k a', a = k :: a' ∧
        k.kind ≠ .punct "}" ∧ k.kind ≠ .eof ∧ k.kind ≠ .keyword "case" ∧ k.kind ≠ .keyword "default" ∧
        (∀ items : Array Stmt, Parse.clauseStep p items s = .ok (items.push st', true) s₁) ∧
        st'.erase = st.erase ∧ Leaves s s₁ (b ++ c :: rest) := by
      obtain ⟨k, a', rfl, hk1, hk2, -, hk5, hk6, hkb⟩ := Laid.itemFirst ((hrd st (by simp)).imp id (·.1)) ha
      have hs' : s.rest = k :: (a' ++ (b ++ c :: rest)) := by simpa using hs
      have hb1 : (k.kind == .punct "}") = false := by simp [hk1]
      have hb2 : (k.kind == .eof) = false := by simp [hk2]
      have hb3 : (k.kind == .keyword "case") = false := by simp [hk5]
      have hb4 : (k.kind == .keyword "default") = false := by simp [hk6]
      by_cases hbr : st.isBreak = true
      · obtain ⟨sp, rfl⟩ : ∃ sp, st = .breakStmt sp := by
          cases st <;> simp [Stmt.isBreak] at hbr; exact ⟨_, rfl⟩
        simp only [Stmt.wordLines, Stmt.lines, List.map_cons, List.map_nil] at ha
        obtain ⟨h1, _⟩ := Laid.one ha
        obtain ⟨kw, ts', hkw', hkw, h'⟩ := Touching.cons_one (by simpa [keywordWord] using h1)
        obtain ⟨semi, ts'', rfl, hsemi, h''⟩ := Touching.cons_one (by simpa [punctWord] using h')
        simp [Touching] at h''; subst h''
        obtain ⟨rfl, rfl⟩ := List.cons.inj hkw'
        have hs₂ : s.rest = k :: semi :: (b ++ c :: rest) := by simpa using hs
        obtain ⟨s₁, hp, hL₁⟩ := parseClauseBreak_reads hs₂ hl (by simp) hsemi
        refine ⟨.breakStmt ⟨k.span.start, semi.span.stop⟩, s₁, k, [semi], rfl, hk1, hk2, hk5, hk6,
          fun items => ?_, rfl, hL₁⟩
        have hb5 : (k.kind == .keyword "break") = true := by simp [hkw]
        simp only [Parse.clauseStep]
        rw [Parse.bind_eq (Parse.peek_eq hs₂)]
        simp only [Token.isPunct, Token.isKeyword, Token.isEof, hb1, hb2, hb3, hb4, hb5, Bool.or_false,
          Bool.false_eq_true, ↓reduceIte, Parse.pure_bind]
        rw [Parse.bind_eq hp]
        rfl
      · obtain ⟨hw, hrs⟩ := (hrd st (by simp)).resolve_left hbr
        obtain ⟨st', s₁, hp, he, hL₁⟩ := hrs s (k :: a') (b ++ c :: rest) hT hP hF hL (by simpa using hs) hl ha
          (by simp) (fun _ => clause_not_else hc hitem hb)
        have hb5 : (k.kind == .keyword "break") = false := by
          cases h : k.kind == .keyword "break"
          · rfl
          · exact absurd (hkb (by simpa using h)) hbr
        refine ⟨st', s₁, k, a', rfl, hk1, hk2, hk5, hk6, fun items => ?_, he, hL₁⟩
        simp only [Parse.clauseStep]
        rw [Parse.bind_eq (Parse.peek_eq hs')]
        simp only [Token.isPunct, Token.isKeyword, Token.isEof, hb1, hb2, hb3, hb4, hb5, Bool.or_false,
          Bool.false_eq_true, ↓reduceIte, Parse.pure_bind]
        rw [Parse.bind_eq hp]
        rfl
    have hl₁ : s₁.left = s₁.rest.length := by rw [hL₁.left_eq, hL₁.rest_eq]
    obtain ⟨res, s', hit, he', hL'⟩ := clause_loop body f' (acc.push st') s₁ b rest c
      (fun t ht => hrd t (by simp [ht])) (by simp at hlen; omega) (hL₁.target_eq.trans hT)
      (hL₁.probes_eq.trans hP)
      (hL₁.inFunction_eq.trans hF) (fun h => by rw [hL₁.loopDepth_eq]; exact hL h) hL₁.rest_eq hc hl₁ hb
    refine ⟨res, s', ?_, by rw [he']; simp [he], leaves_trans hL₁ hL'⟩
    rw [Parse.iterate_true (acc' := acc.push st') (s' := s₁) (hstep acc)]
    exact hit

/-- `parseClause` reads a clause, which the next clause or the `}` follows. -/
theorem parseClause_reads {T : Edition} {fn loop : Bool} (g : Nat) (hB : BlocksRead T g depth) (test : Option Expr) (body : List Stmt)
    (htw : Expr.caseWF T test = true)
    (hdepth : Expr.blockDepthOpt test ≤ depth)
    (hrd : ∀ st ∈ body, st.isBreak = true ∨
      (st.wf T fn loop = true ∧ ReadsS T fn loop (Parse.parseStatement g) st))
    (s : ParseState) (a after : List Token) (hT : s.target = T) (hP : s.blockArrowProbes = []) (hF : s.inFunction = fn)
    (hL : loop = true → s.loopDepth ≠ 0) (hs : s.rest = a ++ after)
    (hafter : ∃ c r, after = c :: r ∧ ClauseEnd c.kind)
    (hl : s.left = s.rest.length) (ha : Laid a (clauseWordLines (test, body))) :
    ∃ x' s' k a', a = k :: a' ∧ (k.kind = .keyword "case" ∨ k.kind = .keyword "default") ∧
      Parse.parseClause (g + 1) s = .ok x' s' ∧ clauseErase x' = clauseErase (test, body) ∧
      Leaves s s' after := by
  obtain ⟨c, r, rfl, hc⟩ := hafter
  simp only [clauseWordLines] at ha
  obtain ⟨a₁, a₂, rfl, ha₁, hna, _, ha₂⟩ := Laid.cons ha
  have hlen := Laid.items_length_le (fun st h => (hrd st h).imp id (·.1)) ha₂
  cases test with
  | none =>
    simp only [clauseHead] at ha₁
    obtain ⟨kw, t₁, rfl, hkw, h₁⟩ := Touching.cons_one (by simpa [keywordWord] using ha₁)
    obtain ⟨colon, t₂, rfl, hcolon, h₂⟩ := Touching.cons_one (by simpa [punctWord] using h₁)
    simp [Touching] at h₂; subst h₂
    have hs' : s.rest = kw :: colon :: (a₂ ++ c :: r) := by simpa using hs
    let s₁ := past s kw (colon :: (a₂ ++ c :: r))
    let s₂ : ParseState := { s₁ with rest := a₂ ++ c :: r, left := s₁.left - 1, lastStop := colon.span.stop }
    have hl₂ : s₂.left = s₂.rest.length := by simp [s₂, s₁, hl, hs']
    obtain ⟨res, s₃, hit, he, hL₃⟩ := clause_loop body (10 * (s₂.left + 1)) #[] s₂ a₂ r c hrd
      (by have : s₂.left = a₂.length + r.length + 1 := by simp [s₂, s₁, hl, hs'] <;> omega
          omega) hT hP hF hL rfl hc hl₂ ha₂
    refine ⟨(none, res.toList), s₃, kw, colon :: a₂, rfl, .inr hkw, ?_, by simpa [clauseErase] using he,
      leaves_trans (leaves_advance hs' hl) (leaves_trans (leaves_advance (s := s₁) rfl (by simp [s₁, hl, hs'])) hL₃)⟩
    simp only [Parse.parseClause]
    rw [Parse.bind_eq (Parse.advance_eq hs'),
      if_neg (show ¬ (kw.isKeyword "case" = true) by simp [Token.isKeyword, hkw]),
      if_pos (show kw.isKeyword "default" = true by simp [Token.isKeyword, hkw]), Parse.pure_bind,
      Parse.bind_eq (Parse.expectPunct_ok (s := s₁) rfl (by simp) hcolon), Parse.bind_eq (Parse.budget_eq _),
      Parse.bind_eq hit]
    rfl
  | some e =>
    simp only [Expr.caseWF, Bool.and_eq_true] at htw
    obtain ⟨⟨hwe, hfree⟩, hae⟩ := htw
    simp only [clauseHead] at ha₁
    obtain ⟨kw, t₁, rfl, hkw, h₁⟩ := Touching.cons_one (by simpa [keywordWord] using ha₁)
    obtain ⟨tts, t₂, rfl, htt, h₂⟩ := Touching.append_split h₁
    obtain ⟨colon, t₃, rfl, hcolon, h₃⟩ := Touching.cons_one (by simpa [punctWord] using h₂)
    simp [Touching] at h₃; subst h₃
    have hs' : s.rest = kw :: (tts ++ colon :: (a₂ ++ c :: r)) := by simpa using hs
    let s₁ := past s kw (tts ++ colon :: (a₂ ++ c :: r))
    have hl₁ : s₁.left = s₁.rest.length := by simp [s₁, hl, hs']
    obtain ⟨e', s₂, hpe, hee, hL₂⟩ := parseExpression_budget e hwe hB hdepth s₁ tts (colon :: (a₂ ++ c :: r)) hT hP rfl hl₁
      htt hna.tail.left (by simp) (EndsExpr.colon hcolon)
      (by rw [List.map_cons, Token.seen, hcolon]; exact (Expr.afterOK_head e (b := [(.punct ":", false)]) hfree (by simp)).trans hae)
    have hs₂ : s₂.rest = colon :: (a₂ ++ c :: r) := hL₂.rest_eq
    have hfree' : e'.lessFree = true := by rw [← Expr.lessFree_erase, hee, Expr.lessFree_erase]; exact hfree
    let s₃ : ParseState := { s₂ with rest := a₂ ++ c :: r, left := s₂.left - 1, lastStop := colon.span.stop }
    have hl₃ : s₃.left = s₃.rest.length := by simp [s₃, hL₂.left_eq]
    obtain ⟨res, s₄, hit, he, hL₄⟩ := clause_loop body (10 * (s₃.left + 1)) #[] s₃ a₂ r c hrd
      (by have : s₃.left = a₂.length + r.length + 1 := by simp [s₃, hL₂.left_eq] <;> omega
          omega) (hL₂.target_eq.trans hT) (hL₂.probes_eq.trans hP) (hL₂.inFunction_eq.trans hF)
      (fun h => by simp only [s₃]; rw [hL₂.loopDepth_eq]; exact hL h) rfl hc hl₃ ha₂
    refine ⟨(some e', res.toList), s₄, kw, tts ++ colon :: a₂, by simp, .inl hkw, ?_,
      by simpa [clauseErase, hee] using he,
      leaves_trans (leaves_advance hs' hl) (leaves_trans hL₂
        (leaves_trans (leaves_advance hs₂ (by rw [hL₂.left_eq, hs₂])) hL₄))⟩
    simp only [Parse.parseClause]
    rw [Parse.bind_eq (Parse.advance_cons hs' (by simp)),
      if_pos (show kw.isKeyword "case" = true by simp [Token.isKeyword, hkw]),
      Parse.bind_eq (Parse.budget_eq _), Parse.bind_eq hpe, if_pos hfree', Parse.pure_bind, Parse.pure_bind,
      Parse.bind_eq (Parse.expectPunct_ok hs₂ (by simp) hcolon), Parse.bind_eq (Parse.budget_eq _),
      Parse.bind_eq hit]
    rfl

/-- The first token of a clause is `case` or `default`. -/
theorem clause_first {x : Option Expr × List Stmt} {a : List Token} (h : Laid a (clauseWordLines x)) :
    ∃ k a', a = k :: a' ∧ (k.kind = .keyword "case" ∨ k.kind = .keyword "default") := by
  have hk := h.kinds
  obtain ⟨t, b⟩ := x
  cases a with
  | nil => cases t <;> simp [clauseWordLines, clauseHead, keywordWord] at hk
  | cons k a' =>
    refine ⟨k, a', rfl, ?_⟩
    cases t <;> simp [clauseWordLines, clauseHead, keywordWord] at hk <;> simp [hk.1]

/-- After the clauses of a `switch` comes a clause or the `}`. -/
theorem clauses_next {c : Token} {rest : List Token} (hc : c.kind = .punct "}") :
    ∀ {later : List (Option Expr × List Stmt)} {b : List Token}, Laid b (later.map clauseWordLines).flatten →
      ∃ c' r', b ++ c :: rest = c' :: r' ∧ ClauseEnd c'.kind
  | [], b, hb => by simp [Laid] at hb; subst hb; exact ⟨c, rest, rfl, .inl hc⟩
  | _ :: _, b, hb => by
    obtain ⟨a, b', rfl, ha, _, _⟩ := Laid.append (by simpa using hb)
    obtain ⟨k, a', rfl, hk⟩ := clause_first ha
    exact ⟨k, a' ++ b' ++ c :: rest, by simp, .inr hk⟩

theorem Laid.clauses_length_le :
    ∀ {cs : List (Option Expr × List Stmt)} {ts : List Token}, Laid ts (cs.map clauseWordLines).flatten →
      cs.length ≤ ts.length
  | [], _, _ => by simp
  | _ :: cs, ts, h => by
    obtain ⟨a, b, rfl, ha, hb, _⟩ := Laid.append (by simpa using h)
    obtain ⟨k, a', rfl, _⟩ := clause_first ha
    have := Laid.clauses_length_le hb
    simp; omega

/-- The first line of `switch ( disc ) {`. -/
theorem Touching.switchHead {ts : List Token} {disc : Expr}
    (h : Touching ts (keywordWord "switch" :: punctWord "(" :: disc.words ++ [punctWord ")", punctWord "{"])) :
    ∃ k lp tts rp lb, ts = k :: lp :: (tts ++ [rp, lb]) ∧ k.kind = .keyword "switch" ∧ lp.kind = .punct "(" ∧
      Touching tts disc.words ∧ rp.kind = .punct ")" ∧ lb.kind = .punct "{" := by
  obtain ⟨k, ts₁, rfl, hk, h₁⟩ := Touching.cons_one (by simpa [keywordWord] using h)
  obtain ⟨lp, ts₂, rfl, hlp, h₂⟩ := Touching.cons_one (by simpa [punctWord] using h₁)
  obtain ⟨tts, ts₃, rfl, htt, h₃⟩ := Touching.append_split h₂
  obtain ⟨rp, ts₄, rfl, hrp, h₄⟩ := Touching.cons_one (by simpa [punctWord] using h₃)
  obtain ⟨lb, ts₅, rfl, hlb, h₅⟩ := Touching.cons_one (by simpa [punctWord] using h₄)
  simp [Touching] at h₅; subst h₅
  exact ⟨k, lp, tts, rp, lb, rfl, hk, hlp, htt, hrp, hlb⟩

/-- `switch ( disc ) {`, its clauses, which `parseClause` reads, and `}`. -/
theorem stmt_switch {T : Edition} {fn loop : Bool} (g : Nat)
    (hB : BlocksRead T (g + 1) depth) (hC : BlocksRead T g depth) (sp : Span) (disc : Expr)
    (cs : List (Option Expr × List Stmt)) (hw : (Stmt.switchStmt sp disc cs).wf T fn loop = true)
    (hdepth : max disc.blockDepth (Stmt.depthClauses cs) ≤ depth)
    (hrd : ∀ c ∈ cs, ∀ st ∈ c.2, st.isBreak = true ∨
      (st.wf T fn loop = true ∧ ReadsS T fn loop (Parse.parseStatement g) st)) :
    ReadsS T fn loop (Parse.parseStatement (g + 1 + 1)) (.switchStmt sp disc cs) := by
  intro s ts rest hT hP hF hL hs hl hlaid hr _
  simp only [Stmt.wf, Bool.and_eq_true, Expr.wfParen, decide_eq_true_eq] at hw
  obtain ⟨⟨⟨hwe, hae⟩, hdef⟩, hcw⟩ := hw
  simp only [Stmt.wordLines, Stmt.lines, List.map_cons, List.map_append, Stmt.clauseLines_wordLines,
    List.map_nil] at hlaid
  obtain ⟨a, b, rfl, ha, hna, _, hb⟩ := Laid.cons hlaid
  obtain ⟨k, lp, tts, rp, lb, rfl, hk, hlp, htt, hrp, hlb⟩ := Touching.switchHead ha
  obtain ⟨b₁, b₂, rfl, hb₁, hb₂, _⟩ := Laid.append hb
  obtain ⟨hrb, _⟩ := Laid.one hb₂
  obtain ⟨rb, b₂', rfl, hrbk, h''⟩ := Touching.cons_one (by simpa [punctWord] using hrb)
  simp [Touching] at h''; subst h''
  have hs' : s.rest = k :: lp :: (tts ++ rp :: lb :: (b₁ ++ rb :: rest)) := by simpa using hs
  let s₁ := past s k (lp :: (tts ++ rp :: lb :: (b₁ ++ rb :: rest)))
  let s₂ : ParseState :=
    { s₁ with rest := tts ++ rp :: lb :: (b₁ ++ rb :: rest), left := s₁.left - 1, lastStop := lp.span.stop }
  have hl₂ : s₂.left = s₂.rest.length := by simp [s₂, s₁, hl, hs']
  obtain ⟨disc', s₃, hpd, hed, hL₃⟩ := parseExpression_budget disc hwe hB (by omega) s₂ tts (rp :: lb :: (b₁ ++ rb :: rest))
    hT hP rfl hl₂ htt hna.tail.tail.left (by simp) (EndsExpr.closer hrp)
    (afterOK_closer_seen hae hrp _)
  have hs₃ : s₃.rest = rp :: lb :: (b₁ ++ rb :: rest) := hL₃.rest_eq
  let s₄ : ParseState := { s₃ with rest := lb :: (b₁ ++ rb :: rest), left := s₃.left - 1, lastStop := rp.span.stop }
  let s₅ : ParseState := { s₄ with rest := b₁ ++ rb :: rest, left := s₄.left - 1, lastStop := lb.span.stop }
  have hl₅ : s₅.left = s₅.rest.length := by simp [s₅, s₄, hL₃.left_eq]
  have hlen := Laid.clauses_length_le hb₁
  let Inv : ParseState → Prop := fun s => s.target = T ∧ s.blockArrowProbes = [] ∧
    s.inFunction = fn ∧ (loop = true → s.loopDepth ≠ 0)
  have hI₅ : Inv s₅ := ⟨hL₃.target_eq.trans hT, hL₃.probes_eq.trans hP, hL₃.inFunction_eq.trans hF,
    fun h => by simp only [s₅, s₄]; rw [hL₃.loopDepth_eq]; exact hL h⟩
  obtain ⟨res, s₆, hit, he, hL₆⟩ := blockStep_loop (p := Parse.parseClause (g + 1)) (erase := clauseErase)
    (lines := clauseWordLines) (Inv := Inv) (items := cs) (rest := rest) (c := rb)
    (fun hI hL' => ⟨hL'.target_eq.trans hI.1, hL'.probes_eq.trans hI.2.1,
      hL'.inFunction_eq.trans hI.2.2.1,
      fun h => by rw [hL'.loopDepth_eq]; exact hI.2.2.2 h⟩)
    (fun x hx later _ s a b hI hs hl ha hb => by
      obtain ⟨test, body⟩ := x
      have hcw' := Stmt.clausesWF_mem hcw hx
      obtain ⟨x', s', k, a', rfl, hk, hp, he, hL'⟩ := parseClause_reads g hC test body hcw'.1
        (by
          have htest := Stmt.testDepth_le_depthClauses hx
          change Expr.blockDepthOpt test ≤ Stmt.depthClauses cs at htest
          omega)
        (fun st hst => hrd (test, body) hx st hst) s a (b ++ rb :: rest) hI.1 hI.2.1 hI.2.2.1 hI.2.2.2 hs
        (clauses_next hrbk hb) hl ha
      refine ⟨x', s', k, a', rfl, ?_, ?_, hp, he, hL'⟩ <;> rcases hk with h | h <;> rw [h] <;> simp)
    hrbk cs (fun y hy => hy) (10 * (s₅.left + 1)) #[] s₅ b₁
    (by have : s₅.left = b₁.length + rest.length + 1 := by simp [s₅, s₄, hL₃.left_eq] <;> omega
        omega) hI₅ rfl hl₅ hb₁
  have hs₆ : s₆.rest = rb :: rest := hL₆.rest_eq
  have hres : res.toList.map clauseErase = cs.map clauseErase := by simpa using he
  have hnd : ¬ (1 < Parse.defaultCount res.toList) := by
    rw [← defaultCount_erase res.toList, hres, defaultCount_erase]; omega
  refine ⟨.switchStmt ⟨k.span.start, rb.span.stop⟩ disc' res.toList,
    { s₆ with rest := rest, left := s₆.left - 1, lastStop := rb.span.stop }, ?_,
    by simp [Stmt.erase, hed, Stmt.eraseClauses_eq, hres],
    leaves_trans (leaves_advance hs' hl) (leaves_trans (leaves_advance (s := s₁) rfl (by simp [s₁, hl, hs']))
      (leaves_trans hL₃ (leaves_trans (leaves_advance hs₃ (by rw [hL₃.left_eq, hs₃]))
        (leaves_trans (leaves_advance (s := s₄) rfl (by simp [s₄, hL₃.left_eq]))
          (leaves_trans hL₆ (leaves_advance hs₆ (by rw [hL₆.left_eq, hs₆])))))))⟩
  simp only [Parse.parseStatement]
  rw [Parse.bind_eq (Parse.peek_eq hs')]
  simp only [hk]
  rw [Parse.bind_eq (Parse.discard_eq (Parse.advance_eq hs')),
    Parse.bind_eq (Parse.expectPunct_ok (s := s₁) rfl (by simp) hlp), Parse.bind_eq (Parse.budget_eq _),
    Parse.bind_eq hpd, Parse.bind_eq (Parse.expectPunct_ok hs₃ (by simp) hrp),
    Parse.bind_eq (Parse.expectPunct_ok (s := s₄) rfl (by simp) hlb), Parse.bind_eq (Parse.budget_eq _),
    Parse.bind_eq hit, Parse.bind_eq (Parse.expectPunct_ok hs₆ hr hrbk), if_neg hnd, Parse.pure_bind,
    Parse.bind_eq (Parse.spanFrom_eq _ _)]
  rfl

/-! ### Every statement -/

/-- The fuel that `parseStatement` needs to read `st`. -/
def Stmt.need (st : Stmt) : Nat := 3 * st.depth + 2

theorem Stmt.need_eq_statementDepth {st : Stmt} (h : st.hasBlockArrow = false) :
    st.need = 3 * st.statementDepth + 2 := by
  rw [Stmt.need, Stmt.depth_eq_statementDepth st h]

/-- `parseStatement`, with fuel `f`, reads every well-formed statement that needs
at most `f`. -/
def AllStmts (T : Edition) (f : Nat) : Prop :=
  ∀ (fn loop : Bool) (st : Stmt), st.wf T fn loop = true → st.need ≤ f →
    ReadsS T fn loop (Parse.parseStatement f) st

theorem Stmt.allWF_iff {T : Edition} {fn loop : Bool} :
    ∀ {ss : List Stmt}, Stmt.allWF T fn loop ss = true ↔ ∀ st ∈ ss, st.wf T fn loop = true
  | [] => by simp [Stmt.allWF]
  | st :: ss => by simp [Stmt.allWF, Stmt.allWF_iff]

theorem Stmt.depth_le_depthOf {st : Stmt} : ∀ {ss : List Stmt}, st ∈ ss → st.depth ≤ Stmt.depthOf ss
  | s :: ss, h => by
    simp at h
    rcases h with rfl | h
    · simp [Stmt.depthOf]; omega
    · have := Stmt.depth_le_depthOf h; simp [Stmt.depthOf]; omega

theorem Stmt.clausesWF_iff {T : Edition} {fn loop : Bool} :
    ∀ {cs : List (Option Expr × List Stmt)}, Stmt.clausesWF T fn loop cs = true ↔
      ∀ c ∈ cs, Expr.caseWF T c.1 = true ∧ Stmt.allClauseWF T fn loop c.2 = true
  | [] => by simp [Stmt.clausesWF]
  | (t, b) :: cs => by simp [Stmt.clausesWF, Stmt.clausesWF_iff, and_assoc]

theorem Stmt.depth_le_depthClauses {st : Stmt} :
    ∀ {cs : List (Option Expr × List Stmt)} {c : Option Expr × List Stmt}, c ∈ cs → st ∈ c.2 →
      st.depth ≤ Stmt.depthClauses cs
  | (t, b) :: cs, c, hc, hst => by
    simp only [List.mem_cons] at hc
    rcases hc with rfl | hc
    · have := Stmt.depth_le_depthOf (by simpa using hst); simp [Stmt.depthClauses]; omega
    · have := Stmt.depth_le_depthClauses hc hst; simp [Stmt.depthClauses]; omega

theorem blocksRead_of_stmts {T : Edition} (f depth : Nat)
    (IH : ∀ g < f, AllStmts T g) (hd : 3 * depth ≤ f + 3) :
    BlocksRead T f depth := by
  apply arrowBlocksRead_of_body
  intro b hb hblk hw
  cases b with
  | block bsp bs =>
    simp only [Stmt.depth] at hb
    cases f with
    | zero => omega
    | succ g =>
      simp only [Stmt.wf] at hw
      exact parseBlock_reads g bsp bs fun st hst =>
        ⟨Stmt.allWF_iff.mp hw st hst,
          IH g (by omega) true false st (Stmt.allWF_iff.mp hw st hst)
            (by have := Stmt.depth_le_depthOf hst; simp only [Stmt.need]; omega)⟩
  | _ => simp [Stmt.isBlock] at hblk

theorem allStmts_succ {T : Edition} (f : Nat) (IH : ∀ g ≤ f, AllStmts T g) : AllStmts T (f + 1) := by
  have hB (g depth : Nat) (hg : g ≤ f) (hd : 3 * depth ≤ g + 3) : BlocksRead T g depth :=
    blocksRead_of_stmts g depth (fun k hk => IH k (by omega)) hd
  intro fn loop st hw hn
  simp only [Stmt.need] at hn
  cases st with
  | varDecl sp d =>
    exact stmt_varDecl f (hB f d.blockDepth (by omega) (by simp only [Stmt.depth] at hn; omega))
      sp d hw (Nat.le_refl _)
  | destructure sp kind p type init =>
    exact stmt_destructure f (hB f init.blockDepth (by omega) (by simp only [Stmt.depth] at hn; omega))
      sp kind p type init hw (Nat.le_refl _)
  | objectDestructure sp kind p type init =>
    exact stmt_objectDestructure f
      (hB f (max p.blockDepth init.blockDepth) (by omega) (by simp only [Stmt.depth] at hn; omega))
      sp kind p type init hw (Nat.le_refl _)
  | exprStmt sp e =>
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp [Stmt.depth] at hn; omega⟩
    exact stmt_expr g (hB g e.blockDepth (by omega) (by simp only [Stmt.depth] at hn; omega))
      sp e hw (Nat.le_refl _)
  | returnStmt sp v =>
    cases v with
    | none =>
      simp only [Stmt.wf] at hw; subst hw; exact stmt_return_none f sp
    | some e =>
      simp only [Stmt.wf, Bool.and_eq_true] at hw
      obtain ⟨⟨hfn, he⟩, ha⟩ := hw
      subst hfn
      exact stmt_return_some f
        (hB f e.blockDepth (by omega) (by simp only [Stmt.depth, Expr.blockDepthOpt] at hn; omega))
        sp e he ha (Nat.le_refl _)
  | throwStmt sp e =>
    simp only [Stmt.wf, Bool.and_eq_true] at hw
    exact stmt_throw f (hB f e.blockDepth (by omega) (by simp only [Stmt.depth] at hn; omega))
      sp e hw.1 hw.2 (Nat.le_refl _)
  | tryCatch sp b n h =>
    simp only [Stmt.wf, Bool.and_eq_true] at hw
    obtain ⟨⟨⟨⟨hbb, hbw⟩, hn'⟩, hhb⟩, hhw⟩ := hw
    cases b with
    | block bsp bs =>
      cases h with
      | block hsp hs =>
        simp only [Stmt.wf] at hbw hhw
        simp only [Stmt.depth] at hn
        obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
        apply stmt_try
        apply parseTry_reads _ _ _ _ _ hn' rfl rfl
        · exact parseBlock_reads g bsp bs fun st hst =>
            ⟨Stmt.allWF_iff.mp hbw st hst, IH g (by omega) fn loop st (Stmt.allWF_iff.mp hbw st hst)
              (by have := Stmt.depth_le_depthOf hst; simp [Stmt.need]; omega)⟩
        · exact parseBlock_reads g hsp hs fun st hst =>
            ⟨Stmt.allWF_iff.mp hhw st hst, IH g (by omega) fn loop st (Stmt.allWF_iff.mp hhw st hst)
              (by have := Stmt.depth_le_depthOf hst; simp [Stmt.need]; omega)⟩
      | _ => simp [Stmt.isBlock] at hhb
    | _ => simp [Stmt.isBlock] at hbb
  | ifStmt sp test t e =>
    cases e with
    | none =>
      simp only [Stmt.depth] at hn
      obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
      have hw' := hw
      simp only [Stmt.wf, Bool.and_eq_true, Bool.not_eq_true'] at hw'
      obtain ⟨⟨_, hd⟩, htw⟩ := hw'
      exact stmt_if_none g (hB (g + 1) test.blockDepth (by omega) (by omega)) sp test t hw
        (Nat.le_refl _) (parseBranch_reads g t hd htw
        (IH g (by omega) fn loop t htw (by simp [Stmt.need]; omega)))
    | some e =>
      simp only [Stmt.depth] at hn
      obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
      have hw' := hw
      simp only [Stmt.wf, Bool.and_eq_true, Bool.not_eq_true'] at hw'
      obtain ⟨⟨⟨⟨⟨_, hd⟩, htw⟩, _⟩, hde⟩, hew⟩ := hw'
      exact stmt_if_some g (hB (g + 1) test.blockDepth (by omega) (by omega)) sp test t e hw
        (Nat.le_refl _)
        (parseBranch_reads g t hd htw (IH g (by omega) fn loop t htw (by simp [Stmt.need]; omega)))
        (parseBranch_reads g e hde hew (IH g (by omega) fn loop e hew (by simp [Stmt.need]; omega)))
  | forOfStmt sp kind name it body =>
    simp only [Stmt.depth] at hn
    obtain ⟨h, rfl⟩ : ∃ h, f = h + 1 + 1 := ⟨f - 2, by omega⟩
    have hw' := hw
    simp only [Stmt.wf, Bool.and_eq_true, Bool.not_eq_true'] at hw'
    obtain ⟨⟨_, hd⟩, hbw⟩ := hw'
    exact stmt_for (h + 1 + 1) sp kind name it body
      (parseForOf_reads (h + 1) (hB (h + 1) it.blockDepth (by omega) (by omega)) sp kind name it body hw
        (Nat.le_refl _)
        (parseBranch_reads h body hd hbw (IH h (by omega) fn true body hbw (by simp [Stmt.need]; omega))))
  | forOfPattern sp kind p it body =>
    simp only [Stmt.depth] at hn
    obtain ⟨h, rfl⟩ : ∃ h, f = h + 1 + 1 := ⟨f - 2, by omega⟩
    have hw' := hw
    simp only [Stmt.wf, Bool.and_eq_true, Bool.not_eq_true'] at hw'
    obtain ⟨⟨_, hd⟩, hbw⟩ := hw'
    exact stmt_forPattern (h + 1 + 1) sp kind p it body
      (parseForOf_pattern_reads (h + 1) (hB (h + 1) it.blockDepth (by omega) (by omega)) sp kind p it body hw
        (Nat.le_refl _)
        (parseBranch_reads h body hd hbw (IH h (by omega) fn true body hbw (by simp [Stmt.need]; omega))))
  | forStmt sp init test update body =>
    simp only [Stmt.depth] at hn
    obtain ⟨h, rfl⟩ : ∃ h, f = h + 1 + 1 := ⟨f - 2, by omega⟩
    have hw' := hw
    simp only [Stmt.wf, Bool.and_eq_true, Bool.not_eq_true'] at hw'
    obtain ⟨⟨_, hd⟩, hbw⟩ := hw'
    exact stmt_counted (h + 1 + 1) sp init test update body
      (parseFor_reads (h + 1)
        (hB (h + 1) (max (VarDecl.blockDepthOpt init)
          (max (Expr.blockDepthOpt test) (Expr.blockDepthOpt update))) (by omega) (by omega))
        sp init test update body hw (Nat.le_refl _)
        (parseBranch_reads h body hd hbw (IH h (by omega) fn true body hbw (by simp [Stmt.need]; omega))))
  | whileStmt sp test body =>
    simp only [Stmt.depth] at hn
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    have hw' := hw
    simp only [Stmt.wf, Bool.and_eq_true, Bool.not_eq_true'] at hw'
    obtain ⟨⟨_, hd⟩, hbw⟩ := hw'
    exact stmt_while g (hB (g + 1) test.blockDepth (by omega) (by omega)) sp test body hw (Nat.le_refl _)
      (parseBranch_reads g body hd hbw (IH g (by omega) fn true body hbw (by simp [Stmt.need]; omega)))
  | block sp body =>
    simp only [Stmt.depth] at hn
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    simp only [Stmt.wf] at hw
    exact stmt_block (g + 1) sp body (parseBlock_reads g sp body fun st hst =>
      ⟨Stmt.allWF_iff.mp hw st hst, IH g (by omega) fn loop st (Stmt.allWF_iff.mp hw st hst)
        (by have := Stmt.depth_le_depthOf hst; simp [Stmt.need]; omega)⟩)
  | breakStmt sp =>
    simp only [Stmt.wf] at hw; subst hw
    exact stmt_jump f _ "break" ⟨rfl, .inl rfl⟩ fun sp' => by simp [Stmt.erase]
  | continueStmt sp =>
    simp only [Stmt.wf] at hw; subst hw
    exact stmt_jump f _ "continue" ⟨rfl, .inr rfl⟩ fun sp' => by simp [Stmt.erase]
  | empty sp => exact stmt_empty f sp
  | funDecl sp name tps params rt body =>
    have hw' : ((fn && exprName name && tps.all typeName && params.all Param.wf &&
        rt.elim true TypeExpr.returnWF) && body.isBlock && Stmt.wf T true false body) = true := by
      cases rt <;> simpa only [Stmt.wf, Option.elim] using hw
    simp only [Bool.and_eq_true] at hw'
    obtain ⟨⟨_, hblk⟩, hbw⟩ := hw'
    cases body with
    | block bsp bs =>
      simp only [Stmt.depth] at hn
      obtain ⟨h, rfl⟩ : ∃ h, f = h + 1 := ⟨f - 1, by omega⟩
      simp only [Stmt.wf] at hbw
      exact stmt_funDecl (h + 1) sp name tps params rt bsp bs hw (parseBlock_reads h bsp bs fun st hst =>
        ⟨Stmt.allWF_iff.mp hbw st hst, IH h (by omega) true false st (Stmt.allWF_iff.mp hbw st hst)
          (by have := Stmt.depth_le_depthOf hst; simp [Stmt.need]; omega)⟩)
    | _ => simp [Stmt.isBlock] at hblk
  | switchStmt sp disc cs =>
    simp only [Stmt.depth] at hn
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    have hw' := hw
    simp only [Stmt.wf, Bool.and_eq_true] at hw'
    exact stmt_switch g
      (hB (g + 1) (max disc.blockDepth (Stmt.depthClauses cs)) (by omega) (by omega))
      (hB g (max disc.blockDepth (Stmt.depthClauses cs)) (by omega) (by omega))
      sp disc cs hw (Nat.le_refl _) fun c hc st hst =>
      (Stmt.allClauseWF_iff.mp (Stmt.clausesWF_mem hw'.2 hc).2 st hst).imp id fun hwst =>
        ⟨hwst, IH g (by omega) fn loop st hwst
          (by have := Stmt.depth_le_depthClauses hc hst; simp [Stmt.need]; omega)⟩

theorem stmts_read_le (T : Edition) : ∀ f, ∀ g ≤ f, AllStmts T g := by
  intro f
  induction f with
  | zero =>
    intro g hg fn loop st _ hn
    simp [Stmt.need] at hn; omega
  | succ f ih =>
    intro g hg
    by_cases h : g ≤ f
    · exact ih g h
    · have : g = f + 1 := by omega
      subst this
      exact allStmts_succ f ih

/-- The parser's round trip for statements, on tokens: with fuel `f`,
`parseStatement` reads the printed tokens of every well-formed statement that
needs at most `f`, as that statement apart from spans. -/
theorem stmts_read (T : Edition) (f : Nat) : AllStmts T f := stmts_read_le T f f (Nat.le_refl _)

/-- Increasing the fuel above a printed statement's need preserves its
round trip. This concerns printed well-formed trees, not arbitrary input. -/
theorem stmts_read_mono {T : Edition} {small large : Nat} {fn loop : Bool} {st : Stmt}
    (hw : st.wf T fn loop = true) (hn : st.need ≤ small) (hf : small ≤ large) :
    ReadsS T fn loop (Parse.parseStatement large) st :=
  stmts_read T large fn loop st hw (Nat.le_trans hn hf)

/-! ### Depth bounds for budgeted readers -/

mutual

theorem Expr.blockDepth_le_tokens : ∀ e : Expr, e.blockDepth ≤ e.tokens.length
  | .arrowBlock _ p ps b => by
    have := Stmt.depth_lt_blockWords b
    simp only [Expr.blockDepth, Expr.tokens_arrowBlock, List.length_append, List.length_cons]
    omega
  | .array _ es => by
    have := Expr.blockDepthOf_le_tokens es
    simp only [Expr.blockDepth, Expr.tokens_array, List.length_cons, List.length_append]
    omega
  | .object _ ps => by
    have := Property.blockDepthOf_le_tokens ps
    simp only [Expr.blockDepth, Expr.tokens_object, List.length_cons, List.length_append]
    omega
  | .new _ _ _ es => by
    have := Expr.blockDepthOf_le_tokens es
    simp only [Expr.blockDepth, Expr.tokens_new, List.length_cons, List.length_append]
    omega
  | .paren _ e => by
    have := Expr.blockDepth_le_tokens e
    simp only [Expr.blockDepth, Expr.tokens_paren, List.length_cons, List.length_append]
    omega
  | .member _ e n | .optMember _ e n => by
    have := Expr.blockDepth_le_tokens e
    simp [Expr.blockDepth, Expr.tokens, Expr.words] at *
    omega
  | .unary _ op e | .prefix _ op e | .postfix _ op e | .asConst _ e | .satisfies _ e _ | .spread _ e => by
    have := Expr.blockDepth_le_tokens e
    simp [Expr.blockDepth, Expr.tokens, Expr.words] at *
    omega
  | .arrow _ _ _ e => by
    have := Expr.blockDepth_le_tokens e
    simp only [Expr.blockDepth, Expr.tokens_arrow, List.length_append, List.length_cons]
    omega
  | .index _ o i | .optIndex _ o i | .call _ o i => by
    first
    | have ho := Expr.blockDepth_le_tokens o
      have hi := Expr.blockDepth_le_tokens i
      simp [Expr.blockDepth, Expr.tokens, Expr.words] at *
      omega
    | have ho := Expr.blockDepth_le_tokens o
      have hi := Expr.blockDepthOf_le_tokens i
      simp only [Expr.blockDepth, Expr.tokens_call, List.length_append, List.length_cons]
      omega
  | .binary _ op l r | .assign _ op l r => by
    have := Expr.blockDepth_le_tokens l
    have := Expr.blockDepth_le_tokens r
    simp [Expr.blockDepth, Expr.tokens, Expr.words] at *
    omega
  | .cond _ t a b => by
    have := Expr.blockDepth_le_tokens t
    have := Expr.blockDepth_le_tokens a
    have := Expr.blockDepth_le_tokens b
    simp only [Expr.blockDepth, Expr.tokens_cond, List.length_append, List.length_cons]
    omega
  | .ident .. | .number .. | .bigint .. | .string .. | .regexp .. | .bool .. | .null _ | .this _ => by
    simp [Expr.blockDepth]

theorem Expr.blockDepthOf_le_tokens : ∀ es : List Expr,
    Expr.blockDepthOf es ≤ (joined "," (es.map Expr.tokens)).length
  | [] => by simp [Expr.blockDepthOf]
  | [e] => by simpa [Expr.blockDepthOf, joined] using Expr.blockDepth_le_tokens e
  | e :: f :: es => by
    have := Expr.blockDepth_le_tokens e
    have := Expr.blockDepthOf_le_tokens (f :: es)
    simp only [Expr.blockDepthOf, List.map_cons, joined, List.length_append, List.length_cons] at *
    omega

theorem Property.blockDepth_le_tokens : ∀ p : Property, p.blockDepth ≤ p.tokens.length
  | .shorthand .. => by simp [Property.blockDepth]
  | .keyValue _ _ e | .spread _ e => by
    have := Expr.blockDepth_le_tokens e
    simp [Property.blockDepth, Property.tokens, Property.words, Expr.tokens] at *
    omega

theorem Property.blockDepthOf_le_tokens : ∀ ps : List Property,
    Property.blockDepthOf ps ≤ (joined "," (ps.map Property.tokens)).length
  | [] => by simp [Property.blockDepthOf]
  | [p] => by simpa [Property.blockDepthOf, joined] using Property.blockDepth_le_tokens p
  | p :: q :: ps => by
    have := Property.blockDepth_le_tokens p
    have := Property.blockDepthOf_le_tokens (q :: ps)
    simp only [Property.blockDepthOf, List.map_cons, joined, List.length_append, List.length_cons] at *
    omega

theorem Expr.blockDepthOpt_le_optWords : ∀ o : Option Expr, Expr.blockDepthOpt o ≤ (optWords o).flatten.length
  | none => by simp [Expr.blockDepthOpt]
  | some e => Expr.blockDepth_le_tokens e

theorem VarDecl.blockDepth_le_words : ∀ d : VarDecl, d.blockDepth ≤ d.words.flatten.length
  | ⟨k, n, t, i⟩ => by
    have := Expr.blockDepthOpt_le_optWords i
    cases i <;> simp [VarDecl.blockDepth, Expr.blockDepthOpt, VarDecl.words, optWords] at *
    omega

theorem VarDecl.blockDepthOpt_le_forInitWords : ∀ o : Option VarDecl,
    VarDecl.blockDepthOpt o ≤ (forInitWords o).flatten.length
  | none => by simp [VarDecl.blockDepthOpt]
  | some d => VarDecl.blockDepth_le_words d

/-- Depth counts statements in nested block arrows too. These statements
also contribute tokens, so they fit in a token-based parser budget. -/
theorem Stmt.depth_lt_blockWords : ∀ s : Stmt, s.depth < s.blockWords.flatten.length
  | .varDecl _ d => by
    have := VarDecl.blockDepth_le_words d
    cases d with
    | mk k n t i =>
      have := Expr.blockDepthOpt_le_optWords i
      cases i <;> simp [Stmt.depth, Stmt.blockWords, VarDecl.blockDepth, Expr.blockDepthOpt, optWords,
        identWord, punctWord] at * <;> omega
  | .destructure _ _ _ _ e | .exprStmt _ e | .throwStmt _ e => by
    have := Expr.blockDepth_le_tokens e
    simp [Stmt.depth, Stmt.blockWords, Expr.tokens, punctWord, keywordWord] at *
    omega
  | .objectDestructure _ _ p _ e => by
    have := Expr.blockDepth_le_tokens p
    have := Expr.blockDepth_le_tokens e
    simp [Stmt.depth, Stmt.blockWords, Expr.tokens, punctWord] at *
    omega
  | .returnStmt _ v => by
    have := Expr.blockDepthOpt_le_optWords v
    cases v <;> simp [Stmt.depth, Stmt.blockWords, Expr.blockDepthOpt, optWords, keywordWord, punctWord] at *
    omega
  | .ifStmt _ test t none => by
    have := Expr.blockDepth_le_tokens test
    have := Stmt.depth_lt_blockWords t
    simp [Stmt.depth, Stmt.blockWords, Expr.tokens, keywordWord, punctWord] at *
    omega
  | .ifStmt _ test t (some e) => by
    have := Expr.blockDepth_le_tokens test
    have := Stmt.depth_lt_blockWords t
    have := Stmt.depth_lt_blockWords e
    simp [Stmt.depth, Stmt.blockWords, Expr.tokens, keywordWord, punctWord] at *
    omega
  | .forOfStmt _ _ _ it b | .forOfPattern _ _ _ it b | .whileStmt _ it b => by
    have := Expr.blockDepth_le_tokens it
    have := Stmt.depth_lt_blockWords b
    simp [Stmt.depth, Stmt.blockWords, Expr.tokens, keywordWord, punctWord] at *
    omega
  | .forStmt _ i t u b => by
    have := VarDecl.blockDepthOpt_le_forInitWords i
    have := Expr.blockDepthOpt_le_optWords t
    have := Expr.blockDepthOpt_le_optWords u
    have := Stmt.depth_lt_blockWords b
    cases i with
    | none =>
      cases t <;> cases u <;>
        simp [Stmt.depth, Stmt.blockWords, VarDecl.blockDepthOpt, Expr.blockDepthOpt,
          forInitWords, optWords, keywordWord, punctWord] at * <;> omega
    | some i =>
      cases i
      rename_i init
      cases init <;> cases t <;> cases u <;>
        simp [Stmt.depth, Stmt.blockWords, VarDecl.blockDepthOpt, VarDecl.blockDepth, Expr.blockDepthOpt,
          forInitWords, VarDecl.words, optWords, keywordWord, punctWord] at * <;> omega
  | .block _ b => by
    have := Stmt.depthOf_le_blockWordsOf b
    simp [Stmt.depth, Stmt.blockWords, punctWord] at *
    omega
  | .switchStmt _ e cs => by
    have := Expr.blockDepth_le_tokens e
    have := Stmt.depthClauses_le_clauseBlockWords cs
    simp [Stmt.depth, Stmt.blockWords, Expr.tokens, keywordWord, punctWord] at *
    omega
  | .tryCatch _ b _ h => by
    have := Stmt.depth_lt_blockWords b
    have := Stmt.depth_lt_blockWords h
    simp [Stmt.depth, Stmt.blockWords, keywordWord, punctWord, identWord] at *
    omega
  | .funDecl _ _ _ _ _ b => by
    have := Stmt.depth_lt_blockWords b
    simp [Stmt.depth, Stmt.blockWords, keywordWord, identWord] at *
    omega
  | .breakStmt _ | .continueStmt _ | .empty _ => by
    simp [Stmt.depth, Stmt.blockWords, keywordWord, punctWord]

theorem Stmt.depthOf_le_blockWordsOf : ∀ ss : List Stmt,
    Stmt.depthOf ss ≤ (Stmt.blockWordsOf ss).flatten.length
  | [] => by simp [Stmt.depthOf]
  | s :: ss => by
    have := Stmt.depth_lt_blockWords s
    have := Stmt.depthOf_le_blockWordsOf ss
    simp [Stmt.depthOf, Stmt.blockWordsOf] at *
    omega

theorem Stmt.depthClauses_le_clauseBlockWords : ∀ cs : List (Option Expr × List Stmt),
    Stmt.depthClauses cs ≤ (Stmt.clauseBlockWords cs).flatten.length
  | [] => by simp [Stmt.depthClauses]
  | (t, b) :: cs => by
    have := Expr.blockDepthOpt_le_optWords t
    have := Stmt.depthOf_le_blockWordsOf b
    have := Stmt.depthClauses_le_clauseBlockWords cs
    cases t <;> simp [Stmt.depthClauses, Stmt.clauseBlockWords, Expr.blockDepthOpt, optWords] at * <;> omega

end

end tolean.TypeScript.Syntax
