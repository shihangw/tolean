import tolean.TypeScript.Syntax.RoundTripLex
import tolean.TypeScript.Syntax.ParseWF

/-!
The parser's round trip on source text: for every module that the parser
gives, the parser reads the printed source as the same module, apart from
spans (`parseChars_reads`).

Three results meet here. `parseTokens_wf` (`Syntax/ParseWF.lean`) states
that the module is well formed, and that every word it prints is one that the
lexer gives back (`Word.ok`). `lexChars_render` (`Syntax/RoundTripLex.lean`)
states that the lexer reads the printed lines as tokens that `Laid`
describes. And `module_reads` (`Syntax/RoundTripDecl.lean`) states that the
parser reads those tokens as the module. `lexChars_render` asks two things of
the printed words: each one lexes back, and each line break inside a line
does not come right after a `>` (`breaksOK`). This file proves the second for every
module, from the printer alone.
-/
namespace tolean.TypeScript.Syntax

open tolean

theorem breaksOK_append : ∀ (a b : List Word), breaksOK a = true → breaksOK b = true →
    (∀ w ∈ a.getLast?, w.getLast? = some (.punct ">") → b.head? ≠ some []) →
    breaksOK (a ++ b) = true
  | [], b, _, hb, _ => by simpa using hb
  | w :: a, b, ha, hb, hl => by
    simp only [breaksOK, Bool.and_eq_true] at ha
    simp only [List.cons_append, breaksOK, Bool.and_eq_true]
    refine ⟨?_, breaksOK_append a b ha.2 hb (fun v hv => hl v (by cases a <;> simp_all))⟩
    cases a with
    | nil =>
      by_cases hw : w.getLast? = some (.punct ">")
      · have hn := hl w rfl hw
        simp [hw, hn]
      · simp [hw]
    | cons v a => exact ha.1

/-- Words with no `lineBreak`. -/
theorem breaksOK_of_ne : ∀ ws : List Word, (∀ w ∈ ws, w ≠ []) → breaksOK ws = true
  | [], _ => rfl
  | w :: ws, h => by
    have ih := breaksOK_of_ne ws (fun x hx => h x (by simp [hx]))
    cases ws with
    | nil => simp [breaksOK]
    | cons v ws => simp [breaksOK, h v (by simp), breaksOK] at ih ⊢; exact ih

/-- The words of a line: `breaksOK` accepts them, and the first word has tokens. -/
def LineOK (ws : List Word) : Prop := breaksOK ws = true ∧ ws.head? ≠ some []

theorem LineOK.append {a b : List Word} (ha : LineOK a) (hb : LineOK b) : LineOK (a ++ b) := by
  refine ⟨breaksOK_append a b ha.1 hb.1 (fun _ _ _ => hb.2), ?_⟩
  cases a with
  | nil => exact hb.2
  | cons w a => exact ha.2

theorem LineOK.nil : LineOK [] := ⟨rfl, by simp⟩

theorem LineOK.word {w : Word} (hw : w ≠ []) : LineOK [w] := ⟨breaksOK_of_ne _ (by simpa using hw), by simpa using hw⟩

theorem LineOK.cons {w : Word} {ws : List Word} (hw : w ≠ []) (h : LineOK ws) : LineOK (w :: ws) := by
  simpa using (LineOK.word hw).append h

/-- Words of a line that are not empty. -/
def Fine (ws : List Word) : Prop := LineOK ws ∧ ws ≠ []

theorem Fine.line {ws : List Word} (h : Fine ws) : LineOK ws := h.1

theorem Fine.append {a b : List Word} (ha : Fine a) (hb : Fine b) : Fine (a ++ b) :=
  ⟨ha.1.append hb.1, by simp [ha.2]⟩

theorem Fine.word {w : Word} (hw : w ≠ []) : Fine [w] := ⟨LineOK.word hw, by simp⟩

theorem Fine.cons {w : Word} {ws : List Word} (hw : w ≠ []) (h : Fine ws) : Fine (w :: ws) :=
  ⟨LineOK.cons hw h.1, by simp⟩

/-- Join callback lines without putting a newline after a closing `>`. -/
theorem Fine.callbackJoin {a b : List Word} (ha : Fine a) (hb : Fine b) :
    Fine (a ++ callbackGap a ++ b) := by
  unfold callbackGap
  split
  · simpa using ha.append hb
  · rename_i hgap
    rw [List.append_assoc]
    change Fine (a ++ lineBreak :: b)
    refine ⟨⟨breaksOK_append _ _ ha.1.1 ?_ ?_, ?_⟩, by simp [ha.2]⟩
    · simpa [breaksOK, lineBreak] using hb.1.1
    · intro w hw hgt
      exfalso
      apply hgap
      rw [hw]
      simpa using hgt
    · cases a with
      | nil => exact (ha.2 rfl).elim
      | cons w a => exact ha.1.2

theorem fine_joinWordLines : ∀ lines : List (List Word), lines ≠ [] →
    (∀ line ∈ lines, Fine line) → Fine (joinWordLines lines)
  | [], h, _ => (h rfl).elim
  | [line], _, h => h line (by simp)
  | line :: next :: more, _, h => by
    exact (h line (by simp)).callbackJoin
      (fine_joinWordLines (next :: more) (by simp) (fun xs hx => h xs (by simp [hx])))

theorem fine_separated (sep : String) : ∀ items : List (List Word), (∀ x ∈ items, Fine x) →
    LineOK (separated sep items)
  | [], _ => LineOK.nil
  | [x], h => (h x (by simp)).1
  | x :: y :: rest, h => by
    have hx := h x (by simp)
    have hr := fine_separated sep (y :: rest) (fun z hz => h z (by simp_all))
    have hyr : separated sep (y :: rest) ≠ [] := by
      cases rest with
      | nil => simpa [separated] using (h y (by simp)).2
      | cons z rest => simp [separated]
    have hc : Fine (punctWord sep :: separated sep (y :: rest)) := Fine.cons (by simp [punctWord]) ⟨hr, hyr⟩
    have := hx.append hc
    simp only [separated]
    exact this.1

theorem fine_enclose {o c : String} {items : List (List Word)} (h : ∀ x ∈ items, Fine x) :
    Fine (enclose o c items) := by
  have hs := fine_separated "," items h
  simp only [enclose]
  exact Fine.cons (by simp [punctWord])
    ⟨hs.append (LineOK.word (by simp [punctWord])), by simp⟩

/-- The words of a call, including its callee and arguments. -/
theorem Fine.call {c : Expr} {items : List (List Word)} (hc : Fine c.words)
    (h : ∀ x ∈ items, Fine x) :
    Fine (c.words ++ callBreak c ++ enclose "(" ")" items) := by
  have he := fine_enclose (o := "(") (c := ")") h
  unfold callBreak
  split
  · simp only [Expr.words, List.singleton_append, identWord, lineBreak]
    refine ⟨⟨?_, by simp⟩, by simp⟩
    simpa only [breaksOK, List.getLast?_cons, List.getLast?_nil, Option.or_some,
      List.head?_cons, List.head?_nil, List.getLast?_singleton, beq_self_eq_true,
      Bool.false_and, Bool.not_false, Bool.true_and] using he.1.1
  · simpa using hc.append he

theorem TypeExpr.line (t : TypeExpr) : LineOK t.words :=
  ⟨breaksOK_of_ne _ (fun _ hw he => TypeExpr.no_lineBreak t (he ▸ hw)),
    fun hl => TypeExpr.no_lineBreak t (List.mem_of_mem_head? hl)⟩

theorem typeAnnotation_line : ∀ a : Option TypeExpr, LineOK (typeAnnotation a)
  | some t => LineOK.cons (by simp [punctWord]) (TypeExpr.line t)
  | none => LineOK.nil

/-- The words of a parameter after its name. -/
theorem paramRest_line (p : Param) : LineOK (optionalMark p.optional ++ typeAnnotation p.type) := by
  cases p.optional
  · exact typeAnnotation_line _
  · exact LineOK.cons (by simp [punctWord]) (typeAnnotation_line _)

theorem Fine.ofLine {w : Word} {ws : List Word} (hw : w ≠ []) (h : LineOK ws) : Fine (w :: ws) :=
  ⟨LineOK.cons hw h, by simp⟩

/-- Words that are none of them empty make a line. -/
theorem LineOK.ofWords : ∀ ws : List Word, (∀ w ∈ ws, w ≠ []) → LineOK ws
  | [], _ => LineOK.nil
  | w :: ws, h => LineOK.cons (h w (by simp)) (LineOK.ofWords ws (fun x hx => h x (by simp [hx])))

theorem ArrayPattern.line (p : ArrayPattern) : LineOK p.words := by
  have hm : ∀ w ∈ (match p.rest with
      | some r => (if p.elems.isEmpty then [] else [punctWord ","]) ++ [punctWord "...", identWord r]
      | none => []), w ≠ [] := by
    split
    · intro w hw
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with hw | rfl | rfl
      · split at hw <;> simp_all [punctWord]
      · simp [punctWord]
      · simp [identWord]
    · simp
  refine LineOK.ofWords _ fun w hw => ?_
  simp only [ArrayPattern.words, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hw
  rcases hw with ((rfl | hw) | hw) | rfl
  · simp [punctWord]
  · exact patternElemWords_ne _ w hw
  · exact hm w hw
  · simp [punctWord]

theorem Param.bindingWords_fine (p : Param) : Fine p.bindingWords := by
  unfold Param.bindingWords
  split
  · exact Fine.ofLine (by simp [identWord]) (paramRest_line p)
  · rename_i pat _
    refine ⟨(ArrayPattern.line pat).append (typeAnnotation_line _), ?_⟩
    simp [ArrayPattern.words]

theorem arrowParams_fine (parens : Bool) (ps : List Param) : Fine (arrowParams parens ps) := by
  rcases arrowParams_cases parens ps with ⟨p, _, _, h⟩ | h
  · rw [h]; exact Fine.word (by simp [identWord])
  · rw [h]
    exact fine_enclose (fun x hx => by
      simp only [List.mem_map] at hx
      obtain ⟨p, _, rfl⟩ := hx
      exact p.bindingWords_fine)

theorem VarKind.word_ne (k : VarKind) : k.word ≠ [] := by cases k <;> simp [VarKind.word, keywordWord, identWord]

theorem typeParamWords_line : ∀ names : List String, LineOK (typeParamWords names)
  | [] => LineOK.nil
  | n :: more => by
    have h : ∀ x ∈ (n :: more).map (fun k => [identWord k]), Fine x := by
      intro x hx
      simp only [List.mem_map] at hx
      obtain ⟨k, _, rfl⟩ := hx
      exact Fine.word (by simp [identWord])
    exact (fine_enclose (o := "<") (c := ">") h).line

mutual

theorem Stmt.lines_nonempty : ∀ (s : Stmt) (d : Nat),
    ∀ l ∈ s.lines d, l.2 ≠ []
  | .varDecl _ ⟨_, _, _, i⟩, d, l, hl => by
    cases i <;> simp [Stmt.lines, VarDecl.words] at hl <;> subst hl <;> simp
  | .destructure .., _, l, hl | .objectDestructure .., _, l, hl
  | .exprStmt .., _, l, hl | .returnStmt _ none, _, l, hl
  | .returnStmt _ (some _), _, l, hl | .breakStmt _, _, l, hl
  | .continueStmt _, _, l, hl | .empty _, _, l, hl | .throwStmt .., _, l, hl => by
    simp [Stmt.lines] at hl
    subst hl
    simp
  | .ifStmt _ _ t none, _, l, hl | .forOfStmt _ _ _ _ t, _, l, hl
  | .forOfPattern _ _ _ _ t, _, l, hl | .forStmt _ _ _ _ t, _, l, hl
  | .whileStmt _ _ t, _, l, hl | .funDecl _ _ _ _ _ t, _, l, hl => by
    simp only [Stmt.lines, List.mem_cons] at hl
    rcases hl with rfl | hl
    · simp
    · exact Stmt.lines_nonempty t _ l hl
  | .ifStmt _ _ t (some e), _, l, hl | .tryCatch _ t _ e, _, l, hl => by
    simp only [Stmt.lines, List.mem_cons, List.mem_append] at hl
    rcases hl with (rfl | hl) | (rfl | hl)
    · simp
    · exact Stmt.lines_nonempty t _ l hl
    · simp
    · exact Stmt.lines_nonempty e _ l hl
  | .block _ body, _, l, hl => by
    simp only [Stmt.lines, List.mem_cons, List.mem_append] at hl
    rcases hl with (rfl | hl) | (rfl | hl)
    · simp
    · exact Stmt.linesOf_nonempty body _ l hl
    · simp
    · simp at hl
  | .switchStmt _ _ cs, _, l, hl => by
    simp only [Stmt.lines, List.mem_cons, List.mem_append] at hl
    rcases hl with (rfl | hl) | (rfl | hl)
    · simp
    · exact Stmt.clauseLines_nonempty cs _ l hl
    · simp
    · simp at hl

theorem Stmt.linesOf_nonempty : ∀ (ss : List Stmt) (d : Nat),
    ∀ l ∈ Stmt.linesOf d ss, l.2 ≠ []
  | [], _, _, hl => by simp [Stmt.linesOf] at hl
  | s :: ss, _, l, hl => by
    simp only [Stmt.linesOf, List.mem_append] at hl
    rcases hl with hl | hl
    · exact Stmt.lines_nonempty s _ l hl
    · exact Stmt.linesOf_nonempty ss _ l hl

theorem Stmt.clauseLines_nonempty : ∀ (cs : List (Option Expr × List Stmt)) (d : Nat),
    ∀ l ∈ Stmt.clauseLines d cs, l.2 ≠ []
  | [], _, _, hl => by simp [Stmt.clauseLines] at hl
  | (t, body) :: cs, _, l, hl => by
    simp only [Stmt.clauseLines, List.mem_cons, List.mem_append] at hl
    rcases hl with (rfl | hl) | hl
    · cases t <;> simp [clauseHead]
    · exact Stmt.linesOf_nonempty body _ l hl
    · exact Stmt.clauseLines_nonempty cs _ l hl

end

theorem propertyName_ne (n : String) : propertyName n ≠ [] := by
  unfold propertyName; split <;> simp [keywordWord, identWord]

mutual

theorem Expr.fine : ∀ e : Expr, Fine e.words
  | .ident _ n => by simpa [Expr.words] using Fine.word (w := identWord n) (by simp [identWord])
  | .number _ t => by simpa [Expr.words] using Fine.word (w := [.number t]) (by simp)
  | .bigint _ t => by simpa [Expr.words] using Fine.word (w := [.bigint t]) (by simp)
  | .string _ v => by simpa [Expr.words] using Fine.word (w := [.string v]) (by simp)
  | .regexp _ v target fl => by simpa [Expr.words] using Fine.word (w := [.regexp v target fl]) (by simp)
  | .bool _ b => by simpa [Expr.words] using Fine.word (w := keywordWord (if b then "true" else "false")) (by simp [keywordWord])
  | .null _ => by simpa [Expr.words] using Fine.word (w := keywordWord "null") (by simp [keywordWord])
  | .this _ => by simpa [Expr.words] using Fine.word (w := keywordWord "this") (by simp [keywordWord])
  | .array _ es => by simpa [Expr.words] using fine_enclose (o := "[") (c := "]") (Expr.fineAll es)
  | .object _ ps => by simpa [Expr.words] using fine_enclose (o := "{") (c := "}") (Property.fineAll ps)
  | .paren _ i => by
    simpa [Expr.words] using Fine.cons (w := punctWord "(") (by simp [punctWord])
      ((Expr.fine i).append (Fine.word (w := punctWord ")") (by simp [punctWord])))
  | .member _ o n => by
    simpa [Expr.words] using (Expr.fine o).append
      (Fine.cons (w := punctWord ".") (by simp [punctWord]) (Fine.word (propertyName_ne n)))
  | .optMember _ o n => by
    simpa [Expr.words] using (Expr.fine o).append
      (Fine.cons (w := punctWord "?.") (by simp [punctWord]) (Fine.word (propertyName_ne n)))
  | .index _ o i => by
    simpa [Expr.words] using (Expr.fine o).append (Fine.cons (w := punctWord "[") (by simp [punctWord])
      ((Expr.fine i).append (Fine.word (w := punctWord "]") (by simp [punctWord]))))
  | .optIndex _ o i => by
    simpa [Expr.words] using (Expr.fine o).append
      (Fine.cons (w := punctWord "?.") (by simp [punctWord])
        (Fine.cons (w := punctWord "[") (by simp [punctWord])
          ((Expr.fine i).append (Fine.word (w := punctWord "]") (by simp [punctWord])))))
  | .call _ c as => by
    simpa [Expr.words, List.append_assoc] using Fine.call (Expr.fine c) (Expr.fineAll as)
  | .unary _ op a => by
    simpa [Expr.words] using Fine.cons (symbol_ne _ (by cases op <;> simp [UnaryOp.symbol])) (Expr.fine a)
  | .prefix _ op a => by
    simpa [Expr.words] using Fine.cons (w := punctWord op.symbol) (by simp [punctWord]) (Expr.fine a)
  | .spread _ a => by
    simpa [Expr.words] using Fine.cons (w := punctWord "...") (by simp [punctWord]) (Expr.fine a)
  | .postfix _ op a => by
    simpa [Expr.words] using (Expr.fine a).append (Fine.word (w := punctWord op.symbol) (by simp [punctWord]))
  | .binary _ op l r => by
    simpa [Expr.words] using (Expr.fine l).append
      (Fine.cons (symbol_ne _ (by cases op <;> simp [BinOp.symbol])) (Expr.fine r))
  | .cond _ t a b => by
    simpa [Expr.words, List.append_assoc] using (Expr.fine t).append
      (Fine.cons (w := punctWord "?") (by simp [punctWord]) ((Expr.fine a).append
        (Fine.cons (w := punctWord ":") (by simp [punctWord]) (Expr.fine b))))
  | .assign _ op t v => by
    simpa [Expr.words] using (Expr.fine t).append
      (Fine.cons (symbol_ne _ (by cases op <;> simp [AssignOp.symbol])) (Expr.fine v))
  | .arrow _ parens ps b => by
    simpa [Expr.words] using (arrowParams_fine parens ps).append
      (Fine.cons (w := punctWord "=>") (by simp [punctWord]) (Expr.fine b))
  | .arrowBlock _ parens ps b => by
    rw [Expr.words]
    apply (arrowParams_fine parens ps).append
    apply Fine.cons (by simp [punctWord])
    apply fine_joinWordLines _ (by simpa using b.lines_ne_nil 0)
    intro ws hws
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hws
    exact ⟨Stmt.lineOK b 0 l hl, Stmt.lines_nonempty b 0 l hl⟩
  | .asConst _ l => by
    simpa [Expr.words] using (Expr.fine l).append
      (Fine.cons (w := identWord "as") (by simp [identWord]) (Fine.word (w := keywordWord "const") (by simp [keywordWord])))
  | .satisfies _ l t => by
    simpa [Expr.words] using (Expr.fine l).append (Fine.ofLine (w := identWord "satisfies") (by simp [identWord])
      (TypeExpr.line t))
  | .new sp c ts as => by
    rw [show (Expr.new sp c ts as).words =
        keywordWord "new" :: ((TypeExpr.ref sp c ts).words ++ enclose "(" ")" (Expr.wordsOf as)) by
      rw [← typeArgWords_ref sp c ts]; rfl]
    exact Fine.ofLine (by simp [keywordWord])
      ((TypeExpr.line (.ref sp c ts)).append (fine_enclose (Expr.fineAll as)).1)
termination_by e => sizeOf e

theorem Expr.fineAll : ∀ es : List Expr, ∀ x ∈ Expr.wordsOf es, Fine x
  | [], _, hx => by simp [Expr.wordsOf] at hx
  | e :: es, x, hx => by
    simp only [Expr.wordsOf, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact Expr.fine e
    · exact Expr.fineAll es x hx
termination_by es => sizeOf es

theorem Property.fine : ∀ q : Property, Fine q.words
  | .shorthand _ n => by simpa [Property.words] using Fine.word (w := identWord n) (by simp [identWord])
  | .keyValue _ k v => by
    have hk : Fine k.words := by
      cases k with
      | ident n => simpa [PropKey.words] using Fine.word (propertyName_ne n)
      | string v => simpa [PropKey.words] using Fine.word (w := [.string v]) (by simp)
      | number t => simpa [PropKey.words] using Fine.word (w := [.number t]) (by simp)
    simpa [Property.words] using hk.append (Fine.cons (w := punctWord ":") (by simp [punctWord]) (Expr.fine v))
  | .spread _ v => by
    simpa [Property.words] using Fine.cons (w := punctWord "...") (by simp [punctWord]) (Expr.fine v)
termination_by q => sizeOf q

theorem Property.fineAll : ∀ ps : List Property, ∀ x ∈ Property.wordsOf ps, Fine x
  | [], _, hx => by simp [Property.wordsOf] at hx
  | q :: ps, x, hx => by
    simp only [Property.wordsOf, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact Property.fine q
    · exact Property.fineAll ps x hx
termination_by ps => sizeOf ps

theorem VarDecl.line (d : VarDecl) : LineOK d.words := by
  simp only [VarDecl.words_eq]
  refine (((LineOK.cons d.kind.word_ne (LineOK.word (w := identWord d.name) (by simp [identWord]))).append
    (typeAnnotation_line _)).append ?_).append (LineOK.word (w := punctWord ";") (by simp [punctWord]))
  split
  · exact LineOK.cons (by simp [punctWord]) (Expr.fine _).line
  · exact LineOK.nil
termination_by sizeOf d
decreasing_by
  apply VarDecl.sizeOf_init
  assumption

theorem Expr.optLine : ∀ o : Option Expr, LineOK (optWords o)
  | none => LineOK.nil
  | some e => (Expr.fine e).line
termination_by o => sizeOf o

theorem Stmt.lineOK : ∀ (st : Stmt) (d : Nat), ∀ l ∈ st.lines d, LineOK l.2
  | .varDecl _ v, d, l, hl => by simp [Stmt.lines] at hl; subst hl; exact v.line
  | .destructure _ k p ty e, d, l, hl => by
    simp [Stmt.lines] at hl; subst hl
    simpa [List.append_assoc] using ((((LineOK.word k.word_ne).append p.line).append (typeAnnotation_line ty)).append
      (LineOK.cons (w := punctWord "=") (by simp [punctWord]) (Expr.fine e).line)).append
        (LineOK.word (w := punctWord ";") (by simp [punctWord]))
  | .objectDestructure _ k p ty e, d, l, hl => by
    simp [Stmt.lines] at hl; subst hl
    simpa [List.append_assoc] using ((((LineOK.word k.word_ne).append (Expr.fine p).line).append (typeAnnotation_line ty)).append
      (LineOK.cons (w := punctWord "=") (by simp [punctWord]) (Expr.fine e).line)).append
        (LineOK.word (w := punctWord ";") (by simp [punctWord]))
  | .exprStmt _ e, d, l, hl => by
    simp [Stmt.lines] at hl; subst hl
    exact (Expr.fine e).line.append (LineOK.word (w := punctWord ";") (by simp [punctWord]))
  | .returnStmt _ none, d, l, hl => by
    simp [Stmt.lines] at hl; subst hl
    exact LineOK.cons (by simp [keywordWord]) (LineOK.word (w := punctWord ";") (by simp [punctWord]))
  | .returnStmt _ (some e), d, l, hl => by
    simp [Stmt.lines] at hl; subst hl
    exact LineOK.cons (by simp [keywordWord])
      ((Expr.fine e).line.append (LineOK.word (w := punctWord ";") (by simp [punctWord])))
  | .throwStmt _ e, d, l, hl => by
    simp [Stmt.lines] at hl; subst hl
    exact LineOK.cons (by simp [keywordWord])
      ((Expr.fine e).line.append (LineOK.word (w := punctWord ";") (by simp [punctWord])))
  | .tryCatch _ b n h, d, l, hl => by
    simp only [Stmt.lines, List.mem_cons, List.mem_append] at hl
    rcases hl with (rfl | hl) | (rfl | hl)
    · exact LineOK.word (by simp [keywordWord])
    · exact Stmt.lineOK b d l hl
    · exact LineOK.cons (by simp [keywordWord]) (LineOK.cons (by simp [punctWord])
        (LineOK.cons (by simp [identWord]) (LineOK.word (by simp [punctWord]))))
    · exact Stmt.lineOK h d l hl
  | .ifStmt _ test t none, d, l, hl => by
    simp only [Stmt.lines, List.mem_cons] at hl
    rcases hl with rfl | hl
    · exact LineOK.cons (by simp [keywordWord]) (LineOK.cons (by simp [punctWord])
        ((Expr.fine test).line.append (LineOK.word (w := punctWord ")") (by simp [punctWord]))))
    · exact Stmt.lineOK t _ l hl
  | .ifStmt _ test t (some e), d, l, hl => by
    simp only [Stmt.lines, List.mem_cons, List.mem_append] at hl
    rcases hl with (rfl | hl) | (rfl | hl)
    · exact LineOK.cons (by simp [keywordWord]) (LineOK.cons (by simp [punctWord])
        ((Expr.fine test).line.append (LineOK.word (w := punctWord ")") (by simp [punctWord]))))
    · exact Stmt.lineOK t _ l hl
    · exact LineOK.word (by simp [keywordWord])
    · exact Stmt.lineOK e _ l hl
  | .forOfStmt _ kind name it body, d, l, hl => by
    simp only [Stmt.lines, List.mem_cons] at hl
    rcases hl with rfl | hl
    · exact LineOK.cons (by simp [keywordWord]) (LineOK.cons (by simp [punctWord]) (LineOK.cons kind.word_ne
        (LineOK.cons (by simp [identWord]) (LineOK.cons (by simp [identWord])
          ((Expr.fine it).line.append (LineOK.word (w := punctWord ")") (by simp [punctWord])))))))
    · exact Stmt.lineOK body _ l hl
  | .forOfPattern _ kind p it body, d, l, hl => by
    simp only [Stmt.lines, List.mem_cons] at hl
    rcases hl with rfl | hl
    · exact ((LineOK.cons (by simp [keywordWord]) (LineOK.cons (by simp [punctWord]) (LineOK.cons kind.word_ne
        p.line))).append (LineOK.cons (by simp [identWord]) (Expr.fine it).line)).append
        (LineOK.word (w := punctWord ")") (by simp [punctWord]))
    · exact Stmt.lineOK body _ l hl
  | .forStmt _ init test update body, d, l, hl => by
    simp only [Stmt.lines, List.mem_cons] at hl
    rcases hl with rfl | hl
    · have hi : LineOK (forInitWords init) := by
        cases init with
        | none => exact LineOK.word (by simp [punctWord])
        | some v => exact v.line
      exact (((LineOK.cons (by simp [keywordWord]) (LineOK.cons (by simp [punctWord]) hi)).append (Expr.optLine test)).append
        (LineOK.cons (by simp [punctWord]) (Expr.optLine update))).append
          (LineOK.word (w := punctWord ")") (by simp [punctWord]))
    · exact Stmt.lineOK body _ l hl
  | .funDecl _ name tps params rt body, d, l, hl => by
    simp only [Stmt.lines, List.mem_cons] at hl
    rcases hl with rfl | hl
    · have hp : ∀ x ∈ params.map Param.words, Fine x := by
        intro x hx
        simp only [List.mem_map] at hx
        obtain ⟨p, _, rfl⟩ := hx
        exact Fine.ofLine (by simp [identWord]) (paramRest_line p)
      have := LineOK.cons (w := keywordWord "function") (by simp [keywordWord])
        (LineOK.cons (w := identWord name) (by simp [identWord])
          ((typeParamWords_line tps).append ((fine_enclose (o := "(") (c := ")") hp).line.append
            (typeAnnotation_line rt))))
      simpa [List.append_assoc] using this
    · exact Stmt.lineOK body _ l hl
  | .whileStmt _ test body, d, l, hl => by
    simp only [Stmt.lines, List.mem_cons] at hl
    rcases hl with rfl | hl
    · exact LineOK.cons (by simp [keywordWord]) (LineOK.cons (by simp [punctWord])
        ((Expr.fine test).line.append (LineOK.word (w := punctWord ")") (by simp [punctWord]))))
    · exact Stmt.lineOK body _ l hl
  | .block _ body, d, l, hl => by
    simp only [Stmt.lines, List.mem_cons, List.mem_append] at hl
    rcases hl with (rfl | hl) | (rfl | hl)
    · exact LineOK.word (by simp [punctWord])
    · exact Stmt.lineOKAll body _ l hl
    · exact LineOK.word (by simp [punctWord])
    · simp at hl
  | .breakStmt _, d, l, hl | .continueStmt _, d, l, hl => by
    simp [Stmt.lines] at hl; subst hl
    exact LineOK.cons (by simp [keywordWord]) (LineOK.word (w := punctWord ";") (by simp [punctWord]))
  | .empty _, d, l, hl => by simp [Stmt.lines] at hl; subst hl; exact LineOK.word (by simp [punctWord])
  | .switchStmt _ disc cs, d, l, hl => by
    simp only [Stmt.lines, List.mem_cons, List.mem_append] at hl
    rcases hl with (rfl | hl) | (rfl | hl)
    · exact LineOK.cons (by simp [keywordWord]) (LineOK.cons (by simp [punctWord])
        ((Expr.fine disc).line.append (LineOK.cons (by simp [punctWord])
          (LineOK.word (w := punctWord "{") (by simp [punctWord])))))
    · exact Stmt.lineOKClauses cs _ l hl
    · exact LineOK.word (by simp [punctWord])
    · simp at hl
termination_by st => sizeOf st

theorem Stmt.lineOKAll : ∀ (ss : List Stmt) (d : Nat), ∀ l ∈ Stmt.linesOf d ss, LineOK l.2
  | [], _, l, hl => by simp [Stmt.linesOf] at hl
  | s :: ss, d, l, hl => by
    simp only [Stmt.linesOf, List.mem_append] at hl
    rcases hl with hl | hl
    · exact Stmt.lineOK s d l hl
    · exact Stmt.lineOKAll ss d l hl
termination_by ss => sizeOf ss

theorem Stmt.lineOKClauses : ∀ (cs : List (Option Expr × List Stmt)) (d : Nat),
    ∀ l ∈ Stmt.clauseLines d cs, LineOK l.2
  | [], _, l, hl => by simp [Stmt.clauseLines] at hl
  | (t, b) :: cs, d, l, hl => by
    simp only [Stmt.clauseLines, List.mem_cons, List.mem_append] at hl
    rcases hl with (rfl | hl) | hl
    · cases t with
      | some e =>
        exact LineOK.cons (by simp [keywordWord])
          ((Expr.fine e).line.append (LineOK.word (w := punctWord ":") (by simp [punctWord])))
      | none => exact LineOK.cons (by simp [keywordWord]) (LineOK.word (w := punctWord ":") (by simp [punctWord]))
    · exact Stmt.lineOKAll b _ l hl
    · exact Stmt.lineOKClauses cs d l hl
termination_by cs => sizeOf cs

end

theorem exportWords_line (e : Bool) : LineOK (exportWords e) := by
  cases e
  · exact LineOK.nil
  · exact LineOK.word (by simp [keywordWord])

theorem ClassMember.lineOK : ∀ m : ClassMember, ∀ depth l, l ∈ m.lines depth → LineOK l.2
  | .field f, depth, l, hl => by
    simp only [ClassMember.lines, List.mem_singleton] at hl
    subst hl
    have h1 : LineOK (if f.readonly then [identWord "readonly"] else []) := by
      split
      · exact LineOK.word (by simp [identWord])
      · exact LineOK.nil
    have h2 : LineOK (if f.optional then [punctWord "?"] else []) := by
      split
      · exact LineOK.word (by simp [punctWord])
      · exact LineOK.nil
    have := ((h1.append (LineOK.word (propertyName_ne f.name))).append h2).append
      (LineOK.cons (w := punctWord ":") (by simp [punctWord])
        ((TypeExpr.line f.type).append (LineOK.word (w := punctWord ";") (by simp [punctWord]))))
    simpa [Field.words, List.append_assoc] using this
  | .ctor ps body, depth, l, hl => by
    simp only [ClassMember.lines, List.mem_cons] at hl
    rcases hl with rfl | hl
    · have hp : ∀ x ∈ ps.map CtorParam.words, Fine x := by
        intro x hx
        obtain ⟨p, _, rfl⟩ := List.mem_map.mp hx
        have hline : Fine p.param.words := Fine.ofLine (by simp [identWord]) (paramRest_line p.param)
        unfold CtorParam.words; split
        · exact Fine.ofLine (by simp [identWord]) hline.line
        · simpa using hline
      exact LineOK.cons (by simp [identWord]) (fine_enclose hp).line
    · exact Stmt.lineOK body depth l hl
  | .method m, depth, l, hl => by
    simp only [ClassMember.lines, ClassMethod.lines, List.mem_cons] at hl
    rcases hl with rfl | hl
    · have hp : ∀ x ∈ m.params.map Param.words, Fine x := by
        intro x hx
        obtain ⟨p, _, rfl⟩ := List.mem_map.mp hx
        exact Fine.ofLine (by simp [identWord]) (paramRest_line p)
      exact LineOK.cons (propertyName_ne m.name)
        ((fine_enclose hp).line.append (typeAnnotation_line m.returnType))
    · exact Stmt.lineOK m.body depth l hl

theorem ImportName.fine (n : ImportName) : Fine n.words := by
  unfold ImportName.words
  cases n.alias with
  | none =>
    simp only [aliasWords, List.append_nil]
    split
    · exact Fine.ofLine (by simp [identWord]) (LineOK.word (by simp [identWord]))
    · exact Fine.word (by simp [identWord])
  | some a =>
    simp only [aliasWords]
    have ha : Fine [identWord "as", identWord a] :=
      Fine.ofLine (by simp [identWord]) (LineOK.word (by simp [identWord]))
    split
    · exact (Fine.ofLine (by simp [identWord]) (LineOK.word (by simp [identWord]))).append ha
    · exact (Fine.word (by simp [identWord])).append ha

theorem Decl.lineOK : ∀ d : Decl, ∀ l ∈ d.lines, LineOK l.2
  | .classDecl d, l, hl => by
    simp only [Decl.lines, ClassDecl.lines, List.mem_cons, List.mem_append,
      List.not_mem_nil, or_false] at hl
    rcases hl with (rfl | hl) | rfl
    · exact (exportWords_line d.exported).append (LineOK.cons (by simp [keywordWord])
        (LineOK.cons (by simp [identWord]) (LineOK.word (by simp [punctWord]))))
    · obtain ⟨m, _, hl⟩ := List.mem_flatMap.mp hl
      exact ClassMember.lineOK m 1 l hl
    · exact LineOK.word (by simp [punctWord])
  | .errorClass _ exported name ctor, l, hl => by
    simp only [Decl.lines, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hl
    rcases hl with (rfl | hl) | rfl
    · exact (exportWords_line exported).append (LineOK.cons (by simp [keywordWord]) (LineOK.cons (by simp [identWord])
        (LineOK.cons (by simp [keywordWord]) (LineOK.cons (by simp [identWord])
          (LineOK.word (by simp [punctWord]))))))
    · cases ctor with
      | none => simp [ctorLines] at hl
      | some c =>
        obtain ⟨ps, m, runtimeName⟩ := c
        have hname : LineOK (errorNameWords runtimeName) := by
          cases runtimeName <;> simp [errorNameWords, LineOK, breaksOK, keywordWord, punctWord, identWord]
        simp only [ctorLines, List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl | rfl
        · have hp : ∀ x ∈ ps.map CtorParam.words, Fine x := by
            intro x hx
            simp only [List.mem_map] at hx
            obtain ⟨p, _, rfl⟩ := hx
            have hline : Fine p.param.words := Fine.ofLine (by simp [identWord]) (paramRest_line p.param)
            unfold CtorParam.words; split
            · exact Fine.ofLine (by simp [identWord]) hline.line
            · simpa using hline
          exact LineOK.cons (by simp [identWord]) ((fine_enclose hp).line.append (LineOK.word (by simp [punctWord])))
        · exact LineOK.cons (by simp [keywordWord]) (LineOK.cons (by simp [punctWord])
            ((Expr.fine m).line.append
              ((LineOK.cons (by simp [punctWord]) (LineOK.word (by simp [punctWord]))).append hname)))
        · exact LineOK.word (by simp [punctWord])
    · exact LineOK.word (by simp [punctWord])
  | .import _ names source, l, hl => by
    simp [Decl.lines] at hl; subst hl
    have hn : ∀ x ∈ names.map ImportName.words, Fine x := by
      intro x hx
      simp only [List.mem_map] at hx
      obtain ⟨n, _, rfl⟩ := hx
      exact ImportName.fine n
    exact LineOK.cons (by simp [keywordWord]) ((fine_enclose hn).line.append
      (LineOK.cons (by simp [identWord]) (LineOK.cons (by simp) (LineOK.word (by simp [punctWord])))))
  | .exports _ names source, l, hl => by
    simp [Decl.lines] at hl; subst hl
    have hn : ∀ x ∈ names.map ImportName.words, Fine x := by
      intro x hx
      simp only [List.mem_map] at hx
      obtain ⟨n, _, rfl⟩ := hx
      exact ImportName.fine n
    cases source with
    | none =>
      simpa [fromWords] using LineOK.cons (by simp [keywordWord]) ((fine_enclose hn).line.append
        (LineOK.word (w := punctWord ";") (by simp [punctWord])))
    | some src =>
      simpa [fromWords] using LineOK.cons (by simp [keywordWord]) ((fine_enclose hn).line.append
        (LineOK.cons (by simp [identWord]) (LineOK.cons (by simp) (LineOK.word (w := punctWord ";") (by simp [punctWord])))))
  | .function _ exported name tps params rt body, l, hl => by
    simp only [Decl.lines, List.mem_cons] at hl
    rcases hl with rfl | hl
    · have hp : ∀ x ∈ params.map Param.words, Fine x := by
        intro x hx
        simp only [List.mem_map] at hx
        obtain ⟨p, _, rfl⟩ := hx
        exact Fine.ofLine (by simp [identWord]) (paramRest_line p)
      have := (exportWords_line exported).append (LineOK.cons (w := keywordWord "function") (by simp [keywordWord])
        (LineOK.cons (w := identWord name) (by simp [identWord])
          ((typeParamWords_line tps).append
            ((fine_enclose (o := "(") (c := ")") hp).line.append (typeAnnotation_line rt)))))
      simpa [List.append_assoc] using this
    · exact Stmt.lineOK body 0 l hl
  | .interface _ exported name tps fields, l, hl => by
    simp only [Decl.lines, List.mem_cons, List.mem_append, List.mem_map] at hl
    rcases hl with (rfl | ⟨f, _, rfl⟩) | (rfl | hl)
    · have := (exportWords_line exported).append (LineOK.cons (w := identWord "interface") (by simp [identWord])
        (LineOK.cons (w := identWord name) (by simp [identWord])
          ((typeParamWords_line tps).append (LineOK.word (w := punctWord "{") (by simp [punctWord])))))
      simpa [List.append_assoc] using this
    · have h1 : LineOK (if f.readonly then [identWord "readonly"] else []) := by
        split
        · exact LineOK.word (by simp [identWord])
        · exact LineOK.nil
      have h2 : LineOK (if f.optional then [punctWord "?"] else []) := by
        split
        · exact LineOK.word (by simp [punctWord])
        · exact LineOK.nil
      have := ((h1.append (LineOK.word (propertyName_ne f.name))).append h2).append
        (LineOK.cons (w := punctWord ":") (by simp [punctWord])
          ((TypeExpr.line f.type).append (LineOK.word (w := punctWord ";") (by simp [punctWord]))))
      simpa [Field.words, List.append_assoc] using this
    · exact LineOK.word (by simp [punctWord])
    · simp at hl
  | .enum _ exported name members, l, hl => by
    simp only [Decl.lines, List.mem_cons, List.mem_append, List.mem_map] at hl
    rcases hl with (rfl | ⟨m, _, rfl⟩) | (rfl | hl)
    · exact (exportWords_line exported).append (LineOK.cons (by simp [keywordWord]) (LineOK.cons (by simp [identWord])
        (LineOK.word (by simp [punctWord]))))
    · exact LineOK.cons (propertyName_ne m.name) (LineOK.cons (by simp [punctWord]) (LineOK.cons (by simp)
        (LineOK.word (by simp [punctWord]))))
    · exact LineOK.word (by simp [punctWord])
    · simp at hl
  | .typeAlias _ exported name tps ty, l, hl => by
    simp [Decl.lines] at hl; subst hl
    have := (exportWords_line exported).append (LineOK.cons (w := identWord "type") (by simp [identWord])
      (LineOK.cons (w := identWord name) (by simp [identWord]) ((typeParamWords_line tps).append
        (LineOK.cons (w := punctWord "=") (by simp [punctWord])
          ((TypeExpr.line ty).append (LineOK.word (w := punctWord ";") (by simp [punctWord])))))))
    simpa [List.append_assoc] using this
  | .exportedVar _ v, l, hl => by
    simp [Decl.lines] at hl; subst hl
    exact LineOK.cons (by simp [keywordWord]) v.line
  | .stmt st, l, hl => Stmt.lineOK st 0 l hl

/-- Every line that the printer writes for a module meets `breaksOK`. -/
theorem Module.breaksOK (m : Module) : ∀ l ∈ m.lines, breaksOK l.2 = true := by
  intro l hl
  simp only [Module.lines, List.mem_flatMap] at hl
  obtain ⟨d, _, hd⟩ := hl
  exact (Decl.lineOK d l hd).1


/-! ### The round trip on source text -/

/-- The round trip on source text for a module: the parser reads the printed
source of every well-formed module whose printed words lex back as that
module, apart from spans. -/
theorem source_reads {T : Edition} (m : Module) (hm : m.wf T = true) (hw : ∀ l ∈ m.lines, WordsOK T l.2) :
    ∃ m', parseChars m.source.toList T = .ok m' ∧ m'.erase = m.erase := by
  obtain ⟨ts, e, hlex, hlaid, he⟩ := lexChars_render T m.lines (fun l hl w hw' => hw l hl w hw') (Module.breaksOK m)
  obtain ⟨m', s', hp, herase⟩ := module_reads m hm
    { rest := ts ++ [e], left := (ts ++ [e]).length,
      eof := (ts ++ [e]).getLastD { kind := .eof, span := ⟨⟨1, 1⟩, ⟨1, 1⟩⟩, newlineBefore := false },
      target := T } ts e rfl rfl rfl rfl he rfl hlaid
  refine ⟨m', ?_, herase⟩
  simp only [List.getLastD_concat, List.length_append, List.length_singleton] at hp
  simp [parseChars, Module.source, hlex, parseTokens, EStateM.run, bind, Except.bind, hp]

/-- The parser's round trip on source text: when the parser gives the module
`m` from some characters, it reads the printed source of `m` as `m` again,
apart from spans. -/
theorem parseChars_reads {T : Edition} {chars : List Char} {m : Module} (h : parseChars chars T = .ok m) :
    ∃ m', parseChars m.source.toList T = .ok m' ∧ m'.erase = m.erase := by
  simp only [parseChars] at h
  cases hl : lexChars chars T with
  | error e => rw [hl] at h; cases h
  | ok toks =>
    rw [hl] at h
    obtain ⟨hwf, hw⟩ := parseTokens_wf (lexChars_last_eof T chars toks hl)
      (lexChars_ok_kinds T chars toks hl) h
    exact source_reads m hwf hw

end tolean.TypeScript.Syntax
