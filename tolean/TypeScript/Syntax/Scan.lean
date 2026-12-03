import tolean.TypeScript.Syntax.RoundTripExpr

/-!
Continuation-sensitive summaries of the type-argument probe. Unlike literal
token-skeleton equality, these summaries allow a field separator to be omitted
or changed inside braces. They preserve the actual probe in every surrounding
token context.
-/

namespace tolean.TypeScript.Syntax

/-- The brackets left open after a fragment, or `none` if a closing bracket
has no opener or the fragment contains the end of the file. Unlike the
type-argument probe, this scan continues past every `>`. -/
def bracketDepth (depth : Nat) : List TokenKind → Option Nat
  | [] => some depth
  | k :: rest =>
    match k with
    | .eof => none
    | .punct "(" | .punct "[" | .punct "{" => bracketDepth (depth + 1) rest
    | .punct ")" | .punct "]" | .punct "}" =>
      if depth == 0 then none else bracketDepth (depth - 1) rest
    | _ => bracketDepth depth rest

theorem bracketDepth_append (depth : Nat) (a b : List TokenKind) :
    bracketDepth depth (a ++ b) =
      (bracketDepth depth a).bind (fun d => bracketDepth d b) := by
  induction a generalizing depth with
  | nil => rfl
  | cons k a ih =>
    simp only [List.cons_append, bracketDepth]
    split <;> simp_all
    all_goals split <;> simp_all

/-- A fragment preserves every starting bracket depth without underflow. -/
def BracketBalanced (tokens : List TokenKind) : Prop :=
  ∀ depth, bracketDepth depth tokens = some depth

theorem BracketBalanced.nil : BracketBalanced [] := fun _ => rfl

theorem BracketBalanced.append {a b : List TokenKind}
    (ha : BracketBalanced a) (hb : BracketBalanced b) : BracketBalanced (a ++ b) := by
  intro depth
  rw [bracketDepth_append, ha]
  exact hb depth

theorem BracketBalanced.one {k : TokenKind}
    (hk : k ∉ [.punct "(", .punct "[", .punct "{", .punct ")", .punct "]", .punct "}", .eof]) :
    BracketBalanced [k] := by
  intro depth
  cases k with
  | eof => simp at hk
  | punct p =>
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or, TokenKind.punct.injEq] at hk
    simp only [bracketDepth]
    split <;> simp_all
  | _ => rfl

theorem BracketBalanced.enclose {tokens : List TokenKind} (h : BracketBalanced tokens)
    {opening closing : String}
    (ho : opening = "(" ∨ opening = "[" ∨ opening = "{")
    (hc : closing = ")" ∨ closing = "]" ∨ closing = "}") :
    BracketBalanced (.punct opening :: tokens ++ [.punct closing]) := by
  intro depth
  rcases ho with rfl | rfl | rfl <;> rcases hc with rfl | rfl | rfl
  all_goals simp [bracketDepth, bracketDepth_append, h (depth + 1)]

/-- The probe's complete observation of a token fragment, including arbitrary
tokens before and after the fragment. It also keeps the bracket continuation
that a successful probe would otherwise hide. Equality of these functions
is a congruence, not equality of the fragments themselves. -/
def scanView (tokens : List TokenKind) (before after : List TokenKind) : Bool × Option Nat :=
  (closesKinds 0 (before ++ tokens ++ after), bracketDepth 0 (before ++ tokens ++ after))

def ScanEq (a b : List TokenKind) : Prop := scanView a = scanView b

@[simp] theorem ScanEq.refl (tokens : List TokenKind) : ScanEq tokens tokens := rfl

theorem ScanEq.of_eq {a b : List TokenKind} (h : a = b) : ScanEq a b := by
  cases h
  rfl

theorem ScanEq.probeEquiv {a b : List TokenKind} (h : ScanEq a b) :
    ProbePrefixEquiv (closesKinds 0) a b := by
  intro before after
  exact congrArg Prod.fst (congrFun (congrFun h before) after)

theorem ScanEq.of_probeEquiv {a b : List TokenKind}
    (h : ProbePrefixEquiv (closesKinds 0) a b)
    (hb : ∀ depth, bracketDepth depth a = bracketDepth depth b) : ScanEq a b := by
  funext before after
  apply Prod.ext
  · exact h before after
  · simp only [scanView, List.append_assoc, bracketDepth_append, hb]

theorem ScanEq.trans {a b c : List TokenKind} (h₁ : ScanEq a b) (h₂ : ScanEq b c) :
    ScanEq a c := Eq.trans h₁ h₂

theorem ScanEq.symm {a b : List TokenKind} (h : ScanEq a b) : ScanEq b a := Eq.symm h

theorem closesKinds_openPrefix (count depth : Nat) (after : List TokenKind) :
    closesKinds depth (List.replicate count (.punct "{") ++ after) =
      closesKinds (depth + count) after := by
  induction count generalizing depth with
  | zero => simp
  | succ count ih =>
    simp only [List.replicate_succ, List.cons_append, closesKinds]
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih (depth + 1)

theorem ScanEq.at_depth {a b : List TokenKind} (h : ScanEq a b) (depth : Nat)
    (after : List TokenKind) :
    closesKinds depth (a ++ after) = closesKinds depth (b ++ after) := by
  have hp := h.probeEquiv (List.replicate depth (.punct "{")) after
  simpa only [List.append_assoc, closesKinds_openPrefix, Nat.zero_add] using hp

/-- Bracket continuations remain available even after a probe has hit `>`. -/
theorem bracketDepth_openPrefix (count depth : Nat) (after : List TokenKind) :
    bracketDepth depth (List.replicate count (.punct "{") ++ after) =
      bracketDepth (depth + count) after := by
  induction count generalizing depth with
  | zero => simp
  | succ count ih =>
    simp only [List.replicate_succ, List.cons_append, bracketDepth]
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih (depth + 1)

theorem ScanEq.brackets {a b : List TokenKind} (h : ScanEq a b) (depth : Nat) :
    bracketDepth depth a = bracketDepth depth b := by
  have hp := congrArg Prod.snd
    (congrFun (congrFun h (List.replicate depth (.punct "{"))) [])
  simpa only [scanView, List.append_nil, bracketDepth_openPrefix, Nat.zero_add] using hp

theorem ScanEq.append {a b c d : List TokenKind} (h₁ : ScanEq a b) (h₂ : ScanEq c d) :
    ScanEq (a ++ c) (b ++ d) :=
  ScanEq.of_probeEquiv (h₁.probeEquiv.append h₂.probeEquiv)
    (by intro depth; simp only [bracketDepth_append, h₁.brackets, h₂.brackets])

theorem ScanEq.cons {a b : List TokenKind} {token : TokenKind} (h : ScanEq a b) :
    ScanEq (token :: a) (token :: b) :=
  (show ScanEq [token] [token] from rfl).append h

/-- At depths at least `floor`, reading `tokens` either finds a `>` (`hit`),
or resumes the probe at the original depth. The continuation is arbitrary.
The fragment also preserves brackets beyond any successful hit. -/
def ScanSummary (floor : Nat) (hit : Bool) (tokens : List TokenKind) : Prop :=
  (∀ depth, floor ≤ depth → ∀ after,
    closesKinds depth (tokens ++ after) = (hit || closesKinds depth after)) ∧
  BracketBalanced tokens

theorem ScanSummary.nil (floor : Nat) : ScanSummary floor false [] := by
  exact ⟨fun _ _ _ => rfl, BracketBalanced.nil⟩

theorem ScanSummary.weaken {low high : Nat} {hit : Bool} {tokens : List TokenKind}
    (h : ScanSummary low hit tokens) (hle : low ≤ high) :
    ScanSummary high hit tokens := by
  exact ⟨fun depth hd after => h.1 depth (Nat.le_trans hle hd) after, h.2⟩

theorem ScanSummary.of_scanEq {floor : Nat} {hit : Bool} {a b : List TokenKind}
    (h : ScanSummary floor hit b) (heq : ScanEq a b) : ScanSummary floor hit a := by
  exact ⟨fun depth hd after => (heq.at_depth depth after).trans (h.1 depth hd after),
    fun depth => (heq.brackets depth).trans (h.2 depth)⟩

theorem ScanSummary.append {floor : Nat} {a b : List TokenKind} {ha hb : Bool}
    (h₁ : ScanSummary floor ha a) (h₂ : ScanSummary floor hb b) :
    ScanSummary floor (ha || hb) (a ++ b) := by
  refine ⟨?_, h₁.2.append h₂.2⟩
  intro depth hd after
  rw [List.append_assoc, h₁.1 depth hd, h₂.1 depth hd, Bool.or_assoc]

theorem ScanSummary.ident (name : String) : ScanSummary 0 false [.ident name] := by
  exact ⟨fun _ _ _ => rfl, BracketBalanced.one (by simp)⟩

theorem ScanSummary.keyword (name : String) : ScanSummary 0 false [.keyword name] := by
  exact ⟨fun _ _ _ => rfl, BracketBalanced.one (by simp)⟩

theorem ScanSummary.comma : ScanSummary 0 false [.punct ","] := by
  exact ⟨fun _ _ _ => rfl, BracketBalanced.one (by simp)⟩

theorem ScanSummary.colon : ScanSummary 0 false [.punct ":"] := by
  exact ⟨fun _ _ _ => rfl, BracketBalanced.one (by simp)⟩

theorem ScanSummary.question : ScanSummary 0 false [.punct "?"] := by
  exact ⟨fun _ _ _ => rfl, BracketBalanced.one (by simp)⟩

theorem ScanSummary.bar : ScanSummary 0 false [.punct "|"] := by
  exact ⟨fun _ _ _ => rfl, BracketBalanced.one (by simp)⟩

theorem ScanSummary.less : ScanSummary 0 false [.punct "<"] := by
  exact ⟨fun _ _ _ => rfl, BracketBalanced.one (by simp)⟩

/-- A semicolon is neutral only at positive depth; it must not be dropped
unconditionally from the skeleton. -/
theorem ScanSummary.semicolon : ScanSummary 1 false [.punct ";"] := by
  refine ⟨?_, BracketBalanced.one (by simp)⟩
  intro depth hd after
  have hne : depth ≠ 0 := by omega
  simp [closesKinds, hne]

theorem ScanSummary.greater : ScanSummary 0 true [.punct ">"] := by
  exact ⟨fun _ _ _ => rfl, BracketBalanced.one (by simp)⟩

/-- Enclosing a positive-depth summary makes it valid even at depth zero. -/
theorem ScanSummary.enclose {hit : Bool} {tokens : List TokenKind}
    (h : ScanSummary 1 hit tokens) {opening closing : String}
    (ho : opening = "(" ∨ opening = "[" ∨ opening = "{")
    (hc : closing = ")" ∨ closing = "]" ∨ closing = "}") :
    ScanSummary 0 hit (.punct opening :: tokens ++ [.punct closing]) := by
  refine ⟨?_, h.2.enclose ho hc⟩
  intro depth _ after
  have hs := h.1 (depth + 1) (by omega) (.punct closing :: after)
  rcases ho with rfl | rfl | rfl <;> rcases hc with rfl | rfl | rfl
  all_goals
    simpa [List.append_assoc, closesKinds] using hs

/-- Equality of the probe on a prefix at every depth and continuation remains
equality when any source tokens precede that prefix. -/
theorem probePrefixEquiv_of_continuations {a b : List TokenKind}
    (h : ∀ depth after, closesKinds depth (a ++ after) = closesKinds depth (b ++ after)) :
    ProbePrefixEquiv (closesKinds 0) a b := by
  intro before after
  have hbefore : ∀ depth,
      closesKinds depth (before ++ a ++ after) =
        closesKinds depth (before ++ b ++ after) := by
    induction before with
    | nil => intro depth; exact h depth after
    | cons token before ih =>
      intro depth
      cases token with
      | punct p =>
        simp only [List.cons_append, closesKinds]
        split <;> simp_all
      | eof => rfl
      | _ => exact ih depth
  exact hbefore 0

/-- An arrow supplies the probe hit before its body is read. The bodies
need only preserve brackets, even when their internal hits differ. -/
theorem ScanEq.arrow_balanced {a b : List TokenKind}
    (ha : BracketBalanced a) (hb : BracketBalanced b) :
    ScanEq (.punct "=>" :: a) (.punct "=>" :: b) := by
  apply ScanEq.of_probeEquiv
  · apply probePrefixEquiv_of_continuations
    intro depth after
    simp [closesKinds]
  · intro depth
    simpa [bracketDepth] using (ha depth).trans (hb depth).symm
/-- Summaries with the same hit flag may replace one another in every probe
context. This is the congruence needed by expression composition. -/
theorem ScanSummary.probeEquiv {hit : Bool} {a b : List TokenKind}
    (ha : ScanSummary 0 hit a) (hb : ScanSummary 0 hit b) :
    ProbePrefixEquiv (closesKinds 0) a b := by
  apply probePrefixEquiv_of_continuations
  intro depth after
  exact (ha.1 depth (Nat.zero_le _) after).trans (hb.1 depth (Nat.zero_le _) after).symm

theorem ScanSummary.scanEq {hit : Bool} {a b : List TokenKind}
    (ha : ScanSummary 0 hit a) (hb : ScanSummary 0 hit b) : ScanEq a b :=
  ScanEq.of_probeEquiv (ha.probeEquiv hb) (fun depth => (ha.2 depth).trans (hb.2 depth).symm)

/-- A fragment with some stable probe summary. -/
def ScanSafe (floor : Nat) (tokens : List TokenKind) : Prop :=
  ∃ hit, ScanSummary floor hit tokens

theorem ScanSafe.append {floor : Nat} {a b : List TokenKind}
    (ha : ScanSafe floor a) (hb : ScanSafe floor b) : ScanSafe floor (a ++ b) := by
  obtain ⟨aHit, ha⟩ := ha
  obtain ⟨bHit, hb⟩ := hb
  exact ⟨aHit || bHit, ha.append hb⟩

theorem ScanSafe.weaken {low high : Nat} {tokens : List TokenKind}
    (h : ScanSafe low tokens) (hle : low ≤ high) : ScanSafe high tokens := by
  obtain ⟨hit, h⟩ := h
  exact ⟨hit, h.weaken hle⟩

theorem ScanSafe.enclose {tokens : List TokenKind} (h : ScanSafe 1 tokens)
    {opening closing : String} (ho : opening = "(" ∨ opening = "[" ∨ opening = "{")
    (hc : closing = ")" ∨ closing = "]" ∨ closing = "}") :
    ScanSafe 0 (.punct opening :: tokens ++ [.punct closing]) := by
  obtain ⟨hit, h⟩ := h
  exact ⟨hit, h.enclose ho hc⟩

theorem ScanSafe.joined {separator : String}
    (hsep : ScanSummary 0 false [.punct separator]) :
    ∀ (items : List (List TokenKind)),
      (∀ item ∈ items, ScanSafe 0 item) → ScanSafe 0 (joined separator items)
  | [], _ => ⟨false, ScanSummary.nil 0⟩
  | [item], h => by simpa [joined] using h item (by simp)
  | item :: next :: items, h => by
    have htail := ScanSafe.joined hsep (next :: items) (fun x hx => h x (by simp [hx]))
    simpa only [joined, List.singleton_append] using
      (h item (by simp)).append ((show ScanSafe 0 [.punct separator] from ⟨false, hsep⟩).append htail)

theorem ScanSafe.propertyName_safe (name : String) : ScanSafe 0 (propertyName name) := by
  unfold propertyName
  split
  · exact ⟨false, ScanSummary.keyword name⟩
  · exact ⟨false, ScanSummary.ident name⟩

theorem ScanSummary.propertyName_safe (name : String) :
    ScanSummary 0 false (propertyName name) := by
  unfold propertyName
  split
  · exact ScanSummary.keyword name
  · exact ScanSummary.ident name

theorem ScanSummary.field {hit : Bool} {type : TypeExpr}
    (htype : ScanSummary 0 hit type.tokens) (sp : Span) (readonly : Bool)
    (name : String) (optional : Bool) :
    ScanSummary 1 hit (TypeField.field sp readonly name optional type).tokens := by
  rw [TypeField.tokens_field]
  have hreadonly : ScanSummary 1 false (if readonly then [.ident "readonly"] else []) := by
    cases readonly
    · exact ScanSummary.nil 1
    · exact (ScanSummary.ident "readonly").weaken (by decide)
  have hoptional : ScanSummary 1 false (if optional then [.punct "?"] else []) := by
    cases optional
    · exact ScanSummary.nil 1
    · exact ScanSummary.question.weaken (by decide)
  simpa only [Bool.false_or, Bool.or_false] using
    ((((hreadonly.append ((ScanSummary.propertyName_safe name).weaken (by decide))).append hoptional).append
      (ScanSummary.colon.weaken (by decide))).append (htype.weaken (by decide))).append ScanSummary.semicolon

mutual

theorem TypeExpr.scanSafe : ∀ type : TypeExpr, ScanSafe 0 type.tokens
  | .indexed _ receiver key => by
    have hk : ScanSafe 1 [.string key] :=
      ⟨false, (fun _ _ _ => rfl), BracketBalanced.one (by simp)⟩
    simpa [TypeExpr.tokens, TypeExpr.words, punctWord] using
      receiver.scanSafe.append (hk.enclose (.inr (.inl rfl)) (.inr (.inl rfl)))
  | .predicate _ name type => by
    simpa only [TypeExpr.tokens, TypeExpr.words, identWord, List.flatten_cons,
      List.singleton_append] using
      (show ScanSafe 0 [.ident name] from ⟨false, ScanSummary.ident name⟩).append
        ((show ScanSafe 0 [.ident "is"] from ⟨false, ScanSummary.ident "is"⟩).append type.scanSafe)
  | .keyword _ name => by
    simp only [TypeExpr.tokens, TypeExpr.words]
    split <;> first
      | exact ⟨false, ScanSummary.keyword name⟩
      | exact ⟨false, ScanSummary.ident name⟩
  | .null _ => ⟨false, ScanSummary.keyword "null"⟩
  | .literal _ lit => by
    cases lit with
    | string value | number value | bigint value =>
      exact ⟨false, (fun _ _ _ => rfl), BracketBalanced.one (by simp)⟩
    | bool value =>
      exact ⟨false, ScanSummary.keyword (if value then "true" else "false")⟩
  | .ref sp name args => by
    cases args with
    | nil => exact ⟨false, ScanSummary.ident name⟩
    | cons arg args =>
      rw [tokens_ref sp name (arg :: args) (by simp)]
      have hargs := TypeExpr.scanSafe_joined "," ScanSummary.comma (arg :: args)
      simpa only [List.singleton_append] using
        (show ScanSafe 0 [.ident name] from ⟨false, ScanSummary.ident name⟩).append
          ((show ScanSafe 0 [.punct "<"] from ⟨false, ScanSummary.less⟩).append
            (hargs.append ⟨true, ScanSummary.greater⟩))
  | .array sp type => by
    rw [TypeExpr.tokens_array]
    exact type.scanSafe.append
      ((show ScanSafe 1 [] from ⟨false, ScanSummary.nil 1⟩).enclose (.inr (.inl rfl)) (.inr (.inl rfl)))
  | .paren sp type => by
    rw [TypeExpr.tokens_paren]
    exact (type.scanSafe.weaken (by decide)).enclose (.inl rfl) (.inl rfl)
  | .tuple sp readonly types => by
    have hs : ScanSafe 0 (TypeExpr.tuple sp false types).tokens := by
      rw [tokens_tuple]
      exact ((TypeExpr.scanSafe_joined "," ScanSummary.comma types).weaken (by decide)).enclose
        (.inr (.inl rfl)) (.inr (.inl rfl))
    cases readonly with
    | false => exact hs
    | true =>
      rw [tokens_readonly]
      exact (show ScanSafe 0 [.ident "readonly"] from ⟨false, ScanSummary.ident "readonly"⟩).append hs
  | .union sp types => by
    cases types with
    | nil => exact ⟨false, ScanSummary.nil 0⟩
    | cons type types =>
      cases types with
      | nil =>
        rw [tokens_union_one]
        exact (show ScanSafe 0 [.punct "|"] from ⟨false, ScanSummary.bar⟩).append type.scanSafe
      | cons next types =>
        simpa only [TypeExpr.tokens, TypeExpr.words, separated_flatten, wordsOf_eq,
          List.map_map, Function.comp_def] using
          TypeExpr.scanSafe_joined "|" ScanSummary.bar (type :: next :: types)
  | .object sp fields => by
    rw [tokens_object]
    exact (TypeField.scanSafe_all fields).enclose (.inr (.inr rfl)) (.inr (.inr rfl))

theorem TypeExpr.scanSafe_joined (separator : String)
    (hsep : ScanSummary 0 false [.punct separator]) (types : List TypeExpr) :
    ScanSafe 0 (joined separator (types.map TypeExpr.tokens)) := by
  apply ScanSafe.joined hsep
  intro tokens htokens
  obtain ⟨type, _, rfl⟩ := List.mem_map.mp htokens
  exact type.scanSafe

theorem TypeField.scanSafe : ∀ field : TypeField, ScanSafe 1 field.tokens
  | .field sp readonly name optional type => by
    rw [TypeField.tokens_field]
    have hreadonly : ScanSafe 1 (if readonly then [.ident "readonly"] else []) := by
      cases readonly
      · exact ⟨false, ScanSummary.nil 1⟩
      · exact ⟨false, (ScanSummary.ident "readonly").weaken (by decide)⟩
    have hoptional : ScanSafe 1 (if optional then [.punct "?"] else []) := by
      cases optional
      · exact ⟨false, ScanSummary.nil 1⟩
      · exact ⟨false, ScanSummary.question.weaken (by decide)⟩
    exact ((((hreadonly.append ((ScanSafe.propertyName_safe name).weaken (by decide))).append hoptional).append
      ⟨false, ScanSummary.colon.weaken (by decide)⟩).append (type.scanSafe.weaken (by decide))).append
        ⟨false, ScanSummary.semicolon⟩

theorem TypeField.scanSafe_all : ∀ fields : List TypeField, ScanSafe 1 (TypeField.tokensOf fields)
  | [] => ⟨false, ScanSummary.nil 1⟩
  | field :: fields => field.scanSafe.append (TypeField.scanSafe_all fields)

end

theorem ScanSafe.one {k : TokenKind}
    (hk : k ∉ [.punct "(", .punct "[", .punct "{", .punct ")", .punct "]", .punct "}", .eof]) :
    ScanSafe 1 [k] := by
  refine ⟨k == .punct ">" || k == .punct "=>", ?_, BracketBalanced.one hk⟩
  intro depth hd after
  have hd0 : (depth == 0) = false := by simp; omega
  cases k with
  | eof => simp at hk
  | punct p =>
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or, TokenKind.punct.injEq] at hk
    simp only [List.singleton_append, closesKinds]
    split <;> simp_all
  | _ => rfl

theorem ScanSafe.cons {k : TokenKind} {ks : List TokenKind}
    (hk : k ∉ [.punct "(", .punct "[", .punct "{", .punct ")", .punct "]", .punct "}", .eof])
    (h : ScanSafe 1 ks) : ScanSafe 1 (k :: ks) :=
  (ScanSafe.one hk).append h

theorem ScanSafe.all : ∀ {ks : List TokenKind},
    (∀ k ∈ ks, k ∉ [.punct "(", .punct "[", .punct "{", .punct ")", .punct "]", .punct "}", .eof]) →
    ScanSafe 1 ks
  | [], _ => ⟨false, ScanSummary.nil 1⟩
  | k :: ks, h => ScanSafe.cons (h k (by simp)) (ScanSafe.all fun x hx => h x (by simp [hx]))

theorem ScanSafe.enclosed {o c : String} {ks : List TokenKind}
    (ho : o ∈ ["(", "[", "{"]) (hc : c ∈ [")", "]", "}"]) (h : ScanSafe 1 ks) :
    ScanSafe 1 (.punct o :: ks ++ [.punct c]) :=
  (h.enclose (by simpa using ho) (by simpa using hc)).weaken (by decide)

theorem Param.scanSafe (p : Param) : ScanSafe 1 p.words.flatten := by
  obtain ⟨_, n, o, ty⟩ := p
  cases o <;> cases ty with
  | none => exact ScanSafe.all (by simp [Param.words, optionalMark, typeAnnotation, identWord, punctWord])
  | some t =>
    first
    | have := ScanSafe.cons (k := .ident n) (by simp)
        (ScanSafe.cons (k := .punct ":") (by simp) (t.scanSafe.weaken (by decide)))
      simpa [Param.words, optionalMark, typeAnnotation, identWord, punctWord, TypeExpr.tokens] using this
    | have := ScanSafe.cons (k := .ident n) (by simp) (ScanSafe.cons (k := .punct "?") (by simp)
        (ScanSafe.cons (k := .punct ":") (by simp) (t.scanSafe.weaken (by decide))))
      simpa [Param.words, optionalMark, typeAnnotation, identWord, punctWord, TypeExpr.tokens] using this

theorem ArrayPattern.scanSafe (p : ArrayPattern) : ScanSafe 1 p.words.flatten := by
  obtain ⟨inner, h, hk⟩ := p.words_inner
  rw [h]
  apply ScanSafe.enclosed (by simp) (by simp)
  apply ScanSafe.all
  intro k hk' hbad
  apply (hk k hk').not
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hbad ⊢
  rcases hbad with h | h | h | h | h | h | h <;> simp_all

theorem Param.bindingWords_scanSafe (p : Param) : ScanSafe 1 p.bindingWords.flatten := by
  unfold Param.bindingWords
  split
  · exact p.scanSafe
  · rename_i pat _
    cases ht : p.type with
    | none => simpa [typeAnnotation] using pat.scanSafe
    | some t =>
      have := pat.scanSafe.append
        (ScanSafe.cons (k := .punct ":") (by simp) (t.scanSafe.weaken (by decide)))
      simpa [typeAnnotation, punctWord, TypeExpr.tokens] using this

theorem ScanSafe.tokPred : TokPred (ScanSafe 1) where
  nil := ⟨false, ScanSummary.nil 1⟩
  append := ScanSafe.append
  one := ScanSafe.one
  enclosed := ScanSafe.enclosed
  type t := t.scanSafe.weaken (by decide)
  param := Param.scanSafe
  pattern := ArrayPattern.scanSafe

mutual

/-- Every printed expression has a stable close-scan summary at positive depth.
The hit flag records whether the scan encounters a `>`. -/
theorem Expr.scanSafe : ∀ e : Expr, ScanSafe 1 e.tokens
  | .ident _ n => ScanSafe.all (by simp [Expr.tokens, Expr.words, identWord])
  | .regexp .. | .number .. | .bigint .. | .string .. | .null _ | .this _ =>
    ScanSafe.all (by simp [Expr.tokens, Expr.words, keywordWord])
  | .bool _ b => ScanSafe.all (by cases b <;> simp [Expr.tokens, Expr.words, keywordWord])
  | .array _ es => by
    have h := ScanSafe.enclosed (o := "[") (c := "]") (by simp) (by simp)
      (ScanSafe.tokPred.join (Expr.scanSafeAll es))
    simpa [Expr.tokens, Expr.words, enclose, punctWord, separated_flatten, Expr.wordsOf_eq, List.map_map,
      Function.comp_def] using h
  | .object _ ps => by
    have h := ScanSafe.enclosed (o := "{") (c := "}") (by simp) (by simp)
      (ScanSafe.tokPred.join (Property.scanSafeAll ps))
    simpa [Expr.tokens, Expr.words, enclose, punctWord, separated_flatten, Property.wordsOf_eq, List.map_map,
      Function.comp_def] using h
  | .paren _ i => by
    have h := ScanSafe.enclosed (o := "(") (c := ")") (by simp) (by simp) (Expr.scanSafe i)
    simpa [Expr.tokens, Expr.words, punctWord] using h
  | .new sp c ts args => by
    rw [Expr.tokens_new]
    exact ScanSafe.cons (by simp) (((TypeExpr.ref sp c ts).scanSafe.weaken (by decide)).append
      (ScanSafe.enclosed (o := "(") (c := ")") (by simp) (by simp)
        (ScanSafe.tokPred.join (Expr.scanSafeAll args))))
  | .member _ o n => by
    have h := (Expr.scanSafe o).append (ScanSafe.cons (k := .punct ".") (by simp)
      ((ScanSafe.propertyName_safe n).weaken (by decide)))
    simpa [Expr.tokens, Expr.words, punctWord] using h
  | .optMember _ o n => by
    have h := (Expr.scanSafe o).append (ScanSafe.cons (k := .punct "?.") (by simp)
      ((ScanSafe.propertyName_safe n).weaken (by decide)))
    simpa [Expr.tokens, Expr.words, punctWord] using h
  | .index _ o i => by
    have h := (Expr.scanSafe o).append
      (ScanSafe.enclosed (o := "[") (c := "]") (by simp) (by simp) (Expr.scanSafe i))
    simpa [Expr.tokens, Expr.words, punctWord] using h
  | .optIndex _ o i => by
    have h := (Expr.scanSafe o).append (ScanSafe.cons (k := .punct "?.") (by simp)
      (ScanSafe.enclosed (o := "[") (c := "]") (by simp) (by simp) (Expr.scanSafe i)))
    simpa [Expr.tokens, Expr.words, punctWord] using h
  | .call _ c args => by
    have h := (Expr.scanSafe c).append
      (ScanSafe.enclosed (o := "(") (c := ")") (by simp) (by simp)
        (ScanSafe.tokPred.join (Expr.scanSafeAll args)))
    simpa [Expr.tokens, Expr.words, enclose, punctWord, separated_flatten, Expr.wordsOf_eq, List.map_map,
      Function.comp_def] using h
  | .unary _ op a => by
    have h := (ScanSafe.all (ks := symbol op.symbol)
      (by cases op <;> simp [UnaryOp.symbol, symbol, Lex.reservedWords, punctWord, keywordWord])).append
      (Expr.scanSafe a)
    simpa [Expr.tokens, Expr.words] using h
  | .prefix _ op a => by
    have h := (ScanSafe.all (ks := [.punct op.symbol]) (by cases op <;> simp [UpdateOp.symbol])).append
      (Expr.scanSafe a)
    simpa [Expr.tokens, Expr.words, punctWord] using h
  | .postfix _ op a => by
    have h := (Expr.scanSafe a).append
      (ScanSafe.all (ks := [.punct op.symbol]) (by cases op <;> simp [UpdateOp.symbol]))
    simpa [Expr.tokens, Expr.words, punctWord] using h
  | .binary _ op l r => by
    have h := (Expr.scanSafe l).append
      ((ScanSafe.all (ks := symbol op.symbol)
        (by cases op <;> simp [BinOp.symbol, symbol, Lex.reservedWords, punctWord, keywordWord])).append
        (Expr.scanSafe r))
    simpa [Expr.tokens, Expr.words] using h
  | .asConst _ l => by
    rw [Expr.tokens_asConst]
    exact (Expr.scanSafe l).append (ScanSafe.all (by simp))
  | .satisfies _ l t => by
    rw [Expr.tokens_satisfies]
    exact (Expr.scanSafe l).append
      (ScanSafe.cons (k := .ident "satisfies") (by simp) (t.scanSafe.weaken (by decide)))
  | .spread _ v => by
    have h := ScanSafe.cons (k := .punct "...") (by simp) (Expr.scanSafe v)
    simpa [Expr.tokens, Expr.words, punctWord] using h
  | .cond _ t a b => by
    have h := (Expr.scanSafe t).append (ScanSafe.cons (k := .punct "?") (by simp)
      ((Expr.scanSafe a).append (ScanSafe.cons (k := .punct ":") (by simp) (Expr.scanSafe b))))
    simpa [Expr.tokens, Expr.words, punctWord] using h
  | .assign _ op t v => by
    have h := (Expr.scanSafe t).append
      ((ScanSafe.all (ks := symbol op.symbol)
        (by cases op <;> simp [AssignOp.symbol, symbol, Lex.reservedWords, punctWord])).append
        (Expr.scanSafe v))
    simpa [Expr.tokens, Expr.words] using h
  | .arrow _ parens ps b => by
    have hb := ScanSafe.cons (k := .punct "=>") (by simp) (Expr.scanSafe b)
    rw [Expr.tokens_arrow]
    rcases arrowParams_cases parens ps with ⟨p, _, _, hp⟩ | hp
    · rw [hp]; exact (ScanSafe.all (by simp [identWord])).append hb
    · rw [hp, enclose_params_flatten]
      exact (ScanSafe.enclosed (o := "(") (c := ")") (by simp) (by simp)
        (ScanSafe.tokPred.join (xs := ps.map fun p => p.bindingWords.flatten)
          (fun x hx => by simp at hx; obtain ⟨p, _, rfl⟩ := hx; exact p.bindingWords_scanSafe))).append hb
  | .arrowBlock _ parens ps b => by
    have hb := ScanSafe.cons (k := .punct "=>") (by simp) (Stmt.scanSafe b)
    rw [Expr.tokens_arrowBlock]
    rcases arrowParams_cases parens ps with ⟨p, _, _, hp⟩ | hp
    · rw [hp]; exact (ScanSafe.all (by simp [identWord])).append hb
    · rw [hp, enclose_params_flatten]
      exact (ScanSafe.enclosed (o := "(") (c := ")") (by simp) (by simp)
        (ScanSafe.tokPred.join (xs := ps.map fun p => p.bindingWords.flatten)
          (fun x hx => by simp at hx; obtain ⟨p, _, rfl⟩ := hx; exact p.bindingWords_scanSafe))).append hb

theorem Expr.scanSafeAll : ∀ es : List Expr, ∀ x ∈ es.map Expr.tokens, ScanSafe 1 x
  | [], _, h => by simp at h
  | e :: es, x, h => by
    simp at h
    rcases h with rfl | h
    · exact Expr.scanSafe e
    · exact Expr.scanSafeAll es x (by simpa using h)

theorem Property.scanSafe : ∀ q : Property, ScanSafe 1 q.tokens
  | .shorthand _ n => ScanSafe.all (by simp [Property.tokens, Property.words, identWord])
  | .keyValue _ k v => by
    have hk : ScanSafe 1 k.words.flatten := by
      cases k with
      | ident n => simpa [PropKey.words] using (ScanSafe.propertyName_safe n).weaken (show 0 ≤ 1 by decide)
      | string v => exact ScanSafe.all (by simp [PropKey.words])
      | number t => exact ScanSafe.all (by simp [PropKey.words])
    have h := hk.append (ScanSafe.cons (k := .punct ":") (by simp) (Expr.scanSafe v))
    simpa [Property.tokens, Property.words, punctWord] using h
  | .spread _ v => by
    have h := ScanSafe.cons (k := .punct "...") (by simp) (Expr.scanSafe v)
    simpa [Property.tokens, Property.words, punctWord] using h

theorem Property.scanSafeAll : ∀ ps : List Property, ∀ x ∈ ps.map Property.tokens, ScanSafe 1 x
  | [], _, h => by simp at h
  | p :: ps, x, h => by
    simp at h
    rcases h with rfl | h
    · exact Property.scanSafe p
    · exact Property.scanSafeAll ps x (by simpa using h)

theorem Stmt.scanSafe : ∀ s : Stmt, ScanSafe 1 s.blockWords.flatten
  | .varDecl _ ⟨_, _, _, none⟩ => ScanSafe.tokPred.stmt _ trivial
  | .varDecl _ ⟨_, _, _, some e⟩ => ScanSafe.tokPred.stmt _ (Expr.scanSafe e)
  | .destructure _ _ _ _ init => ScanSafe.tokPred.stmt _ (Expr.scanSafe init)
  | .objectDestructure _ _ p _ init => ScanSafe.tokPred.stmt _ ⟨Expr.scanSafe p, Expr.scanSafe init⟩
  | .exprStmt _ e => ScanSafe.tokPred.stmt _ (Expr.scanSafe e)
  | .throwStmt _ e => ScanSafe.tokPred.stmt _ (Expr.scanSafe e)
  | .returnStmt _ none => ScanSafe.tokPred.stmt _ trivial
  | .returnStmt _ (some e) => ScanSafe.tokPred.stmt _ (Expr.scanSafe e)
  | .ifStmt _ test t none => ScanSafe.tokPred.stmt _ ⟨Expr.scanSafe test, Stmt.scanSafe t⟩
  | .ifStmt _ test t (some e) => ScanSafe.tokPred.stmt _ ⟨Expr.scanSafe test, Stmt.scanSafe t, Stmt.scanSafe e⟩
  | .forOfStmt _ _ _ it body => ScanSafe.tokPred.stmt _ ⟨Expr.scanSafe it, Stmt.scanSafe body⟩
  | .forOfPattern _ _ _ it body => ScanSafe.tokPred.stmt _ ⟨Expr.scanSafe it, Stmt.scanSafe body⟩
  | .whileStmt _ it body => ScanSafe.tokPred.stmt _ ⟨Expr.scanSafe it, Stmt.scanSafe body⟩
  | .forStmt _ init test update body => ScanSafe.tokPred.stmt _
    ⟨match init with
      | some ⟨_, _, _, none⟩ => trivial
      | some ⟨_, _, _, some e⟩ => Expr.scanSafe e
      | none => trivial,
     match test with
      | none => trivial
      | some e => Expr.scanSafe e,
     match update with
      | none => trivial
      | some e => Expr.scanSafe e,
     Stmt.scanSafe body⟩
  | .block _ body => ScanSafe.tokPred.stmt _ (Stmt.scanSafeOf body)
  | .breakStmt _ => ScanSafe.tokPred.stmt _ trivial
  | .continueStmt _ => ScanSafe.tokPred.stmt _ trivial
  | .empty _ => ScanSafe.tokPred.stmt _ trivial
  | .switchStmt _ d cs => ScanSafe.tokPred.stmt _ ⟨Expr.scanSafe d, Stmt.scanSafeClauses cs⟩
  | .tryCatch _ b _ h => ScanSafe.tokPred.stmt _ ⟨Stmt.scanSafe b, Stmt.scanSafe h⟩
  | .funDecl _ _ _ _ _ body => ScanSafe.tokPred.stmt _ (Stmt.scanSafe body)

theorem Stmt.scanSafeOf : ∀ ss : List Stmt, ScanSafe 1 (Stmt.blockWordsOf ss).flatten
  | [] => ScanSafe.tokPred.nil
  | s :: ss => ScanSafe.tokPred.stmtCons (Stmt.scanSafe s) (Stmt.scanSafeOf ss)

theorem Stmt.scanSafeClauses : ∀ cs : List (Option Expr × List Stmt), ScanSafe 1 (Stmt.clauseBlockWords cs).flatten
  | [] => ScanSafe.tokPred.nil
  | (test, body) :: cs => ScanSafe.tokPred.clause test body cs
    (match test with
      | none => trivial
      | some e => Expr.scanSafe e) (Stmt.scanSafeOf body) (Stmt.scanSafeClauses cs)

end

end tolean.TypeScript.Syntax
