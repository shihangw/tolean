import tolean.TypeScript.Syntax.RoundTripDecl
import tolean.TypeScript.Syntax.RoundTripLex
import tolean.TypeScript.Syntax.PendingObs

/-!
Every tree that the parser gives is well formed: it satisfies the `wf`
predicates under which `module_reads` proves the round trip.

The proofs run each function of the parser backwards. From `p s = .ok x s'`,
`Parse.bind_ok` splits a do-block into its steps, and each step gives what
the parser checked there. The parser reads only tokens that the lexer gives,
and the last token is the end of the file (`Ready`). So every token that the
parser reads is one that it moves past.

Most of `wf` is the shape of a tree, which follows from the function that
read it. `afterOK` is different: it looks at the printed tokens after a
node, and the parser looked at the source tokens after it. The two agree
where it matters: the source and printed skeletons are equivalent in every
context of the type-argument probe (`ScanEq`). In particular, field separators
may differ inside braces without changing the probe. The printed tokens after a node end
the scan for a `>` wherever the source tokens end it (`Follows`).

The lexer reads the printed source back only when each printed word is one
that it gives (`Word.ok`). A name or a number that the parser read comes from
a token, and every token that the lexer gives has such a kind (`Ready`). So
each result of the parser also carries `WordsOK` for its printed words:
`GaveE` for expressions, `StmtOK` for statements and `DeclOK` for
declarations.
-/

namespace tolean.TypeScript.Syntax

open tolean

variable {blk : ParseM Stmt}

/-! ### Token skeletons -/

/-- The token kinds that `closesKinds` reads: brackets, `;`, `>`, arrows, the
expression operators that rule out types, and the end of the file. -/
def skelKind : TokenKind → Bool
  | .punct "(" | .punct "[" | .punct "{" | .punct ")" | .punct "]" | .punct "}" | .punct ";" | .punct ">"
  | .punct "=>"
  | .punct "&&" | .punct "||" | .punct "??"
  | .punct "===" | .punct "!==" | .punct "==" | .punct "!="
  | .punct "+" | .punct "*" | .punct "/" | .punct "%" | .punct "**"
  | .eof => true
  | _ => false

/-- The kinds of `ks` that `closesKinds` reads. -/
def skel (ks : List TokenKind) : List TokenKind := ks.filter skelKind

theorem closesKinds_skel : ∀ (d : Nat) (ks : List TokenKind), closesKinds d (skel ks) = closesKinds d ks
  | _, [] => rfl
  | d, k :: ks => by
    have ih := fun d' => closesKinds_skel d' ks
    cases k with
    | punct p =>
      by_cases h : skelKind (.punct p) = true
      · simp only [skel, List.filter_cons, h, ↓reduceIte] at ih ⊢
        simp only [closesKinds]
        split <;> simp_all [skelKind]
      · simp only [skel, List.filter_cons, h, Bool.false_eq_true, ↓reduceIte] at ih ⊢
        rw [ih d]
        simp only [closesKinds]
        split <;> simp_all [skelKind]
    | eof => simp [skel, skelKind, closesKinds]
    | _ => simp only [skel, List.filter_cons, skelKind, Bool.false_eq_true, ↓reduceIte, closesKinds] at ih ⊢; exact ih d

theorem skel_append (a b : List TokenKind) : skel (a ++ b) = skel a ++ skel b := by
  simp [skel, List.filter_append]

/-- `closesKinds` gives the same answer on two lists with the same skeleton. -/
theorem closesKinds_of_skel {d : Nat} {a b : List TokenKind} (h : skel a = skel b) :
    closesKinds d a = closesKinds d b := by
  rw [← closesKinds_skel d a, h, closesKinds_skel]

/-- The current scan needs only the old skeleton. A later probe can use
`TokenObservation` and the same prefix-equivalence interface instead. -/
theorem skel_prefix_equiv {a b : List TokenKind} (h : skel a = skel b) :
    ProbePrefixEquiv (closesKinds 0) a b := by
  intro before after
  apply closesKinds_of_skel
  simp only [skel_append, h]

theorem bracketDepth_skel (d : Nat) (tokens : List TokenKind) :
    bracketDepth d (skel tokens) = bracketDepth d tokens := by
  induction tokens generalizing d with
  | nil => rfl
  | cons k tokens ih =>
    cases k with
    | punct p =>
      simp only [skel, List.filter_cons, bracketDepth] at ih ⊢
      split <;> simp_all [skelKind, bracketDepth]
      all_goals split <;> simp_all
    | eof => simp [skel, skelKind, bracketDepth]
    | _ =>
      simp only [skel, List.filter_cons, skelKind, Bool.false_eq_true, ↓reduceIte, bracketDepth] at ih ⊢
      exact ih d

theorem scanEq_skel (tokens : List TokenKind) : ScanEq (skel tokens) tokens := by
  apply ScanEq.of_probeEquiv
  · apply skel_prefix_equiv
    simp [skel, List.filter_filter]
  · exact fun depth => bracketDepth_skel depth tokens

theorem ScanEq.of_skeletons {a b : List TokenKind} (h : ScanEq (skel a) (skel b)) :
    ScanEq a b :=
  (scanEq_skel a).symm.trans (h.trans (scanEq_skel b))

syntax "scan_congr" : tactic
macro_rules
  | `(tactic| scan_congr) => `(tactic| first
      | assumption
      | rfl
      | (apply ScanEq.of_eq; assumption)
      | (apply ScanEq.cons; scan_congr)
      | (apply ScanEq.append <;> scan_congr)
      | (split <;> scan_congr))

/-! ### What follows a node -/

/-- `after`, the printed tokens after a node, ends the scan for a `>` wherever
`rest`, the tokens after the node in the source, ends it. And `after` does
not start with `{`. -/
def Follows (rest after : List (TokenKind × Bool)) : Prop :=
  ProbeFollows (closesKinds 0) (rest.map Prod.fst) (after.map Prod.fst) ∧
    (after.map Prod.fst).head? ≠ some (.punct "{")

/-- The scan of `a ++ [c]`, where `c` is `;` or `)`, finds a `>` only in `a`. -/
theorem closesKinds_end : ∀ (d : Nat) (a rest : List TokenKind) (c : String), (c = ";" ∨ c = ")") →
    closesKinds d (a ++ rest) = false → closesKinds d (a ++ [.punct c]) = false
  | d, [], rest, c, hc, _ => by
    rcases hc with rfl | rfl <;> cases d <;> simp [closesKinds]
  | d, k :: a, rest, c, hc, h => by
    have ih := fun d' => closesKinds_end d' a rest c hc
    simp only [List.cons_append, closesKinds] at h ⊢
    split at h <;> simp_all

theorem follows_end {rest : List (TokenKind × Bool)} {c : String} (hc : c = ";" ∨ c = ")") :
    Follows rest [(.punct c, false)] :=
  ⟨fun a h => by simpa using closesKinds_end 0 a _ c hc h, by rcases hc with rfl | rfl <;> simp⟩

/-- The scan of `a ++ [:]` finds a `>` only in `a`. -/
theorem closesKinds_colon : ∀ (d : Nat) (a rest : List TokenKind),
    closesKinds d (a ++ rest) = false → closesKinds d (a ++ [.punct ":"]) = false
  | d, [], _, _ => by simp [closesKinds]
  | d, k :: a, rest, h => by
    have ih := fun d' => closesKinds_colon d' a rest
    simp only [List.cons_append, closesKinds] at h ⊢
    split at h <;> simp_all

/-- A `:` follows an expression as the end of a statement does. -/
theorem follows_colon {rest : List (TokenKind × Bool)} : Follows rest [(.punct ":", false)] :=
  ⟨fun a h => by simpa using closesKinds_colon 0 a _ h, by simp⟩

/-- Tokens with the same skeleton before both lists keep `Follows`. -/
theorem Follows.prefix {rest after : List (TokenKind × Bool)} {p : List Token} {p' : List TokenKind}
    (h : Follows rest after) (hs : skel (p.map (·.kind)) = skel p')
    (hh : p'.head? ≠ some (.punct "{")) : Follows (p.map Token.seen ++ rest) (sameLine p' ++ after) := by
  refine ⟨by simpa only [List.map_append, seen_fst, sameLine_fst] using h.1.prefix (skel_prefix_equiv hs), ?_⟩
  cases p' with
  | nil => simpa using h.2
  | cons k _ => simpa using hh

theorem Follows.prefix_scan {rest after : List (TokenKind × Bool)} {p : List Token} {p' : List TokenKind}
    (h : Follows rest after) (hs : ScanEq (skel (p.map (·.kind))) (skel p')) (hh : p'.head? ≠ some (.punct "{")) :
    Follows (p.map Token.seen ++ rest) (sameLine p' ++ after) := by
  refine ⟨by simpa only [List.map_append, seen_fst, sameLine_fst] using h.1.prefix hs.of_skeletons.probeEquiv, ?_⟩
  cases p' with
  | nil => simpa using h.2
  | cons k _ => simpa using hh

/-- `Follows`, together with the bounded observation of a continuation.
Only arrows inside the source suffix may use its pending markers. -/
def FollowsAt (last : Option TokenKind) (rest after : List (TokenKind × Bool))
    (pending : List Nat) : Prop :=
  Follows rest after ∧ PendingObsFollowsAt last pending rest after

theorem FollowsAt.follows {last : Option TokenKind} {rest after : List (TokenKind × Bool)} {pending : List Nat}
    (h : FollowsAt last rest after pending) : Follows rest after := h.1

theorem FollowsAt.restrict_pending {last : Option TokenKind} {rest after : List (TokenKind × Bool)}
    {initial final : List Nat} (h : FollowsAt last rest after final)
    (hp : ∀ p ∈ initial, p ∈ final) : FollowsAt last rest after initial :=
  ⟨h.1, h.2.restrict_pending hp⟩

/-- Printed tokens `p'` before both lists, whose source `p` passes the close
scan wherever `p'` does, keep `FollowsAt`, for any last token before them. -/
theorem FollowsAt.prefix {last : Option TokenKind} {rest after : List (TokenKind × Bool)} {p : List Token}
    {p' : List TokenKind} {initial final : List Nat}
    (h : FollowsAt last rest after final) (hs : skel (p.map (·.kind)) = skel p')
    (hh : p'.head? ≠ some (.punct "{"))
    (hab : PendingStep initial final (p.map Token.seen) (sameLine p') rest)
    (hl : last = none ∨ (p'.getLast? = last ∧ EndsOK p')) (last' : Option TokenKind) :
    FollowsAt last' (p.map Token.seen ++ rest) (sameLine p' ++ after) initial :=
  ⟨h.1.prefix hs hh, h.2.prefix_step hab (by simpa only [sameLine_fst] using hl) last'⟩

theorem FollowsAt.prefix_scan {last : Option TokenKind} {rest after : List (TokenKind × Bool)}
    {p : List Token} {p' : List TokenKind} {initial final : List Nat} (h : FollowsAt last rest after final)
    (hs : ScanEq (skel (p.map (·.kind))) (skel p')) (hh : p'.head? ≠ some (.punct "{"))
    (hab : PendingStep initial final (p.map Token.seen) (sameLine p') rest)
    (hl : last = none ∨ (p'.getLast? = last ∧ EndsOK p')) (last' : Option TokenKind) :
    FollowsAt last' (p.map Token.seen ++ rest) (sameLine p' ++ after) initial :=
  ⟨h.1.prefix_scan hs hh, h.2.prefix_step hab (by simpa only [sameLine_fst] using hl) last'⟩

/-- The printed end `;` or `)` of a statement or a group after a node whose
printed tokens end in `last`, where a `>` there passes the follow test. -/
theorem followsAt_end {last : TokenKind} {x : TokenKind × Bool} {r : List (TokenKind × Bool)} {c : String}
    {pending : List Nat}
    (hc : c = ";" ∨ c = ")") (hgt : last = .punct ">" → followObs (x :: r) = true) :
    FollowsAt (some last) (x :: r) [(.punct c, false)] pending :=
  ⟨follows_end hc, PendingObsFollowsAt.end_ hgt
    (fun d => by rcases hc with rfl | rfl <;> cases d <;> simp [closeObs])
    (by rcases hc with rfl | rfl <;> decide)⟩

theorem FollowsAt.close {l : List TokenKind} {x : TokenKind} {rest after : List (TokenKind × Bool)}
    {pending : List Nat} (h : FollowsAt l.getLast? rest after pending) (a : List TokenKind)
    (hl : l = a ++ [x]) : FollowsAt (some x) rest after pending := by
  subst hl; simpa using h

theorem FollowsAt.of_none {last : Option TokenKind} {rest after : List (TokenKind × Bool)}
    {pending : List Nat} (h : FollowsAt none rest after pending) : FollowsAt last rest after pending :=
  ⟨h.1, fun before _ => h.2 before (.inl rfl)⟩

/-- Source tokens `p` that print as nothing, such as a trailing `,`, keep
`FollowsAt` when the close scan passes without them. -/
theorem FollowsAt.drop {last : Option TokenKind} {rest after : List (TokenKind × Bool)} {p : List Token}
    {initial final : List Nat} (h : FollowsAt last rest after final) (hs : skel (p.map (·.kind)) = [])
    (hab : PendingStep initial final (p.map Token.seen) [] rest) :
    FollowsAt last (p.map Token.seen ++ rest) after initial :=
  ⟨by simpa using h.1.prefix (p := p) (p' := []) (by simpa using hs) (by simp),
    fun before hl hb => h.2 before hl (by simpa using hab before 0 (by simpa using hb))⟩

/-- A trailing `,` before the token `w`, which the printer drops. -/
theorem obsLE_dropComma {z w : Token} (hz : z.kind = .punct ",") (R : List (TokenKind × Bool)) :
    ObsLE ([z, w].map Token.seen ++ R) (sameLine [w.kind] ++ R) := by
  have hd : ObsLE [(.punct ",", false), w.seen] [w.seen] :=
    ObsLE.drop (fun _ => by simp [followObs, Parse.typeArgumentFollowBinary,
      Parse.typeArgumentFollowStartsExpression]) (by simp [Parse.typeArgumentFollowStartsExpression])
      (fun _ _ => by simp [closeObs]) _ (by simp [Parse.blockArrowProbeHead])
  have e1 : ObsLE [z.seen] [(.punct ",", false)] := by simpa [sameLine, hz] using obsLE_sameLine [z]
  have a := e1.append (ObsLE.refl (w.seen :: R))
  have b := hd.append (ObsLE.refl R)
  have c := (obsLE_sameLine [w]).append (ObsLE.refl R)
  simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append] at a b c ⊢
  exact (a.trans b).trans (by simpa [sameLine] using c)

/-- A `:` after a node whose printed tokens end in `last`. -/
theorem followsAt_colon {last : TokenKind} {x : TokenKind × Bool} {r : List (TokenKind × Bool)}
    {pending : List Nat}
    (hgt : last = .punct ">" → followObs (x :: r) = true) :
    FollowsAt (some last) (x :: r) [(.punct ":", false)] pending :=
  ⟨follows_colon, PendingObsFollowsAt.end_ hgt (fun d => by cases d <;> simp [closeObs]) (by decide)⟩

/-! ### States -/

/-- The state holds its tokens and their count, the last token is `eof`, the
end of the file, and every other token is one that the lexer reads back for
the state's target (`TokenKind.ok`), as every token that the lexer gives is.
So no token stands for `>=` or `>>`, which the lexer gives as `>` tokens. -/
def Ready (s : ParseState) : Prop :=
  Parse.Good s ∧ s.rest.getLast? = some s.eof ∧ s.eof.kind = .eof ∧
    ∀ t ∈ s.rest, t.kind = .eof ∨ TokenKind.ok s.target t.kind = true

/-- Every word of `ws` lexes back, for the target `T`. -/
def WordsOK (T : Edition) (ws : List Word) : Prop := ∀ w ∈ ws, Word.ok T w = true

theorem WordsOK.nil {T : Edition} : WordsOK T [] := by simp [WordsOK]

theorem WordsOK.append {T : Edition} {a b : List Word} (ha : WordsOK T a) (hb : WordsOK T b) :
    WordsOK T (a ++ b) := by
  intro w hw; rcases List.mem_append.mp hw with h | h
  · exact ha w h
  · exact hb w h

theorem WordsOK.cons {T : Edition} {w : Word} {ws : List Word} (hw : Word.ok T w = true) (h : WordsOK T ws) :
    WordsOK T (w :: ws) := by
  intro x hx; rcases List.mem_cons.mp hx with rfl | hx
  · exact hw
  · exact h x hx

theorem WordsOK.word {T : Edition} {w : Word} (hw : Word.ok T w = true) : WordsOK T [w] :=
  WordsOK.cons hw WordsOK.nil

theorem ok_punct {T : Edition} {p : String} (h : Lex.punctuators.contains p = true) :
    Word.ok T [.punct p] = true := by simpa [Word.ok, TokenKind.ok] using h

theorem ok_keyword {T : Edition} {w : String} (h : Lex.reservedWords.contains w = true) :
    Word.ok T [.keyword w] = true := by simpa [Word.ok, TokenKind.ok] using h

theorem binOp_ok (T : Edition) (op : BinOp) : Word.ok T (symbol op.symbol) = true := by
  cases op <;> simp (config := { decide := true }) [symbol, BinOp.symbol, Lex.reservedWords, punctWord, keywordWord,
    Word.ok, TokenKind.ok, Lex.punctuators]

theorem assignOp_ok (T : Edition) (op : AssignOp) : Word.ok T (symbol op.symbol) = true := by
  cases op <;> simp (config := { decide := true }) [symbol, AssignOp.symbol, punctWord,
    Word.ok, TokenKind.ok, Lex.punctuators]

/-- A token that is not the end of the file has a token after it. -/
theorem Ready.more {s : ParseState} {x : Token} {r : List Token} (h : Ready s) (hs : s.rest = x :: r)
    (hx : x.kind ≠ .eof) : r ≠ [] := by
  rintro rfl
  have := h.2.1
  simp [hs] at this
  exact hx (this ▸ h.2.2.1)

/-- A state whose tokens end the tokens of a ready state is ready. -/
theorem Ready.suffix {s s' : ParseState} {a : List Token} (h : Ready s) (hs : s.rest = a ++ s'.rest)
    (hr : s'.rest ≠ []) (hl : s'.left = s'.rest.length) (he : s'.eof = s.eof) (ht : s'.target = s.target) :
    Ready s' := by
  refine ⟨⟨hr, hl⟩, ?_, he ▸ h.2.2.1, fun t ht' => ht ▸ h.2.2.2 t (by rw [hs]; exact List.mem_append_right _ ht')⟩
  have h1 := h.2.1
  obtain ⟨u, r', hu⟩ := List.exists_cons_of_ne_nil hr
  rw [hs, hu] at h1
  rw [hu, he]
  simpa [List.getLast?_append] using h1

theorem Ready.past {s : ParseState} {x : Token} {r : List Token} (h : Ready s) (hs : s.rest = x :: r)
    (hr : r ≠ []) : Ready (past s x r) :=
  h.suffix (a := [x]) (by simpa using hs) hr (by have := h.1.2; simp [hs] at this; simp [this]) rfl rfl

/-- `advance` reads a token that is not the end of the file. -/
theorem advance_past {s : ParseState} {x : Token} {r : List Token} (h : Ready s) (hs : s.rest = x :: r)
    (hx : x.kind ≠ .eof) : Parse.advance s = .ok x (past s x r) :=
  Parse.advance_cons hs (h.more hs hx)

/-- Two runs from one state give one result. -/
theorem ok_unique {α : Type} {x : ParseM α} {s s₁ s₂ : ParseState} {a b : α} (h₁ : x s = .ok a s₁)
    (h₂ : x s = .ok b s₂) : a = b ∧ s₁ = s₂ := by
  rw [h₁] at h₂; cases h₂; exact ⟨rfl, rfl⟩

/-- `expectPunct p` reads a `p`. -/
theorem expectPunct_inv {s s' : ParseState} {p : String} {t : Token} (h : Ready s)
    (he : Parse.expectPunct p s = .ok t s') :
    t.kind = .punct p ∧ ∃ r, s.rest = t :: r ∧ s' = past s t r ∧ Ready s' := by
  obtain ⟨x, r, hs⟩ : ∃ x r, s.rest = x :: r := by
    cases hr : s.rest with
    | nil => exact absurd hr h.1.1
    | cons x r => exact ⟨x, r, rfl⟩
  simp only [Parse.expectPunct] at he
  rw [Parse.bind_eq (Parse.peek_eq hs)] at he
  by_cases hp : x.isPunct p = true
  · rw [if_pos hp] at he
    have hk : x.kind = .punct p := by simpa [Token.isPunct] using hp
    have hx : x.kind ≠ .eof := by rw [hk]; simp
    rw [advance_past h hs hx] at he
    obtain ⟨rfl, rfl⟩ : x = t ∧ past s x r = s' := by simpa using he
    exact ⟨hk, r, hs, rfl, h.past hs (h.more hs hx)⟩
  · rw [if_neg hp] at he
    exact absurd he (Parse.unexpected_ne_ok _ _ _ _ _)

/-- `readName` reads a name that the parser allows. -/
theorem readName_inv {s s' : ParseState} {n : String} (h : Ready s) (he : Parse.readName s = .ok n s') :
    ∃ t r, t.kind = .ident n ∧ n ∉ Parse.refusedNames ∧ s.rest = t :: r ∧ s' = past s t r ∧ Ready s' := by
  obtain ⟨x, r, hs⟩ : ∃ x r, s.rest = x :: r := by
    cases hr : s.rest with
    | nil => exact absurd hr h.1.1
    | cons x r => exact ⟨x, r, rfl⟩
  simp only [Parse.readName] at he
  generalize hk : x.kind = k at *
  cases k with
  | ident name =>
    have hx : x.kind ≠ .eof := by rw [hk]; simp
    rw [Parse.bind_eq (advance_past h hs hx)] at he
    simp only [hk] at he
    by_cases hn : name ∈ Parse.refusedNames
    · simp [hn, Functor.map, EStateM.map, Parse.failAt, throw, throwThe, MonadExceptOf.throw,
        EStateM.throw] at he
    · simp [hn, pure] at he
      obtain ⟨rfl, rfl⟩ := he
      exact ⟨x, r, hk, hn, hs, rfl, h.past hs (h.more hs hx)⟩
  | eof =>
    simp only [Parse.advance, hs, get, getThe, MonadStateOf.get, EStateM.get, bind, EStateM.bind] at he
    split at he <;> simp_all [set, MonadStateOf.set, EStateM.set, pure, EStateM.pure, Parse.unexpected,
      Parse.failAt, throw, throwThe, MonadExceptOf.throw, EStateM.throw]
  | _ =>
    simp only [Parse.advance, hs, get, getThe, MonadStateOf.get, EStateM.get, bind, EStateM.bind] at he
    split at he <;> simp_all [set, MonadStateOf.set, EStateM.set, pure, EStateM.pure, Parse.unexpected,
      Parse.failAt, throw, throwThe, MonadExceptOf.throw, EStateM.throw]

theorem outOfFuel_ne_ok {α : Type} (s s' : ParseState) (a : α) : (Parse.outOfFuel (A := α)) s ≠ .ok a s' := by
  simp only [Parse.outOfFuel]
  intro h
  rw [Parse.bind_ok] at h
  obtain ⟨_, _, _, h⟩ := h
  exact Parse.failAt_ne_ok _ _ _ _ _ h

/-- A property of a loop's value and state that each step keeps holds when the
loop ends, and so it does before the last step, which said to stop. -/
theorem iterate_inv {σ : Type} {step : σ → ParseM (σ × Bool)} {I : σ → ParseState → Prop}
    (hstep : ∀ a s a' b s', I a s → step a s = .ok (a', b) s' → I a' s') :
    ∀ (n : Nat) (a : σ) (s : ParseState) (r : σ) (s' : ParseState), I a s →
      Parse.iterate n a step s = .ok r s' → I r s' ∧ ∃ a₁ s₁, I a₁ s₁ ∧ step a₁ s₁ = .ok (r, false) s'
  | 0, a, s, r, s', _, h => by
    simp only [Parse.iterate] at h; exact absurd h (outOfFuel_ne_ok _ _ _)
  | n + 1, a, s, r, s', hI, h => by
    rw [Parse.iterate_succ, Parse.bind_ok] at h
    obtain ⟨⟨a', b⟩, s₁, h₁, h⟩ := h
    have hI' := hstep a s a' b s₁ hI h₁
    cases b with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Parse.pure_ok] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨hI', a, s, hI, h₁⟩
    | true => exact iterate_inv hstep n a' s₁ r s' hI' (by simpa using h)

/-- The state has a first token. -/
theorem Ready.cons {s : ParseState} (h : Ready s) : ∃ x r, s.rest = x :: r := by
  cases hr : s.rest with
  | nil => exact absurd hr h.1.1
  | cons x r => exact ⟨x, r, rfl⟩

/-- `advance` reads the first token, and moves past it unless it is the end of the file. -/
theorem advance_inv {s s' : ParseState} {x t : Token} {r : List Token} (h : Ready s) (hs : s.rest = x :: r)
    (ha : Parse.advance s = .ok t s') : t = x ∧ (x.kind ≠ .eof → s' = past s x r ∧ Ready s') := by
  by_cases hx : x.kind = .eof
  · simp only [Parse.advance, hs, get, getThe, MonadStateOf.get, EStateM.get, bind, EStateM.bind, set,
      MonadStateOf.set, EStateM.set, pure, EStateM.pure] at ha
    split at ha <;> simp_all
  · obtain ⟨rfl, rfl⟩ := ok_unique ha (advance_past h hs hx)
    exact ⟨rfl, fun _ => ⟨rfl, h.past hs (h.more hs hx)⟩⟩

/-! ### Types -/

theorem primaryWF_arrayWF : ∀ t : TypeExpr, t.primaryWF = true → t.arrayWF = true
  | .keyword .., h | .null _, h | .literal .., h | .ref .., h | .paren .., h => by
    revert h; simp [TypeExpr.primaryWF, TypeExpr.arrayWF]
  | .tuple _ ro _, h => by cases ro <;> revert h <;> simp [TypeExpr.primaryWF, TypeExpr.arrayWF]
  | .object _ _, h => by simpa [TypeExpr.primaryWF, TypeExpr.arrayWF] using h
  | .array .., h | .union .., h => by simp [TypeExpr.primaryWF] at h

/-- A primary type is not `readonly [A, B]`. -/
theorem primaryWF_notReadonly : ∀ t : TypeExpr, t.primaryWF = true → t.isReadonlyTuple = false
  | .tuple _ ro _, h => by cases ro <;> simp_all [TypeExpr.primaryWF, TypeExpr.isReadonlyTuple]
  | .keyword .., _ | .null _, _ | .literal .., _ | .ref .., _ | .paren .., _ | .array .., _ | .union .., _ |
      .object .., _ => rfl

theorem arrayWF_wf : ∀ t : TypeExpr, t.arrayWF = true → t.wf = true
  | .indexed _ _ _, h => by simpa [TypeExpr.arrayWF, TypeExpr.wf] using h
  | .array _ _, h | .keyword .., h | .null _, h | .literal .., h | .ref .., h | .paren .., h | .tuple .., h |
      .object .., h => by
    revert h; simp [TypeExpr.arrayWF, TypeExpr.wf]
  | .union .., h => by simp [TypeExpr.arrayWF] at h

theorem wordsOK_append_iff {T : Edition} {a b : List Word} : WordsOK T (a ++ b) ↔ WordsOK T a ∧ WordsOK T b := by
  simp [WordsOK, or_imp, forall_and]

theorem wordsOK_cons_iff {T : Edition} {w : Word} {ws : List Word} :
    WordsOK T (w :: ws) ↔ Word.ok T w = true ∧ WordsOK T ws := by
  simp [WordsOK]

theorem wordsOK_nil_iff {T : Edition} : WordsOK T [] ↔ True := by simp [WordsOK]

/-- Closes `Word.ok T w = true` for a word of fixed keywords, names, punctuators and strings. -/
macro "word_ok" : tactic =>
  `(tactic| (simp only [keywordWord, punctWord, identWord, Word.ok, TokenKind.ok] <;> decide))

/-- Splits `WordsOK T ws` into its words, and closes each from a hypothesis or as a fixed word. -/
macro "words_ok" : tactic => `(tactic| (
  try simp only [wordsOK_append_iff, wordsOK_cons_iff, wordsOK_nil_iff, and_true, true_and]
  all_goals (repeat' apply And.intro)
  all_goals first | assumption | trivial | word_ok))

theorem TypeField.wordsOK {T : Edition} (f : TypeField)
    (hn : ∀ span readonly name optional type, f = .field span readonly name optional type →
      Word.ok T (propertyName name) = true)
    (ht : ∀ span readonly name optional type, f = .field span readonly name optional type →
      WordsOK T type.words) : WordsOK T f.words := by
  cases f with
  | field span readonly name optional type =>
    have hname := hn span readonly name optional type rfl
    have htype := ht span readonly name optional type rfl
    cases readonly <;> cases optional
    all_goals
      dsimp [TypeField.words]
      words_ok

theorem TypeField.wordsOfOK {T : Edition} : ∀ (fields : List TypeField),
    (hn : ∀ f ∈ fields, ∀ span readonly name optional type, f = .field span readonly name optional type →
      Word.ok T (propertyName name) = true) →
    (ht : ∀ f ∈ fields, ∀ span readonly name optional type, f = .field span readonly name optional type →
      WordsOK T type.words) → WordsOK T (TypeField.wordsOf fields)
  | [], _, _ => WordsOK.nil
  | f :: fields, hn, ht =>
    (TypeField.wordsOK f (hn f (by simp)) (ht f (by simp))).append
      (TypeField.wordsOfOK fields
        (fun field hfield => hn field (by simp [hfield]))
        (fun field hfield => ht field (by simp [hfield])))

theorem TypeExpr.objectFieldsWF_of : ∀ (fields : List TypeField),
    (h : ∀ field ∈ fields, ∀ span readonly name optional type,
      field = .field span readonly name optional type → type.wf = true) →
    TypeExpr.objectFieldsWF fields = true
  | [], _ => rfl
  | field :: fields, h => by
    cases field with
    | field span readonly name optional type =>
      simp only [TypeExpr.objectFieldsWF, Bool.and_eq_true]
      exact ⟨h (.field span readonly name optional type) (by simp) span readonly name optional type rfl,
        TypeExpr.objectFieldsWF_of fields
          (fun f hf sp ro n opt ty heq => h f (by simp [hf]) sp ro n opt ty heq)⟩

theorem TypeExpr.object_wordsOK {T : Edition} (span : Span) (fields : List TypeField)
    (hn : ∀ f ∈ fields, ∀ sp readonly name optional type, f = .field sp readonly name optional type →
      Word.ok T (propertyName name) = true)
    (ht : ∀ f ∈ fields, ∀ sp readonly name optional type, f = .field sp readonly name optional type →
      WordsOK T type.words) : WordsOK T (TypeExpr.object span fields).words := by
  simp only [TypeExpr.words]
  exact WordsOK.cons (ok_punct (by decide))
    ((TypeField.wordsOfOK fields hn ht).append (WordsOK.word (ok_punct (by decide))))

@[simp] theorem failAt_bind_ne_ok {α β : Type} (t : Token) (m : String) (f : α → ParseM β)
    (s s' : ParseState) (b : β) :
    (Parse.failAt (A := α) t m >>= f) s ≠ .ok b s' := by
  simp [Parse.failAt, throw, throwThe, MonadExceptOf.throw, EStateM.throw, bind, EStateM.bind]

@[simp] theorem unexpected_bind_ne_ok {α β : Type} (t : Token) (m : String) (f : α → ParseM β)
    (s s' : ParseState) (b : β) :
    (Parse.unexpected (A := α) t m >>= f) s ≠ .ok b s' := by
  simp [Parse.unexpected, Parse.failAt, throw, throwThe, MonadExceptOf.throw, EStateM.throw, bind, EStateM.bind]

/-- What `p` gives when it reads a type for the target `T`: a type that `ok`
accepts, and a state that is still ready. -/
def GivesT (T : Edition) (ok : TypeExpr → Bool) (p : ParseM TypeExpr) : Prop :=
  ∀ s t s', Ready s → s.target = T → p s = .ok t s' → ok t = true ∧ Ready s' ∧ Kept s s'

/-- What a parser of items that hold no expression gives: an item that `P` accepts. -/
def GivesW {α : Type} (T : Edition) (P : α → Prop) (p : ParseM α) : Prop :=
  ∀ s x s', Ready s → s.target = T → p s = .ok x s' → Ready s' ∧ Kept s s' ∧ P x

/-- The steps of a block loop preserve the property of every parsed item. -/
theorem blockStep_wf {α : Type} {T : Edition} {P : α → Prop} {p : ParseM α}
    (hp : GivesW T P p) {s₀ : ParseState} (hT : s₀.target = T)
    {items items' : Array α} {b : Bool} {st st' : ParseState}
    (hI : Ready st ∧ Kept s₀ st ∧ ∀ x ∈ items.toList, P x)
    (h : Parse.blockStep p items st = .ok (items', b) st') :
    Ready st' ∧ Kept s₀ st' ∧ ∀ x ∈ items'.toList, P x := by
  obtain ⟨hR, hK, hall⟩ := hI
  obtain ⟨x, r, hs⟩ := hR.cons
  simp only [Parse.blockStep] at h
  rw [Parse.bind_eq (Parse.peek_eq hs)] at h
  by_cases hc : x.isPunct "}" = true
  · rw [if_pos hc] at h
    simp only [Parse.pure_ok, Prod.mk.injEq] at h
    obtain ⟨⟨rfl, _⟩, rfl⟩ := h
    exact ⟨hR, hK, hall⟩
  rw [if_neg hc, Parse.pure_bind] at h
  by_cases he : x.isEof = true
  · rw [if_pos he] at h
    exact absurd h (unexpected_bind_ne_ok _ _ _ _ _ _)
  rw [if_neg he, Parse.pure_bind, Parse.bind_ok] at h
  obtain ⟨y, s₁, hy, h⟩ := h
  obtain ⟨hR₁, hK₁, hw⟩ := hp _ _ _ hR (hK.target_eq.trans hT) hy
  simp only [Parse.pure_ok, Prod.mk.injEq] at h
  obtain ⟨⟨rfl, _⟩, rfl⟩ := h
  refine ⟨hR₁, hK.trans hK₁, fun x' hx' => ?_⟩
  simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hx'
  rcases hx' with hx' | rfl
  · exact hall x' hx'
  · exact hw

/-- A token that is not the end of the file lexes back, as a word of its own. -/
theorem Ready.tok {s : ParseState} {x : Token} (h : Ready s) (hx : x ∈ s.rest) (hne : x.kind ≠ .eof) :
    Word.ok s.target [x.kind] = true := by
  rcases h.2.2.2 x hx with h' | h'
  · exact absurd h' hne
  · simpa [Word.ok] using h'

/-- What `readPropertyName` gives: an identifier or keyword and a ready state. -/
theorem readPropertyName_inv {s s' : ParseState} {n : String} (h : Ready s)
    (he : Parse.readPropertyName s = .ok n s') :
    ∃ t r, (t.kind = .ident n ∨ t.kind = .keyword n) ∧ s.rest = t :: r ∧
      s' = past s t r ∧ Ready s' := by
  obtain ⟨x, r, hs⟩ := h.cons
  simp only [Parse.readPropertyName] at he
  rw [Parse.bind_ok] at he
  obtain ⟨t, s₁, ha, he⟩ := he
  obtain ⟨rfl, hpast⟩ := advance_inv h hs ha
  generalize hk : t.kind = k at he hpast
  cases k with
  | ident name =>
    obtain ⟨rfl, hR⟩ := hpast (by simp)
    simp only [Parse.pure_ok] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨t, r, .inl hk, hs, rfl, hR⟩
  | keyword name =>
    obtain ⟨rfl, hR⟩ := hpast (by simp)
    simp only [Parse.pure_ok] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨t, r, .inr hk, hs, rfl, hR⟩
  | _ => simp at he

/-- The word of a name or reserved word that the lexer gave, as a property name. -/
theorem propertyName_ok {T : Edition} {k : TokenKind} {n : String}
    (hk : k = .ident n ∨ k = .keyword n) (h : Word.ok T [k] = true) :
    Word.ok T (propertyName n) = true := by
  rcases hk with rfl | rfl
  · simp only [Word.ok, TokenKind.ok, Bool.and_eq_true, Bool.not_eq_true'] at h
    have h2 : n ∉ Lex.reservedWords := by simpa using h.2
    simp [propertyName, h2, identWord, Word.ok, TokenKind.ok, h.1]
  · simp only [Word.ok, TokenKind.ok] at h
    have h2 : n ∈ Lex.reservedWords := by simpa using h
    simp [propertyName, h2, keywordWord, Word.ok, TokenKind.ok]

/-- An action that always refuses. -/
def Refuses {α : Type} (a : ParseM α) : Prop := ∀ s, ∃ e s', a s = .error e s'

theorem Refuses.bind {α β : Type} {a : ParseM α} (ha : Refuses a) (K : α → ParseM β)
    (s s' : ParseState) (r : β) : (a >>= K) s ≠ .ok r s' := by
  obtain ⟨e, s'', he⟩ := ha s
  intro hc
  rw [Parse.bind_ok] at hc
  obtain ⟨_, _, h1, _⟩ := hc
  rw [he] at h1
  cases h1

theorem unexpected_refuses {α : Type} (t : Token) (m : String) :
    Refuses (Parse.unexpected (A := α) t m) := fun _ => ⟨_, _, rfl⟩

theorem pass_err {β : Type} {c : Prop} [Decidable c] {a : ParseM PUnit} (ha : Refuses a)
    {K : PUnit → ParseM β} {s s' : ParseState} {r : β}
    (h : (if c then pure PUnit.unit >>= K else a >>= K) s = .ok r s') :
    c ∧ K () s = .ok r s' := by
  by_cases hc : c
  · rw [if_pos hc, Parse.pure_bind] at h
    exact ⟨hc, h⟩
  · rw [if_neg hc] at h
    exact absurd h (ha.bind _ _ _ _)

theorem fail_err {β : Type} {c : Prop} [Decidable c] {a : ParseM PUnit} (ha : Refuses a)
    {K : PUnit → ParseM β} {s s' : ParseState} {r : β}
    (h : (if c then a >>= K else pure PUnit.unit >>= K) s = .ok r s') :
    ¬c ∧ K () s = .ok r s' := by
  by_cases hc : c
  · rw [if_pos hc] at h
    exact absurd h (ha.bind _ _ _ _)
  · rw [if_neg hc, Parse.pure_bind] at h
    exact ⟨hc, h⟩

theorem seq_inv {β : Type} {c : Prop} [Decidable c] {a : ParseM PUnit}
    {K : PUnit → ParseM β} {s s' : ParseState} {r : β}
    (h : (if c then a >>= K else pure PUnit.unit >>= K) s = .ok r s') :
    ∃ s₁, (c → a s = .ok () s₁) ∧ (¬c → s₁ = s) ∧ K () s₁ = .ok r s' := by
  by_cases hc : c
  · rw [if_pos hc, Parse.bind_ok] at h
    obtain ⟨u, s₁, ha, hK⟩ := h
    exact ⟨s₁, fun _ => ha, fun hn => absurd hc hn, hK⟩
  · rw [if_neg hc, Parse.pure_bind] at h
    exact ⟨s, fun hc' => absurd hc' hc, fun _ => rfl, h⟩

theorem fail_inv {β : Type} {c : Prop} [Decidable c] {t : Token} {msg : String}
    {K : PUnit → ParseM β} {s s' : ParseState} {r : β}
    (h : (if c then Parse.failAt t msg >>= K else pure PUnit.unit >>= K) s = .ok r s') :
    ¬c ∧ K () s = .ok r s' := by
  by_cases hc : c
  · rw [if_pos hc] at h
    exact absurd h (failAt_bind_ne_ok _ _ _ _ _ _)
  · rw [if_neg hc, Parse.pure_bind] at h
    exact ⟨hc, h⟩

/-- `advance` keeps the state ready, also at the end of the file. -/
theorem advance_ready {s s' : ParseState} {t : Token} (hR : Ready s)
    (h : Parse.advance s = .ok t s') : Ready s' ∧ Kept s s' := by
  obtain ⟨x, r, hs⟩ := hR.cons
  cases r with
  | cons u r' =>
    obtain ⟨_, rfl⟩ := ok_unique h (Parse.advance_cons hs (by simp))
    exact ⟨hR.past hs (by simp), Kept.past _ _ _⟩
  | nil =>
    simp only [Parse.advance, hs, get, getThe, MonadStateOf.get, EStateM.get, bind, EStateM.bind, set,
      MonadStateOf.set, EStateM.set, pure, EStateM.pure, EStateM.Result.ok.injEq] at h
    obtain ⟨_, rfl⟩ := h
    refine ⟨⟨⟨by simp, by rw [hR.1.2, hs]⟩, by have := hR.2.1; rw [hs] at this; simpa using this,
      hR.2.2.1, fun t ht => hR.2.2.2 t (by rw [hs]; simpa using ht)⟩,
      ⟨rfl, rfl, rfl, rfl, fun _ h => h⟩⟩

theorem discard_advance_ready {s s' : ParseState} (hR : Ready s)
    (h : (discard Parse.advance) s = .ok () s') : Ready s' ∧ Kept s s' := by
  simp only [discard, Functor.mapConst, Function.comp_apply, EStateM.map] at h
  split at h
  · rename_i t s₁ ha
    simp only [EStateM.Result.ok.injEq] at h
    obtain ⟨_, rfl⟩ := h
    exact advance_ready hR ha
  · simp at h

theorem seq_advance {β : Type} {c : Prop} [Decidable c] {K : PUnit → ParseM β}
    {s s' : ParseState} {r : β} (hR : Ready s)
    (h : (if c then discard Parse.advance >>= K else pure PUnit.unit >>= K) s = .ok r s') :
    ∃ s₁, Ready s₁ ∧ Kept s s₁ ∧ K () s₁ = .ok r s' := by
  obtain ⟨s₁, h1, h2, hk⟩ := seq_inv h
  by_cases hc : c
  · obtain ⟨hR₁, hK₁⟩ := discard_advance_ready hR (h1 hc)
    exact ⟨s₁, hR₁, hK₁, hk⟩
  · have e := h2 hc
    subst e
    exact ⟨_, hR, Kept.refl _, hk⟩

/-- `ws.all (Word.ok T)`, as `WordsOK` states it. -/
theorem wordsOK_iff {T : Edition} {ws : List Word} : ws.all (Word.ok T) = true ↔ WordsOK T ws := by
  simp [WordsOK]

theorem WordsOK.separated {T : Edition} {sep : String} (hs : Lex.punctuators.contains sep = true) :
    ∀ items : List (List Word), (∀ x ∈ items, WordsOK T x) → WordsOK T (separated sep items)
  | [], _ => WordsOK.nil
  | [x], h => by simpa [separated] using h x (by simp)
  | x :: y :: rest, h => by
    simp only [Syntax.separated]
    exact (h x (by simp)).append (WordsOK.cons (ok_punct hs)
      (WordsOK.separated hs (y :: rest) (fun z hz => h z (by simp_all))))

theorem WordsOK.wordsOf {T : Edition} : ∀ ts : List TypeExpr, (∀ t ∈ ts, WordsOK T t.words) →
    ∀ x ∈ TypeExpr.wordsOf ts, WordsOK T x
  | [], _, x, hx => by simp [TypeExpr.wordsOf] at hx
  | t :: ts, h, x, hx => by
    simp only [TypeExpr.wordsOf, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact h t (by simp)
    · exact WordsOK.wordsOf ts (fun u hu => h u (by simp [hu])) x hx

/-- `skip 2` reads two tokens that another token follows. -/
theorem skip_two {s : ParseState} {x y : Token} {r : List Token} (hs : s.rest = x :: y :: r) (hr : r ≠ []) :
    Parse.skip 2 s = .ok () (past (past s x (y :: r)) y r) := by
  rw [Parse.skip, Parse.bind_eq (Parse.discard_eq (Parse.advance_cons hs (by simp))), Parse.skip,
    Parse.bind_eq (Parse.discard_eq (Parse.advance_cons (s := past s x (y :: r)) rfl hr))]
  rfl

theorem arrayStep_inv {T : Edition} {start : Pos} {a a' : TypeExpr} {b : Bool} {s s' : ParseState}
    (hR : Ready s) (h : Parse.arrayStep start a s = .ok (a', b) s') :
    (a.arrayWF = true → a.isReadonlyTuple = false → a'.arrayWF = true ∧ a'.isReadonlyTuple = false) ∧
      (WordsOK T a.words → WordsOK T a'.words) ∧ Ready s' ∧ Kept s s' := by
  obtain ⟨x, r, hs⟩ := hR.cons
  simp only [Parse.arrayStep] at h
  rw [Parse.bind_eq (Parse.peek_eq hs)] at h
  by_cases hc : (!x.isPunct "[" || x.newlineBefore) = true
  · rw [if_pos hc] at h
    simp only [Parse.pure_ok, Prod.mk.injEq] at h
    obtain ⟨⟨rfl, _⟩, rfl⟩ := h
    exact ⟨fun ha hro => ⟨ha, hro⟩, id, hR, Kept.refl s⟩
  · rw [if_neg hc] at h
    have hx : x.kind = .punct "[" := by simp [Token.isPunct] at hc; exact hc.1
    have hr := hR.more hs (by rw [hx]; simp)
    obtain ⟨y, r', rfl⟩ := List.exists_cons_of_ne_nil hr
    rw [Parse.pure_bind, Parse.bind_eq (Parse.peekAt_eq (k := 1) (t := y) (by simp [hs]))] at h
    by_cases hy : y.isPunct "]" = true
    · have hyk : y.kind = .punct "]" := by simpa [Token.isPunct] using hy
      have hR₁ := hR.past hs hr
      have hR₂ := hR₁.past (s := past s x (y :: r')) rfl (hR₁.more rfl (by rw [hyk]; simp))
      simp only [hy, ↓reduceIte] at h
      rw [Parse.pure_bind, Parse.bind_eq (skip_two hs (hR₁.more rfl (by rw [hyk]; simp))),
        Parse.bind_eq (Parse.spanFrom_eq _ _)] at h
      simp only [Parse.pure_ok, Prod.mk.injEq] at h
      obtain ⟨⟨rfl, _⟩, rfl⟩ := h
      exact ⟨fun ha hro => ⟨by simp only [TypeExpr.arrayWF, ha, hro, Bool.not_false, Bool.and_self], rfl⟩, fun ha => by
        simpa [TypeExpr.words] using ha.append (WordsOK.cons (ok_punct (by decide)) (WordsOK.word (ok_punct (by decide)))),
        hR₂, ⟨rfl, rfl, rfl, rfl, fun _ h => h⟩⟩
    · simp only [hy, Bool.false_eq_true, ↓reduceIte] at h
      rw [Parse.bind_eq (Parse.peekAt_eq (k := 1) (t := y) (by simp [hs]))] at h
      cases hyk : y.kind <;> simp only [hyk] at h
      all_goals try
        rw [Parse.bind_ok] at h
        obtain ⟨_, _, hf, _⟩ := h
        exact absurd hf (Parse.failAt_ne_ok _ _ _ _ _)
      all_goals
        rename_i value
        have hR₁ := hR.past hs hr
        have hr' := hR₁.more rfl (by rw [hyk]; simp)
        have hR₂ := hR₁.past (s := past s x (y :: r')) rfl hr'
        rw [Parse.bind_eq (skip_two hs hr'), Parse.bind_ok] at h
        obtain ⟨rb, s₃, hc, h⟩ := h
        obtain ⟨hrb, rest, hs₂, rfl, hR₃⟩ := expectPunct_inv hR₂ hc
        rw [Parse.bind_eq (Parse.spanFrom_eq _ _)] at h
        simp only [Parse.pure_ok, Prod.mk.injEq] at h
        obtain ⟨⟨rfl, _⟩, rfl⟩ := h
        refine ⟨fun ha hro => ⟨?_, rfl⟩, fun ha => ?_, hR₃,
          ⟨rfl, rfl, rfl, rfl, fun _ h => h⟩⟩
        · simp only [TypeExpr.arrayWF, ha, hro, Bool.not_false, Bool.and_self]
        · have hkword : Word.ok T [.string value] = true := by rfl
          simpa [TypeExpr.words] using ha.append
            (WordsOK.cons (ok_punct (by decide))
              (WordsOK.cons hkword (WordsOK.word (ok_punct (by decide)))))

/-- `m` joins items that are all `ok`. -/
theorem push_ok {ok : TypeExpr → Bool} {a : Array TypeExpr} {m : TypeExpr} (ha : ∀ x ∈ a.toList, ok x = true)
    (hm : ok m = true) : ∀ x ∈ (a.push m).toList, ok x = true := by
  intro x hx
  simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hx
  rcases hx with hx | rfl
  · exact ha x hx
  · exact hm

/-- The steps of the loop over the members of a union keep every member `ok`. -/
theorem unionStep_inv {T : Edition} {ok : TypeExpr → Bool} {p : ParseM TypeExpr} (hp : GivesT T ok p)
    {a a' : Array TypeExpr} {b : Bool} {s s' : ParseState} (hR : Ready s) (hT : s.target = T)
    (ha : ∀ m ∈ a.toList, ok m = true)
    (h : Parse.unionStep p a s = .ok (a', b) s') :
    (∀ m ∈ a'.toList, ok m = true) ∧ a.size ≤ a'.size ∧ Ready s' ∧ Kept s s' := by
  obtain ⟨x, r, hs⟩ := hR.cons
  simp only [Parse.unionStep] at h
  rw [Parse.bind_eq (Parse.peek_eq hs)] at h
  by_cases hx : x.isPunct "|" = true
  · have hk : x.kind = .punct "|" := by simpa [Token.isPunct] using hx
    have hne : x.kind ≠ .eof := by rw [hk]; simp
    rw [if_neg (by simp [hx]), Parse.pure_bind, Parse.bind_eq (Parse.discard_eq (advance_past hR hs hne)),
      Parse.bind_ok] at h
    obtain ⟨m, s₁, hm, h⟩ := h
    obtain ⟨hmo, hR₁, hK₁⟩ := hp _ _ _ (hR.past hs (hR.more hs hne)) hT hm
    simp only [Parse.pure_ok, Prod.mk.injEq] at h
    obtain ⟨⟨rfl, _⟩, rfl⟩ := h
    exact ⟨push_ok ha hmo, by simp, hR₁, (Kept.past s x r).trans hK₁⟩
  · rw [if_pos (by simp [hx])] at h
    simp only [Parse.pure_ok, Prod.mk.injEq] at h
    obtain ⟨⟨rfl, _⟩, rfl⟩ := h
    exact ⟨ha, Nat.le_refl _, hR, Kept.refl s⟩

/-- The steps of the loop over type arguments keep every argument `ok`. -/
theorem typeArgStep_inv {T : Edition} {ok : TypeExpr → Bool} {p : ParseM TypeExpr} (hp : GivesT T ok p)
    {a a' : Array TypeExpr} {b : Bool} {s s' : ParseState} (hR : Ready s) (hT : s.target = T)
    (ha : ∀ m ∈ a.toList, ok m = true)
    (h : Parse.typeArgStep p a s = .ok (a', b) s') : (∀ m ∈ a'.toList, ok m = true) ∧ Ready s' ∧ Kept s s' := by
  simp only [Parse.typeArgStep] at h
  rw [Parse.bind_ok] at h
  obtain ⟨m, s₁, hm, h⟩ := h
  obtain ⟨hmo, hR₁, hK₁⟩ := hp _ _ _ hR hT hm
  obtain ⟨x, r, hs⟩ := hR₁.cons
  rw [Parse.bind_eq (Parse.peek_eq hs)] at h
  by_cases hx : x.isPunct "," = true
  · have hk : x.kind = .punct "," := by simpa [Token.isPunct] using hx
    have hne : x.kind ≠ .eof := by rw [hk]; simp
    rw [if_neg (by simp [hx]), Parse.pure_bind, Parse.bind_eq (Parse.discard_eq (advance_past hR₁ hs hne))] at h
    simp only [Parse.pure_ok, Prod.mk.injEq] at h
    obtain ⟨⟨rfl, _⟩, rfl⟩ := h
    exact ⟨push_ok ha hmo, hR₁.past hs (hR₁.more hs hne), hK₁.trans (Kept.past _ x r)⟩
  · rw [if_pos (by simp [hx])] at h
    simp only [Parse.pure_ok, Prod.mk.injEq] at h
    obtain ⟨⟨rfl, _⟩, rfl⟩ := h
    exact ⟨push_ok ha hmo, hR₁, hK₁⟩

/-- A step of the loop over type arguments, or over the elements of a tuple,
adds one. -/
theorem typeArgStep_push {p : ParseM TypeExpr} {a a' : Array TypeExpr} {b : Bool} {s s' : ParseState}
    (h : Parse.typeArgStep p a s = .ok (a', b) s') : ∃ m, a' = a.push m := by
  simp only [Parse.typeArgStep] at h
  rw [Parse.bind_ok] at h
  obtain ⟨m, s₁, -, h⟩ := h
  rw [Parse.bind_eq (show Parse.peek s₁ = .ok (s₁.rest[0]?.getD s₁.eof) s₁ from Parse.peekAt_rest s₁ 0)] at h
  by_cases hx : (s₁.rest[0]?.getD s₁.eof).isPunct "," = true
  · rw [if_neg (by simp [hx]), Parse.pure_bind, Parse.bind_ok] at h
    obtain ⟨_, _, _, h⟩ := h
    simp only [Parse.pure_ok, Prod.mk.injEq] at h
    exact ⟨m, h.1.1.symm⟩
  · rw [if_pos (by simp [hx])] at h
    simp only [Parse.pure_ok, Prod.mk.injEq] at h
    exact ⟨m, h.1.1.symm⟩

/-- `wf` and `WordsOK`, as one test. -/
theorem both {T : Edition} {b : Bool} {ws : List Word} (h1 : b = true) (h2 : WordsOK T ws) :
    (b && ws.all (Word.ok T)) = true := by
  simp [h1, wordsOK_iff.mpr h2]

theorem both_left {T : Edition} {b : Bool} {ws : List Word} (h : (b && ws.all (Word.ok T)) = true) : b = true :=
  ((Bool.and_eq_true _ _).mp h).1

theorem both_right {T : Edition} {b : Bool} {ws : List Word} (h : (b && ws.all (Word.ok T)) = true) :
    WordsOK T ws :=
  wordsOK_iff.mp ((Bool.and_eq_true _ _).mp h).2

/-- A parameter of a function type that the parser gives: an allowed name and
a well-formed type, whose words lex back for the target `T`. -/
def ParamOK (T : Edition) : TypeParam → Prop
  | .param n t => n ∉ Parse.refusedNames ∧ Word.ok T (identWord n) = true ∧ t.wf = true ∧ WordsOK T t.words

/-- The steps of the loop over the parameters of a function type keep every
parameter `ParamOK`. -/
theorem fnParamStep_inv {T : Edition} {p : ParseM TypeExpr}
    (hp : GivesT T (fun t => t.wf && t.words.all (Word.ok T)) p)
    {a a' : Array TypeParam} {b : Bool} {s s' : ParseState} (hR : Ready s) (hT : s.target = T)
    (ha : ∀ q ∈ a.toList, ParamOK T q)
    (h : Parse.fnParamStep p a s = .ok (a', b) s') :
    (∀ q ∈ a'.toList, ParamOK T q) ∧ Ready s' ∧ Kept s s' := by
  simp only [Parse.fnParamStep] at h
  rw [Parse.bind_ok] at h
  obtain ⟨n, s₁, hn, h⟩ := h
  obtain ⟨t, r, htk, hnr, hs, rfl, hR₁⟩ := readName_inv hR hn
  have hnw : Word.ok T (identWord n) = true := by
    have := hT ▸ hR.tok (x := t) (by simp [hs]) (by simp [htk])
    simpa [identWord, htk] using this
  rw [Parse.bind_ok] at h
  obtain ⟨c, s₂, hc, h⟩ := h
  obtain ⟨-, r₂, hs₂, rfl, hR₂⟩ := expectPunct_inv hR₁ hc
  rw [Parse.bind_ok] at h
  obtain ⟨ty, s₃, hty, h⟩ := h
  obtain ⟨htw, hR₃, hK₃⟩ := hp _ _ _ hR₂ hT hty
  have hK : Kept s s₃ := (Kept.past _ _ _).trans ((Kept.past _ _ _).trans hK₃)
  have hall : ∀ q ∈ (a.push (.param n ty)).toList, ParamOK T q := by
    intro q hq
    simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hq
    rcases hq with hq | rfl
    · exact ha q hq
    · exact ⟨hnr, hnw, both_left htw, both_right htw⟩
  obtain ⟨y, r₃, hs₃⟩ := hR₃.cons
  rw [Parse.bind_eq (Parse.peek_eq hs₃)] at h
  by_cases hy : y.isPunct "," = true
  · have hne : y.kind ≠ .eof := by simp [Token.isPunct] at hy; rw [hy]; simp
    simp only [hy, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Parse.pure_bind] at h
    rw [Parse.bind_eq (Parse.discard_eq (advance_past hR₃ hs₃ hne))] at h
    simp only [Parse.pure_ok, Prod.mk.injEq] at h
    obtain ⟨⟨rfl, _⟩, rfl⟩ := h
    exact ⟨hall, hR₃.past hs₃ (hR₃.more hs₃ hne), hK.trans (Kept.past _ _ _)⟩
  · simp only [hy, Bool.not_false, ↓reduceIte, Parse.pure_ok, Prod.mk.injEq] at h
    obtain ⟨⟨rfl, _⟩, rfl⟩ := h
    exact ⟨hall, hR₃, hK⟩

theorem paramsWF_of_ok {T : Edition} : ∀ ps : List TypeParam, (∀ q ∈ ps, ParamOK T q) →
    TypeExpr.paramsWF ps = true ∧ ∀ x ∈ TypeParam.wordsOf ps, WordsOK T x
  | [], _ => ⟨rfl, by simp [TypeParam.wordsOf]⟩
  | .param n t :: ps, h => by
    obtain ⟨hn, hw, htw, hws⟩ := h (.param n t) (by simp)
    obtain ⟨ih1, ih2⟩ := paramsWF_of_ok ps (fun q hq => h q (by simp [hq]))
    refine ⟨by simp [TypeExpr.paramsWF, hn, htw, ih1], ?_⟩
    intro x hx
    simp only [TypeParam.wordsOf, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact WordsOK.cons hw (WordsOK.cons (ok_punct (by decide)) hws)
    · exact ih2 x hx

theorem types_give (T : Edition) : ∀ f : Nat,
    GivesT T (fun t => t.wf && t.words.all (Word.ok T)) (Parse.parseType f) ∧
      GivesT T (fun t => t.arrayWF && t.words.all (Word.ok T)) (Parse.parseArrayType f) ∧
      GivesT T (fun t => t.primaryWF && t.words.all (Word.ok T)) (Parse.parsePrimaryType f)
  | 0 => ⟨fun _ _ _ _ _ h => absurd h (by simp only [Parse.parseType]; exact outOfFuel_ne_ok _ _ _),
      fun _ _ _ _ _ h => absurd h (by simp only [Parse.parseArrayType]; exact outOfFuel_ne_ok _ _ _),
      fun _ _ _ _ _ h => absurd h (by simp only [Parse.parsePrimaryType]; exact outOfFuel_ne_ok _ _ _)⟩
  | f + 1 => by
    obtain ⟨ihT, ihA, ihP⟩ := types_give T f
    have fieldWith_gives : ∀ s fld s', Ready s → s.target = T →
        Parse.parseFieldWith (fun _ => Parse.parseType f) s = .ok fld s' →
        Ready s' ∧ Kept s s' ∧ fld.type.wf = true ∧
          Word.ok T (propertyName fld.name) = true ∧ WordsOK T fld.type.words := by
      intro s fld s' hR hT h
      obtain ⟨x, r, hs⟩ := hR.cons
      simp only [Parse.parseFieldWith] at h
      rw [Parse.bind_eq (Parse.peek_eq hs), Parse.bind_eq (Parse.peekAt_rest s 1)] at h
      obtain ⟨s₁, hR₁, hK₁, h⟩ := seq_advance hR h
      rw [Parse.bind_ok] at h
      obtain ⟨name, s₂, hn, h⟩ := h
      obtain ⟨nm, r₂, hnk, hs₂, rfl, hR₂⟩ := readPropertyName_inv hR₁ hn
      have hT₁ : s₁.target = T := hK₁.target_eq.trans hT
      have hnmok : Word.ok T (propertyName name) = true :=
        propertyName_ok hnk (hT₁ ▸ hR₁.tok (by rw [hs₂]; simp)
          (by rcases hnk with h' | h' <;> rw [h'] <;> simp))
      obtain ⟨y, r₃, hs₃⟩ := hR₂.cons
      rw [Parse.bind_eq (Parse.peek_eq hs₃)] at h
      obtain ⟨s₃, hR₃, hK₃, h⟩ := seq_advance hR₂ h
      obtain ⟨z, r₄, hs₄⟩ := hR₃.cons
      rw [Parse.bind_eq (Parse.peek_eq hs₄)] at h
      obtain ⟨_, h⟩ := fail_inv h
      obtain ⟨hcol, h⟩ := pass_err (unexpected_refuses _ _) h
      have hzne : z.kind ≠ .eof := by simp [Token.isPunct] at hcol; rw [hcol]; simp
      rw [Parse.bind_eq (Parse.discard_eq (advance_past hR₃ hs₄ hzne))] at h
      have hR₄ := hR₃.past hs₄ (hR₃.more hs₄ hzne)
      rw [Parse.bind_eq (Parse.budget_eq _), Parse.bind_ok] at h
      obtain ⟨type, s₅, htype, h⟩ := h
      obtain ⟨htwo, hR₅, hK₅⟩ := ihT _ _ _ hR₄ (hK₃.target_eq.trans hT₁) htype
      have htw := both_left htwo
      have hK : Kept s s₅ :=
        hK₁.trans ((Kept.past _ _ _).trans (hK₃.trans ((Kept.past _ _ _).trans hK₅)))
      obtain ⟨w, r₆, hs₆⟩ := hR₅.cons
      rw [Parse.bind_eq (Parse.peek_eq hs₆)] at h
      by_cases hsep : (w.isPunct ";" || w.isPunct ",") = true
      · have hwne : w.kind ≠ .eof := by
          simp only [Bool.or_eq_true, Token.isPunct, beq_iff_eq] at hsep
          rcases hsep with h' | h' <;> rw [h'] <;> simp
        rw [if_pos hsep, Parse.bind_eq (Parse.discard_eq (advance_past hR₅ hs₆ hwne)),
          Parse.bind_eq (Parse.spanFrom_eq _ _)] at h
        simp only [Parse.pure_ok] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨hR₅.past hs₆ (hR₅.more hs₆ hwne), hK.trans (Kept.past _ _ _), htw,
          hnmok, both_right htwo⟩
      · rw [if_neg hsep] at h
        obtain ⟨_, h⟩ := fail_err (unexpected_refuses _ _) h
        rw [Parse.bind_eq (Parse.spanFrom_eq _ _)] at h
        simp only [Parse.pure_ok] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨hR₅, hK, htw, hnmok, both_right htwo⟩
    have objectField_gives : GivesW T
        (fun field : TypeField => ∀ sp readonly name optional type,
          field = .field sp readonly name optional type →
            type.wf = true ∧ Word.ok T (propertyName name) = true ∧ WordsOK T type.words)
        (Parse.objectTypeField (fun _ => Parse.parseType f)) := by
      intro s field s' hR hT h
      obtain ⟨x, r, hs⟩ := hR.cons
      simp only [Parse.objectTypeField] at h
      rw [Parse.bind_eq (Parse.peek_eq hs)] at h
      by_cases hindex : x.isPunct "[" = true
      · rw [if_pos hindex] at h
        exact absurd h (failAt_bind_ne_ok _ _ _ _ _ _)
      rw [if_neg hindex, Parse.pure_bind] at h
      by_cases hcall : x.isPunct "(" = true
      · rw [if_pos hcall] at h
        exact absurd h (failAt_bind_ne_ok _ _ _ _ _ _)
      rw [if_neg hcall, Parse.pure_bind, Parse.bind_ok] at h
      obtain ⟨f₀, s₁, hf₀, h⟩ := h
      obtain ⟨hR₁, hK₁, hfw, hname, hwords⟩ := fieldWith_gives _ _ _ hR hT hf₀
      simp only [Parse.pure_ok] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨hR₁, hK₁, ?_⟩
      intro sp readonly name optional type heq
      cases heq
      exact ⟨hfw, hname, hwords⟩
    refine ⟨?_, ?_, ?_⟩
    · intro s t s' hR hT h
      obtain ⟨x, r, hs⟩ := hR.cons
      simp only [Parse.parseType] at h
      rw [Parse.bind_eq (Parse.peek_eq hs), Parse.bind_eq (Parse.peekAt_rest _ _),
        Parse.bind_eq (Parse.peekAt_rest _ _)] at h
      by_cases hfn : Parse.startsFunctionType x (s.rest[1]?.getD s.eof) (s.rest[2]?.getD s.eof) = true
      · -- A function type.
        have hx : x.kind = .punct "(" := by
          simp only [Parse.startsFunctionType, Bool.and_eq_true, Token.isPunct, beq_iff_eq] at hfn; exact hfn.1
        have hne : x.kind ≠ .eof := by rw [hx]; simp
        rw [if_pos hfn, Parse.bind_eq (Parse.discard_eq (advance_past hR hs hne))] at h
        have hR₁ := hR.past hs (hR.more hs hne)
        obtain ⟨y, r₁, hs₁⟩ := hR₁.cons
        rw [Parse.bind_ok] at h
        obtain ⟨params, s₂, hpar, h⟩ := h
        simp only [Parse.fnParams] at hpar
        rw [Parse.bind_eq (Parse.peek_eq hs₁)] at hpar
        have hpok : (∀ q ∈ params.toList, ParamOK T q) ∧ Ready s₂ ∧ Kept s s₂ := by
          by_cases hy : y.isPunct ")" = true
          · simp only [hy, ↓reduceIte, Parse.pure_ok] at hpar
            obtain ⟨rfl, rfl⟩ := hpar
            exact ⟨by simp, hR₁, Kept.past _ _ _⟩
          · simp only [hy, Bool.false_eq_true, ↓reduceIte] at hpar
            rw [Parse.pure_bind, Parse.bind_eq (Parse.budget_eq _)] at hpar
            obtain ⟨h1, h2, h3⟩ := (iterate_inv (I := fun a st => (∀ q ∈ a.toList, ParamOK T q) ∧ Ready st ∧
                Kept (past s x r) st)
              (fun a st a' b st' hI hst => by
                obtain ⟨h1, h2, h3⟩ := fnParamStep_inv ihT hI.2.1 (hI.2.2.target_eq.trans hT) hI.1 hst
                exact ⟨h1, h2, hI.2.2.trans h3⟩) _ _ _ _ _ ⟨by simp, hR₁, Kept.refl _⟩ hpar).1
            exact ⟨h1, h2, (Kept.past _ _ _).trans h3⟩
        obtain ⟨hpall, hR₂, hK₂⟩ := hpok
        have hT₂ : s₂.target = T := hK₂.target_eq.trans hT
        rw [Parse.bind_ok] at h
        obtain ⟨c₁, s₃, hc₁, h⟩ := h
        obtain ⟨-, r₃, -, rfl, hR₃⟩ := expectPunct_inv hR₂ hc₁
        rw [Parse.bind_ok] at h
        obtain ⟨c₂, s₄, hc₂, h⟩ := h
        obtain ⟨-, r₄, -, rfl, hR₄⟩ := expectPunct_inv hR₃ hc₂
        obtain ⟨z, r₅, hs₄⟩ := hR₄.cons
        rw [Parse.bind_eq (Parse.peek_eq hs₄)] at h
        obtain ⟨-, h⟩ := fail_inv h
        rw [Parse.bind_ok] at h
        obtain ⟨res, s₅, hres, h⟩ := h
        obtain ⟨hrw, hR₅, hK₅⟩ := ihT _ _ _ hR₄ hT₂ hres
        obtain ⟨hplain, h⟩ := fail_inv h
        have hplain : res.startsPlain = true := by simpa using hplain
        rw [Parse.bind_eq (Parse.spanFrom_eq _ _)] at h
        simp only [Parse.pure_ok] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨hpwf, hpw⟩ := paramsWF_of_ok params.toList hpall
        refine ⟨both (by simp [TypeExpr.wf, hpwf, both_left hrw, hplain]) ?_, hR₅,
          hK₂.trans ((Kept.past _ _ _).trans ((Kept.past _ _ _).trans hK₅))⟩
        simp only [TypeExpr.words]
        exact WordsOK.cons (ok_punct (by decide)) ((WordsOK.separated (sep := ",") (by decide) _ hpw).append
          (WordsOK.cons (ok_punct (by decide)) (WordsOK.cons (ok_punct (by decide)) (both_right hrw))))
      rw [if_neg hfn, Parse.pure_bind] at h
      -- The members after the first, and the token after them.
      have hloop : ∀ (first : TypeExpr) (s₁ : ParseState) (n : Nat) (members : Array TypeExpr) (s₂ : ParseState),
          (first.arrayWF && first.words.all (Word.ok T)) = true → Ready s₁ → s₁.target = T →
          Parse.iterate n #[first] (Parse.unionStep (Parse.parseArrayType f)) s₁ = .ok members s₂ →
          (∀ m ∈ members.toList, (m.arrayWF && m.words.all (Word.ok T)) = true) ∧ 1 ≤ members.size ∧
            Ready s₂ ∧ Kept s₁ s₂ :=
        fun first s₁ n members s₂ hfw hR₁ hT₁ hm => (iterate_inv
          (I := fun a st => (∀ m ∈ a.toList, (m.arrayWF && m.words.all (Word.ok T)) = true) ∧ 1 ≤ a.size ∧
            Ready st ∧ Kept s₁ st)
          (fun a st a' b st' hI hst => by
            obtain ⟨h1, h2, h3, h4⟩ := unionStep_inv ihA hI.2.2.1 (hI.2.2.2.target_eq.trans hT₁) hI.1 hst
            exact ⟨h1, by omega, h3, hI.2.2.2.trans h4⟩) _ _ _ _ _
          ⟨by simpa using hfw, by simp, hR₁, Kept.refl _⟩ hm).1
      have hunion : ∀ (sp : Span) (ms : List TypeExpr), 1 ≤ ms.length →
          (∀ m ∈ ms, (m.arrayWF && m.words.all (Word.ok T)) = true) →
          ((TypeExpr.union sp ms).wf && (TypeExpr.union sp ms).words.all (Word.ok T)) = true := by
        intro sp ms hlen hall
        have hw : ∀ m ∈ ms, WordsOK T m.words := fun m hm => both_right (hall m hm)
        have ha : ∀ m ∈ ms, m.arrayWF = true := fun m hm => both_left (hall m hm)
        match ms, hlen with
        | [m], _ =>
          refine both (by simpa [TypeExpr.wf] using ha) ?_
          simpa [TypeExpr.words] using WordsOK.cons (ok_punct (by decide)) (hw m (by simp))
        | m₁ :: m₂ :: ms', _ =>
          refine both ?_ ?_
          · simp only [TypeExpr.wf, Bool.and_eq_true, decide_eq_true_eq]
            exact ⟨by simp, (allArrayWF_iff _).mpr ha⟩
          · simp only [TypeExpr.words]
            exact WordsOK.separated (sep := "|") (by decide) _ (WordsOK.wordsOf _ hw)
      by_cases hl : x.isPunct "|" = true
      · have hne : x.kind ≠ .eof := by simp [Token.isPunct] at hl; rw [hl]; simp
        rw [if_pos hl, Parse.bind_eq (Parse.discard_eq (advance_past hR hs hne)), Parse.bind_ok] at h
        obtain ⟨first, s₁, hf, h⟩ := h
        obtain ⟨hfw, hR₁, hK₁⟩ := ihA _ _ _ (hR.past hs (hR.more hs hne)) hT hf
        rw [Parse.bind_eq (Parse.budget_eq _), Parse.bind_ok] at h
        obtain ⟨members, s₂, hm, h⟩ := h
        obtain ⟨hmall, hsize, hR₂, hK₂⟩ := hloop first s₁ _ members s₂ hfw hR₁ (hK₁.target_eq.trans hT) hm
        obtain ⟨y, r₂, hs₂⟩ := hR₂.cons
        rw [Parse.bind_eq (Parse.peek_eq hs₂)] at h
        by_cases hamp : y.isPunct "&" = true
        · simp [hamp] at h
        simp only [hamp, hl, Bool.false_eq_true, Bool.true_or, ↓reduceIte, Parse.pure_bind] at h
        rw [Parse.bind_eq (Parse.spanFrom_eq _ _)] at h
        simp only [Parse.pure_ok] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨hunion _ _ (by simpa using hsize) hmall, hR₂, (Kept.past _ _ _).trans (hK₁.trans hK₂)⟩
      · rw [if_neg hl, Parse.pure_bind, Parse.bind_ok] at h
        obtain ⟨first, s₁, hf, h⟩ := h
        obtain ⟨hfw, hR₁, hK₁⟩ := ihA _ _ _ hR hT hf
        rw [Parse.bind_eq (Parse.budget_eq _), Parse.bind_ok] at h
        obtain ⟨members, s₂, hm, h⟩ := h
        obtain ⟨hmall, hsize, hR₂, hK₂⟩ := hloop first s₁ _ members s₂ hfw hR₁ (hK₁.target_eq.trans hT) hm
        obtain ⟨y, r₂, hs₂⟩ := hR₂.cons
        rw [Parse.bind_eq (Parse.peek_eq hs₂)] at h
        by_cases hamp : y.isPunct "&" = true
        · simp [hamp] at h
        simp only [hamp, hl, Bool.false_eq_true, Bool.false_or, ↓reduceIte, Parse.pure_bind] at h
        by_cases hbig : members.size > 1
        · simp only [hbig, decide_true, ↓reduceIte] at h
          rw [Parse.bind_eq (Parse.spanFrom_eq _ _)] at h
          simp only [Parse.pure_ok] at h
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨hunion _ _ (by simpa using hsize) hmall, hR₂, hK₁.trans hK₂⟩
        · simp only [hbig, decide_false, Bool.false_eq_true, ↓reduceIte, Parse.pure_bind, Parse.pure_ok] at h
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨both (arrayWF_wf _ (both_left hfw)) (both_right hfw), hR₂, hK₁.trans hK₂⟩
    · intro s t s' hR hT h
      obtain ⟨x, r, hs⟩ := hR.cons
      simp only [Parse.parseArrayType] at h
      rw [Parse.bind_eq (Parse.peek_eq hs), Parse.bind_eq (Parse.peekAt_rest _ _)] at h
      by_cases hro : (x.isIdent "readonly" && (s.rest[1]?.getD s.eof).isPunct "[" &&
          !(s.rest[1]?.getD s.eof).newlineBefore) = true
      · -- `readonly`, then a tuple.
        rw [if_pos hro] at h
        have hx : x.kind = .ident "readonly" := by simp [Token.isIdent] at hro; exact hro.1.1
        have hne : x.kind ≠ .eof := by rw [hx]; simp
        rw [Parse.bind_eq (Parse.discard_eq (advance_past hR hs hne)), Parse.bind_ok] at h
        obtain ⟨inner, s₁, hi, h⟩ := h
        obtain ⟨hiw, hR₂, hK₂⟩ := ihA _ _ _ (hR.past hs (hR.more hs hne)) hT hi
        have hw : Word.ok T [x.kind] = true := hT ▸ hR.tok (by simp [hs]) hne
        cases inner with
        | tuple sp ro elems =>
          cases ro
          · simp only at h
            rw [Parse.bind_eq (Parse.spanFrom_eq _ _)] at h
            simp only [Parse.pure_ok] at h
            obtain ⟨rfl, rfl⟩ := h
            refine ⟨both (by simpa [TypeExpr.arrayWF] using both_left hiw) ?_, hR₂, (Kept.past _ _ _).trans hK₂⟩
            have := WordsOK.cons (T := T) (w := identWord "readonly") (by simpa [identWord, hx] using hw)
              (both_right hiw)
            simpa [TypeExpr.words] using this
          · simp only at h; exact absurd h (Parse.failAt_ne_ok _ _ _ _ _)
        | _ => simp only at h; exact absurd h (Parse.failAt_ne_ok _ _ _ _ _)
      rw [if_neg hro, Parse.pure_bind, Parse.bind_eq (Parse.budget_eq _), Parse.bind_ok] at h
      obtain ⟨p, s₁, hp, h⟩ := h
      obtain ⟨hpw, hR₁, hK₁⟩ := ihP _ _ _ hR hT hp
      obtain ⟨h1, -, h2, h3⟩ := (iterate_inv (I := fun a st => (a.arrayWF && a.words.all (Word.ok T)) = true ∧
          a.isReadonlyTuple = false ∧ Ready st ∧ Kept s st)
        (fun a st a' b st' hI hst => by
          obtain ⟨h1, h1w, h2, h3⟩ := arrayStep_inv (T := T) hI.2.2.1 hst
          obtain ⟨h1a, h1r⟩ := h1 (both_left hI.1) hI.2.1
          exact ⟨both h1a (h1w (both_right hI.1)), h1r, h2, hI.2.2.2.trans h3⟩) _ p s₁ t s'
        ⟨both (primaryWF_arrayWF p (both_left hpw)) (both_right hpw), primaryWF_notReadonly p (both_left hpw),
          hR₁, hK₁⟩ h).1
      exact ⟨h1, h2, h3⟩
    · intro s t s' hR hT h
      obtain ⟨x, r, hs⟩ := hR.cons
      simp only [Parse.parsePrimaryType] at h
      rw [Parse.bind_ok] at h
      obtain ⟨t0, s₁, ha, h⟩ := h
      obtain ⟨rfl, hpast⟩ := advance_inv hR hs ha
      -- The word of the first token lexes back.
      have htok : t0.kind ≠ .eof → Word.ok T [t0.kind] = true := fun hne => hT ▸ hR.tok (by simp [hs]) hne
      generalize hk : t0.kind = k at h hpast htok
      cases k with
      | ident name =>
        obtain ⟨rfl, hR₁⟩ := hpast (by simp)
        have hw : Word.ok T (identWord name) = true := htok (by simp)
        simp only at h
        obtain ⟨n, r', hr⟩ := hR₁.cons
        rw [Parse.bind_eq (Parse.peek_eq hr)] at h
        by_cases hdot : n.isPunct "." = true
        · simp [hdot] at h
        simp only [hdot, Bool.false_eq_true, ↓reduceIte, Parse.pure_bind] at h
        by_cases hkw : Parse.keywordTypes.contains name = true
        · simp only [hkw, ↓reduceIte, Parse.pure_ok] at h
          obtain ⟨rfl, rfl⟩ := h
          have hv : (name == "void") = false := by
            cases hn : name == "void"
            · rfl
            · rw [beq_iff_eq] at hn; subst hn; simp [Parse.keywordTypes] at hkw
          exact ⟨both (by simp only [TypeExpr.primaryWF, hkw, Bool.or_true])
            (by simpa [TypeExpr.words, hv] using WordsOK.word hw), hR₁, Kept.past _ _ _⟩
        simp only [hkw, Bool.false_eq_true, ↓reduceIte, Parse.pure_bind] at h
        by_cases hop : Parse.typeOperatorWords.contains name = true
        · rw [if_pos hop] at h; exact absurd h (failAt_bind_ne_ok _ _ _ _ _ _)
        simp only [hop, Bool.false_eq_true, ↓reduceIte, Parse.pure_bind] at h
        by_cases hrf : Parse.refusedNames.contains name = true
        · rw [if_pos hrf] at h; exact absurd h (failAt_bind_ne_ok _ _ _ _ _ _)
        simp only [hrf, Bool.false_eq_true, ↓reduceIte, Parse.pure_bind] at h
        have hname : typeName name = true := by
          simp only [typeName, Bool.and_eq_true, Bool.not_eq_true']
          exact ⟨⟨by simpa using hkw, by simpa using hop⟩, by simpa using hrf⟩
        by_cases hlt : (!n.isPunct "<" || n.newlineBefore) = true
        · simp only [hlt, ↓reduceIte, Parse.pure_ok] at h
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨both (by simp [TypeExpr.primaryWF, TypeExpr.allWF, hname])
            (by simpa [TypeExpr.words] using WordsOK.word hw), hR₁, Kept.past _ _ _⟩
        rw [if_neg hlt, Parse.pure_bind] at h
        have hn : n.kind = .punct "<" := by simp [Token.isPunct] at hlt; exact hlt.1
        have hne : n.kind ≠ .eof := by rw [hn]; simp
        rw [Parse.bind_eq (Parse.discard_eq (advance_past hR₁ hr hne)), Parse.bind_eq (Parse.budget_eq _),
          Parse.bind_ok] at h
        obtain ⟨args, s₂, hargs, h⟩ := h
        have hR₂ := hR₁.past hr (hR₁.more hr hne)
        obtain ⟨hall, hR₃, hK₃⟩ := (iterate_inv
          (I := fun a st => (∀ m ∈ a.toList, (m.wf && m.words.all (Word.ok T)) = true) ∧ Ready st ∧
            Kept (past (past s t0 r) n r') st)
          (fun a st a' b st' hI hst => by
            obtain ⟨h1, h2, h3⟩ := typeArgStep_inv ihT hI.2.1 (hI.2.2.target_eq.trans hT) hI.1 hst
            exact ⟨h1, h2, hI.2.2.trans h3⟩) _ #[] _ args s₂ ⟨by simp, hR₂, Kept.refl _⟩ hargs).1
        rw [Parse.bind_ok] at h
        obtain ⟨c, s₄, hc, h⟩ := h
        obtain ⟨_, r₄, _, rfl, hR₄⟩ := expectPunct_inv hR₃ hc
        rw [Parse.bind_eq (Parse.spanFrom_eq _ _)] at h
        simp only [Parse.pure_ok] at h
        obtain ⟨rfl, rfl⟩ := h
        have hargsw : ∀ m ∈ args.toList, WordsOK T m.words := fun m hm => both_right (hall m hm)
        refine ⟨both (by simp [TypeExpr.primaryWF, hname, (allWF_iff _).mpr fun m hm => both_left (hall m hm)]) ?_,
          hR₄, (Kept.past _ _ _).trans ((Kept.past _ _ _).trans (hK₃.trans (Kept.past _ _ _)))⟩
        cases hal : args.toList with
        | nil => simpa [TypeExpr.words, hal] using WordsOK.word hw
        | cons a as =>
          rw [hal] at hargsw
          simp only [TypeExpr.words]
          exact WordsOK.cons hw (WordsOK.cons (ok_punct (by decide))
            ((WordsOK.separated (sep := ",") (by decide) _ (WordsOK.wordsOf _ hargsw)).append (WordsOK.word (ok_punct (by decide)))))
      | keyword w =>
        obtain ⟨rfl, hR₁⟩ := hpast (by simp)
        by_cases h1 : w = "void"
        · subst h1; simp only [Parse.pure_ok] at h; obtain ⟨rfl, rfl⟩ := h
          exact ⟨both (by simp [TypeExpr.primaryWF]) (WordsOK.word (ok_keyword (by decide))), hR₁, Kept.past _ _ _⟩
        by_cases h2 : w = "null"
        · subst h2; simp only [Parse.pure_ok] at h; obtain ⟨rfl, rfl⟩ := h
          exact ⟨both (by simp [TypeExpr.primaryWF]) (WordsOK.word (ok_keyword (by decide))), hR₁, Kept.past _ _ _⟩
        by_cases h3 : w = "true"
        · subst h3; simp only [Parse.pure_ok] at h; obtain ⟨rfl, rfl⟩ := h
          exact ⟨both (by simp [TypeExpr.primaryWF]) (by
            simpa [TypeExpr.words, LitType.words] using WordsOK.word (T := T) (ok_keyword (w := "true") (by decide))),
            hR₁, Kept.past _ _ _⟩
        by_cases h4 : w = "false"
        · subst h4; simp only [Parse.pure_ok] at h; obtain ⟨rfl, rfl⟩ := h
          exact ⟨both (by simp [TypeExpr.primaryWF]) (by
            simpa [TypeExpr.words, LitType.words] using WordsOK.word (T := T) (ok_keyword (w := "false") (by decide))),
            hR₁, Kept.past _ _ _⟩
        simp [h1, h2, h3, h4] at h
      | string v | number v | bigint v =>
        obtain ⟨rfl, hR₁⟩ := hpast (by simp)
        simp only [Parse.pure_ok] at h; obtain ⟨rfl, rfl⟩ := h
        exact ⟨both (by simp [TypeExpr.primaryWF]) (by
          simpa [TypeExpr.words, LitType.words] using WordsOK.word (htok (by simp))), hR₁, Kept.past _ _ _⟩
      | punct p =>
        obtain ⟨rfl, hR₁⟩ := hpast (by simp)
        by_cases hp : p = "("
        · subst hp
          simp only at h
          rw [Parse.bind_ok] at h
          obtain ⟨inner, s₂, hi, h⟩ := h
          obtain ⟨hiw, hR₂, hK₂⟩ := ihT _ _ _ hR₁ hT hi
          rw [Parse.bind_ok] at h
          obtain ⟨c, s₃, hc, h⟩ := h
          obtain ⟨_, r₃, _, rfl, hR₃⟩ := expectPunct_inv hR₂ hc
          rw [Parse.bind_eq (Parse.spanFrom_eq _ _)] at h
          simp only [Parse.pure_ok] at h
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨both (by simpa [TypeExpr.primaryWF] using both_left hiw) (by
            simpa [TypeExpr.words] using WordsOK.cons (ok_punct (by decide))
              ((both_right hiw).append (WordsOK.word (ok_punct (by decide))))), hR₃,
            (Kept.past _ _ _).trans (hK₂.trans (Kept.past _ _ _))⟩
        by_cases hb : p = "["
        · -- A tuple: its elements, and `]`.
          subst hb
          simp only at h
          rw [Parse.bind_eq (Parse.budget_eq _), Parse.bind_ok] at h
          obtain ⟨elems, s₂, helems, h⟩ := h
          obtain ⟨⟨hall, hR₃, hK₃⟩, a₁, s₃', -, hlast⟩ := iterate_inv
            (I := fun a st => (∀ m ∈ a.toList, (m.wf && m.words.all (Word.ok T)) = true) ∧ Ready st ∧
              Kept (past s t0 r) st)
            (fun a st a' b st' hI hst => by
              obtain ⟨h1, h2, h3⟩ := typeArgStep_inv ihT hI.2.1 (hI.2.2.target_eq.trans hT) hI.1 hst
              exact ⟨h1, h2, hI.2.2.trans h3⟩) _ #[] _ elems s₂ ⟨by simp, hR₁, Kept.refl _⟩ helems
          have hne' : elems ≠ #[] := by
            obtain ⟨m, hm⟩ := typeArgStep_push hlast
            rw [hm]; simp
          rw [Parse.bind_ok] at h
          obtain ⟨c, s₄, hc, h⟩ := h
          obtain ⟨_, r₄, _, rfl, hR₄⟩ := expectPunct_inv hR₃ hc
          rw [Parse.bind_eq (Parse.spanFrom_eq _ _)] at h
          simp only [Parse.pure_ok] at h
          obtain ⟨rfl, rfl⟩ := h
          have hw : ∀ m ∈ elems.toList, WordsOK T m.words := fun m hm => both_right (hall m hm)
          refine ⟨both ?_ ?_, hR₄, (Kept.past _ _ _).trans (hK₃.trans (Kept.past _ _ _))⟩
          · simp [TypeExpr.primaryWF, hne', (allWF_iff _).mpr fun m hm => both_left (hall m hm)]
          · simp only [TypeExpr.words, Bool.false_eq_true, ↓reduceIte, List.nil_append]
            exact WordsOK.cons (ok_punct (by decide))
              ((WordsOK.separated (sep := ",") (by decide) _ (WordsOK.wordsOf _ hw)).append
                (WordsOK.word (ok_punct (by decide))))
        · by_cases ho : p = "{"
          · subst ho
            simp only [Parse.parseObjectType] at h
            rw [Parse.bind_eq (Parse.budget_eq _), Parse.bind_ok] at h
            obtain ⟨fields, s₂, hfields, h⟩ := h
            let s₀ := past s t0 r
            have hT₀ : s₀.target = T := by simp [s₀, hT]
            obtain ⟨⟨hR₂, hK₂, hall⟩, a₁, s₁, hI₁, hlast⟩ := iterate_inv
              (I := fun a st => Ready st ∧ Kept s₀ st ∧
                ∀ field ∈ a.toList, ∀ sp readonly name optional type,
                  field = .field sp readonly name optional type →
                    type.wf = true ∧ Word.ok T (propertyName name) = true ∧ WordsOK T type.words)
              (fun _ st _ _ st' hI hstep => blockStep_wf objectField_gives hT₀ hI hstep)
              _ #[] _ fields s₂
              ⟨hR₁, Kept.refl _, by simp⟩ hfields
            rw [Parse.bind_ok] at h
            obtain ⟨close, s₃, hclose, h⟩ := h
            obtain ⟨_, r₃, _, rfl, hR₃⟩ := expectPunct_inv hR₂ hclose
            rw [Parse.bind_eq (Parse.spanFrom_eq _ _)] at h
            simp only [Parse.pure_ok] at h
            obtain ⟨rfl, rfl⟩ := h
            have hK : Kept s (past s₂ close r₃) :=
              (Kept.past _ _ _).trans (hK₂.trans (Kept.past _ _ _))
            have hfieldsWF : TypeExpr.objectFieldsWF fields.toList = true :=
              TypeExpr.objectFieldsWF_of fields.toList (by
                intro field hf sp readonly name optional type heq
                exact (hall field hf sp readonly name optional type heq).1)
            have hnames : ∀ field ∈ fields.toList, ∀ sp readonly name optional type,
                field = .field sp readonly name optional type →
                  Word.ok T (propertyName name) = true := by
              intro field hf sp readonly name optional type heq
              exact (hall field hf sp readonly name optional type heq).2.1
            have htypes : ∀ field ∈ fields.toList, ∀ sp readonly name optional type,
                field = .field sp readonly name optional type → WordsOK T type.words := by
              intro field hf sp readonly name optional type heq
              exact (hall field hf sp readonly name optional type heq).2.2
            exact ⟨both (by simpa [TypeExpr.primaryWF] using hfieldsWF)
                (TypeExpr.object_wordsOK _ _ hnames htypes),
              hR₃, hK⟩
          · simp [hp, hb, ho] at h
      | regexp source target | eof => simp at h

/-! ### The skeleton of a type -/

/-- `s'` is `s` after tokens whose skeleton is `k`. -/
def PastSkel (s s' : ParseState) (k : List TokenKind) : Prop :=
  ∃ src, s.rest = src ++ s'.rest ∧ ScanEq (skel (src.map (·.kind))) k

theorem PastSkel.refl (s : ParseState) : PastSkel s s [] := ⟨[], rfl, rfl⟩

theorem PastSkel.trans {s₁ s₂ s₃ : ParseState} {a b : List TokenKind} (h₁ : PastSkel s₁ s₂ a)
    (h₂ : PastSkel s₂ s₃ b) : PastSkel s₁ s₃ (a ++ b) := by
  obtain ⟨x, hx, hxa⟩ := h₁
  obtain ⟨y, hy, hyb⟩ := h₂
  refine ⟨x ++ y, by rw [hx, hy, List.append_assoc], ?_⟩
  simpa only [List.map_append, skel_append] using hxa.append hyb

theorem PastSkel.tok {s : ParseState} {x : Token} {r : List Token} (hs : s.rest = x :: r) :
    PastSkel s (past s x r) (skel [x.kind]) := ⟨[x], by simp [hs], rfl⟩

theorem PastSkel.of_eq {s s' : ParseState} {a b : List TokenKind} (h : PastSkel s s' a) (e : a = b) :
    PastSkel s s' b := e ▸ h

/-! ### What the close scan sees of a type -/

/-- Printing preserves both the strict scan and the bounded source scan.
The bounded summary uses each state's own marker list, because a reader
can record probes while it consumes tokens. -/
structure PastObs (s s' : ParseState) (print : List TokenKind) : Prop where
  strict : ObsLE (s.rest.map Token.seen) (sameLine print ++ s'.rest.map Token.seen)
  pending : PendingPast s s' print

theorem PastObs.refl (s : ParseState) : PastObs s s [] :=
  ⟨ObsLE.refl _, PendingPast.refl s⟩

theorem PastObs.trans {s₁ s₂ s₃ : ParseState} {a b : List TokenKind} (h₁ : PastObs s₁ s₂ a)
    (h₂ : PastObs s₂ s₃ b) : PastObs s₁ s₃ (a ++ b) :=
  ⟨ObsLE.trans h₁.strict (ObsLE.trans ((ObsLE.refl (sameLine a)).append h₂.strict)
    (.of_eq (by simp [List.append_assoc]))), h₁.pending.trans h₂.pending⟩

theorem PastObs.of_rest {s s' : ParseState} {src : List Token} (h : s.rest = src ++ s'.rest)
    (hp : ∀ p ∈ s.blockArrowProbes, p ∈ s'.blockArrowProbes)
    (ha : ∀ t ∈ src, t.kind ≠ .punct "=>") :
    PastObs s s' (src.map (·.kind)) := by
  have e := (obsLE_sameLine src).append (ObsLE.refl (s'.rest.map Token.seen))
  exact ⟨by simpa [h] using e, PendingPast.of_rest_noArrow h hp ha⟩

theorem PastObs.tok {s : ParseState} {x : Token} {r : List Token} (hs : s.rest = x :: r)
    (ha : x.kind ≠ .punct "=>" := by
      simp_all (config := { decide := true }) only [ne_eq, reduceCtorEq, TokenKind.punct.injEq,
        TokenKind.ident.injEq, TokenKind.keyword.injEq]) :
    PastObs s (past s x r) [x.kind] := by
  refine ⟨?_, PendingPast.tok hs ha⟩
  have h := (obsLE_sameLine [x]).append (ObsLE.refl (r.map Token.seen))
  simpa only [hs, List.map_cons, List.map_nil, List.singleton_append] using h

theorem PastObs.of_eq {s s' : ParseState} {a b : List TokenKind} (h : PastObs s s' a) (e : a = b) :
    PastObs s s' b := ⟨e ▸ h.strict, h.pending.of_eq e⟩

theorem PastObs.expressionArrow {s : ParseState} {x : Token} {r : List Token}
    (hs : s.rest = x :: r) (hx : x.kind = .punct "=>")
    (hh : Parse.blockArrowProbeHead (r.map (·.kind)).head? = false) :
    PastObs s (past s x r) [.punct "=>"] := by
  refine ⟨?_, ⟨[x], by simpa [past] using hs, ?_⟩⟩
  · have h := (obsLE_sameLine [x]).append (ObsLE.refl (r.map Token.seen))
    simpa [hs, hx] using h
  · simpa only [List.map_cons, List.map_nil, Token.seen, hx,
      show (TokenKind.punct "=>" != .punct "(") = true from rfl, Bool.and_true,
      sameLine_cons, sameLine_nil] using
      PendingStep.expressionArrow (initial := s.blockArrowProbes)
        (rest := r.map Token.seen) (fun _ hp => hp) x.newlineBefore (by simpa using hh)

/-- A leading `|` of a union, which the printer drops. -/
theorem PastObs.dropBar {s s' : ParseState} {x : Token} {r : List Token} {k : List TokenKind}
    (hs : s.rest = x :: r) (hx : x.kind = .punct "|") (hr : r ≠ []) (h : PastObs (past s x r) s' k) :
    PastObs s s' k := by
  obtain ⟨y, r', rfl⟩ := List.exists_cons_of_ne_nil hr
  have e : x.seen = (.punct "|", x.newlineBefore) := by simp [Token.seen, hx]
  have hd := (ObsLE.dropBar x.newlineBefore y.seen).append (ObsLE.refl (r'.map Token.seen))
  simp only [List.cons_append, List.nil_append] at hd
  refine ⟨?_, ?_⟩
  · simpa only [hs, List.map_cons, e] using hd.trans (by
      simpa only [past, List.map_cons] using h.strict)
  · have hp : PendingPast s (past s x (y :: r')) [] := by
      refine ⟨[x], by simpa [past] using hs, ?_⟩
      intro before depth ht
      simp only [List.map_cons, List.map_nil, List.singleton_append, e, sameLine_nil,
        List.append_nil] at ht ⊢
      simp only [List.length_cons, List.length_map] at ht ⊢
      have hbase : ∀ d,
          scopedCloseObs s.blockArrowProbes (r'.length + 1 + 1) d
            ((.punct "|", x.newlineBefore) :: y.seen :: r'.map Token.seen) = false →
          scopedCloseObs s.blockArrowProbes (r'.length + 1) d
            (y.seen :: r'.map Token.seen) = false := by
        intro d ht'
        change scopedCloseObs s.blockArrowProbes (r'.length + 1 + 1) d
          (y.seen :: r'.map Token.seen) = false at ht'
        rw [scopedCloseObs_source _ _ _ (by simp)] at ht'
        rw [scopedCloseObs_source _ _ _ (by simp)]
        exact ht'
      exact scopedCloseObs_drop (x := (.punct "|", x.newlineBefore))
        (y := y.seen) (rest := r'.map Token.seen)
        (a := r'.length + 1 + 1) (b := r'.length + 1)
        (by simp) (by simp) hbase
        (fun _ => by simp [followObs, Parse.typeArgumentFollowBinary])
        (by simp [Parse.typeArgumentFollowStartsExpression]) (by simp [Parse.blockArrowProbeHead])
        before depth (by simpa only [List.append_assoc, List.singleton_append] using ht)
    simpa using hp.trans h.pending

/-- A token that ends an object type's field list or starts a field on a new line. -/
def FieldEnd (w : Token) : Prop :=
  w.kind = .punct "}" ∨ (w.newlineBefore = true ∧ ∃ n, w.kind = .ident n ∨ w.kind = .keyword n)

/-- A field's `;` that the source omits before `w`. -/
theorem PastObs.semi {s s' : ParseState} {P : List TokenKind} {w : Token} {r : List Token}
    (h : PastObs s s' P) (hs : s'.rest = w :: r) (hw : FieldEnd w) :
    PastObs s s' (P ++ [.punct ";"]) := by
  have hx : ∀ r', followObs (w.seen :: r') = true := by
    intro r'
    rcases hw with hk | ⟨hn, n, hk | hk⟩ <;>
      simp [Token.seen, followObs, Parse.typeArgumentFollowBinary,
        Parse.typeArgumentFollowStartsExpression, *]
  have himp : Parse.typeArgumentFollowStartsExpression (.keyword "import") (some w.seen.1) = false := by
    rcases hw with hk | ⟨hn, n, hk | hk⟩ <;>
      simp [Token.seen, hk, Parse.typeArgumentFollowStartsExpression]
  have e := (ObsLE.refl (sameLine P)).append
    ((ObsLE.insertSemiBefore hx himp).append (ObsLE.refl (r.map Token.seen)))
  refine ⟨?_, ?_⟩
  · have hstrict := h.strict
    rw [hs, List.map_cons] at hstrict
    simpa only [sameLine_append, sameLine_cons, sameLine_nil, hs, List.map_cons,
      List.append_assoc, List.cons_append, List.nil_append] using hstrict.trans e
  · obtain ⟨src, hr, hp⟩ := h.pending
    refine ⟨src, hr, ?_⟩
    intro before depth ht
    have hout := hp before depth ht
    have hins := scopedCloseObs_insertSemiBefore
      (pending := s'.blockArrowProbes) (boundary := (s'.rest.map Token.seen).length)
      (x := w.seen) (rest := r.map Token.seen) (by simp [hs]) hx himp
      (before ++ sameLine P) depth (by simpa [hs, List.append_assoc] using hout)
    simpa [sameLine_append, sameLine_cons, sameLine_nil, hs, List.append_assoc] using hins

/-- A trailing `,` of a list, which the printer drops before the close. -/
theorem PastObs.dropComma {s s' : ParseState} {P : List TokenKind} {w : Token} {r : List Token}
    (h : PastObs s s' (P ++ [.punct ","])) (hs : s'.rest = w :: r) : PastObs s s' P := by
  have hd : ObsLE [(.punct ",", false), w.seen] [w.seen] :=
    ObsLE.drop (fun _ => by simp [followObs, Parse.typeArgumentFollowBinary,
      Parse.typeArgumentFollowStartsExpression]) (by simp [Parse.typeArgumentFollowStartsExpression])
      (fun _ _ => by simp [closeObs]) _ (by simp [Parse.blockArrowProbeHead])
  have e := (ObsLE.refl (sameLine P)).append (hd.append (ObsLE.refl (r.map Token.seen)))
  refine ⟨?_, ?_⟩
  · have hstrict := h.strict
    rw [hs, List.map_cons] at hstrict
    simpa only [hs, List.map_cons] using hstrict.trans (by simpa [sameLine, hs] using e)
  · obtain ⟨src, hr, hp⟩ := h.pending
    refine ⟨src, hr, ?_⟩
    intro before depth ht
    have hout := hp before depth ht
    have hdrop := scopedCloseObs_drop
      (pending := s'.blockArrowProbes) (a := (w :: r).length) (b := (w :: r).length)
      (x := (.punct ",", false)) (y := w.seen) (rest := r.map Token.seen)
      (by simp) (by simp)
      (by intro d h; simpa only [scopedCloseObs] using h)
      (fun _ => by simp [followObs, Parse.typeArgumentFollowBinary,
        Parse.typeArgumentFollowStartsExpression])
      (by simp [Parse.typeArgumentFollowStartsExpression])
      (by simp [Parse.blockArrowProbeHead]) (before ++ sameLine P) depth
      (by simpa [hs, sameLine_append, sameLine_cons, sameLine_nil, List.append_assoc] using hout)
    simpa [hs, List.append_assoc] using hdrop

/-- A name the lexer gave prints as the token it was read from. -/
theorem propertyName_of_ok {T : Edition} {k : TokenKind} {n : String}
    (hk : k = .ident n ∨ k = .keyword n) (h : TokenKind.ok T k = true) : propertyName n = [k] := by
  rcases hk with rfl | rfl
  · simp only [TokenKind.ok, Bool.and_eq_true, Bool.not_eq_true'] at h
    have h2 : n ∉ Lex.reservedWords := by simpa using h.2
    simp [propertyName, h2, identWord]
  · simp only [TokenKind.ok] at h
    have h2 : n ∈ Lex.reservedWords := by simpa using h
    simp [propertyName, h2, keywordWord]

theorem joined_snoc (sep : String) : ∀ (xs : List (List TokenKind)) (y : List TokenKind), xs ≠ [] →
    joined sep (xs ++ [y]) = joined sep xs ++ .punct sep :: y
  | [x], y, _ => by simp [joined]
  | x :: x' :: xs, y, _ => by
    have := joined_snoc sep (x' :: xs) y (by simp)
    simp only [List.cons_append, joined] at this ⊢
    rw [this]; simp

/-- The printed arguments read so far, with a `,` when another follows. -/
def argsPrint (ts : List TypeExpr) (more : Bool) : List TokenKind :=
  if ts = [] then [] else joined "," (ts.map TypeExpr.tokens) ++ if more then [.punct ","] else []

theorem argsPrint_snoc (ts : List TypeExpr) (m : TypeExpr) (b : Bool) :
    argsPrint ts true ++ (m.tokens ++ if b then [.punct ","] else []) = argsPrint (ts ++ [m]) b := by
  by_cases h : ts = []
  · subst h; simp [argsPrint, joined]
  · have h' : ts.map TypeExpr.tokens ≠ [] := by simpa using h
    simp [argsPrint, h, List.map_append, joined_snoc _ _ _ h']

theorem argsPrint_false (ts : List TypeExpr) : argsPrint ts false = joined "," (ts.map TypeExpr.tokens) := by
  unfold argsPrint; split <;> simp_all [joined]

/-- The members of a union after the first, each printed after a `|`. -/
def barsOf (ts : List TypeExpr) : List TokenKind := (ts.map fun i => .punct "|" :: i.tokens).flatten

/-- `iterate`, when its invariant also sees whether the loop goes on. -/
theorem iterate_again {σ : Type} {step : σ → ParseM (σ × Bool)} {I : σ → Bool → ParseState → Prop}
    (hstep : ∀ a s a' b s', I a true s → step a s = .ok (a', b) s' → I a' b s') :
    ∀ (n : Nat) (a : σ) (s : ParseState) (r : σ) (s' : ParseState), I a true s →
      Parse.iterate n a step s = .ok r s' → I r false s'
  | 0, a, s, r, s', _, h => by
    simp only [Parse.iterate] at h; exact absurd h (outOfFuel_ne_ok _ _ _)
  | n + 1, a, s, r, s', hI, h => by
    rw [Parse.iterate_succ, Parse.bind_ok] at h
    obtain ⟨⟨a', b⟩, s₁, h₁, h⟩ := h
    have hI' := hstep a s a' b s₁ hI h₁
    cases b with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Parse.pure_ok] at h
      obtain ⟨rfl, rfl⟩ := h
      exact hI'
    | true => exact iterate_again hstep n a' s₁ r s' hI' (by simpa using h)

/-- The skeletons of `ts`, one after another. -/
def skelsOf (ts : List TypeExpr) : List TokenKind := (ts.map fun t => skel t.tokens).flatten

theorem skel_nonSkel {k : TokenKind} (hk : skelKind k = false) (ks : List TokenKind) : skel (k :: ks) = skel ks := by
  simp [skel, hk]

theorem skel_joined {sep : String} (hsep : skelKind (.punct sep) = false) :
    ∀ xs : List (List TokenKind), skel (joined sep xs) = (xs.map skel).flatten
  | [] => rfl
  | [x] => by simp [joined]
  | x :: y :: xs => by
    simp only [joined, skel_append, skel_nonSkel hsep, List.map_cons, List.flatten_cons]
    rw [skel_joined hsep (y :: xs)]
    simp

theorem skel_bars : ∀ ts : List TypeExpr,
    skel (ts.map fun i => .punct "|" :: i.tokens).flatten = skelsOf ts
  | [] => rfl
  | t :: ts => by
    simp only [List.map_cons, List.flatten_cons, skel_append, skel_nonSkel (k := .punct "|") rfl, skel_bars ts,
      skelsOf]

theorem skel_union (sp : Span) : ∀ ms : List TypeExpr, skel (TypeExpr.union sp ms).tokens = skelsOf ms
  | [] => rfl
  | [m] => by rw [tokens_union_one, skel_nonSkel rfl]; simp [skelsOf]
  | m₁ :: m₂ :: ms => by
    rw [tokens_union, skel_append, skel_bars]; simp [skelsOf]

theorem skel_ref (sp : Span) (n : String) (args : List TypeExpr) (h : args ≠ []) :
    skel (TypeExpr.ref sp n args).tokens = skelsOf args ++ [.punct ">"] := by
  rw [tokens_ref sp n args h, skel_append, skel_nonSkel (k := .ident n) rfl,
    skel_nonSkel (k := .punct "<") rfl, skel_joined (sep := ",") rfl]
  simp only [skelsOf, List.map_map, Function.comp_def]
  rfl

theorem skel_tuple (sp : Span) (es : List TypeExpr) :
    skel (TypeExpr.tuple sp false es).tokens = .punct "[" :: skelsOf es ++ [.punct "]"] := by
  have hj : skel (joined "," (es.map TypeExpr.tokens)) = skelsOf es := by
    rw [skel_joined (sep := ",") rfl]; simp [skelsOf, List.map_map, Function.comp_def]
  rw [tokens_tuple]
  simp only [skel] at hj ⊢
  simp [List.filter_append, skelKind, hj]

theorem skelsOf_push (a : Array TypeExpr) (m : TypeExpr) :
    skelsOf (a.push m).toList = skelsOf a.toList ++ skel m.tokens := by
  simp [skelsOf]

/-- What `p` gives when it reads a type: a state that is still ready, past the
skeleton of the type's printed tokens, and past source tokens on which the
close scan passes no more often than on the printed type. -/
def SkelT (p : ParseM TypeExpr) : Prop :=
  ∀ s t s', Ready s → p s = .ok t s' → Ready s' ∧ PastSkel s s' (skel t.tokens) ∧ PastObs s s' t.tokens

theorem seq_advance_summary {β : Type} {floor : Nat} {c : Prop} [Decidable c]
    {K : PUnit → ParseM β} {s s' : ParseState} {value : β} {x : Token} {rest : List Token}
    (hR : Ready s) (hs : s.rest = x :: rest)
    (hc : c → x.kind ≠ .eof ∧ ScanSummary floor false [x.kind])
    (h : (if c then discard Parse.advance >>= K else pure PUnit.unit >>= K) s = .ok value s') :
    ∃ s₁ fragment, Ready s₁ ∧ s.rest = fragment ++ s₁.rest ∧
      ScanSummary floor false (fragment.map (·.kind)) ∧ K () s₁ = .ok value s' ∧
      fragment.map (·.kind) = (if c then [x.kind] else []) ∧ Kept s s₁ := by
  by_cases hcond : c
  · obtain ⟨hne, hscan⟩ := hc hcond
    rw [if_pos hcond, Parse.bind_eq (Parse.discard_eq (advance_past hR hs hne))] at h
    exact ⟨past s x rest, [x], hR.past hs (hR.more hs hne), by simpa using hs, hscan, h,
      by simp [hcond], Kept.past _ _ _⟩
  · rw [if_neg hcond, Parse.pure_bind] at h
    exact ⟨s, [], hR, rfl, ScanSummary.nil floor, h, by simp [hcond], Kept.refl _⟩

theorem head_of_ite {c : Prop} [Decidable c] {a k : TokenKind} {l : List TokenKind}
    (h : a :: l = if c then [k] else []) : a = k := by
  split at h <;> simp_all

theorem ite_kind {c : Prop} [Decidable c] {k k' : TokenKind} (h : c → k = k') :
    (if c then [k] else []) = (if c then [k'] else []) := by
  split <;> simp_all

/-- A `,` after a field, which the printer writes as `;`. -/
theorem PastObs.comma {s : ParseState} {w : Token} {r : List Token} (hs : s.rest = w :: r)
    (hw : w.kind = .punct ",") : PastObs s (past s w r) [.punct ";"] := by
  have e := (ObsLE.comma w.newlineBefore).append (ObsLE.refl (r.map Token.seen))
  have hb : (TokenKind.punct "," != TokenKind.punct "(") = true := by decide
  refine ⟨by simpa [hs, Token.seen, hw, hb] using e, ?_⟩
  refine ⟨[w], by simpa [past] using hs, ?_⟩
  intro before depth ht
  have hsource : w.seen = (.punct ",", w.newlineBefore) := by simp [Token.seen, hw]
  simp only [List.map_cons, List.map_nil, List.singleton_append, hsource,
    sameLine_cons, sameLine_nil, List.append_assoc] at ht ⊢
  apply scopedCloseObs_context (src := (.punct ",", w.newlineBefore) :: r.map Token.seen)
    (print := (.punct ";", false) :: r.map Token.seen)
    (Nat.le_refl _) (by simp) ?_ ?_ (by simp [Parse.blockArrowProbeHead]) before depth ht
  · intro d h
    change scopedCloseObs s.blockArrowProbes _ d (r.map Token.seen) = false at h
    change (if d == 0 then false else scopedCloseObs s.blockArrowProbes _ d
      (r.map Token.seen)) = false
    split <;> simp_all
    rw [scopedCloseObs_source _ _ _ (by simp)] at h
    rw [scopedCloseObs_source _ _ _ (by simp)]
    exact h
  · intro bs h
    exact followObs_replace
      (fun _ => by simp [followObs, Parse.typeArgumentFollowBinary,
        Parse.typeArgumentFollowStartsExpression])
      (by simp [Parse.typeArgumentFollowStartsExpression])
      (.punct ";", false) (r.map Token.seen) bs (r.map Token.seen) h

/-- An object field has the same probe summary as its printed field at
positive depth, even when its source separator is a comma or is omitted.
It starts with a name, and the close scan passes on its printed tokens
wherever it passes on the source; when the source omits the separator,
that holds for the printed tokens without their `;`. -/
theorem fieldWith_summary {p : ParseM TypeExpr} (hp : SkelT p)
    {s s' : ParseState} {field : Field} (hR : Ready s)
    (h : Parse.parseFieldWith (fun _ => p) s = .ok field s') :
    Ready s' ∧ ∃ source hit, s.rest = source ++ s'.rest ∧
      ScanSummary 1 hit (source.map (·.kind)) ∧
      ScanSummary 1 hit (TypeField.field field.span field.readonly field.name field.optional field.type).tokens ∧
      (∃ x r, s.rest = x :: r ∧ ∃ n, x.kind = .ident n ∨ x.kind = .keyword n) ∧
      ∃ P, (TypeField.field field.span field.readonly field.name field.optional field.type).tokens =
          P ++ [.punct ";"] ∧
        (PastObs s s' (P ++ [.punct ";"]) ∨
          (PastObs s s' P ∧ ∃ w r, s'.rest = w :: r ∧ (w.isPunct "}" || w.newlineBefore) = true)) := by
  obtain ⟨x, rest, hs⟩ := hR.cons
  simp only [Parse.parseFieldWith] at h
  rw [Parse.bind_eq (Parse.peek_eq hs), Parse.bind_eq (Parse.peekAt_rest s 1)] at h
  obtain ⟨s₁, roTokens, hR₁, hroRest, hroScan, h, hroK, hroKept⟩ :=
    seq_advance_summary (floor := 0) hR hs (fun hc => by
      have hx : x.kind = .ident "readonly" := by
        simp only [Bool.and_eq_true] at hc
        simpa only [Token.isIdent, beq_iff_eq] using hc.1.1
      exact ⟨by rw [hx]; simp, by simpa only [hx] using ScanSummary.ident "readonly"⟩) h
  have hroK' := hroK.trans (ite_kind (k' := .ident "readonly") (fun hc => by
    simp only [Bool.and_eq_true] at hc
    simpa only [Token.isIdent, beq_iff_eq] using hc.1.1))
  rw [Parse.bind_ok] at h
  obtain ⟨name, s₂, hname, h⟩ := h
  obtain ⟨nm, r₂, hnk, hs₂, rfl, hR₂⟩ := readPropertyName_inv hR₁ hname
  have hfirst : ∃ x r, s.rest = x :: r ∧ ∃ n, x.kind = .ident n ∨ x.kind = .keyword n := by
    cases roTokens with
    | nil => exact ⟨nm, r₂, by rw [hroRest, hs₂]; rfl, name, hnk⟩
    | cons t ts =>
      exact ⟨t, ts ++ s₁.rest, by rw [hroRest]; rfl, "readonly", .inl (head_of_ite hroK')⟩
  have hnmOK : propertyName name = [nm.kind] := by
    rcases hR₁.2.2.2 nm (by rw [hs₂]; simp) with he | hok
    · rcases hnk with hk | hk <;> rw [hk] at he <;> cases he
    · exact propertyName_of_ok hnk hok
  have hnameScan : ScanSummary 0 false [nm.kind] := by
    rcases hnk with hident | hkeyword
    · simpa only [hident] using ScanSummary.ident name
    · simpa only [hkeyword] using ScanSummary.keyword name
  obtain ⟨y, r₃, hs₃⟩ := hR₂.cons
  rw [Parse.bind_eq (Parse.peek_eq hs₃)] at h
  obtain ⟨s₃, optTokens, hR₃, hoptRest, hoptScan, h, hoptK, hoptKept⟩ :=
    seq_advance_summary (floor := 0) hR₂ hs₃ (fun hc => by
      have hy : y.kind = .punct "?" := by simpa only [Token.isPunct, beq_iff_eq] using hc
      exact ⟨by rw [hy]; simp, by simpa only [hy] using ScanSummary.question⟩) h
  have hoptK' := hoptK.trans (ite_kind (k' := .punct "?") (fun hc => by
    simpa only [Token.isPunct, beq_iff_eq] using hc))
  obtain ⟨z, r₄, hs₄⟩ := hR₃.cons
  rw [Parse.bind_eq (Parse.peek_eq hs₄)] at h
  obtain ⟨_, h⟩ := fail_inv h
  obtain ⟨hcolon, h⟩ := pass_err (unexpected_refuses _ _) h
  have hz : z.kind = .punct ":" := by simpa only [Token.isPunct, beq_iff_eq] using hcolon
  have hzne : z.kind ≠ .eof := by rw [hz]; simp
  rw [Parse.bind_eq (Parse.discard_eq (advance_past hR₃ hs₄ hzne)),
    Parse.bind_eq (Parse.budget_eq _), Parse.bind_ok] at h
  obtain ⟨type, s₅, htype, h⟩ := h
  obtain ⟨hR₅, ⟨sourceType, htypeRest, htypeEq⟩, htypeObs⟩ :=
    hp _ _ _ (hR₃.past hs₄ (hR₃.more hs₄ hzne)) htype
  have hroObs := PastObs.of_rest hroRest hroKept.probes_mono (by
    intro t ht he
    have hm : .punct "=>" ∈ roTokens.map (·.kind) := by
      rw [← he]; exact List.mem_map.mpr ⟨t, ht, rfl⟩
    rw [hroK'] at hm
    split at hm <;> simp at hm)
  have hoptObs := PastObs.of_rest hoptRest hoptKept.probes_mono (by
    intro t ht he
    have hm : .punct "=>" ∈ optTokens.map (·.kind) := by
      rw [← he]; exact List.mem_map.mpr ⟨t, ht, rfl⟩
    rw [hoptK'] at hm
    split at hm <;> simp at hm)
  have hprefixObs := (((hroObs.trans (PastObs.tok hs₂ (by
    rcases hnk with hk | hk <;> rw [hk] <;> simp))).trans hoptObs).trans
      (PastObs.tok hs₄ (by rw [hz]; exact punct_ne (by decide)))).trans htypeObs
  rw [hroK', hoptK', hz, ← hnmOK] at hprefixObs
  obtain ⟨hit, hprintType⟩ := type.scanSafe
  have hsourceType := hprintType.of_scanEq htypeEq.of_skeletons
  have hprefixScan : ScanSummary 1 hit
      ((roTokens ++ [nm] ++ optTokens ++ [z] ++ sourceType).map (·.kind)) := by
    simpa only [List.map_append, List.map_cons, List.map_nil, hz, Bool.false_or] using
      ((((hroScan.append hnameScan).append hoptScan).append ScanSummary.colon).append hsourceType).weaken (by decide)
  have hprefixRest : s.rest =
      (roTokens ++ [nm] ++ optTokens ++ [z] ++ sourceType) ++ s₅.rest := by
    change r₂ = optTokens ++ s₃.rest at hoptRest
    change r₄ = sourceType ++ s₅.rest at htypeRest
    rw [hroRest, hs₂, hoptRest, hs₄, htypeRest]
    simp [List.append_assoc]
  obtain ⟨w, r₆, hs₆⟩ := hR₅.cons
  rw [Parse.bind_eq (Parse.peek_eq hs₆)] at h
  by_cases hsep : (w.isPunct ";" || w.isPunct ",") = true
  · have hwkind : w.kind = .punct ";" ∨ w.kind = .punct "," := by
      simpa only [Bool.or_eq_true, Token.isPunct, beq_iff_eq] using hsep
    have hwne : w.kind ≠ .eof := by rcases hwkind with hw | hw <;> rw [hw] <;> simp
    have hwscan : ScanSummary 1 false [w.kind] := by
      rcases hwkind with hw | hw
      · simpa only [hw] using ScanSummary.semicolon
      · simpa only [hw] using ScanSummary.comma.weaken (show 0 ≤ 1 by decide)
    have hwObs : PastObs s₅ (past s₅ w r₆) [.punct ";"] := by
      rcases hwkind with hw | hw
      · exact (PastObs.tok hs₆ (by rw [hw]; exact punct_ne (by decide))).of_eq (by rw [hw])
      · exact PastObs.comma hs₆ hw
    rw [if_pos hsep, Parse.bind_eq (Parse.discard_eq (advance_past hR₅ hs₆ hwne)),
      Parse.bind_eq (Parse.spanFrom_eq _ _)] at h
    simp only [Parse.pure_ok] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨hR₅.past hs₆ (hR₅.more hs₆ hwne),
      (roTokens ++ [nm] ++ optTokens ++ [z] ++ sourceType) ++ [w], hit, ?_, ?_, ?_, hfirst, _,
        by rw [TypeField.tokens_field], .inl (hprefixObs.trans hwObs)⟩
    · rw [hprefixRest, hs₆]
      simp
    · simpa only [List.map_append, List.map_cons, List.map_nil, Bool.or_false] using hprefixScan.append hwscan
    · exact hprintType.field _ _ _ _
  · rw [if_neg hsep] at h
    obtain ⟨hend, h⟩ := fail_err (unexpected_refuses _ _) h
    rw [Parse.bind_eq (Parse.spanFrom_eq _ _)] at h
    simp only [Parse.pure_ok] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨hR₅, _, hit, hprefixRest, hprefixScan, hprintType.field _ _ _ _, hfirst, _,
      by rw [TypeField.tokens_field], .inr ⟨hprefixObs, w, r₆, hs₆, by
        revert hend; cases w.isPunct "}" <;> cases w.newlineBefore <;> simp⟩⟩

theorem objectField_summary {p : ParseM TypeExpr} (hp : SkelT p)
    {s s' : ParseState} {field : TypeField} (hR : Ready s)
    (h : Parse.objectTypeField (fun _ => p) s = .ok field s') :
    Ready s' ∧ ∃ source hit, s.rest = source ++ s'.rest ∧
      ScanSummary 1 hit (source.map (·.kind)) ∧ ScanSummary 1 hit field.tokens ∧
      (∃ x r, s.rest = x :: r ∧ ∃ n, x.kind = .ident n ∨ x.kind = .keyword n) ∧
      ∃ P, field.tokens = P ++ [.punct ";"] ∧
        (PastObs s s' (P ++ [.punct ";"]) ∨
          (PastObs s s' P ∧ ∃ w r, s'.rest = w :: r ∧ (w.isPunct "}" || w.newlineBefore) = true)) := by
  obtain ⟨x, rest, hs⟩ := hR.cons
  simp only [Parse.objectTypeField] at h
  rw [Parse.bind_eq (Parse.peek_eq hs)] at h
  obtain ⟨_, h⟩ := fail_inv h
  obtain ⟨_, h⟩ := fail_inv h
  rw [Parse.bind_ok] at h
  obtain ⟨field, st, hfield, h⟩ := h
  obtain ⟨hR', source, hit, hrest, hsource, hprinted, hfirst, hobs⟩ := fieldWith_summary hp hR hfield
  simp only [Parse.pure_ok] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨hR', source, hit, hrest, hsource, hprinted, hfirst, hobs⟩

/-- The close scan passes on the printed fields wherever it passes on the
source, or would once the `;` that the source omits before the next token is
printed. -/
def FieldsObs (initial : ParseState) (printed : List TokenKind) (state : ParseState) : Prop :=
  PastObs initial state printed ∨ ∃ P, printed = P ++ [.punct ";"] ∧ PastObs initial state P ∧
    ∃ w r, state.rest = w :: r ∧ (w.isPunct "}" || w.newlineBefore) = true

theorem FieldsObs.close {initial state : ParseState} {printed : List TokenKind} {w : Token}
    {r : List Token} (h : FieldsObs initial printed state) (hs : state.rest = w :: r)
    (hw : (w.isPunct "}" || w.newlineBefore) = true → FieldEnd w) : PastObs initial state printed := by
  rcases h with h | ⟨P, rfl, hP, w', r', hs', hend⟩
  · exact h
  · rw [hs] at hs'
    injection hs' with e1 e2
    subst e1
    exact hP.semi hs (hw hend)

def FieldsScan (initial : ParseState) (fields : Array TypeField) (state : ParseState) : Prop :=
  Ready state ∧ ∃ source hit, initial.rest = source ++ state.rest ∧
    ScanSummary 1 hit (source.map (·.kind)) ∧ ScanSummary 1 hit (TypeField.tokensOf fields.toList) ∧
    FieldsObs initial (TypeField.tokensOf fields.toList) state

theorem objectStep_summary {p : ParseM TypeExpr} (hp : SkelT p)
    {initial s s' : ParseState} {fields fields' : Array TypeField} {more : Bool}
    (hI : FieldsScan initial fields s)
    (h : Parse.blockStep (Parse.objectTypeField (fun _ => p)) fields s = .ok (fields', more) s') :
    FieldsScan initial fields' s' := by
  obtain ⟨hR, source, hit, hrest, hsource, hprinted, hobs⟩ := hI
  obtain ⟨x, rest, hs⟩ := hR.cons
  simp only [Parse.blockStep] at h
  rw [Parse.bind_eq (Parse.peek_eq hs)] at h
  by_cases hclose : x.isPunct "}" = true
  · rw [if_pos hclose] at h
    simp only [Parse.pure_ok, Prod.mk.injEq] at h
    obtain ⟨⟨rfl, _⟩, rfl⟩ := h
    exact ⟨hR, source, hit, hrest, hsource, hprinted, hobs⟩
  · rw [if_neg hclose] at h
    obtain ⟨_, h⟩ := fail_err (unexpected_refuses _ _) h
    rw [Parse.bind_ok] at h
    obtain ⟨field, state, hfield, h⟩ := h
    obtain ⟨hR', fieldSource, fieldHit, hfieldRest, hfieldSource, hfieldPrinted, ⟨x', r', hs', n, hn⟩, P, hP,
      hfobs⟩ := objectField_summary hp hR hfield
    have hdone : PastObs initial s (TypeField.tokensOf fields.toList) := hobs.close hs (fun hend => by
      rw [hs] at hs'
      injection hs' with e1 e2
      subst e1
      have hnl : x.newlineBefore = true := by
        rcases hn with hk | hk <;> simpa [Token.isPunct, hk] using hend
      exact .inr ⟨hnl, n, hn⟩)
    simp only [Parse.pure_ok, Prod.mk.injEq] at h
    obtain ⟨⟨rfl, _⟩, rfl⟩ := h
    have e : TypeField.tokensOf (fields.push field).toList = TypeField.tokensOf fields.toList ++ field.tokens := by
      simp [TypeField.tokensOf]
    refine ⟨hR', source ++ fieldSource, hit || fieldHit, ?_, ?_, ?_, ?_⟩
    · rw [hrest, hfieldRest, List.append_assoc]
    · simpa only [List.map_append] using hsource.append hfieldSource
    · simpa only [Array.toList_push, TypeField.tokensOf, List.map_append, List.map_cons, List.map_nil,
        List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil] using
        hprinted.append hfieldPrinted
    · rw [e, hP]
      rcases hfobs with hf | ⟨hf, w, r, hw, hend⟩
      · exact .inl (hdone.trans hf)
      · exact .inr ⟨_, by simp, hdone.trans hf, w, r, hw, hend⟩

theorem arrayStep_skel {start : Pos} {a a' : TypeExpr} {b : Bool} {s s' : ParseState}
    (hR : Ready s) (h : Parse.arrayStep start a s = .ok (a', b) s') :
    Ready s' ∧ (∃ k, PastSkel s s' k ∧ skel a'.tokens = skel a.tokens ++ k) ∧
      ∃ k, PastObs s s' k ∧ a'.tokens = a.tokens ++ k := by
  have hR' := (arrayStep_inv (T := s.target) hR h).2.2.1
  refine ⟨hR', ?_⟩
  obtain ⟨x, r, hs⟩ := hR.cons
  simp only [Parse.arrayStep] at h
  rw [Parse.bind_eq (Parse.peek_eq hs)] at h
  by_cases hc : (!x.isPunct "[" || x.newlineBefore) = true
  · rw [if_pos hc] at h
    simp only [Parse.pure_ok, Prod.mk.injEq] at h
    obtain ⟨⟨rfl, _⟩, rfl⟩ := h
    exact ⟨⟨[], PastSkel.refl _, by simp⟩, [], PastObs.refl _, by simp⟩
  · rw [if_neg hc] at h
    have hx : x.kind = .punct "[" := by simp [Token.isPunct] at hc; exact hc.1
    have hr := hR.more hs (by rw [hx]; simp)
    obtain ⟨y, r', rfl⟩ := List.exists_cons_of_ne_nil hr
    rw [Parse.pure_bind, Parse.bind_eq (Parse.peekAt_eq (k := 1) (t := y) (by simp [hs]))] at h
    by_cases hy : y.isPunct "]" = true
    · have hyk : y.kind = .punct "]" := by simpa [Token.isPunct] using hy
      have hR₁ := hR.past hs hr
      simp only [hy, ↓reduceIte] at h
      rw [Parse.pure_bind, Parse.bind_eq (skip_two hs (hR₁.more rfl (by rw [hyk]; simp))),
        Parse.bind_eq (Parse.spanFrom_eq _ _)] at h
      simp only [Parse.pure_ok, Prod.mk.injEq] at h
      obtain ⟨⟨rfl, _⟩, rfl⟩ := h
      refine ⟨⟨_, (PastSkel.tok hs).trans (PastSkel.tok (s := past s x (y :: r')) rfl), ?_⟩,
        _, (PastObs.tok hs).trans (PastObs.tok (s := past s x (y :: r')) rfl), ?_⟩
      · rw [TypeExpr.tokens_array, skel_append, hx, hyk]
        rfl
      · simp [TypeExpr.tokens_array, hx, hyk]
    · simp only [hy, Bool.false_eq_true, ↓reduceIte] at h
      rw [Parse.bind_eq (Parse.peekAt_eq (k := 1) (t := y) (by simp [hs]))] at h
      cases hyk : y.kind <;> simp only [hyk] at h
      all_goals try
        rw [Parse.bind_ok] at h
        obtain ⟨_, _, hf, _⟩ := h
        exact absurd hf (Parse.failAt_ne_ok _ _ _ _ _)
      all_goals
        rename_i value
        have hR₁ := hR.past hs hr
        have hr' := hR₁.more rfl (by rw [hyk]; simp)
        have hR₂ := hR₁.past (s := past s x (y :: r')) rfl hr'
        rw [Parse.bind_eq (skip_two hs hr'), Parse.bind_ok] at h
        obtain ⟨rb, s₃, hc, h⟩ := h
        obtain ⟨hrb, rest, hs₂, rfl, _⟩ := expectPunct_inv hR₂ hc
        rw [Parse.bind_eq (Parse.spanFrom_eq _ _)] at h
        simp only [Parse.pure_ok, Prod.mk.injEq] at h
        obtain ⟨⟨rfl, _⟩, rfl⟩ := h
        refine ⟨⟨_, ((PastSkel.tok hs).trans
          (PastSkel.tok (s := past s x (y :: r')) rfl)).trans (PastSkel.tok hs₂), ?_⟩,
          _, ((PastObs.tok hs).trans (PastObs.tok (s := past s x (y :: r')) rfl)).trans (PastObs.tok hs₂), ?_⟩
        · simp [TypeExpr.tokens, TypeExpr.words, punctWord, hx, hyk, hrb, skel, skelKind]
        · simp [TypeExpr.tokens, TypeExpr.words, punctWord, hx, hyk, hrb]

theorem unionStep_skel {p : ParseM TypeExpr} (hp : SkelT p) {a a' : Array TypeExpr} {b : Bool}
    {s s' : ParseState} (hR : Ready s) (h : Parse.unionStep p a s = .ok (a', b) s') :
    Ready s' ∧ (a' = a ∨ ∃ m, a' = a.push m) ∧ (∃ k, PastSkel s s' k ∧ skelsOf a'.toList = skelsOf a.toList ++ k) ∧
      ((a' = a ∧ PastObs s s' []) ∨ ∃ m, a' = a.push m ∧ PastObs s s' (.punct "|" :: m.tokens)) := by
  obtain ⟨x, r, hs⟩ := hR.cons
  simp only [Parse.unionStep] at h
  rw [Parse.bind_eq (Parse.peek_eq hs)] at h
  by_cases hx : x.isPunct "|" = true
  · have hk : x.kind = .punct "|" := by simpa [Token.isPunct] using hx
    have hne : x.kind ≠ .eof := by rw [hk]; simp
    rw [if_neg (by simp [hx]), Parse.pure_bind, Parse.bind_eq (Parse.discard_eq (advance_past hR hs hne)),
      Parse.bind_ok] at h
    obtain ⟨m, s₁, hm, h⟩ := h
    obtain ⟨hR₁, hP, hO⟩ := hp _ _ _ (hR.past hs (hR.more hs hne)) hm
    simp only [Parse.pure_ok, Prod.mk.injEq] at h
    obtain ⟨⟨rfl, _⟩, rfl⟩ := h
    refine ⟨hR₁, .inr ⟨m, rfl⟩, ⟨_, (PastSkel.tok hs).trans hP, ?_⟩,
      .inr ⟨m, rfl, ((PastObs.tok hs).trans hO).of_eq (by rw [hk]; rfl)⟩⟩
    rw [skelsOf_push, hk, skel_nonSkel rfl]; rfl
  · rw [if_pos (by simp [hx])] at h
    simp only [Parse.pure_ok, Prod.mk.injEq] at h
    obtain ⟨⟨rfl, _⟩, rfl⟩ := h
    exact ⟨hR, .inl rfl, ⟨[], PastSkel.refl _, by simp⟩, .inl ⟨rfl, PastObs.refl _⟩⟩

theorem typeArgStep_skel {p : ParseM TypeExpr} (hp : SkelT p) {a a' : Array TypeExpr} {b : Bool}
    {s s' : ParseState} (hR : Ready s) (h : Parse.typeArgStep p a s = .ok (a', b) s') :
    Ready s' ∧ (∃ m, a' = a.push m) ∧ (∃ k, PastSkel s s' k ∧ skelsOf a'.toList = skelsOf a.toList ++ k) ∧
      ∃ m, a' = a.push m ∧ PastObs s s' (m.tokens ++ if b then [.punct ","] else []) := by
  simp only [Parse.typeArgStep] at h
  rw [Parse.bind_ok] at h
  obtain ⟨m, s₁, hm, h⟩ := h
  obtain ⟨hR₁, hP, hO⟩ := hp _ _ _ hR hm
  obtain ⟨x, r, hs⟩ := hR₁.cons
  rw [Parse.bind_eq (Parse.peek_eq hs)] at h
  by_cases hx : x.isPunct "," = true
  · have hk : x.kind = .punct "," := by simpa [Token.isPunct] using hx
    have hne : x.kind ≠ .eof := by rw [hk]; simp
    rw [if_neg (by simp [hx]), Parse.pure_bind, Parse.bind_eq (Parse.discard_eq (advance_past hR₁ hs hne))] at h
    simp only [Parse.pure_ok, Prod.mk.injEq] at h
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
    refine ⟨hR₁.past hs (hR₁.more hs hne), ⟨m, rfl⟩, ⟨_, hP.trans (PastSkel.tok hs), ?_⟩,
      m, rfl, (hO.trans (PastObs.tok hs)).of_eq (by simp [hk])⟩
    rw [skelsOf_push, hk]
    simp [skel, skelKind]
  · rw [if_pos (by simp [hx])] at h
    simp only [Parse.pure_ok, Prod.mk.injEq] at h
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
    exact ⟨hR₁, ⟨m, rfl⟩, ⟨_, hP, by rw [skelsOf_push]⟩, m, rfl, hO.of_eq (by simp)⟩

theorem keywordType_skel (name : String) : skel (TypeExpr.keyword sp name).tokens = [] := by
  simp only [TypeExpr.tokens, TypeExpr.words]; split <;> simp [keywordWord, identWord, skel, skelKind]

/-- `s'` is `s` after tokens with the skeleton of `k`, on which the close scan
passes no more often than on `k`. -/
def PastBoth (s s' : ParseState) (k : List TokenKind) : Prop :=
  PastSkel s s' (skel k) ∧ PastObs s s' k

theorem PastBoth.refl (s : ParseState) : PastBoth s s [] := ⟨PastSkel.refl s, PastObs.refl s⟩

theorem PastBoth.trans {s₁ s₂ s₃ : ParseState} {a b : List TokenKind} (h₁ : PastBoth s₁ s₂ a)
    (h₂ : PastBoth s₂ s₃ b) : PastBoth s₁ s₃ (a ++ b) :=
  ⟨(h₁.1.trans h₂.1).of_eq (skel_append a b).symm, h₁.2.trans h₂.2⟩

theorem PastBoth.of_eq {s s' : ParseState} {a b : List TokenKind} (h : PastBoth s s' a) (e : a = b) :
    PastBoth s s' b := e ▸ h

theorem PastBoth.tok {s : ParseState} {x : Token} {r : List Token} {k : TokenKind} (hs : s.rest = x :: r)
    (hk : x.kind = k) (ha : k ≠ .punct "=>") : PastBoth s (past s x r) [k] :=
  hk ▸ ⟨PastSkel.tok hs, PastObs.tok hs (hk ▸ ha)⟩

/-- One parameter of a function type, and the `,` after it when the loop goes
on. -/
theorem fnParamStep_skel {p : ParseM TypeExpr} (hp : SkelT p) {a a' : Array TypeParam} {b : Bool}
    {s s' : ParseState} (hR : Ready s) (h : Parse.fnParamStep p a s = .ok (a', b) s') :
    Ready s' ∧ ∃ q, a' = a.push q ∧ PastBoth s s' (q.tokens ++ if b then [.punct ","] else []) := by
  simp only [Parse.fnParamStep] at h
  rw [Parse.bind_ok] at h
  obtain ⟨n, s₁, hn, h⟩ := h
  obtain ⟨t, r, htk, -, hs, rfl, hR₁⟩ := readName_inv hR hn
  rw [Parse.bind_ok] at h
  obtain ⟨c, s₂, hc, h⟩ := h
  obtain ⟨hck, r₂, hs₂, rfl, hR₂⟩ := expectPunct_inv hR₁ hc
  rw [Parse.bind_ok] at h
  obtain ⟨ty, s₃, hty, h⟩ := h
  obtain ⟨hR₃, hP₃, hO₃⟩ := hp _ _ _ hR₂ hty
  have hB : PastBoth s s₃ (TypeParam.tokens (.param n ty)) :=
    ((PastBoth.tok hs htk (by simp)).trans ((PastBoth.tok hs₂ hck (by simp)).trans ⟨hP₃, hO₃⟩)).of_eq
      (by simp [TypeParam.tokens])
  obtain ⟨y, r₃, hs₃⟩ := hR₃.cons
  rw [Parse.bind_eq (Parse.peek_eq hs₃)] at h
  by_cases hy : y.isPunct "," = true
  · have hyk : y.kind = .punct "," := by simpa [Token.isPunct] using hy
    have hne : y.kind ≠ .eof := by rw [hyk]; simp
    simp only [hy, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Parse.pure_bind] at h
    rw [Parse.bind_eq (Parse.discard_eq (advance_past hR₃ hs₃ hne))] at h
    simp only [Parse.pure_ok, Prod.mk.injEq] at h
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
    exact ⟨hR₃.past hs₃ (hR₃.more hs₃ hne), _, rfl, (hB.trans (PastBoth.tok hs₃ hyk (by simp))).of_eq (by simp)⟩
  · simp only [hy, Bool.not_false, ↓reduceIte, Parse.pure_ok, Prod.mk.injEq] at h
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
    exact ⟨hR₃, _, rfl, hB.of_eq (by simp)⟩

/-- The loop over the parameters of a function type reads them with `,`
between them. -/
theorem iterate_fnParams_skel {p : ParseM TypeExpr} (hp : SkelT p) :
    ∀ (n : Nat) (a : Array TypeParam) (st : ParseState) (res : Array TypeParam) (s' : ParseState), Ready st →
      Parse.iterate n a (Parse.fnParamStep p) st = .ok res s' →
      Ready s' ∧ ∃ qs, qs ≠ [] ∧ res.toList = a.toList ++ qs ∧
        PastBoth st s' (joined "," (qs.map TypeParam.tokens))
  | 0, _, _, _, _, _, h => by simp only [Parse.iterate] at h; exact absurd h (outOfFuel_ne_ok _ _ _)
  | n + 1, a, st, res, s', hR, h => by
    rw [Parse.iterate_succ, Parse.bind_ok] at h
    obtain ⟨⟨a', b⟩, s₁, h₁, h⟩ := h
    obtain ⟨hR₁, q, rfl, hB⟩ := fnParamStep_skel hp hR h₁
    cases b with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Parse.pure_ok] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨hR₁, [q], by simp, by simp, hB.of_eq (by simp [joined])⟩
    | true =>
      obtain ⟨hR₂, qs, hne, hqs, hB₂⟩ := iterate_fnParams_skel hp n _ s₁ res s' hR₁ (by simpa using h)
      refine ⟨hR₂, q :: qs, by simp, by simp [hqs], (hB.trans hB₂).of_eq ?_⟩
      cases qs with
      | nil => exact absurd rfl hne
      | cons q' qs' => simp [joined]

/-- The type parser reads tokens with the skeleton of the printed type. -/
theorem types_skel : ∀ f : Nat,
    SkelT (Parse.parseType f) ∧ SkelT (Parse.parseArrayType f) ∧ SkelT (Parse.parsePrimaryType f)
  | 0 => ⟨fun _ _ _ _ h => absurd h (by simp only [Parse.parseType]; exact outOfFuel_ne_ok _ _ _),
      fun _ _ _ _ h => absurd h (by simp only [Parse.parseArrayType]; exact outOfFuel_ne_ok _ _ _),
      fun _ _ _ _ h => absurd h (by simp only [Parse.parsePrimaryType]; exact outOfFuel_ne_ok _ _ _)⟩
  | f + 1 => by
    obtain ⟨ihT, ihA, ihP⟩ := types_skel f
    refine ⟨?_, ?_, ?_⟩
    · intro s t s' hR h
      obtain ⟨x, r, hs⟩ := hR.cons
      simp only [Parse.parseType] at h
      rw [Parse.bind_eq (Parse.peek_eq hs), Parse.bind_eq (Parse.peekAt_rest _ _),
        Parse.bind_eq (Parse.peekAt_rest _ _)] at h
      by_cases hfn : Parse.startsFunctionType x (s.rest[1]?.getD s.eof) (s.rest[2]?.getD s.eof) = true
      · -- A function type.
        have hx : x.kind = .punct "(" := by
          simp only [Parse.startsFunctionType, Bool.and_eq_true, Token.isPunct, beq_iff_eq] at hfn; exact hfn.1
        have hne : x.kind ≠ .eof := by rw [hx]; simp
        rw [if_pos hfn, Parse.bind_eq (Parse.discard_eq (advance_past hR hs hne))] at h
        have hR₁ := hR.past hs (hR.more hs hne)
        have hB₁ : PastBoth s (past s x r) [.punct "("] := PastBoth.tok hs hx (by simp)
        rw [Parse.bind_ok] at h
        obtain ⟨params, s₂, hpar, h⟩ := h
        obtain ⟨y, r₁, hs₁⟩ := hR₁.cons
        simp only [Parse.fnParams] at hpar
        rw [Parse.bind_eq (Parse.peek_eq hs₁)] at hpar
        have hpB : Ready s₂ ∧ PastBoth (past s x r) s₂ (joined "," (params.toList.map TypeParam.tokens)) := by
          by_cases hy : y.isPunct ")" = true
          · simp only [hy, ↓reduceIte, Parse.pure_ok] at hpar
            obtain ⟨rfl, rfl⟩ := hpar
            exact ⟨hR₁, (PastBoth.refl _).of_eq (by simp [joined])⟩
          · simp only [hy, Bool.false_eq_true, ↓reduceIte] at hpar
            rw [Parse.pure_bind, Parse.bind_eq (Parse.budget_eq _)] at hpar
            obtain ⟨hR₂, qs, -, hqs, hB⟩ := iterate_fnParams_skel ihT _ _ _ _ _ hR₁ hpar
            exact ⟨hR₂, hB.of_eq (by simp [hqs])⟩
        obtain ⟨hR₂, hB₂⟩ := hpB
        rw [Parse.bind_ok] at h
        obtain ⟨c₁, s₃, hc₁, h⟩ := h
        obtain ⟨hc₁k, r₃, hs₂, rfl, hR₃⟩ := expectPunct_inv hR₂ hc₁
        rw [Parse.bind_ok] at h
        obtain ⟨c₂, s₄, hc₂, h⟩ := h
        obtain ⟨hc₂k, r₄, hs₃, rfl, hR₄⟩ := expectPunct_inv hR₃ hc₂
        obtain ⟨z, r₅, hs₄⟩ := hR₄.cons
        rw [Parse.bind_eq (Parse.peek_eq hs₄)] at h
        obtain ⟨hhead, h⟩ := fail_inv h
        rw [Parse.bind_ok] at h
        obtain ⟨res, s₅, hres, h⟩ := h
        obtain ⟨hR₅, hP₅, hO₅⟩ := ihT _ _ _ hR₄ hres
        obtain ⟨-, h⟩ := fail_inv h
        rw [Parse.bind_eq (Parse.spanFrom_eq _ _)] at h
        simp only [Parse.pure_ok] at h
        obtain ⟨rfl, rfl⟩ := h
        have hr₄ : r₄ = z :: r₅ := by simpa [past] using hs₄
        have hB₄ : PastBoth (past (past s₂ c₁ r₃) c₂ r₄) s₅ res.tokens := ⟨hP₅, hO₅⟩
        have hBar : PastBoth (past s₂ c₁ r₃) (past (past s₂ c₁ r₃) c₂ r₄) [.punct "=>"] :=
          ⟨(PastSkel.tok hs₃).of_eq (by rw [hc₂k]), PastObs.expressionArrow hs₃ hc₂k
            (by rw [hr₄]; simpa using hhead)⟩
        refine ⟨hR₅, ?_⟩
        have hall := hB₁.trans (hB₂.trans ((PastBoth.tok hs₂ hc₁k (by simp)).trans (hBar.trans hB₄)))
        refine ⟨hall.1.of_eq ?_, hall.2.of_eq ?_⟩ <;> rw [tokens_function] <;> simp
      rw [if_neg hfn, Parse.pure_bind] at h
      -- The loop over the members after the first.
      have hloop : ∀ (first : TypeExpr) (s₀ s₁ : ParseState) (n : Nat) (members : Array TypeExpr) (s₂ : ParseState),
          Ready s₁ → PastSkel s₀ s₁ (skel first.tokens) → PastObs s₀ s₁ first.tokens →
          Parse.iterate n #[first] (Parse.unionStep (Parse.parseArrayType f)) s₁ = .ok members s₂ →
          Ready s₂ ∧ PastSkel s₀ s₂ (skelsOf members.toList) ∧
            ∃ rest, members.toList = first :: rest ∧ PastObs s₀ s₂ (first.tokens ++ barsOf rest) :=
        fun first s₀ s₁ n members s₂ hR₁ hP₁ hO₁ hm => (iterate_inv
          (I := fun a st => Ready st ∧ PastSkel s₀ st (skelsOf a.toList) ∧
            ∃ rest, a.toList = first :: rest ∧ PastObs s₀ st (first.tokens ++ barsOf rest))
          (fun a st a' b st' hI hst => by
            obtain ⟨h1, _, ⟨k, h3, h4⟩, h5⟩ := unionStep_skel ihA hI.1 hst
            refine ⟨h1, (hI.2.1.trans h3).of_eq h4.symm, ?_⟩
            obtain ⟨rest, hrest, hO⟩ := hI.2.2
            rcases h5 with ⟨rfl, hO'⟩ | ⟨m, rfl, hO'⟩
            · exact ⟨rest, hrest, (hO.trans hO').of_eq (by simp)⟩
            · exact ⟨rest ++ [m], by simp [hrest], (hO.trans hO').of_eq (by simp [barsOf])⟩) _ _ _ _ _
          ⟨hR₁, hP₁.of_eq (by simp [skelsOf]), [], rfl, hO₁.of_eq (by simp [barsOf])⟩ hm).1
      by_cases hl : x.isPunct "|" = true
      · have hk : x.kind = .punct "|" := by simpa [Token.isPunct] using hl
        have hne : x.kind ≠ .eof := by rw [hk]; simp
        rw [if_pos hl, Parse.bind_eq (Parse.discard_eq (advance_past hR hs hne)), Parse.bind_ok] at h
        obtain ⟨first, s₁, hf, h⟩ := h
        obtain ⟨hR₁, hP₁, hO₁⟩ := ihA _ _ _ (hR.past hs (hR.more hs hne)) hf
        rw [Parse.bind_eq (Parse.budget_eq _), Parse.bind_ok] at h
        obtain ⟨members, s₂, hm, h⟩ := h
        obtain ⟨hR₂, hP₂, rest, hrest, hO₂⟩ := hloop first _ s₁ _ members s₂ hR₁ hP₁ hO₁ hm
        obtain ⟨y, r₂, hs₂⟩ := hR₂.cons
        rw [Parse.bind_eq (Parse.peek_eq hs₂)] at h
        by_cases hamp : y.isPunct "&" = true
        · simp [hamp] at h
        simp only [hamp, hl, Bool.false_eq_true, Bool.true_or, ↓reduceIte, Parse.pure_bind] at h
        rw [Parse.bind_eq (Parse.spanFrom_eq _ _)] at h
        simp only [Parse.pure_ok] at h
        obtain ⟨rfl, rfl⟩ := h
        refine ⟨hR₂, ((PastSkel.tok hs).trans hP₂).of_eq (by rw [skel_union, hk, skel_nonSkel rfl]; rfl), ?_⟩
        rw [hrest]
        cases rest with
        | nil => exact ((PastObs.tok hs).trans hO₂).of_eq (by rw [tokens_union_one, hk]; simp [barsOf])
        | cons m₂ ms => exact (PastObs.dropBar hs hk (hR.more hs hne) hO₂).of_eq (by rw [tokens_union]; rfl)
      · rw [if_neg hl, Parse.pure_bind, Parse.bind_ok] at h
        obtain ⟨first, s₁, hf, h⟩ := h
        obtain ⟨hR₁, hP₁, hO₁⟩ := ihA _ _ _ hR hf
        rw [Parse.bind_eq (Parse.budget_eq _), Parse.bind_ok] at h
        obtain ⟨members, s₂, hm, h⟩ := h
        obtain ⟨hR₂, hP₂, rest, hrest, hO₂⟩ := hloop first _ s₁ _ members s₂ hR₁ hP₁ hO₁ hm
        obtain ⟨y, r₂, hs₂⟩ := hR₂.cons
        rw [Parse.bind_eq (Parse.peek_eq hs₂)] at h
        by_cases hamp : y.isPunct "&" = true
        · simp [hamp] at h
        simp only [hamp, hl, Bool.false_eq_true, Bool.false_or, ↓reduceIte, Parse.pure_bind] at h
        by_cases hbig : members.size > 1
        · simp only [hbig, decide_true, ↓reduceIte] at h
          rw [Parse.bind_eq (Parse.spanFrom_eq _ _)] at h
          simp only [Parse.pure_ok] at h
          obtain ⟨rfl, rfl⟩ := h
          refine ⟨hR₂, hP₂.of_eq (by rw [skel_union]), ?_⟩
          rw [hrest]
          cases rest with
          | nil => simp [← Array.length_toList, hrest] at hbig
          | cons m₂ ms => exact hO₂.of_eq (by rw [tokens_union]; rfl)
        · simp only [hbig, decide_false, Bool.false_eq_true, ↓reduceIte, Parse.pure_bind, Parse.pure_ok] at h
          obtain ⟨rfl, rfl⟩ := h
          have hnil : rest = [] := by
            have := congrArg List.length hrest
            simp at this; cases rest with
            | nil => rfl
            | cons _ _ => simp at this; omega
          subst hnil
          exact ⟨hR₂, hP₂.of_eq (by rw [hrest]; simp [skelsOf]), hO₂.of_eq (by simp [barsOf])⟩
    · intro s t s' hR h
      simp only [Parse.parseArrayType] at h
      obtain ⟨x, r, hs⟩ := hR.cons
      rw [Parse.bind_eq (Parse.peek_eq hs), Parse.bind_eq (Parse.peekAt_rest _ _)] at h
      by_cases hro : (x.isIdent "readonly" && (s.rest[1]?.getD s.eof).isPunct "[" &&
          !(s.rest[1]?.getD s.eof).newlineBefore) = true
      · rw [if_pos hro] at h
        have hx : x.kind = .ident "readonly" := by simp [Token.isIdent] at hro; exact hro.1.1
        have hne : x.kind ≠ .eof := by rw [hx]; simp
        rw [Parse.bind_eq (Parse.discard_eq (advance_past hR hs hne)), Parse.bind_ok] at h
        obtain ⟨inner, s₁, hi, h⟩ := h
        obtain ⟨hR₁, hP₁, hO₁⟩ := ihA _ _ _ (hR.past hs (hR.more hs hne)) hi
        cases inner with
        | tuple sp ro elems =>
          cases ro
          · simp only at h
            rw [Parse.bind_eq (Parse.spanFrom_eq _ _)] at h
            simp only [Parse.pure_ok] at h
            obtain ⟨rfl, rfl⟩ := h
            refine ⟨hR₁, ((PastSkel.tok hs).trans hP₁).of_eq ?_,
              ((PastObs.tok hs).trans hO₁).of_eq (by rw [tokens_readonly, hx]; rfl)⟩
            rw [tokens_readonly, hx]
            simp [skel, skelKind]
            rfl
          · simp only at h; exact absurd h (Parse.failAt_ne_ok _ _ _ _ _)
        | _ => simp only at h; exact absurd h (Parse.failAt_ne_ok _ _ _ _ _)
      rw [if_neg hro, Parse.pure_bind, Parse.bind_eq (Parse.budget_eq _), Parse.bind_ok] at h
      obtain ⟨p, s₁, hp, h⟩ := h
      obtain ⟨hR₁, hP₁, hO₁⟩ := ihP _ _ _ hR hp
      exact (iterate_inv (I := fun a st => Ready st ∧ PastSkel s st (skel a.tokens) ∧ PastObs s st a.tokens)
        (fun a st a' b st' hI hst => by
          obtain ⟨h1, ⟨k, h2, h3⟩, k', h4, h5⟩ := arrayStep_skel hI.1 hst
          exact ⟨h1, (hI.2.1.trans h2).of_eq h3.symm, (hI.2.2.trans h4).of_eq h5.symm⟩) _ p s₁ t s'
        ⟨hR₁, hP₁, hO₁⟩ h).1
    · intro s t s' hR h
      obtain ⟨x, r, hs⟩ := hR.cons
      simp only [Parse.parsePrimaryType] at h
      rw [Parse.bind_ok] at h
      obtain ⟨t0, s₁, ha, h⟩ := h
      obtain ⟨rfl, hpast⟩ := advance_inv hR hs ha
      generalize hk : t0.kind = k at h hpast
      cases k with
      | ident name =>
        obtain ⟨rfl, hR₁⟩ := hpast (by simp)
        have hP₁ : PastSkel s (past s t0 r) [] := (PastSkel.tok hs).of_eq (by rw [hk]; rfl)
        have hO₁ : PastObs s (past s t0 r) [.ident name] := (PastObs.tok hs).of_eq (by rw [hk])
        simp only at h
        obtain ⟨n, r', hr⟩ := hR₁.cons
        rw [Parse.bind_eq (Parse.peek_eq hr)] at h
        by_cases hdot : n.isPunct "." = true
        · simp [hdot] at h
        simp only [hdot, Bool.false_eq_true, ↓reduceIte, Parse.pure_bind] at h
        by_cases hkw : Parse.keywordTypes.contains name = true
        · simp only [hkw, ↓reduceIte, Parse.pure_ok] at h
          obtain ⟨rfl, rfl⟩ := h
          have hv : name ≠ "void" := by rintro rfl; simp [Parse.keywordTypes] at hkw
          exact ⟨hR₁, hP₁.of_eq (keywordType_skel name).symm,
            hO₁.of_eq (by simp [TypeExpr.tokens, TypeExpr.words, identWord, hv])⟩
        simp only [hkw, Bool.false_eq_true, ↓reduceIte, Parse.pure_bind] at h
        by_cases hop : Parse.typeOperatorWords.contains name = true
        · rw [if_pos hop] at h; exact absurd h (failAt_bind_ne_ok _ _ _ _ _ _)
        simp only [hop, Bool.false_eq_true, ↓reduceIte, Parse.pure_bind] at h
        by_cases hrf : Parse.refusedNames.contains name = true
        · rw [if_pos hrf] at h; exact absurd h (failAt_bind_ne_ok _ _ _ _ _ _)
        simp only [hrf, Bool.false_eq_true, ↓reduceIte, Parse.pure_bind] at h
        by_cases hlt : (!n.isPunct "<" || n.newlineBefore) = true
        · simp only [hlt, ↓reduceIte, Parse.pure_ok] at h
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨hR₁, hP₁.of_eq (by simp [TypeExpr.tokens, TypeExpr.words, identWord, skel, skelKind]),
            hO₁.of_eq (by simp [TypeExpr.tokens, TypeExpr.words, identWord])⟩
        rw [if_neg hlt, Parse.pure_bind] at h
        have hn : n.kind = .punct "<" := by simp [Token.isPunct] at hlt; exact hlt.1
        have hne : n.kind ≠ .eof := by rw [hn]; simp
        rw [Parse.bind_eq (Parse.discard_eq (advance_past hR₁ hr hne)), Parse.bind_eq (Parse.budget_eq _),
          Parse.bind_ok] at h
        obtain ⟨args, s₂, hargs, h⟩ := h
        have hR₂ := hR₁.past hr (hR₁.more hr hne)
        have hP₂ : PastSkel s (past (past s t0 r) n r') [] :=
          (hP₁.trans (PastSkel.tok hr)).of_eq (by rw [hn]; rfl)
        have hO₂ : PastObs s (past (past s t0 r) n r') [.ident name, .punct "<"] :=
          (hO₁.trans (PastObs.tok hr)).of_eq (by rw [hn]; rfl)
        have hO₃ := iterate_again (σ := Array TypeExpr)
          (I := fun a b st => Ready st ∧ PastObs s st ([.ident name, .punct "<"] ++ argsPrint a.toList b))
          (fun a st a' b st' hI hst => by
            obtain ⟨h1, -, -, m, rfl, h4⟩ := typeArgStep_skel ihT hI.1 hst
            exact ⟨h1, (hI.2.trans h4).of_eq (by rw [List.append_assoc, argsPrint_snoc, Array.toList_push])⟩)
          _ #[] _ args s₂ ⟨hR₂, hO₂.of_eq (by simp [argsPrint])⟩ hargs
        obtain ⟨⟨hR₃, hP₃⟩, a₁, s₃', hI₁, hlast⟩ := iterate_inv (σ := Array TypeExpr)
          (I := fun a st => Ready st ∧ PastSkel s st (skelsOf a.toList))
          (fun a st a' b st' hI hst => by
            obtain ⟨h1, _, ⟨k, h2, h3⟩, -⟩ := typeArgStep_skel ihT hI.1 hst
            exact ⟨h1, (hI.2.trans h2).of_eq h3.symm⟩) _ #[] _ args s₂ ⟨hR₂, hP₂.of_eq (by simp [skelsOf])⟩ hargs
        have hne' : args.toList ≠ [] := by
          obtain ⟨_, ⟨m, rfl⟩, _⟩ := typeArgStep_skel ihT hI₁.1 hlast
          simp
        rw [Parse.bind_ok] at h
        obtain ⟨c, s₄, hc, h⟩ := h
        obtain ⟨hck, r₄, hs₄, rfl, hR₄⟩ := expectPunct_inv hR₃ hc
        rw [Parse.bind_eq (Parse.spanFrom_eq _ _)] at h
        simp only [Parse.pure_ok] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨hR₄, (hP₃.trans (PastSkel.tok hs₄)).of_eq (by rw [skel_ref _ _ _ hne', hck]; rfl),
          (hO₃.2.trans (PastObs.tok hs₄)).of_eq (by rw [tokens_ref _ _ _ hne', hck, argsPrint_false]; simp)⟩
      | keyword w =>
        obtain ⟨rfl, hR₁⟩ := hpast (by simp)
        have hP₁ : PastSkel s (past s t0 r) [] := (PastSkel.tok hs).of_eq (by rw [hk]; rfl)
        have hO₁ : PastObs s (past s t0 r) [.keyword w] := (PastObs.tok hs).of_eq (by rw [hk])
        by_cases h1 : w = "void"
        · subst h1; simp only [Parse.pure_ok] at h; obtain ⟨rfl, rfl⟩ := h
          exact ⟨hR₁, hP₁.of_eq (keywordType_skel _).symm,
            hO₁.of_eq (by simp [TypeExpr.tokens, TypeExpr.words, keywordWord])⟩
        by_cases h2 : w = "null"
        · subst h2; simp only [Parse.pure_ok] at h; obtain ⟨rfl, rfl⟩ := h
          exact ⟨hR₁, hP₁.of_eq (by simp [TypeExpr.tokens, TypeExpr.words, keywordWord, skel, skelKind]),
            hO₁.of_eq (by simp [TypeExpr.tokens, TypeExpr.words, keywordWord])⟩
        by_cases h3 : w = "true"
        · subst h3; simp only [Parse.pure_ok] at h; obtain ⟨rfl, rfl⟩ := h
          exact ⟨hR₁, hP₁.of_eq (by simp [TypeExpr.tokens, TypeExpr.words, LitType.words, keywordWord, skel, skelKind]),
            hO₁.of_eq (by simp [TypeExpr.tokens, TypeExpr.words, LitType.words, keywordWord])⟩
        by_cases h4 : w = "false"
        · subst h4; simp only [Parse.pure_ok] at h; obtain ⟨rfl, rfl⟩ := h
          exact ⟨hR₁, hP₁.of_eq (by simp [TypeExpr.tokens, TypeExpr.words, LitType.words, keywordWord, skel, skelKind]),
            hO₁.of_eq (by simp [TypeExpr.tokens, TypeExpr.words, LitType.words, keywordWord])⟩
        simp [h1, h2, h3, h4] at h
      | string v | number v | bigint v =>
        obtain ⟨rfl, hR₁⟩ := hpast (by simp)
        have hP₁ : PastSkel s (past s t0 r) [] := (PastSkel.tok hs).of_eq (by rw [hk]; rfl)
        have hO₁ := PastObs.tok hs
        rw [hk] at hO₁
        simp only [Parse.pure_ok] at h; obtain ⟨rfl, rfl⟩ := h
        exact ⟨hR₁, hP₁.of_eq (by simp [TypeExpr.tokens, TypeExpr.words, LitType.words, skel, skelKind]),
          hO₁.of_eq (by simp [TypeExpr.tokens, TypeExpr.words, LitType.words])⟩
      | punct p =>
        obtain ⟨rfl, hR₁⟩ := hpast (by simp)
        by_cases hp : p = "("
        · subst hp
          simp only at h
          rw [Parse.bind_ok] at h
          obtain ⟨inner, s₂, hi, h⟩ := h
          obtain ⟨hR₂, hP₂, hO₂⟩ := ihT _ _ _ hR₁ hi
          rw [Parse.bind_ok] at h
          obtain ⟨c, s₃, hc, h⟩ := h
          obtain ⟨hck, r₃, hs₃, rfl, hR₃⟩ := expectPunct_inv hR₂ hc
          rw [Parse.bind_eq (Parse.spanFrom_eq _ _)] at h
          simp only [Parse.pure_ok] at h
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨hR₃, (((PastSkel.tok hs).trans hP₂).trans (PastSkel.tok hs₃)).of_eq (by
            rw [TypeExpr.tokens_paren, hk, hck]; simp [skel, skelKind]),
            (((PastObs.tok hs).trans hO₂).trans (PastObs.tok hs₃)).of_eq (by
              rw [TypeExpr.tokens_paren, hk, hck]; simp)⟩
        by_cases hb : p = "["
        · subst hb
          simp only at h
          rw [Parse.bind_eq (Parse.budget_eq _), Parse.bind_ok] at h
          obtain ⟨elems, s₂, helems, h⟩ := h
          have hP₁ : PastSkel s (past s t0 r) [.punct "["] := (PastSkel.tok hs).of_eq (by rw [hk]; rfl)
          have hO₃ := iterate_again (σ := Array TypeExpr)
            (I := fun a b st => Ready st ∧ PastObs s st ([.punct "["] ++ argsPrint a.toList b))
            (fun a st a' b st' hI hst => by
              obtain ⟨h1, -, -, m, rfl, h4⟩ := typeArgStep_skel ihT hI.1 hst
              exact ⟨h1, (hI.2.trans h4).of_eq (by rw [List.append_assoc, argsPrint_snoc, Array.toList_push])⟩)
            _ #[] _ elems s₂ ⟨hR₁, (PastObs.tok hs).of_eq (by rw [hk]; simp [argsPrint])⟩ helems
          obtain ⟨⟨hR₃, hP₃⟩, -⟩ := iterate_inv (σ := Array TypeExpr)
            (I := fun a st => Ready st ∧ PastSkel s st (.punct "[" :: skelsOf a.toList))
            (fun a st a' b st' hI hst => by
              obtain ⟨h1, _, ⟨k, h2, h3⟩, -⟩ := typeArgStep_skel ihT hI.1 hst
              exact ⟨h1, (hI.2.trans h2).of_eq (by rw [h3]; simp)⟩) _ #[] _ elems s₂
            ⟨hR₁, hP₁.of_eq (by simp [skelsOf])⟩ helems
          rw [Parse.bind_ok] at h
          obtain ⟨c, s₄, hc, h⟩ := h
          obtain ⟨hck, r₄, hs₄, rfl, hR₄⟩ := expectPunct_inv hR₃ hc
          rw [Parse.bind_eq (Parse.spanFrom_eq _ _)] at h
          simp only [Parse.pure_ok] at h
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨hR₄, (hP₃.trans (PastSkel.tok hs₄)).of_eq (by rw [skel_tuple, hck]; simp [skel, skelKind]),
            (hO₃.2.trans (PastObs.tok hs₄)).of_eq (by rw [tokens_tuple, hck, argsPrint_false]; simp)⟩
        · by_cases ho : p = "{"
          · subst ho
            simp only [Parse.parseObjectType] at h
            rw [Parse.bind_eq (Parse.budget_eq _), Parse.bind_ok] at h
            obtain ⟨fields, s₂, hfields, h⟩ := h
            obtain ⟨⟨hR₂, source, hit, hsourceRest, hsourceScan, hprintedScan, hfobs⟩, -⟩ :=
              iterate_inv (I := FieldsScan (past s t0 r))
                (fun _ _ _ _ _ hI hstep => objectStep_summary ihT hI hstep)
                _ #[] _ fields s₂
                ⟨hR₁, [], false, rfl, ScanSummary.nil 1, ScanSummary.nil 1,
                  .inl ((PastObs.refl _).of_eq (by simp [TypeField.tokensOf]))⟩ hfields
            rw [Parse.bind_ok] at h
            obtain ⟨close, s₃, hclose, h⟩ := h
            obtain ⟨hcloseKind, after, hs₂, rfl, hR₃⟩ := expectPunct_inv hR₂ hclose
            have hfin := hfobs.close hs₂ (fun _ => .inl hcloseKind)
            rw [Parse.bind_eq (Parse.spanFrom_eq _ _)] at h
            simp only [Parse.pure_ok] at h
            obtain ⟨rfl, rfl⟩ := h
            have hraw : ScanSummary 0 hit
                ((t0 :: source ++ [close]).map (·.kind)) := by
              simpa only [List.map_cons, List.map_append, List.map_nil, hk, hcloseKind] using
                hsourceScan.enclose (opening := "{") (closing := "}") (.inr (.inr rfl)) (.inr (.inr rfl))
            have hprint : ScanSummary 0 hit
                (TypeExpr.object ⟨t0.span.start, close.span.stop⟩ fields.toList).tokens := by
              rw [tokens_object]
              exact hprintedScan.enclose (.inr (.inr rfl)) (.inr (.inr rfl))
            refine ⟨hR₃, ⟨t0 :: source ++ [close], ?_, ?_⟩,
              (((PastObs.tok hs).trans hfin).trans (PastObs.tok hs₂)).of_eq (by
                rw [tokens_object, hk, hcloseKind]; simp)⟩
            · change r = source ++ s₂.rest at hsourceRest
              rw [hs, hsourceRest, hs₂]
              simp
            · exact (scanEq_skel _).trans ((hraw.scanEq hprint).trans (scanEq_skel _).symm)
          · simp [hp, hb, ho] at h
      | regexp source target | eof => simp at h

/-! ### Operators -/

theorem skip_inv {s s' : ParseState} {a r : List Token} (h : Ready s) (hs : s.rest = a ++ r) (hr : r ≠ [])
    (hk : Parse.skip a.length s = .ok () s') : s'.rest = r ∧ Ready s' ∧ Kept s s' := by
  obtain ⟨s'', h1, hL⟩ := Parse.skip_ok a hs hr h.1.2
  obtain ⟨_, rfl⟩ := ok_unique hk h1
  have hK : Kept s s' := hL.toKept
  exact ⟨hL.rest_eq, h.suffix (by rw [hs, hL.rest_eq]) (by rw [hL.rest_eq]; exact hr)
    (by rw [hL.left_eq, hL.rest_eq]) hL.eof_eq hL.target_eq, hK⟩

/-- A peeked token that is not the end of the file is a token of the state. -/
theorem peekAt_real {s : ParseState} {k : Nat} (h : Ready s) (hk : (s.rest[k]?.getD s.eof).kind ≠ .eof) :
    ∃ t, s.rest[k]? = some t ∧ s.rest[k]?.getD s.eof = t := by
  cases hr : s.rest[k]? with
  | none => rw [hr] at hk; exact absurd h.2.2.1 hk
  | some t => exact ⟨t, rfl, rfl⟩

theorem ofSymbol_binOp {s : String} {op : BinOp} (h : BinOp.ofSymbol? s = some op) : op.symbol = s := by
  have := List.find?_some h
  simpa using this

theorem ofSymbol_assignOp {s : String} {op : AssignOp} (h : AssignOp.ofSymbol? s = some op) : op.symbol = s := by
  have := List.find?_some h
  simpa using this

/-- An operator of one punctuator token, other than `>`, is that token. -/
theorem symbol_binOp_punct {op : BinOp} (hl : Lex.punctuators.contains op.symbol = true)
    (hgt : op.symbol ≠ ">") : symbol op.symbol = [.punct op.symbol] := by
  cases op <;> simp_all (config := { decide := true }) [symbol, BinOp.symbol, punctWord]

/-- A token that is not the end of the file is not the last token. -/
theorem Ready.notLast {s : ParseState} {a r : List Token} {x : Token} (h : Ready s) (hs : s.rest = a ++ x :: r)
    (hx : x.kind ≠ .eof) : r ≠ [] := by
  rintro rfl
  have := h.2.1
  rw [hs, List.getLast?_append] at this
  simp at this
  exact hx (this ▸ h.2.2.1)

/-- What `peekGreater` gives, from the tokens it peeks at. -/
def greaterOf (t0 t1 t2 t3 : Token) : String × Nat :=
  let touches (a b : Token) : Bool := b.span.start == a.span.stop
  if t1.isPunct ">" && touches t0 t1 then
    if t2.isPunct ">" && touches t1 t2 then
      if t3.isPunct "=" && touches t2 t3 then (">>>=", 4) else (">>>", 3)
    else if t2.isPunct "=" && touches t1 t2 then (">>=", 3) else (">>", 2)
  else if t1.isPunct "=" && touches t0 t1 then (">=", 2) else (">", 1)

theorem peekGreater_eq (s : ParseState) : Parse.peekGreater s =
    .ok (greaterOf (s.rest[0]?.getD s.eof) (s.rest[1]?.getD s.eof) (s.rest[2]?.getD s.eof)
      (s.rest[3]?.getD s.eof)) s := by
  simp only [Parse.peekGreater, greaterOf]
  rw [Parse.bind_eq (Parse.peekAt_rest s 0), Parse.bind_eq (Parse.peekAt_rest s 1),
    Parse.bind_eq (Parse.peekAt_rest s 2), Parse.bind_eq (Parse.peekAt_rest s 3)]
  split <;> (try split) <;> (try split) <;> rfl

/-- A peeked token of kind `punct p` is a token of the state. -/
theorem peek_punct {s : ParseState} (h : Ready s) {k : Nat} {p : String}
    (hk : (s.rest[k]?.getD s.eof).isPunct p = true) : ∃ t, s.rest[k]? = some t ∧ t.kind = .punct p := by
  have hk' : (s.rest[k]?.getD s.eof).kind = .punct p := by simpa [Token.isPunct] using hk
  obtain ⟨t, ht, hteq⟩ := peekAt_real h (by rw [hk']; simp)
  exact ⟨t, ht, by rw [← hteq]; exact hk'⟩

theorem list_two {l : List Token} {a b : Token} (h0 : l[0]? = some a) (h1 : l[1]? = some b) :
    ∃ r, l = a :: b :: r := by
  match l, h0, h1 with
  | a' :: b' :: r, h0, h1 => simp at h0 h1; subst h0; subst h1; exact ⟨r, rfl⟩

theorem list_three {l : List Token} {a b c : Token} (h0 : l[0]? = some a) (h1 : l[1]? = some b)
    (h2 : l[2]? = some c) : ∃ r, l = a :: b :: c :: r := by
  match l, h0, h1, h2 with
  | a' :: b' :: c' :: r, h0, h1, h2 => simp at h0 h1 h2; subst h0; subst h1; subst h2; exact ⟨r, rfl⟩

theorem list_four {l : List Token} {a b c d : Token} (h0 : l[0]? = some a) (h1 : l[1]? = some b)
    (h2 : l[2]? = some c) (h3 : l[3]? = some d) : ∃ r, l = a :: b :: c :: d :: r := by
  match l, h0, h1, h2, h3 with
  | a' :: b' :: c' :: d' :: r, h0, h1, h2, h3 =>
    simp at h0 h1 h2 h3; subst h0; subst h1; subst h2; subst h3; exact ⟨r, rfl⟩

/-- `peekGreater` gives an operator whose tokens come first. -/
theorem greater_inv {s : ParseState} {x : Token} {r : List Token} {sym : String} {w : Nat} (h : Ready s)
    (hs : s.rest = x :: r) (hx : x.kind = .punct ">")
    (hg : greaterOf (s.rest[0]?.getD s.eof) (s.rest[1]?.getD s.eof) (s.rest[2]?.getD s.eof)
      (s.rest[3]?.getD s.eof) = (sym, w)) :
    ∃ a r', s.rest = a ++ r' ∧ a.length = w ∧ a.map (·.kind) = symbol sym ∧ r' ≠ [] := by
  have h0 : s.rest[0]? = some x := by simp [hs]
  unfold greaterOf at hg
  dsimp only at hg
  split at hg
  · rename_i c1
    obtain ⟨y, hy, hyk⟩ := peek_punct h (by simp only [Bool.and_eq_true] at c1; exact c1.1)
    split at hg
    · rename_i c2
      obtain ⟨z, hz, hzk⟩ := peek_punct h (by simp only [Bool.and_eq_true] at c2; exact c2.1)
      split at hg
      · rename_i c3
        obtain ⟨u, hu, huk⟩ := peek_punct h (by simp only [Bool.and_eq_true] at c3; exact c3.1)
        obtain ⟨r', hr'⟩ := list_four h0 hy hz hu
        simp only [Prod.mk.injEq] at hg; obtain ⟨rfl, rfl⟩ := hg
        exact ⟨[x, y, z, u], r', by simpa using hr', rfl,
          by simp (config := { decide := true }) [hx, hyk, hzk, huk, symbol],
          h.notLast (a := [x, y, z]) (by simpa using hr') (by rw [huk]; simp)⟩
      · obtain ⟨r', hr'⟩ := list_three h0 hy hz
        simp only [Prod.mk.injEq] at hg; obtain ⟨rfl, rfl⟩ := hg
        exact ⟨[x, y, z], r', by simpa using hr', rfl,
          by simp (config := { decide := true }) [hx, hyk, hzk, symbol],
          h.notLast (a := [x, y]) (by simpa using hr') (by rw [hzk]; simp)⟩
    · split at hg
      · rename_i c2
        obtain ⟨z, hz, hzk⟩ := peek_punct h (by simp only [Bool.and_eq_true] at c2; exact c2.1)
        obtain ⟨r', hr'⟩ := list_three h0 hy hz
        simp only [Prod.mk.injEq] at hg; obtain ⟨rfl, rfl⟩ := hg
        exact ⟨[x, y, z], r', by simpa using hr', rfl,
          by simp (config := { decide := true }) [hx, hyk, hzk, symbol],
          h.notLast (a := [x, y]) (by simpa using hr') (by rw [hzk]; simp)⟩
      · obtain ⟨r', hr'⟩ := list_two h0 hy
        simp only [Prod.mk.injEq] at hg; obtain ⟨rfl, rfl⟩ := hg
        exact ⟨[x, y], r', by simpa using hr', rfl,
          by simp (config := { decide := true }) [hx, hyk, symbol],
          h.notLast (a := [x]) (by simpa using hr') (by rw [hyk]; simp)⟩
  · split at hg
    · rename_i c1
      obtain ⟨y, hy, hyk⟩ := peek_punct h (by simp only [Bool.and_eq_true] at c1; exact c1.1)
      obtain ⟨r', hr'⟩ := list_two h0 hy
      simp only [Prod.mk.injEq] at hg; obtain ⟨rfl, rfl⟩ := hg
      exact ⟨[x, y], r', by simpa using hr', rfl,
        by simp (config := { decide := true }) [hx, hyk, symbol],
        h.notLast (a := [x]) (by simpa using hr') (by rw [hyk]; simp)⟩
    · simp only [Prod.mk.injEq] at hg; obtain ⟨rfl, rfl⟩ := hg
      exact ⟨[x], r, by simpa using hs, rfl, by simp (config := { decide := true }) [hx, symbol],
        h.more hs (by rw [hx]; simp)⟩

/-- `peekBinaryOp` changes nothing, and it gives an operator whose tokens come first. -/
theorem peekBinaryOp_inv {s s' : ParseState} {v : Option (BinOp × Nat)} (h : Ready s)
    (hp : Parse.peekBinaryOp s = .ok v s') : s' = s ∧ ∀ op w, v = some (op, w) →
      ∃ a r, s.rest = a ++ r ∧ a.length = w ∧ a.map (·.kind) = symbol op.symbol ∧ r ≠ [] := by
  obtain ⟨x, r, hs⟩ := h.cons
  have hlex : x.kind = .eof ∨ TokenKind.ok s.target x.kind = true := h.2.2.2 x (by simp [hs])
  simp only [Parse.peekBinaryOp] at hp
  rw [Parse.bind_eq (Parse.peek_eq hs)] at hp
  generalize hk : x.kind = k at hp hlex
  cases k with
  | keyword kw =>
    by_cases h1 : kw = "in"
    · subst h1
      simp only [Parse.pure_ok] at hp; obtain ⟨rfl, rfl⟩ := hp
      refine ⟨rfl, fun op w he => ?_⟩
      simp only [Option.some.injEq, Prod.mk.injEq] at he; obtain ⟨rfl, rfl⟩ := he
      exact ⟨[x], r, by simpa using hs, rfl,
        by simp (config := { decide := true }) [hk, symbol, BinOp.symbol, keywordWord],
        h.more hs (by rw [hk]; simp)⟩
    by_cases h2 : kw = "instanceof"
    · subst h2
      simp only [Parse.pure_ok] at hp; obtain ⟨rfl, rfl⟩ := hp
      refine ⟨rfl, fun op w he => ?_⟩
      simp only [Option.some.injEq, Prod.mk.injEq] at he; obtain ⟨rfl, rfl⟩ := he
      exact ⟨[x], r, by simpa using hs, rfl,
        by simp (config := { decide := true }) [hk, symbol, BinOp.symbol, keywordWord],
        h.more hs (by rw [hk]; simp)⟩
    simp [h1, h2] at hp
    obtain ⟨rfl, rfl⟩ := hp
    exact ⟨rfl, fun _ _ he => by simp at he⟩
  | punct p =>
    by_cases hg : p = ">"
    · subst hg
      simp only at hp
      rw [Parse.bind_eq (peekGreater_eq s)] at hp
      generalize hgo : greaterOf _ _ _ _ = gw at hp
      obtain ⟨sym, wd⟩ := gw
      simp only [Parse.pure_ok] at hp; obtain ⟨rfl, rfl⟩ := hp
      refine ⟨rfl, fun op w he => ?_⟩
      obtain ⟨op', hop', heq⟩ := Option.map_eq_some_iff.mp he
      simp only [Prod.mk.injEq] at heq; obtain ⟨rfl, rfl⟩ := heq
      obtain ⟨a, r', h1, h2, h3, h4⟩ := greater_inv h hs hk hgo
      exact ⟨a, r', h1, h2, by rw [ofSymbol_binOp hop']; exact h3, h4⟩
    · simp only at hp
      simp only [Parse.pure_ok] at hp; obtain ⟨rfl, rfl⟩ := hp
      refine ⟨rfl, fun op w he => ?_⟩
      obtain ⟨op', hop', heq⟩ := Option.map_eq_some_iff.mp he
      simp only [Prod.mk.injEq] at heq; obtain ⟨rfl, rfl⟩ := heq
      have hsym := ofSymbol_binOp hop'
      have hl : Lex.punctuators.contains op'.symbol = true := by
        rw [hsym]; simpa [TokenKind.ok] using hlex
      exact ⟨[x], r, by simpa using hs, rfl, by rw [symbol_binOp_punct hl (by rw [hsym]; exact hg), hsym]; simp [hk],
        h.more hs (by rw [hk]; simp)⟩
  | _ =>
    simp only [Parse.pure_ok] at hp; obtain ⟨rfl, rfl⟩ := hp
    exact ⟨rfl, fun _ _ he => by simp at he⟩

theorem symbol_assignOp_punct {op : AssignOp} (hl : Lex.punctuators.contains op.symbol = true)
    (hgt : op.symbol ≠ ">") : symbol op.symbol = [.punct op.symbol] := by
  cases op <;> simp_all (config := { decide := true }) [symbol, AssignOp.symbol,
    punctWord]

/-- `peekAssignOp` changes nothing, and it gives an operator whose tokens come first. -/
theorem peekAssignOp_inv {s s' : ParseState} {v : Option (AssignOp × Nat)} (h : Ready s)
    (hp : Parse.peekAssignOp s = .ok v s') : s' = s ∧ ∀ op w, v = some (op, w) →
      ∃ a r, s.rest = a ++ r ∧ a.length = w ∧ a.map (·.kind) = symbol op.symbol ∧ r ≠ [] := by
  obtain ⟨x, r, hs⟩ := h.cons
  have hlex : x.kind = .eof ∨ TokenKind.ok s.target x.kind = true := h.2.2.2 x (by simp [hs])
  simp only [Parse.peekAssignOp] at hp
  rw [Parse.bind_eq (Parse.peek_eq hs)] at hp
  generalize hk : x.kind = k at hp hlex
  cases k with
  | punct p =>
    by_cases hg : p = ">"
    · subst hg
      simp only at hp
      rw [Parse.bind_eq (peekGreater_eq s)] at hp
      generalize hgo : greaterOf _ _ _ _ = gw at hp
      obtain ⟨sym, wd⟩ := gw
      simp only [Parse.pure_ok] at hp; obtain ⟨rfl, rfl⟩ := hp
      refine ⟨rfl, fun op w he => ?_⟩
      obtain ⟨op', hop', heq⟩ := Option.map_eq_some_iff.mp he
      simp only [Prod.mk.injEq] at heq; obtain ⟨rfl, rfl⟩ := heq
      obtain ⟨a, r', h1, h2, h3, h4⟩ := greater_inv h hs hk hgo
      exact ⟨a, r', h1, h2, by rw [ofSymbol_assignOp hop']; exact h3, h4⟩
    · simp only at hp
      simp only [Parse.pure_ok] at hp; obtain ⟨rfl, rfl⟩ := hp
      refine ⟨rfl, fun op w he => ?_⟩
      obtain ⟨op', hop', heq⟩ := Option.map_eq_some_iff.mp he
      simp only [Prod.mk.injEq] at heq; obtain ⟨rfl, rfl⟩ := heq
      have hsym := ofSymbol_assignOp hop'
      have hl : Lex.punctuators.contains op'.symbol = true := by
        rw [hsym]; simpa [TokenKind.ok] using hlex
      exact ⟨[x], r, by simpa using hs, rfl,
        by rw [symbol_assignOp_punct hl (by rw [hsym]; exact hg), hsym]; simp [hk],
        h.more hs (by rw [hk]; simp)⟩
  | _ =>
    simp only [Parse.pure_ok] at hp; obtain ⟨rfl, rfl⟩ := hp
    exact ⟨rfl, fun _ _ he => by simp at he⟩

/-- A unary operator is the one token of its symbol. -/
theorem unaryOp_inv {t : Token} {op : UnaryOp} (h : Parse.unaryOp? t = some op) : [t.kind] = symbol op.symbol := by
  unfold Parse.unaryOp? at h
  generalize hk : t.kind = k at h
  cases k with
  | punct p =>
    by_cases h1 : p = "!"; · subst h1; simp at h; subst h; simp (config := { decide := true }) [symbol, UnaryOp.symbol, punctWord]
    by_cases h2 : p = "-"; · subst h2; simp at h; subst h; simp (config := { decide := true }) [symbol, UnaryOp.symbol, punctWord]
    by_cases h3 : p = "+"; · subst h3; simp at h; subst h; simp (config := { decide := true }) [symbol, UnaryOp.symbol, punctWord]
    by_cases h4 : p = "~"; · subst h4; simp at h; subst h; simp (config := { decide := true }) [symbol, UnaryOp.symbol, punctWord]
    simp [h1, h2, h3, h4] at h
  | keyword w =>
    by_cases h1 : w = "typeof"; · subst h1; simp at h; subst h; simp (config := { decide := true }) [symbol, UnaryOp.symbol, keywordWord]
    by_cases h2 : w = "void"; · subst h2; simp at h; subst h; simp (config := { decide := true }) [symbol, UnaryOp.symbol, keywordWord]
    simp [h1, h2] at h
  | _ => simp at h

theorem updateOp_inv {t : Token} {op : UpdateOp} (h : Parse.updateOp? t = some op) : t.kind = .punct op.symbol := by
  unfold Parse.updateOp? at h
  by_cases h1 : t.isPunct "++" = true
  · simp [h1] at h; subst h; simpa [Token.isPunct, UpdateOp.symbol] using h1
  · by_cases h2 : t.isPunct "--" = true
    · simp [h1, h2] at h; subst h; simpa [Token.isPunct, UpdateOp.symbol] using h2
    · simp [h1, h2] at h

theorem get_bind {α : Type} {f : ParseState → ParseM α} {s : ParseState} :
    ((get : ParseM ParseState) >>= f) s = f s s := by
  simp [get, getThe, MonadStateOf.get, EStateM.get, bind, EStateM.bind]

/-- The guard found no candidate closing `>` and recorded the block arrows
that its scan reached. Its source observation passes with those markers,
but its strict printed observation need not pass. -/
theorem refuseTypeArgumentLookalike_inv' {s s' : ParseState} {lt : Token}
    (h : Parse.refuseTypeArgumentLookalike lt s = .ok () s') :
    s' = { s with blockArrowProbes :=
      Parse.blockArrowProbePositions 0 (s.rest.drop 1) ++ s.blockArrowProbes } ∧
      Parse.possibleTypeArgumentClose 0 (s.rest.drop 1) = false ∧
      pendingCloseObs s'.blockArrowProbes 0 ((s'.rest.drop 1).map Token.seen) = false ∧
      scopedCloseObs s'.blockArrowProbes (s'.rest.drop 1).length 0
        ((s'.rest.drop 1).map Token.seen) = false := by
  obtain ⟨hc, hs⟩ := Parse.refuseTypeArgumentLookalike_ok_iff.mp h
  have hp : pendingCloseObs s'.blockArrowProbes 0 ((s'.rest.drop 1).map Token.seen) = false := by
    rw [hs]
    exact (pendingCloseObs_recorded 0 (s.rest.drop 1) s.blockArrowProbes).trans hc
  refine ⟨hs, hc, hp, ?_⟩
  rw [scopedCloseObs_source _ _ _ (by simp)]
  exact hp

theorem requireFeature_inv {s s' : ParseState} {t : Token} {f : Feature}
    (h : Parse.requireFeature t f s = .ok () s') : s' = s ∧ s.target.supports f = true := by
  simp only [Parse.requireFeature] at h
  rw [get_bind] at h
  by_cases hc : s.target.supports f = true
  · simp only [hc, ↓reduceIte, Parse.pure_ok] at h
    exact ⟨h.2.symm, hc⟩
  · simp only [hc] at h; exact absurd h (Parse.failAt_ne_ok _ _ _ _ _)

theorem peek_eq' (s : ParseState) : Parse.peek s = .ok (s.rest[0]?.getD s.eof) s := Parse.peekAt_rest s 0

theorem refuseArrowLookalike_inv {s s' : ParseState} (h : Parse.refuseArrowLookalike s = .ok () s') : s' = s := by
  simp only [Parse.refuseArrowLookalike] at h
  rw [Parse.bind_eq (peek_eq' s)] at h
  split at h
  · exact absurd h (Parse.failAt_ne_ok _ _ _ _ _)
  · simp only [Parse.pure_ok] at h; exact h.2.symm

theorem refuseAsyncArrowLookalike_inv {s s' : ParseState} {paren : Token} {args : List Expr}
    (h : Parse.refuseAsyncArrowLookalike paren args s = .ok () s') : s' = s := by
  simp only [Parse.refuseAsyncArrowLookalike] at h
  split at h
  · exact absurd h (failAt_bind_ne_ok _ _ _ _ _ _)
  rw [Parse.pure_bind, Parse.bind_ok] at h
  obtain ⟨_, s₁, h₁, h⟩ := h
  obtain rfl := refuseArrowLookalike_inv h₁
  rw [Parse.bind_eq (peek_eq' _)] at h
  split at h
  · exact absurd h (Parse.failAt_ne_ok _ _ _ _ _)
  · simp only [Parse.pure_ok] at h; exact h.2.symm

/-- A check that refuses or does nothing leaves the state, when it does not refuse. -/
theorem check_inv {c : Prop} [Decidable c] {t : Token} {m : String} {s s' : ParseState}
    (h : (if c then Parse.failAt t m else pure PUnit.unit) s = .ok () s') : s' = s := by
  by_cases hc : c
  · rw [if_pos hc] at h; exact absurd h (Parse.failAt_ne_ok _ _ _ _ _)
  · rw [if_neg hc] at h; simp only [Parse.pure_ok] at h; exact h.2.symm

theorem refuseSplitMember_inv {s s' : ParseState} (h : Parse.refuseSplitMember s = .ok () s') : s' = s := by
  simp only [Parse.refuseSplitMember] at h
  rw [Parse.bind_eq (peek_eq' s), Parse.bind_eq (Parse.peekAt_rest s 1)] at h
  exact check_inv h

/-! ### Lists -/

/-- Facts that a parser of list items gives for each item it reads. -/
def GivesItem {α : Type} (T : Edition) (wf : α → Bool) (tokens : α → List TokenKind)
    (afterOK : List (TokenKind × Bool) → α → Bool) (p : ParseM α) : Prop :=
  ∀ s x s', Ready s → s.target = T → p s = .ok x s' →
    Ready s' ∧ Kept s s' ∧ (∃ src, s.rest = src ++ s'.rest ∧ ScanEq (skel (src.map (·.kind))) (skel (tokens x))) ∧
      wf x = true ∧ PastObs s s' (tokens x) ∧
      (∀ after, FollowsAt none (s'.rest.map Token.seen) after s'.blockArrowProbes → afterOK after x = true)

theorem ListAfter.snoc {α : Type} {afterOK : List (TokenKind × Bool) → α → Bool} {tokens : α → List TokenKind}
    {C : List (TokenKind × Bool)} : ∀ (items : List α) (x : α),
      ListAfter afterOK tokens (sameLine (.punct "," :: tokens x) ++ C) items → afterOK C x = true →
      ListAfter afterOK tokens C (items ++ [x])
  | [], x, _, hx => by simpa [ListAfter] using hx
  | [a], x, ha, hx => by
    simp only [ListAfter] at ha
    simp only [List.cons_append, List.nil_append, ListAfter]
    exact ⟨by simpa [joined] using ha, hx⟩
  | a :: b :: rest, x, ha, hx => by
    simp only [ListAfter] at ha
    obtain ⟨ha1, ha2⟩ := ha
    have ih := ListAfter.snoc (b :: rest) x ha2 hx
    simp only [List.cons_append, ListAfter] at ih ⊢
    refine ⟨?_, ih⟩
    have hj := joined_snoc "," ((b :: rest).map tokens) (tokens x) (by simp)
    simp only [List.map_cons, List.cons_append] at hj
    simp only [List.map_cons, List.map_append, List.map_nil]
    rw [hj]
    simpa using ha1

theorem Expr.afterOKList_of {close : List (TokenKind × Bool)} :
    ∀ es : List Expr, ListAfter (fun after e => e.afterOK after) Expr.tokens close es →
      Expr.afterOKList close es = true
  | [], _ => by simp [Expr.afterOKList]
  | [e], h => by simpa [Expr.afterOKList, ListAfter] using h
  | e :: f :: rest, h => by
    simp only [ListAfter] at h
    simp only [Expr.afterOKList, Bool.and_eq_true]
    exact ⟨h.1, Expr.afterOKList_of (f :: rest) h.2⟩

theorem Property.afterOKList_of {close : List (TokenKind × Bool)} :
    ∀ ps : List Property, ListAfter (fun after q => q.afterOK after) Property.tokens close ps →
      Property.afterOKList close ps = true
  | [], _ => by simp [Property.afterOKList]
  | [q], h => by simpa [Property.afterOKList, ListAfter] using h
  | q :: f :: rest, h => by
    simp only [ListAfter] at h
    simp only [Property.afterOKList, Bool.and_eq_true]
    exact ⟨h.1, Property.afterOKList_of (f :: rest) h.2⟩

theorem skel_joined_snoc (xs : List (List TokenKind)) (y : List TokenKind) :
    skel (joined "," (xs ++ [y])) = skel (joined "," xs) ++ skel y := by
  cases xs with
  | nil => simp [joined, skel]
  | cons x xs =>
    rw [joined_snoc "," (x :: xs) y (by simp), skel_append]
    simp [skel, skelKind]

/-- What follows the items `items` of a list at `st`: the source after them is
`pre`, a trailing `,` or nothing, and then `st`'s tokens. -/
def ListAfterAt {α : Type} (afterOK : List (TokenKind × Bool) → α → Bool) (tokens : α → List TokenKind)
    (close : String) (items : List α) (st : ParseState) : Prop :=
  ∃ pre : List Token, ((items = [] ∧ pre = []) ∨ (∃ z, pre = [z] ∧ z.kind = .punct ",") ∨
      (∃ w r, st.rest = w :: r ∧ w.isPunct close = true ∧ pre = [])) ∧
    ∀ C, FollowsAt none ((pre ++ st.rest).map Token.seen) C st.blockArrowProbes → ListAfter afterOK tokens C items

/-- The loop over a list, after the items `items`, at `st`, from `s₀`. -/
def ListSoFar {α : Type} (wf : α → Bool) (tokens : α → List TokenKind) (afterOK : List (TokenKind × Bool) → α → Bool)
    (close : String) (s₀ : ParseState) (items : Array α) (st : ParseState) : Prop :=
  Ready st ∧ Kept s₀ st ∧
    (∃ src, s₀.rest = src ++ st.rest ∧ ScanEq (skel (src.map (·.kind))) (skel (joined "," (items.toList.map tokens)))) ∧
    (∀ x ∈ items.toList, wf x = true) ∧
    ((items.toList = [] ∧ PastObs s₀ st []) ∨
      (items.toList ≠ [] ∧ PastObs s₀ st (joined "," (items.toList.map tokens) ++ [.punct ","])) ∨
      (PastObs s₀ st (joined "," (items.toList.map tokens)) ∧ ∃ w r, st.rest = w :: r ∧ w.isPunct close = true)) ∧
    ListAfterAt afterOK tokens close items.toList st

/-- The printed list so far, once the next token is known. -/
theorem ListSoFar.obs {α : Type} {wf : α → Bool} {tokens : α → List TokenKind}
    {afterOK : List (TokenKind × Bool) → α → Bool} {close : String} {s₀ st : ParseState} {items : Array α}
    (h : ListSoFar wf tokens afterOK close s₀ items st) {w : Token} {r : List Token} (hs : st.rest = w :: r) :
    PastObs s₀ st (joined "," (items.toList.map tokens)) := by
  rcases h.2.2.2.2.1 with ⟨he, ho⟩ | ⟨_, ho⟩ | ⟨ho, _⟩
  · simpa [he, joined] using ho
  · exact ho.dropComma hs
  · exact ho

theorem listStep_inv {α : Type} {T : Edition} {wf : α → Bool} {tokens : α → List TokenKind}
    {afterOK : List (TokenKind × Bool) → α → Bool} {close : String} {refuse : Token → ParseM Unit} {p : ParseM α}
    (hp : GivesItem T wf tokens afterOK p) (hrefuse : ∀ t s s', refuse t s = .ok () s' → s' = s)
    {s₀ : ParseState} {items items' : Array α} {b : Bool} {st st' : ParseState} (hT : s₀.target = T)
    (hI : ListSoFar wf tokens afterOK close s₀ items st) (h : Parse.listStep close refuse p items st = .ok (items', b) st') :
    ListSoFar wf tokens afterOK close s₀ items' st' := by
  obtain ⟨hR, hK, ⟨src, hsrc, hskel⟩, hwf, hobs, hat⟩ := hI
  obtain ⟨x, r, hs⟩ := hR.cons
  simp only [Parse.listStep] at h
  rw [Parse.bind_eq (Parse.peek_eq hs)] at h
  by_cases hc : x.isPunct close = true
  · rw [if_pos hc] at h
    simp only [Parse.pure_ok, Prod.mk.injEq] at h
    obtain ⟨⟨rfl, _⟩, rfl⟩ := h
    exact ⟨hR, hK, ⟨src, hsrc, hskel⟩, hwf, hobs, hat⟩
  · rw [if_neg hc, Parse.pure_bind, Parse.bind_ok] at h
    obtain ⟨_, s₁, hr1, h⟩ := h
    obtain rfl := hrefuse _ _ _ hr1
    rw [Parse.bind_eq (show (get : ParseM ParseState) s₁ = .ok s₁ s₁ from rfl)] at h
    rw [Parse.bind_ok] at h
    obtain ⟨y, s₂, hy, h⟩ := h
    rw [Parse.diagnoseArrowDefault_ok] at h
    obtain ⟨hR₂, hK₂, ⟨ysrc, hysrc, hyskel⟩, hywf, hyobs, hyat⟩ := hp _ _ _ hR (hK.target_eq.trans hT) hy
    have hJ : PastObs s₀ s₂ (joined "," ((items.push y).toList.map tokens)) := by
      rcases hobs with ⟨he, ho⟩ | ⟨hne, ho⟩ | ⟨_, w, r', hw, hwc⟩
      · refine (ho.trans hyobs).of_eq ?_
        simp [Array.toList_push, he, joined]
      · refine (ho.trans hyobs).of_eq ?_
        rw [Array.toList_push, List.map_append, List.map_singleton,
          joined_snoc "," _ _ (by simpa using hne)]
        simp
      · rw [hs] at hw; obtain ⟨rfl, -⟩ := List.cons.inj hw; exact absurd hwc hc
    obtain ⟨z, r₂, hs₂⟩ := hR₂.cons
    rw [Parse.bind_eq (Parse.peek_eq hs₂)] at h
    have hwf' : ∀ x ∈ (items.push y).toList, wf x = true := by
      intro x' hx'
      simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hx'
      rcases hx' with hx' | rfl
      · exact hwf x' hx'
      · exact hywf
    -- What follows the item is what follows `st₃`, the state after any `,`.
    have hdone : ∀ (c : List Token) (st₃ : ParseState), s₂.rest = c ++ st₃.rest → skel (c.map (·.kind)) = [] →
        Ready st₃ → Kept s₂ st₃ →
        (items.push y).toList ≠ [] ∧ PastObs s₀ st₃ (joined "," ((items.push y).toList.map tokens) ++ [.punct ","]) ∨
          (PastObs s₀ st₃ (joined "," ((items.push y).toList.map tokens)) ∧
            ∃ w r, st₃.rest = w :: r ∧ w.isPunct close = true) →
        ((∃ z, c = [z] ∧ z.kind = .punct ",") ∨ (∃ w r, st₃.rest = w :: r ∧ w.isPunct close = true ∧ c = [])) →
        ListSoFar wf tokens afterOK close s₀ (items.push y) st₃ := by
      intro c st₃ hc3 hcs hR₃ hK₃ hO hpre
      have hst : s₁.rest = ysrc ++ c ++ st₃.rest := by rw [hysrc, hc3, List.append_assoc]
      refine ⟨hR₃, hK.trans (hK₂.trans hK₃), ⟨src ++ ysrc ++ c, ?_, ?_⟩, hwf', .inr hO,
        ⟨c, .inr hpre, fun C hC => ?_⟩⟩
      · rw [hsrc, hst]; simp
      · rw [Array.toList_push]
        simp only [List.map_append, List.map_cons, List.map_nil]
        rw [skel_joined_snoc]
        simpa only [skel_append, hcs, List.append_nil] using hskel.append hyskel
      · have h2 : FollowsAt none (s₂.rest.map Token.seen) C s₂.blockArrowProbes := by
          rw [hc3]
          exact hC.restrict_pending hK₃.probes_mono
        obtain ⟨pre, hpre0, hpa⟩ := hat
        rcases hpre0 with ⟨he, rfl⟩ | ⟨z, rfl, hzk⟩ | ⟨w, r', hw, hwc, rfl⟩
        · rw [Array.toList_push, he]; simpa [ListAfter] using hyat C h2
        · have hy' := hyobs.pending.step hysrc
          have hzstep := PendingStep.sameLine (initial := s₁.blockArrowProbes)
            (rest := ysrc.map Token.seen ++ s₂.rest.map Token.seen)
            (a := [z.seen]) (fun _ hp => hp) (by simp [Token.seen, hzk])
          have hab := hzstep.append hy'
          have h1 : FollowsAt none (([z] ++ s₁.rest).map Token.seen)
              (sameLine (.punct "," :: tokens y) ++ C) s₁.blockArrowProbes := by
            rw [hysrc, ← List.append_assoc, List.map_append]
            exact h2.prefix_scan (p := [z] ++ ysrc) (p' := .punct "," :: tokens y)
              (by simpa [skel, skelKind, hzk] using hyskel) (by simp)
              (by simpa [sameLine, Token.seen, hzk] using hab) (.inl rfl) none
          rw [Array.toList_push]
          exact ListAfter.snoc _ y (hpa _ h1) (hyat C h2)
        · rw [hs] at hw; obtain ⟨rfl, -⟩ := List.cons.inj hw; exact absurd hwc hc
    by_cases hz : z.isPunct "," = true
    · have hzk : z.kind = .punct "," := by simpa [Token.isPunct] using hz
      have hne : z.kind ≠ .eof := by rw [hzk]; simp
      rw [if_pos hz, Parse.bind_eq (Parse.discard_eq (advance_past hR₂ hs₂ hne))] at h
      simp only [Parse.pure_ok, Prod.mk.injEq] at h
      obtain ⟨⟨rfl, _⟩, rfl⟩ := h
      exact hdone [z] _ (by simpa using hs₂) (by simp [hzk, skel, skelKind]) (hR₂.past hs₂ (hR₂.more hs₂ hne))
        (Kept.past _ _ _) (.inl ⟨by simp, hJ.trans ((PastObs.tok hs₂).of_eq (by rw [hzk]))⟩)
        (.inl ⟨z, rfl, hzk⟩)
    · rw [if_neg hz] at h
      by_cases hz2 : (!z.isPunct close) = true
      · rw [if_pos hz2] at h; exact absurd h (unexpected_bind_ne_ok _ _ _ _ _ _)
      · rw [if_neg hz2, Parse.pure_bind] at h
        simp only [Parse.pure_ok, Prod.mk.injEq] at h
        obtain ⟨⟨rfl, _⟩, rfl⟩ := h
        exact hdone [] s₂ (by simp) (by simp [skel]) hR₂ (Kept.refl _)
          (.inr ⟨hJ, z, r₂, hs₂, by simpa using hz2⟩)
          (.inr ⟨z, r₂, hs₂, by simpa using hz2, rfl⟩)

/-! ### Levels -/

theorem wfAt_lhs_of_primary {T : Edition} : ∀ {e : Expr}, e.wfAt T .primary = true → e.wfAt T .lhs = true := by
  intro e h; cases e <;> simp_all [Expr.wfAt]

theorem wfAt_postfix_of_lhs {T : Edition} : ∀ {e : Expr}, e.wfAt T .lhs = true → e.wfAt T .postfix = true := by
  intro e h; cases e <;> simp_all [Expr.wfAt]

theorem wfAt_unary_of_postfix {T : Edition} : ∀ {e : Expr}, e.wfAt T .postfix = true → e.wfAt T .unary = true := by
  intro e h; cases e <;> simp_all [Expr.wfAt]

theorem wfAt_bin_of_unary {T : Edition} {m : Nat} : ∀ {e : Expr}, e.wfAt T .unary = true → e.wfAt T (.bin m) = true := by
  intro e h; cases e <;> simp_all [Expr.wfAt]

/-- A binary node that `parseBinary` reads from precedence `m` it also reads
from any lower precedence. -/
theorem wfAt_bin_mono {T : Edition} {m m' : Nat} (hm : m' ≤ m) :
    ∀ {e : Expr}, e.wfAt T (.bin m) = true → e.wfAt T (.bin m') = true
  | .binary sp op l r, h => by
    simp only [Expr.wfAt, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
    obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
    exact ⟨⟨⟨⟨⟨⟨by omega, h2⟩, wfAt_bin_mono hm h3⟩, h4⟩, h5⟩, h6⟩, h7⟩
  | .asConst sp e, h => by
    simp only [Expr.wfAt, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
    exact ⟨⟨by omega, wfAt_bin_mono hm h.1.2⟩, h.2⟩
  | .satisfies sp e t, h => by
    simp only [Expr.wfAt, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
    exact ⟨⟨⟨by omega, wfAt_bin_mono hm h.1.1.2⟩, h.1.2⟩, h.2⟩
  | .regexp .., h | .ident .., h | .number .., h | .bigint .., h | .string .., h | .bool .., h | .null _, h | .array .., h
  | .object .., h | .paren .., h | .member .., h | .optMember .., h | .index .., h | .optIndex .., h | .call .., h
  | .unary .., h | .prefix .., h | .postfix .., h | .cond .., h | .assign .., h | .arrow .., h
  | .new .., h | .spread .., h | .this .., h | .arrowBlock .., h => by simp_all [Expr.wfAt]

theorem wfAt_cond_of_bin {T : Edition} {m : Nat} : ∀ {e : Expr}, e.wfAt T (.bin m) = true → e.wfAt T .cond = true := by
  intro e h
  have h0 := wfAt_bin_mono (Nat.zero_le m) h
  cases e <;> simp_all [Expr.wfAt]

theorem wfAt_assign_of_cond {T : Edition} : ∀ {e : Expr}, e.wfAt T .cond = true → e.wfAt T .assign = true := by
  intro e h; cases e <;> simp_all [Expr.wfAt]

/-! ### What the expression parser gives -/

theorem wordsOK_enclose {T : Edition} {o c : String} {items : List (List Word)}
    (ho : Lex.punctuators.contains o = true) (hc : Lex.punctuators.contains c = true)
    (h : ∀ x ∈ items, WordsOK T x) : WordsOK T (enclose o c items) := by
  simp only [enclose]
  exact WordsOK.cons (ok_punct ho) ((WordsOK.separated (sep := ",") (by decide) items h).append (WordsOK.word (ok_punct hc)))

theorem wordsOK_callBreak {T : Edition} (c : Expr) : WordsOK T (callBreak c) := by
  unfold callBreak; split
  · exact WordsOK.word (by simp [lineBreak, Word.ok])
  · exact WordsOK.nil

theorem Expr.wordsOK_of {T : Edition} {es : List Expr} (h : ∀ e ∈ es, WordsOK T e.words) :
    ∀ x ∈ Expr.wordsOf es, WordsOK T x := by
  intro x hx
  rw [Expr.wordsOf_eq] at hx
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
  exact h e he

theorem Property.wordsOK_of {T : Edition} {ps : List Property} (h : ∀ q ∈ ps, WordsOK T q.words) :
    ∀ x ∈ Property.wordsOf ps, WordsOK T x := by
  intro x hx
  rw [Property.wordsOf_eq] at hx
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
  exact h q hq

theorem callbackTokenLines_flatten (ls : List Line) :
    (ls.flatMap (fun line => line.2 ++ callbackGap line.2)).flatten =
      (ls.map (fun line => line.2.flatten)).flatten := by
  simpa only [List.flatMap_map, Function.comp_def, List.flatMap, List.map_map] using
    callbackLines_flatten (ls.map Prod.snd)

attribute [local simp] joinWordLines_flatten callbackLines_flatten callbackTokenLines_flatten
  Stmt.lines Stmt.linesOf Stmt.clauseLines
  Stmt.lines_words Stmt.linesOf_words Stmt.clauseLines_words
  Stmt.blockWords Stmt.blockWordsOf Stmt.clauseBlockWords VarDecl.words clauseHead
  Function.comp_def List.flatMap_map callbackGap_flatten
  forInitWords optWords Stmt.linesOf_append Stmt.clauseLines_append

/-- The printed words of a statement end in `;` or `}`. -/
theorem Stmt.blockWords_getLast : ∀ s : Stmt,
    s.blockWords.flatten.getLast? = some (.punct ";") ∨ s.blockWords.flatten.getLast? = some (.punct "}")
  | .varDecl _ ⟨_, _, _, none⟩ | .varDecl _ ⟨_, _, _, some _⟩ | .destructure .. | .objectDestructure .. | .exprStmt .. | .returnStmt _ none
  | .returnStmt _ (some _) | .breakStmt _ | .continueStmt _ | .empty _ | .throwStmt .. | .block ..
  | .switchStmt .. => by
    simp [Stmt.blockWords, punctWord, List.getLast?_cons, List.getLast?_append]
  | .forStmt _ i t u e => by
    rcases Stmt.blockWords_getLast e with h | h
    all_goals rcases i with _ | ⟨_, _, _, _ | _⟩ <;> rcases t with _ | _ <;> rcases u with _ | _ <;>
      simp_all [Stmt.blockWords, forInitWords, optWords, punctWord, keywordWord, identWord,
        List.getLast?_cons, List.getLast?_append]
  | .ifStmt _ _ t none => by
    rcases Stmt.blockWords_getLast t with h | h <;>
      simp_all [Stmt.blockWords, List.getLast?_append]
  | .ifStmt _ _ _ (some e) | .forOfStmt _ _ _ _ e | .forOfPattern _ _ _ _ e
  | .whileStmt _ _ e | .tryCatch _ _ _ e | .funDecl _ _ _ _ _ e => by
    rcases Stmt.blockWords_getLast e with h | h <;>
      simp_all [Stmt.blockWords, List.getLast?_append]

/-- `import` ends the printed tokens of an expression only as a member name,
after `.` or `?.`. -/
theorem Expr.endsOK : ∀ e : Expr, EndsOK e.tokens
  | .ident _ n => .of_getLast (by simp [Expr.tokens, Expr.words, identWord])
  | .number .. | .bigint .. | .string .. | .regexp .. =>
    .of_getLast (by simp [Expr.tokens, Expr.words])
  | .bool _ b => .of_getLast (by cases b <;> simp [Expr.tokens, Expr.words, keywordWord])
  | .null _ | .this _ => .of_getLast (by simp [Expr.tokens, Expr.words, keywordWord])
  | .array _ es => by refine .of_getLast ?_; simp [Expr.tokens_array, List.getLast?_append, List.getLast?_cons]
  | .object _ ps => by refine .of_getLast ?_; simp [Expr.tokens_object, List.getLast?_append, List.getLast?_cons]
  | .paren _ i => by refine .of_getLast ?_; simp [Expr.tokens_paren, List.getLast?_append, List.getLast?_cons]
  | .call _ c as => by refine .of_getLast ?_; simp [Expr.tokens_call, List.getLast?_append, List.getLast?_cons]
  | .new _ c ts as => by refine .of_getLast ?_; simp [Expr.tokens_new, List.getLast?_append, List.getLast?_cons]
  | .index _ o i => by refine .of_getLast ?_; simp [Expr.tokens_index, List.getLast?_append, List.getLast?_cons]
  | .optIndex _ o i => by refine .of_getLast ?_; simp [Expr.tokens_optIndex, List.getLast?_append, List.getLast?_cons]
  | .postfix _ op a => by refine .of_getLast ?_; simp [Expr.tokens_postfix, List.getLast?_append, List.getLast?_cons]
  | .member _ o n => by rw [Expr.tokens_member]; exact .of_word (.inl rfl) n
  | .optMember _ o n => by rw [Expr.tokens_optMember]; exact .of_word (.inr rfl) n
  | .asConst _ l => by
    rw [Expr.tokens_asConst]; exact .of_getLast (by simp)
  | .satisfies _ l t => by
    rw [Expr.tokens_satisfies]; refine .of_getLast ?_
    have := TypeExpr.getLast_ne_import t
    simp only [List.getLast?_append, List.getLast?_cons]
    cases h : t.tokens.getLast? <;> simp_all
  | .unary _ op a => by rw [Expr.tokens_unary]; exact (Expr.endsOK a).append _ (Expr.tokens_ne_nil a)
  | .prefix _ op a => by
    rw [Expr.tokens_prefix, ← List.singleton_append]; exact (Expr.endsOK a).append _ (Expr.tokens_ne_nil a)
  | .binary _ op l r => by rw [Expr.tokens_binary]; exact (Expr.endsOK r).append _ (Expr.tokens_ne_nil r)
  | .assign _ op l r => by rw [Expr.tokens_assign]; exact (Expr.endsOK r).append _ (Expr.tokens_ne_nil r)
  | .cond _ t a b => by
    rw [Expr.tokens_cond, ← List.singleton_append (x := TokenKind.punct ":"), ← List.append_assoc]
    exact (Expr.endsOK b).append _ (Expr.tokens_ne_nil b)
  | .arrow _ ps params b => by
    rw [Expr.tokens_arrow, ← List.singleton_append, ← List.append_assoc]
    exact (Expr.endsOK b).append _ (Expr.tokens_ne_nil b)
  | .arrowBlock _ ps params b => by
    rw [Expr.tokens_arrowBlock]; refine .of_getLast ?_
    rcases Stmt.blockWords_getLast b with h | h <;>
      simp_all [List.getLast?_append, List.getLast?_cons]
  | .spread _ a => by
    simp only [Expr.tokens, Expr.words, punctWord, List.flatten_cons]
    rw [← List.singleton_append]
    exact (Expr.endsOK a).append _ (Expr.tokens_ne_nil a)

/-- What the parser gave when it read `e` from `s` to `s'` at `level`: the
state is still ready; the tokens it read have the skeleton and the first
token of `e`'s printed tokens; `e` is well formed at `level`; and the
parser's checks hold for every printed context that follows the source
context. -/
structure GaveE (T : Edition) (level : Level) (s : ParseState) (e : Expr) (s' : ParseState) : Prop where
  ready : Ready s'
  kept : Kept s s'
  tokens : ∃ src, s.rest = src ++ s'.rest ∧ ScanEq (skel (src.map (·.kind))) (skel e.tokens) ∧
    (src.map (·.kind)).head? = e.tokens.head?
  wf : e.wfAt T level = true
  ok : WordsOK T e.words
  obs : PastObs s s' e.tokens
  /-- The parser's checks hold for every printed context that follows the
  source context, given the close scan's follow fact at `e`'s last token. -/
  afterAt : ∀ after, FollowsAt e.tokens.getLast? (s'.rest.map Token.seen) after s'.blockArrowProbes →
    e.afterOK after = true

/-- `FollowsAt` for the tokens `p'` printed between a node and the tokens
after it, read from `src` in the source. -/
theorem FollowsAt.past {last : Option TokenKind} {after : List (TokenKind × Bool)} {s₁ s' : ParseState}
    {src : List Token} {p' : List TokenKind}
    (h : FollowsAt last (s'.rest.map Token.seen) after s'.blockArrowProbes)
    (hst : s₁.rest = src ++ s'.rest) (hs : ScanEq (skel (src.map (·.kind))) (skel p'))
    (hh : p'.head? ≠ some (.punct "{")) (ho : PastObs s₁ s' p')
    (hl : last = none ∨ (p'.getLast? = last ∧ EndsOK p')) (last' : Option TokenKind) :
    FollowsAt last' (s₁.rest.map Token.seen) (sameLine p' ++ after) s₁.blockArrowProbes := by
  refine ⟨?_, h.2.past ho.pending hl last'⟩
  rw [hst, List.map_append]
  exact h.1.prefix_scan hs hh

/-- The last token of `b ++ e.tokens` is the last token of `e`. -/
theorem getLast_expr (b : List TokenKind) (e : Expr) : (b ++ e.tokens).getLast? = e.tokens.getLast? := by
  obtain ⟨xs, x, h⟩ := (List.eq_nil_or_concat e.tokens).resolve_left (Expr.tokens_ne_nil e)
  rw [h]; simp

/-- The tokens `a ++ e.tokens` at the end of a node's tokens `b ++ (a ++ e.tokens)`
end where the node does, and end in `import` only after `.` or `?.`. -/
theorem lastOK_expr (b a : List TokenKind) (e : Expr) :
    (b ++ (a ++ e.tokens)).getLast? = none ∨
      ((a ++ e.tokens).getLast? = (b ++ (a ++ e.tokens)).getLast? ∧ EndsOK (a ++ e.tokens)) := by
  right
  exact ⟨by rw [← List.append_assoc b, getLast_expr, getLast_expr], (Expr.endsOK e).append _ (Expr.tokens_ne_nil e)⟩

/-- `lastOK_expr` for tokens `p'` that end in `e`'s tokens. -/
theorem lastOK_of {p' : List TokenKind} (e : Expr) (a : List TokenKind) (h : p' = a ++ e.tokens) :
    e.tokens.getLast? = none ∨ (p'.getLast? = e.tokens.getLast? ∧ EndsOK p') :=
  h ▸ .inr ⟨getLast_expr a e, (Expr.endsOK e).append _ (Expr.tokens_ne_nil e)⟩

theorem EndsOK.of_append {pre p : List TokenKind} (h : EndsOK (pre ++ p))
    (hp : p.head? ≠ some (.keyword "import")) : EndsOK p := by
  intro q hq
  have h' := h (pre ++ q) (by rw [hq, List.append_assoc])
  cases q with
  | nil => subst hq; simp at hp
  | cons k q => simpa [List.getLast?_append, List.getLast?_cons] using h'

/-- The tokens `p'` at the end of a node `w`, which do not start with `import`,
end where `w` does and end in `import` only after `.` or `?.`. -/
theorem lastOK_node (w : Expr) (pre p' : List TokenKind) (h : w.tokens = pre ++ p') (hp : p' ≠ [])
    (hi : p'.head? ≠ some (.keyword "import")) :
    w.tokens.getLast? = none ∨ (p'.getLast? = w.tokens.getLast? ∧ EndsOK p') := by
  right
  refine ⟨?_, EndsOK.of_append (h ▸ Expr.endsOK w) hi⟩
  obtain ⟨xs, x, rfl⟩ := (List.eq_nil_or_concat p').resolve_left hp
  rw [h]; simp

/-- A node whose tokens end in `e`'s ends where `e` does. -/
theorem FollowsAt.of_tail {l : List TokenKind} {rest after : List (TokenKind × Bool)} (e : Expr)
    (a : List TokenKind) {pending : List Nat} (h : FollowsAt l.getLast? rest after pending)
    (hl : l = a ++ e.tokens) : FollowsAt e.tokens.getLast? rest after pending := by
  rw [hl, getLast_expr] at h; exact h

def GivesE (T : Edition) (level : Level) (p : ParseM Expr) : Prop :=
  ∀ s e s', Ready s → s.target = T → p s = .ok e s' → GaveE T level s e s'

theorem GaveE.lift {T : Edition} {l l' : Level} {s s' : ParseState} {e : Expr} (h : GaveE T l s e s')
    (hw : e.wfAt T l = true → e.wfAt T l' = true) : GaveE T l' s e s' :=
  ⟨h.ready, h.kept, h.tokens, hw h.wf, h.ok, h.obs, h.afterAt⟩

/-- The first token of `src ++ x`, when `src` has the first token of `ks`. -/
theorem head_append2 {src x : List Token} {ks y : List TokenKind} (hks : ks ≠ [])
    (h : (src.map (·.kind)).head? = ks.head?) : ((src ++ x).map (·.kind)).head? = (ks ++ y).head? := by
  cases ks with
  | nil => exact absurd rfl hks
  | cons k ks => cases src with
    | nil => simp at h
    | cons t src => simpa using h

theorem head_append_ne {a b : List TokenKind} {k : TokenKind} (ha : a.head? ≠ some k) (hne : a ≠ []) :
    (a ++ b).head? ≠ some k := by
  cases a with
  | nil => exact absurd rfl hne
  | cons x a => simpa using ha

theorem parseExpression_gives {T : Edition} {f : Nat} (hA : GivesE T .assign (Parse.parseAssign blk f)) :
    GivesE T .assign (Parse.parseExpression blk (f + 1)) := by
  intro s e s' hR hT h
  simp only [Parse.parseExpression] at h
  rw [Parse.bind_ok] at h
  obtain ⟨x, s₁, hx, h⟩ := h
  have hg := hA _ _ _ hR hT hx
  obtain ⟨y, r, hs⟩ := hg.ready.cons
  rw [Parse.bind_eq (Parse.peek_eq hs)] at h
  by_cases hc : y.isPunct "," = true
  · rw [if_pos hc] at h; exact absurd h (failAt_bind_ne_ok _ _ _ _ _ _)
  · rw [if_neg hc, Parse.pure_bind] at h
    simp only [Parse.pure_ok] at h; obtain ⟨rfl, rfl⟩ := h
    exact hg

theorem symbol_assignOp_head (op : AssignOp) : (symbol op.symbol).head? ≠ some (.punct "{") := by
  cases op <;> simp (config := { decide := true }) [symbol, AssignOp.symbol, punctWord]

theorem symbol_binOp_head (op : BinOp) : (symbol op.symbol).head? ≠ some (.punct "{") := by
  cases op <;> simp (config := { decide := true }) [symbol, BinOp.symbol, punctWord,
    keywordWord]

/-- The rest of `parseAssign` after its operator: the value, and the node. -/
theorem assign_tail {T : Edition} {f : Nat} (hA : GivesE T .assign (Parse.parseAssign blk f))
    {s s₁ s' : ParseState} {lhs e : Expr} {op : AssignOp} {w : Nat} {start : Pos}
    (hT : s.target = T) (gl : GaveE T .cond s lhs s₁)
    (hop : ∃ a r, s₁.rest = a ++ r ∧ a.length = w ∧ a.map (·.kind) = symbol op.symbol ∧ r ≠ [])
    (hsimple : lhs.isSimpleTarget = true) (hallow : op.allowedIn T = true)
    (h : (Parse.skip w >>= fun _ => Parse.parseAssign blk f >>= fun value =>
      Parse.spanFrom start >>= fun sp => pure (Expr.assign sp op lhs value)) s₁ = .ok e s') :
    GaveE T .assign s e s' := by
  obtain ⟨a, r, ha, rfl, hk, hr⟩ := hop
  rw [Parse.bind_ok] at h
  obtain ⟨_, s₂, hsk, h⟩ := h
  obtain ⟨hs₂, hR₂, hK₂⟩ := skip_inv gl.ready ha hr hsk
  rw [Parse.bind_ok] at h
  obtain ⟨value, s₃, hv, h⟩ := h
  have gv := hA _ _ _ hR₂ (by rw [hK₂.target_eq, gl.kept.target_eq, hT]) hv
  rw [Parse.bind_eq (Parse.spanFrom_eq _ _)] at h
  simp only [Parse.pure_ok] at h; obtain ⟨rfl, rfl⟩ := h
  obtain ⟨lsrc, hl1, hl2, hl3⟩ := gl.tokens
  obtain ⟨vsrc, hv1, hv2, _⟩ := gv.tokens
  have hst : s₁.rest = a ++ vsrc ++ s₃.rest := by rw [ha, ← hs₂, hv1, List.append_assoc]
  have hOpObs : PastObs s₁ s₂ (symbol op.symbol) := by
    refine (PastObs.of_rest (by rw [ha, hs₂]) hK₂.probes_mono ?_).of_eq hk
    intro t ht he
    have hm : .punct "=>" ∈ a.map (·.kind) := List.mem_map.mpr ⟨t, ht, he⟩
    rw [hk] at hm
    cases op <;> simp (config := { decide := true }) [symbol, AssignOp.symbol, punctWord] at hm
  refine ⟨gv.ready, gl.kept.trans (hK₂.trans gv.kept), ⟨lsrc ++ a ++ vsrc, ?_, ?_, ?_⟩, ?_,
    by simpa [Expr.words] using gl.ok.append (WordsOK.cons (assignOp_ok T op) gv.ok),
    ((gl.obs.trans hOpObs).trans gv.obs).of_eq
      (by simp [Expr.tokens_assign]), ?_⟩
  · rw [hl1, hst]; simp
  · rw [Expr.tokens_assign, List.append_assoc]
    simp only [List.map_append, skel_append, hk, List.append_assoc]
    scan_congr
  · rw [Expr.tokens_assign, List.append_assoc, List.append_assoc]; exact head_append2 (Expr.tokens_ne_nil lhs) hl3
  · simp only [Expr.wfAt, Bool.and_eq_true]
    exact ⟨⟨⟨gl.wf, hsimple⟩, hallow⟩, gv.wf⟩
  · intro after hf
    rw [Expr.tokens_assign, List.append_assoc] at hf
    simp only [Expr.afterOK, Bool.and_eq_true]
    refine ⟨gl.afterAt _ ?_, gv.afterAt _ (hf.of_tail value (lhs.tokens ++ symbol op.symbol) (by simp))⟩
    exact hf.past (src := a ++ vsrc) (by rw [hst, List.append_assoc])
      (by simp only [List.map_append, skel_append, hk]; scan_congr)
      (head_append_ne (symbol_assignOp_head op) (List.ne_nil_of_length_pos (length_symbol_assignOp op)))
      (hOpObs.trans gv.obs) (lastOK_expr _ _ _) _

theorem parseAssign_gives {T : Edition} {f : Nat} (hA : GivesE T .assign (Parse.parseAssign blk f))
    (hC : GivesE T .cond (Parse.parseConditional blk f)) (hW : GivesE T .assign (Parse.parseArrow blk f)) :
    GivesE T .assign (Parse.parseAssign blk (f + 1)) := by
  intro s e s' hR hT h
  obtain ⟨x, r, hs⟩ := hR.cons
  simp only [Parse.parseAssign] at h
  rw [Parse.bind_eq (show (get : ParseM ParseState) s = .ok s s from rfl)] at h
  rw [Parse.bind_eq (Parse.startsArrow_eq s)] at h
  cases harr : Parse.arrowStart (s.rest.map (·.kind)) with
  | true =>
    simp only [harr, ↓reduceIte] at h
    rw [Parse.bind_ok] at h
    obtain ⟨e', s₁, he, h⟩ := h
    simp only [Parse.pure_ok] at h; obtain ⟨rfl, rfl⟩ := h
    exact hW _ _ _ hR hT he
  | false =>
  simp only [harr, Bool.false_eq_true, ↓reduceIte] at h
  rw [Parse.pure_bind] at h
  rw [Parse.bind_eq (Parse.peek_eq hs), Parse.bind_ok] at h
  obtain ⟨lhs, s₁, hl, h⟩ := h
  have gl := hC _ _ _ hR hT hl
  obtain ⟨y, r₁, hs₁⟩ := gl.ready.cons
  rw [Parse.bind_eq (Parse.peek_eq hs₁)] at h
  by_cases harrow : y.isPunct "=>" = true
  · rw [if_pos harrow, Parse.bind_ok] at h
    obtain ⟨_, _, hf, -⟩ := h
    rw [Parse.diagnoseArrowDefault_ok] at hf
    exact absurd hf (Parse.failAt_ne_ok _ _ _ _ _)
  rw [if_neg harrow, Parse.pure_bind, Parse.bind_ok] at h
  obtain ⟨v, s₂, hv, h⟩ := h
  have hT₁ : s₁.target = T := gl.kept.target_eq.trans hT
  obtain ⟨rfl, hop⟩ := peekAssignOp_inv gl.ready hv
  cases v with
  | none =>
    simp only [Parse.pure_ok] at h; obtain ⟨rfl, rfl⟩ := h
    exact gl.lift wfAt_assign_of_cond
  | some pw =>
    obtain ⟨op, w⟩ := pw
    have hop' := hop op w rfl
    simp only at h
    by_cases hsimple : lhs.isSimpleTarget = true
    · rw [if_pos hsimple, Parse.pure_bind] at h
      cases op <;> simp only at h <;> first
        | (rw [Parse.bind_ok] at h
           obtain ⟨_, s₃, hf, h⟩ := h
           obtain ⟨rfl, hsup⟩ := requireFeature_inv hf
           exact assign_tail hA hT gl hop' hsimple (by simpa [AssignOp.allowedIn, hT₁] using hsup) h)
        | (rw [Parse.pure_bind] at h
           exact assign_tail hA hT gl hop' hsimple (by simp [AssignOp.allowedIn]) h)
    · rw [if_neg hsimple] at h; exact absurd h (failAt_bind_ne_ok _ _ _ _ _ _)

/-- No binary operator of precedence `m` or more comes next. -/
def StopsBin (m : Nat) (s : ParseState) : Prop :=
  (∀ v s', Parse.peekBinaryOp s = .ok v s' → ∀ op w, v = some (op, w) → op.precedence < m) ∧
    ∀ x r, s.rest = x :: r → Parse.isTypeOperator x = true → BinOp.lt.precedence < m

/-- When `e` ends in `as const` or `satisfies T`, the next token is none of
`Parse.typeEnders`, which the parser refuses there. -/
def TypeStop (e : Expr) (s : ParseState) : Prop :=
  e.endsInType = true → ∀ x r, s.rest = x :: r → ∀ p, x.kind = .punct p → p ∉ Parse.typeEnders

def GivesBin (T : Edition) (m : Nat) (p : ParseM Expr) : Prop :=
  ∀ s e s', Ready s → s.target = T → p s = .ok e s' → GaveE T (.bin m) s e s' ∧ StopsBin m s' ∧ TypeStop e s'

theorem skel_cons (k : TokenKind) (l : List TokenKind) :
    skel (k :: l) = if skelKind k then k :: skel l else skel l := by
  simp only [skel, List.filter_cons]

theorem parseConditional_gives {T : Edition} {f : Nat} (hA : GivesE T .assign (Parse.parseAssign blk f))
    (hB : GivesBin T 0 (Parse.parseBinary blk f 0)) : GivesE T .cond (Parse.parseConditional blk (f + 1)) := by
  intro s e s' hR hT h
  obtain ⟨x, r, hs⟩ := hR.cons
  simp only [Parse.parseConditional] at h
  rw [Parse.bind_eq (Parse.peek_eq hs), Parse.bind_ok] at h
  obtain ⟨test, s₁, ht, h⟩ := h
  have gt := (hB _ _ _ hR hT ht).1
  have hts := (hB _ _ _ hR hT ht).2.2
  obtain ⟨q, r₁, hs₁⟩ := gt.ready.cons
  rw [Parse.bind_eq (Parse.peek_eq hs₁)] at h
  by_cases hq : q.isPunct "?" = true
  · rw [if_neg (by simp [hq]), Parse.pure_bind] at h
    have hqk : q.kind = .punct "?" := by simpa [Token.isPunct] using hq
    have hne : q.kind ≠ .eof := by rw [hqk]; simp
    have hR₂ := gt.ready.past hs₁ (gt.ready.more hs₁ hne)
    rw [Parse.bind_eq (Parse.discard_eq (advance_past gt.ready hs₁ hne)), Parse.bind_ok] at h
    obtain ⟨a, s₂, ha, h⟩ := h
    have ga := hA _ _ _ hR₂ (by rw [Kept.past _ _ _ |>.target_eq, gt.kept.target_eq, hT]) ha
    rw [Parse.bind_ok] at h
    obtain ⟨c, s₃, hc, h⟩ := h
    obtain ⟨hck, r₃, hs₃, rfl, hR₃⟩ := expectPunct_inv ga.ready hc
    rw [Parse.bind_ok] at h
    obtain ⟨b, s₄, hb, h⟩ := h
    have gb := hA _ _ _ hR₃ (by
      rw [show (past s₂ c r₃).target = s₂.target from rfl, ga.kept.target_eq, (Kept.past _ _ _).target_eq,
        gt.kept.target_eq, hT]) hb
    rw [Parse.bind_eq (Parse.spanFrom_eq _ _)] at h
    simp only [Parse.pure_ok] at h; obtain ⟨rfl, rfl⟩ := h
    obtain ⟨tsrc, ht1, ht2, ht3⟩ := gt.tokens
    obtain ⟨asrc, ha1, ha2, _⟩ := ga.tokens
    obtain ⟨bsrc, hb1, hb2, _⟩ := gb.tokens
    have hr₁ : r₁ = asrc ++ c :: bsrc ++ s₄.rest := by
      have h1 : (past (past s q r₁) q r₁).rest = r₁ := rfl
      simp only at ha1 hb1
      rw [ha1, hs₃, hb1]; simp
    refine ⟨gb.ready, gt.kept.trans ((Kept.past _ _ _).trans (ga.kept.trans ((Kept.past _ _ _).trans gb.kept))),
      ⟨tsrc ++ q :: asrc ++ c :: bsrc, ?_, ?_, ?_⟩, ?_,
      by simpa [Expr.words, punctWord, List.append_assoc] using gt.ok.append (WordsOK.cons (ok_punct (p := "?") (by decide))
        (ga.ok.append (WordsOK.cons (ok_punct (p := ":") (by decide)) gb.ok))),
      ((((gt.obs.trans (PastObs.tok hs₁)).trans ga.obs).trans (PastObs.tok hs₃)).trans gb.obs).of_eq
        (by simp [Expr.tokens_cond, hqk, hck]), ?_⟩
    · rw [ht1, hs₁, hr₁]; simp
    · rw [Expr.tokens_cond, List.append_assoc]
      simp (config := { decide := true }) only [List.map_append, List.map_cons, skel_append, skel_cons,
        hqk, hck, ↓reduceIte, List.append_assoc]
      scan_congr
    · rw [Expr.tokens_cond, List.append_assoc, List.append_assoc]; exact head_append2 (Expr.tokens_ne_nil test) ht3
    · simp only [Expr.wfAt, Bool.and_eq_true]
      refine ⟨⟨⟨gt.wf, ga.wf⟩, gb.wf⟩, ?_⟩
      cases hte : test.endsInType
      · rfl
      · exact absurd (by decide : "?" ∈ Parse.typeEnders) (hts hte q r₁ hs₁ "?" hqk)
    · intro after hf
      have hfb := hf.of_tail b (test.tokens ++ .punct "?" :: a.tokens ++ [.punct ":"]) (by simp [Expr.tokens_cond])
      simp only [Expr.afterOK, Bool.and_eq_true]
      refine ⟨⟨gt.afterAt _ ?_, ga.afterAt _ ?_⟩, gb.afterAt _ hfb⟩
      · exact hfb.past (src := q :: asrc ++ c :: bsrc) (by rw [hs₁, hr₁]; simp)
          (by simp (config := { decide := true }) only [List.map_append, List.map_cons, skel_append, skel_cons,
            hqk, hck, ↓reduceIte]; scan_congr) (by simp)
          (((((PastObs.tok hs₁).trans ga.obs).trans (PastObs.tok hs₃)).trans gb.obs).of_eq (by simp [hqk, hck]))
          (lastOK_of b (.punct "?" :: a.tokens ++ [.punct ":"]) (by simp)) _
      · exact hfb.past (src := c :: bsrc) (by rw [hs₃, show r₃ = bsrc ++ s₄.rest from hb1]; rfl)
          (by simp (config := { decide := true }) only [List.map_cons, skel_cons, hck, ↓reduceIte]; scan_congr)
          (by simp) (((PastObs.tok hs₃).trans gb.obs).of_eq (by simp [hck]))
          (lastOK_of b [.punct ":"] rfl) _
  · rw [if_pos (by simp [hq])] at h
    simp only [Parse.pure_ok] at h; obtain ⟨rfl, rfl⟩ := h
    exact gt.lift wfAt_cond_of_bin

/-- The left operand of a binary node binds at least as tightly as the node:
the parser read the operator where the operand's own right operand stopped. -/
def LeftStop (acc : Expr) (st : ParseState) : Prop :=
  ∀ sp op' l r, acc = .binary sp op' l r → StopsBin (rhsPrec op') st

theorem BinOp.precedence_le (op : BinOp) : op.precedence ≤ 12 := by cases op <;> decide

theorem BinOp.precedence_twelve {op : BinOp} (h : op.precedence = 12) : op = .exp := by
  cases op <;> simp_all [BinOp.precedence]

/-- The operator after a binary node's right operand binds no tighter than the node. -/
theorem leftOK_of {op : BinOp} {acc : Expr} {st : ParseState} {w : Nat}
    (hls : LeftStop acc st) (hv : Parse.peekBinaryOp st = .ok (some (op, w)) st)
    (hexp : op = .exp → ∀ sp uop arg, acc ≠ .unary sp uop arg) :
    leftOK op acc = true := by
  cases acc with
  | binary sp' op' l' r' =>
    have h1 := (hls sp' op' l' r' rfl).1 _ _ hv op w rfl
    have hle := BinOp.precedence_le op'
    have hle' := BinOp.precedence_le op
    simp only [leftOK, bne, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq]
    by_cases he' : op' = .exp
    · subst he'
      simp only [rhsPrec, beq_self_eq_true, ↓reduceIte] at h1
      refine ⟨?_, Nat.le_of_lt h1⟩
      cases he : op == BinOp.exp
      · rfl
      · rw [beq_iff_eq] at he; subst he; exact absurd h1 (Nat.lt_irrefl _)
    · have h2 : rhsPrec op' = op'.precedence + 1 := by simp [rhsPrec, he']
      rw [h2] at h1
      have hne : op'.precedence ≠ 12 := fun h => he' (BinOp.precedence_twelve h)
      refine ⟨?_, by omega⟩
      cases op <;> simp_all [BinOp.precedence] <;> omega
  | unary sp' uop arg =>
    simp only [leftOK, bne, Bool.not_eq_true']
    cases he : op == BinOp.exp
    · rfl
    · rw [beq_iff_eq] at he; exact absurd rfl (hexp he sp' uop arg)
  | _ => simp [leftOK]

/-- What the `??` checks of `binaryStep` give, as `wfAt` states them. -/
theorem mixing_of {op : BinOp} {l r : Expr}
    (h : ¬(op == BinOp.coalesce && (l.isLogical || r.isLogical) ||
      (op == BinOp.and || op == BinOp.or) && (l.isCoalesce || r.isCoalesce)) = true) :
    (if op == .coalesce then !l.isLogical && !r.isLogical
      else if op == .and || op == .or then !l.isCoalesce && !r.isCoalesce else true) = true := by
  by_cases h1 : op = .coalesce
  · subst h1; simp_all
  · by_cases h2 : op = .and
    · subst h2; simp_all
    · by_cases h3 : op = .or
      · subst h3; simp_all
      · simp_all

/-- A token of a binary operator is not `as` or `satisfies`. -/
theorem isTypeOperator_binOp {op : BinOp} {a r r' : List Token} {x : Token} {rest : List Token}
    (hs : rest = a ++ r) (ha : a.map (·.kind) = symbol op.symbol) (hx : rest = x :: r') :
    Parse.isTypeOperator x = false := by
  obtain ⟨k, ks, hk, _⟩ := binOp_head op
  have hni := binOp_notIdent op hk
  rw [hk] at ha
  obtain ⟨y, a', rfl, hy, _⟩ := List.map_eq_cons_iff.mp ha
  rw [hs] at hx
  simp only [List.cons_append, List.cons.injEq] at hx
  obtain ⟨rfl, -⟩ := hx
  cases hxk : y.kind <;> simp_all [Parse.isTypeOperator, Token.isIdent]

/-- An operator after an operand that ends in a type is one that may follow it. -/
theorem followsType_of_op {op : BinOp} {a r : List Token} {e : Expr} {st : ParseState}
    (hts : TypeStop e st) (hs : st.rest = a ++ r) (ha : a.map (·.kind) = symbol op.symbol) :
    (!e.endsInType || op.followsType) = true := by
  cases hte : e.endsInType
  · rfl
  · have h := hts hte
    cases a with
    | nil => cases op <;> simp [BinOp.symbol, symbol, Lex.reservedWords, punctWord, keywordWord] at ha
    | cons x a' =>
      have hx := h x (a' ++ r) (by simpa using hs)
      simp only [List.map_cons] at ha
      cases op <;> simp [BinOp.followsType] <;>
        simp [BinOp.symbol, symbol, Lex.reservedWords, punctWord] at ha <;>
        first
          | exact absurd (by decide) (hx _ ha.1)
          | exact absurd (by decide) (hx _ ha)

/-- `refuseAfterType` passes only when the next token is none of `typeEnders`. -/
theorem refuseAfterType_inv {s s' : ParseState} {w : String} (hR : Ready s)
    (h : Parse.refuseAfterType w s = .ok () s') :
    s' = s ∧ ∀ x r, s.rest = x :: r → ∀ p, x.kind = .punct p → p ∉ Parse.typeEnders := by
  obtain ⟨y, r, hs⟩ := hR.cons
  simp only [Parse.refuseAfterType] at h
  rw [Parse.bind_eq (Parse.peek_eq hs)] at h
  by_cases hc : Parse.typeEnders.any y.isPunct = true
  · rw [if_pos hc] at h; exact absurd h (Parse.failAt_ne_ok _ _ _ _ _)
  · rw [if_neg hc] at h
    simp only [Parse.pure_ok] at h
    refine ⟨h.2.symm, fun x r' hx p hp hmem => hc ?_⟩
    rw [hs] at hx
    simp only [List.cons.injEq] at hx
    obtain ⟨rfl, -⟩ := hx
    exact List.any_eq_true.mpr ⟨p, hmem, by simp [Token.isPunct, hp]⟩

/-- The step of `parseBinary` where no binary operator comes: `as const` or
`satisfies T`, or the end of the loop. -/
theorem typeOperatorStep_inv {T : Edition} {m B : Nat} {start : Pos} {s₀ st st' : ParseState}
    {acc acc' : Expr} {b : Bool} (hT : s₀.target = T) (g : GaveE T (.bin m) s₀ acc st) (hls : LeftStop acc st)
    (hts : TypeStop acc st) (hv : Parse.peekBinaryOp st = .ok none st)
    (h : Parse.typeOperatorStep (Parse.parseType B) start m acc st = .ok (acc', b) st') :
    (GaveE T (.bin m) s₀ acc' st' ∧ LeftStop acc' st' ∧ TypeStop acc' st') ∧ (b = false → StopsBin m st') := by
  have hR := g.ready
  have hTs : st.target = T := g.kept.target_eq.trans hT
  obtain ⟨x, r, hs⟩ := hR.cons
  simp only [Parse.typeOperatorStep] at h
  rw [Parse.bind_eq (Parse.peek_eq hs)] at h
  by_cases hc : (!Parse.isTypeOperator x || decide (BinOp.lt.precedence < m)) = true
  · rw [if_pos hc] at h
    simp only [Parse.pure_ok, Prod.mk.injEq] at h; obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
    refine ⟨⟨g, hls, hts⟩, fun _ => ⟨fun v' s' hv' op w he => ?_, fun y r' hy ht => ?_⟩⟩
    · obtain ⟨rfl, _⟩ := ok_unique hv hv'; simp at he
    · rw [hs] at hy
      simp only [List.cons.injEq] at hy
      obtain ⟨rfl, -⟩ := hy
      simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hc
      rcases hc with h1 | h1
      · rw [h1] at ht; cases ht
      · exact h1
  · rw [if_neg hc, Parse.pure_bind] at h
    simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, not_or, Bool.not_eq_false] at hc
    obtain ⟨hxt, hm⟩ := hc
    obtain ⟨hrf, h⟩ := fail_inv h
    have hxk : x.kind = .ident "as" ∨ x.kind = .ident "satisfies" := by
      simp [Parse.isTypeOperator, Token.isIdent] at hxt
      exact hxt.1
    have hne : x.kind ≠ .eof := by rcases hxk with h' | h' <;> rw [h'] <;> simp
    have hxn : ∀ q, x.kind ≠ .punct q := by rcases hxk with h' | h' <;> rw [h'] <;> simp
    rw [Parse.bind_eq (Parse.discard_eq (advance_past hR hs hne))] at h
    have hR₁ := hR.past hs (hR.more hs hne)
    have hxok : Word.ok T [x.kind] = true := hTs ▸ hR.tok (by simp [hs]) hne
    obtain ⟨src, hg1, hg2, hg3⟩ := g.tokens
    have hleft : leftOKType acc = true := by
      cases acc with
      | binary sp' op' l' r' =>
        have h1 := (hls sp' op' l' r' rfl).2 x r hs hxt
        have hle := BinOp.precedence_le op'
        simp only [leftOKType, decide_eq_true_eq]
        unfold rhsPrec at h1
        split at h1 <;> simp_all [BinOp.precedence] <;> omega
      | _ => simpa [leftOKType] using hrf
    by_cases has : x.isIdent "as" = true
    · have hxa : x.kind = .ident "as" := by simpa [Token.isIdent] using has
      rw [if_pos has] at h
      obtain ⟨c, r₂, hs₁⟩ := hR₁.cons
      rw [Parse.bind_eq (Parse.peek_eq hs₁)] at h
      have hc : c.isKeyword "const" = true := by
        cases hcc : c.isKeyword "const"
        · rw [if_neg (by simp [hcc])] at h
          exact absurd h (failAt_bind_ne_ok _ _ _ _ _ _)
        · rfl
      have hck : c.kind = .keyword "const" := by simpa [Token.isKeyword] using hc
      have hcne : c.kind ≠ .eof := by rw [hck]; simp
      rw [if_pos hc, Parse.pure_bind] at h
      rw [Parse.bind_eq (Parse.discard_eq (advance_past hR₁ hs₁ hcne))] at h
      have hR₂ := hR₁.past hs₁ (hR₁.more hs₁ hcne)
      have hcok : Word.ok T [c.kind] = true := hTs ▸ hR₁.tok (by rw [hs₁]; simp) hcne
      rw [Parse.bind_ok] at h
      obtain ⟨_, s₃, hra, h⟩ := h
      obtain ⟨rfl, hok⟩ := refuseAfterType_inv hR₂ hra
      rw [Parse.bind_eq (Parse.spanFrom_eq _ _)] at h
      simp only [Parse.pure_ok, Prod.mk.injEq] at h; obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
      have hr : r = c :: r₂ := hs₁
      refine ⟨⟨⟨hR₂, g.kept.trans ((Kept.past _ _ _).trans (Kept.past _ _ _)), ⟨src ++ [x, c], ?_, ?_, ?_⟩,
        ?_, ?_, ?_, ?_⟩, fun _ _ _ _ he => by simp at he, fun _ => hok⟩, fun hb => by simp at hb⟩
      · show s₀.rest = (src ++ [x, c]) ++ r₂
        rw [hg1, hs, hr]; simp
      · rw [Expr.tokens_asConst]
        simp only [List.map_append, skel_append]
        simpa [hxa, hck, skel, skelKind] using hg2
      · rw [Expr.tokens_asConst]; exact head_append2 (Expr.tokens_ne_nil acc) hg3
      · simp only [Expr.wfAt, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨⟨Nat.le_of_not_lt hm, g.wf⟩, hleft⟩
      · simp only [Expr.words]
        exact g.ok.append (WordsOK.cons (by simpa [identWord, hxa] using hxok)
          (WordsOK.word (by simpa [keywordWord, hck] using hcok)))
      · exact ((g.obs.trans (PastObs.tok hs)).trans (PastObs.tok hs₁)).of_eq
          (by simp [Expr.tokens_asConst, hxa, hck])
      · intro after hf
        simp only [Expr.afterOK]
        apply g.afterAt
        exact hf.past (src := [x, c]) (by rw [hs, hr]; rfl)
          (ScanEq.of_eq (by simp [hxa, hck, skel, skelKind])) (by simp)
          (((PastObs.tok hs).trans (PastObs.tok hs₁)).of_eq (by simp [hxa, hck]))
          (lastOK_node _ acc.tokens _ (Expr.tokens_asConst acc) (by simp) (by simp)) _
    · have hxs : x.kind = .ident "satisfies" := by
        rcases hxk with h' | h'
        · simp [Token.isIdent, h'] at has
        · exact h'
      rw [if_neg has, Parse.pure_bind, Parse.bind_ok] at h
      obtain ⟨ty, s₂, hty, h⟩ := h
      obtain ⟨htw, hR₂, hK₂⟩ := (types_give T B).1 _ _ _ hR₁ (by rw [(Kept.past _ _ _).target_eq, hTs]) hty
      obtain ⟨-, ⟨tsrc, ht1, ht2⟩, htobs⟩ := (types_skel B).1 _ _ _ hR₁ hty
      rw [Parse.bind_ok] at h
      obtain ⟨_, s₃, hra, h⟩ := h
      obtain ⟨rfl, hok⟩ := refuseAfterType_inv hR₂ hra
      rw [Parse.bind_eq (Parse.spanFrom_eq _ _)] at h
      simp only [Parse.pure_ok, Prod.mk.injEq] at h; obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
      have hr : r = tsrc ++ s₃.rest := ht1
      refine ⟨⟨⟨hR₂, g.kept.trans ((Kept.past _ _ _).trans hK₂), ⟨src ++ x :: tsrc, ?_, ?_, ?_⟩,
        ?_, ?_, ?_, ?_⟩, fun _ _ _ _ he => by simp at he, fun _ => hok⟩, fun hb => by simp at hb⟩
      · rw [hg1, hs, hr]; simp
      · rw [Expr.tokens_satisfies]
        simp only [List.map_append, skel_append, List.map_cons, skel_cons, hxs, skelKind]
        scan_congr
      · rw [Expr.tokens_satisfies]; exact head_append2 (Expr.tokens_ne_nil acc) hg3
      · simp only [Expr.wfAt, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨⟨⟨Nat.le_of_not_lt hm, g.wf⟩, hleft⟩, both_left htw⟩
      · simp only [Expr.words]
        exact g.ok.append (WordsOK.cons (by simpa [identWord, hxs] using hxok) (both_right htw))
      · exact ((g.obs.trans (PastObs.tok hs)).trans htobs).of_eq (by simp [Expr.tokens_satisfies, hxs])
      · intro after hf
        simp only [Expr.afterOK]
        apply g.afterAt
        exact hf.past (src := x :: tsrc) (by rw [hs, hr]; rfl)
          (by simpa [hxs, skel_cons, skelKind] using ht2) (by simp)
          (((PastObs.tok hs).trans htobs).of_eq (by simp [hxs]))
          (lastOK_node _ acc.tokens _ (Expr.tokens_satisfies acc ty) (by simp) (by simp)) _

theorem binaryStep_inv {T : Edition} {f m B : Nat} {start : Pos}
    (hB : ∀ m', GivesBin T m' (Parse.parseBinary blk f m'))
    {s₀ : ParseState} {acc acc' : Expr} {b : Bool} {st st' : ParseState} (hT : s₀.target = T)
    (hI : GaveE T (.bin m) s₀ acc st ∧ LeftStop acc st ∧ TypeStop acc st)
    (h : Parse.binaryStep (Parse.parseBinary blk f) (Parse.parseType B) start m acc st = .ok (acc', b) st') :
    (GaveE T (.bin m) s₀ acc' st' ∧ LeftStop acc' st' ∧ TypeStop acc' st') ∧ (b = false → StopsBin m st') := by
  obtain ⟨g, hls, hts⟩ := hI
  have hR := g.ready
  have hTs : st.target = T := g.kept.target_eq.trans hT
  simp only [Parse.binaryStep] at h
  rw [Parse.bind_ok] at h
  obtain ⟨v, s₁, hv, h⟩ := h
  obtain ⟨rfl, hop⟩ := peekBinaryOp_inv hR hv
  cases v with
  | none => exact typeOperatorStep_inv hT g hls hts hv h
  | some pw =>
    obtain ⟨op, w⟩ := pw
    simp only at h
    by_cases hp : op.precedence < m
    · rw [if_pos hp] at h
      simp only [Parse.pure_ok, Prod.mk.injEq] at h; obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
      obtain ⟨a, r, ha, -, hk, -⟩ := hop op w rfl
      refine ⟨⟨g, hls, hts⟩, fun _ => ⟨fun v' s' hv' op' w' he => ?_, fun x r' hx ht => ?_⟩⟩
      · obtain ⟨rfl, _⟩ := ok_unique hv hv'
        simp only [Option.some.injEq, Prod.mk.injEq] at he; obtain ⟨rfl, rfl⟩ := he; exact hp
      · rw [isTypeOperator_binOp ha hk hx] at ht; cases ht
    rw [if_neg hp, Parse.pure_bind] at h
    obtain ⟨a, r, ha, rfl, hk, hr⟩ := hop op w rfl
    obtain ⟨x, r', hs⟩ := hR.cons
    rw [Parse.bind_eq (Parse.peek_eq hs)] at h
    obtain ⟨hexp, h⟩ := fail_inv h
    have hleft := leftOK_of hls hv (fun he sp uop arg hacc => by subst hacc; simp [he] at hexp)
    obtain ⟨s₂, hlt1, hlt2, h⟩ := seq_inv h
    have e2 : s₂ = s₁ ∨
        s₂ = { s₁ with blockArrowProbes := Parse.blockArrowProbePositions 0 (s₁.rest.drop 1) ++ s₁.blockArrowProbes } := by
      by_cases c : (op == BinOp.lt || op == BinOp.shl) = true
      · exact .inr (refuseTypeArgumentLookalike_inv' (hlt1 c)).1
      · exact .inl (hlt2 c)
    have hK₂ : Kept s₁ s₂ := by
      rcases e2 with rfl | rfl
      · exact .refl _
      · exact ⟨rfl, rfl, rfl, rfl, fun _ hn => List.mem_append_right _ hn⟩
    have hR₂ : Ready s₂ := by
      rcases e2 with rfl | rfl <;> exact hR
    have hrest₂ : s₂.rest = s₁.rest := by
      rcases e2 with rfl | rfl <;> rfl
    have hguardObs : PastObs s₁ s₂ [] := by
      refine ⟨by simpa [hrest₂] using ObsLE.refl (s₁.rest.map Token.seen), ?_⟩
      by_cases c : (op == BinOp.lt || op == BinOp.shl) = true
      · exact PendingPast.refuseTypeArgumentLookalike (hlt1 c)
      · rw [hlt2 c]
        exact PendingPast.refl _
    obtain ⟨s₃, hx1, hx2, h⟩ := seq_inv h
    have e3 : s₃ = s₂ := by
      by_cases c : (op == BinOp.exp) = true
      · exact (requireFeature_inv (hx1 c)).1
      · exact hx2 c
    obtain ⟨s₄, hc1, hc2, h⟩ := seq_inv h
    have e4 : s₄ = s₃ := by
      by_cases c : (op == BinOp.coalesce) = true
      · exact (requireFeature_inv (hc1 c)).1
      · exact hc2 c
    have hT₂ : s₂.target = T := hK₂.target_eq.trans hTs
    have hT₃ : s₃.target = T := e3 ▸ hT₂
    have hallow : op.allowedIn T = true := by
      simp only [BinOp.allowedIn, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq]
      refine ⟨?_, ?_⟩
      · by_cases c : op = .exp
        · subst c; exact .inr (hT₂ ▸ (requireFeature_inv (hx1 (by simp))).2)
        · exact .inl c
      · by_cases c : op = .coalesce
        · subst c; exact .inr (hT₃ ▸ (requireFeature_inv (hc1 (by simp))).2)
        · exact .inl c
    rw [e4, e3] at h
    rw [Parse.bind_ok] at h
    obtain ⟨_, s₅, hsk, h⟩ := h
    obtain ⟨hs₅, hR₅, hK₅⟩ := skip_inv hR₂ (hrest₂.trans ha) hr hsk
    have hskipKept := hK₅
    have hK₅ := hK₂.trans hK₅
    rw [Parse.bind_ok] at h
    obtain ⟨rhs, s₆, hrhs, h⟩ := h
    obtain ⟨gr, hstop, -⟩ := hB _ _ _ _ hR₅ (hK₅.target_eq.trans hTs) hrhs
    obtain ⟨hmix, h⟩ := fail_inv h
    rw [Parse.bind_eq (Parse.spanFrom_eq _ _)] at h
    simp only [Parse.pure_ok, Prod.mk.injEq] at h; obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
    obtain ⟨src, hg1, hg2, hg3⟩ := g.tokens
    obtain ⟨rsrc, hr1, hr2, _⟩ := gr.tokens
    have hst : s₁.rest = a ++ rsrc ++ s₆.rest := by rw [ha, ← hs₅, hr1, List.append_assoc]
    have hOpObs : PastObs s₁ s₅ (symbol op.symbol) := by
      have hskipObs : PastObs s₂ s₅ (symbol op.symbol) := by
        refine (PastObs.of_rest (by rw [hrest₂, ha, hs₅]) hskipKept.probes_mono ?_).of_eq hk
        intro t ht he
        have hm : .punct "=>" ∈ a.map (·.kind) := List.mem_map.mpr ⟨t, ht, he⟩
        rw [hk] at hm
        cases op <;> simp (config := { decide := true }) [symbol, BinOp.symbol, punctWord, keywordWord] at hm
      simpa using hguardObs.trans hskipObs
    have hrp : (if (op == BinOp.exp) = true then op.precedence else op.precedence + 1) = rhsPrec op := rfl
    rw [hrp] at gr hstop
    refine ⟨⟨⟨gr.ready, g.kept.trans (hK₅.trans gr.kept), ⟨src ++ a ++ rsrc, ?_, ?_, ?_⟩, ?_,
      by simpa [Expr.words] using g.ok.append (WordsOK.cons (binOp_ok T op) gr.ok),
      ((g.obs.trans hOpObs).trans gr.obs).of_eq
        (by simp [Expr.tokens_binary]), ?_⟩, ?_,
      fun hte => (hB _ _ _ _ hR₅ (hK₅.target_eq.trans hTs) hrhs).2.2 (by simpa [Expr.endsInType] using hte)⟩,
      fun hb => by simp at hb⟩
    · rw [hg1, hst]; simp
    · rw [Expr.tokens_binary, List.append_assoc]
      simp only [List.map_append, skel_append, hk, List.append_assoc]
      scan_congr
    · rw [Expr.tokens_binary, List.append_assoc, List.append_assoc]; exact head_append2 (Expr.tokens_ne_nil acc) hg3
    · simp only [Expr.wfAt, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨⟨⟨⟨⟨Nat.le_of_not_lt hp, hallow⟩, g.wf⟩, gr.wf⟩, hleft⟩, mixing_of hmix⟩,
        followsType_of_op hts ha hk⟩
    · intro after hf
      simp only [Expr.afterOK, Bool.and_eq_true]
      refine ⟨⟨?_, g.afterAt _ ?_⟩, gr.afterAt _ (hf.of_tail rhs (acc.tokens ++ symbol op.symbol) (by simp [Expr.tokens_binary]))⟩
      · split
        · rename_i c
          have hsc := (refuseTypeArgumentLookalike_inv' (hlt1 c)).2.2.2
          have hlen : a.length = 1 := by
            have := congrArg List.length hk
            rw [List.length_map] at this
            rw [this]
            simp only [Bool.or_eq_true, beq_iff_eq] at c
            rcases c with rfl | rfl <;> simp (config := { decide := true }) [symbol, BinOp.symbol, punctWord]
          have hdrop : s₂.rest.drop 1 = s₅.rest := by
            rw [hrest₂, ha, ← hlen, List.drop_left]
            exact hs₅.symm
          rw [hdrop] at hsc
          have hfo := (hf.of_tail rhs (acc.tokens ++ symbol op.symbol)
            (by simp [Expr.tokens_binary])).2.past gr.obs.pending
              (lastOK_of (p' := rhs.tokens) rhs [] (by simp)) none
          have h3 := hfo [] (.inl rfl) (by
            simpa only [List.nil_append, List.length_map] using
              scopedCloseObs_pending_mono hskipKept.probes_mono _ _ _ hsc)
          simp only [List.nil_append] at h3
          simp [h3]
        · rfl
      · exact hf.past (src := a ++ rsrc) (by rw [hst, List.append_assoc])
          (by simp only [List.map_append, skel_append, hk]; scan_congr)
          (head_append_ne (symbol_binOp_head op) (List.ne_nil_of_length_pos (length_symbol_binOp op)))
          (hOpObs.trans gr.obs)
          (lastOK_node _ acc.tokens _ (by rw [Expr.tokens_binary, List.append_assoc])
            (by simp [Expr.tokens_ne_nil]) (by
              cases op <;> simp (config := { decide := true }) [symbol, BinOp.symbol, punctWord, keywordWord])) _
    · intro sp' op' l' r' he
      simp only [Expr.binary.injEq] at he
      obtain ⟨_, rfl, _, _⟩ := he
      exact hstop

theorem parseBinary_gives {T : Edition} {f m : Nat} (hB : ∀ m', GivesBin T m' (Parse.parseBinary blk f m'))
    (hU : GivesE T .unary (Parse.parseUnary blk f)) : GivesBin T m (Parse.parseBinary blk (f + 1) m) := by
  intro s e s' hR hT h
  obtain ⟨x, r, hs⟩ := hR.cons
  simp only [Parse.parseBinary] at h
  rw [Parse.bind_eq (Parse.peek_eq hs), Parse.bind_eq (Parse.budget_eq _), Parse.bind_ok] at h
  obtain ⟨u, s₁, hu, h⟩ := h
  rw [Parse.bind_eq (Parse.budget_eq _)] at h
  have gu := hU _ _ _ hR hT hu
  have hI0 : GaveE T (.bin m) s u s₁ ∧ LeftStop u s₁ ∧ TypeStop u s₁ :=
    ⟨gu.lift wfAt_bin_of_unary, fun sp op l r he => by have := gu.wf; subst he; simp [Expr.wfAt] at this,
      fun he => by have := gu.wf; cases u <;> simp_all [Expr.wfAt, Expr.endsInType]⟩
  obtain ⟨hI, a₁, s₂, hI₁, hlast⟩ := iterate_inv
    (I := fun a st => GaveE T (.bin m) s a st ∧ LeftStop a st ∧ TypeStop a st)
    (fun a st a' b st' hI hst => (binaryStep_inv hB hT hI hst).1) _ u s₁ e s' hI0 h
  exact ⟨hI.1, (binaryStep_inv hB hT hI₁ hlast).2 rfl, hI.2.2⟩

theorem parseUnary_gives {T : Edition} {f : Nat} (hU : GivesE T .unary (Parse.parseUnary blk f))
    (hL : GivesE T .lhs (Parse.parseLeftHandSide blk f)) (hP : GivesE T .postfix (Parse.parsePostfix blk f)) :
    GivesE T .unary (Parse.parseUnary blk (f + 1)) := by
  intro s e s' hR hT h
  obtain ⟨x, r, hs⟩ := hR.cons
  simp only [Parse.parseUnary] at h
  rw [Parse.bind_eq (Parse.peek_eq hs)] at h
  cases hu : Parse.unaryOp? x with
  | some op =>
    simp only [hu] at h
    have hk := unaryOp_inv hu
    have hne : x.kind ≠ .eof := by
      intro he; rw [he] at hk
      cases op <;> simp (config := { decide := true }) [symbol, UnaryOp.symbol, punctWord,
        keywordWord] at hk
    have hR₁ := hR.past hs (hR.more hs hne)
    rw [Parse.bind_eq (Parse.discard_eq (advance_past hR hs hne)), Parse.bind_ok] at h
    obtain ⟨arg, s₂, ha, h⟩ := h
    have ga := hU _ _ _ hR₁ hT ha
    rw [Parse.bind_eq (Parse.spanFrom_eq _ _)] at h
    simp only [Parse.pure_ok] at h; obtain ⟨rfl, rfl⟩ := h
    obtain ⟨asrc, ha1, ha2, _⟩ := ga.tokens
    refine ⟨ga.ready, (Kept.past _ _ _).trans ga.kept, ⟨x :: asrc, ?_, ?_, ?_⟩, ?_,
      by simpa [Expr.words, ← hk] using WordsOK.cons (hT ▸ hR.tok (by simp [hs]) hne) ga.ok,
      ((PastObs.tok hs (by
        intro he
        rw [he] at hk
        cases op <;> simp (config := { decide := true })
          [symbol, UnaryOp.symbol, punctWord, keywordWord] at hk)).trans ga.obs).of_eq
            (by rw [Expr.tokens_unary, ← hk] <;> rfl), ?_⟩
    · rw [hs]; exact congrArg (x :: ·) ha1
    · rw [Expr.tokens_unary, ← hk]
      simp only [List.map_cons, List.singleton_append, skel_cons]
      scan_congr
    · rw [Expr.tokens_unary, ← hk]; simp
    · simpa [Expr.wfAt] using ga.wf
    · intro after hf
      simpa [Expr.afterOK] using ga.afterAt after (hf.of_tail arg (symbol op.symbol) (Expr.tokens_unary op arg))
  | none =>
    simp only [hu] at h
    cases hp : Parse.updateOp? x with
    | some op =>
      simp only [hp] at h
      have hk := updateOp_inv hp
      have hne : x.kind ≠ .eof := by rw [hk]; simp
      have hR₁ := hR.past hs (hR.more hs hne)
      rw [Parse.pure_bind, Parse.bind_eq (Parse.discard_eq (advance_past hR hs hne)), Parse.bind_ok] at h
      obtain ⟨arg, s₂, ha, h⟩ := h
      have ga := hL _ _ _ hR₁ hT ha
      by_cases hsimple : arg.isSimpleTarget = true
      · rw [if_pos hsimple, Parse.pure_bind, Parse.bind_eq (Parse.spanFrom_eq _ _)] at h
        simp only [Parse.pure_ok] at h; obtain ⟨rfl, rfl⟩ := h
        obtain ⟨asrc, ha1, ha2, _⟩ := ga.tokens
        refine ⟨ga.ready, (Kept.past _ _ _).trans ga.kept, ⟨x :: asrc, ?_, ?_, ?_⟩, ?_,
          by simpa [Expr.words, punctWord, ← hk] using WordsOK.cons (hT ▸ hR.tok (by simp [hs]) hne) ga.ok,
          ((PastObs.tok hs (by cases op <;> simp [hk, UpdateOp.symbol])).trans ga.obs).of_eq
            (by simp [Expr.tokens_prefix, hk]), ?_⟩
        · rw [hs]; exact congrArg (x :: ·) ha1
        · rw [Expr.tokens_prefix]
          simp only [List.map_cons, skel_cons, hk]
          scan_congr
        · rw [Expr.tokens_prefix]; simp [hk]
        · simp only [Expr.wfAt, Bool.and_eq_true]; exact ⟨ga.wf, hsimple⟩
        · intro after hf
          simpa [Expr.afterOK] using ga.afterAt after (hf.of_tail arg [.punct op.symbol] (Expr.tokens_prefix op arg))
      · rw [if_neg hsimple] at h; exact absurd h (failAt_bind_ne_ok _ _ _ _ _ _)
    | none =>
      simp only [hp] at h
      exact (hP _ _ _ hR hT h).lift wfAt_unary_of_postfix

theorem parsePostfix_gives {T : Edition} {f : Nat} (hL : GivesE T .lhs (Parse.parseLeftHandSide blk f)) :
    GivesE T .postfix (Parse.parsePostfix blk (f + 1)) := by
  intro s e s' hR hT h
  obtain ⟨x, r, hs⟩ := hR.cons
  simp only [Parse.parsePostfix] at h
  rw [Parse.bind_eq (Parse.peek_eq hs), Parse.bind_ok] at h
  obtain ⟨arg, s₁, ha, h⟩ := h
  have ga := hL _ _ _ hR hT ha
  obtain ⟨y, r₁, hs₁⟩ := ga.ready.cons
  rw [Parse.bind_eq (Parse.peek_eq hs₁)] at h
  cases hp : Parse.updateOp? y with
  | none =>
    simp only [hp, Parse.pure_ok] at h; obtain ⟨rfl, rfl⟩ := h
    exact ga.lift wfAt_postfix_of_lhs
  | some op =>
    simp only [hp] at h
    by_cases hnl : y.newlineBefore = true
    · rw [if_pos hnl] at h
      simp only [Parse.pure_ok] at h; obtain ⟨rfl, rfl⟩ := h
      exact ga.lift wfAt_postfix_of_lhs
    rw [if_neg hnl, Parse.pure_bind] at h
    have hk := updateOp_inv hp
    have hne : y.kind ≠ .eof := by rw [hk]; simp
    by_cases hsimple : arg.isSimpleTarget = true
    · rw [if_pos hsimple, Parse.pure_bind, Parse.bind_eq (Parse.discard_eq (advance_past ga.ready hs₁ hne)),
        Parse.bind_eq (Parse.spanFrom_eq _ _)] at h
      simp only [Parse.pure_ok] at h; obtain ⟨rfl, rfl⟩ := h
      obtain ⟨asrc, ha1, ha2, ha3⟩ := ga.tokens
      refine ⟨ga.ready.past hs₁ (ga.ready.more hs₁ hne), ga.kept.trans (Kept.past _ _ _),
        ⟨asrc ++ [y], ?_, ?_, ?_⟩, ?_, by
          simpa [Expr.words, punctWord, ← hk] using
            ga.ok.append (WordsOK.word ((ga.kept.target_eq.trans hT) ▸ ga.ready.tok (by simp [hs₁]) hne)),
          (ga.obs.trans (PastObs.tok hs₁ (by cases op <;> simp [hk, UpdateOp.symbol]))).of_eq
            (by simp [Expr.tokens_postfix, hk]), ?_⟩
      · rw [ha1, hs₁]; simp
      · rw [Expr.tokens_postfix]
        simp only [List.map_append, List.map_cons, List.map_nil, skel_append, hk]
        scan_congr
      · rw [Expr.tokens_postfix]; exact head_append2 (Expr.tokens_ne_nil arg) ha3
      · simp only [Expr.wfAt, Bool.and_eq_true]; exact ⟨ga.wf, hsimple⟩
      · intro after hf
        simp only [Expr.afterOK]
        apply ga.afterAt
        exact hf.past (src := [y]) (by rw [hs₁]; rfl)
          (ScanEq.of_eq (by simp only [List.map_cons, List.map_nil]; rw [hk])) (by cases op <;> simp [UpdateOp.symbol])
          ((PastObs.tok hs₁ (by cases op <;> simp [hk, UpdateOp.symbol])).of_eq (by simp [hk]))
          (lastOK_node _ arg.tokens _ (Expr.tokens_postfix op arg) (by simp) (by cases op <;> simp [UpdateOp.symbol])) _
    · rw [if_neg hsimple] at h; exact absurd h (failAt_bind_ne_ok _ _ _ _ _ _)

/-! ### Lists of expressions and properties -/

/-- The loop over a list gives a list whose items are well formed. -/
theorem list_inv {α : Type} {T : Edition} {wf : α → Bool} {tokens : α → List TokenKind}
    {afterOK : List (TokenKind × Bool) → α → Bool} {close : String} {refuse : Token → ParseM Unit} {p : ParseM α}
    (hp : GivesItem T wf tokens afterOK p) (hrefuse : ∀ t s s', refuse t s = .ok () s' → s' = s)
    {s₁ : ParseState} {n : Nat} {items : Array α} {st : ParseState} (hR : Ready s₁) (hT : s₁.target = T)
    (h : Parse.iterate n #[] (Parse.listStep close refuse p) s₁ = .ok items st) :
    ListSoFar wf tokens afterOK close s₁ items st :=
  (iterate_inv (I := ListSoFar wf tokens afterOK close s₁)
    (fun _ _ _ _ _ hI hst => listStep_inv hp hrefuse hT hI hst) _ #[] s₁ items st
    ⟨hR, Kept.refl _, ⟨[], by simp, by simp [joined, skel]⟩, by simp,
      .inl ⟨by simp, PastObs.refl _⟩, ⟨[], .inl ⟨by simp, rfl⟩, fun _ _ => trivial⟩⟩ h).1

/-- `parseAssign` reads items of a list. -/
theorem refuseElement_inv (t : Token) (s s' : ParseState) (h : Parse.refuseElement t s = .ok () s') : s' = s := by
  simp only [Parse.refuseElement] at h; exact check_inv h

/-- An element that `parseElement` reads: `...` and then what `p` reads, or
what `p` reads. -/
theorem parseElement_gives {T : Edition} {p : ParseM Expr} (hA : GivesE T .assign p) :
    GivesItem T (fun e => e.elemWF T && e.words.all (Word.ok T)) Expr.tokens (fun after e => e.afterOK after)
      (Parse.parseElement p) := by
  intro s e s' hR hT h
  obtain ⟨x, r, hs⟩ := hR.cons
  simp only [Parse.parseElement] at h
  rw [Parse.bind_eq (Parse.peek_eq hs)] at h
  by_cases hd : x.isPunct "..." = true
  · rw [if_pos hd] at h
    have hxk : x.kind = .punct "..." := by simpa [Token.isPunct] using hd
    have hr : r ≠ [] := hR.more hs (by rw [hxk]; simp)
    rw [Parse.bind_eq (Parse.discard_eq (Parse.advance_cons hs hr))] at h
    rw [Parse.bind_ok] at h; obtain ⟨v, s₂, hv, h⟩ := h
    have gv := hA _ _ _ (hR.past hs hr) hT hv
    rw [Parse.bind_eq (Parse.spanFrom_eq _ _)] at h
    simp only [Parse.pure_ok] at h; obtain ⟨rfl, rfl⟩ := h
    obtain ⟨vsrc, hv1, hv2, _⟩ := gv.tokens
    refine ⟨gv.ready, (Kept.past _ _ _).trans gv.kept, ⟨x :: vsrc, ?_, ?_⟩, ?_,
      ((PastObs.tok hs).trans gv.obs).of_eq (by simp [Expr.tokens, Expr.words, punctWord, hxk]), ?_⟩
    · rw [hs, show r = vsrc ++ s₂.rest from hv1]; rfl
    · simp only [Expr.tokens, Expr.words, punctWord, List.flatten_cons, List.map_cons] at hv2 ⊢
      rw [show x.kind :: vsrc.map (·.kind) = [x.kind] ++ vsrc.map (·.kind) from rfl, skel_append,
        skel_append, hxk]
      scan_congr
    · exact both (by simpa [Expr.elemWF] using gv.wf) (by
        simpa [Expr.words, punctWord] using WordsOK.cons (ok_punct (p := "...") (by decide)) gv.ok)
    · intro after hf; simpa [Expr.afterOK] using gv.afterAt after hf.of_none
  · rw [if_neg hd] at h
    have g := hA _ _ _ hR hT h
    obtain ⟨src, h1, h2, _⟩ := g.tokens
    have hne : ∀ sp v, e ≠ .spread sp v := by
      rintro sp v rfl; have := g.wf; simp [Expr.wfAt] at this
    exact ⟨g.ready, g.kept, ⟨src, h1, h2⟩, both (by rw [Expr.elemWF_eq hne]; exact g.wf) g.ok, g.obs,
      fun after hf => g.afterAt after hf.of_none⟩

theorem tokens_args (args : List Expr) :
    (enclose "(" ")" (Expr.wordsOf args)).flatten = .punct "(" :: joined "," (args.map Expr.tokens) ++ [.punct ")"] := by
  simp [enclose, punctWord, separated_flatten, Expr.wordsOf_eq, List.map_map, Function.comp_def]; rfl

/-- What `parseArguments` gave when it read `( args )` from `s` to `s'`. -/
structure GaveArgs (T : Edition) (s : ParseState) (args : List Expr) (s' : ParseState) : Prop where
  ready : Ready s'
  kept : Kept s s'
  tokens : ∃ src, s.rest = src ++ s'.rest ∧
    ScanEq (skel (src.map (·.kind))) (skel (enclose "(" ")" (Expr.wordsOf args)).flatten)
  wf : Expr.allWF T args = true
  ok : WordsOK T (enclose "(" ")" (Expr.wordsOf args))
  obs : PastObs s s' (enclose "(" ")" (Expr.wordsOf args)).flatten
  afterAt : ∀ after, FollowsAt (some (.punct ")")) (s'.rest.map Token.seen) after s'.blockArrowProbes →
    Expr.afterOKList ((.punct ")", false) :: after) args = true

def GivesArgs (T : Edition) (p : ParseM (List Expr)) : Prop :=
  ∀ s args s', Ready s → s.target = T → p s = .ok args s' → GaveArgs T s args s'

/-- A bracketed list: its open token, its items and its close token. -/
theorem bracketed {α : Type} {wf : α → Bool} {tokens : α → List TokenKind}
    {afterOK : List (TokenKind × Bool) → α → Bool} {o c : String} {s₁ st s' : ParseState} {items : Array α}
    {lp rp : Token} {r : List Token} (hs : s₁.rest = lp :: r) (hlp : lp.kind = .punct o)
    (hc : c = ")" ∨ c = "]" ∨ c = "}") (ho : o = "(" ∨ o = "[" ∨ o = "{")
    (hL : ListSoFar wf tokens afterOK c (past s₁ lp r) items st)
    (hrp : Parse.expectPunct c st = .ok rp s') :
    Ready s' ∧ Kept (past s₁ lp r) s' ∧
      (∃ src, s₁.rest = src ++ s'.rest ∧
        ScanEq (skel (src.map (·.kind))) (skel (.punct o :: joined "," (items.toList.map tokens) ++ [.punct c])) ∧
        (src.map (·.kind)).head? = some (.punct o)) ∧
      (∀ x ∈ items.toList, wf x = true) ∧
      PastObs s₁ s' (.punct o :: joined "," (items.toList.map tokens) ++ [.punct c]) ∧
      (∀ after, FollowsAt (some (.punct c)) (s'.rest.map Token.seen) after s'.blockArrowProbes →
        ListAfter afterOK tokens ((.punct c, false) :: after) items.toList) := by
  obtain ⟨hrk, r₂, hs₂, rfl, hR₂⟩ := expectPunct_inv hL.1 hrp
  have hO := hL.obs hs₂
  obtain ⟨hR, hK, ⟨src, h1, h2⟩, hwf, -, hat⟩ := hL
  refine ⟨hR₂, hK.trans (Kept.past _ _ _), ⟨lp :: src ++ [rp], ?_, ?_, by simp [hlp]⟩, hwf,
    ?_, fun after hf => ?_⟩
  · rw [hs, show r = src ++ st.rest from h1, hs₂]; simp
  · simp only [List.map_append, List.map_cons, List.map_nil, skel_append, skel_cons, hlp, hrk,
      List.cons_append]
    scan_congr
  · have := ((PastObs.tok hs (by
        rcases ho with ho | ho | ho <;> rw [hlp, ho] <;> exact punct_ne (by decide))).trans hO).trans
      (PastObs.tok hs₂ (by
        rcases hc with hc | hc | hc <;> rw [hrk, hc] <;> exact punct_ne (by decide)))
    exact this.of_eq (by rw [hlp, hrk]; simp)
  · obtain ⟨pre, hpre, hpa⟩ := hat
    apply hpa
    have hhc : [TokenKind.punct c].head? ≠ some (.punct "{") := by rcases hc with rfl | rfl | rfl <;> simp
    have hf1 := hf.prefix (p := [rp]) (p' := [.punct c]) (by simp only [List.map_cons, List.map_nil]; rw [hrk]) hhc
      (by
        simpa [Token.seen, hrk] using PendingStep.sameLine
          (initial := st.blockArrowProbes) (a := [rp.seen]) (rest := r₂.map Token.seen)
          (fun _ hp => hp) (by rcases hc with rfl | rfl | rfl <;> simp [Token.seen, hrk]))
      (.inr ⟨rfl, EndsOK.of_getLast (by simp)⟩) none
    rcases hpre with ⟨_, rfl⟩ | ⟨z, rfl, hzk⟩ | ⟨_, _, _, _, rfl⟩
    · simpa [hs₂] using hf1
    · have := hf.prefix (p := [z, rp]) (p' := [.punct c])
        (by simp only [List.map_cons, List.map_nil]; rw [hzk, hrk]; rcases hc with rfl | rfl | rfl <;> simp [skel, skelKind])
        hhc (by
          have hdrop := PendingStep.dropSeparator (pending := st.blockArrowProbes)
            (x := z.seen) (y := rp.seen) (rest := r₂.map Token.seen) (.inl (by simp [Token.seen, hzk]))
          have hclose := PendingStep.sameLine (initial := st.blockArrowProbes)
            (a := [rp.seen]) (rest := r₂.map Token.seen)
            (fun _ hp => hp) (by rcases hc with rfl | rfl | rfl <;> simp [Token.seen, hrk])
          simpa [Token.seen, hrk] using hdrop.append hclose)
        (.inr ⟨rfl, EndsOK.of_getLast (by simp)⟩) none
      simpa [hs₂] using this
    · simpa [hs₂] using hf1

theorem parseArguments_gives {T : Edition} {f : Nat} (hA : GivesE T .assign (Parse.parseAssign blk f)) :
    GivesArgs T (Parse.parseArguments blk (f + 1)) := by
  intro s args s' hR hT h
  simp only [Parse.parseArguments] at h
  rw [Parse.bind_ok] at h; obtain ⟨lp, s₁, hl, h⟩ := h
  obtain ⟨hlk, r, hs, rfl, hR₁⟩ := expectPunct_inv hR hl
  rw [Parse.bind_eq (Parse.budget_eq _), Parse.bind_ok] at h; obtain ⟨items, st, hit, h⟩ := h
  have hL := list_inv (parseElement_gives hA) (fun _ _ _ h' => by simp only [Parse.pure_ok] at h'; exact h'.2.symm)
    hR₁ hT hit
  rw [Parse.bind_ok] at h; obtain ⟨rp, s₂, hrp, h⟩ := h
  simp only [Parse.pure_ok] at h; obtain ⟨rfl, rfl⟩ := h
  obtain ⟨hR₂, hK₂, ⟨src, h1, h2, _⟩, hwf, hobs, hafterAt⟩ := bracketed hs hlk (.inl rfl) (.inl rfl) hL hrp
  exact ⟨hR₂, (Kept.past _ _ _).trans hK₂, ⟨src, h1, by rw [tokens_args]; exact h2⟩,
    Expr.allWF_iff.mpr (fun x hx => both_left (hwf x hx)),
    wordsOK_enclose (by decide) (by decide) (Expr.wordsOK_of (fun e he => both_right (hwf e he))),
    hobs.of_eq (by rw [tokens_args]), fun after hf => Expr.afterOKList_of _ (hafterAt after hf)⟩

theorem parseArrayLiteral_gives {T : Edition} {f : Nat} (hA : GivesE T .assign (Parse.parseAssign blk f)) :
    GivesE T .primary (Parse.parseArrayLiteral blk (f + 1)) := by
  intro s e s' hR hT h
  simp only [Parse.parseArrayLiteral] at h
  rw [Parse.bind_ok] at h; obtain ⟨lp, s₁, hl, h⟩ := h
  obtain ⟨hlk, r, hs, rfl, hR₁⟩ := expectPunct_inv hR hl
  rw [Parse.bind_eq (Parse.budget_eq _), Parse.bind_ok] at h; obtain ⟨items, st, hit, h⟩ := h
  have hL := list_inv (parseElement_gives hA) refuseElement_inv hR₁ hT hit
  rw [Parse.bind_ok] at h; obtain ⟨rp, s₂, hrp, h⟩ := h
  rw [Parse.bind_eq (Parse.spanFrom_eq _ _)] at h
  simp only [Parse.pure_ok] at h; obtain ⟨rfl, rfl⟩ := h
  obtain ⟨hR₂, hK₂, ⟨src, h1, h2, h3⟩, hwf, hobs, hafterAt⟩ :=
    bracketed hs hlk (.inr (.inl rfl)) (.inr (.inl rfl)) hL hrp
  refine ⟨hR₂, (Kept.past _ _ _).trans hK₂, ⟨src, h1, by rw [Expr.tokens_array]; exact h2, by rw [h3, Expr.tokens_array]; rfl⟩,
    ?_, by
      simpa [Expr.words] using wordsOK_enclose (T := T) (o := "[") (c := "]") (by decide) (by decide)
        (Expr.wordsOK_of (fun e he => both_right (hwf e he))), hobs.of_eq (by rw [Expr.tokens_array]), fun after hf => ?_⟩
  · simpa [Expr.wfAt] using Expr.allWF_iff.mpr (fun x hx => both_left (hwf x hx))
  · simpa [Expr.afterOK] using Expr.afterOKList_of _ (hafterAt after (hf.close _ (by rw [Expr.tokens_array])))

theorem skel_propertyName (n : String) : skel (propertyName n) = [] := by
  unfold propertyName; split <;> simp [keywordWord, identWord, skel, skelKind]

/-- `key : value`, after the key token. -/
theorem keyValue_tail {T : Edition} {f : Nat} (hA : GivesE T .assign (Parse.parseAssign blk f))
    {s s' : ParseState} {t c : Token} {r r₁ : List Token} {key : PropKey} {q : Property} {start : Pos}
    (hT : s.target = T) (hs : s.rest = t :: r) (hR₁ : Ready (past s t r)) (hs₁ : r = c :: r₁)
    (hc : c.kind = .punct ":") (hkey : skel (PropKey.words key).flatten = []) (ht : skel [t.kind] = [])
    (hkok : WordsOK T key.words) (htk : (PropKey.words key).flatten = [t.kind])
    (h : (discard Parse.advance >>= fun _ => Parse.parseAssign blk f >>= fun value =>
      Parse.spanFrom start >>= fun sp => pure (Property.keyValue sp key value)) (past s t r) = .ok q s') :
    Ready s' ∧ Kept s s' ∧ (∃ src, s.rest = src ++ s'.rest ∧ ScanEq (skel (src.map (·.kind))) (skel q.tokens)) ∧
      (Property.wf T q && q.words.all (Word.ok T)) = true ∧
      PastObs s s' q.tokens ∧
      (∀ after, FollowsAt none (s'.rest.map Token.seen) after s'.blockArrowProbes → q.afterOK after = true) := by
  have hne : c.kind ≠ .eof := by rw [hc]; simp
  have hs' : (past s t r).rest = c :: r₁ := hs₁
  rw [Parse.bind_eq (Parse.discard_eq (advance_past hR₁ hs' hne)), Parse.bind_ok] at h
  obtain ⟨value, s₂, hv, h⟩ := h
  have gv := hA _ _ _ (hR₁.past hs' (hR₁.more hs' hne)) hT hv
  rw [Parse.bind_eq (Parse.spanFrom_eq _ _)] at h
  simp only [Parse.pure_ok] at h; obtain ⟨rfl, rfl⟩ := h
  obtain ⟨vsrc, hv1, hv2, _⟩ := gv.tokens
  refine ⟨gv.ready, (Kept.past _ _ _).trans ((Kept.past _ _ _).trans gv.kept), ⟨t :: c :: vsrc, ?_, ?_⟩, ?_,
    (((PastObs.tok hs (by intro he; simp [skel, skelKind, he] at ht)).trans
      (PastObs.tok hs')).trans gv.obs).of_eq
      (by simp [Property.tokens, Property.words, Expr.tokens, htk, hc, punctWord]), ?_⟩
  · rw [hs, hs₁, show r₁ = vsrc ++ s₂.rest from hv1]; rfl
  · simp only [Property.tokens, Property.words, List.flatten_append, List.flatten_cons, List.map_cons,
      skel_append]
    rw [show skel (t.kind :: c.kind :: vsrc.map (·.kind)) = skel [t.kind] ++ skel (c.kind :: vsrc.map (·.kind))
      by rw [← skel_append]; rfl, ht, hkey]
    simp (config := { decide := true }) only [skel_cons, hc, punctWord, List.nil_append,
       ↓reduceIte]
    exact hv2
  · exact both (by simpa [Property.wf] using gv.wf) (by
      simpa [Property.words, punctWord] using hkok.append (WordsOK.cons (ok_punct (p := ":") (by decide)) gv.ok))
  · intro after hf; simpa [Property.afterOK] using gv.afterAt after hf.of_none

theorem parseProperty_gives {T : Edition} {f : Nat} (hA : GivesE T .assign (Parse.parseAssign blk f)) :
    GivesItem T (fun q => Property.wf T q && q.words.all (Word.ok T)) Property.tokens (fun after q => q.afterOK after)
      (Parse.parseProperty blk (f + 1)) := by
  intro s q s' hR hT h
  obtain ⟨x, r, hs⟩ := hR.cons
  simp only [Parse.parseProperty] at h
  rw [Parse.bind_ok] at h; obtain ⟨t, s₁, ha, h⟩ := h
  obtain ⟨rfl, hpast⟩ := advance_inv hR hs ha
  have htok : t.kind ≠ .eof → Word.ok T [t.kind] = true := fun hne => hT ▸ hR.tok (by simp [hs]) hne
  generalize hk : t.kind = k at h hpast htok
  cases k with
  | ident name =>
    obtain ⟨rfl, hR₁⟩ := hpast (by simp)
    simp only at h
    rw [if_neg (by simp [Token.isPunct, hk]), Parse.pure_bind] at h
    obtain ⟨n, r₁, hs₁⟩ := hR₁.cons
    rw [Parse.pure_bind, Parse.bind_eq (Parse.peek_eq hs₁)] at h
    by_cases hc : n.isPunct ":" = true
    · rw [if_pos hc] at h
      exact keyValue_tail hA hT hs hR₁ hs₁ (by simpa [Token.isPunct] using hc)
        (by simpa [PropKey.words] using skel_propertyName name) (by rw [hk]; simp [skel, skelKind])
        (key := .ident name) (WordsOK.word (propertyName_ok (.inl rfl) (htok (by simp))))
        (by rw [hk]; simp [PropKey.words, propertyName_of_ok (.inl rfl) (htok (by simp))]) h
    rw [if_neg hc, Parse.pure_bind] at h
    by_cases hcl : (n.isPunct "," || n.isPunct "}") = true
    · rw [if_pos hcl] at h
      by_cases hrf : Parse.refusedNames.contains name = true
      · rw [if_pos hrf] at h; exact absurd h (failAt_bind_ne_ok _ _ _ _ _ _)
      rw [if_neg hrf, Parse.pure_bind] at h
      simp only [Parse.pure_ok] at h; obtain ⟨rfl, rfl⟩ := h
      refine ⟨hR₁, Kept.past _ _ _, ⟨[t], by simpa using hs, ?_⟩, ?_,
        (PastObs.tok hs).of_eq (by simp [Property.tokens, Property.words, identWord, hk]), fun _ _ => by simp [Property.afterOK]⟩
      · simp [Property.tokens, Property.words, identWord, hk, skel, skelKind]
      · exact both (by simpa [Property.wf, exprName] using hrf)
          (by simpa [Property.words, identWord] using WordsOK.word (htok (by simp)))
    rw [if_neg hcl, Parse.pure_bind] at h
    obtain ⟨_, h⟩ := fail_inv h
    exact absurd h (Parse.unexpected_ne_ok _ _ _ _ _)
  | keyword name =>
    obtain ⟨rfl, hR₁⟩ := hpast (by simp)
    simp only at h
    rw [if_neg (by simp [Token.isPunct, hk]), Parse.pure_bind] at h
    obtain ⟨n, r₁, hs₁⟩ := hR₁.cons
    rw [Parse.pure_bind, Parse.bind_eq (Parse.peek_eq hs₁)] at h
    by_cases hc : n.isPunct ":" = true
    · rw [if_pos hc] at h
      exact keyValue_tail hA hT hs hR₁ hs₁ (by simpa [Token.isPunct] using hc)
        (by simpa [PropKey.words] using skel_propertyName name) (by rw [hk]; simp [skel, skelKind])
        (key := .ident name) (WordsOK.word (propertyName_ok (.inr rfl) (htok (by simp))))
        (by rw [hk]; simp [PropKey.words, propertyName_of_ok (.inr rfl) (htok (by simp))]) h
    rw [if_neg hc, Parse.pure_bind] at h
    by_cases hcl : (n.isPunct "," || n.isPunct "}") = true
    · rw [if_pos hcl] at h; exact absurd h (Parse.unexpected_ne_ok _ _ _ _ _)
    rw [if_neg hcl, Parse.pure_bind] at h
    obtain ⟨_, h⟩ := fail_inv h
    exact absurd h (Parse.unexpected_ne_ok _ _ _ _ _)
  | string v | number v =>
    obtain ⟨rfl, hR₁⟩ := hpast (by simp)
    simp only at h
    rw [if_neg (by simp [Token.isPunct, hk]), Parse.pure_bind] at h
    obtain ⟨n, r₁, hs₁⟩ := hR₁.cons
    rw [Parse.pure_bind, Parse.bind_eq (Parse.peek_eq hs₁)] at h
    by_cases hc : n.isPunct ":" = true
    · rw [if_pos hc] at h
      exact keyValue_tail hA hT hs hR₁ hs₁ (by simpa [Token.isPunct] using hc)
        (by simp [PropKey.words, skel, skelKind]) (by rw [hk]; simp [skel, skelKind])
        (by simpa [PropKey.words] using WordsOK.word (htok (by simp))) (by rw [hk] <;> simp [PropKey.words]) h
    rw [if_neg hc, Parse.pure_bind] at h
    by_cases hcl : (n.isPunct "," || n.isPunct "}") = true
    · rw [if_pos hcl] at h; exact absurd h (Parse.unexpected_ne_ok _ _ _ _ _)
    rw [if_neg hcl, Parse.pure_bind] at h
    obtain ⟨_, h⟩ := fail_inv h
    exact absurd h (Parse.unexpected_ne_ok _ _ _ _ _)
  | punct p =>
    by_cases h1 : p = "["
    · subst h1; simp [Token.isPunct, hk] at h
    by_cases h2 : p = "..."
    · -- `...e`: the value, as the value of a key and value.
      subst h2
      obtain ⟨rfl, hR₁⟩ := hpast (by simp)
      rw [if_pos (by simp [Token.isPunct, hk])] at h
      rw [Parse.bind_ok] at h; obtain ⟨u, s₁', hreq, h⟩ := h
      obtain ⟨rfl, hsup⟩ := requireFeature_inv hreq
      have hf : T.supports .objectSpread = true := by rw [← hT]; simpa [past] using hsup
      rw [Parse.bind_ok] at h; obtain ⟨value, s₂, hv, h⟩ := h
      have gv := hA _ _ _ hR₁ hT hv
      rw [Parse.bind_eq (Parse.spanFrom_eq _ _)] at h
      simp only [Parse.pure_ok] at h; obtain ⟨rfl, rfl⟩ := h
      obtain ⟨vsrc, hv1, hv2, _⟩ := gv.tokens
      refine ⟨gv.ready, (Kept.past _ _ _).trans gv.kept, ⟨t :: vsrc, ?_, ?_⟩, ?_,
        ((PastObs.tok hs).trans gv.obs).of_eq (by simp [Property.tokens, Property.words, Expr.tokens, punctWord, hk]), ?_⟩
      · rw [hs, show r = vsrc ++ s₂.rest from hv1]; rfl
      · simp only [Property.tokens, Property.words, punctWord, List.flatten_cons, List.map_cons]
        rw [show t.kind :: vsrc.map (·.kind) = [t.kind] ++ vsrc.map (·.kind) from rfl, skel_append,
          skel_append, hk]
        scan_congr
      · exact both (by simpa [Property.wf, hf] using gv.wf) (by
          simpa [Property.words, punctWord] using WordsOK.cons (ok_punct (p := "...") (by decide)) gv.ok)
      · intro after hf; simpa [Property.afterOK] using gv.afterAt after hf.of_none
    simp [h1, h2, Token.isPunct, hk] at h
  | _ => simp [Token.isPunct, hk] at h

theorem parseObjectLiteral_gives {T : Edition} {f : Nat}
    (hP : GivesItem T (fun q => Property.wf T q && q.words.all (Word.ok T)) Property.tokens
      (fun after q => q.afterOK after) (Parse.parseProperty blk f)) :
    GivesE T .primary (Parse.parseObjectLiteral blk (f + 1)) := by
  intro s e s' hR hT h
  simp only [Parse.parseObjectLiteral] at h
  rw [Parse.bind_ok] at h; obtain ⟨lp, s₁, hl, h⟩ := h
  obtain ⟨hlk, r, hs, rfl, hR₁⟩ := expectPunct_inv hR hl
  rw [Parse.bind_eq (Parse.budget_eq _), Parse.bind_ok] at h; obtain ⟨items, st, hit, h⟩ := h
  have hL := list_inv hP (fun _ _ _ h' => by simp only [Parse.pure_ok] at h'; exact h'.2.symm) hR₁ hT hit
  rw [Parse.bind_ok] at h; obtain ⟨rp, s₂, hrp, h⟩ := h
  rw [Parse.bind_eq (Parse.spanFrom_eq _ _)] at h
  simp only [Parse.pure_ok] at h; obtain ⟨rfl, rfl⟩ := h
  obtain ⟨hR₂, hK₂, ⟨src, h1, h2, h3⟩, hwf, hobs, hafterAt⟩ :=
    bracketed hs hlk (.inr (.inr rfl)) (.inr (.inr rfl)) hL hrp
  refine ⟨hR₂, (Kept.past _ _ _).trans hK₂, ⟨src, h1, by rw [Expr.tokens_object]; exact h2, by rw [h3, Expr.tokens_object]; rfl⟩,
    ?_, by
      simpa [Expr.words] using wordsOK_enclose (T := T) (o := "{") (c := "}") (by decide) (by decide)
        (Property.wordsOK_of (fun e he => both_right (hwf e he))), hobs.of_eq (by rw [Expr.tokens_object]), fun after hf => ?_⟩
  · simpa [Expr.wfAt] using Property.allWF_iff.mpr (fun x hx => both_left (hwf x hx))
  · simpa [Expr.afterOK] using Property.afterOKList_of _ (hafterAt after (hf.close _ (by rw [Expr.tokens_object])))

/-! ### Primary expressions and left-hand sides -/

/-- A primary expression of one token. -/
theorem leaf_gives {T : Edition} {s : ParseState} {x : Token} {r : List Token} {e : Expr}
    (hs : s.rest = x :: r) (hR₁ : Ready (past s x r)) (htok : e.tokens = [x.kind])
    (hw : e.wfAt T .primary = true) (ha : ∀ after, e.afterOK after = true) (hwd : WordsOK T e.words) :
    GaveE T .primary s e (past s x r) := by
  have hx : x.kind ≠ .punct "=>" := by
    obtain ⟨k, hk, hstart⟩ := Expr.first e
    rw [htok] at hk
    simp only [List.head?_cons, Option.some.injEq] at hk
    intro he
    rw [← hk, he] at hstart
    simp [startsExpr] at hstart
  exact ⟨hR₁, Kept.past _ _ _, ⟨[x], by simpa using hs, by rw [htok]; rfl, by rw [htok]; rfl⟩, hw,
    hwd, (PastObs.tok hs hx).of_eq htok.symm, fun after _ => ha after⟩

/-- What `parseNew` gives when it reads from a `new`. -/
def GivesNew (T : Edition) (p : ParseM Expr) : Prop :=
  ∀ s e s', Ready s → s.target = T → p s = .ok e s' →
    ∀ x r, s.rest = x :: r → x.kind = .keyword "new" → GaveE T .primary s e s'

/-- The tokens of a type reference do not depend on its span. -/
theorem tokens_ref_span (sp sp' : Span) (c : String) (ts : List TypeExpr) :
    (TypeExpr.ref sp c ts).tokens = (TypeExpr.ref sp' c ts).tokens := by
  cases ts <;> rfl

theorem parseNew_gives {T : Edition} {f : Nat} (hArgs : GivesArgs T (Parse.parseArguments blk f)) :
    GivesNew T (Parse.parseNew blk (f + 1)) := by
  intro s e s' hR hT h x r hs hx
  simp only [Parse.parseNew] at h
  rw [Parse.bind_ok] at h; obtain ⟨t, s₁, ha, h⟩ := h
  obtain ⟨rfl, hpast⟩ := advance_inv hR hs ha
  obtain ⟨rfl, hR₁⟩ := hpast (by rw [hx]; simp)
  rw [Parse.bind_eq (peek_eq' _)] at h
  obtain ⟨-, h⟩ := fail_inv h
  rw [Parse.bind_eq (Parse.peekAt_rest _ _)] at h
  obtain ⟨-, h⟩ := fail_inv h
  rw [Parse.bind_eq (Parse.budget_eq _), Parse.bind_ok] at h; obtain ⟨ty, s₂, hty, h⟩ := h
  have hT₁ : (past s t r).target = T := hT
  obtain ⟨gT1, hR₂, hK₂⟩ := (types_give T _).2.2 _ _ _ hR₁ hT₁ hty
  obtain ⟨-, hS₂, hOT⟩ := (types_skel _).2.2 _ _ _ hR₁ hty
  cases ty with
  | ref sp c targs =>
    simp only at h
    rw [Parse.bind_eq (peek_eq' _)] at h
    obtain ⟨-, h⟩ := fail_inv h
    rw [Parse.bind_ok] at h; obtain ⟨args, s₃, hpa, h⟩ := h
    have gA := hArgs _ _ _ hR₂ (hK₂.target_eq.trans hT₁) hpa
    rw [Parse.bind_eq (Parse.spanFrom_eq _ _)] at h
    simp only [Parse.pure_ok] at h; obtain ⟨rfl, rfl⟩ := h
    have hwT : (TypeExpr.ref sp c targs).primaryWF = true := both_left gT1
    have hoT : WordsOK T (TypeExpr.ref sp c targs).words := both_right gT1
    obtain ⟨srcT, hT1, hT2⟩ := hS₂
    obtain ⟨srcA, hA1, hA2⟩ := gA.tokens
    have hw : (Expr.new ⟨t.span.start, s₃.lastStop⟩ c targs args).words =
        keywordWord "new" :: (TypeExpr.ref sp c targs).words ++ enclose "(" ")" (Expr.wordsOf args) := by
      rw [← typeArgWords_ref sp c targs]; rfl
    refine ⟨gA.ready, (Kept.past _ _ _).trans (hK₂.trans gA.kept), ⟨t :: (srcT ++ srcA), ?_, ?_, ?_⟩, ?_, ?_,
      (((PastObs.tok hs).trans hOT).trans gA.obs).of_eq
        (by rw [Expr.tokens, hw]; simp [hx, keywordWord, TypeExpr.tokens]), ?_⟩
    · rw [hs]; simp [show r = srcT ++ s₂.rest from hT1, hA1]
    · rw [Expr.tokens_new (sp := ⟨t.span.start, s₃.lastStop⟩) c targs args, tokens_ref_span _ sp]
      simp only [tokens_args] at hA2
      simp only [List.map_cons, List.map_append, hx, skel_nonSkel (k := .keyword "new") rfl,
        skel_append]
      scan_congr
    · rw [Expr.tokens_new]; simp [hx]
    · simp only [TypeExpr.primaryWF, Bool.and_eq_true] at hwT
      simp [Expr.wfAt, hwT.1, hwT.2, gA.wf]
    · rw [hw]; exact WordsOK.cons (ok_keyword (by decide)) (hoT.append gA.ok)
    · intro after hf
      simpa [Expr.afterOK] using gA.afterAt after (hf.close (.keyword "new" :: ((TypeExpr.ref sp c targs).tokens ++ .punct "(" :: joined "," (args.map Expr.tokens)))
        (by rw [Expr.tokens_new, tokens_ref_span _ sp]; simp))
  | _ => simp only at h; exact absurd h (Parse.failAt_ne_ok _ _ _ _ _)

theorem parsePrimary_gives {T : Edition} {f : Nat} (hE : GivesE T .assign (Parse.parseExpression blk f))
    (hArr : GivesE T .primary (Parse.parseArrayLiteral blk f)) (hObj : GivesE T .primary (Parse.parseObjectLiteral blk f))
    (hNew : GivesNew T (Parse.parseNew blk f)) :
    GivesE T .primary (Parse.parsePrimary blk (f + 1)) := by
  intro s e s' hR hT h
  obtain ⟨x, r, hs⟩ := hR.cons
  simp only [Parse.parsePrimary, Parse.diagnoseArrowDefault_ok] at h
  rw [Parse.bind_eq (Parse.peek_eq hs)] at h
  have hadv : x.kind ≠ .eof → Ready (past s x r) := fun hx => hR.past hs (hR.more hs hx)
  have htok : x.kind ≠ .eof → Word.ok T [x.kind] = true := fun hne => hT ▸ hR.tok (by simp [hs]) hne
  generalize hk : x.kind = k at h hadv
  cases k with
  | ident n =>
    simp only at h
    rw [Parse.bind_ok] at h; obtain ⟨name, s₁, hn, h⟩ := h
    obtain ⟨t, r', htk, hnr, hs', rfl, hR₁⟩ := readName_inv hR hn
    rw [hs] at hs'; simp only [List.cons.injEq] at hs'; obtain ⟨rfl, rfl⟩ := hs'
    simp only [Parse.pure_ok] at h; obtain ⟨rfl, rfl⟩ := h
    exact leaf_gives hs hR₁ (by simp [Expr.tokens, Expr.words, identWord, htk])
      (by simpa [Expr.wfAt, exprName] using hnr) (fun _ => by simp [Expr.afterOK])
      (by simpa [Expr.words, WordsOK, identWord, htk] using htok (by simp [htk]))
  | regexp v target | number v | bigint v | string v =>
    simp only at h
    rw [Parse.bind_eq (Parse.discard_eq (advance_past hR hs (by rw [hk]; simp)))] at h
    simp only [Parse.pure_ok] at h; obtain ⟨rfl, rfl⟩ := h
    exact leaf_gives hs (hadv (by simp)) (by simp [Expr.tokens, Expr.words, hk]) (by simp [Expr.wfAt])
      (fun _ => by simp [Expr.afterOK]) (by simpa [Expr.words, WordsOK, hk] using htok (by simp [hk]))
  | keyword w =>
    by_cases h1 : w = "true"
    · subst h1; simp only at h
      rw [Parse.bind_eq (Parse.discard_eq (advance_past hR hs (by rw [hk]; simp)))] at h
      simp only [Parse.pure_ok] at h; obtain ⟨rfl, rfl⟩ := h
      exact leaf_gives hs (hadv (by simp)) (by simp [Expr.tokens, Expr.words, keywordWord, hk])
        (by simp [Expr.wfAt]) (fun _ => by simp [Expr.afterOK])
        (by simpa [Expr.words, WordsOK, keywordWord, hk] using htok (by simp [hk]))
    by_cases h2 : w = "false"
    · subst h2; simp only at h
      rw [Parse.bind_eq (Parse.discard_eq (advance_past hR hs (by rw [hk]; simp)))] at h
      simp only [Parse.pure_ok] at h; obtain ⟨rfl, rfl⟩ := h
      exact leaf_gives hs (hadv (by simp)) (by simp [Expr.tokens, Expr.words, keywordWord, hk])
        (by simp [Expr.wfAt]) (fun _ => by simp [Expr.afterOK])
        (by simpa [Expr.words, WordsOK, keywordWord, hk] using htok (by simp [hk]))
    by_cases h3 : w = "null"
    · subst h3; simp only at h
      rw [Parse.bind_eq (Parse.discard_eq (advance_past hR hs (by rw [hk]; simp)))] at h
      simp only [Parse.pure_ok] at h; obtain ⟨rfl, rfl⟩ := h
      exact leaf_gives hs (hadv (by simp)) (by simp [Expr.tokens, Expr.words, keywordWord, hk])
        (by simp [Expr.wfAt]) (fun _ => by simp [Expr.afterOK])
        (by simpa [Expr.words, WordsOK, keywordWord, hk] using htok (by simp [hk]))
    by_cases h4 : w = "new"
    · subst h4; simp only at h; exact hNew _ _ _ hR hT h x r hs hk
    by_cases h5 : w = "this"
    · subst h5; simp only at h
      rw [Parse.bind_eq (Parse.discard_eq (advance_past hR hs (by rw [hk]; simp)))] at h
      simp only [Parse.pure_ok] at h; obtain ⟨rfl, rfl⟩ := h
      exact leaf_gives hs (hadv (by simp)) (by simp [Expr.tokens, Expr.words, keywordWord, hk])
        (by simp [Expr.wfAt]) (fun _ => by simp [Expr.afterOK])
        (by simpa [Expr.words, WordsOK, keywordWord, hk] using htok (by simp [hk]))
    simp at h
  | punct p =>
    by_cases hslash : p = "/"
    · subst hslash; simp at h
    by_cases h1 : p = "("
    · subst h1; simp only at h
      have hR₁ := hadv (by simp)
      rw [Parse.bind_eq (Parse.discard_eq (advance_past hR hs (by rw [hk]; simp))), Parse.bind_ok] at h
      obtain ⟨inner, s₁, hi, h⟩ := h
      have gi := hE _ _ _ hR₁ hT hi
      rw [Parse.bind_ok] at h; obtain ⟨rp, s₂, hrp, h⟩ := h
      obtain ⟨hrk, r₂, hs₂, rfl, hR₂⟩ := expectPunct_inv gi.ready hrp
      rw [Parse.bind_ok] at h; obtain ⟨_, s₃, hra, h⟩ := h
      obtain rfl := refuseArrowLookalike_inv hra
      rw [Parse.bind_eq (Parse.spanFrom_eq _ _)] at h
      simp only [Parse.pure_ok] at h; obtain ⟨rfl, rfl⟩ := h
      obtain ⟨isrc, hi1, hi2, _⟩ := gi.tokens
      refine ⟨hR₂, (Kept.past _ _ _).trans (gi.kept.trans (Kept.past _ _ _)), ⟨x :: isrc ++ [rp], ?_, ?_, ?_⟩,
        ?_, (by
          simpa [Expr.words, punctWord] using WordsOK.cons (ok_punct (T := T) (p := "(") (by decide))
            (gi.ok.append (WordsOK.word (ok_punct (p := ")") (by decide))))),
        (((PastObs.tok hs).trans gi.obs).trans (PastObs.tok hs₂)).of_eq (by simp [Expr.tokens_paren, hk, hrk]), ?_⟩
      · rw [hs, show r = isrc ++ s₁.rest from hi1, hs₂]; simp
      · rw [Expr.tokens_paren]
        simp only [List.map_append, List.map_cons, List.map_nil, List.cons_append, skel_cons, skel_append,
          hk, hrk]
        scan_congr
      · rw [Expr.tokens_paren]; simp [hk]
      · simpa [Expr.wfAt] using gi.wf
      · intro after hf
        simp only [Expr.afterOK, Bool.and_eq_true, notFirst, bne_iff_ne, ne_eq]
        refine ⟨hf.1.2, gi.afterAt _ ?_⟩
        exact hf.past (src := [rp]) (by rw [hs₂]; rfl)
          (ScanEq.of_eq (by simp only [List.map_cons, List.map_nil]; rw [hrk])) (by simp)
          ((PastObs.tok hs₂).of_eq (by simp [hrk]))
          (lastOK_node _ _ _ (Expr.tokens_paren inner) (by simp) (by simp)) _
    by_cases h2 : p = "["
    · subst h2; simp only at h; exact hArr _ _ _ hR hT h
    by_cases h3 : p = "{"
    · subst h3; simp only at h; exact hObj _ _ _ hR hT h
    simp [hslash, h1, h2, h3] at h
  | eof => simp at h

/-- A check that keeps the state, run or not by an `if`, keeps the state. -/
theorem seq_same {c : Prop} {a : ParseM PUnit} {s s₁ : ParseState} (h1 : c → a s = .ok () s₁) (h2 : ¬c → s₁ = s)
    (ha : ∀ s s', a s = .ok () s' → s' = s) : s₁ = s := by
  by_cases hc : c
  · exact ha _ _ (h1 hc)
  · exact h2 hc

theorem skel_one {p : String} (h : skelKind (.punct p) = false) : skel [.punct p] = [] := by
  simp [skel, h]

theorem lhsStep_inv {T : Edition} {f : Nat} {start : Pos} (hE : GivesE T .assign (Parse.parseExpression blk f))
    (hA : GivesArgs T (Parse.parseArguments blk f)) {s₀ : ParseState} {acc acc' : Expr} {b : Bool}
    {st st' : ParseState} (hT : s₀.target = T) (g : GaveE T .lhs s₀ acc st)
    (h : Parse.leftHandSideStep (Parse.parseExpression blk f) (Parse.parseArguments blk f) start acc st = .ok (acc', b) st') :
    GaveE T .lhs s₀ acc' st' := by
  have hR := g.ready
  have hTs : st.target = T := g.kept.target_eq.trans hT
  obtain ⟨x, r, hs⟩ := hR.cons
  obtain ⟨src, hg1, hg2, hg3⟩ := g.tokens
  simp only [Parse.leftHandSideStep] at h
  rw [Parse.bind_eq (Parse.peek_eq hs)] at h
  by_cases hdot : x.isPunct "." = true
  · rw [if_pos hdot] at h
    have hxk : x.kind = .punct "." := by simpa [Token.isPunct] using hdot
    have hne : x.kind ≠ .eof := by rw [hxk]; simp
    have hR₁ := hR.past hs (hR.more hs hne)
    rw [Parse.bind_eq (Parse.discard_eq (advance_past hR hs hne)), Parse.bind_ok] at h
    obtain ⟨_, s₁, hsm, h⟩ := h
    obtain rfl := refuseSplitMember_inv hsm
    rw [Parse.bind_ok] at h; obtain ⟨name, s₂, hn, h⟩ := h
    obtain ⟨nm, r₂, hnk, hs₂, rfl, hR₂⟩ := readPropertyName_inv hR₁ hn
    rw [Parse.bind_eq (Parse.spanFrom_eq _ _)] at h
    simp only [Parse.pure_ok, Prod.mk.injEq] at h; obtain ⟨⟨rfl, _⟩, rfl⟩ := h
    have hskn : skel [nm.kind] = [] := by rcases hnk with h' | h' <;> simp [h', skel, skelKind]
    have hdot0 : skel [TokenKind.punct "."] = [] := skel_one (by decide)
    have hx1 : skel [x.kind, nm.kind] = [] := by
      rw [show [x.kind, nm.kind] = [x.kind] ++ [nm.kind] from rfl, skel_append, hskn, hxk, hdot0]; rfl
    have hx2 : skel (.punct "." :: propertyName name) = [] := by
      rw [show (TokenKind.punct "." :: propertyName name) = [.punct "."] ++ propertyName name from rfl, skel_append,
        hdot0, skel_propertyName]; rfl
    have hnmok : Word.ok T [nm.kind] = true := hTs ▸ hR₁.tok (s := past st x r)
      (by rw [show r = nm :: r₂ from hs₂]; simp)
      (by rcases hnk with h' | h' <;> rw [h'] <;> simp)
    refine ⟨hR₂, g.kept.trans ((Kept.past _ _ _).trans (Kept.past _ _ _)), ⟨src ++ [x, nm], ?_, ?_, ?_⟩, ?_,
      by simpa [Expr.words, punctWord] using g.ok.append (WordsOK.cons (ok_punct (p := ".") (by decide))
        (WordsOK.word (propertyName_ok hnk hnmok))),
      ((g.obs.trans (PastObs.tok hs)).trans (PastObs.tok
        (show (past st x r).rest = nm :: r₂ from hs₂)
        (by rcases hnk with hn | hn <;> simp [hn]))).of_eq
        (by simp [Expr.tokens_member, hxk, propertyName_of_ok hnk hnmok]), ?_⟩
    · rw [hg1, hs, show r = nm :: r₂ from hs₂]; simp
    · rw [Expr.tokens_member]
      simp only [List.map_append, skel_append]
      rw [show [x, nm].map (·.kind) = [x.kind, nm.kind] from rfl, hx1, hx2]
      simpa only [List.append_nil] using hg2
    · rw [Expr.tokens_member]; exact head_append2 (Expr.tokens_ne_nil acc) hg3
    · simpa [Expr.wfAt] using g.wf
    · intro after hf
      simp only [Expr.afterOK]
      apply g.afterAt
      exact hf.past (src := [x, nm]) (by rw [hs, show r = nm :: r₂ from hs₂]; rfl)
        (ScanEq.of_eq (by simp only [List.map_cons, List.map_nil]; rw [hx1, hx2])) (by simp)
        (((PastObs.tok hs).trans (PastObs.tok
          (show (past st x r).rest = nm :: r₂ from hs₂)
          (by rcases hnk with hn | hn <;> simp [hn]))).of_eq
          (by simp [hxk, propertyName_of_ok hnk hnmok]))
        (lastOK_node _ acc.tokens _ (Expr.tokens_member acc name) (by simp) (by simp)) _
  rw [if_neg hdot] at h
  by_cases hlb : x.isPunct "[" = true
  · rw [if_pos hlb] at h
    have hxk : x.kind = .punct "[" := by simpa [Token.isPunct] using hlb
    have hne : x.kind ≠ .eof := by rw [hxk]; simp
    have hR₁ := hR.past hs (hR.more hs hne)
    rw [Parse.bind_eq (Parse.discard_eq (advance_past hR hs hne)), Parse.bind_ok] at h
    obtain ⟨idx, s₁, hi, h⟩ := h
    have gi := hE _ _ _ hR₁ hTs hi
    rw [Parse.bind_ok] at h; obtain ⟨rb, s₂, hrb, h⟩ := h
    obtain ⟨hrk, r₂, hs₂, rfl, hR₂⟩ := expectPunct_inv gi.ready hrb
    rw [Parse.bind_eq (Parse.spanFrom_eq _ _)] at h
    simp only [Parse.pure_ok, Prod.mk.injEq] at h; obtain ⟨⟨rfl, _⟩, rfl⟩ := h
    obtain ⟨isrc, hi1, hi2, _⟩ := gi.tokens
    have hr : r = isrc ++ rb :: r₂ := by rw [show r = isrc ++ s₁.rest from hi1, hs₂]
    refine ⟨hR₂, g.kept.trans ((Kept.past _ _ _).trans (gi.kept.trans (Kept.past _ _ _))),
      ⟨src ++ x :: isrc ++ [rb], ?_, ?_, ?_⟩, ?_, by
        simpa [Expr.words, punctWord] using g.ok.append (WordsOK.cons (ok_punct (p := "[") (by decide))
          (gi.ok.append (WordsOK.word (ok_punct (p := "]") (by decide))))),
      (((g.obs.trans (PastObs.tok hs)).trans gi.obs).trans (PastObs.tok hs₂)).of_eq
        (by simp [Expr.tokens_index, hxk, hrk]), ?_⟩
    · rw [hg1, hs, hr]; simp
    · rw [Expr.tokens_index, List.append_assoc]
      simp only [List.map_append, List.map_cons, List.map_nil, List.cons_append, skel_append, skel_cons,
        hxk, hrk, List.append_assoc]
      scan_congr
    · rw [Expr.tokens_index, List.append_assoc, List.append_assoc]; exact head_append2 (Expr.tokens_ne_nil acc) hg3
    · simp only [Expr.wfAt, Bool.and_eq_true]; exact ⟨g.wf, gi.wf⟩
    · intro after hf
      simp only [Expr.afterOK, Bool.and_eq_true]
      have hfi := hf.past (src := [rb]) (by rw [hs₂]; rfl)
        (ScanEq.of_eq (by simp only [List.map_cons, List.map_nil]; rw [hrk])) (by simp)
        ((PastObs.tok hs₂).of_eq (by simp [hrk]))
        (lastOK_node _ _ _ (Expr.tokens_index acc idx) (by simp) (by simp)) idx.tokens.getLast?
      refine ⟨g.afterAt _ ?_, gi.afterAt _ hfi⟩
      have := hfi.past (src := x :: isrc) (by rw [hs]; exact congrArg (x :: ·) hi1)
        (by simp only [List.map_cons, skel_cons, hxk]; scan_congr) (by simp)
        (((PastObs.tok hs).trans gi.obs).of_eq (by simp [hxk])) (lastOK_of idx [.punct "["] rfl) acc.tokens.getLast?
      simpa [List.append_assoc] using this
  rw [if_neg hlb] at h
  by_cases hlp : x.isPunct "(" = true
  · rw [if_pos hlp, Parse.bind_ok] at h
    obtain ⟨args, s₁, ha, h⟩ := h
    have ga := hA _ _ _ hR hTs ha
    obtain ⟨s₂, hy1, hy2, h⟩ := seq_inv h
    have e2 : s₂ = s₁ := seq_same hy1 hy2 (fun _ _ h' => refuseAsyncArrowLookalike_inv h')
    rw [e2, Parse.bind_eq (Parse.spanFrom_eq _ _)] at h
    simp only [Parse.pure_ok, Prod.mk.injEq] at h; obtain ⟨⟨rfl, _⟩, rfl⟩ := h
    obtain ⟨asrc, ha1, ha2⟩ := ga.tokens
    refine ⟨ga.ready, g.kept.trans ga.kept, ⟨src ++ asrc, ?_, ?_, ?_⟩, ?_,
      by simpa [Expr.words, List.append_assoc] using g.ok.append ((wordsOK_callBreak acc).append ga.ok),
      (g.obs.trans ga.obs).of_eq (by rw [Expr.tokens_call, List.append_assoc, ← tokens_args]), ?_⟩
    · rw [hg1, ha1]; simp
    · rw [Expr.tokens_call, List.append_assoc, ← tokens_args]
      simp only [List.map_append, skel_append]
      scan_congr
    · rw [Expr.tokens_call, List.append_assoc, ← tokens_args]; exact head_append2 (Expr.tokens_ne_nil acc) hg3
    · simp only [Expr.wfAt, Bool.and_eq_true]; exact ⟨g.wf, ga.wf⟩
    · intro after hf
      simp only [Expr.afterOK, Bool.and_eq_true]
      refine ⟨g.afterAt _ ?_, ga.afterAt _ (hf.close _ (by rw [Expr.tokens_call]))⟩
      exact hf.past (src := asrc) ha1 ha2 (by rw [tokens_args]; simp) ga.obs
        (lastOK_node _ acc.tokens _ (by rw [Expr.tokens_call, tokens_args]; simp) (by rw [tokens_args]; simp)
          (by rw [tokens_args]; simp)) _
  rw [if_neg hlp] at h
  by_cases hq : x.isPunct "?." = true
  · rw [if_pos hq, Parse.bind_ok] at h
    obtain ⟨_, s₀, hrf, h⟩ := h
    obtain ⟨hs₀, hsup⟩ := requireFeature_inv hrf
    rw [hs₀] at h
    have hxk : x.kind = .punct "?." := by simpa [Token.isPunct] using hq
    have hne : x.kind ≠ .eof := by rw [hxk]; simp
    have hR₁ := hR.past hs (hR.more hs hne)
    rw [Parse.bind_eq (Parse.discard_eq (advance_past hR hs hne))] at h
    obtain ⟨lb, r₁, hslb⟩ := hR₁.cons
    rw [Parse.bind_eq (Parse.peek_eq hslb)] at h
    by_cases hbr : lb.isPunct "[" = true
    · rw [if_pos hbr] at h
      have hlbk : lb.kind = .punct "[" := by simpa [Token.isPunct] using hbr
      have hlbne : lb.kind ≠ .eof := by rw [hlbk]; simp
      have hRlb := hR₁.past hslb (hR₁.more hslb hlbne)
      rw [Parse.bind_eq (Parse.discard_eq (advance_past hR₁ hslb hlbne)), Parse.bind_ok] at h
      obtain ⟨idx, s₁, hi, h⟩ := h
      have gi := hE _ _ _ hRlb hTs hi
      rw [Parse.bind_ok] at h
      obtain ⟨rb, s₂, hrb, h⟩ := h
      obtain ⟨hrk, r₂, hs₂, rfl, hR₂⟩ := expectPunct_inv gi.ready hrb
      rw [Parse.bind_eq (Parse.spanFrom_eq _ _)] at h
      simp only [Parse.pure_ok, Prod.mk.injEq] at h
      obtain ⟨⟨rfl, _⟩, rfl⟩ := h
      obtain ⟨isrc, hi1, hi2, _⟩ := gi.tokens
      have hr₁ : r₁ = isrc ++ rb :: r₂ := by
        rw [show r₁ = isrc ++ s₁.rest from hi1, hs₂]
      have hr : r = lb :: (isrc ++ rb :: r₂) := by
        change r = lb :: r₁ at hslb
        rw [hslb, hr₁]
      refine ⟨hR₂, g.kept.trans ((Kept.past _ _ _).trans
        ((Kept.past _ _ _).trans (gi.kept.trans (Kept.past _ _ _)))),
        ⟨src ++ x :: lb :: isrc ++ [rb], ?_, ?_, ?_⟩, ?_, by
          simpa [Expr.words, punctWord] using g.ok.append
            (WordsOK.cons (ok_punct (p := "?.") (by decide))
              (WordsOK.cons (ok_punct (p := "[") (by decide))
                (gi.ok.append (WordsOK.word (ok_punct (p := "]") (by decide)))))),
          ((((g.obs.trans (PastObs.tok hs)).trans (PastObs.tok hslb)).trans gi.obs).trans
            (PastObs.tok hs₂)).of_eq (by simp [Expr.tokens_optIndex, hxk, hlbk, hrk]), ?_⟩
      · rw [hg1, hs, hr]; simp
      · rw [Expr.tokens_optIndex, List.append_assoc]
        simp only [List.map_append, List.map_cons, List.map_nil, List.cons_append,
          skel_append, skel_cons, hxk, hlbk, hrk, List.append_assoc]
        scan_congr
      · rw [Expr.tokens_optIndex, List.append_assoc, List.append_assoc]
        exact head_append2 (Expr.tokens_ne_nil acc) hg3
      · simp only [Expr.wfAt, Bool.and_eq_true]
        exact ⟨hTs ▸ hsup, g.wf, gi.wf⟩
      · intro after hf
        simp only [Expr.afterOK, Bool.and_eq_true]
        have hfi := hf.past (src := [rb]) (by rw [hs₂]; rfl)
          (ScanEq.of_eq (by simp only [List.map_cons, List.map_nil]; rw [hrk])) (by simp)
          ((PastObs.tok hs₂).of_eq (by simp [hrk]))
          (lastOK_node _ _ _ (Expr.tokens_optIndex acc idx) (by simp) (by simp)) idx.tokens.getLast?
        refine ⟨g.afterAt _ ?_, gi.afterAt _ hfi⟩
        have := hfi.past (src := x :: lb :: isrc) (by rw [hs, hr, ← hr₁, show r₁ = isrc ++ s₁.rest from hi1]; rfl)
          (by simp only [List.map_cons, skel_cons, hxk, hlbk]; scan_congr) (by simp)
          ((((PastObs.tok hs).trans (PastObs.tok hslb)).trans gi.obs).of_eq (by simp [hxk, hlbk]))
          (lastOK_of idx [.punct "?.", .punct "["] rfl) acc.tokens.getLast?
        simpa [List.append_assoc] using this
    rw [if_neg hbr, Parse.pure_bind, Parse.bind_ok] at h
    obtain ⟨_, s₁, hsm, h⟩ := h
    obtain rfl := refuseSplitMember_inv hsm
    rw [Parse.bind_ok] at h; obtain ⟨name, s₂, hn, h⟩ := h
    obtain ⟨nm, r₂, hnk, hs₂, rfl, hR₂⟩ := readPropertyName_inv hR₁ hn
    rw [Parse.bind_eq (Parse.spanFrom_eq _ _)] at h
    simp only [Parse.pure_ok, Prod.mk.injEq] at h; obtain ⟨⟨rfl, _⟩, rfl⟩ := h
    have hskn : skel [nm.kind] = [] := by rcases hnk with h' | h' <;> simp [h', skel, skelKind]
    have hdot0 : skel [TokenKind.punct "?."] = [] := skel_one (by decide)
    have hx1 : skel [x.kind, nm.kind] = [] := by
      rw [show [x.kind, nm.kind] = [x.kind] ++ [nm.kind] from rfl, skel_append, hskn, hxk, hdot0]; rfl
    have hx2 : skel (.punct "?." :: propertyName name) = [] := by
      rw [show (TokenKind.punct "?." :: propertyName name) = [.punct "?."] ++ propertyName name from rfl,
        skel_append, hdot0, skel_propertyName]; rfl
    have hnmok : Word.ok T [nm.kind] = true := hTs ▸ hR₁.tok (s := past st x r)
      (by rw [show r = nm :: r₂ from hs₂]; simp)
      (by rcases hnk with h' | h' <;> rw [h'] <;> simp)
    refine ⟨hR₂, g.kept.trans ((Kept.past _ _ _).trans (Kept.past _ _ _)), ⟨src ++ [x, nm], ?_, ?_, ?_⟩, ?_,
      by simpa [Expr.words, punctWord] using g.ok.append (WordsOK.cons (ok_punct (p := "?.") (by decide))
        (WordsOK.word (propertyName_ok hnk hnmok))),
      ((g.obs.trans (PastObs.tok hs)).trans (PastObs.tok
        (show (past st x r).rest = nm :: r₂ from hs₂)
        (by rcases hnk with hn | hn <;> simp [hn]))).of_eq
        (by simp [Expr.tokens_optMember, hxk, propertyName_of_ok hnk hnmok]), ?_⟩
    · rw [hg1, hs, show r = nm :: r₂ from hs₂]; simp
    · rw [Expr.tokens_optMember]
      simp only [List.map_append, skel_append]
      rw [show [x, nm].map (·.kind) = [x.kind, nm.kind] from rfl, hx1, hx2]
      simpa only [List.append_nil] using hg2
    · rw [Expr.tokens_optMember]; exact head_append2 (Expr.tokens_ne_nil acc) hg3
    · simp only [Expr.wfAt, Bool.and_eq_true]; exact ⟨hTs ▸ hsup, g.wf⟩
    · intro after hf
      simp only [Expr.afterOK]
      apply g.afterAt
      exact hf.past (src := [x, nm]) (by rw [hs, show r = nm :: r₂ from hs₂]; rfl)
        (ScanEq.of_eq (by simp only [List.map_cons, List.map_nil]; rw [hx1, hx2])) (by simp)
        (((PastObs.tok hs).trans (PastObs.tok
          (show (past st x r).rest = nm :: r₂ from hs₂)
          (by rcases hnk with hn | hn <;> simp [hn]))).of_eq
          (by simp [hxk, propertyName_of_ok hnk hnmok]))
        (lastOK_node _ acc.tokens _ (Expr.tokens_optMember acc name) (by simp) (by simp)) _
  rw [if_neg hq] at h
  by_cases hb : (x.isPunct "!" && !x.newlineBefore) = true
  · rw [if_pos hb] at h; exact absurd h (Parse.failAt_ne_ok _ _ _ _ _)
  rw [if_neg hb] at h
  simp only [Parse.pure_ok, Prod.mk.injEq] at h; obtain ⟨⟨rfl, _⟩, rfl⟩ := h
  exact g

theorem parseLeftHandSide_gives {T : Edition} {f : Nat} (hE : GivesE T .assign (Parse.parseExpression blk f))
    (hA : GivesArgs T (Parse.parseArguments blk f)) (hP : GivesE T .primary (Parse.parsePrimary blk f)) :
    GivesE T .lhs (Parse.parseLeftHandSide blk (f + 1)) := by
  intro s e s' hR hT h
  obtain ⟨x, r, hs⟩ := hR.cons
  simp only [Parse.parseLeftHandSide] at h
  rw [Parse.bind_eq (Parse.peek_eq hs), Parse.bind_eq (Parse.budget_eq _), Parse.bind_ok] at h
  obtain ⟨p, s₁, hp, h⟩ := h
  have gp := (hP _ _ _ hR hT hp).lift wfAt_lhs_of_primary
  exact (iterate_inv (I := fun a st => GaveE T .lhs s a st)
    (fun _ _ _ _ _ hI hst => lhsStep_inv hE hA hT hI hst) _ p s₁ e s' gp h).1

/-! #### The words of printed lines -/

/-- The name that `readName` read lexes back. -/
theorem readName_words {T : Edition} {s s' : ParseState} {n : String} (h : Ready s) (hT : s.target = T)
    (he : Parse.readName s = .ok n s') : Word.ok T (identWord n) = true := by
  obtain ⟨t, r, htk, _, hs, _, _⟩ := readName_inv h he
  have := hT ▸ h.tok (x := t) (by simp [hs]) (by simp [htk])
  simpa [identWord, htk] using this

theorem typeAnnotation_ok {T : Edition} {a : Option TypeExpr} (ht : ∀ t, a = some t → WordsOK T t.words) :
    WordsOK T (typeAnnotation a) := by
  cases a with
  | none => exact WordsOK.nil
  | some t => have := ht t rfl; simp only [typeAnnotation]; words_ok

theorem optionalMark_ok {T : Edition} : ∀ o : Bool, WordsOK T (optionalMark o)
  | false => WordsOK.nil
  | true => WordsOK.word (ok_punct (by decide))

theorem Param.wordsOK {T : Edition} (p : Param) (hn : Word.ok T (identWord p.name) = true)
    (ht : ∀ t, p.type = some t → WordsOK T t.words) : WordsOK T p.words := by
  have h1 := typeAnnotation_ok ht
  unfold Param.words
  exact WordsOK.cons hn ((optionalMark_ok p.optional).append h1)

/-- What `readOptionalMark` reads: nothing, or a `?` where an optional
parameter may stand. -/
theorem readOptionalMark_inv {ok b : Bool} {s s' : ParseState} (hR : Ready s)
    (h : Parse.readOptionalMark ok s = .ok b s') :
    (b = false ∧ s' = s) ∨
      (b = true ∧ ok = true ∧ ∃ q r, s.rest = q :: r ∧ q.kind = .punct "?" ∧ s' = past s q r ∧ Ready s') := by
  obtain ⟨x, r, hs⟩ := hR.cons
  simp only [Parse.readOptionalMark] at h
  rw [Parse.bind_eq (Parse.peek_eq hs)] at h
  by_cases hq : x.isPunct "?" = true
  · have hk : x.kind = .punct "?" := by simpa [Token.isPunct] using hq
    have hne : x.kind ≠ .eof := by rw [hk]; simp
    rw [if_pos hq] at h
    obtain ⟨hok, h⟩ := fail_inv h
    rw [Parse.bind_eq (Parse.discard_eq (advance_past hR hs hne))] at h
    simp only [Parse.pure_ok] at h
    obtain ⟨rfl, rfl⟩ := h
    exact .inr ⟨rfl, by simpa using hok, x, r, hs, hk, rfl, hR.past hs (hR.more hs hne)⟩
  · rw [if_neg hq] at h
    cases h
    exact .inl ⟨rfl, rfl⟩

/-- After a name, `readOptionalMark` leaves a ready state, and reads the
skeleton of the `?` it gives. -/
theorem readOptionalMark_past {ok b : Bool} {s s' : ParseState} (hR : Ready s)
    (h : Parse.readOptionalMark ok s = .ok b s') :
    Ready s' ∧ Kept s s' ∧ PastSkel s s' (skel (optionalMark b).flatten) ∧ (ok = false → b = false) ∧
      PastObs s s' (optionalMark b).flatten := by
  rcases readOptionalMark_inv hR h with ⟨rfl, rfl⟩ | ⟨rfl, hok, q, r, hq1, hq2, rfl, hR'⟩
  · exact ⟨hR, Kept.refl _, (PastSkel.refl _).of_eq (by simp [optionalMark, skel]), fun _ => rfl,
      (PastObs.refl _).of_eq (by simp [optionalMark])⟩
  · exact ⟨hR', Kept.past _ _ _, (PastSkel.tok hq1).of_eq (by simp [optionalMark, punctWord, hq2]),
      by simp [hok], (PastObs.tok hq1).of_eq (by simp [optionalMark, punctWord, hq2])⟩

theorem parseParam_wf {T : Edition} {ok isField : Bool} :
    GivesW T (fun p : Param => Param.wf p = true ∧ WordsOK T p.words) (Parse.parseParam ok isField) := by
  intro s p s' hR hT h
  obtain ⟨x, r, hs⟩ := hR.cons
  simp only [Parse.parseParam] at h
  rw [Parse.bind_eq (Parse.peek_eq hs)] at h
  obtain ⟨_, h⟩ := fail_inv h
  obtain ⟨_, h⟩ := fail_inv h
  obtain ⟨_, h⟩ := fail_inv h
  rw [Parse.bind_ok] at h; obtain ⟨name, s₁, hn, h⟩ := h
  have hnok := readName_words hR hT hn
  obtain ⟨tn, r₁, _, hnr, _, rfl, hR₀⟩ := readName_inv hR hn
  have hname : exprName name = true := by simpa [exprName] using hnr
  rw [Parse.bind_ok] at h; obtain ⟨b, s₁, hm, h⟩ := h
  obtain ⟨hR₁, hK₁, -, -⟩ := readOptionalMark_past hR₀ hm
  have hT₁ : s₁.target = T := hK₁.target_eq.trans hT
  obtain ⟨y, r₂, hs₂⟩ := hR₁.cons
  rw [Parse.bind_eq (Parse.peek_eq hs₂)] at h
  by_cases hc : y.isPunct ":" = true
  · have hne : y.kind ≠ .eof := by simp [Token.isPunct] at hc; rw [hc]; simp
    rw [if_pos hc, Parse.bind_eq (Parse.discard_eq (advance_past hR₁ hs₂ hne)), Parse.bind_eq (Parse.budget_eq _),
      Parse.bind_ok] at h
    obtain ⟨ty, s₂, hty, h⟩ := h
    obtain ⟨htwo, hR₂, hK₂⟩ := (types_give T _).1 _ _ _ (hR₁.past hs₂ (hR₁.more hs₂ hne)) hT₁ hty
    have htw := both_left htwo
    rw [Parse.pure_bind] at h
    obtain ⟨z, r₃, hs₃⟩ := hR₂.cons
    rw [Parse.bind_eq (Parse.peek_eq hs₃)] at h
    obtain ⟨_, h⟩ := fail_inv h
    rw [Parse.bind_eq (Parse.spanFrom_eq _ _)] at h
    simp only [Parse.pure_ok] at h; obtain ⟨rfl, rfl⟩ := h
    exact ⟨hR₂, (Kept.past _ _ _).trans (hK₁.trans ((Kept.past _ _ _).trans hK₂)), by simp [Param.wf, hname, htw],
      Param.wordsOK _ hnok (fun t ht => by simp at ht; subst ht; exact both_right htwo)⟩
  · rw [if_neg hc, Parse.pure_bind] at h
    rw [Parse.bind_eq (Parse.peek_eq hs₂)] at h
    obtain ⟨_, h⟩ := fail_inv h
    rw [Parse.bind_eq (Parse.spanFrom_eq _ _)] at h
    simp only [Parse.pure_ok] at h; obtain ⟨rfl, rfl⟩ := h
    exact ⟨hR₁, (Kept.past _ _ _).trans hK₁, by simp [Param.wf, hname],
      Param.wordsOK _ hnok (fun t ht => by simp at ht)⟩

/-- An arrow function's parameter is never optional. -/
theorem parseParam_notOptional {s s' : ParseState} {p : Param} (hR : Ready s)
    (h : Parse.parseParam false false s = .ok p s') : p.optional = false := by
  obtain ⟨x, r, hs⟩ := hR.cons
  simp only [Parse.parseParam] at h
  rw [Parse.bind_eq (Parse.peek_eq hs)] at h
  obtain ⟨_, h⟩ := fail_inv h
  obtain ⟨_, h⟩ := fail_inv h
  obtain ⟨_, h⟩ := fail_inv h
  rw [Parse.bind_ok] at h; obtain ⟨name, s₁, hn, h⟩ := h
  obtain ⟨tn, r₁, _, _, _, rfl, hR₀⟩ := readName_inv hR hn
  rw [Parse.bind_ok] at h; obtain ⟨b, s₁, hm, h⟩ := h
  obtain ⟨hR₁, -, -, hb, -⟩ := readOptionalMark_past hR₀ hm
  have hb' := hb rfl
  subst hb'
  obtain ⟨y, r₂, hs₂⟩ := hR₁.cons
  rw [Parse.bind_eq (Parse.peek_eq hs₂)] at h
  by_cases hc : y.isPunct ":" = true
  · have hne : y.kind ≠ .eof := by simp [Token.isPunct] at hc; rw [hc]; simp
    rw [if_pos hc, Parse.bind_eq (Parse.discard_eq (advance_past hR₁ hs₂ hne)), Parse.bind_eq (Parse.budget_eq _),
      Parse.bind_ok] at h
    obtain ⟨ty, s₂, hty, h⟩ := h
    obtain ⟨-, hR₂, -⟩ := (types_give _ _).1 _ _ _ (hR₁.past hs₂ (hR₁.more hs₂ hne)) rfl hty
    rw [Parse.pure_bind] at h
    obtain ⟨z, r₃, hs₃⟩ := hR₂.cons
    rw [Parse.bind_eq (Parse.peek_eq hs₃)] at h
    obtain ⟨_, h⟩ := fail_inv h
    rw [Parse.bind_eq (Parse.spanFrom_eq _ _)] at h
    simp only [Parse.pure_ok] at h; obtain ⟨rfl, rfl⟩ := h
    rfl
  · rw [if_neg hc, Parse.pure_bind] at h
    rw [Parse.bind_eq (Parse.peek_eq hs₂)] at h
    obtain ⟨_, h⟩ := fail_inv h
    rw [Parse.bind_eq (Parse.spanFrom_eq _ _)] at h
    simp only [Parse.pure_ok] at h; obtain ⟨rfl, rfl⟩ := h
    rfl

/-! ### Array destructuring -/

/-- The names of the places of an array pattern: each is one that the parser
allows as a name, and each lexes back. -/
def PlacesOK (T : Edition) (xs : List (Option String)) : Prop :=
  ∀ x ∈ xs, ∀ n ∈ x, exprName n = true ∧ Word.ok T (identWord n) = true

theorem PlacesOK.push {T : Edition} {acc : Array (Option String)} {x : Option String}
    (h : PlacesOK T acc.toList) (hx : ∀ n ∈ x, exprName n = true ∧ Word.ok T (identWord n) = true) :
    PlacesOK T (acc.push x).toList := by
  intro y hy
  simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hy
  rcases hy with hy | rfl
  · exact h y hy
  · exact hx

/-- One step of the loop over the places of a pattern keeps the state ready
and the names allowed. A step that stops leaves a `...` next, or it read a
name. -/
theorem placeStep_inv {T : Edition} {s₀ : ParseState} (hT : s₀.target = T)
    {acc acc' : Array (Option String)} {b : Bool} {s s' : ParseState}
    (hI : Ready s ∧ Kept s₀ s ∧ PlacesOK T acc.toList)
    (h : Parse.placeStep acc s = .ok (acc', b) s') :
    (Ready s' ∧ Kept s₀ s' ∧ PlacesOK T acc'.toList) ∧
      (b = false → (∃ y r, s'.rest = y :: r ∧ y.kind = .punct "...") ∨ ∃ n, acc' = acc.push (some n)) := by
  obtain ⟨hR, hK, hall⟩ := hI
  obtain ⟨x, r, hs⟩ := hR.cons
  simp only [Parse.placeStep] at h
  rw [Parse.bind_eq (Parse.peek_eq hs)] at h
  by_cases h1 : x.isPunct "..." = true
  · rw [if_pos h1] at h; simp only [Parse.pure_ok, Prod.mk.injEq] at h; obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
    exact ⟨⟨hR, hK, hall⟩, fun _ => .inl ⟨x, r, hs, by simpa [Token.isPunct] using h1⟩⟩
  rw [if_neg h1, Parse.pure_bind] at h
  by_cases h2 : x.isPunct "," = true
  · have hxne : x.kind ≠ .eof := by simp [Token.isPunct] at h2; rw [h2]; simp
    rw [if_pos h2, Parse.bind_eq (Parse.discard_eq (advance_past hR hs hxne))] at h
    simp only [Parse.pure_ok, Prod.mk.injEq] at h; obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
    exact ⟨⟨hR.past hs (hR.more hs hxne), hK.trans (Kept.past _ _ _), hall.push (by simp)⟩, by simp⟩
  rw [if_neg h2, Parse.pure_bind] at h
  obtain ⟨_, h⟩ := fail_inv h
  obtain ⟨_, h⟩ := fail_inv h
  rw [Parse.bind_ok] at h; obtain ⟨name, s₂, hn, h⟩ := h
  have hnok := readName_words hR (hK.target_eq.trans hT) hn
  obtain ⟨tn, r₂, _, hnr, _, rfl, hR₂⟩ := readName_inv hR hn
  obtain ⟨z, r₃, hs₃⟩ := hR₂.cons
  rw [Parse.bind_eq (Parse.peek_eq hs₃)] at h
  obtain ⟨_, h⟩ := fail_inv h
  have hall' : PlacesOK T (acc.push (some name)).toList :=
    hall.push (fun n hn' => by simp at hn'; subst hn'; exact ⟨by simpa [exprName] using hnr, hnok⟩)
  have hK₂ : Kept s₀ (past s tn r₂) := hK.trans (Kept.past _ _ _)
  by_cases h3 : z.isPunct "]" = true
  · rw [if_pos h3] at h; simp only [Parse.pure_ok, Prod.mk.injEq] at h; obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
    exact ⟨⟨hR₂, hK₂, hall'⟩, fun _ => .inr ⟨name, rfl⟩⟩
  rw [if_neg h3, Parse.pure_bind] at h
  by_cases hc : z.isPunct "," = true
  rotate_left; · rw [if_neg hc] at h; exact absurd h (unexpected_bind_ne_ok _ _ _ _ _ _)
  rw [if_pos hc, Parse.pure_bind] at h
  have hzne : z.kind ≠ .eof := by simp [Token.isPunct] at hc; rw [hc]; simp
  rw [Parse.bind_eq (Parse.discard_eq (advance_past hR₂ hs₃ hzne))] at h
  simp only [Parse.pure_ok, Prod.mk.injEq] at h; obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
  exact ⟨⟨hR₂.past hs₃ (hR₂.more hs₃ hzne), hK₂.trans (Kept.past _ _ _), hall'⟩, by simp⟩

/-- `readRest` reads an allowed name after a `...`, or nothing when no `...`
comes. -/
theorem readRest_inv {T : Edition} {s s' : ParseState} {res : Option String} (hR : Ready s) (hT : s.target = T)
    (h : Parse.readRest s = .ok res s') :
    Ready s' ∧ Kept s s' ∧ (∀ n ∈ res, exprName n = true ∧ Word.ok T (identWord n) = true) ∧
      (res = none → ∀ y ∈ s.rest.head?, y.kind ≠ .punct "...") := by
  obtain ⟨x, r, hs⟩ := hR.cons
  simp only [Parse.readRest] at h
  rw [Parse.bind_eq (Parse.peek_eq hs)] at h
  by_cases h1 : (!x.isPunct "...") = true
  · rw [if_pos h1] at h; simp only [Parse.pure_ok] at h; obtain ⟨rfl, rfl⟩ := h
    refine ⟨hR, Kept.refl _, by simp, fun _ y hy => ?_⟩
    simp [hs] at hy; subst hy; intro hk; simp [Token.isPunct, hk] at h1
  rw [if_neg h1, Parse.pure_bind] at h
  have hxne : x.kind ≠ .eof := by simp [Token.isPunct] at h1; rw [h1]; simp
  have hR₁ := hR.past hs (hR.more hs hxne)
  rw [Parse.bind_eq (Parse.discard_eq (advance_past hR hs hxne))] at h
  obtain ⟨y, r₁, hs₁⟩ := hR₁.cons
  rw [Parse.bind_eq (Parse.peek_eq hs₁)] at h
  obtain ⟨_, h⟩ := fail_inv h
  rw [Parse.bind_ok] at h; obtain ⟨name, s₂, hn, h⟩ := h
  have hnok := readName_words hR₁ hT hn
  obtain ⟨tn, r₂, _, hnr, _, rfl, hR₂⟩ := readName_inv hR₁ hn
  obtain ⟨z, r₃, hs₃⟩ := hR₂.cons
  rw [Parse.bind_eq (Parse.peek_eq hs₃)] at h
  obtain ⟨_, h⟩ := fail_inv h
  obtain ⟨_, h⟩ := fail_inv h
  simp only [Parse.pure_ok] at h; obtain ⟨rfl, rfl⟩ := h
  exact ⟨hR₂, (Kept.past _ _ _).trans (Kept.past _ _ _),
    fun n hn' => by simp at hn'; subst hn'; exact ⟨by simpa [exprName] using hnr, hnok⟩, fun h => by simp at h⟩

/-- `readAnnotation` reads a well-formed type after a `:`, or nothing. -/
theorem readAnnotation_inv {T : Edition} {s s' : ParseState} {ty : Option TypeExpr} (hR : Ready s)
    (hT : s.target = T) (h : Parse.readAnnotation s = .ok ty s') :
    Ready s' ∧ Kept s s' ∧ (match (generalizing := false) ty with | some t => t.wf | none => true) = true ∧
      ∀ t, ty = some t → WordsOK T t.words := by
  obtain ⟨x, r, hs⟩ := hR.cons
  simp only [Parse.readAnnotation] at h
  rw [Parse.bind_eq (Parse.peek_eq hs)] at h
  by_cases h1 : (!x.isPunct ":") = true
  · rw [if_pos h1] at h; simp only [Parse.pure_ok] at h; obtain ⟨rfl, rfl⟩ := h
    exact ⟨hR, Kept.refl _, rfl, fun _ h => by simp at h⟩
  rw [if_neg h1, Parse.pure_bind] at h
  have hxne : x.kind ≠ .eof := by simp [Token.isPunct] at h1; rw [h1]; simp
  have hR₁ := hR.past hs (hR.more hs hxne)
  rw [Parse.bind_eq (Parse.discard_eq (advance_past hR hs hxne)), Parse.bind_eq (Parse.budget_eq _),
    Parse.bind_ok] at h
  obtain ⟨t, s₂, hty, h⟩ := h
  obtain ⟨htwo, hR₂, hK₂⟩ := (types_give T _).1 _ _ _ hR₁ hT hty
  simp only [Parse.pure_ok] at h; obtain ⟨rfl, rfl⟩ := h
  exact ⟨hR₂, (Kept.past _ _ _).trans hK₂, both_left htwo, fun t' h => by simp at h; subst h; exact both_right htwo⟩

theorem patternElemWords_ok {T : Edition} : ∀ xs : List (Option String), PlacesOK T xs →
    WordsOK T (patternElemWords xs)
  | [], _ => WordsOK.nil
  | x :: ys, h => by
    have hx : WordsOK T (x.map identWord).toList := by
      cases x with
      | none => exact WordsOK.nil
      | some n => exact WordsOK.word (h (some n) (by simp) n (by simp)).2
    cases ys with
    | nil => simpa [patternElemWords] using hx
    | cons y ys =>
      have ih := patternElemWords_ok (y :: ys) (fun z hz => h z (by simp_all))
      simp only [patternElemWords]
      words_ok

theorem ArrayPattern.wordsOK {T : Edition} (p : ArrayPattern) (he : PlacesOK T p.elems)
    (hr : ∀ n ∈ p.rest, Word.ok T (identWord n) = true) : WordsOK T p.words := by
  have h1 := patternElemWords_ok p.elems he
  have h2 : WordsOK T (match p.rest with
      | some r => (if p.elems.isEmpty then [] else [punctWord ","]) ++ [punctWord "...", identWord r]
      | none => []) := by
    cases h : p.rest with
    | none => exact WordsOK.nil
    | some r =>
      have h3 : WordsOK T (if p.elems.isEmpty then [] else [punctWord ","]) := by
        split
        · exact WordsOK.nil
        · exact WordsOK.word (ok_punct (by decide))
      exact h3.append (WordsOK.cons (ok_punct (by decide)) (WordsOK.word (hr r (by simp [h]))))
  unfold ArrayPattern.words
  words_ok

/-- What `readPattern` gives: a well-formed pattern whose words lex back. -/
theorem readPattern_inv {T : Edition} {s s' : ParseState} {p : ArrayPattern} (hR : Ready s) (hT : s.target = T)
    (h : Parse.readPattern s = .ok p s') : Ready s' ∧ Kept s s' ∧ p.wf = true ∧ WordsOK T p.words := by
  simp only [Parse.readPattern] at h
  rw [Parse.bind_ok] at h; obtain ⟨_, s₂, hadv, h⟩ := h
  obtain ⟨hR₂, hK₂⟩ := discard_advance_ready hR hadv
  rw [Parse.bind_eq (Parse.budget_eq _), Parse.bind_ok] at h
  obtain ⟨elems, s₃, hit, h⟩ := h
  have hT₂ : s₂.target = T := hK₂.target_eq.trans hT
  obtain ⟨⟨hR₃, hK₃, hel⟩, a₁, s₁', hI₁, hlast⟩ := iterate_inv
    (I := fun a st => Ready st ∧ Kept s₂ st ∧ PlacesOK T a.toList)
    (fun _ _ _ _ _ hI hst => (placeStep_inv hT₂ hI hst).1) _ #[] _ elems s₃
    ⟨hR₂, Kept.refl _, by simp [PlacesOK]⟩ hit
  have hend := (placeStep_inv hT₂ hI₁ hlast).2 rfl
  rw [Parse.bind_ok] at h; obtain ⟨rest, s₄, hrr, h⟩ := h
  have hT₃ : s₃.target = T := hK₃.target_eq.trans hT₂
  obtain ⟨hR₄, hK₄, hrok, hrnone⟩ := readRest_inv hR₃ hT₃ hrr
  rw [Parse.bind_ok] at h; obtain ⟨cb, s₅, hcl, h⟩ := h
  obtain ⟨_, r₅, _, rfl, hR₅⟩ := expectPunct_inv hR₄ hcl
  simp only [Parse.pure_ok] at h; obtain ⟨rfl, rfl⟩ := h
  refine ⟨hR₅, hK₂.trans (hK₃.trans (hK₄.trans (Kept.past _ _ _))), ?_,
    ArrayPattern.wordsOK _ hel fun n hn => (hrok n hn).2⟩
  simp only [ArrayPattern.wf, Bool.and_eq_true, List.all_eq_true]
  refine ⟨⟨fun y hy => ?_, ?_⟩, ?_⟩
  · cases y with
    | none => rfl
    | some n => simpa using (hel (some n) hy n (by simp)).1
  · cases rest with
    | none => rfl
    | some n => simpa using (hrok n (by simp)).1
  · cases rest with
    | some _ => rfl
    | none =>
      rcases hend with ⟨y, r', hy, hk⟩ | ⟨n, hn⟩
      · exact absurd hk (hrnone rfl y (by simp [hy]))
      · simp [ArrayPattern.endsWell, hn]

/-- A step of the loop over the places of a pattern passes only names, `,`
and nothing that the skeleton keeps. -/
theorem placeStep_quiet {acc acc' : Array (Option String)} {b : Bool} {s s' : ParseState} (hR : Ready s)
    (h : Parse.placeStep acc s = .ok (acc', b) s') : Ready s' ∧ PastSkel s s' [] := by
  obtain ⟨x, r, hs⟩ := hR.cons
  simp only [Parse.placeStep] at h
  rw [Parse.bind_eq (Parse.peek_eq hs)] at h
  by_cases h1 : x.isPunct "..." = true
  · rw [if_pos h1] at h; simp only [Parse.pure_ok, Prod.mk.injEq] at h; obtain ⟨_, rfl⟩ := h
    exact ⟨hR, PastSkel.refl _⟩
  rw [if_neg h1, Parse.pure_bind] at h
  by_cases h2 : x.isPunct "," = true
  · have hxk : x.kind = .punct "," := by simpa [Token.isPunct] using h2
    have hxne : x.kind ≠ .eof := by rw [hxk]; simp
    rw [if_pos h2, Parse.bind_eq (Parse.discard_eq (advance_past hR hs hxne))] at h
    simp only [Parse.pure_ok, Prod.mk.injEq] at h; obtain ⟨_, rfl⟩ := h
    exact ⟨hR.past hs (hR.more hs hxne), (PastSkel.tok hs).of_eq (by simp [hxk, skel, skelKind])⟩
  rw [if_neg h2, Parse.pure_bind] at h
  obtain ⟨_, h⟩ := fail_inv h
  obtain ⟨_, h⟩ := fail_inv h
  rw [Parse.bind_ok] at h; obtain ⟨name, s₂, hn, h⟩ := h
  obtain ⟨tn, r₂, htk, _, hs₀, rfl, hR₂⟩ := readName_inv hR hn
  have hP₀ : PastSkel s (past s tn r₂) [] := (PastSkel.tok hs₀).of_eq (by simp [htk, skel, skelKind])
  obtain ⟨z, r₃, hs₃⟩ := hR₂.cons
  rw [Parse.bind_eq (Parse.peek_eq hs₃)] at h
  obtain ⟨_, h⟩ := fail_inv h
  by_cases h3 : z.isPunct "]" = true
  · rw [if_pos h3] at h; simp only [Parse.pure_ok, Prod.mk.injEq] at h; obtain ⟨_, rfl⟩ := h
    exact ⟨hR₂, hP₀⟩
  rw [if_neg h3, Parse.pure_bind] at h
  by_cases hc : z.isPunct "," = true
  rotate_left; · rw [if_neg hc] at h; exact absurd h (unexpected_bind_ne_ok _ _ _ _ _ _)
  rw [if_pos hc, Parse.pure_bind] at h
  have hzk : z.kind = .punct "," := by simpa [Token.isPunct] using hc
  have hzne : z.kind ≠ .eof := by rw [hzk]; simp
  rw [Parse.bind_eq (Parse.discard_eq (advance_past hR₂ hs₃ hzne))] at h
  simp only [Parse.pure_ok, Prod.mk.injEq] at h; obtain ⟨_, rfl⟩ := h
  exact ⟨hR₂.past hs₃ (hR₂.more hs₃ hzne),
    (hP₀.trans (PastSkel.tok hs₃)).of_eq (by simp [hzk, skel, skelKind])⟩

/-- `readRest` passes a `...` and a name, or nothing. -/
theorem readRest_quiet {s s' : ParseState} {res : Option String} (hR : Ready s)
    (h : Parse.readRest s = .ok res s') : PastSkel s s' [] := by
  obtain ⟨x, r, hs⟩ := hR.cons
  simp only [Parse.readRest] at h
  rw [Parse.bind_eq (Parse.peek_eq hs)] at h
  by_cases h1 : (!x.isPunct "...") = true
  · rw [if_pos h1] at h; simp only [Parse.pure_ok] at h; obtain ⟨_, rfl⟩ := h
    exact PastSkel.refl _
  rw [if_neg h1, Parse.pure_bind] at h
  have hxk : x.kind = .punct "..." := by simpa [Token.isPunct] using h1
  have hxne : x.kind ≠ .eof := by rw [hxk]; simp
  have hR₁ := hR.past hs (hR.more hs hxne)
  rw [Parse.bind_eq (Parse.discard_eq (advance_past hR hs hxne))] at h
  obtain ⟨y, r₁, hs₁⟩ := hR₁.cons
  rw [Parse.bind_eq (Parse.peek_eq hs₁)] at h
  obtain ⟨_, h⟩ := fail_inv h
  rw [Parse.bind_ok] at h; obtain ⟨name, s₂, hn, h⟩ := h
  obtain ⟨tn, r₂, htk, _, hs₂, rfl, hR₂⟩ := readName_inv hR₁ hn
  obtain ⟨z, r₃, hs₃⟩ := hR₂.cons
  rw [Parse.bind_eq (Parse.peek_eq hs₃)] at h
  obtain ⟨_, h⟩ := fail_inv h
  obtain ⟨_, h⟩ := fail_inv h
  simp only [Parse.pure_ok] at h; obtain ⟨_, rfl⟩ := h
  exact ((PastSkel.tok hs).trans (PastSkel.tok hs₂)).of_eq (by simp [hxk, htk, skel, skelKind])

/-- `readPattern` from a `[`: the skeleton keeps only the brackets. -/
theorem readPattern_skel {s s' : ParseState} {p : ArrayPattern} {lb : Token} {r : List Token} (hR : Ready s)
    (hs : s.rest = lb :: r) (hlb : lb.kind = .punct "[") (h : Parse.readPattern s = .ok p s') :
    PastSkel s s' [.punct "[", .punct "]"] := by
  simp only [Parse.readPattern] at h
  have hne : lb.kind ≠ .eof := by rw [hlb]; simp
  rw [Parse.bind_eq (Parse.discard_eq (advance_past hR hs hne))] at h
  have hR₁ := hR.past hs (hR.more hs hne)
  rw [Parse.bind_eq (Parse.budget_eq _), Parse.bind_ok] at h
  obtain ⟨elems, s₃, hit, h⟩ := h
  obtain ⟨⟨hR₃, hP₃⟩, -⟩ := iterate_inv (I := fun _ st => Ready st ∧ PastSkel (past s lb r) st [])
    (fun _ st _ _ _ hI hst =>
      have q := placeStep_quiet hI.1 hst
      ⟨q.1, (hI.2.trans q.2).of_eq (by simp)⟩) _ _ _ _ _ ⟨hR₁, PastSkel.refl _⟩ hit
  rw [Parse.bind_ok] at h; obtain ⟨rest, s₄, hrr, h⟩ := h
  have hR₄ := (readRest_inv hR₃ rfl hrr).1
  have hP₄ := readRest_quiet hR₃ hrr
  rw [Parse.bind_ok] at h; obtain ⟨cb, s₅, hcl, h⟩ := h
  obtain ⟨hk, r₅, hs₄, rfl, _⟩ := expectPunct_inv hR₄ hcl
  simp only [Parse.pure_ok] at h; obtain ⟨_, rfl⟩ := h
  exact ((((PastSkel.tok hs).trans hP₃).trans hP₄).trans (PastSkel.tok hs₄)).of_eq
    (by simp [hlb, hk, skel, skelKind])

theorem readCallbackPattern_ok {s s' : ParseState} {p : ArrayPattern}
    (h : Parse.readCallbackPattern s = .ok p s') : Parse.readPattern s = .ok p s' := by
  simp only [Parse.readCallbackPattern] at h
  split at h
  · rename_i heq; simp only [EStateM.Result.ok.injEq] at h; obtain ⟨rfl, rfl⟩ := h; exact heq
  · split at h <;> simp at h

/-- The tokens of the places of a pattern that the loop has read, while it
continues: the printed places and a `,` after them. -/
def placesSoFar (xs : List (Option String)) : List TokenKind :=
  if xs = [] then [] else (patternElemWords xs).flatten ++ [.punct ","]

theorem patternElemWords_snoc : ∀ (xs : List (Option String)) (x : Option String),
    (patternElemWords (xs ++ [x])).flatten = placesSoFar xs ++ (x.map identWord).toList.flatten
  | [], x => by simp [patternElemWords, placesSoFar]
  | [a], x => by simp [patternElemWords, placesSoFar, punctWord]
  | a :: b :: t, x => by
    have ih := patternElemWords_snoc (b :: t) x
    simp only [placesSoFar, List.cons_ne_nil, if_false, List.cons_append] at ih ⊢
    simp only [patternElemWords, List.flatten_append, List.flatten_cons] at ih ⊢
    rw [ih]; simp [punctWord]

/-- A step of the loop over the places of a pattern passes the printed tokens
of what it adds: a `,` and the loop goes on, or a name before the `]`, or
nothing before a `...`. -/
theorem placeStep_src {acc acc' : Array (Option String)} {b : Bool} {s s' : ParseState} (hR : Ready s)
    (h : Parse.placeStep acc s = .ok (acc', b) s') :
    Ready s' ∧ ∃ src : List Token, s.rest = src ++ s'.rest ∧
      ((b = true ∧ placesSoFar acc.toList ++ src.map (·.kind) = placesSoFar acc'.toList) ∨
       (b = false ∧ acc' = acc ∧ src = [] ∧ ∃ y r, s'.rest = y :: r ∧ y.kind = .punct "...") ∨
       (b = false ∧ placesSoFar acc.toList ++ src.map (·.kind) = (patternElemWords acc'.toList).flatten)) := by
  obtain ⟨x, r, hs⟩ := hR.cons
  simp only [Parse.placeStep] at h
  rw [Parse.bind_eq (Parse.peek_eq hs)] at h
  by_cases h1 : x.isPunct "..." = true
  · rw [if_pos h1] at h; simp only [Parse.pure_ok, Prod.mk.injEq] at h; obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
    exact ⟨hR, [], by simp, .inr (.inl ⟨rfl, rfl, rfl, x, r, hs, by simpa [Token.isPunct] using h1⟩)⟩
  rw [if_neg h1, Parse.pure_bind] at h
  by_cases h2 : x.isPunct "," = true
  · have hxk : x.kind = .punct "," := by simpa [Token.isPunct] using h2
    have hxne : x.kind ≠ .eof := by rw [hxk]; simp
    rw [if_pos h2, Parse.bind_eq (Parse.discard_eq (advance_past hR hs hxne))] at h
    simp only [Parse.pure_ok, Prod.mk.injEq] at h; obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
    refine ⟨hR.past hs (hR.more hs hxne), [x], by simp [hs], .inl ⟨rfl, ?_⟩⟩
    have e := patternElemWords_snoc acc.toList none
    simp only [Option.map_none, Option.toList_none, List.flatten_nil, List.append_nil] at e
    simp [placesSoFar, e, hxk]
  rw [if_neg h2, Parse.pure_bind] at h
  obtain ⟨_, h⟩ := fail_inv h
  obtain ⟨_, h⟩ := fail_inv h
  rw [Parse.bind_ok] at h; obtain ⟨name, s₂, hn, h⟩ := h
  obtain ⟨tn, r₂, htk, _, hs₀, rfl, hR₂⟩ := readName_inv hR hn
  obtain ⟨z, r₃, hs₃⟩ := hR₂.cons
  rw [Parse.bind_eq (Parse.peek_eq hs₃)] at h
  obtain ⟨_, h⟩ := fail_inv h
  have e := patternElemWords_snoc acc.toList (some name)
  simp only [Option.map_some, Option.toList_some, List.flatten_cons, List.flatten_nil, List.append_nil,
    identWord] at e
  by_cases h3 : z.isPunct "]" = true
  · rw [if_pos h3] at h; simp only [Parse.pure_ok, Prod.mk.injEq] at h; obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
    refine ⟨hR₂, [tn], by simp [hs₀], .inr (.inr ⟨rfl, ?_⟩)⟩
    simp [e, htk]
  rw [if_neg h3, Parse.pure_bind] at h
  by_cases hc : z.isPunct "," = true
  rotate_left; · rw [if_neg hc] at h; exact absurd h (unexpected_bind_ne_ok _ _ _ _ _ _)
  rw [if_pos hc, Parse.pure_bind] at h
  have hzk : z.kind = .punct "," := by simpa [Token.isPunct] using hc
  have hzne : z.kind ≠ .eof := by rw [hzk]; simp
  rw [Parse.bind_eq (Parse.discard_eq (advance_past hR₂ hs₃ hzne))] at h
  simp only [Parse.pure_ok, Prod.mk.injEq] at h; obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
  refine ⟨hR₂.past hs₃ (hR₂.more hs₃ hzne), [tn, z], by simpa [hs₀] using hs₃, .inl ⟨rfl, ?_⟩⟩
  simp [placesSoFar, e, htk, hzk]

/-- The loop over the places of a pattern passes the printed places, or,
when a `...` comes next, the printed places and a `,`. -/
theorem places_src : ∀ (n : Nat) (acc elems : Array (Option String)) (s s' : ParseState), Ready s →
    Parse.iterate n acc Parse.placeStep s = .ok elems s' →
    ∃ src : List Token, s.rest = src ++ s'.rest ∧
      (placesSoFar acc.toList ++ src.map (·.kind) = (patternElemWords elems.toList).flatten ∨
       (placesSoFar acc.toList ++ src.map (·.kind) = placesSoFar elems.toList ∧
        ∃ y r, s'.rest = y :: r ∧ y.kind = .punct "..."))
  | 0, _, _, _, _, _, h => by simp only [Parse.iterate] at h; exact absurd h (outOfFuel_ne_ok _ _ _)
  | n + 1, acc, elems, s, s', hR, h => by
    rw [Parse.iterate_succ, Parse.bind_ok] at h
    obtain ⟨⟨a', b⟩, s₁, h₁, h⟩ := h
    obtain ⟨hR₁, src, hsrc, hstep⟩ := placeStep_src hR h₁
    cases b with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Parse.pure_ok] at h
      obtain ⟨rfl, rfl⟩ := h
      rcases hstep with ⟨hb, -⟩ | ⟨-, rfl, rfl, hy⟩ | ⟨-, he⟩
      · simp at hb
      · exact ⟨[], by simpa using hsrc, .inr ⟨by simp, hy⟩⟩
      · exact ⟨src, hsrc, .inl he⟩
    | true =>
      simp only [↓reduceIte] at h
      obtain ⟨src₂, hsrc₂, hrest⟩ := places_src n a' elems s₁ s' hR₁ h
      have he : placesSoFar acc.toList ++ src.map (·.kind) = placesSoFar a'.toList := by
        rcases hstep with ⟨-, he⟩ | ⟨hb, -⟩ | ⟨hb, -⟩
        · exact he
        · simp at hb
        · simp at hb
      refine ⟨src ++ src₂, by rw [hsrc, hsrc₂, List.append_assoc], ?_⟩
      simp only [List.map_append, ← List.append_assoc, he]
      exact hrest

theorem patternElemWords_noArrow (elems : List (Option String)) :
    .punct "=>" ∉ (patternElemWords elems).flatten := by
  induction elems with
  | nil => simp [patternElemWords]
  | cons x xs ih =>
    cases xs <;> cases x <;> simp_all [patternElemWords, identWord, punctWord]

/-- `readPattern` from a `[`, for a pattern without a rest element, passes its
printed tokens. -/
theorem readPattern_obs {s s' : ParseState} {p : ArrayPattern} {lb : Token} {r : List Token} (hR : Ready s)
    (hs : s.rest = lb :: r) (hlb : lb.kind = .punct "[") (h : Parse.readPattern s = .ok p s')
    (hrest : p.rest = none) : PastObs s s' p.words.flatten := by
  have hkeep := (readPattern_inv hR (T := s.target) rfl h).2.1
  simp only [Parse.readPattern] at h
  have hne : lb.kind ≠ .eof := by rw [hlb]; simp
  rw [Parse.bind_eq (Parse.discard_eq (advance_past hR hs hne))] at h
  have hR₁ := hR.past hs (hR.more hs hne)
  rw [Parse.bind_eq (Parse.budget_eq _), Parse.bind_ok] at h
  obtain ⟨elems, s₃, hit, h⟩ := h
  obtain ⟨src, hsrc, hpl⟩ := places_src _ _ _ _ _ hR₁ hit
  have hR₃ := (iterate_inv (I := fun _ st => Ready st)
    (fun _ _ _ _ _ hI hst => (placeStep_quiet hI hst).1) _ _ _ _ _ hR₁ hit).1
  rw [Parse.bind_ok] at h; obtain ⟨res, s₄, hrr, h⟩ := h
  have hnd := (readRest_inv hR₃ rfl hrr).2.2.2
  rw [Parse.bind_ok] at h; obtain ⟨cb, s₅, hcl, h⟩ := h
  simp only [Parse.pure_ok] at h; obtain ⟨rfl, rfl⟩ := h
  simp only at hrest; subst hrest
  have h34 : s₄ = s₃ := by
    obtain ⟨x, r', hx⟩ := hR₃.cons
    simp only [Parse.readRest] at hrr
    rw [Parse.bind_eq (Parse.peek_eq hx)] at hrr
    by_cases h1 : (!x.isPunct "...") = true
    · rw [if_pos h1] at hrr; simp only [Parse.pure_ok] at hrr; exact hrr.2.symm
    · rw [if_neg h1, Parse.pure_bind] at hrr
      have hxne : x.kind ≠ .eof := by simp [Token.isPunct] at h1; rw [h1]; simp
      rw [Parse.bind_eq (Parse.discard_eq (advance_past hR₃ hx hxne))] at hrr
      obtain ⟨y, r₁, hs₁⟩ := (hR₃.past hx (hR₃.more hx hxne)).cons
      rw [Parse.bind_eq (Parse.peek_eq hs₁)] at hrr
      obtain ⟨_, hrr⟩ := fail_inv hrr
      rw [Parse.bind_ok] at hrr; obtain ⟨name, s₂, hn, hrr⟩ := hrr
      obtain ⟨tn, r₂, _, _, _, rfl, hR₂⟩ := readName_inv (hR₃.past hx (hR₃.more hx hxne)) hn
      obtain ⟨z, r₃, hs₃⟩ := hR₂.cons
      rw [Parse.bind_eq (Parse.peek_eq hs₃)] at hrr
      obtain ⟨_, hrr⟩ := fail_inv hrr
      obtain ⟨_, hrr⟩ := fail_inv hrr
      simp only [Parse.pure_ok] at hrr; obtain ⟨h0, -⟩ := hrr; cases h0
  subst h34
  obtain ⟨hk, r₅, hs₄, rfl, _⟩ := expectPunct_inv hR₃ hcl
  have hpl' : src.map (·.kind) = (patternElemWords elems.toList).flatten := by
    rcases hpl with hpl | ⟨-, y, r', hy, hk'⟩
    · simpa [placesSoFar] using hpl
    · exact absurd hk' (hnd rfl y (by simp [hy]))
  refine (PastObs.of_rest (src := lb :: (src ++ [cb])) ?_ hkeep.probes_mono ?_).of_eq ?_
  · simp [hs] at hsrc ⊢; rw [hsrc, hs₄]
  · intro t ht he
    have hm : .punct "=>" ∈ (lb :: (src ++ [cb])).map (·.kind) :=
      List.mem_map.mpr ⟨t, ht, he⟩
    apply patternElemWords_noArrow elems.toList
    simpa (config := { decide := true }) only [List.map_cons, List.map_append, List.map_nil,
      hlb, hk, hpl', List.mem_cons, List.mem_append, List.not_mem_nil, or_false,
      false_or, TokenKind.punct.injEq] using hm
  · simp [ArrayPattern.words, hlb, hk, hpl', punctWord]

/-! ### Arrow functions -/

/-- `parseParam` reads tokens with the skeleton of the printed parameter. -/
theorem parseParam_skel {ok : Bool} {s s' : ParseState} {p : Param} (hR : Ready s)
    (h : Parse.parseParam ok false s = .ok p s') :
    PastSkel s s' (skel p.words.flatten) ∧ PastObs s s' p.words.flatten := by
  obtain ⟨x, r, hs⟩ := hR.cons
  simp only [Parse.parseParam] at h
  rw [Parse.bind_eq (Parse.peek_eq hs)] at h
  obtain ⟨_, h⟩ := fail_inv h
  obtain ⟨_, h⟩ := fail_inv h
  obtain ⟨_, h⟩ := fail_inv h
  rw [Parse.bind_ok] at h; obtain ⟨name, s₁, hn, h⟩ := h
  obtain ⟨tn, r₁, htk, _, hs₀, rfl, hR₀⟩ := readName_inv hR hn
  have hP₀ : PastSkel s (past s tn r₁) [] := (PastSkel.tok hs₀).of_eq (by rw [htk]; rfl)
  rw [Parse.bind_ok] at h; obtain ⟨b, s₁, hm, h⟩ := h
  obtain ⟨hR₁, -, hPm, -, hOm⟩ := readOptionalMark_past hR₀ hm
  have hP₁ := hP₀.trans hPm
  have hO₁ := (PastObs.tok hs₀ (by simp [htk])).trans hOm
  obtain ⟨y, r₂, hs₂⟩ := hR₁.cons
  rw [Parse.bind_eq (Parse.peek_eq hs₂)] at h
  by_cases hc : y.isPunct ":" = true
  · have hyk : y.kind = .punct ":" := by simpa [Token.isPunct] using hc
    have hne : y.kind ≠ .eof := by rw [hyk]; simp
    rw [if_pos hc, Parse.bind_eq (Parse.discard_eq (advance_past hR₁ hs₂ hne)), Parse.bind_eq (Parse.budget_eq _),
      Parse.bind_ok] at h
    obtain ⟨ty, s₂, hty, h⟩ := h
    obtain ⟨hR₂, hP₂, hO₂⟩ := (types_skel _).1 _ _ _ (hR₁.past hs₂ (hR₁.more hs₂ hne)) hty
    rw [Parse.pure_bind] at h
    obtain ⟨z, r₃, hs₃⟩ := hR₂.cons
    rw [Parse.bind_eq (Parse.peek_eq hs₃)] at h
    obtain ⟨_, h⟩ := fail_inv h
    rw [Parse.bind_eq (Parse.spanFrom_eq _ _)] at h
    simp only [Parse.pure_ok] at h; obtain ⟨rfl, rfl⟩ := h
    refine ⟨((hP₁.trans (PastSkel.tok hs₂)).trans hP₂).of_eq (by
      rw [hyk]; cases b <;>
        simp [Param.words, optionalMark, typeAnnotation, identWord, punctWord, TypeExpr.tokens, skel, skelKind]),
      ((hO₁.trans (PastObs.tok hs₂ (by rw [hyk]; exact punct_ne (by decide)))).trans hO₂).of_eq (by
      rw [hyk]; cases b <;>
        simp [Param.words, optionalMark, typeAnnotation, identWord, punctWord, TypeExpr.tokens, htk])⟩
  · rw [if_neg hc, Parse.pure_bind] at h
    rw [Parse.bind_eq (Parse.peek_eq hs₂)] at h
    obtain ⟨_, h⟩ := fail_inv h
    rw [Parse.bind_eq (Parse.spanFrom_eq _ _)] at h
    simp only [Parse.pure_ok] at h; obtain ⟨rfl, rfl⟩ := h
    exact ⟨hP₁.of_eq (by cases b <;> simp [Param.words, optionalMark, typeAnnotation, identWord, punctWord, skel, skelKind]),
      hO₁.of_eq (by cases b <;> simp [Param.words, optionalMark, typeAnnotation, identWord, punctWord, htk])⟩

/-- `parseParam` reads items of a list, which are not optional in an arrow
function. -/
theorem parseParam_item {T : Edition} :
    GivesItem T (fun p : Param => (p.wf && !p.optional) && p.words.all (Word.ok T)) (fun p => p.words.flatten)
      (fun _ _ => true) (Parse.parseParam false) := by
  intro s p s' hR hT h
  obtain ⟨hR', hK, hwf, hok⟩ := parseParam_wf s p s' hR hT h
  obtain ⟨⟨src, h1, h2⟩, hO⟩ := parseParam_skel hR h
  have hno := parseParam_notOptional hR h
  exact ⟨hR', hK, ⟨src, h1, h2⟩, both (by simp [hwf, hno]) hok, hO, fun _ _ => rfl⟩

/-- A parameter that `parseParam` reads has no pattern. -/
theorem Param.bindingWords_of_wf {p : Param} (h : p.wf = true) : p.bindingWords = p.words := by
  simp only [Param.wf, Bool.and_eq_true] at h
  simp [Param.bindingWords, Option.isNone_iff_eq_none.mp h.1.1]

/-- `parseCallbackParam` reads items of the list of an arrow function's
parameters: names, as `parseParam` reads them, or flat array bindings. -/
theorem parseCallbackParam_item {T : Edition} :
    GivesItem T (fun p : Param => p.arrowWf && p.bindingWords.all (Word.ok T)) (fun p => p.bindingWords.flatten)
      (fun _ _ => true) Parse.parseCallbackParam := by
  intro s p s' hR hT h
  obtain ⟨x, r, hs⟩ := hR.cons
  simp only [Parse.parseCallbackParam] at h
  rw [Parse.bind_eq (Parse.peek_eq hs)] at h
  obtain ⟨_, h⟩ := fail_inv h
  by_cases hb : x.isPunct "[" = true
  rotate_left
  · rw [if_pos (by simp [hb])] at h
    rw [Parse.bind_ok] at h; obtain ⟨q, s₁, hq, h⟩ := h
    simp only [Parse.pure_ok] at h; obtain ⟨rfl, rfl⟩ := h
    obtain ⟨hR', hK, hsk, hw, hO, -⟩ := parseParam_item s q s₁ hR hT hq
    dsimp only at hsk hw hO ⊢
    simp only [Bool.and_eq_true] at hw
    have hbw := Param.bindingWords_of_wf hw.1.1
    refine ⟨hR', hK, by rw [hbw]; exact hsk, ?_, by rw [hbw]; exact hO, fun _ _ => rfl⟩
    rw [hbw]
    have hpat : q.pattern = none := by
      have := hw.1.1; simp only [Param.wf, Bool.and_eq_true] at this
      exact Option.isNone_iff_eq_none.mp this.1.1
    simp only [Param.arrowWf, hpat, Bool.and_eq_true]
    exact ⟨⟨hw.1.2, hw.1.1⟩, hw.2⟩
  rw [if_neg (by simp [hb]), Parse.pure_bind] at h
  have hxk : x.kind = .punct "[" := by simpa [Token.isPunct] using hb
  rw [Parse.bind_ok] at h; obtain ⟨pat, s₁, hpat, h⟩ := h
  have hrp := readCallbackPattern_ok hpat
  obtain ⟨hR₁, hK₁, hpw, hpok⟩ := readPattern_inv hR hT hrp
  have hP₁ := readPattern_skel hR hs hxk hrp
  obtain ⟨hrest, h⟩ := fail_inv h
  have hrest : pat.rest = none := by simpa using hrest
  have hO₁ := readPattern_obs hR hs hxk hrp hrest
  have hT₁ : s₁.target = T := hK₁.target_eq.trans hT
  obtain ⟨y, r₂, hs₂⟩ := hR₁.cons
  rw [Parse.bind_eq (Parse.peek_eq hs₂)] at h
  by_cases hc : y.isPunct ":" = true
  · have hyk : y.kind = .punct ":" := by simpa [Token.isPunct] using hc
    have hne : y.kind ≠ .eof := by rw [hyk]; simp
    rw [if_pos hc, Parse.bind_eq (Parse.discard_eq (advance_past hR₁ hs₂ hne)), Parse.bind_eq (Parse.budget_eq _),
      Parse.bind_ok] at h
    obtain ⟨ty, s₂, hty, h⟩ := h
    obtain ⟨htwo, hR₂, hK₂⟩ := (types_give T _).1 _ _ _ (hR₁.past hs₂ (hR₁.more hs₂ hne)) hT₁ hty
    obtain ⟨-, hP₂, hO₂⟩ := (types_skel _).1 _ _ _ (hR₁.past hs₂ (hR₁.more hs₂ hne)) hty
    rw [Parse.pure_bind] at h
    obtain ⟨z, r₃, hs₃⟩ := hR₂.cons
    rw [Parse.bind_eq (Parse.peek_eq hs₃)] at h
    obtain ⟨_, h⟩ := fail_inv h
    rw [Parse.bind_eq (Parse.spanFrom_eq _ _)] at h
    simp only [Parse.pure_ok] at h; obtain ⟨rfl, rfl⟩ := h
    obtain ⟨src, h1, h2⟩ := (hP₁.trans (PastSkel.tok hs₂)).trans hP₂
    refine ⟨hR₂, hK₁.trans ((Kept.past _ _ _).trans hK₂), ⟨src, h1, ?_⟩, ?_,
      ((hO₁.trans (PastObs.tok hs₂)).trans hO₂).of_eq (by simp [Param.bindingWords, typeAnnotation, punctWord, hyk, TypeExpr.tokens]),
      fun _ _ => rfl⟩
    · obtain ⟨inner, hin, hik⟩ := pat.words_inner
      have hq : skel inner = [] := by
        simp only [skel, List.filter_eq_nil_iff]
        intro k hk
        rcases hik k hk with rfl | rfl | ⟨n, rfl⟩ <;> simp [skelKind]
      unfold ScanEq at h2 ⊢
      rw [h2]
      congr 1
      have e : (Param.bindingWords ⟨⟨x.span.start, s₂.lastStop⟩, "", false, some ty, some pat⟩).flatten = .punct "[" :: (inner ++ .punct "]" :: .punct ":" :: ty.tokens) := by
        simp [Param.bindingWords, typeAnnotation, punctWord, hin, TypeExpr.tokens]
      dsimp only
      rw [e, show TokenKind.punct "[" :: (inner ++ .punct "]" :: .punct ":" :: ty.tokens) =
        [.punct "["] ++ inner ++ [.punct "]", .punct ":"] ++ ty.tokens by simp, skel_append, skel_append,
        skel_append, hq, hyk]
      rfl
    · simp only [Param.arrowWf, Bool.and_eq_true, Bool.not_false, hrest, Option.isNone_none, beq_self_eq_true,
        Param.bindingWords]
      refine ⟨⟨trivial, ⟨⟨hpw, trivial⟩, trivial⟩, both_left htwo⟩, ?_⟩
      exact wordsOK_iff.mpr (hpok.append (typeAnnotation_ok (fun t ht => by
        simp at ht; subst ht; exact both_right htwo)))
  · rw [if_neg hc, Parse.pure_bind] at h
    rw [Parse.bind_eq (Parse.peek_eq hs₂)] at h
    obtain ⟨_, h⟩ := fail_inv h
    rw [Parse.bind_eq (Parse.spanFrom_eq _ _)] at h
    simp only [Parse.pure_ok] at h; obtain ⟨rfl, rfl⟩ := h
    obtain ⟨src, h1, h2⟩ := hP₁
    refine ⟨hR₁, hK₁, ⟨src, h1, ?_⟩, ?_, hO₁.of_eq (by simp [Param.bindingWords, typeAnnotation]),
      fun _ _ => rfl⟩
    · obtain ⟨inner, hin, hik⟩ := pat.words_inner
      have hq : skel inner = [] := by
        simp only [skel, List.filter_eq_nil_iff]
        intro k hk
        rcases hik k hk with rfl | rfl | ⟨n, rfl⟩ <;> simp [skelKind]
      unfold ScanEq at h2 ⊢
      rw [h2]
      congr 1
      have e : (Param.bindingWords ⟨⟨x.span.start, s₁.lastStop⟩, "", false, none, some pat⟩).flatten = [.punct "["] ++ inner ++ [.punct "]"] := by
        simp [Param.bindingWords, typeAnnotation, hin]
      dsimp only
      rw [e, skel_append, skel_append, hq]
      rfl
    · simp only [Param.arrowWf, Bool.and_eq_true, Bool.not_false, hrest, Option.isNone_none, beq_self_eq_true,
        Param.bindingWords]
      refine ⟨⟨trivial, ⟨⟨hpw, trivial⟩, trivial⟩, trivial⟩, ?_⟩
      exact wordsOK_iff.mpr (by simpa [typeAnnotation] using hpok)

/-- The parameters of an arrow function, as `parseArrowParams` gives them:
one name, or the list in parentheses, as the first token says. -/
theorem parseArrowParams_gives {T : Edition} {s s' : ParseState} {ps : List Param} {first : Token}
    {r : List Token} (hR : Ready s) (hT : s.target = T) (hs : s.rest = first :: r)
    (h : Parse.parseArrowParams s = .ok ps s') :
    Ready s' ∧ Kept s s' ∧ PastSkel s s' (skel (arrowParams (first.isPunct "(") ps).flatten) ∧
      (arrowParams (first.isPunct "(") ps).flatten.head? = some first.kind ∧
      (first.isPunct "(" || bareParam ps) = true ∧ (∀ p ∈ ps, p.wf = true ∧ (!p.optional) = true) ∧
      WordsOK T (arrowParams (first.isPunct "(") ps) ∧ PastObs s s' (arrowParams (first.isPunct "(") ps).flatten := by
  simp only [Parse.parseArrowParams] at h
  rw [Parse.bind_eq (Parse.peek_eq hs)] at h
  by_cases hp : first.isPunct "(" = true
  · have hlk : first.kind = .punct "(" := by simpa [Token.isPunct] using hp
    have hne : first.kind ≠ .eof := by rw [hlk]; simp
    simp only [hp, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    rw [Parse.pure_bind, Parse.bind_eq (Parse.discard_eq (advance_past hR hs hne)), Parse.bind_eq (Parse.budget_eq _),
      Parse.bind_ok] at h
    obtain ⟨items, st, hit, h⟩ := h
    have hR₁ := hR.past hs (hR.more hs hne)
    have hL := list_inv parseParam_item (fun _ _ _ h => by
      simp only [pure, EStateM.pure, EStateM.Result.ok.injEq] at h; exact h.2.symm) hR₁ hT hit
    rw [Parse.bind_ok] at h; obtain ⟨rp, s₂, hrp, h⟩ := h
    simp only [Parse.pure_ok] at h; obtain ⟨rfl, rfl⟩ := h
    obtain ⟨hR₂, hK₂, ⟨src, h1, h2, _⟩, hwf, hpobs, -⟩ := bracketed hs hlk (.inl rfl) (.inl rfl) hL hrp
    rw [hp]
    have hpw : ∀ p ∈ items.toList, p.wf = true := fun p hp => by
      have := both_left (hwf p hp); simp only [Bool.and_eq_true] at this; exact this.1
    have hmap : (items.toList.map fun p => p.bindingWords.flatten) = items.toList.map fun p => p.words.flatten :=
      List.map_congr_left (fun p hp => by rw [Param.bindingWords_of_wf (hpw p hp)])
    have hpar : arrowParams true items.toList = enclose "(" ")" (items.toList.map Param.bindingWords) := rfl
    refine ⟨hR₂, (Kept.past _ _ _).trans hK₂, ⟨src, h1, by
      simpa only [hpar, enclose_params_flatten, hmap, List.cons_append] using h2⟩,
      by rw [hpar, enclose_params_flatten, hlk]; rfl, rfl,
      fun p hp => by simpa using both_left (hwf p hp), ?_,
      hpobs.of_eq (by rw [hpar, enclose_params_flatten, hmap] <;> simp)⟩
    rw [hpar]
    exact wordsOK_enclose (by decide) (by decide) (fun x hx => by
      simp only [List.mem_map] at hx
      obtain ⟨p, hp, rfl⟩ := hx
      rw [Param.bindingWords_of_wf (hpw p hp)]
      exact both_right (hwf p hp))
  · have hp' : first.isPunct "(" = false := by simpa using hp
    simp only [hp', Bool.not_false, ↓reduceIte] at h
    rw [Parse.bind_ok] at h; obtain ⟨name, s₁, hn, h⟩ := h
    have hw := readName_words hR hT hn
    obtain ⟨tn, r₁, htk, hnr, hs₀, rfl, hR₁⟩ := readName_inv hR hn
    rw [hs] at hs₀
    obtain ⟨rfl, rfl⟩ := List.cons.inj hs₀
    simp only [Parse.pure_ok] at h; obtain ⟨rfl, rfl⟩ := h
    rw [hp']
    have hpar : arrowParams false [{ span := first.span, name := name, type := none }] = [identWord name] := rfl
    refine ⟨hR₁, Kept.past _ _ _, (PastSkel.tok hs).of_eq ?_, ?_, rfl, ?_, ?_, (PastObs.tok hs).of_eq ?_⟩
    · rw [hpar, htk]; rfl
    · rw [hpar, htk]; rfl
    · intro p hp; simp at hp; subst hp; simpa [Param.wf, exprName] using hnr
    · rw [hpar]; exact WordsOK.word hw
    · rw [hpar, htk]; rfl

/-- The parameters of an arrow function, as `parseCallbackParams` gives them:
one name, or the list in parentheses, as the first token says. -/
theorem parseCallbackParams_gives {T : Edition} {s s' : ParseState} {ps : List Param} {first : Token}
    {r : List Token} (hR : Ready s) (hT : s.target = T) (hs : s.rest = first :: r)
    (h : Parse.parseCallbackParams s = .ok ps s') :
    Ready s' ∧ Kept s s' ∧ PastSkel s s' (skel (arrowParams (first.isPunct "(") ps).flatten) ∧
      (arrowParams (first.isPunct "(") ps).flatten.head? = some first.kind ∧
      (first.isPunct "(" || bareParam ps) = true ∧ (∀ p ∈ ps, p.arrowWf = true) ∧
      WordsOK T (arrowParams (first.isPunct "(") ps) ∧ PastObs s s' (arrowParams (first.isPunct "(") ps).flatten := by
  simp only [Parse.parseCallbackParams] at h
  rw [Parse.bind_eq (Parse.peek_eq hs)] at h
  by_cases hp : first.isPunct "(" = true
  · have hlk : first.kind = .punct "(" := by simpa [Token.isPunct] using hp
    have hne : first.kind ≠ .eof := by rw [hlk]; simp
    simp only [hp, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    rw [Parse.pure_bind, Parse.bind_eq (Parse.discard_eq (advance_past hR hs hne)), Parse.bind_eq (Parse.budget_eq _),
      Parse.bind_ok] at h
    obtain ⟨items, st, hit, h⟩ := h
    have hR₁ := hR.past hs (hR.more hs hne)
    have hL := list_inv parseCallbackParam_item (fun _ _ _ h => by
      simp only [pure, EStateM.pure, EStateM.Result.ok.injEq] at h; exact h.2.symm) hR₁ hT hit
    rw [Parse.bind_ok] at h; obtain ⟨rp, s₂, hrp, h⟩ := h
    simp only [Parse.pure_ok] at h; obtain ⟨rfl, rfl⟩ := h
    obtain ⟨hR₂, hK₂, ⟨src, h1, h2, _⟩, hwf, hpobs, -⟩ := bracketed hs hlk (.inl rfl) (.inl rfl) hL hrp
    rw [hp]
    have hpar : arrowParams true items.toList = enclose "(" ")" (items.toList.map Param.bindingWords) := rfl
    refine ⟨hR₂, (Kept.past _ _ _).trans hK₂, ⟨src, h1, by
      simpa only [hpar, enclose_params_flatten, List.cons_append] using h2⟩,
      by rw [hpar, enclose_params_flatten, hlk]; rfl, rfl,
      fun p hp => both_left (hwf p hp), ?_,
      hpobs.of_eq (by rw [hpar, enclose_params_flatten] <;> simp)⟩
    rw [hpar]
    exact wordsOK_enclose (by decide) (by decide) (fun x hx => by
      simp only [List.mem_map] at hx
      obtain ⟨p, hp, rfl⟩ := hx
      exact both_right (hwf p hp))
  · have hp' : first.isPunct "(" = false := by simpa using hp
    simp only [hp', Bool.not_false, ↓reduceIte] at h
    rw [Parse.bind_ok] at h; obtain ⟨name, s₁, hn, h⟩ := h
    have hw := readName_words hR hT hn
    obtain ⟨tn, r₁, htk, hnr, hs₀, rfl, hR₁⟩ := readName_inv hR hn
    rw [hs] at hs₀
    obtain ⟨rfl, rfl⟩ := List.cons.inj hs₀
    simp only [Parse.pure_ok] at h; obtain ⟨rfl, rfl⟩ := h
    rw [hp']
    have hpar : arrowParams false [{ span := first.span, name := name, type := none }] = [identWord name] := rfl
    refine ⟨hR₁, Kept.past _ _ _, (PastSkel.tok hs).of_eq ?_, ?_, rfl, ?_, ?_, (PastObs.tok hs).of_eq ?_⟩
    · rw [hpar, htk]; rfl
    · rw [hpar, htk]; rfl
    · intro p hp; simp at hp; subst hp; simpa [Param.arrowWf, Param.wf, exprName] using hnr
    · rw [hpar]; exact WordsOK.word hw
    · rw [hpar, htk]; rfl

/-- On arbitrary source tokens, a declaration classified as a local
function makes the local-function probe succeed. -/
theorem localArrowHeadTry_of_declaration {T : Edition}
    (hC : ∀ f, GivesE T .cond (Parse.parseConditional blk f))
    {s s' : ParseState} {d : VarDecl} {x : Token} {r : List Token}
    (hR : Ready s) (hT : s.target = T) (hs : s.rest = x :: r) (hx : x.kind ≠ .eof)
    (h : Parse.parseDeclaration blk s = .ok d s') (hc : d.isLocalArrow s.inFunction = true) :
    ∃ result st, Parse.localArrowHeadTry s = .ok (some result) st := by
  simp only [Parse.parseDeclaration] at h
  rw [Parse.bind_eq (advance_past hR hs hx)] at h
  have hR₁ := hR.past hs (hR.more hs hx)
  rw [Parse.bind_eq (peek_self (past s x r))] at h
  split at h
  · exact (fail_bind_ne_ok h).elim
  rw [Parse.pure_bind, Parse.bind_ok] at h
  obtain ⟨name, s₂, hn, h⟩ := h
  obtain ⟨tn, r₂, _, _, _, hstate, hR₂⟩ := readName_inv hR₁ hn
  have hK₂ : Kept (past s x r) s₂ := hstate ▸ Kept.past _ _ _
  rw [Parse.bind_eq (peek_self s₂)] at h
  by_cases hcol : (s₂.rest[0]?.getD s₂.eof).isPunct ":" = true
  · rw [if_pos hcol] at h
    repeat first
      | rw [Parse.bind_ok] at h
        obtain ⟨_, _, _, h⟩ := h
      | split at h
      | exact (fail_bind_ne_ok h).elim
      | rw [Parse.pure_bind] at h
      | rw [Parse.pure_ok] at h
        obtain ⟨rfl, _⟩ := h
        simp [VarDecl.isLocalArrow] at hc
  · rw [if_neg hcol, Parse.pure_bind, Parse.bind_eq (peek_self s₂)] at h
    by_cases heq : (s₂.rest[0]?.getD s₂.eof).isPunct "=" = true
    · rw [if_pos heq, Parse.bind_ok] at h
      obtain ⟨_, s₃, ha, h⟩ := h
      obtain ⟨hR₃, hK₃⟩ := discard_advance_ready hR₂ ha
      rw [Parse.bind_eq (Parse.budget_eq _), Parse.bind_ok] at h
      obtain ⟨e, s₄, he, h⟩ := h
      rw [Parse.pure_bind, Parse.bind_eq (peek_self s₄)] at h
      obtain ⟨_, h⟩ := fail_inv h
      obtain ⟨_, h⟩ := fail_inv h
      rw [Parse.pure_ok] at h
      obtain ⟨rfl, rfl⟩ := h
      by_cases hconst : x.isKeyword "const" = true
      · have hi : s.inFunction = true ∧ e.isLocalArrow = true := by
          simpa [VarDecl.isLocalArrow, hconst] using hc
        have hT₃ : s₃.target = T := by
          rw [hK₃.target_eq, hK₂.target_eq]
          exact hT
        have hnot : ∀ f lhs st, Parse.parseConditional blk f s₃ = .ok lhs st →
            lhs.isLocalArrow = false := by
          intro f lhs st hlhs
          have hw := ((hC f) _ _ _ hR₃ hT₃ hlhs).wf
          cases lhs <;> first | rfl | simp [Expr.wfAt] at hw
        obtain ⟨hstart, hopen, ps, st, hrest⟩ := localArrowRest_of_assign hnot he hi.2
        refine ⟨(name, ps, none), st, ?_⟩
        simp only [Parse.localArrowHeadTry]
        rw [Parse.bind_eq (show (get : ParseM ParseState) s = .ok s s from rfl),
          if_pos hi.1, Parse.pure_bind, Parse.bind_eq (advance_past hR hs hx),
          if_pos hconst, Parse.pure_bind, Parse.bind_eq hn, Parse.bind_eq (peek_self s₂),
          if_pos heq, Parse.pure_bind, Parse.bind_eq ha,
          Parse.bind_eq (peek_self s₃), Parse.bind_eq (startsArrow_self s₃),
          if_pos (by simp [hopen, hstart]), Parse.pure_bind, Parse.bind_eq hrest]
        rfl
      · simp [VarDecl.isLocalArrow, hconst] at hc
    · rw [if_neg heq, Parse.pure_bind] at h
      repeat first
        | rw [Parse.bind_ok] at h
          obtain ⟨_, _, _, h⟩ := h
        | split at h
        | exact (fail_bind_ne_ok h).elim
        | rw [Parse.pure_bind] at h
        | rw [Parse.pure_ok] at h
          obtain ⟨rfl, _⟩ := h
          simp [VarDecl.isLocalArrow] at hc

/-- A block callback preserves its caller's flags, but checks its body in
the function context that the callback establishes. Its source tokens
preserve brackets. A local arrow may lose its scan hit when it prints as a
function declaration. The enclosing arrow supplies its own hit. -/
structure GaveBlock (T : Edition) (s : ParseState) (body : Stmt) (s' : ParseState) : Prop where
  ready : Ready s'
  kept : Kept s s'
  block : body.isBlock = true
  wf : body.wf T true false = true
  ok : WordsOK T (joinWordLines ((body.lines 0).map Prod.snd))
  tokens : ∃ src, s.rest = src ++ s'.rest ∧ BracketBalanced (src.map (·.kind))

def GivesBlock (T : Edition) (p : ParseM Stmt) : Prop :=
  ∀ s body s', Ready s → s.target = T → p s = .ok body s' → GaveBlock T s body s'

/-- Both fragments have continuation summaries at depths at least `floor`.
The source may have extra hits from local arrows that print as functions.
Statements need floor one because the printer may insert a semicolon. -/
def PastSummary (floor : Nat) (s s' : ParseState) (print : List TokenKind) : Prop :=
  ∃ src hit, s.rest = src ++ s'.rest ∧
    ScanSummary floor hit (src.map (·.kind)) ∧
      ∃ printedHit, ScanSummary floor printedHit print ∧ (printedHit = true → hit = true)

theorem PastSummary.refl (floor : Nat) (s : ParseState) : PastSummary floor s s [] :=
  ⟨[], false, rfl, ScanSummary.nil floor, false, ScanSummary.nil floor, id⟩

theorem PastSummary.weaken {low high : Nat} {s s' : ParseState} {print : List TokenKind}
    (h : PastSummary low s s' print) (hle : low ≤ high) : PastSummary high s s' print := by
  obtain ⟨src, hit, hrest, hs, printedHit, hp, hhit⟩ := h
  exact ⟨src, hit, hrest, hs.weaken hle, printedHit, hp.weaken hle, hhit⟩

theorem PastSummary.tok {floor : Nat} {hit : Bool} {s : ParseState} {x : Token} {r : List Token}
    (hs : s.rest = x :: r) (hp : ScanSummary floor hit [x.kind]) :
    PastSummary floor s (past s x r) [x.kind] :=
  ⟨[x], hit, by simpa [past] using hs, by simpa using hp, hit, hp, id⟩

theorem PastSummary.trans {floor : Nat} {s₁ s₂ s₃ : ParseState} {a b : List TokenKind}
    (h₁ : PastSummary floor s₁ s₂ a) (h₂ : PastSummary floor s₂ s₃ b) :
    PastSummary floor s₁ s₃ (a ++ b) := by
  obtain ⟨x, hx, hstx, hsx, px, hpx, hhitx⟩ := h₁
  obtain ⟨y, hy, hsty, hsy, py, hpy, hhity⟩ := h₂
  exact ⟨x ++ y, hx || hy, by rw [hstx, hsty, List.append_assoc],
    by simpa only [List.map_append] using hsx.append hsy, px || py, hpx.append hpy,
    by simp only [Bool.or_eq_true]; exact Or.imp hhitx hhity⟩

theorem PastSummary.balanced {floor : Nat} {s s' : ParseState} {print : List TokenKind}
    (h : PastSummary floor s s' print) :
    ∃ src, s.rest = src ++ s'.rest ∧ BracketBalanced (src.map (·.kind)) := by
  obtain ⟨src, _, hst, hs, _⟩ := h
  exact ⟨src, hst, hs.2⟩

/-- The source facts that must accompany a statement output proof before
the statement can serve as an expression's block body. -/
def TracesS (floor : Nat) (T : Edition) (p : ParseM Stmt) : Prop :=
  ∀ s body s', Ready s → s.target = T → p s = .ok body s' →
    PastSummary floor s s' body.blockWords.flatten

theorem GaveE.pastSummary {T : Edition} {level : Level} {s s' : ParseState} {e : Expr}
    (h : GaveE T level s e s') : PastSummary 1 s s' e.tokens := by
  obtain ⟨hit, hprint⟩ := e.scanSafe
  obtain ⟨src, hrest, hsk, _⟩ := h.tokens
  exact ⟨src, hit, hrest, hprint.of_scanEq hsk.of_skeletons, hit, hprint, id⟩

/-- What `parseArrow` gives, when its expression callback preserves the scan
and its block callback preserves brackets and well-formedness. -/
theorem parseArrow_gives {T : Edition} {f : Nat}
    (hBlk : GivesBlock T blk) (hA : GivesE T .assign (Parse.parseAssign blk f)) :
    GivesE T .assign (Parse.parseArrow blk (f + 1)) := by
  intro s e s' hR hT h
  obtain ⟨first, r, hs⟩ := hR.cons
  simp only [Parse.parseArrow] at h
  rw [Parse.bind_eq (Parse.peek_eq hs), Parse.bind_ok] at h
  obtain ⟨ps, s₁, hpp, h⟩ := h
  obtain ⟨hR₁, hK₁, ⟨psrc, hp1, hp2⟩, hhead, hshape, hpw, hpok, hpobs⟩ := parseCallbackParams_gives hR hT hs hpp
  obtain ⟨y, r₁, hs₁⟩ := hR₁.cons
  rw [Parse.bind_eq (Parse.peek_eq hs₁)] at h
  obtain ⟨_, h⟩ := fail_inv h
  obtain ⟨_, h⟩ := fail_inv h
  rw [Parse.bind_ok] at h; obtain ⟨ar, s₂, har, h⟩ := h
  obtain ⟨hark, r₂, hs₁', rfl, hR₂⟩ := expectPunct_inv hR₁ har
  obtain ⟨_, h⟩ := fail_inv h
  obtain ⟨u, r₃, hs₂⟩ := hR₂.cons
  rw [Parse.bind_eq (Parse.peek_eq hs₂)] at h
  have hT₂ : (past s₁ ar r₂).target = T := hK₁.target_eq.trans hT
  by_cases hbrace : u.isPunct "{" = true
  · rw [if_pos hbrace, Parse.bind_ok] at h
    obtain ⟨_, s₂', hguard, h⟩ := h
    obtain ⟨hstate, hmark⟩ := Parse.refuseProbedBlockArrow_ok_iff.mp hguard
    subst s₂'
    rw [Parse.bind_ok] at h
    obtain ⟨body, s₃, hb, h⟩ := h
    have gb := hBlk _ _ _ hR₂ hT₂ hb
    rw [Parse.bind_eq (Parse.spanFrom_eq _ _), Parse.pure_ok] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨bsrc, hb1, hb2⟩ := gb.tokens
    have hst : s.rest = psrc ++ ar :: (bsrc ++ s₃.rest) := by rw [hp1, hs₁', ← hb1]
    have hbobs : PastObs s₁ s₃ (.punct "=>" :: body.blockWords.flatten) := by
      have huk : u.kind = .punct "{" := by simpa [Token.isPunct] using hbrace
      have hbshape := gb.block
      obtain ⟨span, items, hbody⟩ : ∃ span items, body = .block span items := by
        cases body <;> simp_all [Stmt.isBlock]
      have hr₂ : r₂ = u :: r₃ := hs₂
      have harseen : ar.seen = (.punct "=>", ar.newlineBefore) := by
        simp only [Token.seen, hark, show (TokenKind.punct "=>" != .punct "(") = true from rfl,
          Bool.and_true]
      have huseen : u.seen = (.punct "{", u.newlineBefore) := by
        simp only [Token.seen, huk, show (TokenKind.punct "{" != .punct "(") = true from rfl,
          Bool.and_true]
      have hprint : body.blockWords.flatten =
          .punct "{" :: (Stmt.blockWordsOf items).flatten ++ [.punct "}"] := by
        simp [hbody, Stmt.blockWords, punctWord]
      refine ⟨?_, ?_⟩
      · simp only [hs₁', hr₂, List.map_cons, harseen, huseen, hprint, sameLine_cons]
        exact ObsLE.blockArrow (r₃.map Token.seen)
          (sameLine ((Stmt.blockWordsOf items).flatten ++ [.punct "}"]) ++ s₃.rest.map Token.seen)
          ar.newlineBefore u.newlineBefore
      · have hm : (u :: r₃).length ∉ s₁.blockArrowProbes := by
          have hml := hR₂.1.2.trans (congrArg List.length hs₂)
          have hm' : (past s₁ ar r₂).left ∉ (past s₁ ar r₂).blockArrowProbes := by
            simpa using hmark
          rw [hml] at hm'
          exact hm'
        simpa only [hprint] using PendingPast.blockArrow
          (s' := s₃) (src := ar :: bsrc)
          (print := (Stmt.blockWordsOf items).flatten ++ [.punct "}"])
          (hs₁'.trans (congrArg (List.cons ar) hr₂))
          (hs₁'.trans (congrArg (List.cons ar) hb1)) hark huk hm
    refine ⟨gb.ready, hK₁.trans ((Kept.past _ _ _).trans gb.kept),
      ⟨psrc ++ ar :: bsrc, by rw [hst]; simp, ?_, ?_⟩,
      ?_, ?_,
      (hpobs.trans hbobs).of_eq
        (by simp [Expr.tokens_arrowBlock]),
      fun _ _ => rfl⟩
    · rw [Expr.tokens_arrowBlock]
      have hbprint := (Stmt.scanSafe body).choose_spec.2
      have hbscan := ScanEq.arrow_balanced hb2 hbprint
      have hfull := hp2.of_skeletons.append hbscan
      have hfull' : ScanEq ((psrc ++ ar :: bsrc).map (·.kind))
          ((arrowParams (first.isPunct "(") ps).flatten ++
            .punct "=>" :: body.blockWords.flatten) := by
        simpa only [List.map_append, List.map_cons, hark] using hfull
      exact (scanEq_skel _).trans (hfull'.trans (scanEq_skel _).symm)
    · rw [Expr.tokens_arrowBlock]
      have hne : (arrowParams (first.isPunct "(") ps).flatten ≠ [] := by intro h'; rw [h'] at hhead; simp at hhead
      have hfirst : (psrc.map (·.kind) ++ (ar :: bsrc).map (·.kind)).head? = some first.kind := by
        have := congrArg (fun l : List Token => (l.map (·.kind)).head?) hst
        simp only [hs, List.map_cons, List.head?_cons, List.map_append] at this
        rw [this]; simp
      simp only [List.map_append] at hfirst ⊢
      rw [hfirst]
      cases hf : (arrowParams (first.isPunct "(") ps).flatten with
      | nil => exact absurd hf hne
      | cons k ks => rw [hf] at hhead; simpa using hhead.symm
    · simp only [Expr.wfAt, Bool.and_eq_true, List.all_eq_true]
      exact ⟨⟨⟨hshape, hpw⟩, gb.block⟩, gb.wf⟩
    · simpa [Expr.words] using hpok.append (WordsOK.cons (ok_punct (by decide)) gb.ok)
  rw [if_neg hbrace, Parse.pure_bind] at h
  rw [Parse.bind_ok] at h; obtain ⟨body, s₃, hb, h⟩ := h
  have gb := hA _ _ _ hR₂ hT₂ hb
  rw [Parse.bind_eq (Parse.spanFrom_eq _ _)] at h
  simp only [Parse.pure_ok] at h; obtain ⟨rfl, rfl⟩ := h
  obtain ⟨bsrc, hb1, hb2, hb3⟩ := gb.tokens
  have hst : s.rest = psrc ++ ar :: (bsrc ++ s₃.rest) := by rw [hp1, hs₁', ← hb1]
  have hbodyHead : body.tokens.head? = some u.kind := by
    obtain ⟨k, hk, -⟩ := Expr.first body
    cases bsrc with
    | nil => simp [hk] at hb3
    | cons b0 bs =>
      have he := hs₂.symm.trans hb1
      simp only [List.cons_append, List.cons.injEq] at he
      rw [← hb3]
      simp [he.1]
  have hheadSafe : Parse.blockArrowProbeHead (r₂.map (·.kind)).head? = false := by
    obtain ⟨k, hk, hstart⟩ := Expr.first body
    have hu : u.kind = k := by simpa [hk] using hbodyHead.symm
    have hnb : u.kind ≠ .punct "{" := fun he => hbrace (by simp [Token.isPunct, he])
    have hbar : u.kind ≠ .punct "|" := by
      intro he
      rw [← hu, he] at hstart
      simp [startsExpr] at hstart
    have hcomma : u.kind ≠ .punct "," := by
      intro he
      rw [← hu, he] at hstart
      simp [startsExpr] at hstart
    rw [show r₂ = u :: r₃ from hs₂, List.map_cons, List.head?_cons]
    simp [Parse.blockArrowProbeHead, hnb, hbar, hcomma]
  -- The body does not start with `{`.
  have hbrace : notFirst (.punct "{") body.tokens = true := by
    obtain ⟨k, hk, _⟩ := Expr.first body
    rw [hk] at hb3
    cases bsrc with
    | nil => simp at hb3
    | cons b0 bs =>
      simp only [List.map_cons, List.head?_cons, Option.some.injEq] at hb3
      have e := hs₂.symm.trans hb1
      simp only [List.cons_append, List.cons.injEq] at e
      have hu : b0.kind ≠ .punct "{" := by
        rw [← e.1]; exact fun e' => hbrace (by simp [Token.isPunct, e'])
      simp [notFirst, hk, ← hb3, hu]
  refine ⟨gb.ready, hK₁.trans ((Kept.past _ _ _).trans gb.kept), ⟨psrc ++ ar :: bsrc, by rw [hst]; simp, ?_, ?_⟩,
    ?_, ?_,
    ((hpobs.trans (PastObs.expressionArrow hs₁' hark hheadSafe)).trans gb.obs).of_eq
      (by simp [Expr.tokens_arrow]),
    fun after hf => by
      simpa [Expr.afterOK] using gb.afterAt after (hf.of_tail body ((arrowParams (first.isPunct "(") ps).flatten ++ [.punct "=>"]) (by rw [Expr.tokens_arrow]; simp))⟩
  · rw [Expr.tokens_arrow]
    simp only [List.map_append, List.map_cons, skel_append, hark, skel_cons,
      skelKind, ↓reduceIte]
    scan_congr
  · rw [Expr.tokens_arrow]
    have hne : (arrowParams (first.isPunct "(") ps).flatten ≠ [] := by intro h'; rw [h'] at hhead; simp at hhead
    have hfirst : (psrc.map (·.kind) ++ (ar :: bsrc).map (·.kind)).head? = some first.kind := by
      have := congrArg (fun l : List Token => (l.map (·.kind)).head?) hst
      simp only [hs, List.map_cons, List.head?_cons, List.map_append] at this
      rw [this]; simp
    simp only [List.map_append] at hfirst ⊢
    rw [hfirst]
    cases hf : (arrowParams (first.isPunct "(") ps).flatten with
    | nil => exact absurd hf hne
    | cons k ks => rw [hf] at hhead; simpa using hhead.symm
  · simp only [Expr.wfAt, Bool.and_eq_true, List.all_eq_true]
    exact ⟨⟨⟨hshape, hpw⟩, gb.wf⟩, hbrace⟩
  · simpa [Expr.words] using hpok.append (WordsOK.cons (ok_punct (by decide)) gb.ok)

/-- The expression fuel induction uses the same block-output contract at
every expression level. The block callback has its own statement fuel. -/
theorem exprs_give_with_block (T : Edition) (hBlk : GivesBlock T blk) : ∀ f : Nat,
    GivesE T .assign (Parse.parseExpression blk f) ∧ GivesE T .assign (Parse.parseAssign blk f) ∧
    GivesE T .cond (Parse.parseConditional blk f) ∧ (∀ m, GivesBin T m (Parse.parseBinary blk f m)) ∧
    GivesE T .unary (Parse.parseUnary blk f) ∧ GivesE T .postfix (Parse.parsePostfix blk f) ∧
    GivesE T .lhs (Parse.parseLeftHandSide blk f) ∧ GivesArgs T (Parse.parseArguments blk f) ∧
    GivesE T .primary (Parse.parseArrayLiteral blk f) ∧
    GivesItem T (fun q => Property.wf T q && q.words.all (Word.ok T)) Property.tokens (fun after q => q.afterOK after)
      (Parse.parseProperty blk f) ∧
    GivesE T .primary (Parse.parseObjectLiteral blk f) ∧ GivesE T .primary (Parse.parsePrimary blk f) ∧
    GivesE T .assign (Parse.parseArrow blk f) ∧ GivesNew T (Parse.parseNew blk f)
  | 0 => by
    refine ⟨?_, ?_, ?_, fun m => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro s e s' _ _ h <;>
      first
      | (simp only [Parse.parseNew] at h; exact absurd h (outOfFuel_ne_ok _ _ _))
      | (simp only [Parse.parseArrow] at h; exact absurd h (outOfFuel_ne_ok _ _ _))
      | (simp only [Parse.parseExpression] at h; exact absurd h (outOfFuel_ne_ok _ _ _))
      | (simp only [Parse.parseAssign] at h; exact absurd h (outOfFuel_ne_ok _ _ _))
      | (simp only [Parse.parseConditional] at h; exact absurd h (outOfFuel_ne_ok _ _ _))
      | (simp only [Parse.parseBinary] at h; exact absurd h (outOfFuel_ne_ok _ _ _))
      | (simp only [Parse.parseUnary] at h; exact absurd h (outOfFuel_ne_ok _ _ _))
      | (simp only [Parse.parsePostfix] at h; exact absurd h (outOfFuel_ne_ok _ _ _))
      | (simp only [Parse.parseLeftHandSide] at h; exact absurd h (outOfFuel_ne_ok _ _ _))
      | (simp only [Parse.parseArguments] at h; exact absurd h (outOfFuel_ne_ok _ _ _))
      | (simp only [Parse.parseArrayLiteral] at h; exact absurd h (outOfFuel_ne_ok _ _ _))
      | (simp only [Parse.parseProperty] at h; exact absurd h (outOfFuel_ne_ok _ _ _))
      | (simp only [Parse.parseObjectLiteral] at h; exact absurd h (outOfFuel_ne_ok _ _ _))
      | (simp only [Parse.parsePrimary, Parse.diagnoseArrowDefault_ok] at h; exact absurd h (outOfFuel_ne_ok _ _ _))
  | f + 1 => by
    obtain ⟨hE, hA, hC, hB, hU, hP, hL, hArgs, hArr, hProp, hObj, hPrim, hW, hNew⟩ :=
      exprs_give_with_block T hBlk f
    exact ⟨parseExpression_gives hA, parseAssign_gives hA hC hW, parseConditional_gives hA (hB 0),
      fun m => parseBinary_gives hB hU, parseUnary_gives hU hL hP, parsePostfix_gives hL,
      parseLeftHandSide_gives hE hArgs hPrim, parseArguments_gives hA, parseArrayLiteral_gives hA,
      parseProperty_gives hA, parseObjectLiteral_gives hProp, parsePrimary_gives hE hArr hObj hNew,
      parseArrow_gives hBlk hA, parseNew_gives hArgs⟩

/-- Every function of the expression parser gives what `GaveE` states, at its
level, for every amount of fuel. -/
theorem exprs_give (T : Edition) (hBlk : GivesBlock T blk) : ∀ f : Nat,
    GivesE T .assign (Parse.parseExpression blk f) ∧ GivesE T .assign (Parse.parseAssign blk f) ∧
    GivesE T .cond (Parse.parseConditional blk f) ∧ (∀ m, GivesBin T m (Parse.parseBinary blk f m)) ∧
    GivesE T .unary (Parse.parseUnary blk f) ∧ GivesE T .postfix (Parse.parsePostfix blk f) ∧
    GivesE T .lhs (Parse.parseLeftHandSide blk f) ∧ GivesArgs T (Parse.parseArguments blk f) ∧
    GivesE T .primary (Parse.parseArrayLiteral blk f) ∧
    GivesItem T (fun q => Property.wf T q && q.words.all (Word.ok T)) Property.tokens (fun after q => q.afterOK after)
      (Parse.parseProperty blk f) ∧
    GivesE T .primary (Parse.parseObjectLiteral blk f) ∧ GivesE T .primary (Parse.parsePrimary blk f) ∧
    GivesE T .assign (Parse.parseArrow blk f) ∧ GivesNew T (Parse.parseNew blk f) := by
  exact exprs_give_with_block T hBlk

/-! ### What comes after an expression -/

/-- No `<`, `>`, `+` or `-` comes next. -/
def EndStop (s : ParseState) : Prop :=
  ∀ x r, s.rest = x :: r →
    x.kind ≠ .punct "<" ∧ x.kind ≠ .punct ">" ∧ x.kind ≠ .punct "+" ∧ x.kind ≠ .punct "-" ∧
      x.kind ≠ .punct "="

/-- `EndStop`, when no assignment operator comes next. -/
def AStop (s : ParseState) : Prop := Parse.peekAssignOp s = .ok none s → EndStop s

theorem greaterOf_sym (a b c d : Token) :
    (greaterOf a b c d).1 = ">>>=" ∨ (greaterOf a b c d).1 = ">>>" ∨ (greaterOf a b c d).1 = ">>=" ∨
      (greaterOf a b c d).1 = ">>" ∨ (greaterOf a b c d).1 = ">=" ∨ (greaterOf a b c d).1 = ">" := by
  unfold greaterOf; dsimp only; split <;> (try split) <;> (try split) <;> simp

/-- With no binary operator next, a `>` next starts `>>=` or `>>>=`. -/
theorem StopsBin.aStop {s : ParseState} (h : StopsBin 0 s) : AStop s := by
  intro ha x r hs
  have hp : ∀ op, Parse.peekBinaryOp s = .ok (some (op, 1)) s → False := fun op e =>
    absurd (h.1 _ _ e op 1 rfl) (Nat.not_lt_zero _)
  have heq : x.kind ≠ .punct "=" := by
    intro hk
    have e : Parse.peekAssignOp s = .ok (some (.assign, 1)) s := by
      simp only [Parse.peekAssignOp]; rw [Parse.bind_eq (Parse.peek_eq hs)]; simp only [hk]; rfl
    rw [e] at ha; cases ha
  refine ⟨fun hk => hp .lt ?_, fun hk => ?_, fun hk => hp .add ?_, fun hk => hp .sub ?_, heq⟩
  rotate_left
  all_goals try (simp only [Parse.peekBinaryOp]; rw [Parse.bind_eq (Parse.peek_eq hs)]; simp only [hk]; rfl)
  generalize hg : greaterOf (s.rest[0]?.getD s.eof) (s.rest[1]?.getD s.eof) (s.rest[2]?.getD s.eof)
    (s.rest[3]?.getD s.eof) = g
  have eb : Parse.peekBinaryOp s = .ok ((BinOp.ofSymbol? g.1).map (·, g.2)) s := by
    simp only [Parse.peekBinaryOp]; rw [Parse.bind_eq (Parse.peek_eq hs)]; simp only [hk]
    rw [Parse.bind_eq (peekGreater_eq s), hg]; rfl
  have ea : Parse.peekAssignOp s = .ok ((AssignOp.ofSymbol? g.1).map (·, g.2)) s := by
    simp only [Parse.peekAssignOp]; rw [Parse.bind_eq (Parse.peek_eq hs)]; simp only [hk]
    rw [Parse.bind_eq (peekGreater_eq s), hg]; rfl
  rw [ea] at ha
  have hn : (AssignOp.ofSymbol? g.1).map (·, g.2) = none := by injection ha
  have hb : ∀ op, BinOp.ofSymbol? g.1 = some op → False := fun op hop =>
    absurd (h.1 _ _ eb op g.2 (by rw [hop]; rfl)) (Nat.not_lt_zero _)
  have := greaterOf_sym (s.rest[0]?.getD s.eof) (s.rest[1]?.getD s.eof) (s.rest[2]?.getD s.eof)
    (s.rest[3]?.getD s.eof)
  rw [hg] at this
  rcases this with e | e | e | e | e | e <;> rw [e] at hn hb
  · rw [show AssignOp.ofSymbol? ">>>=" = some .ushr by decide] at hn; simp at hn
  · exact hb .ushr (by decide)
  · rw [show AssignOp.ofSymbol? ">>=" = some .shr by decide] at hn; simp at hn
  · exact hb .shr (by decide)
  · exact hb .ge (by decide)
  · exact hb .gt (by decide)

theorem EndStop.aStop {s : ParseState} (h : EndStop s) : AStop s := fun _ => h

/-- If a parsed expression prints a final `>`, the next source token
satisfies `EndStop`. Only this case affects the close scan's follow test. -/
def StopA (T : Edition) (p : ParseM Expr) : Prop :=
  ∀ s e s', Ready s → s.target = T → p s = .ok e s' →
    e.tokens.getLast? = some (.punct ">") → EndStop s'

def StopC (T : Edition) (p : ParseM Expr) : Prop :=
  ∀ s e s', Ready s → s.target = T → p s = .ok e s' →
    e.tokens.getLast? = some (.punct ">") → AStop s'

theorem parseExpression_stop {T : Edition} {f : Nat} (hA : GivesE T .assign (Parse.parseAssign blk f))
    (hS : StopA T (Parse.parseAssign blk f)) : StopA T (Parse.parseExpression blk (f + 1)) := by
  intro s e s' hR hT h
  simp only [Parse.parseExpression] at h
  rw [Parse.bind_ok] at h
  obtain ⟨x, s₁, hx, h⟩ := h
  have hg := hA _ _ _ hR hT hx
  obtain ⟨y, r, hs⟩ := hg.ready.cons
  rw [Parse.bind_eq (Parse.peek_eq hs)] at h
  by_cases hc : y.isPunct "," = true
  · rw [if_pos hc] at h; exact absurd h (failAt_bind_ne_ok _ _ _ _ _ _)
  · rw [if_neg hc, Parse.pure_bind] at h
    simp only [Parse.pure_ok] at h; obtain ⟨rfl, rfl⟩ := h
    exact hS _ _ _ hR hT hx

theorem parseArrow_stop {T : Edition} {f : Nat} (hS : StopA T (Parse.parseAssign blk f)) : StopA T (Parse.parseArrow blk (f + 1)) := by
  intro s e s' hR hT h
  obtain ⟨first, r, hs⟩ := hR.cons
  simp only [Parse.parseArrow] at h
  rw [Parse.bind_eq (Parse.peek_eq hs), Parse.bind_ok] at h
  obtain ⟨ps, s₁, hpp, h⟩ := h
  obtain ⟨hR₁, hK₁, -⟩ := parseCallbackParams_gives hR hT hs hpp
  obtain ⟨y, r₁, hs₁⟩ := hR₁.cons
  rw [Parse.bind_eq (Parse.peek_eq hs₁)] at h
  obtain ⟨_, h⟩ := fail_inv h
  obtain ⟨_, h⟩ := fail_inv h
  rw [Parse.bind_ok] at h; obtain ⟨ar, s₂, har, h⟩ := h
  obtain ⟨_, r₂, _, rfl, hR₂⟩ := expectPunct_inv hR₁ har
  obtain ⟨_, h⟩ := fail_inv h
  obtain ⟨u, r₃, hs₂⟩ := hR₂.cons
  rw [Parse.bind_eq (Parse.peek_eq hs₂)] at h
  by_cases hbrace : u.isPunct "{" = true
  · rw [if_pos hbrace, Parse.bind_ok] at h
    obtain ⟨_, s₂', hguard, h⟩ := h
    obtain ⟨hstate, _⟩ := Parse.refuseProbedBlockArrow_ok_iff.mp hguard
    subst s₂'
    rw [Parse.bind_ok] at h
    obtain ⟨body, s₃, hb, h⟩ := h
    rw [Parse.bind_eq (Parse.spanFrom_eq _ _), Parse.pure_ok] at h
    obtain ⟨rfl, rfl⟩ := h
    intro hlast
    rw [Expr.tokens_arrowBlock] at hlast
    rcases Stmt.blockWords_getLast body with h | h <;>
      simp_all [List.getLast?_append, List.getLast?_cons]
  rw [if_neg hbrace, Parse.pure_bind] at h
  rw [Parse.bind_ok] at h; obtain ⟨body, s₃, hb, h⟩ := h
  have hT₂ : (past s₁ ar r₂).target = T := hK₁.target_eq.trans hT
  have hst := hS _ _ _ hR₂ hT₂ hb
  rw [Parse.bind_eq (Parse.spanFrom_eq _ _)] at h
  simp only [Parse.pure_ok] at h; obtain ⟨rfl, rfl⟩ := h
  intro hlast
  apply hst
  rw [Expr.tokens_arrow, ← List.singleton_append (x := TokenKind.punct "=>"),
    ← List.append_assoc, getLast_expr] at hlast
  exact hlast

theorem parseConditional_stop {T : Edition} {f : Nat} (hA : GivesE T .assign (Parse.parseAssign blk f))
    (hB : GivesBin T 0 (Parse.parseBinary blk f 0)) (hS : StopA T (Parse.parseAssign blk f)) :
    StopC T (Parse.parseConditional blk (f + 1)) := by
  intro s e s' hR hT h
  obtain ⟨x, r, hs⟩ := hR.cons
  simp only [Parse.parseConditional] at h
  rw [Parse.bind_eq (Parse.peek_eq hs), Parse.bind_ok] at h
  obtain ⟨test, s₁, ht, h⟩ := h
  have gt := (hB _ _ _ hR hT ht).1
  have hsb := (hB _ _ _ hR hT ht).2.1
  obtain ⟨q, r₁, hs₁⟩ := gt.ready.cons
  rw [Parse.bind_eq (Parse.peek_eq hs₁)] at h
  by_cases hq : q.isPunct "?" = true
  · rw [if_neg (by simp [hq]), Parse.pure_bind] at h
    have hqk : q.kind = .punct "?" := by simpa [Token.isPunct] using hq
    have hne : q.kind ≠ .eof := by rw [hqk]; simp
    have hR₂ := gt.ready.past hs₁ (gt.ready.more hs₁ hne)
    rw [Parse.bind_eq (Parse.discard_eq (advance_past gt.ready hs₁ hne)), Parse.bind_ok] at h
    obtain ⟨a, s₂, ha, h⟩ := h
    have ga := hA _ _ _ hR₂ (by rw [Kept.past _ _ _ |>.target_eq, gt.kept.target_eq, hT]) ha
    rw [Parse.bind_ok] at h
    obtain ⟨c, s₃, hc, h⟩ := h
    obtain ⟨_, r₃, _, rfl, hR₃⟩ := expectPunct_inv ga.ready hc
    rw [Parse.bind_ok] at h
    obtain ⟨b, s₄, hb, h⟩ := h
    have hst := hS _ _ _ hR₃ (by
      rw [show (past s₂ c r₃).target = s₂.target from rfl, ga.kept.target_eq, (Kept.past _ _ _).target_eq,
        gt.kept.target_eq, hT]) hb
    rw [Parse.bind_eq (Parse.spanFrom_eq _ _)] at h
    simp only [Parse.pure_ok] at h; obtain ⟨rfl, rfl⟩ := h
    intro hlast
    apply (hst ?_).aStop
    rw [Expr.tokens_cond, ← List.singleton_append (x := TokenKind.punct ":"),
      ← List.append_assoc, getLast_expr] at hlast
    exact hlast
  · rw [if_pos (by simp [hq])] at h
    simp only [Parse.pure_ok] at h; obtain ⟨rfl, rfl⟩ := h
    exact fun _ => hsb.aStop

/-- The rest of `parseAssign` after its operator ends where the value does. -/
theorem assign_tail_stop {T : Edition} {f : Nat} (hS : StopA T (Parse.parseAssign blk f))
    {s₁ s' : ParseState} {e lhs : Expr} {op : AssignOp} {w : Nat} {start : Pos} (hR : Ready s₁)
    (hT : s₁.target = T)
    (hop : ∃ a r, s₁.rest = a ++ r ∧ a.length = w ∧ a.map (·.kind) = symbol op.symbol ∧ r ≠ [])
    (h : (Parse.skip w >>= fun _ => Parse.parseAssign blk f >>= fun value =>
      Parse.spanFrom start >>= fun sp => pure (Expr.assign sp op lhs value)) s₁ = .ok e s') :
    e.tokens.getLast? = some (.punct ">") → EndStop s' := by
  obtain ⟨a, r, ha, rfl, _, hr⟩ := hop
  rw [Parse.bind_ok] at h
  obtain ⟨_, s₂, hsk, h⟩ := h
  obtain ⟨_, hR₂, hK₂⟩ := skip_inv hR ha hr hsk
  rw [Parse.bind_ok] at h
  obtain ⟨value, s₃, hv, h⟩ := h
  have hst := hS _ _ _ hR₂ (by rw [hK₂.target_eq, hT]) hv
  rw [Parse.bind_eq (Parse.spanFrom_eq _ _)] at h
  simp only [Parse.pure_ok] at h; obtain ⟨rfl, rfl⟩ := h
  intro hlast
  apply hst
  simpa only [Expr.tokens_assign, getLast_expr] using hlast

theorem parseAssign_stop {T : Edition} {f : Nat} (hC : GivesE T .cond (Parse.parseConditional blk f))
    (hS : StopA T (Parse.parseAssign blk f)) (hSC : StopC T (Parse.parseConditional blk f))
    (hSW : StopA T (Parse.parseArrow blk f)) : StopA T (Parse.parseAssign blk (f + 1)) := by
  intro s e s' hR hT h
  obtain ⟨x, r, hs⟩ := hR.cons
  simp only [Parse.parseAssign] at h
  rw [Parse.bind_eq (show (get : ParseM ParseState) s = .ok s s from rfl)] at h
  rw [Parse.bind_eq (Parse.startsArrow_eq s)] at h
  cases harr : Parse.arrowStart (s.rest.map (·.kind)) with
  | true =>
    simp only [harr, ↓reduceIte] at h
    rw [Parse.bind_ok] at h
    obtain ⟨e', s₁, he, h⟩ := h
    simp only [Parse.pure_ok] at h; obtain ⟨rfl, rfl⟩ := h
    exact hSW _ _ _ hR hT he
  | false =>
  simp only [harr, Bool.false_eq_true, ↓reduceIte] at h
  rw [Parse.pure_bind] at h
  rw [Parse.bind_eq (Parse.peek_eq hs), Parse.bind_ok] at h
  obtain ⟨lhs, s₁, hl, h⟩ := h
  have gl := hC _ _ _ hR hT hl
  have hsl := hSC _ _ _ hR hT hl
  obtain ⟨y, r₁, hs₁⟩ := gl.ready.cons
  rw [Parse.bind_eq (Parse.peek_eq hs₁)] at h
  by_cases harrow : y.isPunct "=>" = true
  · rw [if_pos harrow, Parse.bind_ok] at h
    obtain ⟨_, _, hf, -⟩ := h
    rw [Parse.diagnoseArrowDefault_ok] at hf
    exact absurd hf (Parse.failAt_ne_ok _ _ _ _ _)
  rw [if_neg harrow, Parse.pure_bind, Parse.bind_ok] at h
  obtain ⟨v, s₂, hv, h⟩ := h
  have hT₁ : s₁.target = T := gl.kept.target_eq.trans hT
  obtain ⟨rfl, hop⟩ := peekAssignOp_inv gl.ready hv
  cases v with
  | none =>
    simp only [Parse.pure_ok] at h; obtain ⟨rfl, rfl⟩ := h
    exact fun hlast => hsl hlast hv
  | some pw =>
    obtain ⟨op, w⟩ := pw
    have hop' := hop op w rfl
    simp only at h
    by_cases hsimple : lhs.isSimpleTarget = true
    · rw [if_pos hsimple, Parse.pure_bind] at h
      cases op <;> simp only at h <;> first
        | (rw [Parse.bind_ok] at h
           obtain ⟨_, s₃, hf, h⟩ := h
           obtain ⟨rfl, _⟩ := requireFeature_inv hf
           exact assign_tail_stop hS gl.ready hT₁ hop' h)
        | (rw [Parse.pure_bind] at h
           exact assign_tail_stop hS gl.ready hT₁ hop' h)
    · rw [if_neg hsimple] at h; exact absurd h (failAt_bind_ne_ok _ _ _ _ _ _)

/-- If the expression prints a final `>`, no `<`, `>`, `+`, `-` or `=` comes
next. An arrow with a block body need not stop at these operators, but its
printed last token is `}`, so it needs no follow test. -/
theorem exprs_stop (T : Edition) (hBlk : GivesBlock T blk) : ∀ f : Nat,
    StopA T (Parse.parseExpression blk f) ∧ StopA T (Parse.parseAssign blk f) ∧
      StopC T (Parse.parseConditional blk f) ∧ StopA T (Parse.parseArrow blk f)
  | 0 => by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intro s e s' _ _ h <;>
      first
      | (simp only [Parse.parseExpression] at h; exact absurd h (outOfFuel_ne_ok _ _ _))
      | (simp only [Parse.parseAssign] at h; exact absurd h (outOfFuel_ne_ok _ _ _))
      | (simp only [Parse.parseConditional] at h; exact absurd h (outOfFuel_ne_ok _ _ _))
      | (simp only [Parse.parseArrow] at h; exact absurd h (outOfFuel_ne_ok _ _ _))
  | f + 1 => by
    obtain ⟨-, hS, hSC, hSW⟩ := exprs_stop T hBlk f
    obtain ⟨-, hA, hC, hB, -⟩ := exprs_give T hBlk f
    exact ⟨parseExpression_stop hA hS, parseAssign_stop hC hS hSC hSW, parseConditional_stop hA (hB 0) hS,
      parseArrow_stop hS⟩

/-- After an expression with `EndStop`, a `>` before the next token passes
the follow test when that token is on a new line, or is `;`, `)`, `]`, `}`,
`:` or the end of the file. -/
theorem EndStop.follow_any {s : ParseState} (h : EndStop s) {x : Token} {r : List Token}
    (hs : s.rest = x :: r)
    (hx : x.newlineBefore = true ∨ x.kind = .punct ";" ∨ x.kind = .punct ")" ∨ x.kind = .punct "]" ∨
      x.kind = .punct "}" ∨ x.kind = .punct ":" ∨ x.kind = .eof)
    (tail : List (TokenKind × Bool)) : followObs (x.seen :: tail) = true := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h x r hs
  simp only [Token.seen]
  generalize x.kind = k at *
  rcases hx with hn | rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [followObs]; split <;> simp_all
  all_goals simp (config := { decide := true }) [followObs, Parse.typeArgumentFollowStartsExpression]

theorem EndStop.follow {s : ParseState} (h : EndStop s) {x : Token} {r : List Token} (hs : s.rest = x :: r)
    (hx : x.newlineBefore = true ∨ x.kind = .punct ";" ∨ x.kind = .punct ")" ∨ x.kind = .punct "]" ∨
      x.kind = .punct "}" ∨ x.kind = .punct ":" ∨ x.kind = .eof) :
    followObs (s.rest.map Token.seen) = true := by
  simpa only [hs, List.map_cons] using h.follow_any hs hx (r.map Token.seen)

/-- The next token is on a new line, or ends a statement, a group or a
`case` head. -/
def NextEnds (s : ParseState) : Prop :=
  ∀ x r, s.rest = x :: r → x.newlineBefore = true ∨ x.kind = .punct ";" ∨ x.kind = .punct ")" ∨
    x.kind = .punct "]" ∨ x.kind = .punct "}" ∨ x.kind = .punct ":" ∨ x.kind = .eof

theorem NextEnds.of_punct {s : ParseState} {x : Token} {r : List Token} {p : String} (hs : s.rest = x :: r)
    (hk : x.kind = .punct p) (hp : p = ";" ∨ p = ")" ∨ p = ":") : NextEnds s := by
  intro y q hy
  rw [hs] at hy; obtain ⟨rfl, rfl⟩ := List.cons.inj hy
  rcases hp with rfl | rfl | rfl <;> simp [hk]

/-- `endStatement` reads on only before `;`, `}`, the end of the file, or a
token on a new line. -/
theorem endStatement_next {s s' : ParseState} (h : Parse.endStatement s = .ok () s') : NextEnds s := by
  intro x r hs
  simp only [Parse.endStatement] at h
  rw [Parse.bind_eq (Parse.peek_eq hs)] at h
  by_cases h1 : x.isPunct ";" = true
  · exact .inr (.inl (by simpa [Token.isPunct] using h1))
  · rw [if_neg h1] at h
    split at h
    · simp at h
    simp only [Bool.false_eq_true, if_false] at h
    split at h
    · rename_i hc
      simp only [Bool.or_eq_true, Token.isPunct, Token.isEof, beq_iff_eq] at hc
      rcases hc with (hc | hc) | hc
      · exact .inr (.inr (.inr (.inr (.inl hc))))
      · exact .inr (.inr (.inr (.inr (.inr (.inr hc)))))
      · exact .inl hc
    · split at h
      · exact absurd h (Parse.failAt_ne_ok _ _ _ _ _)
      · exact absurd h (Parse.unexpected_ne_ok _ _ _ _ _)

/-- A `;` or `)` printed after an expression with `EndStop`, where the next
source token ends the statement or the group. -/
theorem followsAt_next {s : ParseState} {e : Expr} {c : String} (hc : c = ";" ∨ c = ")") (hR : Ready s)
    (hst : e.tokens.getLast? = some (.punct ">") → EndStop s) (hn : NextEnds s) :
    FollowsAt e.tokens.getLast? (s.rest.map Token.seen) [(.punct c, false)] s.blockArrowProbes := by
  obtain ⟨x, r, hs⟩ := hR.cons
  obtain ⟨xs, l, hl⟩ := (List.eq_nil_or_concat e.tokens).resolve_left (Expr.tokens_ne_nil e)
  have hl' : e.tokens.getLast? = some l := by rw [hl]; simp
  rw [hl']
  rw [hs]
  simp only [List.map_cons]
  apply followsAt_end hc
  intro hgt
  have hf := (hst (by rw [hl', hgt])).follow hs (hn x r hs)
  simpa only [hs, List.map_cons] using hf

/-- `followsAt_next` for a `:`. -/
theorem followsAt_nextColon {s : ParseState} {e : Expr} (hR : Ready s)
    (hst : e.tokens.getLast? = some (.punct ">") → EndStop s) (hn : NextEnds s) :
    FollowsAt e.tokens.getLast? (s.rest.map Token.seen) [(.punct ":", false)] s.blockArrowProbes := by
  obtain ⟨x, r, hs⟩ := hR.cons
  obtain ⟨xs, l, hl⟩ := (List.eq_nil_or_concat e.tokens).resolve_left (Expr.tokens_ne_nil e)
  have hl' : e.tokens.getLast? = some l := by rw [hl]; simp
  rw [hl']
  rw [hs]
  simp only [List.map_cons]
  apply followsAt_colon
  intro hgt
  have hf := (hst (by rw [hl', hgt])).follow hs (hn x r hs)
  simpa only [hs, List.map_cons] using hf

/-! ### Statements -/

theorem VarKind.word_ok (T : Edition) : ∀ k : VarKind, Word.ok T k.word = true
  | .const => by simp only [VarKind.word]; word_ok
  | .«let» => by simp only [VarKind.word]; word_ok

theorem exportWords_ok (T : Edition) (e : Bool) : WordsOK T (exportWords e) := by
  cases e <;> simp only [exportWords, Bool.false_eq_true, ↓reduceIte] <;> words_ok

theorem VarDecl.wordsOK {T : Edition} (d : VarDecl) (hn : Word.ok T (identWord d.name) = true)
    (ht : ∀ t, d.type = some t → WordsOK T t.words) (he : ∀ e, d.init = some e → WordsOK T e.words) :
    WordsOK T d.words := by
  have hk := VarKind.word_ok T d.kind
  have h1 := typeAnnotation_ok ht
  have h2 : WordsOK T (match d.init with | some e => punctWord "=" :: e.words | none => []) := by
    cases h : d.init with
    | none => exact WordsOK.nil
    | some e => have := he e h; words_ok
  rw [VarDecl.words_eq]
  words_ok

theorem Field.wordsOK {T : Edition} (f : Field) (hn : Word.ok T (propertyName f.name) = true)
    (ht : WordsOK T f.type.words) : WordsOK T f.words := by
  unfold Field.words
  split <;> split <;> words_ok

theorem EnumMember.wordsOK {T : Edition} (m : EnumMember) (hn : Word.ok T (propertyName m.name) = true)
    (hv : Word.ok T [.string m.value] = true) : WordsOK T m.words := by
  unfold EnumMember.words
  words_ok

theorem ImportName.wordsOK {T : Edition} (n : ImportName) (hn : Word.ok T (identWord n.name) = true)
    (ha : ∀ a, n.alias = some a → Word.ok T (identWord a) = true) : WordsOK T n.words := by
  unfold ImportName.words
  cases hal : n.alias with
  | none => simp only [aliasWords, List.append_nil]; split <;> words_ok
  | some a => have := ha a hal; simp only [aliasWords]; split <;> words_ok

/-- Every line that `st` prints, at every depth, has words that lex back. -/
def StmtOK (T : Edition) (st : Stmt) : Prop := ∀ d, ∀ l ∈ st.lines d, WordsOK T l.2

theorem WordsOK.callbackGap_ok {T : Edition} (line : List Word) : WordsOK T (callbackGap line) := by
  unfold callbackGap
  split
  · exact WordsOK.nil
  · exact WordsOK.cons (by simp [lineBreak, Word.ok]) WordsOK.nil

theorem WordsOK.joinWordLines {T : Edition} : ∀ lines : List (List Word),
    (∀ ws ∈ lines, WordsOK T ws) → WordsOK T (joinWordLines lines)
  | [], _ => WordsOK.nil
  | [ws], h => h ws (by simp)
  | ws :: next :: more, h => by
    change WordsOK T ((ws ++ callbackGap ws) ++ Syntax.joinWordLines (next :: more))
    rw [List.append_assoc]
    exact (h ws (by simp)).append
      ((WordsOK.callbackGap_ok ws).append
        (WordsOK.joinWordLines (next :: more) (fun xs hx => h xs (by simp [hx]))))

theorem StmtOK.callbackWords {T : Edition} {st : Stmt} (h : StmtOK T st) :
    WordsOK T (joinWordLines ((st.lines 0).map Prod.snd)) := by
  apply WordsOK.joinWordLines
  intro ws hw
  obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hw
  exact h 0 l hl

theorem StmtOK.one {T : Edition} {st : Stmt} {ws : List Word} (h : ∀ d, st.lines d = [(d, ws)])
    (hw : WordsOK T ws) : StmtOK T st := by
  intro d l hl; rw [h d, List.mem_singleton] at hl; subst hl; exact hw

theorem StmtOK.head {T : Edition} {st b : Stmt} {ws : List Word} (h : ∀ d, st.lines d = (d, ws) :: b.lines (d + 1))
    (hw : WordsOK T ws) (hb : StmtOK T b) : StmtOK T st := by
  intro d l hl; rw [h d] at hl
  rcases List.mem_cons.mp hl with rfl | hl
  · exact hw
  · exact hb _ l hl

section
variable {T : Edition} {sp : Span}

theorem StmtOK.varDecl {d : VarDecl} (hd : WordsOK T d.words) : StmtOK T (.varDecl sp d) :=
  StmtOK.one (fun _ => rfl) hd

theorem StmtOK.exprStmt {e : Expr} (he : WordsOK T e.words) : StmtOK T (.exprStmt sp e) :=
  StmtOK.one (fun _ => rfl) (by words_ok)

theorem StmtOK.retNone : StmtOK T (.returnStmt sp none) := StmtOK.one (fun _ => rfl) (by words_ok)

theorem StmtOK.retSome {e : Expr} (he : WordsOK T e.words) : StmtOK T (.returnStmt sp (some e)) :=
  StmtOK.one (fun _ => rfl) (by words_ok)

theorem StmtOK.throw {e : Expr} (he : WordsOK T e.words) : StmtOK T (.throwStmt sp e) :=
  StmtOK.one (fun _ => rfl) (by words_ok)

theorem StmtOK.brk : StmtOK T (.breakStmt sp) := StmtOK.one (fun _ => rfl) (by words_ok)

theorem StmtOK.cont : StmtOK T (.continueStmt sp) := StmtOK.one (fun _ => rfl) (by words_ok)

theorem StmtOK.empty : StmtOK T (.empty sp) := StmtOK.one (fun _ => rfl) (by words_ok)

theorem StmtOK.ifThen {test : Expr} {t : Stmt} (h1 : WordsOK T test.words) (ht : StmtOK T t) :
    StmtOK T (.ifStmt sp test t none) :=
  StmtOK.head (fun _ => rfl) (by words_ok) ht

theorem StmtOK.ifElse {test : Expr} {t e : Stmt} (h1 : WordsOK T test.words) (ht : StmtOK T t) (he : StmtOK T e) :
    StmtOK T (.ifStmt sp test t (some e)) := by
  intro d l hl
  simp only [Stmt.lines, List.mem_cons, List.mem_append] at hl
  rcases hl with (rfl | hl) | (rfl | hl)
  · words_ok
  · exact ht _ l hl
  · words_ok
  · exact he _ l hl

theorem StmtOK.forOfPattern {kind : VarKind} {p : ArrayPattern} {it : Expr} {body : Stmt}
    (h1 : WordsOK T it.words) (hp : WordsOK T p.words) (hb : StmtOK T body) :
    StmtOK T (.forOfPattern sp kind p it body) := by
  have hk := VarKind.word_ok T kind
  exact StmtOK.head (fun _ => rfl) (by words_ok) hb

theorem StmtOK.forOf {kind : VarKind} {name : String} {it : Expr} {body : Stmt} (h1 : WordsOK T it.words)
    (hn : Word.ok T (identWord name) = true) (hb : StmtOK T body) : StmtOK T (.forOfStmt sp kind name it body) := by
  have hk := VarKind.word_ok T kind
  exact StmtOK.head (fun _ => rfl) (by words_ok) hb

theorem StmtOK.counted {init : Option VarDecl} {test update : Option Expr} {body : Stmt}
    (hi : ∀ d, init = some d → WordsOK T d.words) (ht : ∀ e, test = some e → WordsOK T e.words)
    (hu : ∀ e, update = some e → WordsOK T e.words) (hb : StmtOK T body) :
    StmtOK T (.forStmt sp init test update body) := by
  have h1 : WordsOK T (forInitWords init) := by
    cases init with
    | none => simp only [forInitWords]; words_ok
    | some d => exact hi d rfl
  have h2 : WordsOK T (optWords test) := by
    cases test with
    | none => exact WordsOK.nil
    | some e => exact ht e rfl
  have h3 : WordsOK T (optWords update) := by
    cases update with
    | none => exact WordsOK.nil
    | some e => exact hu e rfl
  exact StmtOK.head (fun _ => rfl) (by words_ok) hb

theorem StmtOK.while {test : Expr} {body : Stmt} (h1 : WordsOK T test.words) (hb : StmtOK T body) :
    StmtOK T (.whileStmt sp test body) :=
  StmtOK.head (fun _ => rfl) (by words_ok) hb

theorem linesOf_ok : ∀ ss : List Stmt, (∀ x ∈ ss, StmtOK T x) → ∀ d, ∀ l ∈ Stmt.linesOf d ss, WordsOK T l.2
  | [], _, d, l, hl => by simp [Stmt.linesOf] at hl
  | x :: ss, h, d, l, hl => by
    simp only [Stmt.linesOf, List.mem_append] at hl
    rcases hl with hl | hl
    · exact h x (by simp) d l hl
    · exact linesOf_ok ss (fun y hy => h y (by simp [hy])) d l hl

theorem StmtOK.block {body : List Stmt} (h : ∀ x ∈ body, StmtOK T x) : StmtOK T (.block sp body) := by
  intro d l hl
  simp only [Stmt.lines, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hl
  rcases hl with (rfl | hl) | rfl
  · words_ok
  · exact linesOf_ok body h _ l hl
  · words_ok

theorem StmtOK.funDecl {name : String} {tps : List String} {params : List Param} {rt : Option TypeExpr}
    {body : Stmt} (hn : Word.ok T (identWord name) = true) (htp : WordsOK T (typeParamWords tps))
    (hp : ∀ p ∈ params, WordsOK T p.words) (hr : ∀ t, rt = some t → WordsOK T t.words) (hb : StmtOK T body) :
    StmtOK T (.funDecl sp name tps params rt body) := by
  have h2 := wordsOK_enclose (T := T) (o := "(") (c := ")") (items := params.map Param.words) (by decide)
    (by decide) (by intro x hx; obtain ⟨p, hp', rfl⟩ := List.mem_map.mp hx; exact hp p hp')
  have h3 := typeAnnotation_ok hr
  intro d l hl
  simp only [Stmt.lines, List.mem_cons] at hl
  rcases hl with rfl | hl
  · words_ok
  · exact hb d l hl

/-- The words of every line of a clause of a `switch` lex back. -/
def ClauseOK (T : Edition) (c : Option Expr × List Stmt) : Prop :=
  WordsOK T (clauseHead c.1) ∧ ∀ x ∈ c.2, StmtOK T x

theorem clauseLines_ok : ∀ cs : List (Option Expr × List Stmt), (∀ c ∈ cs, ClauseOK T c) →
    ∀ d, ∀ l ∈ Stmt.clauseLines d cs, WordsOK T l.2
  | [], _, d, l, hl => by simp [Stmt.clauseLines] at hl
  | (t, b) :: cs, h, d, l, hl => by
    simp only [Stmt.clauseLines, List.mem_cons, List.mem_append] at hl
    rcases hl with (rfl | hl) | hl
    · exact (h (t, b) (by simp)).1
    · exact linesOf_ok b (h (t, b) (by simp)).2 (d + 1) l hl
    · exact clauseLines_ok cs (fun c hc => h c (by simp [hc])) d l hl

theorem StmtOK.switch {disc : Expr} {cs : List (Option Expr × List Stmt)} (h1 : WordsOK T disc.words)
    (hc : ∀ c ∈ cs, ClauseOK T c) : StmtOK T (.switchStmt sp disc cs) := by
  intro d l hl
  simp only [Stmt.lines, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hl
  rcases hl with (rfl | hl) | rfl
  · words_ok
  · exact clauseLines_ok cs hc _ l hl
  · words_ok

end

theorem endStatement_inv {s s' : ParseState} (hR : Ready s) (h : Parse.endStatement s = .ok () s') :
    Ready s' ∧ Kept s s' := by
  obtain ⟨x, r, hs⟩ := hR.cons
  simp only [Parse.endStatement] at h
  rw [Parse.bind_eq (Parse.peek_eq hs)] at h
  by_cases h1 : x.isPunct ";" = true
  · have hk : x.kind = .punct ";" := by simpa [Token.isPunct] using h1
    have hne : x.kind ≠ .eof := by rw [hk]; simp
    rw [if_pos h1, Parse.discard_eq (advance_past hR hs hne)] at h
    cases h
    exact ⟨hR.past hs (hR.more hs hne), Kept.past _ _ _⟩
  · rw [if_neg h1] at h
    split at h
    · simp at h
    simp only [Bool.false_eq_true, if_false] at h
    split at h
    · simp only [Parse.pure_ok] at h; obtain ⟨_, rfl⟩ := h; exact ⟨hR, Kept.refl _⟩
    · split at h
      · exact absurd h (Parse.failAt_ne_ok _ _ _ _ _)
      · exact absurd h (Parse.unexpected_ne_ok _ _ _ _ _)

/-- The end of `parseDeclaration`: no second variable, and a `const` has a
value. -/
theorem varDecl_tail {β : Type} {st s' : ParseState} {c : Prop} [Decidable c] {kw : Token} {d d' : β}
    (hR : Ready st)
    (h : (Parse.peek >>= fun t =>
      if t.isPunct "," = true then (Parse.failAt (A := PUnit) t "declare one variable per statement" >>= fun _ =>
        if c then Parse.failAt (A := PUnit) kw "a 'const' needs a value" >>= fun _ => pure d
        else pure PUnit.unit >>= fun _ => pure d)
      else (pure PUnit.unit >>= fun _ =>
        if c then Parse.failAt (A := PUnit) kw "a 'const' needs a value" >>= fun _ => pure d
        else pure PUnit.unit >>= fun _ => pure d)) st = .ok d' s') :
    ¬c ∧ d' = d ∧ s' = st ∧ Ready s' ∧ Kept st s' := by
  obtain ⟨t, r, hs⟩ := hR.cons
  rw [Parse.bind_eq (Parse.peek_eq hs)] at h
  obtain ⟨_, h⟩ := fail_inv h
  obtain ⟨hc, h⟩ := fail_inv h
  simp only [Parse.pure_ok] at h; obtain ⟨rfl, rfl⟩ := h
  exact ⟨hc, rfl, rfl, hR, Kept.refl _⟩

theorem endStatement_summary {s s' : ParseState} (hR : Ready s)
    (h : Parse.endStatement s = .ok () s') :
    PastSummary 1 s s' [.punct ";"] := by
  obtain ⟨x, r, hs⟩ := hR.cons
  simp only [Parse.endStatement] at h
  rw [Parse.bind_eq (Parse.peek_eq hs)] at h
  by_cases hsemi : x.isPunct ";" = true
  · have hk : x.kind = .punct ";" := by simpa [Token.isPunct] using hsemi
    have hne : x.kind ≠ .eof := by rw [hk]; simp
    rw [if_pos hsemi, Parse.discard_eq (advance_past hR hs hne)] at h
    cases h
    exact ⟨[x], false, by simpa [past] using hs,
      by simpa [hk] using ScanSummary.semicolon, false, ScanSummary.semicolon, id⟩
  · rw [if_neg hsemi] at h
    split at h
    · simp at h
    simp only [Bool.false_eq_true, if_false] at h
    split at h
    · simp only [Parse.pure_ok] at h
      obtain ⟨_, rfl⟩ := h
      exact ⟨[], false, rfl, ScanSummary.nil 1, false, ScanSummary.semicolon, id⟩
    · split at h
      · exact absurd h (Parse.failAt_ne_ok _ _ _ _ _)
      · exact absurd h (Parse.unexpected_ne_ok _ _ _ _ _)

theorem parseDeclaration_inv {T : Edition} (hCB : GivesBlock T blk)
    {s s' : ParseState} {d : VarDecl} {x : Token} {r : List Token}
    (hR : Ready s) (hT : s.target = T) (hs : s.rest = x :: r) (hx : x.kind ≠ .eof)
    (h : Parse.parseDeclaration blk s = .ok d s') :
    Ready s' ∧ Kept s s' ∧ (NextEnds s' → d.wf T = true) ∧ WordsOK T d.words := by
  simp only [Parse.parseDeclaration] at h
  rw [Parse.bind_eq (advance_past hR hs hx)] at h
  have hR₁ := hR.past hs (hR.more hs hx)
  obtain ⟨y, r₁, hs₁⟩ := hR₁.cons
  rw [Parse.bind_eq (Parse.peek_eq hs₁)] at h
  obtain ⟨_, h⟩ := fail_inv h
  rw [Parse.bind_ok] at h; obtain ⟨name, s₂, hn, h⟩ := h
  have hnok := readName_words hR₁ hT hn
  obtain ⟨tn, r₂, _, hnr, _, rfl, hR₂⟩ := readName_inv hR₁ hn
  have hname : exprName name = true := by simpa [exprName] using hnr
  have hT₂ : (past (past s x r) tn r₂).target = T := hT
  obtain ⟨z, r₃, hs₃⟩ := hR₂.cons
  rw [Parse.bind_eq (Parse.peek_eq hs₃)] at h
  have hK₂ : Kept s (past (past s x r) tn r₂) := (Kept.past _ _ _).trans (Kept.past _ _ _)
  by_cases hcol : z.isPunct ":" = true
  · have hzk : z.kind = .punct ":" := by simpa [Token.isPunct] using hcol
    have hzne : z.kind ≠ .eof := by rw [hzk]; simp
    have hR₃' := hR₂.past hs₃ (hR₂.more hs₃ hzne)
    rw [if_pos hcol, Parse.bind_eq (Parse.discard_eq (advance_past hR₂ hs₃ hzne)), Parse.bind_eq (Parse.budget_eq _),
      Parse.bind_ok] at h
    obtain ⟨ty, s₃, hty, h⟩ := h
    obtain ⟨htwo, hR₃, hK₃⟩ := (types_give T _).1 _ _ _ hR₃' hT hty
    have htw := both_left htwo
    have htok := both_right htwo
    rw [Parse.pure_bind] at h
    have hK₃' : Kept s s₃ := hK₂.trans ((Kept.past _ _ _).trans hK₃)
    obtain ⟨w, r₄, hs₄⟩ := hR₃.cons
    rw [Parse.bind_eq (Parse.peek_eq hs₄)] at h
    by_cases heq : w.isPunct "=" = true
    · have hwk : w.kind = .punct "=" := by simpa [Token.isPunct] using heq
      have hwne : w.kind ≠ .eof := by rw [hwk]; simp
      have hR₄ := hR₃.past hs₄ (hR₃.more hs₄ hwne)
      rw [if_pos heq, Parse.bind_eq (Parse.discard_eq (advance_past hR₃ hs₄ hwne)), Parse.bind_eq (Parse.budget_eq _),
        Parse.bind_ok] at h
      obtain ⟨v, s₅, hv, h⟩ := h
      have hT₄ : (past s₃ w r₄).target = T := by
        rw [show (past s₃ w r₄).target = s₃.target from rfl, hK₃'.target_eq, hT]
      have gv := (exprs_give T hCB _).2.1 _ _ _ hR₄ hT₄ hv
      have gvs := (exprs_stop T hCB _).2.1 _ _ _ hR₄ hT₄ hv
      rw [Parse.pure_bind] at h
      obtain ⟨_, rfl, rfl, hR', hK'⟩ := varDecl_tail gv.ready h
      refine ⟨hR', hK₃'.trans ((Kept.past _ _ _).trans (gv.kept.trans hK')), ?_,
        VarDecl.wordsOK _ hnok (fun t ht => by simp at ht; subst ht; exact htok)
          (fun e he => by simp at he; subst he; exact gv.ok)⟩
      intro hn
      simp only [VarDecl.wf, Bool.and_eq_true]
      exact ⟨⟨hname, htw⟩, gv.wf, gv.afterAt _ (followsAt_next (.inl rfl) gv.ready gvs hn)⟩
    · rw [if_neg heq, Parse.pure_bind] at h
      obtain ⟨hc, rfl, -, hR', hK'⟩ := varDecl_tail hR₃ h
      refine ⟨hR', hK₃'.trans hK', ?_,
        VarDecl.wordsOK _ hnok (fun t ht => by simp at ht; subst ht; exact htok) (fun e he => by simp at he)⟩
      intro _
      simp only [VarDecl.wf, Bool.and_eq_true]
      refine ⟨⟨hname, htw⟩, ?_⟩
      revert hc; cases x.isKeyword "const" <;> decide
  · rw [if_neg hcol, Parse.pure_bind] at h
    obtain ⟨w, r₄, hs₄⟩ := hR₂.cons
    rw [Parse.bind_eq (Parse.peek_eq hs₄)] at h
    by_cases heq : w.isPunct "=" = true
    · have hwk : w.kind = .punct "=" := by simpa [Token.isPunct] using heq
      have hwne : w.kind ≠ .eof := by rw [hwk]; simp
      have hR₄ := hR₂.past hs₄ (hR₂.more hs₄ hwne)
      rw [if_pos heq, Parse.bind_eq (Parse.discard_eq (advance_past hR₂ hs₄ hwne)), Parse.bind_eq (Parse.budget_eq _),
        Parse.bind_ok] at h
      obtain ⟨v, s₅, hv, h⟩ := h
      have gv := (exprs_give T hCB _).2.1 _ _ _ hR₄ hT₂ hv
      have gvs := (exprs_stop T hCB _).2.1 _ _ _ hR₄ hT₂ hv
      rw [Parse.pure_bind] at h
      obtain ⟨_, rfl, rfl, hR', hK'⟩ := varDecl_tail gv.ready h
      refine ⟨hR', hK₂.trans ((Kept.past _ _ _).trans (gv.kept.trans hK')), ?_,
        VarDecl.wordsOK _ hnok (fun t ht => by simp at ht) (fun e he => by simp at he; subst he; exact gv.ok)⟩
      intro hn
      simp only [VarDecl.wf, Bool.and_eq_true]
      exact ⟨⟨hname, trivial⟩, gv.wf, gv.afterAt _ (followsAt_next (.inl rfl) gv.ready gvs hn)⟩
    · rw [if_neg heq, Parse.pure_bind] at h
      obtain ⟨hc, rfl, -, hR', hK'⟩ := varDecl_tail hR₂ h
      refine ⟨hR', hK₂.trans hK', ?_,
        VarDecl.wordsOK _ hnok (fun t ht => by simp at ht) (fun e he => by simp at he)⟩
      intro _
      simp only [VarDecl.wf, Bool.and_eq_true]
      refine ⟨⟨hname, trivial⟩, ?_⟩
      revert hc; cases x.isKeyword "const" <;> decide

theorem parseVarDecl_inv {T : Edition} (hCB : GivesBlock T blk)
    {s s' : ParseState} {d : VarDecl} {x : Token} {r : List Token}
    (hR : Ready s) (hT : s.target = T) (hs : s.rest = x :: r) (hx : x.kind ≠ .eof)
    (h : Parse.parseVarDecl blk s = .ok d s') : Ready s' ∧ Kept s s' ∧ d.wf T = true ∧ WordsOK T d.words := by
  simp only [Parse.parseVarDecl] at h
  rw [Parse.bind_eq (show (get : ParseM ParseState) s = .ok s s from rfl)] at h
  rw [Parse.bind_ok] at h; obtain ⟨d₁, s₁, hd, h⟩ := h
  obtain ⟨hR₁, hK₁, hw, hok⟩ := parseDeclaration_inv hCB hR hT hs hx hd
  rw [Parse.bind_ok] at h; obtain ⟨_, s₂, he, h⟩ := h
  rw [Parse.diagnoseArrowDefault_ok] at he
  obtain ⟨hR₂, hK₂⟩ := endStatement_inv hR₁ he
  simp only [Parse.pure_ok] at h; obtain ⟨rfl, rfl⟩ := h
  exact ⟨hR₂, hK₁.trans hK₂, hw (endStatement_next he), hok⟩

/-- What `parseDestructure` gives: a well-formed destructuring whose words
lex back. -/
theorem parseDestructure_gives {T : Edition} (hCB : GivesBlock T blk)
    {s s' : ParseState} {st : Stmt} {start : Pos} {x : Token}
    {r : List Token} (hR : Ready s) (hT : s.target = T) (hs : s.rest = x :: r) (hx : x.kind ≠ .eof)
    (h : Parse.parseDestructure blk start s = .ok st s') :
    Ready s' ∧ Kept s s' ∧ st.wf T s.inFunction (s.loopDepth != 0) = true ∧ st.openIf = false ∧ StmtOK T st := by
  simp only [Parse.parseDestructure] at h
  rw [Parse.bind_eq (advance_past hR hs hx)] at h
  have hR₁ := hR.past hs (hR.more hs hx)
  rw [Parse.bind_ok] at h; obtain ⟨p, s₅, hrp, h⟩ := h
  obtain ⟨hR₅, hK₅, hpw, hpok⟩ := readPattern_inv hR₁ hT hrp
  rw [Parse.bind_ok] at h; obtain ⟨ty, s₆, hty, h⟩ := h
  have hKa : Kept s s₅ := (Kept.past _ _ _).trans hK₅
  obtain ⟨hR₆, hK₆, htw, htok⟩ := readAnnotation_inv hR₅ (hKa.target_eq.trans hT) hty
  obtain ⟨w, r₆, hs₆⟩ := hR₆.cons
  rw [Parse.bind_eq (Parse.peek_eq hs₆)] at h
  by_cases heq : w.isPunct "=" = true
  rotate_left; · rw [if_neg heq] at h; exact absurd h (failAt_bind_ne_ok _ _ _ _ _ _)
  rw [if_pos heq, Parse.pure_bind] at h
  have hwne : w.kind ≠ .eof := by simp [Token.isPunct] at heq; rw [heq]; simp
  have hR₇ := hR₆.past hs₆ (hR₆.more hs₆ hwne)
  rw [Parse.bind_eq (Parse.discard_eq (advance_past hR₆ hs₆ hwne)), Parse.bind_eq (Parse.budget_eq _),
    Parse.bind_ok] at h
  obtain ⟨v, s₈, hv, h⟩ := h
  have hKb : Kept s (past s₆ w r₆) := hKa.trans (hK₆.trans (Kept.past _ _ _))
  have gv := (exprs_give T hCB _).2.1 _ _ _ hR₇ (hKb.target_eq.trans hT) hv
  have gvs := (exprs_stop T hCB _).2.1 _ _ _ hR₇ (hKb.target_eq.trans hT) hv
  obtain ⟨z, r₈, hs₈⟩ := gv.ready.cons
  rw [Parse.bind_eq (Parse.peek_eq hs₈)] at h
  obtain ⟨_, h⟩ := fail_inv h
  rw [Parse.bind_ok] at h; obtain ⟨_, s₉, hend', h⟩ := h
  obtain ⟨hR₉, hK₉⟩ := endStatement_inv gv.ready hend'
  rw [Parse.bind_eq (Parse.spanFrom_eq _ _)] at h
  simp only [Parse.pure_ok] at h; obtain ⟨rfl, rfl⟩ := h
  refine ⟨hR₉, hKb.trans (gv.kept.trans hK₉), ?_, rfl, StmtOK.one (fun _ => rfl) ?_⟩
  · cases ty <;> simp only [Stmt.wf, Bool.and_eq_true] <;>
      exact ⟨⟨⟨hpw, by first | exact htw | trivial⟩, gv.wf⟩,
        gv.afterAt _ (followsAt_next (.inl rfl) gv.ready gvs (endStatement_next hend'))⟩
  · have hk := VarKind.word_ok T (if x.isKeyword "const" = true then VarKind.const else .«let»)
    have h1 := typeAnnotation_ok htok
    have h2 := gv.ok
    words_ok

theorem parseObjectDestructure_gives {T : Edition} (hCB : GivesBlock T blk)
    {s s' : ParseState} {st : Stmt} {start : Pos} {x : Token}
    {r : List Token} (hR : Ready s) (hT : s.target = T) (hs : s.rest = x :: r) (hx : x.kind ≠ .eof)
    (h : Parse.parseObjectDestructure blk start s = .ok st s') :
    Ready s' ∧ Kept s s' ∧ st.wf T s.inFunction (s.loopDepth != 0) = true ∧ st.openIf = false ∧ StmtOK T st := by
  simp only [Parse.parseObjectDestructure] at h
  rw [Parse.bind_eq (advance_past hR hs hx)] at h
  have hR₁ := hR.past hs (hR.more hs hx)
  rw [Parse.bind_eq (Parse.budget_eq _), Parse.bind_ok] at h
  obtain ⟨p, s₅, hrp, h⟩ := h
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hPrim, _, _⟩ := exprs_give T hCB _
  have gp := hPrim _ _ _ hR₁ hT hrp
  by_cases hp : p.isObjectPattern = true
  rotate_left; · rw [if_neg hp] at h; exact absurd h (failAt_bind_ne_ok _ _ _ _ _ _)
  rw [if_pos hp, Parse.pure_bind, Parse.bind_ok] at h
  obtain ⟨ty, s₆, hty, h⟩ := h
  have hKa : Kept s s₅ := (Kept.past _ _ _).trans gp.kept
  obtain ⟨hR₆, hK₆, htw, htok⟩ := readAnnotation_inv gp.ready (hKa.target_eq.trans hT) hty
  obtain ⟨w, r₆, hs₆⟩ := hR₆.cons
  rw [Parse.bind_eq (Parse.peek_eq hs₆)] at h
  by_cases heq : w.isPunct "=" = true
  rotate_left; · rw [if_neg heq] at h; exact absurd h (failAt_bind_ne_ok _ _ _ _ _ _)
  rw [if_pos heq, Parse.pure_bind] at h
  have hwne : w.kind ≠ .eof := by simp [Token.isPunct] at heq; rw [heq]; simp
  have hR₇ := hR₆.past hs₆ (hR₆.more hs₆ hwne)
  rw [Parse.bind_eq (Parse.discard_eq (advance_past hR₆ hs₆ hwne)), Parse.bind_eq (Parse.budget_eq _),
    Parse.bind_ok] at h
  obtain ⟨v, s₈, hv, h⟩ := h
  have hKb : Kept s (past s₆ w r₆) := hKa.trans (hK₆.trans (Kept.past _ _ _))
  have gv := (exprs_give T hCB _).2.1 _ _ _ hR₇ (hKb.target_eq.trans hT) hv
  have gvs := (exprs_stop T hCB _).2.1 _ _ _ hR₇ (hKb.target_eq.trans hT) hv
  obtain ⟨z, r₈, hs₈⟩ := gv.ready.cons
  rw [Parse.bind_eq (Parse.peek_eq hs₈)] at h
  obtain ⟨_, h⟩ := fail_inv h
  rw [Parse.bind_ok] at h; obtain ⟨_, s₉, hend', h⟩ := h
  obtain ⟨hR₉, hK₉⟩ := endStatement_inv gv.ready hend'
  rw [Parse.bind_eq (Parse.spanFrom_eq _ _)] at h
  simp only [Parse.pure_ok] at h; obtain ⟨rfl, rfl⟩ := h
  refine ⟨hR₉, hKb.trans (gv.kept.trans hK₉), ?_, rfl, StmtOK.one (fun _ => rfl) ?_⟩
  · cases ty <;> simp only [Stmt.wf, Bool.and_eq_true] <;>
      exact ⟨⟨⟨⟨hp, gp.wf⟩, by first | exact htw | trivial⟩, gv.wf⟩,
        gv.afterAt _ (followsAt_next (.inl rfl) gv.ready gvs (endStatement_next hend'))⟩
  · have hk := VarKind.word_ok T (if x.isKeyword "const" = true then VarKind.const else .«let»)
    have h1 := typeAnnotation_ok htok
    have h2 := gv.ok
    have h3 := gp.ok
    words_ok

/-- What a function of the statement parser gives: a statement that `Stmt.wf`
accepts in the state's function and loop. A statement that ends with an `if`
without `else` has no `else` after it, and a declaration starts with `const`
or `let`. -/
def GivesS (T : Edition) (p : ParseM Stmt) : Prop :=
  ∀ s st s', Ready s → s.target = T → p s = .ok st s' →
    Ready s' ∧ Kept s s' ∧ st.wf T s.inFunction (s.loopDepth != 0) = true ∧
      (st.openIf = true → ∀ u ∈ s'.rest.head?, u.kind ≠ .keyword "else") ∧
      (st.isDecl = true → ∀ x ∈ s.rest.head?,
        x.kind = .keyword "const" ∨ x.kind = .ident "let" ∨ x.kind = .keyword "function") ∧
      StmtOK T st

theorem Stmt.blockWordsOf_append (a b : List Stmt) :
    Stmt.blockWordsOf (a ++ b) = Stmt.blockWordsOf a ++ Stmt.blockWordsOf b := by
  simp [Stmt.blockWordsOf]

theorem blockStep_traces {T : Edition} {p : ParseM Stmt}
    (hp : GivesS T p) (ht : TracesS 1 T p) {s₀ : ParseState} {items items' : Array Stmt}
    {b : Bool} {st st' : ParseState} (hT : s₀.target = T)
    (hI : Ready st ∧ Kept s₀ st ∧
      PastSummary 1 s₀ st (Stmt.blockWordsOf items.toList).flatten)
    (h : Parse.blockStep p items st = .ok (items', b) st') :
    Ready st' ∧ Kept s₀ st' ∧
      PastSummary 1 s₀ st' (Stmt.blockWordsOf items'.toList).flatten := by
  obtain ⟨hR, hK, hsk⟩ := hI
  obtain ⟨x, r, hs⟩ := hR.cons
  simp only [Parse.blockStep] at h
  rw [Parse.bind_eq (Parse.peek_eq hs)] at h
  by_cases hc : x.isPunct "}" = true
  · rw [if_pos hc] at h
    simp only [Parse.pure_ok, Prod.mk.injEq] at h
    obtain ⟨⟨rfl, _⟩, rfl⟩ := h
    exact ⟨hR, hK, hsk⟩
  rw [if_neg hc, Parse.pure_bind] at h
  by_cases he : x.isEof = true
  · rw [if_pos he] at h
    exact absurd h (unexpected_bind_ne_ok _ _ _ _ _ _)
  rw [if_neg he, Parse.pure_bind, Parse.bind_ok] at h
  obtain ⟨y, s₁, hy, h⟩ := h
  obtain ⟨hR₁, hK₁, -⟩ := hp _ _ _ hR (hK.target_eq.trans hT) hy
  have hysk := ht _ _ _ hR (hK.target_eq.trans hT) hy
  simp only [Parse.pure_ok, Prod.mk.injEq] at h
  obtain ⟨⟨rfl, _⟩, rfl⟩ := h
  refine ⟨hR₁, hK.trans hK₁, ?_⟩
  simpa [Stmt.blockWordsOf_append, Stmt.blockWordsOf, List.flatten_append, lineBreak] using hsk.trans hysk

theorem parseBlock_traces {T : Edition} {f : Nat}
    (hS : GivesS T (Parse.parseStatement f)) (hTrace : TracesS 1 T (Parse.parseStatement f)) :
    TracesS 0 T (Parse.parseBlock (f + 1)) := by
  intro s st s' hR hT h
  simp only [Parse.parseBlock] at h
  rw [Parse.bind_ok] at h
  obtain ⟨lb, s₁, hl, h⟩ := h
  obtain ⟨hlk, r, hs, rfl, hR₁⟩ := expectPunct_inv hR hl
  rw [Parse.bind_eq (Parse.budget_eq _), Parse.bind_ok] at h
  obtain ⟨items, s₂, hit, h⟩ := h
  obtain ⟨hR₂, _, hsk⟩ := (iterate_inv
    (I := fun a st => Ready st ∧ Kept (past s lb r) st ∧
      PastSummary 1 (past s lb r) st (Stmt.blockWordsOf a.toList).flatten)
    (fun _ _ _ _ _ hI hst => blockStep_traces (s₀ := past s lb r) hS hTrace
      (show (past s lb r).target = T from hT) hI hst)
    _ #[] _ items s₂
    ⟨hR₁, Kept.refl _, PastSummary.refl 1 _⟩ hit).1
  rw [Parse.bind_ok] at h
  obtain ⟨rb, s₃, hrb, h⟩ := h
  obtain ⟨hrk, r₃, hs₃, rfl, _⟩ := expectPunct_inv hR₂ hrb
  rw [Parse.bind_eq (Parse.spanFrom_eq _ _), Parse.pure_ok] at h
  obtain ⟨rfl, rfl⟩ := h
  obtain ⟨src, hit, hst, hsrc, printedHit, hprint, hhit⟩ := hsk
  refine ⟨lb :: src ++ [rb], hit, ?_, ?_, printedHit, ?_, hhit⟩
  · rw [hs, show (past s₂ rb r₃).rest = r₃ from rfl]
    have hrest : r = src ++ s₂.rest := hst
    rw [hrest, hs₃]
    simp
  · simpa [hlk, hrk] using hsrc.enclose (ho := Or.inr (Or.inr rfl))
      (hc := Or.inr (Or.inr rfl))
  · simpa [Stmt.blockWords, List.flatten_append, punctWord, lineBreak] using
      hprint.enclose (ho := Or.inr (Or.inr rfl)) (hc := Or.inr (Or.inr rfl))

theorem blockStep_inv {T : Edition} {p : ParseM Stmt} (hp : GivesS T p) {s₀ : ParseState} {items items' : Array Stmt}
    {b : Bool} {st st' : ParseState} (hT : s₀.target = T)
    (hI : Ready st ∧ Kept s₀ st ∧
      ∀ x ∈ items.toList, x.wf T s₀.inFunction (s₀.loopDepth != 0) = true ∧ StmtOK T x)
    (h : Parse.blockStep p items st = .ok (items', b) st') :
    Ready st' ∧ Kept s₀ st' ∧ ∀ x ∈ items'.toList, x.wf T s₀.inFunction (s₀.loopDepth != 0) = true ∧ StmtOK T x := by
  obtain ⟨hR, hK, hall⟩ := hI
  obtain ⟨x, r, hs⟩ := hR.cons
  simp only [Parse.blockStep] at h
  rw [Parse.bind_eq (Parse.peek_eq hs)] at h
  by_cases hc : x.isPunct "}" = true
  · rw [if_pos hc] at h; simp only [Parse.pure_ok, Prod.mk.injEq] at h; obtain ⟨⟨rfl, _⟩, rfl⟩ := h
    exact ⟨hR, hK, hall⟩
  rw [if_neg hc, Parse.pure_bind] at h
  by_cases he : x.isEof = true
  · rw [if_pos he] at h; exact absurd h (unexpected_bind_ne_ok _ _ _ _ _ _)
  rw [if_neg he, Parse.pure_bind, Parse.bind_ok] at h
  obtain ⟨y, s₁, hy, h⟩ := h
  obtain ⟨hR₁, hK₁, hw, _, _, hok⟩ := hp _ _ _ hR (hK.target_eq.trans hT) hy
  simp only [Parse.pure_ok, Prod.mk.injEq] at h; obtain ⟨⟨rfl, _⟩, rfl⟩ := h
  refine ⟨hR₁, hK.trans hK₁, fun x' hx' => ?_⟩
  simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hx'
  rcases hx' with hx' | rfl
  · exact hall x' hx'
  · exact ⟨by rw [← hK.inFunction_eq, ← hK.loopDepth_eq]; exact hw, hok⟩

theorem parseBlock_gives {T : Edition} {f : Nat} (hS : GivesS T (Parse.parseStatement f)) :
    GivesS T (Parse.parseBlock (f + 1)) := by
  intro s st s' hR hT h
  simp only [Parse.parseBlock] at h
  rw [Parse.bind_ok] at h; obtain ⟨lb, s₁, hl, h⟩ := h
  obtain ⟨hlk, r, hs, rfl, hR₁⟩ := expectPunct_inv hR hl
  rw [Parse.bind_eq (Parse.budget_eq _), Parse.bind_ok] at h; obtain ⟨items, s₂, hit, h⟩ := h
  obtain ⟨hR₂, hK₂, hall⟩ := (iterate_inv
    (I := fun a st => Ready st ∧ Kept (past s lb r) st ∧
      ∀ x ∈ a.toList, x.wf T (past s lb r).inFunction ((past s lb r).loopDepth != 0) = true ∧ StmtOK T x)
    (fun _ _ _ _ _ hI hst => blockStep_inv (s₀ := past s lb r) hS (show (past s lb r).target = T from hT) hI hst)
    _ #[] _ items s₂ ⟨hR₁, Kept.refl _, by simp⟩ hit).1
  rw [Parse.bind_ok] at h; obtain ⟨rb, s₃, hrb, h⟩ := h
  obtain ⟨_, r₃, _, rfl, hR₃⟩ := expectPunct_inv hR₂ hrb
  rw [Parse.bind_eq (Parse.spanFrom_eq _ _)] at h
  simp only [Parse.pure_ok] at h; obtain ⟨rfl, rfl⟩ := h
  refine ⟨hR₃, (Kept.past _ _ _).trans (hK₂.trans (Kept.past _ _ _)), ?_, by simp [Stmt.openIf],
    by simp [Stmt.isDecl], StmtOK.block (fun x hx => (hall x hx).2)⟩
  simpa [Stmt.wf] using Stmt.allWF_iff.mpr (fun x hx => (hall x hx).1)

/-- A branch: a statement that is not a declaration. -/
def GivesB (T : Edition) (p : ParseM Stmt) : Prop :=
  ∀ s st s', Ready s → s.target = T → p s = .ok st s' →
    Ready s' ∧ Kept s s' ∧ st.wf T s.inFunction (s.loopDepth != 0) = true ∧
      (st.openIf = true → ∀ u ∈ s'.rest.head?, u.kind ≠ .keyword "else") ∧ st.isDecl = false ∧ StmtOK T st

theorem parseBranch_gives {T : Edition} {f : Nat} (hS : GivesS T (Parse.parseStatement f)) :
    GivesB T (Parse.parseBranch (f + 1)) := by
  intro s st s' hR hT h
  obtain ⟨x, r, hs⟩ := hR.cons
  simp only [Parse.parseBranch] at h
  rw [Parse.bind_eq (Parse.peek_eq hs), Parse.bind_ok] at h
  obtain ⟨_, s₁, hd, h⟩ := h
  simp only [Parse.refuseDeclaration] at hd
  by_cases hc : (x.isKeyword "const" || x.isIdent "let" || x.isKeyword "function") = true
  · rw [if_pos hc] at hd; exact absurd hd (Parse.failAt_ne_ok _ _ _ _ _)
  rw [if_neg hc] at hd; simp only [Parse.pure_ok] at hd; obtain ⟨_, rfl⟩ := hd
  obtain ⟨hR', hK', hw, ho, hdecl, hok⟩ := hS _ _ _ hR hT h
  refine ⟨hR', hK', hw, ho, ?_, hok⟩
  cases hst : st.isDecl
  · rfl
  · exfalso
    rcases hdecl hst x (by simp [hs]) with h' | h' | h' <;> simp [Token.isKeyword, Token.isIdent, h'] at hc

/-- `withLoop` reads its body in a loop and leaves the loop depth as it was. -/
theorem withLoop_inv {T : Edition} {p : ParseM Stmt} (hp : GivesB T p) {s s' : ParseState} {st : Stmt} (hR : Ready s)
    (hT : s.target = T) (h : Parse.withLoop p s = .ok st s') :
    Ready s' ∧ Kept s s' ∧ st.wf T s.inFunction true = true ∧
      (st.openIf = true → ∀ u ∈ s'.rest.head?, u.kind ≠ .keyword "else") ∧ st.isDecl = false ∧ StmtOK T st := by
  simp only [Parse.withLoop] at h
  rw [Parse.bind_eq (Parse.modify_eq _ s), Parse.bind_ok] at h
  obtain ⟨b, s₂, hb, h⟩ := h
  have hR₁ : Ready { s with loopDepth := s.loopDepth + 1 } := ⟨hR.1, hR.2.1, hR.2.2.1, hR.2.2.2⟩
  obtain ⟨hR₂, hK₂, hw, ho, hd, hok⟩ := hp _ _ _ hR₁ hT hb
  rw [Parse.bind_eq (Parse.modify_eq _ s₂)] at h
  simp only [Parse.pure_ok] at h; obtain ⟨rfl, rfl⟩ := h
  refine ⟨⟨hR₂.1, hR₂.2.1, hR₂.2.2.1, hR₂.2.2.2⟩,
    ⟨hK₂.eof_eq, hK₂.inFunction_eq, ?_, hK₂.target_eq, hK₂.probes_mono⟩, ?_, ho, hd,
    hok⟩
  · simp [hK₂.loopDepth_eq]
  · simpa using hw

theorem PastObs.endStatement {s₀ s s' : ParseState} {print : List TokenKind}
    (ho : PastObs s₀ s print) (hne : print ≠ []) (he : EndsOK print) (hR : Ready s)
    (hstop : print.getLast? = some (.punct ">") → EndStop s)
    (h : Parse.endStatement s = .ok () s') :
    PastObs s₀ s' (print ++ [.punct ";"]) := by
  obtain ⟨x, r, hs⟩ := hR.cons
  have hn := endStatement_next h x r hs
  have hins := ObsLE.insertSemiAfter (x := x.seen) (r := r.map Token.seen) hne he
    (fun hg tail => (hstop hg).follow_any hs hn tail)
  have hom : PastObs s₀ s (print ++ [.punct ";"]) := by
    refine ⟨?_, ?_⟩
    · have ho' : ObsLE (s₀.rest.map Token.seen) (sameLine print ++ x.seen :: r.map Token.seen) := by
        simpa only [hs, List.map_cons] using ho.strict
      simpa only [hs, List.map_cons, sameLine_append, sameLine_cons, sameLine_nil,
        List.append_assoc, List.cons_append, List.nil_append] using ho'.trans hins
    · obtain ⟨src, hr, hp⟩ := ho.pending
      refine ⟨src, hr, ?_⟩
      intro before depth ht
      have hout := hp before depth ht
      obtain ⟨pre, last, hl⟩ := (List.eq_nil_or_concat print).resolve_left hne
      have hlast : print.getLast? = some last := by rw [hl]; simp
      have hEnds : EndsOK ((before ++ sameLine print).map Prod.fst) := by
        simpa only [List.map_append, sameLine_fst] using he.append (before.map Prod.fst) hne
      have hb : ((before ++ sameLine print).map Prod.fst).getLast? = some last ∧
          NoGtImport ((before ++ sameLine print).map Prod.fst) := by
        refine ⟨?_, hEnds.noGtImport⟩
        simp only [List.map_append, sameLine_fst]
        simp [List.getLast?_append, hlast]
      have hins' := scopedCloseObs_insertEnd
        (pending := s.blockArrowProbes) (boundary := (s.rest.map Token.seen).length)
        (x := x.seen) (r := r.map Token.seen) (by simp [hs])
        (fun hg => (hstop (by rw [hlast, hg])).follow_any hs hn _)
        (before ++ sameLine print) depth (.inl hb)
        (by simpa [hs, List.append_assoc] using hout)
      simpa [hs, sameLine_append, sameLine_cons, sameLine_nil, List.append_assoc] using hins'
  simp only [Parse.endStatement] at h
  rw [Parse.bind_eq (Parse.peek_eq hs)] at h
  by_cases hsemi : x.isPunct ";" = true
  · have hk : x.kind = .punct ";" := by simpa [Token.isPunct] using hsemi
    have hxne : x.kind ≠ .eof := by rw [hk]; simp
    rw [if_pos hsemi, Parse.discard_eq (advance_past hR hs hxne)] at h
    cases h
    simpa only [hk] using ho.trans (PastObs.tok hs)
  · rw [if_neg hsemi] at h
    split at h
    · simp at h
    simp only [Bool.false_eq_true, if_false] at h
    split at h
    · simp only [Parse.pure_ok] at h
      obtain ⟨_, rfl⟩ := h
      exact hom
    · split at h
      · exact absurd h (Parse.failAt_ne_ok _ _ _ _ _)
      · exact absurd h (Parse.unexpected_ne_ok _ _ _ _ _)

/-- An expression statement: an expression that starts with the first token, then the end of the statement. -/
theorem parseExpressionStatement_inv {T : Edition} {f : Nat}
    (hCB : GivesBlock T (Parse.inFunctionBody (Parse.parseBlock f)))
    {s s' : ParseState} {st : Stmt} {x : Token}
    {r : List Token} (hR : Ready s) (hT : s.target = T) (hs : s.rest = x :: r)
    (h : Parse.parseExpressionStatement (f + 1) s = .ok st s') :
    Ready s' ∧ Kept s s' ∧ ∃ sp e, st = .exprStmt sp e ∧ e.wfAt T .assign = true ∧
      e.afterOK [(.punct ";", false)] = true ∧ e.tokens.head? = some x.kind ∧ WordsOK T e.words ∧
      PastSummary 1 s s' (e.tokens ++ [.punct ";"]) ∧
      PastObs s s' (e.tokens ++ [.punct ";"]) := by
  simp only [Parse.parseExpressionStatement] at h
  rw [Parse.bind_eq (Parse.peek_eq hs), Parse.bind_eq (Parse.budget_eq _), Parse.bind_ok] at h
  obtain ⟨e, s₁, he, h⟩ := h
  have ge := (exprs_give T hCB _).1 _ _ _ hR hT he
  have ges := (exprs_stop T hCB _).1 _ _ _ hR hT he
  rw [Parse.bind_ok] at h; obtain ⟨_, s₂, hend, h⟩ := h
  obtain ⟨hR₂, hK₂⟩ := endStatement_inv ge.ready hend
  rw [Parse.bind_eq (Parse.spanFrom_eq _ _)] at h
  simp only [Parse.pure_ok] at h; obtain ⟨rfl, rfl⟩ := h
  obtain ⟨src, h1, _, h3⟩ := ge.tokens
  refine ⟨hR₂, ge.kept.trans hK₂, _, e, rfl, ge.wf,
    ge.afterAt _ (followsAt_next (.inl rfl) ge.ready ges (endStatement_next hend)), ?_, ge.ok,
    ge.pastSummary.trans (endStatement_summary ge.ready hend),
    ge.obs.endStatement (Expr.tokens_ne_nil e) e.endsOK ge.ready ges hend⟩
  rw [← h3]
  cases src with
  | nil => obtain ⟨k, hk, _⟩ := Expr.first e; rw [← h3] at hk; simp at hk
  | cons y src => rw [hs] at h1; simp at h1; simp [h1.1]

theorem parseExpressionStatement_traces {T : Edition} {n : Nat}
    (hCB : ∀ f, n = f + 1 → GivesBlock T (Parse.inFunctionBody (Parse.parseBlock f))) :
    TracesS 1 T (Parse.parseExpressionStatement n) := by
  intro s st s' hR hT h
  cases n with
  | zero =>
    simp only [Parse.parseExpressionStatement] at h
    exact absurd h (outOfFuel_ne_ok _ _ _)
  | succ f =>
    obtain ⟨x, r, hs⟩ := hR.cons
    obtain ⟨_, _, _, e, rfl, _, _, _, _, hsk, _⟩ :=
      parseExpressionStatement_inv (hCB f rfl) hR hT hs h
    simpa [Stmt.blockWords, List.flatten_append, List.flatten_cons,
      List.flatten_nil, List.append_nil, punctWord, Expr.tokens] using hsk

/-- `unless c do failAt …`, where the parser went on: `c` holds. -/
theorem pass_inv {β : Type} {c : Prop} [Decidable c] {t : Token} {msg : String} {K : PUnit → ParseM β}
    {s s' : ParseState} {r : β} (h : (if c then pure PUnit.unit >>= K else Parse.failAt t msg >>= K) s = .ok r s') :
    c ∧ K () s = .ok r s' := by
  by_cases hc : c
  · rw [if_pos hc, Parse.pure_bind] at h; exact ⟨hc, h⟩
  · rw [if_neg hc] at h; exact absurd h (failAt_bind_ne_ok _ _ _ _ _ _)

/-- A value that one of two tests picks, or a refusal. -/
theorem choose_inv {α β : Type} {c1 c2 : Prop} [Decidable c1] [Decidable c2] {a b : α} {t : Token} {msg : String}
    {K : α → ParseM β} {s s' : ParseState} {r : β}
    (h : (if c1 then pure a >>= K else if c2 then pure b >>= K else Parse.failAt t msg >>= K) s = .ok r s') :
    (c1 ∨ c2) ∧ ∃ k, K k s = .ok r s' := by
  by_cases h1 : c1
  · rw [if_pos h1, Parse.pure_bind] at h; exact ⟨.inl h1, a, h⟩
  · rw [if_neg h1] at h
    by_cases h2 : c2
    · rw [if_pos h2, Parse.pure_bind] at h; exact ⟨.inr h2, b, h⟩
    · rw [if_neg h2] at h; exact absurd h (failAt_bind_ne_ok _ _ _ _ _ _)

/-- What `parseForOfPattern` gives, when `parseBody` gives a body that may
stand in a loop. -/
theorem parseForOfPattern_inv {T : Edition} (hCB : GivesBlock T blk)
    {parseBody : ParseM Stmt} (hB : GivesB T parseBody) {start : Pos}
    {kind : VarKind} {s s' : ParseState} {st : Stmt} (hR : Ready s) (hT : s.target = T)
    (h : Parse.parseForOfPattern blk parseBody start kind s = .ok st s') :
    Ready s' ∧ Kept s s' ∧ st.wf T s.inFunction (s.loopDepth != 0) = true ∧
      (st.openIf = true → ∀ u ∈ s'.rest.head?, u.kind ≠ .keyword "else") ∧ st.isDecl = false ∧ StmtOK T st := by
  simp only [Parse.parseForOfPattern] at h
  rw [Parse.bind_ok] at h; obtain ⟨p, s₁, hrp, h⟩ := h
  obtain ⟨hR₁, hK₁, hpw, hpok⟩ := readPattern_inv hR hT hrp
  obtain ⟨o, r₆, hs₆⟩ := hR₁.cons
  rw [Parse.bind_eq (Parse.peek_eq hs₆)] at h
  obtain ⟨hof, h⟩ := pass_inv h
  have hone : o.kind ≠ .eof := by simp [Token.isIdent] at hof; rw [hof]; simp
  have hR₅ := hR₁.past hs₆ (hR₁.more hs₆ hone)
  have hT₅ : (past s₁ o r₆).target = T := hK₁.target_eq.trans hT
  rw [Parse.bind_eq (Parse.discard_eq (advance_past hR₁ hs₆ hone)), Parse.bind_eq (Parse.budget_eq _),
    Parse.bind_ok] at h
  obtain ⟨it, s₅, hit, h⟩ := h
  have git := (exprs_give T hCB _).2.1 _ _ _ hR₅ hT₅ hit
  have gits := (exprs_stop T hCB _).2.1 _ _ _ hR₅ hT₅ hit
  rw [Parse.bind_ok] at h; obtain ⟨rp, s₆, hrp', h⟩ := h
  obtain ⟨hrpk, r₇, hs₇, rfl, hR₆⟩ := expectPunct_inv git.ready hrp'
  rw [Parse.bind_ok] at h; obtain ⟨body, s₇, hbody, h⟩ := h
  have hK : Kept s (past s₅ rp r₇) := hK₁.trans ((Kept.past _ _ _).trans (git.kept.trans (Kept.past _ _ _)))
  obtain ⟨hR₇, hK₇, hbw, hbo, hbd, hbok⟩ := withLoop_inv hB hR₆ (hK.target_eq.trans hT) hbody
  rw [Parse.bind_eq (Parse.spanFrom_eq _ _)] at h
  simp only [Parse.pure_ok] at h; obtain ⟨rfl, rfl⟩ := h
  refine ⟨hR₇, hK.trans hK₇, ?_, by simpa [Stmt.openIf] using hbo, by simp [Stmt.isDecl],
    StmtOK.forOfPattern git.ok hpok hbok⟩
  simp only [Stmt.wf, Bool.and_eq_true, Bool.not_eq_true', Expr.wfParen]
  refine ⟨⟨⟨hpw, git.wf, git.afterAt _ (followsAt_next (.inr rfl) git.ready gits (.of_punct hs₇ hrpk (.inr (.inl rfl))))⟩, hbd⟩, ?_⟩
  rw [← hK.inFunction_eq]; exact hbw

theorem parseForOf_inv {T : Edition} {f : Nat}
    (hCB : GivesBlock T (Parse.inFunctionBody (Parse.parseBlock f)))
    (hB : GivesB T (Parse.parseBranch f)) {s s' : ParseState} {st : Stmt}
    {x : Token} {r : List Token} (hR : Ready s) (hT : s.target = T) (hs : s.rest = x :: r) (hx : x.kind ≠ .eof)
    (h : Parse.parseForOf (f + 1) s = .ok st s') :
    Ready s' ∧ Kept s s' ∧ st.wf T s.inFunction (s.loopDepth != 0) = true ∧
      (st.openIf = true → ∀ u ∈ s'.rest.head?, u.kind ≠ .keyword "else") ∧ st.isDecl = false ∧ StmtOK T st := by
  simp only [Parse.parseForOf] at h
  rw [Parse.bind_eq (advance_past hR hs hx)] at h
  have hR₁ := hR.past hs (hR.more hs hx)
  obtain ⟨y, r₁, hs₁⟩ := hR₁.cons
  rw [Parse.bind_eq (Parse.peek_eq hs₁)] at h
  obtain ⟨_, h⟩ := fail_inv h
  rw [Parse.bind_ok] at h; obtain ⟨lp, s₂, hlp, h⟩ := h
  obtain ⟨_, r₂, _, rfl, hR₂⟩ := expectPunct_inv hR₁ hlp
  obtain ⟨kw, r₃, hs₃⟩ := hR₂.cons
  rw [Parse.bind_eq (Parse.peek_eq hs₃)] at h
  obtain ⟨hkc, kind, h⟩ := choose_inv h
  have hkne : kw.kind ≠ .eof := by
    rcases hkc with h1 | h1
    · simp [Token.isKeyword] at h1; rw [h1]; simp
    · simp [Token.isIdent] at h1; rw [h1]; simp
  have hR₃ := hR₂.past hs₃ (hR₂.more hs₃ hkne)
  rw [Parse.bind_eq (Parse.discard_eq (advance_past hR₂ hs₃ hkne))] at h
  obtain ⟨z, r₄, hs₄⟩ := hR₃.cons
  rw [Parse.bind_eq (Parse.peek_eq hs₄)] at h
  -- A `[` starts a pattern, which `parseForOfPattern` reads.
  by_cases hlb : z.isPunct "[" = true
  · rw [if_pos hlb] at h
    obtain ⟨hR', hK', hw, ho, hd, hok⟩ := parseForOfPattern_inv hCB hB hR₃ hT h
    exact ⟨hR', (Kept.past _ _ _).trans ((Kept.past _ _ _).trans ((Kept.past _ _ _).trans hK')), hw, ho, hd, hok⟩
  rw [if_neg hlb] at h
  obtain ⟨_, h⟩ := fail_inv h
  rw [Parse.bind_ok] at h; obtain ⟨name, s₄, hn, h⟩ := h
  have hnok := readName_words hR₃ hT hn
  obtain ⟨tn, r₅, _, hnr, _, rfl, hR₄⟩ := readName_inv hR₃ hn
  obtain ⟨o, r₆, hs₆⟩ := hR₄.cons
  rw [Parse.bind_eq (Parse.peek_eq hs₆)] at h
  obtain ⟨hof, h⟩ := pass_inv h
  have hone : o.kind ≠ .eof := by simp [Token.isIdent] at hof; rw [hof]; simp
  have hR₅ := hR₄.past hs₆ (hR₄.more hs₆ hone)
  rw [Parse.bind_eq (Parse.discard_eq (advance_past hR₄ hs₆ hone)), Parse.bind_eq (Parse.budget_eq _),
    Parse.bind_ok] at h
  obtain ⟨it, s₅, hit, h⟩ := h
  have git := (exprs_give T hCB _).2.1 _ _ _ hR₅ hT hit
  have gits := (exprs_stop T hCB _).2.1 _ _ _ hR₅ hT hit
  rw [Parse.bind_ok] at h; obtain ⟨rp, s₆, hrp, h⟩ := h
  obtain ⟨hrpk, r₇, hs₇, rfl, hR₆⟩ := expectPunct_inv git.ready hrp
  rw [Parse.bind_ok] at h; obtain ⟨body, s₇, hbody, h⟩ := h
  have hT₆ : (past s₅ rp r₇).target = T := by
    rw [show (past s₅ rp r₇).target = s₅.target from rfl, git.kept.target_eq]; exact hT
  obtain ⟨hR₇, hK₇, hbw, hbo, hbd, hbok⟩ := withLoop_inv hB hR₆ hT₆ hbody
  rw [Parse.bind_eq (Parse.spanFrom_eq _ _)] at h
  simp only [Parse.pure_ok] at h; obtain ⟨rfl, rfl⟩ := h
  have hK : Kept s (past s₅ rp r₇) :=
    (Kept.past _ _ _).trans ((Kept.past _ _ _).trans ((Kept.past _ _ _).trans ((Kept.past _ _ _).trans
      ((Kept.past _ _ _).trans (git.kept.trans (Kept.past _ _ _))))))
  refine ⟨hR₇, hK.trans hK₇, ?_, by simpa [Stmt.openIf] using hbo, by simp [Stmt.isDecl],
    StmtOK.forOf git.ok hnok hbok⟩
  simp only [Stmt.wf, Bool.and_eq_true, Bool.not_eq_true', Expr.wfParen]
  refine ⟨⟨⟨by simpa [exprName] using hnr, git.wf, git.afterAt _ (followsAt_next (.inr rfl) git.ready gits (.of_punct hs₇ hrpk (.inr (.inl rfl))))⟩, hbd⟩, ?_⟩
  rw [← hK.inFunction_eq]; exact hbw

/-- The declaration at the start of a counted `for`. -/
theorem parseForDeclaration_inv {T : Edition} (hCB : GivesBlock T blk)
    {s s' : ParseState} {d : VarDecl} (hR : Ready s) (hT : s.target = T)
    (h : Parse.parseForDeclaration blk s = .ok d s') :
    Ready s' ∧ Kept s s' ∧ (NextEnds s' → d.wf T = true) ∧ d.inFree = true ∧ WordsOK T d.words := by
  obtain ⟨x, r, hs⟩ := hR.cons
  simp only [Parse.parseForDeclaration] at h
  rw [Parse.bind_eq (Parse.peek_eq hs)] at h
  obtain ⟨hk, h⟩ := pass_inv h
  have hx : x.kind ≠ .eof := by
    simp only [Bool.or_eq_true, Token.isKeyword, Token.isIdent, beq_iff_eq] at hk
    rcases hk with hk | hk <;> rw [hk] <;> simp
  rw [Parse.bind_ok] at h; obtain ⟨d₁, s₁, hd, h⟩ := h
  obtain ⟨hR₁, hK₁, hw, hok⟩ := parseDeclaration_inv hCB hR hT hs hx hd
  obtain ⟨hi, h⟩ := fail_inv h
  simp only [Parse.pure_ok] at h; obtain ⟨rfl, rfl⟩ := h
  exact ⟨hR₁, hK₁, hw, by simpa using hi, hok⟩

/-- The first part of a counted `for`: nothing, or a declaration. -/
theorem forInit_inv {T : Edition} (hCB : GivesBlock T blk)
    {s s' : ParseState} {i : Option VarDecl} (hR : Ready s) (hT : s.target = T)
    (h : Parse.unlessPunct ";" (Parse.parseForDeclaration blk) s = .ok i s') :
    Ready s' ∧ Kept s s' ∧ (NextEnds s' → VarDecl.forWF T i = true) ∧ ∀ d, i = some d → WordsOK T d.words := by
  obtain ⟨x, r, hs⟩ := hR.cons
  simp only [Parse.unlessPunct] at h
  rw [Parse.bind_eq (Parse.peek_eq hs)] at h
  split at h
  · simp only [Parse.pure_ok] at h; obtain ⟨rfl, rfl⟩ := h
    exact ⟨hR, Kept.refl _, fun _ => by simp [VarDecl.forWF], by simp⟩
  · rw [Parse.pure_bind, Parse.bind_ok] at h; obtain ⟨d, s₁, hd, h⟩ := h
    obtain ⟨hR₁, hK₁, hw, hi, hok⟩ := parseForDeclaration_inv hCB hR hT hd
    simp only [Parse.pure_ok] at h; obtain ⟨rfl, rfl⟩ := h
    refine ⟨hR₁, hK₁, fun hn => ?_, fun d' hd' => by cases hd'; exact hok⟩
    simp only [VarDecl.forWF, Bool.and_eq_true]; exact ⟨hw hn, hi⟩

/-- The test or the update of a counted `for`, or nothing, before the `;` or
`)` that `stop` names. -/
theorem forPart_inv {T : Edition} (hCB : GivesBlock T blk)
    {stop : String} (hstop : stop = ";" ∨ stop = ")") {s s' : ParseState}
    {o : Option Expr} (hR : Ready s) (hT : s.target = T)
    (h : Parse.unlessPunct stop (do Parse.parseExpression blk (← Parse.budget)) s = .ok o s') :
    Ready s' ∧ Kept s s' ∧ (NextEnds s' → Expr.optWF T stop o = true) ∧ ∀ e, o = some e → WordsOK T e.words := by
  obtain ⟨x, r, hs⟩ := hR.cons
  simp only [Parse.unlessPunct] at h
  rw [Parse.bind_eq (Parse.peek_eq hs)] at h
  split at h
  · simp only [Parse.pure_ok] at h; obtain ⟨rfl, rfl⟩ := h
    exact ⟨hR, Kept.refl _, fun _ => by simp [Expr.optWF], by simp⟩
  · rw [Parse.pure_bind, Parse.bind_ok] at h; obtain ⟨e, s₁, he, h⟩ := h
    rw [Parse.bind_eq (Parse.budget_eq _)] at he
    have ge := (exprs_give T hCB _).1 _ _ _ hR hT he
    have ges := (exprs_stop T hCB _).1 _ _ _ hR hT he
    simp only [Parse.pure_ok] at h; obtain ⟨rfl, rfl⟩ := h
    refine ⟨ge.ready, ge.kept, fun hn => ?_, fun e' he' => by cases he'; exact ge.ok⟩
    simp only [Expr.optWF, Bool.and_eq_true]; exact ⟨ge.wf, ge.afterAt _ (followsAt_next hstop ge.ready ges hn)⟩

theorem parseFor_inv {T : Edition} {f : Nat}
    (hCB : GivesBlock T (Parse.inFunctionBody (Parse.parseBlock f)))
    (hB : GivesB T (Parse.parseBranch f)) {s s' : ParseState} {st : Stmt}
    {x : Token} {r : List Token} (hR : Ready s) (hT : s.target = T) (hs : s.rest = x :: r) (hx : x.kind ≠ .eof)
    (h : Parse.parseFor (f + 1) s = .ok st s') :
    Ready s' ∧ Kept s s' ∧ st.wf T s.inFunction (s.loopDepth != 0) = true ∧
      (st.openIf = true → ∀ u ∈ s'.rest.head?, u.kind ≠ .keyword "else") ∧ st.isDecl = false ∧ StmtOK T st := by
  simp only [Parse.parseFor] at h
  rw [Parse.bind_eq (advance_past hR hs hx)] at h
  have hR₁ := hR.past hs (hR.more hs hx)
  rw [Parse.bind_ok] at h; obtain ⟨lp, s₂, hlp, h⟩ := h
  obtain ⟨_, r₂, _, rfl, hR₂⟩ := expectPunct_inv hR₁ hlp
  rw [Parse.bind_ok] at h; obtain ⟨init, s₃, hinit, h⟩ := h
  obtain ⟨hR₃, hK₃, hiw, hiok⟩ := forInit_inv hCB hR₂ hT hinit
  rw [Parse.bind_ok] at h; obtain ⟨sm, s₄, hsm, h⟩ := h
  obtain ⟨hsmk, r₄, hs₄, rfl, hR₄⟩ := expectPunct_inv hR₃ hsm
  have hK₄ : Kept s (past s₃ sm r₄) := (Kept.past _ _ _).trans ((Kept.past _ _ _).trans (hK₃.trans (Kept.past _ _ _)))
  rw [Parse.bind_ok] at h; obtain ⟨test, s₅, htest, h⟩ := h
  obtain ⟨hR₅, hK₅, htw, htok⟩ := forPart_inv hCB (.inl rfl) hR₄ (hK₄.target_eq.trans hT) htest
  rw [Parse.bind_ok] at h; obtain ⟨sm₂, s₆, hsm₂, h⟩ := h
  obtain ⟨hsmk₂, r₆, hs₆', rfl, hR₆⟩ := expectPunct_inv hR₅ hsm₂
  have hK₆ : Kept s (past s₅ sm₂ r₆) := hK₄.trans (hK₅.trans (Kept.past _ _ _))
  rw [Parse.bind_ok] at h; obtain ⟨update, s₇, hupdate, h⟩ := h
  obtain ⟨hR₇, hK₇, huw, huok⟩ := forPart_inv hCB (.inr rfl) hR₆ (hK₆.target_eq.trans hT) hupdate
  rw [Parse.bind_ok] at h; obtain ⟨rp, s₈, hrp, h⟩ := h
  obtain ⟨hrpk, r₈, hs₈', rfl, hR₈⟩ := expectPunct_inv hR₇ hrp
  have hK₈ : Kept s (past s₇ rp r₈) := hK₆.trans (hK₇.trans (Kept.past _ _ _))
  rw [Parse.bind_ok] at h; obtain ⟨body, s₉, hbody, h⟩ := h
  obtain ⟨hR₉, hK₉, hbw, hbo, hbd, hbok⟩ := withLoop_inv hB hR₈ (hK₈.target_eq.trans hT) hbody
  rw [Parse.bind_eq (Parse.spanFrom_eq _ _)] at h
  simp only [Parse.pure_ok] at h; obtain ⟨rfl, rfl⟩ := h
  refine ⟨hR₉, hK₈.trans hK₉, ?_, by simpa [Stmt.openIf] using hbo, by simp [Stmt.isDecl],
    StmtOK.counted hiok htok huok hbok⟩
  simp only [Stmt.wf, Bool.and_eq_true, Bool.not_eq_true']
  refine ⟨⟨⟨⟨hiw (.of_punct hs₄ hsmk (.inl rfl)), htw (.of_punct hs₆' hsmk₂ (.inl rfl))⟩,
    huw (.of_punct hs₈' hrpk (.inr (.inl rfl)))⟩, hbd⟩, ?_⟩
  rw [← hK₈.inFunction_eq]; exact hbw

/-- `( test )`, after `if` or `while`. -/
theorem parenTest_inv {β : Type} {T : Edition} (hCB : GivesBlock T blk)
    {s s' : ParseState} {K : Expr → ParseM β} {res : β}
    (hR : Ready s) (hT : s.target = T)
    (h : (Parse.expectPunct "(" >>= fun _ => Parse.budget >>= fun b => Parse.parseExpression blk b >>= fun test =>
      Parse.expectPunct ")" >>= fun _ => K test) s = .ok res s') :
    ∃ test s₁, Ready s₁ ∧ Kept s s₁ ∧ test.wfParen T = true ∧ WordsOK T test.words ∧ K test s₁ = .ok res s' := by
  rw [Parse.bind_ok] at h; obtain ⟨lp, s₁, hlp, h⟩ := h
  obtain ⟨_, r₁, _, rfl, hR₁⟩ := expectPunct_inv hR hlp
  rw [Parse.bind_eq (Parse.budget_eq _), Parse.bind_ok] at h; obtain ⟨test, s₂, ht, h⟩ := h
  have gt := (exprs_give T hCB _).1 _ _ _ hR₁ hT ht
  have gts := (exprs_stop T hCB _).1 _ _ _ hR₁ hT ht
  rw [Parse.bind_ok] at h; obtain ⟨rp, s₃, hrp, h⟩ := h
  obtain ⟨hrpk, r₃, hs₃, rfl, hR₃⟩ := expectPunct_inv gt.ready hrp
  exact ⟨test, _, hR₃, (Kept.past _ _ _).trans (gt.kept.trans (Kept.past _ _ _)),
    by simp only [Expr.wfParen, Bool.and_eq_true]; exact ⟨gt.wf, gt.afterAt _ (followsAt_next (.inr rfl) gt.ready gts (.of_punct hs₃ hrpk (.inr (.inl rfl))))⟩, gt.ok, h⟩

/-- A statement that is not a declaration, read by `parseExpressionStatement`, is well formed. -/
theorem exprStmt_gives {T : Edition} {n : Nat}
    (hCB : ∀ f, n = f + 1 → GivesBlock T (Parse.inFunctionBody (Parse.parseBlock f)))
    {s s' : ParseState} {st : Stmt} {x : Token} {r : List Token}
    (hR : Ready s) (hT : s.target = T) (hs : s.rest = x :: r) (hx : startsExprStmt (some x.kind) = true)
    (h : Parse.parseExpressionStatement n s = .ok st s') :
    Ready s' ∧ Kept s s' ∧ st.wf T s.inFunction (s.loopDepth != 0) = true ∧
      (st.openIf = true → ∀ u ∈ s'.rest.head?, u.kind ≠ .keyword "else") ∧
      (st.isDecl = true → ∀ x ∈ s.rest.head?,
        x.kind = .keyword "const" ∨ x.kind = .ident "let" ∨ x.kind = .keyword "function") ∧
      StmtOK T st := by
  cases n with
  | zero => simp only [Parse.parseExpressionStatement] at h; exact absurd h (outOfFuel_ne_ok _ _ _)
  | succ m => ?_
  obtain ⟨hR', hK', sp, e, rfl, hw, ha, hh, hok, _, _⟩ :=
    parseExpressionStatement_inv (hCB m rfl) hR hT hs h
  refine ⟨hR', hK', ?_, by simp [Stmt.openIf], by simp [Stmt.isDecl], StmtOK.exprStmt hok⟩
  simp only [Stmt.wf, Bool.and_eq_true]
  exact ⟨⟨hw, ha⟩, by rw [hh]; exact hx⟩

/-- `parseClauseBreak` gives a `break`. -/
theorem parseClauseBreak_inv {s s' : ParseState} {st : Stmt} {x : Token} {r : List Token} (hR : Ready s)
    (hs : s.rest = x :: r) (hx : x.kind ≠ .eof) (h : Parse.parseClauseBreak s = .ok st s') :
    Ready s' ∧ Kept s s' ∧ ∃ sp, st = .breakStmt sp := by
  simp only [Parse.parseClauseBreak] at h
  rw [Parse.bind_eq (advance_past hR hs hx)] at h
  have hR₁ := hR.past hs (hR.more hs hx)
  obtain ⟨y, r₁, hs₁⟩ := hR₁.cons
  rw [Parse.bind_eq (Parse.peek_eq hs₁)] at h
  obtain ⟨_, h⟩ := fail_inv h
  rw [Parse.bind_ok] at h; obtain ⟨_, s₂, hend, h⟩ := h
  obtain ⟨hR₂, hK₂⟩ := endStatement_inv hR₁ hend
  rw [Parse.bind_eq (Parse.spanFrom_eq _ _)] at h
  simp only [Parse.pure_ok] at h; obtain ⟨rfl, rfl⟩ := h
  exact ⟨hR₂, (Kept.past _ _ _).trans hK₂, _, rfl⟩

/-- One step of the loop over the statements of a clause keeps its invariant. -/
theorem clauseStep_inv {T : Edition} {p : ParseM Stmt} (hp : GivesS T p) {s₀ : ParseState}
    {items items' : Array Stmt} {b : Bool} {st st' : ParseState} (hT : s₀.target = T)
    (hI : Ready st ∧ Kept s₀ st ∧
      ∀ x ∈ items.toList, (x.isBreak = true ∨ x.wf T s₀.inFunction (s₀.loopDepth != 0) = true) ∧ StmtOK T x)
    (h : Parse.clauseStep p items st = .ok (items', b) st') :
    Ready st' ∧ Kept s₀ st' ∧ ∀ x ∈ items'.toList, (x.isBreak = true ∨ x.wf T s₀.inFunction (s₀.loopDepth != 0) = true) ∧ StmtOK T x := by
  obtain ⟨hR, hK, hall⟩ := hI
  obtain ⟨x, r, hs⟩ := hR.cons
  simp only [Parse.clauseStep] at h
  rw [Parse.bind_eq (Parse.peek_eq hs)] at h
  by_cases hc : (x.isPunct "}" || x.isKeyword "case" || x.isKeyword "default") = true
  · rw [if_pos hc] at h; simp only [Parse.pure_ok, Prod.mk.injEq] at h; obtain ⟨⟨rfl, _⟩, rfl⟩ := h
    exact ⟨hR, hK, hall⟩
  rw [if_neg hc, Parse.pure_bind] at h
  by_cases he : x.isEof = true
  · rw [if_pos he] at h; exact absurd h (unexpected_bind_ne_ok _ _ _ _ _ _)
  rw [if_neg he, Parse.pure_bind] at h
  by_cases hb : x.isKeyword "break" = true
  · rw [if_pos hb, Parse.bind_ok] at h
    obtain ⟨y, s₁, hy, h⟩ := h
    have hx : x.kind ≠ .eof := by
      have : x.kind = .keyword "break" := by simpa [Token.isKeyword] using hb
      rw [this]; simp
    obtain ⟨hR₁, hK₁, sp, rfl⟩ := parseClauseBreak_inv hR hs hx hy
    simp only [Parse.pure_ok, Prod.mk.injEq] at h; obtain ⟨⟨rfl, _⟩, rfl⟩ := h
    refine ⟨hR₁, hK.trans hK₁, fun x' hx' => ?_⟩
    simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hx'
    rcases hx' with hx' | rfl
    · exact hall x' hx'
    · exact ⟨.inl rfl, StmtOK.brk⟩
  rw [if_neg hb, Parse.pure_bind, Parse.bind_ok] at h
  obtain ⟨y, s₁, hy, h⟩ := h
  obtain ⟨hR₁, hK₁, hw, _, _, hok⟩ := hp _ _ _ hR (hK.target_eq.trans hT) hy
  simp only [Parse.pure_ok, Prod.mk.injEq] at h; obtain ⟨⟨rfl, _⟩, rfl⟩ := h
  refine ⟨hR₁, hK.trans hK₁, fun x' hx' => ?_⟩
  simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hx'
  rcases hx' with hx' | rfl
  · exact hall x' hx'
  · exact ⟨.inr (by rw [← hK.inFunction_eq, ← hK.loopDepth_eq]; exact hw), hok⟩

/-- What `parseClause` gives: a clause whose test `Expr.caseWF` accepts, and
whose statements `Stmt.wf` accepts in the state's function and loop. -/
def GivesC (T : Edition) (p : ParseM (Option Expr × List Stmt)) : Prop :=
  ∀ s c s', Ready s → s.target = T → p s = .ok c s' →
    Ready s' ∧ Kept s s' ∧ Expr.caseWF T c.1 = true ∧
      (∀ x ∈ c.2, (x.isBreak = true ∨ x.wf T s.inFunction (s.loopDepth != 0) = true)) ∧ ClauseOK T c

/-- The `:` of a clause and its statements. -/
theorem clauseTail_inv {T : Edition} {f : Nat} (hS : GivesS T (Parse.parseStatement f)) {s₂ s' : ParseState}
    {y : Option Expr} {c : Option Expr × List Stmt} (hR : Ready s₂) (hT : s₂.target = T)
    (h : (Parse.expectPunct ":" >>= fun _ => Parse.budget >>= fun b =>
      Parse.iterate b #[] (Parse.clauseStep (Parse.parseStatement f)) >>= fun body => pure (y, body.toList)) s₂ =
        .ok c s') :
    Ready s' ∧ Kept s₂ s' ∧ c.1 = y ∧
      ∀ x ∈ c.2, (x.isBreak = true ∨ x.wf T s₂.inFunction (s₂.loopDepth != 0) = true) ∧ StmtOK T x := by
  rw [Parse.bind_ok] at h; obtain ⟨colon, s₃, hc, h⟩ := h
  obtain ⟨_, r₃, _, rfl, hR₃⟩ := expectPunct_inv hR hc
  rw [Parse.bind_eq (Parse.budget_eq _), Parse.bind_ok] at h; obtain ⟨items, s₄, hit, h⟩ := h
  obtain ⟨hR₄, hK₄, hall⟩ := (iterate_inv
    (I := fun a st => Ready st ∧ Kept (past s₂ colon r₃) st ∧
      ∀ x ∈ a.toList, (x.isBreak = true ∨ x.wf T (past s₂ colon r₃).inFunction ((past s₂ colon r₃).loopDepth != 0) = true) ∧
        StmtOK T x)
    (fun _ _ _ _ _ hI hst => clauseStep_inv (s₀ := past s₂ colon r₃) hS
      (show (past s₂ colon r₃).target = T from hT) hI hst)
    _ #[] _ items s₄ ⟨hR₃, Kept.refl _, by simp⟩ hit).1
  simp only [Parse.pure_ok] at h; obtain ⟨rfl, rfl⟩ := h
  exact ⟨hR₄, (Kept.past _ _ _).trans hK₄, rfl, hall⟩

theorem parseClause_gives {T : Edition} {f : Nat}
    (hCB : GivesBlock T (Parse.inFunctionBody (Parse.parseBlock f)))
    (hS : GivesS T (Parse.parseStatement f)) :
    GivesC T (Parse.parseClause (f + 1)) := by
  intro s c s' hR hT h
  obtain ⟨ct, cb⟩ := c
  obtain ⟨x, r, hs⟩ := hR.cons
  simp only [Parse.parseClause] at h
  rw [Parse.bind_ok] at h; obtain ⟨t, s₁, ht, h⟩ := h
  obtain ⟨rfl, hpast⟩ := advance_inv hR hs ht
  by_cases hx : t.kind = .eof
  · rw [if_neg (show ¬ (t.isKeyword "case" = true) by simp [Token.isKeyword, hx]),
      if_neg (show ¬ (t.isKeyword "default" = true) by simp [Token.isKeyword, hx])] at h
    exact absurd h (unexpected_bind_ne_ok _ _ _ _ _ _)
  obtain ⟨rfl, hR₁⟩ := hpast hx
  have hK₁ : Kept s (past s t r) := Kept.past _ _ _
  by_cases hcase : t.isKeyword "case" = true
  · have hkw : t.kind = .keyword "case" := by simpa [Token.isKeyword] using hcase
    rw [if_pos hcase, Parse.bind_eq (Parse.budget_eq _), Parse.bind_ok] at h
    obtain ⟨e, s₂, he, h⟩ := h
    have ge := (exprs_give T hCB _).1 _ _ _ hR₁ hT he
    have ges := (exprs_stop T hCB _).1 _ _ _ hR₁ hT he
    obtain ⟨hfree, h⟩ := pass_inv h
    rw [Parse.pure_bind] at h
    have hcn : NextEnds s₂ := by
      have h' := h
      rw [Parse.bind_ok] at h'; obtain ⟨colon, _, hc, -⟩ := h'
      obtain ⟨hk, r', hs', -⟩ := expectPunct_inv ge.ready hc
      exact .of_punct hs' hk (.inr (.inr rfl))
    obtain ⟨hR', hK', rfl, hall⟩ := clauseTail_inv hS ge.ready (ge.kept.target_eq.trans hT) h
    have hK₂ : Kept s s₂ := hK₁.trans ge.kept
    have hcw : Word.ok T (keywordWord "case") = true := by
      have := hT ▸ hR.tok (x := t) (by simp [hs]) (by simp [hkw])
      simpa [keywordWord, hkw] using this
    have hok := ge.ok
    refine ⟨hR', hK₂.trans hK', ?_, fun y hy => ?_, ?_, fun y hy => (hall y hy).2⟩
    · simp only [Expr.caseWF, Bool.and_eq_true]; exact ⟨⟨ge.wf, hfree⟩, ge.afterAt _ (followsAt_nextColon ge.ready ges hcn)⟩
    · rw [← hK₂.inFunction_eq, ← hK₂.loopDepth_eq]; exact (hall y hy).1
    · simp only [clauseHead]; words_ok
  · rw [if_neg hcase] at h
    by_cases hdef : t.isKeyword "default" = true
    · have hkw : t.kind = .keyword "default" := by simpa [Token.isKeyword] using hdef
      rw [if_pos hdef, Parse.pure_bind] at h
      obtain ⟨hR', hK', rfl, hall⟩ := clauseTail_inv hS hR₁ hT h
      have hdw : Word.ok T (keywordWord "default") = true := by
        have := hT ▸ hR.tok (x := t) (by simp [hs]) (by simp [hkw])
        simpa [keywordWord, hkw] using this
      refine ⟨hR', hK₁.trans hK', by simp [Expr.caseWF], fun y hy => ?_, ?_, fun y hy => (hall y hy).2⟩
      · rw [← hK₁.inFunction_eq, ← hK₁.loopDepth_eq]; exact (hall y hy).1
      · simp only [clauseHead]; words_ok
    · rw [if_neg hdef] at h; exact absurd h (unexpected_bind_ne_ok _ _ _ _ _ _)

/-- One step of the loop over the clauses of a `switch` keeps its invariant. -/
theorem clauseBlockStep_inv {T : Edition} {p : ParseM (Option Expr × List Stmt)} (hp : GivesC T p)
    {s₀ : ParseState} {items items' : Array (Option Expr × List Stmt)} {b : Bool} {st st' : ParseState}
    (hT : s₀.target = T)
    (hI : Ready st ∧ Kept s₀ st ∧ ∀ c ∈ items.toList, Expr.caseWF T c.1 = true ∧
      (∀ x ∈ c.2, (x.isBreak = true ∨ x.wf T s₀.inFunction (s₀.loopDepth != 0) = true)) ∧ ClauseOK T c)
    (h : Parse.blockStep p items st = .ok (items', b) st') :
    Ready st' ∧ Kept s₀ st' ∧ ∀ c ∈ items'.toList, Expr.caseWF T c.1 = true ∧
      (∀ x ∈ c.2, (x.isBreak = true ∨ x.wf T s₀.inFunction (s₀.loopDepth != 0) = true)) ∧ ClauseOK T c := by
  obtain ⟨hR, hK, hall⟩ := hI
  obtain ⟨x, r, hs⟩ := hR.cons
  simp only [Parse.blockStep] at h
  rw [Parse.bind_eq (Parse.peek_eq hs)] at h
  by_cases hc : x.isPunct "}" = true
  · rw [if_pos hc] at h; simp only [Parse.pure_ok, Prod.mk.injEq] at h; obtain ⟨⟨rfl, _⟩, rfl⟩ := h
    exact ⟨hR, hK, hall⟩
  rw [if_neg hc, Parse.pure_bind] at h
  by_cases he : x.isEof = true
  · rw [if_pos he] at h; exact absurd h (unexpected_bind_ne_ok _ _ _ _ _ _)
  rw [if_neg he, Parse.pure_bind, Parse.bind_ok] at h
  obtain ⟨y, s₁, hy, h⟩ := h
  obtain ⟨hR₁, hK₁, hw, hbody, hok⟩ := hp _ _ _ hR (hK.target_eq.trans hT) hy
  simp only [Parse.pure_ok, Prod.mk.injEq] at h; obtain ⟨⟨rfl, _⟩, rfl⟩ := h
  refine ⟨hR₁, hK.trans hK₁, fun c hc' => ?_⟩
  simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hc'
  rcases hc' with hc' | rfl
  · exact hall c hc'
  · exact ⟨hw, fun x hx => by rw [← hK.inFunction_eq, ← hK.loopDepth_eq]; exact hbody x hx, hok⟩

/-- What `parseForOf` or `parseFor` gives, when it starts at a token other than the end of the file. -/
def GivesFor (T : Edition) (p : ParseM Stmt) : Prop :=
  ∀ s st s' x r, Ready s → s.target = T → s.rest = x :: r → x.kind ≠ .eof → p s = .ok st s' →
    Ready s' ∧ Kept s s' ∧ st.wf T s.inFunction (s.loopDepth != 0) = true ∧
      (st.openIf = true → ∀ u ∈ s'.rest.head?, u.kind ≠ .keyword "else") ∧ st.isDecl = false ∧ StmtOK T st

/-- What `GivesS` states, for a parser that `parseStatement` runs only at a
`function`. -/
def GivesFn (T : Edition) (p : ParseM Stmt) : Prop :=
  ∀ s st s', Ready s → s.target = T → (∀ y ∈ s.rest.head?, y.kind = .keyword "function") → p s = .ok st s' →
    Ready s' ∧ Kept s s' ∧ st.wf T s.inFunction (s.loopDepth != 0) = true ∧
      (st.openIf = true → ∀ u ∈ s'.rest.head?, u.kind ≠ .keyword "else") ∧
      (st.isDecl = true → ∀ x ∈ s.rest.head?,
        x.kind = .keyword "const" ∨ x.kind = .ident "let" ∨ x.kind = .keyword "function") ∧
      StmtOK T st

theorem inFunctionBody_inv {α : Type} {body : ParseM α} {s s' : ParseState} {a : α}
    (h : Parse.inFunctionBody body s = .ok a s') :
    ∃ s₁, body { s with inFunction := true, loopDepth := 0 } = .ok a s₁ ∧
      s' = { s₁ with inFunction := s.inFunction, loopDepth := s.loopDepth } := by
  simp only [Parse.inFunctionBody] at h
  have hg : (get : ParseM ParseState) s = .ok s s := rfl
  rw [Parse.bind_eq hg, Parse.bind_eq (Parse.modify_eq _ _), Parse.bind_ok] at h
  obtain ⟨a', s₁, hb, h⟩ := h
  rw [Parse.bind_eq (Parse.modify_eq _ _)] at h
  simp only [Parse.pure_ok] at h; obtain ⟨rfl, rfl⟩ := h
  exact ⟨s₁, hb, rfl⟩

/-- `parseBlock` gives a block. -/
theorem parseBlock_block {n : Nat} {s s' : ParseState} {st : Stmt} (h : Parse.parseBlock n s = .ok st s') :
    st.isBlock = true := by
  cases n with
  | zero => simp only [Parse.parseBlock] at h; exact absurd h (outOfFuel_ne_ok _ _ _)
  | succ m =>
    simp only [Parse.parseBlock] at h
    rw [Parse.bind_ok] at h; obtain ⟨_, _, _, h⟩ := h
    rw [Parse.bind_ok] at h; obtain ⟨_, _, _, h⟩ := h
    rw [Parse.bind_ok] at h; obtain ⟨_, _, _, h⟩ := h
    rw [Parse.bind_ok] at h; obtain ⟨_, _, _, h⟩ := h
    rw [Parse.bind_ok] at h; obtain ⟨_, _, _, h⟩ := h
    simp only [Parse.pure_ok] at h; obtain ⟨rfl, rfl⟩ := h
    rfl

theorem inFunctionBody_givesBlock {T : Edition} {n : Nat}
    (hS : GivesS T (Parse.parseBlock n)) (hTrace : TracesS 0 T (Parse.parseBlock n)) :
    GivesBlock T (Parse.inFunctionBody (Parse.parseBlock n)) := by
  intro s body s' hR hT h
  obtain ⟨s₁, hb, rfl⟩ := inFunctionBody_inv h
  have hR' : Ready { s with inFunction := true, loopDepth := 0 } :=
    ⟨hR.1, hR.2.1, hR.2.2.1, hR.2.2.2⟩
  obtain ⟨hR₁, hK, hw, _, _, hok⟩ := hS _ _ _ hR' hT hb
  have hsk := hTrace _ _ _ hR' hT hb
  refine ⟨⟨hR₁.1, hR₁.2.1, hR₁.2.2.1, hR₁.2.2.2⟩,
    ⟨hK.eof_eq, rfl, rfl, hK.target_eq, hK.probes_mono⟩, parseBlock_block hb, hw, hok.callbackWords, ?_⟩
  exact hsk.balanced

theorem mem_separated {sep : String} {w : Word} : ∀ {items : List (List Word)} {x : List Word},
    x ∈ items → w ∈ x → w ∈ separated sep items
  | [], _, hx, _ => by simp at hx
  | [i], x, hx, hw => by simp at hx; subst hx; simpa [separated] using hw
  | i :: j :: rest, x, hx, hw => by
    simp only [separated, List.mem_append, List.mem_cons]
    rcases List.mem_cons.mp hx with rfl | hx
    · exact .inl hw
    · exact .inr (.inr (mem_separated hx hw))

/-- The rest of the head of a local arrow function, as `localArrowRest`
reads it after a `(`: parameters and a return type that the parser allows
and that lex back. -/
theorem parseReturnType_gives {T : Edition} {s s' : ParseState} {ty : TypeExpr}
    (hR : Ready s) (hT : s.target = T) (h : Parse.parseReturnType s = .ok ty s') :
    (ty.returnWF = true ∧ WordsOK T ty.words) ∧ Ready s' ∧ Kept s s' := by
  simp only [Parse.parseReturnType] at h
  rw [Parse.bind_eq (Parse.budget_eq _), Parse.bind_ok] at h
  obtain ⟨first, s₁, hp, h⟩ := h
  obtain ⟨hw, hR₁, hK₁⟩ := (types_give T _).1 _ _ _ hR hT hp
  obtain ⟨next, rest, hs⟩ := hR₁.cons
  rw [Parse.bind_eq (Parse.peek_eq hs)] at h
  by_cases hi : (next.isIdent "is" && !next.newlineBefore) = true
  · rw [if_pos hi, Parse.pure_bind] at h
    split at h
    next sp name =>
      have hk : next.kind = .ident "is" := by
        simp only [Bool.and_eq_true] at hi
        simpa [Token.isIdent] using hi.1
      have hne : next.kind ≠ .eof := by rw [hk]; simp
      rw [Parse.bind_eq (Parse.discard_eq (advance_past hR₁ hs hne)),
        Parse.bind_eq (Parse.budget_eq _), Parse.bind_ok] at h
      obtain ⟨target, s₂, hpt, h⟩ := h
      obtain ⟨hwt, hR₂, hK₂⟩ := (types_give T _).1 _ _ _
        (hR₁.past hs (hR₁.more hs hne)) (hK₁.target_eq.trans hT) hpt
      rw [Parse.bind_eq (Parse.spanFrom_eq _ _)] at h
      simp only [Parse.pure_ok] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨⟨?_, ?_⟩, hR₂, hK₁.trans ((Kept.past _ _ _).trans hK₂)⟩
      · simpa [TypeExpr.returnWF, TypeExpr.wf, TypeExpr.allWF] using
          And.intro (both_left hw) (both_left hwt)
      · have hn : Word.ok T (identWord name) = true :=
          both_right hw _ (by simp [TypeExpr.words])
        exact WordsOK.cons hn (WordsOK.cons (by words_ok) (both_right hwt))
    next => exact False.elim (Parse.failAt_ne_ok _ _ _ _ _ h)
  · rw [if_neg hi] at h
    simp only [Parse.pure_ok] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨⟨?_, both_right hw⟩, hR₁, hK₁⟩
    have hf := both_left hw
    cases first <;> simp_all [TypeExpr.returnWF, TypeExpr.wf]

theorem localArrowRest_gives {T : Edition} {s s' : ParseState} {ps : List Param} {rt : Option TypeExpr}
    {first : Token} {r : List Token} (hR : Ready s) (hT : s.target = T) (hs : s.rest = first :: r)
    (hp : first.isPunct "(" = true) (h : Parse.localArrowRest s = .ok (some (ps, rt)) s') :
    Ready s' ∧ Kept s s' ∧ (∀ p ∈ ps, p.wf = true) ∧ (∀ p ∈ ps, WordsOK T p.words) ∧
      (∀ t ∈ rt, t.returnWF = true) ∧ (∀ t, rt = some t → WordsOK T t.words) := by
  simp only [Parse.localArrowRest] at h
  rw [Parse.bind_ok] at h; obtain ⟨ps', s₁, hps, h⟩ := h
  obtain ⟨hR₁, hK₁, -, -, -, hpw, hpok, -⟩ := parseArrowParams_gives hR hT hs hps
  rw [hp] at hpok
  have hpok' : ∀ p ∈ ps', WordsOK T p.words := fun p hp' w hw =>
    hpok w (by
      simp only [arrowParams, enclose, List.mem_cons, List.mem_append]
      exact .inl (.inr (mem_separated (List.mem_map.mpr ⟨p, hp', rfl⟩)
        (by rw [Param.bindingWords_of_wf (hpw p hp').1]; exact hw))))
  have hT₁ : s₁.target = T := hK₁.target_eq.trans hT
  -- After the return type, if any: `=>`, then a `{`.
  have tail : ∀ (rt' : Option TypeExpr) (s₂ : ParseState), Ready s₂ → Kept s s₂ →
      (Parse.expectPunct "=>" >>= fun arrow =>
        if arrow.newlineBefore = true then pure none else do
          let t ← Parse.peek
          if t.isPunct "{" = true then pure (some (ps', rt')) else pure none) s₂ = .ok (some (ps, rt)) s' →
      Ready s' ∧ Kept s s' ∧ ps = ps' ∧ rt = rt' := by
    intro rt' s₂ hR₂ hK₂ h
    rw [Parse.bind_ok] at h; obtain ⟨arrow, s₃, harr, h⟩ := h
    obtain ⟨_, r₃, _, rfl, hR₃⟩ := expectPunct_inv hR₂ harr
    by_cases hn : arrow.newlineBefore = true
    · rw [if_pos hn] at h; simp at h
    rw [if_neg hn] at h
    obtain ⟨z, r₄, hs₄⟩ := hR₃.cons
    rw [Parse.bind_eq (Parse.peek_eq hs₄)] at h
    by_cases hb : z.isPunct "{" = true
    · rw [if_pos hb] at h
      simp only [Parse.pure_ok, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
      exact ⟨hR₃, hK₂.trans (Kept.past _ _ _), rfl, rfl⟩
    · rw [if_neg hb] at h; simp at h
  obtain ⟨z, r₂, hs₂⟩ := hR₁.cons
  rw [Parse.bind_eq (Parse.peek_eq hs₂)] at h
  by_cases hcol : z.isPunct ":" = true
  · have hzne : z.kind ≠ .eof := by simp [Token.isPunct] at hcol; rw [hcol]; simp
    rw [if_pos hcol, Parse.bind_eq (Parse.discard_eq (advance_past hR₁ hs₂ hzne)),
      Parse.bind_ok] at h
    obtain ⟨ty, s₃, hty, h⟩ := h
    obtain ⟨htwo, hR₃, hK₃⟩ := parseReturnType_gives (hR₁.past hs₂ (hR₁.more hs₂ hzne)) hT₁ hty
    rw [Parse.pure_bind] at h
    obtain ⟨hR', hK', rfl, rfl⟩ := tail _ _ hR₃ (hK₁.trans ((Kept.past _ _ _).trans hK₃)) h
    exact ⟨hR', hK', fun p hp => (hpw p hp).1, hpok', fun t ht => by simp at ht; subst ht; exact htwo.1,
      fun t ht => by simp at ht; subst ht; exact htwo.2⟩
  · rw [if_neg hcol, Parse.pure_bind] at h
    obtain ⟨hR', hK', rfl, rfl⟩ := tail _ _ hR₁ hK₁ h
    exact ⟨hR', hK', fun p hp => (hpw p hp).1, hpok', fun t ht => by simp at ht, fun t ht => by simp at ht⟩

/-- The head of a local arrow function, as `localArrowHeadTry` reads it: in
a function, a name that the parser allows and that lexes back, and what
`localArrowRest` gives. -/
theorem localArrowHeadTry_gives {T : Edition} {s s' : ParseState} {name : String} {ps : List Param}
    {rt : Option TypeExpr} {x : Token} {r : List Token} (hR : Ready s) (hT : s.target = T) (hs : s.rest = x :: r)
    (hx : x.kind ≠ .eof) (h : Parse.localArrowHeadTry s = .ok (some (name, ps, rt)) s') :
    Ready s' ∧ Kept s s' ∧ s.inFunction = true ∧ exprName name = true ∧ Word.ok T (identWord name) = true ∧
      (∀ p ∈ ps, p.wf = true) ∧ (∀ p ∈ ps, WordsOK T p.words) ∧
      (∀ t ∈ rt, t.returnWF = true) ∧ (∀ t, rt = some t → WordsOK T t.words) := by
  simp only [Parse.localArrowHeadTry] at h
  have hg : (get : ParseM ParseState) s = .ok s s := rfl
  rw [Parse.bind_eq hg] at h
  by_cases hf : s.inFunction = true
  rotate_left
  · rw [if_neg hf] at h; simp at h
  rw [if_pos hf, Parse.pure_bind, Parse.bind_eq (advance_past hR hs hx)] at h
  have hR₁ := hR.past hs (hR.more hs hx)
  by_cases hk : x.isKeyword "const" = true
  rotate_left
  · rw [if_neg hk] at h; simp at h
  rw [if_pos hk, Parse.pure_bind, Parse.bind_ok] at h
  obtain ⟨name', s₂, hn, h⟩ := h
  have hT₁ : (past s x r).target = T := hT
  have hnok := readName_words hR₁ hT₁ hn
  obtain ⟨tn, r₂, _, hnr, _, rfl, hR₂⟩ := readName_inv hR₁ hn
  obtain ⟨z, r₃, hs₃⟩ := hR₂.cons
  rw [Parse.bind_eq (Parse.peek_eq hs₃)] at h
  by_cases he : z.isPunct "=" = true
  rotate_left
  · rw [if_neg he] at h; simp at h
  rw [if_pos he, Parse.pure_bind, Parse.bind_ok] at h
  obtain ⟨_, s₄, hadv, h⟩ := h
  obtain ⟨hR₄, hK₄⟩ := discard_advance_ready hR₂ hadv
  obtain ⟨y, r₄, hs₄⟩ := hR₄.cons
  rw [Parse.bind_eq (Parse.peek_eq hs₄)] at h
  have hsa : Parse.startsArrow s₄ = .ok (Parse.arrowStart (s₄.rest.map (·.kind))) s₄ := by
    exact Parse.startsArrow_eq s₄
  rw [Parse.bind_eq hsa] at h
  by_cases hst : (y.isPunct "(" && Parse.arrowStart (s₄.rest.map (·.kind))) = true
  rotate_left
  · rw [if_neg hst] at h; simp at h
  rw [if_pos hst, Parse.pure_bind, Parse.bind_ok] at h
  obtain ⟨res, s₅, hrest, h⟩ := h
  cases res with
  | none => simp at h
  | some pr =>
  obtain ⟨ps', rt'⟩ := pr
  simp only [Parse.pure_ok, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := h
  simp only [Bool.and_eq_true] at hst
  have hK₄' : Kept s s₄ := (Kept.past _ _ _).trans ((Kept.past _ _ _).trans hK₄)
  obtain ⟨hR₅, hK₅, hpw, hpok, hrw, hrok⟩ :=
    localArrowRest_gives hR₄ (hK₄'.target_eq.trans hT) hs₄ hst.1 hrest
  exact ⟨hR₅, hK₄'.trans hK₅, hf, by simpa [exprName] using hnr, hnok, hpw, hpok, hrw, hrok⟩

/-- A `const` or `let` statement that does not destructure: a declaration of
a variable, or a local function written as an arrow function. -/
theorem parseDeclStatement_gives {T : Edition} {f : Nat} (hCB : GivesBlock T blk)
    (hBlk : GivesS T (Parse.parseBlock f))
    {s s' : ParseState} {st : Stmt} {x : Token} {r : List Token} (hR : Ready s) (hT : s.target = T)
    (hs : s.rest = x :: r) (hk : x.kind = .keyword "const" ∨ x.kind = .ident "let")
    (h : Parse.parseDeclStatement blk (Parse.parseBlock f) x.span.start s = .ok st s') :
    Ready s' ∧ Kept s s' ∧ st.wf T s.inFunction (s.loopDepth != 0) = true ∧
      (st.openIf = true → ∀ u ∈ s'.rest.head?, u.kind ≠ .keyword "else") ∧ StmtOK T st := by
  have hxne : x.kind ≠ .eof := by rcases hk with hk | hk <;> rw [hk] <;> simp
  simp only [Parse.parseDeclStatement] at h
  rw [Parse.bind_ok] at h; obtain ⟨res, s₁, hh, h⟩ := h
  simp only [Parse.localArrowHead] at hh
  cases res with
  | none =>
    have hs₁ : s₁ = s := by split at hh <;> simp_all
    subst hs₁
    rw [Parse.bind_ok] at h; obtain ⟨d, s₂, hd, h⟩ := h
    have hcanonical : d.isLocalArrow s₁.inFunction = false := by
      cases hlocal : d.isLocalArrow s₁.inFunction with
      | false => rfl
      | true =>
        have hv := hd
        simp only [Parse.parseVarDecl] at hv
        rw [Parse.bind_eq (show (get : ParseM ParseState) s₁ = .ok s₁ s₁ from rfl),
          Parse.bind_ok] at hv
        obtain ⟨d₁, sd, hdecl, hv⟩ := hv
        rw [Parse.bind_ok] at hv
        obtain ⟨_, _, _, hv⟩ := hv
        simp only [Parse.pure_ok] at hv
        obtain ⟨rfl, _⟩ := hv
        obtain ⟨result, st, htry⟩ := localArrowHeadTry_of_declaration
          (fun f => (exprs_give T hCB f).2.2.1) hR hT hs hxne hdecl hlocal
        rw [htry] at hh
        cases hh
    obtain ⟨hR₂, hK₂, hdw, hdok⟩ := parseVarDecl_inv hCB hR hT hs hxne hd
    rw [Parse.bind_eq (Parse.spanFrom_eq _ _)] at h
    simp only [Parse.pure_ok] at h; obtain ⟨rfl, rfl⟩ := h
    exact ⟨hR₂, hK₂, by simpa [Stmt.wf, hcanonical] using hdw, by simp [Stmt.openIf], StmtOK.varDecl hdok⟩
  | some hd =>
    obtain ⟨name, ps, rt⟩ := hd
    have htry : Parse.localArrowHeadTry s = .ok (some (name, ps, rt)) s₁ := by
      split at hh <;> simp_all
    obtain ⟨hR₁, hK₁, hfn, hname, hnok, hpw, hpok, hrw, hrok⟩ := localArrowHeadTry_gives hR hT hs hxne htry
    rw [Parse.bind_ok] at h; obtain ⟨body, s₂, hb, h⟩ := h
    obtain ⟨s₂', hb', rfl⟩ := inFunctionBody_inv hb
    have hR₁' : Ready { s₁ with inFunction := true, loopDepth := 0 } := ⟨hR₁.1, hR₁.2.1, hR₁.2.2.1, hR₁.2.2.2⟩
    obtain ⟨hR₂, hK₂, hbw, _, _, hbok⟩ := hBlk _ _ _ hR₁' (by simp [hK₁.target_eq, hT]) hb'
    have hR₂' : Ready { s₂' with inFunction := s₁.inFunction, loopDepth := s₁.loopDepth } :=
      ⟨hR₂.1, hR₂.2.1, hR₂.2.2.1, hR₂.2.2.2⟩
    rw [Parse.bind_ok] at h; obtain ⟨_, s₃, he, h⟩ := h
    obtain ⟨hR₃, hK₃⟩ := endStatement_inv hR₂' he
    rw [Parse.bind_eq (Parse.spanFrom_eq _ _)] at h
    simp only [Parse.pure_ok] at h; obtain ⟨rfl, rfl⟩ := h
    have hK₂' : Kept s₁ { s₂' with inFunction := s₁.inFunction, loopDepth := s₁.loopDepth } :=
      ⟨by simp [hK₂.eof_eq], by simp, by simp, by simp [hK₂.target_eq], hK₂.probes_mono⟩
    refine ⟨hR₃, hK₁.trans (hK₂'.trans hK₃), ?_, by simp [Stmt.openIf],
      StmtOK.funDecl hnok WordsOK.nil hpok hrok hbok⟩
    have hrt : rt.elim true TypeExpr.returnWF = true := by
      cases rt with
      | none => rfl
      | some t => exact hrw t rfl
    cases rt <;> simp only [Stmt.wf, Bool.and_eq_true, List.all_eq_true] <;>
      exact ⟨⟨⟨⟨⟨⟨hfn, hname⟩, by simp⟩, hpw⟩, by first | exact hrt | trivial⟩,
        parseBlock_block hb'⟩, by simpa using hbw⟩

/-- The try reader preserves the state invariants and prints both blocks
with a catch binding that the lexer can read again. -/
theorem parseTry_gives {T : Edition} {f : Nat}
    (hBlk : GivesS T (Parse.parseBlock f)) :
    GivesFor T (Parse.parseTry (Parse.parseBlock f)) := by
  intro s st s' x r hR hT hs hx hp
  simp only [Parse.parseTry] at hp
  rw [Parse.bind_eq (advance_past hR hs hx), Parse.bind_ok] at hp
  obtain ⟨b, s₁, hb, hp⟩ := hp
  obtain ⟨hR₁, hK₁, hbw, _, _, hbok⟩ :=
    hBlk _ _ _ (hR.past hs (hR.more hs hx)) hT hb
  have hK₀ : Kept s s₁ := (Kept.past _ _ _).trans hK₁
  rw [Parse.bind_ok] at hp
  obtain ⟨caught, s₂, hc, hp⟩ := hp
  by_cases hcatch : caught.isKeyword "catch" = true
  · rw [if_pos hcatch, Parse.pure_bind] at hp
    obtain ⟨ct, cr, hs₁⟩ := hR₁.cons
    obtain ⟨hce, hnext⟩ := advance_inv hR₁ hs₁ hc
    subst caught
    have hct : ct.kind = .keyword "catch" := by simpa [Token.isKeyword] using hcatch
    obtain ⟨rfl, hR₂⟩ := hnext (by rw [hct]; simp)
    rw [Parse.bind_ok] at hp
    obtain ⟨lp, s₃, hlp, hp⟩ := hp
    obtain ⟨_, lr, _, rfl, hR₃⟩ := expectPunct_inv hR₂ hlp
    rw [Parse.bind_ok] at hp
    obtain ⟨name, s₄, hname, hp⟩ := hp
    obtain ⟨nm, nr, _, hn, _, rfl, hR₄⟩ := readName_inv hR₃ hname
    have hnw := readName_words hR₃ (hK₀.target_eq.trans hT) hname
    rw [Parse.bind_ok] at hp
    obtain ⟨rp, s₅, hrp, hp⟩ := hp
    obtain ⟨_, rr, _, rfl, hR₅⟩ := expectPunct_inv hR₄ hrp
    have hK₅ : Kept s (past (past (past (past s₁ ct cr) lp lr) nm nr) rp rr) :=
      hK₀.trans ((Kept.past _ _ _).trans ((Kept.past _ _ _).trans
        ((Kept.past _ _ _).trans (Kept.past _ _ _))))
    rw [Parse.bind_ok] at hp
    obtain ⟨handler, s₆, hh, hp⟩ := hp
    obtain ⟨hR₆, hK₆, hhw, _, _, hhok⟩ :=
      hBlk _ _ _ hR₅ (hK₅.target_eq.trans hT) hh
    rw [Parse.bind_eq (Parse.spanFrom_eq _ _)] at hp
    simp only [Parse.pure_ok] at hp
    obtain ⟨rfl, rfl⟩ := hp
    refine ⟨hR₆, hK₅.trans hK₆, ?_, by simp [Stmt.openIf], rfl, ?_⟩
    · simp only [Stmt.wf, Bool.and_eq_true]
      exact ⟨⟨⟨⟨parseBlock_block hb, by simpa [hK₁.inFunction_eq, hK₁.loopDepth_eq] using hbw⟩,
        by simpa [exprName] using hn⟩, parseBlock_block hh⟩,
        by rw [← hK₅.inFunction_eq, ← hK₅.loopDepth_eq]; exact hhw⟩
    · intro d l hl
      simp only [Stmt.lines, List.mem_cons, List.mem_append] at hl
      rcases hl with (rfl | hl) | (rfl | hl)
      · words_ok
      · exact hbok d l hl
      · words_ok
      · exact hhok d l hl
  · rw [if_neg hcatch] at hp
    exact False.elim (Parse.unexpected_ne_ok _ _ _ _ _ hp)

theorem parseStatement_gives {T : Edition} {f : Nat}
    (hCB : GivesBlock T (Parse.inFunctionBody (Parse.parseBlock f)))
    (hPrevCB : ∀ g, f = g + 1 → GivesBlock T (Parse.inFunctionBody (Parse.parseBlock g)))
    (hBlk : GivesS T (Parse.parseBlock f))
    (hBr : GivesB T (Parse.parseBranch f)) (hFor : GivesFor T (Parse.parseForOf f))
    (hCnt : GivesFor T (Parse.parseFor f)) (hCl : GivesC T (Parse.parseClause f))
    (hFn : GivesFn T (Parse.parseLocalFunction (Parse.parseBlock f))) :
    GivesS T (Parse.parseStatement (f + 1)) := by
  intro s st s' hR hT h
  obtain ⟨x, r, hs⟩ := hR.cons
  have hne : ∀ {k}, x.kind = k → k ≠ .eof → x.kind ≠ .eof := fun hk hk' => by rw [hk]; exact hk'
  simp only [Parse.parseStatement] at h
  rw [Parse.bind_eq (Parse.peek_eq hs)] at h
  -- A destructuring or a variable declaration, as the `const` and `let` arm
  -- of the `match` gives it.
  have hdecl : (x.kind = .keyword "const" ∨ x.kind = .ident "let") →
      (Parse.peekAt 1 >>= fun t => if t.isPunct "[" = true then Parse.parseDestructure (Parse.inFunctionBody (Parse.parseBlock f)) x.span.start else
        Parse.peekAt 1 >>= fun t => if t.isPunct "{" = true then Parse.parseObjectDestructure (Parse.inFunctionBody (Parse.parseBlock f)) x.span.start else
          Parse.parseDeclStatement (Parse.inFunctionBody (Parse.parseBlock f)) (Parse.parseBlock f) x.span.start) s = .ok st s' →
      Ready s' ∧ Kept s s' ∧ st.wf T s.inFunction (s.loopDepth != 0) = true ∧
        (st.openIf = true → ∀ u ∈ s'.rest.head?, u.kind ≠ .keyword "else") ∧
        (st.isDecl = true → ∀ x ∈ s.rest.head?,
          x.kind = .keyword "const" ∨ x.kind = .ident "let" ∨ x.kind = .keyword "function") ∧
        StmtOK T st := by
    intro hk h
    have hxne : x.kind ≠ .eof := by rcases hk with hk | hk <;> rw [hk] <;> simp
    have hfirst : ∀ y ∈ s.rest.head?,
        y.kind = .keyword "const" ∨ y.kind = .ident "let" ∨ y.kind = .keyword "function" := fun y hy => by
      simp [hs] at hy; subst hy; rcases hk with hk | hk <;> simp [hk]
    rw [Parse.bind_eq (Parse.peekAt_rest _ _)] at h
    by_cases hb : (s.rest[1]?.getD s.eof).isPunct "[" = true
    · rw [if_pos hb] at h
      obtain ⟨hR₁, hK₁, hw, ho, hok⟩ := parseDestructure_gives hCB hR hT hs hxne h
      exact ⟨hR₁, hK₁, hw, by simp [ho], fun _ => hfirst, hok⟩
    rw [if_neg hb] at h
    rw [Parse.bind_eq (Parse.peekAt_rest _ _)] at h
    by_cases ho : (s.rest[1]?.getD s.eof).isPunct "{" = true
    · rw [if_pos ho] at h
      obtain ⟨hR₁, hK₁, hw, ho, hok⟩ := parseObjectDestructure_gives hCB hR hT hs hxne h
      exact ⟨hR₁, hK₁, hw, by simp [ho], fun _ => hfirst, hok⟩
    rw [if_neg ho] at h
    obtain ⟨hR₁, hK₁, hw, ho, hok⟩ := parseDeclStatement_gives hCB hBlk hR hT hs hk h
    exact ⟨hR₁, hK₁, hw, ho, fun _ => hfirst, hok⟩
  generalize hk : x.kind = k at h
  cases k with
  | punct p =>
    by_cases h1 : p = "{"
    · subst h1; simp only at h; exact hBlk _ _ _ hR hT h
    by_cases h2 : p = ";"
    · subst h2; simp only at h
      rw [Parse.bind_eq (Parse.discard_eq (advance_past hR hs (hne hk (by simp))))] at h
      simp only [Parse.pure_ok] at h; obtain ⟨rfl, rfl⟩ := h
      exact ⟨hR.past hs (hR.more hs (hne hk (by simp))), Kept.past _ _ _, by simp [Stmt.wf], by simp [Stmt.openIf],
        by simp [Stmt.isDecl], StmtOK.empty⟩
    simp [h1, h2] at h
    exact exprStmt_gives hPrevCB hR hT hs (by rw [hk]; simp [startsExprStmt, h1]) h
  | ident n =>
    by_cases h1 : n = "let"
    · subst h1; simp only at h; exact hdecl (.inr hk) h
    simp [h1] at h
    exact exprStmt_gives hPrevCB hR hT hs (by rw [hk]; simp [startsExprStmt, h1]) h
  | keyword w =>
    by_cases hc : w = "const"
    · subst hc; simp only at h; exact hdecl (.inl hk) h
    by_cases hif : w = "if"
    · subst hif; simp only at h
      have hx := hne hk (by simp)
      have hR₁ := hR.past hs (hR.more hs hx)
      rw [Parse.bind_eq (Parse.discard_eq (advance_past hR hs hx))] at h
      obtain ⟨test, s₁, hR₂, hK₂, htw, htok, h⟩ := parenTest_inv hCB hR₁ hT h
      rw [Parse.bind_ok] at h; obtain ⟨tb, s₃, htb, h⟩ := h
      have hT₂ : s₁.target = T := by rw [hK₂.target_eq]; exact hT
      obtain ⟨hR₃, hK₃, htbw, htbo, htbd, htbok⟩ := hBr _ _ _ hR₂ hT₂ htb
      obtain ⟨y, r₃, hs₃⟩ := hR₃.cons
      rw [Parse.bind_eq (Parse.peek_eq hs₃)] at h
      have hfn : s₁.inFunction = s.inFunction := hK₂.inFunction_eq
      have hld : s₁.loopDepth = s.loopDepth := hK₂.loopDepth_eq
      by_cases he : y.isKeyword "else" = true
      · rw [if_pos he] at h
        have hyk : y.kind = .keyword "else" := by simpa [Token.isKeyword] using he
        have hy : y.kind ≠ .eof := by rw [hyk]; simp
        rw [Parse.bind_eq (Parse.discard_eq (advance_past hR₃ hs₃ hy)), Parse.bind_ok] at h
        obtain ⟨eb, s₄, heb, h⟩ := h
        have hT₃ : (past s₃ y r₃).target = T := by
          rw [show (past s₃ y r₃).target = s₃.target from rfl, hK₃.target_eq, hT₂]
        obtain ⟨hR₄, hK₄, hebw, hebo, hebd, hebok⟩ := hBr _ _ _ (hR₃.past hs₃ (hR₃.more hs₃ hy)) hT₃ heb
        rw [Parse.pure_bind, Parse.bind_eq (Parse.spanFrom_eq _ _)] at h
        simp only [Parse.pure_ok] at h; obtain ⟨rfl, rfl⟩ := h
        have hK : Kept s s₃ := (Kept.past _ _ _).trans (hK₂.trans hK₃)
        refine ⟨hR₄, hK.trans ((Kept.past _ _ _).trans hK₄), ?_, by simpa [Stmt.openIf] using hebo,
          by simp [Stmt.isDecl], StmtOK.ifElse htok htbok hebok⟩
        have hto : tb.openIf = false := by
          cases hto : tb.openIf
          · rfl
          · exact absurd hyk (htbo hto y (by simp [hs₃]))
        simp only [Stmt.wf, Bool.and_eq_true, Bool.not_eq_true']
        refine ⟨⟨⟨⟨⟨htw, htbd⟩, by rw [← hfn, ← hld]; exact htbw⟩, hto⟩, hebd⟩, ?_⟩
        rw [← hK.inFunction_eq, ← hK.loopDepth_eq]
        simpa [show (past s₃ y r₃).inFunction = s₃.inFunction from rfl,
          show (past s₃ y r₃).loopDepth = s₃.loopDepth from rfl] using hebw
      · rw [if_neg he, Parse.pure_bind, Parse.bind_eq (Parse.spanFrom_eq _ _)] at h
        simp only [Parse.pure_ok] at h; obtain ⟨rfl, rfl⟩ := h
        refine ⟨hR₃, (Kept.past _ _ _).trans (hK₂.trans hK₃), ?_, fun _ u hu => ?_, by simp [Stmt.isDecl],
          StmtOK.ifThen htok htbok⟩
        · simp only [Stmt.wf, Bool.and_eq_true, Bool.not_eq_true']
          exact ⟨⟨htw, htbd⟩, by rw [← hfn, ← hld]; exact htbw⟩
        · simp [hs₃] at hu; subst hu; simpa [Token.isKeyword] using he
    by_cases hfor : w = "for"
    · subst hfor; simp only at h
      rw [Parse.bind_eq (Parse.countedFor_eq s)] at h
      split at h
      · obtain ⟨hR', hK', hw, ho, hd, hok⟩ := hCnt _ _ _ x r hR hT hs (hne hk (by simp)) h
        exact ⟨hR', hK', hw, ho, by simp [hd], hok⟩
      · obtain ⟨hR', hK', hw, ho, hd, hok⟩ := hFor _ _ _ x r hR hT hs (hne hk (by simp)) h
        exact ⟨hR', hK', hw, ho, by simp [hd], hok⟩
    by_cases hwhile : w = "while"
    · subst hwhile; simp only at h
      have hx := hne hk (by simp)
      rw [Parse.bind_eq (Parse.discard_eq (advance_past hR hs hx))] at h
      obtain ⟨test, s₁, hR₂, hK₂, htw, htok, h⟩ := parenTest_inv hCB (hR.past hs (hR.more hs hx)) hT h
      rw [Parse.bind_ok] at h; obtain ⟨body, s₃, hb, h⟩ := h
      obtain ⟨hR₃, hK₃, hbw, hbo, hbd, hbok⟩ := withLoop_inv hBr hR₂ (by rw [hK₂.target_eq]; exact hT) hb
      rw [Parse.bind_eq (Parse.spanFrom_eq _ _)] at h
      simp only [Parse.pure_ok] at h; obtain ⟨rfl, rfl⟩ := h
      have hK : Kept s s₁ := (Kept.past _ _ _).trans hK₂
      refine ⟨hR₃, hK.trans hK₃, ?_, by simpa [Stmt.openIf] using hbo, by simp [Stmt.isDecl],
        StmtOK.while htok hbok⟩
      simp only [Stmt.wf, Bool.and_eq_true, Bool.not_eq_true']
      exact ⟨⟨htw, hbd⟩, by rw [← hK.inFunction_eq]; exact hbw⟩
    by_cases hret : w = "return"
    · subst hret; simp only at h
      have hx := hne hk (by simp)
      have hR₁ := hR.past hs (hR.more hs hx)
      rw [Parse.bind_eq (Parse.discard_eq (advance_past hR hs hx)), get_bind] at h
      obtain ⟨hfn, h⟩ := pass_inv h
      obtain ⟨y, r₁, hs₁⟩ := hR₁.cons
      rw [Parse.bind_eq (Parse.peek_eq hs₁)] at h
      by_cases hv : (!(y.isPunct ";" || y.isPunct "}" || y.isEof || y.newlineBefore)) = true
      · rw [if_pos hv, Parse.bind_eq (Parse.budget_eq _), Parse.bind_ok] at h
        obtain ⟨e, s₂, he, h⟩ := h
        have ge := (exprs_give T hCB _).1 _ _ _ hR₁ hT he
        have ges := (exprs_stop T hCB _).1 _ _ _ hR₁ hT he
        rw [Parse.pure_bind, Parse.bind_ok] at h; obtain ⟨_, s₃, hend, h⟩ := h
        obtain ⟨hR₃, hK₃⟩ := endStatement_inv ge.ready hend
        rw [Parse.bind_eq (Parse.spanFrom_eq _ _)] at h
        simp only [Parse.pure_ok] at h; obtain ⟨rfl, rfl⟩ := h
        refine ⟨hR₃, (Kept.past _ _ _).trans (ge.kept.trans hK₃), ?_, by simp [Stmt.openIf], by simp [Stmt.isDecl],
          StmtOK.retSome ge.ok⟩
        simp only [Stmt.wf, Bool.and_eq_true]
        exact ⟨⟨hfn, ge.wf⟩, ge.afterAt _ (followsAt_next (.inl rfl) ge.ready ges (endStatement_next hend))⟩
      · rw [if_neg hv, Parse.pure_bind, Parse.bind_ok] at h; obtain ⟨_, s₃, hend, h⟩ := h
        obtain ⟨hR₃, hK₃⟩ := endStatement_inv hR₁ hend
        rw [Parse.bind_eq (Parse.spanFrom_eq _ _)] at h
        simp only [Parse.pure_ok] at h; obtain ⟨rfl, rfl⟩ := h
        exact ⟨hR₃, (Kept.past _ _ _).trans hK₃, by simpa [Stmt.wf] using hfn, by simp [Stmt.openIf],
          by simp [Stmt.isDecl], StmtOK.retNone⟩
    by_cases hb : w = "break"
    · subst hb; simp only at h
      have hx := hne hk (by simp)
      have hR₁ := hR.past hs (hR.more hs hx)
      rw [Parse.bind_eq (Parse.discard_eq (advance_past hR hs hx)), get_bind] at h
      obtain ⟨hloop, h⟩ := fail_inv h
      obtain ⟨y, r₁, hs₁⟩ := hR₁.cons
      rw [Parse.bind_eq (Parse.peek_eq hs₁)] at h
      obtain ⟨_, h⟩ := fail_inv h
      rw [Parse.bind_ok] at h; obtain ⟨_, s₂, hend, h⟩ := h
      obtain ⟨hR₂, hK₂⟩ := endStatement_inv hR₁ hend
      rw [Parse.bind_eq (Parse.spanFrom_eq _ _)] at h
      simp only [Parse.pure_ok] at h; obtain ⟨rfl, rfl⟩ := h
      have hl : (s.loopDepth != 0) = true := by simpa using hloop
      refine ⟨hR₂, (Kept.past _ _ _).trans hK₂, ?_, ?_, ?_, ?_⟩ <;> split <;>
        first | exact StmtOK.brk | exact StmtOK.cont | simp [Stmt.wf, Stmt.openIf, Stmt.isDecl, hl]
    by_cases hcn : w = "continue"
    · subst hcn; simp only at h
      have hx := hne hk (by simp)
      have hR₁ := hR.past hs (hR.more hs hx)
      rw [Parse.bind_eq (Parse.discard_eq (advance_past hR hs hx)), get_bind] at h
      obtain ⟨hloop, h⟩ := fail_inv h
      obtain ⟨y, r₁, hs₁⟩ := hR₁.cons
      rw [Parse.bind_eq (Parse.peek_eq hs₁)] at h
      obtain ⟨_, h⟩ := fail_inv h
      rw [Parse.bind_ok] at h; obtain ⟨_, s₂, hend, h⟩ := h
      obtain ⟨hR₂, hK₂⟩ := endStatement_inv hR₁ hend
      rw [Parse.bind_eq (Parse.spanFrom_eq _ _)] at h
      simp only [Parse.pure_ok] at h; obtain ⟨rfl, rfl⟩ := h
      have hl : (s.loopDepth != 0) = true := by simpa using hloop
      refine ⟨hR₂, (Kept.past _ _ _).trans hK₂, ?_, ?_, ?_, ?_⟩ <;> split <;>
        first | exact StmtOK.brk | exact StmtOK.cont | simp [Stmt.wf, Stmt.openIf, Stmt.isDecl, hl]
    by_cases hsw : w = "switch"
    · subst hsw; simp only at h
      have hx := hne hk (by simp)
      rw [Parse.bind_eq (Parse.discard_eq (advance_past hR hs hx))] at h
      obtain ⟨disc, s₁, hR₂, hK₂, hdw, hdok, h⟩ := parenTest_inv hCB (hR.past hs (hR.more hs hx)) hT h
      rw [Parse.bind_ok] at h; obtain ⟨lb, s₃, hlb, h⟩ := h
      obtain ⟨_, r₃, _, rfl, hR₃⟩ := expectPunct_inv hR₂ hlb
      rw [Parse.bind_eq (Parse.budget_eq _), Parse.bind_ok] at h; obtain ⟨items, s₄, hit, h⟩ := h
      have hK : Kept s (past s₁ lb r₃) := (Kept.past _ _ _).trans (hK₂.trans (Kept.past _ _ _))
      have hT₃ : (past s₁ lb r₃).target = T := hK.target_eq.trans hT
      obtain ⟨hR₄, hK₄, hall⟩ := (iterate_inv
        (I := fun a st => Ready st ∧ Kept (past s₁ lb r₃) st ∧ ∀ c ∈ a.toList, Expr.caseWF T c.1 = true ∧
          (∀ x ∈ c.2, x.isBreak = true ∨ x.wf T (past s₁ lb r₃).inFunction ((past s₁ lb r₃).loopDepth != 0) = true) ∧
            ClauseOK T c)
        (fun _ _ _ _ _ hI hst => clauseBlockStep_inv (s₀ := past s₁ lb r₃) hCl hT₃ hI hst)
        _ #[] _ items s₄ ⟨hR₃, Kept.refl _, by simp⟩ hit).1
      rw [Parse.bind_ok] at h; obtain ⟨rb, s₅, hrb, h⟩ := h
      obtain ⟨_, r₅, _, rfl, hR₅⟩ := expectPunct_inv hR₄ hrb
      obtain ⟨hnd, h⟩ := fail_inv h
      rw [Parse.bind_eq (Parse.spanFrom_eq _ _)] at h
      simp only [Parse.pure_ok] at h; obtain ⟨rfl, rfl⟩ := h
      refine ⟨hR₅, hK.trans (hK₄.trans (Kept.past _ _ _)), ?_, by simp [Stmt.openIf], by simp [Stmt.isDecl],
        StmtOK.switch hdok (fun c hc => (hall c hc).2.2)⟩
      simp only [Stmt.wf, Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨⟨hdw, by omega⟩, Stmt.clausesWF_iff.mpr fun c hc => ⟨(hall c hc).1, Stmt.allClauseWF_iff.mpr
        fun x hx => by rw [← hK.inFunction_eq, ← hK.loopDepth_eq]; exact (hall c hc).2.1 x hx⟩⟩
    by_cases hfun : w = "function"
    · subst hfun; simp only at h
      exact hFn _ _ _ hR hT (fun y hy => by simp [hs] at hy; subst hy; exact hk) h
    by_cases htry : w = "try"
    · subst htry; simp only at h
      obtain ⟨hR', hK, hw, ho, hd, hok⟩ := parseTry_gives hBlk _ _ _ _ _ hR hT hs (hne hk (by simp)) h
      exact ⟨hR', hK, hw, ho, by simp [hd], hok⟩
    by_cases hth : w = "throw"
    · subst hth; simp only at h
      have hx := hne hk (by simp)
      have hR₁ := hR.past hs (hR.more hs hx)
      rw [Parse.bind_eq (Parse.discard_eq (advance_past hR hs hx))] at h
      obtain ⟨y, r₁, hs₁⟩ := hR₁.cons
      rw [Parse.bind_eq (Parse.peek_eq hs₁)] at h
      obtain ⟨_, h⟩ := fail_inv h
      rw [Parse.bind_eq (Parse.budget_eq _), Parse.bind_ok] at h
      obtain ⟨e, s₂, he, h⟩ := h
      have ge := (exprs_give T hCB _).1 _ _ _ hR₁ hT he
      have ges := (exprs_stop T hCB _).1 _ _ _ hR₁ hT he
      rw [Parse.bind_ok] at h; obtain ⟨_, s₃, hend, h⟩ := h
      obtain ⟨hR₃, hK₃⟩ := endStatement_inv ge.ready hend
      rw [Parse.bind_eq (Parse.spanFrom_eq _ _)] at h
      simp only [Parse.pure_ok] at h; obtain ⟨rfl, rfl⟩ := h
      refine ⟨hR₃, (Kept.past _ _ _).trans (ge.kept.trans hK₃), ?_, by simp [Stmt.openIf], by simp [Stmt.isDecl],
        StmtOK.throw ge.ok⟩
      simp only [Stmt.wf, Bool.and_eq_true]
      exact ⟨ge.wf, ge.afterAt _ (followsAt_next (.inl rfl) ge.ready ges (endStatement_next hend))⟩
    by_cases he : w = "true" ∨ w = "false" ∨ w = "null" ∨ w = "typeof" ∨ w = "void" ∨ w = "new" ∨ w = "this"
    · rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only at h <;>
        exact exprStmt_gives hPrevCB hR hT hs (by rw [hk]; simp [startsExprStmt]) h
    simp only [not_or] at he
    obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := he
    simp at h
  | regexp v target | number v | bigint v | string v | eof =>
    simp only at h
    exact exprStmt_gives hPrevCB hR hT hs (by rw [hk]; simp [startsExprStmt]) h

/-! ### Declarations -/

/-- Every line that `d` prints has words that lex back. -/
def DeclOK (T : Edition) (d : Decl) : Prop := ∀ l ∈ d.lines, WordsOK T l.2

section
variable {T : Edition} {sp : Span}

theorem DeclOK.import {names : List ImportName} {source : String} (h : ∀ n ∈ names, WordsOK T n.words) :
    DeclOK T (.import sp names source) := by
  have := wordsOK_enclose (T := T) (o := "{") (c := "}") (items := names.map ImportName.words) (by decide)
    (by decide) (by intro x hx; obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hx; exact h n hn)
  intro l hl; simp only [Decl.lines, List.mem_singleton] at hl; subst hl
  words_ok

theorem DeclOK.exports {names : List ImportName} {source : Option String} (h : ∀ n ∈ names, WordsOK T n.words) :
    DeclOK T (.exports sp names source) := by
  have := wordsOK_enclose (T := T) (o := "{") (c := "}") (items := names.map ImportName.words) (by decide)
    (by decide) (by intro x hx; obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hx; exact h n hn)
  intro l hl; simp only [Decl.lines, List.mem_singleton] at hl; subst hl
  cases source <;> simp only [fromWords] <;> words_ok

theorem DeclOK.function {exported : Bool} {name : String} {tps : List String} {params : List Param}
    {rt : Option TypeExpr} {body : Stmt} (hn : Word.ok T (identWord name) = true)
    (htp : WordsOK T (typeParamWords tps)) (hp : ∀ p ∈ params, WordsOK T p.words)
    (hr : ∀ t, rt = some t → WordsOK T t.words) (hb : StmtOK T body) :
    DeclOK T (.function sp exported name tps params rt body) := by
  have h0 := htp
  have h1 := exportWords_ok T exported
  have h2 := wordsOK_enclose (T := T) (o := "(") (c := ")") (items := params.map Param.words) (by decide)
    (by decide) (by intro x hx; obtain ⟨p, hp', rfl⟩ := List.mem_map.mp hx; exact hp p hp')
  have h3 := typeAnnotation_ok hr
  intro l hl
  simp only [Decl.lines, List.mem_cons] at hl
  rcases hl with rfl | hl
  · words_ok
  · exact hb 0 l hl

theorem DeclOK.interface {exported : Bool} {name : String} {tps : List String} {fields : List Field}
    (hn : Word.ok T (identWord name) = true) (htp : WordsOK T (typeParamWords tps))
    (hf : ∀ f ∈ fields, WordsOK T f.words) :
    DeclOK T (.interface sp exported name tps fields) := by
  have h0 := htp
  have h1 := exportWords_ok T exported
  intro l hl
  simp only [Decl.lines, List.mem_cons, List.mem_append, List.mem_map, List.not_mem_nil, or_false] at hl
  rcases hl with (rfl | ⟨f, hf', rfl⟩) | rfl
  · words_ok
  · exact hf f hf'
  · words_ok

theorem DeclOK.typeAlias {exported : Bool} {name : String} {tps : List String} {type : TypeExpr}
    (hn : Word.ok T (identWord name) = true) (htp : WordsOK T (typeParamWords tps)) (ht : WordsOK T type.words) :
    DeclOK T (.typeAlias sp exported name tps type) := by
  have h0 := htp
  have h1 := exportWords_ok T exported
  intro l hl; simp only [Decl.lines, List.mem_singleton] at hl; subst hl
  words_ok

theorem DeclOK.enum {exported : Bool} {name : String} {members : List EnumMember}
    (hn : Word.ok T (identWord name) = true) (hm : ∀ m ∈ members, WordsOK T m.words) :
    DeclOK T (.enum sp exported name members) := by
  have h1 := exportWords_ok T exported
  intro l hl
  simp only [Decl.lines, List.mem_cons, List.mem_append, List.mem_map, List.not_mem_nil, or_false] at hl
  rcases hl with (rfl | ⟨m, hm', rfl⟩) | rfl
  · words_ok
  · exact hm m hm'
  · words_ok

theorem DeclOK.errorClass {exported : Bool} {name : String} {ctor : Option ErrorCtor}
    (hn : Word.ok T (identWord name) = true)
    (hc : ∀ ps m n, ctor = some (ps, m, n) → (∀ p ∈ ps, WordsOK T p.words) ∧ WordsOK T m.words) :
    DeclOK T (.errorClass sp exported name ctor) := by
  have h1 := exportWords_ok T exported
  intro l hl
  simp only [Decl.lines, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hl
  rcases hl with (rfl | hl) | rfl
  · words_ok
  · cases ctor with
    | none => simp [ctorLines] at hl
    | some c =>
      obtain ⟨ps, m, n⟩ := c
      obtain ⟨hps, hm⟩ := hc ps m n rfl
      have hname : WordsOK T (errorNameWords n) := by
        cases n <;> simp only [errorNameWords] <;> words_ok
      have h2 := wordsOK_enclose (T := T) (o := "(") (c := ")") (items := ps.map CtorParam.words) (by decide)
        (by decide) (by intro x hx; obtain ⟨p, hp', rfl⟩ := List.mem_map.mp hx; exact hps p hp')
      simp only [ctorLines, List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl
      · words_ok
      · words_ok
      · words_ok
  · words_ok

theorem DeclOK.exportedVar {d : VarDecl} (hd : WordsOK T d.words) : DeclOK T (.exportedVar sp d) := by
  intro l hl; simp only [Decl.lines, List.mem_singleton] at hl; subst hl
  words_ok

theorem DeclOK.stmt {st : Stmt} (h : StmtOK T st) : DeclOK T (.stmt st) := fun l hl => h 0 l hl

end

/-- The steps of the loop over a list keep every item well formed. -/
theorem listStep_wf {α : Type} {T : Edition} {P : α → Prop} {close : String} {refuse : Token → ParseM Unit}
    {p : ParseM α} (hp : GivesW T P p) (hrefuse : ∀ t s s', refuse t s = .ok () s' → s' = s) {s₀ : ParseState}
    (hT : s₀.target = T) {items items' : Array α} {b : Bool} {st st' : ParseState}
    (hI : Ready st ∧ Kept s₀ st ∧ ∀ x ∈ items.toList, P x)
    (h : Parse.listStep close refuse p items st = .ok (items', b) st') :
    Ready st' ∧ Kept s₀ st' ∧ ∀ x ∈ items'.toList, P x := by
  obtain ⟨hR, hK, hwf⟩ := hI
  obtain ⟨x, r, hs⟩ := hR.cons
  simp only [Parse.listStep] at h
  rw [Parse.bind_eq (Parse.peek_eq hs)] at h
  by_cases hc : x.isPunct close = true
  · rw [if_pos hc] at h
    simp only [Parse.pure_ok, Prod.mk.injEq] at h; obtain ⟨⟨rfl, _⟩, rfl⟩ := h
    exact ⟨hR, hK, hwf⟩
  rw [if_neg hc, Parse.pure_bind, Parse.bind_ok] at h
  obtain ⟨_, s₁, hr1, h⟩ := h
  obtain rfl := hrefuse _ _ _ hr1
  rw [Parse.bind_eq (show (get : ParseM ParseState) s₁ = .ok s₁ s₁ from rfl)] at h
  rw [Parse.bind_ok] at h; obtain ⟨y, s₂, hy, h⟩ := h
  rw [Parse.diagnoseArrowDefault_ok] at h
  obtain ⟨hR₂, hK₂, hyw⟩ := hp _ _ _ hR (hK.target_eq.trans hT) hy
  have hwf' : ∀ x ∈ (items.push y).toList, P x := by
    intro x' hx'
    simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hx'
    rcases hx' with hx' | rfl
    · exact hwf x' hx'
    · exact hyw
  obtain ⟨z, r₂, hs₂⟩ := hR₂.cons
  rw [Parse.bind_eq (Parse.peek_eq hs₂)] at h
  by_cases hz : z.isPunct "," = true
  · have hne : z.kind ≠ .eof := by simp [Token.isPunct] at hz; rw [hz]; simp
    rw [if_pos hz, Parse.bind_eq (Parse.discard_eq (advance_past hR₂ hs₂ hne))] at h
    simp only [Parse.pure_ok, Prod.mk.injEq] at h; obtain ⟨⟨rfl, _⟩, rfl⟩ := h
    exact ⟨hR₂.past hs₂ (hR₂.more hs₂ hne), hK.trans (hK₂.trans (Kept.past _ _ _)), hwf'⟩
  · rw [if_neg hz] at h
    by_cases hz2 : (!z.isPunct close) = true
    · rw [if_pos hz2] at h; exact absurd h (unexpected_bind_ne_ok _ _ _ _ _ _)
    · rw [if_neg hz2, Parse.pure_bind] at h
      simp only [Parse.pure_ok, Prod.mk.injEq] at h; obtain ⟨⟨rfl, _⟩, rfl⟩ := h
      exact ⟨hR₂, hK.trans hK₂, hwf'⟩

theorem refuseImport_refuses {α : Type} (t : Token) : Refuses (Parse.refuseImport (A := α) t) :=
  fun _ => ⟨_, _, rfl⟩

theorem refuseEnumMember_refuses {α : Type} (t : Token) : Refuses (Parse.refuseEnumMember (A := α) t) :=
  fun _ => ⟨_, _, rfl⟩

theorem refuseClass_refuses {α : Type} (t : Token) : Refuses (Parse.refuseClass (A := α) t) :=
  fun _ => ⟨_, _, rfl⟩

theorem parseField_wf {T : Edition} :
    GivesW T (fun f : Field => f.type.wf = true ∧ WordsOK T f.words) Parse.parseField := by
  intro s fld s' hR hT h
  obtain ⟨x, r, hs⟩ := hR.cons
  simp only [Parse.parseField, Parse.parseFieldWith] at h
  rw [Parse.bind_eq (Parse.peek_eq hs), Parse.bind_eq (Parse.peekAt_rest s 1)] at h
  obtain ⟨s₁, hR₁, hK₁, h⟩ := seq_advance hR h
  rw [Parse.bind_ok] at h; obtain ⟨name, s₂, hn, h⟩ := h
  obtain ⟨nm, r₂, hnk, hs₂, rfl, hR₂⟩ := readPropertyName_inv hR₁ hn
  have hT₁ : s₁.target = T := hK₁.target_eq.trans hT
  have hnmok : Word.ok T (propertyName name) = true := propertyName_ok hnk (hT₁ ▸ hR₁.tok (by rw [hs₂]; simp)
    (by rcases hnk with h' | h' <;> rw [h'] <;> simp))
  obtain ⟨y, r₃, hs₃⟩ := hR₂.cons
  rw [Parse.bind_eq (Parse.peek_eq hs₃)] at h
  obtain ⟨s₃, hR₃, hK₃, h⟩ := seq_advance hR₂ h
  obtain ⟨z, r₄, hs₄⟩ := hR₃.cons
  rw [Parse.bind_eq (Parse.peek_eq hs₄)] at h
  obtain ⟨_, h⟩ := fail_inv h
  obtain ⟨hcol, h⟩ := pass_err (unexpected_refuses _ _) h
  have hzne : z.kind ≠ .eof := by simp [Token.isPunct] at hcol; rw [hcol]; simp
  rw [Parse.bind_eq (Parse.discard_eq (advance_past hR₃ hs₄ hzne)), Parse.bind_eq (Parse.budget_eq _),
    Parse.bind_ok] at h
  obtain ⟨ty, s₅, hty, h⟩ := h
  obtain ⟨htwo, hR₅, hK₅⟩ := (types_give T _).1 _ _ _ (hR₃.past hs₄ (hR₃.more hs₄ hzne))
    (hK₃.target_eq.trans hT₁) hty
  have htw := both_left htwo
  have hK : Kept s s₅ := hK₁.trans ((Kept.past _ _ _).trans (hK₃.trans ((Kept.past _ _ _).trans hK₅)))
  obtain ⟨w, r₆, hs₆⟩ := hR₅.cons
  rw [Parse.bind_eq (Parse.peek_eq hs₆)] at h
  by_cases hsep : (w.isPunct ";" || w.isPunct ",") = true
  · have hwne : w.kind ≠ .eof := by
      simp only [Bool.or_eq_true, Token.isPunct, beq_iff_eq] at hsep; rcases hsep with h' | h' <;> rw [h'] <;> simp
    rw [if_pos hsep, Parse.bind_eq (Parse.discard_eq (advance_past hR₅ hs₆ hwne)),
      Parse.bind_eq (Parse.spanFrom_eq _ _)] at h
    simp only [Parse.pure_ok] at h; obtain ⟨rfl, rfl⟩ := h
    exact ⟨hR₅.past hs₆ (hR₅.more hs₆ hwne), hK.trans (Kept.past _ _ _), htw,
      Field.wordsOK _ hnmok (both_right htwo)⟩
  · rw [if_neg hsep] at h
    obtain ⟨_, h⟩ := fail_err (unexpected_refuses _ _) h
    rw [Parse.bind_eq (Parse.spanFrom_eq _ _)] at h
    simp only [Parse.pure_ok] at h; obtain ⟨rfl, rfl⟩ := h
    exact ⟨hR₅, hK, htw, Field.wordsOK _ hnmok (both_right htwo)⟩

theorem parseEnumMember_wf {T : Edition} :
    GivesW T (fun m : EnumMember => WordsOK T m.words) Parse.parseEnumMember := by
  intro s m s' hR hT h
  obtain ⟨x, r, hs⟩ := hR.cons
  simp only [Parse.parseEnumMember] at h
  rw [Parse.bind_eq (Parse.peek_eq hs), Parse.bind_ok] at h
  obtain ⟨name, s₁, hn, h⟩ := h
  obtain ⟨nm, r₁, hnk, hs₁, rfl, hR₁⟩ := readPropertyName_inv hR hn
  have hnmok : Word.ok T (propertyName name) = true := propertyName_ok hnk (hT ▸ hR.tok (by rw [hs₁]; simp)
    (by rcases hnk with h' | h' <;> rw [h'] <;> simp))
  obtain ⟨y, r₂, hs₂⟩ := hR₁.cons
  rw [Parse.bind_eq (Parse.peek_eq hs₂)] at h
  obtain ⟨hy, h⟩ := pass_err (refuseEnumMember_refuses _) h
  have hyne : y.kind ≠ .eof := by simp [Token.isPunct] at hy; rw [hy]; simp
  rw [Parse.bind_eq (Parse.discard_eq (advance_past hR₁ hs₂ hyne))] at h
  have hR₂ := hR₁.past hs₂ (hR₁.more hs₂ hyne)
  obtain ⟨z, r₃, hs₃⟩ := hR₂.cons
  rw [Parse.bind_ok] at h
  obtain ⟨v, s₃, hv, h⟩ := h
  obtain ⟨rfl, hpast⟩ := advance_inv hR₂ hs₃ hv
  generalize hk : v.kind = k at h
  cases k
  all_goals first
    | (simp only at h
       obtain ⟨_, _, he⟩ := refuseEnumMember_refuses (α := EnumMember) v s₃
       rw [he] at h; cases h)
    | skip
  rename_i value
  simp only at h
  have hzne : v.kind ≠ .eof := by rw [hk]; simp
  obtain ⟨rfl, hR₃⟩ := hpast hzne
  have hvok : Word.ok T [.string value] = true := by
    have := hR₂.tok (x := v) (by rw [hs₃]; simp) hzne
    rw [hk] at this
    simpa [past, hT] using this
  rw [Parse.bind_eq (Parse.spanFrom_eq _ _)] at h
  obtain ⟨w, r₄, hs₄⟩ := hR₃.cons
  rw [Parse.bind_eq (Parse.peek_eq hs₄)] at h
  have hK : Kept s (past (past (past s nm r₁) y r₂) v r₃) :=
    (Kept.past _ _ _).trans ((Kept.past _ _ _).trans (Kept.past _ _ _))
  by_cases hsep : w.isPunct "," = true
  · have hwne : w.kind ≠ .eof := by simp [Token.isPunct] at hsep; rw [hsep]; simp
    rw [if_pos hsep, Parse.bind_eq (Parse.discard_eq (advance_past hR₃ hs₄ hwne))] at h
    simp only [Parse.pure_ok] at h; obtain ⟨rfl, rfl⟩ := h
    exact ⟨hR₃.past hs₄ (hR₃.more hs₄ hwne), hK.trans (Kept.past _ _ _), EnumMember.wordsOK _ hnmok hvok⟩
  · rw [if_neg hsep] at h
    obtain ⟨_, h⟩ := fail_err (unexpected_refuses _ _) h
    simp only [Parse.pure_ok] at h; obtain ⟨rfl, rfl⟩ := h
    exact ⟨hR₃, hK, EnumMember.wordsOK _ hnmok hvok⟩

/-- What a parser of declarations gives at the top of a module, outside every
function and loop: a well-formed declaration. -/
def GivesD (T : Edition) (p : ParseM Decl) : Prop :=
  ∀ s d s', Ready s → s.target = T → s.inFunction = false → s.loopDepth = 0 → p s = .ok d s' →
    Ready s' ∧ Kept s s' ∧ d.wf T = true ∧ DeclOK T d

/-- One step of the loop over the type parameters of a function keeps names
that `typeName` allows and that lex back. -/
theorem typeParamStep_inv {T : Edition} {s₀ s s' : ParseState} {a a' : Array String} {b : Bool}
    (hT : s₀.target = T)
    (hI : Ready s ∧ Kept s₀ s ∧ ∀ n ∈ a.toList, typeName n = true ∧ Word.ok T (identWord n) = true)
    (h : Parse.typeParamStep a s = .ok (a', b) s') :
    Ready s' ∧ Kept s₀ s' ∧ ∀ n ∈ a'.toList, typeName n = true ∧ Word.ok T (identWord n) = true := by
  obtain ⟨hR, hK, ha⟩ := hI
  simp only [Parse.typeParamStep] at h
  rw [Parse.bind_ok] at h; obtain ⟨t, s₁, hadv, h⟩ := h
  obtain ⟨x, r, hs⟩ := hR.cons
  obtain ⟨rfl, hpast⟩ := advance_inv hR hs hadv
  generalize hk : t.kind = k at h
  cases k with
  | ident name =>
    simp only at h
    have hne : t.kind ≠ .eof := by rw [hk]; simp
    obtain ⟨rfl, hR₁⟩ := hpast hne
    have hok : Word.ok T (identWord name) = true := by
      have := hR.tok (x := t) (by simp [hs]) hne
      rw [hK.target_eq, hT] at this
      simpa [identWord, hk] using this
    obtain ⟨hn, h⟩ := fail_inv h
    have htn : typeName name = true := by simpa [typeName] using hn
    have hK₁ : Kept s₀ (past s t r) := hK.trans (Kept.past _ _ _)
    rw [Parse.bind_eq (peek_eq' _)] at h
    obtain ⟨_, h⟩ := fail_inv h
    obtain ⟨_, h⟩ := fail_inv h
    have hnames : ∀ n ∈ (a.push name).toList, typeName n = true ∧ Word.ok T (identWord n) = true := by
      intro n hn'
      simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hn'
      rcases hn' with hn' | rfl
      · exact ha n hn'
      · exact ⟨htn, hok⟩
    split at h
    · simp only [Parse.pure_ok] at h
      obtain ⟨h1, rfl⟩ := h
      cases h1
      exact ⟨hR₁, hK₁, hnames⟩
    · rw [Parse.pure_bind, Parse.bind_ok] at h; obtain ⟨_, s₂, hd, h⟩ := h
      obtain ⟨hR₂, hK₂⟩ := discard_advance_ready hR₁ hd
      simp only [Parse.pure_ok] at h
      obtain ⟨h1, rfl⟩ := h
      cases h1
      exact ⟨hR₂, hK₁.trans hK₂, hnames⟩
  | _ => simp at h

/-- `parseTypeParams` gives names that `typeName` allows and that lex back. -/
theorem parseTypeParams_wf {T : Edition} {s s' : ParseState} {tps : List String} (hR : Ready s)
    (hT : s.target = T) (h : Parse.parseTypeParams s = .ok tps s') :
    Ready s' ∧ Kept s s' ∧ (∀ n ∈ tps, typeName n = true) ∧ WordsOK T (typeParamWords tps) := by
  simp only [Parse.parseTypeParams] at h
  rw [Parse.bind_eq (peek_eq' _)] at h
  split at h
  · rw [Parse.pure_bind, Parse.bind_ok] at h; obtain ⟨_, s₁, hadv, h⟩ := h
    obtain ⟨hR₁, hK₁⟩ := discard_advance_ready hR hadv
    rw [Parse.bind_eq (Parse.budget_eq _), Parse.bind_ok] at h
    obtain ⟨names, s₂, hit, h⟩ := h
    obtain ⟨⟨hR₂, hK₂, hn⟩, -⟩ := iterate_inv
      (I := fun a st => Ready st ∧ Kept s₁ st ∧ ∀ n ∈ a.toList, typeName n = true ∧ Word.ok T (identWord n) = true)
      (fun _ _ _ _ _ hI hst => typeParamStep_inv (hK₁.target_eq.trans hT) hI hst) _ #[] _ names s₂
      ⟨hR₁, Kept.refl _, by simp⟩ hit
    rw [Parse.bind_ok] at h; obtain ⟨gt, s₃, hgt, h⟩ := h
    obtain ⟨_, r, _, rfl, hR₃⟩ := expectPunct_inv hR₂ hgt
    simp only [Parse.pure_ok] at h; obtain ⟨rfl, rfl⟩ := h
    refine ⟨hR₃, hK₁.trans (hK₂.trans (Kept.past _ _ _)), fun n hn' => (hn n hn').1, ?_⟩
    cases hl : names.toList with
    | nil => exact WordsOK.nil
    | cons n more =>
      simp only [typeParamWords]
      exact wordsOK_enclose (by decide) (by decide) fun x hx => by
        obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
        exact WordsOK.word (hn k (by rw [hl]; exact hk)).2
  · simp only [Parse.pure_ok] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨hR, Kept.refl _, by simp, WordsOK.nil⟩

/-- The head of a function declaration: a name, type parameters and
parameters that the parser allows and that lex back, and a return type. -/
theorem parseSignature_gives {T : Edition} {s s' : ParseState} {name : String} {tps : List String}
    {ps : List Param} {rt : Option TypeExpr} (hR : Ready s) (hT : s.target = T)
    (h : Parse.parseSignature s = .ok (name, tps, ps, rt) s') :
    Ready s' ∧ Kept s s' ∧ exprName name = true ∧ (∀ n ∈ tps, typeName n = true) ∧ (∀ p ∈ ps, p.wf = true) ∧
      (∀ t ∈ rt, t.returnWF = true) ∧ Word.ok T (identWord name) = true ∧
      WordsOK T (typeParamWords tps) ∧ (∀ p ∈ ps, WordsOK T p.words) ∧ (∀ t, rt = some t → WordsOK T t.words) := by
  simp only [Parse.parseSignature] at h
  rw [Parse.bind_ok] at h; obtain ⟨_, s₁, hadv, h⟩ := h
  obtain ⟨hR₁, hK₁⟩ := discard_advance_ready hR hadv
  obtain ⟨x, r, hs⟩ := hR₁.cons
  rw [Parse.bind_eq (Parse.peek_eq hs)] at h
  obtain ⟨_, h⟩ := fail_inv h
  rw [Parse.bind_ok] at h; obtain ⟨name', s₂, hn, h⟩ := h
  have hT₁ : s₁.target = T := hK₁.target_eq.trans hT
  have hnok := readName_words hR₁ hT₁ hn
  obtain ⟨tn, r₂, _, hnr, _, rfl, hR₂⟩ := readName_inv hR₁ hn
  rw [Parse.bind_ok] at h; obtain ⟨tps', s₂', htp, h⟩ := h
  obtain ⟨hR₂', hK₂', htpn, htpw⟩ := parseTypeParams_wf hR₂ hT₁ htp
  rw [Parse.bind_ok] at h; obtain ⟨lp, s₃, hlp, h⟩ := h
  obtain ⟨_, r₄, _, rfl, hR₃⟩ := expectPunct_inv hR₂' hlp
  rw [Parse.bind_eq (Parse.budget_eq _), Parse.bind_ok] at h
  obtain ⟨params, s₄, hps, h⟩ := h
  obtain ⟨hR₄, hK₄, hpw⟩ := (iterate_inv
    (I := fun a st => Ready st ∧ Kept (past s₂' lp r₄) st ∧
      ∀ x ∈ a.toList, Param.wf x = true ∧ WordsOK T x.words)
    (fun _ _ _ _ _ hI hst => listStep_wf parseParam_wf
      (fun _ _ _ h' => by simp only [Parse.pure_ok] at h'; exact h'.2.symm) (s₀ := past s₂' lp r₄)
      (hK₂'.target_eq.trans hT₁) hI hst)
    _ #[] _ params s₄ ⟨hR₃, Kept.refl _, by simp⟩ hps).1
  rw [Parse.bind_ok] at h; obtain ⟨rp, s₅, hrp, h⟩ := h
  obtain ⟨_, r₅, _, rfl, hR₅⟩ := expectPunct_inv hR₄ hrp
  have hK₅ : Kept s (past s₄ rp r₅) :=
    hK₁.trans ((Kept.past _ _ _).trans (hK₂'.trans ((Kept.past _ _ _).trans (hK₄.trans (Kept.past _ _ _)))))
  obtain ⟨z, r₆, hs₆⟩ := hR₅.cons
  rw [Parse.bind_eq (Parse.peek_eq hs₆)] at h
  by_cases hcol : z.isPunct ":" = true
  · have hzne : z.kind ≠ .eof := by simp [Token.isPunct] at hcol; rw [hcol]; simp
    rw [if_pos hcol, Parse.bind_eq (Parse.discard_eq (advance_past hR₅ hs₆ hzne)),
      Parse.bind_ok] at h
    obtain ⟨ty, s₆, hty, h⟩ := h
    obtain ⟨htwo, hR₆, hK₆'⟩ := parseReturnType_gives (hR₅.past hs₆ (hR₅.more hs₆ hzne))
      (hK₅.target_eq.trans hT) hty
    have hK₆ : Kept s s₆ := hK₅.trans ((Kept.past _ _ _).trans hK₆')
    rw [Parse.pure_bind] at h
    obtain ⟨w, r₇, hs₇⟩ := hR₆.cons
    rw [Parse.bind_eq (Parse.peek_eq hs₇)] at h
    obtain ⟨_, h⟩ := pass_err (unexpected_refuses _ _) h
    simp only [Parse.pure_ok, Prod.mk.injEq] at h
    obtain ⟨⟨rfl, rfl, rfl, rfl⟩, rfl⟩ := h
    exact ⟨hR₆, hK₆, by simpa [exprName] using hnr, htpn, fun p hp => (hpw p (by simpa using hp)).1,
      fun t ht => by simp at ht; subst ht; exact htwo.1, hnok, htpw, fun p hp => (hpw p (by simpa using hp)).2,
      fun t ht => by simp at ht; subst ht; exact htwo.2⟩
  · rw [if_neg hcol, Parse.pure_bind] at h
    obtain ⟨w, r₇, hs₇⟩ := hR₅.cons
    rw [Parse.bind_eq (Parse.peek_eq hs₇)] at h
    obtain ⟨_, h⟩ := pass_err (unexpected_refuses _ _) h
    simp only [Parse.pure_ok, Prod.mk.injEq] at h
    obtain ⟨⟨rfl, rfl, rfl, rfl⟩, rfl⟩ := h
    exact ⟨hR₅, hK₅, by simpa [exprName] using hnr, htpn, fun p hp => (hpw p (by simpa using hp)).1,
      fun t ht => by simp at ht,
      hnok, htpw, fun p hp => (hpw p (by simpa using hp)).2, fun t ht => by simp at ht⟩

/-- A function declaration in a block, which only a function may hold. -/
theorem parseLocalFunction_gives {T : Edition} {f : Nat} (hBlk : GivesS T (Parse.parseBlock f)) :
    GivesFn T (Parse.parseLocalFunction (Parse.parseBlock f)) := by
  intro s st s' hR hT hx h
  obtain ⟨x, r, hs⟩ := hR.cons
  simp only [Parse.parseLocalFunction] at h
  rw [Parse.bind_eq (Parse.peek_eq hs)] at h
  have hg : (get : ParseM ParseState) s = .ok s s := rfl
  rw [Parse.bind_eq hg] at h
  obtain ⟨hfn, h⟩ := pass_inv h
  rw [Parse.bind_ok] at h; obtain ⟨⟨name, tps, ps, rt⟩, s₁, hsig, h⟩ := h
  obtain ⟨hR₁, hK₁, hname, htps, hps, hrt, hnok, htpw, hpw, hrw⟩ := parseSignature_gives hR hT hsig
  rw [Parse.bind_ok] at h; obtain ⟨body, s₂, hb, h⟩ := h
  obtain ⟨s₂', hb', rfl⟩ := inFunctionBody_inv hb
  have hR₁' : Ready { s₁ with inFunction := true, loopDepth := 0 } := ⟨hR₁.1, hR₁.2.1, hR₁.2.2.1, hR₁.2.2.2⟩
  obtain ⟨hR₂, hK₂, hbw, _, _, hbok⟩ := hBlk _ _ _ hR₁' (by simp [hK₁.target_eq, hT]) hb'
  rw [Parse.bind_eq (Parse.spanFrom_eq _ _)] at h
  simp only [Parse.pure_ok] at h; obtain ⟨rfl, rfl⟩ := h
  have hfirst : x.kind = .keyword "function" := hx x (by simp [hs])
  refine ⟨⟨hR₂.1, hR₂.2.1, hR₂.2.2.1, hR₂.2.2.2⟩,
    ⟨?_, ?_, ?_, ?_, fun _ hn => hK₂.probes_mono (hK₁.probes_mono hn)⟩, ?_, by simp [Stmt.openIf],
    fun _ y hy => by simp [hs] at hy; subst hy; exact .inr (.inr hfirst),
    StmtOK.funDecl hnok htpw hpw hrw hbok⟩
  · simp [hK₂.eof_eq, hK₁.eof_eq]
  · simp [hK₁.inFunction_eq]
  · simp [hK₁.loopDepth_eq]
  · simp [hK₂.target_eq, hK₁.target_eq]
  · have hrtw : rt.elim true TypeExpr.returnWF = true := by
      cases rt with
      | none => rfl
      | some t => exact hrt t rfl
    cases rt <;> simp only [Stmt.wf, Bool.and_eq_true, List.all_eq_true] <;>
      exact ⟨⟨⟨⟨⟨⟨hfn, hname⟩, htps⟩, hps⟩, by first | exact hrtw | trivial⟩,
        parseBlock_block hb'⟩, by simpa using hbw⟩

theorem parseStatement_return_traces {T : Edition} {f : Nat}
    (hCB : GivesBlock T (Parse.inFunctionBody (Parse.parseBlock f)))
    {s s' : ParseState} {st : Stmt} {x : Token} {r : List Token}
    (hR : Ready s) (hT : s.target = T) (hs : s.rest = x :: r) (hk : x.kind = .keyword "return")
    (h : Parse.parseStatement (f + 1) s = .ok st s') :
    PastSummary 1 s s' st.blockWords.flatten ∧ PastObs s s' st.blockWords.flatten := by
  simp only [Parse.parseStatement] at h
  rw [Parse.bind_eq (Parse.peek_eq hs), hk] at h
  simp only at h
  have hx : x.kind ≠ .eof := by rw [hk]; simp
  have hR₁ := hR.past hs (hR.more hs hx)
  have hp := PastSummary.tok hs
    (by simpa only [hk] using (ScanSummary.keyword "return").weaken (show 0 ≤ 1 by decide))
  rw [Parse.bind_eq (Parse.discard_eq (advance_past hR hs hx)), get_bind] at h
  obtain ⟨_, h⟩ := pass_inv h
  obtain ⟨y, r₁, hs₁⟩ := hR₁.cons
  rw [Parse.bind_eq (Parse.peek_eq hs₁)] at h
  by_cases hv : (!(y.isPunct ";" || y.isPunct "}" || y.isEof || y.newlineBefore)) = true
  · rw [if_pos hv, Parse.bind_eq (Parse.budget_eq _), Parse.bind_ok] at h
    obtain ⟨e, s₂, he, h⟩ := h
    have ge := (exprs_give T hCB _).1 _ _ _ hR₁ hT he
    have ges := (exprs_stop T hCB _).1 _ _ _ hR₁ hT he
    rw [Parse.pure_bind, Parse.bind_ok] at h
    obtain ⟨_, s₃, hend, h⟩ := h
    rw [Parse.bind_eq (Parse.spanFrom_eq _ _), Parse.pure_ok] at h
    obtain ⟨rfl, rfl⟩ := h
    have hsk := hp.trans (ge.pastSummary.trans (endStatement_summary ge.ready hend))
    have hob := (PastObs.tok hs).trans
      (ge.obs.endStatement (Expr.tokens_ne_nil e) e.endsOK ge.ready ges hend)
    simpa [Stmt.blockWords, Expr.tokens, keywordWord, punctWord, hk] using And.intro hsk hob
  · rw [if_neg hv, Parse.pure_bind, Parse.bind_ok] at h
    obtain ⟨_, s₃, hend, h⟩ := h
    rw [Parse.bind_eq (Parse.spanFrom_eq _ _), Parse.pure_ok] at h
    obtain ⟨rfl, rfl⟩ := h
    have hsk := hp.trans (endStatement_summary hR₁ hend)
    have hob := (PastObs.tok hs).endStatement (by simp) (EndsOK.of_getLast (by simp [hk]))
      hR₁ (by simp [hk]) hend
    simpa [Stmt.blockWords, keywordWord, punctWord, hk] using And.intro hsk hob

theorem parseStatement_throw_traces {T : Edition} {f : Nat}
    (hCB : GivesBlock T (Parse.inFunctionBody (Parse.parseBlock f)))
    {s s' : ParseState} {st : Stmt} {x : Token} {r : List Token}
    (hR : Ready s) (hT : s.target = T) (hs : s.rest = x :: r) (hk : x.kind = .keyword "throw")
    (h : Parse.parseStatement (f + 1) s = .ok st s') :
    PastSummary 1 s s' st.blockWords.flatten ∧ PastObs s s' st.blockWords.flatten := by
  simp only [Parse.parseStatement] at h
  rw [Parse.bind_eq (Parse.peek_eq hs), hk] at h
  simp only at h
  have hx : x.kind ≠ .eof := by rw [hk]; simp
  have hR₁ := hR.past hs (hR.more hs hx)
  have hp := PastSummary.tok hs
    (by simpa only [hk] using (ScanSummary.keyword "throw").weaken (show 0 ≤ 1 by decide))
  rw [Parse.bind_eq (Parse.discard_eq (advance_past hR hs hx))] at h
  obtain ⟨y, r₁, hs₁⟩ := hR₁.cons
  rw [Parse.bind_eq (Parse.peek_eq hs₁)] at h
  obtain ⟨_, h⟩ := fail_inv h
  rw [Parse.bind_eq (Parse.budget_eq _), Parse.bind_ok] at h
  obtain ⟨e, s₂, he, h⟩ := h
  have ge := (exprs_give T hCB _).1 _ _ _ hR₁ hT he
  have ges := (exprs_stop T hCB _).1 _ _ _ hR₁ hT he
  rw [Parse.bind_ok] at h
  obtain ⟨_, s₃, hend, h⟩ := h
  rw [Parse.bind_eq (Parse.spanFrom_eq _ _), Parse.pure_ok] at h
  obtain ⟨rfl, rfl⟩ := h
  have hsk := hp.trans (ge.pastSummary.trans (endStatement_summary ge.ready hend))
  have hob := (PastObs.tok hs).trans
    (ge.obs.endStatement (Expr.tokens_ne_nil e) e.endsOK ge.ready ges hend)
  simpa [Stmt.blockWords, Expr.tokens, keywordWord, punctWord, hk] using And.intro hsk hob

/-- The statement induction also keeps the block traces needed by expression
callbacks. Expression statements use one less statement fuel than their caller. -/
structure StmtOutputs (T : Edition) (f : Nat) : Prop where
  statement : GivesS T (Parse.parseStatement f)
  branch : GivesB T (Parse.parseBranch f)
  block : GivesS T (Parse.parseBlock f)
  forOf : GivesFor T (Parse.parseForOf f)
  counted : GivesFor T (Parse.parseFor f)
  clause : GivesC T (Parse.parseClause f)
  blockTrace : TracesS 0 T (Parse.parseBlock f)
  previousCallback :
    ∀ g, f = g + 1 → GivesBlock T (Parse.inFunctionBody (Parse.parseBlock g))
  expressionTrace : TracesS 1 T (Parse.parseExpressionStatement f)

theorem StmtOutputs.callback {T : Edition} {f : Nat} (h : StmtOutputs T f) :
    GivesBlock T (Parse.inFunctionBody (Parse.parseBlock f)) :=
  inFunctionBody_givesBlock h.block h.blockTrace

theorem stmts_give_with_traces (T : Edition) : ∀ f,
    (∀ g, g < f → TracesS 1 T (Parse.parseStatement g)) → StmtOutputs T f
  | 0, _ => by
    constructor
    · intro _ _ _ _ _ h
      exact absurd h (by simp only [Parse.parseStatement]; exact outOfFuel_ne_ok _ _ _)
    · intro _ _ _ _ _ h
      exact absurd h (by simp only [Parse.parseBranch]; exact outOfFuel_ne_ok _ _ _)
    · intro _ _ _ _ _ h
      exact absurd h (by simp only [Parse.parseBlock]; exact outOfFuel_ne_ok _ _ _)
    · intro _ _ _ _ _ _ _ _ _ h
      exact absurd h (by simp only [Parse.parseForOf]; exact outOfFuel_ne_ok _ _ _)
    · intro _ _ _ _ _ _ _ _ _ h
      exact absurd h (by simp only [Parse.parseFor]; exact outOfFuel_ne_ok _ _ _)
    · intro _ _ _ _ _ h
      exact absurd h (by simp only [Parse.parseClause]; exact outOfFuel_ne_ok _ _ _)
    · intro _ _ _ _ _ h
      exact absurd h (by simp only [Parse.parseBlock]; exact outOfFuel_ne_ok _ _ _)
    · intro g heq
      omega
    · exact parseExpressionStatement_traces (fun g heq => by omega)
  | f + 1, hTrace => by
    have ih := stmts_give_with_traces T f (fun g hg => hTrace g (by omega))
    exact ⟨parseStatement_gives ih.callback ih.previousCallback ih.block ih.branch ih.forOf ih.counted ih.clause
        (parseLocalFunction_gives ih.block),
      parseBranch_gives ih.statement, parseBlock_gives ih.statement,
      fun _ _ _ _ _ hR hT hs hx h => parseForOf_inv ih.callback ih.branch hR hT hs hx h,
      fun _ _ _ _ _ hR hT hs hx h => parseFor_inv ih.callback ih.branch hR hT hs hx h,
      parseClause_gives ih.callback ih.statement, parseBlock_traces ih.statement (hTrace f (by omega)),
      (fun g heq => by cases Nat.succ.inj heq; exact ih.callback),
      parseExpressionStatement_traces (fun g heq => by cases Nat.succ.inj heq; exact ih.callback)⟩

theorem PastSummary.enclosed {s₀ s' : ParseState} {print : List TokenKind}
    {opening closing : Token} {r r' : List Token}
    (hs : s₀.rest = opening :: r) (hs' : s'.rest = closing :: r')
    (h : PastSummary 1 (past s₀ opening r) s' print)
    (ho : opening.kind = .punct "(" ∨ opening.kind = .punct "[" ∨ opening.kind = .punct "{")
    (hc : closing.kind = .punct ")" ∨ closing.kind = .punct "]" ∨ closing.kind = .punct "}") :
    PastSummary 0 s₀ (past s' closing r') (opening.kind :: print ++ [closing.kind]) := by
  obtain ⟨src, hit, hrest, hsrc, printedHit, hprint, hhit⟩ := h
  obtain ⟨o, ho, hot⟩ : ∃ o, opening.kind = .punct o ∧ (o = "(" ∨ o = "[" ∨ o = "{") := by
    rcases ho with ho | ho | ho
    · exact ⟨"(", ho, .inl rfl⟩
    · exact ⟨"[", ho, .inr (.inl rfl)⟩
    · exact ⟨"{", ho, .inr (.inr rfl)⟩
  obtain ⟨c, hc, hct⟩ : ∃ c, closing.kind = .punct c ∧ (c = ")" ∨ c = "]" ∨ c = "}") := by
    rcases hc with hc | hc | hc
    · exact ⟨")", hc, .inl rfl⟩
    · exact ⟨"]", hc, .inr (.inl rfl)⟩
    · exact ⟨"}", hc, .inr (.inr rfl)⟩
  refine ⟨opening :: src ++ [closing], hit, ?_, ?_, printedHit, ?_, hhit⟩
  · have hr : r = src ++ s'.rest := hrest
    rw [hs, hr, hs']
    simp
  · simpa [ho, hc] using hsrc.enclose hot hct
  · simpa [ho, hc] using hprint.enclose hot hct

theorem parseBranch_traces {T : Edition} {f : Nat}
    (hTrace : TracesS 1 T (Parse.parseStatement f)) :
    TracesS 1 T (Parse.parseBranch (f + 1)) := by
  intro s st s' hR hT h
  obtain ⟨x, r, hs⟩ := hR.cons
  simp only [Parse.parseBranch] at h
  rw [Parse.bind_eq (Parse.peek_eq hs), Parse.bind_ok] at h
  obtain ⟨_, s₁, hd, h⟩ := h
  simp only [Parse.refuseDeclaration] at hd
  by_cases hc : (x.isKeyword "const" || x.isIdent "let" || x.isKeyword "function") = true
  · rw [if_pos hc] at hd
    exact absurd hd (Parse.failAt_ne_ok _ _ _ _ _)
  rw [if_neg hc] at hd
  simp only [Parse.pure_ok] at hd
  obtain ⟨_, rfl⟩ := hd
  exact hTrace _ _ _ hR hT h

theorem withLoop_traces {T : Edition} {p : ParseM Stmt}
    (hTrace : TracesS 1 T p) : TracesS 1 T (Parse.withLoop p) := by
  intro s st s' hR hT h
  simp only [Parse.withLoop] at h
  rw [Parse.bind_eq (Parse.modify_eq _ s), Parse.bind_ok] at h
  obtain ⟨b, s₂, hb, h⟩ := h
  have hR₁ : Ready { s with loopDepth := s.loopDepth + 1 } :=
    ⟨hR.1, hR.2.1, hR.2.2.1, hR.2.2.2⟩
  have hsk := hTrace _ _ _ hR₁ hT hb
  rw [Parse.bind_eq (Parse.modify_eq _ s₂), Parse.pure_ok] at h
  obtain ⟨rfl, rfl⟩ := h
  exact hsk

theorem parenTest_traces {β : Type} {T : Edition} (hCB : GivesBlock T blk)
    {s s' : ParseState} {K : Expr → ParseM β} {res : β}
    (hR : Ready s) (hT : s.target = T)
    (h : (Parse.expectPunct "(" >>= fun _ => Parse.budget >>= fun b => Parse.parseExpression blk b >>= fun test =>
      Parse.expectPunct ")" >>= fun _ => K test) s = .ok res s') :
    ∃ test s₁, Ready s₁ ∧ Kept s s₁ ∧
      PastSummary 0 s s₁ (.punct "(" :: test.tokens ++ [.punct ")"]) ∧
      PastObs s s₁ (.punct "(" :: test.tokens ++ [.punct ")"]) ∧ K test s₁ = .ok res s' := by
  rw [Parse.bind_ok] at h
  obtain ⟨lp, s₁, hlp, h⟩ := h
  obtain ⟨hlk, r₁, hs₁, rfl, hR₁⟩ := expectPunct_inv hR hlp
  rw [Parse.bind_eq (Parse.budget_eq _), Parse.bind_ok] at h
  obtain ⟨test, s₂, ht, h⟩ := h
  have gt := (exprs_give T hCB _).1 _ _ _ hR₁ hT ht
  rw [Parse.bind_ok] at h
  obtain ⟨rp, s₃, hrp, h⟩ := h
  obtain ⟨hrk, r₃, hs₃, rfl, hR₃⟩ := expectPunct_inv gt.ready hrp
  refine ⟨test, _, hR₃, (Kept.past _ _ _).trans (gt.kept.trans (Kept.past _ _ _)), ?_, ?_, h⟩
  · simpa [hlk, hrk] using gt.pastSummary.enclosed hs₁ hs₃ (.inl hlk) (.inl hrk)
  · simpa [hlk, hrk] using ((PastObs.tok hs₁).trans gt.obs).trans (PastObs.tok hs₃)

theorem parseStatement_while_traces {T : Edition} {f : Nat}
    (hCB : GivesBlock T (Parse.inFunctionBody (Parse.parseBlock f)))
    (hBr : TracesS 1 T (Parse.parseBranch f))
    {s s' : ParseState} {st : Stmt} {x : Token} {r : List Token}
    (hR : Ready s) (hT : s.target = T) (hs : s.rest = x :: r) (hk : x.kind = .keyword "while")
    (h : Parse.parseStatement (f + 1) s = .ok st s') :
    PastSummary 1 s s' st.blockWords.flatten := by
  simp only [Parse.parseStatement] at h
  rw [Parse.bind_eq (Parse.peek_eq hs), hk] at h
  simp only at h
  have hx : x.kind ≠ .eof := by rw [hk]; simp
  have hR₁ := hR.past hs (hR.more hs hx)
  rw [Parse.bind_eq (Parse.discard_eq (advance_past hR hs hx))] at h
  obtain ⟨test, s₁, hR₂, hK₂, htest, _, h⟩ := parenTest_traces hCB hR₁ hT h
  rw [Parse.bind_ok] at h
  obtain ⟨body, s₂, hb, h⟩ := h
  have hT₂ : s₁.target = T := hK₂.target_eq.trans hT
  have hbody := withLoop_traces hBr _ _ _ hR₂ hT₂ hb
  rw [Parse.bind_eq (Parse.spanFrom_eq _ _), Parse.pure_ok] at h
  obtain ⟨rfl, rfl⟩ := h
  have hp := PastSummary.tok hs
    (by simpa only [hk] using (ScanSummary.keyword "while").weaken (show 0 ≤ 1 by decide))
  simpa [Stmt.blockWords, Expr.tokens, keywordWord, punctWord, lineBreak, hk, List.append_assoc] using
    (hp.trans (htest.weaken (by decide))).trans hbody

theorem parseStatement_if_traces {T : Edition} {f : Nat}
    (hCB : GivesBlock T (Parse.inFunctionBody (Parse.parseBlock f)))
    (hBr : GivesB T (Parse.parseBranch f)) (hTrace : TracesS 1 T (Parse.parseBranch f))
    {s s' : ParseState} {st : Stmt} {x : Token} {r : List Token}
    (hR : Ready s) (hT : s.target = T) (hs : s.rest = x :: r) (hk : x.kind = .keyword "if")
    (h : Parse.parseStatement (f + 1) s = .ok st s') :
    PastSummary 1 s s' st.blockWords.flatten := by
  simp only [Parse.parseStatement] at h
  rw [Parse.bind_eq (Parse.peek_eq hs), hk] at h
  simp only at h
  have hx : x.kind ≠ .eof := by rw [hk]; simp
  have hR₁ := hR.past hs (hR.more hs hx)
  rw [Parse.bind_eq (Parse.discard_eq (advance_past hR hs hx))] at h
  obtain ⟨test, s₁, hR₂, hK₂, htest, _, h⟩ := parenTest_traces hCB hR₁ hT h
  rw [Parse.bind_ok] at h
  obtain ⟨tb, s₂, htb, h⟩ := h
  have hT₂ : s₁.target = T := hK₂.target_eq.trans hT
  obtain ⟨hR₃, hK₃, _⟩ := hBr _ _ _ hR₂ hT₂ htb
  have htbsk := hTrace _ _ _ hR₂ hT₂ htb
  have hp := PastSummary.tok hs
    (by simpa only [hk] using (ScanSummary.keyword "if").weaken (show 0 ≤ 1 by decide))
  have hhead := (hp.trans (htest.weaken (by decide))).trans htbsk
  obtain ⟨y, r₂, hs₂⟩ := hR₃.cons
  rw [Parse.bind_eq (Parse.peek_eq hs₂)] at h
  by_cases he : y.isKeyword "else" = true
  · rw [if_pos he] at h
    have hyk : y.kind = .keyword "else" := by simpa [Token.isKeyword] using he
    have hy : y.kind ≠ .eof := by rw [hyk]; simp
    rw [Parse.bind_eq (Parse.discard_eq (advance_past hR₃ hs₂ hy)), Parse.bind_ok] at h
    obtain ⟨eb, s₃, heb, h⟩ := h
    have hebsk := hTrace _ _ _ (hR₃.past hs₂ (hR₃.more hs₂ hy))
      (hK₃.target_eq.trans hT₂) heb
    rw [Parse.pure_bind, Parse.bind_eq (Parse.spanFrom_eq _ _), Parse.pure_ok] at h
    obtain ⟨rfl, rfl⟩ := h
    have helse := PastSummary.tok hs₂
      (by simpa only [hyk] using (ScanSummary.keyword "else").weaken (show 0 ≤ 1 by decide))
    simpa [Stmt.blockWords, Expr.tokens, keywordWord, punctWord, lineBreak, hk, hyk, List.append_assoc] using
      (hhead.trans helse).trans hebsk
  · rw [if_neg he, Parse.pure_bind, Parse.bind_eq (Parse.spanFrom_eq _ _), Parse.pure_ok] at h
    obtain ⟨rfl, rfl⟩ := h
    simpa [Stmt.blockWords, Expr.tokens, keywordWord, punctWord, lineBreak, hk, List.append_assoc] using hhead

theorem parseStatement_jump_traces {f : Nat}
    {s s' : ParseState} {st : Stmt} {x : Token} {r : List Token} {word : String}
    (hR : Ready s) (hs : s.rest = x :: r) (hk : x.kind = .keyword word)
    (hw : word = "break" ∨ word = "continue")
    (h : Parse.parseStatement (f + 1) s = .ok st s') :
    PastSummary 1 s s' st.blockWords.flatten ∧ PastObs s s' st.blockWords.flatten := by
  simp only [Parse.parseStatement] at h
  rw [Parse.bind_eq (Parse.peek_eq hs), hk] at h
  have hkw : ScanSummary 1 false [x.kind] := by
    rw [hk]
    exact (ScanSummary.keyword word).weaken (by decide)
  rcases hw with rfl | rfl
  all_goals
    simp only at h
    have hx : x.kind ≠ .eof := by rw [hk]; simp
    have hR₁ := hR.past hs (hR.more hs hx)
    rw [Parse.bind_eq (Parse.discard_eq (advance_past hR hs hx)), get_bind] at h
    obtain ⟨_, h⟩ := fail_inv h
    obtain ⟨y, r₁, hs₁⟩ := hR₁.cons
    rw [Parse.bind_eq (Parse.peek_eq hs₁)] at h
    obtain ⟨_, h⟩ := fail_inv h
    rw [Parse.bind_ok] at h
    obtain ⟨_, s₂, hend, h⟩ := h
    rw [Parse.bind_eq (Parse.spanFrom_eq _ _), Parse.pure_ok] at h
    obtain ⟨rfl, rfl⟩ := h
    have hp := PastSummary.tok hs hkw
    have hsk := hp.trans (endStatement_summary hR₁ hend)
    have hob := (PastObs.tok hs).endStatement (by simp) (EndsOK.of_getLast (by simp [hk]))
      hR₁ (by simp [hk]) hend
    constructor
    · simpa [Token.isKeyword, hk, Stmt.blockWords, keywordWord, punctWord] using hsk
    · simpa [Token.isKeyword, hk, Stmt.blockWords, keywordWord, punctWord] using hob

theorem parseTry_traces {T : Edition} {f : Nat}
    (hBlk : GivesS T (Parse.parseBlock f)) (hTrace : TracesS 0 T (Parse.parseBlock f))
    {s s' : ParseState} {st : Stmt} {x : Token} {r : List Token}
    (hR : Ready s) (hT : s.target = T) (hs : s.rest = x :: r) (hk : x.kind = .keyword "try")
    (hp : Parse.parseTry (Parse.parseBlock f) s = .ok st s') :
    PastSummary 1 s s' st.blockWords.flatten := by
  have hx : x.kind ≠ .eof := by rw [hk]; simp
  simp only [Parse.parseTry] at hp
  rw [Parse.bind_eq (advance_past hR hs hx), Parse.bind_ok] at hp
  obtain ⟨b, s₁, hb, hp⟩ := hp
  have hR₀ := hR.past hs (hR.more hs hx)
  obtain ⟨hR₁, hK₁, _⟩ := hBlk _ _ _ hR₀ hT hb
  have hbsk := hTrace _ _ _ hR₀ hT hb
  have hT₁ : s₁.target = T := hK₁.target_eq.trans hT
  rw [Parse.bind_ok] at hp
  obtain ⟨caught, s₂, hc, hp⟩ := hp
  by_cases hcatch : caught.isKeyword "catch" = true
  · rw [if_pos hcatch, Parse.pure_bind] at hp
    obtain ⟨ct, cr, hs₁⟩ := hR₁.cons
    obtain ⟨hce, hnext⟩ := advance_inv hR₁ hs₁ hc
    subst caught
    have hct : ct.kind = .keyword "catch" := by simpa [Token.isKeyword] using hcatch
    obtain ⟨rfl, hR₂⟩ := hnext (by rw [hct]; simp)
    rw [Parse.bind_ok] at hp
    obtain ⟨lp, s₃, hlp, hp⟩ := hp
    obtain ⟨hlk, lr, hsl, rfl, hR₃⟩ := expectPunct_inv hR₂ hlp
    rw [Parse.bind_ok] at hp
    obtain ⟨name, s₄, hname, hp⟩ := hp
    obtain ⟨nm, nr, hn, _, hsn, rfl, hR₄⟩ := readName_inv hR₃ hname
    rw [Parse.bind_ok] at hp
    obtain ⟨rp, s₅, hrp, hp⟩ := hp
    obtain ⟨hrk, rr, hsr, rfl, hR₅⟩ := expectPunct_inv hR₄ hrp
    rw [Parse.bind_ok] at hp
    obtain ⟨handler, s₆, hh, hp⟩ := hp
    have hhsk := hTrace _ _ _ hR₅ hT₁ hh
    rw [Parse.bind_eq (Parse.spanFrom_eq _ _), Parse.pure_ok] at hp
    obtain ⟨rfl, rfl⟩ := hp
    have hnsummary := PastSummary.tok hsn
      (by simpa [hn] using (ScanSummary.ident name).weaken (show 0 ≤ 1 by decide))
    have hparams := hnsummary.enclosed hsl hsr (.inl hlk) (.inl hrk)
    have htry := PastSummary.tok hs
      (by simpa [hk] using (ScanSummary.keyword "try").weaken (show 0 ≤ 1 by decide))
    have hcatch := PastSummary.tok hs₁
      (by simpa [hct] using (ScanSummary.keyword "catch").weaken (show 0 ≤ 1 by decide))
    simpa [Stmt.blockWords, keywordWord, punctWord, identWord, lineBreak,
      hk, hct, hlk, hrk, hn, List.append_assoc] using
      ((((htry.trans (hbsk.weaken (by decide))).trans hcatch).trans
        (hparams.weaken (by decide))).trans (hhsk.weaken (by decide)))
  · rw [if_neg hcatch] at hp
    exact False.elim (Parse.unexpected_ne_ok _ _ _ _ _ hp)

theorem PastSummary.of_skel {floor : Nat} {s s' : ParseState} {print : List TokenKind}
    (h : PastSkel s s' (skel print)) (hp : ScanSafe floor print) :
    PastSummary floor s s' print := by
  obtain ⟨src, hrest, hsk⟩ := h
  obtain ⟨hit, hp⟩ := hp
  exact ⟨src, hit, hrest, hp.of_scanEq hsk.of_skeletons, hit, hp, id⟩

theorem readAnnotation_summary {s s' : ParseState} {ty : Option TypeExpr}
    (hR : Ready s) (h : Parse.readAnnotation s = .ok ty s') :
    PastSummary 0 s s' (typeAnnotation ty).flatten := by
  obtain ⟨x, r, hs⟩ := hR.cons
  simp only [Parse.readAnnotation] at h
  rw [Parse.bind_eq (Parse.peek_eq hs)] at h
  by_cases hc : (!x.isPunct ":") = true
  · rw [if_pos hc, Parse.pure_ok] at h
    obtain ⟨rfl, rfl⟩ := h
    exact PastSummary.refl _ _
  rw [if_neg hc, Parse.pure_bind] at h
  have hk : x.kind = .punct ":" := by simpa [Token.isPunct] using hc
  have hx : x.kind ≠ .eof := by rw [hk]; simp
  rw [Parse.bind_eq (Parse.discard_eq (advance_past hR hs hx)),
    Parse.bind_eq (Parse.budget_eq _), Parse.bind_ok] at h
  obtain ⟨t, s₂, ht, h⟩ := h
  obtain ⟨_, hsk, _⟩ := (types_skel _).1 _ _ _ (hR.past hs (hR.more hs hx)) ht
  rw [Parse.pure_ok] at h
  obtain ⟨rfl, rfl⟩ := h
  have hp := PastSummary.tok hs (by simpa [hk] using ScanSummary.colon)
  simpa [typeAnnotation, punctWord, TypeExpr.tokens, hk] using
    hp.trans (PastSummary.of_skel hsk t.scanSafe)

theorem parseDeclaration_summary {T : Edition} (hCB : GivesBlock T blk)
    {s s' : ParseState} {d : VarDecl} {x : Token} {r : List Token}
    (hR : Ready s) (hT : s.target = T) (hs : s.rest = x :: r)
    (hk : x.kind = .keyword "const" ∨ x.kind = .ident "let")
    (h : Parse.parseDeclaration blk s = .ok d s') :
    PastSummary 1 s s' ([d.kind.word, identWord d.name] ++ typeAnnotation d.type ++
      (match d.init with | some e => punctWord "=" :: e.words | none => [])).flatten := by
  have hx : x.kind ≠ .eof := by rcases hk with hk | hk <;> rw [hk] <;> simp
  have hxscan : ScanSummary 1 false [x.kind] := by
    rcases hk with hk | hk
    · simpa [hk] using (ScanSummary.keyword "const").weaken (show 0 ≤ 1 by decide)
    · simpa [hk] using (ScanSummary.ident "let").weaken (show 0 ≤ 1 by decide)
  simp only [Parse.parseDeclaration] at h
  rw [Parse.bind_eq (advance_past hR hs hx)] at h
  have hR₁ := hR.past hs (hR.more hs hx)
  obtain ⟨y, r₁, hs₁⟩ := hR₁.cons
  rw [Parse.bind_eq (Parse.peek_eq hs₁)] at h
  obtain ⟨_, h⟩ := fail_inv h
  rw [Parse.bind_ok] at h
  obtain ⟨name, s₂, hn, h⟩ := h
  obtain ⟨tn, r₂, htn, _, hsn, rfl, hR₂⟩ := readName_inv hR₁ hn
  have hhead := (PastSummary.tok hs hxscan).trans
    (PastSummary.tok hsn (by simpa [htn] using (ScanSummary.ident name).weaken (show 0 ≤ 1 by decide)))
  have hhead' : PastSummary 1 s (past (past s x r) tn r₂)
      [x.kind, .ident name] := by simpa [htn] using hhead
  have tail : ∀ (ty : Option TypeExpr) (s₃ : ParseState), Ready s₃ → s₃.target = T →
      PastSummary 1 s s₃ ([x.kind, .ident name] ++ (typeAnnotation ty).flatten) →
      (Parse.peek >>= fun w => do
        let init ← if w.isPunct "=" then do
            discard Parse.advance
            pure (some (← Parse.parseAssign blk (← Parse.budget)))
          else pure none
        let t ← Parse.peek
        if t.isPunct "," then Parse.failAt t "declare one variable per statement"
        if (if x.isKeyword "const" then VarKind.const else .«let») == .const && init.isNone then
          Parse.failAt x "a 'const' needs a value"
        pure { kind := if x.isKeyword "const" then VarKind.const else .«let», name, type := ty, init }) s₃ = .ok d s' →
      PastSummary 1 s s' ([d.kind.word, identWord d.name] ++ typeAnnotation d.type ++
        (match d.init with | some e => punctWord "=" :: e.words | none => [])).flatten := by
    intro ty s₃ hR₃ hT₃ hprefix h
    obtain ⟨w, r₃, hs₃⟩ := hR₃.cons
    rw [Parse.bind_eq (Parse.peek_eq hs₃)] at h
    by_cases heq : w.isPunct "=" = true
    · have hwk : w.kind = .punct "=" := by simpa [Token.isPunct] using heq
      have hwne : w.kind ≠ .eof := by rw [hwk]; simp
      rw [if_pos heq, Parse.bind_eq (Parse.discard_eq (advance_past hR₃ hs₃ hwne)),
        Parse.bind_eq (Parse.budget_eq _), Parse.bind_ok] at h
      obtain ⟨v, s₄, hv, h⟩ := h
      have gv := (exprs_give T hCB _).2.1 _ _ _ (hR₃.past hs₃ (hR₃.more hs₃ hwne)) hT₃ hv
      rw [Parse.pure_bind] at h
      obtain ⟨_, rfl, rfl, _, _⟩ := varDecl_tail gv.ready h
      have heqscan : ScanSummary 1 false [w.kind] := by
        rw [hwk]
        exact ⟨fun _ _ _ => rfl, BracketBalanced.one (by simp)⟩
      have htotal := (hprefix.trans (PastSummary.tok hs₃ heqscan)).trans gv.pastSummary
      rcases hk with hk | hk <;>
        simpa [VarKind.word, Token.isKeyword, hk, hwk, keywordWord, identWord, punctWord, Expr.tokens,
          List.append_assoc] using htotal
    · rw [if_neg heq, Parse.pure_bind] at h
      obtain ⟨_, rfl, rfl, _, _⟩ := varDecl_tail hR₃ h
      rcases hk with hk | hk <;>
        simpa [VarKind.word, Token.isKeyword, hk, keywordWord, identWord, punctWord] using hprefix
  obtain ⟨z, r₃, hs₃⟩ := hR₂.cons
  rw [Parse.bind_eq (Parse.peek_eq hs₃)] at h
  by_cases hc : z.isPunct ":" = true
  · have hzk : z.kind = .punct ":" := by simpa [Token.isPunct] using hc
    have hzne : z.kind ≠ .eof := by rw [hzk]; simp
    rw [if_pos hc, Parse.bind_eq (Parse.discard_eq (advance_past hR₂ hs₃ hzne)),
      Parse.bind_eq (Parse.budget_eq _), Parse.bind_ok] at h
    obtain ⟨ty, s₃, hty, h⟩ := h
    have hR₃ := ((types_give T _).1 _ _ _ (hR₂.past hs₃ (hR₂.more hs₃ hzne)) hT hty).2.1
    have hK₃ := ((types_give T _).1 _ _ _ (hR₂.past hs₃ (hR₂.more hs₃ hzne)) hT hty).2.2
    have hsk := ((types_skel _).1 _ _ _ (hR₂.past hs₃ (hR₂.more hs₃ hzne)) hty).2.1
    have hcol := PastSummary.tok hs₃ (by simpa [hzk] using ScanSummary.colon.weaken (show 0 ≤ 1 by decide))
    have htype := (PastSummary.of_skel hsk ty.scanSafe).weaken (show 0 ≤ 1 by decide)
    rw [Parse.pure_bind] at h
    apply tail (some ty) s₃ hR₃ (hK₃.target_eq.trans hT) _ h
    simpa [typeAnnotation, punctWord, TypeExpr.tokens, hzk, List.append_assoc] using
      (hhead'.trans hcol).trans htype
  · rw [if_neg hc, Parse.pure_bind] at h
    exact tail none _ hR₂ hT (by simpa [typeAnnotation] using hhead') h

theorem parseVarDecl_summary {T : Edition} (hCB : GivesBlock T blk)
    {s s' : ParseState} {d : VarDecl} {x : Token} {r : List Token}
    (hR : Ready s) (hT : s.target = T) (hs : s.rest = x :: r)
    (hk : x.kind = .keyword "const" ∨ x.kind = .ident "let")
    (h : Parse.parseVarDecl blk s = .ok d s') :
    PastSummary 1 s s' d.words.flatten := by
  simp only [Parse.parseVarDecl] at h
  rw [Parse.bind_eq (show (get : ParseM ParseState) s = .ok s s from rfl), Parse.bind_ok] at h
  obtain ⟨d₁, s₁, hd, h⟩ := h
  have hsummary := parseDeclaration_summary hCB hR hT hs hk hd
  have hx : x.kind ≠ .eof := by rcases hk with hk | hk <;> rw [hk] <;> simp
  have hR₁ := (parseDeclaration_inv hCB hR hT hs hx hd).1
  rw [Parse.bind_ok] at h
  obtain ⟨_, s₂, he, h⟩ := h
  rw [Parse.diagnoseArrowDefault_ok] at he
  rw [Parse.pure_ok] at h
  obtain ⟨rfl, rfl⟩ := h
  simpa [VarDecl.words_eq, punctWord, List.append_assoc] using
    hsummary.trans (endStatement_summary hR₁ he)

theorem parseDestructure_summary {T : Edition} (hCB : GivesBlock T blk)
    {s s' : ParseState} {st : Stmt} {start : Pos} {x : Token} {r : List Token}
    (hR : Ready s) (hT : s.target = T) (hs : s.rest = x :: r)
    (hk : x.kind = .keyword "const" ∨ x.kind = .ident "let")
    (hb : (s.rest[1]?.getD s.eof).isPunct "[" = true)
    (h : Parse.parseDestructure blk start s = .ok st s') :
    PastSummary 1 s s' st.blockWords.flatten := by
  have hx : x.kind ≠ .eof := by rcases hk with hk | hk <;> rw [hk] <;> simp
  simp only [Parse.parseDestructure] at h
  rw [Parse.bind_eq (advance_past hR hs hx), Parse.bind_ok] at h
  obtain ⟨p, s₁, hp, h⟩ := h
  have hR₀ := hR.past hs (hR.more hs hx)
  obtain ⟨lb, rr, hsl⟩ := hR₀.cons
  have hr : r = lb :: rr := hsl
  have hlb : lb.kind = .punct "[" := by
    simpa [hs, hr, Token.isPunct] using hb
  obtain ⟨hR₁, hK₁, _, _⟩ := readPattern_inv hR₀ hT hp
  have hpskel : skel p.words.flatten = [.punct "[", .punct "]"] := by
    obtain ⟨inner, hin, hik⟩ := p.words_inner
    have hq : skel inner = [] := by
      simp only [skel, List.filter_eq_nil_iff]
      intro k hk
      rcases hik k hk with rfl | rfl | ⟨n, rfl⟩ <;> simp [skelKind]
    rw [hin]
    rw [show TokenKind.punct "[" :: (inner ++ [.punct "]"]) =
      [.punct "["] ++ inner ++ [.punct "]"] by simp, skel_append, skel_append, hq]
    rfl
  have hpat := PastSummary.of_skel
    ((readPattern_skel hR₀ hsl hlb hp).of_eq hpskel.symm) p.scanSafe
  rw [Parse.bind_ok] at h
  obtain ⟨ty, s₂, hty, h⟩ := h
  obtain ⟨hR₂, hK₂, _, _⟩ := readAnnotation_inv hR₁ (hK₁.target_eq.trans hT) hty
  have hannot := (readAnnotation_summary hR₁ hty).weaken (show 0 ≤ 1 by decide)
  obtain ⟨w, r₂, hs₂⟩ := hR₂.cons
  rw [Parse.bind_eq (Parse.peek_eq hs₂)] at h
  obtain ⟨heq, h⟩ := pass_inv h
  have hwk : w.kind = .punct "=" := by simpa [Token.isPunct] using heq
  have hwne : w.kind ≠ .eof := by rw [hwk]; simp
  rw [Parse.bind_eq (Parse.discard_eq (advance_past hR₂ hs₂ hwne)),
    Parse.bind_eq (Parse.budget_eq _), Parse.bind_ok] at h
  obtain ⟨v, s₃, hv, h⟩ := h
  have gv := (exprs_give T hCB _).2.1 _ _ _ (hR₂.past hs₂ (hR₂.more hs₂ hwne))
    (hK₂.target_eq.trans (hK₁.target_eq.trans hT)) hv
  obtain ⟨z, r₃, hs₃⟩ := gv.ready.cons
  rw [Parse.bind_eq (Parse.peek_eq hs₃)] at h
  obtain ⟨_, h⟩ := fail_inv h
  rw [Parse.bind_ok] at h
  obtain ⟨_, s₄, hend, h⟩ := h
  rw [Parse.bind_eq (Parse.spanFrom_eq _ _), Parse.pure_ok] at h
  obtain ⟨rfl, rfl⟩ := h
  have hkw : ScanSummary 1 false [x.kind] := by
    rcases hk with hk | hk
    · simpa [hk] using (ScanSummary.keyword "const").weaken (show 0 ≤ 1 by decide)
    · simpa [hk] using (ScanSummary.ident "let").weaken (show 0 ≤ 1 by decide)
  have heqscan : ScanSummary 1 false [w.kind] := by
    rw [hwk]
    exact ⟨fun _ _ _ => rfl, BracketBalanced.one (by simp)⟩
  have htotal := ((((PastSummary.tok hs hkw).trans hpat).trans hannot).trans
    (PastSummary.tok hs₂ heqscan)).trans (gv.pastSummary.trans (endStatement_summary gv.ready hend))
  rcases hk with hk | hk <;>
    simpa [Stmt.blockWords, VarKind.word, Token.isKeyword, hk, hwk, keywordWord, identWord,
      punctWord, Expr.tokens, List.append_assoc] using htotal

theorem parseObjectDestructure_summary {T : Edition} (hCB : GivesBlock T blk)
    {s s' : ParseState} {st : Stmt} {start : Pos} {x : Token} {r : List Token}
    (hR : Ready s) (hT : s.target = T) (hs : s.rest = x :: r)
    (hk : x.kind = .keyword "const" ∨ x.kind = .ident "let")
    (h : Parse.parseObjectDestructure blk start s = .ok st s') :
    PastSummary 1 s s' st.blockWords.flatten := by
  have hx : x.kind ≠ .eof := by rcases hk with hk | hk <;> rw [hk] <;> simp
  simp only [Parse.parseObjectDestructure] at h
  rw [Parse.bind_eq (advance_past hR hs hx), Parse.bind_eq (Parse.budget_eq _), Parse.bind_ok] at h
  obtain ⟨p, s₁, hp, h⟩ := h
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hPrim, _, _⟩ := exprs_give T hCB _
  have gp := hPrim _ _ _ (hR.past hs (hR.more hs hx)) hT hp
  obtain ⟨_, h⟩ := pass_inv h
  rw [Parse.bind_ok] at h
  obtain ⟨ty, s₂, hty, h⟩ := h
  obtain ⟨hR₂, hK₂, _, _⟩ := readAnnotation_inv gp.ready (gp.kept.target_eq.trans hT) hty
  have hannot := (readAnnotation_summary gp.ready hty).weaken (show 0 ≤ 1 by decide)
  obtain ⟨w, r₂, hs₂⟩ := hR₂.cons
  rw [Parse.bind_eq (Parse.peek_eq hs₂)] at h
  obtain ⟨heq, h⟩ := pass_inv h
  have hwk : w.kind = .punct "=" := by simpa [Token.isPunct] using heq
  have hwne : w.kind ≠ .eof := by rw [hwk]; simp
  rw [Parse.bind_eq (Parse.discard_eq (advance_past hR₂ hs₂ hwne)),
    Parse.bind_eq (Parse.budget_eq _), Parse.bind_ok] at h
  obtain ⟨v, s₃, hv, h⟩ := h
  have gv := (exprs_give T hCB _).2.1 _ _ _ (hR₂.past hs₂ (hR₂.more hs₂ hwne))
    (hK₂.target_eq.trans (gp.kept.target_eq.trans hT)) hv
  obtain ⟨z, r₃, hs₃⟩ := gv.ready.cons
  rw [Parse.bind_eq (Parse.peek_eq hs₃)] at h
  obtain ⟨_, h⟩ := fail_inv h
  rw [Parse.bind_ok] at h
  obtain ⟨_, s₄, hend, h⟩ := h
  rw [Parse.bind_eq (Parse.spanFrom_eq _ _), Parse.pure_ok] at h
  obtain ⟨rfl, rfl⟩ := h
  have hkw : ScanSummary 1 false [x.kind] := by
    rcases hk with hk | hk
    · simpa [hk] using (ScanSummary.keyword "const").weaken (show 0 ≤ 1 by decide)
    · simpa [hk] using (ScanSummary.ident "let").weaken (show 0 ≤ 1 by decide)
  have heqscan : ScanSummary 1 false [w.kind] := by
    rw [hwk]
    exact ⟨fun _ _ _ => rfl, BracketBalanced.one (by simp)⟩
  have htotal := ((((PastSummary.tok hs hkw).trans gp.pastSummary).trans hannot).trans
    (PastSummary.tok hs₂ heqscan)).trans (gv.pastSummary.trans (endStatement_summary gv.ready hend))
  rcases hk with hk | hk <;>
    simpa [Stmt.blockWords, VarKind.word, Token.isKeyword, hk, hwk, keywordWord, identWord,
      punctWord, Expr.tokens, List.append_assoc] using htotal

theorem parseReturnType_summary {T : Edition} {s s' : ParseState} {ty : TypeExpr}
    (hR : Ready s) (hT : s.target = T) (h : Parse.parseReturnType s = .ok ty s') :
    PastSummary 0 s s' ty.tokens := by
  simp only [Parse.parseReturnType] at h
  rw [Parse.bind_eq (Parse.budget_eq _), Parse.bind_ok] at h
  obtain ⟨first, s₁, hp, h⟩ := h
  obtain ⟨_, hR₁, hK₁⟩ := (types_give T _).1 _ _ _ hR hT hp
  obtain ⟨_, hsk, _⟩ := (types_skel _).1 _ _ _ hR hp
  have hfirst := PastSummary.of_skel hsk first.scanSafe
  obtain ⟨next, rest, hs⟩ := hR₁.cons
  rw [Parse.bind_eq (Parse.peek_eq hs)] at h
  by_cases hi : (next.isIdent "is" && !next.newlineBefore) = true
  · rw [if_pos hi, Parse.pure_bind] at h
    split at h
    next sp name =>
      have hk : next.kind = .ident "is" := by
        simp only [Bool.and_eq_true] at hi
        simpa [Token.isIdent] using hi.1
      have hne : next.kind ≠ .eof := by rw [hk]; simp
      rw [Parse.bind_eq (Parse.discard_eq (advance_past hR₁ hs hne)),
        Parse.bind_eq (Parse.budget_eq _), Parse.bind_ok] at h
      obtain ⟨target, s₂, hpt, h⟩ := h
      obtain ⟨_, hskt, _⟩ := (types_skel _).1 _ _ _
        (hR₁.past hs (hR₁.more hs hne)) hpt
      have ht := PastSummary.of_skel hskt target.scanSafe
      have his := PastSummary.tok hs (by simpa [hk] using ScanSummary.ident "is")
      rw [Parse.bind_eq (Parse.spanFrom_eq _ _), Parse.pure_ok] at h
      obtain ⟨rfl, rfl⟩ := h
      simpa [TypeExpr.tokens, TypeExpr.words, joined, identWord, punctWord, hk] using
        hfirst.trans (his.trans ht)
    next => exact False.elim (Parse.failAt_ne_ok _ _ _ _ _ h)
  · rw [if_neg hi, Parse.pure_ok] at h
    obtain ⟨rfl, rfl⟩ := h
    exact hfirst

theorem localArrowRest_summary {T : Edition} {s s' : ParseState}
    {ps : List Param} {rt : Option TypeExpr} {first : Token} {r : List Token}
    (hR : Ready s) (hT : s.target = T) (hs : s.rest = first :: r)
    (hp : first.isPunct "(" = true)
    (h : Parse.localArrowRest s = .ok (some (ps, rt)) s') :
    ∃ src, s.rest = src ++ s'.rest ∧ ScanSummary 0 true (src.map (·.kind)) := by
  simp only [Parse.localArrowRest] at h
  rw [Parse.bind_ok] at h
  obtain ⟨params, s₁, hps, h⟩ := h
  obtain ⟨hR₁, hK₁, hsk, -⟩ := parseArrowParams_gives hR hT hs hps
  have hparams : ScanSafe 0 (arrowParams (first.isPunct "(") params).flatten := by
    simp only [hp, arrowParams]
    rw [enclose_params_flatten]
    exact (ScanSafe.tokPred.join (xs := params.map fun p => p.bindingWords.flatten)
      (fun x hx => by
        simp at hx
        obtain ⟨p, _, rfl⟩ := hx
        exact p.bindingWords_scanSafe)).enclose (.inl rfl) (.inl rfl)
  have hprefix := PastSummary.of_skel hsk hparams
  have tail : ∀ (rt' : Option TypeExpr) (s₂ : ParseState),
      Ready s₂ → PastSummary 0 s s₂
        ((arrowParams (first.isPunct "(") params).flatten ++ (typeAnnotation rt').flatten) →
      (Parse.expectPunct "=>" >>= fun arrow =>
        if arrow.newlineBefore = true then pure none else do
          let t ← Parse.peek
          if t.isPunct "{" = true then pure (some (params, rt')) else pure none) s₂ =
            .ok (some (ps, rt)) s' →
      ∃ src, s.rest = src ++ s'.rest ∧ ScanSummary 0 true (src.map (·.kind)) := by
    intro rt' s₂ hR₂ hprefix h
    rw [Parse.bind_ok] at h
    obtain ⟨arrow, s₃, harr, h⟩ := h
    obtain ⟨hk, r₃, hs₃, rfl, hR₃⟩ := expectPunct_inv hR₂ harr
    by_cases hn : arrow.newlineBefore = true
    · rw [if_pos hn] at h; simp at h
    rw [if_neg hn] at h
    obtain ⟨z, r₄, hs₄⟩ := hR₃.cons
    rw [Parse.bind_eq (Parse.peek_eq hs₄)] at h
    by_cases hb : z.isPunct "{" = true
    · rw [if_pos hb, Parse.pure_ok] at h
      obtain ⟨_, rfl⟩ := h
      obtain ⟨src, hit, hrest, hsource, _⟩ := hprefix
      refine ⟨src ++ [arrow], ?_, ?_⟩
      · simpa only [List.append_assoc, List.singleton_append] using
          hrest.trans (congrArg (List.append src) hs₃)
      · have harrow : ScanSummary 0 true [arrow.kind] := by
          simpa [hk] using
            (show ScanSummary 0 true [.punct "=>"] from
              ⟨fun _ _ _ => rfl, BracketBalanced.one (by simp)⟩)
        simpa only [List.map_append, List.map_cons, List.map_nil, Bool.or_true] using
          hsource.append harrow
    · rw [if_neg hb] at h; simp at h
  obtain ⟨z, r₂, hs₂⟩ := hR₁.cons
  rw [Parse.bind_eq (Parse.peek_eq hs₂)] at h
  by_cases hcol : z.isPunct ":" = true
  · have hzk : z.kind = .punct ":" := by simpa [Token.isPunct] using hcol
    have hzne : z.kind ≠ .eof := by rw [hzk]; simp
    rw [if_pos hcol, Parse.bind_eq (Parse.discard_eq (advance_past hR₁ hs₂ hzne)),
      Parse.bind_ok] at h
    obtain ⟨ty, s₃, hty, h⟩ := h
    have hR₂ := hR₁.past hs₂ (hR₁.more hs₂ hzne)
    have hT₁ := hK₁.target_eq.trans hT
    obtain ⟨_, hR₃, _⟩ := parseReturnType_gives hR₂ hT₁ hty
    have htysum := parseReturnType_summary hR₂ hT₁ hty
    have hcolon := PastSummary.tok hs₂ (by simpa [hzk] using ScanSummary.colon)
    rw [Parse.pure_bind] at h
    apply tail (some ty) s₃ hR₃ _ h
    simpa [typeAnnotation, TypeExpr.tokens, punctWord, List.append_assoc, hzk] using
      hprefix.trans (hcolon.trans htysum)
  · rw [if_neg hcol, Parse.pure_bind] at h
    apply tail none s₁ hR₁ _ h
    simpa [typeAnnotation] using hprefix

theorem localArrowHeadTry_summary {T : Edition} {s s' : ParseState}
    {name : String} {ps : List Param} {rt : Option TypeExpr} {x : Token} {r : List Token}
    (hR : Ready s) (hT : s.target = T) (hs : s.rest = x :: r) (hx : x.kind ≠ .eof)
    (h : Parse.localArrowHeadTry s = .ok (some (name, ps, rt)) s') :
    ∃ src, s.rest = src ++ s'.rest ∧ ScanSummary 0 true (src.map (·.kind)) := by
  simp only [Parse.localArrowHeadTry] at h
  rw [get_bind] at h
  by_cases hf : s.inFunction = true
  · rw [if_pos hf, Parse.pure_bind, Parse.bind_eq (advance_past hR hs hx)] at h
    have hR₁ := hR.past hs (hR.more hs hx)
    by_cases hk : x.isKeyword "const" = true
    · rw [if_pos hk, Parse.pure_bind, Parse.bind_ok] at h
      obtain ⟨name', s₂, hn, h⟩ := h
      obtain ⟨tn, r₂, htn, _, hsn, rfl, hR₂⟩ := readName_inv hR₁ hn
      obtain ⟨z, r₃, hs₃⟩ := hR₂.cons
      rw [Parse.bind_eq (Parse.peek_eq hs₃)] at h
      by_cases he : z.isPunct "=" = true
      · have hzk : z.kind = .punct "=" := by simpa [Token.isPunct] using he
        have hzne : z.kind ≠ .eof := by rw [hzk]; simp
        rw [if_pos he, Parse.pure_bind,
          Parse.bind_eq (Parse.discard_eq (advance_past hR₂ hs₃ hzne))] at h
        have hR₃ := hR₂.past hs₃ (hR₂.more hs₃ hzne)
        obtain ⟨y, r₄, hs₄⟩ := hR₃.cons
        rw [Parse.bind_eq (Parse.peek_eq hs₄),
          Parse.bind_eq (Parse.startsArrow_eq _)] at h
        split at h
        next hstart =>
          rw [Parse.pure_bind, Parse.bind_ok] at h
          obtain ⟨res, s₄, hrest, h⟩ := h
          cases res with
          | none => simp at h
          | some pair =>
            obtain ⟨params, ret⟩ := pair
            rw [Parse.pure_ok] at h
            obtain ⟨_, rfl⟩ := h
            have hp : y.isPunct "(" = true := by
              simp only [Bool.and_eq_true] at hstart
              exact hstart.1
            obtain ⟨src, hsrc, hscan⟩ := localArrowRest_summary hR₃ hT hs₄ hp hrest
            have hxk : x.kind = .keyword "const" := by simpa [Token.isKeyword] using hk
            refine ⟨x :: tn :: z :: src, ?_, ?_⟩
            · simpa only [List.cons_append] using
                hs.trans (congrArg (List.cons x)
                  (hsn.trans (congrArg (List.cons tn)
                    (hs₃.trans (congrArg (List.cons z) hsrc)))))
            · have heq : ScanSummary 0 false [.punct "="] :=
                ⟨fun _ _ _ => rfl, BracketBalanced.one (by simp)⟩
              simpa [hxk, htn, hzk] using
                (ScanSummary.keyword "const").append
                  ((ScanSummary.ident name').append (heq.append hscan))
        next => simp at h
      · rw [if_neg he] at h; simp at h
    · rw [if_neg hk] at h; simp at h
  · rw [if_neg hf] at h; simp at h

theorem parseDeclStatement_summary {T : Edition} {f : Nat} (hCB : GivesBlock T blk)
    (hBlk : GivesS T (Parse.parseBlock f)) (hTrace : TracesS 0 T (Parse.parseBlock f))
    {s s' : ParseState} {st : Stmt} {x : Token} {r : List Token}
    (hR : Ready s) (hT : s.target = T) (hs : s.rest = x :: r)
    (hk : x.kind = .keyword "const" ∨ x.kind = .ident "let")
    (h : Parse.parseDeclStatement blk (Parse.parseBlock f) x.span.start s = .ok st s') :
    PastSummary 1 s s' st.blockWords.flatten := by
  have hx : x.kind ≠ .eof := by rcases hk with hk | hk <;> rw [hk] <;> simp
  simp only [Parse.parseDeclStatement] at h
  rw [Parse.bind_ok] at h
  obtain ⟨res, s₁, hh, h⟩ := h
  simp only [Parse.localArrowHead] at hh
  cases res with
  | none =>
    have hs₁ : s₁ = s := by split at hh <;> simp_all
    subst hs₁
    rw [Parse.bind_ok] at h
    obtain ⟨d, s₂, hd, h⟩ := h
    have hsum := parseVarDecl_summary hCB hR hT hs hk hd
    rw [Parse.bind_eq (Parse.spanFrom_eq _ _), Parse.pure_ok] at h
    obtain ⟨rfl, rfl⟩ := h
    have hwords : ∀ (sp : Span) (decl : VarDecl), (Stmt.varDecl sp decl).blockWords = decl.words :=
      fun _ ⟨_, _, _, init⟩ => by cases init <;> simp [Stmt.blockWords, joinWordLines]
    rw [hwords]
    exact hsum
  | some head =>
    obtain ⟨name, ps, rt⟩ := head
    have htry : Parse.localArrowHeadTry s = .ok (some (name, ps, rt)) s₁ := by
      split at hh <;> simp_all
    obtain ⟨hR₁, hK₁, -⟩ := localArrowHeadTry_gives hR hT hs hx htry
    obtain ⟨headSrc, hhead, hheadScan⟩ := localArrowHeadTry_summary hR hT hs hx htry
    rw [Parse.bind_ok] at h
    obtain ⟨body, s₂, hb, h⟩ := h
    have gb := inFunctionBody_givesBlock hBlk hTrace _ _ _ hR₁
      (hK₁.target_eq.trans hT) hb
    obtain ⟨s₂', hb', hstate⟩ := inFunctionBody_inv hb
    have hR₁' : Ready { s₁ with inFunction := true, loopDepth := 0 } :=
      ⟨hR₁.1, hR₁.2.1, hR₁.2.2.1, hR₁.2.2.2⟩
    obtain ⟨bodySrc, hit, hbody, hbodyScan, -⟩ :=
      hTrace _ _ _ hR₁' (hK₁.target_eq.trans hT) hb'
    have hbodyRest : s₁.rest = bodySrc ++ s₂.rest := by
      simpa only [hstate] using hbody
    rw [Parse.bind_ok] at h
    obtain ⟨_, s₃, hend, h⟩ := h
    obtain ⟨endSrc, endHit, hendRest, hendScan, -⟩ := endStatement_summary gb.ready hend
    rw [Parse.bind_eq (Parse.spanFrom_eq _ _), Parse.pure_ok] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨printHit, hprint⟩ := Stmt.scanSafe (.funDecl _ name [] ps rt body)
    refine ⟨headSrc ++ bodySrc ++ endSrc, true, ?_, ?_, printHit, hprint, fun _ => rfl⟩
    · rw [hhead, hbodyRest, hendRest]
      simp only [List.append_assoc]
    · simpa only [List.map_append, Bool.true_or] using
        ((hheadScan.weaken (show 0 ≤ 1 by decide)).append
          (hbodyScan.weaken (show 0 ≤ 1 by decide))).append hendScan

theorem parseStatement_decl_traces {T : Edition} {f : Nat}
    (hCB : GivesBlock T (Parse.inFunctionBody (Parse.parseBlock f)))
    (hBlk : GivesS T (Parse.parseBlock f)) (hTrace : TracesS 0 T (Parse.parseBlock f))
    {s s' : ParseState} {st : Stmt} {x : Token} {r : List Token}
    (hR : Ready s) (hT : s.target = T) (hs : s.rest = x :: r)
    (hk : x.kind = .keyword "const" ∨ x.kind = .ident "let")
    (h : Parse.parseStatement (f + 1) s = .ok st s') :
    PastSummary 1 s s' st.blockWords.flatten := by
  simp only [Parse.parseStatement] at h
  rw [Parse.bind_eq (Parse.peek_eq hs)] at h
  have hkind := hk
  rcases hkind with hkind | hkind
  all_goals
    rw [hkind] at h
    simp only at h
    rw [Parse.bind_eq (Parse.peekAt_rest _ _)] at h
    by_cases hb : (s.rest[1]?.getD s.eof).isPunct "[" = true
    · rw [if_pos hb] at h
      exact parseDestructure_summary hCB hR hT hs hk hb h
    rw [if_neg hb, Parse.bind_eq (Parse.peekAt_rest _ _)] at h
    by_cases ho : (s.rest[1]?.getD s.eof).isPunct "{" = true
    · rw [if_pos ho] at h
      exact parseObjectDestructure_summary hCB hR hT hs hk h
    rw [if_neg ho] at h
    exact parseDeclStatement_summary hCB hBlk hTrace hR hT hs hk h

theorem typeParamStep_summary {s₀ s s' : ParseState} {a a' : Array String} {b : Bool}
    (hI : Ready s ∧ Kept s₀ s ∧
      ∃ src, s₀.rest = src ++ s.rest ∧ ScanSummary 1 false (src.map (·.kind)))
    (h : Parse.typeParamStep a s = .ok (a', b) s') :
    Ready s' ∧ Kept s₀ s' ∧
      ∃ src, s₀.rest = src ++ s'.rest ∧ ScanSummary 1 false (src.map (·.kind)) := by
  obtain ⟨hR, hK, src, hsrc, hscan⟩ := hI
  obtain ⟨x, r, hs⟩ := hR.cons
  simp only [Parse.typeParamStep] at h
  rw [Parse.bind_ok] at h
  obtain ⟨t, s₁, ht, h⟩ := h
  obtain ⟨rfl, hpast⟩ := advance_inv hR hs ht
  generalize hk : t.kind = k at h
  cases k with
  | ident name =>
    simp only at h
    have hx : t.kind ≠ .eof := by rw [hk]; simp
    obtain ⟨rfl, hR₁⟩ := hpast hx
    obtain ⟨_, h⟩ := fail_inv h
    obtain ⟨next, r₁, hs₁⟩ := hR₁.cons
    rw [Parse.bind_eq (Parse.peek_eq hs₁)] at h
    obtain ⟨_, h⟩ := fail_inv h
    obtain ⟨_, h⟩ := fail_inv h
    have hhead : ScanSummary 1 false ((src ++ [t]).map (·.kind)) := by
      simpa [hk] using hscan.append ((ScanSummary.ident name).weaken (by decide))
    have hrest : s₀.rest = (src ++ [t]) ++ (past s t r).rest := by
      rw [hsrc, hs]; simp
    by_cases hc : next.isPunct "," = true
    · have hnk : next.kind = .punct "," := by simpa [Token.isPunct] using hc
      have hn : next.kind ≠ .eof := by rw [hnk]; simp
      rw [if_neg (by simp [hc]), Parse.pure_bind,
        Parse.bind_eq (Parse.discard_eq (advance_past hR₁ hs₁ hn)),
        Parse.pure_ok] at h
      obtain ⟨_, rfl⟩ := h
      exact ⟨hR₁.past hs₁ (hR₁.more hs₁ hn), hK.trans ((Kept.past _ _ _).trans (Kept.past _ _ _)),
        (src ++ [t]) ++ [next], by rw [hrest, hs₁]; simp,
        by simpa [hnk] using hhead.append (ScanSummary.comma.weaken (by decide))⟩
    · rw [if_pos (by simp [hc]), Parse.pure_ok] at h
      obtain ⟨_, rfl⟩ := h
      exact ⟨hR₁, hK.trans (Kept.past _ _ _), src ++ [t], hrest, hhead⟩
  | _ => simp at h

theorem parseTypeParams_summary {s s' : ParseState} {tps : List String}
    (hR : Ready s) (h : Parse.parseTypeParams s = .ok tps s') :
    PastSummary 1 s s' (typeParamWords tps).flatten := by
  obtain ⟨x, r, hs⟩ := hR.cons
  simp only [Parse.parseTypeParams] at h
  rw [Parse.bind_eq (Parse.peek_eq hs)] at h
  by_cases hc : x.isPunct "<" = true
  · have hk : x.kind = .punct "<" := by simpa [Token.isPunct] using hc
    have hx : x.kind ≠ .eof := by rw [hk]; simp
    rw [if_pos hc, Parse.pure_bind,
      Parse.bind_eq (Parse.discard_eq (advance_past hR hs hx)),
      Parse.bind_eq (Parse.budget_eq _), Parse.bind_ok] at h
    obtain ⟨names, s₂, hit, h⟩ := h
    obtain ⟨hR₂, _, src, hsrc, hscan⟩ := (iterate_inv
      (I := fun _ st => Ready st ∧ Kept (past s x r) st ∧
        ∃ src, (past s x r).rest = src ++ st.rest ∧ ScanSummary 1 false (src.map (·.kind)))
      (fun _ _ _ _ _ hI hst => typeParamStep_summary hI hst) _ #[] _ names s₂
      ⟨hR.past hs (hR.more hs hx), Kept.refl _, [], rfl, ScanSummary.nil 1⟩ hit).1
    rw [Parse.bind_ok] at h
    obtain ⟨gt, s₃, hgt, h⟩ := h
    obtain ⟨hgk, r₃, hs₃, rfl, _⟩ := expectPunct_inv hR₂ hgt
    rw [Parse.pure_ok] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨ph, hp⟩ := ScanSafe.tokPred.typeParams names.toList
    refine ⟨x :: src ++ [gt], true, ?_, ?_, ph, hp, fun _ => rfl⟩
    · rw [hs, show r = src ++ s₂.rest from hsrc, hs₃]; simp
    · simpa [hk, hgk] using
        ((ScanSummary.less.weaken (show 0 ≤ 1 by decide)).append hscan).append
          (ScanSummary.greater.weaken (show 0 ≤ 1 by decide))
  · rw [if_neg hc, Parse.pure_ok] at h
    obtain ⟨rfl, rfl⟩ := h
    exact PastSummary.refl 1 s

theorem parseSignature_summary {T : Edition} {s s' : ParseState} {name : String}
    {tps : List String} {ps : List Param} {rt : Option TypeExpr}
    {x : Token} {r : List Token} (hR : Ready s) (hT : s.target = T)
    (hs : s.rest = x :: r) (hk : x.kind = .keyword "function")
    (h : Parse.parseSignature s = .ok (name, tps, ps, rt) s') :
    PastSummary 1 s s'
      ([keywordWord "function", identWord name] ++ typeParamWords tps ++
        enclose "(" ")" (ps.map Param.words) ++ typeAnnotation rt).flatten := by
  have hx : x.kind ≠ .eof := by rw [hk]; simp
  simp only [Parse.parseSignature] at h
  rw [Parse.bind_eq (Parse.discard_eq (advance_past hR hs hx))] at h
  have hR₁ := hR.past hs (hR.more hs hx)
  rw [Parse.bind_eq (peek_eq' _)] at h
  obtain ⟨_, h⟩ := fail_inv h
  rw [Parse.bind_ok] at h
  obtain ⟨nm, s₂, hn, h⟩ := h
  obtain ⟨tn, r₂, htn, _, hsn, rfl, hR₂⟩ := readName_inv hR₁ hn
  rw [Parse.bind_ok] at h
  obtain ⟨tps', s₂', htp, h⟩ := h
  obtain ⟨hR₂', hK₂', -⟩ := parseTypeParams_wf hR₂ hT htp
  have htpSum := parseTypeParams_summary hR₂ htp
  rw [Parse.bind_ok] at h
  obtain ⟨lp, s₃, hlp, h⟩ := h
  obtain ⟨hlk, r₃, hsl, rfl, hR₃⟩ := expectPunct_inv hR₂' hlp
  rw [Parse.bind_eq (Parse.budget_eq _), Parse.bind_ok] at h
  obtain ⟨params, s₄, hps, h⟩ := h
  have hItem : GivesItem T (fun _ : Param => true) (fun p => p.words.flatten)
      (fun _ _ => true) (Parse.parseParam true false) := by
    intro st p st' hReady hTarget hp
    obtain ⟨hReady', hKept, -⟩ := parseParam_wf st p st' hReady hTarget hp
    obtain ⟨hSkel, hObs⟩ := parseParam_skel hReady hp
    exact ⟨hReady', hKept, hSkel, rfl, hObs, fun _ _ => rfl⟩
  have hL := list_inv hItem (fun _ _ _ h => by
    simp only [Parse.pure_ok] at h; exact h.2.symm) hR₃ (hK₂'.target_eq.trans hT) hps
  rw [Parse.bind_ok] at h
  obtain ⟨rp, s₅, hrp, h⟩ := h
  obtain ⟨hR₅, hK₅', ⟨src, hrest, hsk, _⟩, -⟩ :=
    bracketed hsl hlk (.inl rfl) (.inl rfl) hL hrp
  have hparSkel : PastSkel s₂' s₅ (skel (enclose "(" ")" (params.toList.map Param.words)).flatten) := by
    refine ⟨src, hrest, ?_⟩
    simpa [enclose, punctWord, separated_flatten, List.map_map, Function.comp_def] using hsk
  have hpar := PastSummary.of_skel hparSkel (ScanSafe.tokPred.params params.toList)
  have hhead := ((((PastSummary.tok hs
    (by simpa [hk] using (ScanSummary.keyword "function").weaken (show 0 ≤ 1 by decide))).trans
      (PastSummary.tok hsn
        (by simpa [htn] using (ScanSummary.ident nm).weaken (show 0 ≤ 1 by decide)))).trans
          htpSum).trans hpar)
  have hK₅ : Kept s s₅ :=
    (Kept.past _ _ _).trans ((Kept.past _ _ _).trans
      (hK₂'.trans ((Kept.past _ _ _).trans hK₅')))
  have tail : ∀ (ret : Option TypeExpr) (st : ParseState),
      Ready st →
      PastSummary 1 s st
        ([keywordWord "function", identWord nm] ++ typeParamWords tps' ++
          enclose "(" ")" (params.toList.map Param.words) ++ typeAnnotation ret).flatten →
      (Parse.peek >>= fun t =>
        if t.isPunct "{" = true then pure PUnit.unit >>= fun _ =>
          pure (nm, tps', params.toList, ret)
        else Parse.unexpected (A := PUnit) t
          (if t.isIdent "is" = true then
            "'{' (type guards are not supported: the tag test and call-site narrowing must be checked)"
            else "'{' (a function needs a body)") >>= fun _ =>
        pure (nm, tps', params.toList, ret)) st = .ok (name, tps, ps, rt) s' →
      PastSummary 1 s s'
        ([keywordWord "function", identWord name] ++ typeParamWords tps ++
          enclose "(" ")" (ps.map Param.words) ++ typeAnnotation rt).flatten := by
    intro ret st _ hsum h
    rw [Parse.bind_eq (peek_eq' _)] at h
    obtain ⟨_, h⟩ := pass_err (unexpected_refuses _ _) h
    simp only [Parse.pure_ok, Prod.mk.injEq] at h
    obtain ⟨⟨rfl, rfl, rfl, rfl⟩, rfl⟩ := h
    exact hsum
  obtain ⟨z, r₆, hs₆⟩ := hR₅.cons
  rw [Parse.bind_eq (Parse.peek_eq hs₆)] at h
  by_cases hc : z.isPunct ":" = true
  · have hzk : z.kind = .punct ":" := by simpa [Token.isPunct] using hc
    have hzne : z.kind ≠ .eof := by rw [hzk]; simp
    rw [if_pos hc, Parse.bind_eq (Parse.discard_eq (advance_past hR₅ hs₆ hzne)),
      Parse.bind_ok] at h
    obtain ⟨ty, s₆, hty, h⟩ := h
    have hReady := hR₅.past hs₆ (hR₅.more hs₆ hzne)
    obtain ⟨_, hR₆, -⟩ := parseReturnType_gives hReady (hK₅.target_eq.trans hT) hty
    have htySum := (parseReturnType_summary hReady (hK₅.target_eq.trans hT) hty).weaken
      (show 0 ≤ 1 by decide)
    have hcol := PastSummary.tok hs₆
      (by simpa [hzk] using ScanSummary.colon.weaken (show 0 ≤ 1 by decide))
    rw [Parse.pure_bind] at h
    apply tail (some ty) s₆ hR₆ ?_ h
    simpa [List.flatten_append, keywordWord, identWord, hk, htn, hzk, typeAnnotation,
      TypeExpr.tokens, punctWord, List.append_assoc] using hhead.trans (hcol.trans htySum)
  · rw [if_neg hc, Parse.pure_bind] at h
    apply tail none s₅ hR₅ ?_ h
    simpa [List.flatten_append, keywordWord, identWord, hk, htn, typeAnnotation,
      List.append_assoc] using hhead

theorem parseLocalFunction_summary {T : Edition} {f : Nat}
    (hTrace : TracesS 0 T (Parse.parseBlock f))
    {s s' : ParseState} {st : Stmt} {x : Token} {r : List Token}
    (hR : Ready s) (hT : s.target = T) (hs : s.rest = x :: r)
    (hk : x.kind = .keyword "function")
    (h : Parse.parseLocalFunction (Parse.parseBlock f) s = .ok st s') :
    PastSummary 1 s s' st.blockWords.flatten := by
  simp only [Parse.parseLocalFunction] at h
  rw [Parse.bind_eq (Parse.peek_eq hs), get_bind] at h
  obtain ⟨_, h⟩ := pass_inv h
  rw [Parse.bind_ok] at h
  obtain ⟨⟨name, tps, ps, rt⟩, s₁, hsig, h⟩ := h
  obtain ⟨hR₁, hK₁, -⟩ := parseSignature_gives hR hT hsig
  have hsigSum := parseSignature_summary hR hT hs hk hsig
  rw [Parse.bind_ok] at h
  obtain ⟨body, s₂, hb, h⟩ := h
  obtain ⟨s₂', hb', hstate⟩ := inFunctionBody_inv hb
  have hR₁' : Ready { s₁ with inFunction := true, loopDepth := 0 } :=
    ⟨hR₁.1, hR₁.2.1, hR₁.2.2.1, hR₁.2.2.2⟩
  have hbody := hTrace _ _ _ hR₁' (hK₁.target_eq.trans hT) hb'
  have hbodySum : PastSummary 0 s₁ s₂ body.blockWords.flatten := by
    simpa only [PastSummary, hstate] using hbody
  rw [Parse.bind_eq (Parse.spanFrom_eq _ _), Parse.pure_ok] at h
  obtain ⟨rfl, rfl⟩ := h
  simpa [Stmt.blockWords, List.flatten_append, callbackGap_flatten, List.append_assoc] using
    hsigSum.trans (hbodySum.weaken (show 0 ≤ 1 by decide))

theorem forInit_summary {T : Edition} (hCB : GivesBlock T blk)
    {s s' : ParseState} {i : Option VarDecl} (hR : Ready s) (hT : s.target = T)
    (h : Parse.unlessPunct ";" (Parse.parseForDeclaration blk) s = .ok i s') :
    PastSummary 1 s s' (match i with
      | none => []
      | some d => ([d.kind.word, identWord d.name] ++ typeAnnotation d.type ++
          (match d.init with | some e => punctWord "=" :: e.words | none => [])).flatten) := by
  simp only [Parse.unlessPunct] at h
  rw [Parse.bind_eq (peek_eq' _)] at h
  split at h
  · rw [Parse.pure_ok] at h
    obtain ⟨rfl, rfl⟩ := h
    exact PastSummary.refl 1 s
  · rw [Parse.pure_bind, Parse.bind_ok] at h
    obtain ⟨d, s₁, hd, h⟩ := h
    rw [Parse.pure_ok] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨x, r, hs⟩ := hR.cons
    simp only [Parse.parseForDeclaration] at hd
    rw [Parse.bind_eq (Parse.peek_eq hs)] at hd
    obtain ⟨hk, hd⟩ := pass_inv hd
    have hkind : x.kind = .keyword "const" ∨ x.kind = .ident "let" := by
      simpa only [Bool.or_eq_true, Token.isKeyword, Token.isIdent, beq_iff_eq] using hk
    rw [Parse.bind_ok] at hd
    obtain ⟨d', s₂, hdecl, hd⟩ := hd
    obtain ⟨_, hd⟩ := fail_inv hd
    rw [Parse.pure_ok] at hd
    obtain ⟨rfl, rfl⟩ := hd
    exact parseDeclaration_summary hCB hR hT hs hkind hdecl

theorem forPart_summary {T : Edition} (hCB : GivesBlock T blk)
    {stop : String} {s s' : ParseState} {e : Option Expr}
    (hR : Ready s) (hT : s.target = T)
    (h : Parse.unlessPunct stop (do Parse.parseExpression blk (← Parse.budget)) s = .ok e s') :
    PastSummary 1 s s' (e.elim [] Expr.tokens) := by
  simp only [Parse.unlessPunct] at h
  rw [Parse.bind_eq (peek_eq' _)] at h
  split at h
  · rw [Parse.pure_ok] at h
    obtain ⟨rfl, rfl⟩ := h
    exact PastSummary.refl 1 s
  · rw [Parse.pure_bind, Parse.bind_ok] at h
    obtain ⟨value, s₁, he, h⟩ := h
    rw [Parse.bind_eq (Parse.budget_eq _)] at he
    rw [Parse.pure_ok] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ((exprs_give T hCB _).1 _ _ _ hR hT he).pastSummary

theorem parseFor_summary {T : Edition} {f : Nat}
    (hCB : GivesBlock T (Parse.inFunctionBody (Parse.parseBlock f)))
    (hTrace : TracesS 1 T (Parse.parseBranch f))
    {s s' : ParseState} {st : Stmt} {x : Token} {r : List Token}
    (hR : Ready s) (hT : s.target = T) (hs : s.rest = x :: r)
    (hk : x.kind = .keyword "for")
    (h : Parse.parseFor (f + 1) s = .ok st s') :
    PastSummary 1 s s' st.blockWords.flatten := by
  have hx : x.kind ≠ .eof := by rw [hk]; simp
  simp only [Parse.parseFor] at h
  rw [Parse.bind_eq (advance_past hR hs hx)] at h
  have hR₁ := hR.past hs (hR.more hs hx)
  rw [Parse.bind_ok] at h
  obtain ⟨lp, s₂, hlp, h⟩ := h
  obtain ⟨hlk, r₂, hsl, rfl, hR₂⟩ := expectPunct_inv hR₁ hlp
  rw [Parse.bind_ok] at h
  obtain ⟨init, s₃, hinit, h⟩ := h
  obtain ⟨hR₃, hK₃, -⟩ := forInit_inv hCB hR₂ hT hinit
  have hi := forInit_summary hCB hR₂ hT hinit
  rw [Parse.bind_ok] at h
  obtain ⟨sm, s₄, hsm, h⟩ := h
  obtain ⟨hsmk, r₄, hs₄, rfl, hR₄⟩ := expectPunct_inv hR₃ hsm
  have hK₄ : Kept s (past s₃ sm r₄) :=
    (Kept.past _ _ _).trans ((Kept.past _ _ _).trans (hK₃.trans (Kept.past _ _ _)))
  rw [Parse.bind_ok] at h
  obtain ⟨test, s₅, htest, h⟩ := h
  obtain ⟨hR₅, hK₅, -⟩ := forPart_inv hCB (.inl rfl) hR₄ (hK₄.target_eq.trans hT) htest
  have ht := forPart_summary hCB hR₄ (hK₄.target_eq.trans hT) htest
  rw [Parse.bind_ok] at h
  obtain ⟨sm₂, s₆, hsm₂, h⟩ := h
  obtain ⟨hsmk₂, r₆, hs₆, rfl, hR₆⟩ := expectPunct_inv hR₅ hsm₂
  have hK₆ : Kept s (past s₅ sm₂ r₆) := hK₄.trans (hK₅.trans (Kept.past _ _ _))
  rw [Parse.bind_ok] at h
  obtain ⟨update, s₇, hupdate, h⟩ := h
  obtain ⟨hR₇, hK₇, -⟩ := forPart_inv hCB (.inr rfl) hR₆ (hK₆.target_eq.trans hT) hupdate
  have hu := forPart_summary hCB hR₆ (hK₆.target_eq.trans hT) hupdate
  rw [Parse.bind_ok] at h
  obtain ⟨rp, s₈, hrp, h⟩ := h
  obtain ⟨hrk, r₈, hs₈, rfl, hR₈⟩ := expectPunct_inv hR₇ hrp
  have hK₈ : Kept s (past s₇ rp r₈) := hK₆.trans (hK₇.trans (Kept.past _ _ _))
  rw [Parse.bind_ok] at h
  obtain ⟨body, s₉, hb, h⟩ := h
  have hbody := withLoop_traces hTrace _ _ _ hR₈ (hK₈.target_eq.trans hT) hb
  rw [Parse.bind_eq (Parse.spanFrom_eq _ _), Parse.pure_ok] at h
  obtain ⟨rfl, rfl⟩ := h
  have hsemi := PastSummary.tok hs₄ (by simpa [hsmk] using ScanSummary.semicolon)
  have hsemi₂ := PastSummary.tok hs₆ (by simpa [hsmk₂] using ScanSummary.semicolon)
  have hinner := (((hi.trans hsemi).trans ht).trans hsemi₂).trans hu
  have hparen := hinner.enclosed hsl hs₈ (.inl hlk) (.inl hrk)
  have hfor := PastSummary.tok hs
    (by simpa [hk] using (ScanSummary.keyword "for").weaken (show 0 ≤ 1 by decide))
  have hsum := (hfor.trans (hparen.weaken (show 0 ≤ 1 by decide))).trans hbody
  cases init with
  | none =>
    cases test <;> cases update <;>
      simpa [Stmt.blockWords, keywordWord, punctWord, Expr.tokens, lineBreak,
        hk, hlk, hrk, hsmk, hsmk₂, List.append_assoc] using hsum
  | some d =>
    obtain ⟨kind, name, ty, value⟩ := d
    cases value <;> cases test <;> cases update <;>
      simpa [Stmt.blockWords, keywordWord, punctWord, Expr.tokens, lineBreak,
        List.flatten_append, hk, hlk, hrk, hsmk, hsmk₂, List.append_assoc] using hsum

theorem forOfTail_summary {T : Edition} {f : Nat}
    (hCB : GivesBlock T blk) (hTrace : TracesS 1 T (Parse.parseBranch f))
    {s₀ s₁ s s' : ParseState} {x lp : Token} {r rlp : List Token}
    {headWords : List TokenKind} {make : Span → Expr → Stmt → Stmt} {start : Pos} {st : Stmt}
    (hR : Ready s) (hT : s.target = T)
    (hs : s₀.rest = x :: r) (hk : x.kind = .keyword "for")
    (hsl : s₁.rest = lp :: rlp) (hlk : lp.kind = .punct "(")
    (hbetween : s₁ = past s₀ x r)
    (hprefix : PastSummary 1 (past s₁ lp rlp) s headWords)
    (hwords : ∀ sp it body, (make sp it body).blockWords.flatten =
      .keyword "for" :: .punct "(" :: headWords ++ .ident "of" :: it.tokens ++
        .punct ")" :: body.blockWords.flatten)
    (h : (do
      let t ← Parse.peek
      unless t.isIdent "of" do Parse.failAt t "'for … in' loops are not supported"
      discard Parse.advance
      let it ← Parse.parseAssign blk (← Parse.budget)
      let _ ← Parse.expectPunct ")"
      let body ← Parse.withLoop (Parse.parseBranch f)
      pure (make (← Parse.spanFrom start) it body)) s = .ok st s') :
    PastSummary 1 s₀ s' st.blockWords.flatten := by
  obtain ⟨o, ro, hso⟩ := hR.cons
  rw [Parse.bind_eq (Parse.peek_eq hso)] at h
  obtain ⟨hof, h⟩ := pass_inv h
  dsimp only at h
  have hok : o.kind = .ident "of" := by simpa [Token.isIdent] using hof
  have hone : o.kind ≠ .eof := by rw [hok]; simp
  rw [Parse.bind_eq (Parse.discard_eq (advance_past hR hso hone)),
    Parse.bind_eq (Parse.budget_eq _), Parse.bind_ok] at h
  obtain ⟨it, s₂, hit, h⟩ := h
  have git := (exprs_give T hCB _).2.1 _ _ _
    (hR.past hso (hR.more hso hone)) hT hit
  rw [Parse.bind_ok] at h
  obtain ⟨rp, s₃, hrp, h⟩ := h
  obtain ⟨hrk, r₃, hs₃, rfl, hR₃⟩ := expectPunct_inv git.ready hrp
  rw [Parse.bind_ok] at h
  obtain ⟨body, s₄, hb, h⟩ := h
  have hbody := withLoop_traces hTrace _ _ _ hR₃ (git.kept.target_eq.trans hT) hb
  rw [Parse.bind_eq (Parse.spanFrom_eq _ _), Parse.pure_ok] at h
  obtain ⟨rfl, rfl⟩ := h
  have ho := PastSummary.tok hso
    (by simpa [hok] using (ScanSummary.ident "of").weaken (show 0 ≤ 1 by decide))
  have hparen := ((hprefix.trans ho).trans git.pastSummary).enclosed hsl hs₃
    (.inl hlk) (.inl hrk)
  have hfor := PastSummary.tok hs
    (by simpa [hk] using (ScanSummary.keyword "for").weaken (show 0 ≤ 1 by decide))
  subst s₁
  rw [hwords]
  simpa [hk, hlk, hrk, hok, List.append_assoc] using
    (hfor.trans (hparen.weaken (show 0 ≤ 1 by decide))).trans hbody

theorem parseForOf_summary {T : Edition} {f : Nat}
    (hCB : GivesBlock T (Parse.inFunctionBody (Parse.parseBlock f)))
    (hTrace : TracesS 1 T (Parse.parseBranch f))
    {s s' : ParseState} {st : Stmt} {x : Token} {r : List Token}
    (hR : Ready s) (hT : s.target = T) (hs : s.rest = x :: r)
    (hk : x.kind = .keyword "for")
    (h : Parse.parseForOf (f + 1) s = .ok st s') :
    PastSummary 1 s s' st.blockWords.flatten := by
  have hx : x.kind ≠ .eof := by rw [hk]; simp
  simp only [Parse.parseForOf] at h
  rw [Parse.bind_eq (advance_past hR hs hx)] at h
  have hR₁ := hR.past hs (hR.more hs hx)
  rw [Parse.bind_eq (peek_eq' _)] at h
  obtain ⟨_, h⟩ := fail_inv h
  rw [Parse.bind_ok] at h
  obtain ⟨lp, s₂, hlp, h⟩ := h
  obtain ⟨hlk, r₂, hsl, rfl, hR₂⟩ := expectPunct_inv hR₁ hlp
  obtain ⟨kw, r₃, hs₃⟩ := hR₂.cons
  rw [Parse.bind_eq (Parse.peek_eq hs₃)] at h
  have choose : ∀ (kind : VarKind),
      [kw.kind] = kind.word →
      ((do
        discard Parse.advance
        let t ← Parse.peek
        if t.isPunct "[" then
          Parse.parseForOfPattern (Parse.inFunctionBody (Parse.parseBlock f)) (Parse.parseBranch f)
            x.span.start kind
        else do
          if t.isPunct "{" then Parse.failAt t "object destructuring is not supported"
          let name ← Parse.readName
          let t ← Parse.peek
          unless t.isIdent "of" do Parse.failAt t "'for … in' loops are not supported"
          discard Parse.advance
          let it ← Parse.parseAssign (Parse.inFunctionBody (Parse.parseBlock f)) (← Parse.budget)
          let _ ← Parse.expectPunct ")"
          let body ← Parse.withLoop (Parse.parseBranch f)
          pure (.forOfStmt (← Parse.spanFrom x.span.start) kind name it body)) (past (past s x r) lp r₂) =
            .ok st s') →
      PastSummary 1 s s' st.blockWords.flatten := by
    intro kind hkind h
    have hkne : kw.kind ≠ .eof := by
      cases kind <;>
        simp only [VarKind.word, keywordWord, identWord, List.cons.injEq, and_true] at hkind
      all_goals rw [hkind]; simp
    have hkwScan : ScanSummary 1 false [kw.kind] := by
      cases kind <;>
        simp only [VarKind.word, keywordWord, identWord, List.cons.injEq, and_true] at hkind
      · simpa [hkind] using (ScanSummary.keyword "const").weaken (show 0 ≤ 1 by decide)
      · simpa [hkind] using (ScanSummary.ident "let").weaken (show 0 ≤ 1 by decide)
    have hkw : PastSummary 1 (past (past s x r) lp r₂)
        (past (past (past s x r) lp r₂) kw r₃) kind.word := by
      rw [← hkind]
      exact PastSummary.tok hs₃ hkwScan
    rw [Parse.bind_eq (Parse.discard_eq (advance_past hR₂ hs₃ hkne))] at h
    have hR₃ := hR₂.past hs₃ (hR₂.more hs₃ hkne)
    obtain ⟨z, r₄, hs₄⟩ := hR₃.cons
    rw [Parse.bind_eq (Parse.peek_eq hs₄)] at h
    by_cases hb : z.isPunct "[" = true
    · rw [if_pos hb] at h
      simp only [Parse.parseForOfPattern] at h
      rw [Parse.bind_ok] at h
      obtain ⟨pat, s₄, hp, h⟩ := h
      obtain ⟨hR₄, hK₄, -⟩ := readPattern_inv hR₃ hT hp
      have hzk : z.kind = .punct "[" := by simpa [Token.isPunct] using hb
      have hpskel : skel pat.words.flatten = [.punct "[", .punct "]"] := by
        obtain ⟨inner, hin, hik⟩ := pat.words_inner
        have hq : skel inner = [] := by
          simp only [skel, List.filter_eq_nil_iff]
          intro k hk
          rcases hik k hk with rfl | rfl | ⟨n, rfl⟩ <;> simp [skelKind]
        rw [hin]
        rw [show TokenKind.punct "[" :: (inner ++ [.punct "]"]) =
          [.punct "["] ++ inner ++ [.punct "]"] by simp, skel_append, skel_append, hq]
        rfl
      have hpat := PastSummary.of_skel
        ((readPattern_skel hR₃ hs₄ hzk hp).of_eq hpskel.symm) pat.scanSafe
      have hhead := hkw.trans hpat
      have htail := h
      rw [Parse.bind_eq (peek_eq' _)] at htail
      obtain ⟨hof, _⟩ := pass_inv htail
      have heq : (do
          let t ← Parse.peek
          unless t.isIdent "of" do Parse.failAt t "'for … in' loops are not supported"
          discard Parse.advance
          let it ← Parse.parseAssign (Parse.inFunctionBody (Parse.parseBlock f)) (← Parse.budget)
          let _ ← Parse.expectPunct ")"
          let body ← Parse.withLoop (Parse.parseBranch f)
          pure (Stmt.forOfPattern (← Parse.spanFrom x.span.start) kind pat it body)) s₄ = .ok st s' := by
        rw [Parse.bind_eq (peek_eq' _), if_pos hof, Parse.pure_bind]
        rw [Parse.bind_eq (peek_eq' _), if_pos hof, Parse.pure_bind] at h
        exact h
      apply forOfTail_summary (make := fun sp it body => .forOfPattern sp kind pat it body)
        hCB hTrace hR₄ (hK₄.target_eq.trans hT)
        hs hk hsl hlk rfl hhead ?_ heq
      intro sp it body
      simp [Stmt.blockWords, keywordWord, punctWord, identWord, Expr.tokens,
        List.append_assoc]
    · rw [if_neg hb] at h
      obtain ⟨_, h⟩ := fail_inv h
      rw [Parse.bind_ok] at h
      obtain ⟨name, s₄, hn, h⟩ := h
      obtain ⟨tn, rn, htn, _, hsn, rfl, hR₄⟩ := readName_inv hR₃ hn
      have hnSum := PastSummary.tok hsn
        (by simpa [htn] using (ScanSummary.ident name).weaken (show 0 ≤ 1 by decide))
      apply forOfTail_summary (make := fun sp it body => .forOfStmt sp kind name it body)
        hCB hTrace hR₄ hT hs hk hsl hlk rfl
        (hkw.trans hnSum) ?_ h
      intro sp it body
      simp [Stmt.blockWords, keywordWord, punctWord, identWord, Expr.tokens,
        htn, List.append_assoc]
  by_cases hc : kw.isKeyword "const" = true
  · rw [if_pos hc, Parse.pure_bind] at h
    apply choose .const (by simpa [Token.isKeyword, VarKind.word, keywordWord] using hc) h
  · rw [if_neg hc] at h
    by_cases hl : kw.isIdent "let" = true
    · rw [if_pos hl, Parse.pure_bind] at h
      apply choose .«let» (by simpa [Token.isIdent, VarKind.word, identWord] using hl) h
    · rw [if_neg hl] at h
      exact absurd h (failAt_bind_ne_ok _ _ _ _ _ _)

theorem parseClauseBreak_summary {s s' : ParseState} {st : Stmt} {x : Token} {r : List Token}
    (hR : Ready s) (hs : s.rest = x :: r) (hk : x.kind = .keyword "break")
    (h : Parse.parseClauseBreak s = .ok st s') :
    PastSummary 1 s s' st.blockWords.flatten := by
  have hx : x.kind ≠ .eof := by rw [hk]; simp
  simp only [Parse.parseClauseBreak] at h
  rw [Parse.bind_eq (advance_past hR hs hx), Parse.bind_eq (peek_eq' _)] at h
  obtain ⟨_, h⟩ := fail_inv h
  rw [Parse.bind_ok] at h
  obtain ⟨_, s₂, hend, h⟩ := h
  have hsum := endStatement_summary (hR.past hs (hR.more hs hx)) hend
  rw [Parse.bind_eq (Parse.spanFrom_eq _ _), Parse.pure_ok] at h
  obtain ⟨rfl, rfl⟩ := h
  have hkw := PastSummary.tok hs
    (by simpa [hk] using (ScanSummary.keyword "break").weaken (show 0 ≤ 1 by decide))
  simpa [Stmt.blockWords, keywordWord, punctWord, hk] using hkw.trans hsum

theorem clauseStep_summary {T : Edition} {p : ParseM Stmt}
    (hp : GivesS T p) (ht : TracesS 1 T p) {s₀ : ParseState} {items items' : Array Stmt}
    {b : Bool} {s s' : ParseState} (hT : s₀.target = T)
    (hI : Ready s ∧ Kept s₀ s ∧
      PastSummary 1 s₀ s (Stmt.blockWordsOf items.toList).flatten)
    (h : Parse.clauseStep p items s = .ok (items', b) s') :
    Ready s' ∧ Kept s₀ s' ∧
      PastSummary 1 s₀ s' (Stmt.blockWordsOf items'.toList).flatten := by
  obtain ⟨hR, hK, hsum⟩ := hI
  obtain ⟨x, r, hs⟩ := hR.cons
  simp only [Parse.clauseStep] at h
  rw [Parse.bind_eq (Parse.peek_eq hs)] at h
  by_cases hc : (x.isPunct "}" || x.isKeyword "case" || x.isKeyword "default") = true
  · rw [if_pos hc, Parse.pure_ok] at h
    obtain ⟨heq, rfl⟩ := h
    cases heq
    exact ⟨hR, hK, hsum⟩
  rw [if_neg hc, Parse.pure_bind] at h
  by_cases he : x.isEof = true
  · rw [if_pos he] at h
    exact absurd h (unexpected_bind_ne_ok _ _ _ _ _ _)
  rw [if_neg he, Parse.pure_bind] at h
  by_cases hb : x.isKeyword "break" = true
  · rw [if_pos hb, Parse.bind_ok] at h
    obtain ⟨y, s₁, hy, h⟩ := h
    have hk : x.kind = .keyword "break" := by simpa [Token.isKeyword] using hb
    have hx : x.kind ≠ .eof := by rw [hk]; simp
    obtain ⟨hR₁, hK₁, -⟩ := parseClauseBreak_inv hR hs hx hy
    have hys := parseClauseBreak_summary hR hs hk hy
    rw [Parse.pure_ok] at h
    obtain ⟨heq, rfl⟩ := h
    cases heq
    refine ⟨hR₁, hK.trans hK₁, ?_⟩
    simpa [Stmt.blockWordsOf_append, Stmt.blockWordsOf, List.flatten_append, lineBreak]
      using hsum.trans hys
  · rw [if_neg hb, Parse.pure_bind, Parse.bind_ok] at h
    obtain ⟨y, s₁, hy, h⟩ := h
    obtain ⟨hR₁, hK₁, -⟩ := hp _ _ _ hR (hK.target_eq.trans hT) hy
    have hys := ht _ _ _ hR (hK.target_eq.trans hT) hy
    rw [Parse.pure_ok] at h
    obtain ⟨heq, rfl⟩ := h
    cases heq
    refine ⟨hR₁, hK.trans hK₁, ?_⟩
    simpa [Stmt.blockWordsOf_append, Stmt.blockWordsOf, List.flatten_append, lineBreak]
      using hsum.trans hys

theorem clauseTail_summary {T : Edition} {f : Nat}
    (hS : GivesS T (Parse.parseStatement f)) (hTrace : TracesS 1 T (Parse.parseStatement f))
    {s s' : ParseState} {test : Option Expr} {c : Option Expr × List Stmt}
    (hR : Ready s) (hT : s.target = T)
    (h : (Parse.expectPunct ":" >>= fun _ => Parse.budget >>= fun b =>
      Parse.iterate b #[] (Parse.clauseStep (Parse.parseStatement f)) >>= fun body =>
        pure (test, body.toList)) s = .ok c s') :
    c.1 = test ∧ PastSummary 1 s s' (.punct ":" :: (Stmt.blockWordsOf c.2).flatten) := by
  rw [Parse.bind_ok] at h
  obtain ⟨colon, s₁, hc, h⟩ := h
  obtain ⟨hck, r₁, hs₁, rfl, hR₁⟩ := expectPunct_inv hR hc
  rw [Parse.bind_eq (Parse.budget_eq _), Parse.bind_ok] at h
  obtain ⟨items, s₂, hit, h⟩ := h
  obtain ⟨_, _, hbody⟩ := (iterate_inv
    (I := fun a st => Ready st ∧ Kept (past s colon r₁) st ∧
      PastSummary 1 (past s colon r₁) st (Stmt.blockWordsOf a.toList).flatten)
    (fun _ _ _ _ _ hI hst => clauseStep_summary hS hTrace
      (show (past s colon r₁).target = T from hT) hI hst) _ #[] _ items s₂
    ⟨hR₁, Kept.refl _, PastSummary.refl 1 _⟩ hit).1
  rw [Parse.pure_ok] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨rfl, by simpa [hck] using
    (PastSummary.tok hs₁ (by simpa [hck] using ScanSummary.colon.weaken (show 0 ≤ 1 by decide))).trans hbody⟩

theorem parseClause_summary {T : Edition} {f : Nat}
    (hCB : GivesBlock T (Parse.inFunctionBody (Parse.parseBlock f)))
    (hS : GivesS T (Parse.parseStatement f)) (hTrace : TracesS 1 T (Parse.parseStatement f))
    {s s' : ParseState} {c : Option Expr × List Stmt}
    (hR : Ready s) (hT : s.target = T)
    (h : Parse.parseClause (f + 1) s = .ok c s') :
    PastSummary 1 s s' (Stmt.clauseBlockWords [c]).flatten := by
  obtain ⟨x, r, hs⟩ := hR.cons
  simp only [Parse.parseClause] at h
  rw [Parse.bind_ok] at h
  obtain ⟨t, s₁, ht, h⟩ := h
  obtain ⟨rfl, hpast⟩ := advance_inv hR hs ht
  by_cases hx : t.kind = .eof
  · rw [if_neg (show ¬ t.isKeyword "case" = true by simp [Token.isKeyword, hx]),
      if_neg (show ¬ t.isKeyword "default" = true by simp [Token.isKeyword, hx])] at h
    exact absurd h (unexpected_bind_ne_ok _ _ _ _ _ _)
  obtain ⟨rfl, hR₁⟩ := hpast hx
  by_cases hc : t.isKeyword "case" = true
  · have hk : t.kind = .keyword "case" := by simpa [Token.isKeyword] using hc
    rw [if_pos hc, Parse.bind_eq (Parse.budget_eq _), Parse.bind_ok] at h
    obtain ⟨e, s₂, he, h⟩ := h
    have ge := (exprs_give T hCB _).1 _ _ _ hR₁ hT he
    obtain ⟨_, h⟩ := pass_inv h
    rw [Parse.pure_bind] at h
    obtain ⟨hct, htail⟩ := clauseTail_summary hS hTrace ge.ready (ge.kept.target_eq.trans hT) h
    have hkw := PastSummary.tok hs
      (by simpa [hk] using (ScanSummary.keyword "case").weaken (show 0 ≤ 1 by decide))
    obtain ⟨ct, cb⟩ := c
    dsimp only at hct
    subst ct
    simpa [Stmt.clauseBlockWords, keywordWord, punctWord, lineBreak, Expr.tokens,
      hk, List.append_assoc] using (hkw.trans ge.pastSummary).trans htail
  · rw [if_neg hc] at h
    by_cases hd : t.isKeyword "default" = true
    · have hk : t.kind = .keyword "default" := by simpa [Token.isKeyword] using hd
      rw [if_pos hd, Parse.pure_bind] at h
      obtain ⟨hct, htail⟩ := clauseTail_summary hS hTrace hR₁ hT h
      have hkw := PastSummary.tok hs
        (by simpa [hk] using (ScanSummary.keyword "default").weaken (show 0 ≤ 1 by decide))
      obtain ⟨ct, cb⟩ := c
      dsimp only at hct
      subst ct
      simpa [Stmt.clauseBlockWords, keywordWord, punctWord, lineBreak, hk] using hkw.trans htail
    · rw [if_neg hd] at h
      exact absurd h (unexpected_bind_ne_ok _ _ _ _ _ _)

theorem Stmt.clauseBlockWords_append (a b : List (Option Expr × List Stmt)) :
    Stmt.clauseBlockWords (a ++ b) = Stmt.clauseBlockWords a ++ Stmt.clauseBlockWords b := by
  simp [Stmt.clauseBlockWords]

theorem clauseBlockStep_summary {T : Edition} {p : ParseM (Option Expr × List Stmt)}
    (hp : GivesC T p)
    (ht : ∀ s c s', Ready s → s.target = T → p s = .ok c s' →
      PastSummary 1 s s' (Stmt.clauseBlockWords [c]).flatten)
    {s₀ s s' : ParseState} {items items' : Array (Option Expr × List Stmt)} {b : Bool}
    (hT : s₀.target = T)
    (hI : Ready s ∧ Kept s₀ s ∧ PastSummary 1 s₀ s (Stmt.clauseBlockWords items.toList).flatten)
    (h : Parse.blockStep p items s = .ok (items', b) s') :
    Ready s' ∧ Kept s₀ s' ∧ PastSummary 1 s₀ s' (Stmt.clauseBlockWords items'.toList).flatten := by
  obtain ⟨hR, hK, hsum⟩ := hI
  obtain ⟨x, r, hs⟩ := hR.cons
  simp only [Parse.blockStep] at h
  rw [Parse.bind_eq (Parse.peek_eq hs)] at h
  by_cases hc : x.isPunct "}" = true
  · rw [if_pos hc, Parse.pure_ok] at h
    obtain ⟨heq, rfl⟩ := h
    cases heq
    exact ⟨hR, hK, hsum⟩
  rw [if_neg hc, Parse.pure_bind] at h
  by_cases he : x.isEof = true
  · rw [if_pos he] at h
    exact absurd h (unexpected_bind_ne_ok _ _ _ _ _ _)
  rw [if_neg he, Parse.pure_bind, Parse.bind_ok] at h
  obtain ⟨c, s₁, hc, h⟩ := h
  obtain ⟨hR₁, hK₁, -⟩ := hp _ _ _ hR (hK.target_eq.trans hT) hc
  have hcs := ht _ _ _ hR (hK.target_eq.trans hT) hc
  rw [Parse.pure_ok] at h
  obtain ⟨heq, rfl⟩ := h
  cases heq
  exact ⟨hR₁, hK.trans hK₁, by
    simpa [Stmt.clauseBlockWords_append, List.flatten_append] using hsum.trans hcs⟩

theorem parseStatement_switch_traces {T : Edition} {f : Nat}
    (hCB : GivesBlock T (Parse.inFunctionBody (Parse.parseBlock f)))
    (hC : GivesC T (Parse.parseClause f))
    (hCTrace : ∀ s c s', Ready s → s.target = T → Parse.parseClause f s = .ok c s' →
      PastSummary 1 s s' (Stmt.clauseBlockWords [c]).flatten)
    {s s' : ParseState} {st : Stmt} {x : Token} {r : List Token}
    (hR : Ready s) (hT : s.target = T) (hs : s.rest = x :: r)
    (hk : x.kind = .keyword "switch")
    (h : Parse.parseStatement (f + 1) s = .ok st s') :
    PastSummary 1 s s' st.blockWords.flatten := by
  simp only [Parse.parseStatement] at h
  rw [Parse.bind_eq (Parse.peek_eq hs), hk] at h
  simp only at h
  have hx : x.kind ≠ .eof := by rw [hk]; simp
  rw [Parse.bind_eq (Parse.discard_eq (advance_past hR hs hx))] at h
  have hR₁ := hR.past hs (hR.more hs hx)
  obtain ⟨disc, s₂, hR₂, hK₂, hdisc, _, h⟩ := parenTest_traces hCB hR₁ hT h
  rw [Parse.bind_ok] at h
  obtain ⟨lb, s₃, hlb, h⟩ := h
  obtain ⟨hlk, r₃, hs₃, rfl, hR₃⟩ := expectPunct_inv hR₂ hlb
  rw [Parse.bind_eq (Parse.budget_eq _), Parse.bind_ok] at h
  obtain ⟨clauses, s₄, hit, h⟩ := h
  obtain ⟨hR₄, _, hclauses⟩ := (iterate_inv
    (I := fun a st => Ready st ∧ Kept (past s₂ lb r₃) st ∧
      PastSummary 1 (past s₂ lb r₃) st (Stmt.clauseBlockWords a.toList).flatten)
    (fun _ _ _ _ _ hI hst => clauseBlockStep_summary (s₀ := past s₂ lb r₃) hC hCTrace
      (hK₂.target_eq.trans hT) hI hst) _ #[] _ clauses s₄
    ⟨hR₃, Kept.refl _, PastSummary.refl 1 _⟩ hit).1
  rw [Parse.bind_ok] at h
  obtain ⟨rb, s₅, hrb, h⟩ := h
  obtain ⟨hrk, r₅, hs₅, rfl, _⟩ := expectPunct_inv hR₄ hrb
  obtain ⟨_, h⟩ := fail_inv h
  rw [Parse.bind_eq (Parse.spanFrom_eq _ _), Parse.pure_ok] at h
  obtain ⟨rfl, rfl⟩ := h
  have hbrace := hclauses.enclosed hs₃ hs₅ (.inr (.inr hlk)) (.inr (.inr hrk))
  have hkw := PastSummary.tok hs
    (by simpa [hk] using (ScanSummary.keyword "switch").weaken (show 0 ≤ 1 by decide))
  simpa [Stmt.blockWords, keywordWord, punctWord, Expr.tokens, lineBreak,
    hk, hlk, hrk, List.append_assoc] using
      (hkw.trans (hdisc.weaken (show 0 ≤ 1 by decide))).trans
        (hbrace.weaken (show 0 ≤ 1 by decide))

theorem stmts_traces (T : Edition) (f : Nat) : TracesS 1 T (Parse.parseStatement f) := by
  induction f using Nat.strongRecOn with
  | ind f ih =>
    cases f with
    | zero =>
      intro _ _ _ _ _ h
      simp only [Parse.parseStatement] at h
      exact absurd h (outOfFuel_ne_ok _ _ _)
    | succ f =>
      have outputs := stmts_give_with_traces T f (fun g hg => ih g (by omega))
      have branchTrace (g : Nat) (hg : g ≤ f) : TracesS 1 T (Parse.parseBranch g) := by
        cases g with
        | zero =>
          intro _ _ _ _ _ h
          simp only [Parse.parseBranch] at h
          exact absurd h (outOfFuel_ne_ok _ _ _)
        | succ g => exact parseBranch_traces (ih g (by omega))
      have hBr := branchTrace f (Nat.le_refl _)
      intro s st s' hR hT h
      have horiginal := h
      obtain ⟨x, r, hs⟩ := hR.cons
      simp only [Parse.parseStatement] at h
      rw [Parse.bind_eq (Parse.peek_eq hs)] at h
      generalize hk : x.kind = k at h
      cases k with
      | punct p =>
        by_cases hb : p = "{"
        · subst hb
          simp only at h
          exact (outputs.blockTrace _ _ _ hR hT h).weaken (by decide)
        by_cases hsemi : p = ";"
        · subst hsemi
          simp only at h
          have hxne : x.kind ≠ .eof := by rw [hk]; simp
          rw [Parse.bind_eq (Parse.discard_eq (advance_past hR hs hxne)), Parse.pure_ok] at h
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨[x], false, by simpa [past] using hs,
            by simpa [hk] using ScanSummary.semicolon,
            false, by simpa [Stmt.blockWords, punctWord] using ScanSummary.semicolon, id⟩
        simp [hb, hsemi] at h
        exact outputs.expressionTrace _ _ _ hR hT h
      | ident name =>
        by_cases hlet : name = "let"
        · subst hlet
          exact parseStatement_decl_traces outputs.callback outputs.block outputs.blockTrace
            hR hT hs (.inr hk) horiginal
        · simp [hlet] at h
          exact outputs.expressionTrace _ _ _ hR hT h
      | keyword word =>
        by_cases hconst : word = "const"
        · subst hconst
          exact parseStatement_decl_traces outputs.callback outputs.block outputs.blockTrace
            hR hT hs (.inl hk) horiginal
        by_cases hif : word = "if"
        · subst hif
          exact parseStatement_if_traces outputs.callback outputs.branch hBr hR hT hs hk horiginal
        by_cases hwhile : word = "while"
        · subst hwhile
          exact parseStatement_while_traces outputs.callback hBr hR hT hs hk horiginal
        by_cases hjump : word = "break" ∨ word = "continue"
        · exact (parseStatement_jump_traces hR hs hk hjump horiginal).1
        by_cases htry : word = "try"
        · subst htry
          simp only at h
          exact parseTry_traces outputs.block outputs.blockTrace hR hT hs hk h
        by_cases hfunction : word = "function"
        · subst hfunction
          simp only at h
          exact parseLocalFunction_summary outputs.blockTrace hR hT hs hk h
        by_cases hfor : word = "for"
        · subst hfor
          simp only at h
          rw [Parse.bind_eq (Parse.countedFor_eq s)] at h
          cases f with
          | zero =>
            split at h <;> simp only [Parse.parseFor, Parse.parseForOf] at h <;>
              exact absurd h (outOfFuel_ne_ok _ _ _)
          | succ g =>
            split at h
            · exact parseFor_summary (outputs.previousCallback g rfl)
                (branchTrace g (by omega)) hR hT hs hk h
            · exact parseForOf_summary (outputs.previousCallback g rfl)
                (branchTrace g (by omega)) hR hT hs hk h
        by_cases hswitch : word = "switch"
        · subst hswitch
          have hCTrace : ∀ s c s', Ready s → s.target = T →
              Parse.parseClause f s = .ok c s' →
              PastSummary 1 s s' (Stmt.clauseBlockWords [c]).flatten := by
            cases f with
            | zero =>
              intro _ _ _ _ _ hc
              simp only [Parse.parseClause] at hc
              exact absurd hc (outOfFuel_ne_ok _ _ _)
            | succ g =>
              have previous := stmts_give_with_traces T g (fun k _ => ih k (by omega))
              exact fun _ _ _ hR hT hc =>
                parseClause_summary previous.callback previous.statement (ih g (by omega)) hR hT hc
          exact parseStatement_switch_traces outputs.callback outputs.clause hCTrace
            hR hT hs hk horiginal
        by_cases hret : word = "return"
        · subst hret
          exact (parseStatement_return_traces outputs.callback hR hT hs hk horiginal).1
        by_cases hthrow : word = "throw"
        · subst hthrow
          exact (parseStatement_throw_traces outputs.callback hR hT hs hk horiginal).1
        by_cases hexpr : word ∈ ["true", "false", "null", "typeof", "void", "new", "this"]
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hexpr
          rcases hexpr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          all_goals exact outputs.expressionTrace _ _ _ hR hT h
        simp_all [Parse.failAt]
        cases h
      | _ =>
        simp only at h
        exact outputs.expressionTrace _ _ _ hR hT h

theorem stmts_outputs (T : Edition) (f : Nat) : StmtOutputs T f :=
  stmts_give_with_traces T f (fun g _ => stmts_traces T g)

/-- Every function of the statement parser gives what `GivesS` states, for
every amount of fuel. -/
theorem stmts_give (T : Edition) : ∀ f : Nat,
    GivesS T (Parse.parseStatement f) ∧ GivesB T (Parse.parseBranch f) ∧ GivesS T (Parse.parseBlock f) ∧
      GivesFor T (Parse.parseForOf f) ∧ GivesFor T (Parse.parseFor f) ∧ GivesC T (Parse.parseClause f) :=
  fun f =>
    let h := stmts_outputs T f
    ⟨h.statement, h.branch, h.block, h.forOf, h.counted, h.clause⟩

theorem blocks_give (T : Edition) (f : Nat) :
    GivesBlock T (Parse.inFunctionBody (Parse.parseBlock f)) :=
  (stmts_outputs T f).callback

theorem parseFunction_wf {T : Edition} (start : Pos) (exported : Bool) :
    GivesD T (Parse.parseFunction start exported) := by
  intro s d s' hR hT hF hL h
  simp only [Parse.parseFunction] at h
  rw [Parse.bind_ok] at h; obtain ⟨⟨name, tps, ps, rt⟩, s₁, hsig, h⟩ := h
  obtain ⟨hR₁, hK₁, hname, htps, hps, hrt, hnok, htpw, hpw, hrw⟩ := parseSignature_gives hR hT hsig
  rw [Parse.bind_eq (Parse.budget_eq _), Parse.bind_ok] at h
  obtain ⟨body, s₂, hb, h⟩ := h
  obtain ⟨s₂', hb', rfl⟩ := inFunctionBody_inv hb
  have hR₁' : Ready { s₁ with inFunction := true, loopDepth := 0 } := ⟨hR₁.1, hR₁.2.1, hR₁.2.2.1, hR₁.2.2.2⟩
  obtain ⟨hR₂, hK₂, hbw, _, _, hbok⟩ := (stmts_give T _).2.2.1 _ _ _ hR₁' (by simp [hK₁.target_eq, hT]) hb'
  rw [Parse.bind_eq (Parse.spanFrom_eq _ _)] at h
  simp only [Parse.pure_ok] at h; obtain ⟨rfl, rfl⟩ := h
  refine ⟨⟨hR₂.1, hR₂.2.1, hR₂.2.2.1, hR₂.2.2.2⟩,
    ⟨?_, ?_, ?_, ?_, fun _ hn => hK₂.probes_mono (hK₁.probes_mono hn)⟩,
    ?_, DeclOK.function hnok htpw hpw hrw hbok⟩
  · simp [hK₂.eof_eq, hK₁.eof_eq]
  · simp [hK₁.inFunction_eq]
  · simp [hK₁.loopDepth_eq]
  · simp [hK₂.target_eq, hK₁.target_eq]
  · simp only [Decl.wf, Bool.and_eq_true, List.all_eq_true]
    refine ⟨⟨⟨⟨⟨hname, htps⟩, hps⟩, ?_⟩, parseBlock_block hb'⟩, by simpa using hbw⟩
    cases rt with
    | none => rfl
    | some t => exact hrt t rfl

theorem parseInterface_wf {T : Edition} (start : Pos) (exported : Bool) :
    GivesD T (Parse.parseInterface start exported) := by
  intro s d s' hR hT hF hL h
  simp only [Parse.parseInterface] at h
  rw [Parse.bind_ok] at h; obtain ⟨_, s₁, hadv, h⟩ := h
  obtain ⟨hR₁, hK₁⟩ := discard_advance_ready hR hadv
  rw [Parse.bind_ok] at h; obtain ⟨name, s₂, hn, h⟩ := h
  have hT₁ : s₁.target = T := hK₁.target_eq.trans hT
  have hnok := readName_words hR₁ hT₁ hn
  obtain ⟨tn, r₂, _, hnr, _, rfl, hR₂⟩ := readName_inv hR₁ hn
  rw [Parse.bind_ok] at h; obtain ⟨tps, s₂', htp, h⟩ := h
  obtain ⟨hR₂', hK₂', htpn, htpw⟩ := parseTypeParams_wf hR₂ hT₁ htp
  obtain ⟨y, r₃, hs₃⟩ := hR₂'.cons
  rw [Parse.bind_eq (Parse.peek_eq hs₃)] at h
  obtain ⟨_, h⟩ := fail_inv h
  rw [Parse.bind_ok] at h; obtain ⟨lb, s₃, hlb, h⟩ := h
  obtain ⟨_, r₄, _, rfl, hR₃⟩ := expectPunct_inv hR₂' hlb
  rw [Parse.bind_eq (Parse.budget_eq _), Parse.bind_ok] at h
  obtain ⟨fields, s₄, hfs, h⟩ := h
  obtain ⟨hR₄, hK₄, hfw⟩ := (iterate_inv
    (I := fun a st => Ready st ∧ Kept (past s₂' lb r₄) st ∧
      ∀ x ∈ a.toList, x.type.wf = true ∧ WordsOK T x.words)
    (fun _ _ _ _ _ hI hst => blockStep_wf parseField_wf (s₀ := past s₂' lb r₄) (hK₂'.target_eq.trans hT₁) hI hst)
    _ #[] _ fields s₄ ⟨hR₃, Kept.refl _, by simp⟩ hfs).1
  rw [Parse.bind_ok] at h; obtain ⟨rb, s₅, hrb, h⟩ := h
  obtain ⟨_, r₅, _, rfl, hR₅⟩ := expectPunct_inv hR₄ hrb
  rw [Parse.bind_eq (Parse.spanFrom_eq _ _)] at h
  simp only [Parse.pure_ok] at h; obtain ⟨rfl, rfl⟩ := h
  refine ⟨hR₅, hK₁.trans ((Kept.past _ _ _).trans (hK₂'.trans ((Kept.past _ _ _).trans (hK₄.trans
    (Kept.past _ _ _))))), ?_, DeclOK.interface hnok htpw (fun f hf => (hfw f (by simpa using hf)).2)⟩
  simp only [Decl.wf, Bool.and_eq_true, List.all_eq_true]
  exact ⟨⟨by simpa [exprName] using hnr, htpn⟩, fun x hx => (hfw x (by simpa using hx)).1⟩

theorem parseTypeAlias_wf {T : Edition} (start : Pos) (exported : Bool) :
    GivesD T (Parse.parseTypeAlias start exported) := by
  intro s d s' hR hT hF hL h
  simp only [Parse.parseTypeAlias] at h
  rw [Parse.bind_ok] at h; obtain ⟨_, s₁, hadv, h⟩ := h
  obtain ⟨hR₁, hK₁⟩ := discard_advance_ready hR hadv
  rw [Parse.bind_ok] at h; obtain ⟨name, s₂, hn, h⟩ := h
  have hT₁ : s₁.target = T := hK₁.target_eq.trans hT
  have hnok := readName_words hR₁ hT₁ hn
  obtain ⟨tn, r₂, _, hnr, _, rfl, hR₂⟩ := readName_inv hR₁ hn
  rw [Parse.bind_ok] at h; obtain ⟨tps, s₂', htp, h⟩ := h
  obtain ⟨hR₂', hK₂', htpn, htpw⟩ := parseTypeParams_wf hR₂ hT₁ htp
  rw [Parse.bind_ok] at h; obtain ⟨eq, s₃, heq, h⟩ := h
  obtain ⟨_, r₄, _, rfl, hR₃⟩ := expectPunct_inv hR₂' heq
  rw [Parse.bind_eq (Parse.budget_eq _), Parse.bind_ok] at h
  obtain ⟨ty, s₄, hty, h⟩ := h
  obtain ⟨htwo, hR₄, hK₄⟩ := (types_give T _).1 _ _ _ hR₃ (hK₂'.target_eq.trans hT₁) hty
  have htw := both_left htwo
  rw [Parse.bind_ok] at h; obtain ⟨_, s₅, hend, h⟩ := h
  obtain ⟨hR₅, hK₅⟩ := endStatement_inv hR₄ hend
  rw [Parse.bind_eq (Parse.spanFrom_eq _ _)] at h
  simp only [Parse.pure_ok] at h; obtain ⟨rfl, rfl⟩ := h
  refine ⟨hR₅, hK₁.trans ((Kept.past _ _ _).trans (hK₂'.trans ((Kept.past _ _ _).trans (hK₄.trans hK₅)))), ?_,
    DeclOK.typeAlias hnok htpw (both_right htwo)⟩
  simp only [Decl.wf, Bool.and_eq_true, List.all_eq_true]
  exact ⟨⟨by simpa [exprName] using hnr, htpn⟩, htw⟩

theorem parseEnum_wf {T : Edition} (start : Pos) (exported : Bool) :
    GivesD T (Parse.parseEnum start exported) := by
  intro s d s' hR hT hF hL h
  simp only [Parse.parseEnum] at h
  rw [Parse.bind_ok] at h; obtain ⟨_, s₁, hadv, h⟩ := h
  obtain ⟨hR₁, hK₁⟩ := discard_advance_ready hR hadv
  rw [Parse.bind_ok] at h; obtain ⟨name, s₂, hn, h⟩ := h
  have hT₁ : s₁.target = T := hK₁.target_eq.trans hT
  have hnok := readName_words hR₁ hT₁ hn
  obtain ⟨tn, r₂, _, hnr, _, rfl, hR₂⟩ := readName_inv hR₁ hn
  rw [Parse.bind_ok] at h; obtain ⟨lb, s₃, hlb, h⟩ := h
  obtain ⟨_, r₄, _, rfl, hR₃⟩ := expectPunct_inv hR₂ hlb
  rw [Parse.bind_eq (Parse.budget_eq _), Parse.bind_ok] at h
  obtain ⟨members, s₄, hms, h⟩ := h
  obtain ⟨hR₄, hK₄, hmw⟩ := (iterate_inv
    (I := fun a st => Ready st ∧ Kept (past (past s₁ tn r₂) lb r₄) st ∧ ∀ x ∈ a.toList, WordsOK T x.words)
    (fun _ _ _ _ _ hI hst => blockStep_wf parseEnumMember_wf (s₀ := past (past s₁ tn r₂) lb r₄) hT₁ hI hst)
    _ #[] _ members s₄ ⟨hR₃, Kept.refl _, by simp⟩ hms).1
  rw [Parse.bind_ok] at h; obtain ⟨rb, s₅, hrb, h⟩ := h
  obtain ⟨_, r₅, _, rfl, hR₅⟩ := expectPunct_inv hR₄ hrb
  rw [Parse.bind_eq (Parse.spanFrom_eq _ _)] at h
  simp only [Parse.pure_ok] at h; obtain ⟨rfl, rfl⟩ := h
  refine ⟨hR₅, hK₁.trans ((Kept.past _ _ _).trans ((Kept.past _ _ _).trans (hK₄.trans (Kept.past _ _ _)))), ?_,
    DeclOK.enum hnok (fun m hm => hmw m (by simpa using hm))⟩
  simpa [Decl.wf, exprName] using hnr

/-- A parameter of a constructor lexes back and is well formed. -/
theorem parseCtorParam_wf {T : Edition} {isField : Bool} :
    GivesW T (fun p : CtorParam => p.param.wf = true ∧ WordsOK T p.words) (Parse.parseCtorParam isField) := by
  intro s p s' hR hT h
  obtain ⟨x, r, hs⟩ := hR.cons
  simp only [Parse.parseCtorParam] at h
  rw [Parse.bind_eq (Parse.peek_eq hs), Parse.bind_eq (Parse.peekAt_rest _ _)] at h
  split at h
  · rename_i hro
    have hro' := hro
    simp only [Bool.and_eq_true, Token.isIdent, beq_iff_eq] at hro
    have hxne : x.kind ≠ .eof := by rw [hro.1.1]; simp
    rw [Parse.bind_eq (Parse.discard_eq (advance_past hR hs hxne)), Parse.bind_ok] at h
    obtain ⟨q, s₂, hq, h⟩ := h
    have hR₁ := hR.past hs (hR.more hs hxne)
    obtain ⟨hR₂, hK₂, hwf, hwords⟩ := parseParam_wf _ _ _ hR₁ ((Kept.past _ _ _).target_eq.trans hT) hq
    rw [Parse.bind_eq (Parse.spanFrom_eq _ _)] at h
    simp only [Parse.pure_ok] at h; obtain ⟨rfl, rfl⟩ := h
    refine ⟨hR₂, (Kept.past _ _ _).trans hK₂, by simpa [Param.wf] using hwf, ?_⟩
    have hw : WordsOK T (Param.words { q with span := ⟨x.span.start, s₂.lastStop⟩ }) := by
      simpa [Param.words] using hwords
    simp only [CtorParam.words, hro', ↓reduceIte]
    words_ok
  · rename_i hro
    rw [Parse.pure_bind, Parse.bind_ok] at h
    obtain ⟨q, s₂, hq, h⟩ := h
    obtain ⟨hR₂, hK₂, hwf, hwords⟩ := parseParam_wf _ _ _ hR hT hq
    rw [Parse.bind_eq (Parse.spanFrom_eq _ _)] at h
    simp only [Parse.pure_ok] at h; obtain ⟨rfl, rfl⟩ := h
    refine ⟨hR₂, hK₂, by simpa [Param.wf] using hwf, ?_⟩
    simpa [CtorParam.words, Param.words, hro] using hwords

def ClassMemberOK (T : Edition) (m : ClassMember) : Prop :=
  ∀ depth l, l ∈ m.lines depth → WordsOK T l.2

theorem classBody_gives {T : Edition} {s s' : ParseState} {body : Stmt} {f : Nat}
    (hR : Ready s) (hT : s.target = T)
    (h : Parse.inFunctionBody (Parse.parseBlock f) s = .ok body s') :
    Ready s' ∧ Kept s s' ∧ body.isBlock = true ∧
      body.wf T true false = true ∧ StmtOK T body := by
  obtain ⟨s₂, hb, rfl⟩ := inFunctionBody_inv h
  have hR' : Ready { s with inFunction := true, loopDepth := 0 } :=
    ⟨hR.1, hR.2.1, hR.2.2.1, hR.2.2.2⟩
  obtain ⟨hR₂, hK₂, hw, _, _, hok⟩ := (stmts_give T f).2.2.1 _ _ _ hR' hT hb
  refine ⟨⟨hR₂.1, hR₂.2.1, hR₂.2.2.1, hR₂.2.2.2⟩, ⟨?_, rfl, rfl, ?_, hK₂.probes_mono⟩,
    parseBlock_block hb, by simpa using hw, hok⟩
  · exact hK₂.eof_eq
  · exact hK₂.target_eq

theorem parseClassField_wf {T : Edition} :
    GivesW T (fun f : Field => ClassMember.wf T (.field f) = true ∧ WordsOK T f.words)
      Parse.parseClassField := by
  intro s f s' hR hT h
  simp only [Parse.parseClassField] at h
  rw [Parse.bind_eq (peek_eq' _), Parse.bind_ok] at h
  obtain ⟨field, s₁, hp, h⟩ := h
  obtain ⟨hR₁, hK₁, hw, hok⟩ := parseField_wf _ _ _ hR hT hp
  obtain ⟨hro, h⟩ := pass_inv h
  obtain ⟨hopt, h⟩ := fail_inv h
  simp only [Parse.pure_ok] at h; obtain ⟨rfl, rfl⟩ := h
  exact ⟨hR₁, hK₁, by simp [ClassMember.wf, hro, hopt, hw], hok⟩

theorem parseOrdinaryClassCtor_wf {T : Edition} :
    GivesW T (fun p : List CtorParam × Stmt =>
      ClassMember.wf T (.ctor p.1 p.2) = true ∧ ClassMemberOK T (.ctor p.1 p.2))
      Parse.parseOrdinaryClassCtor := by
  intro s result s' hR hT h
  simp only [Parse.parseOrdinaryClassCtor] at h
  rw [Parse.bind_ok] at h; obtain ⟨_, s₁, ha, h⟩ := h
  obtain ⟨hR₁, hK₁⟩ := discard_advance_ready hR ha
  rw [Parse.bind_ok] at h; obtain ⟨lp, s₂, hlp, h⟩ := h
  obtain ⟨_, r₂, _, rfl, hR₂⟩ := expectPunct_inv hR₁ hlp
  rw [Parse.bind_eq (Parse.budget_eq _), Parse.bind_ok] at h
  obtain ⟨params, s₃, hps, h⟩ := h
  obtain ⟨hR₃, hK₃, hpw⟩ := (iterate_inv
    (I := fun a st => Ready st ∧ Kept (past s₁ lp r₂) st ∧
      ∀ p ∈ a.toList, p.param.wf = true ∧ WordsOK T p.words)
    (fun _ _ _ _ _ hI hst => listStep_wf parseCtorParam_wf
      (fun _ _ _ h' => by simp only [Parse.pure_ok] at h'; exact h'.2.symm)
      (s₀ := past s₁ lp r₂) (hK₁.target_eq.trans hT) hI hst)
    _ #[] _ params s₃ ⟨hR₂, Kept.refl _, by simp⟩ hps).1
  rw [Parse.bind_ok] at h; obtain ⟨rp, s₄, hrp, h⟩ := h
  obtain ⟨_, r₄, _, rfl, hR₄⟩ := expectPunct_inv hR₃ hrp
  rw [Parse.bind_eq (Parse.budget_eq _), Parse.bind_ok] at h
  obtain ⟨body, s₅, hb, h⟩ := h
  obtain ⟨hR₅, hK₅, hblock, hbw, hbok⟩ :=
    classBody_gives hR₄ (hK₃.target_eq.trans (hK₁.target_eq.trans hT)) hb
  simp only [Parse.pure_ok] at h
  obtain ⟨rfl, rfl⟩ := h
  refine ⟨hR₅, hK₁.trans ((Kept.past _ _ _).trans
    (hK₃.trans ((Kept.past _ _ _).trans hK₅))), ?_, ?_⟩
  · simp only [ClassMember.wf, Bool.and_eq_true, List.all_eq_true]
    exact ⟨⟨fun p hp => (hpw p (by simpa using hp)).1, hblock⟩, hbw⟩
  · intro depth l hl
    simp only [ClassMember.lines, List.mem_cons] at hl
    rcases hl with rfl | hl
    · have hpwords : ∀ p ∈ params.toList, WordsOK T p.words :=
        fun p hp => (hpw p hp).2
      have hparams := wordsOK_enclose (T := T) (o := "(") (c := ")")
        (items := params.toList.map CtorParam.words) (by decide) (by decide)
        (by intro x hx; obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx; exact hpwords p hp)
      words_ok
    · exact hbok depth l hl

theorem parseClassReturnAnnotation_wf {T : Edition} :
    GivesW T (fun rt : Option TypeExpr =>
      (∀ t ∈ rt, t.returnWF = true) ∧ (∀ t ∈ rt, WordsOK T t.words))
      Parse.parseClassReturnAnnotation := by
  intro s rt s' hR hT h
  obtain ⟨x, r, hs⟩ := hR.cons
  simp only [Parse.parseClassReturnAnnotation] at h
  rw [Parse.bind_eq (Parse.peek_eq hs)] at h
  split at h
  · rename_i hx
    have hxk : x.kind = .punct ":" := by simpa [Token.isPunct] using hx
    rw [Parse.bind_eq (Parse.discard_eq (advance_past hR hs (by simp [hxk]))),
      Parse.bind_ok] at h
    obtain ⟨ty, s₁, hty, h⟩ := h
    obtain ⟨htwo, hR₁, hK₁⟩ := parseReturnType_gives
      (hR.past hs (hR.more hs (by simp [hxk]))) hT hty
    simp only [Parse.pure_ok] at h; obtain ⟨rfl, rfl⟩ := h
    exact ⟨hR₁, (Kept.past _ _ _).trans hK₁,
      by simpa using htwo.1, by simpa using htwo.2⟩
  · rw [Parse.pure_bind] at h
    simp only [Parse.pure_ok] at h; obtain ⟨rfl, rfl⟩ := h
    exact ⟨hR, Kept.refl _, by simp, by simp⟩

theorem parseClassMethod_wf {T : Edition} :
    GivesW T (fun m : ClassMethod => m.wf T = true ∧ ClassMemberOK T (.method m))
      Parse.parseClassMethod := by
  intro s m s' hR hT h
  simp only [Parse.parseClassMethod] at h
  rw [Parse.bind_eq (peek_eq' _), Parse.bind_ok] at h
  obtain ⟨name, s₁, hn, h⟩ := h
  obtain ⟨nm, r₁, hnk, hs₁, rfl, hR₁⟩ := readPropertyName_inv hR hn
  have hnok : Word.ok T (propertyName name) = true := propertyName_ok hnk
    (hT ▸ hR.tok (by rw [hs₁]; simp) (by rcases hnk with h' | h' <;> rw [h'] <;> simp))
  obtain ⟨hnames, h⟩ := fail_inv h
  rw [Parse.bind_eq (peek_eq' _)] at h
  obtain ⟨_, h⟩ := fail_inv h
  rw [Parse.bind_ok] at h; obtain ⟨lp, s₂, hlp, h⟩ := h
  obtain ⟨_, r₂, _, rfl, hR₂⟩ := expectPunct_inv hR₁ hlp
  rw [Parse.bind_eq (Parse.budget_eq _), Parse.bind_ok] at h
  obtain ⟨params, s₃, hps, h⟩ := h
  obtain ⟨hR₃, hK₃, hpw⟩ := (iterate_inv
    (I := fun a st => Ready st ∧ Kept (past (past s nm r₁) lp r₂) st ∧
      ∀ p ∈ a.toList, p.wf = true ∧ WordsOK T p.words)
    (fun _ _ _ _ _ hI hst => listStep_wf parseParam_wf
      (fun _ _ _ h' => by simp only [Parse.pure_ok] at h'; exact h'.2.symm)
      (s₀ := past (past s nm r₁) lp r₂) hT hI hst)
    _ #[] _ params s₃ ⟨hR₂, Kept.refl _, by simp⟩ hps).1
  rw [Parse.bind_ok] at h; obtain ⟨rp, s₄, hrp, h⟩ := h
  obtain ⟨_, r₄, _, rfl, hR₄⟩ := expectPunct_inv hR₃ hrp
  rw [Parse.bind_ok] at h; obtain ⟨rt, s₅, hrt, h⟩ := h
  obtain ⟨hR₅, hK₅, hrtw, hrtok⟩ := parseClassReturnAnnotation_wf _ _ _ hR₄
    (hK₃.target_eq.trans hT) hrt
  rw [Parse.bind_eq (Parse.budget_eq _), Parse.bind_ok] at h
  obtain ⟨body, s₆, hb, h⟩ := h
  obtain ⟨hR₆, hK₆, hblock, hbw, hbok⟩ := classBody_gives hR₅
    (hK₅.target_eq.trans (hK₃.target_eq.trans hT)) hb
  rw [Parse.bind_eq (Parse.spanFrom_eq _ _)] at h
  simp only [Parse.pure_ok] at h; obtain ⟨rfl, rfl⟩ := h
  refine ⟨hR₆, (Kept.past _ _ _).trans ((Kept.past _ _ _).trans
    (hK₃.trans ((Kept.past _ _ _).trans (hK₅.trans hK₆)))), ?_, ?_⟩
  · simp only [ClassMethod.wf, Bool.and_eq_true, List.all_eq_true]
    refine ⟨⟨⟨⟨?_, fun p hp => (hpw p (by simpa using hp)).1⟩, ?_⟩, hblock⟩, hbw⟩
    · simpa [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, not_or, and_assoc] using hnames
    · cases rt with
      | none => rfl
      | some ty => exact hrtw ty rfl
  · intro depth l hl
    simp only [ClassMember.lines, ClassMethod.lines, List.mem_cons] at hl
    rcases hl with rfl | hl
    · have hpwords := wordsOK_enclose (T := T) (o := "(") (c := ")")
        (items := params.toList.map Param.words) (by decide) (by decide)
        (by intro x hx; obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx; exact (hpw p hp).2)
      have hrtwords := typeAnnotation_ok hrtok
      words_ok
    · exact hbok depth l hl

theorem parseClassMember_wf {T : Edition} :
    GivesW T (fun m : ClassMember => m.wf T = true ∧ ClassMemberOK T m)
      Parse.parseClassMember := by
  intro s m s' hR hT h
  simp only [Parse.parseClassMember] at h
  rw [Parse.bind_eq (peek_eq' _)] at h
  obtain ⟨_, h⟩ := fail_err (unexpected_refuses _ _) h
  obtain ⟨_, h⟩ := fail_err (unexpected_refuses _ _) h
  obtain ⟨_, h⟩ := fail_inv h
  obtain ⟨_, h⟩ := fail_inv h
  split at h
  · rw [Parse.bind_eq (Parse.peekAt_rest _ _)] at h
    obtain ⟨_, h⟩ := fail_inv h
    split at h
    · rw [Parse.bind_ok] at h; obtain ⟨field, s₁, hp, h⟩ := h
      obtain ⟨hR₁, hK₁, hw, hok⟩ := parseClassField_wf _ _ _ hR hT hp
      simp only [Parse.pure_ok] at h; obtain ⟨rfl, rfl⟩ := h
      refine ⟨hR₁, hK₁, hw, ?_⟩
      intro depth l hl; simp only [ClassMember.lines, List.mem_singleton] at hl
      subst hl; exact hok
    · rw [Parse.pure_bind] at h
      split at h
      · rw [Parse.bind_ok] at h; obtain ⟨p, s₁, hp, h⟩ := h
        obtain ⟨hR₁, hK₁, hw, hok⟩ := parseOrdinaryClassCtor_wf _ _ _ hR hT hp
        simp only [Parse.pure_ok] at h; obtain ⟨rfl, rfl⟩ := h
        exact ⟨hR₁, hK₁, hw, hok⟩
      · rw [Parse.pure_bind] at h
        obtain ⟨_, h⟩ := fail_inv h
        rw [Parse.bind_ok] at h; obtain ⟨method, s₁, hp, h⟩ := h
        obtain ⟨hR₁, hK₁, hw, hok⟩ := parseClassMethod_wf _ _ _ hR hT hp
        simp only [Parse.pure_ok] at h; obtain ⟨rfl, rfl⟩ := h
        exact ⟨hR₁, hK₁, hw, hok⟩
  · rw [Parse.pure_bind] at h
    split at h
    · rw [Parse.bind_ok] at h; obtain ⟨field, s₁, hp, h⟩ := h
      obtain ⟨hR₁, hK₁, hw, hok⟩ := parseClassField_wf _ _ _ hR hT hp
      simp only [Parse.pure_ok] at h; obtain ⟨rfl, rfl⟩ := h
      refine ⟨hR₁, hK₁, hw, ?_⟩
      intro depth l hl; simp only [ClassMember.lines, List.mem_singleton] at hl
      subst hl; exact hok
    · rw [Parse.pure_bind] at h
      split at h
      · rw [Parse.bind_ok] at h; obtain ⟨p, s₁, hp, h⟩ := h
        obtain ⟨hR₁, hK₁, hw, hok⟩ := parseOrdinaryClassCtor_wf _ _ _ hR hT hp
        simp only [Parse.pure_ok] at h; obtain ⟨rfl, rfl⟩ := h
        exact ⟨hR₁, hK₁, hw, hok⟩
      · rw [Parse.pure_bind] at h
        obtain ⟨_, h⟩ := fail_inv h
        rw [Parse.bind_ok] at h; obtain ⟨method, s₁, hp, h⟩ := h
        obtain ⟨hR₁, hK₁, hw, hok⟩ := parseClassMethod_wf _ _ _ hR hT hp
        simp only [Parse.pure_ok] at h; obtain ⟨rfl, rfl⟩ := h
        exact ⟨hR₁, hK₁, hw, hok⟩

theorem parseOrdinaryClass_wf {T : Edition} (start : Pos) (exported : Bool) :
    GivesD T (Parse.parseOrdinaryClass start exported) := by
  intro s d s' hR hT hF hL h
  simp only [Parse.parseOrdinaryClass] at h
  rw [Parse.bind_ok] at h; obtain ⟨_, s₁, ha, h⟩ := h
  obtain ⟨hR₁, hK₁⟩ := discard_advance_ready hR ha
  have hT₁ : s₁.target = T := hK₁.target_eq.trans hT
  rw [Parse.bind_ok] at h; obtain ⟨name, s₂, hn, h⟩ := h
  have hnok := readName_words hR₁ hT₁ hn
  obtain ⟨nm, r₂, _, hnr, _, rfl, hR₂⟩ := readName_inv hR₁ hn
  rw [Parse.bind_eq (peek_eq' _)] at h
  rw [Parse.bind_ok] at h; obtain ⟨_, s₂', hreq, h⟩ := h
  obtain ⟨rfl, hsup⟩ := requireFeature_inv hreq
  obtain ⟨_, h⟩ := fail_inv h
  rw [Parse.bind_ok] at h; obtain ⟨lb, s₃, hlb, h⟩ := h
  obtain ⟨_, r₃, _, rfl, hR₃⟩ := expectPunct_inv hR₂ hlb
  rw [Parse.bind_eq (Parse.budget_eq _), Parse.bind_ok] at h
  obtain ⟨members, s₄, hms, h⟩ := h
  obtain ⟨hR₄, hK₄, hmw⟩ := (iterate_inv
    (I := fun a st => Ready st ∧ Kept (past (past s₁ nm r₂) lb r₃) st ∧
      ∀ m ∈ a.toList, m.wf T = true ∧ ClassMemberOK T m)
    (fun _ _ _ _ _ hI hst => blockStep_wf parseClassMember_wf
      (s₀ := past (past s₁ nm r₂) lb r₃) hT₁ hI hst)
    _ #[] _ members s₄ ⟨hR₃, Kept.refl _, by simp⟩ hms).1
  rw [Parse.bind_ok] at h; obtain ⟨rb, s₅, hrb, h⟩ := h
  obtain ⟨_, r₅, _, rfl, hR₅⟩ := expectPunct_inv hR₄ hrb
  split at h
  · exact absurd h (by simp only [Parse.bind_ok]; intro ⟨_, _, hf, _⟩; exact Parse.failAt_ne_ok _ _ _ _ _ hf)
  · rename_i hcount
    rw [Parse.pure_bind, Parse.bind_eq (Parse.spanFrom_eq _ _)] at h
    simp only [Parse.pure_ok] at h; obtain ⟨rfl, rfl⟩ := h
    refine ⟨hR₅, hK₁.trans ((Kept.past _ _ _).trans ((Kept.past _ _ _).trans
      (hK₄.trans (Kept.past _ _ _)))), ?_, ?_⟩
    · simp only [Decl.wf, ClassDecl.wf, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
      exact ⟨⟨⟨by simpa [hT₁] using hsup, by simpa [exprName] using hnr⟩,
        fun m hm => (hmw m hm).1⟩, by omega⟩
    · have he := exportWords_ok T exported
      intro l hl
      simp only [Decl.lines, ClassDecl.lines, List.mem_cons, List.mem_append,
        List.not_mem_nil, or_false] at hl
      rcases hl with (rfl | hl) | rfl
      · words_ok
      · obtain ⟨m, hm, hl⟩ := List.mem_flatMap.mp hl
        exact (hmw m hm).2 1 l hl
      · words_ok
theorem errorFieldStep_ready {T : Edition} {fs fs' : Array CtorParam} {b : Bool}
    {s s' : ParseState} (hR : Ready s) (hT : s.target = T)
    (h : Parse.errorFieldStep fs s = .ok (fs', b) s') :
    Ready s' ∧ Kept s s' := by
  obtain ⟨t, r, hs⟩ := hR.cons
  simp only [Parse.errorFieldStep] at h
  rw [Parse.bind_eq (Parse.peek_eq hs)] at h
  split at h
  · simp only [Parse.pure_ok, Prod.mk.injEq] at h
    obtain ⟨_, rfl⟩ := h
    exact ⟨hR, Kept.refl _⟩
  · rw [Parse.pure_bind, Parse.bind_ok] at h
    obtain ⟨f, s₁, hf, h⟩ := h
    obtain ⟨hR₁, hK₁, -, -⟩ := parseCtorParam_wf _ _ _ hR hT hf
    obtain ⟨_, h⟩ := pass_err (fun _ => ⟨_, _, rfl⟩) h
    obtain ⟨_, h⟩ := fail_inv h
    rw [Parse.bind_ok] at h
    obtain ⟨_, s₂, he, h⟩ := h
    obtain ⟨hR₂, hK₂⟩ := endStatement_inv hR₁ he
    simp only [Parse.pure_ok] at h
    obtain ⟨_, rfl⟩ := h
    exact ⟨hR₂, hK₁.trans hK₂⟩

theorem errorAssignmentStep_ready {pending pending' : List String × Option String} {b : Bool}
    {s s' : ParseState} (hR : Ready s)
    (h : Parse.errorAssignmentStep pending s = .ok (pending', b) s') :
    Ready s' ∧ Kept s s' := by
  rcases pending with ⟨pending, runtimeName⟩
  obtain ⟨t, r, hs⟩ := hR.cons
  simp only [Parse.errorAssignmentStep] at h
  rw [Parse.bind_eq (Parse.peek_eq hs)] at h
  split at h
  · simp only [Parse.pure_ok] at h
    obtain ⟨_, rfl⟩ := h
    exact ⟨hR, Kept.refl _⟩
  · rw [Parse.pure_bind] at h
    obtain ⟨_, h⟩ := pass_err (fun _ => ⟨_, _, rfl⟩) h
    rw [Parse.bind_ok] at h
    obtain ⟨_, s₁, ha, h⟩ := h
    obtain ⟨hR₁, hK₁⟩ := discard_advance_ready hR ha
    rw [Parse.bind_ok] at h
    obtain ⟨dot, s₂, hd, h⟩ := h
    obtain ⟨_, r₂, _, rfl, hR₂⟩ := expectPunct_inv hR₁ hd
    rw [Parse.bind_ok] at h
    obtain ⟨name, s₃, hn, h⟩ := h
    obtain ⟨nt, r₃, _, _, _, rfl, hR₃⟩ := readName_inv hR₂ hn
    split at h
    · simp only [Parse.errorNameAssignment] at h
      obtain ⟨_, h⟩ := fail_inv h
      rw [Parse.bind_eq (show (get : ParseM ParseState) (past (past s₁ dot r₂) nt r₃) =
        .ok (past (past s₁ dot r₂) nt r₃) (past (past s₁ dot r₂) nt r₃) from rfl)] at h
      obtain ⟨_, h⟩ := fail_inv h
      rw [Parse.bind_ok] at h
      obtain ⟨eq, s₄, heq, h⟩ := h
      obtain ⟨_, r₄, _, rfl, hR₄⟩ := expectPunct_inv hR₃ heq
      rw [Parse.bind_ok] at h
      obtain ⟨literal, s₅, hv, h⟩ := h
      obtain ⟨hR₅, hK₅⟩ := advance_ready hR₄ hv
      cases hk : literal.kind <;> simp only [hk] at h
      all_goals try exact absurd h (Parse.failAt_ne_ok _ _ _ _ _)
      rw [Parse.bind_ok] at h
      obtain ⟨_, s₆, he, h⟩ := h
      obtain ⟨hR₆, hK₆⟩ := endStatement_inv hR₅ he
      simp only [Parse.pure_ok] at h
      obtain ⟨_, rfl⟩ := h
      exact ⟨hR₆, hK₁.trans ((Kept.past _ _ _).trans
        ((Kept.past _ _ _).trans ((Kept.past _ _ _).trans (hK₅.trans hK₆))))⟩
    · obtain ⟨_, h⟩ := pass_err (fun _ => ⟨_, _, rfl⟩) h
      obtain ⟨_, h⟩ := pass_err (fun _ => ⟨_, _, rfl⟩) h
      rw [Parse.bind_ok] at h
      obtain ⟨eq, s₄, heq, h⟩ := h
      obtain ⟨_, r₄, _, rfl, hR₄⟩ := expectPunct_inv hR₃ heq
      rw [Parse.bind_ok] at h
      obtain ⟨value, s₅, hv, h⟩ := h
      obtain ⟨vt, r₅, _, _, _, rfl, hR₅⟩ := readName_inv hR₄ hv
      obtain ⟨_, h⟩ := pass_err (fun _ => ⟨_, _, rfl⟩) h
      rw [Parse.bind_ok] at h
      obtain ⟨_, s₆, he, h⟩ := h
      obtain ⟨hR₆, hK₆⟩ := endStatement_inv hR₅ he
      simp only [Parse.pure_ok] at h
      obtain ⟨_, rfl⟩ := h
      exact ⟨hR₆, hK₁.trans ((Kept.past _ _ _).trans ((Kept.past _ _ _).trans
        ((Kept.past _ _ _).trans ((Kept.past _ _ _).trans hK₆))))⟩

theorem errorFieldParams_wf {T : Edition} {fields params : Array CtorParam}
    (hp : ∀ p ∈ params.toList, p.param.wf = true ∧ WordsOK T p.words) :
    ∀ p ∈ (Parse.errorFieldParams fields params).toList,
      p.param.wf = true ∧ WordsOK T p.words := by
  intro p hmem
  simp only [Parse.errorFieldParams, Array.toList_map, List.mem_map] at hmem
  obtain ⟨q, hq, rfl⟩ := hmem
  obtain ⟨hwf, hw⟩ := hp q hq
  have hparam : WordsOK T q.param.words := by
    intro w h
    exact hw w (by simp [CtorParam.words, h])
  split
  · exact ⟨hwf, hw⟩
  · refine ⟨hwf, ?_⟩
    exact WordsOK.cons (by simp [Word.ok, identWord, TokenKind.ok]; decide) hparam
 

theorem parseClass_wf {T : Edition} (start : Pos) (exported : Bool) :
    GivesD T (Parse.parseClass start exported) := by
  intro s d s' hR hT hF hL h
  simp only [Parse.parseClass] at h
  rw [Parse.bind_ok] at h; obtain ⟨_, s₁, hadv, h⟩ := h
  obtain ⟨hR₁, hK₁⟩ := discard_advance_ready hR hadv
  have hT₁ : s₁.target = T := hK₁.target_eq.trans hT
  rw [Parse.bind_ok] at h; obtain ⟨name, s₂, hn, h⟩ := h
  have hnok := readName_words hR₁ hT₁ hn
  obtain ⟨tn, r₂, _, hnr, _, rfl, hR₂⟩ := readName_inv hR₁ hn
  -- `extends`
  obtain ⟨x, r₃, hs₃⟩ := hR₂.cons
  rw [Parse.bind_eq (Parse.peek_eq hs₃)] at h
  obtain ⟨hx, h⟩ := pass_err (refuseClass_refuses _) h
  have hxne : x.kind ≠ .eof := by simp [Token.isKeyword] at hx; rw [hx]; simp
  rw [Parse.bind_eq (Parse.discard_eq (advance_past hR₂ hs₃ hxne))] at h
  have hR₃ := hR₂.past hs₃ (hR₂.more hs₃ hxne)
  -- `Error`
  obtain ⟨y, r₄, hs₄⟩ := hR₃.cons
  rw [Parse.bind_eq (Parse.peek_eq hs₄)] at h
  obtain ⟨hy, h⟩ := pass_err (refuseClass_refuses _) h
  have hyne : y.kind ≠ .eof := by simp [Token.isIdent] at hy; rw [hy]; simp
  rw [Parse.bind_eq (Parse.discard_eq (advance_past hR₃ hs₄ hyne))] at h
  have hR₄ := hR₃.past hs₄ (hR₃.more hs₄ hyne)
  -- `{`
  rw [Parse.bind_ok] at h; obtain ⟨lb, s₅, hlb, h⟩ := h
  obtain ⟨_, r₅, _, rfl, hR₅⟩ := expectPunct_inv hR₄ hlb
  have hK₅ : Kept s (past (past (past (past s₁ tn r₂) x r₃) y r₄) lb r₅) :=
    hK₁.trans ((Kept.past _ _ _).trans ((Kept.past _ _ _).trans ((Kept.past _ _ _).trans (Kept.past _ _ _))))
  have hT₅ : (past (past (past (past s₁ tn r₂) x r₃) y r₄) lb r₅).target = T := hK₅.target_eq.trans hT
  rw [Parse.bind_eq (Parse.budget_eq _), Parse.bind_ok] at h
  obtain ⟨fields, sf, hf, h⟩ := h
  obtain ⟨hRf, hKf⟩ := (iterate_inv
    (I := fun _ st => Ready st ∧ Kept (past (past (past (past s₁ tn r₂) x r₃) y r₄) lb r₅) st)
    (fun _ _ _ _ _ hI hst => by
      obtain ⟨hr, hk⟩ := errorFieldStep_ready hI.1 (hI.2.target_eq.trans hT₅) hst
      exact ⟨hr, hI.2.trans hk⟩)
    _ #[] _ fields sf ⟨hR₅, Kept.refl _⟩ hf).1
  have hKf₀ := hK₅.trans hKf
  obtain ⟨z, r₆, hs₆⟩ := hRf.cons
  rw [Parse.bind_eq (Parse.peek_eq hs₆)] at h
  by_cases hz : z.isPunct "}" = true
  · have hzne : z.kind ≠ .eof := by simp [Token.isPunct] at hz; rw [hz]; simp
    rw [if_pos hz] at h
    obtain ⟨_, h⟩ := pass_err (fun _ => ⟨_, _, rfl⟩) h
    rw [Parse.bind_eq (Parse.discard_eq (advance_past hRf hs₆ hzne)),
      Parse.bind_eq (Parse.spanFrom_eq _ _)] at h
    simp only [Parse.pure_ok] at h; obtain ⟨rfl, rfl⟩ := h
    exact ⟨hRf.past hs₆ (hRf.more hs₆ hzne), hKf₀.trans (Kept.past _ _ _),
      by simpa [Decl.wf, ctorWF, exprName] using hnr, DeclOK.errorClass hnok (fun _ _ _ h => by cases h)⟩
  · rw [if_neg hz] at h
    -- `constructor (`
    obtain ⟨hzc, h⟩ := pass_err (refuseClass_refuses _) h
    have hzne : z.kind ≠ .eof := by simp [Token.isIdent] at hzc; rw [hzc]; simp
    rw [Parse.bind_eq (Parse.discard_eq (advance_past hRf hs₆ hzne))] at h
    have hR₆ := hRf.past hs₆ (hRf.more hs₆ hzne)
    rw [Parse.bind_ok] at h; obtain ⟨lp, s₇, hlp, h⟩ := h
    obtain ⟨_, r₇, _, rfl, hR₇⟩ := expectPunct_inv hR₆ hlp
    have hK₇ : Kept s (past (past sf z r₆) lp r₇) :=
      hKf₀.trans ((Kept.past _ _ _).trans (Kept.past _ _ _))
    have hT₇ : (past (past sf z r₆) lp r₇).target = T := hK₇.target_eq.trans hT
    rw [Parse.bind_eq (Parse.budget_eq _), Parse.bind_ok] at h
    obtain ⟨params, s₈, hps, h⟩ := h
    obtain ⟨hR₈, hK₈, hpw⟩ := (iterate_inv
      (I := fun a st => Ready st ∧ Kept (past (past sf z r₆) lp r₇) st ∧
        ∀ q ∈ a.toList, q.param.wf = true ∧ WordsOK T q.words)
      (fun _ _ _ _ _ hI hst => listStep_wf parseCtorParam_wf
        (fun _ _ _ h' => by simp only [Parse.pure_ok] at h'; exact h'.2.symm)
        (s₀ := past (past sf z r₆) lp r₇)
        hT₇ hI hst)
      _ #[] _ params s₈ ⟨hR₇, Kept.refl _, by simp⟩ hps).1
    obtain ⟨_, h⟩ := pass_err (fun _ => ⟨_, _, rfl⟩) h
    obtain ⟨_, h⟩ := pass_err (fun _ => ⟨_, _, rfl⟩) h
    -- `) {`
    rw [Parse.bind_ok] at h; obtain ⟨rp, s₉, hrp, h⟩ := h
    obtain ⟨_, r₉, _, rfl, hR₉⟩ := expectPunct_inv hR₈ hrp
    rw [Parse.bind_ok] at h; obtain ⟨cb, s₁₀, hcb, h⟩ := h
    obtain ⟨_, r₁₀, _, rfl, hR₁₀⟩ := expectPunct_inv hR₉ hcb
    have hK₁₀ : Kept s (past (past s₈ rp r₉) cb r₁₀) :=
      hK₇.trans (hK₈.trans ((Kept.past _ _ _).trans (Kept.past _ _ _)))
    -- `super`
    obtain ⟨w, r₁₁, hs₁₁⟩ := hR₁₀.cons
    rw [Parse.bind_eq (Parse.peek_eq hs₁₁)] at h
    obtain ⟨hw, h⟩ := pass_err (refuseClass_refuses _) h
    have hwne : w.kind ≠ .eof := by simp [Token.isKeyword] at hw; rw [hw]; simp
    rw [Parse.bind_eq (Parse.discard_eq (advance_past hR₁₀ hs₁₁ hwne))] at h
    have hR₁₁ := hR₁₀.past hs₁₁ (hR₁₀.more hs₁₁ hwne)
    have hK₁₁ : Kept s (past (past (past s₈ rp r₉) cb r₁₀) w r₁₁) := hK₁₀.trans (Kept.past _ _ _)
    -- `( message )`
    rw [Parse.bind_ok] at h
    obtain ⟨mlp, sm₁, hmlp, h⟩ := h
    obtain ⟨_, rm₁, _, rfl, hRm₁⟩ := expectPunct_inv hR₁₁ hmlp
    rw [Parse.bind_eq (Parse.budget_eq _), Parse.bind_eq (Parse.budget_eq _), Parse.bind_ok] at h
    obtain ⟨message, sm₂, hmessage, h⟩ := h
    have hTm₁ : (past (past (past (past s₈ rp r₉) cb r₁₀) w r₁₁) mlp rm₁).target = T :=
      hK₁₁.target_eq.trans hT
    have gm := (exprs_give T (blocks_give T _) _).1 _ _ _ hRm₁ hTm₁ hmessage
    have gms := (exprs_stop T (blocks_give T _) _).1 _ _ _ hRm₁ hTm₁ hmessage
    rw [Parse.bind_ok] at h
    obtain ⟨mrp, sm₃, hmrp, h⟩ := h
    obtain ⟨hmrpk, rm₃, hsm₃, rfl, hR₁₂⟩ := expectPunct_inv gm.ready hmrp
    have hK₁₂ := (Kept.past _ mlp rm₁).trans (gm.kept.trans (Kept.past _ mrp rm₃))
    have hmw : message.wfParen T = true := by
      simp only [Expr.wfParen, Bool.and_eq_true]
      exact ⟨gm.wf, gm.afterAt _ (followsAt_next (.inr rfl) gm.ready gms
        (.of_punct hsm₃ hmrpk (.inr (.inl rfl))))⟩
    have hmok := gm.ok
    -- `;`, `}` and `}`
    rw [Parse.bind_ok] at h; obtain ⟨_, s₁₃, hend, h⟩ := h
    obtain ⟨hR₁₃, hK₁₃⟩ := endStatement_inv hR₁₂ hend
    rw [Parse.bind_eq (Parse.budget_eq _), Parse.bind_ok] at h
    obtain ⟨pending, sa, ha, h⟩ := h
    obtain ⟨hRa, hKa⟩ := (iterate_inv
      (I := fun _ st => Ready st ∧ Kept s₁₃ st)
      (fun _ _ _ _ _ hI hst => by
        obtain ⟨hr, hk⟩ := errorAssignmentStep_ready hI.1 hst
        exact ⟨hr, hI.2.trans hk⟩)
      _ _ _ pending sa ⟨hR₁₃, Kept.refl _⟩ ha).1
    obtain ⟨_, h⟩ := pass_err (fun _ => ⟨_, _, rfl⟩) h
    obtain ⟨v, r₁₄, hs₁₄⟩ := hRa.cons
    rw [Parse.bind_eq (Parse.peek_eq hs₁₄)] at h
    obtain ⟨hv, h⟩ := pass_err (refuseClass_refuses _) h
    have hvne : v.kind ≠ .eof := by simp [Token.isPunct] at hv; rw [hv]; simp
    rw [Parse.bind_eq (Parse.discard_eq (advance_past hRa hs₁₄ hvne))] at h
    have hR₁₄ := hRa.past hs₁₄ (hRa.more hs₁₄ hvne)
    rw [Parse.bind_ok] at h; obtain ⟨rb, s₁₅, hrb, h⟩ := h
    obtain ⟨_, r₁₅, _, rfl, hR₁₅⟩ := expectPunct_inv hR₁₄ hrb
    rw [Parse.bind_eq (Parse.spanFrom_eq _ _)] at h
    simp only [Parse.pure_ok] at h; obtain ⟨rfl, rfl⟩ := h
    have hpw' := errorFieldParams_wf (fields := fields) hpw
    refine ⟨hR₁₅, hK₁₁.trans (hK₁₂.trans (hK₁₃.trans (hKa.trans ((Kept.past _ _ _).trans (Kept.past _ _ _))))), ?_,
      DeclOK.errorClass hnok (fun ps m n hc => ?_)⟩
    · simp only [Decl.wf, ctorWF, Bool.and_eq_true, List.all_eq_true]
      exact ⟨by simpa [exprName] using hnr, fun q hq => (hpw' q (by simpa using hq)).1, hmw⟩
    · cases hc
      exact ⟨fun q hq => (hpw' q (by simpa using hq)).2, hmok⟩

theorem importTail_wf {T : Edition} {s₀ : ParseState} (hT : s₀.target = T)
    {names names' : Array ImportName} {nt : Token} {ty : Bool} {name : String} {b : Bool} {s s' : ParseState}
    (hR : Ready s) (hK : Kept s₀ s) (hall : ∀ n ∈ names.toList, n.ok = true ∧ WordsOK T n.words)
    (hname : exprName name = true) (hnok : Word.ok T (identWord name) = true)
    (h : Parse.importTail names nt ty name s = .ok (names', b) s') :
    Ready s' ∧ Kept s₀ s' ∧ ∀ n ∈ names'.toList, n.ok = true ∧ WordsOK T n.words := by
  simp only [Parse.importTail] at h
  rw [Parse.bind_ok] at h
  obtain ⟨al, s₁, hra, h⟩ := h
  obtain ⟨hR₁, hK₁, hal, halw⟩ : Ready s₁ ∧ Kept s s₁ ∧ al.all exprName = true ∧
      ∀ a, al = some a → Word.ok T (identWord a) = true := by
    simp only [Parse.readAlias] at hra
    obtain ⟨x, r, hs⟩ := hR.cons
    rw [Parse.bind_eq (Parse.peek_eq hs)] at hra
    by_cases has : x.isIdent "as" = true
    · rw [if_pos has] at hra
      have hxne : x.kind ≠ .eof := by simp only [Token.isIdent, beq_iff_eq] at has; rw [has]; simp
      rw [Parse.bind_eq (Parse.discard_eq (advance_past hR hs hxne)), Parse.bind_ok] at hra
      obtain ⟨a, s₂, hn, hra⟩ := hra
      have hRp := hR.past hs (hR.more hs hxne)
      have hw := readName_words hRp ((Kept.past _ _ _).target_eq.trans (hK.target_eq.trans hT)) hn
      obtain ⟨tn, r₂, _, hnr, _, rfl, hR₂⟩ := readName_inv hRp hn
      simp only [Parse.pure_ok] at hra
      obtain ⟨rfl, rfl⟩ := hra
      exact ⟨hR₂, (Kept.past _ _ _).trans (Kept.past _ _ _), by simpa [exprName] using hnr,
        fun a' h' => by cases h'; exact hw⟩
    · rw [if_neg has] at hra
      simp only [Parse.pure_ok] at hra
      obtain ⟨rfl, rfl⟩ := hra
      exact ⟨hR, Kept.refl _, rfl, fun _ h => by cases h⟩
  obtain ⟨hc, h⟩ := fail_inv h
  obtain ⟨z, r₃, hs₃⟩ := hR₁.cons
  rw [Parse.bind_eq (Parse.peek_eq hs₃)] at h
  have hall' : ∀ n ∈ (names.push { span := nt.span, typeOnly := ty, name, alias := al }).toList,
      n.ok = true ∧ WordsOK T n.words := by
    intro n hn'
    simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hn'
    rcases hn' with hn' | rfl
    · exact hall n hn'
    · refine ⟨?_, ImportName.wordsOK _ hnok halw⟩
      simp only [ImportName.ok, hname, hal, Bool.true_and]
      revert hc; cases al <;> cases ty <;> simp
  have hK₂ : Kept s₀ s₁ := hK.trans hK₁
  by_cases hcm : z.isPunct "," = true
  · have hzne : z.kind ≠ .eof := by simp [Token.isPunct] at hcm; rw [hcm]; simp
    rw [if_pos hcm, Parse.bind_eq (Parse.discard_eq (advance_past hR₁ hs₃ hzne))] at h
    simp only [Parse.pure_ok, Prod.mk.injEq] at h; obtain ⟨⟨rfl, _⟩, rfl⟩ := h
    exact ⟨hR₁.past hs₃ (hR₁.more hs₃ hzne), hK₂.trans (Kept.past _ _ _), hall'⟩
  rw [if_neg hcm] at h
  obtain ⟨_, h⟩ := fail_err (unexpected_refuses _ _) h
  simp only [Parse.pure_ok, Prod.mk.injEq] at h; obtain ⟨⟨rfl, _⟩, rfl⟩ := h
  exact ⟨hR₁, hK₂, hall'⟩

theorem importStep_wf {T : Edition} {ct : Bool} {s₀ : ParseState} (hT : s₀.target = T)
    {names names' : Array ImportName} {b : Bool} {s s' : ParseState}
    (hI : Ready s ∧ Kept s₀ s ∧ ∀ n ∈ names.toList, n.ok = true ∧ WordsOK T n.words)
    (h : Parse.importStep ct names s = .ok (names', b) s') :
    Ready s' ∧ Kept s₀ s' ∧ ∀ n ∈ names'.toList, n.ok = true ∧ WordsOK T n.words := by
  obtain ⟨hR, hK, hall⟩ := hI
  obtain ⟨x, r, hs⟩ := hR.cons
  simp only [Parse.importStep] at h
  rw [Parse.bind_eq (Parse.peek_eq hs)] at h
  by_cases hc : x.isPunct "}" = true
  · rw [if_pos hc] at h; simp only [Parse.pure_ok, Prod.mk.injEq] at h; obtain ⟨⟨rfl, _⟩, rfl⟩ := h
    exact ⟨hR, hK, hall⟩
  rw [if_neg hc, Parse.pure_bind, Parse.bind_eq (Parse.peekAt_rest s 1)] at h
  obtain ⟨_, h⟩ := fail_inv h
  obtain ⟨s₁, hR₁, hK₁, h⟩ := seq_advance hR h
  obtain ⟨y, r₁, hs₁⟩ := hR₁.cons
  rw [Parse.bind_eq (Parse.peek_eq hs₁), Parse.bind_ok] at h
  obtain ⟨name, s₂, hn, h⟩ := h
  have hnok := readName_words hR₁ (hK₁.target_eq.trans (hK.target_eq.trans hT)) hn
  obtain ⟨tn, r₂, _, hnr, _, rfl, hR₂⟩ := readName_inv hR₁ hn
  exact importTail_wf hT hR₂ (hK.trans (hK₁.trans (Kept.past _ _ _))) hall (by simpa [exprName] using hnr) hnok h

theorem parseImport_wf {T : Edition} (start : Pos) : GivesD T (Parse.parseImport start) := by
  intro s d s' hR hT hF hL h
  simp only [Parse.parseImport] at h
  rw [Parse.bind_ok] at h; obtain ⟨_, s₁, hadv, h⟩ := h
  obtain ⟨hR₁, hK₁⟩ := discard_advance_ready hR hadv
  obtain ⟨x, r, hs⟩ := hR₁.cons
  rw [Parse.bind_eq (Parse.peek_eq hs), Parse.bind_eq (Parse.peekAt_rest s₁ 1)] at h
  by_cases hct : (x.isIdent "type" && (s₁.rest[1]?.getD s₁.eof).isPunct "{") = true
  · have hxne : x.kind ≠ .eof := by
      simp only [Bool.and_eq_true, Token.isIdent, beq_iff_eq] at hct; rw [hct.1]; simp
    have hRp := hR₁.past hs (hR₁.more hs hxne)
    have hKp : Kept s (past s₁ x r) := hK₁.trans (Kept.past _ _ _)
    rw [if_pos hct, Parse.bind_eq (Parse.discard_eq (advance_past hR₁ hs hxne)), Parse.pure_bind] at h
    obtain ⟨y, r₂, hs₂⟩ := hRp.cons
    rw [Parse.bind_eq (Parse.peek_eq hs₂)] at h
    obtain ⟨hlb, h⟩ := pass_err (refuseImport_refuses _) h
    have hyne : y.kind ≠ .eof := by simp [Token.isPunct] at hlb; rw [hlb]; simp
    rw [Parse.bind_eq (Parse.discard_eq (advance_past hRp hs₂ hyne)), Parse.bind_eq (Parse.budget_eq _),
      Parse.bind_ok] at h
    obtain ⟨names, s₃, hns, h⟩ := h
    obtain ⟨hR₃, hK₃, hnw⟩ := (iterate_inv
      (I := fun a st => Ready st ∧ Kept (past (past s₁ x r) y r₂) st ∧
        ∀ n ∈ a.toList, n.ok = true ∧ WordsOK T n.words)
      (fun _ _ _ _ _ hI hst => importStep_wf (s₀ := past (past s₁ x r) y r₂) (hK₁.target_eq.trans hT) hI hst) _ #[]
      _ names s₃
      ⟨hRp.past hs₂ (hRp.more hs₂ hyne), Kept.refl _, by simp⟩ hns).1
    rw [Parse.bind_ok] at h; obtain ⟨close, s₄, hcl, h⟩ := h
    obtain ⟨_, r₄, _, rfl, hR₄⟩ := expectPunct_inv hR₃ hcl
    obtain ⟨hne, h⟩ := fail_inv h
    obtain ⟨z, r₅, hs₅⟩ := hR₄.cons
    rw [Parse.bind_eq (Parse.peek_eq hs₅)] at h
    obtain ⟨hfrom, h⟩ := pass_err (unexpected_refuses _ _) h
    have hzne : z.kind ≠ .eof := by simp [Token.isIdent] at hfrom; rw [hfrom]; simp
    have hR₅ := hR₄.past hs₅ (hR₄.more hs₅ hzne)
    rw [Parse.bind_eq (Parse.discard_eq (advance_past hR₄ hs₅ hzne)), Parse.bind_ok] at h
    obtain ⟨t, s₆, hadv2, h⟩ := h
    obtain ⟨w, r₆, hs₆⟩ := hR₅.cons
    obtain ⟨rfl, hpast⟩ := advance_inv hR₅ hs₆ hadv2
    generalize hk : t.kind = k at h hpast
    cases k with
    | string source =>
      obtain ⟨rfl, hR₆⟩ := hpast (by simp)
      simp only at h
      rw [Parse.bind_ok] at h; obtain ⟨_, s₇, hend, h⟩ := h
      obtain ⟨hR₇, hK₇⟩ := endStatement_inv hR₆ hend
      rw [Parse.bind_eq (Parse.spanFrom_eq _ _)] at h
      simp only [Parse.pure_ok] at h; obtain ⟨rfl, rfl⟩ := h
      refine ⟨hR₇, hKp.trans ((Kept.past _ _ _).trans (hK₃.trans ((Kept.past _ _ _).trans
        ((Kept.past _ _ _).trans ((Kept.past _ _ _).trans hK₇))))), ?_,
        DeclOK.import (fun n hn => (hnw n (by simpa using hn)).2)⟩
      simp only [Decl.wf, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true']
      exact ⟨by simpa using hne, fun n hn => (hnw n (by simpa using hn)).1⟩
    | _ => simp at h
  · rw [if_neg hct, Parse.pure_bind] at h
    obtain ⟨y, r₂, hs₂⟩ := hR₁.cons
    rw [Parse.bind_eq (Parse.peek_eq hs₂)] at h
    obtain ⟨hlb, h⟩ := pass_err (refuseImport_refuses _) h
    have hyne : y.kind ≠ .eof := by simp [Token.isPunct] at hlb; rw [hlb]; simp
    rw [Parse.bind_eq (Parse.discard_eq (advance_past hR₁ hs₂ hyne)), Parse.bind_eq (Parse.budget_eq _),
      Parse.bind_ok] at h
    obtain ⟨names, s₃, hns, h⟩ := h
    obtain ⟨hR₃, hK₃, hnw⟩ := (iterate_inv
      (I := fun a st => Ready st ∧ Kept (past s₁ y r₂) st ∧
        ∀ n ∈ a.toList, n.ok = true ∧ WordsOK T n.words)
      (fun _ _ _ _ _ hI hst => importStep_wf (s₀ := past s₁ y r₂) (hK₁.target_eq.trans hT) hI hst) _ #[] _ names s₃
      ⟨hR₁.past hs₂ (hR₁.more hs₂ hyne), Kept.refl _, by simp⟩ hns).1
    rw [Parse.bind_ok] at h; obtain ⟨close, s₄, hcl, h⟩ := h
    obtain ⟨_, r₄, _, rfl, hR₄⟩ := expectPunct_inv hR₃ hcl
    obtain ⟨hne, h⟩ := fail_inv h
    obtain ⟨z, r₅, hs₅⟩ := hR₄.cons
    rw [Parse.bind_eq (Parse.peek_eq hs₅)] at h
    obtain ⟨hfrom, h⟩ := pass_err (unexpected_refuses _ _) h
    have hzne : z.kind ≠ .eof := by simp [Token.isIdent] at hfrom; rw [hfrom]; simp
    have hR₅ := hR₄.past hs₅ (hR₄.more hs₅ hzne)
    rw [Parse.bind_eq (Parse.discard_eq (advance_past hR₄ hs₅ hzne)), Parse.bind_ok] at h
    obtain ⟨t, s₆, hadv2, h⟩ := h
    obtain ⟨w, r₆, hs₆⟩ := hR₅.cons
    obtain ⟨rfl, hpast⟩ := advance_inv hR₅ hs₆ hadv2
    generalize hk : t.kind = k at h hpast
    cases k with
    | string source =>
      obtain ⟨rfl, hR₆⟩ := hpast (by simp)
      simp only at h
      rw [Parse.bind_ok] at h; obtain ⟨_, s₇, hend, h⟩ := h
      obtain ⟨hR₇, hK₇⟩ := endStatement_inv hR₆ hend
      rw [Parse.bind_eq (Parse.spanFrom_eq _ _)] at h
      simp only [Parse.pure_ok] at h; obtain ⟨rfl, rfl⟩ := h
      refine ⟨hR₇, hK₁.trans ((Kept.past _ _ _).trans (hK₃.trans ((Kept.past _ _ _).trans
        ((Kept.past _ _ _).trans ((Kept.past _ _ _).trans hK₇))))), ?_,
        DeclOK.import (fun n hn => (hnw n (by simpa using hn)).2)⟩
      simp only [Decl.wf, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true']
      exact ⟨by simpa using hne, fun n hn => (hnw n (by simpa using hn)).1⟩
    | _ => simp at h

theorem parseExportList_wf {T : Edition} (start : Pos) : GivesD T (Parse.parseExportList start) := by
  intro s d s' hR hT hF hL h
  simp only [Parse.parseExportList] at h
  obtain ⟨x, r, hs⟩ := hR.cons
  rw [Parse.bind_eq (Parse.peek_eq hs)] at h
  by_cases hct : x.isIdent "type" = true
  · have hxne : x.kind ≠ .eof := by simp only [Token.isIdent, beq_iff_eq] at hct; rw [hct]; simp
    have HR := hR.past hs (hR.more hs hxne)
    have HK : Kept s (past s x r) := Kept.past _ _ _
    rw [if_pos hct, Parse.bind_eq (Parse.discard_eq (advance_past hR hs hxne)), Parse.pure_bind] at h
    rw [Parse.bind_ok] at h; obtain ⟨_, s₂, hadv, h⟩ := h
    obtain ⟨hR₂, hK₂⟩ := discard_advance_ready HR hadv
    rw [Parse.bind_eq (Parse.budget_eq _), Parse.bind_ok] at h
    obtain ⟨names, s₃, hns, h⟩ := h
    obtain ⟨hR₃, hK₃, hnw⟩ := (iterate_inv
      (I := fun a st => Ready st ∧ Kept s₂ st ∧ ∀ n ∈ a.toList, n.ok = true ∧ WordsOK T n.words)
      (fun _ _ _ _ _ hI hst => importStep_wf (s₀ := s₂) (hK₂.target_eq.trans (HK.target_eq.trans hT)) hI hst) _ #[]
      _ names s₃ ⟨hR₂, Kept.refl _, by simp⟩ hns).1
    rw [Parse.bind_ok] at h; obtain ⟨close, s₄, hcl, h⟩ := h
    obtain ⟨_, r₄, _, rfl, hR₄⟩ := expectPunct_inv hR₃ hcl
    obtain ⟨hne, h⟩ := fail_inv h
    have hwf : ∀ sp src, (Decl.exports sp names.toList src).wf T = true := by
      intro _ _
      simp only [Decl.wf, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true']
      exact ⟨by simpa using hne, fun n hn => (hnw n (by simpa using hn)).1⟩
    have hok : ∀ sp' src', DeclOK T (.exports sp' names.toList src') :=
      fun _ _ => DeclOK.exports (fun n hn => (hnw n (by simpa using hn)).2)
    have hKK : Kept s (past s₃ close r₄) := HK.trans (hK₂.trans (hK₃.trans (Kept.past _ _ _)))
    obtain ⟨z, r₅, hs₅⟩ := hR₄.cons
    rw [Parse.bind_eq (Parse.peek_eq hs₅)] at h
    by_cases hfr : (!z.isIdent "from") = true
    · rw [if_pos hfr, Parse.bind_ok] at h; obtain ⟨_, s₇, hend, h⟩ := h
      obtain ⟨hR₇, hK₇⟩ := endStatement_inv hR₄ hend
      rw [Parse.bind_eq (Parse.spanFrom_eq _ _)] at h
      simp only [Parse.pure_ok] at h; obtain ⟨rfl, rfl⟩ := h
      exact ⟨hR₇, hKK.trans hK₇, hwf _ _, hok _ _⟩
    · rw [if_neg hfr, Parse.pure_bind] at h
      have hzne : z.kind ≠ .eof := by simp [Token.isIdent] at hfr; rw [hfr]; simp
      have hR₅ := hR₄.past hs₅ (hR₄.more hs₅ hzne)
      rw [Parse.bind_eq (Parse.discard_eq (advance_past hR₄ hs₅ hzne)), Parse.bind_ok] at h
      obtain ⟨t, s₆, hadv2, h⟩ := h
      obtain ⟨w, r₆, hs₆⟩ := hR₅.cons
      obtain ⟨rfl, hpast⟩ := advance_inv hR₅ hs₆ hadv2
      generalize hk : t.kind = k at h hpast
      cases k with
      | string source =>
        obtain ⟨rfl, hR₆⟩ := hpast (by simp)
        simp only at h
        rw [Parse.bind_ok] at h; obtain ⟨_, s₇, hend, h⟩ := h
        obtain ⟨hR₇, hK₇⟩ := endStatement_inv hR₆ hend
        rw [Parse.bind_eq (Parse.spanFrom_eq _ _)] at h
        simp only [Parse.pure_ok] at h; obtain ⟨rfl, rfl⟩ := h
        exact ⟨hR₇, hKK.trans ((Kept.past _ _ _).trans ((Kept.past _ _ _).trans hK₇)),
          hwf _ _, hok _ _⟩
      | _ => simp at h
  · rw [if_neg hct, Parse.pure_bind] at h
    have HR := hR
    have HK : Kept s s := Kept.refl _
    rw [Parse.bind_ok] at h; obtain ⟨_, s₂, hadv, h⟩ := h
    obtain ⟨hR₂, hK₂⟩ := discard_advance_ready HR hadv
    rw [Parse.bind_eq (Parse.budget_eq _), Parse.bind_ok] at h
    obtain ⟨names, s₃, hns, h⟩ := h
    obtain ⟨hR₃, hK₃, hnw⟩ := (iterate_inv
      (I := fun a st => Ready st ∧ Kept s₂ st ∧ ∀ n ∈ a.toList, n.ok = true ∧ WordsOK T n.words)
      (fun _ _ _ _ _ hI hst => importStep_wf (s₀ := s₂) (hK₂.target_eq.trans (HK.target_eq.trans hT)) hI hst) _ #[]
      _ names s₃ ⟨hR₂, Kept.refl _, by simp⟩ hns).1
    rw [Parse.bind_ok] at h; obtain ⟨close, s₄, hcl, h⟩ := h
    obtain ⟨_, r₄, _, rfl, hR₄⟩ := expectPunct_inv hR₃ hcl
    obtain ⟨hne, h⟩ := fail_inv h
    have hwf : ∀ sp src, (Decl.exports sp names.toList src).wf T = true := by
      intro _ _
      simp only [Decl.wf, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true']
      exact ⟨by simpa using hne, fun n hn => (hnw n (by simpa using hn)).1⟩
    have hok : ∀ sp' src', DeclOK T (.exports sp' names.toList src') :=
      fun _ _ => DeclOK.exports (fun n hn => (hnw n (by simpa using hn)).2)
    have hKK : Kept s (past s₃ close r₄) := HK.trans (hK₂.trans (hK₃.trans (Kept.past _ _ _)))
    obtain ⟨z, r₅, hs₅⟩ := hR₄.cons
    rw [Parse.bind_eq (Parse.peek_eq hs₅)] at h
    by_cases hfr : (!z.isIdent "from") = true
    · rw [if_pos hfr, Parse.bind_ok] at h; obtain ⟨_, s₇, hend, h⟩ := h
      obtain ⟨hR₇, hK₇⟩ := endStatement_inv hR₄ hend
      rw [Parse.bind_eq (Parse.spanFrom_eq _ _)] at h
      simp only [Parse.pure_ok] at h; obtain ⟨rfl, rfl⟩ := h
      exact ⟨hR₇, hKK.trans hK₇, hwf _ _, hok _ _⟩
    · rw [if_neg hfr, Parse.pure_bind] at h
      have hzne : z.kind ≠ .eof := by simp [Token.isIdent] at hfr; rw [hfr]; simp
      have hR₅ := hR₄.past hs₅ (hR₄.more hs₅ hzne)
      rw [Parse.bind_eq (Parse.discard_eq (advance_past hR₄ hs₅ hzne)), Parse.bind_ok] at h
      obtain ⟨t, s₆, hadv2, h⟩ := h
      obtain ⟨w, r₆, hs₆⟩ := hR₅.cons
      obtain ⟨rfl, hpast⟩ := advance_inv hR₅ hs₆ hadv2
      generalize hk : t.kind = k at h hpast
      cases k with
      | string source =>
        obtain ⟨rfl, hR₆⟩ := hpast (by simp)
        simp only at h
        rw [Parse.bind_ok] at h; obtain ⟨_, s₇, hend, h⟩ := h
        obtain ⟨hR₇, hK₇⟩ := endStatement_inv hR₆ hend
        rw [Parse.bind_eq (Parse.spanFrom_eq _ _)] at h
        simp only [Parse.pure_ok] at h; obtain ⟨rfl, rfl⟩ := h
        exact ⟨hR₇, hKK.trans ((Kept.past _ _ _).trans ((Kept.past _ _ _).trans hK₇)),
          hwf _ _, hok _ _⟩
      | _ => simp at h

theorem parseClassDeclaration_wf {T : Edition} (start : Pos) (exported : Bool) :
    GivesD T (Parse.parseClassDeclaration start exported) := by
  intro s d s' hR hT hF hL h
  simp only [Parse.parseClassDeclaration] at h
  rw [Parse.bind_eq (Parse.peekAt_rest _ _)] at h
  split at h
  · exact parseClass_wf start exported s d s' hR hT hF hL h
  · exact parseOrdinaryClass_wf start exported s d s' hR hT hF hL h

theorem parseDecl_wf {T : Edition} : GivesD T Parse.parseDecl := by
  intro s d s' hR hT hF hL h
  obtain ⟨x, r, hs⟩ := hR.cons
  simp only [Parse.parseDecl] at h
  rw [Parse.bind_eq (Parse.peek_eq hs)] at h
  by_cases hi : x.isKeyword "import" = true
  · rw [if_pos hi, Parse.bind_ok] at h; obtain ⟨d', s₁, hd, h⟩ := h
    simp only [Parse.pure_ok] at h; obtain ⟨rfl, rfl⟩ := h
    exact parseImport_wf _ _ _ _ hR hT hF hL hd
  rw [if_neg hi, Parse.pure_bind] at h
  obtain ⟨s₁, hR₁, hK₁, h⟩ := seq_advance hR h
  have hT₁ : s₁.target = T := hK₁.target_eq.trans hT
  have hF₁ : s₁.inFunction = false := hK₁.inFunction_eq.trans hF
  have hL₁ : s₁.loopDepth = 0 := hK₁.loopDepth_eq.trans hL
  rw [Parse.bind_eq (startsExportList_eq s₁)] at h
  split at h
  · rw [Parse.bind_ok] at h; obtain ⟨d', s₂, hd, h⟩ := h
    simp only [Parse.pure_ok] at h; obtain ⟨rfl, rfl⟩ := h
    obtain ⟨hR₂, hK₂, hw, hok⟩ := parseExportList_wf _ _ _ _ hR₁ hT₁ hF₁ hL₁ hd
    exact ⟨hR₂, hK₁.trans hK₂, hw, hok⟩
  rw [Parse.pure_bind] at h
  obtain ⟨y, r₁, hs₁⟩ := hR₁.cons
  simp only [Parse.parseDeclBody] at h
  rw [Parse.bind_eq (Parse.peek_eq hs₁), Parse.bind_eq (Parse.peekAt_rest s₁ 1)] at h
  simp only [Parse.ite_state] at h
  split at h
  · obtain ⟨hR₂, hK₂, hw, hok⟩ := parseFunction_wf _ _ _ _ _ hR₁ hT₁ hF₁ hL₁ h; exact ⟨hR₂, hK₁.trans hK₂, hw, hok⟩
  split at h
  · obtain ⟨hR₂, hK₂, hw, hok⟩ := parseInterface_wf _ _ _ _ _ hR₁ hT₁ hF₁ hL₁ h; exact ⟨hR₂, hK₁.trans hK₂, hw, hok⟩
  split at h
  · obtain ⟨hR₂, hK₂, hw, hok⟩ := parseTypeAlias_wf _ _ _ _ _ hR₁ hT₁ hF₁ hL₁ h; exact ⟨hR₂, hK₁.trans hK₂, hw, hok⟩
  split at h
  · obtain ⟨hR₂, hK₂, hw, hok⟩ := parseEnum_wf _ _ _ _ _ hR₁ hT₁ hF₁ hL₁ h; exact ⟨hR₂, hK₁.trans hK₂, hw, hok⟩
  split at h
  · obtain ⟨hR₂, hK₂, hw, hok⟩ := parseClassDeclaration_wf _ _ _ _ _ hR₁ hT₁ hF₁ hL₁ h; exact ⟨hR₂, hK₁.trans hK₂, hw, hok⟩
  split at h
  · split at h
    rotate_left
    · exact absurd h (failAt_bind_ne_ok _ _ _ _ _ _)
    rename_i hcl
    rw [Parse.pure_bind] at h
    have hyne : y.kind ≠ .eof := by
      simp only [Bool.or_eq_true, Token.isKeyword, Token.isIdent, beq_iff_eq] at hcl
      rcases hcl with h' | h' <;> rw [h'] <;> simp
    rw [Parse.bind_eq (Parse.budget_eq _), Parse.bind_ok] at h; obtain ⟨dd, s₂, hvd, h⟩ := h
    obtain ⟨hR₂, hK₂, hdw, hdok⟩ := parseVarDecl_inv (blocks_give T _) hR₁ hT₁ hs₁ hyne hvd
    rw [Parse.bind_eq (Parse.spanFrom_eq _ _)] at h
    simp only [Parse.pure_ok] at h; obtain ⟨rfl, rfl⟩ := h
    exact ⟨hR₂, hK₁.trans hK₂, by simpa [Decl.wf] using hdw, DeclOK.exportedVar hdok⟩
  · rw [Parse.bind_eq (Parse.budget_eq _), Parse.bind_ok] at h; obtain ⟨st, s₂, hst, h⟩ := h
    obtain ⟨hR₂, hK₂, hw, _, _, hok⟩ := (stmts_give T _).1 _ _ _ hR₁ hT₁ hst
    simp only [Parse.pure_ok] at h; obtain ⟨rfl, rfl⟩ := h
    exact ⟨hR₂, hK₁.trans hK₂, by simpa [Decl.wf, hF₁, hL₁] using hw, DeclOK.stmt hok⟩

theorem declStep_wf {T : Edition} {s₀ : ParseState} (hT : s₀.target = T) (hF : s₀.inFunction = false)
    (hL : s₀.loopDepth = 0) {ds ds' : Array Decl} {b : Bool} {st st' : ParseState}
    (hI : Ready st ∧ Kept s₀ st ∧ ∀ d ∈ ds.toList, d.wf T = true ∧ DeclOK T d)
    (h : Parse.declStep ds st = .ok (ds', b) st') :
    Ready st' ∧ Kept s₀ st' ∧ ∀ d ∈ ds'.toList, d.wf T = true ∧ DeclOK T d := by
  obtain ⟨hR, hK, hall⟩ := hI
  obtain ⟨x, r, hs⟩ := hR.cons
  simp only [Parse.declStep] at h
  rw [Parse.bind_eq (Parse.peek_eq hs)] at h
  by_cases he : x.isEof = true
  · rw [if_pos he] at h; simp only [Parse.pure_ok, Prod.mk.injEq] at h; obtain ⟨⟨rfl, _⟩, rfl⟩ := h
    exact ⟨hR, hK, hall⟩
  rw [if_neg he, Parse.pure_bind, Parse.bind_ok] at h
  obtain ⟨d, s₁, hd, h⟩ := h
  obtain ⟨hR₁, hK₁, hw, hok⟩ := parseDecl_wf _ _ _ hR (hK.target_eq.trans hT) (hK.inFunction_eq.trans hF)
    (hK.loopDepth_eq.trans hL) hd
  simp only [Parse.pure_ok, Prod.mk.injEq] at h; obtain ⟨⟨rfl, _⟩, rfl⟩ := h
  refine ⟨hR₁, hK.trans hK₁, fun d' hd' => ?_⟩
  simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hd'
  rcases hd' with hd' | rfl
  · exact hall d' hd'
  · exact ⟨hw, hok⟩

/-- `parseModule` gives a well-formed module, and every line it prints has
words that lex back. -/
theorem parseModule_wf {T : Edition} {s s' : ParseState} {m : Module} (hR : Ready s) (hT : s.target = T)
    (hF : s.inFunction = false) (hL : s.loopDepth = 0) (h : Parse.parseModule s = .ok m s') :
    m.wf T = true ∧ ∀ l ∈ m.lines, WordsOK T l.2 := by
  simp only [Parse.parseModule] at h
  rw [Parse.bind_eq (Parse.budget_eq _), Parse.bind_ok] at h
  obtain ⟨ds, s₁, hds, h⟩ := h
  obtain ⟨_, _, hall⟩ := (iterate_inv
    (I := fun a st => Ready st ∧ Kept s st ∧ ∀ d ∈ a.toList, d.wf T = true ∧ DeclOK T d)
    (fun _ _ _ _ _ hI hst => declStep_wf hT hF hL hI hst) _ #[] s ds s₁ ⟨hR, Kept.refl _, by simp⟩ hds).1
  simp only [Parse.pure_ok] at h; obtain ⟨rfl, rfl⟩ := h
  refine ⟨?_, fun l hl => ?_⟩
  · simp only [Module.wf, List.all_eq_true]
    exact fun d hd => (hall d (by simpa using hd)).1
  · simp only [Module.lines, List.mem_flatMap] at hl
    obtain ⟨d, hd, hl⟩ := hl
    exact (hall d (by simpa using hd)).2 l hl

/-- Every module that `parseTokens` gives from tokens that the lexer could give
is well formed, and every line it prints has words that lex back. The tokens
that the lexer could give end with the end of the file, and every other kind
is one that the lexer gives. -/
theorem parseTokens_wf {toks : List Token} {T : Edition} {m : Module}
    (hlast : ∃ r e, toks = r ++ [e] ∧ e.kind = .eof)
    (hlex : ∀ t ∈ toks, t.kind = .eof ∨ TokenKind.ok T t.kind = true)
    (h : parseTokens toks T = .ok m) : m.wf T = true ∧ ∀ l ∈ m.lines, WordsOK T l.2 := by
  obtain ⟨r, e, rfl, he⟩ := hlast
  simp only [parseTokens] at h
  split at h
  · rename_i m' s' hm
    simp only [Except.ok.injEq] at h; subst h
    exact parseModule_wf ⟨⟨by simp, rfl⟩, by simp, by simpa using he, hlex⟩ rfl rfl rfl hm
  · cases h

end tolean.TypeScript.Syntax
