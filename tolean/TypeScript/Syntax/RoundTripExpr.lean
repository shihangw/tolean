import tolean.TypeScript.Syntax.RoundTrip
import tolean.TypeScript.Syntax.TypeArgumentFollow
import tolean.TypeScript.Syntax.BlockDepth

/-!
The parser's round trip for expressions, on tokens: the parser reads the
tokens that `Syntax/Source.lean` prints for an expression as the same
expression, apart from spans.

The expression parser has one function for each level of precedence, and
`Expr.wfAt T level e` states that the function for `level` reads `e` when the
target edition is `T`. Each level stops before a token that cannot continue
it, and `Ends` states which tokens those are. In a few places the parser also
looks at the tokens after a node, and `Expr.afterOK` states what it checks
there. The tokens of a word such as `>=` touch, and inside an expression a
line break comes only between `async` and the `(` of a call of it.
`Touching` states both.
`exprs_read` proves the round trip by induction on the parser's fuel.

The statement parser calls `parseExpression` and `parseAssign` with the fuel
that `budget` gives, and `parseExpression_budget` and `parseAssign_budget`
state the round trip for that fuel. The brackets of an expression's tokens
match, and the tokens have no `;`, so what `afterOK` checks before a `;` does
not depend on the tokens after it (`afterOK_semicolon`).
-/
namespace tolean.TypeScript.Syntax

open tolean

variable {blk : ParseM Stmt}

/-- `closesTypeArguments` on token kinds. It conservatively treats every
arrow as a hit; the actual guard examines the next token. -/
def closesKinds (depth : Nat) : List TokenKind → Bool
  | [] => false
  | k :: rest =>
    match k with
    | .eof => false
    | .punct "(" | .punct "[" | .punct "{" => closesKinds (depth + 1) rest
    | .punct ")" | .punct "]" | .punct "}" => if depth == 0 then false else closesKinds (depth - 1) rest
    | .punct ";" => if depth == 0 then false else closesKinds depth rest
    | .punct "&&" | .punct "||" | .punct "??"
    | .punct "===" | .punct "!==" | .punct "==" | .punct "!="
    | .punct "+" | .punct "*" | .punct "/" | .punct "%" | .punct "**" =>
      if depth == 0 then false else closesKinds depth rest
    | .punct ">" | .punct "=>" => true
    | _ => closesKinds depth rest

/-- The scan currently ignores line breaks, but its observation keeps them
available for the speculative probe. -/
theorem closesTypeArguments_observations (depth : Nat) (ts : List Token) :
    Parse.closesTypeArguments depth ts =
      closesKinds depth ((observations ts).map (·.kind)) := by
  rw [observations_kinds]
  induction ts generalizing depth with
  | nil => rfl
  | cons t ts ih =>
    simp only [Parse.closesTypeArguments, closesKinds, List.map_cons]
    split <;> simp_all

theorem closesTypeArguments_kinds (depth : Nat) (ts : List Token) :
    Parse.closesTypeArguments depth ts = closesKinds depth (ts.map (·.kind)) := by
  rw [closesTypeArguments_observations, observations_kinds]

/-- The follow-token test needs token kinds and line breaks, but no absolute
source positions. Its `import` case also observes the next token kind. -/
theorem canFollowTypeArguments_fields {a b : List Token}
    (h : a.map (fun t => (t.kind, t.newlineBefore)) = b.map (fun t => (t.kind, t.newlineBefore))) :
    Parse.canFollowTypeArgumentsInExpression a = Parse.canFollowTypeArgumentsInExpression b := by
  cases a with
  | nil => cases b <;> simp_all [Parse.canFollowTypeArgumentsInExpression]
  | cons x a =>
    cases b with
    | nil => simp_all
    | cons y b =>
      simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at h
      obtain ⟨⟨hk, hn⟩, ht⟩ := h
      have hnext : a.head?.map (·.kind) = b.head?.map (·.kind) := by
        cases a <;> cases b <;> simp_all
      simp only [Parse.canFollowTypeArgumentsInExpression]
      rw [hk, hn, hnext]

/-- Candidate scanning preserves equality of the token fields it reads. -/
theorem possibleTypeArgumentClose_fields {a b : List Token}
    (h : a.map (fun t => (t.kind, t.newlineBefore)) = b.map (fun t => (t.kind, t.newlineBefore)))
    (depth : Nat) :
    Parse.possibleTypeArgumentClose depth a = Parse.possibleTypeArgumentClose depth b := by
  induction a generalizing b depth with
  | nil => cases b <;> simp_all [Parse.possibleTypeArgumentClose]
  | cons x a ih =>
    cases b with
    | nil => simp_all
    | cons y b =>
      simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at h
      obtain ⟨⟨hk, _⟩, ht⟩ := h
      have hrec : ∀ n, Parse.possibleTypeArgumentClose n a = Parse.possibleTypeArgumentClose n b :=
        fun n => ih ht n
      simp only [Parse.possibleTypeArgumentClose]
      rw [hk]
      split <;> simp only [hrec, canFollowTypeArguments_fields ht]

/-- The new scan cannot reject anything the old scan already permits. -/
theorem possibleTypeArgumentClose_of_closes_false (depth : Nat) (ts : List Token)
    (h : Parse.closesTypeArguments depth ts = false) :
    Parse.possibleTypeArgumentClose depth ts = false := by
  induction ts generalizing depth with
  | nil => rfl
  | cons t ts ih =>
    simp only [Parse.closesTypeArguments, Parse.possibleTypeArgumentClose] at h ⊢
    split at h <;> split <;> simp_all

/-- The observations from the structural ambiguity interface retain every
field that the follow-token scan needs. -/
theorem possibleTypeArgumentClose_observations {a b : List Token}
    (h : observations a = observations b) (depth : Nat) :
    Parse.possibleTypeArgumentClose depth a = Parse.possibleTypeArgumentClose depth b := by
  apply possibleTypeArgumentClose_fields (depth := depth)
  have fields : ∀ ts : List Token,
      (observations ts).map (fun t => (t.kind, t.newlineBefore)) =
        ts.map (fun t => (t.kind, t.newlineBefore)) := by
    intro ts
    induction ts with
    | nil => rfl
    | cons t ts ih =>
      simp only [observations, List.map_cons, Token.observe, ih]
  rw [← fields a, ← fields b, h]

/-- The tokens of a word touch. A `lineBreak` has no tokens, and no tokens
touch trivially. -/
theorem Placed.chained {w : Word} {ws : List Word} {a b : List Token} (ha : a.map (·.kind) = w)
    (h : Placed w ws a b) : Chained a := by
  match w, h with
  | [], _ => simp at ha; subst ha; trivial
  | _ :: _, h => exact h.1

/-- No line break comes before the token after a word with tokens, when a word
with tokens follows it. -/
theorem Placed.next {w v : Word} {ws : List Word} {a : List Token} {y : Token} {b : List Token}
    (hw : w ≠ []) (hv : v ≠ []) (h : Placed w (v :: ws) a (y :: b)) : y.newlineBefore = false := by
  match w, hw, h with
  | _ :: _, _, h => exact h.2.2 v rfl hv y rfl

/-- After a `lineBreak`, the next token starts a new line. -/
theorem Touching.after_lineBreak {ts : List Token} {ws : List Word} (h : Touching ts (lineBreak :: ws)) :
    (∀ y ∈ ts.head?, y.newlineBefore = true) ∧ Touching ts ws := by
  obtain ⟨a, b, rfl, ha, hp, hb⟩ := h
  simp [lineBreak] at ha; subst ha
  exact ⟨hp, hb⟩

/-- The `callBreak` of a call has no tokens. -/
@[simp] theorem flatten_callBreak (e : Expr) : (callBreak e).flatten = [] := by
  unfold callBreak; split <;> rfl

/-- After the callee `async`, the `(` of a call starts a new line. -/
theorem Touching.after_callBreak {ts : List Token} {o : Expr} {ws : List Word} (h : Touching ts (callBreak o ++ ws)) :
    (∀ sp, o = .ident sp "async" → ∀ y ∈ ts.head?, y.newlineBefore = true) ∧ Touching ts ws := by
  cases o with
  | ident sp name =>
    by_cases hn : name = "async"
    · subst hn
      have h' : Touching ts (lineBreak :: ws) := by simpa [callBreak] using h
      exact ⟨fun _ _ => (Touching.after_lineBreak h').1, (Touching.after_lineBreak h').2⟩
    · exact ⟨fun _ ho => (by cases ho; exact absurd rfl hn), by simpa [callBreak, hn] using h⟩
  | _ => exact ⟨fun _ ho => (by cases ho), by simpa [callBreak] using h⟩

/-- The levels of the expression parser, one for each of its functions. -/
inductive Level where
  | assign
  | cond
  /-- `parseBinary` with this least precedence. -/
  | bin (minPrec : Nat)
  | unary
  | postfix
  | lhs
  | primary

/-- The levels in order: each reads the ones after it. -/
@[simp] def Level.rank : Level → Nat
  | .assign => 6 | .cond => 5 | .bin _ => 4 | .unary => 3 | .postfix => 2 | .lhs => 1 | .primary => 0

/-- The least precedence of the right operand of `op`: `**` is
right-associative, and the others are left-associative. -/
def rhsPrec (op : BinOp) : Nat := if op == .exp then op.precedence else op.precedence + 1

/-- What the left operand `l` of `op` must be, besides an expression that
`parseBinary` reads: a binary operand binds at least as tightly as `op`, and
the left operand of `**` is neither binary nor unary, as in `(-a) ** b`. -/
def leftOK (op : BinOp) : Expr → Bool
  | .binary _ op' _ _ => op != .exp && decide (op.precedence ≤ op'.precedence)
  | .unary .. => op != .exp
  | _ => true

/-- What the operand `l` of `as const` or `satisfies T` must be: a binary
operand binds at least as tightly as `<`, whose precedence they have, and
the operand is no name that the parser refuses there. -/
def leftOKType : Expr → Bool
  | .binary _ op' _ _ => decide (BinOp.lt.precedence ≤ op'.precedence)
  | e => !Parse.refusedBeforeType e

/-- `e` ends in `as const` or `satisfies T`: it is one, or it is a binary node
whose right operand ends in one. -/
def Expr.endsInType : Expr → Bool
  | .asConst .. | .satisfies .. => true
  | .binary _ _ _ r => r.endsInType
  | _ => false

/-- An operator whose symbol starts with one of `Parse.typeEnders`, so that it
may not follow `as const` or `satisfies T`. -/
def BinOp.followsType : BinOp → Bool
  | .lt | .shl | .bitOr | .bitAnd => false
  | _ => true

/-- The token after `as const` or `satisfies T` is none of `Parse.typeEnders`. -/
def TypeOK (rest : List Token) : Prop :=
  ∀ u ∈ rest.head?, ∀ p, u.kind = .punct p → p ∉ Parse.typeEnders

/-- A name that an expression reads, or that a shorthand property binds. -/
def exprName (n : String) : Bool := !Parse.refusedNames.contains n

/-- The target edition has `op`. -/
def BinOp.allowedIn (T : Edition) (op : BinOp) : Bool :=
  (op != .exp || T.supports .exponent) && (op != .coalesce || T.supports .nullishCoalescing)

def AssignOp.allowedIn (T : Edition) : AssignOp → Bool
  | .exp => T.supports .exponent
  | .and | .or | .coalesce => T.supports .logicalAssignment
  | _ => true

/-- The kinds of the tokens of `e`. -/
def Expr.tokens (e : Expr) : List TokenKind := e.words.flatten

def Property.tokens (p : Property) : List TokenKind := p.words.flatten

/-- The first of `after` is not `k`. -/
def notFirst (k : TokenKind) (after : List TokenKind) : Bool := after.head? != some k

/-- What the parser's checks after a node see of a token: its kind, and
whether a line break comes before it. The checks never read that flag on a
`(`, so it is `false` there. -/
def Token.seen (t : Token) : TokenKind × Bool := (t.kind, t.newlineBefore && t.kind != .punct "(")

/-- Printed tokens inside one line, as `Token.seen` gives them. -/
def sameLine (ks : List TokenKind) : List (TokenKind × Bool) := ks.map (·, false)

@[simp] theorem sameLine_nil : sameLine [] = [] := rfl

@[simp] theorem sameLine_cons (k : TokenKind) (ks : List TokenKind) :
    sameLine (k :: ks) = (k, false) :: sameLine ks := rfl

/-- `Parse.canFollowTypeArgumentsInExpression` on token kinds and newline flags. -/
def followObs : List (TokenKind × Bool) → Bool
  | [] => true
  | (k, nl) :: rest =>
    match k with
    | .punct "(" => true
    | .punct "<" | .punct ">" | .punct "=" | .punct "+" | .punct "-" => false
    | _ => nl || Parse.typeArgumentFollowBinary k ||
        !Parse.typeArgumentFollowStartsExpression k (rest.map Prod.fst).head?

/-- A sufficient condition for a printed less-than probe to pass without
recording any block arrows. Unlike the runtime candidate scan, this also
rejects a reached block-arrow head. -/
def closeObs (depth : Nat) : List (TokenKind × Bool) → Bool
  | [] => false
  | (k, _) :: rest =>
    match k with
    | .eof => false
    | .punct "(" | .punct "[" | .punct "{" => closeObs (depth + 1) rest
    | .punct ")" | .punct "]" | .punct "}" =>
      if depth == 0 then false else closeObs (depth - 1) rest
    | .punct ";" | .punct "&&" | .punct "||" | .punct "??"
    | .punct "===" | .punct "!==" | .punct "==" | .punct "!="
    | .punct "+" | .punct "*" | .punct "/" | .punct "%" | .punct "**" =>
      if depth == 0 then false else closeObs depth rest
    | .punct ">" => followObs rest || closeObs depth rest
    | .punct "=>" => Parse.blockArrowProbeHead (rest.map Prod.fst).head? || closeObs depth rest
    | _ => closeObs depth rest

/-- The source observation ignores a reached block arrow only when its
brace has a pending marker. Unlike the strict printed observation, it does
not treat the recovery heads `=> |` and `=> ,` as block arrows. -/
def pendingCloseObs (pending : List Nat) (depth : Nat) : List (TokenKind × Bool) → Bool
  | [] => false
  | (k, _) :: rest =>
    match k with
    | .eof => false
    | .punct "(" | .punct "[" | .punct "{" => pendingCloseObs pending (depth + 1) rest
    | .punct ")" | .punct "]" | .punct "}" =>
      if depth == 0 then false else pendingCloseObs pending (depth - 1) rest
    | .punct ";" | .punct "&&" | .punct "||" | .punct "??"
    | .punct "===" | .punct "!==" | .punct "==" | .punct "!="
    | .punct "+" | .punct "*" | .punct "/" | .punct "%" | .punct "**" =>
      if depth == 0 then false else pendingCloseObs pending depth rest
    | .punct ">" => followObs rest || pendingCloseObs pending depth rest
    | .punct "=>" =>
      (((rest.map Prod.fst).head? == some (.punct "{")) && !pending.contains rest.length) ||
        pendingCloseObs pending depth rest
    | _ => pendingCloseObs pending depth rest

@[simp] theorem sameLine_append (a b : List TokenKind) : sameLine (a ++ b) = sameLine a ++ sameLine b :=
  List.map_append

@[simp] theorem sameLine_fst (ks : List TokenKind) : (sameLine ks).map Prod.fst = ks := by
  induction ks <;> simp_all

@[simp] theorem seen_fst (ts : List Token) : (ts.map Token.seen).map Prod.fst = ts.map (·.kind) := by
  simp [Token.seen]

theorem Token.seen_noBreak {y : Token} (h : NoBreak y) : y.seen = (y.kind, false) := by
  by_cases hk : y.kind = .punct "("
  · simp [Token.seen, hk]
  · simp [Token.seen, h hk]

/-- A closing token inside a line, and the tokens after it. -/
theorem seen_closer {c : Token} {k : TokenKind} (hn : NoBreak c) (hk : c.kind = k) (rest : List Token) :
    (c :: rest).map Token.seen = (k, false) :: rest.map Token.seen := by
  rw [List.map_cons, Token.seen_noBreak hn, hk]

/-- Tokens with no line break before them, except before a `(`, are seen as
tokens inside one line. -/
theorem seen_sameLine {ts : List Token} (h : ∀ y ∈ ts, NoBreak y) :
    ts.map Token.seen = sameLine (ts.map (·.kind)) := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    simp only [List.map_cons, sameLine_cons, ih (fun y hy => h y (by simp [hy]))]
    have ht := h t (by simp)
    by_cases hk : t.kind = .punct "("
    · simp [Token.seen, hk]
    · simp [Token.seen, ht hk]

/-- `followObs` is TypeScript's follow-token test on the tokens it sees. -/
theorem followObs_seen (ts : List Token) :
    followObs (ts.map Token.seen) = Parse.canFollowTypeArgumentsInExpression ts := by
  cases ts with
  | nil => rfl
  | cons t r =>
    have hh : ((r.map Token.seen).map Prod.fst).head? = r.head?.map (·.kind) := by cases r <;> rfl
    simp only [List.map_cons, Token.seen, followObs, Parse.canFollowTypeArgumentsInExpression, hh]
    by_cases hk : t.kind = .punct "("
    · simp [hk]
    · have hb : (t.kind != .punct "(") = true := bne_iff_ne.mpr hk
      simp only [hb, Bool.and_true]
      generalize t.kind = k
      split <;> simp_all

/-- A passing strict observation also passes the source observation, for
any pending list. The converse need not hold for a local declaration. -/
theorem pendingCloseObs_of_closeObs_false {depth : Nat} {pending : List Nat}
    {ts : List (TokenKind × Bool)} (h : closeObs depth ts = false) :
    pendingCloseObs pending depth ts = false := by
  induction ts generalizing depth with
  | nil => rfl
  | cons t ts ih =>
    simp only [pendingCloseObs, closeObs] at h ⊢
    split at h <;> simp_all [Parse.blockArrowProbeHead]

/-- The source observation passes exactly when the runtime candidate scan
passes and every reached block arrow already has a pending marker. -/
theorem pendingCloseObs_seen {depth : Nat} {pending : List Nat} {ts : List Token} :
    pendingCloseObs pending depth (ts.map Token.seen) = false ↔
      Parse.possibleTypeArgumentClose depth ts = false ∧
        ∀ n ∈ Parse.blockArrowProbePositions depth ts, n ∈ pending := by
  induction ts generalizing depth with
  | nil => simp [pendingCloseObs, Parse.possibleTypeArgumentClose, Parse.blockArrowProbePositions]
  | cons t ts ih =>
    simp only [List.map_cons, Token.seen, pendingCloseObs, Parse.possibleTypeArgumentClose,
      Parse.blockArrowProbePositions]
    split <;> simp_all [followObs_seen, Function.comp_def, Token.seen]
    all_goals first | grind | skip
    cases ts with
    | nil => simp
    | cons u ts =>
      simp only [List.head?_cons, Option.any_some, Token.isPunct]
      split <;> simp_all
      all_goals grind

/-- Once the guard records every reached brace, the source observation
agrees with its runtime candidate scan. This does not identify the strict
printed observation with that scan. -/
theorem pendingCloseObs_recorded (depth : Nat) (ts : List Token) (pending : List Nat) :
    pendingCloseObs (Parse.blockArrowProbePositions depth ts ++ pending) depth (ts.map Token.seen) =
      Parse.possibleTypeArgumentClose depth ts := by
  cases hc : Parse.possibleTypeArgumentClose depth ts with
  | false =>
    exact pendingCloseObs_seen.mpr ⟨hc, fun n hn => List.mem_append_left pending hn⟩
  | true =>
    cases hp : pendingCloseObs (Parse.blockArrowProbePositions depth ts ++ pending) depth (ts.map Token.seen)
    · have := (pendingCloseObs_seen.mp hp).1
      rw [hc] at this
      contradiction
    · rfl

/-- If the stricter observation permits a probe, the runtime candidate scan
also permits it. The converse need not hold for a local arrow declaration. -/
theorem closeObs_seen {depth : Nat} {ts : List Token}
    (h : closeObs depth (ts.map Token.seen) = false) :
    Parse.possibleTypeArgumentClose depth ts = false :=
  (pendingCloseObs_seen.mp (pendingCloseObs_of_closeObs_false (pending := []) h)).1

/-- A permitted strict observation reaches no block arrow, so the runtime
guard adds no pending markers. -/
theorem blockArrowProbePositions_of_closeObs_false {depth : Nat} {ts : List Token}
    (h : closeObs depth (ts.map Token.seen) = false) :
    Parse.blockArrowProbePositions depth ts = [] := by
  have hp := (pendingCloseObs_seen.mp (pendingCloseObs_of_closeObs_false (pending := []) h)).2
  exact List.eq_nil_iff_forall_not_mem.mpr fun n hn => by simpa using hp n hn

/-- The binary step's guard on printed tokens: tokens with no line break
before them, then the tokens after them, as `closeObs` sees them. -/

def Param.wf (p : Param) : Bool :=
  p.pattern.isNone && exprName p.name && (match p.type with | some t => t.wf | none => true)

/-- The last place of the pattern is a name or the rest element, never a
hole: the printer writes no word for a hole, so a hole at the end would print
as a `,` before the `]`, which the parser refuses. An empty pattern has no
last place. -/
def ArrayPattern.endsWell (p : ArrayPattern) : Bool :=
  match p.rest, p.elems.getLast? with
  | some _, _ => true
  | none, some (some _) => true
  | none, _ => false

/-- A pattern that `parseDestructure` reads: each name is one that the parser
allows as a name, as `VarDecl.wf` requires of a declared name, and the last
place is a name or the rest element. -/
def ArrayPattern.wf (p : ArrayPattern) : Bool :=
  p.elems.all (fun x => x.all exprName) && p.rest.all exprName && p.endsWell

/-- A parameter of an arrow function: a name, as `Param.wf` requires, or a flat
array binding without a rest element, which `parseCallbackParam` reads. Neither
is optional. -/
def Param.arrowWf (p : Param) : Bool :=
  !p.optional && match p.pattern with
    | none => p.wf
    | some pat => pat.wf && pat.rest.isNone && p.name == "" &&
        (match p.type with | some t => t.wf | none => true)

/-- One parameter without a type, which an arrow function may have without
parentheses. -/
def bareParam : List Param → Bool
  | [⟨_, _, _, none, none⟩] => true
  | _ => false

theorem arrowParams_cases (parens : Bool) (ps : List Param) :
    (∃ p, parens = false ∧ ps = [p] ∧ arrowParams parens ps = [identWord p.name]) ∨
      arrowParams parens ps = enclose "(" ")" (ps.map Param.bindingWords) := by
  match parens, ps with
  | false, [p] => exact .inl ⟨p, rfl, rfl, rfl⟩
  | false, [] => exact .inr rfl
  | false, _ :: _ :: _ => exact .inr rfl
  | true, _ => exact .inr rfl

mutual

/-- What the parser checks in the tokens after a node, when `after` follows
`e`: no `>` closes what tsc could read as type arguments after a `<` or `<<`
operator, and no `{` follows `(…)`. The parser also checks what follows a
call of `async`, but only when no line break comes before its `(`, and the
printer puts one there. -/
def Expr.afterOK (after : List (TokenKind × Bool)) : Expr → Bool
  | .regexp .. => true
  | .this _ => true
  | .binary _ op l r =>
    (if op == .lt || op == .shl then !closeObs 0 (sameLine r.tokens ++ after) else true) &&
      l.afterOK (sameLine (symbol op.symbol ++ r.tokens) ++ after) && r.afterOK after
  | .paren _ inner => notFirst (.punct "{") (after.map Prod.fst) && inner.afterOK ((.punct ")", false) :: after)
  | .member _ obj name => obj.afterOK (sameLine (.punct "." :: propertyName name) ++ after)
  | .optMember _ obj name => obj.afterOK (sameLine (.punct "?." :: propertyName name) ++ after)
  | .index _ obj idx =>
    obj.afterOK (sameLine (.punct "[" :: (idx.tokens ++ [.punct "]"])) ++ after) &&
      idx.afterOK ((.punct "]", false) :: after)
  | .optIndex _ obj idx =>
    obj.afterOK (sameLine (.punct "?." :: .punct "[" :: (idx.tokens ++ [.punct "]"])) ++ after) &&
      idx.afterOK ((.punct "]", false) :: after)
  | .call _ callee args =>
    callee.afterOK (sameLine (enclose "(" ")" (Expr.wordsOf args)).flatten ++ after) &&
      Expr.afterOKList ((.punct ")", false) :: after) args
  | .unary _ _ arg | .prefix _ _ arg => arg.afterOK after
  | .postfix _ op arg => arg.afterOK ((.punct op.symbol, false) :: after)
  | .cond _ test a b =>
    test.afterOK (sameLine (.punct "?" :: a.tokens ++ .punct ":" :: b.tokens) ++ after) &&
      a.afterOK (sameLine (.punct ":" :: b.tokens) ++ after) && b.afterOK after
  | .assign _ op target value => target.afterOK (sameLine (symbol op.symbol ++ value.tokens) ++ after) &&
      value.afterOK after
  | .arrow _ _ _ body => body.afterOK after
  | .arrowBlock .. => true
  | .asConst _ e => e.afterOK ((.ident "as", false) :: (.keyword "const", false) :: after)
  | .satisfies _ e t => e.afterOK (sameLine (.ident "satisfies" :: t.tokens) ++ after)
  | .array _ elems => Expr.afterOKList ((.punct "]", false) :: after) elems
  | .object _ props => Property.afterOKList ((.punct "}", false) :: after) props
  | .new _ _ _ args => Expr.afterOKList ((.punct ")", false) :: after) args
  | .spread _ e => e.afterOK after
  | .ident .. | .number .. | .bigint .. | .string .. | .bool .. | .null _ => true

/-- `afterOK` for each of `items`, with a `,` between two of them, which
`close` follows. -/
def Expr.afterOKList (close : List (TokenKind × Bool)) : List Expr → Bool
  | [] => true
  | [e] => e.afterOK close
  | e :: rest => e.afterOK (sameLine (.punct "," :: joined "," (rest.map Expr.tokens)) ++ close) &&
      Expr.afterOKList close rest

def Property.afterOK (after : List (TokenKind × Bool)) : Property → Bool
  | .shorthand .. => true
  | .keyValue _ _ value | .spread _ value => value.afterOK after

def Property.afterOKList (close : List (TokenKind × Bool)) : List Property → Bool
  | [] => true
  | [p] => p.afterOK close
  | p :: rest => p.afterOK (sameLine (.punct "," :: joined "," (rest.map Property.tokens)) ++ close) &&
      Property.afterOKList close rest

end

/-! ### Line breaks that the checks after a node do not read -/

/-- Two lists of seen tokens with the same kinds, whose line-break flags
agree on the first token when `s` holds and on every token after a `>`. The
checks after a node read the flag only there, so they cannot tell the two
apart. -/
def ObsSim : Bool → List (TokenKind × Bool) → List (TokenKind × Bool) → Prop
  | _, [], [] => True
  | s, (k, n) :: a, (k', n') :: b => k = k' ∧ (s = true → n = n') ∧ ObsSim (k == .punct ">") a b
  | _, _, _ => False

theorem ObsSim.refl : ∀ (s : Bool) (a : List (TokenKind × Bool)), ObsSim s a a
  | _, [] => trivial
  | _, (_, _) :: a => ⟨rfl, fun _ => rfl, ObsSim.refl _ a⟩

theorem ObsSim.weaken : ∀ {s : Bool} {a b : List (TokenKind × Bool)}, ObsSim true a b → ObsSim s a b
  | _, [], [], _ => trivial
  | _, (_, _) :: _, (_, _) :: _, h => ⟨h.1, fun _ => h.2.1 rfl, h.2.2⟩

theorem ObsSim.prepend : ∀ (x : List (TokenKind × Bool)) {s : Bool} {a b : List (TokenKind × Bool)},
    ObsSim true a b → ObsSim s (x ++ a) (x ++ b)
  | [], _, _, _, h => h.weaken
  | (_, _) :: x, _, _, _, h => ⟨rfl, fun _ => rfl, ObsSim.prepend x h⟩

theorem ObsSim.cons (k : TokenKind) (n : Bool) {s : Bool} {a b : List (TokenKind × Bool)}
    (h : ObsSim true a b) : ObsSim s ((k, n) :: a) ((k, n) :: b) :=
  ObsSim.prepend [(k, n)] h

theorem ObsSim.cons2 (k : TokenKind) (n : Bool) (k' : TokenKind) (n' : Bool) {s : Bool} {a b : List (TokenKind × Bool)}
    (h : ObsSim true a b) : ObsSim s ((k, n) :: (k', n') :: a) ((k, n) :: (k', n') :: b) :=
  ObsSim.prepend [(k, n), (k', n')] h

theorem ObsSim.head : ∀ {s : Bool} {a b : List (TokenKind × Bool)}, ObsSim s a b →
    (a.map Prod.fst).head? = (b.map Prod.fst).head?
  | _, [], [], _ => rfl
  | _, (_, _) :: _, (_, _) :: _, h => by simp [h.1]

theorem ObsSim.follow : ∀ {a b : List (TokenKind × Bool)}, ObsSim true a b → followObs a = followObs b
  | [], [], _ => rfl
  | (k, n) :: a, (k', n') :: b, h => by
    obtain ⟨rfl, hn, ht⟩ := h
    cases hn rfl
    simp only [followObs, ht.head]

theorem ObsSim.close : ∀ (d : Nat) {s : Bool} {a b : List (TokenKind × Bool)}, ObsSim s a b →
    closeObs d a = closeObs d b
  | _, _, [], [], _ => rfl
  | d, _, (k, n) :: a, (k', n') :: b, h => by
    obtain ⟨rfl, _, ht⟩ := h
    have ih := fun d' => ObsSim.close d' ht
    by_cases hk : k = .punct ">"
    · subst hk
      simp only [closeObs, ih, ObsSim.follow (by simpa using ht)]
    · unfold closeObs
      split <;> simp_all [ht.head]

/-- Seen tokens with no line break after a `>`, and none before the first
when `s` holds, are like the same kinds inside one line. -/
theorem seen_sim : ∀ {s : Bool} {ts : List Token}, GtOK ts → (s = true → ∀ y ∈ ts.head?, NoBreak y) →
    ∀ R, ObsSim s (ts.map Token.seen ++ R) (sameLine (ts.map (·.kind)) ++ R)
  | s, [], _, _, R => ObsSim.refl s R
  | s, t :: ts, hg, hh, R => by
    refine ⟨rfl, fun hs => by simpa [Token.seen] using congrArg Prod.snd (Token.seen_noBreak (hh hs t rfl)), ?_⟩
    refine seen_sim hg.tail (fun hs y hy => ?_) R
    have hgt : t.kind = .punct ">" := by simpa using hs
    cases ts with
    | nil => simp at hy
    | cons z _ =>
      simp at hy; subst hy
      exact fun _ => hg.cons_cons hgt

mutual

theorem possibleTypeArgumentClose_printed {d : Nat} {ts : List Token} {ks : List TokenKind}
    (hk : ts.map (·.kind) = ks) (hn : GtOK ts) (rest : List Token)
    (h : closeObs d (sameLine ks ++ rest.map Token.seen) = false) :
    Parse.possibleTypeArgumentClose d (ts ++ rest) = false ∧
      Parse.blockArrowProbePositions d (ts ++ rest) = [] := by
  have hs : closeObs d ((ts ++ rest).map Token.seen) = false := by
    rw [List.map_append, ObsSim.close d (seen_sim (s := false) hn (by simp) _), hk]
    exact h
  exact ⟨closeObs_seen hs, blockArrowProbePositions_of_closeObs_false hs⟩

/-- `afterOK` cannot tell apart lists that `ObsSim` relates. -/
theorem Expr.afterOK_sim : ∀ (e : Expr) {a b : List (TokenKind × Bool)}, ObsSim true a b → e.afterOK a = e.afterOK b
  | .this _, a, b, h => by simp [Expr.afterOK]
  | .arrow _ _ _ body, a, b, h => by simp only [Expr.afterOK, Expr.afterOK_sim body h]
  | .arrowBlock .., _, _, _ => rfl
  | .binary _ op l r, a, b, h => by
    simp only [Expr.afterOK]
    rw [ObsSim.close 0 (ObsSim.prepend (s := true) _ h), Expr.afterOK_sim r h,
      Expr.afterOK_sim l (ObsSim.prepend _ h)]
  | .paren _ i, a, b, h => by
    simp only [Expr.afterOK, notFirst, h.head, Expr.afterOK_sim i (ObsSim.cons _ _ h)]
  | .member _ o n, a, b, h | .optMember _ o n, a, b, h => by
    simp only [Expr.afterOK]; exact Expr.afterOK_sim o (ObsSim.prepend _ h)
  | .index _ o i, a, b, h | .optIndex _ o i, a, b, h => by
    simp only [Expr.afterOK]
    rw [Expr.afterOK_sim o (ObsSim.prepend _ h), Expr.afterOK_sim i (ObsSim.cons _ _ h)]
  | .call _ c as, a, b, h => by
    simp only [Expr.afterOK]
    rw [Expr.afterOK_sim c (ObsSim.prepend _ h), Expr.afterOKList_sim as (ObsSim.cons _ _ h)]
  | .unary _ _ x, a, b, h | .prefix _ _ x, a, b, h | .spread _ x, a, b, h => by
    simp only [Expr.afterOK]; exact Expr.afterOK_sim x h
  | .postfix _ _ x, a, b, h => by simp only [Expr.afterOK]; exact Expr.afterOK_sim x (ObsSim.cons _ _ h)
  | .asConst _ x, a, b, h => by simp only [Expr.afterOK]; exact Expr.afterOK_sim x (ObsSim.cons2 _ _ _ _ h)
  | .satisfies _ x _, a, b, h => by simp only [Expr.afterOK]; exact Expr.afterOK_sim x (ObsSim.prepend _ h)
  | .cond _ t x y, a, b, h => by
    simp only [Expr.afterOK]
    rw [Expr.afterOK_sim t (ObsSim.prepend _ h), Expr.afterOK_sim x (ObsSim.prepend _ h), Expr.afterOK_sim y h]
  | .assign _ _ t v, a, b, h => by
    simp only [Expr.afterOK]
    rw [Expr.afterOK_sim v h, Expr.afterOK_sim t (ObsSim.prepend _ h)]
  | .array _ es, a, b, h | .new _ _ _ es, a, b, h => by
    simp only [Expr.afterOK]; exact Expr.afterOKList_sim es (ObsSim.cons _ _ h)
  | .object _ ps, a, b, h => by
    simp only [Expr.afterOK]; exact Property.afterOKList_sim ps (ObsSim.cons _ _ h)
  | .regexp .., _, _, _ | .ident .., _, _, _ | .number .., _, _, _ | .bigint .., _, _, _ | .string .., _, _, _
  | .bool .., _, _, _ | .null _, _, _, _ => rfl

theorem Expr.afterOKList_sim : ∀ (es : List Expr) {c c' : List (TokenKind × Bool)}, ObsSim true c c' →
    Expr.afterOKList c es = Expr.afterOKList c' es
  | [], _, _, _ => rfl
  | [e], _, _, h => by simp only [Expr.afterOKList]; exact Expr.afterOK_sim e h
  | e :: f :: es, _, _, h => by
    simp only [Expr.afterOKList]
    rw [Expr.afterOK_sim e (ObsSim.prepend _ h), Expr.afterOKList_sim (f :: es) h]

theorem Property.afterOK_sim : ∀ (q : Property) {a b : List (TokenKind × Bool)}, ObsSim true a b →
    q.afterOK a = q.afterOK b
  | .shorthand .., _, _, _ => rfl
  | .keyValue _ _ v, _, _, h | .spread _ v, _, _, h => by
    simp only [Property.afterOK]; exact Expr.afterOK_sim v h

theorem Property.afterOKList_sim : ∀ (ps : List Property) {c c' : List (TokenKind × Bool)}, ObsSim true c c' →
    Property.afterOKList c ps = Property.afterOKList c' ps
  | [], _, _, _ => rfl
  | [q], _, _, h => by simp only [Property.afterOKList]; exact Property.afterOK_sim q h
  | q :: r :: ps, _, _, h => by
    simp only [Property.afterOKList]
    rw [Property.afterOK_sim q (ObsSim.prepend _ h), Property.afterOKList_sim (r :: ps) h]

end

/-! ### Well-formed expressions and statements -/

/-- A parenthesized block arrow with named parameters. The local-function
probe reads this form, but not a bare parameter or a pattern parameter. -/
def Expr.isLocalArrow : Expr → Bool
  | .arrowBlock _ parens ps _ => parens && ps.all (fun p => p.pattern.isNone)
  | _ => false

/-- The variable-declaration forms that the parser represents as a local
function instead. Only `const` without a declaration annotation is probed. -/
def VarDecl.isLocalArrow (fn : Bool) (d : VarDecl) : Bool :=
  match d.kind, d.type, d.init with
  | .const, none, some e => fn && e.isLocalArrow
  | _, _, _ => false

theorem Expr.isLocalArrow_erase (e : Expr) : e.erase.isLocalArrow = e.isLocalArrow := by
  cases e <;> simp [Expr.erase, Expr.isLocalArrow, List.all_map, Function.comp_def, Param.erase]

theorem VarDecl.isLocalArrow_erase (fn : Bool) (d : VarDecl) :
    d.erase.isLocalArrow fn = d.isLocalArrow fn := by
  cases d with
  | mk k n t i =>
    cases k <;> cases t <;> cases i <;>
      simp [VarDecl.erase, VarDecl.isLocalArrow, Expr.isLocalArrow_erase]

theorem Expr.isLocalArrow_of_noBlockArrow {e : Expr} (h : e.hasBlockArrow = false) :
    e.isLocalArrow = false := by
  cases e <;> first | rfl | simp [Expr.hasBlockArrow] at h

theorem VarDecl.isLocalArrow_of_noBlockArrow (fn : Bool) {d : VarDecl}
    (h : Expr.hasBlockArrowOpt d.init = false) : d.isLocalArrow fn = false := by
  cases d with
  | mk k n t i =>
    cases k <;> cases t <;> cases i <;>
      simp_all [VarDecl.isLocalArrow, Expr.hasBlockArrowOpt, Expr.isLocalArrow_of_noBlockArrow]

theorem VarDecl.sizeOf_init {d : VarDecl} {e : Expr} (h : d.init = some e) : sizeOf e < sizeOf d := by
  cases d; subst h; simp; omega

/-- A first token that `parseStatement` hands to `parseExpressionStatement`:
not a `{`, which starts a block, not `let`, which starts a declaration, and no
keyword but those that start an expression. -/
def startsExprStmt : Option TokenKind → Bool
  | some (.punct "{") | some (.ident "let") => false
  | some (.keyword w) =>
    w == "true" || w == "false" || w == "null" || w == "typeof" || w == "void" || w == "new" || w == "this"
  | _ => true

/-- A statement that ends with an `if` without `else`. An `else` after it would
join that `if`. -/
def Stmt.openIf : Stmt → Bool
  | .ifStmt _ _ _ none => true
  | .ifStmt _ _ _ (some e) => e.openIf
  | .whileStmt _ _ b | .forOfStmt _ _ _ _ b | .forOfPattern _ _ _ _ b | .forStmt _ _ _ _ b => b.openIf
  | _ => false

/-- A declaration, which JavaScript does not allow as the body of `if`, `for`
or `while`. -/
def Stmt.isDecl : Stmt → Bool
  | .varDecl .. | .destructure .. | .objectDestructure .. | .funDecl .. => true
  | _ => false

def Stmt.isBlock : Stmt → Bool
  | .block .. => true
  | _ => false

mutual

/-- `e` is an expression that the parser's function for `level` reads, when the
target edition is `T`, apart from what follows it. -/
def Expr.wfAt (T : Edition) : Level → Expr → Bool
  | .assign, .assign _ op target value =>
    target.wfAt T .cond && target.isSimpleTarget && op.allowedIn T && value.wfAt T .assign
  | .assign, .arrow _ parens params body =>
    (parens || bareParam params) && params.all Param.arrowWf && body.wfAt T .assign &&
      notFirst (.punct "{") body.tokens
  -- The body is the arrow's own function body, so it may return, and no loop
  -- is around it.
  | .assign, .arrowBlock _ parens params body =>
    (parens || bareParam params) && params.all Param.arrowWf && body.isBlock && body.wf T true false
  | .assign, e => e.wfAt T .cond
  | .cond, .cond _ test a b =>
    test.wfAt T (.bin 0) && a.wfAt T .assign && b.wfAt T .assign && !test.endsInType
  | .cond, e => e.wfAt T (.bin 0)
  | .bin m, .binary _ op l r =>
    decide (m ≤ op.precedence) && op.allowedIn T && l.wfAt T (.bin m) && r.wfAt T (.bin (rhsPrec op)) &&
      leftOK op l &&
      (if op == .coalesce then !l.isLogical && !r.isLogical
       else if op == .and || op == .or then !l.isCoalesce && !r.isCoalesce else true) &&
      (!l.endsInType || op.followsType)
  | .bin m, .asConst _ e =>
    decide (m ≤ BinOp.lt.precedence) && e.wfAt T (.bin m) && leftOKType e
  | .bin m, .satisfies _ e t =>
    decide (m ≤ BinOp.lt.precedence) && e.wfAt T (.bin m) && leftOKType e && t.wf
  | .bin _, e => e.wfAt T .unary
  | .unary, .unary _ _ arg => arg.wfAt T .unary
  | .unary, .prefix _ _ arg => arg.wfAt T .lhs && arg.isSimpleTarget
  | .unary, e => e.wfAt T .postfix
  | .postfix, .postfix _ _ arg => arg.wfAt T .lhs && arg.isSimpleTarget
  | .postfix, e => e.wfAt T .lhs
  | .lhs, .member _ obj _ => obj.wfAt T .lhs
  | .lhs, .optMember _ obj _ => T.supports .optionalChaining && obj.wfAt T .lhs
  | .lhs, .index _ obj idx => obj.wfAt T .lhs && idx.wfAt T .assign
  | .lhs, .optIndex _ obj idx => T.supports .optionalChaining && (obj.wfAt T .lhs && idx.wfAt T .assign)
  | .lhs, .call _ callee args => callee.wfAt T .lhs && Expr.allWF T args
  | .lhs, e => e.wfAt T .primary
  | .primary, .ident _ name => exprName name
  | .primary, .regexp .. | .primary, .number .. | .primary, .bigint .. | .primary, .string .. | .primary, .bool ..
  | .primary, .null _ | .primary, .this _ => true
  | .primary, .paren _ inner => inner.wfAt T .assign
  | .primary, .array _ elems => Expr.allWF T elems
  | .primary, .object _ props => Property.allWF T props
  | .primary, .new _ callee typeArgs args =>
    typeName callee && TypeExpr.allWF typeArgs && Expr.allWF T args
  | .primary, _ => false
termination_by level e => (sizeOf e, level.rank)

/-- `e` is an element of an array literal, or an argument, that
`parseElement` reads: `...v` or `v`, where `parseAssign` reads `v`. -/
def Expr.elemWF (T : Edition) : Expr → Bool
  | .spread _ v => v.wfAt T .assign
  | e => e.wfAt T .assign
termination_by e => (sizeOf e, 7)

def Expr.allWF (T : Edition) : List Expr → Bool
  | [] => true
  | e :: es => e.elemWF T && Expr.allWF T es
termination_by es => (sizeOf es, 8)

def Property.wf (T : Edition) : Property → Bool
  | .shorthand _ name => exprName name
  | .keyValue _ _ value => value.wfAt T .assign
  | .spread _ value => T.supports .objectSpread && value.wfAt T .assign
termination_by p => (sizeOf p, 7)

def Property.allWF (T : Edition) : List Property → Bool
  | [] => true
  | p :: ps => p.wf T && Property.allWF T ps
termination_by ps => (sizeOf ps, 7)

def VarDecl.wf (T : Edition) (d : VarDecl) : Bool :=
  exprName d.name && (match d.type with | some t => t.wf | none => true) &&
    (match _h : d.init with
      | some e => e.wfAt T .assign && e.afterOK [(.punct ";", false)]
      | none => d.kind == .«let»)
termination_by (sizeOf d, 7)
decreasing_by exact Prod.Lex.left _ _ (VarDecl.sizeOf_init _h)

/-- An expression in `( … )` after `if`, `while`, `for … of` or `switch`. -/
def Expr.wfParen (T : Edition) (e : Expr) : Bool := e.wfAt T .assign && e.afterOK [(.punct ")", false)]
termination_by (sizeOf e, 7)

/-- The declaration at the start of a counted `for`, or none. Its value has no
`in` outside brackets, as the parser requires. -/
def VarDecl.forWF (T : Edition) : Option VarDecl → Bool
  | some d => d.wf T && d.inFree
  | none => true
termination_by d => (sizeOf d, 7)

/-- The test of a counted `for`, which a `;` follows, or its update, which a
`)` follows, or none. -/
def Expr.optWF (T : Edition) (stop : String) : Option Expr → Bool
  | some e => e.wfAt T .assign && e.afterOK [(.punct stop, false)]
  | none => true
termination_by e => (sizeOf e, 7)

/-- The test of a `case` clause, which a `:` follows, or none for `default`.
It has no `<` or `<<`, as the parser requires. -/
def Expr.caseWF (T : Edition) : Option Expr → Bool
  | some e => e.wfAt T .assign && e.lessFree && e.afterOK [(.punct ":", false)]
  | none => true
termination_by e => (sizeOf e, 7)

/-- `st` is a statement that `parseStatement` reads when the target edition is
`T`, in a function if `fn` holds and in a loop if `loop` holds. -/
def Stmt.wf (T : Edition) (fn loop : Bool) : Stmt → Bool
  | .varDecl _ d => d.wf T && !d.isLocalArrow fn
  | .destructure _ _ p type init =>
    p.wf && (match type with | some t => t.wf | none => true) && init.wfAt T .assign && init.afterOK [(.punct ";", false)]
  | .objectDestructure _ _ p type init =>
    p.isObjectPattern && p.wfAt T .primary &&
      (match type with | some t => t.wf | none => true) && init.wfAt T .assign && init.afterOK [(.punct ";", false)]
  | .exprStmt _ e => e.wfAt T .assign && e.afterOK [(.punct ";", false)] && startsExprStmt e.tokens.head?
  | .returnStmt _ none => fn
  | .returnStmt _ (some e) => fn && e.wfAt T .assign && e.afterOK [(.punct ";", false)]
  | .throwStmt _ e => e.wfAt T .assign && e.afterOK [(.punct ";", false)]
  | .tryCatch _ b n h => b.isBlock && b.wf T fn loop && exprName n && h.isBlock && h.wf T fn loop
  | .ifStmt _ test t none => test.wfParen T && !t.isDecl && t.wf T fn loop
  | .ifStmt _ test t (some e) =>
    test.wfParen T && !t.isDecl && t.wf T fn loop && !t.openIf && !e.isDecl && e.wf T fn loop
  | .forOfStmt _ _ name it body => exprName name && it.wfParen T && !body.isDecl && body.wf T fn true
  | .forOfPattern _ _ p it body => p.wf && it.wfParen T && !body.isDecl && body.wf T fn true
  | .forStmt _ init test update body =>
    VarDecl.forWF T init && Expr.optWF T ";" test && Expr.optWF T ")" update && !body.isDecl && body.wf T fn true
  | .whileStmt _ test body => test.wfParen T && !body.isDecl && body.wf T fn true
  | .block _ body => Stmt.allWF T fn loop body
  | .breakStmt _ | .continueStmt _ => loop
  | .empty _ => true
  | .switchStmt _ disc cs =>
    disc.wfParen T && decide (Parse.defaultCount cs ≤ 1) && Stmt.clausesWF T fn loop cs
  -- The body is a function's own, so it may return, and no loop is around it.
  | .funDecl _ name tps params rt body => fn && exprName name && tps.all typeName && params.all Param.wf &&
      (match rt with | some t => t.returnWF | none => true) && body.isBlock && body.wf T true false
termination_by st => (sizeOf st, 7)

def Stmt.allWF (T : Edition) (fn loop : Bool) : List Stmt → Bool
  | [] => true
  | s :: ss => s.wf T fn loop && Stmt.allWF T fn loop ss
termination_by ss => (sizeOf ss, 8)

def Stmt.clausesWF (T : Edition) (fn loop : Bool) : List (Option Expr × List Stmt) → Bool
  | [] => true
  | (test, body) :: cs => Expr.caseWF T test && Stmt.allClauseWF T fn loop body && Stmt.clausesWF T fn loop cs
termination_by cs => (sizeOf cs, 8)

/-- The statements of a clause: each is a `break`, which `parseClause` reads
itself, or a statement that `parseStatement` reads. -/
def Stmt.allClauseWF (T : Edition) (fn loop : Bool) : List Stmt → Bool
  | [] => true
  | s :: ss => (s.isBreak || s.wf T fn loop) && Stmt.allClauseWF T fn loop ss
termination_by ss => (sizeOf ss, 8)

end

theorem Stmt.varDecl_wf_of_noBlockArrow {T : Edition} {fn loop : Bool} {sp : Span} {d : VarDecl}
    (h : Expr.hasBlockArrowOpt d.init = false) : (Stmt.varDecl sp d).wf T fn loop = d.wf T := by
  simp [Stmt.wf, VarDecl.isLocalArrow_of_noBlockArrow fn h]

/-! ### Reading an expression -/

/-- `p` reads the tokens of `x`, laid out as the printer writes them and
followed by any rest that `ends` allows and that `afterOK` accepts, as `x`
apart from spans, and leaves the rest. The target edition is `T`. After its
first token, a line break comes only where the printer puts one, as
`Touching` states, but one may come before the first, as at the start of a
statement. No earlier type-argument probe is pending in the initial state.
Successful readers preserve that empty list through `Leaves.probes_eq`. -/
def ReadsW {α : Type} (T : Edition) (erase : α → α) (words : α → List Word)
    (afterOK : List (TokenKind × Bool) → α → Bool) (p : ParseM α) (x : α) (ends : List Token → Prop) : Prop :=
  ∀ (s : ParseState) (ts rest : List Token), s.target = T → s.blockArrowProbes = [] → s.rest = ts ++ rest →
    s.left = s.rest.length → Touching ts (words x) → GtOK ts → rest ≠ [] →
    ends rest → afterOK (rest.map Token.seen) x = true →
    ∃ x' s', p s = .ok x' s' ∧ erase x' = erase x ∧ Leaves s s' rest

/-- `ReadsW` for an expression. -/
abbrev ReadsE (T : Edition) (p : ParseM Expr) (e : Expr) (ends : List Token → Prop) : Prop :=
  ReadsW T Expr.erase Expr.words (fun after e => e.afterOK after) p e ends

/-- An expression's block callback reads the printed statement body. -/
abbrev ReadsB (T : Edition) (p : ParseM Stmt) (b : Stmt) : Prop :=
  ReadsW T Stmt.erase (fun s => joinWordLines ((s.lines 0).map Prod.snd))
    (fun _ _ => true) p b (fun _ => True)

/-- A token after the first of `a ++ b`, when `a` has tokens. -/
theorem tail_sub {ts a b : List Token} (h : ts = a ++ b) (ha : a ≠ []) {y : Token}
    (hy : y ∈ a.tail ∨ y ∈ b) : y ∈ ts.tail := by
  subst h
  cases a with
  | nil => exact absurd rfl ha
  | cons x a => simpa using hy

/-- `ReadsW` for a property of an object literal. -/
abbrev ReadsP (T : Edition) (p : ParseM Property) (q : Property) (ends : List Token → Prop) : Prop :=
  ReadsW T Property.erase Property.words (fun after q => q.afterOK after) p q ends

/-- The expression that `parsePrimary` gives for a token that is not a name, a
`(`, a `[` or a `{`, when it reads one. -/
def simpleExpr (x : Token) : Option Expr :=
  match x.kind with
  | .number text => some (.number x.span text)
  | .bigint text => some (.bigint x.span text)
  | .string value => some (.string x.span value)
  | .regexp source target fl => some (.regexp x.span source target fl)
  | .keyword "true" => some (.bool x.span true)
  | .keyword "false" => some (.bool x.span false)
  | .keyword "null" => some (.null x.span)
  | .keyword "this" => some (.this x.span)
  | _ => none

theorem parsePrimary_simple (f : Nat) (s : ParseState) (x u : Token) (r : List Token) (e : Expr)
    (hs : s.rest = x :: u :: r) (he : simpleExpr x = some e) :
    Parse.parsePrimary blk (f + 1) s = .ok e (past s x (u :: r)) := by
  unfold simpleExpr at he
  split at he <;> simp only [Option.some.injEq, reduceCtorEq] at he <;> subst he <;>
    simp_all [Parse.parsePrimary, Parse.diagnoseArrowDefault_ok, Parse.peek_eq hs, Parse.advance_eq hs, discard, Functor.mapConst,
      EStateM.map, bind, EStateM.bind, pure, EStateM.pure]

theorem parsePrimary_ident (f : Nat) (s : ParseState) (x u : Token) (r : List Token) (name : String)
    (hs : s.rest = x :: u :: r) (hx : x.kind = .ident name) (hn : name ∉ Parse.refusedNames) :
    Parse.parsePrimary blk (f + 1) s = .ok (.ident x.span name) (past s x (u :: r)) := by
  simp [Parse.parsePrimary, Parse.diagnoseArrowDefault_ok, Parse.peek_eq hs, hx, Parse.readName, Parse.advance_eq hs, hn,
    bind, EStateM.bind, pure, EStateM.pure]

/-! ### Where each level stops -/

/-- The next token does not continue a left-hand side: no member, index or
call, and nothing that the parser refuses there. -/
def EndsLhs (rest : List Token) : Prop :=
  ∀ u ∈ rest.head?, u.kind ≠ .punct "." ∧ u.kind ≠ .punct "[" ∧ u.kind ≠ .punct "(" ∧
    u.kind ≠ .punct "?." ∧ (u.kind = .punct "!" → u.newlineBefore = true)

/-- Nor a `++` or `--` on the same line. -/
def EndsPostfix (rest : List Token) : Prop :=
  EndsLhs rest ∧ ∀ u ∈ rest.head?, (u.kind = .punct "++" ∨ u.kind = .punct "--") → u.newlineBefore = true

/-- No `as` or `satisfies` on the same line comes next, unless `m` is above the
precedence of `<`, which they have. -/
def NoTypeOp (m : Nat) (rest : List Token) : Prop :=
  ∀ u ∈ rest.head?, Parse.isTypeOperator u = true → BinOp.lt.precedence < m

/-- A token that is not a name is not `as` or `satisfies`. -/
theorem noTypeOp_of {m : Nat} {x : Token} {r : List Token} (hx : ∀ n, x.kind ≠ .ident n) :
    NoTypeOp m (x :: r) := by
  intro u hu h
  simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hu
  subst hu
  simp only [Parse.isTypeOperator, Token.isIdent, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  rcases h.1 with h' | h' <;> exact absurd h' (hx _)

/-- Nor a binary operator of precedence `m` or more. -/
def EndsBin (m : Nat) (rest : List Token) : Prop :=
  EndsPostfix rest ∧ (∀ s, s.rest = rest →
    ∃ o, Parse.peekBinaryOp s = .ok o s ∧ ∀ op w, o = some (op, w) → op.precedence < m) ∧
    NoTypeOp m rest

/-- Nor a `?`. -/
def EndsCond (rest : List Token) : Prop :=
  EndsBin 0 rest ∧ ∀ u ∈ rest.head?, u.kind ≠ .punct "?"

/-- Nor an arrow or an assignment. -/
def EndsAssign (rest : List Token) : Prop :=
  EndsCond rest ∧ (∀ u ∈ rest.head?, u.kind ≠ .punct "=>") ∧
    ∀ s, s.rest = rest → Parse.peekAssignOp s = .ok none s

/-- Nor a `,`, the comma operator that `parseExpression` refuses. -/
def EndsExpr (rest : List Token) : Prop :=
  EndsAssign rest ∧ ∀ u ∈ rest.head?, u.kind ≠ .punct ","

/-- The punctuators that close or separate, and end every expression. -/
def separators : List String := [")", "]", "}", ";", ",", ":"]

theorem peekBinaryOp_separator {s : ParseState} {u : Token} {r : List Token} {p : String}
    (hs : s.rest = u :: r) (hu : u.kind = .punct p) (hp : p ∈ separators) :
    Parse.peekBinaryOp s = .ok none s := by
  simp [separators] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [Parse.peekBinaryOp, Parse.peek_eq hs, hu, BinOp.ofSymbol?, BinOp.all, BinOp.symbol, bind,
      EStateM.bind, pure, EStateM.pure]

theorem peekAssignOp_separator {s : ParseState} {u : Token} {r : List Token} {p : String}
    (hs : s.rest = u :: r) (hu : u.kind = .punct p) (hp : p ∈ separators) :
    Parse.peekAssignOp s = .ok none s := by
  simp [separators] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [Parse.peekAssignOp, Parse.peek_eq hs, hu, AssignOp.ofSymbol?, AssignOp.all, AssignOp.symbol,
      bind, EStateM.bind, pure, EStateM.pure]

/-- A separator ends an expression at every level but `parseExpression`'s. -/
theorem endsAssign_separator {u : Token} {r : List Token} {p : String} (hu : u.kind = .punct p)
    (hp : p ∈ separators) : EndsAssign (u :: r) := by
  have hne : ∀ q, q ∉ separators → u.kind ≠ .punct q := fun q hq h => by
    rw [hu] at h; injection h with h; subst h; exact hq hp
  refine ⟨⟨⟨⟨fun t ht => ?_, fun t ht => ?_⟩, fun s hs => ⟨none, peekBinaryOp_separator hs hu hp, by simp⟩,
    noTypeOp_of (by simp [hu])⟩, fun t ht => ?_⟩, fun t ht => ?_, fun s hs => peekAssignOp_separator hs hu hp⟩ <;>
    simp at ht <;> subst ht
  · refine ⟨hne "." (by decide), hne "[" (by decide), hne "(" (by decide), hne "?." (by decide),
      fun h => absurd h (hne "!" (by decide))⟩
  · rintro (h | h)
    · exact absurd h (hne "++" (by decide))
    · exact absurd h (hne "--" (by decide))
  · exact hne "?" (by decide)
  · exact hne "=>" (by decide)

/-! ### Touching tokens -/

theorem Touching.append_split : ∀ {ts : List Token} {ws₁ ws₂ : List Word}, Touching ts (ws₁ ++ ws₂) →
    ∃ a b, ts = a ++ b ∧ Touching a ws₁ ∧ Touching b ws₂
  | ts, [], ws₂, h => ⟨[], ts, rfl, rfl, h⟩
  | ts, w :: ws₁, ws₂, h => by
    obtain ⟨a, b, rfl, ha, hc, hb⟩ := h
    obtain ⟨b₁, b₂, rfl, h₁, h₂⟩ := Touching.append_split hb
    refine ⟨a ++ b₁, b₂, by simp, ⟨a, b₁, rfl, ha, ?_, h₁⟩, h₂⟩
    match w, hc with
    | [], hc =>
      intro y hy
      cases b₁ with
      | nil => simp at hy
      | cons z _ => exact hc y (by simpa using hy)
    | _ :: _, hc =>
      refine ⟨hc.1, hc.2.1, fun v hv hne y hy => ?_⟩
      cases ws₁ with
      | nil => simp at hv
      | cons v' _ =>
        cases b₁ with
        | nil => simp at hy
        | cons z _ => exact hc.2.2 v (by simpa using hv) hne y (by simpa using hy)

/-- A word of one token is one token of that kind. -/
theorem Touching.cons_one {ts : List Token} {k : TokenKind} {ws : List Word} (h : Touching ts ([k] :: ws)) :
    ∃ x ts', ts = x :: ts' ∧ x.kind = k ∧ Touching ts' ws := by
  obtain ⟨a, b, rfl, ha, _, hb⟩ := h
  match a, ha with
  | [x], ha => exact ⟨x, b, rfl, by simpa using ha, hb⟩


/-- `Touching.cons_one`, and no line break comes before the next token when
the next word has tokens. -/
theorem Touching.cons_one' {ts : List Token} {k : TokenKind} {ws : List Word} (h : Touching ts ([k] :: ws))
    (hv : ∀ v ∈ ws.head?, v ≠ []) :
    ∃ x ts', ts = x :: ts' ∧ x.kind = k ∧ Touching ts' ws ∧ ∀ y ∈ ts'.head?, y.newlineBefore = false := by
  obtain ⟨a, b, rfl, ha, hp, hb⟩ := h
  match a, ha with
  | [x], ha =>
    refine ⟨x, b, rfl, by simpa using ha, hb, fun y hy => ?_⟩
    cases ws with
    | nil => simp [Touching] at hb; subst hb; simp at hy
    | cons v ws =>
      cases b with
      | nil => simp at hy
      | cons z b =>
        simp at hy; subst hy
        exact Placed.next (by simp) (hv v rfl) hp

/-- Tokens of words with tokens, with no line break before the first, have no
line break before any of them. -/
theorem Touching.noBreak_all {ts : List Token} {ws : List Word} (h : Touching ts ws) (hne : ∀ w ∈ ws, w ≠ [])
    (hh : ∀ y ∈ ts.head?, y.newlineBefore = false) : ∀ y ∈ ts, NoBreak y := by
  have ht := Touching.tail_noBreak h hne
  intro y hy _
  cases ts with
  | nil => simp at hy
  | cons z r =>
    rcases List.mem_cons.mp hy with rfl | hy
    · exact hh _ rfl
    · exact ht y hy

theorem nil_not_mem_separated (sep : String) :
    ∀ items : List (List Word), (∀ x ∈ items, [] ∉ x) → [] ∉ separated sep items
  | [], _ => by simp [separated]
  | [x], h => by simpa [separated] using h x (by simp)
  | x :: y :: rest, h => by
    simp only [separated, List.mem_append, List.mem_cons, not_or]
    refine ⟨h x (by simp), by simp [punctWord], ?_⟩
    simpa [separated] using nil_not_mem_separated sep (y :: rest) (fun z hz => h z (by simp_all))

theorem symbol_ne (s : String) (h : s ≠ "") : symbol s ≠ [] := by
  unfold symbol; split
  · rename_i h'; intro he; simp at he; exact h he
  · split <;> simp [keywordWord, punctWord]

mutual

/-- A type's words have tokens: no `lineBreak` is among them. -/
theorem TypeExpr.no_lineBreak : ∀ t : TypeExpr, [] ∉ t.words
  | .indexed _ receiver _ => by
    simpa [TypeExpr.words, punctWord] using TypeExpr.no_lineBreak receiver
  | .function _ ps result => by
    have hps := nil_not_mem_separated "," _ (TypeParam.no_lineBreakAll ps)
    have := TypeExpr.no_lineBreak result
    simp only [TypeExpr.words, List.mem_cons, List.mem_append, not_or]
    simp [punctWord, hps, this]
  | .predicate _ _ target => by
    simpa [TypeExpr.words, identWord] using TypeExpr.no_lineBreak target
  | .keyword _ name => by simp only [TypeExpr.words]; split <;> simp [keywordWord, identWord]
  | .null _ => by simp [TypeExpr.words, keywordWord]
  | .literal _ (.string _) | .literal _ (.number _) | .literal _ (.bigint _) | .literal _ (.bool _) => by
    simp [TypeExpr.words, LitType.words, keywordWord]
  | .ref _ name [] => by simp [TypeExpr.words, identWord]
  | .ref _ name (a :: args) => by
    have := nil_not_mem_separated "," _ (TypeExpr.no_lineBreakAll (a :: args))
    simp only [TypeExpr.words, List.mem_cons, List.mem_append, not_or]
    simp [identWord, punctWord, this]
  | .array _ elem => by
    have := TypeExpr.no_lineBreak elem
    simp only [TypeExpr.words, List.mem_append, List.mem_cons, not_or]
    simp [punctWord, this]
  | .union _ [] => by simp [TypeExpr.words, TypeExpr.wordsOf, separated]
  | .union _ [m] => by
    have := TypeExpr.no_lineBreak m
    simp only [TypeExpr.words, List.mem_cons, not_or]
    simp [punctWord, this]
  | .union _ (a :: b :: ms) => by
    simp only [TypeExpr.words]
    exact nil_not_mem_separated "|" _ (TypeExpr.no_lineBreakAll (a :: b :: ms))
  | .paren _ inner => by
    have := TypeExpr.no_lineBreak inner
    simp only [TypeExpr.words, List.mem_cons, List.mem_append, not_or]
    simp [punctWord, this]
  | .tuple _ ro elems => by
    have := nil_not_mem_separated "," _ (TypeExpr.no_lineBreakAll elems)
    cases ro <;> simp only [TypeExpr.words, List.mem_cons, List.mem_append, not_or] <;>
      simp [identWord, punctWord, this]
  | .object _ fields => by
    have hfields := TypeField.no_lineBreakAll fields
    simp only [TypeExpr.words, List.mem_cons, List.mem_append, not_or]
    simp [punctWord, hfields]

theorem TypeExpr.no_lineBreakAll : ∀ ts : List TypeExpr, ∀ x ∈ TypeExpr.wordsOf ts, [] ∉ x
  | [], _, hx => by simp [TypeExpr.wordsOf] at hx
  | t :: ts, x, hx => by
    simp only [TypeExpr.wordsOf, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact TypeExpr.no_lineBreak t
    · exact TypeExpr.no_lineBreakAll ts x hx

theorem TypeField.no_lineBreak : ∀ f : TypeField, [] ∉ f.words
  | .field _ readonly name optional type => by
    have := TypeExpr.no_lineBreak type
    have hname : propertyName name ≠ [] := by
      intro hnil
      have := propertyName_length name
      rw [hnil] at this
      contradiction
    simp only [TypeField.words, List.mem_cons, List.mem_append, not_or]
    simp [identWord, punctWord, hname, this]

theorem TypeField.no_lineBreakAll : ∀ fs : List TypeField, [] ∉ TypeField.wordsOf fs
  | [] => by simp [TypeField.wordsOf]
  | f :: fs => by
    simpa only [TypeField.wordsOf, List.mem_append, not_or] using
      And.intro (TypeField.no_lineBreak f) (TypeField.no_lineBreakAll fs)


theorem TypeParam.no_lineBreakAll : ∀ ps : List TypeParam, ∀ x ∈ TypeParam.wordsOf ps, [] ∉ x
  | [], _, hx => by simp [TypeParam.wordsOf] at hx
  | .param n t :: ps, x, hx => by
    simp only [TypeParam.wordsOf, List.mem_cons] at hx
    rcases hx with rfl | hx
    · have := TypeExpr.no_lineBreak t
      simp [identWord, punctWord, this]
    · exact TypeParam.no_lineBreakAll ps x hx

end
/-- Words that end in a word with tokens, so that a token follows the last
of them on the same line unless a `lineBreak` comes next. -/
def WordsEnd (ws : List Word) : Prop := ws ≠ [] ∧ ws.getLast? ≠ some []

theorem WordsEnd.append {a b : List Word} (hb : WordsEnd b) : WordsEnd (a ++ b) := by
  obtain ⟨h1, h2⟩ := hb
  refine ⟨by simp [h1], ?_⟩
  rw [List.getLast?_append]
  cases h : b.getLast? with
  | none => simp at h; exact absurd h h1
  | some x => simpa [h] using h2

theorem WordsEnd.single {w : Word} (hw : w ≠ []) : WordsEnd [w] := ⟨by simp, by simpa using hw⟩

theorem WordsEnd.cons {w : Word} {ws : List Word} (h : WordsEnd ws) : WordsEnd (w :: ws) :=
  WordsEnd.append (a := [w]) h

theorem WordsEnd.of_no_nil {w : Word} {ws : List Word} (hw : w ≠ []) (h : [] ∉ ws) : WordsEnd (w :: ws) := by
  refine ⟨by simp, fun he => ?_⟩
  rcases List.mem_cons.mp (List.mem_of_getLast? he) with hx | hx
  · exact hw hx.symm
  · exact h hx

theorem propertyName_ne_nil (n : String) : propertyName n ≠ [] := by
  unfold propertyName; split <;> simp [keywordWord, identWord]

theorem WordsEnd.flatten_ne {ws : List Word} (h : WordsEnd ws) : ws.flatten ≠ [] := by
  intro hf
  cases hx : ws.getLast? with
  | none => exact h.1 (List.getLast?_eq_none_iff.mp hx)
  | some x =>
    apply h.2
    rw [hx, List.flatten_eq_nil_iff.mp hf x (List.mem_of_getLast? hx)]

theorem Touching.ne_nil {ts : List Token} {ws : List Word} (h : Touching ts ws) (he : WordsEnd ws) : ts ≠ [] := by
  rintro rfl; exact he.flatten_ne (by simpa using h.kinds.symm)

theorem WordsEnd.punct {a : List Word} (p : String) : WordsEnd (a ++ [punctWord p]) :=
  WordsEnd.append (WordsEnd.single (by simp [punctWord]))

theorem WordsEnd.enclosed {a : List Word} (o c : String) (items : List (List Word)) :
    WordsEnd (a ++ enclose o c items) := by
  simpa [enclose] using WordsEnd.punct (a := a ++ punctWord o :: separated "," items) c

theorem callbackGap_flatten (line : List Word) : (callbackGap line).flatten = [] := by
  unfold callbackGap
  split <;> rfl

theorem callbackGap_append_punct (line : List Word) (p : String) (hp : p ≠ ">") :
    callbackGap (line ++ [punctWord p]) = [lineBreak] := by
  simp [callbackGap, punctWord, hp]

theorem callbackGap_keyword (k : String) :
    callbackGap [keywordWord k] = [lineBreak] := by
  simp [callbackGap, keywordWord]

theorem callbackGap_punct (p : String) (hp : p ≠ ">") :
    callbackGap [punctWord p] = [lineBreak] :=
  callbackGap_append_punct [] p hp

theorem callbackGap_append (a b : List Word) (hb : b ≠ []) :
    callbackGap (a ++ b) = callbackGap b := by
  cases he : b.getLast? with
  | none => exact (hb (List.getLast?_eq_none_iff.mp he)).elim
  | some w =>
    unfold callbackGap
    rw [List.getLast?_append, he]
    rfl

theorem callbackGap_cons_nonempty (w : Word) (ws : List Word) (h : ws ≠ []) :
    callbackGap (w :: ws) = callbackGap ws :=
  callbackGap_append [w] ws h

theorem joinWordLines_flatten : ∀ ls : List (List Word),
    (joinWordLines ls).flatten = (ls.map List.flatten).flatten
  | [] => rfl
  | [_] => by simp [joinWordLines]
  | _ :: _ :: _ => by simp [joinWordLines, callbackGap_flatten, joinWordLines_flatten]

theorem joinWordLines_trailing : ∀ ls : List (List Word), ls ≠ [] →
    joinWordLines ls ++ callbackGap (ls.getLastD []) =
      ls.flatMap (fun line => line ++ callbackGap line)
  | [], h => absurd rfl h
  | [_], _ => by simp [joinWordLines]
  | l :: m :: ls, _ => by
    simpa [joinWordLines, List.append_assoc, List.getLastD] using
      congrArg (l ++ callbackGap l ++ ·) (joinWordLines_trailing (m :: ls) (by simp))

theorem VarDecl.words_eq (d : VarDecl) :
    d.words = [d.kind.word, identWord d.name] ++ typeAnnotation d.type ++
      (match d.init with | some e => punctWord "=" :: e.words | none => []) ++ [punctWord ";"] := by
  rcases d with ⟨k, n, ty, init⟩
  cases init <;> simp only [VarDecl.words]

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

theorem Stmt.lines_ne_nil (s : Stmt) (d : Nat) : s.lines d ≠ [] := by
  cases s <;> simp [Stmt.lines]
  · rename_i _ v; cases v <;> simp [Stmt.lines]
  · rename_i _ _ _ e; cases e <;> simp [Stmt.lines]

theorem Stmt.linesOf_append (d : Nat) (a b : List Stmt) :
    Stmt.linesOf d (a ++ b) = Stmt.linesOf d a ++ Stmt.linesOf d b := by
  induction a with
  | nil => rfl
  | cons s ss ih => simp [Stmt.linesOf, ih, List.append_assoc]

theorem Stmt.clauseLines_append (d : Nat) (a b : List (Option Expr × List Stmt)) :
    Stmt.clauseLines d (a ++ b) = Stmt.clauseLines d a ++ Stmt.clauseLines d b := by
  induction a with
  | nil => rfl
  | cons item items ih => cases item; simp [Stmt.clauseLines, ih, List.append_assoc]

theorem lastD_cons_nonempty {α : Type} (x z : α) (xs : List α) (h : xs ≠ []) :
    (x :: xs).getLastD z = xs.getLastD z := by
  cases xs <;> simp_all [List.getLastD]

theorem lastD_append_nonempty {α : Type} (xs ys : List α) (z : α) (h : ys ≠ []) :
    (xs ++ ys).getLastD z = ys.getLastD z := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.cons_append, lastD_cons_nonempty x z (xs ++ ys) (by simp [h])]
    exact ih

section

attribute [local simp] callbackGap_append callbackGap_cons_nonempty callbackGap_punct
  callbackGap_keyword Stmt.lines_ne_nil lastD_cons_nonempty lastD_append_nonempty

theorem Stmt.callbackGap_last_lines : ∀ (s : Stmt) (d : Nat),
    callbackGap (((s.lines d).map Prod.snd).getLastD []) = [lineBreak]
  | .varDecl _ ⟨_, _, _, i⟩, _ => by
    cases i <;> simp [Stmt.lines, VarDecl.words]
  | .destructure .., _ | .objectDestructure .., _ | .exprStmt .., _
  | .returnStmt _ none, _ | .returnStmt _ (some _), _
  | .breakStmt _, _ | .continueStmt _, _ | .empty _, _ | .throwStmt .., _ => by
    simp [Stmt.lines]
  | .ifStmt _ _ t none, d | .forOfStmt _ _ _ _ t, d | .forOfPattern _ _ _ _ t, d
  | .forStmt _ _ _ _ t, d | .whileStmt _ _ t, d | .funDecl _ _ _ _ _ t, d => by
    simp only [Stmt.lines, List.map_cons]
    rw [lastD_cons_nonempty _ _ _ (by simp)]
    exact Stmt.callbackGap_last_lines t _
  | .ifStmt _ _ t (some e), d => by
    simp only [Stmt.lines, List.map_cons, List.map_append]
    rw [lastD_append_nonempty _ _ _ (by simp)]
    rw [lastD_cons_nonempty _ _ _ (by simp)]
    exact Stmt.callbackGap_last_lines e _
  | .tryCatch _ _ _ e, d => by
    simp only [Stmt.lines, List.map_cons, List.map_append]
    rw [lastD_append_nonempty _ _ _ (by simp)]
    rw [lastD_cons_nonempty _ _ _ (by simp)]
    exact Stmt.callbackGap_last_lines e _
  | .block .., _ | .switchStmt .., _ => by
    simp only [Stmt.lines, List.map_cons, List.map_append, List.map_nil]
    rw [List.getLastD_concat]
    exact callbackGap_punct _ (by decide)

mutual

theorem Stmt.blockWords_lines : ∀ (s : Stmt) (d : Nat),
    s.blockWords ++ [lineBreak] =
      ((s.lines d).map Prod.snd).flatMap (fun line => line ++ callbackGap line)
  | s, d => by
    rw [Stmt.lines_words s d]
    unfold Stmt.blockWords
    rw [← Stmt.callbackGap_last_lines s 0]
    exact joinWordLines_trailing _ (by simp)

theorem Stmt.blockWordsOf_lines : ∀ (ss : List Stmt) (d : Nat),
    Stmt.blockWordsOf ss = ((Stmt.linesOf d ss).map Prod.snd).flatMap (fun line => line ++ callbackGap line)
  | ss, d => by simp only [Stmt.blockWordsOf, Stmt.linesOf_words ss d]

theorem Stmt.clauseBlockWords_lines : ∀ (cs : List (Option Expr × List Stmt)) (d : Nat),
    Stmt.clauseBlockWords cs =
      ((Stmt.clauseLines d cs).map Prod.snd).flatMap (fun line => line ++ callbackGap line)
  | cs, d => by simp only [Stmt.clauseBlockWords, Stmt.clauseLines_words cs d]

end

end

/-- A block arrow prints the same lines as an ordinary statement block. -/
theorem Stmt.blockWords_eq_join (s : Stmt) (d : Nat) :
    s.blockWords = joinWordLines ((s.lines d).map Prod.snd) := by
  apply List.append_cancel_right (bs := [lineBreak])
  rw [← s.callbackGap_last_lines d]
  rw [joinWordLines_trailing _ (by simpa using s.lines_ne_nil d)]
  simpa only [s.callbackGap_last_lines d] using s.blockWords_lines d

theorem callbackLines_flatten : ∀ ls : List (List Word),
    (ls.flatMap (fun line => line ++ callbackGap line)).flatten = ls.flatMap List.flatten
  | [] => rfl
  | l :: ls => by
    simp only [List.flatMap_cons, List.flatten_append, callbackGap_flatten,
      List.append_nil, callbackLines_flatten]

theorem Stmt.blockWords_tokens_lines (s : Stmt) (d : Nat) :
    s.blockWords.flatten = (s.lines d).flatMap (fun l => l.2.flatten) := by
  rw [s.blockWords_eq_join d, joinWordLines_flatten]
  simp only [List.map_map, Function.comp_def]
  rfl

theorem Stmt.blockWordsOf_tokens_lines (ss : List Stmt) (d : Nat) :
    (Stmt.blockWordsOf ss).flatten = (Stmt.linesOf d ss).flatMap (fun l => l.2.flatten) := by
  rw [Stmt.blockWordsOf_lines ss d, callbackLines_flatten, List.flatMap_map]

theorem Stmt.clauseBlockWords_tokens_lines (cs : List (Option Expr × List Stmt)) (d : Nat) :
    (Stmt.clauseBlockWords cs).flatten = (Stmt.clauseLines d cs).flatMap (fun l => l.2.flatten) := by
  rw [Stmt.clauseBlockWords_lines cs d, callbackLines_flatten, List.flatMap_map]

theorem Touching.laid_join : ∀ {ls : List (List Word)} {ts : List Token},
    Touching ts (joinWordLines ls) → GtOK ts → Laid ts ls
  | [], ts, ht, _ => ht
  | [l], ts, ht, hg => ⟨ts, [], by simp, ht, hg, by simp [LineBoundary], rfl⟩
  | l :: m :: ls, ts, ht, hg => by
    obtain ⟨a, b, rfl, ha, hb⟩ := Touching.append_split (ws₁ := l)
      (by simpa only [joinWordLines, List.append_assoc] using ht)
    have hb' : LineBoundary l b ∧ Touching b (joinWordLines (m :: ls)) := by
      unfold callbackGap at hb
      split at hb
      · rename_i h
        exact ⟨fun _ _ => .inr (beq_iff_eq.mp h), hb⟩
      · obtain ⟨hn, hb⟩ := Touching.after_lineBreak hb
        exact ⟨fun y hy => .inl (hn y hy), hb⟩
    exact ⟨a, b, rfl, ha, hg.left, hb'.1, Touching.laid_join hb'.2 hg.right⟩

theorem joinWordLines_cons_nonempty (l : List Word) (ls : List (List Word)) (h : ls ≠ []) :
    joinWordLines (l :: ls) = l ++ callbackGap l ++ joinWordLines ls := by
  cases ls with
  | nil => exact False.elim (h rfl)
  | cons _ _ => rfl

theorem Stmt.callbackWords_block (sp : Span) (ss : List Stmt) (d : Nat) :
    joinWordLines (((Stmt.block sp ss).lines d).map Prod.snd) =
      punctWord "{" :: lineBreak ::
        joinWordLines (((Stmt.linesOf (d + 1) ss).map Prod.snd) ++ [[punctWord "}"]]) := by
  simp only [Stmt.lines, List.map_cons, List.map_append, List.map_nil, List.cons_append]
  rw [joinWordLines_cons_nonempty _ _ (by simp)]
  rfl

theorem WordsEnd.joinWordLines : ∀ ls : List (List Word),
    ls ≠ [] → WordsEnd (ls.getLastD []) → WordsEnd (joinWordLines ls)
  | [], h, _ => False.elim (h rfl)
  | [l], _, h => by simpa [joinWordLines] using h
  | l :: m :: ls, _, h => by
    apply WordsEnd.append
    apply WordsEnd.joinWordLines (m :: ls) (by simp)
    simpa only [lastD_cons_nonempty l [] (m :: ls) (by simp)] using h

section
attribute [local simp] Stmt.lines_ne_nil lastD_cons_nonempty lastD_append_nonempty

theorem Stmt.lastLine_wordsEnd : ∀ (s : Stmt) (d : Nat),
    WordsEnd (((s.lines d).map Prod.snd).getLastD [])
  | .varDecl _ ⟨_, _, _, i⟩, _ => by
    cases i <;> simp [Stmt.lines, VarDecl.words]
    all_goals
      repeat (first | exact WordsEnd.single (by simp [punctWord]) | apply WordsEnd.cons | apply WordsEnd.append)
  | .destructure .., _ | .objectDestructure .., _ | .exprStmt .., _
  | .returnStmt _ none, _ | .returnStmt _ (some _), _
  | .breakStmt _, _ | .continueStmt _, _ | .empty _, _ | .throwStmt .., _ => by
    simp only [Stmt.lines, List.map_cons, List.map_nil, List.getLastD_cons, List.getLastD_nil]
    all_goals
      repeat (first | exact WordsEnd.single (by simp [punctWord]) | apply WordsEnd.cons | apply WordsEnd.append)
  | .ifStmt _ _ t none, d | .forOfStmt _ _ _ _ t, d | .forOfPattern _ _ _ _ t, d
  | .forStmt _ _ _ _ t, d | .whileStmt _ _ t, d | .funDecl _ _ _ _ _ t, d => by
    simp only [Stmt.lines, List.map_cons]
    rw [lastD_cons_nonempty _ _ _ (by simp)]
    exact Stmt.lastLine_wordsEnd t _
  | .ifStmt _ _ t (some e), d => by
    simp only [Stmt.lines, List.map_cons, List.map_append]
    rw [lastD_append_nonempty _ _ _ (by simp)]
    rw [lastD_cons_nonempty _ _ _ (by simp)]
    exact Stmt.lastLine_wordsEnd e _
  | .tryCatch _ _ _ e, d => by
    simp only [Stmt.lines, List.map_cons, List.map_append]
    rw [lastD_append_nonempty _ _ _ (by simp)]
    rw [lastD_cons_nonempty _ _ _ (by simp)]
    exact Stmt.lastLine_wordsEnd e _
  | .block .., _ | .switchStmt .., _ => by
    simp only [Stmt.lines, List.map_cons, List.map_append, List.map_nil]
    rw [List.getLastD_concat]
    exact WordsEnd.single (by simp [punctWord])

end

theorem Stmt.callbackWordsEnd (s : Stmt) (d : Nat) :
    WordsEnd (joinWordLines ((s.lines d).map Prod.snd)) :=
  WordsEnd.joinWordLines _ (by simpa using s.lines_ne_nil d) (s.lastLine_wordsEnd d)

theorem Expr.wordsEnd : ∀ e : Expr, WordsEnd e.words
  | .ident .. | .number .. | .bigint .. | .string .. | .regexp .. | .null _ | .this _ => by
    simp [WordsEnd, Expr.words, identWord, keywordWord]
  | .bool _ b => by cases b <;> simp [WordsEnd, Expr.words, keywordWord]
  | .array _ _ | .object _ _ => by simpa [Expr.words] using WordsEnd.enclosed (a := []) _ _ _
  | .paren _ i => by simpa [Expr.words] using WordsEnd.punct (a := punctWord "(" :: i.words) ")"
  | .member _ o n | .optMember _ o n => by
    simp only [Expr.words]
    exact WordsEnd.append (WordsEnd.cons (WordsEnd.single (propertyName_ne_nil n)))
  | .index _ o i => by simpa [Expr.words] using WordsEnd.punct (a := o.words ++ punctWord "[" :: i.words) "]"
  | .optIndex _ o i => by
    simpa [Expr.words] using WordsEnd.punct (a := o.words ++ punctWord "?." :: punctWord "[" :: i.words) "]"
  | .call _ c as => by
    simpa [Expr.words, List.append_assoc] using WordsEnd.enclosed (a := c.words ++ callBreak c) "(" ")" (Expr.wordsOf as)
  | .new _ c ts as => by
    simpa [Expr.words, List.append_assoc] using
      WordsEnd.enclosed (a := keywordWord "new" :: identWord c :: typeArgWords ts) "(" ")" (Expr.wordsOf as)
  | .unary _ _ a | .prefix _ _ a | .spread _ a => by simp only [Expr.words]; exact WordsEnd.cons (Expr.wordsEnd a)
  | .postfix _ op a => by simpa [Expr.words] using WordsEnd.punct (a := a.words) op.symbol
  | .binary _ _ _ r | .assign _ _ _ r => by
    simp only [Expr.words]; exact WordsEnd.append (WordsEnd.cons (Expr.wordsEnd r))
  | .cond _ t a b => by
    simp only [Expr.words]
    simpa [List.append_assoc] using WordsEnd.append (a := t.words ++ punctWord "?" :: a.words)
      (WordsEnd.cons (w := punctWord ":") (Expr.wordsEnd b))
  | .arrow _ _ _ b => by simp only [Expr.words]; exact WordsEnd.append (WordsEnd.cons (Expr.wordsEnd b))
  | .arrowBlock _ _ _ b => by
    simpa only [Expr.words] using
      WordsEnd.append (a := arrowParams _ _) (WordsEnd.cons (w := punctWord "=>") (b.callbackWordsEnd 0))
  | .asConst _ l => by
    simp only [Expr.words]; exact WordsEnd.append (WordsEnd.cons (WordsEnd.single (by simp [keywordWord])))
  | .satisfies _ l t => by
    simp only [Expr.words]
    exact WordsEnd.append (WordsEnd.of_no_nil (w := identWord "satisfies") (by simp [identWord]) (TypeExpr.no_lineBreak t))

/-- When the words before `v` end in a word with tokens, no line break comes
before the first token of `v`. -/
theorem Touching.junction : ∀ {ts : List Token} {ws₁ ws₂ : List Word} {v : Word},
    Touching ts (ws₁ ++ v :: ws₂) → WordsEnd ws₁ → v ≠ [] →
    ∃ a b, ts = a ++ b ∧ Touching a ws₁ ∧ Touching b (v :: ws₂) ∧ ∀ y ∈ b.head?, y.newlineBefore = false
  | _, [], _, _, _, he, _ => absurd rfl he.1
  | _, [w], ws₂, v, h, he, hv => by
    obtain ⟨a, b, rfl, ha, hp, hb⟩ := h
    have hw : w ≠ [] := by simpa using he.2
    refine ⟨a, b, by simp, ⟨a, [], by simp, ha, ?_, rfl⟩, hb, ?_⟩
    · match w, hw, hp with
      | _ :: _, _, hp => exact ⟨hp.1, hp.2.1, by simp⟩
    · match w, hw, hp with
      | _ :: _, _, hp => exact hp.2.2 v rfl hv
  | _, w :: w' :: ws₁, ws₂, v, h, he, hv => by
    obtain ⟨a, b, rfl, ha, hp, hb⟩ := h
    have he' : WordsEnd (w' :: ws₁) := ⟨by simp, by simpa [List.getLast?_cons] using he.2⟩
    obtain ⟨b₁, b₂, rfl, h₁, h₂, hh⟩ := Touching.junction (by simpa using hb) he' hv
    refine ⟨a ++ b₁, b₂, by simp, ⟨a, b₁, rfl, ha, ?_, h₁⟩, h₂, hh⟩
    match w, hp with
    | [], hp =>
      intro y hy
      cases b₁ with
      | nil => exact absurd rfl (h₁.ne_nil he')
      | cons z _ => exact hp y (by simpa using hy)
    | _ :: _, hp =>
      refine ⟨hp.1, hp.2.1, fun u hu hu' y hy => ?_⟩
      cases b₁ with
      | nil => exact absurd rfl (h₁.ne_nil he')
      | cons z _ => exact hp.2.2 u (by simpa using hu) hu' y (by simpa using hy)

theorem WordsEnd.of_separated : ∀ {w : Word} (items : List (List Word)), w ≠ [] → (∀ x ∈ items, WordsEnd x) →
    WordsEnd (w :: separated "," items)
  | _, [], hw, _ => WordsEnd.single hw
  | _, [x], _, h => WordsEnd.cons (h x (by simp))
  | _, x :: y :: ys, _, h => by
    change WordsEnd (_ :: (x ++ punctWord "," :: separated "," (y :: ys)))
    exact WordsEnd.cons (WordsEnd.append (WordsEnd.of_separated (y :: ys) (by simp [punctWord])
      (fun z hz => h z (by simp_all))))

theorem Expr.wordsEnd_map (es : List Expr) : ∀ x ∈ es.map Expr.words, WordsEnd x := by
  intro x hx
  obtain ⟨e, _, rfl⟩ := List.mem_map.mp hx
  exact Expr.wordsEnd e

/-! ### The first token of an expression -/

/-- A token that can start an expression. -/
def startsExpr : TokenKind → Bool
  | .regexp .. => true
  | .ident _ | .number _ | .bigint _ | .string _ | .keyword _ => true
  | .punct p => p ∈ ["(", "[", "{", "!", "-", "+", "~", "++", "--", "..."]
  | .eof => false

/-- An expression has tokens, and the first can start an expression. -/
theorem Expr.first : ∀ e : Expr, ∃ k, e.tokens.head? = some k ∧ startsExpr k = true
  | .ident _ n => ⟨.ident n, by simp [Expr.tokens, Expr.words, identWord], rfl⟩
  | .this _ => ⟨.keyword "this", by simp [Expr.tokens, Expr.words, keywordWord], rfl⟩
  | .number _ t => ⟨.number t, by simp [Expr.tokens, Expr.words], rfl⟩
  | .bigint _ t => ⟨.bigint t, by simp [Expr.tokens, Expr.words], rfl⟩
  | .string _ v => ⟨.string v, by simp [Expr.tokens, Expr.words], rfl⟩
  | .regexp _ v target fl => ⟨.regexp v target fl, by simp [Expr.tokens, Expr.words], rfl⟩
  | .bool _ b => ⟨.keyword (if b then "true" else "false"), by simp [Expr.tokens, Expr.words, keywordWord], rfl⟩
  | .null _ => ⟨.keyword "null", by simp [Expr.tokens, Expr.words, keywordWord], rfl⟩
  | .array _ es => ⟨.punct "[", by simp [Expr.tokens, Expr.words, enclose, punctWord], by decide⟩
  | .object _ ps => ⟨.punct "{", by simp [Expr.tokens, Expr.words, enclose, punctWord], by decide⟩
  | .paren _ i => ⟨.punct "(", by simp [Expr.tokens, Expr.words, punctWord], by decide⟩
  | .new .. => ⟨.keyword "new", by simp [Expr.tokens, Expr.words, keywordWord], rfl⟩
  | .spread .. => ⟨.punct "...", by simp [Expr.tokens, Expr.words, punctWord], by decide⟩
  | .arrow _ parens ps _ => by
    rcases arrowParams_cases parens ps with ⟨p, _, _, h⟩ | h
    · exact ⟨.ident p.name, by simp [Expr.tokens, Expr.words, h, identWord], rfl⟩
    · exact ⟨.punct "(", by simp [Expr.tokens, Expr.words, h, enclose, punctWord], by decide⟩
  | .arrowBlock _ parens ps _ => by
    rcases arrowParams_cases parens ps with ⟨p, _, _, h⟩ | h
    · exact ⟨.ident p.name, by simp [Expr.tokens, Expr.words, h, identWord], rfl⟩
    · exact ⟨.punct "(", by simp [Expr.tokens, Expr.words, h, enclose, punctWord], by decide⟩
  | .member _ o _ => by
    obtain ⟨k, h, hk⟩ := Expr.first o
    exact ⟨k, by simp [Expr.tokens, Expr.words] at h ⊢; simp [h], hk⟩
  | .optMember _ o _ => by
    obtain ⟨k, h, hk⟩ := Expr.first o
    exact ⟨k, by simp [Expr.tokens, Expr.words] at h ⊢; simp [h], hk⟩
  | .index _ o _ | .optIndex _ o _ => by
    obtain ⟨k, h, hk⟩ := Expr.first o
    exact ⟨k, by simp [Expr.tokens, Expr.words] at h ⊢; simp [h], hk⟩
  | .call _ c _ => by
    obtain ⟨k, h, hk⟩ := Expr.first c
    exact ⟨k, by simp [Expr.tokens, Expr.words] at h ⊢; simp [h], hk⟩
  | .postfix _ _ a => by
    obtain ⟨k, h, hk⟩ := Expr.first a
    exact ⟨k, by simp [Expr.tokens, Expr.words] at h ⊢; simp [h], hk⟩
  | .binary _ _ l _ => by
    obtain ⟨k, h, hk⟩ := Expr.first l
    exact ⟨k, by simp [Expr.tokens, Expr.words] at h ⊢; simp [h], hk⟩
  | .asConst _ l => by
    obtain ⟨k, h, hk⟩ := Expr.first l
    exact ⟨k, by simp [Expr.tokens, Expr.words] at h ⊢; simp [h], hk⟩
  | .satisfies _ l _ => by
    obtain ⟨k, h, hk⟩ := Expr.first l
    exact ⟨k, by simp [Expr.tokens, Expr.words] at h ⊢; simp [h], hk⟩
  | .cond _ t _ _ => by
    obtain ⟨k, h, hk⟩ := Expr.first t
    exact ⟨k, by simp [Expr.tokens, Expr.words] at h ⊢; simp [h], hk⟩
  | .assign _ _ t _ => by
    obtain ⟨k, h, hk⟩ := Expr.first t
    exact ⟨k, by simp [Expr.tokens, Expr.words] at h ⊢; simp [h], hk⟩
  | .unary _ op _ => by
    have key : ∃ k, symbol op.symbol = [k] ∧ startsExpr k = true := by
      cases op
      · exact ⟨.punct "!", by simp [symbol, UnaryOp.symbol, Lex.reservedWords, punctWord], by decide⟩
      · exact ⟨.punct "-", by simp [symbol, UnaryOp.symbol, Lex.reservedWords, punctWord], by decide⟩
      · exact ⟨.punct "+", by simp [symbol, UnaryOp.symbol, Lex.reservedWords, punctWord], by decide⟩
      · exact ⟨.punct "~", by simp [symbol, UnaryOp.symbol, Lex.reservedWords, punctWord], by decide⟩
      · exact ⟨.keyword "typeof", by simp [symbol, UnaryOp.symbol, Lex.reservedWords, keywordWord], by decide⟩
      · exact ⟨.keyword "void", by simp [symbol, UnaryOp.symbol, Lex.reservedWords, keywordWord], by decide⟩
    obtain ⟨k, hk, hs⟩ := key
    exact ⟨k, by simp [Expr.tokens, Expr.words, hk], hs⟩
  | .prefix _ op _ => by
    cases op
    · exact ⟨.punct "++", by simp [Expr.tokens, Expr.words, UpdateOp.symbol, punctWord], by decide⟩
    · exact ⟨.punct "--", by simp [Expr.tokens, Expr.words, UpdateOp.symbol, punctWord], by decide⟩

/-! ### Operators -/

/-- The derived `==` on positions is equality, so that a proof can read
`peekGreater`'s test that two tokens touch. -/
instance : ReflBEq Pos where
  rfl {a} := by cases a; simp [BEq.beq, instBEqPos.beq]

instance : LawfulBEq Pos where
  eq_of_beq {a b} h := by cases a; cases b; simp [BEq.beq, instBEqPos.beq] at h; simp [h]

theorem startsExpr_ne {k : TokenKind} (h : startsExpr k = true) : k ≠ .punct ">" ∧ k ≠ .punct "=" := by
  constructor <;> (intro e; subst e; simp [startsExpr] at h)

/-- Split the tokens `ha` of an operator's symbol, and read `hc` and `hs` for them. In a hygienic
macro, the pattern `rfl` is a name, so the steps name each equation and `subst` it. -/
macro "op_tokens " ha:ident hc:ident hs:ident : tactic => `(tactic|
  ((first
      | (obtain ⟨_, hx, _⟩ := $ha; subst hx)
      | ((repeat (replace $ha := List.map_eq_cons_iff.mp $ha; obtain ⟨_, _, hx, _, $ha:ident⟩ := $ha; subst hx));
          have hnil := List.map_eq_nil_iff.mp $ha; subst hnil))
    <;> (try simp [Chained] at $hc:ident) <;> simp at $hs:ident))

theorem peekBinaryOp_op {s : ParseState} {op : BinOp} {a : List Token} {u : Token} {r : List Token}
    (hs : s.rest = a ++ u :: r) (ha : a.map (·.kind) = symbol op.symbol) (hc : Chained a)
    (hu : startsExpr u.kind = true) :
    Parse.peekBinaryOp s = .ok (some (op, a.length)) s := by
  have ⟨h1, h2⟩ := startsExpr_ne hu
  cases op <;> simp [BinOp.symbol, symbol, Lex.reservedWords, punctWord, keywordWord] at ha <;> op_tokens ha hc hs <;>
    simp [Parse.peekBinaryOp, Parse.peek, Parse.peekGreater, Parse.peekAt_rest, *, Token.isPunct,
      BinOp.ofSymbol?, BinOp.all, BinOp.symbol, bind, EStateM.bind, pure, EStateM.pure]

theorem peekAssignOp_op {s : ParseState} {op : AssignOp} {a : List Token} {u : Token} {r : List Token}
    (hs : s.rest = a ++ u :: r) (ha : a.map (·.kind) = symbol op.symbol) (hc : Chained a)
    (hu : startsExpr u.kind = true) :
    Parse.peekAssignOp s = .ok (some (op, a.length)) s := by
  have ⟨h1, h2⟩ := startsExpr_ne hu
  cases op <;> simp [AssignOp.symbol, symbol, Lex.reservedWords, punctWord] at ha <;> op_tokens ha hc hs <;>
    simp [Parse.peekAssignOp, Parse.peek, Parse.peekGreater, Parse.peekAt_rest, *, Token.isPunct,
      AssignOp.ofSymbol?, AssignOp.all, AssignOp.symbol, bind, EStateM.bind, pure, EStateM.pure]

/-- No binary operator starts an assignment's symbol. -/
theorem peekBinaryOp_assignOp {s : ParseState} {op : AssignOp} {a : List Token} {u : Token} {r : List Token}
    (hs : s.rest = a ++ u :: r) (ha : a.map (·.kind) = symbol op.symbol) (hc : Chained a)
    (hu : startsExpr u.kind = true) :
    Parse.peekBinaryOp s = .ok none s := by
  have ⟨h1, h2⟩ := startsExpr_ne hu
  cases op <;> simp [AssignOp.symbol, symbol, Lex.reservedWords, punctWord] at ha <;> op_tokens ha hc hs <;>
    simp [Parse.peekBinaryOp, Parse.peek, Parse.peekGreater, Parse.peekAt_rest, *, Token.isPunct,
      BinOp.ofSymbol?, BinOp.all, BinOp.symbol, bind, EStateM.bind, pure, EStateM.pure]

theorem peekBinaryOp_question {s : ParseState} {x : Token} {r : List Token} (hs : s.rest = x :: r)
    (hx : x.kind = .punct "?") : Parse.peekBinaryOp s = .ok none s := by
  simp [Parse.peekBinaryOp, Parse.peek_eq hs, hx, BinOp.ofSymbol?, BinOp.all, BinOp.symbol, bind,
    EStateM.bind, pure, EStateM.pure]

/-- A token kind that continues no left-hand side and no postfix expression. -/
def stopsPostfix (k : TokenKind) : Bool :=
  k != .punct "." && k != .punct "[" && k != .punct "(" && k != .punct "?." && k != .punct "!" &&
    k != .punct "++" && k != .punct "--"

theorem endsPostfix_of {x : Token} {r : List Token} (h : stopsPostfix x.kind = true) : EndsPostfix (x :: r) := by
  simp only [stopsPostfix, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  refine ⟨fun t ht => ?_, fun t ht => ?_⟩ <;> simp at ht <;> subst ht
  · exact ⟨h1, h2, h3, h4, fun e => absurd e h5⟩
  · rintro (e | e)
    · exact absurd e h6
    · exact absurd e h7

theorem binOp_head (op : BinOp) : ∃ k ks, symbol op.symbol = k :: ks ∧ stopsPostfix k = true := by
  cases op <;> simp [BinOp.symbol, symbol, Lex.reservedWords, punctWord, keywordWord, stopsPostfix]

theorem assignOp_head (op : AssignOp) :
    ∃ k ks, symbol op.symbol = k :: ks ∧ stopsPostfix k = true ∧ k ≠ .punct "?" ∧ k ≠ .punct "=>" := by
  cases op <;> simp [AssignOp.symbol, symbol, Lex.reservedWords, punctWord, stopsPostfix]

theorem binOp_notIdent (op : BinOp) {k : TokenKind} {ks : List TokenKind} (h : symbol op.symbol = k :: ks)
    (n : String) : k ≠ .ident n := by
  cases op <;> simp [BinOp.symbol, symbol, Lex.reservedWords, punctWord, keywordWord] at h <;>
    (try obtain ⟨rfl, -⟩ := h) <;> (try rw [← h.1]) <;> simp

theorem assignOp_notIdent (op : AssignOp) {k : TokenKind} {ks : List TokenKind} (h : symbol op.symbol = k :: ks)
    (n : String) : k ≠ .ident n := by
  cases op <;> simp [AssignOp.symbol, symbol, Lex.reservedWords, punctWord] at h <;>
    (try obtain ⟨rfl, -⟩ := h) <;> (try rw [← h.1]) <;> simp

/-- A binary operator ends every level whose least precedence is above the
operator's. -/
theorem endsBin_binOp {op : BinOp} {m : Nat} {a : List Token} {u : Token} {r : List Token}
    (ha : a.map (·.kind) = symbol op.symbol) (hc : Chained a) (hu : startsExpr u.kind = true)
    (hm : op.precedence < m) : EndsBin m (a ++ u :: r) := by
  obtain ⟨k, ks, hk, hst⟩ := binOp_head op
  have hni := binOp_notIdent op hk
  rw [hk] at ha
  obtain ⟨x, a', rfl, hx, _⟩ := List.map_eq_cons_iff.mp ha
  refine ⟨endsPostfix_of (hx ▸ hst), fun s hs => ⟨_, peekBinaryOp_op (op := op) hs (ha.trans hk.symm) hc hu,
    fun op' w h => ?_⟩, noTypeOp_of (fun n => hx ▸ hni n)⟩
  simp at h; obtain ⟨rfl, _⟩ := h; exact hm

/-- An assignment's symbol ends a conditional expression. -/
theorem endsCond_assignOp {op : AssignOp} {a : List Token} {u : Token} {r : List Token}
    (ha : a.map (·.kind) = symbol op.symbol) (hc : Chained a) (hu : startsExpr u.kind = true) :
    EndsCond (a ++ u :: r) := by
  obtain ⟨k, ks, hk, hst, hq, _⟩ := assignOp_head op
  have hni := assignOp_notIdent op hk
  rw [hk] at ha
  obtain ⟨x, a', rfl, hx, _⟩ := List.map_eq_cons_iff.mp ha
  refine ⟨⟨endsPostfix_of (hx ▸ hst), fun s hs => ⟨_, peekBinaryOp_assignOp (op := op) hs (ha.trans hk.symm) hc hu,
    fun op' w h => by simp at h⟩, noTypeOp_of (fun n => hx ▸ hni n)⟩, fun t ht => ?_⟩
  simp at ht; subst ht; rw [hx]; exact hq

theorem endsBin_question {x : Token} {r : List Token} (hx : x.kind = .punct "?") : EndsBin 0 (x :: r) :=
  ⟨endsPostfix_of (by simp [hx, stopsPostfix]), fun s hs => ⟨_, peekBinaryOp_question hs hx, by simp⟩,
    noTypeOp_of (by simp [hx])⟩

theorem EndsBin.mono {m m' : Nat} {rest : List Token} (h : EndsBin m rest) (hm : m ≤ m') : EndsBin m' rest :=
  ⟨h.1, fun s hs => by
    obtain ⟨o, ho, hp⟩ := h.2.1 s hs
    exact ⟨o, ho, fun op w e => Nat.lt_of_lt_of_le (hp op w e) hm⟩,
    fun u hu ht => Nat.lt_of_lt_of_le (h.2.2 u hu ht) hm⟩

/-! ### Steps of the parser -/

theorem Parse.requireFeature_ok {t : Token} {f : Feature} {s : ParseState} (h : s.target.supports f = true) :
    Parse.requireFeature t f s = .ok () s := by
  simp [Parse.requireFeature, h, get, getThe, MonadStateOf.get, EStateM.get, bind, EStateM.bind, pure,
    EStateM.pure]

/-- `skip` reads the tokens `a`, which `b` follows. -/
theorem Parse.skip_ok : ∀ (a : List Token) {b : List Token} {s : ParseState}, s.rest = a ++ b → b ≠ [] →
    s.left = s.rest.length → ∃ s', Parse.skip a.length s = .ok () s' ∧ Leaves s s' b
  | [], b, s, hs, _, hl => ⟨s, by simp [Parse.skip, pure, EStateM.pure],
      Leaves.refl (by simpa using hs) (by simp [hl, hs])⟩
  | x :: a, b, s, hs, hb, hl => by
    have hs' : s.rest = x :: (a ++ b) := by simpa using hs
    have hne : a ++ b ≠ [] := by simp [hb]
    let s₁ : ParseState := { s with rest := a ++ b, left := s.left - 1, lastStop := x.span.stop }
    obtain ⟨s', h, hL⟩ := Parse.skip_ok a (s := s₁) rfl hb (by simp [s₁, hl, hs'])
    refine ⟨s', ?_, leaves_trans (leaves_advance hs' hl) hL⟩
    simp only [Parse.skip, discard, Functor.mapConst, Function.comp_apply, bind,
      EStateM.bind, EStateM.map, Parse.advance_cons hs' hne]
    exact h

/-! ### Fuel -/

mutual

/-- How deep the subexpressions of `e` nest. -/
def Expr.height : Expr → Nat
  | .regexp .. => 0
  | .array _ es => Expr.heightOf es + 1
  | .object _ ps => Property.heightOf ps + 1
  | .paren _ i | .member _ i _ | .optMember _ i _ | .unary _ _ i | .prefix _ _ i | .postfix _ _ i =>
    i.height + 1
  | .index _ o i | .optIndex _ o i | .binary _ _ o i | .assign _ _ o i => max o.height i.height + 1
  | .call _ c as => max c.height (Expr.heightOf as) + 1
  | .new _ _ _ as => Expr.heightOf as + 1
  | .cond _ t a b => max t.height (max a.height b.height) + 1
  | .arrow _ _ _ b | .asConst _ b | .satisfies _ b _ => b.height + 1
  | .arrowBlock .. => 0
  -- `parseElement` reads the value of a spread with the fuel it gets.
  | .spread _ e => e.height
  | .ident .. | .number .. | .bigint .. | .string .. | .bool .. | .null _ | .this _ => 0

def Expr.heightOf : List Expr → Nat
  | [] => 0
  | e :: es => max e.height (Expr.heightOf es)

def Property.height : Property → Nat
  | .shorthand .. => 0
  | .keyValue _ _ v | .spread _ v => v.height

def Property.heightOf : List Property → Nat
  | [] => 0
  | p :: ps => max p.height (Property.heightOf ps)

end

/-- The fuel that the function for each level uses besides nine units for
each level of nesting. -/
@[simp] def Level.cost : Level → Nat
  | .assign => 8 | .cond => 7 | .bin _ => 6 | .unary => 5 | .postfix => 4 | .lhs => 3 | .primary => 2

/-- The fuel that the parser's function for `level` needs to read `e`. -/
def need (level : Level) (e : Expr) : Nat := 9 * e.height + level.cost

/-- The parser's function for `level`. -/
def parseAt (f : Nat) : Level → ParseM Expr
  | .assign => Parse.parseAssign blk f
  | .cond => Parse.parseConditional blk f
  | .bin m => Parse.parseBinary blk f m
  | .unary => Parse.parseUnary blk f
  | .postfix => Parse.parsePostfix blk f
  | .lhs => Parse.parseLeftHandSide blk f
  | .primary => Parse.parsePrimary blk f

/-- What may follow `e` when the function for `level` reads it. A conditional
expression ends with an assignment expression, so an assignment cannot follow
it. -/
def Ends : Level → Expr → List Token → Prop
  | .assign, _ => EndsAssign
  | .cond, .cond .. => EndsAssign
  | .cond, _ => EndsCond
  | .bin m, e => fun rest => EndsBin m rest ∧ (e.endsInType = true → TypeOK rest)
  | .unary, _ | .postfix, _ => EndsPostfix
  | .lhs, _ => EndsLhs
  | .primary, _ => fun _ => True

/-- The function for each level reads well-formed expressions with fuel `f`.
The block-arrow bodies must fit within `depth`. -/
def AllRead (blk : ParseM Stmt) (T : Edition) (f depth : Nat) : Prop :=
  ∀ (level : Level) (e : Expr), e.wfAt T level = true → need level e ≤ f →
    e.blockDepth ≤ depth →
    ReadsE T (parseAt (blk := blk) f level) e (Ends level e)

theorem AllRead.mono_depth {T : Edition} {f small large : Nat}
    (h : AllRead blk T f large) (hle : small ≤ large) : AllRead blk T f small := by
  intro level e he hn hd
  exact h level e he hn (Nat.le_trans hd hle)

theorem ReadsW.weaken {α : Type} {T : Edition} {erase : α → α} {words : α → List Word}
    {afterOK : List (TokenKind × Bool) → α → Bool} {p : ParseM α} {x : α} {E E' : List Token → Prop}
    (h : ReadsW T erase words afterOK p x E) (hE : ∀ r, E' r → E r) : ReadsW T erase words afterOK p x E' :=
  fun s ts rest hT hP hs hl ht hn hr he ha => h s ts rest hT hP hs hl ht hn hr (hE rest he) ha

/-! ### Lists -/

/-- What follows an item of a list that `close` ends: a `,` or the `close`. -/
def EndsItem (close : String) (rest : List Token) : Prop :=
  ∃ u r, rest = u :: r ∧ (u.kind = .punct "," ∨ u.kind = .punct close)

/-- `afterOK` for each item of a list, which `close` follows. -/
def ListAfter {α : Type} (afterOK : List (TokenKind × Bool) → α → Bool) (tokens : α → List TokenKind)
    (close : List (TokenKind × Bool)) : List α → Prop
  | [] => True
  | [x] => afterOK close x = true
  | x :: y :: rest => afterOK (sameLine (.punct "," :: joined "," ((y :: rest).map tokens)) ++ close) x = true ∧
      ListAfter afterOK tokens close (y :: rest)

theorem Touching.nil {ts : List Token} : Touching ts [] ↔ ts = [] := by simp [Touching]

/-- The loop of a list in `open … close`: it reads each item with `p`, and a
`,` between two items, and stops before the `close`. -/
theorem iterate_list {α : Type} {T : Edition} {erase : α → α} {words : α → List Word}
    {afterOK : List (TokenKind × Bool) → α → Bool} {p : ParseM α} {close : String} {refuse : Token → ParseM Unit}
    (hclose : close ≠ ",") (hend : ∀ x, WordsEnd (words x))
    (hsim : ∀ x {a b : List (TokenKind × Bool)}, ObsSim true a b → afterOK a x = afterOK b x) :
    ∀ (items : List α) (fuel : Nat) (acc : Array α) (s : ParseState) (ts rest : List Token) (c : Token),
      (∀ x ∈ items, ReadsW T erase words afterOK p x (EndsItem close)) →
      (∀ x ∈ items, ∃ k, (words x).flatten.head? = some k ∧ k ≠ .punct close ∧
        ∀ (t : Token) s, t.kind = k → refuse t s = .ok () s) →
      items.length < fuel → s.target = T → s.blockArrowProbes = [] →
      s.rest = ts ++ c :: rest → c.kind = .punct close → s.left = s.rest.length →
      Touching ts (separated "," (items.map words)) → GtOK ts →
      ListAfter afterOK (fun x => (words x).flatten) ((c :: rest).map Token.seen) items →
      ∃ res s', Parse.iterate fuel acc (Parse.listStep close refuse p) s = .ok res s' ∧
        res.toList.map erase = (acc.toList ++ items).map erase ∧ Leaves s s' (c :: rest) := by
  intro items
  induction items with
  | nil =>
    intro fuel acc s ts rest c _ _ hlen _ _ hs hc hl ht _ _
    obtain ⟨f', rfl⟩ : ∃ f', fuel = f' + 1 := ⟨fuel - 1, by simp at hlen; omega⟩
    have hts : ts = [] := Touching.nil.mp (by simpa [separated] using ht)
    subst hts
    have hs' : s.rest = c :: rest := by simpa using hs
    refine ⟨acc, s, Parse.iterate_false ?_, by simp, Leaves.refl hs' (by simp [hl, hs'])⟩
    simp [Parse.listStep, Parse.peek_eq hs', Token.isPunct, hc, bind, EStateM.bind, pure, EStateM.pure]
  | cons x items ih =>
    intro fuel acc s ts rest c hreads hstart hlen hT hP hs hc hl ht hn hafter
    obtain ⟨f', rfl⟩ : ∃ f', fuel = f' + 1 := ⟨fuel - 1, by simp at hlen; omega⟩
    obtain ⟨k, hk, hkc, hrefuse⟩ := hstart x (by simp)
    -- The tokens of `x`, and what follows them.
    obtain ⟨xts, more, rfl, hxt, hmore, hcomma⟩ : ∃ xts more, ts = xts ++ more ∧ Touching xts (words x) ∧
        Touching more (if items = [] then [] else punctWord "," :: separated "," (items.map words)) ∧
        ∀ y ∈ more.head?, y.newlineBefore = false := by
      cases items with
      | nil => exact ⟨ts, [], by simp, by simpa [separated] using ht, by simp [Touching], by simp⟩
      | cons y ys =>
        have := Touching.junction (ws₁ := words x) (v := punctWord ",") (ws₂ := separated "," ((y :: ys).map words))
          (by simpa [separated] using ht) (hend x) (by simp [punctWord])
        simpa using this
    obtain ⟨t, xts', rfl⟩ : ∃ t xts', xts = t :: xts' := by
      have hk' := hxt.kinds
      cases xts with
      | nil => rw [← hk'] at hk; simp at hk
      | cons t xts' => exact ⟨t, xts', rfl⟩
    have htk : t.kind = k := by
      have hk' := hxt.kinds; rw [← hk'] at hk; simpa using hk
    have hs' : s.rest = t :: (xts' ++ more ++ c :: rest) := by simpa using hs
    have hkc' : t.kind ≠ .punct close := htk ▸ hkc
    -- The item.
    have hends : EndsItem close (more ++ c :: rest) := by
      cases items with
      | nil => simp [Touching] at hmore; subst hmore; exact ⟨c, rest, rfl, .inr hc⟩
      | cons y ys =>
        obtain ⟨d, more', rfl, hd, _⟩ := Touching.cons_one (by simpa [punctWord] using hmore)
        exact ⟨d, _, rfl, .inl hd⟩
    have hafter₁ : afterOK ((more ++ c :: rest).map Token.seen) x = true := by
      cases items with
      | nil => simp [Touching] at hmore; subst hmore; simpa [ListAfter] using hafter
      | cons y ys =>
        have := hmore.kinds
        simp only [if_neg (List.cons_ne_nil y ys)] at this
        simp only [ListAfter] at hafter
        rw [List.map_append, hsim x (seen_sim hn.right (fun _ y hy _ => hcomma y hy) _), this]
        simpa [punctWord, separated_flatten, List.map_map, Function.comp_def, hc] using hafter.1
    obtain ⟨x', s₁, hp, he, hL⟩ := hreads x (by simp) s (t :: xts') (more ++ c :: rest) hT hP (by simp [hs'])
      hl hxt hn.left (by simp) hends hafter₁
    have hT₁ : s₁.target = T := hL.target_eq.trans hT
    have hl₁ : s₁.left = s₁.rest.length := by rw [hL.left_eq, hL.rest_eq]
    cases items with
    | nil =>
      simp [Touching] at hmore; subst hmore
      have hs₁ : s₁.rest = c :: rest := by simpa using hL.rest_eq
      obtain ⟨res, s', hit, he', hL'⟩ := ih f' (acc.push x') s₁ [] rest c (by simp) (by simp)
        (by simp at hlen ⊢; omega) hT₁ (hL.probes_eq.trans hP) (by simpa using hs₁) hc hl₁ (by simp [separated, Touching]) GtOK.nil
        (by simp [ListAfter])
      refine ⟨res, s', ?_, ?_, leaves_trans hL hL'⟩
      · rw [Parse.iterate_true (acc' := acc.push x') (s' := s₁)]
        · exact hit
        · have hcc : c.kind ≠ .punct "," := by rw [hc]; exact punct_ne hclose
          simp [Parse.listStep, Parse.diagnoseArrowDefault, get, getThe, MonadStateOf.get, EStateM.get,
            Parse.peek_eq hs', Token.isPunct, hkc', hrefuse t s htk, hp,
            Parse.peek_eq hs₁, hc, hclose, bind, EStateM.bind, pure, EStateM.pure]
      · rw [he']; simp [he]
    | cons y ys =>
      obtain ⟨d, more', rfl, hd, hmore'⟩ := Touching.cons_one (by simpa [punctWord] using hmore)
      have hs₁ : s₁.rest = d :: (more' ++ c :: rest) := by simpa using hL.rest_eq
      let s₂ : ParseState := { s₁ with rest := more' ++ c :: rest, left := s₁.left - 1, lastStop := d.span.stop }
      have hl₂ : s₂.left = s₂.rest.length := by simp [s₂, hl₁, hs₁]
      simp only [ListAfter] at hafter
      obtain ⟨res, s', hit, he', hL'⟩ := ih f' (acc.push x') s₂ more' rest c
        (fun z hz => hreads z (by simp [hz])) (fun z hz => hstart z (by simp [hz]))
        (by simp at hlen ⊢; omega) hT₁ (hL.probes_eq.trans hP) rfl hc hl₂ hmore'
        hn.right.tail hafter.2
      refine ⟨res, s', ?_, ?_, leaves_trans hL (leaves_trans (leaves_advance hs₁ hl₁) hL')⟩
      · rw [Parse.iterate_true (acc' := acc.push x') (s' := s₂)]
        · exact hit
        · simp [Parse.listStep, Parse.diagnoseArrowDefault, get, getThe, MonadStateOf.get, EStateM.get,
            Parse.peek_eq hs', Token.isPunct, hkc', hrefuse t s htk, hp,
            Parse.peek_eq hs₁, hd, discard, Functor.mapConst, Function.comp_apply, EStateM.map,
            Parse.advance_cons hs₁ (by simp), s₂, bind, EStateM.bind, pure, EStateM.pure]
      · rw [he']; simp [he]


/-! ### Lists of expressions and properties -/

theorem Expr.wordsOf_eq (es : List Expr) : Expr.wordsOf es = es.map Expr.words := by
  induction es with
  | nil => rfl
  | cons e es ih => simp [Expr.wordsOf, ih]

theorem Property.wordsOf_eq (ps : List Property) : Property.wordsOf ps = ps.map Property.words := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [Property.wordsOf, ih]

theorem Expr.eraseAll_eq (es : List Expr) : Expr.eraseAll es = es.map Expr.erase := by
  induction es with
  | nil => rfl
  | cons e es ih => simp [Expr.eraseAll, ih]

theorem Property.eraseAll_eq (ps : List Property) : Property.eraseAll ps = ps.map Property.erase := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [Property.eraseAll, ih]

theorem Expr.listAfter {close : List (TokenKind × Bool)} :
    ∀ es : List Expr, Expr.afterOKList close es = true →
      ListAfter (fun after e => e.afterOK after) (fun e => e.words.flatten) close es
  | [], _ => trivial
  | [e], h => by simpa [Expr.afterOKList, ListAfter] using h
  | e :: f :: es, h => by
    simp only [Expr.afterOKList, Bool.and_eq_true] at h
    exact ⟨by simpa [Expr.tokens] using h.1, Expr.listAfter (f :: es) h.2⟩

theorem Property.listAfter {close : List (TokenKind × Bool)} :
    ∀ ps : List Property, Property.afterOKList close ps = true →
      ListAfter (fun after q => q.afterOK after) (fun q => q.words.flatten) close ps
  | [], _ => trivial
  | [q], h => by simpa [Property.afterOKList, ListAfter] using h
  | q :: r :: ps, h => by
    simp only [Property.afterOKList, Bool.and_eq_true] at h
    exact ⟨by simpa [Property.tokens] using h.1, Property.listAfter (r :: ps) h.2⟩

/-- The items of a list, with a `,` between two of them, are no more than its
tokens and one. -/
theorem length_items {α : Type} {words : α → List Word} {items : List α} {ts : List Token}
    (h : Touching ts (separated "," (items.map words))) : items.length ≤ ts.length + 1 := by
  have hk := congrArg List.length h.kinds
  rw [List.length_map, separated_flatten] at hk
  have := length_joined "," ((items.map words).map List.flatten)
  rw [← hk] at this
  simpa using this

/-- An expression starts with a token that is not a `close` of a list, and
that `refuse` lets through. -/
theorem Expr.start {close : String} {refuse : Token → ParseM Unit} (hclose : close ∈ [")", "]", "}"])
    (hrefuse : ∀ (t : Token) s, startsExpr t.kind = true → refuse t s = .ok () s) (e : Expr) :
    ∃ k, e.words.flatten.head? = some k ∧ k ≠ .punct close ∧
      ∀ (t : Token) s, t.kind = k → refuse t s = .ok () s := by
  obtain ⟨k, hk, hs⟩ := Expr.first e
  refine ⟨k, hk, ?_, fun t s ht => hrefuse t s (ht ▸ hs)⟩
  rintro rfl
  simp at hclose
  rcases hclose with rfl | rfl | rfl <;> simp [startsExpr] at hs

theorem refuseElement_ok (t : Token) (s : ParseState) (h : startsExpr t.kind = true) :
    Parse.refuseElement t s = .ok () s := by
  have h2 : t.kind ≠ .punct "," := by intro e; rw [e] at h; simp [startsExpr] at h
  simp [Parse.refuseElement, Token.isPunct, h2, pure, EStateM.pure]

/-- A `,` or a `close` ends an assignment expression. -/
theorem endsItem_assign {close : String} (hclose : close ∈ [")", "]", "}"]) {rest : List Token}
    (h : EndsItem close rest) : EndsAssign rest := by
  obtain ⟨u, r, rfl, hu | hu⟩ := h
  · exact endsAssign_separator hu (by simp [separators])
  · simp at hclose
    exact endsAssign_separator hu (by rcases hclose with rfl | rfl | rfl <;> simp [separators])

/-- The tokens `open`, then `inner`, then `close`. -/
theorem Touching.enclosed {ts : List Token} {o c : String} {inner : List Word}
    (h : Touching ts (punctWord o :: inner ++ [punctWord c])) :
    ∃ lp its rp, ts = lp :: (its ++ [rp]) ∧ lp.kind = .punct o ∧ Touching its inner ∧ rp.kind = .punct c := by
  obtain ⟨lp, ts₁, rfl, hlp, h₁⟩ := Touching.cons_one (by simpa [punctWord] using h)
  obtain ⟨its, ts₂, rfl, hits, h₂⟩ := Touching.append_split h₁
  obtain ⟨rp, ts₃, rfl, hrp, h₃⟩ := Touching.cons_one (by simpa [punctWord] using h₂)
  simp [Touching] at h₃; subst h₃
  exact ⟨lp, its, rp, rfl, hlp, hits, hrp⟩

/-- `Touching.enclosed`, and no line break comes before the closing token. -/
theorem Touching.enclosed_nb {ts : List Token} {o c : String} {items : List (List Word)}
    (h : Touching ts (enclose o c items)) (hi : ∀ x ∈ items, WordsEnd x) :
    ∃ lp its rp, ts = lp :: (its ++ [rp]) ∧ lp.kind = .punct o ∧ Touching its (separated "," items) ∧
      rp.kind = .punct c ∧ rp.newlineBefore = false := by
  obtain ⟨lp, its, rp, rfl, hlp, hits, hrp⟩ := Touching.enclosed (by simpa [enclose] using h)
  obtain ⟨a, b, hab, -, hb, hh⟩ := Touching.junction (ws₁ := punctWord o :: separated "," items)
    (v := punctWord c) (ws₂ := []) (by simpa [enclose] using h)
    (WordsEnd.of_separated items (by simp [punctWord]) hi) (by simp [punctWord])
  obtain ⟨z, rfl⟩ : ∃ z, b = [z] := by
    have := hb.kinds
    match b, this with
    | [z], _ => exact ⟨z, rfl⟩
    | [], h => simp [punctWord] at h
    | _ :: _ :: _, h => simp [punctWord] at h
  have h₁ := congrArg List.getLast? hab
  have : some rp = some z := by
    rw [show lp :: (its ++ [rp]) = (lp :: its) ++ [rp] from rfl, List.getLast?_concat, List.getLast?_concat] at h₁
    exact h₁
  cases this
  exact ⟨lp, its, rp, rfl, hlp, hits, hrp, by simpa using hh⟩

/-! ### Elements and arguments -/

/-- `e` starts with the token that `o` starts with. -/
theorem head_of_first {e o : Expr} (he : ∀ k, o.tokens.head? = some k → e.tokens.head? = some k)
    (ih : o.tokens.head? ≠ some (.punct "...")) : e.tokens.head? ≠ some (.punct "...") := by
  obtain ⟨k, hk, -⟩ := Expr.first o
  rw [he k hk]
  rwa [hk] at ih

/-- No well-formed expression starts with `...`. `wfAt` refuses a spread at
every level, and only `parseElement` reads one. -/
theorem Expr.head_wf {T : Edition} : ∀ (e : Expr) (level : Level), e.wfAt T level = true →
    e.tokens.head? ≠ some (.punct "...")
  | .spread .., level, h => by cases level <;> simp [Expr.wfAt] at h
  | .this _, level, h => by
    cases level <;> simp [Expr.tokens, Expr.words, keywordWord]
  | .member _ o _, level, h | .index _ o _, level, h | .call _ o _, level, h
  | .optMember _ o _, level, h | .optIndex _ o _, level, h | .postfix _ _ o, level, h => by
    have ho : o.wfAt T .lhs = true := by cases level <;> simp_all [Expr.wfAt]
    exact head_of_first (fun k hk => by simp [Expr.tokens, Expr.words] at hk ⊢; simp [hk])
      (Expr.head_wf o .lhs ho)
  | .binary _ _ o _, level, h | .asConst _ o, level, h | .satisfies _ o _, level, h => by
    have : ∃ level', o.wfAt T level' = true := by
      cases level <;> simp only [Expr.wfAt, Bool.and_eq_true] at h <;>
        first | exact ⟨_, h.1.1.1.1.2⟩ | exact ⟨_, h.1.2⟩ | exact ⟨_, h.1.1.2⟩ | simp_all
    obtain ⟨level', ho⟩ := this
    exact head_of_first (fun k hk => by simp [Expr.tokens, Expr.words] at hk ⊢; simp [hk])
      (Expr.head_wf o level' ho)
  | .cond _ o _ _, level, h => by
    have : o.wfAt T (.bin 0) = true := by
      cases level <;> simp [Expr.wfAt] at h <;> first | exact h.1.1.1 | simp_all [Expr.wfAt]
    exact head_of_first (fun k hk => by simp [Expr.tokens, Expr.words] at hk ⊢; simp [hk])
      (Expr.head_wf o (.bin 0) this)
  | .assign _ _ o _, level, h => by
    have : o.wfAt T .cond = true := by
      cases level <;> simp [Expr.wfAt] at h <;> first | exact h.1.1.1 | simp_all [Expr.wfAt]
    exact head_of_first (fun k hk => by simp [Expr.tokens, Expr.words] at hk ⊢; simp [hk])
      (Expr.head_wf o .cond this)
  | .arrow _ parens ps _, _, _ => by
    rcases arrowParams_cases parens ps with ⟨p, _, _, hp⟩ | hp <;>
      simp [Expr.tokens, Expr.words, hp, identWord, enclose, punctWord]
  | .arrowBlock _ parens ps _, _, _ => by
    rcases arrowParams_cases parens ps with ⟨p, _, _, hp⟩ | hp <;>
      simp [Expr.tokens, Expr.words, hp, identWord, enclose, punctWord]
  | .unary _ op _, _, _ => by
    cases op <;> simp [Expr.tokens, Expr.words, UnaryOp.symbol, symbol, Lex.reservedWords, punctWord, keywordWord]
  | .prefix _ op _, _, _ => by cases op <;> simp [Expr.tokens, Expr.words, UpdateOp.symbol, punctWord]
  | .regexp .., _, _ | .ident .., _, _ | .number .., _, _ | .bigint .., _, _ | .string .., _, _ | .bool .., _, _
  | .null _, _, _ | .array .., _, _ | .object .., _, _ | .paren .., _, _ | .new .., _, _ => by
    simp [Expr.tokens, Expr.words, identWord, keywordWord, enclose, punctWord]

/-- An element, when `item` reads the value of a spread, and reads any other
element itself. -/
theorem parseElement_reads {T : Edition} {item : ParseM Expr} {ends : List Token → Prop} (x : Expr)
    (hx : x.elemWF T = true)
    (hv : ∀ sp v, x = .spread sp v → ReadsE T item v ends)
    (hi : (∀ sp v, x ≠ .spread sp v) → ReadsE T item x ends) :
    ReadsE T (Parse.parseElement item) x ends := by
  intro s ts rest hT hP hs hl ht hn hr hE ha
  by_cases hsp : ∃ sp v, x = .spread sp v
  · obtain ⟨sp, v, rfl⟩ := hsp
    obtain ⟨x, vts, rfl, hx, hv'⟩ := Touching.cons_one (by simpa [Expr.words, punctWord] using ht)
    have hs' : s.rest = x :: (vts ++ rest) := by simpa using hs
    let s₁ := past s x (vts ++ rest)
    have hl₁ : s₁.left = s₁.rest.length := by simp [s₁, hl, hs']
    obtain ⟨v', s₂, hp, he, hL⟩ := hv sp v rfl s₁ vts rest hT hP rfl hl₁ hv'
      hn.tail hr hE (by simpa [Expr.afterOK] using ha)
    refine ⟨.spread ⟨x.span.start, s₂.lastStop⟩ v', s₂, ?_, by simp [Expr.erase, he],
      leaves_trans (leaves_advance hs' hl) hL⟩
    simp only [Parse.parseElement]
    rw [Parse.bind_eq (Parse.peek_eq hs'), if_pos (by simp [Token.isPunct, hx]),
      Parse.bind_eq (Parse.discard_eq (Parse.advance_cons hs' (by simp [hr]))), Parse.bind_eq hp,
      Parse.bind_eq (Parse.spanFrom_eq _ _)]
    rfl
  · have hne : ∀ sp v, x ≠ .spread sp v := fun sp v h => hsp ⟨sp, v, h⟩
    have hw : x.wfAt T .assign = true := by
      cases x <;> first | exact absurd rfl (hne _ _) | simpa [Expr.elemWF] using hx
    obtain ⟨k, hk, -⟩ := Expr.first x
    have hkinds : (ts.map (·.kind)).head? = some k := by rw [ht.kinds]; exact hk
    obtain ⟨y, ts', rfl⟩ : ∃ y ts', ts = y :: ts' := by
      cases ts with
      | nil => simp at hkinds
      | cons y ts' => exact ⟨y, ts', rfl⟩
    have hy : y.kind ≠ .punct "..." := by
      have h1 := Expr.head_wf x .assign hw
      simp only [List.map_cons, List.head?_cons, Option.some.injEq] at hkinds
      rw [hk, ← hkinds] at h1
      intro e; exact h1 (by rw [e])
    obtain ⟨x', s', hp, he, hL⟩ := hi hne s (y :: ts') rest hT hP hs hl ht hn hr hE ha
    refine ⟨x', s', ?_, he, hL⟩
    simp only [Parse.parseElement]
    rw [Parse.bind_eq (Parse.peek_eq (show s.rest = y :: (ts' ++ rest) by simpa using hs)),
      if_neg (by simp [Token.isPunct, hy])]
    exact hp

/-- An element that is not a spread is an assignment expression. -/
theorem Expr.elemWF_eq {T : Edition} {x : Expr} (hne : ∀ sp v, x ≠ .spread sp v) :
    x.elemWF T = x.wfAt T .assign := by
  cases x <;> first | exact absurd rfl (hne _ _) | simp [Expr.elemWF]

/-- An element, when `parseAssign` reads each well-formed expression whose
height and block depth are no greater than the element's. -/
theorem parseElement_of {T : Edition} {g : Nat} {x : Expr} (hx : x.elemWF T = true)
    (IH : ∀ v, v.wfAt T .assign = true → v.height ≤ x.height → v.blockDepth ≤ x.blockDepth →
      ReadsE T (Parse.parseAssign blk g) v EndsAssign) :
    ReadsE T (Parse.parseElement (Parse.parseAssign blk g)) x EndsAssign := by
  apply parseElement_reads x hx
  · intro sp v h
    subst h
    exact IH v (by simpa [Expr.elemWF] using hx) (by simp [Expr.height]) (Nat.le_refl _)
  · intro hne
    exact IH x (by rw [← Expr.elemWF_eq hne]; exact hx) (Nat.le_refl _) (Nat.le_refl _)

/-! ### Fuel for a type -/

theorem TypeExpr.tokens_paren (sp : Span) (i : TypeExpr) :
    (TypeExpr.paren sp i).tokens = .punct "(" :: i.tokens ++ [.punct ")"] := by
  simp [TypeExpr.tokens, TypeExpr.words, punctWord]

theorem TypeExpr.tokens_array (sp : Span) (e : TypeExpr) :
    (TypeExpr.array sp e).tokens = e.tokens ++ [.punct "[", .punct "]"] := by
  simp [TypeExpr.tokens, TypeExpr.words, punctWord]

theorem TypeField.typeTokens_le_tokens (field : TypeField) :
    (match field with | .field _ _ _ _ type => type.tokens.length) ≤ field.tokens.length := by
  cases field with
  | field sp readonly name optional type =>
    have hname : (propertyName name).length = 1 := by
      unfold propertyName
      split <;> simp [keywordWord, identWord]
    simp [TypeField.tokens, TypeField.words, TypeExpr.tokens, punctWord, hname]
    omega

mutual

/-- A type nests no deeper than it has tokens. -/
theorem TypeExpr.height_le : ∀ t : TypeExpr, t.height ≤ t.tokens.length
  | .indexed _ receiver _ => by
    have h := TypeExpr.height_le receiver
    simp [TypeExpr.height, TypeExpr.tokens, TypeExpr.words, punctWord] at h ⊢
    omega
  | .function sp ps result => by
    have := TypeExpr.heightParams_le ps
    have := TypeExpr.height_le result
    rw [tokens_function]
    simp only [TypeExpr.height, List.length_cons, List.length_append]; omega
  | .predicate _ _ target => by
    have h := TypeExpr.height_le target
    simp [TypeExpr.height, TypeExpr.tokens, TypeExpr.words, identWord] at h ⊢
    omega
  | .ref _ _ [] => by simp [TypeExpr.height, TypeExpr.heightOf, TypeExpr.tokens, TypeExpr.words, identWord]
  | .ref sp n (a :: as) => by
    have := TypeExpr.heightOf_le (a :: as)
    rw [tokens_ref sp n _ (by simp)]
    simp only [TypeExpr.height, List.length_cons, List.length_append, List.length_nil]; omega
  | .paren sp i => by
    have := TypeExpr.height_le i
    rw [TypeExpr.tokens_paren]; simp only [TypeExpr.height, List.length_cons, List.length_append, List.length_nil]
    omega
  | .array sp e => by
    have := TypeExpr.height_le e
    rw [TypeExpr.tokens_array]; simp only [TypeExpr.height, List.length_cons, List.length_append, List.length_nil]
    omega
  | .union _ [] => by simp [TypeExpr.height, TypeExpr.heightOf]
  | .union sp [m] => by
    have := TypeExpr.height_le m
    rw [tokens_union_one]; simp only [TypeExpr.height, TypeExpr.heightOf, List.length_cons]; omega
  | .union sp (m₁ :: m₂ :: ms) => by
    have := TypeExpr.height_le m₁; have := TypeExpr.heightOf_le_bars (m₂ :: ms)
    rw [tokens_union]
    simp only [TypeExpr.height, TypeExpr.heightOf, List.length_append] at this ⊢; omega
  | .tuple sp false es => by
    have := TypeExpr.heightOf_le es
    rw [tokens_tuple]; simp only [TypeExpr.height, List.length_cons, List.length_append, List.length_nil]
    simp; omega
  | .tuple sp true es => by
    have := TypeExpr.heightOf_le es
    rw [tokens_readonly, tokens_tuple]
    simp only [TypeExpr.height, List.length_cons, List.length_append, List.length_nil]
    simp; omega
  | .object sp fields => by
    have hf := TypeExpr.heightFields_le fields
    rw [tokens_object]
    simp only [TypeExpr.height, List.length_cons, List.length_append]
    omega
  | .keyword .. | .null _ | .literal .. => by simp [TypeExpr.height]

theorem TypeExpr.heightFields_le : ∀ fields : List TypeField,
    TypeExpr.heightFields fields ≤ (TypeField.tokensOf fields).length
  | [] => by simp [TypeExpr.heightFields, TypeField.tokensOf]
  | field :: fields => by
    have hfield := TypeField.typeTokens_le_tokens field
    have ih := TypeExpr.heightFields_le fields
    cases field with
    | field sp readonly name optional type =>
      change max type.height (TypeExpr.heightFields fields) ≤
        ((TypeField.field sp readonly name optional type).tokens ++ TypeField.tokensOf fields).length
      simp only [List.length_append]
      change type.tokens.length ≤ (TypeField.field sp readonly name optional type).tokens.length at hfield
      have ht := TypeExpr.height_le type
      omega

theorem TypeExpr.heightOf_le : ∀ ts : List TypeExpr, TypeExpr.heightOf ts ≤ (joined "," (ts.map TypeExpr.tokens)).length
  | [] => by simp [TypeExpr.heightOf, joined]
  | [t] => by have := TypeExpr.height_le t; simp [TypeExpr.heightOf, joined]; omega
  | t :: u :: ts => by
    have := TypeExpr.height_le t; have := TypeExpr.heightOf_le (u :: ts)
    show max t.height (TypeExpr.heightOf (u :: ts)) ≤
      (t.tokens ++ .punct "," :: joined "," ((u :: ts).map TypeExpr.tokens)).length
    simp only [List.length_append, List.length_cons]; omega

theorem TypeExpr.heightOf_le_bars : ∀ ts : List TypeExpr,
    TypeExpr.heightOf ts ≤ (ts.map fun i => .punct "|" :: i.tokens).flatten.length
  | [] => by simp [TypeExpr.heightOf]
  | t :: ts => by
    have := TypeExpr.height_le t; have := TypeExpr.heightOf_le_bars ts
    simp only [TypeExpr.heightOf, List.map_cons, List.flatten_cons, List.length_append, List.length_cons]
    omega


theorem TypeExpr.heightParams_le : ∀ ps : List TypeParam,
    TypeExpr.heightParams ps ≤ (joined "," (ps.map TypeParam.tokens)).length
  | [] => by simp [TypeExpr.heightParams, joined]
  | [.param n t] => by
    have := TypeExpr.height_le t; simp [TypeExpr.heightParams, TypeParam.tokens, joined]; omega
  | .param n t :: p :: ps => by
    have := TypeExpr.height_le t; have := TypeExpr.heightParams_le (p :: ps)
    show max t.height (TypeExpr.heightParams (p :: ps)) ≤
      ((TypeParam.param n t).tokens ++ .punct "," :: joined "," ((p :: ps).map TypeParam.tokens)).length
    simp only [TypeParam.tokens, List.length_append, List.length_cons]; omega

end

/-- `parseType`, with the fuel that `budget` gives, reads every type. -/
theorem parseType_budget (t : TypeExpr) (ht : t.wf = true) :
    ∀ (s : ParseState) (ts rest : List Token), s.rest = ts ++ rest → s.left = s.rest.length →
      ts.map (·.kind) = t.tokens → (∀ y ∈ ts, NoBreak y) → rest ≠ [] → FollowsType rest →
      ∃ t' s', Parse.parseType (10 * (s.left + 1)) s = .ok t' s' ∧ t'.erase = t.erase ∧ Leaves s s' rest := by
  intro s ts rest hs hl hk hn hr hf
  have h1 := TypeExpr.height_le t
  have h2 : ts.length = t.tokens.length := by rw [← hk, List.length_map]
  have h3 : ts.length ≤ s.left := by rw [hl, hs, List.length_append]; omega
  exact (types_reads _).1 t ht (by omega) s ts rest hs hl hk hn hr hf

/-- `parsePrimaryType` reads a primary type with the fuel that `budget` gives. -/
theorem parsePrimaryType_budget (t : TypeExpr) (ht : t.primaryWF = true) :
    ∀ (s : ParseState) (ts rest : List Token), s.rest = ts ++ rest → s.left = s.rest.length →
      ts.map (·.kind) = t.tokens → (∀ y ∈ ts, NoBreak y) → rest ≠ [] → FollowsPrimary rest →
      ∃ t' s', Parse.parsePrimaryType (10 * (s.left + 1)) s = .ok t' s' ∧ t'.erase = t.erase ∧
        Leaves s s' rest := by
  intro s ts rest hs hl hk hn hr hf
  have h1 := TypeExpr.height_le t
  have h2 : ts.length = t.tokens.length := by rw [← hk, List.length_map]
  have h3 : ts.length ≤ s.left := by rw [hl, hs, List.length_append]; omega
  exact (types_reads _).2.2 t ht (by omega) s ts rest hs hl hk hn hr hf


/-! ### Parameters -/

theorem readName_ok' {s : ParseState} {x : Token} {r : List Token} {name : String}
    (hs : s.rest = x :: r) (hr : r ≠ []) (hx : x.kind = .ident name) (hn : name ∉ Parse.refusedNames) :
    Parse.readName s = .ok name (past s x r) := by
  obtain ⟨u, r', rfl⟩ := List.exists_cons_of_ne_nil hr
  exact readName_ok hs hx hn

/-- `readOptionalMark` reads nothing before a token other than `?`. -/
theorem readOptionalMark_none {ok : Bool} {s : ParseState} {u : Token} {r : List Token}
    (hs : s.rest = u :: r) (hu : u.kind ≠ .punct "?") : Parse.readOptionalMark ok s = .ok false s := by
  simp only [Parse.readOptionalMark]
  rw [Parse.bind_eq (Parse.peek_eq hs), if_neg (by simp [Token.isPunct, hu])]
  rfl

/-! ### Array destructuring -/

/-- A place of an array pattern and the `,` after it. A hole is no word. -/
def placeWords (x : Option String) : List Word := (x.map identWord).toList ++ [punctWord ","]

theorem patternElemWords_name (n : String) : ∀ xs : List (Option String),
    patternElemWords (xs ++ [some n]) = (xs.map placeWords).flatten ++ [identWord n]
  | [] => rfl
  | [x] => by cases x <;> simp [patternElemWords, placeWords]
  | x :: y :: ys => by
    have ih := patternElemWords_name n (y :: ys)
    simp only [List.cons_append] at ih ⊢
    simp only [patternElemWords, ih, List.map_cons, List.flatten_cons, placeWords, List.append_assoc,
      List.cons_append, List.nil_append]

theorem patternElemWords_comma : ∀ xs : List (Option String), xs ≠ [] →
    patternElemWords xs ++ [punctWord ","] = (xs.map placeWords).flatten
  | [], h => absurd rfl h
  | [x], _ => by simp [patternElemWords, placeWords]
  | x :: y :: ys, _ => by
    have ih := patternElemWords_comma (y :: ys) (by simp)
    simp only [patternElemWords, List.map_cons, List.flatten_cons, placeWords, List.append_assoc,
      List.cons_append, List.nil_append] at ih ⊢
    rw [ih]


theorem ArrayPattern.words_rest (xs : List (Option String)) (r : String) :
    (ArrayPattern.words ⟨xs, some r⟩).tail =
      (xs.map placeWords).flatten ++ [punctWord "...", identWord r, punctWord "]"] := by
  cases xs with
  | nil => simp [ArrayPattern.words, patternElemWords]
  | cons x xs =>
    have := patternElemWords_comma (x :: xs) (by simp)
    simp only [ArrayPattern.words, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] at this ⊢
    rw [← this]; simp

theorem ArrayPattern.words_name (xs : List (Option String)) (n : String) :
    (ArrayPattern.words ⟨xs ++ [some n], none⟩).tail =
      (xs.map placeWords).flatten ++ [identWord n, punctWord "]"] := by
  simp [ArrayPattern.words, patternElemWords_name]

theorem ArrayPattern.words_open (p : ArrayPattern) : p.words = punctWord "[" :: p.words.tail := rfl

theorem ArrayPattern.shape {p : ArrayPattern} (h : p.endsWell = true) :
    (∃ r, p.rest = some r) ∨ (p.rest = none ∧ ∃ xs n, p.elems = xs ++ [some n]) := by
  obtain ⟨elems, rest⟩ := p
  cases rest with
  | some r => exact .inl ⟨r, rfl⟩
  | none =>
    refine .inr ⟨rfl, ?_⟩
    cases hl : elems.getLast? with
    | none => simp [ArrayPattern.endsWell, hl] at h
    | some x =>
      cases x with
      | none => simp [ArrayPattern.endsWell, hl] at h
      | some n =>
        obtain ⟨xs, hxs⟩ := List.getLast?_eq_some_iff.mp hl
        exact ⟨xs, n, hxs⟩

theorem placeWords_length : ∀ xs : List (Option String), xs.length ≤ ((xs.map placeWords).flatten).flatten.length
  | [] => by simp
  | x :: xs => by
    have := placeWords_length xs
    have h1 : 1 ≤ (placeWords x).flatten.length := by cases x <;> simp [placeWords, punctWord, identWord]
    rw [List.map_cons, List.flatten_cons, List.flatten_append, List.length_append, List.length_cons]
    omega

theorem placeStep_dots {acc : Array (Option String)} {s : ParseState} {d : Token} {r : List Token}
    (hs : s.rest = d :: r) (hd : d.kind = .punct "...") : Parse.placeStep acc s = .ok (acc, false) s := by
  simp only [Parse.placeStep]
  rw [Parse.bind_eq (Parse.peek_eq hs)]
  rw [if_pos (show d.isPunct "..." = true by simp [Token.isPunct, hd])]
  rfl

theorem placeStep_hole {acc : Array (Option String)} {s : ParseState} {c : Token} {r : List Token}
    (hs : s.rest = c :: r) (hr : r ≠ []) (hc : c.kind = .punct ",") :
    Parse.placeStep acc s = .ok (acc.push none, true) (past s c r) := by
  simp only [Parse.placeStep]
  rw [Parse.bind_eq (Parse.peek_eq hs)]
  rw [if_neg (show ¬ (c.isPunct "..." = true) by simp [Token.isPunct, hc]), Parse.pure_bind]
  rw [if_pos (show c.isPunct "," = true by simp [Token.isPunct, hc])]
  rw [Parse.bind_eq (Parse.discard_eq (Parse.advance_cons hs hr))]
  rfl

/-- The steps of `placeStep` up to the token after a name. -/
theorem placeStep_name {acc : Array (Option String)} {s : ParseState} {x c : Token} {r : List Token} {n : String}
    (hs : s.rest = x :: c :: r) (hx : x.kind = .ident n) (hn : n ∉ Parse.refusedNames)
    (hc : c.kind ≠ .punct "=") :
    Parse.placeStep acc s = (do
      if c.isPunct "]" = true then return (acc.push (some n), false)
      unless c.isPunct "," do Parse.unexpected c "',' or ']'"
      discard Parse.advance
      return (acc.push (some n), true)) (past s x (c :: r)) := by
  simp only [Parse.placeStep]
  rw [Parse.bind_eq (Parse.peek_eq hs)]
  rw [if_neg (show ¬ (x.isPunct "..." = true) by simp [Token.isPunct, hx]), Parse.pure_bind]
  rw [if_neg (show ¬ (x.isPunct "," = true) by simp [Token.isPunct, hx]), Parse.pure_bind]
  rw [if_neg (show ¬ (x.isPunct "]" = true) by simp [Token.isPunct, hx]), Parse.pure_bind]
  rw [Parse.ite_guard (fun h => by simp [Token.isPunct, hx] at h)]
  rw [Parse.bind_eq (readName_ok hs hx hn), Parse.bind_eq (Parse.peek_eq (s := past s x (c :: r)) rfl)]
  rw [Parse.ite_guard (fun h => by simp [Token.isPunct, hc] at h)]

theorem placeStep_comma {acc : Array (Option String)} {s : ParseState} {x c : Token} {r : List Token} {n : String}
    (hs : s.rest = x :: c :: r) (hx : x.kind = .ident n) (hn : n ∉ Parse.refusedNames)
    (hc : c.kind = .punct ",") (hr : r ≠ []) :
    Parse.placeStep acc s = .ok (acc.push (some n), true) (past (past s x (c :: r)) c r) := by
  rw [placeStep_name hs hx hn (by rw [hc]; exact punct_ne (by decide))]
  rw [if_neg (show ¬ (c.isPunct "]" = true) by simp [Token.isPunct, hc]), Parse.pure_bind,
    if_pos (show c.isPunct "," = true by simp [Token.isPunct, hc])]
  simp only [Parse.pure_bind]
  rw [Parse.bind_eq (Parse.discard_eq (Parse.advance_cons (s := past s x (c :: r)) rfl hr))]
  rfl

theorem placeStep_close {acc : Array (Option String)} {s : ParseState} {x c : Token} {r : List Token} {n : String}
    (hs : s.rest = x :: c :: r) (hx : x.kind = .ident n) (hn : n ∉ Parse.refusedNames)
    (hc : c.kind = .punct "]") :
    Parse.placeStep acc s = .ok (acc.push (some n), false) (past s x (c :: r)) := by
  rw [placeStep_name hs hx hn (by rw [hc]; exact punct_ne (by decide))]
  rw [if_pos (show c.isPunct "]" = true by simp [Token.isPunct, hc])]
  rfl

/-- The loop of `parseDestructure` reads the places `xs`, each with the `,`
after it, one step for each place. -/
theorem place_loop : ∀ (xs : List (Option String)) (fuel : Nat) (acc : Array (Option String)) (s : ParseState)
    (ts tail : List Token), (∀ x ∈ xs, x.all exprName = true) → s.rest = ts ++ tail → s.left = s.rest.length →
    tail ≠ [] → Touching ts (xs.map placeWords).flatten →
    ∃ acc' s', Parse.iterate (fuel + xs.length) acc Parse.placeStep s = Parse.iterate fuel acc' Parse.placeStep s' ∧
      acc'.toList = acc.toList ++ xs ∧ Leaves s s' tail
  | [], fuel, acc, s, ts, tail, _, hs, hl, _, ht => by
    have : ts = [] := Touching.nil.mp (by simpa using ht)
    subst this
    exact ⟨acc, s, rfl, by simp, Leaves.refl (by simpa using hs) (by simp [hl, hs])⟩
  | x :: xs, fuel, acc, s, ts, tail, hx, hs, hl, htl, ht => by
    simp only [List.map_cons, List.flatten_cons] at ht
    obtain ⟨a, b, rfl, ha, hb⟩ := Touching.append_split ht
    have hbt : b ++ tail ≠ [] := by simp [htl]
    obtain ⟨s₁, hstep, hL₁⟩ : ∃ s₁, Parse.placeStep acc s = .ok (acc.push x, true) s₁ ∧ Leaves s s₁ (b ++ tail) := by
      cases x with
      | none =>
        obtain ⟨c, a', rfl, hc, ha'⟩ := Touching.cons_one (by simpa [placeWords, punctWord] using ha)
        simp [Touching] at ha'; subst ha'
        have hs' : s.rest = c :: (b ++ tail) := by simpa using hs
        exact ⟨_, placeStep_hole hs' hbt hc, leaves_advance hs' hl⟩
      | some n =>
        obtain ⟨y, a', rfl, hy, ha'⟩ := Touching.cons_one (by simpa [placeWords, identWord, punctWord] using ha)
        obtain ⟨c, a'', rfl, hc, ha''⟩ := Touching.cons_one ha'
        simp [Touching] at ha''; subst ha''
        have hs' : s.rest = y :: c :: (b ++ tail) := by simpa using hs
        have hn : n ∉ Parse.refusedNames := by simpa [exprName] using hx (some n) (by simp)
        exact ⟨_, placeStep_comma hs' hy hn hc hbt, leaves_trans (leaves_advance hs' hl)
          (leaves_advance (s := past s y (c :: (b ++ tail))) rfl (by simp [hl, hs']))⟩
    have hl₁ : s₁.left = s₁.rest.length := by rw [hL₁.left_eq, hL₁.rest_eq]
    obtain ⟨acc', s', hit, hacc, hL'⟩ := place_loop xs fuel (acc.push x) s₁ b tail
      (fun y hy => hx y (by simp [hy])) hL₁.rest_eq hl₁ htl hb
    refine ⟨acc', s', ?_, by simp [hacc], leaves_trans hL₁ hL'⟩
    rw [show fuel + (x :: xs).length = (fuel + xs.length) + 1 by simp; omega, Parse.iterate_true hstep]
    exact hit

theorem readRest_none {s : ParseState} {c : Token} {r : List Token} (hs : s.rest = c :: r)
    (hc : c.kind = .punct "]") : Parse.readRest s = .ok none s := by
  simp only [Parse.readRest]
  rw [Parse.bind_eq (Parse.peek_eq hs)]
  rw [if_pos (show (!c.isPunct "...") = true by simp [Token.isPunct, hc])]
  rfl

theorem readRest_some {s : ParseState} {d x c : Token} {r : List Token} {n : String}
    (hs : s.rest = d :: x :: c :: r) (hd : d.kind = .punct "...") (hx : x.kind = .ident n)
    (hn : n ∉ Parse.refusedNames) (hc : c.kind = .punct "]") :
    Parse.readRest s = .ok (some n) (past (past s d (x :: c :: r)) x (c :: r)) := by
  simp only [Parse.readRest]
  rw [Parse.bind_eq (Parse.peek_eq hs)]
  rw [if_neg (show ¬ ((!d.isPunct "...") = true) by simp [Token.isPunct, hd]), Parse.pure_bind]
  rw [Parse.bind_eq (Parse.discard_eq (Parse.advance_eq hs)),
    Parse.bind_eq (Parse.peek_eq (s := past s d (x :: c :: r)) rfl)]
  rw [Parse.ite_guard (fun h => by simp [Token.isPunct, hx] at h)]
  rw [Parse.bind_eq (readName_ok (s := past s d (x :: c :: r)) rfl hx hn),
    Parse.bind_eq (Parse.peek_eq (s := past (past s d (x :: c :: r)) x (c :: r)) rfl)]
  rw [Parse.ite_guard (fun h => by simp [Token.isPunct, hc] at h),
    Parse.ite_guard (fun h => by simp [Token.isPunct, hc] at h)]
  rfl

/-- From the token after the `[` through the `]`: the loop over the places,
the rest element and the `]`. -/
theorem patternBody_reads (p : ArrayPattern) (hp : p.wf = true) (fuel : Nat) (s : ParseState)
    (ts rest : List Token) (hs : s.rest = ts ++ rest) (hl : s.left = s.rest.length) (hr : rest ≠ [])
    (ht : Touching ts p.words.tail) (hf : ts.length ≤ fuel) :
    ∃ elems s₁ s₂ c s₃, Parse.iterate fuel #[] Parse.placeStep s = .ok elems s₁ ∧ elems.toList = p.elems ∧
      Parse.readRest s₁ = .ok p.rest s₂ ∧ Parse.expectPunct "]" s₂ = .ok c s₃ ∧ Leaves s s₃ rest := by
  simp only [ArrayPattern.wf, Bool.and_eq_true, List.all_eq_true] at hp
  obtain ⟨⟨helems, hrest⟩, hends⟩ := hp
  obtain ⟨elems, prest⟩ := p
  rcases ArrayPattern.shape hends with ⟨r, hr'⟩ | ⟨hr', xs, n, hxs⟩
  · simp only at hr'; subst hr'
    rw [ArrayPattern.words_rest] at ht
    obtain ⟨a, b, rfl, ha, hb⟩ := Touching.append_split ht
    obtain ⟨d, b₁, rfl, hd, hb₁⟩ := Touching.cons_one (by simpa [punctWord] using hb)
    obtain ⟨x, b₂, rfl, hx, hb₂⟩ := Touching.cons_one (by simpa [identWord] using hb₁)
    obtain ⟨c, b₃, rfl, hc, hb₃⟩ := Touching.cons_one (by simpa [punctWord] using hb₂)
    simp [Touching] at hb₃; subst hb₃
    have hlen := placeWords_length elems
    have hka := congrArg List.length ha.kinds
    simp only [List.length_map] at hka
    have hfuel : fuel = (fuel - elems.length - 1) + 1 + elems.length := by
      simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega
    obtain ⟨acc', s', hit, hacc, hL'⟩ := place_loop elems (fuel - elems.length - 1 + 1) #[] s a
      (d :: x :: c :: rest) helems (by simpa using hs) hl (by simp) ha
    have hs' : s'.rest = d :: x :: c :: rest := hL'.rest_eq
    have hn : r ∉ Parse.refusedNames := by simpa [exprName] using hrest
    have hl' : s'.left = s'.rest.length := by rw [hL'.left_eq, hL'.rest_eq]
    let s₂ := past (past s' d (x :: c :: rest)) x (c :: rest)
    refine ⟨acc', s', s₂, c, { s₂ with rest := rest, left := s₂.left - 1, lastStop := c.span.stop }, ?_,
      by simpa using hacc, readRest_some hs' hd hx hn hc, Parse.expectPunct_ok (s := s₂) rfl hr hc, ?_⟩
    · rw [hfuel, hit]; exact Parse.iterate_false (placeStep_dots hs' hd)
    · exact leaves_trans hL' (leaves_trans (leaves_advance hs' hl') (leaves_trans
        (leaves_advance (s := past s' d (x :: c :: rest)) rfl (by simp [hl', hs']))
        (leaves_advance (s := s₂) rfl (by simp [s₂, hl', hs']))))
  · simp only at hr' hxs; subst hr'; subst hxs
    rw [ArrayPattern.words_name] at ht
    obtain ⟨a, b, rfl, ha, hb⟩ := Touching.append_split ht
    obtain ⟨x, b₁, rfl, hx, hb₁⟩ := Touching.cons_one (by simpa [identWord] using hb)
    obtain ⟨c, b₂, rfl, hc, hb₂⟩ := Touching.cons_one (by simpa [punctWord] using hb₁)
    simp [Touching] at hb₂; subst hb₂
    have hlen := placeWords_length xs
    have hka := congrArg List.length ha.kinds
    simp only [List.length_map] at hka
    have hfuel : fuel = (fuel - xs.length - 1) + 1 + xs.length := by
      simp only [List.length_append, List.length_cons, List.length_nil] at hf; omega
    obtain ⟨acc', s', hit, hacc, hL'⟩ := place_loop xs (fuel - xs.length - 1 + 1) #[] s a
      (x :: c :: rest) (fun y hy => helems y (by simp [hy])) (by simpa using hs) hl (by simp) ha
    have hs' : s'.rest = x :: c :: rest := hL'.rest_eq
    have hn : n ∉ Parse.refusedNames := by simpa [exprName] using helems (some n) (by simp)
    have hl' : s'.left = s'.rest.length := by rw [hL'.left_eq, hL'.rest_eq]
    let s₂ := past s' x (c :: rest)
    refine ⟨acc'.push (some n), s₂, s₂, c, { s₂ with rest := rest, left := s₂.left - 1, lastStop := c.span.stop },
      ?_, by simp [hacc], readRest_none (s := s₂) rfl hc, Parse.expectPunct_ok (s := s₂) rfl hr hc, ?_⟩
    · rw [hfuel, hit]; exact Parse.iterate_false (placeStep_close hs' hx hn hc)
    · exact leaves_trans hL' (leaves_trans (leaves_advance hs' hl')
        (leaves_advance (s := s₂) rfl (by simp [s₂, hl', hs'])))

/-- An array pattern from its `[` through its `]`, which `rest` follows. -/
theorem readPattern_reads (p : ArrayPattern) (hp : p.wf = true) (s : ParseState) (lb : Token)
    (ts rest : List Token) (hs : s.rest = lb :: (ts ++ rest)) (hl : s.left = s.rest.length) (hr : rest ≠ [])
    (ht : Touching ts p.words.tail) :
    ∃ s', Parse.readPattern s = .ok p s' ∧ Leaves s s' rest := by
  let s₁ := past s lb (ts ++ rest)
  have hl₁ : s₁.left = s₁.rest.length := by simp [s₁, hl, hs]
  obtain ⟨elems, s₂, s₃, c, s₄, hit, hel, hrr, hrb, hL₄⟩ := patternBody_reads p hp (10 * (s₁.left + 1)) s₁ ts
    rest rfl hl₁ hr ht (by rw [hl₁]; simp [s₁]; omega)
  refine ⟨s₄, ?_, leaves_trans (leaves_advance hs hl) hL₄⟩
  simp only [Parse.readPattern]
  rw [Parse.bind_eq (Parse.discard_eq (Parse.advance_cons hs (by simp [hr]))), Parse.bind_eq (Parse.budget_eq _),
    Parse.bind_eq hit, Parse.bind_eq hrr, Parse.bind_eq hrb]
  simp [hel, pure, EStateM.pure]

/-- `readOptionalMark` reads a `?` where an optional parameter may stand. -/
theorem readOptionalMark_some {s : ParseState} {q : Token} {r : List Token}
    (hs : s.rest = q :: r) (hr : r ≠ []) (hq : q.kind = .punct "?") :
    Parse.readOptionalMark true s = .ok true (past s q r) := by
  simp only [Parse.readOptionalMark]
  rw [Parse.bind_eq (Parse.peek_eq hs), if_pos (by simp [Token.isPunct, hq])]
  rw [Parse.ite_guard (fun h => by simp at h)]
  rw [Parse.bind_eq (Parse.discard_eq (Parse.advance_cons hs hr))]
  rfl

theorem WordsEnd.of_all {ws : List Word} (hne : ws ≠ []) (h : ∀ w ∈ ws, w ≠ []) : WordsEnd ws :=
  ⟨hne, fun he => h [] (List.mem_of_getLast? he) rfl⟩

theorem Param.words_ne (p : Param) : ∀ w ∈ p.words, w ≠ [] := by
  intro w hw
  obtain ⟨_, n, o, ty, _⟩ := p
  simp only [Param.words, List.mem_cons, List.mem_append] at hw
  rcases hw with rfl | hw | hw
  · simp [identWord]
  · cases o <;> simp_all [optionalMark, punctWord]
  · cases ty with
    | none => simp [typeAnnotation] at hw
    | some t =>
      rcases List.mem_cons.mp hw with rfl | hw
      · simp [punctWord]
      · exact fun h => TypeExpr.no_lineBreak t (h ▸ hw)

theorem patternElemWords_ne : ∀ (xs : List (Option String)), ∀ w ∈ patternElemWords xs, w ≠ []
  | [] => by simp [patternElemWords]
  | [x] => by cases x <;> simp [patternElemWords, identWord]
  | x :: y :: ys => by
    intro w hw
    simp only [patternElemWords, List.mem_append, List.mem_cons] at hw
    rcases hw with hw | rfl | hw
    · cases x <;> simp_all [identWord]
    · simp [punctWord]
    · exact patternElemWords_ne (y :: ys) w hw

theorem Param.bindingWords_ne (p : Param) : ∀ w ∈ p.bindingWords, w ≠ [] := by
  intro w hw h
  subst h
  obtain ⟨_, n, o, ty, pat⟩ := p
  cases pat with
  | none => exact Param.words_ne _ [] (by simpa [Param.bindingWords] using hw) rfl
  | some pat =>
    obtain ⟨elems, rest⟩ := pat
    have := patternElemWords_ne elems []
    cases ty with
    | none =>
      cases rest <;> simp_all [Param.bindingWords, ArrayPattern.words, punctWord, identWord, typeAnnotation] <;>
        split at hw <;> simp_all
    | some t =>
      have := TypeExpr.no_lineBreak t
      cases rest <;> simp_all [Param.bindingWords, ArrayPattern.words, punctWord, identWord, typeAnnotation] <;>
        split at hw <;> simp_all

theorem Param.bindingWords_ne_nil (p : Param) : p.bindingWords ≠ [] := by
  obtain ⟨_, _, _, _, pat⟩ := p
  cases pat <;> simp [Param.bindingWords, Param.words, ArrayPattern.words]

theorem parseParam_reads {T : Edition} {ok : Bool} (p : Param) (hp : p.wf = true)
    (hopt : p.optional = true → ok = true) :
    ReadsW T Param.erase Param.words (fun _ _ => true) (Parse.parseParam ok) p (EndsItem ")") := by
  intro s ts rest _ _ hs hl ht hn hr hE _
  obtain ⟨sp, name, optional, type, pattern⟩ := p
  simp only [Param.wf, Bool.and_eq_true] at hp
  obtain ⟨⟨hpattern, hname⟩, hty⟩ := hp
  have hpattern : pattern = none := Option.isNone_iff_eq_none.mp hpattern
  subst pattern
  have hname' : name ∉ Parse.refusedNames := by simpa [exprName] using hname
  obtain ⟨u, r, rfl, hu⟩ := hE
  have hu1 : u.kind ≠ .punct "?" := by rcases hu with h | h <;> rw [h] <;> exact punct_ne (by decide)
  have hu2 : u.kind ≠ .punct "=" := by rcases hu with h | h <;> rw [h] <;> exact punct_ne (by decide)
  have hu3 : u.kind ≠ .punct ":" := by rcases hu with h | h <;> rw [h] <;> exact punct_ne (by decide)
  simp only [Param.words] at ht
  obtain ⟨nm, ts', rfl, hnm, h'⟩ := Touching.cons_one (by simpa [identWord] using ht)
  have hn0 := Touching.tail_noBreak ht (Param.words_ne ⟨sp, name, optional, type, none⟩)
  have hn1 : nm.kind ≠ .punct "..." ∧ nm.kind ≠ .punct "[" ∧ nm.kind ≠ .punct "{" ∧ nm.kind ≠ .keyword "this" := by
    rw [hnm]; simp
  have hs' : s.rest = nm :: (ts' ++ u :: r) := by simpa using hs
  have hl₀ : (past s nm (ts' ++ u :: r)).left = (past s nm (ts' ++ u :: r)).rest.length := by simp [hl, hs']
  -- The `?` of an optional parameter, and then the tokens of its type.
  obtain ⟨tts, s₁, hmark, hs₁, hl₁, hL₁, htt, hsub⟩ : ∃ tts s₁,
      Parse.readOptionalMark ok (past s nm (ts' ++ u :: r)) = .ok optional s₁ ∧
      s₁.rest = tts ++ u :: r ∧ s₁.left = s₁.rest.length ∧ Leaves s s₁ (tts ++ u :: r) ∧
      Touching tts (typeAnnotation type) ∧ ∀ y ∈ tts, y ∈ ts' := by
    cases optional with
    | false =>
      have hfirst : ∀ y, (ts' ++ u :: r).head? = some y → y.kind ≠ .punct "?" := by
        intro y hy
        cases type with
        | none =>
          simp [Touching, optionalMark, typeAnnotation] at h'; subst h'
          simp at hy; subst hy; exact hu1
        | some t =>
          obtain ⟨colon, ts₂, rfl, hcolon, -⟩ :=
            Touching.cons_one (by simpa [punctWord, typeAnnotation, optionalMark] using h')
          simp at hy; subst hy; rw [hcolon]; exact punct_ne (by decide)
      obtain ⟨y, r', hyr⟩ : ∃ y r', ts' ++ u :: r = y :: r' := List.exists_cons_of_ne_nil (by simp)
      refine ⟨ts', _, readOptionalMark_none (u := y) (r := r') (s := past s nm (ts' ++ u :: r)) (by simp [hyr])
        (hfirst y (by simp [hyr])), rfl, hl₀, leaves_advance hs' hl, by simpa [optionalMark] using h',
        fun _ h => h⟩
    | true =>
      obtain ⟨q, tts, rfl, hq, htt⟩ := Touching.cons_one (by simpa [optionalMark, punctWord] using h')
      refine ⟨tts, _, ?_, rfl, by simp [hl, hs'], leaves_trans (leaves_advance hs' hl)
        (leaves_advance (s := past s nm (q :: (tts ++ u :: r))) rfl hl₀), htt, fun _ h => by simp [h]⟩
      rw [hopt rfl]
      exact readOptionalMark_some rfl (by simp) hq
  have hnr : ts' ++ u :: r ≠ [] := by simp
  cases type with
  | none =>
    simp [Touching, typeAnnotation] at htt; subst htt
    simp only [List.nil_append] at hs₁ hL₁
    refine ⟨⟨⟨nm.span.start, s₁.lastStop⟩, name, optional, none, none⟩, s₁, ?_, rfl, hL₁⟩
    simp only [Parse.parseParam]
    rw [Parse.bind_eq (Parse.peek_eq hs')]
    rw [Parse.ite_guard (fun h => by simp [Token.isPunct, hn1] at h),
      Parse.ite_guard (fun h => by simp [Token.isPunct, hn1] at h),
      Parse.ite_guard (fun h => by simp [Token.isKeyword, hn1] at h)]
    rw [Parse.bind_eq (readName_ok' hs' hnr hnm hname'), Parse.bind_eq hmark, Parse.bind_eq (Parse.peek_eq hs₁)]
    rw [if_neg (by simp [Token.isPunct, hu3]), Parse.pure_bind, Parse.bind_eq (Parse.peek_eq hs₁)]
    rw [Parse.ite_guard (fun h => by simp [Token.isPunct, hu2] at h)]
    rw [Parse.bind_eq (Parse.spanFrom_eq _ _)]
    rfl
  | some t =>
    obtain ⟨colon, ts₂, rfl, hcolon, h₂⟩ := Touching.cons_one (by simpa [punctWord, typeAnnotation] using htt)
    let s₂ := past s₁ colon (ts₂ ++ u :: r)
    have hl₂ : s₂.left = s₂.rest.length := by simp [s₂, hl₁, hs₁]
    obtain ⟨t', s₃, hpt, het, hL₃⟩ := parseType_budget t (by simpa using hty) s₂ ts₂ (u :: r) rfl hl₂ h₂.kinds
      (fun y hy _ => hn0 y (by simpa using hsub y (by simp [hy]))) (by simp) (followsType_item hu)
    have hs₃ : s₃.rest = u :: r := hL₃.rest_eq
    refine ⟨⟨⟨nm.span.start, s₃.lastStop⟩, name, optional, some t', none⟩, s₃, ?_, by simp [Param.erase, het],
      leaves_trans hL₁ (leaves_trans (leaves_advance (s := s₁) (by simpa using hs₁) hl₁) hL₃)⟩
    simp only [Parse.parseParam]
    rw [Parse.bind_eq (Parse.peek_eq hs')]
    rw [Parse.ite_guard (fun h => by simp [Token.isPunct, hn1] at h),
      Parse.ite_guard (fun h => by simp [Token.isPunct, hn1] at h),
      Parse.ite_guard (fun h => by simp [Token.isKeyword, hn1] at h)]
    rw [Parse.bind_eq (readName_ok' hs' hnr hnm hname'), Parse.bind_eq hmark,
      Parse.bind_eq (Parse.peek_eq (by simpa using hs₁))]
    rw [if_pos (by simp [Token.isPunct, hcolon])]
    rw [Parse.bind_eq (Parse.discard_eq (Parse.advance_cons (s := s₁) (by simpa using hs₁) (by simp))),
      Parse.bind_eq (Parse.budget_eq _), Parse.bind_eq hpt, Parse.pure_bind, Parse.bind_eq (Parse.peek_eq hs₃)]
    rw [Parse.ite_guard (fun h => by simp [Token.isPunct, hu2] at h)]
    rw [Parse.bind_eq (Parse.spanFrom_eq _ _)]
    rfl


theorem listAfter_true {α : Type} {tokens : α → List TokenKind} {close : List (TokenKind × Bool)} :
    ∀ xs : List α, ListAfter (fun _ _ => true) tokens close xs
  | [] => trivial
  | [_] => rfl
  | _ :: y :: xs => ⟨rfl, listAfter_true (y :: xs)⟩

theorem Property.wordsEnd : ∀ q : Property, WordsEnd q.words
  | .shorthand _ _ => WordsEnd.single (by simp [identWord])
  | .keyValue _ _ v => by simp only [Property.words]; exact WordsEnd.append (WordsEnd.cons (Expr.wordsEnd v))
  | .spread _ v => by simp only [Property.words]; exact WordsEnd.cons (Expr.wordsEnd v)

/-- `( params )`, which `listStep` and `parseParam` read. -/
theorem params_reads {T : Edition} {ok : Bool} (params : List Param) (hps : ∀ p ∈ params, p.wf = true)
    (hopt : ∀ p ∈ params, p.optional = true → ok = true)
    (s : ParseState) (its rest : List Token) (rp : Token) (hT : s.target = T)
    (hP : s.blockArrowProbes = []) (hs : s.rest = its ++ rp :: rest)
    (hrp : rp.kind = .punct ")") (hl : s.left = s.rest.length)
    (ht : Touching its (separated "," (params.map Param.words))) (hn : GtOK its) :
    ∃ res s', Parse.iterate (10 * (s.left + 1)) #[] (Parse.listStep ")" (fun _ => pure ()) (Parse.parseParam ok)) s =
      .ok res s' ∧ res.toList.map Param.erase = params.map Param.erase ∧ Leaves s s' (rp :: rest) := by
  obtain ⟨res, s', hit, he, hL⟩ := iterate_list (close := ")") (refuse := fun _ => pure ()) (by decide)
    (fun p => WordsEnd.of_all (by first | exact Param.bindingWords_ne_nil p | simp [Param.words])
      (by first | exact Param.words_ne p | exact Param.bindingWords_ne p)) (fun _ _ _ _ => rfl)
    params (10 * (s.left + 1)) #[] s its rest rp (fun p hp => parseParam_reads p (hps p hp) (hopt p hp))
    (fun p _ => ⟨.ident p.name, by simp [Param.words, identWord], by simp, fun _ _ _ => rfl⟩)
    (by have := length_items ht; have : s.left = its.length + rest.length + 1 := by simp [hl, hs]; omega
        omega) hT hP hs hrp hl ht hn (listAfter_true params)
  exact ⟨res, s', hit, by simpa using he, hL⟩


/-- A token of an array pattern between its brackets. -/
def PatternKind (k : TokenKind) : Prop := k = .punct "," ∨ k = .punct "..." ∨ ∃ n, k = .ident n

theorem patternElemWords_kinds : ∀ (xs : List (Option String)), ∀ k ∈ (patternElemWords xs).flatten, PatternKind k
  | [] => by simp [patternElemWords]
  | [x] => by cases x <;> simp [patternElemWords, identWord, PatternKind]
  | x :: y :: ys => by
    intro k hk
    have ih := patternElemWords_kinds (y :: ys)
    have e : (patternElemWords (x :: y :: ys)).flatten =
        (x.map identWord).toList.flatten ++ .punct "," :: (patternElemWords (y :: ys)).flatten := by
      simp [patternElemWords, punctWord]
    rw [e] at hk
    simp only [List.mem_append, List.mem_cons] at hk
    rcases hk with h | rfl | h
    · cases x <;> simp [identWord] at h; subst h; exact .inr (.inr ⟨_, rfl⟩)
    · exact .inl rfl
    · exact ih k h

theorem ArrayPattern.words_inner (p : ArrayPattern) : ∃ inner, p.words.flatten = .punct "[" :: (inner ++ [.punct "]"]) ∧
    ∀ k ∈ inner, PatternKind k := by
  obtain ⟨elems, rest⟩ := p
  have hek := patternElemWords_kinds elems
  cases rest with
  | none => exact ⟨(patternElemWords elems).flatten, by simp [ArrayPattern.words, punctWord], hek⟩
  | some r =>
    refine ⟨(patternElemWords elems).flatten ++ ((if elems.isEmpty then [] else [.punct ","]) ++
      [.punct "...", .ident r]), ?_, ?_⟩
    · by_cases he : elems.isEmpty <;> simp [ArrayPattern.words, punctWord, identWord, he]
    · intro k hk
      simp only [List.mem_append] at hk
      rcases hk with h | h | h
      · exact hek k h
      · split at h <;> simp at h; subst h; exact .inl rfl
      · simp at h; rcases h with rfl | rfl
        · exact .inr (.inl rfl)
        · exact .inr (.inr ⟨_, rfl⟩)

theorem PatternKind.not {k : TokenKind} (h : PatternKind k) :
    k ∉ [.punct "(", .punct "[", .punct "{", .punct ")", .punct "]", .punct "}", .punct ";", .eof] := by
  rcases h with rfl | rfl | ⟨n, rfl⟩ <;> simp

/-- A parameter of an arrow function: a name, which `parseParam` reads, or a
flat array binding with its type. -/
theorem parseCallbackParam_reads {T : Edition} (p : Param) (hp : p.arrowWf = true) :
    ReadsW T Param.erase Param.bindingWords (fun _ _ => true) Parse.parseCallbackParam p (EndsItem ")") := by
  intro s ts rest hT hP hs hl ht hn hr hE ha
  have hn0 := Touching.tail_noBreak ht (Param.bindingWords_ne _)
  obtain ⟨sp, name, optional, type, pattern⟩ := p
  cases pattern with
  | none =>
    simp only [Param.arrowWf, Bool.and_eq_true, Bool.not_eq_true'] at hp
    obtain ⟨hopt, hwf⟩ := hp
    have ht₀ : Touching ts (Param.words ⟨sp, name, optional, type, none⟩) := by
      simpa [Param.bindingWords] using ht
    obtain ⟨x', s', hpp, he, hL⟩ := parseParam_reads (ok := false) ⟨sp, name, optional, type, none⟩ hwf
      (by simp [hopt]) s ts rest hT hP hs hl ht₀ hn hr hE ha
    refine ⟨x', s', ?_, he, hL⟩
    obtain ⟨nm, ts', rfl, hnm, -⟩ := Touching.cons_one (by simpa [Param.words, identWord] using ht₀)
    have hs' : s.rest = nm :: (ts' ++ rest) := by simpa using hs
    simp only [Parse.parseCallbackParam]
    rw [Parse.bind_eq (Parse.peek_eq hs')]
    rw [Parse.ite_guard (fun h => by simp [Token.isPunct, hnm] at h)]
    rw [if_pos (by simp [Token.isPunct, hnm]), Parse.bind_eq hpp]
    rfl
  | some pat =>
    simp only [Param.arrowWf, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hp
    obtain ⟨hopt, ⟨⟨hpw, hrest⟩, rfl⟩, hty⟩ := hp
    subst hopt
    have hrest : pat.rest = none := Option.isNone_iff_eq_none.mp hrest
    simp only [Param.bindingWords] at ht
    obtain ⟨pts, tts, rfl, hpt, htt⟩ := Touching.append_split ht
    rw [ArrayPattern.words_open] at hpt
    obtain ⟨lb, pts', rfl, hlb, hpt'⟩ := Touching.cons_one hpt
    obtain ⟨u, r, rfl, hu⟩ := hE
    have hu2 : u.kind ≠ .punct "=" := by rcases hu with h | h <;> rw [h] <;> exact punct_ne (by decide)
    have hu3 : u.kind ≠ .punct ":" := by rcases hu with h | h <;> rw [h] <;> exact punct_ne (by decide)
    have hlb' : lb.kind = .punct "[" := by simpa [punctWord] using hlb
    have hs' : s.rest = lb :: (pts' ++ (tts ++ u :: r)) := by simpa using hs
    obtain ⟨s₁, hrp, hL₁⟩ := readPattern_reads pat hpw s lb pts' (tts ++ u :: r) hs' hl (by simp) hpt'
    have hrc : Parse.readCallbackPattern s = .ok pat s₁ := by
      simp only [Parse.readCallbackPattern]; rw [hrp]
    have hs₁ : s₁.rest = tts ++ u :: r := hL₁.rest_eq
    have hl₁ : s₁.left = s₁.rest.length := by rw [hL₁.left_eq, hL₁.rest_eq]
    have head : ∀ k : ParseM Param, (Parse.parseCallbackParam) s = (do
        let pattern ← Parse.readCallbackPattern
        if pattern.rest.isSome = true then
          Parse.failAt lb "rest elements in callback array patterns are not supported; use names and holes"
        let mut type := none
        if (← Parse.peek).isPunct ":" = true then
          discard Parse.advance
          type := some (← Parse.parseType (← Parse.budget))
        let next ← Parse.peek
        if next.isPunct "=" = true then
          Parse.failAt next "default values in callback array patterns are not supported"
        return ({ span := ← Parse.spanFrom lb.span.start, name := "", type, pattern := some pattern } : Param)) s := by
      intro _
      simp only [Parse.parseCallbackParam]
      rw [Parse.bind_eq (Parse.peek_eq hs')]
      rw [Parse.ite_guard (fun h => by simp [Token.isPunct, hlb'] at h)]
      rw [if_neg (by simp [Token.isPunct, hlb'])]
      rfl
    rw [head (pure ⟨sp, "", false, type, some pat⟩)]
    rw [Parse.bind_eq hrc, hrest]
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Parse.pure_bind]
    cases type with
    | none =>
      simp [Touching, typeAnnotation] at htt; subst htt
      simp only [List.nil_append] at hs₁ hL₁
      refine ⟨⟨⟨lb.span.start, s₁.lastStop⟩, "", false, none, some pat⟩, s₁, ?_, rfl, hL₁⟩
      rw [Parse.bind_eq (Parse.peek_eq hs₁)]
      rw [if_neg (by simp [Token.isPunct, hu3]), Parse.pure_bind, Parse.bind_eq (Parse.peek_eq hs₁)]
      rw [Parse.ite_guard (fun h => by simp [Token.isPunct, hu2] at h)]
      rw [Parse.bind_eq (Parse.spanFrom_eq _ _)]
      rfl
    | some t =>
      obtain ⟨colon, ts₂, rfl, hcolon, h₂⟩ := Touching.cons_one (by simpa [punctWord, typeAnnotation] using htt)
      let s₂ := past s₁ colon (ts₂ ++ u :: r)
      have hl₂ : s₂.left = s₂.rest.length := by simp [s₂, hl₁, hs₁]
      obtain ⟨t', s₃, hpt, het, hL₃⟩ := parseType_budget t (by simpa using hty) s₂ ts₂ (u :: r) rfl hl₂ h₂.kinds
        (fun y hy _ => hn0 y (by simp [hy])) (by simp) (followsType_item hu)
      have hs₃ : s₃.rest = u :: r := hL₃.rest_eq
      refine ⟨⟨⟨lb.span.start, s₃.lastStop⟩, "", false, some t', some pat⟩, s₃, ?_, by simp [Param.erase, het],
        leaves_trans hL₁ (leaves_trans (leaves_advance (s := s₁) (by simpa using hs₁) hl₁) hL₃)⟩
      rw [Parse.bind_eq (Parse.peek_eq (by simpa using hs₁))]
      rw [if_pos (by simp [Token.isPunct, hcolon])]
      rw [Parse.bind_eq (Parse.discard_eq (Parse.advance_cons (s := s₁) (by simpa using hs₁) (by simp))),
        Parse.bind_eq (Parse.budget_eq _), Parse.bind_eq hpt, Parse.pure_bind, Parse.bind_eq (Parse.peek_eq hs₃)]
      rw [Parse.ite_guard (fun h => by simp [Token.isPunct, hu2] at h)]
      rw [Parse.bind_eq (Parse.spanFrom_eq _ _)]
      rfl

/-- `( params )` of an arrow function, which `listStep` and
`parseCallbackParam` read. -/
theorem callbackParams_reads {T : Edition} (params : List Param) (hps : ∀ p ∈ params, p.arrowWf = true)
    (s : ParseState) (its rest : List Token) (rp : Token) (hT : s.target = T)
    (hP : s.blockArrowProbes = []) (hs : s.rest = its ++ rp :: rest)
    (hrp : rp.kind = .punct ")") (hl : s.left = s.rest.length)
    (ht : Touching its (separated "," (params.map Param.bindingWords))) (hn : GtOK its) :
    ∃ res s', Parse.iterate (10 * (s.left + 1)) #[]
        (Parse.listStep ")" (fun _ => pure ()) Parse.parseCallbackParam) s =
      .ok res s' ∧ res.toList.map Param.erase = params.map Param.erase ∧ Leaves s s' (rp :: rest) := by
  obtain ⟨res, s', hit, he, hL⟩ := iterate_list (close := ")") (refuse := fun _ => pure ()) (by decide)
    (fun p => WordsEnd.of_all (by first | exact Param.bindingWords_ne_nil p | simp [Param.words])
      (by first | exact Param.words_ne p | exact Param.bindingWords_ne p)) (fun _ _ _ _ => rfl)
    params (10 * (s.left + 1)) #[] s its rest rp (fun p hp => parseCallbackParam_reads p (hps p hp))
    (fun p _ => by
      obtain ⟨_, n, _, ty, pat⟩ := p
      cases pat with
      | none => exact ⟨.ident n, by simp [Param.bindingWords, Param.words, identWord], by simp, fun _ _ _ => rfl⟩
      | some pat =>
        refine ⟨.punct "[", ?_, by simp, fun _ _ _ => rfl⟩
        obtain ⟨inner, hin, -⟩ := pat.words_inner
        simp [Param.bindingWords, hin])
    (by have := length_items ht; have : s.left = its.length + rest.length + 1 := by simp [hl, hs]; omega
        omega) hT hP hs hrp hl ht hn (listAfter_true params)
  exact ⟨res, s', hit, by simpa using he, hL⟩

/-- `( args )`, when `parseElement` reads each argument. -/
theorem parseArguments_reads {T : Edition} (g : Nat) (args : List Expr)
    (hargs : ∀ x ∈ args, ReadsE T (Parse.parseElement (Parse.parseAssign blk g)) x EndsAssign) :
    ∀ (s : ParseState) (ts rest : List Token), s.target = T → s.blockArrowProbes = [] → s.rest = ts ++ rest →
      s.left = s.rest.length → Touching ts (enclose "(" ")" (Expr.wordsOf args)) →
      GtOK ts → rest ≠ [] →
      Expr.afterOKList ((.punct ")", false) :: rest.map Token.seen) args = true →
      ∃ args' s', Parse.parseArguments blk (g + 1) s = .ok args' s' ∧
        Expr.eraseAll args' = Expr.eraseAll args ∧ Leaves s s' rest := by
  intro s ts rest hT hP hs hl ht hn hr ha
  rw [Expr.wordsOf_eq] at ht
  obtain ⟨lp, its, rp, rfl, hlp, hits, hrp, hrpn⟩ := Touching.enclosed_nb ht (Expr.wordsEnd_map args)
  have hs₁ : s.rest = lp :: (its ++ rp :: rest) := by simpa using hs
  let s₁ : ParseState := { s with rest := its ++ rp :: rest, left := s.left - 1, lastStop := lp.span.stop }
  have hl₁ : s₁.left = s₁.rest.length := by simp [s₁, hl, hs₁]
  obtain ⟨res, s₂, hit, he, hL⟩ := iterate_list (close := ")") (refuse := fun _ => pure ()) (by decide)
    Expr.wordsEnd (fun x _ _ h => Expr.afterOK_sim x h) args (10 * (s₁.left + 1)) #[] s₁ its rest rp
    (fun x hx => (hargs x hx).weaken fun r h => endsItem_assign (by simp) h)
    (fun x _ => Expr.start (by simp) (fun _ _ _ => rfl) x)
    (by have := length_items hits; have : s₁.left = its.length + rest.length + 1 := by simp [s₁, hl, hs₁]; omega
        omega) hT hP rfl hrp hl₁ hits
    (GtOK.sub (a := [lp]) (c := [rp]) (by simpa using hn))
    (Expr.listAfter args (by rw [seen_closer (fun _ => hrpn) hrp]; exact ha))
  have hs₂ : s₂.rest = rp :: rest := hL.rest_eq
  refine ⟨res.toList, { s₂ with rest := rest, left := s₂.left - 1, lastStop := rp.span.stop }, ?_, ?_,
    leaves_trans (leaves_advance hs₁ hl) (leaves_trans hL (leaves_advance hs₂ (by rw [hL.left_eq, hs₂])))⟩
  · simp only [Parse.parseArguments, bind, EStateM.bind, Parse.expectPunct_ok hs₁ (by simp) hlp]
    simp only [Parse.budget_eq]
    rw [show ({ s with rest := its ++ rp :: rest, left := s.left - 1, lastStop := lp.span.stop } : ParseState) = s₁
      from rfl, hit]
    simp [Parse.expectPunct_ok hs₂ hr hrp, pure, EStateM.pure]
  · simpa [Expr.eraseAll_eq] using he


/-- `[ elems ]`, when `parseElement` reads each element. -/
theorem parseArrayLiteral_reads {T : Edition} (g : Nat) (sp : Span) (elems : List Expr)
    (helems : ∀ x ∈ elems, ReadsE T (Parse.parseElement (Parse.parseAssign blk g)) x EndsAssign) :
    ReadsE T (Parse.parseArrayLiteral blk (g + 1)) (.array sp elems) (fun _ => True) := by
  intro s ts rest hT hP hs hl ht hn hr _ ha
  obtain ⟨lp, its, rp, rfl, hlp, hits, hrp, hrpn⟩ :=
    Touching.enclosed_nb (by simpa [Expr.words, Expr.wordsOf_eq] using ht) (Expr.wordsEnd_map elems)
  have hs₁ : s.rest = lp :: (its ++ rp :: rest) := by simpa using hs
  let s₁ : ParseState := { s with rest := its ++ rp :: rest, left := s.left - 1, lastStop := lp.span.stop }
  have hl₁ : s₁.left = s₁.rest.length := by simp [s₁, hl, hs₁]
  obtain ⟨res, s₂, hit, he, hL⟩ := iterate_list (close := "]") (refuse := Parse.refuseElement) (by decide)
    Expr.wordsEnd (fun x _ _ h => Expr.afterOK_sim x h) elems (10 * (s₁.left + 1)) #[] s₁ its rest rp
    (fun x hx => (helems x hx).weaken fun r h => endsItem_assign (by simp) h)
    (fun x _ => Expr.start (by simp) refuseElement_ok x)
    (by have := length_items hits; have : s₁.left = its.length + rest.length + 1 := by simp [s₁, hl, hs₁]; omega
        omega) hT hP rfl hrp hl₁ hits
    (GtOK.sub (a := [lp]) (c := [rp]) (by simpa using hn))
    (Expr.listAfter elems (by rw [seen_closer (fun _ => hrpn) hrp]; simpa [Expr.afterOK] using ha))
  have hs₂ : s₂.rest = rp :: rest := hL.rest_eq
  let s₃ : ParseState := { s₂ with rest := rest, left := s₂.left - 1, lastStop := rp.span.stop }
  refine ⟨.array ⟨lp.span.start, s₃.lastStop⟩ res.toList, s₃, ?_, ?_,
    leaves_trans (leaves_advance hs₁ hl) (leaves_trans hL (leaves_advance hs₂ (by rw [hL.left_eq, hs₂])))⟩
  · simp only [Parse.parseArrayLiteral]
    rw [Parse.bind_eq (Parse.expectPunct_ok hs₁ (by simp) hlp), Parse.bind_eq (Parse.budget_eq _)]
    rw [Parse.bind_eq (s' := s₂) (a := res) hit, Parse.bind_eq (Parse.expectPunct_ok hs₂ hr hrp),
      Parse.bind_eq (Parse.spanFrom_eq _ _)]
    rfl
  · simpa [Expr.erase, Expr.eraseAll_eq] using he

/-- The name and the type arguments of a `new` are the words of a type
reference. -/
theorem typeArgWords_ref (sp : Span) (c : String) (ts : List TypeExpr) :
    identWord c :: typeArgWords ts = (TypeExpr.ref sp c ts).words := by
  cases ts <;> rfl

/-- `new C<A>(args)`, when `parseAssign` reads each argument. `C<A>` is read
as a type reference. -/
theorem parseNew_reads {T : Edition} (g : Nat) (sp : Span) (c : String) (targs : List TypeExpr)
    (args : List Expr) (hc : typeName c = true) (hts : TypeExpr.allWF targs = true)
    (hargs : ∀ x ∈ args, ReadsE T (Parse.parseElement (Parse.parseAssign blk g)) x EndsAssign) :
    ReadsE T (Parse.parseNew blk (g + 1 + 1)) (.new sp c targs args) (fun _ => True) := by
  intro s ts rest hT hP hs hl ht hn hr _ ha
  have hw : (Expr.new sp c targs args).words =
      [.keyword "new"] :: ((TypeExpr.ref sp c targs).words ++ enclose "(" ")" (Expr.wordsOf args)) := by
    rw [← typeArgWords_ref sp c targs]; rfl
  rw [hw] at ht
  obtain ⟨nw, ts₁, rfl, hnw, h₁, hh₁⟩ := Touching.cons_one' ht
    (by rw [← typeArgWords_ref]; simp [identWord])
  obtain ⟨tts, ats, rfl, htt, hat⟩ := Touching.append_split h₁
  obtain ⟨lp, its, rp, rfl, hlp, hits, hrp⟩ := Touching.enclosed (by simpa [enclose] using hat)
  -- The name, which the checks before the type read: no `.` follows it.
  obtain ⟨x₁, tts', htts, hx₁⟩ : ∃ x₁ tts', tts = x₁ :: tts' ∧ x₁.kind = .ident c := by
    have hk : tts.map (·.kind) = (TypeExpr.ref sp c targs).tokens := htt.kinds
    cases tts with
    | nil => cases targs <;> simp [TypeExpr.tokens, TypeExpr.words, identWord] at hk
    | cons x₁ tts' =>
      refine ⟨x₁, tts', rfl, ?_⟩
      cases targs with
      | nil => simp [TypeExpr.tokens, TypeExpr.words, identWord] at hk; exact hk.1
      | cons a as => rw [tokens_ref sp c (a :: as) (by simp)] at hk; simp at hk; exact hk.1
  obtain ⟨y, hy, hyk⟩ : ∃ y, (tts ++ lp :: (its ++ rp :: rest))[1]? = some y ∧ y.kind ≠ .punct "." := by
    have hk : tts.map (·.kind) = (TypeExpr.ref sp c targs).tokens := htt.kinds
    rw [htts] at hk ⊢
    cases tts' with
    | nil => exact ⟨lp, by simp, by rw [hlp]; exact punct_ne (by decide)⟩
    | cons x₂ _ =>
      refine ⟨x₂, by simp, ?_⟩
      cases targs with
      | nil => simp [TypeExpr.tokens, TypeExpr.words, identWord] at hk
      | cons a as =>
        rw [tokens_ref sp c (a :: as) (by simp)] at hk
        simp at hk; rw [hk.2.1]; exact punct_ne (by decide)
  have hs₀ : s.rest = nw :: (tts ++ lp :: (its ++ rp :: rest)) := by simpa using hs
  let s₁ := past s nw (tts ++ lp :: (its ++ rp :: rest))
  have hl₁ : s₁.left = s₁.rest.length := by simp [s₁, hl, hs₀]
  have hwf : (TypeExpr.ref sp c targs).primaryWF = true := by simp [TypeExpr.primaryWF, hc, hts]
  have hfp : FollowsPrimary (lp :: (its ++ rp :: rest)) := fun u hu => by
    simp at hu; subst hu; rw [hlp]; exact ⟨punct_ne (by decide), punct_ne (by decide)⟩
  obtain ⟨t', s₂, hpt, het, hL₂⟩ := parsePrimaryType_budget _ hwf s₁ tts (lp :: (its ++ rp :: rest)) rfl hl₁
    htt.kinds (Touching.noBreak_all htt (fun w hw he => TypeExpr.no_lineBreak _ (he ▸ hw))
      (by simpa [htts] using hh₁)) (by simp) hfp
  obtain ⟨sp', targs', rfl, htargs⟩ : ∃ sp' targs', t' = .ref sp' c targs' ∧
      TypeExpr.eraseAll targs' = TypeExpr.eraseAll targs := by
    cases t' <;> simp [TypeExpr.erase] at het
    obtain ⟨rfl, h⟩ := het
    exact ⟨_, _, rfl, h⟩
  have hs₂ : s₂.rest = lp :: (its ++ rp :: rest) := hL₂.rest_eq
  have hl₂ : s₂.left = s₂.rest.length := by rw [hL₂.left_eq, hs₂]
  obtain ⟨args', s₃, hpa, hea, hL₃⟩ := parseArguments_reads g args hargs s₂ (lp :: (its ++ [rp])) rest
    (hL₂.target_eq.trans (by simpa [s₁] using hT)) (hL₂.probes_eq.trans hP)
    (by simpa using hs₂) hl₂ (by simpa [enclose] using hat)
    (GtOK.right (a := nw :: tts) (by simpa using hn)) hr
    (by simpa [Expr.afterOK] using ha)
  refine ⟨.new ⟨nw.span.start, s₃.lastStop⟩ c targs' args', s₃, ?_, ?_,
    leaves_trans (leaves_advance hs₀ hl) (leaves_trans hL₂ hL₃)⟩
  · simp only [Parse.parseNew]
    rw [Parse.bind_eq (Parse.advance_cons hs₀ (by simp))]
    rw [Parse.bind_eq (Parse.peek_eq (s := past s nw (tts ++ lp :: (its ++ rp :: rest)))
      (t := x₁) (r := tts' ++ lp :: (its ++ rp :: rest)) (by simp [htts]))]
    rw [Parse.ite_guard (fun h => by simp [hx₁] at h)]
    rw [Parse.bind_eq (Parse.peekAt_eq (s := past s nw (tts ++ lp :: (its ++ rp :: rest))) (k := 1) hy)]
    rw [Parse.ite_guard (fun h => by simp [Token.isPunct, hyk] at h)]
    rw [Parse.bind_eq (Parse.budget_eq _)]
    rw [Parse.bind_eq (s' := s₂) (a := TypeExpr.ref sp' c targs') hpt]
    simp only []
    rw [Parse.bind_eq (Parse.peek_eq hs₂)]
    rw [Parse.ite_guard (fun h => by simp [Token.isPunct, hlp] at h)]
    rw [Parse.bind_eq hpa, Parse.bind_eq (Parse.spanFrom_eq _ _)]
    rfl
  · simp [Expr.erase, htargs, hea]

/-- A property starts with a token other than `}`. -/
theorem Property.start (q : Property) :
    ∃ k, q.words.flatten.head? = some k ∧ k ≠ .punct "}" ∧
      ∀ (t : Token) (s : ParseState), t.kind = k → (fun _ => pure () : Token → ParseM Unit) t s = .ok () s := by
  cases q with
  | shorthand sp name => exact ⟨.ident name, by simp [Property.words, identWord], by simp, fun _ _ _ => rfl⟩
  | keyValue sp key value =>
    cases key with
    | ident name =>
      by_cases h : name ∈ Lex.reservedWords
      · exact ⟨.keyword name, by simp [Property.words, PropKey.words, propertyName, h, keywordWord], by simp,
          fun _ _ _ => rfl⟩
      · exact ⟨.ident name, by simp [Property.words, PropKey.words, propertyName, h, identWord], by simp,
          fun _ _ _ => rfl⟩
    | string v => exact ⟨.string v, by simp [Property.words, PropKey.words], by simp, fun _ _ _ => rfl⟩
    | number t => exact ⟨.number t, by simp [Property.words, PropKey.words], by simp, fun _ _ _ => rfl⟩
  | spread sp value => exact ⟨.punct "...", by simp [Property.words, punctWord], by simp, fun _ _ _ => rfl⟩


/-- The steps of `parseProperty` after the key of a key and value, in the
state `s₁` after the key: `hcolon` states that a `:` comes next, `hne` that
a token follows it, and `hp` what `parseAssign` reads. -/
macro "property_tail " s₁:ident hcolon:ident hne:ident hp:ident : tactic => `(tactic| (
  rw [Parse.bind_eq (Parse.pure_eq _ _), Parse.bind_eq (Parse.peek_eq (s := $s₁) rfl)]
  simp only [Token.isPunct, $hcolon:ident, beq_self_eq_true, ↓reduceIte]
  rw [Parse.bind_eq (Parse.discard_eq (Parse.advance_cons (s := $s₁) rfl $hne))]
  rw [Parse.bind_eq $hp, Parse.bind_eq (Parse.spanFrom_eq _ _)]
  rfl))

/-- A property, when `parseAssign` reads the value of a key and value. -/
theorem parseProperty_reads {T : Edition} (g : Nat) (q : Property) (hq : q.wf T = true)
    (hv : ∀ sp key v, q = .keyValue sp key v → ReadsE T (Parse.parseAssign blk g) v EndsAssign)
    (hsv : ∀ sp v, q = .spread sp v → ReadsE T (Parse.parseAssign blk g) v EndsAssign) :
    ReadsP T (Parse.parseProperty blk (g + 1)) q (EndsItem "}") := by
  intro s ts rest hT hP hs hl ht hn hr hE ha
  cases q with
  | shorthand sp name =>
    have hname : name ∉ Parse.refusedNames := by simpa [Property.wf, exprName] using hq
    obtain ⟨x, ts', rfl, hx, h'⟩ := Touching.cons_one (by simpa [Property.words, identWord] using ht)
    simp [Touching] at h'; subst h'
    obtain ⟨u, r, rfl, hu⟩ := hE
    have hs' : s.rest = x :: u :: r := by simpa using hs
    refine ⟨.shorthand x.span name, past s x (u :: r), ?_, by simp [Property.erase], leaves_advance hs' hl⟩
    rcases hu with hu | hu <;>
      simp [Parse.parseProperty, Parse.advance_eq hs', hx, Parse.peek_eq (s := past s x (u :: r)) rfl,
        Token.isPunct, hu, hname, bind, EStateM.bind, pure, EStateM.pure]
  | keyValue sp key value =>
    have hvr := hv sp key value rfl
    obtain ⟨k, hkw⟩ : ∃ k, key.words = [[k]] := by
      cases key with
      | ident name =>
        exact ⟨if Lex.reservedWords.contains name then .keyword name else .ident name,
          by simp only [PropKey.words, propertyName]; split <;> rfl⟩
      | string v => exact ⟨_, rfl⟩
      | number t => exact ⟨_, rfl⟩
    obtain ⟨x, ts₁, rfl, hx, h₁⟩ := Touching.cons_one (k := k) (by simpa [Property.words, hkw] using ht)
    obtain ⟨colon, vts, rfl, hcolon, hv'⟩ := Touching.cons_one (by simpa [punctWord] using h₁)
    have hs' : s.rest = x :: colon :: (vts ++ rest) := by simpa using hs
    have hne : vts ++ rest ≠ [] := by simp [hr]
    let s₁ := past s x (colon :: (vts ++ rest))
    let s₂ : ParseState := { s₁ with rest := vts ++ rest, left := s₁.left - 1, lastStop := colon.span.stop }
    have hl₂ : s₂.left = s₂.rest.length := by simp [s₂, s₁, hl, hs']
    obtain ⟨v', s₃, hp, he, hL⟩ := hvr s₂ vts rest hT hP rfl hl₂ hv' hn.tail.tail hr
      (endsItem_assign (by simp) hE) (by simpa [Property.afterOK] using ha)
    refine ⟨.keyValue ⟨x.span.start, s₃.lastStop⟩ key v', s₃, ?_, by simp [Property.erase, he], ?_⟩
    · simp only [Parse.parseProperty]
      rw [Parse.bind_eq (Parse.advance_eq hs')]
      cases key with
      | ident name =>
        simp [PropKey.words, propertyName, keywordWord, identWord] at hkw
        by_cases h : name ∈ Lex.reservedWords <;> simp [h] at hkw <;> subst hkw <;>
          rw [if_neg (by simp [Token.isPunct, hx]), Parse.bind_eq (Parse.pure_eq _ _)] <;> simp only [hx] <;>
          property_tail s₁ hcolon hne hp
      | string v =>
        simp [PropKey.words] at hkw; subst hkw
        rw [if_neg (by simp [Token.isPunct, hx]), Parse.bind_eq (Parse.pure_eq _ _)]; simp only [hx]; property_tail s₁ hcolon hne hp
      | number t =>
        simp [PropKey.words] at hkw; subst hkw
        rw [if_neg (by simp [Token.isPunct, hx]), Parse.bind_eq (Parse.pure_eq _ _)]; simp only [hx]; property_tail s₁ hcolon hne hp
    · exact leaves_trans (leaves_advance hs' hl) (leaves_trans (leaves_advance (s := s₁) rfl
        (by simp [s₁, hl, hs'])) hL)
  | spread sp value =>
    -- `...` and then the value, as the value of a key and value.
    have hvr := hsv sp value rfl
    obtain ⟨x, vts, rfl, hx, hv'⟩ := Touching.cons_one (by simpa [Property.words, punctWord] using ht)
    have hs' : s.rest = x :: (vts ++ rest) := by simpa using hs
    let s₁ := past s x (vts ++ rest)
    have hl₁ : s₁.left = s₁.rest.length := by simp [s₁, hl, hs']
    obtain ⟨v', s₂, hp, he, hL⟩ := hvr s₁ vts rest hT hP rfl hl₁ hv' hn.tail hr
      (endsItem_assign (by simp) hE) (by simpa [Property.afterOK] using ha)
    refine ⟨.spread ⟨x.span.start, s₂.lastStop⟩ v', s₂, ?_, by simp [Property.erase, he],
      leaves_trans (leaves_advance hs' hl) hL⟩
    simp only [Parse.parseProperty]
    rw [Parse.bind_eq (Parse.advance_cons hs' (by simp [hr])), if_pos (by simp [Token.isPunct, hx])]
    have hf : T.supports .objectSpread = true := by simp only [Property.wf, Bool.and_eq_true] at hq; exact hq.1
    rw [Parse.bind_eq (Parse.requireFeature_ok (by simpa [hT] using hf))]
    rw [Parse.bind_eq hp, Parse.bind_eq (Parse.spanFrom_eq _ _)]
    rfl


/-- `{ props }`, when `parseProperty` reads each property. -/
theorem parseObjectLiteral_reads {T : Edition} (g : Nat) (sp : Span) (props : List Property)
    (hprops : ∀ q ∈ props, ReadsP T (Parse.parseProperty blk g) q (EndsItem "}")) :
    ReadsE T (Parse.parseObjectLiteral blk (g + 1)) (.object sp props) (fun _ => True) := by
  intro s ts rest hT hP hs hl ht hn hr _ ha
  obtain ⟨lp, its, rp, rfl, hlp, hits, hrp, hrpn⟩ :=
    Touching.enclosed_nb (by simpa [Expr.words, Property.wordsOf_eq] using ht) (fun x hx => by
      obtain ⟨q, _, rfl⟩ := List.mem_map.mp hx
      exact Property.wordsEnd q)
  have hs₁ : s.rest = lp :: (its ++ rp :: rest) := by simpa using hs
  let s₁ : ParseState := { s with rest := its ++ rp :: rest, left := s.left - 1, lastStop := lp.span.stop }
  have hl₁ : s₁.left = s₁.rest.length := by simp [s₁, hl, hs₁]
  obtain ⟨res, s₂, hit, he, hL⟩ := iterate_list (close := "}") (refuse := fun _ => pure ()) (by decide)
    Property.wordsEnd (fun q _ _ h => Property.afterOK_sim q h) props (10 * (s₁.left + 1)) #[] s₁ its rest rp hprops (fun q _ => Property.start q)
    (by have := length_items hits; have : s₁.left = its.length + rest.length + 1 := by simp [s₁, hl, hs₁]; omega
        omega) hT hP rfl hrp hl₁ hits
    (GtOK.sub (a := [lp]) (c := [rp]) (by simpa using hn))
    (Property.listAfter props (by rw [seen_closer (fun _ => hrpn) hrp]; simpa [Expr.afterOK] using ha))
  have hs₂ : s₂.rest = rp :: rest := hL.rest_eq
  let s₃ : ParseState := { s₂ with rest := rest, left := s₂.left - 1, lastStop := rp.span.stop }
  refine ⟨.object ⟨lp.span.start, s₃.lastStop⟩ res.toList, s₃, ?_, ?_,
    leaves_trans (leaves_advance hs₁ hl) (leaves_trans hL (leaves_advance hs₂ (by rw [hL.left_eq, hs₂])))⟩
  · simp only [Parse.parseObjectLiteral]
    rw [Parse.bind_eq (Parse.expectPunct_ok hs₁ (by simp) hlp), Parse.bind_eq (Parse.budget_eq _)]
    rw [Parse.bind_eq (s' := s₂) (a := res) hit, Parse.bind_eq (Parse.expectPunct_ok hs₂ hr hrp),
      Parse.bind_eq (Parse.spanFrom_eq _ _)]
    rfl
  · simpa [Expr.erase, Property.eraseAll_eq] using he

/-- `parseExpression` reads what `parseAssign` reads, when no `,` follows. -/
theorem expression_reads {T : Edition} (g : Nat) (e : Expr) (h : ReadsE T (Parse.parseAssign blk g) e EndsAssign) :
    ReadsE T (Parse.parseExpression blk (g + 1)) e EndsExpr := by
  intro s ts rest hT hP hs hl ht hn hr hE ha
  obtain ⟨e', s', hp, he, hL⟩ := h s ts rest hT hP hs hl ht hn hr hE.1 ha
  obtain ⟨u, r, rfl⟩ := List.exists_cons_of_ne_nil hr
  have hu : u.kind ≠ .punct "," := hE.2 u rfl
  refine ⟨e', s', ?_, he, hL⟩
  simp [Parse.parseExpression, bind, EStateM.bind, hp, Parse.peek_eq hL.rest_eq, Token.isPunct, hu, pure,
    EStateM.pure]

theorem refuseArrowLookalike_ok {s : ParseState} {u : Token} {r : List Token} (hs : s.rest = u :: r)
    (hu : u.kind ≠ .punct "{") : Parse.refuseArrowLookalike s = .ok () s := by
  simp [Parse.refuseArrowLookalike, Parse.peek_eq hs, Token.isPunct, hu, bind, EStateM.bind, pure,
    EStateM.pure]

theorem notFirst_cons {k k' : TokenKind} {after : List TokenKind} (h : notFirst k (k' :: after) = true) :
    k' ≠ k := by
  intro e; subst e; simp [notFirst] at h

/-- `( inner )`, when `parseExpression` reads `inner`. -/
theorem parsePrimary_paren {T : Edition} (f : Nat) (sp : Span) (inner : Expr)
    (h : ReadsE T (Parse.parseExpression blk f) inner EndsExpr) :
    ReadsE T (Parse.parsePrimary blk (f + 1)) (.paren sp inner) (fun _ => True) := by
  intro s ts rest hT hP hs hl ht hn hr _ ha
  obtain ⟨lp, its, rp, rfl, hlp, hits, hrp, hrpn⟩ := Touching.enclosed_nb (items := [inner.words])
    (by simpa [Expr.words, enclose, separated] using ht) (by simp [Expr.wordsEnd])
  simp only [separated] at hits
  have hs₁ : s.rest = lp :: (its ++ rp :: rest) := by simpa using hs
  simp only [Expr.afterOK, Bool.and_eq_true] at ha
  obtain ⟨u, r, rfl⟩ := List.exists_cons_of_ne_nil hr
  have hu : u.kind ≠ .punct "{" := notFirst_cons ha.1
  let s₁ : ParseState := { s with rest := its ++ rp :: u :: r, left := s.left - 1, lastStop := lp.span.stop }
  have hl₁ : s₁.left = s₁.rest.length := by simp [s₁, hl, hs₁]
  have hE : EndsExpr (rp :: u :: r) :=
    ⟨endsAssign_separator hrp (by simp [separators]), fun t ht => by
      simp at ht; subst ht; rw [hrp]; exact punct_ne (by decide)⟩
  obtain ⟨inner', s₂, hp, he, hL⟩ := h s₁ its (rp :: u :: r) (hT ▸ rfl) hP rfl hl₁ hits
    (GtOK.sub (a := [lp]) (c := [rp]) (by simpa using hn)) (by simp) hE
    (by rw [seen_closer (fun _ => hrpn) hrp]; exact ha.2)
  have hs₂ : s₂.rest = rp :: u :: r := hL.rest_eq
  let s₃ : ParseState := { s₂ with rest := u :: r, left := s₂.left - 1, lastStop := rp.span.stop }
  refine ⟨.paren ⟨lp.span.start, s₃.lastStop⟩ inner', s₃, ?_, by simp [Expr.erase, he],
    leaves_trans (leaves_advance hs₁ hl) (leaves_trans hL (leaves_advance hs₂ (by rw [hL.left_eq, hs₂])))⟩
  simp only [Parse.parsePrimary, Parse.diagnoseArrowDefault_ok]
  rw [Parse.bind_eq (Parse.peek_eq hs₁)]
  simp only [hlp]
  rw [Parse.bind_eq (Parse.discard_eq (Parse.advance_cons hs₁ (by simp)))]
  rw [Parse.bind_eq (s' := s₂) hp, Parse.bind_eq (Parse.expectPunct_ok hs₂ (by simp) hrp),
    Parse.bind_eq (refuseArrowLookalike_ok (s := s₃) rfl hu), Parse.bind_eq (Parse.spanFrom_eq _ _)]
  rfl


/-- `afterOK` reads the tokens of a node and the rest after it as tokens inside
one line, when no line break comes after a `>` and none before the first token. -/
theorem Expr.afterOK_seen (e : Expr) {ts : List Token} (R : List (TokenKind × Bool)) (hg : GtOK ts)
    (hh : ∀ y ∈ ts.head?, NoBreak y) :
    e.afterOK (ts.map Token.seen ++ R) = e.afterOK (sameLine (ts.map (·.kind)) ++ R) :=
  Expr.afterOK_sim e (seen_sim hg (fun _ => hh) R)

theorem head?_left {a b : List Token} {P : Token → Prop} (h : ∀ y ∈ (a ++ b).head?, P y) :
    ∀ y ∈ a.head?, P y := by
  cases a <;> simp_all

/-- Words whose first word, when it is a `lineBreak`, comes before a `(`. -/
def SuffixOK (ws : List Word) : Prop := ∀ w ∈ ws.head?, w = [] → ws.flatten.head? = some (.punct "(")

theorem SuffixOK.append {a b : List Word} (ha : SuffixOK a) (he : a = [] ∨ WordsEnd a) (hb : SuffixOK b) :
    SuffixOK (a ++ b) := by
  rcases he with rfl | he
  · simpa using hb
  · intro w hw hw'
    have hne := he.1
    have hf := he.flatten_ne
    cases a with
    | nil => exact absurd rfl hne
    | cons x a =>
      simp only [List.cons_append, List.head?_cons, Option.mem_def, Option.some.injEq] at hw
      subst hw
      have := ha x rfl hw'
      cases hx : (x :: a).flatten with
      | nil => exact absurd hx hf
      | cons k r => rw [hx] at this; rw [List.flatten_append, hx]; simpa using this

/-- No line break comes before the first token after words that end in a word
with tokens, unless that token is a `(` after a `lineBreak`. -/
theorem Touching.split_end {ts : List Token} {ws₁ ws₂ : List Word} (h : Touching ts (ws₁ ++ ws₂))
    (he : WordsEnd ws₁) (hok : SuffixOK ws₂) :
    ∃ a b, ts = a ++ b ∧ Touching a ws₁ ∧ Touching b ws₂ ∧ ∀ y ∈ b.head?, NoBreak y := by
  cases ws₂ with
  | nil =>
    obtain ⟨a, b, rfl, ha, hb⟩ := Touching.append_split h
    simp [Touching] at hb; subst hb
    exact ⟨a, [], rfl, ha, rfl, by simp⟩
  | cons v ws₂ =>
    by_cases hv : v = []
    · obtain ⟨a, b, rfl, ha, hb⟩ := Touching.append_split h
      refine ⟨a, b, rfl, ha, hb, fun y hy hk => absurd ?_ hk⟩
      have hkb := hb.kinds
      have := hok v rfl hv
      cases b with
      | nil => simp at hy
      | cons z b => simp at hy; subst hy; rw [← hkb] at this; simpa using this
    · obtain ⟨a, b, rfl, ha, hb, hf⟩ := Touching.junction h he hv
      exact ⟨a, b, rfl, ha, hb, fun y hy _ => hf y hy⟩

/-- `Touching.split_end`, where the earlier words may be none. -/
theorem Touching.split_nb {ts : List Token} {ws₁ ws₂ : List Word} (h : Touching ts (ws₁ ++ ws₂))
    (he : ws₁ = [] ∨ WordsEnd ws₁) (hok : SuffixOK ws₂) (hh : ∀ y ∈ ts.head?, NoBreak y) :
    ∃ a b, ts = a ++ b ∧ Touching a ws₁ ∧ Touching b ws₂ ∧ ∀ y ∈ b.head?, NoBreak y := by
  rcases he with rfl | he
  · exact ⟨[], ts, rfl, rfl, by simpa using h, hh⟩
  · exact Touching.split_end h he hok

/-! ### Left-hand sides -/

/-- The expression that a chain of members, indices and calls starts with. -/
def lhsHead : Expr → Expr
  | .member _ o _ | .optMember _ o _ | .index _ o _ | .optIndex _ o _ | .call _ o _ => lhsHead o
  | e => e

/-- The words of the members, indices and calls of a chain, after its head. -/
def lhsSuffix : Expr → List Word
  | .member _ o n => lhsSuffix o ++ [punctWord ".", propertyName n]
  | .optMember _ o n => lhsSuffix o ++ [punctWord "?.", propertyName n]
  | .index _ o i => lhsSuffix o ++ punctWord "[" :: i.words ++ [punctWord "]"]
  | .optIndex _ o i => lhsSuffix o ++ punctWord "?." :: punctWord "[" :: i.words ++ [punctWord "]"]
  | .call _ o as => lhsSuffix o ++ callBreak o ++ enclose "(" ")" (Expr.wordsOf as)
  | _ => []

theorem lhsSuffix_end : ∀ e : Expr, lhsSuffix e = [] ∨ WordsEnd (lhsSuffix e)
  | .member _ o n | .optMember _ o n => by
    simp only [lhsSuffix]; right
    exact WordsEnd.append (WordsEnd.cons (WordsEnd.single (propertyName_ne_nil n)))
  | .index _ o i => by
    simp only [lhsSuffix]; right
    simpa [List.append_assoc] using WordsEnd.punct (a := lhsSuffix o ++ punctWord "[" :: i.words) "]"
  | .optIndex _ o i => by
    simp only [lhsSuffix]; right
    simpa [List.append_assoc] using WordsEnd.punct (a := lhsSuffix o ++ punctWord "?." :: punctWord "[" :: i.words) "]"
  | .call _ o as => by
    simp only [lhsSuffix]; right
    simpa [List.append_assoc] using WordsEnd.enclosed (a := lhsSuffix o ++ callBreak o) "(" ")" (Expr.wordsOf as)
  | .regexp .. | .ident .. | .number .. | .bigint .. | .string .. | .bool .. | .null _ | .this _ | .array ..
  | .object .. | .paren .. | .unary .. | .prefix .. | .postfix .. | .binary .. | .cond .. | .assign ..
  | .arrow .. | .arrowBlock .. | .asConst .. | .satisfies .. | .new .. | .spread .. => by simp [lhsSuffix]

theorem lhsSuffix_ok : ∀ e : Expr, SuffixOK (lhsSuffix e)
  | .member _ o n | .optMember _ o n => by
    simp only [lhsSuffix]
    exact SuffixOK.append (lhsSuffix_ok o) (lhsSuffix_end o) (by simp [SuffixOK, punctWord])
  | .index _ o i => by
    simp only [lhsSuffix, List.append_assoc]
    exact SuffixOK.append (lhsSuffix_ok o) (lhsSuffix_end o) (by simp [SuffixOK, punctWord])
  | .optIndex _ o i => by
    simp only [lhsSuffix, List.append_assoc]
    exact SuffixOK.append (lhsSuffix_ok o) (lhsSuffix_end o) (by simp [SuffixOK, punctWord])
  | .call _ o as => by
    simp only [lhsSuffix, List.append_assoc]
    refine SuffixOK.append (lhsSuffix_ok o) (lhsSuffix_end o) ?_
    unfold callBreak; split <;> simp [SuffixOK, lineBreak, enclose, punctWord]
  | .regexp .. | .ident .. | .number .. | .bigint .. | .string .. | .bool .. | .null _ | .this _ | .array ..
  | .object .. | .paren .. | .unary .. | .prefix .. | .postfix .. | .binary .. | .cond .. | .assign ..
  | .arrow .. | .arrowBlock .. | .asConst .. | .satisfies .. | .new .. | .spread .. => by simp [lhsSuffix, SuffixOK]

/-- The number of members, indices and calls of a chain. -/
def lhsSteps : Expr → Nat
  | .member _ o _ | .optMember _ o _ | .index _ o _ | .optIndex _ o _ | .call _ o _ => lhsSteps o + 1
  | _ => 0

theorem words_lhs (e : Expr) : e.words = (lhsHead e).words ++ lhsSuffix e := by
  cases e with
  | member _ o n => simp [lhsHead, lhsSuffix, Expr.words, words_lhs o]
  | optMember _ o n => simp [lhsHead, lhsSuffix, Expr.words, words_lhs o]
  | index _ o i => simp [lhsHead, lhsSuffix, Expr.words, words_lhs o]
  | optIndex _ o i => simp [lhsHead, lhsSuffix, Expr.words, words_lhs o]
  | call _ o as => simp [lhsHead, lhsSuffix, Expr.words, words_lhs o]
  | _ => simp [lhsHead, lhsSuffix]

theorem wf_lhsHead {T : Edition} (e : Expr) (h : e.wfAt T .lhs = true) : (lhsHead e).wfAt T .primary = true := by
  cases e with
  | member _ o n => simp [Expr.wfAt] at h; simpa [lhsHead] using wf_lhsHead o h
  | optMember _ o n => simp [Expr.wfAt] at h; simpa [lhsHead] using wf_lhsHead o h.2
  | index _ o i => simp [Expr.wfAt] at h; simpa [lhsHead] using wf_lhsHead o h.1
  | optIndex _ o i => simp [Expr.wfAt] at h; simpa [lhsHead] using wf_lhsHead o h.2.1
  | call _ o as => simp [Expr.wfAt] at h; simpa [lhsHead] using wf_lhsHead o h.1
  | _ => simp_all [lhsHead, Expr.wfAt]

theorem afterOK_lhsHead (e : Expr) (after : List (TokenKind × Bool)) (h : e.afterOK after = true) :
    (lhsHead e).afterOK (sameLine (lhsSuffix e).flatten ++ after) = true := by
  cases e with
  | member _ o n =>
    simp [Expr.afterOK] at h
    simpa [lhsHead, lhsSuffix, punctWord] using afterOK_lhsHead o _ h
  | optMember _ o n =>
    simp [Expr.afterOK] at h
    simpa [lhsHead, lhsSuffix, punctWord] using afterOK_lhsHead o _ h
  | index _ o i =>
    simp [Expr.afterOK] at h
    simpa [lhsHead, lhsSuffix, punctWord, Expr.tokens] using afterOK_lhsHead o _ h.1
  | optIndex _ o i =>
    simp [Expr.afterOK] at h
    simpa [lhsHead, lhsSuffix, punctWord, Expr.tokens] using afterOK_lhsHead o _ h.1
  | call _ o as =>
    simp only [Expr.afterOK, Bool.and_eq_true] at h
    obtain ⟨h, _⟩ := h
    simpa [lhsHead, lhsSuffix] using afterOK_lhsHead o _ h
  | _ => simpa [lhsHead, lhsSuffix] using h

theorem height_lhsHead (e : Expr) : (lhsHead e).height ≤ e.height := by
  cases e with
  | member _ o n => have := height_lhsHead o; simp [lhsHead, Expr.height]; omega
  | optMember _ o n => have := height_lhsHead o; simp [lhsHead, Expr.height]; omega
  | index _ o i => have := height_lhsHead o; simp [lhsHead, Expr.height]; omega
  | optIndex _ o i => have := height_lhsHead o; simp [lhsHead, Expr.height]; omega
  | call _ o as => have := height_lhsHead o; simp [lhsHead, Expr.height]; omega
  | _ => simp [lhsHead]

theorem length_propertyName (n : String) : (propertyName n).length = 1 := by
  unfold propertyName; split <;> rfl

theorem lhsSteps_le (e : Expr) : lhsSteps e ≤ (lhsSuffix e).flatten.length := by
  cases e with
  | member _ o n => have := lhsSteps_le o; simp [lhsSteps, lhsSuffix, punctWord, length_propertyName] at this ⊢; omega
  | optMember _ o n => have := lhsSteps_le o; simp [lhsSteps, lhsSuffix, punctWord, length_propertyName] at this ⊢; omega
  | index _ o i => have := lhsSteps_le o; simp [lhsSteps, lhsSuffix, punctWord] at this ⊢; omega
  | optIndex _ o i => have := lhsSteps_le o; simp [lhsSteps, lhsSuffix, punctWord] at this ⊢; omega
  | call _ o as => have := lhsSteps_le o; simp [lhsSteps, lhsSuffix, enclose, punctWord] at this ⊢; omega
  | _ => simp [lhsSteps]


/-! ### Steps of the left-hand side loop -/

theorem refuseSplitMember_ok {s : ParseState} {x : Token} {r : List Token} (hs : s.rest = x :: r)
    (hx : x.newlineBefore = false) : Parse.refuseSplitMember s = .ok () s := by
  simp [Parse.refuseSplitMember, Parse.peek_eq hs, Parse.peekAt_rest, hs, hx, bind, EStateM.bind, pure,
    EStateM.pure]

/-- A `.` and a property name. -/
theorem lhsStep_member {pi : ParseM Expr} {pa : ParseM (List Expr)} {start : Pos} {acc : Expr}
    {s : ParseState} {dot nm u : Token} {r : List Token} {name : String}
    (hs : s.rest = dot :: nm :: u :: r) (hl : s.left = s.rest.length) (hdot : dot.kind = .punct ".")
    (hnm : [nm.kind] = propertyName name) (hn : nm.newlineBefore = false) :
    ∃ sp s', Parse.leftHandSideStep pi pa start acc s = .ok (.member sp acc name, true) s' ∧
      Leaves s s' (u :: r) := by
  let s₁ : ParseState := { s with rest := nm :: u :: r, left := s.left - 1, lastStop := dot.span.stop }
  have hl₁ : s₁.left = s₁.rest.length := by simp [s₁, hl, hs]
  refine ⟨⟨start, nm.span.stop⟩, past s₁ nm (u :: r), ?_,
    leaves_trans (leaves_advance hs hl) (leaves_advance (s := s₁) rfl hl₁)⟩
  simp only [Parse.leftHandSideStep]
  rw [Parse.bind_eq (Parse.peek_eq hs)]
  simp only [Token.isPunct, hdot, beq_self_eq_true, ↓reduceIte]
  rw [Parse.bind_eq (Parse.discard_eq (Parse.advance_eq hs))]
  rw [Parse.bind_eq (refuseSplitMember_ok (s := s₁) rfl hn), Parse.bind_eq (readPropertyName_ok (s := s₁) rfl hnm),
    Parse.bind_eq (Parse.spanFrom_eq _ _)]
  rfl

/-- A `?.` and a property name, when the target has optional chaining. -/
theorem lhsStep_optMember {pi : ParseM Expr} {pa : ParseM (List Expr)} {start : Pos} {acc : Expr}
    {s : ParseState} {dot nm u : Token} {r : List Token} {name : String}
    (hs : s.rest = dot :: nm :: u :: r) (hl : s.left = s.rest.length) (hdot : dot.kind = .punct "?.")
    (hnm : [nm.kind] = propertyName name) (hn : nm.newlineBefore = false)
    (hT : s.target.supports .optionalChaining = true) :
    ∃ sp s', Parse.leftHandSideStep pi pa start acc s = .ok (.optMember sp acc name, true) s' ∧
      Leaves s s' (u :: r) := by
  let s₁ : ParseState := { s with rest := nm :: u :: r, left := s.left - 1, lastStop := dot.span.stop }
  have hl₁ : s₁.left = s₁.rest.length := by simp [s₁, hl, hs]
  refine ⟨⟨start, nm.span.stop⟩, past s₁ nm (u :: r), ?_,
    leaves_trans (leaves_advance hs hl) (leaves_advance (s := s₁) rfl hl₁)⟩
  simp only [Parse.leftHandSideStep]
  rw [Parse.bind_eq (Parse.peek_eq hs)]
  simp (config := { decide := true }) only [Token.isPunct, hdot, beq_self_eq_true, ↓reduceIte, beq_iff_eq,
    TokenKind.punct.injEq]
  have hreq : Parse.requireFeature dot .optionalChaining s = .ok () s := by
    simp [Parse.requireFeature, hT, get, getThe, MonadStateOf.get, EStateM.get, bind, EStateM.bind, pure,
      EStateM.pure]
  rw [Parse.bind_eq hreq, Parse.bind_eq (Parse.discard_eq (Parse.advance_eq hs))]
  rw [Parse.bind_eq (Parse.peek_eq (s := s₁) rfl)]
  have hnmBracket : nm.kind ≠ .punct "[" := by
    unfold propertyName at hnm
    split at hnm <;> simp [keywordWord, identWord] at hnm <;> simp [hnm]
  rw [if_neg (by simpa only [beq_iff_eq] using hnmBracket), Parse.pure_bind]
  rw [Parse.bind_eq (refuseSplitMember_ok (s := s₁) rfl hn), Parse.bind_eq (readPropertyName_ok (s := s₁) rfl hnm),
    Parse.bind_eq (Parse.spanFrom_eq _ _)]
  rfl

/-- A `[`, an index that `pi` reads, and a `]`. -/
theorem lhsStep_index {pi : ParseM Expr} {pa : ParseM (List Expr)} {start : Pos} {acc : Expr}
    {s s₂ : ParseState} {lb rb : Token} {its r : List Token} {i' : Expr}
    (hs : s.rest = lb :: (its ++ rb :: r)) (hlb : lb.kind = .punct "[") (hr : r ≠ [])
    (hi : pi { s with rest := its ++ rb :: r, left := s.left - 1, lastStop := lb.span.stop } = .ok i' s₂)
    (hs₂ : s₂.rest = rb :: r) (hrb : rb.kind = .punct "]") :
    Parse.leftHandSideStep pi pa start acc s =
      .ok (.index ⟨start, rb.span.stop⟩ acc i', true)
        { s₂ with rest := r, left := s₂.left - 1, lastStop := rb.span.stop } := by
  simp only [Parse.leftHandSideStep]
  rw [Parse.bind_eq (Parse.peek_eq hs)]
  simp (config := { decide := true }) only [Token.isPunct, hlb, beq_self_eq_true, ↓reduceIte, beq_iff_eq,
    TokenKind.punct.injEq]
  rw [Parse.bind_eq (Parse.discard_eq (Parse.advance_cons hs (by simp))), Parse.bind_eq hi,
    Parse.bind_eq (Parse.expectPunct_ok hs₂ hr hrb), Parse.bind_eq (Parse.spanFrom_eq _ _)]
  rfl

/-- An optional index skips the optional-chain token before reading the brackets. -/
theorem lhsStep_optIndex {pi : ParseM Expr} {pa : ParseM (List Expr)} {start : Pos} {acc : Expr}
    {s s₂ : ParseState} {dot lb rb : Token} {its r : List Token} {i' : Expr}
    (hs : s.rest = dot :: lb :: (its ++ rb :: r))
    (hdot : dot.kind = .punct "?.") (hlb : lb.kind = .punct "[") (hr : r ≠ [])
    (hT : s.target.supports .optionalChaining = true)
    (hi : pi { s with rest := its ++ rb :: r, left := s.left - 1 - 1, lastStop := lb.span.stop } = .ok i' s₂)
    (hs₂ : s₂.rest = rb :: r) (hrb : rb.kind = .punct "]") :
    Parse.leftHandSideStep pi pa start acc s =
      .ok (.optIndex ⟨start, rb.span.stop⟩ acc i', true)
        { s₂ with rest := r, left := s₂.left - 1, lastStop := rb.span.stop } := by
  simp only [Parse.leftHandSideStep]
  rw [Parse.bind_eq (Parse.peek_eq hs)]
  simp (config := { decide := true }) only [Token.isPunct, hdot, beq_self_eq_true,
    ↓reduceIte, beq_iff_eq, TokenKind.punct.injEq]
  have hreq : Parse.requireFeature dot .optionalChaining s = .ok () s := by
    simp [Parse.requireFeature, hT, get, getThe, MonadStateOf.get, EStateM.get, bind,
      EStateM.bind, pure, EStateM.pure]
  rw [Parse.bind_eq hreq, Parse.bind_eq (Parse.discard_eq (Parse.advance_eq hs))]
  rw [Parse.bind_eq (Parse.peek_eq rfl)]
  simp only [hlb, beq_self_eq_true, ↓reduceIte]
  rw [Parse.bind_eq (Parse.discard_eq (Parse.advance_cons rfl (by simp))),
    Parse.bind_eq hi, Parse.bind_eq (Parse.expectPunct_ok hs₂ hr hrb),
    Parse.bind_eq (Parse.spanFrom_eq _ _)]
  rfl

/-- The arguments of a call, which `pa` reads. -/
theorem lhsStep_call {pi : ParseM Expr} {pa : ParseM (List Expr)} {start : Pos} {acc : Expr}
    {s s₂ : ParseState} {lp : Token} {r : List Token} {args' : List Expr}
    (hs : s.rest = lp :: r) (hlp : lp.kind = .punct "(") (ha : pa s = .ok args' s₂)
    (hasync : ∀ sp, acc = .ident sp "async" → lp.newlineBefore = true) :
    Parse.leftHandSideStep pi pa start acc s = .ok (.call ⟨start, s₂.lastStop⟩ acc args', true) s₂ := by
  simp only [Parse.leftHandSideStep]
  rw [Parse.bind_eq (Parse.peek_eq hs)]
  simp (config := { decide := true }) only [Token.isPunct, hlp, beq_self_eq_true, ↓reduceIte, beq_iff_eq,
    TokenKind.punct.injEq]
  rw [Parse.bind_eq ha]
  cases acc with
  | ident sp name =>
    by_cases hn : name = "async"
    · subst hn
      simp [hasync sp rfl, Parse.spanFrom_eq, bind, EStateM.bind, pure, EStateM.pure]
    · simp [hn, Parse.spanFrom_eq, bind, EStateM.bind, pure, EStateM.pure]
  | _ => simp [Parse.spanFrom_eq, bind, EStateM.bind, pure, EStateM.pure]

/-- The loop stops before a token that continues no left-hand side. -/
theorem lhsStep_stop {pi : ParseM Expr} {pa : ParseM (List Expr)} {start : Pos} {acc : Expr}
    {s : ParseState} {u : Token} {r : List Token} (hs : s.rest = u :: r) (hu : EndsLhs (u :: r)) :
    Parse.leftHandSideStep pi pa start acc s = .ok (acc, false) s := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hu u rfl
  by_cases h : u.kind = .punct "!"
  · have := h5 h
    simp [Parse.leftHandSideStep, Parse.peek_eq hs, Token.isPunct, h, this, bind, EStateM.bind,
      pure, EStateM.pure]
  · simp [Parse.leftHandSideStep, Parse.peek_eq hs, Token.isPunct, h1, h2, h3, h4, h, bind, EStateM.bind,
      pure, EStateM.pure]


/-- `pa` reads `( args )` as `args`, apart from spans. -/
def ArgsRead (T : Edition) (pa : ParseM (List Expr)) (args : List Expr) : Prop :=
  ∀ (s : ParseState) (ts rest : List Token), s.target = T → s.blockArrowProbes = [] → s.rest = ts ++ rest →
    s.left = s.rest.length → Touching ts (enclose "(" ")" (Expr.wordsOf args)) →
    GtOK ts → rest ≠ [] →
    Expr.afterOKList ((.punct ")", false) :: rest.map Token.seen) args = true →
    ∃ args' s', pa s = .ok args' s' ∧ Expr.eraseAll args' = Expr.eraseAll args ∧ Leaves s s' rest

/-- A property name after `.` is one token. -/
theorem Touching.propertyName {ts : List Token} {name : String} (h : Touching ts [propertyName name]) :
    ∃ nm, ts = [nm] ∧ [nm.kind] = propertyName name := by
  obtain ⟨a, b, rfl, ha, _, hb⟩ := h
  simp [Touching] at hb; subst hb
  have hlen := congrArg List.length ha
  rw [List.length_map, length_propertyName] at hlen
  match a, ha with
  | [nm], ha => exact ⟨nm, by simp, by simpa using ha⟩

/-- A property name is not a `(`. -/
theorem propertyName_ne_paren {nm : Token} {name : String} (h : [nm.kind] = propertyName name) :
    nm.kind ≠ .punct "(" := by
  unfold propertyName at h
  split at h <;> simp [keywordWord, identWord] at h <;> simp [h]

/-- The loop of `parseLeftHandSide` reads the members, indices and calls of a
chain after its head, and goes on with what follows them. -/
theorem lhs_loop {T : Edition} {pi : ParseM Expr} {pa : ParseM (List Expr)} {start : Pos} {H D : Nat}
    (hE : ∀ x : Expr, x.height < H → x.blockDepth ≤ D → x.wfAt T .assign = true → ReadsE T pi x EndsExpr)
    (hA : ∀ args : List Expr, Expr.heightOf args < H → Expr.blockDepthOf args ≤ D →
      Expr.allWF T args = true → ArgsRead T pa args) :
    ∀ (e : Expr), e.wfAt T .lhs = true → e.height ≤ H → e.blockDepth ≤ D →
      ∀ (n : Nat) (acc : Expr) (s : ParseState) (ts rest : List Token),
      acc.erase = (lhsHead e).erase → s.target = T → s.blockArrowProbes = [] → s.rest = ts ++ rest → s.left = s.rest.length →
      Touching ts (lhsSuffix e) → GtOK ts → (∀ y ∈ ts.head?, NoBreak y) → rest ≠ [] →
      e.afterOK (rest.map Token.seen) = true →
      ∃ e' s', Parse.iterate (n + lhsSteps e) acc (Parse.leftHandSideStep pi pa start) s =
        Parse.iterate n e' (Parse.leftHandSideStep pi pa start) s' ∧ e'.erase = e.erase ∧ Leaves s s' rest := by
  intro e he hH hD n acc s ts rest hacc hT hP hs hl ht hn hh hr ha
  cases e with
  | member sp o name =>
    simp only [Expr.wfAt] at he
    have hHo : o.height ≤ H := by simp [Expr.height] at hH; omega
    simp only [lhsSuffix] at ht
    obtain ⟨ots, more, rfl, hot, hmore, hmh⟩ := Touching.split_nb ht (lhsSuffix_end o)
      (by simp [SuffixOK, punctWord]) hh
    obtain ⟨dot, more₁, rfl, hdot, hm₁, hnmf⟩ := Touching.cons_one' (by simpa [punctWord] using hmore)
      (by simp [propertyName_ne_nil])
    obtain ⟨nm, rfl, hnm⟩ := Touching.propertyName hm₁
    simp only [Expr.afterOK] at ha
    obtain ⟨o', s₁, hit, he', hL⟩ := lhs_loop hE hA o he hHo hD (n + 1) acc s ots (dot :: nm :: rest)
      (by simpa [lhsHead] using hacc) hT hP (by simp [hs]) hl hot hn.left (head?_left hh) (by simp)
      (by rw [show (dot :: nm :: rest).map Token.seen = [dot, nm].map Token.seen ++ rest.map Token.seen from rfl,
          Expr.afterOK_seen o _ hn.right hmh]
          simpa [hdot, ← hnm] using ha)
    obtain ⟨u, r, rfl⟩ := List.exists_cons_of_ne_nil hr
    have hs₁ : s₁.rest = dot :: nm :: u :: r := hL.rest_eq
    have hl₁ : s₁.left = s₁.rest.length := by rw [hL.left_eq, hL.rest_eq]
    obtain ⟨sp', s₂, hstep, hL₂⟩ := lhsStep_member (pi := pi) (pa := pa) (start := start) (acc := o') hs₁ hl₁
      hdot hnm (hnmf nm rfl)
    refine ⟨.member sp' o' name, s₂, ?_, by simp [Expr.erase, he'], leaves_trans hL hL₂⟩
    rw [show n + lhsSteps (.member sp o name) = (n + 1) + lhsSteps o by simp [lhsSteps]; omega, hit,
      Parse.iterate_true hstep]
  | optMember sp o name =>
    simp only [Expr.wfAt, Bool.and_eq_true] at he
    have hHo : o.height ≤ H := by simp [Expr.height] at hH; omega
    simp only [lhsSuffix] at ht
    obtain ⟨ots, more, rfl, hot, hmore, hmh⟩ := Touching.split_nb ht (lhsSuffix_end o)
      (by simp [SuffixOK, punctWord]) hh
    obtain ⟨dot, more₁, rfl, hdot, hm₁, hnmf⟩ := Touching.cons_one' (by simpa [punctWord] using hmore)
      (by simp [propertyName_ne_nil])
    obtain ⟨nm, rfl, hnm⟩ := Touching.propertyName hm₁
    simp only [Expr.afterOK] at ha
    obtain ⟨o', s₁, hit, he', hL⟩ := lhs_loop hE hA o he.2 hHo hD (n + 1) acc s ots (dot :: nm :: rest)
      (by simpa [lhsHead] using hacc) hT hP (by simp [hs]) hl hot hn.left (head?_left hh) (by simp)
      (by rw [show (dot :: nm :: rest).map Token.seen = [dot, nm].map Token.seen ++ rest.map Token.seen from rfl,
          Expr.afterOK_seen o _ hn.right hmh]
          simpa [hdot, ← hnm] using ha)
    obtain ⟨u, r, rfl⟩ := List.exists_cons_of_ne_nil hr
    have hs₁ : s₁.rest = dot :: nm :: u :: r := hL.rest_eq
    have hl₁ : s₁.left = s₁.rest.length := by rw [hL.left_eq, hL.rest_eq]
    obtain ⟨sp', s₂, hstep, hL₂⟩ := lhsStep_optMember (pi := pi) (pa := pa) (start := start) (acc := o') hs₁ hl₁
      hdot hnm (hnmf nm rfl) (by rw [hL.target_eq, hT]; exact he.1)
    refine ⟨.optMember sp' o' name, s₂, ?_, by simp [Expr.erase, he'], leaves_trans hL hL₂⟩
    rw [show n + lhsSteps (.optMember sp o name) = (n + 1) + lhsSteps o by simp [lhsSteps]; omega, hit,
      Parse.iterate_true hstep]
  | index sp o i =>
    simp only [Expr.wfAt, Bool.and_eq_true] at he
    have hHo : o.height ≤ H := by simp [Expr.height] at hH; omega
    have hHi : i.height < H := by simp [Expr.height] at hH; omega
    simp only [lhsSuffix] at ht
    rw [List.append_assoc] at ht
    obtain ⟨ots, more, rfl, hot, hmore, hmh⟩ := Touching.split_nb ht (lhsSuffix_end o)
      (by simp [SuffixOK, punctWord]) hh
    obtain ⟨lb, its, rb, rfl, hlb, hits, hrb, hrbn⟩ := Touching.enclosed_nb (items := [i.words])
      (by simpa [enclose, separated] using hmore) (by simp [Expr.wordsEnd])
    simp only [separated] at hits
    simp only [Expr.afterOK, Bool.and_eq_true] at ha
    obtain ⟨o', s₁, hit, he', hL⟩ := lhs_loop hE hA o he.1 hHo
      (by simp only [Expr.blockDepth] at hD; omega) (n + 1) acc s ots (lb :: (its ++ rb :: rest))
      (by simpa [lhsHead] using hacc) hT hP (by simp [hs]) hl hot hn.left (head?_left hh) (by simp)
      (by rw [show (lb :: (its ++ rb :: rest)).map Token.seen =
            (lb :: (its ++ [rb])).map Token.seen ++ rest.map Token.seen by simp,
          Expr.afterOK_seen o _ hn.right hmh]
          simpa [hlb, hrb, hits.kinds, Expr.tokens] using ha.1)
    have hs₁ : s₁.rest = lb :: (its ++ rb :: rest) := hL.rest_eq
    have hl₁ : s₁.left = s₁.rest.length := by rw [hL.left_eq, hL.rest_eq]
    let s₁' : ParseState := { s₁ with rest := its ++ rb :: rest, left := s₁.left - 1, lastStop := lb.span.stop }
    have hE' : EndsExpr (rb :: rest) :=
      ⟨endsAssign_separator hrb (by simp [separators]), fun t ht => by
        simp at ht; subst ht; rw [hrb]; exact punct_ne (by decide)⟩
    obtain ⟨i', s₂, hpi, hei, hLi⟩ := hE i hHi
      (by simp only [Expr.blockDepth] at hD; omega) he.2 s₁' its (rb :: rest) (hL.target_eq.trans hT)
      (hL.probes_eq.trans hP) rfl
      (by simp [s₁', hl₁, hs₁]) hits (GtOK.sub (a := ots ++ [lb]) (c := [rb]) (by simpa using hn)) (by simp) hE'
      (by rw [seen_closer (fun _ => hrbn) hrb]; exact ha.2)
    have hs₂ : s₂.rest = rb :: rest := hLi.rest_eq
    refine ⟨.index ⟨start, rb.span.stop⟩ o' i', { s₂ with rest := rest, left := s₂.left - 1, lastStop := rb.span.stop },
      ?_, by simp [Expr.erase, he', hei], ?_⟩
    · rw [show n + lhsSteps (.index sp o i) = (n + 1) + lhsSteps o by simp [lhsSteps]; omega, hit,
        Parse.iterate_true (lhsStep_index hs₁ hlb hr hpi hs₂ hrb)]
    · exact leaves_trans hL (leaves_trans (leaves_advance hs₁ hl₁)
        (leaves_trans hLi (leaves_advance hs₂ (by rw [hLi.left_eq, hs₂]))))
  | optIndex sp o i =>
    simp only [Expr.wfAt, Bool.and_eq_true] at he
    have hHo : o.height ≤ H := by simp [Expr.height] at hH; omega
    have hHi : i.height < H := by simp [Expr.height] at hH; omega
    simp only [lhsSuffix] at ht
    rw [List.append_assoc] at ht
    obtain ⟨ots, more, rfl, hot, hmore, hmh⟩ := Touching.split_nb ht (lhsSuffix_end o)
      (by simp [SuffixOK, punctWord]) hh
    obtain ⟨dot, more₁, rfl, hdot, hm₁, -⟩ := Touching.cons_one' (by simpa [punctWord] using hmore)
      (by simp)
    obtain ⟨lb, its, rb, rfl, hlb, hits, hrb, hrbn⟩ := Touching.enclosed_nb (items := [i.words])
      (by simpa [enclose, separated] using hm₁) (by simp [Expr.wordsEnd])
    simp only [separated] at hits
    simp only [Expr.afterOK, Bool.and_eq_true] at ha
    obtain ⟨o', s₁, hit, he', hL⟩ := lhs_loop hE hA o he.2.1 hHo
      (by simp only [Expr.blockDepth] at hD; omega) (n + 1) acc s ots
      (dot :: lb :: (its ++ rb :: rest))
      (by simpa [lhsHead] using hacc) hT hP (by simp [hs]) hl hot
      hn.left (head?_left hh) (by simp)
      (by rw [show (dot :: lb :: (its ++ rb :: rest)).map Token.seen =
            (dot :: lb :: (its ++ [rb])).map Token.seen ++ rest.map Token.seen by simp,
          Expr.afterOK_seen o _ hn.right hmh]
          simpa [hdot, hlb, hrb, hits.kinds, Expr.tokens] using ha.1)
    have hs₁ : s₁.rest = dot :: lb :: (its ++ rb :: rest) := hL.rest_eq
    have hl₁ : s₁.left = s₁.rest.length := by rw [hL.left_eq, hL.rest_eq]
    let s₀ := past s₁ dot (lb :: (its ++ rb :: rest))
    have hl₀ : s₀.left = s₀.rest.length := by simp [s₀, hl₁, hs₁]
    let s₁' := past s₀ lb (its ++ rb :: rest)
    have hE' : EndsExpr (rb :: rest) :=
      ⟨endsAssign_separator hrb (by simp [separators]), fun t ht => by
        simp at ht; subst ht; rw [hrb]; exact punct_ne (by decide)⟩
    obtain ⟨i', s₂, hpi, hei, hLi⟩ := hE i hHi
      (by simp only [Expr.blockDepth] at hD; omega) he.2.2 s₁' its (rb :: rest)
      (hL.target_eq.trans hT) (hL.probes_eq.trans hP) rfl (by simp [s₁', s₀, hl₁, hs₁]) hits
      (GtOK.sub (a := ots ++ [dot, lb]) (c := [rb]) (by simpa using hn)) (by simp) hE'
      (by rw [seen_closer (fun _ => hrbn) hrb]; exact ha.2)
    have hs₂ : s₂.rest = rb :: rest := hLi.rest_eq
    refine ⟨.optIndex ⟨start, rb.span.stop⟩ o' i',
      { s₂ with rest := rest, left := s₂.left - 1, lastStop := rb.span.stop },
      ?_, by simp [Expr.erase, he', hei], ?_⟩
    · rw [show n + lhsSteps (.optIndex sp o i) = (n + 1) + lhsSteps o by
        simp [lhsSteps]; omega, hit,
        Parse.iterate_true (lhsStep_optIndex hs₁ hdot hlb hr
          (by rw [hL.target_eq, hT]; exact he.1) hpi hs₂ hrb)]
    · exact leaves_trans hL (leaves_trans (leaves_advance hs₁ hl₁)
        (leaves_trans (leaves_advance (s := s₀) rfl hl₀)
          (leaves_trans hLi (leaves_advance hs₂ (by rw [hLi.left_eq, hs₂])))))
  | call sp o args =>
    simp only [Expr.wfAt, Bool.and_eq_true] at he
    have hHo : o.height ≤ H := by simp [Expr.height] at hH; omega
    have hHa : Expr.heightOf args < H := by simp [Expr.height] at hH; omega
    simp only [lhsSuffix] at ht
    rw [List.append_assoc] at ht
    obtain ⟨ots, ats, rfl, hot, hbats⟩ := Touching.append_split ht
    obtain ⟨hbreak, hats⟩ := Touching.after_callBreak hbats
    obtain ⟨lp, its, rp, rfl, hlp, _, _⟩ := Touching.enclosed (by simpa [enclose] using hats)
    simp only [Expr.afterOK, Bool.and_eq_true] at ha
    obtain ⟨hao, hargs⟩ := ha
    obtain ⟨o', s₁, hit, he', hL⟩ := lhs_loop hE hA o he.1 hHo
      (by simp only [Expr.blockDepth] at hD; omega) (n + 1) acc s ots (lp :: (its ++ [rp]) ++ rest)
      (by simpa [lhsHead] using hacc) hT hP (by simp [hs]) hl hot hn.left (head?_left hh) (by simp)
      (by rw [List.map_append, Expr.afterOK_seen o _ hn.right (fun y hy h => absurd (by simp at hy; subst hy; exact hlp) h),
          hats.kinds]; exact hao)
    have hs₁ : s₁.rest = lp :: (its ++ [rp] ++ rest) := by simpa using hL.rest_eq
    have hl₁ : s₁.left = s₁.rest.length := by rw [hL.left_eq, hL.rest_eq]
    obtain ⟨args', s₂, hpa, hea, hLa⟩ := hA args hHa
      (by simp only [Expr.blockDepth] at hD; omega) he.2 s₁ (lp :: (its ++ [rp])) rest (hL.target_eq.trans hT)
      (hL.probes_eq.trans hP)
      hL.rest_eq hl₁ hats hn.right hr hargs
    have hasync : ∀ sp', o' = .ident sp' "async" → lp.newlineBefore = true := by
      intro sp' ho'
      subst ho'
      obtain ⟨sp₀, rfl⟩ : ∃ sp₀, o = .ident sp₀ "async" := by
        cases o <;> simp [Expr.erase] at he'
        exact ⟨_, by rw [he']⟩
      exact hbreak sp₀ rfl lp (by simp)
    refine ⟨.call ⟨start, s₂.lastStop⟩ o' args', s₂, ?_, by simp [Expr.erase, he', hea], leaves_trans hL hLa⟩
    rw [show n + lhsSteps (.call sp o args) = (n + 1) + lhsSteps o by simp [lhsSteps]; omega, hit,
      Parse.iterate_true (lhsStep_call hs₁ hlp hpa hasync)]
  | _ =>
    simp [lhsSuffix, Touching] at ht; subst ht
    exact ⟨acc, s, by simp [lhsSteps], by simpa [lhsHead] using hacc,
      Leaves.refl (by simpa using hs) (by simp [hl, hs])⟩


/-- The first token of an expression. -/
theorem Touching.head {ts : List Token} {e : Expr} (h : Touching ts e.words) :
    ∃ x ts', ts = x :: ts' ∧ startsExpr x.kind = true := by
  obtain ⟨k, hk, hs⟩ := Expr.first e
  have hk' : (ts.map (·.kind)).head? = some k := by rw [h.kinds]; exact hk
  cases ts with
  | nil => simp at hk'
  | cons x ts' => simp at hk'; exact ⟨x, ts', rfl, hk' ▸ hs⟩

/-- A chain of members, indices and calls. -/
theorem parseLeftHandSide_reads {T : Edition} (f : Nat) (e : Expr) (he : e.wfAt T .lhs = true)
    (hPrimary : ReadsE T (Parse.parsePrimary blk f) (lhsHead e) (fun _ => True))
    (hE : ∀ x : Expr, x.height < e.height → x.blockDepth ≤ e.blockDepth → x.wfAt T .assign = true →
      ReadsE T (Parse.parseExpression blk f) x EndsExpr)
    (hA : ∀ args : List Expr, Expr.heightOf args < e.height → Expr.blockDepthOf args ≤ e.blockDepth →
      Expr.allWF T args = true →
      ArgsRead T (Parse.parseArguments blk f) args) :
    ReadsE T (Parse.parseLeftHandSide blk (f + 1)) e EndsLhs := by
  intro s ts rest hT hP hs hl ht hn hr hends ha
  rw [words_lhs] at ht
  obtain ⟨hts, sts, rfl, hht, hst, hsth⟩ := Touching.split_end ht (Expr.wordsEnd _) (lhsSuffix_ok e)
  obtain ⟨x, hts', rfl, _⟩ := Touching.head hht
  have hs' : s.rest = x :: (hts' ++ sts ++ rest) := by simpa using hs
  obtain ⟨h', s₁, hp, heh, hL⟩ := hPrimary s (x :: hts') (sts ++ rest) hT hP (by simp [hs]) hl hht
    hn.left (by simp [hr]) trivial
    (by dsimp only; rw [List.map_append, Expr.afterOK_seen _ _ hn.right hsth, hst.kinds]
        exact afterOK_lhsHead e _ ha)
  have hl₁ : s₁.left = s₁.rest.length := by rw [hL.left_eq, hL.rest_eq]
  obtain ⟨u, r, rfl⟩ := List.exists_cons_of_ne_nil hr
  have hsteps : lhsSteps e ≤ sts.length := by
    have h1 := lhsSteps_le e
    have h2 : sts.length = (lhsSuffix e).flatten.length := by rw [← hst.kinds, List.length_map]
    omega
  obtain ⟨k, hk⟩ : ∃ k, 10 * (s.left + 1) = (k + 1) + lhsSteps e :=
    ⟨10 * (s.left + 1) - 1 - lhsSteps e, by rw [hl, hs']; simp; omega⟩
  obtain ⟨e', s₂, hit, he', hL₂⟩ := lhs_loop (pi := Parse.parseExpression blk f) (pa := Parse.parseArguments blk f)
    (start := x.span.start) (H := e.height) hE hA e he (Nat.le_refl _) (Nat.le_refl _)
    (k + 1) h' s₁ sts (u :: r) heh
    (hL.target_eq.trans hT) (hL.probes_eq.trans hP) hL.rest_eq hl₁ hst hn.right hsth (by simp) ha
  refine ⟨e', s₂, ?_, he', leaves_trans hL hL₂⟩
  simp only [Parse.parseLeftHandSide]
  rw [Parse.bind_eq (Parse.peek_eq hs'), Parse.bind_eq (Parse.budget_eq _), Parse.bind_eq hp, hk, hit,
    Parse.iterate_false (lhsStep_stop hL₂.rest_eq hends)]

/-! ### Postfix and unary operators -/

theorem Expr.isSimpleTarget_erase : ∀ e : Expr, e.erase.isSimpleTarget = e.isSimpleTarget
  | .paren _ i => by simp [Expr.erase, Expr.isSimpleTarget, Expr.isSimpleTarget_erase i]
  | .ident .. | .member .. | .index .. => by simp [Expr.erase, Expr.isSimpleTarget]
  | .regexp .. | .number .. | .bigint .. | .string .. | .bool .. | .null _ | .this _ | .array .. | .object .. | .call .. | .optMember .. | .optIndex ..
  | .unary .. | .prefix .. | .postfix .. | .binary .. | .cond .. | .assign .. | .arrow .. | .arrowBlock .. | .asConst ..
  | .satisfies .. | .new .. | .spread .. => by
    simp [Expr.erase, Expr.isSimpleTarget]

theorem isSimpleTarget_of_erase {e e' : Expr} (h : e'.erase = e.erase) : e'.isSimpleTarget = e.isSimpleTarget := by
  rw [← Expr.isSimpleTarget_erase e', h, Expr.isSimpleTarget_erase]

theorem updateOp_symbol {t : Token} {op : UpdateOp} (h : t.kind = .punct op.symbol) :
    Parse.updateOp? t = some op := by
  cases op <;> simp [Parse.updateOp?, Token.isPunct, h, UpdateOp.symbol]

/-- A token that can start a primary expression. -/
def startsPrimary : TokenKind → Bool
  | .regexp .. => true
  | .ident _ | .number _ | .bigint _ | .string _ => true
  | .keyword w => w == "true" || w == "false" || w == "null" || w == "this" || w == "new"
  | .punct p => p == "(" || p == "[" || p == "{"
  | .eof => false

theorem Expr.firstPrimary {T : Edition} (e : Expr) (h : e.wfAt T .primary = true) :
    ∃ k, e.tokens.head? = some k ∧ startsPrimary k = true := by
  cases e <;> simp [Expr.wfAt] at h <;>
    simp [Expr.tokens, Expr.words, identWord, keywordWord, punctWord, enclose, startsPrimary]

theorem tokens_lhs (e : Expr) : e.tokens = (lhsHead e).tokens ++ (lhsSuffix e).flatten := by
  simp [Expr.tokens]
  conv => lhs; rw [words_lhs]
  simp

theorem head_append_of {a b : List TokenKind} {k : TokenKind} (h : a.head? = some k) : (a ++ b).head? = some k := by
  cases a with
  | nil => simp at h
  | cons x a => simpa using h

theorem Expr.firstLhs {T : Edition} (e : Expr) (h : e.wfAt T .lhs = true) :
    ∃ k, e.tokens.head? = some k ∧ startsPrimary k = true := by
  obtain ⟨k, hk, hs⟩ := Expr.firstPrimary (lhsHead e) (wf_lhsHead e h)
  exact ⟨k, by rw [tokens_lhs]; exact head_append_of hk, hs⟩

theorem wfAt_postfix_eq {T : Edition} {e : Expr} (h : ∀ sp op arg, e ≠ .postfix sp op arg) :
    e.wfAt T .postfix = e.wfAt T .lhs := by
  cases e <;> simp_all [Expr.wfAt]

theorem wfAt_unary_eq {T : Edition} {e : Expr} (h₁ : ∀ sp op arg, e ≠ .unary sp op arg)
    (h₂ : ∀ sp op arg, e ≠ .prefix sp op arg) : e.wfAt T .unary = e.wfAt T .postfix := by
  cases e <;> simp_all [Expr.wfAt]

theorem Expr.firstPostfix {T : Edition} (e : Expr) (h : e.wfAt T .postfix = true) :
    ∃ k, e.tokens.head? = some k ∧ startsPrimary k = true := by
  by_cases hp : ∃ sp op arg, e = .postfix sp op arg
  · obtain ⟨sp, op, arg, rfl⟩ := hp
    simp only [Expr.wfAt, Bool.and_eq_true] at h
    obtain ⟨k, hk, hs⟩ := Expr.firstLhs arg h.1
    exact ⟨k, by simp only [Expr.tokens, Expr.words, List.flatten_append]; exact head_append_of hk, hs⟩
  · exact Expr.firstLhs e (by rw [← wfAt_postfix_eq (fun sp op arg h' => hp ⟨sp, op, arg, h'⟩)]; exact h)

theorem unaryOp_none {t : Token} (h : startsPrimary t.kind = true) : Parse.unaryOp? t = none := by
  unfold Parse.unaryOp?; split <;> simp_all [startsPrimary]

theorem updateOp_none {t : Token} (h : startsPrimary t.kind = true) : Parse.updateOp? t = none := by
  have h1 : t.kind ≠ .punct "++" := fun e => by rw [e] at h; simp [startsPrimary] at h
  have h2 : t.kind ≠ .punct "--" := fun e => by rw [e] at h; simp [startsPrimary] at h
  simp [Parse.updateOp?, Token.isPunct, h1, h2]

theorem unaryOp_symbol (op : UnaryOp) : ∃ k, symbol op.symbol = [k] ∧ ∀ t : Token, t.kind = k →
    Parse.unaryOp? t = some op := by
  cases op
  · exact ⟨.punct "!", by simp [symbol, UnaryOp.symbol, Lex.reservedWords, punctWord],
      fun t h => by simp [Parse.unaryOp?, h]⟩
  · exact ⟨.punct "-", by simp [symbol, UnaryOp.symbol, Lex.reservedWords, punctWord],
      fun t h => by simp [Parse.unaryOp?, h]⟩
  · exact ⟨.punct "+", by simp [symbol, UnaryOp.symbol, Lex.reservedWords, punctWord],
      fun t h => by simp [Parse.unaryOp?, h]⟩
  · exact ⟨.punct "~", by simp [symbol, UnaryOp.symbol, Lex.reservedWords, punctWord],
      fun t h => by simp [Parse.unaryOp?, h]⟩
  · exact ⟨.keyword "typeof", by simp [symbol, UnaryOp.symbol, Lex.reservedWords, keywordWord],
      fun t h => by simp [Parse.unaryOp?, h]⟩
  · exact ⟨.keyword "void", by simp [symbol, UnaryOp.symbol, Lex.reservedWords, keywordWord],
      fun t h => by simp [Parse.unaryOp?, h]⟩

/-- A postfix `++` or `--`, or what `parseLeftHandSide` reads. -/
theorem parsePostfix_reads {T : Edition} (f : Nat) (e : Expr) (he : e.wfAt T .postfix = true)
    (hL : ∀ x : Expr, x.height ≤ e.height → x.blockDepth ≤ e.blockDepth → x.wfAt T .lhs = true →
      ReadsE T (Parse.parseLeftHandSide blk f) x EndsLhs) :
    ReadsE T (Parse.parsePostfix blk (f + 1)) e EndsPostfix := by
  intro s ts rest hT hP hs hl ht hn hr hends ha
  obtain ⟨x, ts', rfl, _⟩ := Touching.head ht
  have hs' : s.rest = x :: (ts' ++ rest) := by simpa using hs
  by_cases hp : ∃ sp op arg, e = .postfix sp op arg
  · obtain ⟨sp, op, arg, rfl⟩ := hp
    simp only [Expr.wfAt, Bool.and_eq_true] at he
    obtain ⟨ats, ots, hsplit, hat, hot, hof⟩ := Touching.junction (ws₂ := [])
      (by simpa [Expr.words] using ht) (Expr.wordsEnd arg) (by cases op <;> simp [punctWord, UpdateOp.symbol])
    obtain ⟨o, ots', rfl, hok, hot'⟩ := Touching.cons_one (by simpa [punctWord] using hot)
    simp [Touching] at hot'; subst hot'
    have hs₀ : s.rest = ats ++ o :: rest := by rw [hs, hsplit]; simp
    have hno : o.newlineBefore = false := hof o rfl
    have hEnd : EndsLhs (o :: rest) := fun t ht => by
      simp at ht; subst ht; rw [hok]; cases op <;> simp [UpdateOp.symbol]
    obtain ⟨arg', s₁, hpa, hea, hL₁⟩ := hL arg (by simp [Expr.height]) (Nat.le_refl _) he.1 s ats (o :: rest) hT hP hs₀ hl hat
      (GtOK.left (b := [o]) (hsplit ▸ hn)) (by simp) hEnd (by simpa [Expr.afterOK, Token.seen, hok, hno] using ha)
    have hs₁ : s₁.rest = o :: rest := hL₁.rest_eq
    have hl₁ : s₁.left = s₁.rest.length := by rw [hL₁.left_eq, hL₁.rest_eq]
    have hsim : arg'.isSimpleTarget = true := by rw [isSimpleTarget_of_erase hea]; exact he.2
    refine ⟨.postfix ⟨x.span.start, o.span.stop⟩ op arg',
      { s₁ with rest := rest, left := s₁.left - 1, lastStop := o.span.stop }, ?_, by simp [Expr.erase, hea],
      leaves_trans hL₁ (leaves_advance hs₁ hl₁)⟩
    simp only [Parse.parsePostfix]
    rw [Parse.bind_eq (Parse.peek_eq hs'), Parse.bind_eq hpa, Parse.bind_eq (Parse.peek_eq hs₁),
      updateOp_symbol hok]
    simp only [hno, hsim, Bool.false_eq_true, ↓reduceIte, Parse.pure_bind]
    rw [Parse.bind_eq (Parse.discard_eq (Parse.advance_cons hs₁ hr)), Parse.bind_eq (Parse.spanFrom_eq _ _)]
    rfl
  · have he' : e.wfAt T .lhs = true := by
      rw [← wfAt_postfix_eq (fun sp op arg h' => hp ⟨sp, op, arg, h'⟩)]; exact he
    obtain ⟨arg', s₁, hpa, hea, hL₁⟩ := hL e (Nat.le_refl _) (Nat.le_refl _) he' s (x :: ts') rest hT hP hs hl ht hn hr hends.1 ha
    obtain ⟨u, r, rfl⟩ := List.exists_cons_of_ne_nil hr
    have hs₁ : s₁.rest = u :: r := hL₁.rest_eq
    refine ⟨arg', s₁, ?_, hea, hL₁⟩
    simp only [Parse.parsePostfix]
    rw [Parse.bind_eq (Parse.peek_eq hs'), Parse.bind_eq hpa, Parse.bind_eq (Parse.peek_eq hs₁)]
    by_cases hu : u.kind = .punct "++" ∨ u.kind = .punct "--"
    · have hnl := hends.2 u rfl hu
      rcases hu with hu | hu
      · rw [updateOp_symbol (op := .increment) (by simpa [UpdateOp.symbol] using hu)]
        simp [hnl, pure, EStateM.pure]
      · rw [updateOp_symbol (op := .decrement) (by simpa [UpdateOp.symbol] using hu)]
        simp [hnl, pure, EStateM.pure]
    · simp at hu
      simp [Parse.updateOp?, Token.isPunct, hu, pure, EStateM.pure]

/-- A unary or prefix operator, or what `parsePostfix` reads. -/
theorem parseUnary_reads {T : Edition} (f : Nat) (e : Expr) (he : e.wfAt T .unary = true)
    (hU : ∀ x : Expr, x.height < e.height → x.blockDepth ≤ e.blockDepth → x.wfAt T .unary = true →
      ReadsE T (Parse.parseUnary blk f) x EndsPostfix)
    (hL : ∀ x : Expr, x.height < e.height → x.blockDepth ≤ e.blockDepth → x.wfAt T .lhs = true →
      ReadsE T (Parse.parseLeftHandSide blk f) x EndsLhs)
    (hPost : e.wfAt T .postfix = true → ReadsE T (Parse.parsePostfix blk f) e EndsPostfix) :
    ReadsE T (Parse.parseUnary blk (f + 1)) e EndsPostfix := by
  intro s ts rest hT hP hs hl ht hn hr hends ha
  by_cases hu : ∃ sp op arg, e = .unary sp op arg
  · obtain ⟨sp, op, arg, rfl⟩ := hu
    simp only [Expr.wfAt] at he
    obtain ⟨k, hk, hop⟩ := unaryOp_symbol op
    obtain ⟨o, ats, rfl, hok, hat⟩ := Touching.cons_one (by simpa [Expr.words, hk] using ht)
    have hs' : s.rest = o :: (ats ++ rest) := by simpa using hs
    let s₁ : ParseState := { s with rest := ats ++ rest, left := s.left - 1, lastStop := o.span.stop }
    obtain ⟨arg', s₂, hpa, hea, hL₂⟩ := hU arg (by simp [Expr.height]) (Nat.le_refl _) he s₁ ats rest hT hP rfl
      (by simp [s₁, hl, hs']) hat hn.tail hr hends
      (by simpa [Expr.afterOK] using ha)
    refine ⟨.unary ⟨o.span.start, s₂.lastStop⟩ op arg', s₂, ?_, by simp [Expr.erase, hea],
      leaves_trans (leaves_advance hs' hl) hL₂⟩
    simp only [Parse.parseUnary]
    rw [Parse.bind_eq (Parse.peek_eq hs'), hop o hok]
    dsimp only
    rw [Parse.bind_eq (Parse.discard_eq (Parse.advance_cons hs' (by simp [hr]))), Parse.bind_eq hpa,
      Parse.bind_eq (Parse.spanFrom_eq _ _)]
    rfl
  by_cases hpr : ∃ sp op arg, e = .prefix sp op arg
  · obtain ⟨sp, op, arg, rfl⟩ := hpr
    simp only [Expr.wfAt, Bool.and_eq_true] at he
    obtain ⟨o, ats, rfl, hok, hat⟩ := Touching.cons_one (by simpa [Expr.words, punctWord] using ht)
    have hs' : s.rest = o :: (ats ++ rest) := by simpa using hs
    let s₁ : ParseState := { s with rest := ats ++ rest, left := s.left - 1, lastStop := o.span.stop }
    obtain ⟨arg', s₂, hpa, hea, hL₂⟩ := hL arg (by simp [Expr.height]) (Nat.le_refl _) he.1 s₁ ats rest hT hP rfl
      (by simp [s₁, hl, hs']) hat hn.tail hr hends.1
      (by simpa [Expr.afterOK] using ha)
    have hsim : arg'.isSimpleTarget = true := by rw [isSimpleTarget_of_erase hea]; exact he.2
    have hnone : Parse.unaryOp? o = none := by
      cases op <;> simp [Parse.unaryOp?, hok, UpdateOp.symbol]
    refine ⟨.prefix ⟨o.span.start, s₂.lastStop⟩ op arg', s₂, ?_, by simp [Expr.erase, hea],
      leaves_trans (leaves_advance hs' hl) hL₂⟩
    simp only [Parse.parseUnary]
    rw [Parse.bind_eq (Parse.peek_eq hs'), hnone, updateOp_symbol hok]
    simp only [Parse.pure_bind]
    rw [Parse.bind_eq (Parse.discard_eq (Parse.advance_cons hs' (by simp [hr]))), Parse.bind_eq hpa]
    simp only [hsim, ↓reduceIte, Parse.pure_bind]
    rw [Parse.bind_eq (Parse.spanFrom_eq _ _)]
    rfl
  · have he' : e.wfAt T .postfix = true := by
      rw [← wfAt_unary_eq (fun sp op arg h' => hu ⟨sp, op, arg, h'⟩)
        (fun sp op arg h' => hpr ⟨sp, op, arg, h'⟩)]; exact he
    obtain ⟨k, hk, hsk⟩ := Expr.firstPostfix e he'
    obtain ⟨x, ts', rfl, hxk⟩ : ∃ x ts', ts = x :: ts' ∧ x.kind = k := by
      have hk' : (ts.map (·.kind)).head? = some k := by rw [ht.kinds]; exact hk
      cases ts with
      | nil => simp at hk'
      | cons x ts' => simp at hk'; exact ⟨x, ts', rfl, hk'⟩
    have hs' : s.rest = x :: (ts' ++ rest) := by simpa using hs
    obtain ⟨e', s', hp, hee, hL'⟩ := hPost he' s (x :: ts') rest hT hP hs hl ht hn hr hends ha
    refine ⟨e', s', ?_, hee, hL'⟩
    simp only [Parse.parseUnary]
    rw [Parse.bind_eq (Parse.peek_eq hs'), unaryOp_none (hxk ▸ hsk), updateOp_none (hxk ▸ hsk)]
    exact hp

/-! ### Binary operators -/

theorem BinOp.beq_eq (a b : BinOp) : (a == b) = decide (a = b) := by
  cases a <;> cases b <;> rfl

instance : LawfulBEq BinOp where
  eq_of_beq {a b} h := by rw [BinOp.beq_eq] at h; exact of_decide_eq_true h
  rfl {a} := by rw [BinOp.beq_eq]; exact decide_eq_true rfl

/-- The operand that a chain of binary operators starts with. -/
def binHead : Expr → Expr
  | .binary _ _ l _ | .asConst _ l | .satisfies _ l _ => binHead l
  | e => e

/-- The words of the operators and right operands of a chain, after its head. -/
def binSuffix : Expr → List Word
  | .binary _ op l r => binSuffix l ++ symbol op.symbol :: r.words
  | .asConst _ l => binSuffix l ++ [identWord "as", keywordWord "const"]
  | .satisfies _ l t => binSuffix l ++ identWord "satisfies" :: t.words
  | _ => []

theorem binSuffix_end : ∀ e : Expr, binSuffix e = [] ∨ WordsEnd (binSuffix e)
  | .binary _ _ _ r => by
    simp only [binSuffix]; right; exact WordsEnd.append (WordsEnd.cons (Expr.wordsEnd r))
  | .asConst _ _ => by
    simp only [binSuffix]; right
    exact WordsEnd.append (WordsEnd.cons (WordsEnd.single (by simp [keywordWord])))
  | .satisfies _ _ t => by
    simp only [binSuffix]; right
    exact WordsEnd.append (WordsEnd.of_no_nil (by simp [identWord]) (TypeExpr.no_lineBreak t))
  | .regexp .. | .ident .. | .number .. | .bigint .. | .string .. | .bool .. | .null _ | .this _ | .array ..
  | .object .. | .paren .. | .unary .. | .prefix .. | .postfix .. | .member .. | .optMember .. | .index ..
  | .optIndex .. | .call .. | .cond .. | .assign ..
  | .arrow .. | .arrowBlock .. | .new .. | .spread .. => by simp [binSuffix]

theorem binSuffix_ok : ∀ e : Expr, SuffixOK (binSuffix e)
  | .binary _ op l _ => by
    simp only [binSuffix]
    refine SuffixOK.append (binSuffix_ok l) (binSuffix_end l) ?_
    intro w hw h
    simp at hw; subst hw
    exact absurd h (symbol_ne _ (by cases op <;> decide))
  | .asConst _ l => by
    simp only [binSuffix]
    exact SuffixOK.append (binSuffix_ok l) (binSuffix_end l) (by simp [SuffixOK, identWord])
  | .satisfies _ l _ => by
    simp only [binSuffix]
    exact SuffixOK.append (binSuffix_ok l) (binSuffix_end l) (by simp [SuffixOK, identWord])
  | .regexp .. | .ident .. | .number .. | .bigint .. | .string .. | .bool .. | .null _ | .this _ | .array ..
  | .object .. | .paren .. | .unary .. | .prefix .. | .postfix .. | .member .. | .optMember .. | .index ..
  | .optIndex .. | .call .. | .cond .. | .assign ..
  | .arrow .. | .arrowBlock .. | .new .. | .spread .. => by simp [binSuffix, SuffixOK]

/-- The number of operators of a chain. -/
def binSteps : Expr → Nat
  | .binary _ _ l _ | .asConst _ l | .satisfies _ l _ => binSteps l + 1
  | _ => 0

/-- What may follow the last right operand of a chain. -/
def NextOp : Expr → List Token → Prop
  | .binary _ op _ _, rest => EndsBin (rhsPrec op) rest
  | _, _ => True

theorem words_bin (e : Expr) : e.words = (binHead e).words ++ binSuffix e := by
  cases e with
  | binary _ op l r => simp [binHead, binSuffix, Expr.words, words_bin l]
  | asConst _ l => simp [binHead, binSuffix, Expr.words, words_bin l]
  | satisfies _ l t => simp [binHead, binSuffix, Expr.words, words_bin l]
  | _ => simp [binHead, binSuffix]

theorem wf_binHead {T : Edition} {m : Nat} (e : Expr) (h : e.wfAt T (.bin m) = true) :
    (binHead e).wfAt T .unary = true := by
  cases e with
  | binary _ op l r =>
    simp only [Expr.wfAt, Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨⟨⟨_, _⟩, hl⟩, _⟩, _⟩, _⟩, _⟩ := h
    simpa [binHead] using wf_binHead l hl
  | asConst _ l =>
    simp only [Expr.wfAt, Bool.and_eq_true] at h
    simpa [binHead] using wf_binHead l h.1.2
  | satisfies _ l t =>
    simp only [Expr.wfAt, Bool.and_eq_true] at h
    simpa [binHead] using wf_binHead l h.1.1.2
  | _ => simp_all [binHead, Expr.wfAt]

theorem afterOK_binHead (e : Expr) (after : List (TokenKind × Bool)) (h : e.afterOK after = true) :
    (binHead e).afterOK (sameLine (binSuffix e).flatten ++ after) = true := by
  cases e with
  | binary _ op l r =>
    simp only [Expr.afterOK, Bool.and_eq_true] at h
    simpa [binHead, binSuffix, Expr.tokens] using afterOK_binHead l _ h.1.2
  | asConst _ l =>
    simp only [Expr.afterOK] at h
    simpa [binHead, binSuffix, identWord, keywordWord] using afterOK_binHead l _ h
  | satisfies _ l t =>
    simp only [Expr.afterOK] at h
    simpa [binHead, binSuffix, identWord, TypeExpr.tokens] using afterOK_binHead l _ h
  | _ => simpa [binHead, binSuffix] using h

theorem height_binHead (e : Expr) : (binHead e).height ≤ e.height := by
  cases e with
  | binary _ op l r => have := height_binHead l; simp [binHead, Expr.height]; omega
  | asConst _ l => have := height_binHead l; simp [binHead, Expr.height]; omega
  | satisfies _ l t => have := height_binHead l; simp [binHead, Expr.height]; omega
  | _ => simp [binHead]

theorem binSteps_le (e : Expr) : binSteps e ≤ (binSuffix e).flatten.length := by
  cases e with
  | binary _ op l r =>
    have := binSteps_le l
    obtain ⟨k, ks, hk, _⟩ := binOp_head op
    simp [binSteps, binSuffix, hk] at this ⊢; omega
  | asConst _ l =>
    have := binSteps_le l
    simp [binSteps, binSuffix, identWord, keywordWord] at this ⊢; omega
  | satisfies _ l t =>
    have := binSteps_le l
    simp [binSteps, binSuffix, identWord] at this ⊢; omega
  | _ => simp [binSteps]

/-- The tokens after the head of a chain start with an operator, if there are any. -/
theorem binSuffix_first : ∀ e : Expr, (binSuffix e).flatten = [] ∨
    ∃ k ks, (binSuffix e).flatten = k :: ks ∧ stopsPostfix k = true
  | .binary _ op l r => by
    rcases binSuffix_first l with h | ⟨k, ks, h, hk⟩
    · obtain ⟨k, ks, hs, hk⟩ := binOp_head op
      exact .inr ⟨k, ks ++ r.words.flatten, by simp [binSuffix, h, hs], hk⟩
    · exact .inr ⟨k, ks ++ (symbol op.symbol ++ r.words.flatten), by simp [binSuffix, h], hk⟩
  | .asConst _ l => by
    rcases binSuffix_first l with h | ⟨k, ks, h, hk⟩
    · exact .inr ⟨.ident "as", [.keyword "const"], by simp [binSuffix, h, identWord, keywordWord], rfl⟩
    · exact .inr ⟨k, ks ++ [.ident "as", .keyword "const"], by simp [binSuffix, h, identWord, keywordWord], hk⟩
  | .satisfies _ l t => by
    rcases binSuffix_first l with h | ⟨k, ks, h, hk⟩
    · exact .inr ⟨.ident "satisfies", t.words.flatten, by simp [binSuffix, h, identWord], rfl⟩
    · exact .inr ⟨k, ks ++ (.ident "satisfies" :: t.words.flatten), by simp [binSuffix, h, identWord], hk⟩
  | .regexp .. | .ident .. | .number .. | .bigint .. | .string .. | .bool .. | .null _ | .this _ | .array .. | .object ..
  | .paren .. | .member .. | .optMember .. | .index .. | .optIndex .. | .call .. | .unary .. | .prefix .. | .postfix ..
  | .cond .. | .assign .. | .arrow .. | .arrowBlock .. | .new .. | .spread .. => .inl (by simp [binSuffix])

theorem Expr.isLogical_erase (e : Expr) : e.erase.isLogical = e.isLogical := by
  cases e with
  | binary _ op l r => cases op <;> simp [Expr.erase, Expr.isLogical]
  | _ => simp [Expr.erase, Expr.isLogical]

theorem Expr.isCoalesce_erase (e : Expr) : e.erase.isCoalesce = e.isCoalesce := by
  cases e with
  | binary _ op l r => cases op <;> simp [Expr.erase, Expr.isCoalesce]
  | _ => simp [Expr.erase, Expr.isCoalesce]

theorem isLogical_of_erase {e e' : Expr} (h : e'.erase = e.erase) : e'.isLogical = e.isLogical := by
  rw [← Expr.isLogical_erase e', h, Expr.isLogical_erase]

theorem isCoalesce_of_erase {e e' : Expr} (h : e'.erase = e.erase) : e'.isCoalesce = e.isCoalesce := by
  rw [← Expr.isCoalesce_erase e', h, Expr.isCoalesce_erase]

theorem notUnary_of_erase {e e' : Expr} (h : e'.erase = e.erase) (he : ∀ sp o x, e ≠ .unary sp o x) :
    ∀ sp o x, e' ≠ .unary sp o x := by
  rintro sp o x rfl
  cases e <;> simp [Expr.erase] at h
  exact he _ _ _ rfl

/-- `**` binds tighter than every other operator. -/
theorem precedence_lt_exp {op : BinOp} (h : op ≠ .exp) : op.precedence < BinOp.exp.precedence := by
  cases op <;> simp_all [BinOp.precedence]

/-- The loop stops before an operator that binds less tightly than `m`. -/
theorem binStep_stop {pr : Nat → ParseM Expr} {pt : ParseM TypeExpr} {start : Pos} {m : Nat} {acc : Expr}
    {s : ParseState} (h : EndsBin m s.rest) (hr : s.rest ≠ []) :
    Parse.binaryStep pr pt start m acc s = .ok (acc, false) s := by
  obtain ⟨o, ho, hp⟩ := h.2.1 s rfl
  obtain ⟨u, r, hur⟩ := List.exists_cons_of_ne_nil hr
  simp only [Parse.binaryStep]
  rw [Parse.bind_eq ho]
  rcases o with _ | ⟨op, w⟩
  · have hnt := h.2.2 u (by simp [hur])
    simp only [Parse.typeOperatorStep]
    rw [Parse.bind_eq (Parse.peek_eq hur)]
    by_cases ht : Parse.isTypeOperator u = true
    · simp [ht, hnt ht, pure, EStateM.pure]
    · simp [ht, pure, EStateM.pure]
  · have := hp op w rfl
    simp [this, pure, EStateM.pure]

theorem peekBinaryOp_ident {s : ParseState} {x : Token} {r : List Token} {n : String} (hs : s.rest = x :: r)
    (hx : x.kind = .ident n) : Parse.peekBinaryOp s = .ok none s := by
  simp [Parse.peekBinaryOp, Parse.peek_eq hs, hx, bind, EStateM.bind, pure, EStateM.pure]

/-- `as const`, which a token that is none of `typeEnders` follows. -/
theorem asStep_go {pr : Nat → ParseM Expr} {pt : ParseM TypeExpr} {start : Pos} {m : Nat} {acc : Expr}
    {s : ParseState} {x c u : Token} {r : List Token}
    (hs : s.rest = x :: c :: u :: r) (hx : x.kind = .ident "as") (hxn : x.newlineBefore = false)
    (hc : c.kind = .keyword "const") (hu : ∀ p, u.kind = .punct p → p ∉ Parse.typeEnders)
    (hm : m ≤ BinOp.lt.precedence) (hacc : Parse.refusedBeforeType acc = false) :
    Parse.binaryStep pr pt start m acc s =
      .ok (.asConst ⟨start, c.span.stop⟩ acc, true) (past (past s x (c :: u :: r)) c (u :: r)) := by
  have hnt : ¬ BinOp.lt.precedence < m := by omega
  have hue : ¬ ∃ q, q ∈ Parse.typeEnders ∧ u.isPunct q = true := by
    rintro ⟨q, hq, h⟩
    simp only [Token.isPunct, beq_iff_eq] at h
    exact hu q h hq
  simp [Parse.binaryStep, peekBinaryOp_ident hs hx, Parse.typeOperatorStep, Parse.peek_eq hs,
    Parse.isTypeOperator, Token.isIdent, hx, hxn, hnt, hacc, Parse.advance_eq hs,
    Parse.peek_eq (s := past s x (c :: u :: r)) rfl,
    Parse.advance_eq (s := past s x (c :: u :: r)) rfl, Parse.peek_eq (s := past (past s x (c :: u :: r)) c (u :: r)) rfl,
    discard, Functor.mapConst, EStateM.map, Token.isKeyword, hc, Parse.refuseAfterType, hue, Parse.spanFrom,
    bind, EStateM.bind, pure, EStateM.pure, get, getThe, MonadStateOf.get, EStateM.get]

/-- `satisfies T`, where `pt` reads `T`, which a token that is none of
`typeEnders` follows. -/
theorem satisfiesStep_go {pr : Nat → ParseM Expr} {pt : ParseM TypeExpr} {start : Pos} {m : Nat} {acc : Expr}
    {s s₁ : ParseState} {x u : Token} {r rest : List Token} {t : TypeExpr}
    (hs : s.rest = x :: rest) (hne : rest ≠ []) (hx : x.kind = .ident "satisfies") (hxn : x.newlineBefore = false)
    (hp : pt (past s x rest) = .ok t s₁) (hs₁ : s₁.rest = u :: r)
    (hu : ∀ p, u.kind = .punct p → p ∉ Parse.typeEnders) (hm : m ≤ BinOp.lt.precedence)
    (hacc : Parse.refusedBeforeType acc = false) :
    Parse.binaryStep pr pt start m acc s = .ok (.satisfies ⟨start, s₁.lastStop⟩ acc t, true) s₁ := by
  have hnt : ¬ BinOp.lt.precedence < m := by omega
  have hue : ¬ ∃ q, q ∈ Parse.typeEnders ∧ u.isPunct q = true := by
    rintro ⟨q, hq, h⟩
    simp only [Token.isPunct, beq_iff_eq] at h
    exact hu q h hq
  simp [Parse.binaryStep, peekBinaryOp_ident hs hx, Parse.typeOperatorStep, Parse.peek_eq hs,
    Parse.isTypeOperator, Token.isIdent, hx, hxn, hnt, hacc, Parse.advance_cons hs hne, hp, Parse.peek_eq hs₁,
    discard, Functor.mapConst, EStateM.map, Parse.refuseAfterType, hue, Parse.spanFrom,
    bind, EStateM.bind, pure, EStateM.pure, get, getThe, MonadStateOf.get, EStateM.get]

theorem refusedBeforeType_of_erase {e e' : Expr} (h : e'.erase = e.erase) :
    Parse.refusedBeforeType e' = Parse.refusedBeforeType e := by
  cases e <;> cases e' <;> simp_all [Expr.erase, Parse.refusedBeforeType]

theorem leftOKType_refused {l : Expr} (h : leftOKType l = true) : Parse.refusedBeforeType l = false := by
  cases l <;> simp_all [leftOKType, Parse.refusedBeforeType]

/-- An operator that `BinOp.followsType` allows may follow a type. -/
theorem typeOK_binOp {op : BinOp} {a rest : List Token} (h : op.followsType = true)
    (ha : a.map (·.kind) = symbol op.symbol) : TypeOK (a ++ rest) := by
  intro u hu p hp hmem
  cases a with
  | nil => cases op <;> simp [BinOp.symbol, symbol, Lex.reservedWords, punctWord, keywordWord] at ha
  | cons x a' =>
    simp only [List.cons_append, List.head?_cons, Option.mem_def, Option.some.injEq] at hu
    obtain rfl := hu
    simp only [List.map_cons] at ha
    simp only [Parse.typeEnders, List.mem_cons, List.not_mem_nil, or_false] at hmem
    cases op <;> simp [BinOp.followsType] at h <;>
      simp [BinOp.symbol, symbol, Lex.reservedWords, punctWord, keywordWord, hp] at ha <;>
      (try obtain ⟨ha, -⟩ := ha) <;> subst ha <;> simp at hmem

theorem typeOK_cons {u : Token} {r : List Token} (h : TypeOK (u :: r)) :
    ∀ p, u.kind = .punct p → p ∉ Parse.typeEnders := h u rfl

theorem noTypeOk_ident {x : Token} {r : List Token} {n : String} (hx : x.kind = .ident n) : TypeOK (x :: r) := by
  intro u hu p hp
  simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hu
  subst hu; rw [hx] at hp; cases hp

/-- What ends a conditional expression ends one that ends in a type. -/
theorem typeOK_of_endsCond {rest : List Token} (h : EndsCond rest) : TypeOK rest := by
  intro u hu p hp hmem
  cases rest with
  | nil => simp at hu
  | cons x r =>
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hu
    obtain rfl := hu
    have hl := h.1.1.1 x rfl
    have hq := h.2 x rfl
    obtain ⟨o, ho, hop⟩ := h.1.2.1 { rest := x :: r, left := 0, eof := x } rfl
    simp only [Parse.typeEnders, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact hq hp
      | exact hl.1 hp
      | exact hl.2.1 hp
      | exact hl.2.2.1 hp
      | (simp [Parse.peekBinaryOp, Parse.peek, Parse.peekAt, hp, BinOp.ofSymbol?, BinOp.all, BinOp.symbol, bind,
            EStateM.bind, pure, EStateM.pure, get, getThe, MonadStateOf.get, EStateM.get] at ho
         subst ho; exact absurd (hop _ _ rfl) (Nat.not_lt_zero _))

theorem followsType_of {u : Token} {r : List Token} (h : ∀ p, u.kind = .punct p → p ∉ Parse.typeEnders) :
    FollowsType (u :: r) := by
  refine ⟨⟨fun t ht => ?_, fun t ht => ?_⟩, fun t ht => ?_⟩ <;> simp at ht <;> subst ht
  · exact ⟨fun e => h "<" e (by decide), fun e => h "." e (by decide)⟩
  · exact fun e => h "[" e (by decide)
  · exact ⟨fun e => h "|" e (by decide), fun e => h "&" e (by decide)⟩

/-- `as` or `satisfies` ends the right operand of an operator that binds
more tightly than `<`. -/
theorem endsBin_typeOp {k : Nat} {x : Token} {r : List Token} {n : String} (hx : x.kind = .ident n)
    (hk : BinOp.lt.precedence < k) : EndsBin k (x :: r) :=
  ⟨endsPostfix_of (by simp [hx, stopsPostfix]), fun s hs => ⟨none, peekBinaryOp_ident hs hx, by simp⟩,
    fun _ _ _ => hk⟩

theorem nextOp_type {l : Expr} (hl : leftOKType l = true) {x : Token} {r : List Token} {n : String}
    (hx : x.kind = .ident n) : NextOp l (x :: r) := by
  cases l with
  | binary sp op' l' r' =>
    simp only [leftOKType, decide_eq_true_eq] at hl
    refine endsBin_typeOp hx ?_
    unfold rhsPrec
    split
    · rename_i h; simp at h; subst h; simp [BinOp.precedence]
    · omega
  | _ => trivial


/-- One operator and its right operand, which `pr` reads. -/
theorem binStep_go {pr : Nat → ParseM Expr} {pt : ParseM TypeExpr} {start : Pos} {m : Nat} {acc rhs : Expr}
    {s s₁ s₂ : ParseState} {op : BinOp} {a b : List Token}
    (hs : s.rest = a ++ b) (ha : a.map (·.kind) = symbol op.symbol) (hc : Chained a)
    (hb : ∃ u r, b = u :: r ∧ startsExpr u.kind = true) (hm : m ≤ op.precedence)
    (hexp : op = .exp → ∀ sp o x, acc ≠ .unary sp o x)
    (hlt : op = .lt ∨ op = .shl →
      Parse.possibleTypeArgumentClose 0 b = false ∧ Parse.blockArrowProbePositions 0 b = [])
    (hT : op.allowedIn s.target = true)
    (hskip : Parse.skip a.length s = .ok () s₁)
    (hp : pr (rhsPrec op) s₁ = .ok rhs s₂)
    (hmix : ((op == .coalesce && (acc.isLogical || rhs.isLogical)) ||
      ((op == .and || op == .or) && (acc.isCoalesce || rhs.isCoalesce))) = false) :
    Parse.binaryStep pr pt start m acc s = .ok (.binary ⟨start, s₂.lastStop⟩ op acc rhs, true) s₂ := by
  obtain ⟨u, r, rfl, hu⟩ := hb
  have hpk := peekBinaryOp_op hs ha hc hu
  obtain ⟨k, ks, hk, _⟩ := binOp_head op
  obtain ⟨x, a', rfl, hx, _⟩ := List.map_eq_cons_iff.mp (ha.trans hk)
  have hs' : s.rest = x :: (a' ++ u :: r) := by simp [hs]
  have hp' := hp
  unfold rhsPrec at hp'
  simp only [BinOp.allowedIn, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq] at hT
  simp only [Parse.binaryStep]
  rw [Parse.bind_eq hpk]
  dsimp only
  rw [if_neg (by omega), Parse.pure_bind, Parse.bind_eq (Parse.peek_eq hs')]
  rw [Parse.ite_guard ?g1, Parse.ite_guard ?g2, Parse.ite_guard ?g3, Parse.ite_guard ?g4, Parse.bind_eq hskip,
    Parse.bind_eq hp', Parse.ite_guard ?g5, Parse.bind_eq (Parse.spanFrom_eq _ _)]
  · rfl
  case g1 =>
    intro h
    simp only [Bool.and_eq_true, BinOp.beq_eq, decide_eq_true_eq] at h
    obtain ⟨rfl, h⟩ := h
    cases acc <;> simp at h
    exact absurd rfl (hexp rfl _ _ _)
  case g2 =>
    intro h
    simp only [Bool.or_eq_true, BinOp.beq_eq, decide_eq_true_eq] at h
    obtain ⟨hc', hpos⟩ := hlt h
    have ha' : a' = [] := by
      rcases h with rfl | rfl <;> simp [BinOp.symbol, symbol, Lex.reservedWords, punctWord] at ha <;>
        exact ha.2
    subst ha'
    apply Parse.refuseTypeArgumentLookalike_ok_iff.mpr
    refine ⟨by simpa [hs'] using hc', ?_⟩
    have hpos' : Parse.blockArrowProbePositions 0 (s.rest.drop 1) = [] := by
      simpa [hs'] using hpos
    rw [hpos']
    simp
  case g3 =>
    intro h
    simp only [BinOp.beq_eq, decide_eq_true_eq] at h
    exact Parse.requireFeature_ok (hT.1.resolve_left (by rw [h]; decide))
  case g4 =>
    intro h
    simp only [BinOp.beq_eq, decide_eq_true_eq] at h
    exact Parse.requireFeature_ok (hT.2.resolve_left (by rw [h]; decide))
  case g5 =>
    intro h; rw [hmix] at h; cases h


theorem leftOK_exp {l : Expr} (h : leftOK .exp l = true) : ∀ sp o x, l ≠ .unary sp o x := by
  rintro sp o x rfl; simp [leftOK] at h

theorem le_rhsPrec (op : BinOp) : op.precedence ≤ rhsPrec op := by
  unfold rhsPrec; split <;> omega

/-- The left operand of `op` ends before `op`. -/
theorem nextOp_left {op : BinOp} {l : Expr} (hl : leftOK op l = true) {a : List Token} {u : Token}
    {r : List Token} (ha : a.map (·.kind) = symbol op.symbol) (hc : Chained a) (hu : startsExpr u.kind = true) :
    NextOp l (a ++ u :: r) := by
  cases l with
  | binary sp op' l' r' =>
    simp only [leftOK, Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hl
    refine endsBin_binOp ha hc hu ?_
    unfold rhsPrec
    split
    · rename_i h; simp at h; subst h; exact precedence_lt_exp hl.1
    · omega
  | _ => trivial

/-- The loop of `parseBinary` reads the operators and right operands of a
chain after its head, and goes on with what follows them. -/
theorem bin_loop {T : Edition} {pr : Nat → ParseM Expr} {pt : ParseM TypeExpr} {start : Pos} {m H K D : Nat}
    (hR : ∀ (x : Expr) (k : Nat), x.height < H → x.blockDepth ≤ D → x.wfAt T (.bin k) = true →
      ReadsE T (pr k) x (Ends (.bin k) x))
    (hTy : ∀ t : TypeExpr, t.wf = true → t.tokens.length ≤ K → Reads pt t FollowsType) :
    ∀ (e : Expr), e.wfAt T (.bin m) = true → e.height ≤ H → e.blockDepth ≤ D →
      ∀ (n : Nat) (acc : Expr) (s : ParseState) (ts rest : List Token),
      acc.erase = (binHead e).erase → s.target = T → s.blockArrowProbes = [] → s.rest = ts ++ rest → s.left = s.rest.length →
      Touching ts (binSuffix e) → GtOK ts → (∀ y ∈ ts.head?, NoBreak y) → rest ≠ [] → ts.length ≤ K →
      NextOp e rest → (e.endsInType = true → TypeOK rest) → e.afterOK (rest.map Token.seen) = true →
      ∃ e' s', Parse.iterate (n + binSteps e) acc (Parse.binaryStep pr pt start m) s =
        Parse.iterate n e' (Parse.binaryStep pr pt start m) s' ∧ e'.erase = e.erase ∧ Leaves s s' rest := by
  intro e he hH hD n acc s ts rest hacc hT hP hs hl ht hn hh hr hK hnext hTR ha
  cases e with
  | binary sp op l r =>
    simp only [Expr.wfAt, Bool.and_eq_true, decide_eq_true_eq] at he
    obtain ⟨⟨⟨⟨⟨⟨hm, hA⟩, hlw⟩, hrw⟩, hlo⟩, hmix⟩, htl⟩ := he
    have hHl : l.height ≤ H := by simp [Expr.height] at hH; omega
    have hHr : r.height < H := by simp [Expr.height] at hH; omega
    simp only [binSuffix] at ht
    obtain ⟨lts, more, rfl, hlt, hmore, hmh⟩ := Touching.split_nb ht (binSuffix_end l)
      (fun w hw h => by
        simp at hw; subst hw; exact absurd h (symbol_ne _ (by cases op <;> decide))) hh
    obtain ⟨a, b, rfl, ha', hc, hb⟩ := hmore
    obtain ⟨u, b', rfl, hu⟩ := Touching.head hb
    simp only [Expr.afterOK, Bool.and_eq_true] at ha
    obtain ⟨⟨hclose, hla⟩, hra⟩ := ha
    obtain ⟨l', s₁, hit, hel, hL⟩ := bin_loop (start := start) hR hTy l hlw hHl
      (by simp only [Expr.blockDepth] at hD; omega) (n + 1) acc s lts
      (a ++ u :: (b' ++ rest))
      (by simpa [binHead] using hacc) hT hP (by simp [hs]) hl hlt hn.left (head?_left hh)
      (by simp) (by simp at hK; omega) (nextOp_left hlo ha' (hc.chained ha') hu)
      (fun hle => typeOK_binOp (by simpa [hle] using htl) ha')
      (by rw [show a ++ u :: (b' ++ rest) = (a ++ u :: b') ++ rest by simp, List.map_append,
            Expr.afterOK_seen _ _ hn.right hmh, List.map_append, ha', hb.kinds]
          simpa [Expr.tokens, List.append_assoc] using hla)
    have hs₁ : s₁.rest = a ++ u :: (b' ++ rest) := hL.rest_eq
    have hl₁ : s₁.left = s₁.rest.length := by rw [hL.left_eq, hL.rest_eq]
    obtain ⟨s₁', hsk, hLk⟩ := Parse.skip_ok a hs₁ (by simp) hl₁
    have hl₁' : s₁'.left = s₁'.rest.length := by rw [hLk.left_eq, hLk.rest_eq]
    obtain ⟨r', s₂, hpr, her, hLr⟩ := hR r (rhsPrec op) hHr
      (by simp only [Expr.blockDepth] at hD; omega) hrw s₁' (u :: b') rest
      (hLk.target_eq.trans (hL.target_eq.trans hT)) (hLk.probes_eq.trans (hL.probes_eq.trans hP))
      (by simpa using hLk.rest_eq) hl₁' hb
      (GtOK.right (a := lts ++ a) (by simpa using hn)) hr ⟨hnext, fun h => hTR (by simpa [Expr.endsInType] using h)⟩
      hra
    have hexp : op = .exp → ∀ sp o x, l' ≠ .unary sp o x := fun h =>
      notUnary_of_erase hel (leftOK_exp (h ▸ hlo))
    have hlt' : op = .lt ∨ op = .shl →
        Parse.possibleTypeArgumentClose 0 (u :: (b' ++ rest)) = false ∧
          Parse.blockArrowProbePositions 0 (u :: (b' ++ rest)) = [] := by
      intro h
      have hc' : (op == .lt || op == .shl) = true := by rcases h with rfl | rfl <;> rfl
      rw [hc'] at hclose
      simp only [if_true, Bool.not_eq_true'] at hclose
      rw [← List.cons_append]
      exact possibleTypeArgumentClose_printed hb.kinds
        (GtOK.right (a := lts ++ a) (by simpa using hn)) rest
        (by simpa [Expr.tokens] using hclose)
    have hT' : op.allowedIn s₁.target = true := by rw [hL.target_eq, hT]; exact hA
    have hmix' : ((op == .coalesce && (l'.isLogical || r'.isLogical)) ||
        ((op == .and || op == .or) && (l'.isCoalesce || r'.isCoalesce))) = false := by
      rw [isLogical_of_erase hel, isLogical_of_erase her, isCoalesce_of_erase hel, isCoalesce_of_erase her]
      cases op <;> simp at hmix ⊢ <;> exact hmix
    have hstep := binStep_go (pr := pr) (pt := pt) (start := start) (m := m) (acc := l') hs₁ ha' (hc.chained ha')
      ⟨u, b' ++ rest, rfl, hu⟩ hm hexp hlt' hT' hsk hpr hmix'
    refine ⟨.binary ⟨start, s₂.lastStop⟩ op l' r', s₂, ?_, by simp [Expr.erase, hel, her], leaves_trans hL (leaves_trans hLk hLr)⟩
    rw [show n + binSteps (.binary sp op l r) = (n + 1) + binSteps l by simp [binSteps]; omega, hit,
      Parse.iterate_true hstep]
  | asConst sp l =>
    simp only [Expr.wfAt, Bool.and_eq_true, decide_eq_true_eq] at he
    obtain ⟨⟨hm, hlw⟩, hlo⟩ := he
    have hHl : l.height ≤ H := by simp [Expr.height] at hH; omega
    simp only [binSuffix] at ht
    obtain ⟨lts, more, rfl, hlt, hmore, hmh⟩ := Touching.split_nb ht (binSuffix_end l)
      (by simp [SuffixOK, identWord]) hh
    obtain ⟨x, more', rfl, hx, hmore', hcf⟩ := Touching.cons_one' (by simpa [identWord] using hmore)
      (by simp [keywordWord])
    obtain ⟨c, more'', rfl, hc, hmore''⟩ := Touching.cons_one (by simpa [keywordWord] using hmore')
    have : more'' = [] := by simpa [Touching] using hmore''
    subst this
    obtain ⟨u, r, rfl⟩ := List.exists_cons_of_ne_nil hr
    simp only [Expr.afterOK] at ha
    have hat := typeOK_cons (hTR rfl)
    obtain ⟨l', s₁, hit, hel, hL⟩ := bin_loop (start := start) hR hTy l hlw hHl hD (n + 1) acc s lts
      (x :: c :: u :: r) (by simpa [binHead] using hacc) hT hP (by simp [hs]) hl hlt
      hn.left (head?_left hh) (by simp) (by simp at hK; omega) (nextOp_type hlo hx)
      (fun _ => noTypeOk_ident hx)
      (by rw [show (x :: c :: u :: r).map Token.seen = [x, c].map Token.seen ++ (u :: r).map Token.seen from rfl,
            Expr.afterOK_seen _ _ hn.right hmh]
          simpa [hx, hc] using ha)
    have hs₁ : s₁.rest = x :: c :: u :: r := hL.rest_eq
    have hl₁ : s₁.left = s₁.rest.length := by rw [hL.left_eq, hL.rest_eq]
    have hxn : x.newlineBefore = false := hmh x rfl (by rw [hx]; simp)
    have hstep := asStep_go (pr := pr) (pt := pt) (start := start) (acc := l') hs₁ hx hxn hc
      hat hm (by rw [refusedBeforeType_of_erase hel]; exact leftOKType_refused hlo)
    refine ⟨.asConst ⟨start, c.span.stop⟩ l', _, ?_, by simp [Expr.erase, hel],
      leaves_trans hL (leaves_trans (leaves_advance hs₁ hl₁) (leaves_advance rfl (by simp [hl₁, hs₁])))⟩
    rw [show n + binSteps (.asConst sp l) = (n + 1) + binSteps l by simp [binSteps]; omega, hit,
      Parse.iterate_true hstep]
  | satisfies sp l t =>
    simp only [Expr.wfAt, Bool.and_eq_true, decide_eq_true_eq] at he
    obtain ⟨⟨⟨hm, hlw⟩, hlo⟩, htw⟩ := he
    have hHl : l.height ≤ H := by simp [Expr.height] at hH; omega
    simp only [binSuffix] at ht
    obtain ⟨lts, more, rfl, hlt, hmore, hmh⟩ := Touching.split_nb ht (binSuffix_end l)
      (by simp [SuffixOK, identWord]) hh
    obtain ⟨x, tts, rfl, hx, htts, httf⟩ := Touching.cons_one' (by simpa [identWord] using hmore)
      (fun v hv he => TypeExpr.no_lineBreak t (he ▸ List.mem_of_mem_head? hv))
    obtain ⟨u, r, rfl⟩ := List.exists_cons_of_ne_nil hr
    simp only [Expr.afterOK] at ha
    have hat := typeOK_cons (hTR rfl)
    obtain ⟨l', s₁, hit, hel, hL⟩ := bin_loop (start := start) hR hTy l hlw hHl hD (n + 1) acc s lts
      (x :: (tts ++ u :: r)) (by simpa [binHead] using hacc) hT hP (by simp [hs]) hl hlt
      hn.left (head?_left hh) (by simp) (by simp at hK; omega) (nextOp_type hlo hx)
      (fun _ => noTypeOk_ident hx)
      (by rw [show x :: (tts ++ u :: r) = (x :: tts) ++ u :: r from rfl, List.map_append,
            Expr.afterOK_seen _ _ hn.right hmh, List.map_cons, htts.kinds, hx]
          simpa [TypeExpr.tokens] using ha)
    have hs₁ : s₁.rest = x :: (tts ++ u :: r) := hL.rest_eq
    have hl₁ : s₁.left = s₁.rest.length := by rw [hL.left_eq, hL.rest_eq]
    have hxn : x.newlineBefore = false := hmh x rfl (by rw [hx]; simp)
    have htk : tts.length ≤ K := by simp at hK; omega
    have hlen : t.tokens.length ≤ K := by
      rw [TypeExpr.tokens, ← htts.kinds, List.length_map]; exact htk
    obtain ⟨t', s₂, hpt, het, hL₂⟩ := hTy t htw hlen (past s₁ x (tts ++ u :: r)) tts (u :: r) rfl
      (by simp [hl₁, hs₁]) (by rw [htts.kinds]; rfl)
      (Touching.noBreak_all htts (fun w hw he => TypeExpr.no_lineBreak t (he ▸ hw)) httf) (by simp)
      (followsType_of hat)
    have hstep := satisfiesStep_go (pr := pr) (start := start) (acc := l') hs₁ (by simp) hx hxn hpt
      hL₂.rest_eq hat hm (by rw [refusedBeforeType_of_erase hel]; exact leftOKType_refused hlo)
    refine ⟨.satisfies ⟨start, s₂.lastStop⟩ l' t', s₂, ?_, by simp [Expr.erase, hel, het],
      leaves_trans hL (leaves_trans (leaves_advance hs₁ hl₁) hL₂)⟩
    rw [show n + binSteps (.satisfies sp l t) = (n + 1) + binSteps l by simp [binSteps]; omega, hit,
      Parse.iterate_true hstep]
  | _ =>
    simp [binSuffix, Touching] at ht; subst ht
    exact ⟨acc, s, by simp [binSteps], by simpa [binHead] using hacc,
      Leaves.refl (by simpa using hs) (by simp [hl, hs])⟩


/-- A chain of binary operators. -/
theorem parseBinary_reads {T : Edition} (f m : Nat) (e : Expr) (he : e.wfAt T (.bin m) = true)
    (hU : ReadsE T (Parse.parseUnary blk f) (binHead e) EndsPostfix)
    (hR : ∀ (x : Expr) (k : Nat), x.height < e.height → x.blockDepth ≤ e.blockDepth →
      x.wfAt T (.bin k) = true →
      ReadsE T (Parse.parseBinary blk f k) x (Ends (.bin k) x)) :
    ReadsE T (Parse.parseBinary blk (f + 1) m) e (Ends (.bin m) e) := by
  intro s ts rest hT hP hs hl ht hn hr hends ha
  rw [words_bin] at ht
  obtain ⟨hts, sts, rfl, hht, hst, hsth⟩ := Touching.split_end ht (Expr.wordsEnd _) (binSuffix_ok e)
  obtain ⟨x, hts', rfl, _⟩ := Touching.head hht
  have hs' : s.rest = x :: (hts' ++ sts ++ rest) := by simpa using hs
  have hEnd : EndsPostfix (sts ++ rest) := by
    rcases binSuffix_first e with h | ⟨k, ks, h, hk⟩
    · have : sts = [] := by have := hst.kinds; rw [h] at this; simpa using this
      subst this; simpa using hends.1.1
    · obtain ⟨y, sts', rfl, hy, _⟩ := List.map_eq_cons_iff.mp (hst.kinds.trans h)
      exact endsPostfix_of (hy ▸ hk)
  obtain ⟨h', s₁, hp, heh, hL⟩ := hU s (x :: hts') (sts ++ rest) hT hP (by simp [hs]) hl hht
    hn.left (by simp [hr]) hEnd
    (by dsimp only; rw [List.map_append, Expr.afterOK_seen _ _ hn.right hsth, hst.kinds]
        exact afterOK_binHead e _ ha)
  have hl₁ : s₁.left = s₁.rest.length := by rw [hL.left_eq, hL.rest_eq]
  have hsteps : binSteps e ≤ sts.length := by
    have h1 := binSteps_le e
    have h2 : sts.length = (binSuffix e).flatten.length := by rw [← hst.kinds, List.length_map]
    omega
  obtain ⟨k, hk⟩ : ∃ k, 10 * (s.left + 1) = (k + 1) + binSteps e :=
    ⟨10 * (s.left + 1) - 1 - binSteps e, by rw [hl, hs']; simp; omega⟩
  have hnext : NextOp e rest := by
    cases e with
    | binary sp op l r =>
      simp only [Expr.wfAt, Bool.and_eq_true, decide_eq_true_eq] at he
      exact hends.1.mono (Nat.le_trans he.1.1.1.1.1.1 (le_rhsPrec op))
    | _ => trivial
  have hTy : ∀ t : TypeExpr, t.wf = true → t.tokens.length ≤ sts.length →
      Reads (Parse.parseType (10 * (s₁.left + 1))) t FollowsType := by
    intro t ht hlen
    have h1 := TypeExpr.height_le t
    have h2 : sts.length ≤ s₁.left := by rw [hl₁, hL.rest_eq, List.length_append]; omega
    exact (types_reads _).1 t ht (by omega)
  obtain ⟨e', s₂, hit, he', hL₂⟩ := bin_loop (pr := Parse.parseBinary blk f) (start := x.span.start) (m := m)
    (H := e.height) hR hTy e he (Nat.le_refl _) (Nat.le_refl _) (k + 1) h' s₁ sts rest heh
    (hL.target_eq.trans hT) (hL.probes_eq.trans hP) hL.rest_eq hl₁
    hst hn.right hsth hr (Nat.le_refl _) hnext hends.2 ha
  refine ⟨e', s₂, ?_, he', leaves_trans hL hL₂⟩
  simp only [Parse.parseBinary]
  rw [Parse.bind_eq (Parse.peek_eq hs'), Parse.bind_eq (Parse.budget_eq _), Parse.bind_eq hp,
    Parse.bind_eq (Parse.budget_eq _), hk, hit,
    Parse.iterate_false (binStep_stop (by rw [hL₂.rest_eq]; exact hends.1) (by rw [hL₂.rest_eq]; exact hr))]

theorem wfAt_cond_eq {T : Edition} {e : Expr} (h : ∀ sp t a b, e ≠ .cond sp t a b) :
    e.wfAt T .cond = e.wfAt T (.bin 0) := by
  cases e <;> simp_all [Expr.wfAt]

theorem wfAt_assign_eq {T : Edition} {e : Expr} (h : ∀ sp op t v, e ≠ .assign sp op t v)
    (h' : ∀ sp p ps b, e ≠ .arrow sp p ps b)
    (h'' : ∀ sp p ps b, e ≠ .arrowBlock sp p ps b) : e.wfAt T .assign = e.wfAt T .cond := by
  cases e <;> first | exact absurd rfl (h' _ _ _ _) | exact absurd rfl (h'' _ _ _ _) | simp_all [Expr.wfAt]

theorem ends_cond_eq {e : Expr} (h : ∀ sp t a b, e ≠ .cond sp t a b) : Ends .cond e = EndsCond := by
  cases e <;> first | exact absurd rfl (h _ _ _ _) | rfl


/-- A conditional expression, or what `parseBinary` reads. -/
theorem parseConditional_reads {T : Edition} (f : Nat) (e : Expr) (he : e.wfAt T .cond = true)
    (hB : ∀ x : Expr, x.height ≤ e.height → x.blockDepth ≤ e.blockDepth → x.wfAt T (.bin 0) = true →
      ReadsE T (Parse.parseBinary blk f 0) x (Ends (.bin 0) x))
    (hA : ∀ x : Expr, x.height < e.height → x.blockDepth ≤ e.blockDepth → x.wfAt T .assign = true →
      ReadsE T (Parse.parseAssign blk f) x EndsAssign) :
    ReadsE T (Parse.parseConditional blk (f + 1)) e (Ends .cond e) := by
  intro s ts rest hT hP hs hl ht hn hr hends ha
  obtain ⟨x, ts', rfl, _⟩ := Touching.head ht
  have hs' : s.rest = x :: (ts' ++ rest) := by simpa using hs
  by_cases hc : ∃ sp t a b, e = .cond sp t a b
  · obtain ⟨sp, t, a, b, rfl⟩ := hc
    simp only [Expr.wfAt, Bool.and_eq_true] at he
    obtain ⟨⟨⟨hwt, hwa⟩, hwb⟩, hnt⟩ := he
    simp only [Ends] at hends
    simp only [Expr.words, List.append_assoc, List.cons_append] at ht
    obtain ⟨tts, more, hsplit, htt, hmore, hqf⟩ := Touching.junction ht (Expr.wordsEnd t) (by simp [punctWord])
    obtain ⟨q, more₁, rfl, hq, hm₁⟩ := Touching.cons_one (by simpa [punctWord] using hmore)
    obtain ⟨ats, more₂, rfl, hat, hm₂, hcf⟩ := Touching.junction hm₁ (Expr.wordsEnd a) (by simp)
    obtain ⟨c, bts, rfl, hcolon, hbt⟩ := Touching.cons_one (by simpa [punctWord] using hm₂)
    simp only [Expr.afterOK, Bool.and_eq_true] at ha
    obtain ⟨⟨hat', haa⟩, hab⟩ := ha
    have hs₀ : s.rest = tts ++ q :: (ats ++ c :: (bts ++ rest)) := by rw [hs, hsplit]; simp
    have hG : GtOK (tts ++ q :: (ats ++ c :: bts)) := hsplit ▸ hn
    obtain ⟨t', s₁, hpt, het, hL₁⟩ := hB t (by simp [Expr.height]; omega)
      (by simp only [Expr.blockDepth]; omega) hwt s tts
      (q :: (ats ++ c :: (bts ++ rest))) hT hP hs₀ hl htt hG.left (by simp)
      ⟨endsBin_question hq, fun h => by simp [h] at hnt⟩
      (by dsimp only; rw [show q :: (ats ++ c :: (bts ++ rest)) = (q :: (ats ++ c :: bts)) ++ rest by simp, List.map_append,
            Expr.afterOK_seen _ _ hG.right (fun y hy _ => hqf y hy)]
          simpa [hq, hcolon, hat.kinds, hbt.kinds, Expr.tokens, List.append_assoc] using hat')
    have hs₁ : s₁.rest = q :: (ats ++ c :: (bts ++ rest)) := hL₁.rest_eq
    have hl₁ : s₁.left = s₁.rest.length := by rw [hL₁.left_eq, hL₁.rest_eq]
    let s₂ : ParseState := { s₁ with rest := ats ++ c :: (bts ++ rest), left := s₁.left - 1, lastStop := q.span.stop }
    obtain ⟨a', s₃, hpa, hea, hL₃⟩ := hA a (by simp [Expr.height]; omega)
      (by simp only [Expr.blockDepth]; omega) hwa s₂ ats (c :: (bts ++ rest))
      (hL₁.target_eq.trans hT) (hL₁.probes_eq.trans hP) rfl (by simp [s₂, hl₁, hs₁]) hat
      (GtOK.sub (a := tts ++ [q]) (c := c :: bts) (by simpa using hG))
      (by simp) (endsAssign_separator hcolon (by simp [separators]))
      (by dsimp only; rw [show c :: (bts ++ rest) = (c :: bts) ++ rest by simp, List.map_append,
            Expr.afterOK_seen _ _ (GtOK.right (a := tts ++ q :: ats) (by simpa using hG)) (fun y hy _ => hcf y hy)]
          simpa [hcolon, hbt.kinds, Expr.tokens] using haa)
    have hs₃ : s₃.rest = c :: (bts ++ rest) := hL₃.rest_eq
    let s₄ : ParseState := { s₃ with rest := bts ++ rest, left := s₃.left - 1, lastStop := c.span.stop }
    have hl₃ : s₃.left = s₃.rest.length := by rw [hL₃.left_eq, hL₃.rest_eq]
    obtain ⟨b', s₅, hpb, heb, hL₅⟩ := hA b (by simp [Expr.height]; omega)
      (by simp only [Expr.blockDepth]; omega) hwb s₄ bts rest
      (hL₃.target_eq.trans (hL₁.target_eq.trans hT)) (hL₃.probes_eq.trans (hL₁.probes_eq.trans hP))
      rfl (by simp [s₄, hl₃, hs₃]) hbt
      (GtOK.right (a := tts ++ q :: ats ++ [c]) (by simpa using hG)) hr hends hab
    refine ⟨.cond ⟨x.span.start, s₅.lastStop⟩ t' a' b', s₅, ?_, by simp [Expr.erase, het, hea, heb],
      leaves_trans hL₁ (leaves_trans (leaves_advance hs₁ hl₁) (leaves_trans hL₃
        (leaves_trans (leaves_advance hs₃ hl₃) hL₅)))⟩
    simp only [Parse.parseConditional]
    rw [Parse.bind_eq (Parse.peek_eq hs'), Parse.bind_eq hpt, Parse.bind_eq (Parse.peek_eq hs₁)]
    simp only [Token.isPunct, hq, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      Parse.pure_bind]
    rw [Parse.bind_eq (Parse.discard_eq (Parse.advance_cons hs₁ (by simp))), Parse.bind_eq hpa,
      Parse.bind_eq (Parse.expectPunct_ok hs₃ (by simp [hr]) hcolon), Parse.bind_eq hpb,
      Parse.bind_eq (Parse.spanFrom_eq _ _)]
    rfl
  · have hne : ∀ sp t a b, e ≠ .cond sp t a b := fun sp t a b h' => hc ⟨sp, t, a, b, h'⟩
    have he' : e.wfAt T (.bin 0) = true := by rw [← wfAt_cond_eq hne]; exact he
    rw [ends_cond_eq hne] at hends
    obtain ⟨e', s₁, hp, hee, hL₁⟩ := hB e (Nat.le_refl _) (Nat.le_refl _) he' s (x :: ts') rest hT hP hs hl ht hn hr
      ⟨hends.1, fun _ => typeOK_of_endsCond hends⟩ ha
    obtain ⟨u, r, rfl⟩ := List.exists_cons_of_ne_nil hr
    have hu : u.kind ≠ .punct "?" := hends.2 u rfl
    refine ⟨e', s₁, ?_, hee, hL₁⟩
    simp only [Parse.parseConditional]
    rw [Parse.bind_eq (Parse.peek_eq hs'), Parse.bind_eq hp, Parse.bind_eq (Parse.peek_eq hL₁.rest_eq)]
    simp [Token.isPunct, hu, pure, EStateM.pure]


section
variable {sp : Span}

theorem Expr.tokens_array (es : List Expr) :
    (Expr.array sp es).tokens = .punct "[" :: joined "," (es.map Expr.tokens) ++ [.punct "]"] := by
  simp [Expr.tokens, Expr.words, enclose, punctWord, separated_flatten, Expr.wordsOf_eq, List.map_map,
    Function.comp_def]; rfl

theorem Expr.tokens_object (ps : List Property) :
    (Expr.object sp ps).tokens = .punct "{" :: joined "," (ps.map Property.tokens) ++ [.punct "}"] := by
  simp [Expr.tokens, Expr.words, enclose, punctWord, separated_flatten, Property.wordsOf_eq,
    List.map_map, Function.comp_def]; rfl

theorem Expr.tokens_paren (i : Expr) : (Expr.paren sp i).tokens = .punct "(" :: i.tokens ++ [.punct ")"] := by
  simp [Expr.tokens, Expr.words, punctWord]

theorem Expr.tokens_member (o : Expr) (n : String) :
    (Expr.member sp o n).tokens = o.tokens ++ .punct "." :: propertyName n := by
  simp [Expr.tokens, Expr.words, punctWord]

theorem Expr.tokens_optMember (o : Expr) (n : String) :
    (Expr.optMember sp o n).tokens = o.tokens ++ .punct "?." :: propertyName n := by
  simp [Expr.tokens, Expr.words, punctWord]

theorem Expr.tokens_index (o i : Expr) :
    (Expr.index sp o i).tokens = o.tokens ++ .punct "[" :: i.tokens ++ [.punct "]"] := by
  simp [Expr.tokens, Expr.words, punctWord]

theorem Expr.tokens_optIndex (o i : Expr) :
    (Expr.optIndex sp o i).tokens = o.tokens ++ .punct "?." :: .punct "[" :: i.tokens ++ [.punct "]"] := by
  simp [Expr.tokens, Expr.words, punctWord]

theorem Expr.tokens_call (c : Expr) (as : List Expr) :
    (Expr.call sp c as).tokens = c.tokens ++ .punct "(" :: joined "," (as.map Expr.tokens) ++ [.punct ")"] := by
  simp [Expr.tokens, Expr.words, enclose, punctWord, separated_flatten, Expr.wordsOf_eq, List.map_map,
    Function.comp_def]; rfl

theorem Expr.tokens_new (c : String) (ts : List TypeExpr) (as : List Expr) :
    (Expr.new sp c ts as).tokens =
      .keyword "new" :: ((TypeExpr.ref sp c ts).tokens ++
        .punct "(" :: (joined "," (as.map Expr.tokens) ++ [.punct ")"])) := by
  have h : (Expr.new sp c ts as).words =
      keywordWord "new" :: (TypeExpr.ref sp c ts).words ++ enclose "(" ")" (Expr.wordsOf as) := by
    rw [← typeArgWords_ref sp c ts]; rfl
  rw [Expr.tokens, h]
  simp [TypeExpr.tokens, enclose, punctWord, keywordWord, separated_flatten, Expr.wordsOf_eq, List.map_map,
    Function.comp_def]
  rfl

theorem Expr.tokens_unary (op : UnaryOp) (a : Expr) :
    (Expr.unary sp op a).tokens = symbol op.symbol ++ a.tokens := by
  simp [Expr.tokens, Expr.words]

theorem Expr.tokens_prefix (op : UpdateOp) (a : Expr) :
    (Expr.prefix sp op a).tokens = .punct op.symbol :: a.tokens := by
  simp [Expr.tokens, Expr.words, punctWord]

theorem Expr.tokens_postfix (op : UpdateOp) (a : Expr) :
    (Expr.postfix sp op a).tokens = a.tokens ++ [.punct op.symbol] := by
  simp [Expr.tokens, Expr.words, punctWord]

theorem Expr.tokens_binary (op : BinOp) (l r : Expr) :
    (Expr.binary sp op l r).tokens = l.tokens ++ symbol op.symbol ++ r.tokens := by
  simp [Expr.tokens, Expr.words]

theorem Expr.tokens_asConst (l : Expr) :
    (Expr.asConst sp l).tokens = l.tokens ++ .ident "as" :: [.keyword "const"] := by
  simp [Expr.tokens, Expr.words, identWord, keywordWord]

theorem Expr.tokens_satisfies (l : Expr) (t : TypeExpr) :
    (Expr.satisfies sp l t).tokens = l.tokens ++ .ident "satisfies" :: t.tokens := by
  simp [Expr.tokens, Expr.words, identWord, TypeExpr.tokens]

theorem Expr.tokens_cond (t a b : Expr) :
    (Expr.cond sp t a b).tokens = t.tokens ++ .punct "?" :: a.tokens ++ .punct ":" :: b.tokens := by
  simp [Expr.tokens, Expr.words, punctWord]

theorem Expr.tokens_assign (op : AssignOp) (t v : Expr) :
    (Expr.assign sp op t v).tokens = t.tokens ++ symbol op.symbol ++ v.tokens := by
  simp [Expr.tokens, Expr.words]

theorem Expr.tokens_arrow (parens : Bool) (ps : List Param) (b : Expr) :
    (Expr.arrow sp parens ps b).tokens = (arrowParams parens ps).flatten ++ .punct "=>" :: b.tokens := by
  simp [Expr.tokens, Expr.words, punctWord]

theorem Expr.tokens_arrowBlock (parens : Bool) (ps : List Param) (b : Stmt) :
    (Expr.arrowBlock sp parens ps b).tokens = (arrowParams parens ps).flatten ++ .punct "=>" :: b.blockWords.flatten := by
  simp [Expr.tokens, Expr.words, punctWord, b.blockWords_eq_join 0]

theorem enclose_params_flatten (ps : List Param) :
    (enclose "(" ")" (ps.map Param.bindingWords)).flatten =
      .punct "(" :: (joined "," (ps.map fun p => p.bindingWords.flatten) ++ [.punct ")"]) := by
  simp [enclose, punctWord, separated_flatten, List.map_map, Function.comp_def]

theorem Property.tokens_keyValue (k : PropKey) (v : Expr) :
    (Property.keyValue sp k v).tokens = k.words.flatten ++ .punct ":" :: v.tokens := by
  simp [Property.tokens, Property.words, Expr.tokens, punctWord]

end

/-! ### Arrow functions -/

/-- The token after a name at the start of an expression: not `,`, `:` or
`)`, which `arrowStart` looks for after a `(` and a name. -/
def secondOK (k : TokenKind) : Bool :=
  k != .punct "," && k != .punct ":" && k != .punct ")"

theorem secondOK_append {a b : List TokenKind} {c : TokenKind} (hne : a ≠ [])
    (ha : ∀ n k r, a = .ident n :: k :: r → secondOK k = true) (hc : secondOK c = true) :
    ∀ n k r, a ++ c :: b = .ident n :: k :: r → secondOK k = true := by
  intro n k r h
  match a, hne, h with
  | [x], _, h => simp at h; obtain ⟨_, rfl, _⟩ := h; exact hc
  | x :: y :: a', _, h => simp at h; obtain ⟨rfl, rfl, _⟩ := h; exact ha n y _ rfl

theorem secondOK_binOp (op : BinOp) :
    ∃ k ks, symbol op.symbol = k :: ks ∧ secondOK k = true ∧ k ≠ .punct "=>" := by
  cases op <;> simp [BinOp.symbol, symbol, Lex.reservedWords, punctWord, keywordWord, secondOK]

theorem secondOK_assignOp (op : AssignOp) :
    ∃ k ks, symbol op.symbol = k :: ks ∧ secondOK k = true ∧ k ≠ .punct "=>" := by
  cases op <;> simp [AssignOp.symbol, symbol, Lex.reservedWords, punctWord, secondOK]

theorem unary_notIdent (op : UnaryOp) : ∃ k ks, symbol op.symbol = k :: ks ∧ (∀ n, k ≠ .ident n) ∧
    k ≠ .punct "(" := by
  cases op <;> simp [UnaryOp.symbol, symbol, Lex.reservedWords, punctWord, keywordWord]

/-- After a name at the start of an expression comes an operator, a `.`, a `[`
or a `(`, or nothing. -/
theorem Expr.second_ok : ∀ e : Expr, ∀ n k r, e.tokens = .ident n :: k :: r → secondOK k = true
  | .ident .., _, _, _, h => by simp [Expr.tokens, Expr.words, identWord] at h
  | .regexp .., _, _, _, h | .number .., _, _, _, h | .bigint .., _, _, _, h | .string .., _, _, _, h | .null _, _, _, _, h => by
    simp [Expr.tokens, Expr.words, keywordWord] at h
  | .bool _ b, _, _, _, h => by cases b <;> simp [Expr.tokens, Expr.words, keywordWord] at h
  | .array .., _, _, _, h => by simp [Expr.tokens_array] at h
  | .object .., _, _, _, h => by simp [Expr.tokens_object] at h
  | .paren .., _, _, _, h => by simp [Expr.tokens_paren] at h
  | .new .., _, _, _, h => by simp [Expr.tokens_new] at h
  | .arrow _ parens ps _, n, k, r, h => by
    rw [Expr.tokens_arrow] at h
    rcases arrowParams_cases parens ps with ⟨p, _, _, hp⟩ | hp
    · simp [hp, identWord] at h; rw [← h.2.1]; rfl
    · simp [hp, enclose, punctWord] at h
  | .arrowBlock _ parens ps _, n, k, r, h => by
    rw [Expr.tokens_arrowBlock] at h
    rcases arrowParams_cases parens ps with ⟨p, _, _, hp⟩ | hp
    · simp [hp, identWord] at h; rw [← h.2.1]; rfl
    · simp [hp, enclose, punctWord] at h
  | .unary _ op a, _, _, _, h => by
    obtain ⟨k, ks, hk, hn, _⟩ := unary_notIdent op
    rw [Expr.tokens_unary, hk] at h; simp at h; exact absurd h.1 (hn _)
  | .prefix _ op a, _, _, _, h => by cases op <;> simp [Expr.tokens_prefix, UpdateOp.symbol] at h
  | .member _ o nm, n, k, r, h => by
    rw [Expr.tokens_member] at h
    obtain ⟨x, hx, _⟩ := Expr.first o
    exact secondOK_append (by intro h'; simp [h'] at hx) (Expr.second_ok o) (by decide) n k r h
  | .optMember _ o nm, n, k, r, h => by
    rw [Expr.tokens_optMember] at h
    obtain ⟨x, hx, _⟩ := Expr.first o
    exact secondOK_append (by intro h'; simp [h'] at hx) (Expr.second_ok o) (by decide) n k r h
  | .index _ o i, n, k, r, h => by
    simp only [Expr.tokens_index, List.append_assoc, List.cons_append] at h
    obtain ⟨x, hx, _⟩ := Expr.first o
    exact secondOK_append (c := .punct "[") (by intro h'; simp [h'] at hx) (Expr.second_ok o) (by decide) n k r h
  | .optIndex _ o i, n, k, r, h => by
    simp only [Expr.tokens_optIndex, List.append_assoc, List.cons_append] at h
    obtain ⟨x, hx, _⟩ := Expr.first o
    exact secondOK_append (c := .punct "?.") (by intro h'; simp [h'] at hx) (Expr.second_ok o) (by decide) n k r h
  | .call _ c as, n, k, r, h => by
    simp only [Expr.tokens_call, List.append_assoc, List.cons_append] at h
    obtain ⟨x, hx, _⟩ := Expr.first c
    exact secondOK_append (c := .punct "(") (by intro h'; simp [h'] at hx) (Expr.second_ok c) (by decide) n k r h
  | .postfix _ op a, n, k, r, h => by
    rw [Expr.tokens_postfix] at h
    obtain ⟨x, hx, _⟩ := Expr.first a
    exact secondOK_append (by intro h'; simp [h'] at hx) (Expr.second_ok a) (by cases op <;> decide) n k r h
  | .binary _ op l rr, n, k, r, h => by
    rw [Expr.tokens_binary] at h
    obtain ⟨x, hx, _⟩ := Expr.first l
    obtain ⟨c, cs, hc, hck, _⟩ := secondOK_binOp op
    rw [hc] at h
    exact secondOK_append (by intro h'; simp [h'] at hx) (Expr.second_ok l) hck n k r (by simpa using h)
  | .asConst _ l, n, k, r, h => by
    rw [Expr.tokens_asConst] at h
    obtain ⟨x, hx, _⟩ := Expr.first l
    exact secondOK_append (by intro h'; simp [h'] at hx) (Expr.second_ok l) (by decide) n k r h
  | .satisfies _ l t, n, k, r, h => by
    rw [Expr.tokens_satisfies] at h
    obtain ⟨x, hx, _⟩ := Expr.first l
    exact secondOK_append (by intro h'; simp [h'] at hx) (Expr.second_ok l) (by decide) n k r h
  | .cond _ t a b, n, k, r, h => by
    simp only [Expr.tokens_cond, List.append_assoc, List.cons_append] at h
    obtain ⟨x, hx, _⟩ := Expr.first t
    exact secondOK_append (c := .punct "?") (by intro h'; simp [h'] at hx) (Expr.second_ok t) (by decide) n k r h
  | .assign _ op t v, n, k, r, h => by
    rw [Expr.tokens_assign] at h
    obtain ⟨x, hx, _⟩ := Expr.first t
    obtain ⟨c, cs, hc, hck, _⟩ := secondOK_assignOp op
    rw [hc] at h
    exact secondOK_append (by intro h'; simp [h'] at hx) (Expr.second_ok t) hck n k r (by simpa using h)

/-- A fragment whose brackets the pattern-parameter probe passes without
changing its depth or inspecting the continuation. -/
def ParenBalanced (ks : List TokenKind) : Prop :=
  ∀ d rest, Parse.patternArrowTail d (ks ++ rest) = Parse.patternArrowTail d rest

theorem ParenBalanced.nil : ParenBalanced [] := by intro d rest; rfl

theorem ParenBalanced.append {a b : List TokenKind}
    (ha : ParenBalanced a) (hb : ParenBalanced b) : ParenBalanced (a ++ b) := by
  intro d rest
  rw [List.append_assoc, ha, hb]

theorem ParenBalanced.one {k : TokenKind}
    (hk : k ∉ [.punct "(", .punct "[", .punct "{", .punct ")", .punct "]", .punct "}", .eof]) :
    ParenBalanced [k] := by
  intro d rest
  simp only [List.singleton_append]
  unfold Parse.patternArrowTail
  split <;> simp_all
  conv => lhs; unfold Parse.patternArrowTail
  simp only [Nat.beq_eq_true_eq]

theorem ParenBalanced.cons {k : TokenKind} {ks : List TokenKind}
    (hk : k ∉ [.punct "(", .punct "[", .punct "{", .punct ")", .punct "]", .punct "}", .eof])
    (h : ParenBalanced ks) : ParenBalanced (k :: ks) :=
  ParenBalanced.append (a := [k]) (ParenBalanced.one hk) h

theorem ParenBalanced.all : ∀ {ks : List TokenKind},
    (∀ k ∈ ks, k ∉ [.punct "(", .punct "[", .punct "{", .punct ")", .punct "]", .punct "}", .eof]) →
      ParenBalanced ks
  | [], _ => ParenBalanced.nil
  | k :: ks, h => ParenBalanced.cons (h k (by simp)) (ParenBalanced.all fun x hx => h x (by simp [hx]))

theorem ParenBalanced.semicolon : ParenBalanced [.punct ";"] :=
  ParenBalanced.one (by simp)

theorem ParenBalanced.enclosed {o c : String} {ks : List TokenKind}
    (ho : o ∈ ["(", "[", "{"]) (hc : c ∈ [")", "]", "}"])
    (h : ParenBalanced ks) : ParenBalanced (.punct o :: ks ++ [.punct c]) := by
  intro d rest
  simp at ho hc
  rcases ho with rfl | rfl | rfl <;> simp only [List.cons_append, List.append_assoc, Parse.patternArrowTail]
  all_goals rw [h]; rcases hc with rfl | rfl | rfl <;> simp [Parse.patternArrowTail]

theorem ParenBalanced.join : ∀ {xs : List (List TokenKind)},
    (∀ x ∈ xs, ParenBalanced x) → ParenBalanced (joined "," xs)
  | [], _ => ParenBalanced.nil
  | [x], h => by simpa [joined] using h x (by simp)
  | x :: y :: xs, h => by
    show ParenBalanced (x ++ .punct "," :: joined "," (y :: xs))
    exact ParenBalanced.append (h x (by simp)) (ParenBalanced.cons (by simp)
      (ParenBalanced.join fun z hz => h z (by simp at hz ⊢; rcases hz with h' | h' <;> simp [h'])))

theorem parenBalanced_binOp (op : BinOp) : ParenBalanced (symbol op.symbol) := by
  apply ParenBalanced.all
  cases op <;> simp [BinOp.symbol, symbol, Lex.reservedWords, punctWord, keywordWord]

theorem parenBalanced_assignOp (op : AssignOp) : ParenBalanced (symbol op.symbol) := by
  apply ParenBalanced.all
  cases op <;> simp [AssignOp.symbol, symbol, Lex.reservedWords, punctWord]

theorem parenBalanced_unaryOp (op : UnaryOp) : ParenBalanced (symbol op.symbol) := by
  apply ParenBalanced.all
  cases op <;> simp [UnaryOp.symbol, symbol, Lex.reservedWords, punctWord, keywordWord]

theorem parenBalanced_updateOp (op : UpdateOp) : ParenBalanced [.punct op.symbol] := by
  apply ParenBalanced.all
  cases op <;> simp [UpdateOp.symbol]

theorem parenBalanced_propertyName (n : String) : ParenBalanced (propertyName n) := by
  apply ParenBalanced.all
  unfold propertyName; split <;> simp [keywordWord, identWord]

theorem parenBalanced_key (k : PropKey) : ParenBalanced (k.words.flatten) := by
  cases k with
  | ident n => simpa [PropKey.words] using parenBalanced_propertyName n
  | string v => exact ParenBalanced.all (by simp [PropKey.words])
  | number t => exact ParenBalanced.all (by simp [PropKey.words])

mutual

/-- The brackets of a printed type do not end a parameter-list probe. -/
theorem TypeExpr.parenBalanced : ∀ t : TypeExpr, ParenBalanced t.tokens
  | .indexed _ receiver key => by
    simpa [TypeExpr.tokens, TypeExpr.words, punctWord] using
      ParenBalanced.append (TypeExpr.parenBalanced receiver)
        (ParenBalanced.enclosed (o := "[") (c := "]") (by simp) (by simp)
          (ParenBalanced.one (k := .string key) (by simp)))
  | .function sp ps result => by
    rw [tokens_function]
    have h := ParenBalanced.append
      (ParenBalanced.enclosed (o := "(") (c := ")") (by simp) (by simp)
        (ParenBalanced.join (TypeParam.parenBalancedAll ps)))
      (ParenBalanced.cons (k := .punct "=>") (by simp) (TypeExpr.parenBalanced result))
    simpa using h
  | .predicate _ _ target => by
    simpa [TypeExpr.tokens, TypeExpr.words, identWord] using
      ParenBalanced.cons (k := .ident _) (by simp) (ParenBalanced.cons (k := .ident "is") (by simp) (TypeExpr.parenBalanced target))
  | .ref _ n [] => ParenBalanced.all (by simp [TypeExpr.tokens, TypeExpr.words, identWord])
  | .ref sp n (a :: as) => by
    rw [tokens_ref sp n _ (by simp)]
    exact ParenBalanced.cons (by simp) (ParenBalanced.cons (by simp)
      (ParenBalanced.append (ParenBalanced.join (TypeExpr.parenBalancedAll (a :: as))) (ParenBalanced.one (by simp))))
  | .paren sp i => by
    rw [TypeExpr.tokens_paren]
    exact ParenBalanced.enclosed (o := "(") (c := ")") (by simp) (by simp) (TypeExpr.parenBalanced i)
  | .array sp e => by
    rw [TypeExpr.tokens_array]
    exact ParenBalanced.append (TypeExpr.parenBalanced e)
      (by simpa using ParenBalanced.enclosed (o := "[") (c := "]") (by simp) (by simp) ParenBalanced.nil)
  | .union _ [] => by simpa [TypeExpr.tokens, TypeExpr.words, separated, TypeExpr.wordsOf] using ParenBalanced.nil
  | .union sp [m] => by rw [tokens_union_one]; exact ParenBalanced.cons (by simp) (TypeExpr.parenBalanced m)
  | .union sp (m₁ :: m₂ :: ms) => by
    rw [tokens_union]; exact ParenBalanced.append (TypeExpr.parenBalanced m₁) (TypeExpr.parenBalancedBars (m₂ :: ms))
  | .keyword _ n => ParenBalanced.all (by
      simp only [TypeExpr.tokens, TypeExpr.words]; split <;> simp [keywordWord, identWord])
  | .null _ => ParenBalanced.all (by simp [TypeExpr.tokens, TypeExpr.words, keywordWord])
  | .literal _ l => ParenBalanced.all (by
      cases l <;> simp [TypeExpr.tokens, TypeExpr.words, LitType.words, keywordWord])
  | .tuple sp false es => by
    rw [tokens_tuple]
    exact ParenBalanced.enclosed (o := "[") (c := "]") (by simp) (by simp) (ParenBalanced.join (TypeExpr.parenBalancedAll es))
  | .tuple sp true es => by
    rw [tokens_readonly, tokens_tuple]
    exact ParenBalanced.cons (by simp)
      (ParenBalanced.enclosed (o := "[") (c := "]") (by simp) (by simp) (ParenBalanced.join (TypeExpr.parenBalancedAll es)))
  | .object sp fields => by
    rw [tokens_object]
    exact ParenBalanced.enclosed (o := "{") (c := "}") (by simp) (by simp)
      (TypeField.parenBalancedAll fields)

theorem TypeField.parenBalanced (field : TypeField) : ParenBalanced field.tokens := by
  cases field with
  | field sp readonly name optional type =>
    have hreadonly : ParenBalanced (if readonly then [.ident "readonly"] else []) := by
      cases readonly <;> simp [ParenBalanced.all]
    have hname := parenBalanced_propertyName name
    have hoptional : ParenBalanced (if optional then [.punct "?"] else []) := by
      cases optional <;> simp [ParenBalanced.all]
    have hcolon : ParenBalanced [.punct ":"] := ParenBalanced.one (by decide)
    have hsemi : ParenBalanced [.punct ";"] := ParenBalanced.semicolon
    have htype := TypeExpr.parenBalanced type
    cases readonly <;> cases optional <;>
      simpa [TypeField.tokens, TypeField.words, TypeExpr.tokens, identWord, punctWord, List.append_assoc] using
        hreadonly.append (hname.append (hoptional.append (hcolon.append (htype.append hsemi))))

theorem TypeField.parenBalancedAll : ∀ fields : List TypeField, ParenBalanced (TypeField.tokensOf fields)
  | [] => by simp [TypeField.tokensOf, ParenBalanced.nil]
  | field :: fields => by
    simp only [TypeField.tokensOf, List.map_cons, List.flatten_cons]
    exact ParenBalanced.append (TypeField.parenBalanced field) (TypeField.parenBalancedAll fields)

theorem TypeExpr.parenBalancedAll : ∀ ts : List TypeExpr, ∀ x ∈ ts.map TypeExpr.tokens, ParenBalanced x
  | [], _, h => by simp at h
  | t :: ts, x, h => by
    simp at h
    rcases h with rfl | h
    · exact TypeExpr.parenBalanced t
    · exact TypeExpr.parenBalancedAll ts x (by simpa using h)

theorem TypeExpr.parenBalancedBars : ∀ ts : List TypeExpr,
    ParenBalanced (ts.map fun i => .punct "|" :: i.tokens).flatten
  | [] => ParenBalanced.nil
  | t :: ts => by
    simp only [List.map_cons, List.flatten_cons]
    exact ParenBalanced.append (ParenBalanced.cons (by simp) (TypeExpr.parenBalanced t)) (TypeExpr.parenBalancedBars ts)


theorem TypeParam.parenBalancedAll : ∀ ps : List TypeParam, ∀ x ∈ ps.map TypeParam.tokens, ParenBalanced x
  | [], _, h => by simp at h
  | .param n t :: ps, x, h => by
    simp only [List.map_cons, List.mem_cons] at h
    rcases h with rfl | h
    · exact ParenBalanced.cons (by simp) (ParenBalanced.cons (by simp) (TypeExpr.parenBalanced t))
    · exact TypeParam.parenBalancedAll ps x h

end

theorem Param.parenBalanced (p : Param) : ParenBalanced p.words.flatten := by
  obtain ⟨_, n, o, ty, _⟩ := p
  cases o <;> cases ty with
  | none => exact ParenBalanced.all (by simp [Param.words, optionalMark, typeAnnotation, identWord, punctWord])
  | some t =>
    first
    | have := ParenBalanced.cons (k := .ident n) (by simp) (ParenBalanced.cons (k := .punct ":") (by simp) (TypeExpr.parenBalanced t))
      simpa [Param.words, optionalMark, typeAnnotation, identWord, punctWord, TypeExpr.tokens] using this
    | have := ParenBalanced.cons (k := .ident n) (by simp) (ParenBalanced.cons (k := .punct "?") (by simp)
        (ParenBalanced.cons (k := .punct ":") (by simp) (TypeExpr.parenBalanced t)))
      simpa [Param.words, optionalMark, typeAnnotation, identWord, punctWord, TypeExpr.tokens] using this

theorem ArrayPattern.parenBalanced (p : ArrayPattern) : ParenBalanced p.words.flatten := by
  obtain ⟨inner, h, hk⟩ := p.words_inner
  rw [h]
  exact ParenBalanced.enclosed (by simp) (by simp) (ParenBalanced.all fun k hk' => by
    have := (hk k hk').not
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at this ⊢
    exact ⟨this.1, this.2.1, this.2.2.1, this.2.2.2.1, this.2.2.2.2.1, this.2.2.2.2.2.1, this.2.2.2.2.2.2.2⟩)

theorem Param.bindingWords_parenBalanced (p : Param) : ParenBalanced p.bindingWords.flatten := by
  unfold Param.bindingWords
  split
  · exact p.parenBalanced
  · rename_i pat _
    cases ht : p.type with
    | none => simpa [typeAnnotation] using pat.parenBalanced
    | some t =>
      have := ParenBalanced.append pat.parenBalanced (ParenBalanced.cons (k := .punct ":") (by simp) (TypeExpr.parenBalanced t))
      simpa [typeAnnotation, punctWord, TypeExpr.tokens] using this

/-! ### The body of an arrow function in braces

`ParenBalanced` and `Neutral` hold for the same reasons: brackets match, and
every other token keeps them. `TokPred` names those reasons once, so the
lemmas about the words of a statement serve both. -/

/-- A property of printed tokens that matching brackets, the other tokens, and
the printed types, parameters and array bindings keep. -/
structure TokPred (P : List TokenKind → Prop) : Prop where
  nil : P []
  append : ∀ {a b : List TokenKind}, P a → P b → P (a ++ b)
  one : ∀ {k : TokenKind}, k ∉ [.punct "(", .punct "[", .punct "{", .punct ")", .punct "]", .punct "}", .eof] → P [k]
  enclosed : ∀ {o c : String} {ks : List TokenKind}, o ∈ ["(", "[", "{"] → c ∈ [")", "]", "}"] → P ks →
    P (.punct o :: (ks ++ [.punct c]))
  type : ∀ t : TypeExpr, P t.tokens
  param : ∀ p : Param, P p.words.flatten
  pattern : ∀ p : ArrayPattern, P p.words.flatten

theorem TokPred.cons {P : List TokenKind → Prop} (hP : TokPred P) {k : TokenKind} {ks : List TokenKind}
    (hk : k ∉ [.punct "(", .punct "[", .punct "{", .punct ")", .punct "]", .punct "}", .eof]) (h : P ks) :
    P (k :: ks) :=
  hP.append (a := [k]) (hP.one hk) h

theorem TokPred.join {P : List TokenKind → Prop} (hP : TokPred P) : ∀ {xs : List (List TokenKind)},
    (∀ x ∈ xs, P x) → P (joined "," xs)
  | [], _ => hP.nil
  | [x], h => by simpa [joined] using h x (by simp)
  | x :: y :: xs, h => by
    show P (x ++ .punct "," :: joined "," (y :: xs))
    exact hP.append (h x (by simp)) (hP.cons (by simp)
      (TokPred.join hP fun z hz => h z (by simp at hz ⊢; rcases hz with h' | h' <;> simp [h'])))

theorem TokPred.kind {P : List TokenKind → Prop} (hP : TokPred P) (k : VarKind) : P k.word := by
  cases k <;> exact hP.one (by simp)

theorem TokPred.typeAnn {P : List TokenKind → Prop} (hP : TokPred P) :
    ∀ ty : Option TypeExpr, P (typeAnnotation ty).flatten
  | none => by simpa [typeAnnotation] using hP.nil
  | some t => by
    simpa [typeAnnotation, punctWord, TypeExpr.tokens] using hP.cons (k := .punct ":") (by simp) (hP.type t)

theorem TokPred.typeParams {P : List TokenKind → Prop} (hP : TokPred P) :
    ∀ ns : List String, P (typeParamWords ns).flatten
  | [] => by simpa [typeParamWords] using hP.nil
  | n :: ns => by
    have h := hP.cons (k := .punct "<") (by simp) (hP.append
      (hP.join (xs := (n :: ns).map fun k => [TokenKind.ident k])
        (fun x hx => by
          simp only [List.mem_map] at hx
          obtain ⟨k, _, rfl⟩ := hx
          exact hP.one (by simp)))
      (hP.one (k := .punct ">") (by simp)))
    simpa [typeParamWords, enclose, punctWord, identWord, separated_flatten, List.map_map,
      Function.comp_def] using h

theorem TokPred.params {P : List TokenKind → Prop} (hP : TokPred P) (ps : List Param) :
    P (enclose "(" ")" (ps.map Param.words)).flatten := by
  have h := hP.enclosed (o := "(") (c := ")") (by simp) (by simp)
    (hP.join (xs := ps.map fun p => p.words.flatten) (fun x hx => by
      simp only [List.mem_map] at hx
      obtain ⟨p, _, rfl⟩ := hx
      exact hP.param p))
  simpa [enclose, punctWord, separated_flatten, List.map_map, Function.comp_def] using h

/-- The property for an optional expression. -/
def OptP (P : List TokenKind → Prop) : Option Expr → Prop
  | none => True
  | some e => P e.tokens

theorem TokPred.semi {P : List TokenKind → Prop} (hP : TokPred P) : P [.punct ";"] := hP.one (by simp)

theorem TokPred.opt {P : List TokenKind → Prop} (hP : TokPred P) :
    ∀ (o : Option Expr), OptP P o → P (match o with | some e => e.words | none => []).flatten
  | none, _ => hP.nil
  | some _, h => h

theorem TokPred.decl {P : List TokenKind → Prop} (hP : TokPred P) (k : VarKind) (n : String)
    (ty : Option TypeExpr) (i : Option Expr) (h : OptP P i) :
    P ([k.word, identWord n] ++ typeAnnotation ty ++
      (match i with | some e => punctWord "=" :: e.words | none => []) ++ [punctWord ";"]).flatten := by
  cases i with
  | none =>
    simpa [identWord, punctWord] using
      hP.append (hP.kind k) (hP.cons (k := .ident n) (by simp) (hP.append (hP.typeAnn ty) hP.semi))
  | some e =>
    have h : P e.tokens := h
    simpa [identWord, punctWord, Expr.tokens] using
      hP.append (hP.kind k) (hP.cons (k := .ident n) (by simp) (hP.append (hP.typeAnn ty)
        (hP.cons (k := .punct "=") (by simp) (hP.append h hP.semi))))

mutual

/-- Statement lines preserve a token property when their expressions do.
The size bound lets callers recurse on those expressions. -/
theorem TokPred.stmtLines {P : List TokenKind → Prop} (hP : TokPred P) :
    ∀ (s : Stmt) (d : Nat), (∀ e : Expr, sizeOf e < sizeOf s → P e.tokens) →
      P ((s.lines d).flatMap fun l => l.2.flatten)
  | .varDecl _ ⟨k, n, ty, i⟩, d, h => by
    have hi : OptP P i := by
      cases i with
      | none => trivial
      | some e => exact h e (by simp; omega)
    cases i <;> simpa [Stmt.lines, VarDecl.words] using hP.decl k n ty _ hi
  | .destructure _ k p ty init, d, h => by
    have := hP.append (hP.kind k) (hP.append (hP.pattern p) (hP.append (hP.typeAnn ty)
      (hP.cons (k := .punct "=") (by simp) (hP.append (h init (by simp; omega)) hP.semi))))
    simpa [Stmt.lines, destructureWords, Expr.tokens, punctWord] using this
  | .objectDestructure _ k p ty init, d, h => by
    have := hP.append (hP.kind k) (hP.append (h p (by simp; omega)) (hP.append (hP.typeAnn ty)
      (hP.cons (k := .punct "=") (by simp) (hP.append (h init (by simp; omega)) hP.semi))))
    simpa [Stmt.lines, objectDestructureWords, Expr.tokens, punctWord] using this
  | .exprStmt _ e, d, h => by
    simpa [Stmt.lines, Expr.tokens, punctWord] using hP.append (h e (by simp; omega)) hP.semi
  | .throwStmt _ e, d, h => by
    simpa [Stmt.lines, Expr.tokens, punctWord, keywordWord] using
      hP.cons (k := .keyword "throw") (by simp) (hP.append (h e (by simp; omega)) hP.semi)
  | .returnStmt _ none, d, _ => by
    simpa [Stmt.lines, punctWord, keywordWord] using hP.cons (k := .keyword "return") (by simp) hP.semi
  | .returnStmt _ (some e), d, h => by
    simpa [Stmt.lines, Expr.tokens, punctWord, keywordWord] using
      hP.cons (k := .keyword "return") (by simp) (hP.append (h e (by simp; omega)) hP.semi)
  | .ifStmt _ test t none, d, h => by
    have ht := hP.stmtLines t (d + 1) (fun e he => h e (by simp_all; omega))
    simpa [Stmt.lines, Expr.tokens, punctWord, keywordWord] using
      hP.cons (k := .keyword "if") (by simp)
        (hP.append (hP.enclosed (o := "(") (c := ")") (by simp) (by simp) (h test (by simp; omega))) ht)
  | .ifStmt _ test t (some e), d, h => by
    have ht := hP.stmtLines t (d + 1) (fun x hx => h x (by simp_all; omega))
    have he := hP.stmtLines e (d + 1) (fun x hx => h x (by simp_all; omega))
    simpa [Stmt.lines, Expr.tokens, punctWord, keywordWord] using
      hP.cons (k := .keyword "if") (by simp)
        (hP.append (hP.enclosed (o := "(") (c := ")") (by simp) (by simp) (h test (by simp; omega)))
          (hP.append ht (hP.cons (k := .keyword "else") (by simp) he)))
  | .forOfStmt _ k n it body, d, h => by
    have hb := hP.stmtLines body (d + 1) (fun e he => h e (by simp_all; omega))
    simpa [Stmt.lines, Expr.tokens, punctWord, keywordWord, identWord] using
      hP.cons (k := .keyword "for") (by simp) (hP.append (hP.enclosed (o := "(") (c := ")") (by simp) (by simp)
        (hP.append (hP.kind k) (hP.cons (k := .ident n) (by simp)
          (hP.cons (k := .ident "of") (by simp) (h it (by simp; omega)))))) hb)
  | .forOfPattern _ k p it body, d, h => by
    have hb := hP.stmtLines body (d + 1) (fun e he => h e (by simp_all; omega))
    simpa [Stmt.lines, Expr.tokens, punctWord, keywordWord, identWord] using
      hP.cons (k := .keyword "for") (by simp) (hP.append (hP.enclosed (o := "(") (c := ")") (by simp) (by simp)
        (hP.append (hP.kind k) (hP.append (hP.pattern p)
          (hP.cons (k := .ident "of") (by simp) (h it (by simp; omega)))))) hb)
  | .whileStmt _ it body, d, h => by
    have hb := hP.stmtLines body (d + 1) (fun e he => h e (by simp_all; omega))
    simpa [Stmt.lines, Expr.tokens, punctWord, keywordWord] using
      hP.cons (k := .keyword "while") (by simp)
        (hP.append (hP.enclosed (o := "(") (c := ")") (by simp) (by simp) (h it (by simp; omega))) hb)
  | .forStmt _ init test update body, d, h => by
    have hb := hP.stmtLines body (d + 1) (fun e he => h e (by simp_all; omega))
    have ht : OptP P test := by
      cases test with
      | none => trivial
      | some e => exact h e (by simp; omega)
    have hu : OptP P update := by
      cases update with
      | none => trivial
      | some e => exact h e (by simp; omega)
    have hrest := hP.append (hP.opt test ht) (hP.cons (k := .punct ";") (by simp) (hP.opt update hu))
    rcases init with _ | ⟨k, n, ty, i⟩
    · have := hP.cons (k := .keyword "for") (by simp) (hP.append (hP.enclosed (o := "(") (c := ")") (by simp) (by simp)
        (hP.append hP.semi hrest)) hb)
      cases test <;> cases update <;>
        simpa [Stmt.lines, forInitWords, optWords, punctWord, keywordWord] using this
    · have hi : OptP P i := by
        cases i with
        | none => trivial
        | some e => exact h e (by simp; omega)
      have := hP.cons (k := .keyword "for") (by simp) (hP.append (hP.enclosed (o := "(") (c := ")") (by simp) (by simp)
        (hP.append (hP.decl k n ty i hi) hrest)) hb)
      cases i <;> cases test <;> cases update <;>
        simpa [Stmt.lines, forInitWords, VarDecl.words, optWords, punctWord, keywordWord] using this
  | .block _ body, d, h => by
    have hb := hP.stmtLinesOf body (d + 1) (fun e he => h e (by simp_all; omega))
    simpa [Stmt.lines, punctWord] using hP.enclosed (o := "{") (c := "}") (by simp) (by simp) hb
  | .breakStmt _, d, _ => by
    simpa [Stmt.lines, punctWord, keywordWord] using hP.cons (k := .keyword "break") (by simp) hP.semi
  | .continueStmt _, d, _ => by
    simpa [Stmt.lines, punctWord, keywordWord] using hP.cons (k := .keyword "continue") (by simp) hP.semi
  | .empty _, d, _ => by simpa [Stmt.lines, punctWord] using hP.semi
  | .switchStmt _ disc cs, d, h => by
    have hc := hP.clauseLines cs (d + 1) (fun e he => h e (by simp_all; omega))
    simpa [Stmt.lines, Expr.tokens, punctWord, keywordWord] using
      hP.cons (k := .keyword "switch") (by simp)
        (hP.append (hP.enclosed (o := "(") (c := ")") (by simp) (by simp) (h disc (by simp; omega)))
          (hP.enclosed (o := "{") (c := "}") (by simp) (by simp) hc))
  | .tryCatch _ b n hd, d, h => by
    have hb := hP.stmtLines b d (fun e he => h e (by simp_all; omega))
    have hh := hP.stmtLines hd d (fun e he => h e (by simp_all; omega))
    simpa [Stmt.lines, punctWord, keywordWord, identWord] using
      hP.cons (k := .keyword "try") (by simp) (hP.append hb (hP.cons (k := .keyword "catch") (by simp)
        (hP.append (hP.enclosed (o := "(") (c := ")") (by simp) (by simp) (hP.one (k := .ident n) (by simp))) hh)))
  | .funDecl _ n tps ps rt body, d, h => by
    have hb := hP.stmtLines body d (fun e he => h e (by simp_all; omega))
    simpa [Stmt.lines, punctWord, keywordWord, identWord] using
      hP.cons (k := .keyword "function") (by simp) (hP.cons (k := .ident n) (by simp) (hP.append (hP.typeParams tps)
        (hP.append (hP.params ps) (hP.append (hP.typeAnn rt) hb))))

theorem TokPred.stmtLinesOf {P : List TokenKind → Prop} (hP : TokPred P) :
    ∀ (ss : List Stmt) (d : Nat), (∀ e : Expr, sizeOf e < sizeOf ss → P e.tokens) →
      P ((Stmt.linesOf d ss).flatMap fun l => l.2.flatten)
  | [], _, _ => hP.nil
  | s :: ss, d, h => by
    have hs := hP.stmtLines s d (fun e he => h e (by simp_all; omega))
    have ht := hP.stmtLinesOf ss d (fun e he => h e (by simp_all; omega))
    simpa [Stmt.linesOf] using hP.append hs ht

theorem TokPred.clauseLines {P : List TokenKind → Prop} (hP : TokPred P) :
    ∀ (cs : List (Option Expr × List Stmt)) (d : Nat),
      (∀ e : Expr, sizeOf e < sizeOf cs → P e.tokens) →
      P ((Stmt.clauseLines d cs).flatMap fun l => l.2.flatten)
  | [], _, _ => hP.nil
  | (test, body) :: cs, d, h => by
    have hb := hP.stmtLinesOf body (d + 1) (fun e he => h e (by simp_all; omega))
    have hc := hP.clauseLines cs d (fun e he => h e (by simp_all; omega))
    cases test with
    | none =>
      simpa [Stmt.clauseLines, clauseHead, punctWord, keywordWord] using
        hP.cons (k := .keyword "default") (by simp) (hP.cons (k := .punct ":") (by simp) (hP.append hb hc))
    | some e =>
      simpa [Stmt.clauseLines, clauseHead, punctWord, keywordWord, Expr.tokens] using
        hP.cons (k := .keyword "case") (by simp) (hP.append (h e (by simp; omega))
          (hP.cons (k := .punct ":") (by simp) (hP.append hb hc)))

end

theorem ParenBalanced.tokPred : TokPred ParenBalanced where
  nil := ParenBalanced.nil
  append := ParenBalanced.append
  one := ParenBalanced.one
  enclosed ho hc h := by simpa using ParenBalanced.enclosed ho hc h
  type := TypeExpr.parenBalanced
  param := Param.parenBalanced
  pattern := ArrayPattern.parenBalanced

mutual

/-- The brackets of a printed expression do not end a parameter-list probe. -/
theorem Expr.parenBalanced : ∀ e : Expr, ParenBalanced e.tokens
  | .ident _ n => ParenBalanced.all (by simp [Expr.tokens, Expr.words, identWord])
  | .regexp .. | .number .. | .bigint .. | .string .. | .null _ | .this _ => ParenBalanced.all (by simp [Expr.tokens, Expr.words, keywordWord])
  | .bool _ b => ParenBalanced.all (by cases b <;> simp [Expr.tokens, Expr.words, keywordWord])
  | .array _ es => by
    have h := ParenBalanced.enclosed (o := "[") (c := "]") (by simp) (by simp) (ParenBalanced.join (Expr.parenBalancedAll es))
    simpa [Expr.tokens, Expr.words, enclose, punctWord, separated_flatten, Expr.wordsOf_eq, List.map_map,
      Function.comp_def] using h
  | .object _ ps => by
    have h := ParenBalanced.enclosed (o := "{") (c := "}") (by simp) (by simp) (ParenBalanced.join (Property.parenBalancedAll ps))
    simpa [Expr.tokens, Expr.words, enclose, punctWord, separated_flatten, Property.wordsOf_eq, List.map_map,
      Function.comp_def] using h
  | .paren _ i => by
    have h := ParenBalanced.enclosed (o := "(") (c := ")") (by simp) (by simp) (Expr.parenBalanced i)
    simpa [Expr.tokens, Expr.words, punctWord] using h
  | .new sp c ts as => by
    rw [Expr.tokens_new]
    exact ParenBalanced.cons (by simp) (ParenBalanced.append (TypeExpr.parenBalanced (.ref sp c ts))
      (ParenBalanced.enclosed (o := "(") (c := ")") (by simp) (by simp) (ParenBalanced.join (Expr.parenBalancedAll as))))
  | .member _ o n => by
    have h := ParenBalanced.append (Expr.parenBalanced o) (ParenBalanced.cons (k := .punct ".") (by simp) (parenBalanced_propertyName n))
    simpa [Expr.tokens, Expr.words, punctWord] using h
  | .optMember _ o n => by
    have h := ParenBalanced.append (Expr.parenBalanced o) (ParenBalanced.cons (k := .punct "?.") (by simp) (parenBalanced_propertyName n))
    simpa [Expr.tokens, Expr.words, punctWord] using h
  | .index _ o i => by
    have h := ParenBalanced.append (Expr.parenBalanced o)
      (ParenBalanced.enclosed (o := "[") (c := "]") (by simp) (by simp) (Expr.parenBalanced i))
    simpa [Expr.tokens, Expr.words, punctWord] using h
  | .optIndex _ o i => by
    have h := ParenBalanced.append (Expr.parenBalanced o) (ParenBalanced.cons (k := .punct "?.") (by simp)
      (ParenBalanced.enclosed (o := "[") (c := "]") (by simp) (by simp) (Expr.parenBalanced i)))
    simpa [Expr.tokens, Expr.words, punctWord] using h
  | .call _ c as => by
    have h := ParenBalanced.append (Expr.parenBalanced c)
      (ParenBalanced.enclosed (o := "(") (c := ")") (by simp) (by simp) (ParenBalanced.join (Expr.parenBalancedAll as)))
    simpa [Expr.tokens, Expr.words, enclose, punctWord, separated_flatten, Expr.wordsOf_eq, List.map_map,
      Function.comp_def] using h
  | .unary _ op a => by
    have h := ParenBalanced.append (parenBalanced_unaryOp op) (Expr.parenBalanced a)
    simpa [Expr.tokens, Expr.words] using h
  | .prefix _ op a => by
    have h := ParenBalanced.append (parenBalanced_updateOp op) (Expr.parenBalanced a)
    simpa [Expr.tokens, Expr.words, punctWord] using h
  | .postfix _ op a => by
    have h := ParenBalanced.append (Expr.parenBalanced a) (parenBalanced_updateOp op)
    simpa [Expr.tokens, Expr.words, punctWord] using h
  | .binary _ op l r => by
    have h := ParenBalanced.append (Expr.parenBalanced l) (ParenBalanced.append (parenBalanced_binOp op) (Expr.parenBalanced r))
    simpa [Expr.tokens, Expr.words] using h
  | .asConst _ l => by
    have h := ParenBalanced.append (Expr.parenBalanced l) (ParenBalanced.all (ks := [.ident "as", .keyword "const"]) (by simp))
    rw [Expr.tokens_asConst]; exact h
  | .satisfies _ l t => by
    have h := ParenBalanced.append (Expr.parenBalanced l) (ParenBalanced.cons (k := .ident "satisfies") (by simp) (TypeExpr.parenBalanced t))
    rw [Expr.tokens_satisfies]; exact h
  | .spread _ v => by
    have h := ParenBalanced.cons (k := .punct "...") (by simp) (Expr.parenBalanced v)
    simpa [Expr.tokens, Expr.words, punctWord] using h
  | .cond _ t a b => by
    have h := ParenBalanced.append (Expr.parenBalanced t) (ParenBalanced.cons (k := .punct "?") (by simp)
      (ParenBalanced.append (Expr.parenBalanced a) (ParenBalanced.cons (k := .punct ":") (by simp) (Expr.parenBalanced b))))
    simpa [Expr.tokens, Expr.words, punctWord] using h
  | .assign _ op t v => by
    have h := ParenBalanced.append (Expr.parenBalanced t) (ParenBalanced.append (parenBalanced_assignOp op) (Expr.parenBalanced v))
    simpa [Expr.tokens, Expr.words] using h
  | .arrow _ parens ps b => by
    have hb := ParenBalanced.cons (k := .punct "=>") (by simp) (Expr.parenBalanced b)
    rw [Expr.tokens_arrow]
    rcases arrowParams_cases parens ps with ⟨p, _, _, hp⟩ | hp
    · rw [hp]; exact ParenBalanced.append (ParenBalanced.all (by simp [identWord])) hb
    · rw [hp, enclose_params_flatten]
      have h := ParenBalanced.append (ParenBalanced.enclosed (o := "(") (c := ")") (by simp) (by simp)
        (ParenBalanced.join (xs := ps.map fun p => p.bindingWords.flatten)
          (fun x hx => by simp at hx; obtain ⟨p, _, rfl⟩ := hx; exact Param.bindingWords_parenBalanced p))) hb
      simpa using h
  | .arrowBlock _ parens ps b => by
    have hb := ParenBalanced.cons (k := .punct "=>") (by simp) (Stmt.parenBalanced b)
    rw [Expr.tokens_arrowBlock]
    rcases arrowParams_cases parens ps with ⟨p, _, _, hp⟩ | hp
    · rw [hp]; exact ParenBalanced.append (ParenBalanced.all (by simp [identWord])) hb
    · rw [hp, enclose_params_flatten]
      have h := ParenBalanced.append (ParenBalanced.enclosed (o := "(") (c := ")") (by simp) (by simp)
        (ParenBalanced.join (xs := ps.map fun p => p.bindingWords.flatten)
          (fun x hx => by simp at hx; obtain ⟨p, _, rfl⟩ := hx; exact Param.bindingWords_parenBalanced p))) hb
      simpa using h

termination_by e => sizeOf e

theorem Expr.parenBalancedAll : ∀ es : List Expr, ∀ x ∈ es.map Expr.tokens, ParenBalanced x
  | [], _, h => by simp at h
  | e :: es, x, h => by
    simp at h
    rcases h with rfl | h
    · exact Expr.parenBalanced e
    · exact Expr.parenBalancedAll es x (by simpa using h)
termination_by es _ _ => sizeOf es

theorem Property.parenBalanced : ∀ q : Property, ParenBalanced q.tokens
  | .shorthand _ n => ParenBalanced.all (by simp [Property.tokens, Property.words, identWord])
  | .keyValue _ k v => by
    have h := ParenBalanced.append (parenBalanced_key k) (ParenBalanced.cons (k := .punct ":") (by simp) (Expr.parenBalanced v))
    simpa [Property.tokens, Property.words, punctWord] using h
  | .spread _ v => by
    have h := ParenBalanced.cons (k := .punct "...") (by simp) (Expr.parenBalanced v)
    simpa [Property.tokens, Property.words, punctWord] using h

termination_by p => sizeOf p

theorem Property.parenBalancedAll : ∀ ps : List Property, ∀ x ∈ ps.map Property.tokens, ParenBalanced x
  | [], _, h => by simp at h
  | p :: ps, x, h => by
    simp at h
    rcases h with rfl | h
    · exact Property.parenBalanced p
    · exact Property.parenBalancedAll ps x (by simpa using h)
termination_by ps _ _ => sizeOf ps

theorem Stmt.parenBalanced (s : Stmt) : ParenBalanced s.blockWords.flatten := by
  rw [s.blockWords_tokens_lines 0]
  exact ParenBalanced.tokPred.stmtLines s 0 (fun e _ => Expr.parenBalanced e)
termination_by sizeOf s

end

theorem Stmt.parenBalancedOf (ss : List Stmt) : ParenBalanced (Stmt.blockWordsOf ss).flatten := by
  rw [Stmt.blockWordsOf_tokens_lines ss 0]
  exact ParenBalanced.tokPred.stmtLinesOf ss 0 (fun e _ => Expr.parenBalanced e)

theorem Stmt.parenBalancedClauses (cs : List (Option Expr × List Stmt)) :
    ParenBalanced (Stmt.clauseBlockWords cs).flatten := by
  rw [Stmt.clauseBlockWords_tokens_lines cs 0]
  exact ParenBalanced.tokPred.clauseLines cs 0 (fun e _ => Expr.parenBalanced e)

/-- Once the matching parenthesis and its next token have been seen, the
pattern probe does not inspect any later token. -/
theorem patternArrowTail_matching {inside : List TokenKind} (h : ParenBalanced inside)
    (after : List TokenKind) :
    Parse.patternArrowTail 0 (inside ++ .punct ")" :: after) =
      (after.head? == some (.punct "=>")) := by
  rw [h]
  simp [Parse.patternArrowTail]

/-- An arrow function starts the tokens of `e`, at the end of the chain of
left operands, callees and objects that the tokens of `e` start with. -/
def Expr.leftArrow : Expr → Bool
  | .arrow .. => true
  | .arrowBlock .. => true
  | .member _ o _ | .optMember _ o _ | .index _ o _ | .optIndex _ o _ | .call _ o _ | .postfix _ _ o | .binary _ _ o _
  | .cond _ o _ _ | .assign _ _ o _ | .asConst _ o | .satisfies _ o _ => o.leftArrow
  | _ => false

theorem arrowStart_cons {k : TokenKind} (hk : ∀ n, k ≠ .ident n) (hp : k ≠ .punct "(") (ks : List TokenKind) :
    Parse.arrowStart (k :: ks) = false := by
  cases ks with
  | nil => cases k <;> simp_all [Parse.arrowStart, Parse.namedArrowStart]
  | cons b ks =>
    cases k <;> simp_all [Parse.arrowStart, Parse.namedArrowStart]

theorem arrowStart_append {a b : List TokenKind} {c : TokenKind}
    (ha : ∀ after : List TokenKind, after.head? ≠ some (.punct "=>") → Parse.arrowStart (a ++ after) = false)
    (hc : c ≠ .punct "=>") : Parse.arrowStart (a ++ c :: b) = false :=
  ha _ (by simpa using hc)

/-- `arrowStart` finds no arrow function at an expression whose tokens start
with none, when no `=>` follows it. -/
theorem Expr.arrowStart_false : ∀ e : Expr, e.leftArrow = false → ∀ after : List TokenKind,
    after.head? ≠ some (.punct "=>") → Parse.arrowStart (e.tokens ++ after) = false
  | .ident _ n, _, after, ha => by
    cases after with
    | nil => rfl
    | cons b after => simp_all [Expr.tokens, Expr.words, identWord, Parse.arrowStart, Parse.namedArrowStart]
  | .regexp .., _, after, _ | .number .., _, after, _ | .bigint .., _, after, _ | .string .., _, after, _ | .null _, _, after, _ | .this _, _, after, _ =>
    arrowStart_cons (by simp) (by simp) _
  | .bool _ b, _, after, _ => by cases b <;> exact arrowStart_cons (by simp) (by simp) _
  | .array .., _, after, _ => by rw [Expr.tokens_array]; exact arrowStart_cons (by simp) (by simp) _
  | .object .., _, after, _ => by rw [Expr.tokens_object]; exact arrowStart_cons (by simp) (by simp) _
  | .new .., _, after, _ => by
    rw [Expr.tokens_new, List.cons_append]; exact arrowStart_cons (by simp) (by simp) _
  | .spread _ e, _, after, _ => by
    simp only [Expr.tokens, Expr.words, punctWord, List.flatten_cons, List.cons_append, List.nil_append]
    exact arrowStart_cons (by simp) (by simp) _
  | .unary _ op a, _, after, _ => by
    obtain ⟨k, ks, hk, hn, hp⟩ := unary_notIdent op
    rw [Expr.tokens_unary, hk]; exact arrowStart_cons hn hp _
  | .prefix _ op a, _, after, _ => by
    cases op <;> rw [Expr.tokens_prefix] <;> exact arrowStart_cons (by simp [UpdateOp.symbol]) (by simp [UpdateOp.symbol]) _
  | .arrow .., h, _, _ => by simp [Expr.leftArrow] at h
  | .arrowBlock .., h, _, _ => by simp [Expr.leftArrow] at h
  | .paren _ i, _, after, ha => by
    rw [Expr.tokens_paren]
    simp only [List.cons_append, Parse.arrowStart, Bool.or_eq_false_iff]
    constructor
    · obtain ⟨k, hk, hks⟩ := Expr.first i
      obtain ⟨r, hr⟩ : ∃ r, i.tokens = k :: r := by
        cases h : i.tokens with
        | nil => simp [h] at hk
        | cons x r => simp [h] at hk; exact ⟨r, by rw [hk]⟩
      have hk' : k ≠ .punct ")" := by intro h; rw [h] at hks; simp [startsExpr] at hks
      rw [hr]
      by_cases hid : ∃ n, k = .ident n
      · obtain ⟨n, rfl⟩ := hid
        cases r with
        | nil => cases after with
          | nil => simp [Parse.namedArrowStart]
          | cons d after => simp_all [Parse.namedArrowStart]
        | cons c r =>
          have hc := Expr.second_ok i n c r hr
          simp [secondOK] at hc
          simp [Parse.namedArrowStart, hc.1.1, hc.1.2, hc.2]
      · have hid' : ∀ n, k ≠ .ident n := fun n h => hid ⟨n, h⟩
        cases k <;> simp_all [Parse.namedArrowStart]
    · rw [List.append_assoc, List.singleton_append, patternArrowTail_matching (Expr.parenBalanced i)]
      simp [ha]
  | .member _ o nm, h, after, _ => by
    rw [Expr.tokens_member, List.append_assoc]
    exact arrowStart_append (Expr.arrowStart_false o (by simpa [Expr.leftArrow] using h)) (by simp)
  | .optMember _ o nm, h, after, _ => by
    rw [Expr.tokens_optMember, List.append_assoc]
    exact arrowStart_append (Expr.arrowStart_false o (by simpa [Expr.leftArrow] using h)) (by simp)
  | .index _ o i, h, after, _ => by
    simp only [Expr.tokens_index, List.append_assoc, List.cons_append]
    exact arrowStart_append (Expr.arrowStart_false o (by simpa [Expr.leftArrow] using h)) (by simp)
  | .optIndex _ o i, h, after, _ => by
    simp only [Expr.tokens_optIndex, List.append_assoc, List.cons_append]
    exact arrowStart_append (Expr.arrowStart_false o (by simpa [Expr.leftArrow] using h)) (by simp)
  | .call _ c as, h, after, _ => by
    simp only [Expr.tokens_call, List.append_assoc, List.cons_append]
    exact arrowStart_append (Expr.arrowStart_false c (by simpa [Expr.leftArrow] using h)) (by simp)
  | .postfix _ op a, h, after, _ => by
    rw [Expr.tokens_postfix, List.append_assoc]
    exact arrowStart_append (Expr.arrowStart_false a (by simpa [Expr.leftArrow] using h))
      (by cases op <;> simp [UpdateOp.symbol])
  | .binary _ op l r, h, after, _ => by
    rw [Expr.tokens_binary]
    obtain ⟨c, cs, hc, _, hck⟩ := secondOK_binOp op
    rw [hc]
    simpa using arrowStart_append (b := cs ++ r.tokens ++ after)
      (Expr.arrowStart_false l (by simpa [Expr.leftArrow] using h)) hck
  | .asConst _ l, h, after, _ => by
    rw [Expr.tokens_asConst, List.append_assoc]
    exact arrowStart_append (Expr.arrowStart_false l (by simpa [Expr.leftArrow] using h)) (by simp)
  | .satisfies _ l t, h, after, _ => by
    rw [Expr.tokens_satisfies, List.append_assoc]
    exact arrowStart_append (Expr.arrowStart_false l (by simpa [Expr.leftArrow] using h)) (by simp)
  | .cond _ t a b, h, after, _ => by
    simp only [Expr.tokens_cond, List.append_assoc, List.cons_append]
    exact arrowStart_append (Expr.arrowStart_false t (by simpa [Expr.leftArrow] using h)) (by simp)
  | .assign _ op t v, h, after, _ => by
    rw [Expr.tokens_assign]
    obtain ⟨c, cs, hc, _, hck⟩ := secondOK_assignOp op
    rw [hc]
    simpa using arrowStart_append (b := cs ++ v.tokens ++ after)
      (Expr.arrowStart_false t (by simpa [Expr.leftArrow] using h)) hck

/-- Below the level of assignments, no well-formed expression starts with an
arrow function. -/
theorem Expr.leftArrow_wf {T : Edition} : ∀ (e : Expr) (level : Level), e.wfAt T level = true →
    level ≠ .assign → e.leftArrow = false
  | .arrow .., level, h, hl => by cases level <;> simp_all [Expr.wfAt]
  | .arrowBlock .., level, h, hl => by cases level <;> simp_all [Expr.wfAt]
  | .this .., level, h, _ => by cases level <;> simp_all [Expr.wfAt, Expr.leftArrow]
  | .member _ o _, level, h, _ | .index _ o _, level, h, _ | .call _ o _, level, h, _ => by
    have : o.wfAt T .lhs = true := by cases level <;> simp_all [Expr.wfAt]
    simpa [Expr.leftArrow] using Expr.leftArrow_wf o .lhs this (by simp)
  | .optMember _ o _, level, h, _ | .optIndex _ o _, level, h, _ => by
    have : o.wfAt T .lhs = true := by cases level <;> simp_all [Expr.wfAt]
    simpa [Expr.leftArrow] using Expr.leftArrow_wf o .lhs this (by simp)
  | .postfix _ _ o, level, h, _ => by
    have : o.wfAt T .lhs = true := by cases level <;> simp_all [Expr.wfAt]
    simpa [Expr.leftArrow] using Expr.leftArrow_wf o .lhs this (by simp)
  | .binary _ _ o _, level, h, hl => by
    have : ∃ m, o.wfAt T (.bin m) = true := by
      cases level with
      | assign => exact absurd rfl hl
      | cond => simp only [Expr.wfAt, Bool.and_eq_true] at h; exact ⟨0, h.1.1.1.1.2⟩
      | bin m => simp only [Expr.wfAt, Bool.and_eq_true] at h; exact ⟨m, h.1.1.1.1.2⟩
      | _ => simp [Expr.wfAt] at h
    obtain ⟨m, hm⟩ := this
    simpa [Expr.leftArrow] using Expr.leftArrow_wf o (.bin m) hm (by simp)
  | .asConst _ o, level, h, hl => by
    have : ∃ m, o.wfAt T (.bin m) = true := by
      cases level with
      | assign => exact absurd rfl hl
      | cond => simp only [Expr.wfAt, Bool.and_eq_true] at h; exact ⟨0, h.1.2⟩
      | bin m => simp only [Expr.wfAt, Bool.and_eq_true] at h; exact ⟨m, h.1.2⟩
      | _ => simp [Expr.wfAt] at h
    obtain ⟨m, hm⟩ := this
    simpa [Expr.leftArrow] using Expr.leftArrow_wf o (.bin m) hm (by simp)
  | .satisfies _ o _, level, h, hl => by
    have : ∃ m, o.wfAt T (.bin m) = true := by
      cases level with
      | assign => exact absurd rfl hl
      | cond => simp only [Expr.wfAt, Bool.and_eq_true] at h; exact ⟨0, h.1.1.2⟩
      | bin m => simp only [Expr.wfAt, Bool.and_eq_true] at h; exact ⟨m, h.1.1.2⟩
      | _ => simp [Expr.wfAt] at h
    obtain ⟨m, hm⟩ := this
    simpa [Expr.leftArrow] using Expr.leftArrow_wf o (.bin m) hm (by simp)
  | .cond _ o _ _, level, h, hl => by
    have : o.wfAt T (.bin 0) = true := by
      cases level with
      | assign => exact absurd rfl hl
      | cond => simp [Expr.wfAt] at h; exact h.1.1.1
      | _ => simp [Expr.wfAt] at h
    simpa [Expr.leftArrow] using Expr.leftArrow_wf o (.bin 0) this (by simp)
  | .assign .., level, h, hl => by cases level <;> simp_all [Expr.wfAt]
  | .regexp .., _, _, _ | .ident .., _, _, _ | .number .., _, _, _ | .bigint .., _, _, _ | .string .., _, _, _ | .bool .., _, _, _
  | .null _, _, _, _ | .array .., _, _, _ | .object .., _, _, _ | .paren .., _, _, _ | .unary .., _, _, _
  | .prefix .., _, _, _ | .new .., _, _, _ | .spread .., _, _, _ => by simp [Expr.leftArrow]

/-- An expression at the level of assignments that is not an arrow function
starts with none. -/
theorem Expr.leftArrow_assign {T : Edition} {e : Expr} (he : e.wfAt T .assign = true)
    (hna : ∀ sp p ps b, e ≠ .arrow sp p ps b)
    (hnb : ∀ sp p ps b, e ≠ .arrowBlock sp p ps b) : e.leftArrow = false := by
  by_cases hasg : ∃ sp op t v, e = .assign sp op t v
  · obtain ⟨sp, op, t, v, rfl⟩ := hasg
    simp [Expr.wfAt] at he
    simpa [Expr.leftArrow] using Expr.leftArrow_wf t .cond he.1.1.1 (by simp)
  · have hne : ∀ sp op t v, e ≠ .assign sp op t v := fun sp op t v h' => hasg ⟨sp, op, t, v, h'⟩
    exact Expr.leftArrow_wf e .cond (by rw [← wfAt_assign_eq hne hna hnb]; exact he) (by simp)

/-- A list in parentheses that starts with a pattern takes the second probe of
`arrowStart`, past its matching parenthesis. -/
theorem arrowStart_pattern {J after : List TokenKind} (hJ : ParenBalanced J)
    (hh : J.head? = some (.punct "[")) :
    Parse.arrowStart (.punct "(" :: (J ++ .punct ")" :: .punct "=>" :: after)) = true := by
  have h1 := patternArrowTail_matching hJ (.punct "=>" :: after)
  cases J with
  | nil => simp at hh
  | cons k J' =>
    simp only [List.head?_cons, Option.some.injEq] at hh
    subst hh
    simp only [List.cons_append] at h1 ⊢
    simp [Parse.arrowStart, h1]

/-- `arrowStart` finds every arrow function that the printer writes. -/
theorem arrowStart_params (parens : Bool) (ps : List Param) (bt after : List TokenKind)
    (hopt : ∀ p ∈ ps, p.optional = false) :
    Parse.arrowStart ((arrowParams parens ps).flatten ++ .punct "=>" :: bt ++ after) = true := by
  rcases arrowParams_cases parens ps with ⟨p, _, _, hp⟩ | hp
  · simp [hp, identWord, Parse.arrowStart, Parse.namedArrowStart]
  rw [hp, enclose_params_flatten]
  match ps, hopt with
  | [], _ => simp [Parse.arrowStart, Parse.namedArrowStart, joined]
  | ⟨_, n, o, ty, none⟩ :: qs, h =>
    obtain rfl : o = false := h _ List.mem_cons_self
    cases ty <;> cases qs <;>
      simp [Parse.arrowStart, Parse.namedArrowStart, joined, Param.bindingWords, Param.words, optionalMark,
        typeAnnotation, identWord, punctWord]
  | ⟨sp', n, o, ty, some pat⟩ :: qs, _ =>
    obtain ⟨inner, hin, -⟩ := pat.words_inner
    have hbal := ParenBalanced.join (xs := (⟨sp', n, o, ty, some pat⟩ :: qs).map fun p => p.bindingWords.flatten)
      (fun x hx => by
        simp only [List.mem_map] at hx
        obtain ⟨p, _, rfl⟩ := hx
        exact Param.bindingWords_parenBalanced p)
    have hfirst : (Param.bindingWords ⟨sp', n, o, ty, some pat⟩).flatten.head? = some (.punct "[") := by
      simp [Param.bindingWords, hin]
    have hhead : (joined "," ((⟨sp', n, o, ty, some pat⟩ :: qs).map fun p => p.bindingWords.flatten)).head? =
        some (.punct "[") := by
      cases qs with
      | nil => simpa [joined] using hfirst
      | cons q qs =>
        have e : joined "," ((⟨sp', n, o, ty, some pat⟩ :: q :: qs).map fun p => p.bindingWords.flatten) =
            (Param.bindingWords ⟨sp', n, o, ty, some pat⟩).flatten ++
              .punct "," :: joined "," ((q :: qs).map fun p => p.bindingWords.flatten) := rfl
        rw [e, List.head?_append, hfirst]; rfl
    simpa [List.append_assoc] using arrowStart_pattern (after := bt ++ after) hbal hhead

theorem arrowStart_arrow (sp : Span) (parens : Bool) (ps : List Param) (b : Expr) (after : List TokenKind)
    (hopt : ∀ p ∈ ps, p.optional = false) :
    Parse.arrowStart ((Expr.arrow sp parens ps b).tokens ++ after) = true := by
  rw [Expr.tokens_arrow]; exact arrowStart_params parens ps _ after hopt

theorem arrowStart_arrowBlock (sp : Span) (parens : Bool) (ps : List Param) (b : Stmt) (after : List TokenKind)
    (hopt : ∀ p ∈ ps, p.optional = false) :
    Parse.arrowStart ((Expr.arrowBlock sp parens ps b).tokens ++ after) = true := by
  rw [Expr.tokens_arrowBlock]; exact arrowStart_params parens ps _ after hopt

theorem namedArrowStart_take : ∀ ks : List TokenKind, Parse.namedArrowStart (ks.take 4) = Parse.namedArrowStart ks
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] => rfl
  | a :: b :: c :: d :: e :: ks => by simp [Parse.namedArrowStart]

theorem patternArrowTailTokens_map (d : Nat) (ts : List Token) :
    Parse.patternArrowTailTokens d ts = Parse.patternArrowTail d (ts.map (·.kind)) := by
  induction ts generalizing d with
  | nil => rfl
  | cons t ts ih =>
    simp only [Parse.patternArrowTailTokens, List.map_cons]
    conv => rhs; unfold Parse.patternArrowTail
    split <;> simp_all [List.head?_map]

theorem Parse.startsArrow_eq (s : ParseState) :
    Parse.startsArrow s = .ok (Parse.arrowStart (s.rest.map (·.kind))) s := by
  have hshort : Parse.namedArrowStart ((s.rest.take 4).map (·.kind)) =
      Parse.namedArrowStart (s.rest.map (·.kind)) := by
    rw [List.map_take, namedArrowStart_take]
  simp only [Parse.startsArrow, get, getThe, MonadStateOf.get, EStateM.get, bind, EStateM.bind,
    pure, EStateM.pure]
  rw [hshort]
  cases hs : s.rest with
  | nil => rfl
  | cons t ts =>
    cases hk : t.kind <;> simp [Parse.arrowStart, hk, patternArrowTailTokens_map]
    split <;> simp_all [beq_iff_eq, TokenKind.punct.injEq]
    rename_i ks rest hmatch
    have hhead := congrArg List.head? hmatch.2
    simp only [List.head?_map] at hhead
    rw [hhead]

/-- Parenthesized named parameters, without optional parameters, as the local
arrow probe reads them. -/
theorem parseArrowParams_reads {T : Edition} (ps : List Param)
    (hps : ∀ p ∈ ps, p.wf = true)
    (hopt : ∀ p ∈ ps, p.optional = false)
    (s : ParseState) (lp rp : Token) (its rest : List Token) (hT : s.target = T)
    (hP : s.blockArrowProbes = [])
    (hs : s.rest = lp :: (its ++ rp :: rest)) (hl : s.left = s.rest.length)
    (hlp : lp.kind = .punct "(") (hrp : rp.kind = .punct ")")
    (ht : Touching its (separated "," (ps.map Param.words))) (hn : GtOK its) (hr : rest ≠ []) :
    ∃ ps' s', Parse.parseArrowParams s = .ok ps' s' ∧ ps'.map Param.erase = ps.map Param.erase ∧
      Leaves s s' rest := by
  let s₁ : ParseState := { s with rest := its ++ rp :: rest, left := s.left - 1, lastStop := lp.span.stop }
  have hl₁ : s₁.left = s₁.rest.length := by simp [s₁, hl, hs]
  obtain ⟨res, s₂, hit, hes, hL₂⟩ := params_reads (ok := false) ps hps
    (fun p hp ho => by simp [hopt p hp] at ho) s₁ its rest rp hT hP rfl hrp hl₁ ht hn
  have hs₂ : s₂.rest = rp :: rest := hL₂.rest_eq
  refine ⟨res.toList, { s₂ with rest := rest, left := s₂.left - 1, lastStop := rp.span.stop }, ?_, hes,
    leaves_trans (leaves_advance hs hl) (leaves_trans hL₂ (leaves_advance hs₂ (by rw [hL₂.left_eq, hs₂])))⟩
  simp only [Parse.parseArrowParams]
  rw [Parse.bind_eq (Parse.peek_eq hs)]
  simp only [Token.isPunct, hlp, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [Parse.pure_bind, Parse.bind_eq (Parse.discard_eq (Parse.advance_cons hs (by simp))), Parse.bind_eq (Parse.budget_eq _),
    Parse.bind_eq hit, Parse.bind_eq (Parse.expectPunct_ok hs₂ hr hrp)]
  rfl

/-- `( params )`, which `parseCallbackParams` reads. -/
theorem parseCallbackParams_reads {T : Edition} (ps : List Param)
    (hps : ∀ p ∈ ps, p.arrowWf = true)
    (s : ParseState) (lp rp : Token) (its rest : List Token) (hT : s.target = T)
    (hP : s.blockArrowProbes = [])
    (hs : s.rest = lp :: (its ++ rp :: rest)) (hl : s.left = s.rest.length) (hlp : lp.kind = .punct "(")
    (hrp : rp.kind = .punct ")") (ht : Touching its (separated "," (ps.map Param.bindingWords)))
    (hn : GtOK its) (hr : rest ≠ []) :
    ∃ ps' s', Parse.parseCallbackParams s = .ok ps' s' ∧ ps'.map Param.erase = ps.map Param.erase ∧
      Leaves s s' rest := by
  let s₁ : ParseState := { s with rest := its ++ rp :: rest, left := s.left - 1, lastStop := lp.span.stop }
  have hl₁ : s₁.left = s₁.rest.length := by simp [s₁, hl, hs]
  obtain ⟨res, s₂, hit, hes, hL₂⟩ := callbackParams_reads ps hps s₁ its rest rp hT hP rfl hrp hl₁ ht hn
  have hs₂ : s₂.rest = rp :: rest := hL₂.rest_eq
  refine ⟨res.toList, { s₂ with rest := rest, left := s₂.left - 1, lastStop := rp.span.stop }, ?_, hes,
    leaves_trans (leaves_advance hs hl) (leaves_trans hL₂ (leaves_advance hs₂ (by rw [hL₂.left_eq, hs₂])))⟩
  simp only [Parse.parseCallbackParams]
  rw [Parse.bind_eq (Parse.peek_eq hs)]
  simp only [Token.isPunct, hlp, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [Parse.pure_bind, Parse.bind_eq (Parse.discard_eq (Parse.advance_cons hs (by simp))), Parse.bind_eq (Parse.budget_eq _),
    Parse.bind_eq hit, Parse.bind_eq (Parse.expectPunct_ok hs₂ hr hrp)]
  rfl

theorem Expr.eraseOpt_eq_map (o : Option Expr) : Expr.eraseOpt o = o.map Expr.erase := by
  cases o <;> rfl

mutual

theorem Stmt.eraseIn_eq_erase : ∀ s : Stmt, s.eraseIn = s.erase
  | .ifStmt _ _ t e => by
    simp [Stmt.eraseIn, Stmt.erase, Stmt.eraseIn_eq_erase t, Stmt.eraseInOpt_eq_eraseOpt e]
  | .forOfStmt _ _ _ _ b | .forOfPattern _ _ _ _ b | .whileStmt _ _ b
  | .funDecl _ _ _ _ _ b => by simp [Stmt.eraseIn, Stmt.erase, Stmt.eraseIn_eq_erase b]
  | .forStmt _ i _ _ b => by
    cases i with
    | none => simp [Stmt.eraseIn, Stmt.erase, Expr.eraseOpt_eq_map, Stmt.eraseIn_eq_erase b]
    | some i =>
      cases i
      simp [Stmt.eraseIn, Stmt.erase, VarDecl.erase, Expr.eraseOpt_eq_map, Stmt.eraseIn_eq_erase b]
  | .block _ b => by simp [Stmt.eraseIn, Stmt.erase, Stmt.eraseInAll_eq_eraseAll b]
  | .switchStmt _ _ cs => by simp [Stmt.eraseIn, Stmt.erase, Stmt.eraseInClauses_eq_eraseClauses cs]
  | .tryCatch _ b _ h => by
    simp [Stmt.eraseIn, Stmt.erase, Stmt.eraseIn_eq_erase b, Stmt.eraseIn_eq_erase h]
  | .varDecl _ d => by cases d; simp [Stmt.eraseIn, Stmt.erase, VarDecl.erase, Expr.eraseOpt_eq_map]
  | .destructure .. | .objectDestructure .. | .exprStmt .. | .returnStmt ..
  | .breakStmt _ | .continueStmt _ | .empty _ | .throwStmt .. => by
    simp [Stmt.eraseIn, Stmt.erase, Expr.eraseOpt_eq_map]

theorem Stmt.eraseInOpt_eq_eraseOpt : ∀ o : Option Stmt, Stmt.eraseInOpt o = Stmt.eraseOpt o
  | none => rfl
  | some s => by simp [Stmt.eraseInOpt, Stmt.eraseOpt, Stmt.eraseIn_eq_erase s]

theorem Stmt.eraseInAll_eq_eraseAll : ∀ ss : List Stmt, Stmt.eraseInAll ss = Stmt.eraseAll ss
  | [] => rfl
  | s :: ss => by simp [Stmt.eraseInAll, Stmt.eraseAll, Stmt.eraseIn_eq_erase s, Stmt.eraseInAll_eq_eraseAll ss]

theorem Stmt.eraseInClauses_eq_eraseClauses : ∀ cs : List (Option Expr × List Stmt),
    Stmt.eraseInClauses cs = Stmt.eraseClauses cs
  | [] => rfl
  | (t, b) :: cs => by
    simp [Stmt.eraseInClauses, Stmt.eraseClauses, Expr.eraseOpt_eq_map,
      Stmt.eraseInAll_eq_eraseAll b, Stmt.eraseInClauses_eq_eraseClauses cs]

end

/-- The block branch reads its body from an empty pending-probe list.
The parameter reader must preserve that list before the deferred check. -/
theorem parseArrowBlock_ok {T : Edition} {g : Nat} {bsp : Span} {bs : List Stmt}
    {s s₁ : ParseState} {first ar : Token} {r bts rest : List Token} {ps' : List Param}
    (hs : s.rest = first :: r) (hpp : Parse.parseCallbackParams s = .ok ps' s₁)
    (hb : ReadsB T blk (.block bsp bs))
    (hT : s₁.target = T) (hs₁ : s₁.rest = ar :: (bts ++ rest)) (hl₁ : s₁.left = s₁.rest.length)
    (har : ar.kind = .punct "=>") (har' : ar.newlineBefore = false)
    (hbt : Touching bts (joinWordLines (((Stmt.block bsp bs).lines 0).map Prod.snd)))
    (hn : GtOK bts) (hr : rest ≠ [])
    (hP : s₁.blockArrowProbes = []) :
    ∃ b' s₃, Parse.parseArrow blk (g + 1) s =
        .ok (.arrowBlock ⟨first.span.start, s₃.lastStop⟩ (first.isPunct "(") ps' b') s₃ ∧
      b'.erase = (Stmt.block bsp bs).erase ∧ Leaves s₁ s₃ rest := by
  obtain ⟨u, bts', rfl, hu, _⟩ := Touching.cons_one (by
    simpa only [Stmt.callbackWords_block, punctWord, List.cons_append] using hbt)
  let s₂ : ParseState := { s₁ with rest := u :: bts' ++ rest, left := s₁.left - 1, lastStop := ar.span.stop }
  have hl₂ : s₂.left = s₂.rest.length := by simp [s₂, hl₁, hs₁]
  obtain ⟨b', s₃, hpb, heb, hL₃⟩ := hb s₂ (u :: bts') rest hT hP rfl hl₂ hbt hn hr trivial rfl
  have hc : ar.kind ≠ .punct ":" := by rw [har]; exact punct_ne (by decide)
  refine ⟨b', s₃, ?_, heb, leaves_trans (leaves_advance hs₁ hl₁) hL₃⟩
  simp only [Parse.parseArrow]
  rw [Parse.bind_eq (Parse.peek_eq hs), Parse.bind_eq hpp, Parse.bind_eq (Parse.peek_eq hs₁)]
  rw [Parse.ite_guard (fun h => by simp [Token.isPunct, hc] at h)]
  rw [Parse.ite_guard (fun h => by simp [Token.isPunct, har] at h)]
  rw [Parse.bind_eq (Parse.expectPunct_ok hs₁ (by simp) har)]
  rw [Parse.ite_guard (fun h => by simp [har'] at h)]
  rw [Parse.bind_eq (Parse.peek_eq (s := s₂) (t := u) (r := bts' ++ rest) (by simp [s₂]))]
  rw [if_pos (by simp [Token.isPunct, hu])]
  rw [Parse.bind_eq (Parse.refuseProbedBlockArrow_ok_iff.mpr ⟨rfl, by simp [s₂, hP]⟩),
    Parse.bind_eq hpb, Parse.bind_eq (Parse.spanFrom_eq _ _)]
  rfl

/-- A block arrow uses the ordinary parameter reader and the statement
callback. No expression-parser fuel is spent inside the block. -/
theorem parseArrowBlock_reads {T : Edition} (g : Nat) (sp : Span) (parens : Bool)
    (ps : List Param) (bsp : Span) (bs : List Stmt)
    (hshape : (parens || bareParam ps) = true) (hps : ∀ p ∈ ps, p.arrowWf = true)
    (hb : ReadsB T blk (.block bsp bs)) :
    ReadsE T (Parse.parseArrow blk (g + 1)) (.arrowBlock sp parens ps (.block bsp bs)) EndsAssign := by
  intro s ts rest hT hP hs hl ht hn hr _ _
  simp only [Expr.words] at ht
  have hpe : WordsEnd (arrowParams parens ps) := by
    rcases arrowParams_cases parens ps with ⟨p, _, _, h⟩ | h <;> rw [h]
    · exact WordsEnd.single (by simp [identWord])
    · simpa using WordsEnd.enclosed (a := []) "(" ")" (ps.map Param.bindingWords)
  obtain ⟨pts, more, rfl, hpts, hmore, harf⟩ := Touching.junction ht hpe (by simp [punctWord])
  obtain ⟨ar, bts, rfl, har, hbt⟩ := Touching.cons_one (by simpa [punctWord] using hmore)
  have har' : ar.newlineBefore = false := harf ar rfl
  have hbn : GtOK bts := GtOK.right (a := pts ++ [ar]) (by simpa using hn)
  rcases arrowParams_cases parens ps with ⟨p, rfl, rfl, hp⟩ | hp
  · obtain ⟨psp, n, o, ty, pattern⟩ := p
    cases ty with
    | some _ => simp [bareParam] at hshape
    | none =>
    cases pattern with
    | some _ => simp [bareParam] at hshape
    | none =>
    have hw := hps ⟨psp, n, o, none, none⟩ (by simp)
    simp only [Param.arrowWf, Bool.and_eq_true, Bool.not_eq_true'] at hw
    obtain ⟨rfl, hw⟩ := hw
    have hn' : n ∉ Parse.refusedNames := by simpa [Param.wf, exprName] using hw
    rw [hp] at hpts
    obtain ⟨nm, ts₁, rfl, hnm, h₁⟩ := Touching.cons_one (by simpa [identWord] using hpts)
    simp [Touching] at h₁; subst h₁
    have hs' : s.rest = nm :: ar :: (bts ++ rest) := by rw [hs]; simp
    let s₁ := past s nm (ar :: (bts ++ rest))
    have hl₁ : s₁.left = s₁.rest.length := by simp [s₁, hl, hs']
    have hnp : nm.isPunct "(" = false := by simp [Token.isPunct, hnm]
    have hpa : Parse.parseCallbackParams s = .ok [⟨nm.span, n, false, none, none⟩] s₁ := by
      simp only [Parse.parseCallbackParams]
      rw [Parse.bind_eq (Parse.peek_eq hs')]
      simp only [hnp, Bool.not_false, ↓reduceIte]
      rw [Parse.bind_eq (readName_ok hs' hnm hn')]
      rfl
    obtain ⟨b', s₃, hpar, heb, hL₃⟩ := parseArrowBlock_ok hs' hpa hb hT rfl hl₁ har har' hbt hbn hr hP
    rw [hnp] at hpar
    exact ⟨_, s₃, hpar, by simp [Expr.erase, Param.erase, Stmt.eraseIn_eq_erase, heb],
      leaves_trans (leaves_advance hs' hl) hL₃⟩
  · have hparens : parens = true := by
      cases parens with
      | true => rfl
      | false =>
        simp only [Bool.false_or] at hshape
        match ps, hshape, hp with
        | [⟨_, _, _, none, none⟩], _, hp => simp [arrowParams, enclose, identWord, punctWord] at hp
        | [⟨_, _, _, none, some _⟩], h, _ => simp [bareParam] at h
        | [], h, _ => simp [bareParam] at h
        | [⟨_, _, _, some _, _⟩], h, _ => simp [bareParam] at h
        | _ :: _ :: _, h, _ => simp [bareParam] at h
    subst hparens
    rw [hp] at hpts
    obtain ⟨lp, its, rp, rfl, hlp, hits, hrp⟩ := Touching.enclosed (by simpa [enclose] using hpts)
    have hs' : s.rest = lp :: (its ++ rp :: (ar :: (bts ++ rest))) := by rw [hs]; simp
    have hn' : GtOK its := GtOK.sub (a := [lp]) (c := rp :: ar :: bts) (by simpa using hn)
    obtain ⟨ps', s₁, hpp, hep, hL₁⟩ := parseCallbackParams_reads ps hps s lp rp its (ar :: (bts ++ rest)) hT hP hs'
      hl hlp hrp hits hn' (by simp)
    have hs₁ : s₁.rest = ar :: (bts ++ rest) := hL₁.rest_eq
    have hl₁ : s₁.left = s₁.rest.length := by rw [hL₁.left_eq, hL₁.rest_eq]
    obtain ⟨b', s₃, hpar, heb, hL₃⟩ := parseArrowBlock_ok hs' hpp hb (hL₁.target_eq.trans hT) hs₁ hl₁
      har har' hbt hbn hr (hL₁.probes_eq.trans hP)
    have hlp' : lp.isPunct "(" = true := by simp [Token.isPunct, hlp]
    rw [hlp'] at hpar
    exact ⟨_, s₃, hpar, by simp [Expr.erase, hep, Stmt.eraseIn_eq_erase, heb], leaves_trans hL₁ hL₃⟩

/-- `parseArrow`, after `parseCallbackParams` read the parameters: `=>` and the
body. -/
theorem parseArrow_ok {T : Edition} {g : Nat} {b : Expr} {s s₁ : ParseState} {first ar : Token}
    {r bts rest : List Token} {ps' : List Param}
    (hs : s.rest = first :: r) (hpp : Parse.parseCallbackParams s = .ok ps' s₁)
    (hbrace : notFirst (.punct "{") b.tokens = true) (hb : ReadsE T (Parse.parseAssign blk g) b EndsAssign)
    (hT : s₁.target = T) (hs₁ : s₁.rest = ar :: (bts ++ rest)) (hl₁ : s₁.left = s₁.rest.length)
    (har : ar.kind = .punct "=>") (har' : ar.newlineBefore = false) (hbt : Touching bts b.words)
    (hn : GtOK bts) (hr : rest ≠ []) (hends : EndsAssign rest)
    (hP : s₁.blockArrowProbes = [])
    (ha : b.afterOK (rest.map Token.seen) = true) :
    ∃ b' s₃, Parse.parseArrow blk (g + 1) s =
        .ok (.arrow ⟨first.span.start, s₃.lastStop⟩ (first.isPunct "(") ps' b') s₃ ∧
      b'.erase = b.erase ∧ Leaves s₁ s₃ rest := by
  obtain ⟨u, bts', rfl, _⟩ := Touching.head hbt
  have hu : u.kind ≠ .punct "{" := by
    have hk := hbt.kinds
    simp only [List.map_cons] at hk
    simp only [notFirst, Expr.tokens, ← hk, List.head?_cons, bne_iff_ne, ne_eq, Option.some.injEq] at hbrace
    exact hbrace
  let s₂ : ParseState := { s₁ with rest := u :: bts' ++ rest, left := s₁.left - 1, lastStop := ar.span.stop }
  have hl₂ : s₂.left = s₂.rest.length := by simp [s₂, hl₁, hs₁]
  obtain ⟨b', s₃, hpb, heb, hL₃⟩ := hb s₂ (u :: bts') rest hT hP rfl hl₂ hbt hn hr hends ha
  have hc : ar.kind ≠ .punct ":" := by rw [har]; exact punct_ne (by decide)
  refine ⟨b', s₃, ?_, heb, leaves_trans (leaves_advance hs₁ hl₁) hL₃⟩
  simp only [Parse.parseArrow]
  rw [Parse.bind_eq (Parse.peek_eq hs), Parse.bind_eq hpp, Parse.bind_eq (Parse.peek_eq hs₁)]
  rw [Parse.ite_guard (fun h => by simp [Token.isPunct, hc] at h)]
  rw [Parse.ite_guard (fun h => by simp [Token.isPunct, har] at h)]
  rw [Parse.bind_eq (Parse.expectPunct_ok hs₁ (by simp) har)]
  rw [Parse.ite_guard (fun h => by simp [har'] at h)]
  rw [Parse.bind_eq (Parse.peek_eq (s := s₂) (t := u) (r := bts' ++ rest) (by simp [s₂]))]
  rw [if_neg (by simp [Token.isPunct, hu]), pure_bind]
  rw [Parse.bind_eq hpb, Parse.bind_eq (Parse.spanFrom_eq _ _)]
  rfl

/-- An arrow function, which `parseArrow` reads when `parseAssign` reads its
body. -/
theorem parseArrow_reads {T : Edition} (g : Nat) (sp : Span) (parens : Bool) (ps : List Param) (b : Expr)
    (hshape : (parens || bareParam ps) = true) (hps : ∀ p ∈ ps, p.arrowWf = true)
    (hbrace : notFirst (.punct "{") b.tokens = true)
    (hb : ReadsE T (Parse.parseAssign blk g) b EndsAssign) :
    ReadsE T (Parse.parseArrow blk (g + 1)) (.arrow sp parens ps b) EndsAssign := by
  intro s ts rest hT hP hs hl ht hn hr hends ha
  simp only [Expr.afterOK] at ha
  simp only [Expr.words] at ht
  have hpe : WordsEnd (arrowParams parens ps) := by
    rcases arrowParams_cases parens ps with ⟨p, _, _, h⟩ | h <;> rw [h]
    · exact WordsEnd.single (by simp [identWord])
    · simpa using WordsEnd.enclosed (a := []) "(" ")" (ps.map Param.bindingWords)
  obtain ⟨pts, more, rfl, hpts, hmore, harf⟩ := Touching.junction ht hpe (by simp [punctWord])
  obtain ⟨ar, bts, rfl, har, hbt⟩ := Touching.cons_one (by simpa [punctWord] using hmore)
  have har' : ar.newlineBefore = false := harf ar rfl
  have hbn : GtOK bts := GtOK.right (a := pts ++ [ar]) (by simpa using hn)
  rcases arrowParams_cases parens ps with ⟨p, rfl, rfl, hp⟩ | hp
  · -- One name, without parentheses.
    obtain ⟨psp, n, o, ty, pattern⟩ := p
    cases ty with
    | some _ => simp [bareParam] at hshape
    | none =>
    cases pattern with
    | some _ => simp [bareParam] at hshape
    | none =>
    have hw := hps ⟨psp, n, o, none, none⟩ (by simp)
    simp only [Param.arrowWf, Bool.and_eq_true, Bool.not_eq_true'] at hw
    obtain ⟨rfl, hw⟩ := hw
    have hn' : n ∉ Parse.refusedNames := by simpa [Param.wf, exprName] using hw
    rw [hp] at hpts
    obtain ⟨nm, ts₁, rfl, hnm, h₁⟩ := Touching.cons_one (by simpa [identWord] using hpts)
    simp [Touching] at h₁; subst h₁
    have hs' : s.rest = nm :: ar :: (bts ++ rest) := by rw [hs]; simp
    let s₁ := past s nm (ar :: (bts ++ rest))
    have hl₁ : s₁.left = s₁.rest.length := by simp [s₁, hl, hs']
    have hnp : nm.isPunct "(" = false := by simp [Token.isPunct, hnm]
    have hpa : Parse.parseCallbackParams s = .ok [⟨nm.span, n, false, none, none⟩] s₁ := by
      simp only [Parse.parseCallbackParams]
      rw [Parse.bind_eq (Parse.peek_eq hs')]
      simp only [hnp, Bool.not_false, ↓reduceIte]
      rw [Parse.bind_eq (readName_ok hs' hnm hn')]
      rfl
    obtain ⟨b', s₃, hpar, heb, hL₃⟩ := parseArrow_ok hs' hpa hbrace hb hT rfl hl₁ har har' hbt
      hbn hr hends hP ha
    rw [hnp] at hpar
    exact ⟨_, s₃, hpar, by simp [Expr.erase, Param.erase, heb], leaves_trans (leaves_advance hs' hl) hL₃⟩
  · -- The list in parentheses.
    have hparens : parens = true := by
      cases parens with
      | true => rfl
      | false =>
        simp only [Bool.false_or] at hshape
        match ps, hshape, hp with
        | [⟨_, _, _, none, none⟩], _, hp => simp [arrowParams, enclose, identWord, punctWord] at hp
        | [⟨_, _, _, none, some _⟩], h, _ => simp [bareParam] at h
        | [], h, _ => simp [bareParam] at h
        | [⟨_, _, _, some _, _⟩], h, _ => simp [bareParam] at h
        | _ :: _ :: _, h, _ => simp [bareParam] at h
    subst hparens
    rw [hp] at hpts
    obtain ⟨lp, its, rp, rfl, hlp, hits, hrp⟩ := Touching.enclosed (by simpa [enclose] using hpts)
    have hs' : s.rest = lp :: (its ++ rp :: (ar :: (bts ++ rest))) := by rw [hs]; simp
    have hn' : GtOK its := GtOK.sub (a := [lp]) (c := rp :: ar :: bts) (by simpa using hn)
    obtain ⟨ps', s₁, hpp, hep, hL₁⟩ := parseCallbackParams_reads ps hps s lp rp its (ar :: (bts ++ rest)) hT hP hs'
      hl hlp hrp hits hn' (by simp)
    have hs₁ : s₁.rest = ar :: (bts ++ rest) := hL₁.rest_eq
    have hl₁ : s₁.left = s₁.rest.length := by rw [hL₁.left_eq, hL₁.rest_eq]
    obtain ⟨b', s₃, hpar, heb, hL₃⟩ := parseArrow_ok hs' hpp hbrace hb (hL₁.target_eq.trans hT) hs₁ hl₁ har har'
      hbt hbn hr hends (hL₁.probes_eq.trans hP) ha
    have hlp' : lp.isPunct "(" = true := by simp [Token.isPunct, hlp]
    rw [hlp'] at hpar
    exact ⟨_, s₃, hpar, by simp [Expr.erase, hep, heb], leaves_trans hL₁ hL₃⟩

theorem isSimpleTarget_cond {sp : Span} {t a b : Expr} : (Expr.cond sp t a b).isSimpleTarget = false := rfl

/-- An assignment, or what `parseConditional` reads. -/
theorem parseAssign_reads {T : Edition} (f : Nat) (e : Expr) (he : e.wfAt T .assign = true)
    (hC : ∀ x : Expr, x.height ≤ e.height → x.blockDepth ≤ e.blockDepth → x.wfAt T .cond = true →
      ReadsE T (Parse.parseConditional blk f) x (Ends .cond x))
    (hA : ∀ x : Expr, x.height < e.height → x.blockDepth ≤ e.blockDepth → x.wfAt T .assign = true →
      ReadsE T (Parse.parseAssign blk f) x EndsAssign)
    (hR : ∀ sp p ps b, e = .arrow sp p ps b → ReadsE T (Parse.parseArrow blk f) e EndsAssign)
    (hRB : ∀ sp p ps b, e = .arrowBlock sp p ps b → ReadsE T (Parse.parseArrow blk f) e EndsAssign) :
    ReadsE T (Parse.parseAssign blk (f + 1)) e EndsAssign := by
  intro s ts rest hT hP hs hl ht hn hr hends ha
  have hkinds : s.rest.map (·.kind) = e.tokens ++ rest.map (·.kind) := by
    rw [hs, List.map_append, ht.kinds]; rfl
  by_cases harr : ∃ sp p ps b, e = .arrow sp p ps b
  · obtain ⟨sp, p, ps, b, rfl⟩ := harr
    obtain ⟨e', s₁, hp, hee, hL⟩ := hR sp p ps b rfl s ts rest hT hP hs hl ht hn hr hends ha
    refine ⟨e', s₁, ?_, hee, hL⟩
    simp only [Parse.parseAssign]
    rw [Parse.bind_eq (show (get : ParseM ParseState) s = .ok s s from rfl)]
    have hopt : ∀ q ∈ ps, q.optional = false := fun q hq => by
      simp only [Expr.wfAt, Bool.and_eq_true, List.all_eq_true] at he
      have hw := he.1.1.2 q hq
      simp only [Param.arrowWf, Bool.and_eq_true, Bool.not_eq_true'] at hw
      exact hw.1
    rw [Parse.bind_eq (Parse.startsArrow_eq s), hkinds, arrowStart_arrow _ _ _ _ _ hopt]
    simp only [↓reduceIte]
    rw [Parse.bind_eq hp]
    rfl
  by_cases harb : ∃ sp p ps b, e = .arrowBlock sp p ps b
  · obtain ⟨sp, p, ps, b, rfl⟩ := harb
    obtain ⟨e', s₁, hp, hee, hL⟩ := hRB sp p ps b rfl s ts rest hT hP hs hl ht hn hr hends ha
    refine ⟨e', s₁, ?_, hee, hL⟩
    simp only [Parse.parseAssign]
    rw [Parse.bind_eq (show (get : ParseM ParseState) s = .ok s s from rfl)]
    have hopt : ∀ q ∈ ps, q.optional = false := fun q hq => by
      simp only [Expr.wfAt, Bool.and_eq_true, List.all_eq_true] at he
      have hw := he.1.1.2 q hq
      simp only [Param.arrowWf, Bool.and_eq_true, Bool.not_eq_true'] at hw
      exact hw.1
    rw [Parse.bind_eq (Parse.startsArrow_eq s), hkinds, arrowStart_arrowBlock _ _ _ _ _ hopt]
    simp only [↓reduceIte]
    rw [Parse.bind_eq hp]
    rfl
  have hna : ∀ sp p ps b, e ≠ .arrow sp p ps b := fun sp p ps b h' => harr ⟨sp, p, ps, b, h'⟩
  have hnb : ∀ sp p ps b, e ≠ .arrowBlock sp p ps b := fun sp p ps b h' => harb ⟨sp, p, ps, b, h'⟩
  have hsa : Parse.startsArrow s = .ok false s := by
    rw [Parse.startsArrow_eq, hkinds, Expr.arrowStart_false e (Expr.leftArrow_assign he hna hnb)]
    obtain ⟨u, r, rfl⟩ := List.exists_cons_of_ne_nil hr
    simpa using hends.2.1 u rfl
  obtain ⟨x, ts', rfl, _⟩ := Touching.head ht
  have hs' : s.rest = x :: (ts' ++ rest) := by simpa using hs
  by_cases hasg : ∃ sp op t v, e = .assign sp op t v
  · obtain ⟨sp, op, t, v, rfl⟩ := hasg
    simp only [Expr.wfAt, Bool.and_eq_true] at he
    obtain ⟨⟨⟨hwt, hsim⟩, hop⟩, hwv⟩ := he
    simp only [Expr.words] at ht
    obtain ⟨tts, more, hsplit, htt, hmore, hmf⟩ := Touching.junction ht (Expr.wordsEnd t)
      (symbol_ne _ (by cases op <;> decide))
    obtain ⟨a, vts, rfl, ha', hc, hvt⟩ := hmore
    obtain ⟨u, vts', rfl, hu⟩ := Touching.head hvt
    simp only [Expr.afterOK, Bool.and_eq_true] at ha
    obtain ⟨hta, hva⟩ := ha
    have hs₀ : s.rest = tts ++ (a ++ u :: (vts' ++ rest)) := by rw [hs, hsplit]; simp
    have hG : GtOK (tts ++ (a ++ u :: vts')) := hsplit ▸ hn
    have hnc : ∀ sp t' a' b', t ≠ .cond sp t' a' b' := by
      rintro sp t' a' b' rfl; simp [isSimpleTarget_cond] at hsim
    obtain ⟨t', s₁, hpt, het, hL₁⟩ := hC t (by simp [Expr.height]; omega)
      (by simp only [Expr.blockDepth]; omega) hwt s tts (a ++ u :: (vts' ++ rest)) hT hP
      hs₀ hl htt hG.left (by simp)
      (by rw [ends_cond_eq hnc]; exact endsCond_assignOp ha' (hc.chained ha') hu)
      (by dsimp only; rw [show a ++ u :: (vts' ++ rest) = (a ++ u :: vts') ++ rest by simp, List.map_append,
            Expr.afterOK_seen _ _ hG.right (fun y hy _ => hmf y hy), List.map_append, ha', hvt.kinds]
          simpa [Expr.tokens, List.append_assoc] using hta)
    have hs₁ : s₁.rest = a ++ u :: (vts' ++ rest) := hL₁.rest_eq
    have hl₁ : s₁.left = s₁.rest.length := by rw [hL₁.left_eq, hL₁.rest_eq]
    obtain ⟨k, ks, hk, _, _, hkarrow⟩ := assignOp_head op
    obtain ⟨o, a', rfl, hok, _⟩ := List.map_eq_cons_iff.mp (ha'.trans hk)
    have hs₁' : s₁.rest = o :: (a' ++ u :: (vts' ++ rest)) := by simp [hs₁]
    obtain ⟨s₂, hsk, hLk⟩ := Parse.skip_ok (o :: a') hs₁ (by simp) hl₁
    have hl₂ : s₂.left = s₂.rest.length := by rw [hLk.left_eq, hLk.rest_eq]
    obtain ⟨v', s₃, hpv, hev, hL₃⟩ := hA v (by simp [Expr.height]; omega)
      (by simp only [Expr.blockDepth]; omega) hwv s₂ (u :: vts') rest
      (hLk.target_eq.trans (hL₁.target_eq.trans hT)) (hLk.probes_eq.trans (hL₁.probes_eq.trans hP))
      (by simpa using hLk.rest_eq) hl₂ hvt
      (GtOK.right (a := tts ++ o :: a') (by simpa using hG)) hr hends hva
    have hsim' : t'.isSimpleTarget = true := by rw [isSimpleTarget_of_erase het]; exact hsim
    have hT₁ : s₁.target = T := hL₁.target_eq.trans hT
    refine ⟨.assign ⟨x.span.start, s₃.lastStop⟩ op t' v', s₃, ?_, by simp [Expr.erase, het, hev],
      leaves_trans hL₁ (leaves_trans hLk hL₃)⟩
    simp only [Parse.parseAssign]
    rw [Parse.bind_eq (show (get : ParseM ParseState) s = .ok s s from rfl)]
    rw [Parse.bind_eq hsa]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [Parse.pure_bind]
    rw [Parse.bind_eq (Parse.peek_eq hs'), Parse.bind_eq hpt, Parse.bind_eq (Parse.peek_eq hs₁')]
    rw [Parse.ite_guard (fun h => by simp [Token.isPunct, hok] at h; exact absurd h hkarrow)]
    rw [Parse.bind_eq (peekAssignOp_op hs₁ ha' (hc.chained ha') hu)]
    dsimp only
    rw [if_pos hsim', Parse.pure_bind]
    cases op <;> simp only [AssignOp.allowedIn] at hop <;> dsimp only <;>
      (first
        | rw [Parse.bind_eq (Parse.requireFeature_ok (by rw [hT₁]; exact hop))]
        | rw [Parse.pure_bind]) <;>
      rw [Parse.bind_eq hsk, Parse.bind_eq hpv, Parse.bind_eq (Parse.spanFrom_eq _ _)] <;> rfl
  · have hne : ∀ sp op t v, e ≠ .assign sp op t v := fun sp op t v h' => hasg ⟨sp, op, t, v, h'⟩
    have he' : e.wfAt T .cond = true := by rw [← wfAt_assign_eq hne hna hnb]; exact he
    have hends' : Ends .cond e rest := by
      by_cases hc : ∃ sp t a b, e = .cond sp t a b
      · obtain ⟨sp, t, a, b, rfl⟩ := hc; exact hends
      · rw [ends_cond_eq (fun sp t a b h' => hc ⟨sp, t, a, b, h'⟩)]; exact hends.1
    obtain ⟨e', s₁, hp, hee, hL₁⟩ := hC e (Nat.le_refl _) (Nat.le_refl _) he' s (x :: ts') rest hT hP hs hl ht hn hr hends' ha
    obtain ⟨u, r, rfl⟩ := List.exists_cons_of_ne_nil hr
    have hu : u.kind ≠ .punct "=>" := hends.2.1 u rfl
    have hpa := hends.2.2 s₁ hL₁.rest_eq
    refine ⟨e', s₁, ?_, hee, hL₁⟩
    simp only [Parse.parseAssign]
    rw [Parse.bind_eq (show (get : ParseM ParseState) s = .ok s s from rfl)]
    rw [Parse.bind_eq hsa]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [Parse.pure_bind]
    rw [Parse.bind_eq (Parse.peek_eq hs'), Parse.bind_eq hp, Parse.bind_eq (Parse.peek_eq hL₁.rest_eq)]
    rw [Parse.ite_guard (fun h => by simp [Token.isPunct] at h; exact absurd h hu)]
    rw [Parse.bind_eq hpa]
    rfl

/-! ### Every expression -/

theorem blockDepth_lhsHead (e : Expr) : (lhsHead e).blockDepth ≤ e.blockDepth := by
  cases e <;> simp only [lhsHead, Expr.blockDepth]
  all_goals first
    | exact Nat.le_refl _
    | exact blockDepth_lhsHead _
    | exact Nat.le_trans (blockDepth_lhsHead _) (Nat.le_max_left _ _)
termination_by e

theorem blockDepth_binHead (e : Expr) : (binHead e).blockDepth ≤ e.blockDepth := by
  cases e <;> simp only [binHead, Expr.blockDepth]
  all_goals first
    | exact Nat.le_refl _
    | exact blockDepth_binHead _
    | exact Nat.le_trans (blockDepth_binHead _) (Nat.le_max_left _ _)
termination_by e

theorem Expr.height_le_heightOf {x : Expr} : ∀ {es : List Expr}, x ∈ es → x.height ≤ Expr.heightOf es
  | e :: es, h => by
    simp at h
    rcases h with rfl | h
    · simp [Expr.heightOf]; omega
    · have := Expr.height_le_heightOf h; simp [Expr.heightOf]; omega

theorem Property.height_le_heightOf {q : Property} : ∀ {ps : List Property}, q ∈ ps →
    q.height ≤ Property.heightOf ps
  | p :: ps, h => by
    simp at h
    rcases h with rfl | h
    · simp [Property.heightOf]; omega
    · have := Property.height_le_heightOf h; simp [Property.heightOf]; omega

theorem Expr.allWF_iff {T : Edition} : ∀ {es : List Expr}, Expr.allWF T es = true ↔ ∀ x ∈ es, x.elemWF T = true
  | [] => by simp [Expr.allWF]
  | e :: es => by simp [Expr.allWF, Expr.allWF_iff]

theorem Property.allWF_iff {T : Edition} : ∀ {ps : List Property},
    Property.allWF T ps = true ↔ ∀ q ∈ ps, q.wf T = true
  | [] => by simp [Property.allWF]
  | p :: ps => by simp [Property.allWF, Property.allWF_iff]

/-- A parser that reads one token of kind `k` reads every expression whose one
word is `[k]`. -/
theorem readsE_one {T : Edition} {p : ParseM Expr} {e : Expr} {k : TokenKind} {E : List Token → Prop}
    (hw : e.words = [[k]])
    (hp : ∀ s x u r, s.rest = x :: u :: r → x.kind = k →
      ∃ e', p s = .ok e' (past s x (u :: r)) ∧ e'.erase = e.erase) :
    ReadsE T p e E := by
  intro s ts rest _ _ hs hl ht _ hr _ _
  rw [hw] at ht
  obtain ⟨x, ts', rfl, hx, h'⟩ := Touching.cons_one ht
  simp [Touching] at h'; subst h'
  obtain ⟨u, r, rfl⟩ := List.exists_cons_of_ne_nil hr
  have hs' : s.rest = x :: u :: r := by simpa using hs
  obtain ⟨e', hpe, he⟩ := hp s x u r hs' hx
  exact ⟨e', _, hpe, he, leaves_advance hs' hl⟩

/-- `parsePrimary` reads `[`…`]` with `parseArrayLiteral`. -/
theorem parsePrimary_array {T : Edition} (f : Nat) (sp : Span) (es : List Expr)
    (h : ReadsE T (Parse.parseArrayLiteral blk f) (.array sp es) (fun _ => True)) :
    ReadsE T (Parse.parsePrimary blk (f + 1)) (.array sp es) (fun _ => True) := by
  intro s ts rest hT hP hs hl ht hn hr he ha
  obtain ⟨lp, its, rp, rfl, hlp, _, _⟩ := Touching.enclosed (by simpa [Expr.words, enclose] using ht)
  obtain ⟨e', s', hp, hee, hL⟩ := h s _ rest hT hP hs hl ht hn hr he ha
  refine ⟨e', s', ?_, hee, hL⟩
  simp only [Parse.parsePrimary, Parse.diagnoseArrowDefault_ok]
  rw [Parse.bind_eq (Parse.peek_eq (by simpa using hs))]
  simp only [hlp]
  exact hp

/-- `parsePrimary` reads `new …` with `parseNew`. -/
theorem parsePrimary_new {T : Edition} (f : Nat) (sp : Span) (c : String) (targs : List TypeExpr)
    (args : List Expr) (h : ReadsE T (Parse.parseNew blk f) (.new sp c targs args) (fun _ => True)) :
    ReadsE T (Parse.parsePrimary blk (f + 1)) (.new sp c targs args) (fun _ => True) := by
  intro s ts rest hT hP hs hl ht hn hr he ha
  have ht' := ht
  rw [show (Expr.new sp c targs args).words = [.keyword "new"] :: _ from rfl] at ht'
  obtain ⟨nw, ts₁, rfl, hnw, _⟩ := Touching.cons_one ht'
  obtain ⟨e', s', hp, hee, hL⟩ := h s _ rest hT hP hs hl ht hn hr he ha
  refine ⟨e', s', ?_, hee, hL⟩
  simp only [Parse.parsePrimary, Parse.diagnoseArrowDefault_ok]
  rw [Parse.bind_eq (Parse.peek_eq (by simpa using hs))]
  simp only [hnw]
  exact hp

/-- `parsePrimary` reads `{`…`}` with `parseObjectLiteral`. -/
theorem parsePrimary_object {T : Edition} (f : Nat) (sp : Span) (ps : List Property)
    (h : ReadsE T (Parse.parseObjectLiteral blk f) (.object sp ps) (fun _ => True)) :
    ReadsE T (Parse.parsePrimary blk (f + 1)) (.object sp ps) (fun _ => True) := by
  intro s ts rest hT hP hs hl ht hn hr he ha
  obtain ⟨lp, its, rp, rfl, hlp, _, _⟩ := Touching.enclosed (by simpa [Expr.words, enclose] using ht)
  obtain ⟨e', s', hp, hee, hL⟩ := h s _ rest hT hP hs hl ht hn hr he ha
  refine ⟨e', s', ?_, hee, hL⟩
  simp only [Parse.parsePrimary, Parse.diagnoseArrowDefault_ok]
  rw [Parse.bind_eq (Parse.peek_eq (by simpa using hs))]
  simp only [hlp]
  exact hp


/-- Every primary expression, with the levels below it read with less fuel. -/
theorem primary_reads {T : Edition} {depth : Nat} (f : Nat)
    (IH : ∀ g ≤ f, AllRead blk T g depth) (e : Expr)
    (he : e.wfAt T .primary = true) (hn : need .primary e ≤ f + 1) (hd : e.blockDepth ≤ depth) :
    ReadsE T (Parse.parsePrimary blk (f + 1)) e (fun _ => True) := by
  cases e with
  | ident sp n =>
    have hn' : n ∉ Parse.refusedNames := by simpa [Expr.wfAt, exprName] using he
    exact readsE_one (k := .ident n) (by simp [Expr.words, identWord]) fun s x u r hs hx =>
      ⟨_, parsePrimary_ident f s x u r n hs hx hn', by simp [Expr.erase]⟩
  | number sp t =>
    exact readsE_one (k := .number t) (by simp [Expr.words]) fun s x u r hs hx =>
      ⟨_, parsePrimary_simple f s x u r (.number x.span t) hs (by simp [simpleExpr, hx]), by simp [Expr.erase]⟩
  | bigint sp t =>
    exact readsE_one (k := .bigint t) (by simp [Expr.words]) fun s x u r hs hx =>
      ⟨_, parsePrimary_simple f s x u r (.bigint x.span t) hs (by simp [simpleExpr, hx]), by simp [Expr.erase]⟩
  | string sp v =>
    exact readsE_one (k := .string v) (by simp [Expr.words]) fun s x u r hs hx =>
      ⟨_, parsePrimary_simple f s x u r (.string x.span v) hs (by simp [simpleExpr, hx]), by simp [Expr.erase]⟩
  | regexp sp v target fl =>
    exact readsE_one (k := .regexp v target fl) (by simp [Expr.words]) fun s x u r hs hx =>
      ⟨_, parsePrimary_simple f s x u r (.regexp x.span v target fl) hs (by simp [simpleExpr, hx]), by simp [Expr.erase]⟩
  | bool sp b =>
    cases b
    · exact readsE_one (k := .keyword "false") (by simp [Expr.words, keywordWord]) fun s x u r hs hx =>
        ⟨_, parsePrimary_simple f s x u r (.bool x.span false) hs (by simp [simpleExpr, hx]), by simp [Expr.erase]⟩
    · exact readsE_one (k := .keyword "true") (by simp [Expr.words, keywordWord]) fun s x u r hs hx =>
        ⟨_, parsePrimary_simple f s x u r (.bool x.span true) hs (by simp [simpleExpr, hx]), by simp [Expr.erase]⟩
  | null sp =>
    exact readsE_one (k := .keyword "null") (by simp [Expr.words, keywordWord]) fun s x u r hs hx =>
      ⟨_, parsePrimary_simple f s x u r (.null x.span) hs (by simp [simpleExpr, hx]), by simp [Expr.erase]⟩
  | this sp =>
    exact readsE_one (k := .keyword "this") (by simp [Expr.words, keywordWord]) fun s x u r hs hx =>
      ⟨_, parsePrimary_simple f s x u r (.this x.span) hs (by simp [simpleExpr, hx]), by simp [Expr.erase]⟩
  | paren sp inner =>
    simp only [Expr.wfAt] at he
    simp only [need, Level.cost, Expr.height] at hn
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    exact parsePrimary_paren (g + 1) sp inner (expression_reads g inner
      (IH g (by omega) .assign inner he (by simp only [need, Level.cost]; omega) hd))
  | array sp es =>
    simp only [Expr.wfAt] at he
    simp only [need, Level.cost, Expr.height] at hn
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    exact parsePrimary_array (g + 1) sp es (parseArrayLiteral_reads g sp es fun x hx =>
      parseElement_of (Expr.allWF_iff.mp he x hx) fun v hv hh hbd =>
        IH g (by omega) .assign v hv
          (by have := Expr.height_le_heightOf hx; simp only [need, Level.cost]; omega)
          (by have := Expr.blockDepth_le_blockDepthOf hx; exact Nat.le_trans hbd (Nat.le_trans this hd)))
  | object sp ps =>
    simp only [Expr.wfAt] at he
    simp only [need, Level.cost, Expr.height] at hn
    obtain ⟨h, rfl⟩ : ∃ h, f = h + 1 + 1 := ⟨f - 2, by omega⟩
    refine parsePrimary_object (h + 1 + 1) sp ps (parseObjectLiteral_reads (h + 1) sp ps fun q hq =>
      parseProperty_reads h q (Property.allWF_iff.mp he q hq) (fun sp' key v hqv => ?_) (fun sp' v hqv => ?_))
    all_goals
      subst hqv
      have hw := Property.allWF_iff.mp he _ hq
      have hh := Property.height_le_heightOf hq
      simp only [Property.wf, Bool.and_eq_true] at hw
      simp only [Property.height] at hh
      exact IH h (by omega) .assign v (by first | exact hw | exact hw.2)
        (by simp only [need, Level.cost]; omega)
        (by have := Property.blockDepth_le_blockDepthOf hq
            simp only [Property.blockDepth] at this
            exact Nat.le_trans this hd)
  | new sp c ts as =>
    simp only [Expr.wfAt, Bool.and_eq_true] at he
    simp only [need, Level.cost, Expr.height] at hn
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 + 1 := ⟨f - 2, by omega⟩
    exact parsePrimary_new (g + 1 + 1) sp c ts as (parseNew_reads g sp c ts as he.1.1 he.1.2 fun x hx =>
      parseElement_of (Expr.allWF_iff.mp he.2 x hx) fun v hv hh hbd =>
        IH g (by omega) .assign v hv
          (by have := Expr.height_le_heightOf hx; simp only [need, Level.cost]; omega)
          (by have := Expr.blockDepth_le_blockDepthOf hx; exact Nat.le_trans hbd (Nat.le_trans this hd)))
  | _ => simp [Expr.wfAt] at he

/-- `parseArrow`, with the block parser `blk`, reads well-formed block arrows
whose bodies have depth less than `depth`. The statement round trip supplies
this reader for the block parser that `parseStatement` passes. -/
def ArrowBlocksRead (blk : ParseM Stmt) (T : Edition) (depth : Nat) : Prop :=
  ∀ (g : Nat) (sp : Span) (parens : Bool) (ps : List Param) (b : Stmt),
    b.depth < depth →
    (Expr.arrowBlock sp parens ps b).wfAt T .assign = true →
      ReadsE T (Parse.parseArrow blk (g + 1)) (.arrowBlock sp parens ps b) EndsAssign

theorem ArrowBlocksRead.mono_depth {T : Edition} {small large : Nat}
    (h : ArrowBlocksRead blk T large) (hle : small ≤ large) : ArrowBlocksRead blk T small := by
  intro g sp parens ps b hd hw
  exact h g sp parens ps b (Nat.lt_of_lt_of_le hd hle) hw

/-- The step of the induction on fuel. -/
theorem allRead_succ {T : Edition} {depth : Nat} (f : Nat) (hB : ArrowBlocksRead blk T depth)
    (IH : ∀ g ≤ f, AllRead blk T g depth) : AllRead blk T (f + 1) depth := by
  intro level e he hn hd
  simp only [need] at hn
  cases level with
  | primary => exact primary_reads f IH e he hn hd
  | lhs =>
    simp only [Level.cost] at hn
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    exact parseLeftHandSide_reads (g + 1) e he
      (IH (g + 1) (Nat.le_refl _) .primary (lhsHead e) (wf_lhsHead e he)
        (by have := height_lhsHead e; simp only [need, Level.cost]; omega)
        (Nat.le_trans (blockDepth_lhsHead e) hd))
      (fun x hx hbd hw => expression_reads g x
        (IH g (by omega) .assign x hw (by simp only [need, Level.cost]; omega) (Nat.le_trans hbd hd)))
      (fun args ha hbd hw => parseArguments_reads g args fun x hx =>
        parseElement_of (Expr.allWF_iff.mp hw x hx) fun v hv hh hvd =>
          IH g (by omega) .assign v hv
            (by have := Expr.height_le_heightOf hx; simp only [need, Level.cost]; omega)
            (Nat.le_trans hvd (Nat.le_trans (Expr.blockDepth_le_blockDepthOf hx) (Nat.le_trans hbd hd))))
  | «postfix» =>
    simp only [Level.cost] at hn
    exact parsePostfix_reads f e he fun x hx hbd hw =>
      IH f (Nat.le_refl _) .lhs x hw (by simp only [need, Level.cost]; omega) (Nat.le_trans hbd hd)
  | unary =>
    simp only [Level.cost] at hn
    exact parseUnary_reads f e he
      (fun x hx hbd hw => IH f (Nat.le_refl _) .unary x hw
        (by simp only [need, Level.cost]; omega) (Nat.le_trans hbd hd))
      (fun x hx hbd hw => IH f (Nat.le_refl _) .lhs x hw
        (by simp only [need, Level.cost]; omega) (Nat.le_trans hbd hd))
      (fun hw => IH f (Nat.le_refl _) .postfix e hw (by simp only [need, Level.cost]; omega) hd)
  | bin m =>
    simp only [Level.cost] at hn
    exact parseBinary_reads f m e he
      (IH f (Nat.le_refl _) .unary (binHead e) (wf_binHead e he)
        (by have := height_binHead e; simp only [need, Level.cost]; omega)
        (Nat.le_trans (blockDepth_binHead e) hd))
      (fun x k hx hbd hw => IH f (Nat.le_refl _) (.bin k) x hw
        (by simp only [need, Level.cost]; omega) (Nat.le_trans hbd hd))
  | cond =>
    simp only [Level.cost] at hn
    exact parseConditional_reads f e he
      (fun x hx hbd hw => IH f (Nat.le_refl _) (.bin 0) x hw
        (by simp only [need, Level.cost]; omega) (Nat.le_trans hbd hd))
      (fun x hx hbd hw => IH f (Nat.le_refl _) .assign x hw
        (by simp only [need, Level.cost]; omega) (Nat.le_trans hbd hd))
  | assign =>
    simp only [Level.cost] at hn
    exact parseAssign_reads f e he
      (fun x hx hbd hw => IH f (Nat.le_refl _) .cond x hw
        (by simp only [need, Level.cost]; omega) (Nat.le_trans hbd hd))
      (fun x hx hbd hw => IH f (Nat.le_refl _) .assign x hw
        (by simp only [need, Level.cost]; omega) (Nat.le_trans hbd hd))
      (fun sp p ps b h => by
        subst h
        simp only [Expr.height] at hn
        obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
        simp only [Expr.wfAt, Bool.and_eq_true, List.all_eq_true] at he
        exact parseArrow_reads g sp p ps b he.1.1.1 he.1.1.2 he.2
          (IH g (by omega) .assign b he.1.2 (by simp only [need, Level.cost]; omega) hd))
      (fun sp p ps b h => by
        subst h
        simp only [Expr.height] at hn
        obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
        exact hB g sp p ps b (by simp only [Expr.blockDepth] at hd; omega) he)

theorem exprs_read_le (T : Edition) {depth : Nat} (hB : ArrowBlocksRead blk T depth) :
    ∀ f, ∀ g ≤ f, AllRead blk T g depth := by
  intro f
  induction f with
  | zero =>
    intro g hg level e _ hn _
    have : g = 0 := by omega
    subst this
    cases level <;> simp only [need, Level.cost] at hn <;> omega
  | succ f ih =>
    intro g hg
    by_cases h : g ≤ f
    · exact ih g h
    · have : g = f + 1 := by omega
      subst this
      exact allRead_succ f hB ih

/-- The parser's round trip for expressions, on tokens: with fuel `f`, the
function for each level reads the printed tokens of every expression that is
well formed there, needs at most `f` and has block depth at most `depth`.
It reads the expression apart from spans, whatever follows that ends the
level. -/
theorem exprs_read (T : Edition) {depth : Nat} (hB : ArrowBlocksRead blk T depth) (f : Nat) :
    AllRead blk T f depth :=
  exprs_read_le T hB f f (Nat.le_refl _)

/-! ### What follows an expression -/

/-- A scan either needs more tokens at a bracket depth, or has stopped.
Stopping without `>` differs from needing more tokens: a top-level logical
operator rules out type arguments even when more tokens follow it. -/
inductive TypeArgScan where
  | more (depth : Nat)
  | done (found : Bool)

/-- `closesKinds` with an explicit result for a scan that needs more tokens. -/
def scanKinds (depth : Nat) : List TokenKind → TypeArgScan
  | [] => .more depth
  | k :: rest =>
    match k with
    | .eof => .done false
    | .punct "(" | .punct "[" | .punct "{" => scanKinds (depth + 1) rest
    | .punct ")" | .punct "]" | .punct "}" =>
      if depth == 0 then .done false else scanKinds (depth - 1) rest
    | .punct ";" | .punct "&&" | .punct "||" | .punct "??"
    | .punct "===" | .punct "!==" | .punct "==" | .punct "!="
    | .punct "+" | .punct "*" | .punct "/" | .punct "%" | .punct "**" =>
      if depth == 0 then .done false else scanKinds depth rest
    | .punct ">" => .done true
    | _ => scanKinds depth rest

theorem scanKinds_append (d : Nat) (a b : List TokenKind) :
    scanKinds d (a ++ b) =
      match scanKinds d a with
      | .more n => scanKinds n b
      | .done v => .done v := by
  induction a generalizing d with
  | nil => rfl
  | cons k a ih =>
    simp only [List.cons_append, scanKinds]
    split <;> simp_all
    all_goals split <;> simp_all

/-- `followObs` reads the tail of a list only through its first kind. -/
theorem followObs_cons {k : TokenKind} {nl : Bool} {a b : List (TokenKind × Bool)}
    (h : (a.map Prod.fst).head? = (b.map Prod.fst).head?) :
    followObs ((k, nl) :: a) = followObs ((k, nl) :: b) := by
  simp only [followObs]; rw [h]

/-- Every `>` is a candidate for `closeObs`. Its block-arrow refusal also
implies a hit in the conservative kind-only scan. -/
theorem closesKinds_of_closeObs : ∀ {d : Nat} {xs : List (TokenKind × Bool)},
    closeObs d xs = true → closesKinds d (xs.map Prod.fst) = true
  | _, [], h => by simp [closeObs] at h
  | d, (k, nl) :: xs, h => by
    have ih : ∀ {d'}, closeObs d' xs = true → closesKinds d' (xs.map Prod.fst) = true :=
      fun h => closesKinds_of_closeObs h
    simp only [closeObs] at h
    simp only [List.map_cons, closesKinds]
    split <;> simp_all <;> grind

/-- `closeObs` ignores the newline flag of a `(`, wherever it is. -/
theorem closeObs_paren (d : Nat) (pre a : List (TokenKind × Bool)) (nl : Bool) :
    closeObs d (pre ++ (.punct "(", nl) :: a) = closeObs d (pre ++ (.punct "(", false) :: a) := by
  have hf : ∀ (pre : List (TokenKind × Bool)),
      followObs (pre ++ (.punct "(", nl) :: a) = followObs (pre ++ (.punct "(", false) :: a) := by
    intro pre
    match pre with
    | [] => simp [followObs]
    | [(k, f)] => exact followObs_cons rfl
    | (k, f) :: _ :: _ => exact followObs_cons rfl
  induction pre generalizing d with
  | nil => simp [closeObs]
  | cons p pre ih =>
    obtain ⟨k, f⟩ := p
    simp only [List.cons_append, closeObs]
    split <;> simp_all

/-- `followObs` after a prefix depends on what follows only through the
first kind and its own answer. -/
theorem followObs_append {x a b : List (TokenKind × Bool)}
    (hh : (a.map Prod.fst).head? = (b.map Prod.fst).head?) (hf : followObs a = followObs b) :
    followObs (x ++ a) = followObs (x ++ b) := by
  match x with
  | [] => exact hf
  | [(k, nl)] => exact followObs_cons hh
  | (k, nl) :: _ :: _ => exact followObs_cons (by simp)

/-- `closeObs` passes through `x` and comes back to the depth where it
started, unless it stops first. So what follows matters only through what
`AfterEquivObs` compares, at any depth. -/
def NeutralObs (x : List (TokenKind × Bool)) : Prop :=
  ∀ d (a b : List (TokenKind × Bool)), (a.map Prod.fst).head? = (b.map Prod.fst).head? →
    followObs a = followObs b → closeObs d a = closeObs d b → closeObs d (x ++ a) = closeObs d (x ++ b)

theorem NeutralObs.nil : NeutralObs [] := fun _ _ _ _ _ h => h

theorem NeutralObs.append {x y : List (TokenKind × Bool)} (hx : NeutralObs x) (hy : NeutralObs y) :
    NeutralObs (x ++ y) := by
  intro d a b hh hf hc
  rw [List.append_assoc, List.append_assoc]
  apply hx d
  · cases y with
    | nil => simpa using hh
    | cons p y => simp
  · exact followObs_append hh hf
  · exact hy d a b hh hf hc

/-- A token other than a bracket and the end of the file, with any newline flag. -/
theorem NeutralObs.one {k : TokenKind} (nl : Bool) (h1 : k ∉ [.punct "(", .punct "[", .punct "{",
    .punct ")", .punct "]", .punct "}", .eof]) : NeutralObs [(k, nl)] := by
  intro d a b _ hf hc
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h1
  simp only [List.cons_append, List.nil_append, closeObs]
  split <;> simp_all

/-- A group in brackets, with any newline flags. -/
theorem NeutralObs.enclosed {o c : String} (ho : o ∈ ["(", "[", "{"]) (hc : c ∈ [")", "]", "}"])
    (nlo nlc : Bool) {x : List (TokenKind × Bool)} (h : NeutralObs x) :
    NeutralObs ((.punct o, nlo) :: (x ++ [(.punct c, nlc)])) := by
  intro d a b _ _ hcl
  have hopen : ∀ t, closeObs d ((.punct o, nlo) :: t) = closeObs (d + 1) t := by
    simp at ho; rcases ho with rfl | rfl | rfl <;> intro t <;> simp [closeObs]
  simp only [List.cons_append, hopen, List.append_assoc]
  apply h (d + 1)
  · rfl
  · simp at hc; rcases hc with rfl | rfl | rfl <;>
      simp [followObs, Parse.typeArgumentFollowBinary, Parse.typeArgumentFollowStartsExpression]
  · simp at hc; rcases hc with rfl | rfl | rfl <;> simpa [closeObs] using hcl

/-- A scan that passes through `ks` leaves the bracket depth unchanged.
It may instead stop at `>` or at a token that rules out type arguments.
The same holds for `closeObs` on the tokens printed on one line. -/
def Neutral (ks : List TokenKind) : Prop :=
  (∀ d, match scanKinds d ks with
    | .more n => n = d
    | .done _ => True) ∧ NeutralObs (sameLine ks)

/-- Printed tokens that `Neutral` covers are neutral for `closeObs` too. -/
theorem Neutral.obs {ks : List TokenKind} (h : Neutral ks) : NeutralObs (sameLine ks) := h.2

theorem Neutral.nil : Neutral [] := ⟨fun _ => rfl, NeutralObs.nil⟩

theorem Neutral.append {a b : List TokenKind} (ha : Neutral a) (hb : Neutral b) :
    Neutral (a ++ b) := by
  refine ⟨fun d => ?_, by rw [sameLine_append]; exact ha.2.append hb.2⟩
  rw [scanKinds_append]
  have h := ha.1 d
  cases hs : scanKinds d a with
  | done v => trivial
  | more n =>
    simp only [hs] at h
    subst n
    exact hb.1 d

/-- A token other than a bracket, a `;` and the end of the file. -/
theorem Neutral.one {k : TokenKind} (h1 : k ∉ [.punct "(", .punct "[", .punct "{", .punct ")", .punct "]",
    .punct "}", .punct ";", .eof]) : Neutral [k] := by
  refine ⟨fun d => ?_, NeutralObs.one false (by
    simp at h1 ⊢
    exact ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2.1, h1.2.2.2.2.2.1, h1.2.2.2.2.2.2.2⟩)⟩
  simp at h1
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h1
  by_cases hs : k ∈ [.punct "&&", .punct "||", .punct "??",
      .punct "===", .punct "!==", .punct "==", .punct "!=",
      .punct "+", .punct "*", .punct "/", .punct "%", .punct "**"]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals cases d <;> simp [scanKinds]
  by_cases hg : k = .punct ">"
  · subst k; simp [scanKinds]
  cases k with
  | punct p =>
    simp only [TokenKind.punct.injEq] at h1 h2 h3 h4 h5 h6 h7 hg
    simp_all [scanKinds]
  | eof => exact absurd rfl h8
  | _ => rfl

theorem Neutral.semicolon : Neutral [.punct ";"] :=
  ⟨fun d => by cases d <;> simp [scanKinds], NeutralObs.one false (by simp)⟩

/-- A group in brackets. -/
theorem Neutral.enclosed {o c : String} (ho : o ∈ ["(", "[", "{"]) (hc : c ∈ [")", "]", "}"])
    {ks : List TokenKind} (h : Neutral ks) : Neutral (.punct o :: (ks ++ [.punct c])) := by
  refine ⟨fun d => ?_, by
    rw [sameLine_cons, sameLine_append]; exact NeutralObs.enclosed ho hc false false h.2⟩
  have hopen : scanKinds d (.punct o :: (ks ++ [.punct c])) =
      scanKinds (d + 1) (ks ++ [.punct c]) := by
    simp at ho
    rcases ho with rfl | rfl | rfl <;> simp [scanKinds]
  rw [hopen, scanKinds_append]
  have hn := h.1 (d + 1)
  cases hs : scanKinds (d + 1) ks with
  | done v => trivial
  | more n =>
    simp only [hs] at hn
    subst n
    simp at hc
    rcases hc with rfl | rfl | rfl <;> simp [scanKinds]


theorem Neutral.cons {k : TokenKind} {ks : List TokenKind} (hk : k ∉ [.punct "(", .punct "[", .punct "{",
    .punct ")", .punct "]", .punct "}", .punct ";", .eof]) (h : Neutral ks) : Neutral (k :: ks) :=
  Neutral.append (a := [k]) (Neutral.one hk) h

/-- Tokens none of which is a bracket, a `;` or the end of the file. -/
theorem Neutral.all : ∀ {ks : List TokenKind}, (∀ k ∈ ks, k ∉ [.punct "(", .punct "[", .punct "{",
    .punct ")", .punct "]", .punct "}", .punct ";", .eof]) → Neutral ks
  | [], _ => Neutral.nil
  | k :: ks, h => Neutral.cons (h k (by simp)) (Neutral.all fun x hx => h x (by simp [hx]))

theorem Neutral.join : ∀ {xs : List (List TokenKind)}, (∀ x ∈ xs, Neutral x) → Neutral (joined "," xs)
  | [], _ => Neutral.nil
  | [x], h => by simpa [joined] using h x (by simp)
  | x :: y :: xs, h => by
    show Neutral (x ++ .punct "," :: joined "," (y :: xs))
    exact Neutral.append (h x (by simp)) (Neutral.cons (by simp)
      (Neutral.join fun z hz => h z (by simp at hz ⊢; rcases hz with h' | h' <;> simp [h'])))

theorem neutral_binOp (op : BinOp) : Neutral (symbol op.symbol) := by
  apply Neutral.all
  cases op <;> simp [BinOp.symbol, symbol, Lex.reservedWords, punctWord, keywordWord]

theorem neutral_assignOp (op : AssignOp) : Neutral (symbol op.symbol) := by
  apply Neutral.all
  cases op <;> simp [AssignOp.symbol, symbol, Lex.reservedWords, punctWord]

theorem neutral_unaryOp (op : UnaryOp) : Neutral (symbol op.symbol) := by
  apply Neutral.all
  cases op <;> simp [UnaryOp.symbol, symbol, Lex.reservedWords, punctWord, keywordWord]

theorem neutral_updateOp (op : UpdateOp) : Neutral [.punct op.symbol] := by
  apply Neutral.all
  cases op <;> simp [UpdateOp.symbol]

theorem neutral_propertyName (n : String) : Neutral (propertyName n) := by
  apply Neutral.all
  unfold propertyName; split <;> simp [keywordWord, identWord]

theorem neutral_key (k : PropKey) : Neutral (k.words.flatten) := by
  cases k with
  | ident n => simpa [PropKey.words] using neutral_propertyName n
  | string v => exact Neutral.all (by simp [PropKey.words])
  | number t => exact Neutral.all (by simp [PropKey.words])

mutual

/-- The tokens of a type are neutral: its brackets match, and it has no `;`. -/
theorem TypeExpr.neutral : ∀ t : TypeExpr, Neutral t.tokens
  | .indexed _ receiver key => by
    simpa [TypeExpr.tokens, TypeExpr.words, punctWord] using
      Neutral.append (TypeExpr.neutral receiver)
        (Neutral.enclosed (o := "[") (c := "]") (by simp) (by simp)
          (Neutral.one (k := .string key) (by simp)))
  | .function sp ps result => by
    rw [tokens_function]
    have h := Neutral.append
      (Neutral.enclosed (o := "(") (c := ")") (by simp) (by simp) (Neutral.join (TypeParam.neutralAll ps)))
      (Neutral.cons (k := .punct "=>") (by simp) (TypeExpr.neutral result))
    simpa using h
  | .predicate _ _ target => by
    simpa [TypeExpr.tokens, TypeExpr.words, identWord] using
      Neutral.cons (k := .ident _) (by simp) (Neutral.cons (k := .ident "is") (by simp) (TypeExpr.neutral target))
  | .ref _ n [] => Neutral.all (by simp [TypeExpr.tokens, TypeExpr.words, identWord])
  | .ref sp n (a :: as) => by
    rw [tokens_ref sp n _ (by simp)]
    exact Neutral.cons (by simp) (Neutral.cons (by simp)
      (Neutral.append (Neutral.join (TypeExpr.neutralAll (a :: as))) (Neutral.one (by simp))))
  | .paren sp i => by
    rw [TypeExpr.tokens_paren]
    exact Neutral.enclosed (o := "(") (c := ")") (by simp) (by simp) (TypeExpr.neutral i)
  | .array sp e => by
    rw [TypeExpr.tokens_array]
    exact Neutral.append (TypeExpr.neutral e)
      (by simpa using Neutral.enclosed (o := "[") (c := "]") (by simp) (by simp) Neutral.nil)
  | .union _ [] => by simpa [TypeExpr.tokens, TypeExpr.words, separated, TypeExpr.wordsOf] using Neutral.nil
  | .union sp [m] => by rw [tokens_union_one]; exact Neutral.cons (by simp) (TypeExpr.neutral m)
  | .union sp (m₁ :: m₂ :: ms) => by
    rw [tokens_union]; exact Neutral.append (TypeExpr.neutral m₁) (TypeExpr.neutralBars (m₂ :: ms))
  | .keyword _ n => Neutral.all (by
      simp only [TypeExpr.tokens, TypeExpr.words]; split <;> simp [keywordWord, identWord])
  | .null _ => Neutral.all (by simp [TypeExpr.tokens, TypeExpr.words, keywordWord])
  | .literal _ l => Neutral.all (by
      cases l <;> simp [TypeExpr.tokens, TypeExpr.words, LitType.words, keywordWord])
  | .tuple sp false es => by
    rw [tokens_tuple]
    exact Neutral.enclosed (o := "[") (c := "]") (by simp) (by simp) (Neutral.join (TypeExpr.neutralAll es))
  | .tuple sp true es => by
    rw [tokens_readonly, tokens_tuple]
    exact Neutral.cons (by simp)
      (Neutral.enclosed (o := "[") (c := "]") (by simp) (by simp) (Neutral.join (TypeExpr.neutralAll es)))
  | .object sp fields => by
    rw [tokens_object]
    exact Neutral.enclosed (o := "{") (c := "}") (by simp) (by simp)
      (TypeField.neutralAll fields)

theorem TypeField.neutral (field : TypeField) : Neutral field.tokens := by
  cases field with
  | field sp readonly name optional type =>
    have hreadonly : Neutral (if readonly then [.ident "readonly"] else []) := by
      cases readonly <;> simp [Neutral.all]
    have hname := neutral_propertyName name
    have hoptional : Neutral (if optional then [.punct "?"] else []) := by
      cases optional <;> simp [Neutral.all]
    have hcolon : Neutral [.punct ":"] := Neutral.one (by decide)
    have hsemi : Neutral [.punct ";"] := Neutral.semicolon
    have htype := TypeExpr.neutral type
    cases readonly <;> cases optional <;>
      simpa [TypeField.tokens, TypeField.words, TypeExpr.tokens, identWord, punctWord, List.append_assoc] using
        hreadonly.append (hname.append (hoptional.append (hcolon.append (htype.append hsemi))))

theorem TypeField.neutralAll : ∀ fields : List TypeField, Neutral (TypeField.tokensOf fields)
  | [] => by simp [TypeField.tokensOf, Neutral.nil]
  | field :: fields => by
    simp only [TypeField.tokensOf, List.map_cons, List.flatten_cons]
    exact Neutral.append (TypeField.neutral field) (TypeField.neutralAll fields)

theorem TypeExpr.neutralAll : ∀ ts : List TypeExpr, ∀ x ∈ ts.map TypeExpr.tokens, Neutral x
  | [], _, h => by simp at h
  | t :: ts, x, h => by
    simp at h
    rcases h with rfl | h
    · exact TypeExpr.neutral t
    · exact TypeExpr.neutralAll ts x (by simpa using h)

theorem TypeExpr.neutralBars : ∀ ts : List TypeExpr,
    Neutral (ts.map fun i => .punct "|" :: i.tokens).flatten
  | [] => Neutral.nil
  | t :: ts => by
    simp only [List.map_cons, List.flatten_cons]
    exact Neutral.append (Neutral.cons (by simp) (TypeExpr.neutral t)) (TypeExpr.neutralBars ts)


theorem TypeParam.neutralAll : ∀ ps : List TypeParam, ∀ x ∈ ps.map TypeParam.tokens, Neutral x
  | [], _, h => by simp at h
  | .param n t :: ps, x, h => by
    simp only [List.map_cons, List.mem_cons] at h
    rcases h with rfl | h
    · exact Neutral.cons (by simp) (Neutral.cons (by simp) (TypeExpr.neutral t))
    · exact TypeParam.neutralAll ps x h

end

theorem Param.neutral (p : Param) : Neutral p.words.flatten := by
  obtain ⟨_, n, o, ty⟩ := p
  cases o <;> cases ty with
  | none => exact Neutral.all (by simp [Param.words, optionalMark, typeAnnotation, identWord, punctWord])
  | some t =>
    first
    | have := Neutral.cons (k := .ident n) (by simp) (Neutral.cons (k := .punct ":") (by simp) (TypeExpr.neutral t))
      simpa [Param.words, optionalMark, typeAnnotation, identWord, punctWord, TypeExpr.tokens] using this
    | have := Neutral.cons (k := .ident n) (by simp) (Neutral.cons (k := .punct "?") (by simp)
        (Neutral.cons (k := .punct ":") (by simp) (TypeExpr.neutral t)))
      simpa [Param.words, optionalMark, typeAnnotation, identWord, punctWord, TypeExpr.tokens] using this

theorem ArrayPattern.neutral (p : ArrayPattern) : Neutral p.words.flatten := by
  obtain ⟨inner, h, hk⟩ := p.words_inner
  rw [h]
  exact Neutral.enclosed (by simp) (by simp) (Neutral.all fun k hk' => (hk k hk').not)

theorem Param.bindingWords_neutral (p : Param) : Neutral p.bindingWords.flatten := by
  unfold Param.bindingWords
  split
  · exact p.neutral
  · rename_i pat _
    cases ht : p.type with
    | none => simpa [typeAnnotation] using pat.neutral
    | some t =>
      have := Neutral.append pat.neutral (Neutral.cons (k := .punct ":") (by simp) (TypeExpr.neutral t))
      simpa [typeAnnotation, punctWord, TypeExpr.tokens] using this

theorem Neutral.tokPred : TokPred Neutral where
  nil := Neutral.nil
  append := Neutral.append
  one {k} hk := by
    by_cases h : k = .punct ";"
    · subst h; exact Neutral.semicolon
    · exact Neutral.one (by simp at hk ⊢; exact ⟨hk.1, hk.2.1, hk.2.2.1, hk.2.2.2.1, hk.2.2.2.2.1, hk.2.2.2.2.2.1, h, hk.2.2.2.2.2.2⟩)
  enclosed ho hc h := Neutral.enclosed ho hc h
  type := TypeExpr.neutral
  param := Param.neutral
  pattern := ArrayPattern.neutral

mutual

/-- The tokens of an expression are neutral: its brackets match, and it has no
`;`. -/
theorem Expr.neutral : ∀ e : Expr, Neutral e.tokens
  | .ident _ n => Neutral.all (by simp [Expr.tokens, Expr.words, identWord])
  | .regexp .. | .number .. | .bigint .. | .string .. | .null _ | .this _ => Neutral.all (by simp [Expr.tokens, Expr.words, keywordWord])
  | .bool _ b => Neutral.all (by cases b <;> simp [Expr.tokens, Expr.words, keywordWord])
  | .array _ es => by
    have h := Neutral.enclosed (o := "[") (c := "]") (by simp) (by simp) (Neutral.join (Expr.neutralAll es))
    simpa [Expr.tokens, Expr.words, enclose, punctWord, separated_flatten, Expr.wordsOf_eq, List.map_map,
      Function.comp_def] using h
  | .object _ ps => by
    have h := Neutral.enclosed (o := "{") (c := "}") (by simp) (by simp) (Neutral.join (Property.neutralAll ps))
    simpa [Expr.tokens, Expr.words, enclose, punctWord, separated_flatten, Property.wordsOf_eq, List.map_map,
      Function.comp_def] using h
  | .paren _ i => by
    have h := Neutral.enclosed (o := "(") (c := ")") (by simp) (by simp) (Expr.neutral i)
    simpa [Expr.tokens, Expr.words, punctWord] using h
  | .new sp c ts as => by
    rw [Expr.tokens_new]
    exact Neutral.cons (by simp) (Neutral.append (TypeExpr.neutral (.ref sp c ts))
      (Neutral.enclosed (o := "(") (c := ")") (by simp) (by simp) (Neutral.join (Expr.neutralAll as))))
  | .member _ o n => by
    have h := Neutral.append (Expr.neutral o) (Neutral.cons (k := .punct ".") (by simp) (neutral_propertyName n))
    simpa [Expr.tokens, Expr.words, punctWord] using h
  | .optMember _ o n => by
    have h := Neutral.append (Expr.neutral o) (Neutral.cons (k := .punct "?.") (by simp) (neutral_propertyName n))
    simpa [Expr.tokens, Expr.words, punctWord] using h
  | .index _ o i => by
    have h := Neutral.append (Expr.neutral o)
      (Neutral.enclosed (o := "[") (c := "]") (by simp) (by simp) (Expr.neutral i))
    simpa [Expr.tokens, Expr.words, punctWord] using h
  | .optIndex _ o i => by
    have h := Neutral.append (Expr.neutral o) (Neutral.cons (k := .punct "?.") (by simp)
      (Neutral.enclosed (o := "[") (c := "]") (by simp) (by simp) (Expr.neutral i)))
    simpa [Expr.tokens, Expr.words, punctWord] using h
  | .call _ c as => by
    have h := Neutral.append (Expr.neutral c)
      (Neutral.enclosed (o := "(") (c := ")") (by simp) (by simp) (Neutral.join (Expr.neutralAll as)))
    simpa [Expr.tokens, Expr.words, enclose, punctWord, separated_flatten, Expr.wordsOf_eq, List.map_map,
      Function.comp_def] using h
  | .unary _ op a => by
    have h := Neutral.append (neutral_unaryOp op) (Expr.neutral a)
    simpa [Expr.tokens, Expr.words] using h
  | .prefix _ op a => by
    have h := Neutral.append (neutral_updateOp op) (Expr.neutral a)
    simpa [Expr.tokens, Expr.words, punctWord] using h
  | .postfix _ op a => by
    have h := Neutral.append (Expr.neutral a) (neutral_updateOp op)
    simpa [Expr.tokens, Expr.words, punctWord] using h
  | .binary _ op l r => by
    have h := Neutral.append (Expr.neutral l) (Neutral.append (neutral_binOp op) (Expr.neutral r))
    simpa [Expr.tokens, Expr.words] using h
  | .asConst _ l => by
    have h := Neutral.append (Expr.neutral l) (Neutral.all (ks := [.ident "as", .keyword "const"]) (by simp))
    rw [Expr.tokens_asConst]; exact h
  | .satisfies _ l t => by
    have h := Neutral.append (Expr.neutral l) (Neutral.cons (k := .ident "satisfies") (by simp) (TypeExpr.neutral t))
    rw [Expr.tokens_satisfies]; exact h
  | .spread _ v => by
    have h := Neutral.cons (k := .punct "...") (by simp) (Expr.neutral v)
    simpa [Expr.tokens, Expr.words, punctWord] using h
  | .cond _ t a b => by
    have h := Neutral.append (Expr.neutral t) (Neutral.cons (k := .punct "?") (by simp)
      (Neutral.append (Expr.neutral a) (Neutral.cons (k := .punct ":") (by simp) (Expr.neutral b))))
    simpa [Expr.tokens, Expr.words, punctWord] using h
  | .assign _ op t v => by
    have h := Neutral.append (Expr.neutral t) (Neutral.append (neutral_assignOp op) (Expr.neutral v))
    simpa [Expr.tokens, Expr.words] using h
  | .arrow _ parens ps b => by
    have hb := Neutral.cons (k := .punct "=>") (by simp) (Expr.neutral b)
    rw [Expr.tokens_arrow]
    rcases arrowParams_cases parens ps with ⟨p, _, _, hp⟩ | hp
    · rw [hp]; exact Neutral.append (Neutral.all (by simp [identWord])) hb
    · rw [hp, enclose_params_flatten]
      have h := Neutral.append (Neutral.enclosed (o := "(") (c := ")") (by simp) (by simp)
        (Neutral.join (xs := ps.map fun p => p.bindingWords.flatten)
          (fun x hx => by simp at hx; obtain ⟨p, _, rfl⟩ := hx; exact Param.bindingWords_neutral p))) hb
      simpa using h
  | .arrowBlock _ parens ps b => by
    have hb := Neutral.cons (k := .punct "=>") (by simp) (Stmt.neutral b)
    rw [Expr.tokens_arrowBlock]
    rcases arrowParams_cases parens ps with ⟨p, _, _, hp⟩ | hp
    · rw [hp]; exact Neutral.append (Neutral.all (by simp [identWord])) hb
    · rw [hp, enclose_params_flatten]
      have h := Neutral.append (Neutral.enclosed (o := "(") (c := ")") (by simp) (by simp)
        (Neutral.join (xs := ps.map fun p => p.bindingWords.flatten)
          (fun x hx => by simp at hx; obtain ⟨p, _, rfl⟩ := hx; exact Param.bindingWords_neutral p))) hb
      simpa using h

termination_by e => sizeOf e

theorem Expr.neutralAll : ∀ es : List Expr, ∀ x ∈ es.map Expr.tokens, Neutral x
  | [], _, h => by simp at h
  | e :: es, x, h => by
    simp at h
    rcases h with rfl | h
    · exact Expr.neutral e
    · exact Expr.neutralAll es x (by simpa using h)
termination_by es _ _ => sizeOf es

theorem Property.neutral : ∀ q : Property, Neutral q.tokens
  | .shorthand _ n => Neutral.all (by simp [Property.tokens, Property.words, identWord])
  | .keyValue _ k v => by
    have h := Neutral.append (neutral_key k) (Neutral.cons (k := .punct ":") (by simp) (Expr.neutral v))
    simpa [Property.tokens, Property.words, punctWord] using h
  | .spread _ v => by
    have h := Neutral.cons (k := .punct "...") (by simp) (Expr.neutral v)
    simpa [Property.tokens, Property.words, punctWord] using h

termination_by p => sizeOf p

theorem Property.neutralAll : ∀ ps : List Property, ∀ x ∈ ps.map Property.tokens, Neutral x
  | [], _, h => by simp at h
  | p :: ps, x, h => by
    simp at h
    rcases h with rfl | h
    · exact Property.neutral p
    · exact Property.neutralAll ps x (by simpa using h)
termination_by ps _ _ => sizeOf ps

theorem Stmt.neutral (s : Stmt) : Neutral s.blockWords.flatten := by
  rw [s.blockWords_tokens_lines 0]
  exact Neutral.tokPred.stmtLines s 0 (fun e _ => Expr.neutral e)
termination_by sizeOf s

end

theorem Stmt.neutralOf (ss : List Stmt) : Neutral (Stmt.blockWordsOf ss).flatten := by
  rw [Stmt.blockWordsOf_tokens_lines ss 0]
  exact Neutral.tokPred.stmtLinesOf ss 0 (fun e _ => Expr.neutral e)

theorem Stmt.neutralClauses (cs : List (Option Expr × List Stmt)) :
    Neutral (Stmt.clauseBlockWords cs).flatten := by
  rw [Stmt.clauseBlockWords_tokens_lines cs 0]
  exact Neutral.tokPred.clauseLines cs 0 (fun e _ => Expr.neutral e)

/-- Two lists of tokens after an expression that `afterOK` cannot tell apart:
they start with the same token kind, TypeScript's follow-token test gives
the same answer on them, and `closeObs` gives the same answer at depth 0. -/
def AfterEquivObs (a b : List (TokenKind × Bool)) : Prop :=
  (a.map Prod.fst).head? = (b.map Prod.fst).head? ∧ followObs a = followObs b ∧
    closeObs 0 a = closeObs 0 b

theorem AfterEquivObs.prepend {x : List TokenKind} {a b : List (TokenKind × Bool)} (hx : Neutral x)
    (hne : x ≠ []) (h : AfterEquivObs a b) : AfterEquivObs (sameLine x ++ a) (sameLine x ++ b) := by
  refine ⟨?_, followObs_append h.1 h.2.1, hx.obs 0 a b h.1 h.2.1 h.2.2⟩
  cases x with
  | nil => exact absurd rfl hne
  | cons k x => simp

theorem AfterEquivObs.closer {c : String} (hc : c ∈ [")", "]", "}"]) (a b : List (TokenKind × Bool)) :
    AfterEquivObs ((.punct c, false) :: a) ((.punct c, false) :: b) :=
  ⟨rfl, by simp at hc; rcases hc with rfl | rfl | rfl <;> simp [followObs, Parse.typeArgumentFollowBinary,
      Parse.typeArgumentFollowStartsExpression],
    by simp at hc; rcases hc with rfl | rfl | rfl <;> simp [closeObs]⟩

theorem neutral_args (args : List Expr) : Neutral (enclose "(" ")" (Expr.wordsOf args)).flatten := by
  have h := Neutral.enclosed (o := "(") (c := ")") (by simp) (by simp) (Neutral.join (Expr.neutralAll args))
  simpa [enclose, punctWord, separated_flatten, Expr.wordsOf_eq, List.map_map, Function.comp_def] using h

mutual

/-- `afterOK` depends on what follows only through what `AfterEquivObs` compares. -/
theorem Expr.afterOK_congr : ∀ (e : Expr) {a b : List (TokenKind × Bool)}, AfterEquivObs a b → e.afterOK a = e.afterOK b
  | .this _, a, b, h => by simp [Expr.afterOK]
  | .arrow _ _ _ body, a, b, h => by simp only [Expr.afterOK, Expr.afterOK_congr body h]
  | .arrowBlock .., _, _, _ => rfl
  | .binary _ op l r, a, b, h => by
    obtain ⟨k, ks, hk, _⟩ := binOp_head op
    simp only [Expr.afterOK]
    rw [(Expr.neutral r).obs 0 a b h.1 h.2.1 h.2.2, Expr.afterOK_congr r h,
      Expr.afterOK_congr l (AfterEquivObs.prepend (Neutral.append (neutral_binOp op) (Expr.neutral r))
        (by simp [hk]) h)]
  | .paren _ i, a, b, h => by
    simp only [Expr.afterOK, notFirst, h.1, Expr.afterOK_congr i (AfterEquivObs.closer (c := ")") (by simp) a b)]
  | .member _ o n, a, b, h => by
    simp only [Expr.afterOK]
    exact Expr.afterOK_congr o (AfterEquivObs.prepend (x := .punct "." :: propertyName n)
      (Neutral.cons (by simp) (neutral_propertyName n)) (by simp) h)
  | .optMember _ o n, a, b, h => by
    simp only [Expr.afterOK]
    exact Expr.afterOK_congr o (AfterEquivObs.prepend (x := .punct "?." :: propertyName n)
      (Neutral.cons (by simp) (neutral_propertyName n)) (by simp) h)
  | .index _ o i, a, b, h => by
    simp only [Expr.afterOK]
    have hx := Neutral.enclosed (o := "[") (c := "]") (by simp) (by simp) (Expr.neutral i)
    have ho := Expr.afterOK_congr o (AfterEquivObs.prepend hx (by simp) h)
    rw [ho, Expr.afterOK_congr i (AfterEquivObs.closer (c := "]") (by simp) a b)]
  | .optIndex _ o i, a, b, h => by
    simp only [Expr.afterOK]
    have hx := Neutral.cons (k := .punct "?.") (by simp)
      (Neutral.enclosed (o := "[") (c := "]") (by simp) (by simp) (Expr.neutral i))
    have ho := Expr.afterOK_congr o (AfterEquivObs.prepend hx (by simp) h)
    rw [ho, Expr.afterOK_congr i (AfterEquivObs.closer (c := "]") (by simp) a b)]
  | .call _ c as, a, b, h => by
    simp only [Expr.afterOK]
    rw [Expr.afterOK_congr c (AfterEquivObs.prepend (neutral_args as) (by simp [enclose, punctWord]) h),
      Expr.afterOKList_congr as (AfterEquivObs.closer (c := ")") (by simp) a b)]
  | .unary _ _ x, a, b, h | .prefix _ _ x, a, b, h => by
    simp only [Expr.afterOK]; exact Expr.afterOK_congr x h
  | .postfix _ op x, a, b, h => by
    simp only [Expr.afterOK]
    exact Expr.afterOK_congr x (AfterEquivObs.prepend (x := [.punct op.symbol]) (neutral_updateOp op) (by simp) h)
  | .asConst _ x, a, b, h => by
    simp only [Expr.afterOK]
    exact Expr.afterOK_congr x (AfterEquivObs.prepend (x := [.ident "as", .keyword "const"]) (Neutral.all (by simp))
      (by simp) h)
  | .satisfies _ x t, a, b, h => by
    simp only [Expr.afterOK]
    exact Expr.afterOK_congr x (AfterEquivObs.prepend (Neutral.cons (by simp) (TypeExpr.neutral t)) (by simp) h)
  | .spread _ x, a, b, h => by simp only [Expr.afterOK]; exact Expr.afterOK_congr x h
  | .cond _ t x y, a, b, h => by
    simp only [Expr.afterOK]
    have hy := AfterEquivObs.prepend (x := .punct ":" :: y.tokens) (Neutral.cons (by simp) (Expr.neutral y))
      (by simp) h
    have hx := AfterEquivObs.prepend (x := .punct "?" :: x.tokens ++ .punct ":" :: y.tokens)
      (Neutral.cons (by simp) (Neutral.append (Expr.neutral x) (Neutral.cons (by simp) (Expr.neutral y))))
      (by simp) h
    rw [Expr.afterOK_congr t hx, Expr.afterOK_congr x hy, Expr.afterOK_congr y h]
  | .assign _ op t v, a, b, h => by
    obtain ⟨k, ks, hk, _⟩ := assignOp_head op
    simp only [Expr.afterOK]
    rw [Expr.afterOK_congr v h, Expr.afterOK_congr t (AfterEquivObs.prepend
      (Neutral.append (neutral_assignOp op) (Expr.neutral v)) (by simp [hk]) h)]
  | .array _ es, a, b, h => by
    simp only [Expr.afterOK]
    exact Expr.afterOKList_congr es (AfterEquivObs.closer (c := "]") (by simp) a b)
  | .object _ ps, a, b, h => by
    simp only [Expr.afterOK]
    exact Property.afterOKList_congr ps (AfterEquivObs.closer (c := "}") (by simp) a b)
  | .new _ _ _ as, a, b, h => by
    simp only [Expr.afterOK]
    exact Expr.afterOKList_congr as (AfterEquivObs.closer (c := ")") (by simp) a b)
  | .regexp .., _, _, _ | .ident .., _, _, _ | .number .., _, _, _ | .bigint .., _, _, _ | .string .., _, _, _
  | .bool .., _, _, _ | .null _, _, _, _ => rfl

theorem Expr.afterOKList_congr : ∀ (es : List Expr) {c c' : List (TokenKind × Bool)}, AfterEquivObs c c' →
    Expr.afterOKList c es = Expr.afterOKList c' es
  | [], _, _, _ => rfl
  | [e], _, _, h => by simp only [Expr.afterOKList]; exact Expr.afterOK_congr e h
  | e :: f :: es, _, _, h => by
    simp only [Expr.afterOKList]
    rw [Expr.afterOK_congr e (AfterEquivObs.prepend (x := .punct "," :: joined "," ((f :: es).map Expr.tokens))
      (Neutral.cons (by simp) (Neutral.join (Expr.neutralAll (f :: es)))) (by simp) h),
      Expr.afterOKList_congr (f :: es) h]

theorem Property.afterOK_congr : ∀ (q : Property) {a b : List (TokenKind × Bool)}, AfterEquivObs a b →
    q.afterOK a = q.afterOK b
  | .shorthand .., _, _, _ => rfl
  | .keyValue _ _ v, _, _, h | .spread _ v, _, _, h => by
    simp only [Property.afterOK]; exact Expr.afterOK_congr v h

theorem Property.afterOKList_congr : ∀ (ps : List Property) {c c' : List (TokenKind × Bool)}, AfterEquivObs c c' →
    Property.afterOKList c ps = Property.afterOKList c' ps
  | [], _, _, _ => rfl
  | [q], _, _, h => by simp only [Property.afterOKList]; exact Property.afterOK_congr q h
  | q :: r :: ps, _, _, h => by
    simp only [Property.afterOKList]
    rw [Property.afterOK_congr q (AfterEquivObs.prepend
      (x := .punct "," :: joined "," ((r :: ps).map Property.tokens))
      (Neutral.cons (by simp) (Neutral.join (Property.neutralAll (r :: ps)))) (by simp) h),
      Property.afterOKList_congr (r :: ps) h]

end

/-- What `afterOK` checks before a `;` does not depend on what follows the `;`. -/
theorem afterOK_semicolon {e : Expr} (h : e.afterOK [(.punct ";", false)] = true) (b : Bool)
    (x : List (TokenKind × Bool)) : e.afterOK ((.punct ";", b) :: x) = true := by
  rw [Expr.afterOK_congr e (a := (.punct ";", b) :: x) (b := [(.punct ";", false)])
    ⟨rfl, by simp [followObs, Parse.typeArgumentFollowBinary, Parse.typeArgumentFollowStartsExpression],
      by simp [closeObs]⟩]
  exact h

/-- `afterOK_semicolon` on the tokens after an expression. -/
theorem afterOK_semicolon_seen {e : Expr} (h : e.afterOK [(.punct ";", false)] = true) {c : Token}
    (hc : c.kind = .punct ";") (rest : List Token) : e.afterOK ((c :: rest).map Token.seen) = true := by
  rw [List.map_cons, Token.seen, hc]; exact afterOK_semicolon h _ _


/-! ### Fuel from the budget -/

theorem length_symbol_binOp (op : BinOp) : 1 ≤ (symbol op.symbol).length := by
  obtain ⟨k, ks, hk, _⟩ := binOp_head op; simp [hk]

theorem length_symbol_assignOp (op : AssignOp) : 1 ≤ (symbol op.symbol).length := by
  obtain ⟨k, ks, hk, _⟩ := assignOp_head op; simp [hk]

theorem length_symbol_unaryOp (op : UnaryOp) : 1 ≤ (symbol op.symbol).length := by
  obtain ⟨k, hk, _⟩ := unaryOp_symbol op; simp [hk]

mutual

/-- An expression nests no deeper than it has tokens. -/
theorem Expr.height_le : ∀ e : Expr, e.height ≤ e.tokens.length
  | .regexp .. | .ident .. | .number .. | .bigint .. | .string .. | .bool .. | .null _ | .this _ => by simp [Expr.height]
  | .array _ es => by
    have := Expr.heightOf_le es
    rw [Expr.tokens_array]; simp only [Expr.height, List.length_cons, List.length_append, List.length_nil]
    omega
  | .object _ ps => by
    have := Property.heightOf_le ps
    rw [Expr.tokens_object]; simp only [Expr.height, List.length_cons, List.length_append, List.length_nil]
    omega
  | .paren _ i => by
    have := Expr.height_le i
    rw [Expr.tokens_paren]; simp only [Expr.height, List.length_cons, List.length_append, List.length_nil]
    omega
  | .member _ o n => by
    have := Expr.height_le o
    rw [Expr.tokens_member]; simp only [Expr.height, List.length_cons, List.length_append, length_propertyName]
    omega
  | .optMember _ o n => by
    have := Expr.height_le o
    rw [Expr.tokens_optMember]; simp only [Expr.height, List.length_cons, List.length_append, length_propertyName]
    omega
  | .index _ o i => by
    have := Expr.height_le o; have := Expr.height_le i
    rw [Expr.tokens_index]; simp only [Expr.height, List.length_cons, List.length_append, List.length_nil]
    omega
  | .optIndex _ o i => by
    have ho := Expr.height_le o
    have hi := Expr.height_le i
    rw [Expr.tokens_optIndex]
    simp only [Expr.height, List.length_append, List.length_cons, List.length_nil]
    omega
  | .call _ c as => by
    have := Expr.height_le c; have := Expr.heightOf_le as
    rw [Expr.tokens_call]; simp only [Expr.height, List.length_cons, List.length_append, List.length_nil]
    omega
  | .new _ c ts as => by
    have := Expr.heightOf_le as
    rw [Expr.tokens_new]; simp only [Expr.height, List.length_cons, List.length_append, List.length_nil]
    omega
  | .asConst _ l => by
    have := Expr.height_le l
    rw [Expr.tokens_asConst]; simp only [Expr.height, List.length_cons, List.length_append, List.length_nil]
    omega
  | .satisfies _ l t => by
    have := Expr.height_le l
    rw [Expr.tokens_satisfies]; simp only [Expr.height, List.length_cons, List.length_append]
    omega
  | .spread _ v => by
    have := Expr.height_le v
    simp only [Expr.height, Expr.tokens, Expr.words, punctWord, List.flatten_cons, List.length_append,
      List.length_cons]
    simp only [Expr.tokens] at this; omega
  | .unary _ op a => by
    have := Expr.height_le a; have := length_symbol_unaryOp op
    rw [Expr.tokens_unary]; simp only [Expr.height, List.length_append]
    omega
  | .prefix _ op a => by
    have := Expr.height_le a
    rw [Expr.tokens_prefix]; simp only [Expr.height, List.length_cons]
    omega
  | .postfix _ op a => by
    have := Expr.height_le a
    rw [Expr.tokens_postfix]; simp only [Expr.height, List.length_append, List.length_cons, List.length_nil]
    omega
  | .binary _ op l r => by
    have := Expr.height_le l; have := Expr.height_le r; have := length_symbol_binOp op
    rw [Expr.tokens_binary]; simp only [Expr.height, List.length_append]
    omega
  | .cond _ t a b => by
    have := Expr.height_le t; have := Expr.height_le a; have := Expr.height_le b
    rw [Expr.tokens_cond]; simp only [Expr.height, List.length_append, List.length_cons]
    omega
  | .assign _ op t v => by
    have := Expr.height_le t; have := Expr.height_le v; have := length_symbol_assignOp op
    rw [Expr.tokens_assign]; simp only [Expr.height, List.length_append]
    omega
  | .arrow _ parens ps b => by
    have := Expr.height_le b
    rw [Expr.tokens_arrow]; simp only [Expr.height, List.length_cons, List.length_append]
    omega
  | .arrowBlock .. => by simp [Expr.height]

theorem Expr.heightOf_le : ∀ es : List Expr, Expr.heightOf es ≤ (joined "," (es.map Expr.tokens)).length
  | [] => by simp [Expr.heightOf, joined]
  | [e] => by have := Expr.height_le e; simp [Expr.heightOf, joined]; omega
  | e :: f :: es => by
    have := Expr.height_le e; have := Expr.heightOf_le (f :: es)
    show max e.height (Expr.heightOf (f :: es)) ≤
      (e.tokens ++ .punct "," :: joined "," ((f :: es).map Expr.tokens)).length
    simp only [List.length_append, List.length_cons]; omega

theorem Property.height_le : ∀ q : Property, q.height ≤ q.tokens.length
  | .shorthand .. => by simp [Property.height]
  | .keyValue _ k v => by
    have := Expr.height_le v
    rw [Property.tokens_keyValue]; simp only [Property.height, List.length_append, List.length_cons]
    omega
  | .spread _ v => by
    have := Expr.height_le v
    simp only [Property.height, Property.tokens, Property.words, punctWord, List.flatten_cons,
      List.length_append, List.length_cons]
    simp only [Expr.tokens] at this; omega

theorem Property.heightOf_le : ∀ ps : List Property,
    Property.heightOf ps ≤ (joined "," (ps.map Property.tokens)).length
  | [] => by simp [Property.heightOf, joined]
  | [q] => by have := Property.height_le q; simp [Property.heightOf, joined]; omega
  | q :: r :: ps => by
    have := Property.height_le q; have := Property.heightOf_le (r :: ps)
    show max q.height (Property.heightOf (r :: ps)) ≤
      (q.tokens ++ .punct "," :: joined "," ((r :: ps).map Property.tokens)).length
    simp only [List.length_append, List.length_cons]; omega

end


/-- `need` fits in the fuel that `budget` gives for the tokens of `e` and what follows them. -/
theorem need_le_budget {e : Expr} {level : Level} {s : ParseState} {ts rest : List Token}
    (hs : s.rest = ts ++ rest) (hl : s.left = s.rest.length) (ht : Touching ts e.words) :
    need level e + 1 ≤ 10 * (s.left + 1) := by
  have h1 := Expr.height_le e
  have h2 : ts.length = e.tokens.length := by
    have := congrArg List.length ht.kinds; simpa [Expr.tokens] using this
  have h3 : ts.length ≤ s.left := by rw [hl, hs, List.length_append]; omega
  have h4 : level.cost ≤ 8 := by cases level <;> simp
  simp only [need]; omega

/-- `parseAssign`, with the fuel that `budget` gives, reads every assignment
expression. -/
theorem parseAssign_budget {T : Edition} (e : Expr) (he : e.wfAt T .assign = true)
    {depth : Nat} (hB : ArrowBlocksRead blk T depth) (hd : e.blockDepth ≤ depth) :
    ∀ (s : ParseState) (ts rest : List Token), s.target = T → s.blockArrowProbes = [] → s.rest = ts ++ rest →
      s.left = s.rest.length → Touching ts e.words → GtOK ts →
      rest ≠ [] → EndsAssign rest → e.afterOK (rest.map Token.seen) = true →
      ∃ e' s', Parse.parseAssign blk (10 * (s.left + 1)) s = .ok e' s' ∧ e'.erase = e.erase ∧ Leaves s s' rest :=
  fun s ts rest hT hP hs hl ht hn hr hE ha =>
    (exprs_read T hB (10 * (s.left + 1))).mono_depth hd .assign e he
      (by have := need_le_budget (level := .assign) hs hl ht; omega) (Nat.le_refl _)
      s ts rest hT hP hs hl ht hn hr hE ha

/-- `parseExpression`, with the fuel that `budget` gives, reads every
assignment expression that no `,` follows. -/
theorem parseExpression_budget {T : Edition} (e : Expr) (he : e.wfAt T .assign = true)
    {depth : Nat} (hB : ArrowBlocksRead blk T depth) (hd : e.blockDepth ≤ depth) :
    ∀ (s : ParseState) (ts rest : List Token), s.target = T → s.blockArrowProbes = [] → s.rest = ts ++ rest →
      s.left = s.rest.length → Touching ts e.words → GtOK ts →
      rest ≠ [] → EndsExpr rest → e.afterOK (rest.map Token.seen) = true →
      ∃ e' s', Parse.parseExpression blk (10 * (s.left + 1)) s = .ok e' s' ∧ e'.erase = e.erase ∧
        Leaves s s' rest := by
  intro s ts rest hT hP hs hl ht hn hr hE ha
  have hb := need_le_budget (level := .assign) hs hl ht
  obtain ⟨g, hg⟩ : ∃ g, 10 * (s.left + 1) = g + 1 := ⟨10 * s.left + 9, by omega⟩
  rw [hg]
  exact expression_reads g e
    (exprs_read T (hB.mono_depth hd) g .assign e he (by omega) (Nat.le_refl _))
    s ts rest hT hP hs hl ht hn hr hE ha

theorem Expr.isObjectPattern_erase (e : Expr) :
    e.erase.isObjectPattern = e.isObjectPattern := by
  cases e <;> simp only [Expr.erase, Expr.isObjectPattern]
  rename_i sp props
  rw [Property.eraseAll_eq]
  simp only [List.isEmpty_map, List.all_map]
  congr 1
  apply List.all_congr rfl
  intro p
  cases p with
  | shorthand => rfl
  | spread => rfl
  | keyValue sp key value =>
    cases key <;> cases value <;> rfl

theorem Expr.objectPattern_after {e : Expr} (hp : e.isObjectPattern = true) (after : List (TokenKind × Bool)) :
    e.afterOK after = true := by
  cases e <;> simp only [Expr.isObjectPattern] at hp
  all_goals try contradiction
  rename_i sp props
  simp only [Bool.and_eq_true] at hp
  simp only [Expr.afterOK]
  have hall := hp.2
  clear hp
  generalize closeEq : (TokenKind.punct "}", false) :: after = close
  clear closeEq after
  induction props with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hall
    have htail := ih hall.2
    cases p with
    | shorthand =>
      cases ps <;> simp_all [Property.afterOKList, Property.afterOK]
    | spread => simp at hall
    | keyValue sp key value =>
      cases key <;> cases value <;> try simp at hall
      cases ps <;> simp_all [Property.afterOKList, Property.afterOK, Expr.afterOK]

theorem parseObjectPattern_budget {T : Edition} (e : Expr) (hp : e.isObjectPattern = true)
    (he : e.wfAt T .primary = true) {depth : Nat} (hB : ArrowBlocksRead blk T depth) (hd : e.blockDepth ≤ depth) :
    ∀ (s : ParseState) (ts rest : List Token), s.target = T → s.blockArrowProbes = [] → s.rest = ts ++ rest →
      s.left = s.rest.length → Touching ts e.words → GtOK ts →
      rest ≠ [] →
      ∃ e' s', Parse.parsePrimary blk (10 * (s.left + 1)) s = .ok e' s' ∧
        e'.erase = e.erase ∧ Leaves s s' rest := by
  intro s ts rest hT hP hs hl ht hn hr
  apply exprs_read T hB (10 * (s.left + 1)) .primary e he
    (by have := need_le_budget (level := .primary) hs hl ht; omega) hd
    s ts rest hT hP hs hl ht hn hr
  · trivial
  · exact e.objectPattern_after hp _

end tolean.TypeScript.Syntax
