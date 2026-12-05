import tolean.Core.EStateM
import tolean.TypeScript.Syntax.Layout

/-!
The parser's round trip, on tokens: the parser reads the tokens that
`Syntax/Source.lean` prints for a tree as the same tree, apart from spans.

The theorems here are about the tokens that the lexer gives for the printed
source. `Syntax/RoundTripLex.lean` relates the printed characters to these
tokens, and `Syntax/RoundTripText.lean` puts the steps together as the round
trip on source text.

`types_reads` covers well-formed types. A type is well formed when it has
the shape that `parseType` reads: a union has two members or more, or one
after a `|`, and each member is a primary type with `[]` after it any number
of times. `types_give` in `Syntax/ParseWF.lean` proves that every type the
parser gives is well formed.
`Reads p t follows`
states that `p` reads the tokens of `t`, followed by any tokens that
`follows` allows, as `t` apart from spans, and leaves those tokens. Each
loop of the parser is a named step, such as `Parse.unionStep`, so that a
lemma such as `iterate_sepBefore` can state what the loop reads.

`Syntax/RoundTripExpr.lean` covers expressions, `Syntax/RoundTripStmt.lean`
statements, and `Syntax/RoundTripDecl.lean` declarations and modules.
-/
namespace tolean.TypeScript.Syntax

open tolean

/-! ### The parser's monad -/

namespace Parse

variable {α β : Type}

-- `ParseM` is an `EStateM`, so the shared lemmas apply.
export EStateM (bind_ok bind_eq ite_state pure_ok get_ok modify_eq)

@[simp] theorem failAt_ne_ok (t : Token) (m : String) (s s' : ParseState) (a : α) :
    (failAt (A := α) t m) s ≠ .ok a s' := by
  simp [failAt, throw, throwThe, MonadExceptOf.throw, EStateM.throw]

@[simp] theorem unexpected_ne_ok (t : Token) (m : String) (s s' : ParseState) (a : α) :
    (unexpected (A := α) t m) s ≠ .ok a s' := by
  simp [unexpected, failAt, throw, throwThe, MonadExceptOf.throw, EStateM.throw]

/-- A successful less-than guard records the block arrows it reaches.
It leaves the other state fields unchanged. -/
theorem refuseTypeArgumentLookalike_ok_iff {s s' : ParseState} {lt : Token} :
    refuseTypeArgumentLookalike lt s = .ok () s' ↔
      possibleTypeArgumentClose 0 (s.rest.drop 1) = false ∧
      s' = { s with blockArrowProbes :=
        blockArrowProbePositions 0 (s.rest.drop 1) ++ s.blockArrowProbes } := by
  by_cases hc : possibleTypeArgumentClose 0 s.rest.tail = true
  · simp [refuseTypeArgumentLookalike, hc, failAt, get, getThe,
      MonadStateOf.get, EStateM.get, bind, EStateM.bind, throw, throwThe,
      MonadExceptOf.throw, EStateM.throw]
  · have hf : possibleTypeArgumentClose 0 s.rest.tail = false := by simpa using hc
    simp [refuseTypeArgumentLookalike, hf, get, getThe, MonadStateOf.get,
      EStateM.get, modify, modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet,
      bind, EStateM.bind, pure, EStateM.pure]
    exact eq_comm

/-- The deferred check succeeds exactly when the current token count is
not pending. A successful check leaves the state unchanged. -/
theorem refuseProbedBlockArrow_ok_iff {s s' : ParseState} {ar : Token} :
    refuseProbedBlockArrow ar s = .ok () s' ↔
      s' = s ∧ s.blockArrowProbes.contains s.left = false := by
  by_cases hm : s.left ∈ s.blockArrowProbes
  · simp [refuseProbedBlockArrow, hm, failAt, get, getThe,
      MonadStateOf.get, EStateM.get, bind, EStateM.bind, throw, throwThe,
      MonadExceptOf.throw, EStateM.throw]
  · simp [refuseProbedBlockArrow, hm, get, getThe, MonadStateOf.get,
      EStateM.get, bind, EStateM.bind, pure, EStateM.pure]
    exact eq_comm

/-- The state holds its tokens, and the count of them. -/
def Good (s : ParseState) : Prop := s.rest ≠ [] ∧ s.left = s.rest.length

theorem peek_eq {s : ParseState} {t : Token} {r : List Token} (h : s.rest = t :: r) :
    peek s = .ok t s := by
  simp [peek, peekAt, h, get, getThe, MonadStateOf.get, EStateM.get, bind, EStateM.bind, pure,
    EStateM.pure]

theorem peekAt_eq {s : ParseState} {k : Nat} {t : Token} (h : s.rest[k]? = some t) :
    peekAt k s = .ok t s := by
  simp [peekAt, h, get, getThe, MonadStateOf.get, EStateM.get, bind, EStateM.bind, pure,
    EStateM.pure]

theorem peekAt_rest (s : ParseState) (k : Nat) : peekAt k s = .ok (s.rest[k]?.getD s.eof) s := by
  simp [peekAt, get, getThe, MonadStateOf.get, EStateM.get, bind, EStateM.bind, pure, EStateM.pure]

/-- `advance` reads a token that another token follows. -/
theorem advance_eq {s : ParseState} {t u : Token} {r : List Token} (h : s.rest = t :: u :: r) :
    advance s = .ok t { s with rest := u :: r, left := s.left - 1, lastStop := t.span.stop } := by
  simp [advance, h, get, getThe, MonadStateOf.get, EStateM.get, set, MonadStateOf.set, EStateM.set,
    bind, EStateM.bind, pure, EStateM.pure]

/-- `spanFrom` returns the range from its start to the last token read. -/
theorem spanFrom_eq (start : Pos) (s : ParseState) :
    spanFrom start s = .ok ⟨start, s.lastStop⟩ s := by
  simp [spanFrom, get, getThe, MonadStateOf.get, EStateM.get, bind, EStateM.bind, pure, EStateM.pure]

theorem pure_bind {α β : Type} (a : α) (f : α → ParseM β) (s : ParseState) :
    ((pure a : ParseM α) >>= f) s = f a s := rfl

theorem pure_eq {α : Type} (a : α) (s : ParseState) : (pure a : ParseM α) s = .ok a s := rfl

theorem ite_guard {β : Type} {c : Bool} {A : ParseM PUnit} {k : PUnit → ParseM β}
    {s : ParseState} (hA : c = true → A s = .ok () s) :
    (if c = true then A >>= k else pure PUnit.unit >>= k) s = k () s := by
  split
  · rename_i h
    exact Parse.bind_eq (hA h)
  · rfl

theorem discard_eq {α : Type} {x : ParseM α} {s s' : ParseState} {a : α} (h : x s = .ok a s') :
    (discard x) s = .ok () s' := by
  simp [discard, Functor.mapConst, Function.comp_apply, EStateM.map, h]

theorem iterate_succ {σ : Type} (fuel : Nat) (st : σ) (step : σ → ParseM (σ × Bool)) :
    iterate (fuel + 1) st step = (do
      let (st', again) ← step st
      if again then iterate fuel st' step else return st') := by
  rw [iterate]

end Parse

/-! ### Types -/

/-- A name that `parsePrimaryType` reads as the name of a type. -/
def typeName (n : String) : Bool :=
  !Parse.keywordTypes.contains n && !Parse.typeOperatorWords.contains n &&
    !Parse.refusedNames.contains n

/-- `readonly [A, B]`. `parseArrayType` reads it, and an array may not hold
it: `tsc` reads `readonly [A, B][]` as a readonly array of tuples. -/
def TypeExpr.isReadonlyTuple : TypeExpr → Bool
  | .tuple _ true _ => true
  | _ => false

mutual

/-- `t` is a type that `parsePrimaryType` reads: no `|` and no `[]` outside
parentheses. -/
def TypeExpr.primaryWF : TypeExpr → Bool
  | .keyword _ name => name == "void" || Parse.keywordTypes.contains name
  | .null _ => true
  | .literal _ _ => true
  | .ref _ name args => typeName name && TypeExpr.allWF args
  | .paren _ inner => inner.wf
  | .tuple _ readonly elems => !readonly && !elems.isEmpty && TypeExpr.allWF elems
  | .object _ fields => TypeExpr.objectFieldsWF fields
  | .array .. | .indexed .. | .union .. | .predicate .. | .function .. => false

def TypeExpr.objectFieldsWF : List TypeField → Bool
  | [] => true
  | .field _ _ _ _ type :: fields => type.wf && TypeExpr.objectFieldsWF fields

/-- `t` is a type that `parseArrayType` reads: a primary type, with `[]`
after it any number of times. -/
def TypeExpr.arrayWF : TypeExpr → Bool
  | .array _ elem => elem.arrayWF && !elem.isReadonlyTuple
  | .indexed _ receiver _ => receiver.arrayWF && !receiver.isReadonlyTuple
  | .keyword _ name => name == "void" || Parse.keywordTypes.contains name
  | .null _ => true
  | .literal _ _ => true
  | .ref _ name args => typeName name && TypeExpr.allWF args
  | .paren _ inner => inner.wf
  | .tuple _ _ elems => !elems.isEmpty && TypeExpr.allWF elems
  | .object _ fields => TypeExpr.objectFieldsWF fields
  | .union .. | .predicate .. | .function .. => false

/-- `t` is a type that `parseType` reads. A union has two members or more, or
one after a `|`, and each member is a type that `parseArrayType` reads. -/
def TypeExpr.wf : TypeExpr → Bool
  | .predicate .. => false
  | .union _ [member] => member.arrayWF
  | .union _ members => 2 ≤ members.length && TypeExpr.allArrayWF members
  | .array _ elem => elem.arrayWF && !elem.isReadonlyTuple
  | .indexed _ receiver _ => receiver.arrayWF && !receiver.isReadonlyTuple
  | .keyword _ name => name == "void" || Parse.keywordTypes.contains name
  | .null _ => true
  | .literal _ _ => true
  | .ref _ name args => typeName name && TypeExpr.allWF args
  | .paren _ inner => inner.wf
  | .tuple _ _ elems => !elems.isEmpty && TypeExpr.allWF elems
  | .object _ fields => TypeExpr.objectFieldsWF fields
  | .function _ params result => TypeExpr.paramsWF params && result.wf && result.startsPlain

/-- Each parameter of a function type has a name that `readName` reads, and
a type that `parseType` reads. -/
def TypeExpr.paramsWF : List TypeParam → Bool
  | [] => true
  | .param name type :: params =>
    !Parse.refusedNames.contains name && type.wf && TypeExpr.paramsWF params

def TypeExpr.allWF : List TypeExpr → Bool
  | [] => true
  | t :: ts => t.wf && TypeExpr.allWF ts

def TypeExpr.allArrayWF : List TypeExpr → Bool
  | [] => true
  | t :: ts => t.arrayWF && TypeExpr.allArrayWF ts

end

theorem TypeExpr.objectFieldsWF_iff (fields : List TypeField) :
    TypeExpr.objectFieldsWF fields = true ↔
      ∀ field ∈ fields, ∀ sp readonly name optional type,
        field = .field sp readonly name optional type → type.wf = true := by
  induction fields with
  | nil => simp [TypeExpr.objectFieldsWF]
  | cons field fields ih =>
    cases field with
    | field sp readonly name optional type =>
      simp only [TypeExpr.objectFieldsWF, Bool.and_eq_true, List.mem_cons]
      constructor
      · intro h f hf sp' ro' name' opt' ty heq
        rcases hf with rfl | hf
        · cases heq; exact h.1
        · exact (ih.mp h.2) f hf sp' ro' name' opt' ty heq
      · intro h
        refine ⟨h _ (by simp) sp readonly name optional type rfl, ?_⟩
        apply ih.mpr
        intro f hf sp' ro' name' opt' ty heq
        exact h f (by simp [hf]) sp' ro' name' opt' ty heq

mutual

/-- How deep `parseType` calls nest to read `t`: one step for each `<…>`,
each `(…)` and each `[…]`, and one more for `readonly`. -/
def TypeExpr.height : TypeExpr → Nat
  | .predicate _ _ target => target.height + 1
  | .ref _ _ args => TypeExpr.heightOf args + 1
  | .paren _ inner => inner.height + 1
  | .tuple _ readonly elems => TypeExpr.heightOf elems + (if readonly then 2 else 1)
  | .object _ fields => TypeExpr.heightFields fields + 1
  | .function _ params result => max (TypeExpr.heightParams params) result.height + 1
  | .array _ elem => elem.height
  | .indexed _ receiver _ => receiver.height
  | .union _ members => TypeExpr.heightOf members
  | .keyword .. | .null _ | .literal .. => 0

def TypeExpr.heightOf : List TypeExpr → Nat
  | [] => 0
  | t :: ts => max t.height (TypeExpr.heightOf ts)

def TypeExpr.heightFields : List TypeField → Nat
  | [] => 0
  | .field _ _ _ _ type :: fields => max type.height (TypeExpr.heightFields fields)

def TypeExpr.heightParams : List TypeParam → Nat
  | [] => 0
  | .param _ type :: params => max type.height (TypeExpr.heightParams params)

end

/-- Only a return annotation may hold a predicate. Its target is an ordinary type. -/
def TypeExpr.returnWF : TypeExpr → Bool
  | .predicate _ parameter target => typeName parameter && target.wf
  | t => t.wf

/-- The kinds of the tokens of `t`. -/
def TypeExpr.tokens (t : TypeExpr) : List TokenKind := t.words.flatten

def TypeField.tokens (field : TypeField) : List TokenKind := field.words.flatten

abbrev past (s : ParseState) (x : Token) (r : List Token) : ParseState :=
  { s with rest := r, left := s.left - 1, lastStop := x.span.stop }

theorem propertyName_length (name : String) : (propertyName name).length = 1 := by
  unfold propertyName
  split <;> simp [keywordWord, identWord]

theorem propertyName_kind {name : String} {k : TokenKind} (h : [k] = propertyName name) :
    k = .ident name ∨ k = .keyword name := by
  unfold propertyName at h
  split at h
  · simp [keywordWord] at h
    exact Or.inr h
  · simp [identWord] at h
    exact Or.inl h

theorem readPropertyName_ok {s : ParseState} {x u : Token} {r : List Token} {name : String}
    (hs : s.rest = x :: u :: r) (hx : [x.kind] = propertyName name) :
    Parse.readPropertyName s = .ok name (past s x (u :: r)) := by
  unfold propertyName at hx
  split at hx <;> simp [keywordWord, identWord] at hx <;>
    simp [Parse.readPropertyName, Parse.advance_eq hs, hx, bind, EStateM.bind, pure, EStateM.pure]

theorem split_map_prefix_one {ts : List Token} {ks restKinds : List TokenKind}
    (h : ts.map (·.kind) = ks ++ restKinds) (hlen : ks.length = 1) :
    ∃ t rest, ts = t :: rest ∧ [t.kind] = ks ∧ rest.map (·.kind) = restKinds := by
  obtain ⟨left, right, hts, hleft, hright⟩ := List.map_eq_append_iff.mp h
  have hleftLen : left.length = 1 := by
    rw [← List.length_map, hleft]
    exact hlen
  cases left with
  | nil => simp at hleftLen
  | cons t left =>
    cases left with
    | nil =>
      simp only [List.map_cons, List.map_nil] at hleft
      refine ⟨t, right, ?_, hleft, hright⟩
      simpa using hts
    | cons x xs => simp at hleftLen

theorem split_map_single {ts : List Token} {k : TokenKind} {ks : List TokenKind}
    (h : ts.map (·.kind) = [k] ++ ks) :
    ∃ t rest, ts = t :: rest ∧ t.kind = k ∧ rest.map (·.kind) = ks := by
  obtain ⟨t, rest, hts, hk, hrest⟩ := split_map_prefix_one h (by simp)
  have hkind : t.kind = k := by simpa using hk
  exact ⟨t, rest, hts, hkind, hrest⟩

theorem split_map_singleton {ts : List Token} {k : TokenKind}
    (h : ts.map (·.kind) = [k]) :
    ∃ t, ts = [t] ∧ t.kind = k := by
  cases ts with
  | nil => simp at h
  | cons t rest =>
    cases rest with
    | nil =>
      simp only [List.map_cons, List.map_nil, List.cons.injEq] at h
      exact ⟨t, rfl, h.1⟩
    | cons _ _ => simp at h

def pastTokens (s : ParseState) : List Token → List Token → ParseState
  | [], _ => s
  | x :: xs, rest => pastTokens (past s x (xs ++ rest)) xs rest

theorem pastTokens_rest (s : ParseState) (ts rest : List Token)
    (hs : s.rest = ts ++ rest) :
    (pastTokens s ts rest).rest = rest := by
  induction ts generalizing s with
  | nil =>
    change s.rest = [] ++ rest at hs
    simpa using hs
  | cons x xs ih =>
    have hs' : (past s x (xs ++ rest)).rest = xs ++ rest := by
      simp
    simpa [pastTokens] using ih (past s x (xs ++ rest)) hs'

theorem pastTokens_left (s : ParseState) (ts rest : List Token)
    (hs : s.rest = ts ++ rest) (hl : s.left = s.rest.length) :
    (pastTokens s ts rest).left = rest.length := by
  induction ts generalizing s with
  | nil => simpa [pastTokens, hs] using hl
  | cons x xs ih =>
    have hl' : (past s x (xs ++ rest)).left = (xs ++ rest).length := by
      have hleft : s.left = (xs ++ rest).length + 1 := by
        simpa [hs, List.length_append, Nat.add_assoc] using hl
      simp [hleft]
    simpa [pastTokens] using ih (past s x (xs ++ rest)) rfl hl'

theorem TypeField.tokens_field (sp : Span) (readonly : Bool) (name : String)
    (optional : Bool) (type : TypeExpr) :
    (TypeField.field sp readonly name optional type).tokens =
      (if readonly then [.ident "readonly"] else []) ++ propertyName name ++
        (if optional then [.punct "?"] else []) ++ [.punct ":"] ++ type.tokens ++ [.punct ";"] := by
  cases readonly <;> cases optional <;>
    simp [TypeField.tokens, TypeField.words, TypeExpr.tokens, identWord, punctWord]

theorem split_map_trailing_semi {ts : List Token} {ks : List TokenKind}
    (h : ts.map (·.kind) = ks ++ [.punct ";"]) :
    ∃ typeTokens semi, ts = typeTokens ++ [semi] ∧
      typeTokens.map (·.kind) = ks ∧ semi.kind = .punct ";" := by
  obtain ⟨typeTokens, semiTokens, hsplit, htype, hsemi⟩ := List.map_eq_append_iff.mp h
  obtain ⟨semi, hsemiSplit, hsemiKind⟩ := split_map_singleton hsemi
  refine ⟨typeTokens, semi, ?_, htype, hsemiKind⟩
  rw [hsplit, hsemiSplit]

theorem TypeField.tokens_parts (readonly : Bool) (name : String) (optional : Bool)
    (type : TypeExpr) (ts : List Token)
    (h : ts.map (·.kind) = (TypeField.field noSpan readonly name optional type).tokens) :
    ∃ (ro : Option Token) (nm : Token) (q : Option Token) (colon : Token)
      (typeTokens : List Token) (semi : Token),
      ts = ro.toList ++ [nm] ++ q.toList ++ [colon] ++ typeTokens ++ [semi] ∧
      ro.map (·.kind) = (if readonly then some (.ident "readonly") else none) ∧
      [nm.kind] = propertyName name ∧
      q.map (·.kind) = (if optional then some (.punct "?") else none) ∧
      colon.kind = .punct ":" ∧ typeTokens.map (·.kind) = type.tokens ∧ semi.kind = .punct ";" := by
  rw [TypeField.tokens_field] at h
  cases readonly <;> cases optional <;> simp at h
  · have hnamePrefix : ts.map (·.kind) =
        propertyName name ++ ([.punct ":"] ++ type.tokens ++ [.punct ";"]) := by
      simpa [List.append_assoc] using h
    obtain ⟨nm, afterName, hts, hnm, hafterName⟩ :=
      split_map_prefix_one (ks := propertyName name)
        (restKinds := [.punct ":"] ++ type.tokens ++ [.punct ";"])
        hnamePrefix (propertyName_length name)
    obtain ⟨colon, afterColon, hcolonSplit, hcolon, hafterColon⟩ :=
      split_map_single (ks := type.tokens ++ [.punct ";"]) (by simpa using hafterName)
    obtain ⟨typeTokens, semi, htail, htype, hsemi⟩ := split_map_trailing_semi hafterColon
    refine ⟨none, nm, none, colon, typeTokens, semi, ?_, rfl, hnm, rfl, hcolon, htype, hsemi⟩
    rw [hts, hcolonSplit, htail]
    simp
  · have hnamePrefix : ts.map (·.kind) =
        propertyName name ++ ([.punct "?"] ++ [.punct ":"] ++ type.tokens ++ [.punct ";"]) := by
      simpa [List.append_assoc] using h
    obtain ⟨nm, afterName, hts, hnm, hafterName⟩ :=
      split_map_prefix_one (ks := propertyName name)
        (restKinds := [.punct "?"] ++ [.punct ":"] ++ type.tokens ++ [.punct ";"])
        hnamePrefix (propertyName_length name)
    obtain ⟨q, afterQ, hqSplit, hq, hafterQ⟩ :=
      split_map_single (ks := [.punct ":"] ++ type.tokens ++ [.punct ";"]) (by simpa using hafterName)
    obtain ⟨colon, afterColon, hcolonSplit, hcolon, hafterColon⟩ :=
      split_map_single (ks := type.tokens ++ [.punct ";"]) (by simpa using hafterQ)
    obtain ⟨typeTokens, semi, htail, htype, hsemi⟩ := split_map_trailing_semi hafterColon
    refine ⟨none, nm, some q, colon, typeTokens, semi, ?_, rfl, hnm, ?_, hcolon, htype, hsemi⟩
    · rw [hts, hqSplit, hcolonSplit, htail]
      simp
    · simpa using hq
  · have hreadonlyPrefix : ts.map (·.kind) =
        [.ident "readonly"] ++
          (propertyName name ++ ([.punct ":"] ++ type.tokens ++ [.punct ";"])) := by
      simpa [List.append_assoc] using h
    obtain ⟨ro, afterReadonly, hroSplit, hro, hafterReadonly⟩ :=
      split_map_single (ks := propertyName name ++ ([.punct ":"] ++ type.tokens ++ [.punct ";"]))
        (by simpa [List.append_assoc] using hreadonlyPrefix)
    obtain ⟨nm, afterName, hts, hnm, hafterName⟩ :=
      split_map_prefix_one (ks := propertyName name)
        (restKinds := [.punct ":"] ++ type.tokens ++ [.punct ";"])
        (by simpa using hafterReadonly) (propertyName_length name)
    obtain ⟨colon, afterColon, hcolonSplit, hcolon, hafterColon⟩ :=
      split_map_single (ks := type.tokens ++ [.punct ";"]) (by simpa using hafterName)
    obtain ⟨typeTokens, semi, htail, htype, hsemi⟩ := split_map_trailing_semi hafterColon
    refine ⟨some ro, nm, none, colon, typeTokens, semi, ?_, ?_, hnm, rfl, hcolon, htype, hsemi⟩
    · rw [hroSplit, hts, hcolonSplit, htail]
      simp
    · simpa using hro
  · have hreadonlyPrefix : ts.map (·.kind) =
        [.ident "readonly"] ++
          (propertyName name ++ ([.punct "?"] ++ [.punct ":"] ++ type.tokens ++ [.punct ";"])) := by
      simpa [List.append_assoc] using h
    obtain ⟨ro, afterReadonly, hroSplit, hro, hafterReadonly⟩ :=
      split_map_single (ks := propertyName name ++
        ([.punct "?"] ++ [.punct ":"] ++ type.tokens ++ [.punct ";"]))
        (by simpa [List.append_assoc] using hreadonlyPrefix)
    obtain ⟨nm, afterName, hts, hnm, hafterName⟩ :=
      split_map_prefix_one (ks := propertyName name)
        (restKinds := [.punct "?"] ++ [.punct ":"] ++ type.tokens ++ [.punct ";"])
        (by simpa using hafterReadonly) (propertyName_length name)
    obtain ⟨q, afterQ, hqSplit, hq, hafterQ⟩ :=
      split_map_single (ks := [.punct ":"] ++ type.tokens ++ [.punct ";"]) (by simpa using hafterName)
    obtain ⟨colon, afterColon, hcolonSplit, hcolon, hafterColon⟩ :=
      split_map_single (ks := type.tokens ++ [.punct ";"]) (by simpa using hafterQ)
    obtain ⟨typeTokens, semi, htail, htype, hsemi⟩ := split_map_trailing_semi hafterColon
    refine ⟨some ro, nm, some q, colon, typeTokens, semi, ?_, ?_, hnm, ?_, hcolon, htype, hsemi⟩
    · rw [hroSplit, hts, hqSplit, hcolonSplit, htail]
      simp
    · simpa using hro
    · simpa using hq

theorem TypeField.first (field : TypeField) :
    ∃ k, field.tokens.head? = some k ∧ k ≠ .punct "}" ∧ k ≠ .eof := by
  cases field with
  | field sp readonly name optional type =>
    rw [TypeField.tokens_field]
    cases readonly
    · obtain ⟨k, hk⟩ : ∃ k, propertyName name = [k] := by
        exact List.length_eq_one_iff.mp (propertyName_length name)
      have hkind := propertyName_kind hk.symm
      refine ⟨k, ?_, ?_, ?_⟩
      · simp [hk]
      · rcases hkind with h | h <;> simp [h]
      · rcases hkind with h | h <;> simp [h]
    · simp

theorem TypeField.tokens_pos (field : TypeField) : 0 < field.tokens.length := by
  cases field with
  | field sp readonly name optional type =>
    rw [TypeField.tokens_field]
    cases readonly <;> cases optional <;>
      simp only [List.length_append, List.length_cons, List.length_nil, propertyName_length] <;> omega

/-- The first token of `rest` cannot continue a primary type: no `<` of type
arguments and no `.` of a qualified name. -/
def FollowsPrimary (rest : List Token) : Prop :=
  ∀ t ∈ rest.head?, t.kind ≠ .punct "<" ∧ t.kind ≠ .punct "."

/-- Nor a `[` of an array type. -/
def FollowsArray (rest : List Token) : Prop :=
  FollowsPrimary rest ∧ ∀ t ∈ rest.head?, t.kind ≠ .punct "["

/-- Nor a `|` of a union, or an `&`. -/
def FollowsType (rest : List Token) : Prop :=
  FollowsArray rest ∧ ∀ t ∈ rest.head?, t.kind ≠ .punct "|" ∧ t.kind ≠ .punct "&"

/-- Reading a node preserves these fields and never drops a pending marker.
A source less-than guard may add markers. -/
structure Kept (s s' : ParseState) : Prop where
  eof_eq : s'.eof = s.eof
  inFunction_eq : s'.inFunction = s.inFunction
  loopDepth_eq : s'.loopDepth = s.loopDepth
  target_eq : s'.target = s.target
  probes_mono : s.blockArrowProbes ⊆ s'.blockArrowProbes

theorem Kept.refl (s : ParseState) : Kept s s := ⟨rfl, rfl, rfl, rfl, fun _ h => h⟩

theorem Kept.trans {s₁ s₂ s₃ : ParseState} (h₁ : Kept s₁ s₂) (h₂ : Kept s₂ s₃) : Kept s₁ s₃ :=
  ⟨h₂.eof_eq.trans h₁.eof_eq, h₂.inFunction_eq.trans h₁.inFunction_eq,
    h₂.loopDepth_eq.trans h₁.loopDepth_eq, h₂.target_eq.trans h₁.target_eq,
    fun _ h => h₂.probes_mono (h₁.probes_mono h)⟩

theorem Kept.past (s : ParseState) (x : Token) (r : List Token) : Kept s (past s x r) :=
  ⟨rfl, rfl, rfl, rfl, fun _ h => h⟩

/-- What reading printed tokens leaves in the state, apart from `lastStop`.
A permitted printed less-than probe adds no pending block-arrow markers. -/
structure Leaves (s s' : ParseState) (rest : List Token) : Prop extends Kept s s' where
  rest_eq : s'.rest = rest
  left_eq : s'.left = rest.length
  probes_eq : s'.blockArrowProbes = s.blockArrowProbes

/-- Reading nothing leaves the state as it was. -/
theorem Leaves.refl {s : ParseState} {rest : List Token} (h : s.rest = rest) (hl : s.left = rest.length) :
    Leaves s s rest :=
  { toKept := Kept.refl s, rest_eq := h, left_eq := hl, probes_eq := rfl }

/-- Reading one token `x`, which `r` follows, leaves `r`. -/
theorem leaves_advance {s : ParseState} {x : Token} {r : List Token} (h : s.rest = x :: r)
    (hl : s.left = s.rest.length) : Leaves s (past s x r) r where
  rest_eq := rfl
  left_eq := by simp [hl, h]
  eof_eq := rfl
  inFunction_eq := rfl
  loopDepth_eq := rfl
  target_eq := rfl
  probes_mono := fun _ h => h
  probes_eq := rfl

theorem noBreak_of {y : Token} {p : String} (hy : y.kind = .punct p) (hp : p ≠ "(") (h : NoBreak y) :
    y.newlineBefore = false :=
  h (by rw [hy]; simpa using hp)

/-- `p` reads the tokens of `t`, followed by any rest that `follows` allows,
as `t` apart from spans, and leaves the rest. -/
def Reads (p : ParseM TypeExpr) (t : TypeExpr) (follows : List Token → Prop) : Prop :=
  ∀ (s : ParseState) (ts rest : List Token), s.rest = ts ++ rest → s.left = s.rest.length →
    ts.map (·.kind) = t.tokens → (∀ x ∈ ts, NoBreak x) → rest ≠ [] → follows rest →
    ∃ t' s', p s = .ok t' s' ∧ t'.erase = t.erase ∧ Leaves s s' rest

/-- A type field reader preserves the field apart from spans and leaves the
following field or closing brace untouched. -/
def ReadsTypeField (p : ParseM TypeField) (field : TypeField) : Prop :=
  ∀ (s : ParseState) (ts rest : List Token), s.rest = ts ++ rest → s.left = s.rest.length →
    ts.map (·.kind) = field.tokens → (∀ x ∈ ts, NoBreak x) → rest ≠ [] →
    ∃ field' s', p s = .ok field' s' ∧ field'.erase = field.erase ∧ Leaves s s' rest

/-- A parser that reads one token of kind `k` as `expected`, whatever follows
that `follows` allows, reads every type whose tokens are `[k]`. -/
theorem reads_one {p : ParseM TypeExpr} {t : TypeExpr} {k : TokenKind} {expected : Token → TypeExpr}
    {follows : List Token → Prop} (htok : t.tokens = [k]) (herase : ∀ x, (expected x).erase = t.erase)
    (hp : ∀ s x u r, s.rest = x :: u :: r → x.kind = k → follows (u :: r) →
      p s = .ok (expected x) (past s x (u :: r))) :
    Reads p t follows := by
  intro s ts rest hs hl hk _ hr hf
  rw [htok] at hk
  obtain ⟨x, rfl⟩ : ∃ x, ts = [x] := by
    match ts, hk with
    | [x], _ => exact ⟨x, rfl⟩
  obtain ⟨u, r, rfl⟩ := List.exists_cons_of_ne_nil hr
  have hs' : s.rest = x :: u :: r := by simpa using hs
  have hx : x.kind = k := by simpa using hk
  exact ⟨_, _, hp s x u r hs' hx hf, herase x, leaves_advance hs' hl⟩

/-- `parsePrimaryType` reads the name of a keyword type, such as `string`, which `u` follows. -/
theorem parsePrimaryType_keyword (f : Nat) (s : ParseState) (x u : Token) (r : List Token) (name : String)
    (hs : s.rest = x :: u :: r) (hx : x.kind = .ident name) (hu : FollowsPrimary (u :: r))
    (hk : name ∈ Parse.keywordTypes) :
    Parse.parsePrimaryType (f + 1) s = .ok (.keyword x.span name) (past s x (u :: r)) := by
  have hdot : u.kind ≠ .punct "." := (hu u rfl).2
  simp [Parse.parsePrimaryType, Parse.advance_eq hs, hx, Parse.peek_eq (s := past s x (u :: r)) rfl,
    Token.isPunct, hdot, hk, bind, EStateM.bind, pure, EStateM.pure]

/-- `parsePrimaryType` reads a type name, which `u` follows. -/
theorem parsePrimaryType_name (f : Nat) (s : ParseState) (x u : Token) (r : List Token) (name : String)
    (hs : s.rest = x :: u :: r) (hx : x.kind = .ident name) (hu : FollowsPrimary (u :: r))
    (hn : typeName name = true) :
    Parse.parsePrimaryType (f + 1) s = .ok (.ref x.span name []) (past s x (u :: r)) := by
  have hdot : u.kind ≠ .punct "." := (hu u rfl).2
  have hlt : u.kind ≠ .punct "<" := (hu u rfl).1
  have hn' : name ∉ Parse.keywordTypes ∧ name ∉ Parse.typeOperatorWords ∧ name ∉ Parse.refusedNames := by
    simpa [typeName, and_assoc] using hn
  simp [Parse.parsePrimaryType, Parse.advance_eq hs, hx, Parse.peek_eq (s := past s x (u :: r)) rfl,
    Token.isPunct, hdot, hlt, hn'.1, hn'.2.1, hn'.2.2, bind, EStateM.bind, pure, EStateM.pure]

/-- The type that `parsePrimaryType` gives for a token other than an
identifier and `(`, when it reads one. -/
def simpleType (x : Token) : Option TypeExpr :=
  match x.kind with
  | .keyword "void" => some (.keyword x.span "void")
  | .keyword "null" => some (.null x.span)
  | .keyword "true" => some (.literal x.span (.bool true))
  | .keyword "false" => some (.literal x.span (.bool false))
  | .string value => some (.literal x.span (.string value))
  | .number text => some (.literal x.span (.number text))
  | .bigint text => some (.literal x.span (.bigint text))
  | _ => none

theorem parsePrimaryType_simple (f : Nat) (s : ParseState) (x u : Token) (r : List Token) (t : TypeExpr)
    (hs : s.rest = x :: u :: r) (ht : simpleType x = some t) :
    Parse.parsePrimaryType (f + 1) s = .ok t (past s x (u :: r)) := by
  unfold simpleType at ht
  split at ht <;> simp only [Option.some.injEq, reduceCtorEq] at ht <;> subst ht <;>
    simp_all [Parse.parsePrimaryType, Parse.advance_eq hs, bind, EStateM.bind, pure, EStateM.pure]

theorem Parse.advance_cons {s : ParseState} {x : Token} {r : List Token} (h : s.rest = x :: r)
    (hr : r ≠ []) : Parse.advance s = .ok x { s with rest := r, left := s.left - 1, lastStop := x.span.stop } := by
  obtain ⟨u, r', rfl⟩ := List.exists_cons_of_ne_nil hr
  exact Parse.advance_eq h

theorem Parse.expectPunct_ok {s : ParseState} {x : Token} {r : List Token} {p : String}
    (h : s.rest = x :: r) (hr : r ≠ []) (hx : x.kind = .punct p) :
    Parse.expectPunct p s = .ok x { s with rest := r, left := s.left - 1, lastStop := x.span.stop } := by
  simp only [Parse.expectPunct, bind, EStateM.bind, Parse.peek_eq h]
  simp [Token.isPunct, hx, Parse.advance_cons h hr]

theorem leaves_trans {s₁ s₂ s₃ : ParseState} {r₂ r₃ : List Token} (h₁ : Leaves s₁ s₂ r₂)
    (h₂ : Leaves s₂ s₃ r₃) : Leaves s₁ s₃ r₃ :=
  { toKept := h₁.toKept.trans h₂.toKept, rest_eq := h₂.rest_eq, left_eq := h₂.left_eq,
    probes_eq := h₂.probes_eq.trans h₁.probes_eq }

theorem pastTokens_leaves (s : ParseState) (ts rest : List Token)
    (hs : s.rest = ts ++ rest) (hl : s.left = s.rest.length) :
    Leaves s (pastTokens s ts rest) rest := by
  induction ts generalizing s with
  | nil => exact Leaves.refl hs (by simpa [hs] using hl)
  | cons x xs ih =>
    have hs' : s.rest = x :: (xs ++ rest) := by simpa using hs
    have hnext : (past s x (xs ++ rest)).left = (xs ++ rest).length := by
      have hleft : s.left = (xs ++ rest).length + 1 := by
        simpa [hs', List.length_append, Nat.add_assoc] using hl
      simp [hleft]
    have hL := leaves_advance hs' hl
    have htail := ih (past s x (xs ++ rest)) rfl hnext
    simpa [pastTokens] using leaves_trans hL htail

/-- `( T )`, when `parseType` reads `T`. -/
theorem parsePrimaryType_paren (f : Nat) (sp : Span) (inner : TypeExpr)
    (h : Reads (Parse.parseType f) inner FollowsType) :
    Reads (Parse.parsePrimaryType (f + 1)) (.paren sp inner) FollowsPrimary := by
  intro s ts rest hs hl hk hn hr _
  -- The tokens are `(`, the tokens of `inner`, and `)`.
  have htok : (TypeExpr.paren sp inner).tokens = .punct "(" :: inner.tokens ++ [.punct ")"] := by
    simp [TypeExpr.tokens, TypeExpr.words, punctWord]
  rw [htok] at hk
  obtain ⟨lp, ts', rfl, hlp, hk'⟩ : ∃ lp ts', ts = lp :: ts' ∧ lp.kind = .punct "(" ∧
      ts'.map (·.kind) = inner.tokens ++ [.punct ")"] := by
    match ts, hk with
    | lp :: ts', hk => simp at hk; exact ⟨lp, ts', rfl, hk.1, hk.2⟩
  obtain ⟨its, rp, rfl, hits, hrp⟩ : ∃ its rp, ts' = its ++ [rp] ∧ its.map (·.kind) = inner.tokens ∧
      rp.kind = .punct ")" := by
    obtain ⟨its, rest', h1, h2, h3⟩ := List.map_eq_append_iff.mp hk'
    cases rest' with
    | nil => simp at h3
    | cons rp r2 =>
      cases r2 with
      | nil => simp at h3; exact ⟨its, rp, h1, h2, h3⟩
      | cons _ _ => simp at h3
  have hs1 : s.rest = lp :: (its ++ rp :: rest) := by simpa using hs
  let s₁ := { s with rest := its ++ rp :: rest, left := s.left - 1, lastStop := lp.span.stop }
  have hl₁ : s₁.left = s₁.rest.length := by simp [s₁, hl, hs1]
  obtain ⟨inner', s₂, hp, he, hL⟩ := h s₁ its (rp :: rest) rfl hl₁ hits
    (fun x hx => hn x (by simp [hx])) (by simp)
    ⟨⟨fun t ht => by simp at ht; subst ht; simp [hrp], fun t ht => by simp at ht; subst ht; simp [hrp]⟩,
     fun t ht => by simp at ht; subst ht; simp [hrp]⟩
  have hs2 : s₂.rest = rp :: rest := hL.rest_eq
  refine ⟨.paren ⟨lp.span.start, rp.span.stop⟩ inner',
    { s₂ with rest := rest, left := s₂.left - 1, lastStop := rp.span.stop }, ?_, ?_, ?_⟩
  · have hadv := Parse.advance_cons hs1 (by simp)
    simp only [Parse.parsePrimaryType, bind, EStateM.bind, hadv, hlp]
    simp only [show s₁ = { s with rest := its ++ rp :: rest, left := s.left - 1, lastStop := lp.span.stop } from rfl] at hp
    simp [hp, Parse.expectPunct_ok hs2 hr hrp, Parse.spanFrom, get, getThe, MonadStateOf.get, EStateM.get,
      bind, EStateM.bind, pure, EStateM.pure]
  · simp [TypeExpr.erase, he]
  · exact leaves_trans (leaves_advance hs1 hl) (leaves_trans hL (leaves_advance hs2 (by rw [hL.left_eq, hs2])))

/-! ### The array loop -/

/-- `t` with `k` array types around it. -/
def arrayOf (sp : Span) : Nat → TypeExpr → TypeExpr
  | 0, t => t
  | k + 1, t => .array sp (arrayOf sp k t)

/-- The tokens `[ ]`, `k` times. -/
def brackets : Nat → List TokenKind
  | 0 => []
  | k + 1 => .punct "[" :: .punct "]" :: brackets k

theorem arrayOf_array (sp : Span) (k : Nat) (t : TypeExpr) :
    arrayOf sp k (.array sp t) = .array sp (arrayOf sp k t) := by
  induction k with
  | zero => rfl
  | succ k ih => simp [arrayOf, ih]

/-- The loop of `parseArrayType`, for any step that stops before a token other
than `[`, and reads `[ ]` as one more array type. -/
theorem iterate_brackets {step : TypeExpr → ParseM (TypeExpr × Bool)}
    (hstop : ∀ acc s u r, s.rest = u :: r → u.kind ≠ .punct "[" → step acc s = .ok (acc, false) s)
    (hgo : ∀ acc s lb rb r, s.rest = lb :: rb :: r → r ≠ [] → lb.kind = .punct "[" →
      rb.kind = .punct "]" → lb.newlineBefore = false →
      ∃ sp, step acc s = .ok (.array sp acc, true)
        { s with rest := r, left := s.left - 1 - 1, lastStop := rb.span.stop }) :
    ∀ (k fuel : Nat) (acc : TypeExpr) (s : ParseState) (ts rest : List Token), k < fuel →
      s.rest = ts ++ rest → s.left = s.rest.length → ts.map (·.kind) = brackets k →
      (∀ x ∈ ts, NoBreak x) → rest ≠ [] → FollowsArray rest →
      ∃ res s', Parse.iterate fuel acc step s = .ok res s' ∧ res.erase = arrayOf noSpan k acc.erase ∧
        Leaves s s' rest := by
  intro k
  induction k with
  | zero =>
    intro fuel acc s ts rest hk hs hl htk _ hr hf
    obtain ⟨f', rfl⟩ : ∃ f', fuel = f' + 1 := ⟨fuel - 1, by omega⟩
    have hts : ts = [] := by simpa [brackets] using htk
    subst hts
    obtain ⟨u, r, rfl⟩ := List.exists_cons_of_ne_nil hr
    have hs' : s.rest = u :: r := by simpa using hs
    refine ⟨acc, s, ?_, rfl, Leaves.refl (by simpa using hs) (by simp [hl, hs'])⟩
    rw [Parse.iterate_succ]
    simp [bind, EStateM.bind, hstop acc s u r hs' (hf.2 u rfl), pure, EStateM.pure]
  | succ k ih =>
    intro fuel acc s ts rest hk hs hl htk hn hr hf
    obtain ⟨f', rfl⟩ : ∃ f', fuel = f' + 1 := ⟨fuel - 1, by omega⟩
    obtain ⟨lb, rb, ts', rfl, hlb, hrb, htk'⟩ : ∃ lb rb ts', ts = lb :: rb :: ts' ∧
        lb.kind = .punct "[" ∧ rb.kind = .punct "]" ∧ ts'.map (·.kind) = brackets k := by
      cases ts with
      | nil => simp [brackets] at htk
      | cons lb ts₁ =>
        cases ts₁ with
        | nil => simp [brackets] at htk
        | cons rb ts' =>
          simp [brackets] at htk; exact ⟨lb, rb, ts', rfl, htk.1, htk.2.1, htk.2.2⟩
    have hs' : s.rest = lb :: rb :: (ts' ++ rest) := by simpa using hs
    obtain ⟨sp, hstep⟩ := hgo acc s lb rb (ts' ++ rest) hs' (by simp [hr])
      hlb hrb (noBreak_of hlb (by decide) (hn lb (by simp)))
    let s₂ := { s with rest := ts' ++ rest, left := s.left - 1 - 1, lastStop := rb.span.stop }
    have hl₂ : s₂.left = s₂.rest.length := by simp [s₂, hl, hs']
    obtain ⟨res, s', hit, he, hL⟩ := ih f' (.array sp acc) s₂ ts' rest (by omega) rfl hl₂ htk'
      (fun x hx => hn x (by simp [hx])) hr hf
    refine ⟨res, s', ?_, ?_, ?_⟩
    · rw [Parse.iterate_succ]
      simp only [bind, EStateM.bind, hstep]
      exact hit
    · rw [he]; simp [TypeExpr.erase, arrayOf, arrayOf_array]
    · exact ⟨⟨hL.eof_eq, hL.inFunction_eq, hL.loopDepth_eq, hL.target_eq, hL.probes_mono⟩,
        hL.rest_eq, hL.left_eq, hL.probes_eq⟩

theorem brackets_succ (k : Nat) : brackets k ++ [.punct "[", .punct "]"] = brackets (k + 1) := by
  induction k with
  | zero => rfl
  | succ k ih => simp [brackets] at ih ⊢; exact ih

theorem length_brackets (k : Nat) : (brackets k).length = 2 * k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [brackets, ih]; omega

def suffixWords : Option String → List TokenKind
  | none => [.punct "[", .punct "]"]
  | some key => [.punct "[", .string key, .punct "]"]

def suffixNode (sp : Span) (key : Option String) (receiver : TypeExpr) : TypeExpr :=
  match key with
  | none => .array sp receiver
  | some key => .indexed sp receiver key

def suffixNodes (keys : List (Option String)) (receiver : TypeExpr) : TypeExpr :=
  keys.foldl (fun receiver key => suffixNode noSpan key receiver) receiver

theorem suffixNode_erase (sp : Span) (key : Option String) (receiver : TypeExpr) :
    (suffixNode sp key receiver).erase = suffixNode noSpan key receiver.erase := by
  cases key <;> rfl

theorem suffix_length (keys : List (Option String)) :
    keys.length ≤ (keys.flatMap suffixWords).length := by
  induction keys with
  | nil => simp
  | cons key keys ih =>
    cases key <;>
      simp only [List.length_cons, List.flatMap_cons, suffixWords, List.length_append,
        List.length_nil] <;> omega

theorem iterate_suffixes {step : TypeExpr → ParseM (TypeExpr × Bool)}
    (hstop : ∀ acc s u r, s.rest = u :: r → u.kind ≠ .punct "[" →
      step acc s = .ok (acc, false) s)
    (hgo : ∀ key acc s ts rest, s.rest = ts ++ rest → s.left = s.rest.length →
      ts.map (·.kind) = suffixWords key → (∀ x ∈ ts, NoBreak x) → rest ≠ [] →
      ∃ sp s', step acc s = .ok (suffixNode sp key acc, true) s' ∧ Leaves s s' rest) :
    ∀ keys fuel acc s ts rest, keys.length < fuel →
      s.rest = ts ++ rest → s.left = s.rest.length →
      ts.map (·.kind) = keys.flatMap suffixWords →
      (∀ x ∈ ts, NoBreak x) → rest ≠ [] → FollowsArray rest →
      ∃ res s', Parse.iterate fuel acc step s = .ok res s' ∧
        res.erase = suffixNodes keys acc.erase ∧ Leaves s s' rest := by
  intro keys
  induction keys with
  | nil =>
    intro fuel acc s ts rest hk hs hl htk _ hr hf
    obtain ⟨f', rfl⟩ : ∃ f', fuel = f' + 1 := ⟨fuel - 1, by simp at hk; omega⟩
    have hts : ts = [] := by simpa using htk
    subst hts
    obtain ⟨u, r, rfl⟩ := List.exists_cons_of_ne_nil hr
    have hs' : s.rest = u :: r := by simpa using hs
    refine ⟨acc, s, ?_, rfl, Leaves.refl (by simpa using hs) (by simp [hl, hs'])⟩
    rw [Parse.iterate_succ]
    simp [bind, EStateM.bind, hstop acc s u r hs' (hf.2 u rfl), pure, EStateM.pure]
  | cons key keys ih =>
    intro fuel acc s ts rest hk hs hl htk hn hr hf
    obtain ⟨f', rfl⟩ : ∃ f', fuel = f' + 1 := ⟨fuel - 1, by simp at hk; omega⟩
    simp only [List.flatMap_cons] at htk
    obtain ⟨front, tail, rfl, hp, ht⟩ := List.map_eq_append_iff.mp htk
    obtain ⟨sp, s₁, hstep, hL₁⟩ := hgo key acc s front (tail ++ rest)
      (by simpa using hs) hl hp (fun x hx => hn x (by simp [hx])) (by simp [hr])
    have hl₁ : s₁.left = s₁.rest.length := by rw [hL₁.left_eq, hL₁.rest_eq]
    obtain ⟨res, s', hit, he, hL⟩ := ih f' (suffixNode sp key acc) s₁ tail rest
      (by simp at hk; omega) hL₁.rest_eq hl₁ ht (fun x hx => hn x (by simp [hx])) hr hf
    refine ⟨res, s', ?_, ?_, leaves_trans hL₁ hL⟩
    · rw [Parse.iterate_succ]
      simp only [bind, EStateM.bind, hstep]
      exact hit
    · rw [he, suffixNode_erase]
      rfl

/-- A postfix type is a primary type followed by array or literal-key suffixes. -/
theorem arrayWF_split : ∀ (t : TypeExpr), t.arrayWF = true → t.isReadonlyTuple = false →
    ∃ (base : TypeExpr) (keys : List (Option String)), base.primaryWF = true ∧
    t.tokens = base.tokens ++ keys.flatMap suffixWords ∧
    t.erase = suffixNodes keys base.erase ∧ base.height = t.height
  | .array sp elem, h, _ => by
    simp only [TypeExpr.arrayWF, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at h
    obtain ⟨base, k, hb, ht, he, hh⟩ := arrayWF_split elem h.1 h.2
    refine ⟨base, k ++ [none], hb, ?_, ?_, ?_⟩
    · simpa [TypeExpr.tokens, TypeExpr.words, punctWord, suffixWords,
        List.flatMap_append, List.append_assoc] using
        congrArg (fun ts => ts ++ [.punct "[", .punct "]"]) ht
    · simp [TypeExpr.erase, he, suffixNodes, List.foldl_append, suffixNode]
    · simp [TypeExpr.height, hh]
  | .keyword sp n, h, _ => ⟨.keyword sp n, [], by simpa [TypeExpr.arrayWF, TypeExpr.primaryWF] using h, by simp, rfl, rfl⟩
  | .null sp, _, _ => ⟨.null sp, [], rfl, by simp, rfl, rfl⟩
  | .literal sp l, _, _ => ⟨.literal sp l, [], rfl, by simp, rfl, rfl⟩
  | .ref sp n args, h, _ => ⟨.ref sp n args, [], by simpa [TypeExpr.arrayWF, TypeExpr.primaryWF] using h, by simp, rfl, rfl⟩
  | .paren sp i, h, _ => ⟨.paren sp i, [], by simpa [TypeExpr.arrayWF, TypeExpr.primaryWF] using h, by simp, rfl, rfl⟩
  | .tuple sp ro es, h, hro => by
    cases ro with
    | true => simp [TypeExpr.isReadonlyTuple] at hro
    | false =>
      exact ⟨.tuple sp false es, [], by simpa [TypeExpr.arrayWF, TypeExpr.primaryWF] using h, by simp,
        rfl, rfl⟩
  | .object sp fields, h, _ =>
      ⟨.object sp fields, [], by simpa [TypeExpr.arrayWF, TypeExpr.primaryWF] using h,
        by simp, rfl, rfl⟩
  | .union .., h, _ => by simp [TypeExpr.arrayWF] at h
  | .predicate .., h, _ => by simp [TypeExpr.arrayWF] at h
  | .function .., h, _ => by simp [TypeExpr.arrayWF] at h
  | .indexed sp receiver key, h, _ => by
    simp only [TypeExpr.arrayWF, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at h
    obtain ⟨base, keys, hb, ht, he, hh⟩ := arrayWF_split receiver h.1 h.2
    refine ⟨base, keys ++ [some key], hb, ?_, ?_, hh⟩
    · simpa [TypeExpr.tokens, TypeExpr.words, punctWord, suffixWords,
        List.flatMap_append, List.append_assoc] using
        congrArg (fun ts => ts ++ [.punct "[", .string key, .punct "]"]) ht
    · simp [TypeExpr.erase, he, suffixNodes, List.foldl_append, suffixNode]

/-- `iterate_brackets`, in the shape of a goal about a parser that starts at
`s₀`, so that `refine` finds the step. -/
theorem iterate_brackets_goal {step : TypeExpr → ParseM (TypeExpr × Bool)}
    (hstop : ∀ acc s u r, s.rest = u :: r → u.kind ≠ .punct "[" → step acc s = .ok (acc, false) s)
    (hgo : ∀ acc s lb rb r, s.rest = lb :: rb :: r → r ≠ [] → lb.kind = .punct "[" →
      rb.kind = .punct "]" → lb.newlineBefore = false →
      ∃ sp, step acc s = .ok (.array sp acc, true)
        { s with rest := r, left := s.left - 1 - 1, lastStop := rb.span.stop })
    {k fuel : Nat} {acc target : TypeExpr} {s₀ s : ParseState} {ts rest : List Token} (hk : k < fuel)
    (hs : s.rest = ts ++ rest) (hl : s.left = s.rest.length) (hkind : ts.map (·.kind) = brackets k)
    (hn : ∀ x ∈ ts, NoBreak x) (hr : rest ≠ []) (hf : FollowsArray rest)
    (htarget : arrayOf noSpan k acc.erase = target.erase) (hL₀ : Leaves s₀ s (ts ++ rest)) :
    ∃ res s', Parse.iterate fuel acc step s = .ok res s' ∧ res.erase = target.erase ∧
      Leaves s₀ s' rest := by
  obtain ⟨res, s', hit, he, hL⟩ := iterate_brackets hstop hgo k fuel acc s ts rest hk hs hl hkind hn hr hf
  exact ⟨res, s', hit, he.trans htarget, leaves_trans hL₀ hL⟩

theorem Parse.budget_eq (s : ParseState) : Parse.budget s = .ok (10 * (s.left + 1)) s := by
  simp [Parse.budget, get, getThe, MonadStateOf.get, EStateM.get, bind, EStateM.bind, pure, EStateM.pure]

/-- A primary type has tokens. -/
theorem primaryWF_tokens {b : TypeExpr} (hb : b.primaryWF = true) : b.tokens ≠ [] := by
  cases b with
  | indexed _ _ _ => simp [TypeExpr.primaryWF] at hb
  | predicate _ _ _ => simp [TypeExpr.primaryWF] at hb
  | function _ _ _ => simp [TypeExpr.primaryWF] at hb
  | keyword sp name => simp only [TypeExpr.tokens, TypeExpr.words]; split <;> simp [keywordWord, identWord]
  | null sp => simp [TypeExpr.tokens, TypeExpr.words, keywordWord]
  | literal sp lit => cases lit <;> simp [TypeExpr.tokens, TypeExpr.words, LitType.words, keywordWord]
  | ref sp name args => cases args <;> simp [TypeExpr.tokens, TypeExpr.words, identWord]
  | paren sp inner => simp [TypeExpr.tokens, TypeExpr.words, punctWord]
  | tuple sp ro elems => cases ro <;> simp [TypeExpr.tokens, TypeExpr.words, punctWord, identWord]
  | object _ _ => simp [TypeExpr.tokens, TypeExpr.words, punctWord]
  | array sp e => simp [TypeExpr.primaryWF] at hb
  | union sp ms => simp [TypeExpr.primaryWF] at hb

/-- The first token of a primary type is not the name `readonly`. -/
theorem primaryWF_first {b : TypeExpr} (hb : b.primaryWF = true) :
    ∀ k ∈ b.tokens.head?, k ≠ .ident "readonly" := by
  cases b with
  | indexed _ _ _ => simp [TypeExpr.primaryWF] at hb
  | predicate _ _ _ => simp [TypeExpr.primaryWF] at hb
  | function _ _ _ => simp [TypeExpr.primaryWF] at hb
  | keyword sp name =>
    simp only [TypeExpr.primaryWF, Bool.or_eq_true, beq_iff_eq] at hb
    simp only [TypeExpr.tokens, TypeExpr.words, keywordWord, identWord]
    split
    · simp
    · intro k hk; simp at hk; subst hk; intro h; injection h with h; subst h
      simp [Parse.keywordTypes] at hb
  | null sp => simp [TypeExpr.tokens, TypeExpr.words, keywordWord]
  | literal sp lit => cases lit <;> simp [TypeExpr.tokens, TypeExpr.words, LitType.words, keywordWord]
  | ref sp name args =>
    have : name ≠ "readonly" := by
      rintro rfl; simp [TypeExpr.primaryWF, typeName, Parse.typeOperatorWords] at hb
    cases args <;> simp [TypeExpr.tokens, TypeExpr.words, identWord, this]
  | paren sp inner => simp [TypeExpr.tokens, TypeExpr.words, punctWord]
  | tuple sp ro elems =>
    cases ro <;> simp [TypeExpr.primaryWF] at hb
    simp [TypeExpr.tokens, TypeExpr.words, punctWord]
  | object _ _ => simp [TypeExpr.tokens, TypeExpr.words, punctWord]
  | array sp e => simp [TypeExpr.primaryWF] at hb
  | union sp ms => simp [TypeExpr.primaryWF] at hb

theorem arrayStep_indexed (start : Pos) (acc : TypeExpr) (s : ParseState)
    (lb key rb u : Token) (r : List Token) (name : String)
    (hs : s.rest = lb :: key :: rb :: u :: r)
    (hlb : lb.kind = .punct "[") (hk : key.kind = .string name)
    (hrb : rb.kind = .punct "]") (hn : lb.newlineBefore = false) :
    Parse.arrayStep start acc s =
      .ok (.indexed ⟨start, rb.span.stop⟩ acc name, true)
        (past (past (past s lb (key :: rb :: u :: r)) key (rb :: u :: r)) rb (u :: r)) := by
  have h1 : s.rest[1]? = some key := by simp [hs]
  simp only [Parse.arrayStep, Parse.bind_eq (Parse.peek_eq hs)]
  simp only [Token.isPunct, hlb, hn, beq_self_eq_true, Bool.not_true, Bool.false_or,
    Bool.false_eq_true, ↓reduceIte, Parse.pure_bind]
  rw [Parse.bind_eq (Parse.peekAt_eq h1)]
  simp only [hk, beq_iff_eq, reduceCtorEq, ↓reduceIte]
  rw [Parse.bind_eq (Parse.peekAt_eq h1)]
  simp only [hk]
  simp [Parse.skip, Parse.advance_eq hs, Parse.advance_eq (s := past s lb (key :: rb :: u :: r)) rfl,
    Parse.expectPunct, Parse.peek_eq (s := past (past s lb (key :: rb :: u :: r)) key (rb :: u :: r)) rfl,
    Parse.advance_eq (s := past (past s lb (key :: rb :: u :: r)) key (rb :: u :: r)) rfl,
    Token.isPunct, hrb, Parse.spanFrom, discard, Functor.mapConst, EStateM.map, get, getThe,
    MonadStateOf.get, EStateM.get, bind, EStateM.bind, pure, EStateM.pure]

theorem arrayStep_suffix (start : Pos) (key : Option String) (acc : TypeExpr)
    (s : ParseState) (ts rest : List Token) (hs : s.rest = ts ++ rest)
    (hl : s.left = s.rest.length) (hk : ts.map (·.kind) = suffixWords key)
    (hn : ∀ x ∈ ts, NoBreak x) (hr : rest ≠ []) :
    ∃ sp s', Parse.arrayStep start acc s = .ok (suffixNode sp key acc, true) s' ∧
      Leaves s s' rest := by
  obtain ⟨u, r, rfl⟩ := List.exists_cons_of_ne_nil hr
  cases key with
  | none =>
    obtain ⟨lb, ts₁, rfl, hlb, hk⟩ := List.map_eq_cons_iff.mp hk
    obtain ⟨rb, rfl, hrb⟩ := List.map_eq_singleton_iff.mp hk
    have hs' : s.rest = lb :: rb :: u :: r := by simpa using hs
    have hnl := noBreak_of hlb (by decide) (hn lb (by simp))
    refine ⟨⟨start, rb.span.stop⟩, past (past s lb (rb :: u :: r)) rb (u :: r), ?_,
      ⟨⟨rfl, rfl, rfl, rfl, fun _ h => h⟩, rfl, ?_, rfl⟩⟩
    · have h1 : s.rest[1]? = some rb := by simp [hs']
      simp [Parse.arrayStep, Parse.peek_eq hs', Parse.peekAt_eq h1, Token.isPunct, hlb, hrb, hnl,
        Parse.skip, Parse.advance_eq hs', Parse.advance_eq (s := past s lb (rb :: u :: r)) rfl,
        Parse.spanFrom, discard, Functor.mapConst, EStateM.map, get, getThe,
        MonadStateOf.get, EStateM.get, bind, EStateM.bind, pure, EStateM.pure, suffixNode]
    · simp [hl, hs']
  | some key =>
    obtain ⟨lb, ts₁, rfl, hlb, hk⟩ := List.map_eq_cons_iff.mp hk
    obtain ⟨kt, ts₂, rfl, hkey, hk⟩ := List.map_eq_cons_iff.mp hk
    obtain ⟨rb, rfl, hrb⟩ := List.map_eq_singleton_iff.mp hk
    have hs' : s.rest = lb :: kt :: rb :: u :: r := by simpa using hs
    refine ⟨⟨start, rb.span.stop⟩,
      past (past (past s lb (kt :: rb :: u :: r)) kt (rb :: u :: r)) rb (u :: r),
      arrayStep_indexed start acc s lb kt rb u r key hs' hlb hkey hrb
        (noBreak_of hlb (by decide) (hn lb (by simp))),
      ⟨⟨rfl, rfl, rfl, rfl, fun _ h => h⟩, rfl, ?_, rfl⟩⟩
    simp [hl, hs']

/-- `parseArrayType` reads a type that `parsePrimaryType` reads, with `[ ]` after
it any number of times, and `readonly` before a tuple that it reads itself. -/
theorem parseArrayType_reads (f : Nat) (t : TypeExpr) (hwf : t.arrayWF = true)
    (hprim : ∀ b : TypeExpr, b.primaryWF = true → b.height = t.height →
      Reads (Parse.parsePrimaryType f) b FollowsPrimary)
    (harr : ∀ b : TypeExpr, b.arrayWF = true → b.height < t.height →
      Reads (Parse.parseArrayType f) b FollowsArray) :
    Reads (Parse.parseArrayType (f + 1)) t FollowsArray := by
  intro s ts rest hs hl hk hn hr hf
  by_cases hro : t.isReadonlyTuple = true
  · -- `readonly`, then a tuple, which `parseArrayType` reads.
    obtain ⟨sp, elems, rfl⟩ : ∃ sp elems, t = .tuple sp true elems := by
      cases t with
      | tuple sp ro elems => cases ro <;> simp [TypeExpr.isReadonlyTuple] at hro; exact ⟨sp, elems, rfl⟩
      | _ => simp [TypeExpr.isReadonlyTuple] at hro
    have htok : (TypeExpr.tuple sp true elems).tokens = .ident "readonly" :: (TypeExpr.tuple sp false elems).tokens := by
      simp [TypeExpr.tokens, TypeExpr.words, identWord]
    rw [htok] at hk
    obtain ⟨ro, ts', rfl, hro', hk'⟩ : ∃ ro ts', ts = ro :: ts' ∧ ro.kind = .ident "readonly" ∧
        ts'.map (·.kind) = (TypeExpr.tuple sp false elems).tokens := by
      match ts, hk with
      | ro :: ts', hk => simp at hk; exact ⟨ro, ts', rfl, hk.1, hk.2⟩
    obtain ⟨lb, ts'', rfl, hlb⟩ : ∃ lb ts'', ts' = lb :: ts'' ∧ lb.kind = .punct "[" := by
      cases ts' with
      | nil => simp [TypeExpr.tokens, TypeExpr.words, punctWord] at hk'
      | cons lb ts'' =>
        refine ⟨lb, ts'', rfl, ?_⟩
        simp [TypeExpr.tokens, TypeExpr.words, punctWord] at hk'
        exact hk'.1
    have hs₀ : s.rest = ro :: lb :: (ts'' ++ rest) := by simpa using hs
    have hlbn : lb.newlineBefore = false := noBreak_of hlb (by decide) (hn lb (by simp))
    have hl₁ : (past s ro (lb :: (ts'' ++ rest))).left = (past s ro (lb :: (ts'' ++ rest))).rest.length := by
      simp [hl, hs₀]
    have hwf' : (TypeExpr.tuple sp false elems).arrayWF = true := by simpa [TypeExpr.arrayWF] using hwf
    obtain ⟨inner, s₂, hp, he, hL⟩ := harr _ hwf' (by simp [TypeExpr.height])
      (past s ro (lb :: (ts'' ++ rest))) (lb :: ts'') rest (by simp) hl₁ hk'
      (fun x hx => hn x (by simp [hx])) hr hf
    obtain ⟨sp', elems', rfl, he'⟩ : ∃ sp' elems', inner = .tuple sp' false elems' ∧
        TypeExpr.eraseAll elems' = TypeExpr.eraseAll elems := by
      cases inner with
      | tuple sp' ro' elems' =>
        simp only [TypeExpr.erase, TypeExpr.tuple.injEq] at he
        obtain ⟨-, rfl, he⟩ := he
        exact ⟨sp', elems', rfl, he⟩
      | _ => simp [TypeExpr.erase] at he
    refine ⟨.tuple ⟨ro.span.start, s₂.lastStop⟩ true elems', s₂, ?_, by simp [TypeExpr.erase, he'],
      leaves_trans (leaves_advance hs₀ hl) hL⟩
    have h1 : s.rest[1]? = some lb := by simp [hs₀]
    have hp' := hp
    simp only [past] at hp'
    simp only [Parse.parseArrayType, bind, EStateM.bind, Parse.peek_eq hs₀, Parse.peekAt_eq h1]
    simp [Token.isIdent, Token.isPunct, hro', hlb, hlbn, discard, Functor.mapConst, EStateM.map, bind, EStateM.bind,
      Parse.advance_eq hs₀, hp', Parse.spanFrom, get, getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure]
  have hro : t.isReadonlyTuple = false := by simpa using hro
  obtain ⟨base, k, hb, htok, he, hh⟩ := arrayWF_split t hwf hro
  rw [htok] at hk
  obtain ⟨bts, kts, rfl, hbk, hkk⟩ := List.map_eq_append_iff.mp hk
  obtain ⟨x0, r0, hs0⟩ : ∃ x0 r0, s.rest = x0 :: r0 := by
    cases h : s.rest with
    | nil => simp [h] at hs; exact absurd hs.2.2 hr
    | cons x0 r0 => exact ⟨x0, r0, rfl⟩
  -- The first token of the primary type is not `readonly`.
  have hx0 : x0.kind ≠ .ident "readonly" := by
    have hhead : (bts.map (·.kind)).head? = base.tokens.head? := by rw [hbk]
    obtain ⟨b0, bts', rfl⟩ : ∃ b0 bts', bts = b0 :: bts' := by
      cases bts with
      | nil => exact absurd (by simpa using hbk.symm) (primaryWF_tokens hb)
      | cons b0 bts' => exact ⟨b0, bts', rfl⟩
    have hb0 : x0 :: r0 = b0 :: (bts' ++ kts ++ rest) := by rw [← hs0]; simpa using hs
    obtain ⟨rfl, -⟩ := List.cons.inj hb0
    exact primaryWF_first hb x0.kind (by rw [← hhead]; simp)
  -- The primary type, which `[` or the rest follows.
  have hfp : FollowsPrimary (kts ++ rest) := by
    intro x hx
    cases k with
    | nil =>
      have : kts = [] := by simpa using hkk
      subst this; exact hf.1 x (by simpa using hx)
    | cons key k =>
      cases kts with
      | nil => cases key <;> simp [suffixWords] at hkk
      | cons y kts' =>
        simp at hx; subst hx
        cases key <;> simp [suffixWords] at hkk <;> simp [hkk.1]
  obtain ⟨base', s₁, hp, hbe, hL₁⟩ := hprim base hb hh s bts (kts ++ rest) (by simpa using hs) hl hbk
    (fun x hx => hn x (by simp [hx])) (by simp [hr]) hfp
  have hl₁ : s₁.left = s₁.rest.length := by rw [hL₁.left_eq, hL₁.rest_eq]
  have hk' : k.length < 10 * (s.left + 1) := by
    have := congrArg List.length hkk
    have hb := suffix_length k
    simp only [List.length_map] at this
    rw [hl, hs]; simp; omega
  simp only [Parse.parseArrayType, bind, EStateM.bind, Parse.peek_eq hs0, Parse.peekAt_rest]
  simp only [Token.isIdent, show (x0.kind == .ident "readonly") = false by simpa using hx0, Bool.false_and,
    Bool.false_eq_true, ↓reduceIte, EStateM.bind, pure, EStateM.pure, Parse.budget_eq, hp]
  have hstop : ∀ acc s u r, s.rest = u :: r → u.kind ≠ .punct "[" →
      Parse.arrayStep x0.span.start acc s = .ok (acc, false) s := by
    intro acc s u r hsu hu
    simp [Parse.arrayStep, Parse.peek_eq hsu, Token.isPunct, hu, bind, EStateM.bind, pure, EStateM.pure]
  obtain ⟨res, s', hit, he', hL⟩ := iterate_suffixes hstop (arrayStep_suffix x0.span.start)
    k _ base' s₁ kts rest hk' hL₁.rest_eq hl₁ hkk (fun x hx => hn x (by simp [hx])) hr hf
  exact ⟨res, s', hit, by rw [he', hbe, he], leaves_trans hL₁ hL⟩

/-! ### Lists with a separator -/

theorem eraseAll_append (xs ys : List TypeExpr) :
    TypeExpr.eraseAll (xs ++ ys) = TypeExpr.eraseAll xs ++ TypeExpr.eraseAll ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [TypeExpr.eraseAll, ih]

theorem TypeField.eraseAll_eq (fields : List TypeField) :
    TypeField.eraseAll fields = fields.map TypeField.erase := by
  induction fields with
  | nil => rfl
  | cons field fields ih => simp [TypeField.eraseAll, ih]

theorem TypeField.eraseAll_append (xs ys : List TypeField) :
    TypeField.eraseAll (xs ++ ys) = TypeField.eraseAll xs ++ TypeField.eraseAll ys := by
  induction xs with
  | nil => rfl
  | cons field fields ih => simp [TypeField.eraseAll, ih]

/-- The kinds of `items`' tokens, with a `sep` token between two of them. -/
def joined (sep : String) : List (List TokenKind) → List TokenKind
  | [] => []
  | [item] => item
  | item :: rest => item ++ .punct sep :: joined sep rest

def TypeField.tokensOf (fields : List TypeField) : List TokenKind :=
  (fields.map TypeField.tokens).flatten

theorem TypeField.tokensOf_eq (fields : List TypeField) :
    TypeField.tokensOf fields = (TypeField.wordsOf fields).flatten := by
  induction fields with
  | nil => rfl
  | cons item fields ih =>
    change item.tokens ++ TypeField.tokensOf fields =
      (item.words ++ TypeField.wordsOf fields).flatten
    rw [List.flatten_append]
    rw [← ih]
    rfl

theorem TypeField.length_le_tokensOf : ∀ fields : List TypeField,
    fields.length ≤ (TypeField.tokensOf fields).length
  | [] => by simp [TypeField.tokensOf]
  | item :: fields => by
    have hp := TypeField.tokens_pos item
    have ih := TypeField.length_le_tokensOf fields
    change fields.length + 1 ≤ (item.tokens ++ TypeField.tokensOf fields).length
    simp only [List.length_append]
    omega

/-- A loop that reads one item with `p` in each step, and goes on while a `sep`
token follows it. It reads items with `sep` between them, which a token other
than `sep` follows. -/
theorem iterate_sep {p : ParseM TypeExpr} {step : Array TypeExpr → ParseM (Array TypeExpr × Bool)}
    {sep : String} {follows : List Token → Prop}
    (hlast : ∀ acc s s' a u r, p s = .ok a s' → s'.rest = u :: r → u.kind ≠ .punct sep →
      step acc s = .ok (acc.push a, false) s')
    (hmore : ∀ acc s s' a c r, p s = .ok a s' → s'.rest = c :: r → r ≠ [] → c.kind = .punct sep →
      step acc s = .ok (acc.push a, true) { s' with rest := r, left := s'.left - 1, lastStop := c.span.stop })
    (hfollow : ∀ (c : Token) r, c.kind = .punct sep → follows (c :: r)) :
    ∀ (items : List TypeExpr) (fuel : Nat) (acc : Array TypeExpr) (s : ParseState) (ts rest : List Token),
      items ≠ [] → (∀ a ∈ items, Reads p a follows) → items.length ≤ fuel →
      s.rest = ts ++ rest → s.left = s.rest.length → ts.map (·.kind) = joined sep (items.map TypeExpr.tokens) →
      (∀ x ∈ ts, NoBreak x) → rest ≠ [] → follows rest →
      (∀ u ∈ rest.head?, u.kind ≠ .punct sep) →
      ∃ res s', Parse.iterate fuel acc step s = .ok res s' ∧
        TypeExpr.eraseAll res.toList = TypeExpr.eraseAll (acc.toList ++ items) ∧ Leaves s s' rest := by
  intro items
  induction items with
  | nil => intro _ _ _ _ _ h; exact absurd rfl h
  | cons a items ih =>
    intro fuel acc s ts rest _ hreads hlen hs hl hk hn hr hf hnot
    obtain ⟨f', rfl⟩ : ∃ f', fuel = f' + 1 := ⟨fuel - 1, by simp at hlen; omega⟩
    cases items with
    | nil =>
      simp [joined] at hk
      obtain ⟨a', s', hp, he, hL⟩ := hreads a (by simp) s ts rest hs hl hk hn hr hf
      obtain ⟨u, r, hur⟩ := List.exists_cons_of_ne_nil hr
      have hs' : s'.rest = u :: r := by rw [hL.rest_eq, hur]
      have hu : u.kind ≠ .punct sep := hnot u (by simp [hur])
      refine ⟨acc.push a', s', ?_, ?_, hL⟩
      · rw [Parse.iterate_succ]
        simp [bind, EStateM.bind, hlast acc s s' a' u r hp hs' hu, pure, EStateM.pure]
      · simp [eraseAll_append, TypeExpr.eraseAll, he]
    | cons b items' =>
      have hk' : ts.map (·.kind) = a.tokens ++ .punct sep :: joined sep ((b :: items').map TypeExpr.tokens) := by
        simpa [joined] using hk
      obtain ⟨ats, rest₁, hts, hak, hrest₁⟩ := List.map_eq_append_iff.mp hk'
      obtain ⟨c, ts', rfl, hc, hts'⟩ : ∃ c ts', rest₁ = c :: ts' ∧ c.kind = .punct sep ∧
          ts'.map (·.kind) = joined sep ((b :: items').map TypeExpr.tokens) := by
        cases rest₁ with
        | nil => simp at hrest₁
        | cons c ts' => simp at hrest₁; exact ⟨c, ts', rfl, hrest₁.1, hrest₁.2⟩
      subst hts
      have hne : ts' ++ rest ≠ [] := by simp [hr]
      obtain ⟨a', s', hp, he, hL⟩ := hreads a (by simp) s ats (c :: (ts' ++ rest)) (by simpa using hs) hl hak
        (fun x hx => hn x (by simp [hx])) (by simp) (hfollow c _ hc)
      have hs' : s'.rest = c :: (ts' ++ rest) := hL.rest_eq
      let s₂ := { s' with rest := ts' ++ rest, left := s'.left - 1, lastStop := c.span.stop }
      have hl₂ : s₂.left = s₂.rest.length := by simp [s₂, hL.left_eq]
      obtain ⟨res, s'', hit, he', hL'⟩ := ih f' (acc.push a') s₂ ts' rest (by simp)
        (fun x hx => hreads x (by simp [hx])) (by simp at hlen ⊢; omega) rfl hl₂ hts'
        (fun x hx => hn x (by simp [hx])) hr hf hnot
      refine ⟨res, s'', ?_, ?_, ?_⟩
      · rw [Parse.iterate_succ]
        simp only [bind, EStateM.bind, hmore acc s s' a' c (ts' ++ rest) hp hs' hne hc]
        exact hit
      · rw [he']; simp [eraseAll_append, TypeExpr.eraseAll, he]
      · exact leaves_trans hL (leaves_trans (leaves_advance hs' (by rw [hL.left_eq, hs'])) hL')

/-- A loop that, in each step, stops unless a `sep` token comes next, and else
reads the `sep` and one item with `p`. It reads items with a `sep` before each,
which a token other than `sep` follows. -/
theorem iterate_sepBefore {p : ParseM TypeExpr} {step : Array TypeExpr → ParseM (Array TypeExpr × Bool)}
    {sep : String} {follows : List Token → Prop}
    (hstop : ∀ acc s u r, s.rest = u :: r → u.kind ≠ .punct sep → step acc s = .ok (acc, false) s)
    (hgo : ∀ acc s s' a c r, s.rest = c :: r → r ≠ [] → c.kind = .punct sep →
      p { s with rest := r, left := s.left - 1, lastStop := c.span.stop } = .ok a s' →
      step acc s = .ok (acc.push a, true) s')
    (hfollow : ∀ (c : Token) r, c.kind = .punct sep → follows (c :: r)) :
    ∀ (items : List TypeExpr) (fuel : Nat) (acc : Array TypeExpr) (s : ParseState) (ts rest : List Token),
      (∀ a ∈ items, Reads p a follows) → items.length < fuel →
      s.rest = ts ++ rest → s.left = s.rest.length →
      ts.map (·.kind) = (items.map fun i => .punct sep :: i.tokens).flatten →
      (∀ x ∈ ts, NoBreak x) → rest ≠ [] → follows rest →
      (∀ u ∈ rest.head?, u.kind ≠ .punct sep) →
      ∃ res s', Parse.iterate fuel acc step s = .ok res s' ∧
        TypeExpr.eraseAll res.toList = TypeExpr.eraseAll (acc.toList ++ items) ∧ Leaves s s' rest := by
  intro items
  induction items with
  | nil =>
    intro fuel acc s ts rest _ hlen hs hl hk _ hr _ hnot
    obtain ⟨f', rfl⟩ : ∃ f', fuel = f' + 1 := ⟨fuel - 1, by simp at hlen; omega⟩
    have hts : ts = [] := by simpa using hk
    subst hts
    obtain ⟨u, r, rfl⟩ := List.exists_cons_of_ne_nil hr
    have hs' : s.rest = u :: r := by simpa using hs
    refine ⟨acc, s, ?_, by simp, Leaves.refl (by simpa using hs) (by simp [hl, hs'])⟩
    rw [Parse.iterate_succ]
    simp [bind, EStateM.bind, hstop acc s u r hs' (hnot u rfl), pure, EStateM.pure]
  | cons a items ih =>
    intro fuel acc s ts rest hreads hlen hs hl hk hn hr hf hnot
    obtain ⟨f', rfl⟩ : ∃ f', fuel = f' + 1 := ⟨fuel - 1, by simp at hlen; omega⟩
    obtain ⟨c, ts₁, rfl, hc, hk₁⟩ : ∃ c ts₁, ts = c :: ts₁ ∧ c.kind = .punct sep ∧
        ts₁.map (·.kind) = a.tokens ++ (items.map fun i => .punct sep :: i.tokens).flatten := by
      cases ts with
      | nil => simp at hk
      | cons c ts₁ => simp at hk; exact ⟨c, ts₁, rfl, hk.1, hk.2⟩
    obtain ⟨ats, its, rfl, hak, hik⟩ := List.map_eq_append_iff.mp hk₁
    have hs' : s.rest = c :: (ats ++ (its ++ rest)) := by simpa using hs
    let s₁ := { s with rest := ats ++ (its ++ rest), left := s.left - 1, lastStop := c.span.stop }
    have hl₁ : s₁.left = s₁.rest.length := by simp [s₁, hl, hs']
    -- The item, which a `sep` or the rest follows.
    have hfa : follows (its ++ rest) := by
      cases items with
      | nil => have : its = [] := by simpa using hik
               subst this; simpa using hf
      | cons i items' =>
        cases its with
        | nil => simp at hik
        | cons d its' => simp at hik; exact hfollow d _ hik.1
    obtain ⟨a', s', hp, he, hL⟩ := hreads a (by simp) s₁ ats (its ++ rest) rfl hl₁ hak
      (fun x hx => hn x (by simp [hx])) (by simp [hr]) hfa
    have hl' : s'.left = s'.rest.length := by rw [hL.left_eq, hL.rest_eq]
    obtain ⟨res, s'', hit, he', hL'⟩ := ih f' (acc.push a') s' its rest
      (fun x hx => hreads x (by simp [hx])) (by simp at hlen ⊢; omega) hL.rest_eq hl' hik
      (fun x hx => hn x (by simp [hx])) hr hf hnot
    refine ⟨res, s'', ?_, ?_, ?_⟩
    · rw [Parse.iterate_succ]
      simp only [bind, EStateM.bind, hgo acc s s' a' c (ats ++ (its ++ rest)) hs' (by simp [hr]) hc hp]
      exact hit
    · rw [he']; simp [eraseAll_append, TypeExpr.eraseAll, he]
    · exact leaves_trans (leaves_advance hs' hl) (leaves_trans hL hL')

/-! ### Tokens of lists -/

theorem wordsOf_eq (ts : List TypeExpr) : TypeExpr.wordsOf ts = ts.map TypeExpr.words := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [TypeExpr.wordsOf, ih]

theorem TypeField.wordsOf_eq (fields : List TypeField) :
    TypeField.wordsOf fields = (fields.map TypeField.words).flatten := by
  induction fields with
  | nil => rfl
  | cons field fields ih => simp [TypeField.wordsOf, ih, List.flatten_cons]

theorem separated_flatten (sep : String) (items : List (List Word)) :
    (separated sep items).flatten = joined sep (items.map List.flatten) := by
  induction items with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => simp [separated, joined]
    | cons y ys => simp [separated, joined, punctWord] at ih ⊢; rw [ih]

theorem joined_cons (sep : String) (x : List TokenKind) (xs : List (List TokenKind)) :
    joined sep (x :: xs) = x ++ (xs.map fun i => .punct sep :: i).flatten := by
  induction xs generalizing x with
  | nil => simp [joined]
  | cons y ys ih => simp [joined, ih]

theorem tokens_ref (sp : Span) (name : String) (args : List TypeExpr) (h : args ≠ []) :
    (TypeExpr.ref sp name args).tokens =
      .ident name :: .punct "<" :: joined "," (args.map TypeExpr.tokens) ++ [.punct ">"] := by
  cases args with
  | nil => exact absurd rfl h
  | cons a as =>
    simp only [TypeExpr.tokens, TypeExpr.words, identWord, punctWord, List.flatten_cons,
      List.flatten_append]
    rw [separated_flatten, wordsOf_eq]
    simp [List.map_map, Function.comp_def, TypeExpr.tokens]
    rfl

theorem followsType_cons {u : Token} {r : List Token} (h1 : u.kind ≠ .punct "<") (h2 : u.kind ≠ .punct ".")
    (h3 : u.kind ≠ .punct "[") (h4 : u.kind ≠ .punct "|") (h5 : u.kind ≠ .punct "&") :
    FollowsType (u :: r) :=
  ⟨⟨fun t ht => by simp at ht; subst ht; exact ⟨h1, h2⟩, fun t ht => by simp at ht; subst ht; exact h3⟩,
    fun t ht => by simp at ht; subst ht; exact ⟨h4, h5⟩⟩

theorem punct_ne {a b : String} (h : a ≠ b) : TokenKind.punct a ≠ TokenKind.punct b := by
  intro e; injection e with e; exact h e

/-- A `p` token may follow a type, unless `p` would continue it. -/
theorem followsType_punct {u : Token} {r : List Token} {p : String} (hu : u.kind = .punct p)
    (h : p ∉ ["<", ".", "[", "|", "&"]) : FollowsType (u :: r) := by
  simp at h
  exact followsType_cons (by rw [hu]; exact punct_ne h.1) (by rw [hu]; exact punct_ne h.2.1)
    (by rw [hu]; exact punct_ne h.2.2.1) (by rw [hu]; exact punct_ne h.2.2.2.1)
    (by rw [hu]; exact punct_ne h.2.2.2.2)

theorem length_joined (sep : String) (xs : List (List TokenKind)) :
    xs.length ≤ (joined sep xs).length + 1 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    cases xs with
    | nil => simp [joined]
    | cons y ys => simp [joined] at ih ⊢; omega

/-- `Name < A , B >`, when `parseType` reads each argument. -/
theorem parsePrimaryType_ref (f : Nat) (sp : Span) (name : String) (args : List TypeExpr)
    (hname : typeName name = true) (hargs : args ≠ [])
    (h : ∀ a ∈ args, Reads (Parse.parseType f) a FollowsType) :
    Reads (Parse.parsePrimaryType (f + 1)) (.ref sp name args) FollowsPrimary := by
  intro s ts rest hs hl hk hn hr _
  rw [tokens_ref sp name args hargs] at hk
  obtain ⟨x, lt, ts₁, rfl, hx, hlt, hk₁⟩ : ∃ x lt ts₁, ts = x :: lt :: ts₁ ∧ x.kind = .ident name ∧
      lt.kind = .punct "<" ∧ ts₁.map (·.kind) = joined "," (args.map TypeExpr.tokens) ++ [.punct ">"] := by
    cases ts with
    | nil => simp at hk
    | cons x ts =>
      cases ts with
      | nil => simp at hk
      | cons lt ts₁ => simp at hk; exact ⟨x, lt, ts₁, rfl, hk.1, hk.2.1, hk.2.2⟩
  obtain ⟨ats, rest₁, rfl, hak, hrest₁⟩ := List.map_eq_append_iff.mp hk₁
  obtain ⟨gt, rfl, hgt⟩ : ∃ gt, rest₁ = [gt] ∧ gt.kind = .punct ">" := by
    cases rest₁ with
    | nil => simp at hrest₁
    | cons gt r₂ =>
      cases r₂ with
      | nil => simp at hrest₁; exact ⟨gt, rfl, hrest₁⟩
      | cons _ _ => simp at hrest₁
  have hname' : (name ∉ Parse.keywordTypes ∧ name ∉ Parse.typeOperatorWords) ∧ name ∉ Parse.refusedNames := by
    simpa [typeName] using hname
  have hs₀ : s.rest = x :: lt :: (ats ++ gt :: rest) := by simpa using hs
  let s₁ := past s x (lt :: (ats ++ gt :: rest))
  have hs₁ : s₁.rest = lt :: (ats ++ gt :: rest) := rfl
  let s₂ := { s₁ with rest := ats ++ gt :: rest, left := s₁.left - 1, lastStop := lt.span.stop }
  have hl₂ : s₂.left = s₂.rest.length := by simp [s₂, s₁, hl, hs₀]
  -- The arguments, which `>` follows.
  have hfg : FollowsType (gt :: rest) := followsType_punct hgt (by decide)
  obtain ⟨res, s₃, hit, he, hL⟩ := iterate_sep (p := Parse.parseType f) (sep := ",") (follows := FollowsType)
    (step := Parse.typeArgStep (Parse.parseType f))
    (fun acc s s' a u r hp hu hne => by
      simp [Parse.typeArgStep, bind, EStateM.bind, hp, Parse.peek_eq hu, Token.isPunct, hne, pure, EStateM.pure])
    (fun acc s s' a c r hp hc hr hck => by
      simp [Parse.typeArgStep, bind, EStateM.bind, hp, Parse.peek_eq hc, Token.isPunct, hck, Parse.advance_cons hc hr, discard,
        Functor.mapConst, EStateM.map, pure, EStateM.pure])
    (fun c r hc => followsType_punct hc (by decide))
    args (10 * (s₂.left + 1)) #[] s₂ ats (gt :: rest) hargs h
    (by
      have h1 := congrArg List.length hak
      have h2 := length_joined "," (args.map TypeExpr.tokens)
      simp at h1 h2
      simp [s₂, s₁, hl, hs₀]; omega)
    rfl hl₂ hak (fun y hy => hn y (by simp [hy])) (by simp) hfg
    (fun u hu => by simp at hu; subst hu; rw [hgt]; exact punct_ne (by decide))
  have hs₃ : s₃.rest = gt :: rest := hL.rest_eq
  have hltd : lt.kind ≠ .punct "." := by rw [hlt]; exact punct_ne (by decide)
  have hltn : lt.newlineBefore = false := noBreak_of hlt (by decide) (hn lt (by simp))
  refine ⟨.ref ⟨x.span.start, gt.span.stop⟩ name res.toList,
    { s₃ with rest := rest, left := s₃.left - 1, lastStop := gt.span.stop }, ?_, ?_, ?_⟩
  · simp only [s₂, s₁] at hit
    simp only [Parse.parsePrimaryType, bind, EStateM.bind, Parse.advance_eq hs₀, hx]
    simp [Parse.peek_eq (s := past s x (lt :: (ats ++ gt :: rest))) rfl, Token.isPunct, hlt, hltn,
      hname'.1.1, hname'.1.2, hname'.2,
      Parse.advance_cons (s := past s x (lt :: (ats ++ gt :: rest))) rfl (by simp), discard,
      Functor.mapConst, EStateM.map, Parse.budget_eq, hit, Parse.expectPunct_ok hs₃ hr hgt,
      Parse.spanFrom, get, getThe, MonadStateOf.get, EStateM.get, bind, EStateM.bind, pure, EStateM.pure]
  · have he₂ : TypeExpr.eraseAll res.toList = TypeExpr.eraseAll args := by simpa using he
    simp [TypeExpr.erase, he₂]
  · exact leaves_trans (leaves_advance hs₀ hl)
      (leaves_trans (leaves_advance (s := past s x (lt :: (ats ++ gt :: rest))) rfl (by simp [hl, hs₀]))
        (leaves_trans hL (leaves_advance hs₃ (by rw [hL.left_eq, hs₃]))))

theorem tokens_tuple (sp : Span) (elems : List TypeExpr) :
    (TypeExpr.tuple sp false elems).tokens =
      .punct "[" :: joined "," (elems.map TypeExpr.tokens) ++ [.punct "]"] := by
  simp only [TypeExpr.tokens, TypeExpr.words, punctWord, Bool.false_eq_true, ↓reduceIte, List.nil_append,
    List.flatten_cons, List.flatten_append]
  rw [separated_flatten, wordsOf_eq]
  simp [List.map_map, Function.comp_def]
  rfl

theorem tokens_object (sp : Span) (fields : List TypeField) :
    (TypeExpr.object sp fields).tokens =
      .punct "{" :: TypeField.tokensOf fields ++ [.punct "}"] := by
  simp only [TypeExpr.tokens, TypeExpr.words, punctWord, List.flatten_cons, List.flatten_append]
  rw [TypeField.tokensOf_eq]
  rfl

theorem tokens_readonly (sp : Span) (elems : List TypeExpr) :
    (TypeExpr.tuple sp true elems).tokens = .ident "readonly" :: (TypeExpr.tuple sp false elems).tokens := by
  simp [TypeExpr.tokens, TypeExpr.words, identWord]

/-- `[ A , B ]`, when `parseType` reads each element. -/
theorem parsePrimaryType_tuple (f : Nat) (sp : Span) (elems : List TypeExpr) (helems : elems ≠ [])
    (h : ∀ a ∈ elems, Reads (Parse.parseType f) a FollowsType) :
    Reads (Parse.parsePrimaryType (f + 1)) (.tuple sp false elems) FollowsPrimary := by
  intro s ts rest hs hl hk hn hr _
  rw [tokens_tuple sp elems] at hk
  obtain ⟨lb, ts₁, rfl, hlb, hk₁⟩ : ∃ lb ts₁, ts = lb :: ts₁ ∧ lb.kind = .punct "[" ∧
      ts₁.map (·.kind) = joined "," (elems.map TypeExpr.tokens) ++ [.punct "]"] := by
    cases ts with
    | nil => simp at hk
    | cons lb ts₁ => simp at hk; exact ⟨lb, ts₁, rfl, hk.1, hk.2⟩
  obtain ⟨ets, rest₁, rfl, hek, hrest₁⟩ := List.map_eq_append_iff.mp hk₁
  obtain ⟨rb, rfl, hrb⟩ : ∃ rb, rest₁ = [rb] ∧ rb.kind = .punct "]" := by
    cases rest₁ with
    | nil => simp at hrest₁
    | cons rb r₂ =>
      cases r₂ with
      | nil => simp at hrest₁; exact ⟨rb, rfl, hrest₁⟩
      | cons _ _ => simp at hrest₁
  have hs₀ : s.rest = lb :: (ets ++ rb :: rest) := by simpa using hs
  let s₁ := { s with rest := ets ++ rb :: rest, left := s.left - 1, lastStop := lb.span.stop }
  have hl₁ : s₁.left = s₁.rest.length := by simp [s₁, hl, hs₀]
  have hfr : FollowsType (rb :: rest) := followsType_punct hrb (by decide)
  obtain ⟨res, s₃, hit, he, hL⟩ := iterate_sep (p := Parse.parseType f) (sep := ",") (follows := FollowsType)
    (step := Parse.typeArgStep (Parse.parseType f))
    (fun acc s s' a u r hp hu hne => by
      simp [Parse.typeArgStep, bind, EStateM.bind, hp, Parse.peek_eq hu, Token.isPunct, hne, pure, EStateM.pure])
    (fun acc s s' a c r hp hc hr hck => by
      simp [Parse.typeArgStep, bind, EStateM.bind, hp, Parse.peek_eq hc, Token.isPunct, hck, Parse.advance_cons hc hr,
        discard, Functor.mapConst, EStateM.map, pure, EStateM.pure])
    (fun c r hc => followsType_punct hc (by decide))
    elems (10 * (s₁.left + 1)) #[] s₁ ets (rb :: rest) helems h
    (by
      have h1 := congrArg List.length hek
      have h2 := length_joined "," (elems.map TypeExpr.tokens)
      simp at h1 h2
      simp [s₁, hl, hs₀]; omega)
    rfl hl₁ hek (fun y hy => hn y (by simp [hy])) (by simp) hfr
    (fun u hu => by simp at hu; subst hu; rw [hrb]; exact punct_ne (by decide))
  have hs₃ : s₃.rest = rb :: rest := hL.rest_eq
  refine ⟨.tuple ⟨lb.span.start, rb.span.stop⟩ false res.toList,
    { s₃ with rest := rest, left := s₃.left - 1, lastStop := rb.span.stop }, ?_, ?_, ?_⟩
  · simp only [s₁] at hit
    have hadv := Parse.advance_cons hs₀ (by simp)
    simp only [Parse.parsePrimaryType, bind, EStateM.bind, hadv, hlb]
    simp [Parse.budget_eq, hit, Parse.expectPunct_ok hs₃ hr hrb, Parse.spanFrom, get, getThe, MonadStateOf.get,
      EStateM.get, bind, EStateM.bind, pure, EStateM.pure]
  · have he₂ : TypeExpr.eraseAll res.toList = TypeExpr.eraseAll elems := by simpa using he
    simp [TypeExpr.erase, he₂]
  · exact leaves_trans (leaves_advance hs₀ hl) (leaves_trans hL (leaves_advance hs₃ (by rw [hL.left_eq, hs₃])))

/-! ### Unions -/

/-- A type that `parseArrayType` reads has tokens, and the first is not `|`. -/
theorem arrayWF_head (t : TypeExpr) (h : t.arrayWF = true) :
    t.tokens ≠ [] ∧ ∀ k ∈ t.tokens.head?, k ≠ .punct "|" := by
  by_cases hro : t.isReadonlyTuple = true
  · cases t with
    | tuple sp ro elems =>
      cases ro <;> simp [TypeExpr.isReadonlyTuple, TypeExpr.tokens, TypeExpr.words, identWord] at hro ⊢
    | _ => simp [TypeExpr.isReadonlyTuple] at hro
  obtain ⟨base, k, hb, htok, _, _⟩ := arrayWF_split t h (by simpa using hro)
  rw [htok]
  cases base with
  | indexed _ _ _ => simp [TypeExpr.primaryWF] at hb
  | predicate _ _ _ => simp [TypeExpr.primaryWF] at hb
  | function _ _ _ => simp [TypeExpr.primaryWF] at hb
  | keyword sp name =>
    simp only [TypeExpr.tokens, TypeExpr.words, keywordWord, identWord]
    split <;> simp
  | null sp => simp [TypeExpr.tokens, TypeExpr.words, keywordWord]
  | literal sp lit => cases lit <;> simp [TypeExpr.tokens, TypeExpr.words, LitType.words, keywordWord]
  | ref sp name args =>
    cases args <;> simp [TypeExpr.tokens, TypeExpr.words, identWord]
  | paren sp inner =>
    simp only [TypeExpr.tokens, TypeExpr.words, punctWord]
    refine ⟨by simp, fun k hk => ?_⟩
    simp at hk; subst hk; exact punct_ne (by decide)
  | tuple sp ro elems =>
    cases ro <;> simp [TypeExpr.primaryWF] at hb
    simp only [TypeExpr.tokens, TypeExpr.words, punctWord, Bool.false_eq_true, ↓reduceIte, List.nil_append]
    refine ⟨by simp, fun k hk => ?_⟩
    simp at hk; subst hk; exact punct_ne (by decide)
  | object sp fields =>
    simp [TypeExpr.tokens, TypeExpr.words, punctWord]
  | array sp e => simp [TypeExpr.primaryWF] at hb
  | union sp ms => simp [TypeExpr.primaryWF] at hb

theorem unionStep_stop (p : ParseM TypeExpr) (acc : Array TypeExpr) (s : ParseState) (u : Token)
    (r : List Token) (hs : s.rest = u :: r) (hu : u.kind ≠ .punct "|") :
    Parse.unionStep p acc s = .ok (acc, false) s := by
  simp [Parse.unionStep, Parse.peek_eq hs, Token.isPunct, hu, bind, EStateM.bind, pure, EStateM.pure]

theorem unionStep_go (p : ParseM TypeExpr) (acc : Array TypeExpr) (s s' : ParseState) (a : TypeExpr)
    (c : Token) (r : List Token) (hs : s.rest = c :: r) (hr : r ≠ []) (hc : c.kind = .punct "|")
    (hp : p { s with rest := r, left := s.left - 1, lastStop := c.span.stop } = .ok a s') :
    Parse.unionStep p acc s = .ok (acc.push a, true) s' := by
  simp [Parse.unionStep, Parse.peek_eq hs, Token.isPunct, hc, Parse.advance_cons hs hr, discard,
    Functor.mapConst, EStateM.map, hp, bind, EStateM.bind, pure, EStateM.pure]

theorem iterate_stop {σ : Type} {step : σ → ParseM (σ × Bool)} {acc : σ} {s : ParseState} {fuel : Nat}
    (h : step acc s = .ok (acc, false) s) (hf : 0 < fuel) : Parse.iterate fuel acc step s = .ok acc s := by
  obtain ⟨f', rfl⟩ : ∃ f', fuel = f' + 1 := ⟨fuel - 1, by omega⟩
  rw [Parse.iterate_succ]
  simp [bind, EStateM.bind, h, pure, EStateM.pure]

theorem Parse.iterate_true {σ : Type} {step : σ → ParseM (σ × Bool)} {n : Nat} {acc acc' : σ}
    {s s' : ParseState} (h : step acc s = .ok (acc', true) s') :
    Parse.iterate (n + 1) acc step s = Parse.iterate n acc' step s' := by
  rw [Parse.iterate_succ]; simp [bind, EStateM.bind, h]

theorem Parse.iterate_false {σ : Type} {step : σ → ParseM (σ × Bool)} {n : Nat} {acc acc' : σ}
    {s s' : ParseState} (h : step acc s = .ok (acc', false) s') :
    Parse.iterate (n + 1) acc step s = .ok acc' s' := by
  rw [Parse.iterate_succ]; simp [bind, EStateM.bind, h, pure, EStateM.pure]

theorem allArrayWF_iff (ms : List TypeExpr) : TypeExpr.allArrayWF ms = true ↔ ∀ m ∈ ms, m.arrayWF = true := by
  induction ms with
  | nil => simp [TypeExpr.allArrayWF]
  | cons m ms ih => simp [TypeExpr.allArrayWF, ih]

theorem tokens_union_one (sp : Span) (m : TypeExpr) :
    (TypeExpr.union sp [m]).tokens = .punct "|" :: m.tokens := by
  simp [TypeExpr.tokens, TypeExpr.words, punctWord]

theorem tokens_union (sp : Span) (m₁ m₂ : TypeExpr) (ms : List TypeExpr) :
    (TypeExpr.union sp (m₁ :: m₂ :: ms)).tokens =
      m₁.tokens ++ ((m₂ :: ms).map fun i => .punct "|" :: i.tokens).flatten := by
  simp only [TypeExpr.tokens, TypeExpr.words]
  rw [separated_flatten, wordsOf_eq, List.map_map]
  simp only [Function.comp_def, List.map_cons]
  rw [joined_cons]
  simp [List.map_map, Function.comp_def]

/-- The first token of `ks` is not `)`, and when it is a name, the token after
it is not `:`. -/
def HeadOK (ks : List TokenKind) : Prop :=
  ks ≠ [] ∧ ks.head? ≠ some (.punct ")") ∧ ∀ n, ks.head? = some (.ident n) → ks[1]? ≠ some (.punct ":")

theorem HeadOK.append {a : List TokenKind} (h : HeadOK a) (b : List TokenKind)
    (hb : b.head? ≠ some (.punct ":")) : HeadOK (a ++ b) := by
  obtain ⟨hne, hk, hn⟩ := h
  match a, hne with
  | [k], _ =>
    refine ⟨by simp, by simpa using hk, fun n hkn => ?_⟩
    cases b with
    | nil => simp
    | cons c cs => simpa using hb
  | k :: k' :: ks, _ =>
    exact ⟨by simp, by simpa using hk, fun n hkn => by simpa using hn n (by simpa using hkn)⟩

theorem primaryWF_headOK {b : TypeExpr} (hb : b.primaryWF = true) : HeadOK b.tokens := by
  cases b with
  | indexed _ _ _ => simp [TypeExpr.primaryWF] at hb
  | predicate _ _ _ => simp [TypeExpr.primaryWF] at hb
  | function _ _ _ => simp [TypeExpr.primaryWF] at hb
  | array sp e => simp [TypeExpr.primaryWF] at hb
  | union sp ms => simp [TypeExpr.primaryWF] at hb
  | keyword sp name =>
    simp only [TypeExpr.tokens, TypeExpr.words]; split <;> simp [HeadOK, keywordWord, identWord]
  | null sp => simp [HeadOK, TypeExpr.tokens, TypeExpr.words, keywordWord]
  | literal sp lit => cases lit <;> simp [HeadOK, TypeExpr.tokens, TypeExpr.words, LitType.words, keywordWord]
  | ref sp name args => cases args <;> simp [HeadOK, TypeExpr.tokens, TypeExpr.words, identWord, punctWord]
  | paren sp inner => simp [HeadOK, TypeExpr.tokens, TypeExpr.words, punctWord]
  | tuple sp ro elems => cases ro <;> simp [HeadOK, TypeExpr.tokens, TypeExpr.words, punctWord, identWord]
  | object _ _ => simp [HeadOK, TypeExpr.tokens, TypeExpr.words, punctWord]

theorem arrayWF_headOK (t : TypeExpr) (h : t.arrayWF = true) : HeadOK t.tokens := by
  by_cases hro : t.isReadonlyTuple = true
  · cases t with
    | tuple sp ro elems =>
      cases ro
      · simp [TypeExpr.isReadonlyTuple] at hro
      · rw [tokens_readonly, tokens_tuple]; exact ⟨by simp, by simp, by simp⟩
    | _ => simp [TypeExpr.isReadonlyTuple] at hro
  obtain ⟨base, keys, hb, htok, _, _⟩ := arrayWF_split t h (by simpa using hro)
  rw [htok]
  refine (primaryWF_headOK hb).append _ ?_
  cases keys with
  | nil => simp
  | cons k ks => cases k <;> simp [suffixWords]

theorem wf_headOK (t : TypeExpr) (h : t.wf = true) : HeadOK t.tokens := by
  match t, h with
  | .union sp [], h => simp [TypeExpr.wf] at h
  | .union sp [m], _ => simp [HeadOK, TypeExpr.tokens, TypeExpr.words, punctWord]
  | .union sp (m₁ :: m₂ :: ms'), h =>
    simp only [TypeExpr.wf, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [tokens_union]
    exact (arrayWF_headOK m₁ ((allArrayWF_iff _).mp h.2 m₁ (by simp))).append _ (by simp)
  | .function sp ps r, _ => simp [HeadOK, TypeExpr.tokens, TypeExpr.words, punctWord]
  | .predicate .., h => simp [TypeExpr.wf] at h
  | .keyword .., h | .null _, h | .literal .., h | .ref .., h | .array .., h | .indexed .., h | .paren .., h
  | .tuple .., h | .object .., h => exact arrayWF_headOK _ (by revert h; simp [TypeExpr.wf, TypeExpr.arrayWF])

/-- A type that `parseArrayType` reads and that starts with `(` is a type in
parentheses, so its second token is not `)`, and when its second token is a
name, its third is not `:`. -/
theorem arrayWF_paren (t : TypeExpr) (h : t.arrayWF = true) (hp : t.tokens.head? = some (.punct "(")) :
    ∃ b c r, t.tokens = .punct "(" :: b :: c :: r ∧ b ≠ .punct ")" ∧ ∀ n, b = .ident n → c ≠ .punct ":" := by
  by_cases hro : t.isReadonlyTuple = true
  · cases t with
    | tuple sp ro elems =>
      cases ro
      · simp [TypeExpr.isReadonlyTuple] at hro
      · rw [tokens_readonly] at hp; simp at hp
    | _ => simp [TypeExpr.isReadonlyTuple] at hro
  obtain ⟨base, keys, hb, htok, _, _⟩ := arrayWF_split t h (by simpa using hro)
  rw [htok] at hp ⊢
  cases base with
  | paren sp inner =>
    have hi : inner.wf = true := by simpa [TypeExpr.primaryWF] using hb
    obtain ⟨hne, hk, hn⟩ := wf_headOK inner hi
    have htp : (TypeExpr.paren sp inner).tokens = .punct "(" :: inner.tokens ++ [.punct ")"] := by
      simp [TypeExpr.tokens, TypeExpr.words, punctWord]
    rw [htp]
    obtain ⟨k, ks, hks⟩ := List.exists_cons_of_ne_nil hne
    rw [hks] at hk hn ⊢
    cases ks with
    | nil =>
      exact ⟨k, .punct ")", List.flatMap suffixWords keys, by simp, by simpa using hk, fun n _ => by simp⟩
    | cons c cs =>
      exact ⟨k, c, cs ++ TokenKind.punct ")" :: List.flatMap suffixWords keys, by simp, by simpa using hk,
        fun n hkn => by simpa using hn n (by simp [hkn])⟩
  | indexed _ _ _ | predicate _ _ _ | function _ _ _ | array _ _ | union _ _ => simp [TypeExpr.primaryWF] at hb
  | keyword sp name =>
    simp only [TypeExpr.tokens, TypeExpr.words] at hp; split at hp <;> simp [keywordWord, identWord] at hp
  | null sp => simp [TypeExpr.tokens, TypeExpr.words, keywordWord] at hp
  | literal sp lit => cases lit <;> simp [TypeExpr.tokens, TypeExpr.words, LitType.words, keywordWord] at hp
  | ref sp name args => cases args <;> simp [TypeExpr.tokens, TypeExpr.words, identWord, punctWord] at hp
  | tuple sp ro elems => cases ro <;> simp [TypeExpr.tokens, TypeExpr.words, punctWord, identWord] at hp
  | object _ _ => simp [TypeExpr.tokens, TypeExpr.words, punctWord] at hp

/-- `parseType` does not take a type that `parseArrayType` reads for a
function type. -/
theorem arrayWF_notFn (t : TypeExpr) (h : t.arrayWF = true) (x0 : Token) (ts₀ rest : List Token) (e : Token)
    (hk : (x0 :: ts₀).map (·.kind) = t.tokens) :
    Parse.startsFunctionType x0 ((ts₀ ++ rest)[0]?.getD e) ((ts₀ ++ rest)[1]?.getD e) = false := by
  by_cases hx : x0.kind = .punct "("
  · obtain ⟨b, c, r, htok, hb, hc⟩ := arrayWF_paren t h (by rw [← hk]; simp [hx])
    rw [htok] at hk
    obtain ⟨y, z, ts₂, rfl⟩ : ∃ y z ts₂, ts₀ = y :: z :: ts₂ := by
      match ts₀, hk with
      | y :: z :: ts₂, _ => exact ⟨y, z, ts₂, rfl⟩
      | [], hk => simp at hk
      | [_], hk => simp at hk
    simp only [List.map_cons, List.cons.injEq] at hk
    obtain ⟨-, hy, hz, -⟩ := hk
    simp only [Parse.startsFunctionType, List.cons_append, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some]
    cases hyk : y.kind with
    | ident n =>
      have := hc n (by rw [← hy, hyk])
      rw [← hz] at this
      simp [Token.isPunct, hyk, this]
    | punct p =>
      have : p ≠ ")" := by rintro rfl; exact hb (by rw [← hy, hyk])
      simp [Token.isPunct, hyk, this]
    | _ => simp [Token.isPunct, hyk]
  · simp [Parse.startsFunctionType, Token.isPunct, hx]

/-- `parseType` reads a type that `parseArrayType` reads, when no `|` follows. -/
theorem parseType_plain (f : Nat) (t : TypeExpr) (hwf : t.arrayWF = true)
    (harr : Reads (Parse.parseArrayType f) t FollowsArray) :
    Reads (Parse.parseType (f + 1)) t FollowsType := by
  intro s ts rest hs hl hk hn hr hf
  obtain ⟨hne, hhead⟩ := arrayWF_head t hwf
  obtain ⟨x0, ts₀, rfl⟩ : ∃ x0 ts₀, ts = x0 :: ts₀ := by
    cases ts with
    | nil => rw [← hk] at hne; simp at hne
    | cons x0 ts₀ => exact ⟨x0, ts₀, rfl⟩
  have hx0 : x0.kind ≠ .punct "|" := by
    have := hhead x0.kind; rw [← hk] at this; simpa using this
  have hs0 : s.rest = x0 :: (ts₀ ++ rest) := by simpa using hs
  have hfn : Parse.startsFunctionType x0 (s.rest[1]?.getD s.eof) (s.rest[2]?.getD s.eof) = false := by
    rw [hs0]; exact arrayWF_notFn t hwf x0 ts₀ rest s.eof hk
  obtain ⟨first, s₁, hp, he, hL⟩ := harr s (x0 :: ts₀) rest hs hl hk hn hr hf.1
  obtain ⟨u, r, rfl⟩ := List.exists_cons_of_ne_nil hr
  have hs₁ : s₁.rest = u :: r := hL.rest_eq
  have hu : u.kind ≠ .punct "|" := (hf.2 u rfl).1
  have hamp : u.kind ≠ .punct "&" := (hf.2 u rfl).2
  refine ⟨first, s₁, ?_, he, hL⟩
  simp [Parse.parseType, Parse.peek_eq hs0, Parse.peekAt_rest, hfn, Token.isPunct, hx0, hp, Parse.budget_eq,
    iterate_stop (fuel := 10 * (s₁.left + 1)) (unionStep_stop _ #[first] s₁ u r hs₁ hu) (by omega),
    Parse.peek_eq hs₁, hamp,
    bind, EStateM.bind, pure, EStateM.pure]

/-- A `p` token may follow a type that `parseArrayType` reads, unless `p` would
continue it. -/
theorem followsArray_punct {u : Token} {r : List Token} {p : String} (hu : u.kind = .punct p)
    (h : p ∉ ["<", ".", "["]) : FollowsArray (u :: r) := by
  simp at h
  exact ⟨fun t ht => by simp at ht; subst ht; rw [hu]; exact ⟨punct_ne h.1, punct_ne h.2.1⟩,
    fun t ht => by simp at ht; subst ht; rw [hu]; exact punct_ne h.2.2⟩

theorem length_sepBefore (sep : String) (items : List TypeExpr) :
    items.length ≤ ((items.map fun i => .punct sep :: i.tokens).flatten).length := by
  induction items with
  | nil => simp
  | cons i is ih => simp at ih ⊢; omega

theorem length_eraseAll (ms : List TypeExpr) : (TypeExpr.eraseAll ms).length = ms.length := by
  induction ms with
  | nil => rfl
  | cons m ms ih => simp [TypeExpr.eraseAll, ih]

/-- `parseType` reads a union. -/
theorem parseType_union (f : Nat) (sp : Span) (ms : List TypeExpr) (hwf : (TypeExpr.union sp ms).wf = true)
    (harr : ∀ m ∈ ms, Reads (Parse.parseArrayType f) m FollowsArray) :
    Reads (Parse.parseType (f + 1)) (.union sp ms) FollowsType := by
  intro s ts rest hs hl hk hn hr hf
  obtain ⟨u, r, rfl⟩ := List.exists_cons_of_ne_nil hr
  have hu : u.kind ≠ .punct "|" := (hf.2 u rfl).1
  have hamp : u.kind ≠ .punct "&" := (hf.2 u rfl).2
  match ms, hwf, harr with
  | [], hwf, _ => simp [TypeExpr.wf] at hwf
  | [m], hwf, harr =>
    rw [tokens_union_one] at hk
    obtain ⟨bar, mts, rfl, hbar, hmk⟩ : ∃ bar mts, ts = bar :: mts ∧ bar.kind = .punct "|" ∧
        mts.map (·.kind) = m.tokens := by
      cases ts with
      | nil => simp at hk
      | cons bar mts => simp at hk; exact ⟨bar, mts, rfl, hk.1, hk.2⟩
    have hs0 : s.rest = bar :: (mts ++ u :: r) := by simpa using hs
    have hne : mts ++ u :: r ≠ [] := by simp
    let s₀ := { s with rest := mts ++ u :: r, left := s.left - 1, lastStop := bar.span.stop }
    have hl₀ : s₀.left = s₀.rest.length := by simp [s₀, hl, hs0]
    obtain ⟨first, s₁, hp, he, hL⟩ := harr m (by simp) s₀ mts (u :: r) rfl hl₀ hmk
      (fun x hx => hn x (by simp [hx])) (by simp) hf.1
    have hs₁ : s₁.rest = u :: r := hL.rest_eq
    simp only [s₀] at hp
    refine ⟨.union ⟨bar.span.start, s₁.lastStop⟩ [first], s₁, ?_, ?_,
      leaves_trans (leaves_advance hs0 hl) hL⟩
    · simp [Parse.parseType, Parse.peek_eq hs0, Parse.peekAt_rest, Parse.startsFunctionType, Token.isPunct, hbar,
        Parse.advance_cons hs0 hne, discard,
        Functor.mapConst, EStateM.map, hp, Parse.budget_eq,
        iterate_stop (fuel := 10 * (s₁.left + 1)) (unionStep_stop _ #[first] s₁ u r hs₁ hu) (by omega),
        Parse.peek_eq hs₁, hamp, Parse.spanFrom, get, getThe, MonadStateOf.get, EStateM.get,
        bind, EStateM.bind, pure, EStateM.pure]
    · simp [TypeExpr.erase, TypeExpr.eraseAll, he]
  | m₁ :: m₂ :: ms', hwf, harr =>
    have hall : ∀ m ∈ m₁ :: m₂ :: ms', m.arrayWF = true := by
      simp only [TypeExpr.wf] at hwf
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf
      exact (allArrayWF_iff _).mp hwf.2
    rw [tokens_union] at hk
    obtain ⟨ts₁, ts₂, rfl, hk₁, hk₂⟩ := List.map_eq_append_iff.mp hk
    obtain ⟨hne₁, hhead⟩ := arrayWF_head m₁ (hall m₁ (by simp))
    obtain ⟨x0, ts₁', rfl⟩ : ∃ x0 ts₁', ts₁ = x0 :: ts₁' := by
      cases ts₁ with
      | nil => rw [← hk₁] at hne₁; simp at hne₁
      | cons x0 ts₁' => exact ⟨x0, ts₁', rfl⟩
    have hx0 : x0.kind ≠ .punct "|" := by
      have := hhead x0.kind; rw [← hk₁] at this; simpa using this
    have hs0 : s.rest = x0 :: (ts₁' ++ (ts₂ ++ u :: r)) := by simpa using hs
    have hfn : Parse.startsFunctionType x0 (s.rest[1]?.getD s.eof) (s.rest[2]?.getD s.eof) = false := by
      rw [hs0]; exact arrayWF_notFn m₁ (hall m₁ (by simp)) x0 ts₁' (ts₂ ++ u :: r) s.eof hk₁
    -- The first member, which a `|` follows.
    obtain ⟨bar, ts₂', rfl, hbar⟩ : ∃ bar ts₂', ts₂ = bar :: ts₂' ∧ bar.kind = .punct "|" := by
      cases ts₂ with
      | nil => simp at hk₂
      | cons bar ts₂' => simp at hk₂; exact ⟨bar, ts₂', rfl, hk₂.1⟩
    have hfa : FollowsArray (bar :: (ts₂' ++ u :: r)) := followsArray_punct hbar (by decide)
    obtain ⟨first, s₁, hp, he, hL⟩ := harr m₁ (by simp) s (x0 :: ts₁') (bar :: ts₂' ++ u :: r)
      (by simpa using hs) hl hk₁ (fun x hx => hn x (List.mem_append_left _ hx)) (by simp) (by simpa using hfa)
    have hl₁ : s₁.left = s₁.rest.length := by rw [hL.left_eq, hL.rest_eq]
    have hcount : (m₂ :: ms').length < 10 * (s₁.left + 1) := by
      have h1 := congrArg List.length hk₂
      have h2 := length_sepBefore "|" (m₂ :: ms')
      rw [List.length_map] at h1
      rw [hl₁, hL.rest_eq]; simp at h1 h2 ⊢; omega
    obtain ⟨res, s₂, hit, hre, hL₂⟩ := iterate_sepBefore (p := Parse.parseArrayType f) (sep := "|")
      (follows := FollowsArray) (step := Parse.unionStep (Parse.parseArrayType f))
      (fun acc s u r hs hu => unionStep_stop _ acc s u r hs hu)
      (fun acc s s' a c r hs hr hc hp => unionStep_go _ acc s s' a c r hs hr hc hp)
      (fun c r hc => followsArray_punct hc (by decide))
      (m₂ :: ms') (10 * (s₁.left + 1)) #[first] s₁ (bar :: ts₂') (u :: r)
      (fun x hx => harr x (List.mem_cons_of_mem _ hx)) hcount (by simpa using hL.rest_eq) hl₁
      (by simpa using hk₂) (fun x hx => hn x (by simp [hx])) (by simp) hf.1 (fun x hx => by simp at hx; subst hx; exact hu)
    have hs₂ : s₂.rest = u :: r := hL₂.rest_eq
    have hsize : 1 < res.size := by
      have := congrArg List.length hre
      rw [length_eraseAll, length_eraseAll] at this
      simp at this; omega
    refine ⟨.union ⟨x0.span.start, s₂.lastStop⟩ res.toList, s₂, ?_, ?_, leaves_trans hL hL₂⟩
    · simp [Parse.parseType, Parse.peek_eq hs0, Parse.peekAt_rest, hfn, Token.isPunct, hx0, hp, Parse.budget_eq, hit,
        Parse.peek_eq hs₂, hamp, hsize, Parse.spanFrom, get, getThe, MonadStateOf.get, EStateM.get,
        bind, EStateM.bind, pure, EStateM.pure]
    · simp [TypeExpr.erase, hre, TypeExpr.eraseAll, he]

/-! ### Every type -/

theorem height_le_heightOf {m : TypeExpr} {ms : List TypeExpr} (h : m ∈ ms) :
    m.height ≤ TypeExpr.heightOf ms := by
  induction ms with
  | nil => simp at h
  | cons x xs ih =>
    simp at h
    rcases h with rfl | h
    · simp only [TypeExpr.heightOf]; exact Nat.le_max_left _ _
    · have := ih h; simp only [TypeExpr.heightOf]; exact Nat.le_trans this (Nat.le_max_right _ _)

theorem TypeExpr.heightField_le : ∀ (fields : List TypeField) (type : TypeExpr),
    (∃ field ∈ fields, ∃ sp ro name optional, field = .field sp ro name optional type) →
    type.height ≤ TypeExpr.heightFields fields
  | [], _, h => by simp at h
  | .field headSpan headReadonly headName headOptional first :: fields, type, h => by
    rcases h with ⟨candidate, hmem, sp, ro, name, optional, heq⟩
    simp only [List.mem_cons] at hmem
    rcases hmem with hhead | htail
    · have htypes : first = type := by
        have hfields : TypeField.field headSpan headReadonly headName headOptional first =
            TypeField.field sp ro name optional type :=
          hhead.symm.trans heq
        exact congrArg (fun f : TypeField => match f with
          | .field _ _ _ _ ty => ty) hfields
      subst type
      simp only [TypeExpr.heightFields]
      exact Nat.le_max_left _ _
    · simp only [TypeExpr.heightFields]
      exact Nat.le_trans
        (TypeExpr.heightField_le fields type ⟨candidate, htail, sp, ro, name, optional, heq⟩)
        (Nat.le_max_right _ _)

theorem allWF_iff (ms : List TypeExpr) : TypeExpr.allWF ms = true ↔ ∀ m ∈ ms, m.wf = true := by
  induction ms with
  | nil => simp [TypeExpr.allWF]
  | cons m ms ih => simp [TypeExpr.allWF, ih]

/-- An object type's field parser reads the field words, including the
semicolon, while the nested type reader reads exactly the type before it. -/
theorem parseTypeField_reads (fuel : Nat) (field : TypeField)
    (hread : Reads (Parse.parseType fuel) (match field with | .field _ _ _ _ type => type) FollowsType) :
    ReadsTypeField (Parse.objectTypeField (fun _ => Parse.parseType fuel)) field := by
  cases field with
  | field sp readonly name optional type =>
    intro s ts rest hs hl hk hn hr
    obtain ⟨ro, nm, q, colon, typeTokens, semi, hparts, hro, hnm, hq, hcolon, htype, hsemi⟩ :=
      TypeField.tokens_parts readonly name optional type ts hk
    have hnameKind : nm.kind = .ident name ∨ nm.kind = .keyword name :=
      propertyName_kind hnm
    have hnameNotPunct : nm.kind ≠ .punct "(" := by
      intro hp
      rcases hnameKind with h | h <;> rw [hp] at h <;> cases h
    have hnmNoBreak : nm.newlineBefore = false :=
      hn nm (by rw [hparts]; simp) hnameNotPunct
    have htypeNoBreak : ∀ x ∈ typeTokens, NoBreak x := by
      intro x hx
      apply hn x
      rw [hparts]
      simp [hx]
    let startToken := ro.getD nm
    let nextToken := if ro.isSome then nm else q.getD colon
    have hreadonlyTest :
        (startToken.isIdent "readonly" && !nextToken.newlineBefore &&
          (nextToken.isAnyIdent || (nextToken.kind matches .keyword _ | .string _ | .number _))) =
          readonly := by
      cases ro with
      | none =>
        have hfalse : readonly = false := by
          cases readonly <;> simp_all
        subst readonly
        cases q with
        | none => simp [startToken, nextToken, Token.isIdent, Token.isAnyIdent, hcolon]
        | some q =>
          have hqKind : q.kind = .punct "?" := by
            cases optional <;> simp_all
          simp [startToken, nextToken, Token.isIdent, Token.isAnyIdent, hqKind]
      | some token =>
        have htrue : readonly = true := by
          cases readonly <;> simp_all
        subst readonly
        have htokenKind : token.kind = .ident "readonly" := by simpa using hro
        rcases hnameKind with hident | hkeyword
        · simp [startToken, nextToken, Token.isIdent, Token.isAnyIdent, htokenKind, hnmNoBreak,
            hident]
        · simp [startToken, nextToken, Token.isIdent, Token.isAnyIdent, htokenKind, hnmNoBreak,
            hkeyword]
    have hreadonlyConvert :
        ((startToken.isIdent "readonly" = true ∧ nextToken.newlineBefore = false) ∧
          (nextToken.isAnyIdent = true ∨
            ((nextToken.kind matches .keyword _ | .string _ | .number _) = true))) ↔
          (startToken.isIdent "readonly" && !nextToken.newlineBefore &&
            (nextToken.isAnyIdent ||
              (nextToken.kind matches .keyword _ | .string _ | .number _))) = true := by
      simp
    have hreadonlyProp :
        ((startToken.isIdent "readonly" = true ∧ nextToken.newlineBefore = false) ∧
          (nextToken.isAnyIdent = true ∨
            ((nextToken.kind matches .keyword _ | .string _ | .number _) = true))) ↔
          readonly = true := by
      rw [hreadonlyConvert, hreadonlyTest]
    have hsource : s.rest =
        (ro.toList ++ [nm] ++ q.toList ++ [colon]) ++ (typeTokens ++ [semi] ++ rest) := by
      rw [hs, hparts]
      simp [List.append_assoc]
    obtain ⟨initialTail, hstart⟩ :
        ∃ initialTail, s.rest = startToken :: nextToken :: initialTail := by
      cases ro <;> cases q <;>
        simp [hsource, startToken, nextToken, List.append_assoc]
    have hlook : s.rest[1]? = some nextToken := by
      rw [hstart]
      simp
    let sType := pastTokens s (ro.toList ++ [nm] ++ q.toList ++ [colon]) (typeTokens ++ [semi] ++ rest)
    have hsType : sType.rest = typeTokens ++ [semi] ++ rest := by
      exact pastTokens_rest s _ _ hsource
    have hsTypeInput : sType.rest = typeTokens ++ semi :: rest := by
      simpa [List.append_assoc] using hsType
    have hlType : sType.left = sType.rest.length := by
      have hleft : sType.left = (typeTokens ++ [semi] ++ rest).length := by
        simpa [sType] using pastTokens_left s _ _ hsource hl
      calc
        sType.left = (typeTokens ++ [semi] ++ rest).length := hleft
        _ = sType.rest.length := by rw [hsType]
    have hfollows : FollowsType (semi :: rest) :=
      followsType_punct hsemi (by simp)
    obtain ⟨type', sType', hpt, htypeErase, htypeLeaves⟩ :=
      hread sType typeTokens (semi :: rest) hsTypeInput hlType htype htypeNoBreak (by simp) hfollows
    have hsType' : sType'.rest = semi :: rest := htypeLeaves.rest_eq
    let sFinal := past sType' semi rest
    have htypeLeft : sType'.left = sType'.rest.length := by
      rw [htypeLeaves.rest_eq]
      exact htypeLeaves.left_eq
    have hsemiLeaves : Leaves sType' sFinal rest :=
      leaves_advance hsType' htypeLeft
    have hsource' : s.rest =
        (ro.toList ++ [nm] ++ q.toList ++ [colon]) ++ (typeTokens ++ semi :: rest) := by
      simpa [List.append_assoc] using hsource
    have hprefixLeaves : Leaves s sType (typeTokens ++ semi :: rest) :=
      by
        simpa [sType] using
          pastTokens_leaves s (ro.toList ++ [nm] ++ q.toList ++ [colon])
            (typeTokens ++ semi :: rest) hsource' hl
    have hleaves : Leaves s sFinal rest :=
      leaves_trans hprefixLeaves (leaves_trans htypeLeaves hsemiLeaves)
    have hfirstNotPunct : (ro.getD nm).kind ≠ .punct "[" ∧
        (ro.getD nm).kind ≠ .punct "(" := by
      cases ro with
      | none =>
        cases hnameKind with
        | inl hn => simp [hn]
        | inr hn => simp [hn]
      | some token =>
        have htokenKind : token.kind = .ident "readonly" := by
          cases readonly with
          | false => simp at hro
          | true => simpa using hro
        simp [htokenKind]
    have hnotIndex : startToken.isPunct "[" = false := by
      simpa [Token.isPunct, startToken] using hfirstNotPunct.1
    have hnotCall : startToken.isPunct "(" = false := by
      simpa [Token.isPunct, startToken] using hfirstNotPunct.2
    have hparser : Parse.objectTypeField (fun _ => Parse.parseType fuel) s =
        .ok (.field ⟨startToken.span.start, semi.span.stop⟩ readonly name optional type') sFinal := by
      cases readonly with
      | false =>
        have hroNone : ro = none := by
          cases ro with
          | none => rfl
          | some token => simp at hro
        subst ro
        have hsName : s.rest = nm :: nextToken :: initialTail := by
          simpa [startToken] using hstart
        let sName := past s nm (nextToken :: initialTail)
        have hsNameRest : sName.rest = nextToken :: initialTail := by
          simp [sName]
        unfold Parse.objectTypeField
        rw [Parse.bind_eq (Parse.peek_eq hstart)]
        rw [if_neg (by simp [hnotIndex]), Parse.pure_bind]
        rw [if_neg (by simp [hnotCall])]
        simp only [bind, EStateM.bind, pure, EStateM.pure]
        unfold Parse.parseFieldWith
        rw [Parse.bind_eq (Parse.peek_eq hstart), Parse.bind_eq (Parse.peekAt_eq hlook)]
        rw [if_neg (by
          intro hp
          have hp' := hreadonlyConvert.mpr hp
          have h := hreadonlyProp.mp hp'
          cases h)]
        rw [Parse.pure_bind]
        dsimp
        rw [Parse.bind_eq (readPropertyName_ok hsName hnm)]
        rw [Parse.bind_eq (Parse.peek_eq hsNameRest)]
        cases q with
        | none =>
          have hoptional : optional = false := by simpa using hq
          have htail : initialTail = typeTokens ++ [semi] ++ rest := by
            have h := hstart.symm.trans hsource
            simpa [startToken, nextToken, List.append_assoc] using h
          have hstate : past sName colon initialTail = sType := by
            rw [htail]
            simp [sType, sName, pastTokens, past,
              List.append_assoc]
          have hstate' := hstate
          simp only [past] at hstate'
          have hnextToken : nextToken = colon := by simp [nextToken]
          have hreadonlyExpr :
              ((none.getD nm).isIdent "readonly" && !colon.newlineBefore &&
                (colon.isAnyIdent || false)) = false := by
            simpa [startToken, nextToken, hcolon] using hreadonlyTest
          have hnotOptional : (TokenKind.punct ":" == TokenKind.punct "?") = false := by
            decide
          rw [if_neg (by simp [Token.isPunct, nextToken, hcolon]), Parse.pure_bind]
          rw [Parse.bind_eq (Parse.peek_eq hsNameRest)]
          rw [if_neg (by simp [Token.isPunct, nextToken, hcolon]), Parse.pure_bind]
          rw [if_pos (by simp [Token.isPunct, nextToken, hcolon]), Parse.pure_bind]
          rw [Parse.bind_eq (Parse.discard_eq
            (Parse.advance_cons (s := sName) hsNameRest (by rw [htail]; simp)))]
          rw [hnextToken, hstate']
          rw [Parse.bind_eq (Parse.budget_eq _), Parse.bind_eq hpt]
          rw [Parse.bind_eq (Parse.peek_eq hsType')]
          rw [if_pos (by simp [Token.isPunct, hsemi])]
          rw [Parse.bind_eq (Parse.discard_eq (Parse.advance_cons hsType' (by simp [hr])))]
          rw [Parse.bind_eq (Parse.spanFrom_eq _ _)]
          simp only [startToken, Token.isPunct, hcolon]
          simp only [hreadonlyExpr]
          simp [hnotOptional, hoptional, sFinal, past] <;> rfl
        | some qToken =>
          have hqKind : qToken.kind = .punct "?" := by
            cases optional <;> simp_all
          have hoptional : optional = true := by
            cases optional <;> simp_all
          have htail : initialTail = colon :: (typeTokens ++ [semi] ++ rest) := by
            have h := hstart.symm.trans hsource
            simpa [startToken, nextToken, hqKind, List.append_assoc] using h
          let sOpt := past sName qToken initialTail
          have hsOptRest : sOpt.rest = initialTail := by
            simp [sOpt]
          have hsOptRest' : sOpt.rest = colon :: (typeTokens ++ [semi] ++ rest) := by
            rw [hsOptRest, htail]
          have hOptState := (show past sName qToken initialTail = sOpt from rfl)
          simp only [past] at hOptState
          have hstate : past sOpt colon (typeTokens ++ [semi] ++ rest) = sType := by
            simp [sType, sOpt, sName, pastTokens, past, List.append_assoc]
          have hstate' := hstate
          simp only [past] at hstate'
          have hnextToken : nextToken = qToken := by simp [nextToken]
          rw [if_pos (by simp [Token.isPunct, nextToken, hqKind]),
            Parse.bind_eq (Parse.discard_eq
              (Parse.advance_cons (s := sName) hsNameRest (by simp [htail])))]
          rw [hnextToken, hOptState]
          rw [Parse.bind_eq (Parse.peek_eq hsOptRest')]
          rw [if_neg (by simp [Token.isPunct, hcolon])]
          rw [if_pos (by simp [Token.isPunct, hcolon]), Parse.pure_bind]
          rw [Parse.pure_bind]
          rw [Parse.bind_eq (Parse.discard_eq
            (Parse.advance_cons (s := sOpt) hsOptRest' (by simp)))]
          rw [hstate']
          rw [Parse.bind_eq (Parse.budget_eq _), Parse.bind_eq hpt]
          rw [Parse.bind_eq (Parse.peek_eq hsType')]
          rw [if_pos (by simp [Token.isPunct, hsemi])]
          rw [Parse.bind_eq (Parse.discard_eq
            (Parse.advance_cons hsType' (by simp [hr])))]
          rw [Parse.bind_eq (Parse.spanFrom_eq _ _)]
          simp [Token.isAnyIdent, Token.isIdent, Token.isPunct, hqKind,
            hoptional, sFinal, past] <;> rfl
      | true =>
        unfold Parse.objectTypeField
        rw [Parse.bind_eq (Parse.peek_eq hstart)]
        rw [if_neg (by simp [hnotIndex]), Parse.pure_bind]
        rw [if_neg (by simp [hnotCall])]
        simp only [bind, EStateM.bind, pure, EStateM.pure]
        unfold Parse.parseFieldWith
        rw [Parse.bind_eq (Parse.peek_eq hstart), Parse.bind_eq (Parse.peekAt_eq hlook)]
        cases ro with
        | none => simp at hro
        | some readonlyToken =>
          have hreadonlyCond :
              (readonlyToken.isIdent "readonly" && !nm.newlineBefore &&
                (nm.isAnyIdent ||
                  match nm.kind with
                  | .keyword _ | .string _ | .number _ => true
                  | _ => false)) = true := by
            simpa [startToken, nextToken, Option.isSome_some, if_true] using
              hreadonlyConvert.mp (hreadonlyProp.mpr rfl)
          cases q with
          | none =>
            have hoptional : optional = false := by simpa using hq
            have htail : initialTail = colon :: (typeTokens ++ [semi] ++ rest) := by
              have h := hstart.symm.trans hsource
              simpa [startToken, nextToken, List.append_assoc] using h
            let s0 := past s readonlyToken (nm :: initialTail)
            have hs0 : s0.rest = nm :: colon :: (typeTokens ++ [semi] ++ rest) := by
              simp [s0, htail]
            let sName := past s0 nm initialTail
            have hsNameRest : sName.rest = initialTail := by
              simp [sName]
            have hstate : past sName colon (typeTokens ++ [semi] ++ rest) = sType := by
              simp [sType, sName, s0, pastTokens, past, List.append_assoc]
            have hstate' := hstate
            simp only [past] at hstate'
            erw [if_pos hreadonlyTest]
            rw [Parse.bind_eq (Parse.discard_eq (Parse.advance_eq hstart))]
            dsimp only
            erw [Parse.bind_eq (readPropertyName_ok hs0 hnm)]
            rw [← htail]
            have hsNameRest' : sName.rest = colon :: (typeTokens ++ [semi] ++ rest) :=
              hsNameRest.trans htail
            rw [Parse.bind_eq (Parse.peek_eq hsNameRest')]
            rw [if_neg (by simp [Token.isPunct, hcolon]), Parse.pure_bind]
            rw [Parse.bind_eq (Parse.peek_eq hsNameRest')]
            rw [Parse.ite_guard (fun h => by
              simp [Token.isPunct, hcolon] at h)]
            rw [if_pos (by simp [Token.isPunct, hcolon]), Parse.pure_bind]
            rw [Parse.bind_eq (Parse.discard_eq
              (Parse.advance_cons (s := sName) hsNameRest' (by simp)))]
            rw [hstate']
            rw [Parse.bind_eq (Parse.budget_eq _), Parse.bind_eq hpt]
            rw [Parse.bind_eq (Parse.peek_eq hsType')]
            rw [if_pos (by simp [Token.isPunct, hsemi])]
            rw [Parse.bind_eq (Parse.discard_eq (Parse.advance_cons hsType' (by simp [hr])))]
            rw [Parse.bind_eq (Parse.spanFrom_eq _ _)]
            erw [hreadonlyTest]
            simp [Token.isPunct, hcolon, hoptional, pure, EStateM.pure, sFinal, past]
          | some qToken =>
            have hqKind : qToken.kind = .punct "?" := by
              cases optional <;> simp_all
            have hoptional : optional = true := by
              cases optional <;> simp_all
            have htail : initialTail = qToken :: colon :: (typeTokens ++ [semi] ++ rest) := by
              have h := hstart.symm.trans hsource
              simpa [startToken, nextToken, hqKind, List.append_assoc] using h
            let s0 := past s readonlyToken (nm :: initialTail)
            have hs0 : s0.rest =
                nm :: qToken :: colon :: (typeTokens ++ [semi] ++ rest) := by
              simp [s0, htail]
            let sName := past s0 nm initialTail
            have hsNameRest : sName.rest = initialTail := by
              simp [sName]
            let sOpt := past sName qToken (colon :: (typeTokens ++ [semi] ++ rest))
            have hsOptRest : sOpt.rest = colon :: (typeTokens ++ [semi] ++ rest) := by
              simp [sOpt]
            have hstate : past sOpt colon (typeTokens ++ [semi] ++ rest) = sType := by
              simp [sType, sOpt, sName, s0, pastTokens, past, List.append_assoc]
            have hstate' := hstate
            simp only [past] at hstate'
            have hOptState := (show
              past sName qToken (colon :: (typeTokens ++ [semi] ++ rest)) = sOpt from rfl)
            simp only [past] at hOptState
            erw [if_pos hreadonlyTest]
            rw [Parse.bind_eq (Parse.discard_eq (Parse.advance_eq hstart))]
            dsimp only
            have hs0' : s0.rest = nm :: qToken :: (colon :: (typeTokens ++ [semi] ++ rest)) :=
              hs0
            erw [Parse.bind_eq (readPropertyName_ok hs0' hnm)]
            rw [← htail]
            have hsNameRest' : sName.rest =
                qToken :: colon :: (typeTokens ++ [semi] ++ rest) := hsNameRest.trans htail
            rw [Parse.bind_eq (Parse.peek_eq hsNameRest')]
            rw [if_pos (by simp [Token.isPunct, hqKind])]
            rw [Parse.bind_eq (Parse.discard_eq
              (Parse.advance_cons (s := sName) hsNameRest' (by simp)))]
            rw [hOptState]
            rw [Parse.bind_eq (Parse.peek_eq hsOptRest)]
            rw [Parse.ite_guard (fun h => by
              simp [Token.isPunct, hcolon] at h)]
            rw [if_pos (by simp [Token.isPunct, hcolon]), Parse.pure_bind]
            rw [Parse.bind_eq (Parse.discard_eq
              (Parse.advance_cons (s := sOpt) hsOptRest (by simp)))]
            rw [hstate']
            rw [Parse.bind_eq (Parse.budget_eq _), Parse.bind_eq hpt]
            rw [Parse.bind_eq (Parse.peek_eq hsType')]
            rw [if_pos (by simp [Token.isPunct, hsemi])]
            rw [Parse.bind_eq (Parse.discard_eq
              (Parse.advance_cons hsType' (by simp [hr])))]
            rw [Parse.bind_eq (Parse.spanFrom_eq _ _)]
            erw [hreadonlyTest]
            simp [Token.isPunct, hqKind, hoptional, pure, EStateM.pure, sFinal, past]
    refine ⟨.field ⟨startToken.span.start, semi.span.stop⟩ readonly name optional type', sFinal,
      hparser, ?_, hleaves⟩
    simp [TypeField.erase, htypeErase]

/-- The object type loop reads its field list and stops at `}`. -/
theorem typeField_block_loop (fuelType : Nat) :
    ∀ (fields : List TypeField) (fuel : Nat) (acc : Array TypeField) (s : ParseState)
      (ts rest : List Token) (close : Token),
      (∀ field ∈ fields, ReadsTypeField
        (Parse.objectTypeField (fun _ => Parse.parseType fuelType)) field) →
      fields.length < fuel → s.rest = ts ++ close :: rest → s.left = s.rest.length →
      ts.map (·.kind) = TypeField.tokensOf fields → (∀ x ∈ ts, NoBreak x) →
      close.kind = .punct "}" →
      ∃ result s', Parse.iterate fuel acc
        (Parse.blockStep (Parse.objectTypeField (fun _ => Parse.parseType fuelType))) s = .ok result s' ∧
        result.toList.map TypeField.erase = (acc.toList ++ fields).map TypeField.erase ∧
        Leaves s s' (close :: rest)
  | [], fuel, acc, s, ts, rest, close, hreads, hlen, hs, hl, htokens, hn, hclose => by
    have hmap : ts.map (·.kind) = [] := by simpa [TypeField.tokensOf] using htokens
    have hts : ts = [] := List.map_eq_nil_iff.mp hmap
    subst ts
    obtain ⟨n, rfl⟩ : ∃ n, fuel = n + 1 := ⟨fuel - 1, by simp at hlen; omega⟩
    have hs' : s.rest = close :: rest := by simpa using hs
    have hstop : Parse.blockStep
        (Parse.objectTypeField (fun _ => Parse.parseType fuelType)) acc s =
          .ok (acc, false) s := by
      simp [Parse.blockStep, Parse.peek_eq hs', Token.isPunct, hclose,
        bind, EStateM.bind, pure, EStateM.pure]
    refine ⟨acc, s, Parse.iterate_false hstop, by simp, Leaves.refl hs' ?_⟩
    simp [hl, hs']
  | field :: fields, fuel, acc, s, ts, rest, close, hreads, hlen, hs, hl, htokens, hn, hclose => by
    have htokens' : ts.map (·.kind) = field.tokens ++ TypeField.tokensOf fields := by
      simpa [TypeField.tokensOf] using htokens
    obtain ⟨a, b, hts, ha, hb⟩ := List.map_eq_append_iff.mp htokens'
    have hsStep : s.rest = a ++ (b ++ close :: rest) := by
      rw [hs, hts]
      simp [List.append_assoc]
    have hna : ∀ x ∈ a, NoBreak x := by
      intro x hx
      apply hn x
      rw [hts]
      simp [hx]
    obtain ⟨field', s₁, hp, heField, hL₁⟩ :=
      hreads field (by simp) s a (b ++ close :: rest) hsStep hl ha hna (by simp)
    obtain ⟨k, hk, hkClose, hkEof⟩ := TypeField.first field
    have hhead : (a.map (·.kind)).head? = some k := by rw [ha]; exact hk
    obtain ⟨x, a', rfl, hx⟩ : ∃ x a', a = x :: a' ∧ x.kind = k := by
      cases a with
      | nil => simp at hhead
      | cons x a' => simp at hhead; exact ⟨x, a', rfl, hhead⟩
    have hstep : Parse.blockStep
        (Parse.objectTypeField (fun _ => Parse.parseType fuelType)) acc s =
          .ok (acc.push field', true) s₁ := by
      simp [Parse.blockStep, Parse.peek_eq hsStep, Token.isPunct, Token.isEof,
        hx, hkClose, hkEof, hp, bind, EStateM.bind, pure, EStateM.pure]
    obtain ⟨n, rfl⟩ : ∃ n, fuel = n + 1 := ⟨fuel - 1, by simp at hlen; omega⟩
    have hlenTail : fields.length < n := by simp at hlen; omega
    have hnTail : ∀ x ∈ b, NoBreak x := by
      intro x hx
      apply hn x
      rw [hts]
      simp [hx]
    obtain ⟨result, s₂, hit, he, hL₂⟩ :=
      typeField_block_loop fuelType fields n (acc.push field') s₁ b rest close
        (fun item hi => hreads item (by simp [hi])) hlenTail hL₁.rest_eq
        (by rw [hL₁.rest_eq]; exact hL₁.left_eq) hb hnTail hclose
    refine ⟨result, s₂, ?_, ?_, leaves_trans hL₁ hL₂⟩
    · rw [Parse.iterate_true hstep]
      exact hit
    · simpa [heField] using he

/-- `{ field ; … }`, when every field type is read by the induction hypothesis. -/
theorem parsePrimaryType_object (fuelType : Nat) (sp : Span) (fields : List TypeField)
    (hread : ∀ field ∈ fields, ReadsTypeField
      (Parse.objectTypeField (fun _ => Parse.parseType fuelType)) field) :
    Reads (Parse.parsePrimaryType (fuelType + 1)) (.object sp fields) FollowsPrimary := by
  intro s ts rest hs hl hk hn hr hf
  rw [tokens_object] at hk
  obtain ⟨lb, ts', hts, hlb, htail⟩ : ∃ lb ts', ts = lb :: ts' ∧ lb.kind = .punct "{" ∧
      ts'.map (·.kind) = TypeField.tokensOf fields ++ [.punct "}"] := by
    cases ts with
    | nil => simp at hk
    | cons lb ts' => simp at hk; exact ⟨lb, ts', rfl, hk.1, hk.2⟩
  obtain ⟨fts, closeTokens, hsplit, hfields, hcloseTokens⟩ := List.map_eq_append_iff.mp htail
  obtain ⟨close, hcloseSplit, hcloseKind⟩ := split_map_singleton hcloseTokens
  have htsAll : ts = lb :: (fts ++ [close]) := by
    rw [hts, hsplit, hcloseSplit]
  have hs₀ : s.rest = lb :: (fts ++ close :: rest) := by
    rw [hs, hts, hsplit, hcloseSplit]
    simp
  let s₁ := past s lb (fts ++ close :: rest)
  have hs₁ : s₁.rest = fts ++ close :: rest := rfl
  have hl₁ : s₁.left = s₁.rest.length := by simp [s₁, hl, hs₀]
  have hnFields : ∀ x ∈ fts, NoBreak x := by
    intro x hx
    apply hn x
    rw [htsAll]
    simp [hx]
  have hfieldsLen : fields.length ≤ fts.length := by
    calc
      fields.length ≤ (TypeField.tokensOf fields).length := TypeField.length_le_tokensOf fields
      _ = fts.length := by
        calc
          (TypeField.tokensOf fields).length = (fts.map (·.kind)).length :=
            congrArg List.length hfields.symm
          _ = fts.length := by simp
  let fuel := 10 * (s₁.left + 1)
  have hfuel : fields.length < fuel := by
    have hleft : s₁.left = fts.length + (close :: rest).length := by
      rw [hl₁, hs₁]
      simp [List.length_append]
    simp [fuel, hleft]
    omega
  obtain ⟨res, s₂, hloop, herase, hL₂⟩ :=
    typeField_block_loop fuelType fields fuel #[] s₁ fts rest close hread hfuel rfl hl₁ hfields hnFields hcloseKind
  have hs₂ : s₂.rest = close :: rest := hL₂.rest_eq
  have hleft₂ : s₂.left = s₂.rest.length := by
    rw [hL₂.rest_eq]
    exact hL₂.left_eq
  have hLclose : Leaves s₂ (past s₂ close rest) rest :=
    leaves_advance hs₂ hleft₂
  let s₃ := past s₂ close rest
  have hobj : Parse.parseObjectType (fun _ => Parse.parseType fuelType) lb.span.start s₁ =
      .ok (.object ⟨lb.span.start, close.span.stop⟩ res.toList) s₃ := by
    simp only [Parse.parseObjectType]
    rw [Parse.bind_eq (Parse.budget_eq _), Parse.bind_eq hloop,
      Parse.bind_eq (Parse.expectPunct_ok hs₂ hr hcloseKind),
      Parse.bind_eq (Parse.spanFrom_eq _ _)]
    simp [s₃, past]
  have hreadPrimary : Parse.parsePrimaryType (fuelType + 1) s =
      .ok (.object ⟨lb.span.start, close.span.stop⟩ res.toList) s₃ := by
    simp only [Parse.parsePrimaryType, bind, EStateM.bind,
      Parse.advance_cons hs₀ (by simp)]
    simp only [hlb]
    exact hobj
  refine ⟨.object ⟨lb.span.start, close.span.stop⟩ res.toList, s₃, hreadPrimary, ?_,
    leaves_trans (leaves_advance hs₀ hl)
      (leaves_trans hL₂ (by simpa [s₃] using hLclose))⟩
  simp only [TypeExpr.erase, TypeField.eraseAll_eq]
  simpa using herase

theorem readName_ok {s : ParseState} {x u : Token} {r : List Token} {name : String}
    (hs : s.rest = x :: u :: r) (hx : x.kind = .ident name) (hn : name ∉ Parse.refusedNames) :
    Parse.readName s = .ok name (past s x (u :: r)) := by
  simp [Parse.readName, Parse.advance_eq hs, hx, hn, bind, EStateM.bind, pure, EStateM.pure]

/-- A parameter's type ends before `,` or `)`. -/
theorem followsType_item {u : Token} {r : List Token} (hu : u.kind = .punct "," ∨ u.kind = .punct ")") :
    FollowsType (u :: r) := by
  rcases hu with hu | hu <;> exact followsType_punct hu (by simp)

theorem startsPlain_erase : ∀ t : TypeExpr, t.erase.startsPlain = t.startsPlain
  | .object .. => by simp [TypeExpr.erase, TypeExpr.startsPlain]
  | .union _ [] => by simp [TypeExpr.erase, TypeExpr.eraseAll, TypeExpr.startsPlain]
  | .union _ [m] => by simp [TypeExpr.erase, TypeExpr.eraseAll, TypeExpr.startsPlain]
  | .union _ (m :: m' :: ms) => by
    simp [TypeExpr.erase, TypeExpr.eraseAll, TypeExpr.startsPlain, startsPlain_erase m]
  | .array _ e => by simp [TypeExpr.erase, TypeExpr.startsPlain, startsPlain_erase e]
  | .indexed _ r k => by simp [TypeExpr.erase, TypeExpr.startsPlain, startsPlain_erase r]
  | .keyword .. | .null _ | .literal .. | .ref .. | .paren .. | .tuple .. | .predicate .. | .function .. => by
    simp [TypeExpr.erase, TypeExpr.startsPlain]
termination_by t => sizeOf t
decreasing_by
  all_goals simp_wf
  all_goals omega

/-- A type that `startsPlain` accepts starts with a token after which an arrow
does not start a block body. -/
theorem startsPlain_head : ∀ t : TypeExpr, t.startsPlain = true →
    ∃ k rest, t.tokens = k :: rest ∧ Parse.blockArrowProbeHead (some k) = false
  | .object .., h => by simp [TypeExpr.startsPlain] at h
  | .union _ [], h => by simp [TypeExpr.startsPlain] at h
  | .union _ [m], h => by simp [TypeExpr.startsPlain] at h
  | .union sp (m :: m' :: ms), h => by
    simp only [TypeExpr.startsPlain] at h
    obtain ⟨k, rest, hk, hp⟩ := startsPlain_head m h
    rw [tokens_union, hk]
    exact ⟨k, _, rfl, hp⟩
  | .array sp e, h => by
    simp only [TypeExpr.startsPlain] at h
    obtain ⟨k, rest, hk, hp⟩ := startsPlain_head e h
    refine ⟨k, rest ++ [.punct "[", .punct "]"], ?_, hp⟩
    simp only [TypeExpr.tokens, TypeExpr.words, List.flatten_append] at hk ⊢
    rw [hk]; simp [punctWord]
  | .indexed sp r key, h => by
    simp only [TypeExpr.startsPlain] at h
    obtain ⟨k, rest, hk, hp⟩ := startsPlain_head r h
    simp only [TypeExpr.tokens, TypeExpr.words, List.flatten_append] at hk ⊢
    rw [hk]; exact ⟨k, _, rfl, hp⟩
  | .keyword sp name, _ => by
    simp only [TypeExpr.tokens, TypeExpr.words]; split <;> simp [keywordWord, identWord, Parse.blockArrowProbeHead]
  | .null _, _ => by simp [TypeExpr.tokens, TypeExpr.words, keywordWord, Parse.blockArrowProbeHead]
  | .literal _ lit, _ => by
    cases lit <;> simp [TypeExpr.tokens, TypeExpr.words, LitType.words, keywordWord, Parse.blockArrowProbeHead]
  | .ref _ n args, _ => by
    cases args <;> simp [TypeExpr.tokens, TypeExpr.words, identWord, punctWord, Parse.blockArrowProbeHead]
  | .paren .., _ => by simp [TypeExpr.tokens, TypeExpr.words, punctWord, Parse.blockArrowProbeHead]
  | .tuple _ ro _, _ => by
    cases ro <;> simp [TypeExpr.tokens, TypeExpr.words, punctWord, identWord, Parse.blockArrowProbeHead]
  | .predicate .., _ => by simp [TypeExpr.tokens, TypeExpr.words, identWord, Parse.blockArrowProbeHead]
  | .function .., _ => by simp [TypeExpr.tokens, TypeExpr.words, punctWord, Parse.blockArrowProbeHead]
termination_by t => sizeOf t
decreasing_by
  all_goals simp_wf
  all_goals omega

/-! ### Function types -/

/-- The kinds of the tokens of a parameter of a function type. -/
def TypeParam.tokens : TypeParam → List TokenKind
  | .param name type => .ident name :: .punct ":" :: type.tokens

theorem paramWords_flatten : ∀ ps : List TypeParam,
    (TypeParam.wordsOf ps).map List.flatten = ps.map TypeParam.tokens
  | [] => rfl
  | .param n t :: ps => by
    simp [TypeParam.wordsOf, TypeParam.tokens, identWord, punctWord, TypeExpr.tokens, paramWords_flatten ps]

theorem tokens_function (sp : Span) (ps : List TypeParam) (result : TypeExpr) :
    (TypeExpr.function sp ps result).tokens =
      .punct "(" :: joined "," (ps.map TypeParam.tokens) ++ .punct ")" :: .punct "=>" :: result.tokens := by
  simp [TypeExpr.tokens, TypeExpr.words, punctWord, separated_flatten, paramWords_flatten]

theorem TypeParam.eraseAll_append : ∀ xs ys : List TypeParam,
    TypeParam.eraseAll (xs ++ ys) = TypeParam.eraseAll xs ++ TypeParam.eraseAll ys
  | [], ys => rfl
  | .param n t :: xs, ys => by simp [TypeParam.eraseAll, TypeParam.eraseAll_append xs ys]

/-- One parameter of a function type, and the `,` after it when another
parameter follows. -/
theorem fnParamStep_reads (f : Nat) (acc : Array TypeParam) (s : ParseState) (x c u : Token)
    (tts r : List Token) (n : String) (ty : TypeExpr) (hs : s.rest = x :: c :: (tts ++ u :: r))
    (hl : s.left = s.rest.length) (hx : x.kind = .ident n) (hn : n ∉ Parse.refusedNames)
    (hc : c.kind = .punct ":") (htk : tts.map (·.kind) = ty.tokens) (hnb : ∀ y ∈ tts, NoBreak y)
    (hu : u.kind = .punct "," ∨ u.kind = .punct ")") (hr : r ≠ [])
    (hty : Reads (Parse.parseType f) ty FollowsType) :
    ∃ (ty' : TypeExpr) (s' : ParseState), ty'.erase = ty.erase ∧ Leaves s s' (u :: r) ∧
      Parse.fnParamStep (Parse.parseType f) acc s =
        if u.isPunct "," then EStateM.Result.ok (acc.push (.param n ty'), true) (past s' u r)
        else EStateM.Result.ok (acc.push (.param n ty'), false) s' := by
  let s₁ := past s x (c :: (tts ++ u :: r))
  let s₂ := past s₁ c (tts ++ u :: r)
  have hl₂ : s₂.left = s₂.rest.length := by simp [s₂, s₁, hl, hs]
  obtain ⟨ty', s', hp, he, hL⟩ := hty s₂ tts (u :: r) rfl hl₂ htk hnb (by simp) (followsType_item hu)
  have hs' : s'.rest = u :: r := hL.rest_eq
  have hL₀ : Leaves s s' (u :: r) :=
    leaves_trans (leaves_advance hs hl)
      (leaves_trans (leaves_advance (s := s₁) rfl (by simp [s₁, hl, hs])) hL)
  refine ⟨ty', s', he, hL₀, ?_⟩
  have hname : Parse.readName s = .ok n s₁ := readName_ok hs hx hn
  have hcolon : Parse.expectPunct ":" s₁ = .ok c s₂ := Parse.expectPunct_ok (s := s₁) rfl (by simp) hc
  simp only [Parse.fnParamStep, bind, EStateM.bind, hname, hcolon, hp]
  rcases hu with hu | hu
  · simp [Parse.peek_eq hs', Token.isPunct, hu, Parse.advance_cons hs' hr, discard, Functor.mapConst,
      EStateM.map, EStateM.bind, pure, EStateM.pure]
  · simp [Parse.peek_eq hs', Token.isPunct, hu, pure, EStateM.pure]

/-- The loop over the parameters of a function type reads them, with `,`
between them, up to the `)` after the last. -/
theorem iterate_params (f : Nat) :
    ∀ (ps : List TypeParam) (fuel : Nat) (acc : Array TypeParam) (s : ParseState) (ts rest : List Token),
      ps ≠ [] →
      (∀ n ty, TypeParam.param n ty ∈ ps → n ∉ Parse.refusedNames ∧ Reads (Parse.parseType f) ty FollowsType) →
      ps.length ≤ fuel → s.rest = ts ++ rest → s.left = s.rest.length →
      ts.map (·.kind) = joined "," (ps.map TypeParam.tokens) → (∀ x ∈ ts, NoBreak x) →
      (∃ u r, rest = u :: r ∧ u.kind = .punct ")" ∧ r ≠ []) →
      ∃ res s', Parse.iterate fuel acc (Parse.fnParamStep (Parse.parseType f)) s = .ok res s' ∧
        TypeParam.eraseAll res.toList = TypeParam.eraseAll (acc.toList ++ ps) ∧ Leaves s s' rest
  | [], _, _, _, _, _, h, _, _, _, _, _, _, _ => absurd rfl h
  | .param n ty :: ps, fuel, acc, s, ts, rest, _, hps, hlen, hs, hl, hk, hnb, hrest => by
    obtain ⟨f', rfl⟩ : ∃ f', fuel = f' + 1 := ⟨fuel - 1, by simp at hlen; omega⟩
    obtain ⟨hn, hty⟩ := hps n ty (by simp)
    have hk' : ts.map (·.kind) = (.ident n :: .punct ":" :: ty.tokens) ++
        (if ps = [] then [] else .punct "," :: joined "," (ps.map TypeParam.tokens)) := by
      cases ps <;> simpa [joined, TypeParam.tokens] using hk
    obtain ⟨ats, rest₁, rfl, hak, hrest₁⟩ := List.map_eq_append_iff.mp hk'
    obtain ⟨x, c, tts, rfl, hx, hc, htk⟩ : ∃ x c tts, ats = x :: c :: tts ∧ x.kind = .ident n ∧
        c.kind = .punct ":" ∧ tts.map (·.kind) = ty.tokens := by
      match ats, hak with
      | x :: c :: tts, h => simp at h; exact ⟨x, c, tts, rfl, h.1, h.2.1, h.2.2⟩
      | [], h => simp at h
      | [_], h => simp at h
    cases ps with
    | nil =>
      simp only [↓reduceIte, List.map_eq_nil_iff] at hrest₁
      subst hrest₁
      obtain ⟨u, r, rfl, hu, hr⟩ := hrest
      obtain ⟨ty', s', he, hL, hstep⟩ := fnParamStep_reads f acc s x c u tts r n ty (by simpa using hs) hl hx hn
        hc htk (fun y hy => hnb y (by simp [hy])) (.inr hu) hr hty
      refine ⟨acc.push (.param n ty'), s', ?_, ?_, by simpa using hL⟩
      · rw [Parse.iterate_succ]; simp [bind, EStateM.bind, hstep, Token.isPunct, hu, pure, EStateM.pure]
      · simp [TypeParam.eraseAll_append, TypeParam.eraseAll, he]
    | cons p ps' =>
      obtain ⟨u, ts', rfl, hu, hts'⟩ : ∃ u ts', rest₁ = u :: ts' ∧ u.kind = .punct "," ∧
          ts'.map (·.kind) = joined "," ((p :: ps').map TypeParam.tokens) := by
        match rest₁, hrest₁ with
        | u :: ts', h => simp at h; exact ⟨u, ts', rfl, h.1, h.2⟩
        | [], h => simp at h
      have hr : ts' ++ rest ≠ [] := by obtain ⟨u', r', rfl, _, _⟩ := hrest; simp
      obtain ⟨ty', s', he, hL, hstep⟩ := fnParamStep_reads f acc s x c u tts (ts' ++ rest) n ty
        (by simpa using hs) hl hx hn hc htk (fun y hy => hnb y (by simp [hy])) (.inl hu) hr hty
      have hl₂ : (past s' u (ts' ++ rest)).left = (past s' u (ts' ++ rest)).rest.length := by
        simp [hL.left_eq]
      obtain ⟨res, s'', hit, he', hL'⟩ := iterate_params f (p :: ps') f' (acc.push (.param n ty'))
        (past s' u (ts' ++ rest)) ts' rest (by simp) (fun n' ty'' h => hps n' ty'' (List.mem_cons_of_mem _ h))
        (by simp at hlen ⊢; omega) rfl hl₂ hts' (fun y hy => hnb y (by simp [hy])) hrest
      refine ⟨res, s'', ?_, ?_, ?_⟩
      · rw [Parse.iterate_succ]
        simp only [bind, EStateM.bind, hstep, Token.isPunct, hu, beq_self_eq_true, if_true]
        exact hit
      · rw [he']; simp [TypeParam.eraseAll_append, TypeParam.eraseAll, he]
      · exact leaves_trans hL (leaves_trans (leaves_advance hL.rest_eq (by rw [hL.left_eq, hL.rest_eq])) hL')

/-- `parseType` reads a function type. -/
theorem parseType_function (f : Nat) (sp : Span) (ps : List TypeParam) (result : TypeExpr)
    (hps : ∀ n ty, TypeParam.param n ty ∈ ps →
      n ∉ Parse.refusedNames ∧ Reads (Parse.parseType f) ty FollowsType)
    (hres : Reads (Parse.parseType f) result FollowsType) (hplain : result.startsPlain = true) :
    Reads (Parse.parseType (f + 1)) (.function sp ps result) FollowsType := by
  intro s ts rest hs hl hk hn hr hf
  rw [tokens_function] at hk
  obtain ⟨lp, ts₁, rfl, hlp, hk₁⟩ : ∃ lp ts₁, ts = lp :: ts₁ ∧ lp.kind = .punct "(" ∧
      ts₁.map (·.kind) = joined "," (ps.map TypeParam.tokens) ++ .punct ")" :: .punct "=>" :: result.tokens := by
    cases ts with
    | nil => simp at hk
    | cons lp ts₁ => simp at hk; exact ⟨lp, ts₁, rfl, hk.1, hk.2⟩
  obtain ⟨pts, rest₁, rfl, hpk, hrest₁⟩ := List.map_eq_append_iff.mp hk₁
  obtain ⟨rp, ar, rts, rfl, hrp, har, hrk⟩ : ∃ rp ar rts, rest₁ = rp :: ar :: rts ∧ rp.kind = .punct ")" ∧
      ar.kind = .punct "=>" ∧ rts.map (·.kind) = result.tokens := by
    match rest₁, hrest₁ with
    | rp :: ar :: rts, h => simp at h; exact ⟨rp, ar, rts, rfl, h.1, h.2.1, h.2.2⟩
    | [], h => simp at h
    | [_], h => simp at h
  have hs0 : s.rest = lp :: (pts ++ rp :: ar :: (rts ++ rest)) := by simpa using hs
  let s₁ := past s lp (pts ++ rp :: ar :: (rts ++ rest))
  have hl₁ : s₁.left = s₁.rest.length := by simp [s₁, hl, hs0]
  have hadv : Parse.advance s = .ok lp s₁ := Parse.advance_cons hs0 (by simp)
  -- What follows the parameters: `)`, `=>` and the result type.
  have htail : ∀ s₂ : ParseState, Leaves s₁ s₂ (rp :: ar :: (rts ++ rest)) →
      ∃ res' s₅, Parse.expectPunct ")" s₂ = .ok rp (past s₂ rp (ar :: (rts ++ rest))) ∧
        Parse.expectPunct "=>" (past s₂ rp (ar :: (rts ++ rest))) =
          .ok ar (past (past s₂ rp (ar :: (rts ++ rest))) ar (rts ++ rest)) ∧
        Parse.parseType f (past (past s₂ rp (ar :: (rts ++ rest))) ar (rts ++ rest)) = .ok res' s₅ ∧
        res'.erase = result.erase ∧ Leaves s s₅ rest ∧ res'.startsPlain = true ∧
        ∃ y ys, rts ++ rest = y :: ys ∧ Parse.blockArrowProbeHead (some y.kind) = false := by
    intro s₂ hL₂
    have hs₂ : s₂.rest = rp :: ar :: (rts ++ rest) := hL₂.rest_eq
    have hl₃ : (past (past s₂ rp (ar :: (rts ++ rest))) ar (rts ++ rest)).left =
        (past (past s₂ rp (ar :: (rts ++ rest))) ar (rts ++ rest)).rest.length := by
      simp [hL₂.left_eq]
    obtain ⟨res', s₅, hp, he, hL⟩ := hres _ rts rest rfl hl₃ hrk (fun x hx => hn x (by simp [hx])) hr hf
    refine ⟨res', s₅, Parse.expectPunct_ok hs₂ (by simp) hrp,
      Parse.expectPunct_ok (s := past s₂ rp (ar :: (rts ++ rest))) rfl (by simp [hr]) har, hp, he, ?_,
      by rw [← startsPlain_erase, he, startsPlain_erase]; exact hplain, ?_⟩
    rotate_left
    · obtain ⟨k, ks, hk, hpk⟩ := startsPlain_head result hplain
      rw [← hrk] at hk
      cases rts with
      | nil => simp at hk
      | cons y ys => simp at hk; exact ⟨y, ys ++ rest, rfl, by rw [hk.1]; exact hpk⟩
    exact leaves_trans (leaves_advance hs0 hl) (leaves_trans hL₂
      (leaves_trans (leaves_advance hs₂ (by rw [hL₂.left_eq, hs₂]))
        (leaves_trans (leaves_advance (s := past s₂ rp (ar :: (rts ++ rest))) rfl (by simp [hL₂.left_eq]))
          hL)))
  cases ps with
  | nil =>
    have hpts : pts = [] := by simpa [joined] using hpk
    subst hpts
    have hstart : Parse.startsFunctionType lp (s.rest[1]?.getD s.eof) (s.rest[2]?.getD s.eof) = true := by
      rw [hs0]; simp [Parse.startsFunctionType, Token.isPunct, hlp, hrp]
    have hs₁ : s₁.rest = rp :: ar :: (rts ++ rest) := rfl
    obtain ⟨res', s₅, h1, h2, h3, he, hL, hpl, y₀, ys₀, hys₀, hy₀⟩ := htail s₁ (Leaves.refl rfl hl₁)
    have hpk : ∀ st : ParseState, st.rest = rts ++ rest → Parse.peek st = .ok y₀ st :=
      fun st h => Parse.peek_eq (h.trans hys₀)
    refine ⟨.function ⟨lp.span.start, s₅.lastStop⟩ [] res', s₅, ?_, ?_, hL⟩
    · simp [Parse.parseType, Parse.peek_eq hs0, Parse.peekAt_rest, hstart, hadv, discard, Functor.mapConst,
        EStateM.map, Parse.fnParams, Parse.peek_eq hs₁, Token.isPunct, hrp, h1, h2, hpk, hy₀, h3, hpl,
        Parse.spanFrom, get, getThe, MonadStateOf.get, EStateM.get, bind, EStateM.bind, pure, EStateM.pure]
    · simp [TypeExpr.erase, TypeParam.eraseAll, he]
  | cons p ps' =>
    obtain ⟨n, ty⟩ := p
    obtain ⟨x, c, pts', rfl, hx, hc⟩ : ∃ x c pts', pts = x :: c :: pts' ∧ x.kind = .ident n ∧
        c.kind = .punct ":" := by
      match pts, hpk with
      | x :: c :: pts', h => cases ps' <;> simp [joined, TypeParam.tokens] at h <;> exact ⟨x, c, pts', rfl, h.1, h.2.1⟩
      | [], h => cases ps' <;> simp [joined, TypeParam.tokens] at h
      | [_], h => cases ps' <;> simp [joined, TypeParam.tokens] at h
    have hstart : Parse.startsFunctionType lp (s.rest[1]?.getD s.eof) (s.rest[2]?.getD s.eof) = true := by
      rw [hs0]; simp [Parse.startsFunctionType, Token.isPunct, hlp, hx, hc]
    have hcount : (TypeParam.param n ty :: ps').length ≤ 10 * (s₁.left + 1) := by
      have h1 := congrArg List.length hpk
      have h2 := length_joined "," ((TypeParam.param n ty :: ps').map TypeParam.tokens)
      simp only [List.length_map] at h1 h2
      simp [s₁, hl, hs0] at h1 h2 ⊢
      omega
    obtain ⟨params, s₂, hit, hpe, hL₂⟩ := iterate_params f (.param n ty :: ps') (10 * (s₁.left + 1)) #[] s₁
      (x :: c :: pts') (rp :: ar :: (rts ++ rest)) (by simp) hps hcount (by simp [s₁]) hl₁ hpk
      (fun y hy => hn y (List.mem_cons_of_mem _ (List.mem_append_left _ hy))) ⟨rp, ar :: (rts ++ rest), rfl, hrp, by simp⟩
    have hs₁ : s₁.rest = x :: (c :: pts' ++ rp :: ar :: (rts ++ rest)) := rfl
    obtain ⟨res', s₅, h1, h2, h3, he, hL, hpl, y₀, ys₀, hys₀, hy₀⟩ := htail s₂ hL₂
    have hpk : ∀ st : ParseState, st.rest = rts ++ rest → Parse.peek st = .ok y₀ st :=
      fun st h => Parse.peek_eq (h.trans hys₀)
    refine ⟨.function ⟨lp.span.start, s₅.lastStop⟩ params.toList res', s₅, ?_, ?_, hL⟩
    · simp [Parse.parseType, Parse.peek_eq hs0, Parse.peekAt_rest, hstart, hadv, discard, Functor.mapConst,
        EStateM.map, Parse.fnParams, Parse.peek_eq hs₁, Token.isPunct, hx, Parse.budget_eq, hit,
        h1, h2, hpk, hy₀, h3, hpl, Parse.spanFrom, get, getThe, MonadStateOf.get, EStateM.get, bind, EStateM.bind, pure,
        EStateM.pure]
    · simp [TypeExpr.erase, he, hpe]

theorem paramsWF_mem : ∀ {ps : List TypeParam} {n : String} {ty : TypeExpr},
    TypeExpr.paramsWF ps = true → TypeParam.param n ty ∈ ps → n ∉ Parse.refusedNames ∧ ty.wf = true
  | [], _, _, _, h => by simp at h
  | .param n' ty' :: ps, n, ty, hw, hm => by
    simp only [TypeExpr.paramsWF, Bool.and_eq_true, Bool.not_eq_true', List.mem_cons] at hw hm
    rcases hm with h | h
    · cases h; exact ⟨by simpa using hw.1.1, hw.1.2⟩
    · exact paramsWF_mem hw.2 h

theorem height_le_heightParams : ∀ {ps : List TypeParam} {n : String} {ty : TypeExpr},
    TypeParam.param n ty ∈ ps → ty.height ≤ TypeExpr.heightParams ps
  | [], _, _, h => by simp at h
  | .param n' ty' :: ps, n, ty, hm => by
    simp only [List.mem_cons] at hm
    simp only [TypeExpr.heightParams]
    rcases hm with h | h
    · cases h; exact Nat.le_max_left _ _
    · exact Nat.le_trans (height_le_heightParams h) (Nat.le_max_right _ _)

/-- The parser reads the tokens of every well-formed type as that type, given
fuel for how deep the type nests. `types_give` proves that every type the
parser gives is well formed. -/
theorem types_reads : ∀ f : Nat,
    (∀ t : TypeExpr, t.wf = true → 3 * t.height + 3 ≤ f → Reads (Parse.parseType f) t FollowsType) ∧
    (∀ t : TypeExpr, t.arrayWF = true → 3 * t.height + 2 ≤ f →
      Reads (Parse.parseArrayType f) t FollowsArray) ∧
    (∀ t : TypeExpr, t.primaryWF = true → 3 * t.height + 1 ≤ f →
      Reads (Parse.parsePrimaryType f) t FollowsPrimary)
  | 0 => ⟨fun _ _ h => by omega, fun _ _ h => by omega, fun _ _ h => by omega⟩
  | f + 1 => by
    obtain ⟨ihT, ihA, ihP⟩ := types_reads f
    refine ⟨?_, ?_, ?_⟩
    · intro t hwf hf
      cases t with
      | indexed sp receiver key =>
        exact parseType_plain f _ (by simpa [TypeExpr.wf, TypeExpr.arrayWF] using hwf)
          (ihA _ (by simpa [TypeExpr.wf, TypeExpr.arrayWF] using hwf) (by omega))
      | predicate _ _ _ => simp [TypeExpr.wf] at hwf
      | function sp ps result =>
        simp only [TypeExpr.wf, Bool.and_eq_true] at hwf
        simp only [TypeExpr.height] at hf
        refine parseType_function f sp ps result (fun n ty hm => ?_) (ihT result hwf.1.2 (by omega)) hwf.2
        obtain ⟨hn, hty⟩ := paramsWF_mem hwf.1.1 hm
        have := height_le_heightParams hm
        exact ⟨hn, ihT ty hty (by omega)⟩
      | union sp ms =>
        refine parseType_union f sp ms hwf fun m hm => ihA m ?_ ?_
        · match ms, hwf, hm with
          | [m'], hwf, hm => simp at hm; subst hm; simpa [TypeExpr.wf] using hwf
          | m₁ :: m₂ :: ms', hwf, hm =>
            simp only [TypeExpr.wf, Bool.and_eq_true, decide_eq_true_eq] at hwf
            exact (allArrayWF_iff _).mp hwf.2 m hm
        · have := height_le_heightOf hm; simp [TypeExpr.height] at hf; omega
      | keyword sp n =>
        exact parseType_plain f _ (by simpa [TypeExpr.wf, TypeExpr.arrayWF] using hwf)
          (ihA _ (by simpa [TypeExpr.wf, TypeExpr.arrayWF] using hwf) (by simp [TypeExpr.height] at hf ⊢; omega))
      | null sp => exact parseType_plain f _ rfl (ihA _ rfl (by simp [TypeExpr.height] at hf ⊢; omega))
      | literal sp l => exact parseType_plain f _ rfl (ihA _ rfl (by simp [TypeExpr.height] at hf ⊢; omega))
      | ref sp n args =>
        exact parseType_plain f _ (by simpa [TypeExpr.wf, TypeExpr.arrayWF] using hwf)
          (ihA _ (by simpa [TypeExpr.wf, TypeExpr.arrayWF] using hwf) (by omega))
      | array sp e =>
        exact parseType_plain f _ (by simpa [TypeExpr.wf, TypeExpr.arrayWF] using hwf)
          (ihA _ (by simpa [TypeExpr.wf, TypeExpr.arrayWF] using hwf) (by omega))
      | paren sp i =>
        exact parseType_plain f _ (by simpa [TypeExpr.wf, TypeExpr.arrayWF] using hwf)
          (ihA _ (by simpa [TypeExpr.wf, TypeExpr.arrayWF] using hwf) (by omega))
      | tuple sp ro es =>
        exact parseType_plain f _ (by simpa [TypeExpr.wf, TypeExpr.arrayWF] using hwf)
          (ihA _ (by simpa [TypeExpr.wf, TypeExpr.arrayWF] using hwf) (by omega))
      | object sp fields =>
        exact parseType_plain f _ (by simpa [TypeExpr.wf, TypeExpr.arrayWF] using hwf)
          (ihA _ (by simpa [TypeExpr.wf, TypeExpr.arrayWF] using hwf)
            (by simp [TypeExpr.height] at hf ⊢; omega))
    · intro t hwf hf
      exact parseArrayType_reads f t hwf (fun b hb hh => ihP b hb (by omega)) fun b hb hh => ihA b hb (by omega)
    · intro t hwf hf
      cases t with
      | indexed _ _ _ => simp [TypeExpr.primaryWF] at hwf
      | predicate _ _ _ => simp [TypeExpr.primaryWF] at hwf
      | function _ _ _ => simp [TypeExpr.primaryWF] at hwf
      | keyword sp name =>
        by_cases hv : name = "void"
        · subst hv
          exact reads_one (k := .keyword "void") (expected := fun x => .keyword x.span "void")
            (by simp [TypeExpr.tokens, TypeExpr.words, keywordWord]) (fun x => rfl)
            fun s x u r hs hx _ => parsePrimaryType_simple f s x u r _ hs (by simp [simpleType, hx])
        · have hk : name ∈ Parse.keywordTypes := by simpa [TypeExpr.primaryWF, hv] using hwf
          exact reads_one (k := .ident name) (expected := fun x => .keyword x.span name)
            (by simp [TypeExpr.tokens, TypeExpr.words, identWord, hv]) (fun x => rfl)
            fun s x u r hs hx hu => parsePrimaryType_keyword f s x u r name hs hx hu hk
      | null sp =>
        exact reads_one (k := .keyword "null") (expected := fun x => .null x.span)
          (by simp [TypeExpr.tokens, TypeExpr.words, keywordWord]) (fun x => rfl)
          fun s x u r hs hx _ => parsePrimaryType_simple f s x u r _ hs (by simp [simpleType, hx])
      | literal sp lit =>
        cases lit with
        | string v =>
          exact reads_one (k := .string v) (expected := fun x => .literal x.span (.string v))
            (by simp [TypeExpr.tokens, TypeExpr.words, LitType.words]) (fun x => rfl)
            fun s x u r hs hx _ => parsePrimaryType_simple f s x u r _ hs (by simp [simpleType, hx])
        | number t =>
          exact reads_one (k := .number t) (expected := fun x => .literal x.span (.number t))
            (by simp [TypeExpr.tokens, TypeExpr.words, LitType.words]) (fun x => rfl)
            fun s x u r hs hx _ => parsePrimaryType_simple f s x u r _ hs (by simp [simpleType, hx])
        | bigint t =>
          exact reads_one (k := .bigint t) (expected := fun x => .literal x.span (.bigint t))
            (by simp [TypeExpr.tokens, TypeExpr.words, LitType.words]) (fun x => rfl)
            fun s x u r hs hx _ => parsePrimaryType_simple f s x u r _ hs (by simp [simpleType, hx])
        | bool b =>
          cases b with
          | true =>
            exact reads_one (k := .keyword "true") (expected := fun x => .literal x.span (.bool true))
              (by simp [TypeExpr.tokens, TypeExpr.words, LitType.words, keywordWord]) (fun x => rfl)
              fun s x u r hs hx _ => parsePrimaryType_simple f s x u r _ hs (by simp [simpleType, hx])
          | false =>
            exact reads_one (k := .keyword "false") (expected := fun x => .literal x.span (.bool false))
              (by simp [TypeExpr.tokens, TypeExpr.words, LitType.words, keywordWord]) (fun x => rfl)
              fun s x u r hs hx _ => parsePrimaryType_simple f s x u r _ hs (by simp [simpleType, hx])
      | ref sp name args =>
        have hname : typeName name = true := by
          simp only [TypeExpr.primaryWF, Bool.and_eq_true] at hwf; exact hwf.1
        cases args with
        | nil =>
          exact reads_one (k := .ident name) (expected := fun x => .ref x.span name [])
            (by simp [TypeExpr.tokens, TypeExpr.words, identWord]) (fun x => rfl)
            fun s x u r hs hx hu => parsePrimaryType_name f s x u r name hs hx hu hname
        | cons a as =>
          have hall : ∀ m ∈ a :: as, m.wf = true := by
            simp only [TypeExpr.primaryWF, Bool.and_eq_true] at hwf; exact (allWF_iff _).mp hwf.2
          exact parsePrimaryType_ref f sp name (a :: as) hname (by simp) fun m hm =>
            ihT m (hall m hm) (by have := height_le_heightOf hm; simp [TypeExpr.height] at hf; omega)
      | paren sp inner =>
        exact parsePrimaryType_paren f sp inner
          (ihT inner (by simpa [TypeExpr.primaryWF] using hwf) (by simp [TypeExpr.height] at hf; omega))
      | tuple sp ro es =>
        cases ro with
        | true => simp [TypeExpr.primaryWF] at hwf
        | false =>
          simp only [TypeExpr.primaryWF, Bool.not_false, Bool.true_and, Bool.and_eq_true, Bool.not_eq_eq_eq_not,
            Bool.not_true, List.isEmpty_eq_false_iff] at hwf
          exact parsePrimaryType_tuple f sp es hwf.1 fun m hm =>
            ihT m ((allWF_iff _).mp hwf.2 m hm)
              (by have := height_le_heightOf hm; simp [TypeExpr.height] at hf; omega)
      | object sp fields =>
        have hfieldsWF : ∀ field ∈ fields, ∀ fsp ro name optional type,
            field = .field fsp ro name optional type → type.wf = true :=
          (TypeExpr.objectFieldsWF_iff fields).mp (by simpa [TypeExpr.primaryWF] using hwf)
        exact parsePrimaryType_object f sp fields fun field hfield => by
          cases field with
          | field fsp ro name optional type =>
            have htypeWF := hfieldsWF _ hfield fsp ro name optional type rfl
            have hheight : type.height ≤ TypeExpr.heightFields fields :=
              TypeExpr.heightField_le fields type
                  ⟨.field fsp ro name optional type, hfield, fsp, ro, name, optional, rfl⟩
            apply parseTypeField_reads f (.field fsp ro name optional type)
            apply ihT type htypeWF
            simp [TypeExpr.height] at hf
            omega
      | array sp e => simp [TypeExpr.primaryWF] at hwf
      | union sp ms => simp [TypeExpr.primaryWF] at hwf

/-- Arrow-default diagnostics change only errors, never successful parses. -/
theorem Parse.diagnoseArrowDefault_ok {p : ParseM α} {head : Option (List Token)}
    {s s' : ParseState} {a : α} :
    Parse.diagnoseArrowDefault p head s = .ok a s' ↔ p s = .ok a s' := by
  unfold Parse.diagnoseArrowDefault
  split
  · rfl
  · cases hp : p s with
    | ok b s₁ => rfl
    | error e s₁ =>
      simp only
      split
      · simp
      · cases Parse.defaultArrowToken (head.getD s.rest) <;> simp

end tolean.TypeScript.Syntax
