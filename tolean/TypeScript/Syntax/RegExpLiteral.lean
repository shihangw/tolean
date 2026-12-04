import tolean.TypeScript.Syntax.RegExp

namespace tolean.TypeScript.Syntax.RegExp

def isLineBreak (c : Char) : Bool :=
  c == '\n' || c == '\r' || c.toNat == 0x2028 || c.toNat == 0x2029

/-- Read after an opening slash. Keep escapes intact for the Pattern parser.
An escaped slash, or a slash inside a character class, does not end it. -/
def readBody (escaped inClass : Bool) (acc : List Char) :
    List Char → Except String (List Char × List Char)
  | [] => .error "unterminated regular expression literal"
  | c :: cs =>
    if isLineBreak c then .error "line break in regular expression literal"
    else if escaped then readBody false inClass (c :: acc) cs
    else if c == '\\' then readBody true inClass (c :: acc) cs
    else if c == '[' then readBody false true (c :: acc) cs
    else if c == ']' then readBody false false (c :: acc) cs
    else if c == '/' && !inClass then .ok (acc.reverse, cs)
    else readBody false inClass (c :: acc) cs

/-- A successful scan reads the same body regardless of the text after the
closing slash. -/
theorem readBody_frame (chars : List Char) (escaped inClass : Bool)
    (acc body rest : List Char)
    (h : readBody escaped inClass acc chars = .ok (body, rest)) :
    ∃ consumed, chars = consumed ++ '/' :: rest ∧ body = acc.reverse ++ consumed ∧
      ∀ tail, readBody escaped inClass acc (consumed ++ '/' :: tail) = .ok (body, tail) := by
  induction chars generalizing escaped inClass acc with
  | nil => simp [readBody] at h
  | cons c cs ih =>
    simp only [readBody] at h
    split at h
    · contradiction
    · split at h
      · obtain ⟨consumed, hchars, hbody, htail⟩ := ih false inClass (c :: acc) h
        refine ⟨c :: consumed, ?_, ?_, ?_⟩
        · simp [hchars]
        · simpa [List.reverse_cons, List.append_assoc] using hbody
        · intro tail
          simp_all [readBody]
      · split at h
        · obtain ⟨consumed, hchars, hbody, htail⟩ := ih true inClass (c :: acc) h
          refine ⟨c :: consumed, ?_, ?_, ?_⟩
          · simp [hchars]
          · simpa [List.reverse_cons, List.append_assoc] using hbody
          · intro tail
            simp_all [readBody]
        · split at h
          · obtain ⟨consumed, hchars, hbody, htail⟩ := ih false true (c :: acc) h
            refine ⟨c :: consumed, ?_, ?_, ?_⟩
            · simp [hchars]
            · simpa [List.reverse_cons, List.append_assoc] using hbody
            · intro tail
              simp_all [readBody]
          · split at h
            · obtain ⟨consumed, hchars, hbody, htail⟩ := ih false false (c :: acc) h
              refine ⟨c :: consumed, ?_, ?_, ?_⟩
              · simp [hchars]
              · simpa [List.reverse_cons, List.append_assoc] using hbody
              · intro tail
                simp_all [readBody]
            · split at h
              · refine ⟨[], ?_, ?_, ?_⟩
                · simp_all
                · simp_all
                · intro tail
                  simp_all [readBody]
              · obtain ⟨consumed, hchars, hbody, htail⟩ := ih false inClass (c :: acc) h
                refine ⟨c :: consumed, ?_, ?_, ?_⟩
                · simp [hchars]
                · simpa [List.reverse_cons, List.append_assoc] using hbody
                · intro tail
                  simp_all [readBody]

theorem readBody_length {chars body rest : List Char}
    (h : readBody false false [] chars.tail = .ok (body, rest)) :
    chars.length - rest.length = body.length + 2 := by
  obtain ⟨consumed, hc, hb, _⟩ := readBody_frame chars.tail false false [] body rest h
  simp only [List.reverse_nil, List.nil_append] at hb
  subst body
  cases chars with
  | nil => simp [readBody] at h
  | cons c cs =>
    simp only [List.tail_cons] at hc
    simp [hc]
    omega

theorem readBody_replay (chars body rest : List Char)
    (h : readBody false false [] chars = .ok (body, rest)) (tail : List Char) :
    readBody false false [] (body ++ '/' :: tail) = .ok (body, tail) := by
  obtain ⟨consumed, _, hbody, htail⟩ := readBody_frame chars false false [] body rest h
  simp only [List.reverse_nil, List.nil_append] at hbody
  subst body
  exact htail tail

/-- Check the literal boundaries without parsing the pattern. -/
def boundaryOK (source : String) : Bool :=
  source.toList.take 3 == ['(', '?', ':'] &&
    (match readBody false false [] (source.toList ++ ['/']) with
     | .ok (body, []) => body == source.toList
     | _ => false)

/-- The body parses without `u` or with it. The lexer reads the flags after
the body, so it accepts a body that either grammar reads, and keeps the
diagnostic of the grammar without `u`. The translator then parses the body
in the grammar that the flags select. -/
def parsesInSomeMode (target : Edition) (source : String) : Except String Unit :=
  match parse source target with
  | .ok _ => .ok ()
  | .error message =>
    match parse source target true with
    | .ok _ => .ok ()
    | .error _ => .error message

/-- Validate the pattern once and preserve its diagnostic before checking
whether its text can be printed between slash delimiters. -/
def validateBody (target : Edition) (source : String) : Except String Unit :=
  match parsesInSomeMode target source with
  | .error message => .error message
  | .ok _ =>
    if boundaryOK source then .ok ()
    else .error "regular expression body cannot be printed as a literal"

/-- The flags the lexer reads: each of `g`, `i`, `m`, `s`, `u` and `y` at most
once. The translator decides which of them it supports. -/
def flagsOK : List Char → Bool
  | [] => true
  | c :: cs => "gimsuy".toList.contains c && !cs.contains c && flagsOK cs

def bodyOK (target : Edition) (source : String) : Bool :=
  match validateBody target source with
  | .ok _ => true
  | .error _ => false

theorem validateBody_ok {T : Edition} {source : String} :
    validateBody T source = .ok () ↔ bodyOK T source = true := by
  unfold bodyOK
  cases validateBody T source <;> simp

theorem bodyOK_eq (T : Edition) (source : String) :
    bodyOK T source =
      (boundaryOK source &&
        match parsesInSomeMode T source with | .ok _ => true | .error _ => false) := by
  cases hp : parsesInSomeMode T source <;>
    cases hb : boundaryOK source <;> simp [bodyOK, validateBody, hp, hb]

theorem bodyOK_parts {T : Edition} {source : String} (h : bodyOK T source = true) :
    source.toList.take 3 = ['(', '?', ':'] ∧
    readBody false false [] (source.toList ++ ['/']) = .ok (source.toList, []) ∧
    parsesInSomeMode T source = .ok () := by
  simp only [bodyOK_eq, boundaryOK, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨hp, hr⟩, hparse⟩ := h
  refine ⟨hp, ?_, ?_⟩
  · cases he : readBody false false [] (source.toList ++ ['/']) with
    | error e => simp [he] at hr
    | ok result =>
      rcases result with ⟨body, rest⟩
      cases rest with
      | nil =>
        simp only [he, beq_iff_eq] at hr
        subst body
        rfl
      | cons c cs => simp [he] at hr
  · cases he : parsesInSomeMode T source with
    | error e => simp [he] at hparse
    | ok result => rfl

theorem bodyOK_prefix {T : Edition} {source : String} (h : bodyOK T source = true) :
    ∃ rest, source.toList = '(' :: '?' :: ':' :: rest := by
  have hp := (bodyOK_parts h).1
  cases hc : source.toList with
  | nil => simp [hc] at hp
  | cons a cs =>
    cases cs with
    | nil => simp [hc] at hp
    | cons b cs =>
      cases cs with
      | nil => simp [hc] at hp
      | cons c cs =>
        simp [hc] at hp
        obtain ⟨rfl, rfl, rfl⟩ := hp
        exact ⟨cs, rfl⟩

theorem bodyOK_read {T : Edition} {source : String} (h : bodyOK T source = true)
    (tail : List Char) :
    readBody false false [] (source.toList ++ '/' :: tail) = .ok (source.toList, tail) :=
  readBody_replay _ _ _ (bodyOK_parts h).2.1 tail

end tolean.TypeScript.Syntax.RegExp
