import tolean.TypeScript.Spec.String

/-!
Ordered, greedy matching, following ECMA-262 §22.2.2, with the flags `g`,
`i`, `m`, `s`, `u` and `y`, but not `u` together with `i`. Positions count
UTF-16 code units. With `u`, a character is a code point: a surrogate pair
is one character and a lone surrogate is a character of its own, and every
position that the matcher reaches lies between two characters. A continuation decides whether the part after a candidate match
succeeds, so an alternative can backtrack when it fails.
-/
namespace tolean.TypeScript.JSRegExp

structure State (length : Nat) where
  pos : Fin (length + 1)
  captures : List (Option (Nat × Nat)) := []

abbrev Continuation (length : Nat) := State length → Option (State length)
abbrev Matcher (length : Nat) := State length → Continuation length → Option (State length)

/-- RepeatMatcher (§22.2.2.3.1). An empty iteration can decrease a positive
minimum. Once the minimum is zero, an iteration must advance. The extra
backwards guard makes this helper total even for an arbitrary atom.
`repeat_spec_step` proves that the guard has no effect on forward atoms. -/
def repeatMatch {length : Nat} (atom : Matcher length)
    (clear : State length → State length) (minimum : Nat) (maximum : Option Nat)
    (s : State length) (k : Continuation length) : Option (State length) :=
  if maximum == some 0 then
    if minimum == 0 then k s else none
  else
    let more := atom (clear s) fun next =>
      if hback : next.pos.val < s.pos.val then none
      else if hempty : minimum = 0 ∧ next.pos.val = s.pos.val then none
      else repeatMatch atom clear (minimum - 1) (maximum.map (· - 1)) next k
    more.orElse fun _ => if minimum == 0 then k s else none
termination_by minimum + (length - s.pos.val)
decreasing_by omega

/-- Patterns after their character escapes have been decoded. Captures have
zero-based indices in opening-parenthesis order. A non-capturing group needs
no node: its body has the group's meaning. -/
inductive Pattern where
  | empty
  | unit (value : UInt16)
  | charClass (negated : Bool) (ranges : List (UInt16 × UInt16))
  | dot
  | beginInput
  | endInput
  | seq (left right : Pattern)
  | alt (left right : Pattern)
  | capture (index : Nat) (body : Pattern)
  | repeat (body : Pattern) (minimum : Nat) (maximum : Option Nat)
  /-- One character with the code point `value`. The parser builds it only
  with `u`, where a character can be past U+FFFF. -/
  | char (value : Nat)
  /-- A character class over code points, from the parser only with `u`. -/
  | chars (negated : Bool) (ranges : List (Nat × Nat))
deriving Repr, Inhabited, BEq, DecidableEq

/-- The flags of a literal that the model has: `g` (global), `i`
(ignoreCase), `m` (multiline), `s` (dotAll) and `y` (sticky), as
RegExpInitialize reads them (ES2024 §22.2.3.1). -/
structure Flags where
  global : Bool := false
  ignoreCase : Bool := false
  multiline : Bool := false
  dotAll : Bool := false
  sticky : Bool := false
  /-- `u` (unicode): the pattern is read as code points and matches whole
  code points (§22.2.2 with UnicodeMode, ES2015). -/
  unicode : Bool := false
deriving Repr, Inhabited, BEq, DecidableEq

/-- With `g` or `y`, `test` and `exec` read `lastIndex` and write it back
(§22.2.7.2), so a second call on the same object can give another answer. -/
@[simp] def Flags.stateful (f : Flags) : Bool := f.global || f.sticky

/-- A compiled literal. The subset never reads `lastIndex` after a match or
observes identity. A literal with `g` or `y` appears only where it is a
fresh object whose `lastIndex` is 0: the receiver of `test` and the
pattern of `replace`, which with `g` also sets it to 0 (§22.2.6.11,
step 8). -/
structure Regex where
  pattern : Pattern
  captureCount : Nat
  flags : Flags
deriving Repr, Inhabited, BEq, DecidableEq

def Pattern.captureIndices : Pattern → List Nat
  | .seq a b | .alt a b => a.captureIndices ++ b.captureIndices
  | .capture i p => i :: p.captureIndices
  | .repeat p _ _ => p.captureIndices
  | _ => []

/-- RepeatMatcher clears the captures inside its atom before each iteration.
It does not retain a capture from an earlier iteration that a later one
does not participate in. -/
def clearCaptures {length : Nat} (indices : List Nat) (s : State length) : State length :=
  { s with captures := s.captures.mapIdx fun i c => if indices.contains i then none else c }

def one (input : JSString) (accept : UInt16 → Bool) : Matcher input.units.length :=
  fun s k =>
    if h : s.pos.val < input.units.length then
      if accept input.units[s.pos.val] then
        k { s with pos := ⟨s.pos.val + 1, by omega⟩ }
      else none
    else none

/-- The four LineTerminator code units (§12.3). -/
def isLineTerminator (u : UInt16) : Bool :=
  u == 10 || u == 13 || u == 0x2028 || u == 0x2029

/-- Whether the code unit at `index` exists and is a line terminator. -/
def lineTerminatorAt (input : JSString) (index : Nat) : Bool :=
  match input.units[index]? with
  | some u => isLineTerminator u
  | none => false

/-- Every code unit and class bound of the pattern is ASCII. -/
def Pattern.ascii : Pattern → Bool
  | .unit u => u.toNat < 128
  | .charClass _ ranges => ranges.all fun (lo, hi) => lo.toNat < 128 && hi.toNat < 128
  | .seq a b | .alt a b => a.ascii && b.ascii
  | .capture _ p | .repeat p _ _ => p.ascii
  | .char c => c < 128
  | .chars _ ranges => ranges.all fun (lo, hi) => lo < 128 && hi < 128
  | .empty | .dot | .beginInput | .endInput => true

/-- Canonicalize (§22.2.2.7.3) without `u`, for a comparison in which one
side is an ASCII code unit of the pattern. The full abstract operation
uppercases with the Unicode case tables of the engine, but its step 7 keeps
`ch` when `ch` is at least 128 and its uppercase is below 128. So a unit
below 128 canonicalizes to its ASCII uppercase, and a unit from 128 up to a
unit from 128 up. Comparing such a unit with an ASCII one fails either way,
so leaving it unchanged gives the same comparison on every Unicode version.
The model therefore has `i` only on patterns that `Pattern.ascii` accepts. -/
def canonicalize (ignoreCase : Bool) (u : UInt16) : UInt16 :=
  if ignoreCase && 97 ≤ u && u ≤ 122 then u - 32 else u

/-- CharacterSetMatcher (§22.2.2.7.4) on a list of ranges: some member `a`
has Canonicalize(a) = Canonicalize(ch). -/
def inRanges (ignoreCase : Bool) (ranges : List (UInt16 × UInt16)) (u : UInt16) : Bool :=
  if ignoreCase then
    ranges.any fun (lo, hi) =>
      (List.range' lo.toNat (hi.toNat + 1 - lo.toNat)).any fun a =>
        canonicalize true a.toUInt16 == canonicalize true u
  else ranges.any fun (lo, hi) => lo ≤ u && u ≤ hi

/-- A lead (high) surrogate code unit. -/
def isLead (u : UInt16) : Bool := 0xD800 ≤ u && u ≤ 0xDBFF

/-- A trail (low) surrogate code unit. -/
def isTrail (u : UInt16) : Bool := 0xDC00 ≤ u && u ≤ 0xDFFF

/-- UTF16SurrogatePairToCodePoint (§11.1.3). -/
def pairCodePoint (lead trail : UInt16) : Nat :=
  (lead.toNat - 0xD800) * 0x400 + (trail.toNat - 0xDC00) + 0x10000

/-- Like `one`, but on the character at the position with `u`: CodePointAt
(§11.1.4) reads a lead surrogate followed by a trail surrogate as one code
point of two code units, and any other code unit, a lone surrogate too, as
itself. -/
def oneCode (input : JSString) (accept : Nat → Bool) : Matcher input.units.length :=
  fun s k =>
    if h : s.pos.val < input.units.length then
      let u := input.units[s.pos.val]
      let single := fun (_ : Unit) =>
        if accept u.toNat then k { s with pos := ⟨s.pos.val + 1, by omega⟩ } else none
      if h2 : s.pos.val + 1 < input.units.length then
        let t := input.units[s.pos.val + 1]
        if isLead u && isTrail t then
          if accept (pairCodePoint u t) then k { s with pos := ⟨s.pos.val + 2, by omega⟩ }
          else none
        else single ()
      else single ()
    else none

/-- A character of the input: a code point with `u`, a code unit without. -/
def oneChar (unicode : Bool) (input : JSString) (accept : Nat → Bool) : Matcher input.units.length :=
  if unicode then oneCode input accept else one input fun u => accept u.toNat

/-- CharacterSetMatcher (§22.2.2.7.4) on code point ranges, without `i`. -/
def inCodeRanges (ranges : List (Nat × Nat)) (c : Nat) : Bool :=
  ranges.any fun (lo, hi) => lo ≤ c && c ≤ hi

/-- CompilePattern's continuation-passing semantics for the subset. With
`m`, `^` and `$` also hold next to a line terminator (§22.2.2.6). With
`s`, dot matches every code unit; without it, dot excludes the four
line terminators (§22.2.2.7). With `i`, characters compare after
`canonicalize` (§22.2.2.7.3). With `u`, dot and the nodes `char` and
`chars` read whole code points (§22.2.2.7). The literal reader never sets
`i` together with `u`, so these nodes compare code points exactly; `unit`
and `charClass` come only from a pattern without `u`. -/
def compile (flags : Flags) (input : JSString) : Pattern → Matcher input.units.length
  | .empty => fun s k => k s
  | .unit u => one input fun c => canonicalize flags.ignoreCase c == canonicalize flags.ignoreCase u
  | .charClass negated ranges =>
    one input fun u => inRanges flags.ignoreCase ranges u != negated
  | .dot =>
    if flags.unicode then oneCode input fun c => flags.dotAll || !(c < 65536 && isLineTerminator c.toUInt16)
    else one input fun u => flags.dotAll || !isLineTerminator u
  | .char c => oneChar flags.unicode input (· == c)
  | .chars negated ranges => oneChar flags.unicode input fun c => inCodeRanges ranges c != negated
  | .beginInput => fun s k =>
    if s.pos.val == 0 || (flags.multiline && lineTerminatorAt input (s.pos.val - 1)) then k s
    else none
  | .endInput => fun s k =>
    if s.pos.val == input.units.length || (flags.multiline && lineTerminatorAt input s.pos.val) then k s
    else none
  | .seq a b => fun s k => compile flags input a s (fun next => compile flags input b next k)
  | .alt a b => fun s k => (compile flags input a s k).orElse fun _ => compile flags input b s k
  | .capture i p => fun s k =>
    compile flags input p s fun next =>
      k { next with captures := next.captures.set i (some (s.pos.val, next.pos.val)) }
  | .repeat p minimum maximum =>
    repeatMatch (compile flags input p) (clearCaptures p.captureIndices) minimum maximum

/-- Whether `index` falls between the two code units of a surrogate pair.
With `u`, AdvanceStringIndex (§22.2.7.3) steps over such a position. -/
def insidePair (input : JSString) (index : Nat) : Bool :=
  match input.units[index - 1]?, input.units[index]? with
  | some a, some b => 0 < index && isLead a && isTrail b
  | _, _ => false

/-- Search starting positions in order from `start`, including the end of
the input, as RegExpBuiltinExec does from `lastIndex` (§22.2.7.2). Past the
end, it finds nothing. With `y`, only `start` itself is tried, because the loop of
step 13 fails on the first failed match. With `u`, the loop advances by code
points, so from a `start` outside a pair it skips each position inside one.
The subset's `start` is 0 or the end of a match, or one character past an
empty match, so it is never inside a pair. The caller supplies one capture slot for each
capturing group. -/
def searchFrom (flags : Flags) (input : JSString) (p : Pattern) (captureCount : Nat) (start : Nat) :
    Option (Nat × State input.units.length) :=
  (List.finRange (input.units.length + 1)).findSome? fun i =>
    if i.val < start || (flags.sticky && start < i.val) || (flags.unicode && insidePair input i.val) then none else
    let s : State input.units.length := ⟨i, List.replicate captureCount none⟩
    (compile flags input p s some).map (i.val, ·)

def search (flags : Flags) (input : JSString) (p : Pattern) (captureCount : Nat) :
    Option (Nat × State input.units.length) :=
  searchFrom flags input p captureCount 0

/-- RegExp.prototype.test (§22.2.6.16) from `lastIndex` 0: on a literal
without `g` and `y`, or on a fresh literal. With `g` it searches from 0
as without it, and with `y` it tries only position 0. Captures cannot affect success in the fragment
without backreferences. -/
def test (flags : Flags) (input : JSString) (p : Pattern) : Bool :=
  (search flags input p 0).isSome

def Regex.test (r : Regex) (input : JSString) : Bool :=
  JSRegExp.test r.flags input r.pattern

/-- The code units of capture `index`, counted from one, when GetSubstitution
names an existing capture. A capture that did not participate gives the
empty string. -/
def captureUnits (input : List UInt16) (captures : List (Option (Nat × Nat)))
    (index : Nat) : Option (List UInt16) :=
  if 1 ≤ index ∧ index ≤ captures.length then
    some (match captures[index - 1]? with
      | some (some (a, b)) => (input.drop a).take (b - a)
      | _ => [])
  else none

def isDigitUnit (u : UInt16) : Bool := 48 ≤ u && u ≤ 57

/-- GetSubstitution (ES2024 §22.1.3.19.1) for a pattern without named groups,
on UTF-16 code units. The match covers `position` to `matchEnd` of `input`.
`$<` and every `$` that starts no reference stay literal. A two-digit
reference whose index exceeds the capture count falls back to one digit. -/
def getSubstitution (input : List UInt16) (position matchEnd : Nat)
    (captures : List (Option (Nat × Nat))) : List UInt16 → List UInt16
  | [] => []
  | 36 :: 36 :: rest => 36 :: getSubstitution input position matchEnd captures rest
  | 36 :: 96 :: rest => input.take position ++ getSubstitution input position matchEnd captures rest
  | 36 :: 38 :: rest =>
    (input.drop position).take (matchEnd - position) ++
      getSubstitution input position matchEnd captures rest
  | 36 :: 39 :: rest => input.drop matchEnd ++ getSubstitution input position matchEnd captures rest
  | 36 :: d :: rest =>
    if isDigitUnit d then
      let one := (d - 48).toNat
      let single := match captureUnits input captures one with
        | some c => c ++ getSubstitution input position matchEnd captures rest
        | none => 36 :: getSubstitution input position matchEnd captures (d :: rest)
      match rest with
      | e :: more =>
        if isDigitUnit e then
          let two := one * 10 + (e - 48).toNat
          if two ≤ captures.length then
            match captureUnits input captures two with
            | some c => c ++ getSubstitution input position matchEnd captures more
            | none => 36 :: d :: e :: getSubstitution input position matchEnd captures more
          else single
        else single
      | [] => single
    else 36 :: getSubstitution input position matchEnd captures (d :: rest)
  | u :: rest => u :: getSubstitution input position matchEnd captures rest
termination_by l => l.length

/-- `lastIndex` after a match from `position` to `matchEnd`: its end, or one
past it when the match is empty. -/
def advance (position matchEnd : Nat) : Nat :=
  if matchEnd = position then matchEnd + 1 else matchEnd

theorem advance_le (position matchEnd : Nat) : advance position matchEnd ≤ matchEnd + 1 := by
  unfold advance; split <;> omega

/-- AdvanceStringIndex (§22.2.7.3) with `u` past an empty match: by the two
code units of a surrogate pair at `matchEnd`, otherwise by one. -/
def advanceUnicode (input : JSString) (position matchEnd : Nat) : Nat :=
  if matchEnd = position then
    match input.units[matchEnd]?, input.units[matchEnd + 1]? with
    | some a, some b => if isLead a && isTrail b then matchEnd + 2 else matchEnd + 1
    | _, _ => matchEnd + 1
  else matchEnd

theorem advanceUnicode_le (input : JSString) (position matchEnd : Nat)
    (h : matchEnd ≤ input.units.length) :
    advanceUnicode input position matchEnd ≤ input.units.length + 1 := by
  unfold advanceUnicode
  split
  · split
    · rename_i hb
      have := (List.getElem?_eq_some_iff.mp hb).1
      split <;> omega
    · omega
  · omega

/-- The next `lastIndex` after a match from `position` to `matchEnd`:
`advanceUnicode` with `u`, `advance` without. -/
def advanceIn (unicode : Bool) (input : JSString) (position matchEnd : Nat) : Nat :=
  if unicode then advanceUnicode input position matchEnd else advance position matchEnd

theorem advanceIn_le (unicode : Bool) (input : JSString) (position matchEnd : Nat)
    (h : matchEnd ≤ input.units.length) :
    advanceIn unicode input position matchEnd ≤ input.units.length + 1 := by
  unfold advanceIn
  split
  · exact advanceUnicode_le input position matchEnd h
  · have := advance_le position matchEnd; omega

/-- The matches of the loop that RegExp.prototype[@@match] (§22.2.6.8) and
RegExp.prototype[@@replace] (§22.2.6.11) run with `g`, from `lastIndex`
`start`, each as its start and its final state. After a match, `lastIndex`
is its end, or one character past it when it is empty: by one code unit
without `u` and one code point with it (AdvanceStringIndex, §22.2.7.3, as
`advanceIn`). With `y`, `searchFrom` tries only `lastIndex`, so the loop
stops at the first failure, as RegExpBuiltinExec does (§22.2.7.2). Each
match starts at or after `start`, so the guard `start < next` always holds
on a match; it makes the recursion total. -/
def matchesFrom (r : Regex) (input : JSString) (start : Nat) : List (Nat × State input.units.length) :=
  match searchFrom r.flags input r.pattern r.captureCount start with
  | none => []
  | some (position, state) =>
    (position, state) ::
      (if _h : start < advanceIn r.flags.unicode input position state.pos.val then
        matchesFrom r input (advanceIn r.flags.unicode input position state.pos.val)
       else [])
termination_by input.units.length + 2 - start
decreasing_by
  have hp := state.pos.isLt
  have ha := advanceIn_le r.flags.unicode input position state.pos.val (by omega)
  omega

/-- The matches that `match`, `replace` and `replaceAll` use, from
`lastIndex` 0: every match of the loop with `g`, which sets `lastIndex` to 0
first (§22.2.6.8 step 6, §22.2.6.11 step 8), and otherwise the one match of
RegExpExec, if any. The subset admits `g` and `y` only on a fresh literal,
whose `lastIndex` is 0. -/
def Regex.matches (r : Regex) (input : JSString) : List (Nat × State input.units.length) :=
  if r.flags.global then matchesFrom r input 0
  else (searchFrom r.flags input r.pattern r.captureCount 0).toList

/-- The replaced text from `last` (nextSourcePosition), given the matches
after it in order: the input between the matches, each match replaced by
GetSubstitution (§22.1.3.19.1) of the template, as steps 14 and 15 of
RegExp.prototype[@@replace] (§22.2.6.11) accumulate it. -/
def substitute (input replacement : JSString) (last : Nat) :
    List (Nat × State input.units.length) → List UInt16
  | [] => input.units.drop last
  | (position, state) :: rest =>
    (input.units.drop last).take (position - last) ++
      getSubstitution input.units position state.pos.val state.captures replacement.units ++
      substitute input replacement state.pos.val rest

/-- String.prototype.replace and replaceAll with a regular expression
(§22.1.3.19 and §22.1.3.20), which call RegExp.prototype[@@replace]
(§22.2.6.11): with `g` every match is replaced, without it the first. -/
def Regex.replace (r : Regex) (input replacement : JSString) : JSString :=
  ⟨substitute input replacement 0 (r.matches input)⟩

/-- The text of the input from `a` to `b`. -/
def slice (input : JSString) (a b : Nat) : JSString :=
  ⟨(input.units.drop a).take (b - a)⟩

/-- String.prototype.match with a regular expression (§22.1.3.13), which
calls RegExp.prototype[@@match] (§22.2.6.8). Without `g` it is RegExpExec:
`none` (null) when nothing matches, and otherwise the array that
RegExpBuiltinExec builds (§22.2.7.2 steps 22 to 34), the matched text and
then each capture, `none` (undefined) for a capture that did not take
part. With `g` it is `none` when nothing matches, and otherwise the matched
text of every match. The subset leaves out the properties `index`, `input`
and `groups` of the array. -/
def Regex.stringMatch (r : Regex) (input : JSString) : Option (List (Option JSString)) :=
  match r.matches input with
  | [] => none
  | (position, state) :: rest =>
    if r.flags.global then
      some (((position, state) :: rest).map fun (p, s) => some (slice input p s.pos.val))
    else
      some (some (slice input position state.pos.val) ::
        state.captures.map (·.map fun (a, b) => slice input a b))

/-- The matcher invokes its continuation only at positions at or after the
start. The continuation itself may return any state, so a claim about only
the final position would not express this property. -/
def Forward {length : Nat} (m : Matcher length) : Prop :=
  ∀ s k₁ k₂, (∀ next, s.pos.val ≤ next.pos.val → k₁ next = k₂ next) →
    m s k₁ = m s k₂

theorem one_forward (input : JSString) (accept : UInt16 → Bool) :
    Forward (one input accept) := by
  intro s k₁ k₂ h
  unfold one
  split
  · split
    · apply h
      change s.pos.val ≤ s.pos.val + 1
      omega
    · rfl
  · rfl

theorem oneCode_forward (input : JSString) (accept : Nat → Bool) :
    Forward (oneCode input accept) := by
  intro s k₁ k₂ h
  unfold oneCode
  simp only
  split
  · split
    · split
      · split
        · apply h; change s.pos.val ≤ s.pos.val + 2; omega
        · rfl
      · split
        · apply h; change s.pos.val ≤ s.pos.val + 1; omega
        · rfl
    · split
      · apply h; change s.pos.val ≤ s.pos.val + 1; omega
      · rfl
  · rfl

theorem oneChar_forward (unicode : Bool) (input : JSString) (accept : Nat → Bool) :
    Forward (oneChar unicode input accept) := by
  unfold oneChar
  split
  · exact oneCode_forward input accept
  · exact one_forward input _

theorem repeat_forward {length : Nat} (atom : Matcher length)
    (clear : State length → State length) (hc : ∀ s, (clear s).pos = s.pos)
    (ha : Forward atom) (minimum : Nat) (maximum : Option Nat)
    (s : State length) (k₁ k₂ : Continuation length)
    (hk : ∀ next, s.pos.val ≤ next.pos.val → k₁ next = k₂ next) :
    repeatMatch atom clear minimum maximum s k₁ =
      repeatMatch atom clear minimum maximum s k₂ := by
  rw [repeatMatch, repeatMatch]
  split
  · split <;> first | exact hk s (Nat.le_refl _) | rfl
  · dsimp only
    congr 1
    · apply ha
      intro next hn
      split
      · rfl
      · split
        · rfl
        · apply repeat_forward atom clear hc ha
          intro final hf
          apply hk
          rw [hc] at hn
          exact Nat.le_trans hn hf
    · funext _
      split
      · exact hk s (Nat.le_refl _)
      · rfl
termination_by minimum + (length - s.pos.val)
decreasing_by omega

theorem compile_forward (flags : Flags) (input : JSString) (p : Pattern) :
    Forward (compile flags input p) := by
  induction p with
  | empty =>
    intro s k₁ k₂ hk
    exact hk s (Nat.le_refl _)
  | unit u => exact one_forward input _
  | charClass negated ranges => exact one_forward input _
  | dot =>
    simp only [compile]
    split
    · exact oneCode_forward input _
    · exact one_forward input _
  | char c => exact oneChar_forward _ input _
  | chars negated ranges => exact oneChar_forward _ input _
  | beginInput =>
    intro s k₁ k₂ hk
    simp only [compile]
    split
    · exact hk s (Nat.le_refl _)
    · rfl
  | endInput =>
    intro s k₁ k₂ hk
    simp only [compile]
    split
    · exact hk s (Nat.le_refl _)
    · rfl
  | seq a b ha hb =>
    intro s k₁ k₂ hk
    apply ha
    intro next hn
    apply hb
    intro final hf
    exact hk final (Nat.le_trans hn hf)
  | alt a b ha hb =>
    intro s k₁ k₂ hk
    simp only [compile]
    rw [ha s k₁ k₂ hk, hb s k₁ k₂ hk]
  | capture i p hp =>
    intro s k₁ k₂ hk
    apply hp
    intro next hn
    exact hk _ hn
  | «repeat» p minimum maximum hp =>
    intro s k₁ k₂ hk
    exact repeat_forward _ (clearCaptures p.captureIndices) (fun _ => rfl) hp minimum maximum s k₁ k₂ hk

/-- The termination guard is observationally absent for a forward atom.
The right side is RepeatMatcher's greedy step with its empty-match check. -/
theorem repeat_spec_step {length : Nat} (atom : Matcher length)
    (clear : State length → State length) (hc : ∀ s, (clear s).pos = s.pos)
    (ha : Forward atom) (minimum : Nat) (maximum : Option Nat)
    (s : State length) (k : Continuation length) :
    repeatMatch atom clear minimum maximum s k =
      if maximum == some 0 then
        if minimum == 0 then k s else none
      else
        (atom (clear s) fun next =>
          if minimum = 0 ∧ next.pos.val = s.pos.val then none
          else repeatMatch atom clear (minimum - 1) (maximum.map (· - 1)) next k).orElse
          (fun _ => if minimum == 0 then k s else none) := by
  rw [repeatMatch]
  split
  · rfl
  · dsimp only
    congr 1
    apply ha
    intro next hn
    rw [hc] at hn
    simp only [show ¬next.pos.val < s.pos.val by omega, dite_false]
    split <;> simp_all

end tolean.TypeScript.JSRegExp
