import tolean.TypeScript.Spec.RegExp
import tolean.TypeScript.Edition

/-!
The Pattern grammar of ECMA-262 §22.2.1, restricted to the constructs
represented by `JSRegExp.Pattern`, without and with UnicodeMode (the flag
`u`). The TypeScript literal reader keeps escapes intact, and this parser
interprets them over UTF-16 code units, or over code points with `u`.
-/
namespace tolean.TypeScript.Syntax.RegExp
open JSRegExp

structure Cursor where
  rest : List Nat
  captures : Nat := 0
deriving Inhabited

/-- A class atom as code points (code units without `u`): its ranges, and
its one character when it is a single character that can bound a range. -/
structure ClassAtom where
  ranges : List (Nat × Nat)
  single : Option Nat := none

def singleton (u : Nat) : ClassAtom := ⟨[(u, u)], some u⟩
def digit (u : Nat) : Bool := 48 ≤ u && u ≤ 57
def hex (u : Nat) : Option Nat :=
  if digit u then some (u - 48)
  else if 65 ≤ u && u ≤ 70 then some (u - 55)
  else if 97 ≤ u && u ≤ 102 then some (u - 87)
  else none

def readHex : Nat → List Nat → Nat → Except String (Nat × List Nat)
  | 0, rest, value => .ok (value, rest)
  | n + 1, c :: cs, value =>
    match hex c with
    | some d => readHex n cs (16 * value + d)
    | none => .error "invalid hexadecimal regular expression escape"
  | _ + 1, [], _ => .error "incomplete hexadecimal regular expression escape"

/-- The hexadecimal digits of `\u{…}` up to its `}`, with `u` (CodePoint,
§22.2.1). The value must be at most 0x10FFFF, with any number of leading
zeros. The digits are bounded by the input, which `fuel` is. -/
def readBraced : Nat → List Nat → Nat → Bool → Except String (Nat × List Nat)
  | 0, _, _, _ => .error "regular expression parser exhausted its budget"
  | fuel + 1, c :: cs, value, any =>
    if c == 125 then
      if any then .ok (value, cs) else .error "invalid regular expression escape '\\u{}'"
    else match hex c with
      | some d =>
        if 16 * value + d > 0x10FFFF then .error "a regular expression escape '\\u{…}' is past U+10FFFF"
        else readBraced fuel cs (16 * value + d) true
      | none => .error "invalid hexadecimal regular expression escape"
  | _ + 1, [], _, _ => .error "unterminated regular expression escape '\\u{…}'"

/-- Complement sorted, disjoint intervals up to `top`, the last code unit
(65535) or, with `u`, the last code point (0x10FFFF). Only the fixed
classes below call this helper; arbitrary user classes use the model's
negation. -/
def complement (top : Nat) (lo : Nat) : List (Nat × Nat) → List (Nat × Nat)
  | [] => if lo ≤ top then [(lo, top)] else []
  | (a, b) :: rest =>
    (if lo < a then [(lo, a - 1)] else []) ++ complement top (b + 1) rest

/-- WhiteSpace and LineTerminator. ES2015 uses Unicode 5.1, in which U+180E
is still a space. ES2016 and later exclude it. -/
def spaces (target : Edition) : List (Nat × Nat) :=
  [(9, 13), (32, 32), (160, 160), (5760, 5760)] ++
    (if target == .es2015 then [(6158, 6158)] else []) ++
    [(8192, 8202), (8232, 8233), (8239, 8239), (8287, 8287),
     (12288, 12288), (65279, 65279)]

/-- The escape after a backslash. With `u` (`unicode`), the grammar is the
one with UnicodeMode (§22.2.1): `\u{…}` names any code point, `\uLLLL\uTTTT`
with a lead and a trail surrogate is one code point, an identity escape is
only a SyntaxCharacter or `/` (and `-` in a class), and `\D`, `\S` and `\W`
take every code point outside their sets. Property escapes stay refused. -/
def escape (target : Edition) (unicode inClass : Bool) (rest : List Nat) :
    Except String (ClassAtom × List Nat) := do
  let c :: cs := rest | throw "unterminated regular expression escape"
  let top := if unicode then 0x10FFFF else 65535
  if c == 100 || c == 68 then
    let ranges := [(48, 57)]
    return (⟨if c == 68 then complement top 0 ranges else ranges, none⟩, cs)
  if c == 119 || c == 87 then
    let ranges := [(48, 57), (65, 90), (95, 95), (97, 122)]
    return (⟨if c == 87 then complement top 0 ranges else ranges, none⟩, cs)
  if c == 115 || c == 83 then
    let ranges := spaces target
    return (⟨if c == 83 then complement top 0 ranges else ranges, none⟩, cs)
  if unicode && c == 117 && cs.head? == some 123 then
    let (value, after) ← readBraced (cs.length + 1) cs.tail 0 false
    return (singleton value, after)
  if c == 120 || c == 117 then
    let (value, after) ← readHex (if c == 120 then 2 else 4) cs 0
    if unicode && c == 117 && 0xD800 ≤ value && value ≤ 0xDBFF then
      match after with
      | 92 :: 117 :: more =>
        match readHex 4 more 0 with
        | .ok (trail, final) =>
          if 0xDC00 ≤ trail && trail ≤ 0xDFFF then
            return (singleton ((value - 0xD800) * 0x400 + (trail - 0xDC00) + 0x10000), final)
          else return (singleton value, after)
        | .error _ => return (singleton value, after)
      | _ => return (singleton value, after)
    return (singleton value, after)
  if c == 48 then
    if cs.head?.any digit then throw "legacy octal regular expression escapes are not supported"
    return (singleton 0, cs)
  if digit c then throw "regular expression backreferences are not supported"
  if c == 98 then
    if inClass then return (singleton 8, cs)
    throw "word-boundary assertions are not supported"
  if c == 110 then return (singleton 10, cs)
  if c == 114 then return (singleton 13, cs)
  if c == 116 then return (singleton 9, cs)
  if c == 102 then return (singleton 12, cs)
  if c == 118 then return (singleton 11, cs)
  if ([94, 36, 92, 46, 42, 43, 63, 40, 41, 91, 93, 123, 125, 124, 47] : List Nat).contains c then
    return (singleton c, cs)
  if c == 45 then
    if !unicode || inClass then return (singleton c, cs)
    throw "with the regular expression flag 'u', '\\-' is an escape only in a character class"
  if unicode && (c == 112 || c == 80) then
    throw "Unicode property escapes '\\p{…}' and '\\P{…}' are not supported, because their sets follow the Unicode version of the engine"
  if unicode then throw "with the regular expression flag 'u', this escape is a syntax error or not supported"
  throw "unsupported regular expression escape"

def classAtom (target : Edition) (unicode : Bool) (rest : List Nat) :
    Except String (ClassAtom × List Nat) := do
  let c :: cs := rest | throw "unterminated regular expression character class"
  if c == 92 then escape target unicode true cs else return (singleton c, cs)

def readClass (target : Edition) (unicode : Bool) : Nat → List Nat → List (Nat × Nat) →
    Except String (List (Nat × Nat) × List Nat)
  | 0, _, _ => .error "regular expression parser exhausted its budget"
  | fuel + 1, rest, ranges => do
    let c :: cs := rest | throw "unterminated regular expression character class"
    if c == 93 then return (ranges, cs)
    let (a, after) ← classAtom target unicode rest
    match after with
    | 45 :: endChar :: afterDash =>
      if endChar == 93 then readClass target unicode fuel after (ranges ++ a.ranges)
      else
        let (b, afterRange) ← classAtom target unicode (endChar :: afterDash)
        let some lo := a.single | throw "a character-class range needs literal endpoints"
        let some hi := b.single | throw "a character-class range needs literal endpoints"
        if lo > hi then throw "a character-class range is out of order"
        readClass target unicode fuel afterRange (ranges ++ [(lo, hi)])
    | _ => readClass target unicode fuel after (ranges ++ a.ranges)

def decimal : List Nat → Nat → Nat × List Nat
  | [], n => (n, [])
  | c :: cs, n => if digit c then decimal cs (10 * n + c - 48) else (n, c :: cs)

def bound (rest : List Nat) : Except String (Nat × List Nat) :=
  if rest.head?.any digit then .ok (decimal rest 0)
  else .error "a repetition bound needs decimal digits"

def quantify (p : Pattern) (allowed : Bool) (s : Cursor) : Except String (Pattern × Cursor) := do
  let some c := s.rest.head? | return (p, s)
  if !([42, 43, 63, 123] : List Nat).contains c then return (p, s)
  if !allowed then throw "regular expression assertions cannot be quantified"
  let (minimum, maximum, after) ←
    if c == 42 then pure (0, none, s.rest.tail)
    else if c == 43 then pure (1, none, s.rest.tail)
    else if c == 63 then pure (0, some 1, s.rest.tail)
    else do
      let (minimum, afterMin) ← bound s.rest.tail
      match afterMin with
      | 125 :: rest => pure (minimum, some minimum, rest)
      | 44 :: 125 :: rest => pure (minimum, none, rest)
      | 44 :: rest =>
        let (maximum, afterMax) ← bound rest
        let 125 :: rest := afterMax | throw "unterminated regular expression quantifier"
        if maximum < minimum then throw "a repetition maximum is smaller than its minimum"
        pure (minimum, some maximum, rest)
      | _ => throw "invalid regular expression quantifier"
  if after.head? == some 63 then throw "lazy regular expression quantifiers are not supported"
  return (.repeat p minimum maximum, { s with rest := after })

/-- A class node: over code points with `u`, over code units without. -/
def classNode (unicode negated : Bool) (ranges : List (Nat × Nat)) : Pattern :=
  if unicode then .chars negated ranges
  else .charClass negated (ranges.map fun (lo, hi) => (lo.toUInt16, hi.toUInt16))

/-- A character node: a code point with `u`, a code unit without. -/
def charNode (unicode : Bool) (c : Nat) : Pattern :=
  if unicode then .char c else .unit c.toUInt16

mutual
def alternatives (target : Edition) (unicode : Bool) : Nat → Cursor → Except String (Pattern × Cursor)
  | 0, _ => .error "regular expression parser exhausted its budget"
  | fuel + 1, s => do
    let (left, after) ← sequence target unicode fuel .empty s
    if after.rest.head? == some 124 then
      let (right, final) ← alternatives target unicode fuel { after with rest := after.rest.tail }
      return (.alt left right, final)
    return (left, after)

def sequence (target : Edition) (unicode : Bool) : Nat → Pattern → Cursor → Except String (Pattern × Cursor)
  | 0, _, _ => .error "regular expression parser exhausted its budget"
  | fuel + 1, acc, s => do
    if s.rest.isEmpty || s.rest.head? == some 124 || s.rest.head? == some 41 then return (acc, s)
    let (p, quantifiable, after) ← atom target unicode fuel s
    let (p, after) ← quantify p quantifiable after
    sequence target unicode fuel (.seq acc p) after

def atom (target : Edition) (unicode : Bool) : Nat → Cursor → Except String (Pattern × Bool × Cursor)
  | 0, _ => .error "regular expression parser exhausted its budget"
  | fuel + 1, s => do
    let c :: cs := s.rest | throw "expected a regular expression atom"
    if c == 40 then
      let (capturing, rest) ←
        if cs.head? == some 63 then
          match cs with
          | 63 :: 58 :: rest => pure (false, rest)
          | _ => throw "lookaround and named regular expression groups are not supported"
        else pure (true, cs)
      let (p, after) ← alternatives target unicode fuel
        ⟨rest, s.captures + if capturing then 1 else 0⟩
      let 41 :: rest := after.rest | throw "unterminated regular expression group"
      return (if capturing then .capture s.captures p else p, true, { after with rest })
    if c == 91 then
      let negated := cs.head? == some 94
      let (ranges, rest) ← readClass target unicode fuel (if negated then cs.tail else cs) []
      return (classNode unicode negated ranges, true, { s with rest })
    if c == 92 then
      let (a, rest) ← escape target unicode false cs
      return (classNode unicode false a.ranges, true, { s with rest })
    if c == 46 then return (.dot, true, { s with rest := cs })
    if c == 94 then return (.beginInput, false, { s with rest := cs })
    if c == 36 then return (.endInput, false, { s with rest := cs })
    if ([42, 43, 63, 123, 125, 93] : List Nat).contains c then
      throw "unmatched regular expression delimiter or quantifier"
    if c == 10 || c == 13 || c == 0x2028 || c == 0x2029 then
      throw "line break in regular expression literal"
    return (charNode unicode c, true, { s with rest := cs })
end

/-- Parse a pattern body. Without `u`, the parser reads the source as
UTF-16 code units. With `u`, it reads code points, so that a character past
U+FFFF is one atom (§22.2.1 with UnicodeMode). Exhaustion is an explicit
refusal, never a successful parse or a failed match. -/
def parse (source : String) (target : Edition := .default) (unicode : Bool := false) :
    Except String (Pattern × Nat) := do
  let units := if unicode then source.toList.map Char.toNat
    else (JSString.ofString source).units.map UInt16.toNat
  let (p, after) ← alternatives target unicode (10 * (units.length + 1)) ⟨units, 0⟩
  if !after.rest.isEmpty then throw "unmatched regular expression closing parenthesis"
  return (p, after.captures)

/-- Whether the flag string has the flag `c`. It reads the code units, as
`parse` reads the source, so that certificates can evaluate it by `decide`;
`String.contains` does not reduce in the kernel. -/
def hasFlag (flags : String) (c : Char) : Bool :=
  (JSString.ofString flags).units.contains c.toNat.toUInt16

/-- The flags that the model has, from a flag string that the lexer has
already checked (each of g, i, m, s, u and y at most once). `u` together
with `i` stays outside: Canonicalize then uses simple case folding
(§22.2.2.7.3), whose table follows the Unicode version of the engine. -/
def flagsOf (flags : String) : Except String Flags :=
  let has := hasFlag flags
  if has 'u' && has 'i' then
    throw "the regular expression flags 'u' and 'i' together are not supported, because case folding with 'u' follows the Unicode version of the engine"
  else pure { global := has 'g', ignoreCase := has 'i', multiline := has 'm', dotAll := has 's',
              sticky := has 'y', unicode := has 'u' }

/-- A literal with its flags. With `i`, the pattern must be ASCII, so that
Canonicalize gives the same result on every Unicode version
(`JSRegExp.canonicalize`). -/
def literal (source : String) (target : Edition) (flags : String := "") : Except String Regex := do
  let f ← flagsOf flags
  let (pattern, count) ← parse source target f.unicode
  if f.ignoreCase && !pattern.ascii then
    throw "the regular expression flag 'i' needs a pattern of ASCII characters and classes; on other characters, case-insensitive matching follows the Unicode version of the engine"
  return ⟨pattern, count, f⟩

end tolean.TypeScript.Syntax.RegExp
