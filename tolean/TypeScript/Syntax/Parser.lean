import tolean.TypeScript.Syntax.Ast
import tolean.TypeScript.Syntax.Lexer
import tolean.TypeScript.Syntax.Equality
import tolean.TypeScript.Syntax.TypeArgumentFollow

/-!
The TypeScript parser: recursive descent, with precedence climbing for binary
operators and automatic semicolon insertion as in ECMAScript §12.10.

It reads a part of TypeScript and refuses everything else with a position and
a reason. Where `tsc` and JavaScript could read the same tokens two ways, it
refuses the code instead of choosing one:

- `f < A, B > (x)`: `tsc` reads type arguments, JavaScript reads comparisons.
  The parser refuses a `<` operator when a `>` follows before the end of its
  group or statement, unless a top-level expression operator rules out types first.
- `(a)` or `async(a)`, then `{`: `tsc` reads an arrow function that lacks its
  `=>`, JavaScript reads `(a); {`. The parser refuses the `{` there, and a
  `:` after `async(a)`, which `tsc` reads as a return type.
- `async(...x)`: `tsc` reads an async arrow function whose rest parameter is
  `x`, JavaScript reads a call with a spread argument. The parser refuses a
  spread as the first argument of `async(`.
- `a.` with a name on the next line that another word follows on that line,
  such as `default instanceof b`: `tsc` reads a member access that lacks its
  name, JavaScript reads `a.default instanceof b`. The parser refuses it.
- `a ?? b || c` without parentheses is a syntax error, and so is `-a ** b`.
- Declarations stand only where JavaScript allows them, `return` only in a
  function, `break` and `continue` only in a loop.
-/
namespace tolean.TypeScript.Syntax

open tolean

structure ParseState where
  /-- The tokens that are left to read. The parser reads them from the front,
  so the kernel runs it in time linear in the tokens, as it does a list. The
  last token, `eof`, stays. -/
  rest : List Token
  /-- The number of tokens in `rest`. -/
  left : Nat
  /-- The last token of the file. -/
  eof : Token
  /-- The end of the last token read: the end of the node being read. -/
  lastStop : Pos := ⟨1, 1⟩
  inFunction : Bool := false
  loopDepth : Nat := 0
  /-- Syntax newer than the target is refused. -/
  target : Edition := .default
  /-- Only failed parses set this flag, so enclosing diagnostic wrappers do
  not repeat a lookahead for the same error. -/
  arrowDefaultChecked : Bool := false
  /-- A preceding `<` or `<<` probe reached these arrow tokens. Each entry is
  `left` just after that arrow. Only the expression-arrow parser refuses
  them. The local-declaration path does not consult this list. -/
  blockArrowProbes : List Nat := []

abbrev ParseM := EStateM ParseError ParseState

namespace Parse

/-- Names that strict-mode code may not bind or read as plain variables, and
`eval` and `arguments`, which are not plain variables. -/
def refusedNames : List String :=
  ["implements", "interface", "let", "package", "private", "protected", "public",
   "static", "yield", "await", "eval", "arguments"]

def keywordTypes : List String :=
  ["any", "unknown", "number", "bigint", "boolean", "string", "symbol", "object",
   "never", "undefined"]

/-- Words that start a type operator or predicate in `tsc`, not a type name. -/
def typeOperatorWords : List String := ["keyof", "unique", "readonly", "infer", "asserts", "is"]

def peekAt (k : Nat) : ParseM Token := do
  let s ← get
  return s.rest[k]?.getD s.eof

def peek : ParseM Token := peekAt 0

def advance : ParseM Token := do
  let s ← get
  let t := s.rest.headD s.eof
  let s := match s.rest with
    | _ :: rest@(_ :: _) => { s with rest, left := s.left - 1 }
    | _ => s
  set { s with lastStop := t.span.stop }
  return t

/-- Read `count` tokens. The recursion is structural, so that a proof and the
kernel can unfold it. -/
def skip : Nat → ParseM Unit
  | 0 => pure ()
  | count + 1 => do
    discard advance
    skip count

def spanFrom (start : Pos) : ParseM Span := do
  return ⟨start, (← get).lastStop⟩

def failAt {A : Type} (t : Token) (message : String) : ParseM A :=
  throw ({ span := t.span, message } : ParseError)

/-- Fuel for the calls that start here, and for a loop: ten units for each
token left, and ten more. A loop reads at least one token in each step, and a
call nests at most a few calls deeper for each token it reads, so the parser
never uses up its fuel. With fuel, every function of the parser is total, and
the kernel can run it. -/
def budget : ParseM Nat := do
  return 10 * ((← get).left + 1)

/-- The parser used up its fuel, which `budget` rules out. -/
def outOfFuel {A : Type} : ParseM A := do
  failAt (← peek) "the parser ran out of fuel"

/-- Run `step` from `state` until it says to stop, and give the last state.
It is the parser's `repeat`, which the kernel cannot run. -/
def iterate {σ : Type} (fuel : Nat) (state : σ) (step : σ → ParseM (σ × Bool)) : ParseM σ := do
  let fuel + 1 := fuel | outOfFuel
  let (state, again) ← step state
  if again then iterate fuel state step else return state

/-- Refuse `t` unless the target edition has `f`. -/
def requireFeature (t : Token) (f : Feature) : ParseM Unit := do
  let target := (← get).target
  unless target.supports f do failAt t (f.refusal target)

def unexpected {A : Type} (t : Token) (wanted : String) : ParseM A :=
  failAt t s!"expected {wanted}, found {t.kind.describe}"

def expectPunct (symbol : String) : ParseM Token := do
  let t ← peek
  if t.isPunct symbol then advance else unexpected t s!"'{symbol}'"

/-- A name that a declaration binds, or that an expression reads. -/
def readName : ParseM String := do
  let t ← advance
  match t.kind with
  | .ident name =>
    if refusedNames.contains name then failAt t s!"'{name}' is not supported as a name"
    return name
  | _ => unexpected t "a name"

/-- A property name after `.`, or a field name: any identifier or keyword. -/
def readPropertyName : ParseM String := do
  let t ← advance
  match t.kind with
  | .ident name | .keyword name => return name
  | _ => unexpected t "a property name"

/-- The refusal of a labelled statement, and of `break` or `continue` with a
label. -/
def labelsRefused : String := "JavaScript labels are not supported"

/-- End a statement: read its `;`, or insert one where ECMAScript inserts it,
before a line break, a `}` or the end of the file. Require a written `;`
before a regex statement: otherwise its slash could continue the preceding
expression as division, rather than start a literal. -/
def endStatement : ParseM Unit := do
  let t ← peek
  if t.isPunct ";" then discard advance
  else if t.kind matches .regexp .. then
    failAt t "a semicolon is required before a regular expression statement"
  else if t.isPunct "}" || t.isEof || t.newlineBefore then return
  else if t.isPunct ":" then failAt t labelsRefused
  else unexpected t "';'"

def withLoop {A : Type} (body : ParseM A) : ParseM A := do
  modify fun s => { s with loopDepth := s.loopDepth + 1 }
  let result ← body
  modify fun s => { s with loopDepth := s.loopDepth - 1 }
  return result

/-! ### Types -/

/-- One step of a loop over the items of a block in `{ … }`: an item that
`parseItem` reads, unless the `}` comes. The statements of a block and the
fields of an interface are such items. -/
def blockStep {α : Type} (parseItem : ParseM α) (items : Array α) : ParseM (Array α × Bool) := do
  let t ← peek
  if t.isPunct "}" then return (items, false)
  if t.isEof then unexpected t "'}'"
  return (items.push (← parseItem), true)

/-- One step of the loop over type arguments: an argument, and the `,` after
it, if one comes. The loops of the parser are named, so that a proof can name
them. -/
def typeArgStep (parseArg : ParseM TypeExpr) (args : Array TypeExpr) :
    ParseM (Array TypeExpr × Bool) := do
  let args := args.push (← parseArg)
  let t ← peek
  if !t.isPunct "," then return (args, false)
  discard advance
  return (args, true)

/-- One step of the loop over the members of a union: a `|`, and the member
after it. -/
def unionStep (parseMember : ParseM TypeExpr) (members : Array TypeExpr) :
    ParseM (Array TypeExpr × Bool) := do
  let t ← peek
  if !t.isPunct "|" then return (members, false)
  discard advance
  return (members.push (← parseMember), true)

/-- One step of the loop over the `[]` of an array type that starts at
`start`. -/
def arrayStep (start : Pos) (type : TypeExpr) : ParseM (TypeExpr × Bool) := do
  let t ← peek
  -- `tsc` does not read `T` `[]` across a line break as an array type.
  if !t.isPunct "[" || t.newlineBefore then return (type, false)
  unless (← peekAt 1).isPunct "]" do
    let key ← peekAt 1
    let .string value := key.kind |
      failAt key "an indexed access type requires one literal string key"
    skip 2
    let _ ← expectPunct "]"
    return (.indexed (← spanFrom start) type value, true)
  skip 2
  return (.array (← spanFrom start) type, true)

def parseFieldWith (parseFieldType : Nat → ParseM TypeExpr) : ParseM Field := do
  let t ← peek
  let next ← peekAt 1
  -- `readonly` is a modifier only before a name on the same line.
  let readonly := t.isIdent "readonly" && !next.newlineBefore &&
    (next.isAnyIdent || (next.kind matches .keyword _ | .string _ | .number _))
  if readonly = true then discard advance
  let name ← readPropertyName
  let optional := (← peek).isPunct "?"
  if optional then discard advance
  let next ← peek
  if next.isPunct "(" || next.isPunct "<" then failAt next "method signatures are not supported"
  unless next.isPunct ":" do unexpected next "':' (interface fields must be typed)"
  discard advance
  let type ← parseFieldType (← budget)
  let next ← peek
  if next.isPunct ";" || next.isPunct "," then discard advance
  else if !(next.isPunct "}" || next.newlineBefore) then unexpected next "';' or ','"
  return { span := ← spanFrom t.span.start, readonly, name, optional, type }

/-- One step of the loop over the parameters of a function type: a name,
`:`, the type that `parseParamType` reads, and a `,` when another
parameter follows. -/
def fnParamStep (parseParamType : ParseM TypeExpr) (params : Array TypeParam) :
    ParseM (Array TypeParam × Bool) := do
  let name ← readName
  let _ ← expectPunct ":"
  let params := params.push (.param name (← parseParamType))
  let t ← peek
  if !t.isPunct "," then return (params, false)
  discard advance
  return (params, true)

/-- The parameters of a function type, up to the `)` after them. -/
def fnParams (parseParamType : ParseM TypeExpr) : ParseM (Array TypeParam) := do
  if (← peek).isPunct ")" then return #[]
  iterate (← budget) #[] (fnParamStep parseParamType)

/-- The tokens at the start of a function type: `(` and `)`, or `(`, a name
and `:`. A parenthesized type never starts this way. -/
def startsFunctionType (a b c : Token) : Bool :=
  a.isPunct "(" && (b.isPunct ")" || (b.kind matches .ident _) && c.isPunct ":")

/-- The result type of a function type starts with neither `{` nor `|`. After
`=>`, those tokens would make the type-argument scan read the arrow as the
start of a block body, so the parser asks for parentheses there instead. -/
def _root_.tolean.TypeScript.Syntax.TypeExpr.startsPlain : TypeExpr → Bool
  | .object .. => false
  | .union _ [] => false
  | .union _ [_] => false
  | .union _ (m :: _ :: _) => m.startsPlain
  | .array _ e => e.startsPlain
  | .indexed _ r _ => r.startsPlain
  | _ => true
termination_by t => sizeOf t
decreasing_by
  all_goals simp_wf
  all_goals omega

mutual

def parseType (fuel : Nat) : ParseM TypeExpr := do
  let fuel + 1 := fuel | outOfFuel
  let t ← peek
  let start := t.span.start
  if startsFunctionType t (← peekAt 1) (← peekAt 2) then
    discard advance
    let params ← fnParams (parseType fuel)
    let _ ← expectPunct ")"
    let _ ← expectPunct "=>"
    let head ← peek
    if blockArrowProbeHead (some head.kind) then
      failAt head "put the result type of a function type in parentheses when it starts with '{' or '|'"
    let result ← parseType fuel
    if !result.startsPlain then
      failAt head "put the result type of a function type in parentheses when it starts with '{' or '|'"
    return .function (← spanFrom start) params.toList result
  -- `type A = | B` is a union of one member in `tsc`.
  let leading := t.isPunct "|"
  if leading then discard advance
  let first ← parseArrayType fuel
  let members ← iterate (← budget) #[first] (unionStep (parseArrayType fuel))
  let t ← peek
  if t.isPunct "&" then failAt t "intersection types are not supported"
  if leading || members.size > 1 then return .union (← spanFrom start) members.toList
  return first

def objectTypeField (parseFieldType : Nat → ParseM TypeExpr) : ParseM TypeField := do
  let t ← peek
  if t.isPunct "[" then failAt t "mapped types and index signatures are not supported"
  if t.isPunct "(" then failAt t "call and method signatures are not supported"
  let field ← parseFieldWith parseFieldType
  return .field field.span field.readonly field.name field.optional field.type

def parseObjectType (parseFieldType : Nat → ParseM TypeExpr) (start : Pos) : ParseM TypeExpr := do
  let fields ← iterate (← budget) #[] (blockStep (objectTypeField parseFieldType))
  let _ ← expectPunct "}"
  return .object (← spanFrom start) fields.toList

def parseArrayType (fuel : Nat) : ParseM TypeExpr := do
  let fuel + 1 := fuel | outOfFuel
  let t ← peek
  let next ← peekAt 1
  -- `readonly` applies to the whole array type after it, as in `tsc`: so
  -- `readonly [A, B][]` is a readonly array of tuples. Only a tuple may follow.
  if t.isIdent "readonly" && next.isPunct "[" && !next.newlineBefore then
    discard advance
    let .tuple _ false elems ← parseArrayType fuel
      | failAt t "'readonly' is supported only before a tuple type, such as readonly [A, B]"
    return .tuple (← spanFrom t.span.start) true elems
  iterate (← budget) (← parsePrimaryType fuel) (arrayStep t.span.start)

def parsePrimaryType (fuel : Nat) : ParseM TypeExpr := do
  let fuel + 1 := fuel | outOfFuel
  let t ← advance
  match t.kind with
  | .ident name =>
    let next ← peek
    if next.isPunct "." then failAt next "qualified type names are not supported"
    if keywordTypes.contains name then return .keyword t.span name
    if typeOperatorWords.contains name then failAt t s!"'{name}' types are not supported"
    if refusedNames.contains name then failAt t s!"'{name}' is not supported as a name"
    if !next.isPunct "<" || next.newlineBefore then return .ref t.span name []
    discard advance
    let args ← iterate (← budget) #[] (typeArgStep (parseType fuel))
    let _ ← expectPunct ">"
    return .ref (← spanFrom t.span.start) name args.toList
  | .keyword "void" => return .keyword t.span "void"
  | .keyword "null" => return .null t.span
  | .keyword "true" => return .literal t.span (.bool true)
  | .keyword "false" => return .literal t.span (.bool false)
  | .string value => return .literal t.span (.string value)
  | .number text => return .literal t.span (.number text)
  | .bigint text => return .literal t.span (.bigint text)
  | .punct "(" =>
    let inner ← parseType fuel
    let _ ← expectPunct ")"
    return .paren (← spanFrom t.span.start) inner
  -- `[A, B]`: a tuple type, with at least one element and no `,` after the last.
  | .punct "[" =>
    let elems ← iterate (← budget) #[] (typeArgStep (parseType fuel))
    let _ ← expectPunct "]"
    return .tuple (← spanFrom t.span.start) false elems.toList
  | .punct "{" => parseObjectType (fun _ => parseType fuel) t.span.start
  | _ => unexpected t "a type"

end

/-! ### Expressions -/

/-- Predicates are return annotations, not types in parameter or field declarations. -/
def parseReturnType : ParseM TypeExpr := do
  let first ← parseType (← budget)
  let t ← peek
  unless t.isIdent "is" && !t.newlineBefore do return first
  let .ref sp parameter [] := first
    | failAt t "a type predicate must name a parameter before 'is'"
  discard advance
  let target ← parseType (← budget)
  return .predicate (← spanFrom sp.start) parameter target

/-- `>` tokens that touch make one operator: `>=`, `>>`, `>>>`, `>>=`, `>>>=`.
Gives the operator and its number of tokens. -/
def peekGreater : ParseM (String × Nat) := do
  let t0 ← peekAt 0
  let t1 ← peekAt 1
  let t2 ← peekAt 2
  let t3 ← peekAt 3
  let touches (a b : Token) : Bool := b.span.start == a.span.stop
  if t1.isPunct ">" && touches t0 t1 then
    if t2.isPunct ">" && touches t1 t2 then
      if t3.isPunct "=" && touches t2 t3 then return (">>>=", 4)
      return (">>>", 3)
    if t2.isPunct "=" && touches t1 t2 then return (">>=", 3)
    return (">>", 2)
  if t1.isPunct "=" && touches t0 t1 then return (">=", 2)
  return (">", 1)

def peekBinaryOp : ParseM (Option (BinOp × Nat)) := do
  let t ← peek
  match t.kind with
  | .keyword "in" => return some (.«in», 1)
  | .keyword "instanceof" => return some (.instanceof, 1)
  | .punct ">" =>
    let (symbol, width) ← peekGreater
    return (BinOp.ofSymbol? symbol).map (·, width)
  | .punct symbol => return (BinOp.ofSymbol? symbol).map (·, 1)
  | _ => return none

def peekAssignOp : ParseM (Option (AssignOp × Nat)) := do
  let t ← peek
  match t.kind with
  | .punct ">" =>
    let (symbol, width) ← peekGreater
    return (AssignOp.ofSymbol? symbol).map (·, width)
  | .punct symbol => return (AssignOp.ofSymbol? symbol).map (·, 1)
  | _ => return none

/-- A `>` comes in `tokens` before the end of the group or the statement
that they start in, `depth` brackets in: before a `)`, `]` or `}` that closes
that group, a `;` outside every bracket, or the end of the file. A top-level
expression operator from the stop set below ends the scan too, because none
can occur in a type argument list in TypeScript 6.0.3. Inside brackets they
may occur in the computed property name of a type literal, so the scan keeps
going there. This kind-only overapproximation also treats every `=>` as a
hit. The actual guard below distinguishes expression and block bodies. -/
def closesTypeArguments (depth : Nat) : List Token → Bool
  | [] => false
  | t :: rest =>
    match t.kind with
    | .eof => false
    | .punct "(" | .punct "[" | .punct "{" => closesTypeArguments (depth + 1) rest
    | .punct ")" | .punct "]" | .punct "}" =>
      if depth == 0 then false else closesTypeArguments (depth - 1) rest
    | .punct ";" => if depth == 0 then false else closesTypeArguments depth rest
    | .punct "&&" | .punct "||" | .punct "??"
    | .punct "===" | .punct "!==" | .punct "==" | .punct "!="
    | .punct "+" | .punct "*" | .punct "/" | .punct "%" | .punct "**" =>
      if depth == 0 then false else closesTypeArguments depth rest
    | .punct ">" | .punct "=>" => true
    | _ => closesTypeArguments depth rest

/-- `tsc` reads `f < A, B > (x)` as a call with type arguments, where
JavaScript reads two comparisons, and type stripping keeps `tsc`'s reading.
Tolean does not translate type arguments in expressions. It refuses a `<`
or `<<` that a later `>` outside balanced groups could close, unless a
top-level expression operator first rules out a list of types, or unless
the token after each such `>` fails
TypeScript 6.0.3's follow-token check, as in `f(a < b, c > d)`, where `d`
cannot follow type arguments. The guard also records block arrows reached
by this scan. The expression-arrow parser refuses those bodies, because
printing their statements can change that follow test. The local-arrow
declaration parser keeps its existing behavior. -/
def refuseTypeArgumentLookalike (lt : Token) : ParseM Unit := do
  let rest := (← get).rest.drop 1
  if possibleTypeArgumentClose 0 rest then
    failAt lt ("tsc may read this '<' as the start of type arguments; " ++
      "add parentheses around the comparison")
  let positions := blockArrowProbePositions 0 rest
  modify fun s => { s with blockArrowProbes := positions ++ s.blockArrowProbes }

/-- Refuse a block-bodied expression arrow reached by an earlier `<` probe.
Call just after reading its `=>`. A local arrow declaration never calls
this check. -/
def refuseProbedBlockArrow (arrow : Token) : ParseM Unit := do
  let state ← get
  if state.blockArrowProbes.contains state.left then
    failAt arrow "a block-bodied arrow function inside the right operand of < is not supported; move it into a const"

/-- `tsc` reads `(a)` or `async(a)` followed by `{` as an arrow function that
lacks its `=>`, even across a line break, and reports an error. JavaScript
reads `(a); {`. Call after the `)`. -/
def refuseArrowLookalike : ParseM Unit := do
  let t ← peek
  if t.isPunct "{" then
    failAt t "tsc may read this '(…) {' as an arrow function; end the statement with ';'"

/-- `tsc` also reads `async()` or `async(a)` followed by `:`, as in
`c ? async() : d`, as an arrow function with a return type. JavaScript reads
a call of a function named `async`. And `tsc` reads `async(...` as the start
of an async arrow function whose first parameter is a rest parameter, so it
refuses `async(...f())`, which JavaScript reads as a call with a spread
argument. A spread after the first argument does not do that: `tsc` reads
`async(1, ...xs)` as a call. So the parser refuses a spread as the first of
the arguments `args` of `async(`, which start at `paren`. Call after the
`)`. -/
def refuseAsyncArrowLookalike (paren : Token) (args : List Expr) : ParseM Unit := do
  if args.head?.any (· matches .spread ..) then
    failAt paren ("tsc may read this 'async(…)' with a spread first as an arrow function's parameters; " ++
      "put the callee in parentheses")
  refuseArrowLookalike
  let t ← peek
  if t.isPunct ":" then
    failAt t "tsc may read this 'async(…) :' as an arrow function; put the call in parentheses"

/-- `tsc` reads `a.` and then, on the next line, a name that another word
follows on that line, such as `default instanceof b`, as a member access that
lacks its name, and reports an error (`parseRightSideOfDot`). JavaScript reads
`a.default instanceof b`. Call after the `.`. -/
def refuseSplitMember : ParseM Unit := do
  let name ← peek
  let next ← peekAt 1
  let word (t : Token) : Bool := t.isAnyIdent || t.kind matches .keyword _
  if name.newlineBefore && word name && word next && !next.newlineBefore then
    failAt name ("tsc reads a name on the line after '.' that another word follows as an " ++
      "unfinished member access; put the name on the line of the '.'")

def unaryOp? (t : Token) : Option UnaryOp :=
  match t.kind with
  | .punct "!" => some .not
  | .punct "-" => some .neg
  | .punct "+" => some .plus
  | .punct "~" => some .bitNot
  | .keyword "typeof" => some .typeof
  | .keyword "void" => some .void
  | _ => none

def updateOp? (t : Token) : Option UpdateOp :=
  if t.isPunct "++" then some .increment
  else if t.isPunct "--" then some .decrement
  else none

/-- `as` or `satisfies` with no line break before it. `tsc` reads it after an
operand as a binary operator with the precedence of `<`, whose right side is
a type. After a line break, it starts the next statement. -/
def isTypeOperator (t : Token) : Bool :=
  (t.isIdent "as" || t.isIdent "satisfies") && !t.newlineBefore

/-- The punctuators that may not follow `as const` or `satisfies T`. `tsc`
reads a `<` as type arguments, and so a `<<` too, which it reads again as
`<`. It reads a `|` or `&` as a part of the type, and a `?`
can make the type nullable, so each of them could change the tree. `.`, `[`
and `(` do not continue the expression in `tsc`, but type stripping leaves
blanks in place of the type, so after a line break JavaScript could read the
next line as a part of the operand, as in `x as const` followed by `[0]` on
the next line. -/
def typeEnders : List String := ["<", "<<", "?", "|", "&", "[", "(", "."]

/-- Words that start a declaration in `tsc` when a name follows them on the
same line, as in `type T = …` or `declare const x: T`. -/
def declarationWords : List String :=
  ["type", "interface", "declare", "abstract", "namespace", "module", "global", "async", "using",
   "accessor", "readonly", "override", "let"]

/-- An operand that `as` or `satisfies` may not follow: one of
`declarationWords`, which a name would then follow. At the start of a
statement, `tsc` would read `type as const` as a declaration. -/
def refusedBeforeType : Expr → Bool
  | .ident _ w => declarationWords.contains w
  | _ => false

/-- Refuse a punctuator of `typeEnders` after `word`. -/
def refuseAfterType (word : String) : ParseM Unit := do
  let n ← peek
  if typeEnders.any n.isPunct then
    failAt n s!"tsc may read this token after '{word}' as a part of the type, or JavaScript as a part of the operand; put parentheses around the expression"

/-- The step of the loop of `parseBinary` where no binary operator comes: `as
const` or `satisfies T` after `lhs`, when `minPrec` allows an operator with
the precedence of `<`. `parseTy` reads the type. Other type assertions stay
refused, because `tsc` does not check them. -/
def typeOperatorStep (parseTy : ParseM TypeExpr) (start : Pos) (minPrec : Nat) (lhs : Expr) :
    ParseM (Expr × Bool) := do
  let t ← peek
  if !isTypeOperator t || BinOp.lt.precedence < minPrec then return (lhs, false)
  if refusedBeforeType lhs then
    failAt t "tsc may read this word and the name before it as the start of a declaration; put parentheses around the name"
  discard advance
  if t.isIdent "as" then
    let c ← peek
    unless c.isKeyword "const" do
      failAt t "'as' is supported only in 'as const', because TypeScript does not check other type assertions"
    discard advance
    refuseAfterType "as const"
    return (.asConst (← spanFrom start) lhs, true)
  let type ← parseTy
  refuseAfterType "satisfies"
  return (.satisfies (← spanFrom start) lhs type, true)

/-- One step of the loop of `parseBinary`, from `start` at `minPrec`: an
operator of at least that precedence, and its right operand, which
`parseRhs` reads at the precedence it is given, or `as const` or `satisfies
T`, whose type `parseTy` reads. -/
def binaryStep (parseRhs : Nat → ParseM Expr) (parseTy : ParseM TypeExpr) (start : Pos) (minPrec : Nat)
    (lhs : Expr) : ParseM (Expr × Bool) := do
  let some (op, width) ← peekBinaryOp | typeOperatorStep parseTy start minPrec lhs
  if op.precedence < minPrec then return (lhs, false)
  let opToken ← peek
  if op == .exp && (lhs matches .unary ..) then
    failAt opToken "put parentheses around a unary operand of '**'"
  if op == .lt || op == .shl then refuseTypeArgumentLookalike opToken
  if op == .exp then requireFeature opToken .exponent
  if op == .coalesce then requireFeature opToken .nullishCoalescing
  skip width
  -- `**` is right-associative.
  let rhs ← parseRhs (if op == .exp then op.precedence else op.precedence + 1)
  if (op == .coalesce && (lhs.isLogical || rhs.isLogical)) ||
      ((op == .and || op == .or) && (lhs.isCoalesce || rhs.isCoalesce)) then
    failAt opToken "'??' cannot be mixed with '&&' or '||' without parentheses"
  return (.binary (← spanFrom start) op lhs rhs, true)

/-- One step of the loop of `parseLeftHandSide`, from `start`: a member, an
index or the arguments of a call. -/
def leftHandSideStep (parseIndex : ParseM Expr) (parseArgs : ParseM (List Expr)) (start : Pos)
    (expr : Expr) : ParseM (Expr × Bool) := do
  let t ← peek
  if t.isPunct "." then
    discard advance
    refuseSplitMember
    let name ← readPropertyName
    return (.member (← spanFrom start) expr name, true)
  else if t.isPunct "[" then
    discard advance
    let idx ← parseIndex
    let _ ← expectPunct "]"
    return (.index (← spanFrom start) expr idx, true)
  else if t.isPunct "(" then
    let isAsync := (expr matches .ident _ "async") && !t.newlineBefore
    let args ← parseArgs
    if isAsync then refuseAsyncArrowLookalike t args
    return (.call (← spanFrom start) expr args, true)
  else if t.isPunct "?." then
    requireFeature t .optionalChaining
    discard advance
    if (← peek).isPunct "[" then
      discard advance
      let idx ← parseIndex
      let _ ← expectPunct "]"
      return (.optIndex (← spanFrom start) expr idx, true)
    refuseSplitMember
    let name ← readPropertyName
    return (.optMember (← spanFrom start) expr name, true)
  else if t.isPunct "!" && !t.newlineBefore then
    failAt t "non-null assertions are not supported"
  else return (expr, false)

/-- What `parseArrayLiteral` refuses before an element. -/
def refuseElement (t : Token) : ParseM Unit := do
  if t.isPunct "," then failAt t "array holes are not supported"

/-- An element of an array literal, or an argument of a call or a `new`:
`...e`, which spreads the values of `e`, or what `item` reads. -/
def parseElement (item : ParseM Expr) : ParseM Expr := do
  let t ← peek
  if t.isPunct "..." then
    discard advance
    let e ← item
    return .spread (← spanFrom t.span.start) e
  item

/-- The `?` after the name of an optional parameter, if one comes next. A
function may have an optional parameter, `x?: T`, but an arrow function may
not: `(a?: T) => a` starts like `(a ? …`, so the parser would have to look
further ahead to tell it from a conditional. -/
def readOptionalMark (optionalOK : Bool) : ParseM Bool := do
  let mark ← peek
  if mark.isPunct "?" then
    if !optionalOK then failAt mark "optional parameters of arrow functions are not supported"
    discard advance
    return true
  return false

/-- A parameter, which may be optional when `optionalOK` is true.
Error-class field declarations use the same syntax and set `isField`. -/
def parseParam (optionalOK : Bool) (isField : Bool := false) : ParseM Param := do
  let t ← peek
  if t.isPunct "..." then failAt t "rest parameters are not supported"
  if t.isPunct "[" || t.isPunct "{" then
    failAt t "destructuring is not supported in parameters; name the parameter and read its fields in the body"
  if t.isKeyword "this" then failAt t "'this' parameters are not supported"
  let name ← readName
  let optional ← readOptionalMark optionalOK
  let next ← peek
  let mut type := none
  if next.isPunct ":" then
    discard advance
    type := some (← parseType (← budget))
  let next ← peek
  if next.isPunct "=" then
    failAt next (if isField then "default values are not supported"
      else "default parameter values are not supported; remove the default and pass the value explicitly at each call")
  return { span := ← spanFrom t.span.start, name, optional, type }

/-- One place of an array binding: a name, a hole, or the end before a rest
element. A final hole or comma stays outside the printed subset. -/
def placeStep (places : Array (Option String)) : ParseM (Array (Option String) × Bool) := do
  let t ← peek
  if t.isPunct "..." then return (places, false)
  if t.isPunct "," then
    discard advance
    return (places.push none, true)
  if t.isPunct "]" then
    failAt t (if places.isEmpty then "an empty array pattern is not supported"
      else "a ',' before the ']' of an array pattern is not supported")
  if t.isPunct "[" || t.isPunct "{" then failAt t "nested destructuring is not supported"
  let name ← readName
  let next ← peek
  if next.isPunct "=" then failAt next "default values are not supported"
  if next.isPunct "]" then return (places.push (some name), false)
  unless next.isPunct "," do unexpected next "',' or ']'"
  discard advance
  return (places.push (some name), true)

/-- The rest element of an array pattern, if present. -/
def readRest : ParseM (Option String) := do
  if !(← peek).isPunct "..." then return none
  discard advance
  let t ← peek
  if t.isPunct "[" || t.isPunct "{" then failAt t "nested destructuring is not supported"
  let name ← readName
  let next ← peek
  if next.isPunct "=" then failAt next "default values are not supported"
  if next.isPunct "," then failAt next "nothing may follow the rest element of an array pattern"
  return some name

/-- An array pattern, from its `[` through its `]`. -/
def readPattern : ParseM ArrayPattern := do
  discard advance
  let elems ← iterate (← budget) #[] placeStep
  let rest ← readRest
  let _ ← expectPunct "]"
  return { elems := elems.toList, rest }

/-- Array binding diagnostics identify the callback pattern, rather than
suggesting another pair of parentheses around the arrow. -/
def readCallbackPattern : ParseM ArrayPattern := fun s =>
  match readPattern s with
  | .ok pattern s' => .ok pattern s'
  | .error error s' =>
    if error.message == "nested destructuring is not supported" then
      .error { error with message := "nested array or object patterns in callback parameters are not supported" } s'
    else .error error s'

/-- A callback parameter is a name or a flat array binding. Ordinary
function declarations continue to use `parseParam`. -/
def parseCallbackParam : ParseM Param := do
  let t ← peek
  if t.isPunct "{" then
    failAt t "object patterns in callback parameters are not supported; name the parameter and read its fields"
  if !t.isPunct "[" then return ← parseParam false
  let pattern ← readCallbackPattern
  if pattern.rest.isSome then
    failAt t "rest elements in callback array patterns are not supported; use names and holes"
  let mut type := none
  if (← peek).isPunct ":" then
    discard advance
    type := some (← parseType (← budget))
  let next ← peek
  if next.isPunct "=" then failAt next "default values in callback array patterns are not supported"
  return { span := ← spanFrom t.span.start, name := "", type, pattern := some pattern }

/-- The kinds of the first tokens of an arrow function: `a =>`, `()`, `(a,`,
`(a:` or `(a) =>`. No other expression starts with one of them, because the
subset has no comma operator, and a name in an expression is never followed by
`:` or `=>`. -/
def namedArrowStart : List TokenKind → Bool
  | a :: b :: rest =>
    (a matches .ident _) && b == .punct "=>" ||
      a == .punct "(" && (b == .punct ")" || (b matches .ident _) && match rest with
        | c :: rest' => c == .punct "," || c == .punct ":" ||
            c == .punct ")" && rest'.head? == some (.punct "=>")
        | [] => false)
  | _ => false

/-- Look past a pattern parameter list. Only an immediate arrow is enough:
return annotations need a probe with the surrounding expression context. -/
def patternArrowTail (depth : Nat) : List TokenKind → Bool
  | [] => false
  | .punct "(" :: rest | .punct "[" :: rest | .punct "{" :: rest =>
    patternArrowTail (depth + 1) rest
  | .punct ")" :: rest | .punct "]" :: rest | .punct "}" :: rest =>
    if depth == 0 then rest.head? == some (.punct "=>")
    else patternArrowTail (depth - 1) rest
  | .eof :: _ => false
  | _ :: rest => patternArrowTail depth rest

/-- Named parameters keep their short probe. A leading pattern needs its
matching closing parenthesis before it can be distinguished from an array
or object expression in parentheses. -/
def arrowStart (ks : List TokenKind) : Bool :=
  namedArrowStart ks || match ks with
    | .punct "(" :: rest =>
      (rest.head? == some (.punct "[") || rest.head? == some (.punct "{")) &&
        patternArrowTail 0 rest
    | _ => false

/-- The same scan on tokens avoids mapping the unconsumed file to kinds at
each expression. Ordinary named heads still inspect at most four tokens. -/
def patternArrowTailTokens (depth : Nat) : List Token → Bool
  | [] => false
  | t :: rest =>
    match t.kind with
    | .punct "(" | .punct "[" | .punct "{" => patternArrowTailTokens (depth + 1) rest
    | .punct ")" | .punct "]" | .punct "}" =>
      if depth == 0 then rest.head?.map (·.kind) == some (.punct "=>")
      else patternArrowTailTokens (depth - 1) rest
    | .eof => false
    | _ => patternArrowTailTokens depth rest

/-- An arrow function starts at the next token. -/
def startsArrow : ParseM Bool := do
  let rest := (← get).rest
  return namedArrowStart ((rest.take 4).map (·.kind)) ||
    match rest with
    | t :: more =>
      t.kind == .punct "(" &&
        (more.head?.map (·.kind) == some (.punct "[") ||
          more.head?.map (·.kind) == some (.punct "{")) &&
        patternArrowTailTokens 0 more
    | [] => false

/-- Skip a balanced return annotation up to the arrow. Delimiters inside an
object, tuple, generic type or parenthesized type do not end the annotation. -/
def defaultArrowReturn (closers : List String) : List Token → Bool
  | [] => false
  | t :: rest =>
    if t.isPunct "=>" && closers.isEmpty then true
    else if t.isEof || t.isPunct ";" && closers.isEmpty then false
    else if t.isPunct "(" then defaultArrowReturn (")" :: closers) rest
    else if t.isPunct "[" then defaultArrowReturn ("]" :: closers) rest
    else if t.isPunct "{" then defaultArrowReturn ("}" :: closers) rest
    else if t.isPunct "<" then defaultArrowReturn (">" :: closers) rest
    else if t.isPunct ")" || t.isPunct "]" || t.isPunct "}" || t.isPunct ">" then
      match closers with
      | close :: more => if t.isPunct close then defaultArrowReturn more rest else false
      | [] => false
    else defaultArrowReturn closers rest

/-- After an untyped default, find the matching `)` and require `=>` next,
possibly after a return annotation.
Nested parentheses belong to the default expression. -/
def defaultArrowTail (depth : Nat) : List Token → Bool
  | [] => false
  | t :: rest =>
    if t.isPunct "(" then defaultArrowTail (depth + 1) rest
    else if t.isPunct ")" then
      if depth == 0 then
        match rest with
        | next :: more =>
          next.isPunct "=>" || next.isPunct ":" && defaultArrowReturn [] more
        | [] => false
      else defaultArrowTail (depth - 1) rest
    else if t.isEof then false
    else defaultArrowTail depth rest

/-- Recognize `(name = …) =>` without mistaking `(name = …)` for an arrow.
The four-token `arrowStart` deliberately does not recognize this form. -/
def defaultArrowToken : List Token → Option Token
  | lp :: name :: eq :: rest =>
    if lp.isPunct "(" && (name.kind matches .ident _) && eq.isPunct "=" &&
        defaultArrowTail 0 rest then some eq else none
  | _ => none

/-- A constant-size prefix check keeps ordinary expressions on their original
tail-call path. The longer check runs only after a candidate fails. -/
def defaultArrowHead : List Token → Bool
  | lp :: name :: eq :: _ =>
    lp.isPunct "(" && (name.kind matches .ident _) && eq.isPunct "="
  | _ => false

/-- Find the initializer of one variable declaration. The parser has already
read the declaration successfully before this diagnostic checks its terminator. -/
def defaultArrowInitializer : List Token → List Token
  | [] => []
  | t :: rest => if t.isPunct "=" then rest else defaultArrowInitializer rest

/-- Keep successful parses unchanged. On failure, give the parameter-default
diagnostic for an untyped arrow head that the short lookahead did not find.
Only a local comma, arrow or return-annotation error triggers the check.
The failure state records that the check ran, even when it found no arrow. -/
@[inline] def diagnoseArrowDefault (p : ParseM α) (head : Option (List Token) := none) : ParseM α := fun s =>
  if !defaultArrowHead (head.getD s.rest) then p s else
  match p s with
  | .ok a s' => .ok a s'
  | .error e s' =>
    let here := s'.rest.head?.getD s'.eof
    if s'.arrowDefaultChecked || here.span.start != e.span.start ||
        !(here.isPunct "," || here.isPunct "=>" || here.isPunct ":") then .error e s'
    else
      let s' := { s' with arrowDefaultChecked := true }
      match defaultArrowToken (head.getD s.rest) with
      | some t => .error { span := t.span, message :=
          "default parameter values are not supported; remove the default and pass the value explicitly at each call" } s'
      | none => .error e s'

/-- One step of a loop over a list in `open … close`: an item that `parseItem`
reads, and the `,` after it, unless `close` comes. `refuse` checks the next
token before the item. A delimiter error belongs to this item, not a nested
conditional branch that parsed successfully. -/
def listStep {α : Type} (close : String) (refuse : Token → ParseM Unit) (parseItem : ParseM α)
    (items : Array α) : ParseM (Array α × Bool) := do
  let t ← peek
  if t.isPunct close then return (items, false)
  refuse t
  let head ← get
  let items := items.push (← parseItem)
  diagnoseArrowDefault (head := some head.rest) do
    let t ← peek
    if t.isPunct "," then discard advance
    else if !t.isPunct close then unexpected t s!"',' or '{close}'"
    return (items, true)

/-- The parameters of an arrow function: a list in parentheses, or one name. -/
def parseArrowParams : ParseM (List Param) := do
  let t ← peek
  if !t.isPunct "(" then
    let name ← readName
    return [{ span := t.span, name, type := none }]
  discard advance
  let params ← iterate (← budget) #[] (listStep ")" (fun _ => pure ()) (parseParam false))
  let _ ← expectPunct ")"
  return params.toList

/-- The parameters of an arrow function in an expression: as
`parseArrowParams` reads them, but each item in parentheses may be a flat
array binding. A local function with a body in braces keeps
`parseArrowParams`, so its parameters stay names. -/
def parseCallbackParams : ParseM (List Param) := do
  let t ← peek
  if !t.isPunct "(" then
    let name ← readName
    return [{ span := t.span, name, type := none }]
  discard advance
  let params ← iterate (← budget) #[] (listStep ")" (fun _ => pure ()) parseCallbackParam)
  let _ ← expectPunct ")"
  return params.toList

mutual

/-- An expression where a `,` would be the comma operator. -/
def parseExpression (block : ParseM Stmt) (fuel : Nat) : ParseM Expr := do
  let fuel + 1 := fuel | outOfFuel
  let expr ← parseAssign block fuel
  let t ← peek
  if t.isPunct "," then failAt t "the comma operator is not supported"
  return expr

def parseAssign (block : ParseM Stmt) (fuel : Nat) : ParseM Expr := do
  let fuel + 1 := fuel | outOfFuel
  let head ← get
  if ← startsArrow then return ← parseArrow block fuel
  let start := (← peek).span.start
  let lhs ← parseConditional block fuel
  let t ← peek
  if t.isPunct "=>" then
    diagnoseArrowDefault (head := some head.rest)
      (failAt t "an arrow function cannot stand here; put it in parentheses")
  let some (op, width) ← peekAssignOp | return lhs
  unless lhs.isSimpleTarget do failAt t "only a name, a property or an element can be assigned"
  match op with
  | .exp => requireFeature t .exponent
  | .and | .or | .coalesce => requireFeature t .logicalAssignment
  | _ => pure ()
  skip width
  let value ← parseAssign block fuel
  return .assign (← spanFrom start) op lhs value

/-- An arrow function, where `startsArrow` found one. Its body is an
expression, or a block in braces that `block` reads (ECMA-262 §15.3). -/
def parseArrow (block : ParseM Stmt) (fuel : Nat) : ParseM Expr := do
  let fuel + 1 := fuel | outOfFuel
  let first ← peek
  let params ← parseCallbackParams
  let t ← peek
  if t.isPunct ":" then failAt t "return types of arrow functions are not supported"
  if !t.isPunct "=>" then
    failAt t "expected '=>' after the parameters of an arrow function (the comma operator is not supported)"
  let arrow ← expectPunct "=>"
  -- ECMA-262 allows no line break before `=>` (§15.3).
  if arrow.newlineBefore then failAt arrow "tsc may read this '=>' after a line break as an arrow function, which ECMA-262 does not allow"
  let t ← peek
  if t.isPunct "{" then
    refuseProbedBlockArrow arrow
    let body ← block
    return .arrowBlock (← spanFrom first.span.start) (first.isPunct "(") params body
  let body ← parseAssign block fuel
  return .arrow (← spanFrom first.span.start) (first.isPunct "(") params body

def parseConditional (block : ParseM Stmt) (fuel : Nat) : ParseM Expr := do
  let fuel + 1 := fuel | outOfFuel
  let start := (← peek).span.start
  let test ← parseBinary block fuel 0
  if !(← peek).isPunct "?" then return test
  discard advance
  let ifTrue ← parseAssign block fuel
  let _ ← expectPunct ":"
  let ifFalse ← parseAssign block fuel
  return .cond (← spanFrom start) test ifTrue ifFalse

def parseBinary (block : ParseM Stmt) (fuel : Nat) (minPrec : Nat) : ParseM Expr := do
  let fuel + 1 := fuel | outOfFuel
  let start := (← peek).span.start
  iterate (← budget) (← parseUnary block fuel) (binaryStep (parseBinary block fuel) (parseType (← budget)) start minPrec)

def parseUnary (block : ParseM Stmt) (fuel : Nat) : ParseM Expr := do
  let fuel + 1 := fuel | outOfFuel
  let t ← peek
  if let some op := unaryOp? t then
    discard advance
    let arg ← parseUnary block fuel
    return .unary (← spanFrom t.span.start) op arg
  if let some op := updateOp? t then
    discard advance
    let arg ← parseLeftHandSide block fuel
    unless arg.isSimpleTarget do failAt t s!"'{op.symbol}' needs a name, a property or an element"
    return .prefix (← spanFrom t.span.start) op arg
  parsePostfix block fuel

def parsePostfix (block : ParseM Stmt) (fuel : Nat) : ParseM Expr := do
  let fuel + 1 := fuel | outOfFuel
  let start := (← peek).span.start
  let arg ← parseLeftHandSide block fuel
  let t ← peek
  -- No line break may come before a postfix `++` or `--`.
  let some op := updateOp? t | return arg
  if t.newlineBefore then return arg
  unless arg.isSimpleTarget do failAt t s!"'{op.symbol}' needs a name, a property or an element"
  discard advance
  return .postfix (← spanFrom start) op arg

def parseLeftHandSide (block : ParseM Stmt) (fuel : Nat) : ParseM Expr := do
  let fuel + 1 := fuel | outOfFuel
  let start := (← peek).span.start
  iterate (← budget) (← parsePrimary block fuel)
    (leftHandSideStep (parseExpression block fuel) (parseArguments block fuel) start)

def parseArguments (block : ParseM Stmt) (fuel : Nat) : ParseM (List Expr) := do
  let fuel + 1 := fuel | outOfFuel
  let _ ← expectPunct "("
  let args ← iterate (← budget) #[] (listStep ")" (fun _ => pure ()) (parseElement (parseAssign block fuel)))
  let _ ← expectPunct ")"
  return args.toList

def parseArrayLiteral (block : ParseM Stmt) (fuel : Nat) : ParseM Expr := do
  let fuel + 1 := fuel | outOfFuel
  let start := (← expectPunct "[").span.start
  let elems ← iterate (← budget) #[] (listStep "]" refuseElement (parseElement (parseAssign block fuel)))
  let _ ← expectPunct "]"
  return .array (← spanFrom start) elems.toList

def parseProperty (block : ParseM Stmt) (fuel : Nat) : ParseM Property := do
  let fuel + 1 := fuel | outOfFuel
  let t ← advance
  let start := t.span.start
  -- `...e` copies the properties of `e`.
  if t.isPunct "..." then
    requireFeature t .objectSpread
    let value ← parseAssign block fuel
    return .spread (← spanFrom start) value
  let key : PropKey ← match t.kind with
    | .ident name | .keyword name => pure (.ident name)
    | .string value => pure (.string value)
    | .number text => pure (.number text)
    | .punct "[" => failAt t "computed property names are not supported"
    | _ => unexpected t "a property"
  let next ← peek
  if next.isPunct ":" then
    discard advance
    let value ← parseAssign block fuel
    return .keyValue (← spanFrom start) key value
  if next.isPunct "," || next.isPunct "}" then
    let .ident name := t.kind | unexpected next "':'"
    if refusedNames.contains name then failAt t s!"'{name}' is not supported as a name"
    return .shorthand t.span name
  if next.isPunct "=" || next.isPunct "(" || next.isPunct "<" then
    failAt next (if next.isPunct "=" then "default values are not supported" else "methods are not supported")
  unexpected next "':'"

def parseObjectLiteral (block : ParseM Stmt) (fuel : Nat) : ParseM Expr := do
  let fuel + 1 := fuel | outOfFuel
  let start := (← expectPunct "{").span.start
  let props ← iterate (← budget) #[] (listStep "}" (fun _ => pure ()) (parseProperty block fuel))
  let _ ← expectPunct "}"
  return .object (← spanFrom start) props.toList

/-- `new C<A, B>(args)`, where `new` comes next. `C<A, B>` is read as a type
reference, as `tsc` reads the type arguments of a `new` when a `(` follows
their `>`. Type stripping keeps that reading, and the parser needs the `(`.
So `C` must be a name, and the arguments must be in parentheses:
`new a.b()`, `new.target` and `new C` without arguments are refused. -/
def parseNew (block : ParseM Stmt) (fuel : Nat) : ParseM Expr := do
  let fuel + 1 := fuel | outOfFuel
  let t ← advance
  let name ← peek
  if !(name.kind matches .ident _) then failAt name "'new' is supported only before a name, such as new Map()"
  if (← peekAt 1).isPunct "." then failAt name "'new' of a property, such as new a.b(), is not supported"
  let .ref _ callee typeArgs ← parsePrimaryType (← budget)
    | failAt t "'new' is supported only before a name, such as new Map()"
  let next ← peek
  if !next.isPunct "(" then
    -- `tsc` reads type arguments after `new C` across a line break too.
    failAt next (if next.isPunct "<" then
        "tsc may read this '<' as the start of type arguments; put it on the line of the name"
      else "'new' needs its arguments in parentheses, such as new Map()")
  let args ← parseArguments block fuel
  return .new (← spanFrom t.span.start) callee typeArgs args

def parsePrimary (block : ParseM Stmt) (fuel : Nat) : ParseM Expr := diagnoseArrowDefault do
  let fuel + 1 := fuel | outOfFuel
  let t ← peek
  match t.kind with
  | .ident _ => return .ident t.span (← readName)
  | .number text =>
    discard advance
    return .number t.span text
  | .bigint text =>
    discard advance
    return .bigint t.span text
  | .string value =>
    discard advance
    return .string t.span value
  | .regexp source target flags =>
    discard advance
    return .regexp t.span source target flags
  | .punct "/" =>
    failAt t "regular expression literals must start with a non-capturing group '(?:...)'"
  | .keyword "true" =>
    discard advance
    return .bool t.span true
  | .keyword "false" =>
    discard advance
    return .bool t.span false
  | .keyword "null" =>
    discard advance
    return .null t.span
  | .keyword "this" =>
    discard advance
    return .this t.span
  | .punct "(" =>
    discard advance
    let inner ← parseExpression block fuel
    let _ ← expectPunct ")"
    refuseArrowLookalike
    return .paren (← spanFrom t.span.start) inner
  | .punct "[" => parseArrayLiteral block fuel
  | .punct "{" => parseObjectLiteral block fuel
  | .keyword "new" => parseNew block fuel
  | .keyword word => failAt t s!"'{word}' is not supported in an expression"
  | _ => unexpected t "an expression"

end

/-! ### Statements -/

/-- `const` or `let`, a name, and a type, a value, both or neither. The
`;` after it is left to the caller. -/
def parseDeclaration (block : ParseM Stmt) : ParseM VarDecl := do
  let keyword ← advance
  let kind := if keyword.isKeyword "const" then VarKind.const else .«let»
  let t ← peek
  -- `parseStatement` reads `const [` itself, and `countedFor` hands
  -- `for (const [` to `parseForOf`. So a `[` here comes after `export`.
  if t.isPunct "[" || t.isPunct "{" then
    failAt t (if t.isPunct "{" then
      "object destructuring is not supported; bind the source once, then declare each field separately"
      else "array destructuring is not supported after 'export'")
  let name ← readName
  let mut type := none
  if (← peek).isPunct ":" then
    discard advance
    type := some (← parseType (← budget))
  let mut init := none
  if (← peek).isPunct "=" then
    discard advance
    init := some (← parseAssign block (← budget))
  let t ← peek
  if t.isPunct "," then failAt t "declare one variable per statement"
  if kind == .const && init.isNone then failAt keyword "a 'const' needs a value"
  return { kind, name, type, init }

/-- `const` or `let`, through the end of the statement. -/
def parseVarDecl (block : ParseM Stmt) : ParseM VarDecl := do
  let head ← get
  let decl ← parseDeclaration block
  diagnoseArrowDefault
    (head := some (if decl.init.isSome then defaultArrowInitializer head.rest else [])) endStatement
  return decl

/-- `: T`, if a `:` comes. -/
def readAnnotation : ParseM (Option TypeExpr) := do
  if !(← peek).isPunct ":" then return none
  discard advance
  return some (← parseType (← budget))

/-- `const [a, , b, ...rest]: T = init;` from `start`, an array destructuring
(ECMA-262 §14.3.3). Each place is a name or a hole, and the rest element
comes last. A destructuring needs a value, and a statement declares only one
pattern. -/
def parseDestructure (block : ParseM Stmt) (start : Pos) : ParseM Stmt := do
  let keyword ← advance
  let kind := if keyword.isKeyword "const" then VarKind.const else .«let»
  let pattern ← readPattern
  let type ← readAnnotation
  let t ← peek
  unless t.isPunct "=" do failAt t "a destructuring declaration needs a value"
  discard advance
  let init ← parseAssign block (← budget)
  let t ← peek
  if t.isPunct "," then failAt t "declare one variable per statement"
  endStatement
  return .destructure (← spanFrom start) kind pattern type init

/-- A flat object binding. The object-literal reader preserves shorthand
and renamed properties, then the guard excludes expression-only forms. -/
def parseObjectDestructure (block : ParseM Stmt) (start : Pos) : ParseM Stmt := do
  let keyword ← advance
  let kind := if keyword.isKeyword "const" then VarKind.const else .«let»
  let pattern ← parsePrimary block (← budget)
  unless pattern.isObjectPattern do
    failAt keyword "an object pattern needs identifier fields and names; nested patterns, defaults and rest elements are not supported"
  let type ← readAnnotation
  let t ← peek
  unless t.isPunct "=" do failAt t "a destructuring declaration needs a value"
  discard advance
  let init ← parseAssign block (← budget)
  let t ← peek
  if t.isPunct "," then failAt t "declare one variable per statement"
  endStatement
  return .objectDestructure (← spanFrom start) kind pattern type init

/-- The rest of `for (const [a, , ...r] of iterable) body` from the `[`, which
the keyword `const` or `let` of `kind` comes before. `parseBody` reads the
body in the loop. A pattern in the first part of a counted `for`, or before
`in`, leaves the subset. -/
def parseForOfPattern (block : ParseM Stmt) (parseBody : ParseM Stmt) (start : Pos) (kind : VarKind) : ParseM Stmt := do
  let pattern ← readPattern
  let t ← peek
  unless t.isIdent "of" do
    failAt t (if t.isKeyword "in" then "'for … in' loops are not supported"
      else "array destructuring is not supported in a counted 'for'")
  discard advance
  let iterable ← parseAssign block (← budget)
  let _ ← expectPunct ")"
  let body ← withLoop parseBody
  return .forOfPattern (← spanFrom start) kind pattern iterable body

/-- The declaration at the start of a counted `for`. An `in` that
`Expr.inFree` finds in its value would start a `for … in` loop, so the parser
refuses it. -/
def parseForDeclaration (block : ParseM Stmt) : ParseM VarDecl := do
  let t ← peek
  unless t.isKeyword "const" || t.isIdent "let" do unexpected t "'const', 'let' or ';'"
  let decl ← parseDeclaration block
  if !decl.inFree then failAt t "an 'in' in the declaration of a 'for' needs parentheses"
  return decl

/-- `p`, unless the next token is the punctuator `stop`. -/
def unlessPunct {α : Type} (stop : String) (p : ParseM α) : ParseM (Option α) := do
  if (← peek).isPunct stop then return none
  return some (← p)

/-- After `for`, a counted loop comes: the token after the `(` is `;`, or it is
`const` or `let`, no `[` of a pattern follows it, and the token after the
name is not `of` or `in`. `parseForOf` reads every other `for`, and refuses
what it does not support, such as a pattern before `=`. -/
def countedFor : ParseM Bool := do
  let first ← peekAt 2
  let second ← peekAt 3
  let afterName ← peekAt 4
  return first.isPunct ";" || ((first.isKeyword "const" || first.isIdent "let") && !second.isPunct "[" &&
    !afterName.isIdent "of" && !afterName.isKeyword "in")

/-- `break;` at the top of a clause of a `switch`. It ends the `switch`, so
JavaScript allows it outside a loop. -/
def parseClauseBreak : ParseM Stmt := do
  let t ← advance
  let next ← peek
  if next.isAnyIdent && !next.newlineBefore then failAt next labelsRefused
  endStatement
  return .breakStmt (← spanFrom t.span.start)

/-- One step of the loop over the statements of a `switch` clause: a
statement that `parseItem` reads, or a `break`, unless the next clause or the
`}` comes. -/
def clauseStep (parseItem : ParseM Stmt) (items : Array Stmt) : ParseM (Array Stmt × Bool) := do
  let t ← peek
  if t.isPunct "}" || t.isKeyword "case" || t.isKeyword "default" then return (items, false)
  if t.isEof then unexpected t "'}'"
  if t.isKeyword "break" then return (items.push (← parseClauseBreak), true)
  return (items.push (← parseItem), true)

/-- The number of `default` clauses. -/
def defaultCount (clauses : List (Option Expr × List Stmt)) : Nat :=
  (clauses.filter (·.1.isNone)).length

/-- One step of the loop over the type parameters of a function: a name, and
the `,` after it, if one comes. A parameter has no constraint and no default. -/
def typeParamStep (names : Array String) : ParseM (Array String × Bool) := do
  let t ← advance
  let .ident name := t.kind | unexpected t "a type parameter"
  if keywordTypes.contains name || typeOperatorWords.contains name || refusedNames.contains name then
    failAt t s!"'{name}' cannot name a type parameter"
  let next ← peek
  if next.isKeyword "extends" then failAt next "type parameters with a constraint are not supported"
  if next.isPunct "=" then failAt next "type parameters with a default are not supported"
  let names := names.push name
  if !next.isPunct "," then return (names, false)
  discard advance
  return (names, true)

/-- `<A, B>` after the name of a generic function, or nothing. -/
def parseTypeParams : ParseM (List String) := do
  unless (← peek).isPunct "<" do return []
  discard advance
  let names ← iterate (← budget) #[] typeParamStep
  let _ ← expectPunct ">"
  return names.toList

/-- `function`, the name, the type parameters, the parameters in
parentheses and the return type of a function declaration, up to the `{` of
its body, which comes next. -/
def parseSignature : ParseM (String × List String × List Param × Option TypeExpr) := do
  discard advance
  let t ← peek
  if t.isPunct "*" then failAt t "generators are not supported"
  let name ← readName
  let typeParams ← parseTypeParams
  let _ ← expectPunct "("
  let params ← iterate (← budget) #[] (listStep ")" (fun _ => pure ()) (parseParam true))
  let _ ← expectPunct ")"
  let mut returnType := none
  if (← peek).isPunct ":" then
    discard advance
    returnType := some (← parseReturnType)
  let t ← peek
  unless t.isPunct "{" do
    unexpected t (if t.isIdent "is" then
      "'{' (type guards are not supported: the tag test and call-site narrowing must be checked)"
      else "'{' (a function needs a body)")
  return (name, typeParams, params.toList, returnType)

/-- The body of a function: `return` may stand in it, and a `break` or a
`continue` in it cannot leave a loop around the function. -/
def inFunctionBody {A : Type} (body : ParseM A) : ParseM A := do
  let outer ← get
  modify fun s => { s with inFunction := true, loopDepth := 0 }
  let result ← body
  modify fun s => { s with inFunction := outer.inFunction, loopDepth := outer.loopDepth }
  return result

/-- A function declaration in a block (ECMA-262 §15.2), whose body
`parseBody` reads. Only a function may hold one: at the top of a module, a
declaration is a `Decl.function`. -/
def parseLocalFunction (parseBody : ParseM Stmt) : ParseM Stmt := do
  let t ← peek
  unless (← get).inFunction do failAt t "a function declaration in a block outside a function is not supported"
  let (name, typeParams, params, returnType) ← parseSignature
  let body ← inFunctionBody parseBody
  return .funDecl (← spanFrom t.span.start) name typeParams params returnType body

/-- The rest of the head of a local arrow function, after `=`: the
parameters, the return type and `=>`, when a `{` comes next. It reads what
`parseArrow` reads up to the `{`, but keeps the local declaration's named
parameters and optional return type. -/
def localArrowRest : ParseM (Option (List Param × Option TypeExpr)) := do
  let params ← parseArrowParams
  let mut returnType := none
  if (← peek).isPunct ":" then
    discard advance
    returnType := some (← parseReturnType)
  let arrow ← expectPunct "=>"
  if arrow.newlineBefore then return none
  unless (← peek).isPunct "{" do return none
  return some (params, returnType)

/-- The head of `const name = (params): T => {`, an arrow function with a
block for its body in a `const` in the body of a function: the name, the
parameters and the return type. It reads up to the `{`, and it gives
nothing when the tokens ahead are anything else. -/
def localArrowHeadTry : ParseM (Option (String × List Param × Option TypeExpr)) := do
  unless (← get).inFunction do return none
  let t ← advance
  unless t.isKeyword "const" do return none
  let name ← readName
  unless (← peek).isPunct "=" do return none
  discard advance
  unless (← peek).isPunct "(" && (← startsArrow) do return none
  match ← localArrowRest with
  | some (params, returnType) => return some (name, params, returnType)
  | none => return none

/-- A local function written as `const name = (params): T => { … }`
(ECMA-262 §15.3): its head, as `localArrowHeadTry` reads it. Otherwise it
gives nothing and leaves the state as it was, so that the statement reads as
a declaration of a variable, with the errors of one. -/
def localArrowHead : ParseM (Option (String × List Param × Option TypeExpr)) := fun s =>
  match localArrowHeadTry s with
  | .ok (some h) s' => .ok (some h) s'
  | _ => .ok none s

/-- A `const` or `let` statement that does not destructure, from `start`:
a declaration of a variable, or a local function written as
`const g = (x: T): R => { … }`, whose body `parseBody` reads. The local
function binds `g` where it stands, as the model binds a function
declaration, so its tree is a `funDecl`. -/
def parseDeclStatement (block : ParseM Stmt) (parseBody : ParseM Stmt) (start : Pos) : ParseM Stmt := do
  match ← localArrowHead with
  | some (name, params, returnType) =>
    let body ← inFunctionBody parseBody
    endStatement
    return .funDecl (← spanFrom start) name [] params returnType body
  | none =>
    let decl ← parseVarDecl block
    return .varDecl (← spanFrom start) decl

/-- Statements that JavaScript does not allow without a block around them, in
the body of `if`, `for` and `while`. -/
def refuseDeclaration (t : Token) : ParseM Unit := do
  if t.isKeyword "const" || t.isIdent "let" || t.isKeyword "function" then
    failAt t "a declaration here needs a block around it"

/-- Read a try statement with a required catch binding. The caller supplies
the block parser so that both blocks use the same recursive fuel. -/
def parseTry (parseBody : ParseM Stmt) : ParseM Stmt := do
  let first ← advance
  let body ← parseBody
  let caught ← advance
  unless caught.isKeyword "catch" do unexpected caught "'catch'"
  let _ ← expectPunct "("
  let name ← readName
  let _ ← expectPunct ")"
  let handler ← parseBody
  return .tryCatch (← spanFrom first.span.start) body name handler

mutual

def parseStatement (fuel : Nat) : ParseM Stmt := do
  let fuel + 1 := fuel | outOfFuel
  let t ← peek
  let start := t.span.start
  match t.kind with
  | .punct "{" => parseBlock fuel
  | .punct ";" =>
    discard advance
    return .empty t.span
  -- `let [` always starts a declaration: no expression statement starts
  -- with it (ECMA-262 §14.5).
  | .keyword "const" | .ident "let" =>
    if (← peekAt 1).isPunct "[" then parseDestructure (inFunctionBody (parseBlock fuel)) start
    else if (← peekAt 1).isPunct "{" then parseObjectDestructure (inFunctionBody (parseBlock fuel)) start
    else
      parseDeclStatement (inFunctionBody (parseBlock fuel)) (parseBlock fuel) start
  | .keyword "if" =>
    discard advance
    let _ ← expectPunct "("
    let test ← parseExpression (inFunctionBody (parseBlock fuel)) (← budget)
    let _ ← expectPunct ")"
    let thenBranch ← parseBranch fuel
    let mut elseBranch := none
    if (← peek).isKeyword "else" then
      discard advance
      elseBranch := some (← parseBranch fuel)
    return .ifStmt (← spanFrom start) test thenBranch elseBranch
  | .keyword "for" => if (← countedFor) then parseFor fuel else parseForOf fuel
  | .keyword "while" =>
    discard advance
    let _ ← expectPunct "("
    let test ← parseExpression (inFunctionBody (parseBlock fuel)) (← budget)
    let _ ← expectPunct ")"
    let body ← withLoop (parseBranch fuel)
    return .whileStmt (← spanFrom start) test body
  | .keyword "return" =>
    discard advance
    unless (← get).inFunction do failAt t "'return' outside a function"
    let next ← peek
    let mut value := none
    if !(next.isPunct ";" || next.isPunct "}" || next.isEof || next.newlineBefore) then
      value := some (← parseExpression (inFunctionBody (parseBlock fuel)) (← budget))
    endStatement
    return .returnStmt (← spanFrom start) value
  -- No line break may come between `throw` and its value (ECMA-262
  -- §14.14), and no `;` is inserted there.
  | .keyword "throw" =>
    discard advance
    let next ← peek
    if next.newlineBefore then failAt next "a line break after 'throw'"
    let value ← parseExpression (inFunctionBody (parseBlock fuel)) (← budget)
    endStatement
    return .throwStmt (← spanFrom start) value
  | .keyword "break" | .keyword "continue" =>
    discard advance
    if (← get).loopDepth == 0 then failAt t s!"{t.kind.describe} outside a loop"
    let next ← peek
    if next.isAnyIdent && !next.newlineBefore then failAt next labelsRefused
    endStatement
    let span ← spanFrom start
    return if t.isKeyword "break" then .breakStmt span else .continueStmt span
  | .keyword "switch" =>
    discard advance
    let _ ← expectPunct "("
    let disc ← parseExpression (inFunctionBody (parseBlock fuel)) (← budget)
    let _ ← expectPunct ")"
    let _ ← expectPunct "{"
    let clauses ← iterate (← budget) #[] (blockStep (parseClause fuel))
    let _ ← expectPunct "}"
    if 1 < defaultCount clauses.toList then failAt t "a switch may have only one default"
    return .switchStmt (← spanFrom start) disc clauses.toList
  | .keyword "true" | .keyword "false" | .keyword "null" | .keyword "typeof"
  | .keyword "void" | .keyword "new" | .keyword "this" => parseExpressionStatement fuel
  | .keyword "function" => parseLocalFunction (parseBlock fuel)
  | .keyword "try" => parseTry (parseBlock fuel)
  | .keyword word => failAt t s!"'{word}' is not supported here"
  | _ => parseExpressionStatement fuel

/-- The body of `if`, `else`, `for` or `while`. -/
def parseBranch (fuel : Nat) : ParseM Stmt := do
  let fuel + 1 := fuel | outOfFuel
  refuseDeclaration (← peek)
  parseStatement fuel

def parseExpressionStatement (fuel : Nat) : ParseM Stmt := do
  let fuel + 1 := fuel | outOfFuel
  let start := (← peek).span.start
  let expr ← parseExpression (inFunctionBody (parseBlock fuel)) (← budget)
  endStatement
  return .exprStmt (← spanFrom start) expr

def parseForOf (fuel : Nat) : ParseM Stmt := do
  let fuel + 1 := fuel | outOfFuel
  let start := (← advance).span.start
  let t ← peek
  if t.isIdent "await" then failAt t "'for await' is not supported"
  let _ ← expectPunct "("
  let keyword ← peek
  let kind ← if keyword.isKeyword "const" then pure VarKind.const
    else if keyword.isIdent "let" then pure VarKind.«let»
    else failAt keyword "tolean supports only a 'const' or 'let' declaration, or nothing, after 'for ('"
  discard advance
  let t ← peek
  if t.isPunct "[" then parseForOfPattern (inFunctionBody (parseBlock fuel)) (parseBranch fuel) start kind
  else
    if t.isPunct "{" then failAt t "object destructuring is not supported"
    let name ← readName
    let t ← peek
    unless t.isIdent "of" do failAt t "'for … in' loops are not supported"
    discard advance
    let iterable ← parseAssign (inFunctionBody (parseBlock fuel)) (← budget)
    let _ ← expectPunct ")"
    let body ← withLoop (parseBranch fuel)
    return .forOfStmt (← spanFrom start) kind name iterable body

/-- `for (init; test; update) body`, where `init` is absent or a declaration,
and `test` and `update` may be absent (ECMA-262 §14.7.4). No `;` is inserted
in the parentheses. -/
def parseFor (fuel : Nat) : ParseM Stmt := do
  let fuel + 1 := fuel | outOfFuel
  let start := (← advance).span.start
  let _ ← expectPunct "("
  let init ← unlessPunct ";" (parseForDeclaration (inFunctionBody (parseBlock fuel)))
  let _ ← expectPunct ";"
  let test ← unlessPunct ";" (do parseExpression (inFunctionBody (parseBlock fuel)) (← budget))
  let _ ← expectPunct ";"
  let update ← unlessPunct ")" (do parseExpression (inFunctionBody (parseBlock fuel)) (← budget))
  let _ ← expectPunct ")"
  let body ← withLoop (parseBranch fuel)
  return .forStmt (← spanFrom start) init test update body

def parseBlock (fuel : Nat) : ParseM Stmt := do
  let fuel + 1 := fuel | outOfFuel
  let start := (← expectPunct "{").span.start
  let body ← iterate (← budget) #[] (blockStep (parseStatement fuel))
  let _ ← expectPunct "}"
  return .block (← spanFrom start) body.toList

/-- A clause of a `switch`: `case test:` or `default:`, then its statements,
up to the next clause or the `}`. A test may not use `<` or `<<`, because a
`:` does not end the parser's search for a `>` after one, and the round trip
would then depend on the statements of the clause. -/
def parseClause (fuel : Nat) : ParseM (Option Expr × List Stmt) := do
  let fuel + 1 := fuel | outOfFuel
  let t ← advance
  let test ← if t.isKeyword "case" then do
      let e ← parseExpression (inFunctionBody (parseBlock fuel)) (← budget)
      unless e.lessFree do failAt t "a case test may not use '<' or '<<'"
      pure (some e)
    else if t.isKeyword "default" then pure none
    else unexpected t "'case', 'default' or '}'"
  let _ ← expectPunct ":"
  let body ← iterate (← budget) #[] (clauseStep (parseStatement fuel))
  return (test, body.toList)

end

/-! ### Declarations -/

def parseFunction (start : Pos) (exported : Bool) : ParseM Decl := do
  let (name, typeParams, params, returnType) ← parseSignature
  let body ← inFunctionBody (parseBlock (← budget))
  return .function (← spanFrom start) exported name typeParams params returnType body

def parseField : ParseM Field := do
  parseFieldWith parseType

def parseInterface (start : Pos) (exported : Bool) : ParseM Decl := do
  discard advance
  let name ← readName
  let typeParams ← parseTypeParams
  let t ← peek
  if t.isKeyword "extends" then failAt t "'extends' is not supported"
  let _ ← expectPunct "{"
  let fields ← iterate (← budget) #[] (blockStep parseField)
  let _ ← expectPunct "}"
  return .interface (← spanFrom start) exported name typeParams fields.toList

def parseTypeAlias (start : Pos) (exported : Bool) : ParseM Decl := do
  discard advance
  let name ← readName
  let typeParams ← parseTypeParams
  let _ ← expectPunct "="
  let type ← parseType (← budget)
  endStatement
  return .typeAlias (← spanFrom start) exported name typeParams type

/-- What an enum member must be: a name and a string. -/
def refuseEnumMember {A : Type} (t : Token) : ParseM A :=
  failAt t "tolean supports only enum members with a string value, such as 'A = \"a\"'"

/-- A member of a string enum: a name, `=`, a string, and the `,` after it,
unless the `}` comes. -/
def parseEnumMember : ParseM EnumMember := do
  let t ← peek
  let name ← readPropertyName
  let eq ← peek
  unless eq.isPunct "=" do refuseEnumMember eq
  discard advance
  let v ← advance
  let .string value := v.kind | refuseEnumMember v
  -- The member ends at its value, as in `tsc`; the `,` is not part of it.
  let span ← spanFrom t.span.start
  let next ← peek
  if next.isPunct "," then discard advance
  else if !next.isPunct "}" then unexpected next "',' or '}'"
  return { span, name, value }

/-- `enum`, a name and `{`, the members, and `}`. -/
def parseEnum (start : Pos) (exported : Bool) : ParseM Decl := do
  discard advance
  let name ← readName
  let _ ← expectPunct "{"
  let members ← iterate (← budget) #[] (blockStep parseEnumMember)
  let _ ← expectPunct "}"
  return .enum (← spanFrom start) exported name members.toList

/-- A parameter of a constructor: `readonly` before it declares a field. -/
def parseCtorParam (isField : Bool := false) : ParseM CtorParam := do
  let t ← peek
  let next ← peekAt 1
  let readonly := t.isIdent "readonly" && !next.newlineBefore && next.isAnyIdent
  if readonly then discard advance
  let param ← parseParam true isField
  -- The parameter's span starts at `readonly`, as in `tsc`.
  return { readonly, param := { param with span := ← spanFrom t.span.start } }

/-- What an error class must be: it may have at most one constructor, and its
body calls `super` with the message and assigns declared readonly fields in order. -/
def refuseClass {A : Type} (t : Token) : ParseM A :=
  failAt t ("tolean supports only 'class Name extends Error', with readonly fields and at most a constructor " ++
    "that calls super(message) before same-name field assignments")

def parseClassField : ParseM Field := do
  let t ← peek
  let field ← parseField
  unless field.readonly do
    failAt t "every ordinary class field must be readonly"
  if field.optional then failAt t "optional class fields are not supported"
  return field

def parseOrdinaryClassCtor : ParseM (List CtorParam × Stmt) := do
  discard advance
  let _ ← expectPunct "("
  let params ← iterate (← budget) #[] (listStep ")" (fun _ => pure ()) parseCtorParam)
  let _ ← expectPunct ")"
  let body ← inFunctionBody (parseBlock (← budget))
  return (params.toList, body)

def parseClassReturnAnnotation : ParseM (Option TypeExpr) := do
  if (← peek).isPunct ":" then
    discard advance
    return some (← parseReturnType)
  return none

def parseClassMethod : ParseM ClassMethod := do
  let t ← peek
  let name ← readPropertyName
  if name == "readonly" || name == "constructor" || name == "extends" then
    failAt t "this name is reserved for a class field, constructor or inheritance"
  let tp ← peek
  if tp.isPunct "<" then failAt tp "generic class methods are not supported"
  let _ ← expectPunct "("
  let params ← iterate (← budget) #[] (listStep ")" (fun _ => pure ()) (parseParam true))
  let _ ← expectPunct ")"
  let returnType ← parseClassReturnAnnotation
  let body ← inFunctionBody (parseBlock (← budget))
  return { span := ← spanFrom t.span.start, name, params := params.toList, returnType, body }

def parseClassMember : ParseM ClassMember := do
  let t ← peek
  if t.isPunct "}" then unexpected t "a class member"
  if t.isEof then unexpected t "'}'"
  if t.isKeyword "static" || t.isKeyword "private" || t.isKeyword "protected" || t.isKeyword "public" then
    failAt t "static and access-modified class members are not supported"
  if t.isPunct "#" then failAt t "private-name class members are not supported"
  if t.isIdent "get" || t.isIdent "set" then
    let next ← peekAt 1
    if next.isAnyIdent && !next.newlineBefore then
      failAt t "getters and setters are not supported"
  if t.isIdent "readonly" then
    return .field (← parseClassField)
  if t.isIdent "constructor" then
    let (params, body) ← parseOrdinaryClassCtor
    return .ctor params body
  if t.isKeyword "extends" then failAt t "ordinary class inheritance is not supported"
  return .method (← parseClassMethod)

/-- Read the separate readonly declarations before an error constructor. -/
def errorFieldStep (fields : Array CtorParam) : ParseM (Array CtorParam × Bool) := do
  let t ← peek
  if !t.isIdent "readonly" then return (fields, false)
  let field ← parseCtorParam (isField := true)
  unless field.readonly && !field.param.optional do
    failAt t "an error field must be a required readonly field"
  if fields.any (fun f => f.param.name == field.param.name) then
    failAt t "an error field is declared twice"
  endStatement
  return (fields.push field, true)

mutual

/-- Two type annotations are written the same way, apart from their spans.
The parser cannot resolve type names, so the translator checks what the
parameter's type means. -/
def sameType : TypeExpr → TypeExpr → Bool
  | .keyword _ a, .keyword _ b => a == b
  | .null _, .null _ => true
  | .literal _ (.string a), .literal _ (.string b) => a == b
  | .literal _ (.number a), .literal _ (.number b) => a == b
  | .literal _ (.bigint a), .literal _ (.bigint b) => a == b
  | .literal _ (.bool a), .literal _ (.bool b) => a == b
  | .ref _ a as, .ref _ b bs => a == b && sameTypes as bs
  | .array _ a, .array _ b => sameType a b
  | .indexed _ a k, .indexed _ b l => k == l && sameType a b
  | .union _ as, .union _ bs => sameTypes as bs
  | .paren _ a, .paren _ b => sameType a b
  | .tuple _ r as, .tuple _ q bs => r == q && sameTypes as bs
  | .object _ as, .object _ bs => sameFields as bs
  | _, _ => false

def sameTypes : List TypeExpr → List TypeExpr → Bool
  | [], [] => true
  | a :: as, b :: bs => sameType a b && sameTypes as bs
  | _, _ => false

def sameFields : List TypeField → List TypeField → Bool
  | [], [] => true
  | .field _ r n o a :: as, .field _ r' n' o' b :: bs =>
    r == r' && n == n' && o == o' && sameType a b && sameFields as bs
  | _, _ => false

end

/-- A separate declaration must have the same annotation as its constructor
parameter. -/
def errorFieldType : Option TypeExpr → Option TypeExpr → Bool
  | some a, some b => sameType a b
  | _, _ => false

/-- Mark declared fields readonly and retain their declaration spans for
diagnostics. The constructor checks still check the parameter's type. -/
def errorFieldParams (fields : Array CtorParam) (params : Array CtorParam) : Array CtorParam :=
  params.map fun p =>
    match fields.find? (fun f => f.param.name == p.param.name) with
    | none => p
    | some f => { p with readonly := true, param := { p.param with span := f.param.span } }

/-- Each separate declaration has one same-name parameter, and does not
redeclare a parameter property. -/
def errorFieldsOK (fields params : Array CtorParam) : Bool :=
  fields.all fun f =>
    let ps := params.filter (fun p => p.param.name == f.param.name)
    match ps[0]? with
    | none => false
    | some p => ps.size == 1 && !p.readonly && !p.param.optional &&
      errorFieldType f.param.type p.param.type

/-- TypeScript creates parameter-property fields before separately declared
fields. The normalized parameters must preserve that order. -/
def errorFieldOrderOK (fields params : Array CtorParam) : Bool :=
  ((errorFieldParams fields params).toList.filterMap fun p =>
    if p.readonly then some p.param.name else none) ==
  ((params.toList.filterMap fun p => if p.readonly then some p.param.name else none) ++
    fields.toList.map (·.param.name))

/-- The value of a single assignment to the runtime name. -/
def errorNameAssignment (t : Token) (pending : List String) (runtimeName : Option String) :
    ParseM ((List String × Option String) × Bool) := do
  if runtimeName.isSome then
    failAt t "an error constructor may assign this.name only once"
  let context ← get
  if context.target.year < 2022 && !pending.isEmpty then
    failAt t "before ES2022, assign this.name after the declared fields to preserve own-field order"
  let _ ← expectPunct "="
  let literal ← advance
  let .string value := literal.kind |
    failAt literal "this.name must be assigned a string literal"
  endStatement
  return ((pending, some value), true)

/-- Read one unconditional assignment. Removing the field from `pending`
rejects repeated assignments, and the final check rejects missing ones. -/
def errorAssignmentStep (state : List String × Option String) :
    ParseM ((List String × Option String) × Bool) := do
  let (pending, runtimeName) := state
  let t ← peek
  if t.isPunct "}" then return (state, false)
  unless t.isKeyword "this" do
    failAt t "after super(message), error fields require unconditional 'this.field = field;' assignments"
  discard advance
  let _ ← expectPunct "."
  let name ← readName
  if name == "name" then
    errorNameAssignment t pending runtimeName
  else do
    unless pending.contains name do
      failAt t "an error assignment must target an unassigned declared readonly field"
    unless pending.head? == some name do
      failAt t "assign error fields in declaration order so downlevel output preserves field order"
    let _ ← expectPunct "="
    let value ← readName
    unless value == name do
      failAt t "an error field assignment must use its same-name constructor parameter"
    endStatement
    return ((pending.filter (· != name), runtimeName), true)

/-- Read an error class. Separate readonly declarations and their same-name
assignments normalize to readonly constructor parameters. -/
def parseClass (start : Pos) (exported : Bool) : ParseM Decl := do
  discard advance
  let name ← readName
  let t ← peek
  unless t.isKeyword "extends" do refuseClass t
  discard advance
  let base ← peek
  unless base.isIdent "Error" do refuseClass base
  discard advance
  let _ ← expectPunct "{"
  let fields ← iterate (← budget) #[] errorFieldStep
  let t ← peek
  if t.isPunct "}" then
    unless fields.isEmpty do
      failAt t "declared error fields require a constructor and an assignment"
    discard advance
    return .errorClass (← spanFrom start) exported name none
  unless t.isIdent "constructor" do refuseClass t
  discard advance
  let _ ← expectPunct "("
  let params ← iterate (← budget) #[] (listStep ")" (fun _ => pure ()) parseCtorParam)
  unless errorFieldsOK fields params do
    failAt t "each error field needs one required same-name parameter with the same type annotation"
  unless errorFieldOrderOK fields params do
    failAt t "error field order must match parameter properties followed by separate declarations"
  let _ ← expectPunct ")"
  let _ ← expectPunct "{"
  let sup ← peek
  unless sup.isKeyword "super" do refuseClass sup
  discard advance
  let _ ← expectPunct "("
  let message ← parseExpression (inFunctionBody (parseBlock (← budget))) (← budget)
  let _ ← expectPunct ")"
  endStatement
  let (pending, runtimeName) ← iterate (← budget) (fields.toList.map (·.param.name), none) errorAssignmentStep
  unless pending.isEmpty do
    failAt sup "each declared error field must be assigned exactly once after super(message)"
  let t ← peek
  unless t.isPunct "}" do refuseClass t
  discard advance
  let _ ← expectPunct "}"
  return .errorClass (← spanFrom start) exported name
    (some ((errorFieldParams fields params).toList, message, runtimeName))

/-- An ordinary `class Name { … }` with readonly fields, a constructor and
methods. -/
def parseOrdinaryClass (start : Pos) (exported : Bool) : ParseM Decl := do
  discard advance
  let name ← readName
  let t ← peek
  requireFeature t .readonlyClasses
  if t.isKeyword "extends" then failAt t "ordinary class inheritance is not supported"
  let _ ← expectPunct "{"
  let members ← iterate (← budget) #[] (blockStep parseClassMember)
  let _ ← expectPunct "}"
  if members.toList.countP ClassMember.isCtor > 1 then
    failAt t "a class may declare exactly one constructor"
  return .classDecl {
    span := ← spanFrom start
    exported
    name
    members := members.toList
  }

/-- Dispatch to the established error-class parser or the ordinary-class
parser after checking the token that follows the class name. -/
def parseClassDeclaration (start : Pos) (exported : Bool) : ParseM Decl := do
  let base ← peekAt 2
  if base.isKeyword "extends" then parseClass start exported
  else parseOrdinaryClass start exported

/-- What `parseImport` refuses: every form of `import` outside the subset. -/
def refuseImport {A : Type} (t : Token) : ParseM A :=
  failAt t "tolean supports only 'import { a, b as c } from \"./file.ts\"', with no default or namespace import"

/-- `as b` after a name of an import or an export list: `b`, or none when no
`as` comes. -/
def readAlias : ParseM (Option String) := do
  if (← peek).isIdent "as" then
    discard advance
    let alias ← readName
    pure (some alias)
  else
    pure none

/-- The rest of one name of an import or an export list, after the name:
`as b` if it comes, then the `,` after it, unless the `}` comes. -/
def importTail (names : Array ImportName) (nameToken : Token) (typeOnly : Bool) (name : String) :
    ParseM (Array ImportName × Bool) := do
  let alias ← readAlias
  -- `type as b` reads as the name `as` with `type` before it, so `type`
  -- itself, renamed and without `type` before it, never comes here.
  if alias.isSome && !typeOnly && name == "type" then failAt nameToken "'type' may not be renamed"
  let names := names.push { span := nameToken.span, typeOnly, name, alias }
  let t ← peek
  if t.isPunct "," then discard advance
  else if !t.isPunct "}" then unexpected t "',' or '}'"
  return (names, true)

/-- One step of the loop over the names of an import: a name, with `type`
before it if it is a type, `as` and another name after it if it is renamed,
and the `,` after it, unless the `}` comes. `clauseType` is `import type`,
which marks every name. -/
def importStep (clauseType : Bool) (names : Array ImportName) : ParseM (Array ImportName × Bool) := do
  let t ← peek
  if t.isPunct "}" then return (names, false)
  let next ← peekAt 1
  -- `type` marks the name after it, unless it is the name itself.
  let typeOnly := t.isIdent "type" && next.isAnyIdent
  if typeOnly && clauseType then failAt t "'type' cannot mark a name of 'import type', which marks them all"
  if typeOnly then discard advance
  let nameToken ← peek
  let name ← readName
  importTail names nameToken (clauseType || typeOnly) name

/-- `import { a, type B } from "./x.ts";` and `import type { B } from "./x.ts";`.
Other forms of `import` leave the subset. -/
def parseImport (start : Pos) : ParseM Decl := do
  discard advance
  let mut clauseType := false
  if (← peek).isIdent "type" && (← peekAt 1).isPunct "{" then
    discard advance
    clauseType := true
  let t ← peek
  unless t.isPunct "{" do refuseImport t
  discard advance
  let names ← iterate (← budget) #[] (importStep clauseType)
  let close ← expectPunct "}"
  if names.isEmpty then failAt close "an import must name a function or an interface"
  let t ← peek
  unless t.isIdent "from" do unexpected t "'from'"
  discard advance
  let t ← advance
  let .string source := t.kind | unexpected t "a string"
  endStatement
  return .import (← spanFrom start) names.toList source

/-- `export { a, type B };` and `export { a } from "./x.ts";`, after the
`export`. `export type { … }` marks every name. Other forms of `export` leave
the subset. -/
def parseExportList (start : Pos) : ParseM Decl := do
  let mut clauseType := false
  if (← peek).isIdent "type" then
    discard advance
    clauseType := true
  discard advance
  let names ← iterate (← budget) #[] (importStep clauseType)
  let close ← expectPunct "}"
  if names.isEmpty then failAt close "an export list must name a function or a type"
  if !(← peek).isIdent "from" then
    endStatement
    return .exports (← spanFrom start) names.toList none
  discard advance
  let t ← advance
  let .string source := t.kind | unexpected t "a string"
  endStatement
  return .exports (← spanFrom start) names.toList (some source)

/-- An export list starts here: `{`, or `type {`. -/
def startsExportList : ParseM Bool := do
  let t ← peek
  return t.isPunct "{" || (t.isIdent "type" && (← peekAt 1).isPunct "{")

/-- A declaration after `export`, when `exported`, or a declaration or a
statement without it. `start` is where it starts, before any `export`. -/
def parseDeclBody (start : Pos) (exported : Bool) : ParseM Decl := do
  let t ← peek
  let next ← peekAt 1
  -- `interface` and `type` start a declaration only before a name on the same
  -- line, as in `tsc`.
  let nameFollows := next.isAnyIdent && !next.newlineBefore
  if t.isKeyword "function" then parseFunction start exported
  else if t.isIdent "interface" && nameFollows then parseInterface start exported
  else if t.isIdent "type" && nameFollows then parseTypeAlias start exported
  else if t.isKeyword "enum" then parseEnum start exported
  else if t.isKeyword "class" then parseClassDeclaration start exported
  else if exported then
    unless t.isKeyword "const" || t.isIdent "let" do
      failAt t "tolean supports 'export' only of a function, an interface, a type, an enum, a class or a variable"
    let decl ← parseVarDecl (inFunctionBody (parseBlock (← budget)))
    return .exportedVar (← spanFrom start) decl
  else return .stmt (← parseStatement (← budget))

def parseDecl : ParseM Decl := do
  let first ← peek
  let start := first.span.start
  if first.isKeyword "import" then return ← parseImport start
  let exported := first.isKeyword "export"
  if exported then discard advance
  if exported && (← startsExportList) then return ← parseExportList start
  parseDeclBody start exported

/-- One step of the loop over the declarations of a module, unless the end of
the file comes. -/
def declStep (decls : Array Decl) : ParseM (Array Decl × Bool) := do
  if (← peek).isEof then return (decls, false)
  return (decls.push (← parseDecl), true)

def parseModule : ParseM Module := do
  let decls ← iterate (← budget) #[] declStep
  return { decls := decls.toList }

end Parse

/-- A label as the first statement of an arrow body, as in `(x) => { a: 1 }`,
is most likely an object literal that was meant to be returned. -/
def Parse.hintArrowBlock (tokens : List Token) (e : ParseError) : ParseError :=
  if e.message != Parse.labelsRefused then e else
  let rec go : List Token → Bool
    | a :: rest@(b :: c :: d :: _) =>
      if a.isPunct "=>" && b.isPunct "{" && c.isAnyIdent && d.span.start == e.span.start then true
      else go rest
    | _ => false
  if go tokens then
    { e with message := e.message ++ "; an arrow body starting with { is a block, so write => ({ a: 1 }) to return an object" }
  else e

/-- Parse the tokens of a TypeScript module, refusing syntax newer than
`target`. The last token is `eof`. -/
def parseTokens (tokens : List Token) (target : Edition := .default) : Except ParseError Module :=
  let eof := tokens.getLastD { kind := .eof, span := ⟨⟨1, 1⟩, ⟨1, 1⟩⟩, newlineBefore := false }
  match Parse.parseModule.run { rest := tokens, left := tokens.length, eof, target } with
  | .ok m _ => .ok m
  | .error e _ => .error (Parse.hintArrowBlock tokens e)

/-- Parse the characters of a TypeScript module, refusing syntax newer than
`target`. The kernel runs this in time linear in the source. -/
def parseChars (chars : List Char) (target : Edition := .default) : Except ParseError Module := do
  parseTokens (← lexChars chars target).toList target

open Lean in
/-- `chars!"ab"` is `['a', 'b']`. Lean reads the string literal as its
characters when it elaborates the file.

A certificate writes its source this way, so that it reads as the source and
the kernel never reads a `String`. When the kernel reduces `String.toList` on
a string literal, it takes time quadratic in the length of the literal
(https://github.com/leanprover/lean4/issues/16012). The kernel encodes the
characters as UTF-8 bytes and decodes them again, and it reads an `Array` as
a list, so each step of that loop takes linear time. A 2.7 KB source did not
finish in five minutes. -/
macro "chars!" s:str : term => do
  let cs : Array (TSyntax `term) := s.getString.toList.toArray.map fun c => ⟨Syntax.mkCharLit c⟩
  `(([$cs,*] : List Char))

/-- The characters of `lines`, with a line break between two lines. -/
def joinLines : List (List Char) → List Char
  | [] => []
  | [line] => line
  | line :: rest => line ++ '\n' :: joinLines rest

/-- The parser gives `m` for the characters `chars`. The kernel can decide this,
and a certificate does, with `parseChars_eq_of_parsesTo`. -/
def parsesTo (chars : List Char) (target : Edition) (m : Module) : Bool :=
  match parseChars chars target with
  | .ok m' => Module.beq m' m
  | .error _ => false

theorem parseChars_eq_of_parsesTo {chars : List Char} {target : Edition} {m : Module}
    (h : parsesTo chars target m = true) : parseChars chars target = .ok m := by
  unfold parsesTo at h
  split at h
  · next m' hm => rw [hm, (Module.beq_iff m' m).mp h]
  · simp at h

/-- Parse a TypeScript module, refusing syntax newer than `target`. -/
def parse (source : String) (target : Edition := .default) : Except ParseError Module :=
  parseChars source.toList target

end tolean.TypeScript.Syntax
