import tolean.TypeScript.Syntax.Token

/-!
A conservative check of the tokens that may follow expression type arguments.
The parser can rule out type arguments when every possible closing `>` fails
TypeScript's follow-token test, without deciding whether the types parse.
-/
namespace tolean.TypeScript.Syntax.Parse

/-- TypeScript 6.0.3's `getBinaryOperatorPrecedence(token()) > 0`.
Contextual `as` and `satisfies` are identifiers in Tolean's lexer. At this
lookahead point TypeScript has not rescanned a slash as a regular expression,
so a regex token must retain the slash's binary-operator classification. -/
def typeArgumentFollowBinary : TokenKind → Bool
  | .ident name => name == "as" || name == "satisfies"
  | .keyword name => name == "in" || name == "instanceof"
  | .regexp .. => true
  | .punct symbol =>
    ["??", "||", "&&", "|", "^", "&", "==", "!=", "===", "!==",
      "<", ">", "<=", ">=", "<<", ">>", ">>>", "+", "-", "*", "/", "%", "**"].contains symbol
  | _ => false

/-- The expression starts that TypeScript 6.0.3's follow-token check needs.
Binary operators are handled separately by `canFollowTypeArgumentsInExpression`,
so their expression-recovery classification cannot affect its answer.
`import` needs one token of lookahead, as in TypeScript's
`nextTokenIsOpenParenOrLessThanOrDot`. -/
def typeArgumentFollowStartsExpression (kind : TokenKind) (next : Option TokenKind) : Bool :=
  match kind with
  | .ident _ | .number _ | .bigint _ | .string _ | .regexp .. => true
  | .keyword "import" => next.any fun k =>
    k == .punct "(" || k == .punct "<" || k == .punct "."
  | .keyword name =>
    ["this", "super", "null", "true", "false", "function", "class", "new",
      "delete", "typeof", "void"].contains name
  | .punct symbol => ["(", "[", "{", "/", "/=", "+", "-", "~", "!", "++", "--", "<"].contains symbol
  | .eof => false

/-- TypeScript 6.0.3's `canFollowTypeArgumentsInExpression`, on the tokens
that Tolean's lexer emits. The five exclusions take precedence over a line
break. Tolean's lexer splits `>=` into `>` and `=`, but TypeScript's
`reScanGreaterToken` reads them as one token, which cannot close type
arguments, so an `=` fails the test. Tolean does not check that the `=`
touches the `>`. When a space separates them, `tsc` does read type
arguments, but Tolean's parser then rejects the `=` anyway, because no
expression that Tolean reads before `= x` ends in a `>` that `tsc` could close. Raw template tokens are absent here: `Lex.tagsTemplate` rejects both
template forms after `>` before it lowers them to strings and concatenation.
A missing follow token is unknown, so it does not establish a comparison. -/
def canFollowTypeArgumentsInExpression : List Token → Bool
  | [] => true
  | t :: rest =>
    match t.kind with
    | .punct "(" => true
    | .punct "<" | .punct ">" | .punct "=" | .punct "+" | .punct "-" => false
    | _ => t.newlineBefore || typeArgumentFollowBinary t.kind ||
        !typeArgumentFollowStartsExpression t.kind (rest.head?.map (·.kind))

/-- A brace begins a block body. The separators cannot begin an expression
body either; retaining their refusal lets type and argument printers drop
a leading `|` or trailing `,` without exposing a new block-body refusal. -/
def blockArrowProbeHead (kind : Option TokenKind) : Bool :=
  kind == some (.punct "{") || kind == some (.punct "|") || kind == some (.punct ",")

/-- Some possible closing `>` passes TypeScript's follow-token check.

Every `>` before the enclosing group's end is a candidate, including those
inside balanced brackets. A comma cannot end this scan because it may
separate type arguments. The same top-level operators as the old scan rule
out a type list; inside brackets they may belong to a computed property.

The lexer splits `>>` and `>>>` into individual `>` tokens, so the scan tests
each possible closing point rather than only the first. A `>` before
another `>` or an `=` fails the follow-token test, as in `>>` and `>=`,
so only the last `>` of `>>` or `>>>` can pass.
After a candidate fails the follow-token test, later candidates still count.
Thus `b > c, d > (e)` cannot pass just because the first `>` is followed by
an identifier.

The probe also refuses a block-bodied arrow before its stopping point.
Printing the statements in that body can change the follow-token test for
an internal `>`. Expression-bodied arrows do not need this restriction. -/
def possibleTypeArgumentClose (depth : Nat) : List Token → Bool
  | [] => false
  | t :: rest =>
    match t.kind with
    | .eof => false
    | .punct "(" | .punct "[" | .punct "{" => possibleTypeArgumentClose (depth + 1) rest
    | .punct ")" | .punct "]" | .punct "}" =>
      if depth == 0 then false else possibleTypeArgumentClose (depth - 1) rest
    | .punct ";" | .punct "&&" | .punct "||" | .punct "??"
    | .punct "===" | .punct "!==" | .punct "==" | .punct "!="
    | .punct "+" | .punct "*" | .punct "/" | .punct "%" | .punct "**" =>
      if depth == 0 then false else possibleTypeArgumentClose depth rest
    | .punct ">" => canFollowTypeArgumentsInExpression rest || possibleTypeArgumentClose depth rest
    | .punct "=>" => blockArrowProbeHead (rest.head?.map (·.kind)) || possibleTypeArgumentClose depth rest
    | _ => possibleTypeArgumentClose depth rest

/-- Find the block-arrow refusal separately so that the guard can explain
it. The stopping points match `possibleTypeArgumentClose`, but a `>` does
not stop this scan. -/
def blockArrowInTypeArgumentProbe (depth : Nat) : List Token → Bool
  | [] => false
  | t :: rest =>
    match t.kind with
    | .eof => false
    | .punct "(" | .punct "[" | .punct "{" => blockArrowInTypeArgumentProbe (depth + 1) rest
    | .punct ")" | .punct "]" | .punct "}" =>
      if depth == 0 then false else blockArrowInTypeArgumentProbe (depth - 1) rest
    | .punct ";" | .punct "&&" | .punct "||" | .punct "??"
    | .punct "===" | .punct "!==" | .punct "==" | .punct "!="
    | .punct "+" | .punct "*" | .punct "/" | .punct "%" | .punct "**" =>
      if depth == 0 then false else blockArrowInTypeArgumentProbe depth rest
    | .punct "=>" =>
      (rest.head?.map (·.kind) == some (.punct "{")) || blockArrowInTypeArgumentProbe depth rest
    | _ => blockArrowInTypeArgumentProbe depth rest

end tolean.TypeScript.Syntax.Parse
