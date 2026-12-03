import tolean.TypeScript.Syntax.Parser

/-!
A syntax tree as TypeScript source, for the parser's round trip: the parser
reads the printed source as the same tree (`parseChars_reads`).

The printer writes one form for each node, so that the proof of the round
trip follows the tree:

- Every statement and every declaration has a line of its own, and every
  statement ends in `;`. So no `;` is inserted.
- An expression breaks across lines between statements in a block arrow
  body, and between the name
  `async` and the `(` of a call of it. ECMA-262 reads `async (1)` on one line
  as a call. But on one line, `tsc` can read `async (` as the start of an
  async arrow function, such as `async () : T => …`, and so the parser
  refuses `async (…)` before a `:` or with a spread as its first argument
  (`refuseAsyncArrowLookalike`). ECMA-262
  §15.9 lets no line break come between `async` and the parameters of an
  async arrow function, and `tsc` reads none after one either. So `async`,
  then a line break, then `(`, is a call in both, and the parser reads it.
  Other expression boundaries stay on one line, so the printer respects
  the standard's `[no LineTerminator here]` rules.
- The printer builds lines of words, and `render` writes them with one space
  between two words. A word is one token, or the `>` and `=` tokens of a
  `>=` or a `>>`, which the parser reads as tokens that touch. So no two
  words run together. The empty word `lineBreak` stands for a line break.
- A parenthesis stands only where the tree has a `paren` node, as the parser
  keeps them.
- A string is printed in double quotes, with an escape only for `"`, `\`, `\n`,
  `\r`, U+2028 and U+2029, the characters that cannot stand in it as
  themselves.

The parser keeps where each node starts and stops, and the printed source puts
it elsewhere. So the round trip compares the trees with `erase`, which sets
every span to the same value.
-/
namespace tolean.TypeScript.Syntax

open tolean

/-! ### Printing -/

/-- One character of a string literal: itself, or its escape. -/
def escChar (c : Char) : String :=
  if c == '"' then "\\\"" else if c == '\\' then "\\\\" else if c == '\n' then "\\n"
  else if c == '\r' then "\\r" else if c.toNat == 0x2028 then "\\u2028"
  else if c.toNat == 0x2029 then "\\u2029" else c.toString

/-- `s` as a string literal in double quotes. -/
def quote (s : String) : String := "\"" ++ String.join (s.toList.map escChar) ++ "\""

/-- Tokens with no space between them. A word is one token, except that the
parser reads `>=`, `>>`, `>>>`, `>>=` and `>>>=` as `>` and `=` tokens that
touch. -/
abbrev Word := List TokenKind

/-- A line: how many steps it is indented, and its words. -/
abbrev Line := Nat × List Word

def keywordWord (w : String) : Word := [.keyword w]
def identWord (n : String) : Word := [.ident n]
def punctWord (p : String) : Word := [.punct p]

/-- A line break inside a line. It is the empty word, because it has no
tokens. `render` ends the line there and writes the words after it on the
next line, further in. -/
def lineBreak : Word := []

/-- The line break between the callee and the `(` of a call: one after the
name `async`, so that `tsc` reads a call, and none after any other callee. -/
def callBreak : Expr → List Word
  | .ident _ "async" => [lineBreak]
  | _ => []

/-- A property name after `.`, or a field name: a reserved word is a keyword
token, and any other name an identifier. -/
def propertyName (n : String) : Word :=
  if Lex.reservedWords.contains n then keywordWord n else identWord n

/-- An operator's symbol. A symbol that starts with `>` is its `>` and `=`
tokens, touching, and a word such as `instanceof` is a keyword. -/
def symbol (s : String) : Word :=
  if s.startsWith ">" then s.toList.map fun c => .punct c.toString
  else if Lex.reservedWords.contains s then keywordWord s
  else punctWord s

/-- `items`, with `sep` between two of them. -/
def separated (sep : String) : List (List Word) → List Word
  | [] => []
  | [item] => item
  | item :: rest => item ++ punctWord sep :: separated sep rest

/-- `items` between `open` and `close`, with a `,` between two of them. -/
def enclose (open_ close : String) (items : List (List Word)) : List Word :=
  punctWord open_ :: separated "," items ++ [punctWord close]

def LitType.words : LitType → List Word
  | .string value => [[.string value]]
  | .number text => [[.number text]]
  | .bigint text => [[.bigint text]]
  | .bool b => [keywordWord (if b then "true" else "false")]

mutual

def TypeExpr.words : TypeExpr → List Word
  | .predicate _ parameter target => identWord parameter :: identWord "is" :: target.words
  | .keyword _ name => [if name == "void" then keywordWord name else identWord name]
  | .null _ => [keywordWord "null"]
  | .literal _ lit => lit.words
  | .ref _ name [] => [identWord name]
  | .ref _ name args => identWord name :: punctWord "<" :: separated "," (TypeExpr.wordsOf args) ++ [punctWord ">"]
  | .array _ elem => elem.words ++ [punctWord "[", punctWord "]"]
  | .indexed _ receiver key => receiver.words ++ [punctWord "[", [.string key], punctWord "]"]
  -- A union of one member is `| T`, as `type A = | T` writes it.
  | .union _ [member] => punctWord "|" :: member.words
  | .union _ members => separated "|" (TypeExpr.wordsOf members)
  | .paren _ inner => punctWord "(" :: inner.words ++ [punctWord ")"]
  | .tuple _ readonly elems =>
    (if readonly then [identWord "readonly"] else []) ++
      punctWord "[" :: separated "," (TypeExpr.wordsOf elems) ++ [punctWord "]"]
  | .object _ fields =>
    punctWord "{" :: TypeField.wordsOf fields ++ [punctWord "}"]

def TypeField.words : TypeField → List Word
  | .field _ readonly name optional type =>
    (if readonly then [identWord "readonly"] else []) ++ [propertyName name] ++
      (if optional then [punctWord "?"] else []) ++ punctWord ":" :: type.words ++ [punctWord ";"]

def TypeField.wordsOf : List TypeField → List Word
  | [] => []
  | field :: fields => field.words ++ TypeField.wordsOf fields

def TypeExpr.wordsOf : List TypeExpr → List (List Word)
  | [] => []
  | t :: ts => t.words :: TypeExpr.wordsOf ts

end

/-- The type arguments of a `new`: none, or `<A, B>`. -/
def typeArgWords : List TypeExpr → List Word
  | [] => []
  | args => punctWord "<" :: separated "," (TypeExpr.wordsOf args) ++ [punctWord ">"]

/-- `: T` after a name or a parameter list, when the type is there. -/
def typeAnnotation : Option TypeExpr → List Word
  | some t => punctWord ":" :: t.words
  | none => []

/-- The `?` of an optional parameter. -/
def optionalMark : Bool → List Word
  | true => [punctWord "?"]
  | false => []

def Param.words (p : Param) : List Word := identWord p.name :: (optionalMark p.optional ++ typeAnnotation p.type)

/-- The places of an array binding, with a comma between two places. -/
def patternElemWords : List (Option String) → List Word
  | [] => []
  | [x] => (x.map identWord).toList
  | x :: xs => (x.map identWord).toList ++ punctWord "," :: patternElemWords xs

/-- `[a, , b, ...rest]`. -/
def ArrayPattern.words (p : ArrayPattern) : List Word :=
  punctWord "[" :: patternElemWords p.elems ++
    (match p.rest with
     | some r => (if p.elems.isEmpty then [] else [punctWord ","]) ++ [punctWord "...", identWord r]
     | none => []) ++ [punctWord "]"]

/-- A callback parameter retains its binding instead of inventing a name. -/
def Param.bindingWords (p : Param) : List Word :=
  match p.pattern with
  | none => p.words
  | some pattern => pattern.words ++ typeAnnotation p.type

/-- `readonly id: string`, a parameter of the constructor of an error class. -/
def CtorParam.words (p : CtorParam) : List Word :=
  (if p.readonly then [identWord "readonly"] else []) ++ p.param.words

/-- The parameters of an arrow function: one name, when the source has no
parentheses around it, or the list in parentheses. -/
def arrowParams : Bool → List Param → List Word
  | false, [p] => [identWord p.name]
  | _, params => enclose "(" ")" (params.map Param.bindingWords)

def PropKey.words : PropKey → List Word
  | .ident name => [propertyName name]
  | .string value => [[.string value]]
  | .number text => [[.number text]]

/-- `const` is a reserved word, and `let` an identifier. -/
def VarKind.word : VarKind → Word
  | .const => keywordWord "const"
  | .«let» => identWord "let"

/-- `<A, B>` after the name of a generic function, or nothing. -/
def typeParamWords : List String → List Word
  | [] => []
  | n :: more => enclose "<" ">" ((n :: more).map fun k => [identWord k])

/-- Join statement lines inside an expression, with a line break between
each pair of lines. The renderer gives these lines one flat indent. -/
def joinWordLines : List (List Word) → List Word
  | [] => []
  | [line] => line
  | line :: more => line ++ lineBreak :: joinWordLines more

/-- Whether the expression starts with a unary `+` or `-` token. Parentheses
and prefix updates have their own first token. -/
def Expr.startsSign : Expr → Bool
  | .unary _ .plus _ | .unary _ .neg _ => true
  | .member _ e _ | .optMember _ e _ | .index _ e _ | .optIndex _ e _
  | .call _ e _ | .postfix _ _ e | .binary _ _ e _ | .cond _ e _ _
  | .assign _ _ e _ | .asConst _ e | .satisfies _ e _ => e.startsSign
  | _ => false

/-- A typed declaration without a value can end at the line break before
a unary sign. Keep that boundary free of an inserted semicolon: after a
generic type's final `>`, the semicolon would change the type-argument probe. -/
def Stmt.omitSemiBefore : Stmt → List Stmt → Bool
  | .varDecl _ ⟨_, _, some t, none⟩, .exprStmt _ e :: _ =>
    t.words.flatten.getLast? == some (.punct ">") && e.startsSign
  | _, _ => false

mutual

def Expr.words : Expr → List Word
  | .ident _ name => [identWord name]
  | .number _ text => [[.number text]]
  | .bigint _ text => [[.bigint text]]
  | .string _ value => [[.string value]]
  | .regexp _ source target flags => [[.regexp source target flags]]
  | .bool _ b => [keywordWord (if b then "true" else "false")]
  | .null _ => [keywordWord "null"]
  | .this _ => [keywordWord "this"]
  | .array _ elems => enclose "[" "]" (Expr.wordsOf elems)
  | .object _ props => enclose "{" "}" (Property.wordsOf props)
  | .paren _ inner => punctWord "(" :: inner.words ++ [punctWord ")"]
  | .member _ obj name => obj.words ++ [punctWord ".", propertyName name]
  | .optMember _ obj name => obj.words ++ [punctWord "?.", propertyName name]
  | .index _ obj idx => obj.words ++ punctWord "[" :: idx.words ++ [punctWord "]"]
  | .optIndex _ obj idx => obj.words ++ punctWord "?." :: punctWord "[" :: idx.words ++ [punctWord "]"]
  | .call _ callee args => callee.words ++ callBreak callee ++ enclose "(" ")" (Expr.wordsOf args)
  | .unary _ op arg => symbol op.symbol :: arg.words
  | .prefix _ op arg => punctWord op.symbol :: arg.words
  | .postfix _ op arg => arg.words ++ [punctWord op.symbol]
  | .binary _ op lhs rhs => lhs.words ++ symbol op.symbol :: rhs.words
  | .cond _ test a b => test.words ++ punctWord "?" :: a.words ++ punctWord ":" :: b.words
  | .assign _ op target value => target.words ++ symbol op.symbol :: value.words
  | .arrow _ parens params body => arrowParams parens params ++ punctWord "=>" :: body.words
  | .arrowBlock _ parens params body => arrowParams parens params ++ punctWord "=>" :: body.blockWords
  | .asConst _ e => e.words ++ [identWord "as", keywordWord "const"]
  | .satisfies _ e type => e.words ++ identWord "satisfies" :: type.words
  | .new _ callee typeArgs args =>
    keywordWord "new" :: identWord callee :: typeArgWords typeArgs ++ enclose "(" ")" (Expr.wordsOf args)
  | .spread _ e => punctWord "..." :: e.words

def Expr.wordsOf : List Expr → List (List Word)
  | [] => []
  | e :: es => e.words :: Expr.wordsOf es

def Property.words : Property → List Word
  | .shorthand _ name => [identWord name]
  | .keyValue _ key value => key.words ++ punctWord ":" :: value.words
  | .spread _ value => punctWord "..." :: value.words

def Property.wordsOf : List Property → List (List Word)
  | [] => []
  | p :: ps => p.words :: Property.wordsOf ps


/-- The words of a statement inside an expression. A line break separates
the lines that `Stmt.lines` gives. -/
def Stmt.blockWords : Stmt → List Word
  | .varDecl _ ⟨kind, name, type, init⟩ =>
    [kind.word, identWord name] ++ typeAnnotation type ++
      (match init with | some e => punctWord "=" :: e.words | none => []) ++ [punctWord ";"]
  | .destructure _ kind p type init =>
    [kind.word] ++ p.words ++ typeAnnotation type ++ punctWord "=" :: init.words ++ [punctWord ";"]
  | .objectDestructure _ kind p type init =>
    [kind.word] ++ p.words ++ typeAnnotation type ++ punctWord "=" :: init.words ++ [punctWord ";"]
  | .exprStmt _ e => e.words ++ [punctWord ";"]
  | .returnStmt _ none => [keywordWord "return", punctWord ";"]
  | .returnStmt _ (some e) => keywordWord "return" :: e.words ++ [punctWord ";"]
  | .ifStmt _ test t none =>
    keywordWord "if" :: punctWord "(" :: test.words ++ [punctWord ")", lineBreak] ++ t.blockWords
  | .ifStmt _ test t (some e) =>
    keywordWord "if" :: punctWord "(" :: test.words ++ [punctWord ")", lineBreak] ++ t.blockWords ++
      lineBreak :: keywordWord "else" :: lineBreak :: e.blockWords
  | .forOfStmt _ kind name iterable body =>
    keywordWord "for" :: punctWord "(" :: kind.word :: identWord name :: identWord "of" :: iterable.words ++
      [punctWord ")", lineBreak] ++ body.blockWords
  | .forOfPattern _ kind p iterable body =>
    keywordWord "for" :: punctWord "(" :: kind.word :: p.words ++ identWord "of" :: iterable.words ++
      [punctWord ")", lineBreak] ++ body.blockWords
  | .forStmt _ init test update body =>
    keywordWord "for" :: punctWord "(" ::
      (match init with
        | some ⟨kind, name, type, init⟩ =>
          [kind.word, identWord name] ++ typeAnnotation type ++
            (match init with | some e => punctWord "=" :: e.words | none => []) ++ [punctWord ";"]
        | none => [punctWord ";"]) ++
      (match test with | some e => e.words | none => []) ++ punctWord ";" ::
      (match update with | some e => e.words | none => []) ++ [punctWord ")", lineBreak] ++ body.blockWords
  | .whileStmt _ test body =>
    keywordWord "while" :: punctWord "(" :: test.words ++ [punctWord ")", lineBreak] ++ body.blockWords
  | .block _ body => punctWord "{" :: lineBreak :: Stmt.blockWordsOf body ++ [punctWord "}"]
  | .breakStmt _ => [keywordWord "break", punctWord ";"]
  | .continueStmt _ => [keywordWord "continue", punctWord ";"]
  | .empty _ => [punctWord ";"]
  | .switchStmt _ disc clauses =>
    keywordWord "switch" :: punctWord "(" :: disc.words ++ [punctWord ")", punctWord "{", lineBreak] ++
      Stmt.clauseBlockWords clauses ++ [punctWord "}"]
  | .throwStmt _ e => keywordWord "throw" :: e.words ++ [punctWord ";"]
  | .tryCatch _ b n h =>
    keywordWord "try" :: lineBreak :: b.blockWords ++
      [lineBreak, keywordWord "catch", punctWord "(", identWord n, punctWord ")", lineBreak] ++ h.blockWords
  | .funDecl _ name typeParams params returnType body =>
    keywordWord "function" :: identWord name :: typeParamWords typeParams ++
      enclose "(" ")" (params.map Param.words) ++ typeAnnotation returnType ++ lineBreak :: body.blockWords

def Stmt.blockWordsOf : List Stmt → List Word
  | [] => []
  | s :: ss =>
    (if s.omitSemiBefore ss then s.blockWords.dropLast else s.blockWords) ++
      lineBreak :: Stmt.blockWordsOf ss

def Stmt.clauseBlockWords : List (Option Expr × List Stmt) → List Word
  | [] => []
  | (test, body) :: cs =>
    (match test with
      | some e => keywordWord "case" :: e.words ++ [punctWord ":", lineBreak]
      | none => [keywordWord "default", punctWord ":", lineBreak]) ++
      Stmt.blockWordsOf body ++ Stmt.clauseBlockWords cs

end

def VarDecl.words (d : VarDecl) : List Word :=
  [d.kind.word, identWord d.name] ++ typeAnnotation d.type ++
    (match d.init with | some e => punctWord "=" :: e.words | none => []) ++ [punctWord ";"]

/-- `const [a, b]: T = init;`. -/
def destructureWords (kind : VarKind) (p : ArrayPattern) (type : Option TypeExpr) (init : Expr) :
    List Word :=
  [kind.word] ++ p.words ++ typeAnnotation type ++ punctWord "=" :: init.words ++ [punctWord ";"]

def objectDestructureWords (kind : VarKind) (p : Expr) (type : Option TypeExpr) (init : Expr) :
    List Word :=
  [kind.word] ++ p.words ++ typeAnnotation type ++ punctWord "=" :: init.words ++ [punctWord ";"]

/-- The words of `e`, or none when it is absent. -/
def optWords : Option Expr → List Word
  | some e => e.words
  | none => []

/-- The first part of a counted `for`, with the `;` after it. -/
def forInitWords : Option VarDecl → List Word
  | some d => d.words
  | none => [punctWord ";"]

/-- `case test :`, or `default :`. -/
def clauseHead : Option Expr → List Word
  | some e => keywordWord "case" :: e.words ++ [punctWord ":"]
  | none => [keywordWord "default", punctWord ":"]

mutual

/-- The lines of a statement, `depth` steps in. -/
def Stmt.lines (depth : Nat) : Stmt → List Line
  | .varDecl _ d => [(depth, d.words)]
  | .destructure _ kind p type init => [(depth, destructureWords kind p type init)]
  | .objectDestructure _ kind p type init =>
    [(depth, objectDestructureWords kind p type init)]
  | .exprStmt _ e => [(depth, e.words ++ [punctWord ";"])]
  | .returnStmt _ none => [(depth, [keywordWord "return", punctWord ";"])]
  | .returnStmt _ (some e) => [(depth, keywordWord "return" :: e.words ++ [punctWord ";"])]
  | .ifStmt _ test t none =>
    (depth, keywordWord "if" :: punctWord "(" :: test.words ++ [punctWord ")"]) :: t.lines (depth + 1)
  | .ifStmt _ test t (some e) =>
    (depth, keywordWord "if" :: punctWord "(" :: test.words ++ [punctWord ")"]) :: t.lines (depth + 1) ++
      (depth, [keywordWord "else"]) :: e.lines (depth + 1)
  | .forOfStmt _ kind name iterable body =>
    (depth, keywordWord "for" :: punctWord "(" :: kind.word :: identWord name :: identWord "of" :: iterable.words ++
      [punctWord ")"]) :: body.lines (depth + 1)
  | .forOfPattern _ kind p iterable body =>
    (depth, keywordWord "for" :: punctWord "(" :: kind.word :: p.words ++ identWord "of" :: iterable.words ++
      [punctWord ")"]) :: body.lines (depth + 1)
  | .forStmt _ init test update body =>
    (depth, keywordWord "for" :: punctWord "(" :: forInitWords init ++ optWords test ++ punctWord ";" ::
      optWords update ++ [punctWord ")"]) :: body.lines (depth + 1)
  | .whileStmt _ test body =>
    (depth, keywordWord "while" :: punctWord "(" :: test.words ++ [punctWord ")"]) :: body.lines (depth + 1)
  | .block _ body => (depth, [punctWord "{"]) :: Stmt.linesOf (depth + 1) body ++ [(depth, [punctWord "}"])]
  | .breakStmt _ => [(depth, [keywordWord "break", punctWord ";"])]
  | .continueStmt _ => [(depth, [keywordWord "continue", punctWord ";"])]
  | .empty _ => [(depth, [punctWord ";"])]
  | .switchStmt _ disc clauses =>
    (depth, keywordWord "switch" :: punctWord "(" :: disc.words ++ [punctWord ")", punctWord "{"]) ::
      Stmt.clauseLines (depth + 1) clauses ++ [(depth, [punctWord "}"])]
  | .throwStmt _ e => [(depth, keywordWord "throw" :: e.words ++ [punctWord ";"])]
  | .tryCatch _ b n h =>
    (depth, [keywordWord "try"]) :: b.lines depth ++
      (depth, [keywordWord "catch", punctWord "(", identWord n, punctWord ")"]) :: h.lines depth
  | .funDecl _ name typeParams params returnType body =>
    (depth, keywordWord "function" :: identWord name :: typeParamWords typeParams ++
      enclose "(" ")" (params.map Param.words) ++ typeAnnotation returnType) :: body.lines depth

def Stmt.linesOf (depth : Nat) : List Stmt → List Line
  | [] => []
  | s :: ss =>
    (if s.omitSemiBefore ss then [(depth, s.blockWords.dropLast)] else s.lines depth) ++
      Stmt.linesOf depth ss

/-- The clauses of a `switch`: the head of each on a line of its own, and its
statements one step further in. -/
def Stmt.clauseLines (depth : Nat) : List (Option Expr × List Stmt) → List Line
  | [] => []
  | (test, body) :: cs => (depth, clauseHead test) :: Stmt.linesOf (depth + 1) body ++ Stmt.clauseLines depth cs

end

def Field.words (f : Field) : List Word :=
  (if f.readonly then [identWord "readonly"] else []) ++ [propertyName f.name] ++
    (if f.optional then [punctWord "?"] else []) ++ punctWord ":" :: f.type.words ++ [punctWord ";"]

/-- `Name = "value",`. A `,` may follow the last member too. -/
def EnumMember.words (m : EnumMember) : List Word :=
  [propertyName m.name, punctWord "=", [.string m.value], punctWord ","]

def ClassMethod.lines (depth : Nat) (m : ClassMethod) : List Line :=
  (depth, [propertyName m.name] ++ enclose "(" ")" (m.params.map Param.words) ++
    typeAnnotation m.returnType) :: m.body.lines depth

def ClassMember.lines (depth : Nat) : ClassMember → List Line
  | .field f => [(depth, f.words)]
  | .ctor params body =>
    (depth, identWord "constructor" :: enclose "(" ")" (params.map CtorParam.words)) :: body.lines depth
  | .method m => ClassMethod.lines depth m

/-- `as a` after a name, or nothing. -/
def aliasWords : Option String → List Word
  | some a => [identWord "as", identWord a]
  | none => []

def ImportName.words (n : ImportName) : List Word :=
  (if n.typeOnly then [identWord "type", identWord n.name] else [identWord n.name]) ++ aliasWords n.alias

def exportWords (exported : Bool) : List Word := if exported then [keywordWord "export"] else []

def ClassDecl.lines (d : ClassDecl) : List Line :=
  (0, exportWords d.exported ++ [keywordWord "class", identWord d.name, punctWord "{"]) ::
    d.members.flatMap (ClassMember.lines 1) ++ [(0, [punctWord "}"])]

/-- `from "source"` after the names of an export list, when it has a source. -/
def fromWords : Option String → List Word
  | some source => [identWord "from", [.string source]]
  | none => []

/-- The optional assignment of an error's runtime name. -/
def errorNameWords : Option String → List Word
  | none => []
  | some name => [keywordWord "this", punctWord ".", identWord "name", punctWord "=",
      [.string name], punctWord ";"]

/-- The lines of the constructor of an error class, inside the class:
`constructor(params) {`, then its message and name, then `}`. -/
def ctorLines : Option ErrorCtor → List Line
  | none => []
  | some (params, message, runtimeName) =>
    [(1, identWord "constructor" :: enclose "(" ")" (params.map CtorParam.words) ++ [punctWord "{"]),
      (2, keywordWord "super" :: punctWord "(" :: message.words ++
        ([punctWord ")", punctWord ";"] ++ errorNameWords runtimeName)),
      (1, [punctWord "}"])]

def Decl.lines : Decl → List Line
  | .import _ names source =>
    [(0, keywordWord "import" :: enclose "{" "}" (names.map ImportName.words) ++
      [identWord "from", [.string source], punctWord ";"])]
  | .exports _ names source =>
    [(0, keywordWord "export" :: enclose "{" "}" (names.map ImportName.words) ++
      fromWords source ++ [punctWord ";"])]
  | .function _ exported name typeParams params returnType body =>
    (0, exportWords exported ++ keywordWord "function" :: identWord name :: typeParamWords typeParams ++
      enclose "(" ")" (params.map Param.words) ++ typeAnnotation returnType) :: body.lines 0
  | .interface _ exported name typeParams fields =>
    (0, exportWords exported ++ identWord "interface" :: identWord name :: typeParamWords typeParams ++
      [punctWord "{"]) :: fields.map (fun f => (1, f.words)) ++ [(0, [punctWord "}"])]
  | .typeAlias _ exported name typeParams type =>
    [(0, exportWords exported ++ identWord "type" :: identWord name :: typeParamWords typeParams ++
      punctWord "=" :: type.words ++ [punctWord ";"])]
  | .enum _ exported name members =>
    (0, exportWords exported ++ [keywordWord "enum", identWord name, punctWord "{"]) ::
      members.map (fun m => (1, m.words)) ++ [(0, [punctWord "}"])]
  | .classDecl d => d.lines
  | .errorClass _ exported name ctor =>
    (0, exportWords exported ++
      [keywordWord "class", identWord name, keywordWord "extends", identWord "Error", punctWord "{"]) ::
      ctorLines ctor ++ [(0, [punctWord "}"])]
  | .exportedVar _ d => [(0, keywordWord "export" :: d.words)]
  | .stmt s => s.lines 0

def Module.lines (m : Module) : List Line := m.decls.flatMap Decl.lines

/-! ### Rendering -/

def TokenKind.text : TokenKind → String
  | .ident s | .keyword s | .number s | .bigint s | .punct s => s
  | .string value => quote value
  | .regexp source _ flags => "/" ++ source ++ "/" ++ flags
  | .eof => ""

def Word.text (w : Word) : String := String.join (w.map TokenKind.text)

/-- Words one space apart. At a `lineBreak`, the words after it go on a new
line that starts with `indent`. -/
def wordsText (indent : String) : List Word → String
  | [] => ""
  | [] :: ws => "\n" ++ indent ++ wordsText indent ws
  | [w] => Word.text w
  | w :: [] :: ws => Word.text w ++ wordsText indent ([] :: ws)
  | w :: ws => Word.text w ++ " " ++ wordsText indent ws

/-- A line as text, `2 * depth` spaces in. The rest of a line after a
`lineBreak` is two steps further in. -/
def Line.text (l : Line) : String :=
  "".pushn ' ' (2 * l.1) ++ wordsText ("".pushn ' ' (2 * l.1 + 4)) l.2

/-- The lines as source: each line ends in a line break. -/
def render (lines : List Line) : String := String.join (lines.map (·.text ++ "\n"))

/-- The module as source. -/
def Module.source (m : Module) : String := render m.lines

/-! ### Erasing spans -/

/-- The span that `erase` puts on every node. -/
def noSpan : Span := ⟨⟨0, 0⟩, ⟨0, 0⟩⟩

mutual

def TypeExpr.erase : TypeExpr → TypeExpr
  | .predicate _ parameter target => .predicate noSpan parameter target.erase
  | .keyword _ name => .keyword noSpan name
  | .null _ => .null noSpan
  | .literal _ lit => .literal noSpan lit
  | .ref _ name args => .ref noSpan name (TypeExpr.eraseAll args)
  | .array _ elem => .array noSpan elem.erase
  | .indexed _ receiver key => .indexed noSpan receiver.erase key
  | .union _ members => .union noSpan (TypeExpr.eraseAll members)
  | .paren _ inner => .paren noSpan inner.erase
  | .tuple _ readonly elems => .tuple noSpan readonly (TypeExpr.eraseAll elems)
  | .object _ fields => .object noSpan (TypeField.eraseAll fields)

def TypeExpr.eraseAll : List TypeExpr → List TypeExpr
  | [] => []
  | t :: ts => t.erase :: TypeExpr.eraseAll ts

def TypeField.erase (field : TypeField) : TypeField :=
  match field with
  | .field _ readonly name optional type => .field noSpan readonly name optional type.erase

def TypeField.eraseAll : List TypeField → List TypeField
  | [] => []
  | field :: fields => field.erase :: TypeField.eraseAll fields

end

def Param.erase (p : Param) : Param := { p with span := noSpan, type := p.type.map TypeExpr.erase }

def CtorParam.erase (p : CtorParam) : CtorParam := { p with param := p.param.erase }

mutual

def Expr.erase : Expr → Expr
  | .ident _ name => .ident noSpan name
  | .number _ text => .number noSpan text
  | .bigint _ text => .bigint noSpan text
  | .string _ value => .string noSpan value
  | .regexp _ source target flags => .regexp noSpan source target flags
  | .bool _ b => .bool noSpan b
  | .null _ => .null noSpan
  | .this _ => .this noSpan
  | .array _ elems => .array noSpan (Expr.eraseAll elems)
  | .object _ props => .object noSpan (Property.eraseAll props)
  | .paren _ inner => .paren noSpan inner.erase
  | .member _ obj name => .member noSpan obj.erase name
  | .optMember _ obj name => .optMember noSpan obj.erase name
  | .index _ obj idx => .index noSpan obj.erase idx.erase
  | .optIndex _ obj idx => .optIndex noSpan obj.erase idx.erase
  | .call _ callee args => .call noSpan callee.erase (Expr.eraseAll args)
  | .unary _ op arg => .unary noSpan op arg.erase
  | .prefix _ op arg => .prefix noSpan op arg.erase
  | .postfix _ op arg => .postfix noSpan op arg.erase
  | .binary _ op lhs rhs => .binary noSpan op lhs.erase rhs.erase
  | .cond _ test a b => .cond noSpan test.erase a.erase b.erase
  | .assign _ op target value => .assign noSpan op target.erase value.erase
  | .arrow _ parens params body => .arrow noSpan parens (params.map Param.erase) body.erase
  | .arrowBlock _ parens params body => .arrowBlock noSpan parens (params.map Param.erase) body.eraseIn
  | .asConst _ e => .asConst noSpan e.erase
  | .satisfies _ e type => .satisfies noSpan e.erase type.erase
  | .new _ callee typeArgs args => .new noSpan callee (TypeExpr.eraseAll typeArgs) (Expr.eraseAll args)
  | .spread _ e => .spread noSpan e.erase

def Expr.eraseAll : List Expr → List Expr
  | [] => []
  | e :: es => e.erase :: Expr.eraseAll es

def Property.erase : Property → Property
  | .shorthand _ name => .shorthand noSpan name
  | .keyValue _ key value => .keyValue noSpan key value.erase
  | .spread _ value => .spread noSpan value.erase

def Property.eraseAll : List Property → List Property
  | [] => []
  | p :: ps => p.erase :: Property.eraseAll ps


/-- `Stmt.erase`, for the body of an arrow function in braces inside an
expression. -/
def Stmt.eraseIn : Stmt → Stmt
  | .varDecl _ ⟨kind, name, type, init⟩ =>
    .varDecl noSpan ⟨kind, name, type.map TypeExpr.erase, Expr.eraseOpt init⟩
  | .destructure _ kind p type init => .destructure noSpan kind p (type.map TypeExpr.erase) init.erase
  | .objectDestructure _ kind p type init => .objectDestructure noSpan kind p.erase (type.map TypeExpr.erase) init.erase
  | .exprStmt _ e => .exprStmt noSpan e.erase
  | .returnStmt _ v => .returnStmt noSpan (Expr.eraseOpt v)
  | .ifStmt _ test t e => .ifStmt noSpan test.erase t.eraseIn (Stmt.eraseInOpt e)
  | .forOfStmt _ kind name iterable body => .forOfStmt noSpan kind name iterable.erase body.eraseIn
  | .forOfPattern _ kind p iterable body => .forOfPattern noSpan kind p iterable.erase body.eraseIn
  | .forStmt _ init test update body =>
    .forStmt noSpan
      (match init with
        | some ⟨kind, name, type, init⟩ => some ⟨kind, name, type.map TypeExpr.erase, Expr.eraseOpt init⟩
        | none => none)
      (Expr.eraseOpt test) (Expr.eraseOpt update) body.eraseIn
  | .whileStmt _ test body => .whileStmt noSpan test.erase body.eraseIn
  | .block _ body => .block noSpan (Stmt.eraseInAll body)
  | .breakStmt _ => .breakStmt noSpan
  | .continueStmt _ => .continueStmt noSpan
  | .empty _ => .empty noSpan
  | .switchStmt _ disc clauses => .switchStmt noSpan disc.erase (Stmt.eraseInClauses clauses)
  | .throwStmt _ e => .throwStmt noSpan e.erase
  | .tryCatch _ b n h => .tryCatch noSpan b.eraseIn n h.eraseIn
  | .funDecl _ name typeParams params returnType body =>
    .funDecl noSpan name typeParams (params.map Param.erase) (returnType.map TypeExpr.erase) body.eraseIn

def Expr.eraseOpt : Option Expr → Option Expr
  | none => none
  | some e => some e.erase

def Stmt.eraseInOpt : Option Stmt → Option Stmt
  | none => none
  | some s => some s.eraseIn

def Stmt.eraseInAll : List Stmt → List Stmt
  | [] => []
  | s :: ss => s.eraseIn :: Stmt.eraseInAll ss

def Stmt.eraseInClauses : List (Option Expr × List Stmt) → List (Option Expr × List Stmt)
  | [] => []
  | (test, body) :: cs => (Expr.eraseOpt test, Stmt.eraseInAll body) :: Stmt.eraseInClauses cs

end

def VarDecl.erase (d : VarDecl) : VarDecl :=
  { d with type := d.type.map TypeExpr.erase, init := d.init.map Expr.erase }

mutual

def Stmt.erase : Stmt → Stmt
  | .varDecl _ d => .varDecl noSpan d.erase
  | .destructure _ kind p type init => .destructure noSpan kind p (type.map TypeExpr.erase) init.erase
  | .objectDestructure _ kind p type init => .objectDestructure noSpan kind p.erase (type.map TypeExpr.erase) init.erase
  | .exprStmt _ e => .exprStmt noSpan e.erase
  | .returnStmt _ v => .returnStmt noSpan (v.map Expr.erase)
  | .ifStmt _ test t e => .ifStmt noSpan test.erase t.erase (Stmt.eraseOpt e)
  | .forOfStmt _ kind name iterable body => .forOfStmt noSpan kind name iterable.erase body.erase
  | .forOfPattern _ kind p iterable body => .forOfPattern noSpan kind p iterable.erase body.erase
  | .forStmt _ init test update body =>
    .forStmt noSpan (init.map VarDecl.erase) (test.map Expr.erase) (update.map Expr.erase) body.erase
  | .whileStmt _ test body => .whileStmt noSpan test.erase body.erase
  | .block _ body => .block noSpan (Stmt.eraseAll body)
  | .breakStmt _ => .breakStmt noSpan
  | .continueStmt _ => .continueStmt noSpan
  | .empty _ => .empty noSpan
  | .switchStmt _ disc clauses => .switchStmt noSpan disc.erase (Stmt.eraseClauses clauses)
  | .throwStmt _ e => .throwStmt noSpan e.erase
  | .tryCatch _ b n h => .tryCatch noSpan b.erase n h.erase
  | .funDecl _ name typeParams params returnType body =>
    .funDecl noSpan name typeParams (params.map Param.erase) (returnType.map TypeExpr.erase) body.erase

def Stmt.eraseOpt : Option Stmt → Option Stmt
  | none => none
  | some s => some s.erase

def Stmt.eraseAll : List Stmt → List Stmt
  | [] => []
  | s :: ss => s.erase :: Stmt.eraseAll ss

def Stmt.eraseClauses : List (Option Expr × List Stmt) → List (Option Expr × List Stmt)
  | [] => []
  | (test, body) :: cs => (test.map Expr.erase, Stmt.eraseAll body) :: Stmt.eraseClauses cs

end

def Field.erase (f : Field) : Field := { f with span := noSpan, type := f.type.erase }

def ImportName.erase (n : ImportName) : ImportName := { n with span := noSpan }

def EnumMember.erase (m : EnumMember) : EnumMember := { m with span := noSpan }

def ClassMethod.erase (m : ClassMethod) : ClassMethod :=
  { span := noSpan, name := m.name, params := m.params.map Param.erase,
    returnType := m.returnType.map TypeExpr.erase, body := m.body.erase }

def ClassMember.erase : ClassMember → ClassMember
  | .field f => .field (Field.erase f)
  | .ctor params body => .ctor (params.map CtorParam.erase) body.erase
  | .method m => .method (ClassMethod.erase m)

def ClassDecl.erase (d : ClassDecl) : ClassDecl :=
  { span := noSpan, exported := d.exported, name := d.name, members := d.members.map ClassMember.erase }

def Decl.erase : Decl → Decl
  | .import _ names source => .import noSpan (names.map ImportName.erase) source
  | .exports _ names source => .exports noSpan (names.map ImportName.erase) source
  | .function _ exported name typeParams params returnType body =>
    .function noSpan exported name typeParams (params.map Param.erase) (returnType.map TypeExpr.erase) body.erase
  | .interface _ exported name typeParams fields =>
    .interface noSpan exported name typeParams (fields.map Field.erase)
  | .typeAlias _ exported name typeParams type => .typeAlias noSpan exported name typeParams type.erase
  | .enum _ exported name members => .enum noSpan exported name (members.map EnumMember.erase)
  | .classDecl d => .classDecl d.erase
  | .errorClass _ exported name ctor =>
    .errorClass noSpan exported name (ctor.map fun (ps, m, n) => (ps.map CtorParam.erase, m.erase, n))
  | .exportedVar _ d => .exportedVar noSpan d.erase
  | .stmt s => .stmt s.erase

def Module.erase (m : Module) : Module := { decls := m.decls.map Decl.erase }

/-! ### The round trip, on one module -/

/-- Print the module `m`, and parse the printed source: an error unless it
parses as `m`, apart from spans.

`parseChars_reads` proves that this gives no error for every module that the
parser gives. `tolean parse --round-trip` still runs it, because the binary
runs compiled code. The compiler replaces functions such as `String.toList`,
`String.append` and `String.push` with native code, which the proof does not
cover. -/
def roundTrip (m : Module) (target : Edition := .default) : Except String Unit := do
  let printed := m.source
  let m' ← (parse printed target).mapError fun e =>
    s!"the printed source does not parse: {e.span.start.line}:{e.span.start.col}: {e.message}\n{printed}"
  unless Module.beq m'.erase m.erase do
    throw s!"the printed source parses as another tree:\n{printed}"

end tolean.TypeScript.Syntax
