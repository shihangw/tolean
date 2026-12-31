import tolean.Go.Syntax.Parser
import tolean.Go.Proof.Package

/-! Errors: `error` values made by `errors.New` and by `fmt.Errorf` with a
leading `%w`, `nil`, and comparisons with `nil`. The translation and the
interpreter agree. The translator refuses comparing two errors that are not
`nil`, other formats of `fmt.Errorf`, other functions of `errors` and `fmt`,
a package that the file does not import, and a variable that hides it. -/
open tolean.Go

private def parseDecls (src : String) : Except String (List Syntax.Decl) := do
  match Syntax.parse ("package k\n\nimport (\n\t\"errors\"\n\t\"fmt\"\n)\n" ++ src) with
  | .ok file => return file.decls
  | .error _ => throw "the errors test did not parse"

private def parseBare (src : String) : Except String (List Syntax.Decl) := do
  match Syntax.parse ("package k\n" ++ src) with
  | .ok file => return file.decls
  | .error _ => throw "the errors test did not parse"

/-- Both sides give the same outcome for `F(input)`, which is `expected`. -/
private def agree (src : String) (roots : List String) (input : Int)
    (expected : Except Eval.Val Eval.Val) : Bool :=
  match parseDecls src with
  | .error _ => false
  | .ok decls =>
    let translated := Pure.translateFuncs decls roots
    let same : Option (Except Eval.Val Eval.Val) → Bool
      | some (.ok v) => match expected with
        | .ok w => decide (v = w)
        | .error _ => false
      | some (.error v) => match expected with
        | .error w => decide (v = w)
        | .ok _ => false
      | none => false
    translated.length == roots.length &&
      same (IR.runIn (IR.functions (translated.map (·.1))) ⟨"", "F"⟩ [.int input]) &&
      same (Eval.runIn (Eval.program decls) "F" [.int input])

private def check (src : String) (input : Int) (expected : Eval.Val) : Bool :=
  agree src ["F"] input (.ok expected)

private def refusedIn (parse : String → Except String (List Syntax.Decl)) (src : String) : Bool :=
  match parse src with
  | .error _ => false
  | .ok decls => (Pure.translateFuncs decls ["F"]).isEmpty

/-- Four orders for the operands of an expression: from left to right, the
later operand first, and two that depend on where an operand stands. -/
private def orders : List (Syntax.Expr → Bool) :=
  [fun _ => false, fun _ => true, fun e => e.span.start.col % 2 == 0, fun e => e.span.start.col % 3 == 0]

/-- `F` is on the proved path, and it gives the same outcome as the
interpreter for each of some inputs, in each of `orders`. -/
private def acceptedIn (roots : List String) (src : String) : Bool :=
  match parseDecls src with
  | .error _ => false
  | .ok decls =>
    let translated := Pure.translateFuncs decls roots
    translated.length == roots.length &&
      [-1, 0, 1, 3, 13, 677].all fun input => orders.all fun late =>
        match IR.runIn (IR.functions (translated.map (·.1))) ⟨"", "F"⟩ [.int input],
            Eval.runIn ((Eval.program decls).ordered late) "F" [.int input] with
        | some (.ok a), some (.ok b) | some (.error a), some (.error b) => decide (a = b)
        | _, _ => false

private def accepted : String → Bool := acceptedIn ["F"]

private def refused (src : String) : Bool := refusedIn parseDecls src

private def errFn (body : String) : String :=
  "func F(x int) error {\n" ++ body ++ "\n}\n"

private def boolFn (body : String) : String :=
  "func F(x int) bool {\n" ++ body ++ "\n}\n"

-- Making errors.

#guard check (errFn "return nil") 0 (.err none)
#guard check (errFn "return errors.New(\"bad\")") 0 (.err (errorsNew "bad"))
#guard check (errFn "if x < 0 { return errors.New(\"negative\") }; return nil") (-1)
  (.err (errorsNew "negative"))
#guard check (errFn "if x < 0 { return errors.New(\"negative\") }; return nil") 1 (.err none)
#guard check (errFn "e := errors.New(\"inner\"); return fmt.Errorf(\"%w\", e)") 0
  (.err (errorf (errorsNew "inner")))
#guard check (errFn "return fmt.Errorf(\"%w: while checking\", errors.New(\"inner\"))") 0
  (.err (errorf (errorsNew "inner")))
#guard check (errFn "return fmt.Errorf(\"%w\", nil)") 0 (.err (errorf none))
-- The zero value of `error` is `nil`.
#guard check (errFn "var e error; return e") 0 (.err none)
#guard check (errFn "var e error; if x > 0 { e = errors.New(\"pos\") }; return e") 3
  (.err (errorsNew "pos"))

-- Comparing with `nil`.

#guard check (boolFn "var e error; return e == nil") 0 (.bool true)
#guard check (boolFn "e := errors.New(\"a\"); return e == nil") 0 (.bool false)
#guard check (boolFn "e := errors.New(\"a\"); return nil != e") 0 (.bool true)
#guard check (boolFn "var e error; if x > 0 { e = errors.New(\"a\") }; return e != nil") 2 (.bool true)
#guard check (boolFn "var e error; if x > 0 { e = errors.New(\"a\") }; return e != nil") 0 (.bool false)
#guard check (boolFn "return fmt.Errorf(\"%w\", nil) == nil") 0 (.bool false)

-- Errors across functions.

#guard agree ("func Check(x int) error {\n if x < 0 { return errors.New(\"negative\") }\n return nil\n}\n" ++
  "func F(x int) int {\n if err := Check(x); err != nil { return -1 }\n return x\n}\n")
  ["Check", "F"] (-5) (.ok (.int (-1)))
#guard agree ("func Check(x int) error {\n if x < 0 { return errors.New(\"negative\") }\n return nil\n}\n" ++
  "func F(x int) int {\n if err := Check(x); err != nil { return -1 }\n return x\n}\n")
  ["Check", "F"] 5 (.ok (.int 5))
#guard agree ("func Div(a int, b int) (int, error) {\n if b == 0 { return 0, errors.New(\"zero\") }\n return a / b, nil\n}\n" ++
  "func F(x int) int {\n q, err := Div(10, x)\n if err != nil { return -1 }\n return q\n}\n")
  ["Div", "F"] 0 (.ok (.int (-1)))
#guard agree ("func Div(a int, b int) (int, error) {\n if b == 0 { return 0, errors.New(\"zero\") }\n return a / b, nil\n}\n" ++
  "func F(x int) int {\n q, err := Div(10, x)\n if err != nil { return -1 }\n return q\n}\n")
  ["Div", "F"] 3 (.ok (.int 3))

-- Refused.

-- Two errors that are not `nil`: Go compares them by identity.
#guard refused (boolFn "a := errors.New(\"a\"); b := errors.New(\"a\"); return a == b")
#guard refused (boolFn "a := errors.New(\"a\"); return a != a")
-- Other formats, verbs, or a format that is not a literal.
#guard refused (errFn "return fmt.Errorf(\"bad %d\", x)")
#guard refused (errFn "return fmt.Errorf(\"%w %w\", nil, nil)")
#guard refused (errFn "return fmt.Errorf(\"x %w\", nil)")
#guard refused (errFn "f := \"%w\"; return fmt.Errorf(f, nil)")
-- `%w` needs an error, and `errors.New` a string.
#guard refused (errFn "return fmt.Errorf(\"%w\", x)")
#guard refused (errFn "return errors.New(x)")
-- Other functions of the packages.
#guard refused (boolFn "e := errors.New(\"a\"); return errors.Is(e, e)")
#guard refused (errFn "return fmt.Sprintf(\"a\")")
-- A file that does not import the package.
#guard refusedIn parseBare (errFn "return errors.New(\"a\")")
#guard refusedIn parseBare (errFn "return fmt.Errorf(\"%w\", nil)")

-- A package whose name is `errors` or `fmt` but whose path is not the
-- standard library's: its `New` or `Errorf` may return anything.
private def parseOther (src : String) : Except String (List Syntax.Decl) := do
  match Syntax.parse ("package k\n\nimport (\n\t\"example.com/errors\"\n\t\"example.com/x/fmt\"\n)\n" ++ src) with
  | .ok file => return file.decls
  | .error _ => throw "the errors test did not parse"
#guard refusedIn parseOther (errFn "return errors.New(\"a\")")
#guard refusedIn parseOther (boolFn "return errors.New(\"x\") == nil")
#guard refusedIn parseOther (errFn "return fmt.Errorf(\"%w\", nil)")
-- The arguments of the constructors are operands like any other.
#guard refused (boolFn "xs := []int{}; ss := []string{}; return (1/x == 0) == (errors.New(ss[2]) == nil)")
#guard accepted (boolFn "xs := []int{}; ss := []string{}; return (xs[1] == 0) == (errors.New(ss[2]) == nil)")
#guard accepted (boolFn "xs := []int{}; ss := []string{}; return (xs[1] == 0) == (fmt.Errorf(\"%w\", errors.New(ss[2])) == nil)")

-- Two files of one package: the standard import of one does not give
-- meaning to a package of another path with the same name in the other.
private def parseTwo (other : String) (src : String) : Except String (List Syntax.Decl) := do
  match Syntax.parse ("package k\n\nimport \"errors\"\nimport \"fmt\"\nfunc G() error { return fmt.Errorf(\"%w\", errors.New(\"g\")) }\n"),
      Syntax.parse ("package k\n\nimport " ++ other ++ "\n" ++ src) with
  | .ok a, .ok b => return a.decls ++ b.decls
  | _, _ => throw "the errors test did not parse"
#guard refusedIn (parseTwo "\"example.com/errors\"") (boolFn "return errors.New(\"x\") == nil")
#guard refusedIn (parseTwo "\"example.com/fmt\"") (boolFn "return fmt.Errorf(\"%w\", nil) == nil")
-- An alias that binds the name to another path in a second file.
#guard refusedIn (parseTwo "errors \"example.com/e\"") (boolFn "return errors.New(\"x\") == nil")
-- The same standard path in both files keeps the meaning.
#guard !refusedIn (parseTwo "\"errors\"") (boolFn "return errors.New(\"x\") == nil")
-- An import without an alias binds the name in the imported package's
-- clause, which may be `errors` or `fmt` for any path.
#guard refusedIn (parseTwo "\"example.com/custom\"") (boolFn "return errors.New(\"x\") == nil")
#guard refusedIn (parseTwo "\"example.com/custom\"") (boolFn "return fmt.Errorf(\"%w\", nil) == nil")
-- A known standard path keeps the meaning.
#guard !refusedIn (parseTwo "\"strings\"") (boolFn "return errors.New(\"x\") == nil")
