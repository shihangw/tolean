import tolean.Go.Translate

/-! `errors.New` and `fmt.Errorf` on the string translation. It reads them as
the standard library's functions only when the file imports the paths
`errors` and `fmt`. A package with another path can bind the same name, and
its functions may return anything (issue #401). -/

open tolean.Go

/-- The translation of a file with the import `imp`. The proved path refuses
the package-level error, so the string translation writes `F`. -/
private def translateWith (imp src : String) : Except String String :=
  Translate.translate [("k.go", "package k\n\nimport " ++ imp ++ "\n\n" ++ src)] ⟨["F"], [], []⟩ "K"

private def sentinel : String :=
  "var ErrX = errors.New(\"x\")\n\nfunc F(b bool) error {\n\tif b {\n\t\treturn ErrX\n\t}\n\treturn nil\n}\n"

private def direct : String :=
  "var ErrX error\n\nfunc F(b bool) error {\n\tif b {\n\t\treturn ErrX\n\t}\n\treturn errors.New(\"y\")\n}\n"

private def wrapped : String :=
  "var ErrX error\n\nfunc F(b bool) error {\n\tif b {\n\t\treturn ErrX\n\t}\n\treturn fmt.Errorf(\"%w\", ErrX)\n}\n"

private def writes (r : Except String String) (text : String) : Bool :=
  match r with
  | .ok out => (out.splitOn text).length > 1
  | .error _ => false

private def refused (r : Except String String) : Bool :=
  match r with
  | .ok _ => false
  | .error _ => true

-- The standard library, also under an alias.
#guard writes (translateWith "\"errors\"" sentinel) "(Go.errorNamed \"ErrX\" \"x\")"
#guard writes (translateWith "e \"errors\"" (sentinel.replace "errors." "e.")) "(Go.errorNamed \"ErrX\" \"x\")"
-- Another package named `errors`, by its path or by an alias.
#guard match translateWith "\"example.com/errors\"" sentinel with
  | .error e => e == "k.go:5:5: 'ErrX' calls errors.New, which is not errors.New of the standard library"
  | .ok _ => false
#guard refused (translateWith "errors \"example.com/e\"" sentinel)
-- The alias of the standard package takes the name; `errors` is then unbound.
#guard refused (translateWith "e \"errors\"" sentinel)
-- A direct call, and `fmt.Errorf`.
#guard writes (translateWith "\"errors\"" direct) "(Go.errorsNew \"y\")"
#guard refused (translateWith "\"example.com/errors\"" direct)
#guard writes (translateWith "\"fmt\"" wrapped) "(Go.errorf ErrX)"
#guard refused (translateWith "\"example.com/x/fmt\"" wrapped)
#guard refused (translateWith "fmt \"example.com/f\"" wrapped)

/-! The import path is the value of its literal: a raw literal and one with
an escape name the same package as the plain spelling. -/
#guard writes (translateWith "`errors`" sentinel) "(Go.errorNamed \"ErrX\" \"x\")"
#guard writes (translateWith "\"\\x65rrors\"" sentinel) "(Go.errorNamed \"ErrX\" \"x\")"
#guard writes (translateWith "e `errors`" (sentinel.replace "errors." "e.")) "(Go.errorNamed \"ErrX\" \"x\")"
#guard writes (translateWith "e \"\\x65rrors\"" (sentinel.replace "errors." "e.")) "(Go.errorNamed \"ErrX\" \"x\")"
#guard writes (translateWith "`fmt`" wrapped) "(Go.errorf ErrX)"
#guard writes (translateWith "\"\\x66mt\"" wrapped) "(Go.errorf ErrX)"
#guard writes (translateWith "f `fmt`" (wrapped.replace "fmt." "f.")) "(Go.errorf ErrX)"
#guard writes (translateWith "f \"\\x66mt\"" (wrapped.replace "fmt." "f.")) "(Go.errorf ErrX)"
#guard refused (translateWith "`example.com/errors`" sentinel)
-- A `\x` escape above ASCII does not decode, and the import binds nothing.
#guard refused (translateWith "\"\\xe9rrors\"" sentinel)

/-! A package initializer is read in the package scope of its own file. A
parameter of the caller does not hide the import it uses. -/
#guard writes (translateWith "\"errors\""
  "var ErrX = errors.New(\"x\")\n\nfunc F(errors int) error {\n\treturn ErrX\n}\n") "(Go.errorNamed \"ErrX\" \"x\")"

/-- Two files: `a.go` imports `errors` and `fmt` and declares the values;
`b.go` imports nothing and uses them. -/
private def twoFiles : Except String String :=
  Translate.translate [
    ("a.go", "package k\n\nimport (\n\t\"errors\"\n\t\"fmt\"\n)\n\nvar ErrX = errors.New(\"x\")\n\nvar ErrY = fmt.Errorf(\"%w\", ErrX)\n"),
    ("b.go", "package k\n\nfunc F(b bool) error {\n\tif b {\n\t\treturn ErrY\n\t}\n\treturn ErrX\n}\n")]
    ⟨["F"], [], []⟩ "K"

#guard writes twoFiles "Go.errorf ErrX"

/-! In the namespace `Go`, a function `errorsNew` of the package would take the
place of `Go.errorsNew`, so the translation is refused there. -/
private def capturing (ns : String) : Except String String :=
  Translate.translate [("k.go", "package k\n\nimport \"errors\"\n\n" ++ direct ++
    "\nfunc errorsNew(s string) error { return nil }\n\nfunc G() error { return errorsNew(\"b\") }\n")]
    ⟨["F", "G"], [], []⟩ ns
#guard refused (capturing "Go")
#guard refused (capturing "Acme.Go")
#guard writes (capturing "K") "(Go.errorsNew \"y\")"
#guard writes (capturing "Go.K") "(Go.errorsNew \"y\")"

/-! Every escape that Go permits in an interpreted string spells the same
path: octal, `\x`, `\u` and `\U`. These translated before the import check
and still do. -/
#guard writes (translateWith "\"\\145rrors\"" direct) "(Go.errorsNew \"y\")"
#guard writes (translateWith "\"\\x65rrors\"" direct) "(Go.errorsNew \"y\")"
#guard writes (translateWith "\"\\u0065rrors\"" direct) "(Go.errorsNew \"y\")"
#guard writes (translateWith "\"\\U00000065rrors\"" direct) "(Go.errorsNew \"y\")"
#guard writes (translateWith "\"\\146mt\"" wrapped) "(Go.errorf ErrX)"
#guard writes (translateWith "\"\\u0066mt\"" wrapped) "(Go.errorf ErrX)"
#guard writes (translateWith "\"\\U00000066mt\"" wrapped) "(Go.errorf ErrX)"
#guard writes (translateWith "f \"\\146mt\"" (wrapped.replace "fmt." "f.")) "(Go.errorf ErrX)"

/-- `a.go` imports the standard `errors`; `b.go` imports another package under
the name `errors` with the path `imp`, and compares its `New` with nil. -/
private def otherErrors (imp : String) : Except String String :=
  Translate.translate [
    ("a.go", "package k\n\nimport \"errors\"\n\nvar ErrX = errors.New(\"x\")\n"),
    ("b.go", "package k\n\nimport errors " ++ imp ++ "\n\nfunc F() bool {\n\treturn errors.New(\"x\") == nil\n}\n")]
    ⟨["F"], [], []⟩ "K"

-- `"\141"` is the path `a`, not the standard library.
#guard refused (otherErrors "\"\\141\"")
-- A path that does not decode to UTF-8 refuses the package; it is never
-- read as a missing import.
#guard refused (otherErrors "\"\\xff\"")
#guard refused (otherErrors "\"\\400\"")
#guard refused (otherErrors "\"\\ud800\"")
/-- The proved path's import list for the two files of `otherErrors`. -/
private def provedImports (imp : String) : Option (List String) :=
  match Syntax.parse "package k\n\nimport \"errors\"\n",
      Syntax.parse ("package k\n\nimport errors " ++ imp ++ "\n") with
  | .ok a, .ok b => some (Eval.packageImports (a.decls ++ b.decls))
  | _, _ => none

#guard provedImports "\"\\141\"" == some []
#guard provedImports "\"\\xff\"" == some []
#guard provedImports "\"errors\"" == some ["errors"]

/-! Go compares two errors by identity (#548). The output keeps an identity
for a package-level variable from `errors.New`, so one side of `==` must be
such a variable or `nil`. -/
private def twoSentinels (body : String) : Except String String :=
  translateWith "\"errors\""
    ("var ErrA = errors.New(\"same\")\nvar ErrB = errors.New(\"same\")\n\ntype S struct{ E error }\n\n" ++ body)

#guard writes (twoSentinels "func F() bool { return ErrA == ErrB }\n") "(Go.errorNamed \"ErrB\" \"same\")"
#guard writes (twoSentinels "func F(e error) bool { return e != ErrB }\n") "(e != ErrB)"
#guard writes (twoSentinels "func F(e error) bool { return e == nil }\n") "Go.isNil"
#guard writes (twoSentinels "func F(e error) int {\n\tswitch e {\n\tcase ErrA:\n\t\treturn 1\n\t}\n\treturn 0\n}\n") "== ErrA"
#guard refused (twoSentinels "func F(a, b error) bool { return a == b }\n")
#guard refused (twoSentinels "func F() bool {\n\ta := errors.New(\"x\")\n\tb := errors.New(\"x\")\n\treturn a == b\n}\n")
#guard refused (twoSentinels "func F(ErrA error, b error) bool { return ErrA == b }\n")
#guard refused (twoSentinels "func F(a, b S) bool { return a == b }\n")
#guard refused (twoSentinels "func F(a, b error) int {\n\tswitch a {\n\tcase b:\n\t\treturn 1\n\t}\n\treturn 0\n}\n")

/-- The two variables hold different errors, though the text is the same. -/
example : (tolean.Go.errorNamed "ErrA" "same" == tolean.Go.errorNamed "ErrB" "same") = false := by decide
example : (tolean.Go.errorNamed "ErrA" "same" == tolean.Go.errorsNew "same") = false := by decide
