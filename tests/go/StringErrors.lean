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
#guard writes (translateWith "\"errors\"" sentinel) "(some (.sentinel \"x\"))"
#guard writes (translateWith "e \"errors\"" (sentinel.replace "errors." "e.")) "(some (.sentinel \"x\"))"
-- Another package named `errors`, by its path or by an alias.
#guard match translateWith "\"example.com/errors\"" sentinel with
  | .error e => e == "k.go:9:10: 'ErrX' calls errors.New, which is not errors.New of the standard library"
  | .ok _ => false
#guard refused (translateWith "errors \"example.com/e\"" sentinel)
-- The alias of the standard package takes the name; `errors` is then unbound.
#guard refused (translateWith "e \"errors\"" sentinel)
-- A direct call, and `fmt.Errorf`.
#guard writes (translateWith "\"errors\"" direct) "(some (.sentinel \"y\"))"
#guard refused (translateWith "\"example.com/errors\"" direct)
#guard writes (translateWith "\"fmt\"" wrapped) "(Go.errorf ErrX)"
#guard refused (translateWith "\"example.com/x/fmt\"" wrapped)
#guard refused (translateWith "fmt \"example.com/f\"" wrapped)

/-! The import path is the value of its literal: a raw literal and one with
an escape name the same package as the plain spelling. -/
#guard writes (translateWith "`errors`" sentinel) "(some (.sentinel \"x\"))"
#guard writes (translateWith "\"\\x65rrors\"" sentinel) "(some (.sentinel \"x\"))"
#guard writes (translateWith "e `errors`" (sentinel.replace "errors." "e.")) "(some (.sentinel \"x\"))"
#guard writes (translateWith "e \"\\x65rrors\"" (sentinel.replace "errors." "e.")) "(some (.sentinel \"x\"))"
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
  "var ErrX = errors.New(\"x\")\n\nfunc F(errors int) error {\n\treturn ErrX\n}\n") "(some (.sentinel \"x\"))"

/-- Two files: `a.go` imports `errors` and `fmt` and declares the values;
`b.go` imports nothing and uses them. -/
private def twoFiles : Except String String :=
  Translate.translate [
    ("a.go", "package k\n\nimport (\n\t\"errors\"\n\t\"fmt\"\n)\n\nvar ErrX = errors.New(\"x\")\n\nvar ErrY = fmt.Errorf(\"%w\", ErrX)\n"),
    ("b.go", "package k\n\nfunc F(b bool) error {\n\tif b {\n\t\treturn ErrY\n\t}\n\treturn ErrX\n}\n")]
    ⟨["F"], [], []⟩ "K"

#guard writes twoFiles "Go.errorf ErrX"
