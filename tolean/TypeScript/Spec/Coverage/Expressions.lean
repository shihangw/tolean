import tolean.TypeScript.Spec.Eval

/-! # §13 ECMAScript Language: Expressions {#sec-ecmascript-language-expressions} -/
namespace tolean.TypeScript.Coverage

open tolean.TypeScript tolean.TypeScript.Syntax
open tolean.TypeScript.Eval (Val)

/-! ### §13.2.5.5 Runtime Semantics: PropertyDefinitionEvaluation {#sec-runtime-semantics-propertydefinitionevaluation} -/

/-- `{ NaN }` reads a module binding when one exists, and otherwise reads
the global `NaN`, as any `IdentifierReference` does. The interpreter once
looked the name up only among the locals, and gave no value. -/
theorem shorthand_reads_global {N : Type} [JSNumber N] (m : Eval.Scope) (fuel : Nat) (sp : Span) :
    Eval.eval (N := N) m fuel [] (.object sp [.shorthand sp "NaN"]) =
      match Eval.resolveConstant m "NaN" with
      | some ref => (Eval.constantValue m ref).map fun value => .obj [("NaN", value)]
      | none => some (.obj [("NaN", .num JSNumber.nan)]) := by
  cases h : Eval.resolveConstant m "NaN" with
  | none => simp [Eval.eval, Eval.evalProps, List.lookup, h]
  | some ref =>
    cases hv : Eval.constantValue (N := N) m ref <;>
      simp [Eval.eval, Eval.evalProps, List.lookup, h, hv]

/-! ### §13.3.2 Property Accessors {#sec-property-accessors} -/

/-- `o["\uD800"]` names no property of `{ "\uFFFD": 9n }`, so it reads
`undefined`, as in Node. The interpreter once decoded the key, which turned
the lone surrogate into U+FFFD, and read `9n`. -/
theorem index_lone_surrogate {N : Type} [JSNumber N] :
    Eval.getKey (N := N) [(String.ofList ['\uFFFD'], .int 9)] ⟨[0xD800]⟩ = some .undefined := by
  simp (config := { decide := true }) [Eval.getKey, JSString.ofString, JSString.utf16]

/-! ### §13.5.5 Unary - Operator {#sec-unary-minus-operator} -/

/-- `-Infinity` negates a local named `Infinity` as it negates any value, a
bigint too. The interpreter once gave no value when the local held a
bigint. -/
theorem neg_local_infinity {N : Type} [JSNumber N] (m : Eval.Scope) (fuel : Nat) (sp : Span) (i : Int) :
    Eval.eval (N := N) m fuel [("Infinity", .int i)] (.unary sp .neg (.ident sp "Infinity")) =
      some (.int (-i)) := by
  simp [Eval.eval, List.lookup]

end tolean.TypeScript.Coverage
