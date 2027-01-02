/-! The names that the model of Go declares. The output cannot declare one of
them again. The list is written out, so that the translator does not import
Lean's elaborator, which would then be in its WebAssembly build.
`ModelNamesCheck.lean` fails the build when the list differs from the model. -/

namespace tolean.Go.Translate

/-- Each name of `tolean.Go.Spec.Basic`, without `tolean.Go.`. -/
def modelNames : List String := [
  "Context", "Context.casesOn", "Context.ctorIdx", "Context.mk",
  "Context.mk.sizeOf_spec", "Context.noConfusion", "Context.noConfusionType",
  "Context.rec", "Context.recOn", "Context.toCtorIdx", "GoError",
  "GoError.below", "GoError.below_1", "GoError.brecOn", "GoError.brecOn.eq",
  "GoError.brecOn.go", "GoError.brecOn_1", "GoError.brecOn_1.eq",
  "GoError.brecOn_1.go", "GoError.casesOn", "GoError.ctorElim",
  "GoError.ctorElimType", "GoError.ctorIdx", "GoError.decEq",
  "GoError.decEq.match_1", "GoError.decEq.match_3", "GoError.named",
  "GoError.named.elim", "GoError.named.inj", "GoError.named.injEq",
  "GoError.named.noConfusion", "GoError.named.sizeOf_spec",
  "GoError.noConfusion", "GoError.noConfusionType", "GoError.rec",
  "GoError.recOn", "GoError.rec_1", "GoError.sentinel",
  "GoError.sentinel.elim", "GoError.sentinel.inj", "GoError.sentinel.injEq",
  "GoError.sentinel.noConfusion", "GoError.sentinel.sizeOf_spec",
  "GoError.wrapped", "GoError.wrapped.elim", "GoError.wrapped.inj",
  "GoError.wrapped.injEq", "GoError.wrapped.noConfusion",
  "GoError.wrapped.sizeOf_spec", "Panic", "Panic.casesOn", "Panic.ctorElim",
  "Panic.ctorElimType", "Panic.ctorIdx", "Panic.divideByZero",
  "Panic.divideByZero.elim", "Panic.divideByZero.sizeOf_spec",
  "Panic.indexOutOfRange", "Panic.indexOutOfRange.elim",
  "Panic.indexOutOfRange.sizeOf_spec", "Panic.makeSliceSize",
  "Panic.makeSliceSize.elim", "Panic.makeSliceSize.sizeOf_spec",
  "Panic.negativeShift", "Panic.negativeShift.elim",
  "Panic.negativeShift.sizeOf_spec", "Panic.nilDereference",
  "Panic.nilDereference.elim", "Panic.nilDereference.sizeOf_spec",
  "Panic.nilMapWrite", "Panic.nilMapWrite.elim",
  "Panic.nilMapWrite.sizeOf_spec", "Panic.noConfusion",
  "Panic.noConfusionType", "Panic.ofNat", "Panic.ofNat_ctorIdx", "Panic.rec",
  "Panic.recOn", "Panic.sliceOutOfRange", "Panic.sliceOutOfRange.elim",
  "Panic.sliceOutOfRange.sizeOf_spec", "Panic.sliceToArray",
  "Panic.sliceToArray.elim", "Panic.sliceToArray.sizeOf_spec",
  "Panic.toCtorIdx", "after", "byteAt",
  "byteLen", "byteLen_eq", "bytes", "checkError", "checkedArray",
  "checkedByte", "checkedByte.match_1", "checkedDivision", "checkedShift", "checkedSuffix",
  "downTo", "error", "errorNamed",
  "errorf", "errorsNew", "index", "index.match_1", "indexFault", "indexSet",
  "instDecidableEqGoError", "instDecidableEqPanic", "instInhabitedContext",
  "instInhabitedContext.default", "instInhabitedGoError",
  "instInhabitedGoError.default", "instInhabitedPanic",
  "instInhabitedPanic.default", "instReprGoError", "instReprGoError.repr",
  "instReprGoError.repr.match_1", "instReprPanic", "instReprPanic.repr",
  "instReprPanic.repr.match_1", "isNil", "makeEmpty", "makeSlice", "sliceAt",
  "sliceFault", "sliceFrom", "sliceFromFault", "sliceLen", "sliceSet",
  "sortStable", "strGe", "strGt", "strLe", "strLt", "upTo", "wrap64",
  "wrap64_of_range"
]

/-- The components of the full name of each declaration of the model. -/
def modelDeclarations : List (List String) :=
  modelNames.map fun name => "tolean" :: "Go" :: name.splitOn "."

end tolean.Go.Translate
