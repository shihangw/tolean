import tolean.Go.Certify.WordLink

/-! Try the future printed types against the intermediate code used by the
public Go corpus. These are links, not source certificates. -/

namespace WordLinks

open tolean.Go tolean.Go.Certify tolean.Go.Certify.Word
open tolean.Go.Eval (Val)

-- `certified` and `multi`.
def Add (a b : Int64) := if decide (a > b) then a - b else a + b
def Swap (a b : Int64) := (b, a)
def SumDiff (a b : Int64) := (a + b, a - b)
def Triple (a : Int64) (s : String) := (a * 2, decide (a > 0), s ++ s)

private def arithmetic : List IR.Decl :=
  [.function "Add" [("a", .int), ("b", .int)] .int
    (.ite (.decide (.order .gt (.var "a") (.var "b")))
      (.value (.ext .wrap64 [.intOp .sub (.var "a") (.var "b")]))
      (.value (.ext .wrap64 [.intOp .add (.var "a") (.var "b")]))),
   .function "Swap" [("a", .int), ("b", .int)] (.tuple [.int, .int])
    (.value (.tuple [.var "b", .var "a"])),
   .function "SumDiff" [("a", .int), ("b", .int)] (.tuple [.int, .int])
    (.value (.tuple [.ext .wrap64 [.intOp .add (.var "a") (.var "b")],
                    .ext .wrap64 [.intOp .sub (.var "a") (.var "b")]])),
   .function "Triple" [("a", .int), ("s", .string)] (.tuple [.int, .bool, .string])
    (.value (.tuple [.ext .wrap64 [.intOp .mul (.var "a") (.int 2)],
      .decide (.order .gt (.var "a") (.int 0)), .ext .append [.var "s", .var "s"]]))]

theorem Add_link (a b : Int64) :
    IR.runIn (IR.functions arithmetic) ⟨"", "Add"⟩ [enc a, enc b] =
      some (.ok (enc (Add a b))) := by
  go_word_link [arithmetic, Add]

theorem Swap_link (a b : Int64) :
    IR.runIn (IR.functions arithmetic) ⟨"", "Swap"⟩ [enc a, enc b] =
      some (.ok (pair enc enc (Swap a b))) := by
  go_word_link [arithmetic, Swap]

theorem SumDiff_link (a b : Int64) :
    IR.runIn (IR.functions arithmetic) ⟨"", "SumDiff"⟩ [enc a, enc b] =
      some (.ok (pair enc enc (SumDiff a b))) := by
  go_word_link [arithmetic, SumDiff]

theorem Triple_link (a : Int64) (s : String) :
    IR.runIn (IR.functions arithmetic) ⟨"", "Triple"⟩ [enc a, .str s] =
      some (.ok (pair enc (pair Val.bool Val.str) (Triple a s))) := by
  go_word_link [arithmetic, Triple]

-- `divide`. The panic is a result, not a nonzero-divisor assumption.
def Quo (a b : Int64) : Except Panic Int64 :=
  if b = 0 then throw Panic.divideByZero else pure (a / b)

def Rem (a b : Int64) : Except Panic Int64 :=
  if b = 0 then throw Panic.divideByZero else pure (a % b)

private def checked (name : String) (e : IR.Expr) : IR.Decl :=
  .function name [("a", .int), ("b", .int)] (.except (.ext .panic) .int)
    (.ite (.eq (.var "b") (.int 0))
      (.let "_" e (.throw (.ext (.fault (some .divideByZero)) [])))
      (.value (.ext .pure [e])))

private def division : List IR.Decl :=
  [checked "Quo" (.ext .wrap64 [.division .tdiv (.var "a") (.var "b")]),
   checked "Rem" (.division .tmod (.var "a") (.var "b"))]

theorem Quo_link (a b : Int64) :
    IR.runIn (IR.functions division) ⟨"", "Quo"⟩ [enc a, enc b] =
      some (encExcept enc (Quo a b)) := by
  go_word_link [division, checked, Quo]

theorem Rem_link (a b : Int64) :
    IR.runIn (IR.functions division) ⟨"", "Rem"⟩ [enc a, enc b] =
      some (encExcept enc (Rem a b)) := by
  go_word_link [division, checked, Rem]

-- `grid` and `slices`.
def Square (a b : Int64) := [[a, b], [b, a]]

def Second (xs : List Int64) : Except Panic Int64 :=
  if (sliceFault xs 1).isSome then
    throw (after (sliceAt xs 1 0) Panic.indexOutOfRange)
  else pure (sliceAt xs 1 0)

private def lists : List IR.Decl :=
  [.function "Square" [("a", .int), ("b", .int)] (.list (.list .int))
    (.value (.list [.list [.var "a", .var "b"] .int, .list [.var "b", .var "a"] .int]
      (.list .int))),
   .function "Second" [("xs", .list .int)] (.except (.ext .panic) .int)
    (.ite (.ext .isFault [.ext .sliceFault [.var "xs", .int 1]])
      (.throw (.ext .after [.ext .sliceAt [.var "xs", .int 1, .int 0],
         .ext (.fault (some .indexOutOfRange)) []]))
      (.value (.ext .pure [.ext .sliceAt [.var "xs", .int 1, .int 0]])))]

theorem Square_link (a b : Int64) :
    IR.runIn (IR.functions lists) ⟨"", "Square"⟩ [enc a, enc b] =
      some (.ok (slice (slice enc) (Square a b))) := by
  go_word_link [lists, Square, List.map_cons, List.map_nil]

theorem Second_link (xs : List Int64) :
    IR.runIn (IR.functions lists) ⟨"", "Second"⟩ [slice enc xs] =
      some (encExcept enc (Second xs)) := by
  go_word_link [lists, Second]

-- `loops` and `counted`. Both loops have the same body.
def Sum (xs : List Int64) := xs.foldl (fun total i => total + i) 0
def Bounded (total n : Int64) := (count total (n + 1)).foldl (fun s i => s + i) total

private def step : IR.Body :=
  .let "total" (.ext .wrap64 [.intOp .add (.var "total") (.var "i")]) (.state ["total"])

private def loops : List IR.Decl :=
  [.function "Sum" [("xs", .list .int)] .int
    (.let "total" (.int 0) (.fold ["total"] "i" step (.var "xs") (.value (.var "total"))
      { span := default, stateTypes := [.int], elem := .int, scope := [] })),
   .function "Bounded" [("total", .int), ("n", .int)] .int
    (.fold ["total"] "i" step
      (.ext .upTo [.var "total", .ext .wrap64 [.intOp .add (.var "n") (.int 1)]])
      (.value (.var "total"))
      { span := default, stateTypes := [.int], elem := .int, scope := [("n", .int)] })]

theorem add_loop (fs : List (tolean.DeclRef × List String × IR.Body)) (fuel : Nat)
    (items : IR.Expr) (rest : IR.Body) (info : tolean.IR.LoopInfo IR.TyExt)
    (ρ : Eval.Env) (hI : ρ.lookup "total" = some (enc (decAt dec ρ "total")))
    (hv : ∀ vs, IR.Expr.items fs fuel ρ items = some vs → ∀ v ∈ vs, enc (dec v) = v) :
    IR.Body.exec fs fuel ρ (.fold ["total"] "i" step items rest info) =
      (IR.Expr.items fs fuel ρ items).bind fun vs =>
        IR.Body.exec fs fuel (setNames ρ ["total"]
          [enc (vs.foldl (fun s v => s + dec v) (decAt dec ρ "total"))]) rest := by
  refine exec_fold _ _ ["total"] "i" _ _ rest info enc dec (fun t => [enc t])
    (fun ρ => decAt dec ρ "total") (fun _ s i => s + i)
    (fun ρ => ρ.lookup "total" = some (enc (decAt dec ρ "total")))
    (by decide) (fun _ => rfl) ?_ ?_ ?_ ρ hI hv
  · intro ρ hI n hn
    simp only [List.mem_singleton] at hn
    simp [hn, hI]
  · intro ρ s x hI
    go_simp [IR.Body.exec, step, setNames, lookup_set_self, lookup_set_ne, isSome_lookup_set, Id.run,
      hI, enc_eq]
    exact (bmod_eq _).symm
  · intro ρ hI
    simp [setNames, set_of_lookup hI]

private theorem zero_enc : Val.int 0 = enc 0 := rfl

private theorem upTo_succ (a b : Int64) :
    (upTo a.toInt (wrap64 (b.toInt + 1))).map Val.int = (count a (b + 1)).map enc := by
  rw [← count_map, add, Int64.toInt_one]

theorem Sum_link (xs : List Int64) :
    IR.runIn (IR.functions loops) ⟨"", "Sum"⟩ [slice enc xs] = some (.ok (enc (Sum xs))) := by
  go_loop_link [loops, Sum, add_loop, decAt, setNames, IR.Expr.items, List.foldl_map,
    afterFold, Function.comp_def, slice, dec_enc, zero_enc]

theorem Bounded_link (total n : Int64) :
    IR.runIn (IR.functions loops) ⟨"", "Bounded"⟩ [enc total, enc n] =
      some (.ok (enc (Bounded total n))) := by
  go_loop_link [loops, Bounded, add_loop, decAt, setNames, IR.Expr.items, List.foldl_map,
    afterFold, Function.comp_def, dec_enc, enc_eq, dec, Int64.ofInt_toInt, upTo_succ]

-- An optional return, with both a panic and a tuple of results possible.
theorem round_trip (r : Option (Except Panic (Int64 × List (List Int64)))) :
    (r.map (encExcept (pair enc (slice (slice enc))))).map
        (decExcept (decPair dec (decSlice (decSlice dec)))) = r.map some := by
  cases r with
  | none => rfl
  | some v => exact congrArg some (dec_except (dec_pair dec_enc (dec_slice (dec_slice dec_enc))) v)

open Lean in
run_cmd do
  for thm in [``Add_link, ``Swap_link, ``SumDiff_link, ``Triple_link, ``Quo_link, ``Rem_link,
      ``Square_link, ``Second_link, ``Sum_link, ``Bounded_link, ``round_trip, ``dec_option,
      ``Word.neg, ``Word.quotient, ``Word.remainder, ``Word.compare, ``Word.widen, ``Word.narrow,
      ``Word.ofInt, ``ofByte, ``toByte, ``shift_agrees, ``Word.index, ``byteIndex, ``Word.at_map,
      ``Word.set_map, ``fault_map, ``capped_length, ``length_map, ``Word.fold, ``count_length,
      ``countDown_map] do
    for ax in ← collectAxioms thm do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{thm} uses {ax}"

end WordLinks
