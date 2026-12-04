import tolean.TypeScript.Spec.Array

/-!
An application that ignores the implicit index produces the same values
at every starting index. These facts let the printer link share the generic
array traversals without keeping separate unindexed algorithms.
-/
namespace tolean.TypeScript.ArrayCallback

variable {α β σ : Type}

theorem collect_const_index (step : α → Option (Option β)) (xs : List α) (i j : Nat) :
    collect (fun _ => step) i xs = collect (fun _ => step) j xs := by
  induction xs generalizing i j with
  | nil => rfl
  | cons x xs ih =>
    simp only [collect]
    cases hx : step x with
    | none => rfl
    | some value => simp [ih (i + 1) (j + 1)]

theorem fold_const_index (step : σ → α → Option σ) (xs : List α) (s : σ) (i j : Nat) :
    fold (fun _ => step) i s xs = fold (fun _ => step) j s xs := by
  induction xs generalizing i j s with
  | nil => rfl
  | cons x xs ih =>
    simp only [fold]
    cases hx : step s x with
    | none => rfl
    | some value => simp [ih value (i + 1) (j + 1)]

theorem search_value_const_index (test : α → Option Bool) (xs : List α) (i j : Nat) :
    Option.map (fun found => found.map Prod.snd) (search (fun _ => test) i xs) =
      Option.map (fun found => found.map Prod.snd) (search (fun _ => test) j xs) := by
  induction xs generalizing i j with
  | nil => rfl
  | cons x xs ih =>
    simp only [search]
    cases hx : test x with
    | none => rfl
    | some value =>
      cases value with
      | true => rfl
      | false => simpa using ih (i + 1) (j + 1)

end tolean.TypeScript.ArrayCallback
