import tolean.TypeScript.Spec.Array

/-!
An application that ignores the implicit index produces the same values
at every starting index. These facts let the printer link share the generic
array traversals without keeping separate unindexed algorithms.
-/
namespace tolean.TypeScript.ArrayCallback

/-- An empty search never evaluates its callback, even under a branch guard. -/
@[simp] theorem find_nil (truthy : α → Bool) (indexValue : Nat → α)
    (apply : Callback.Apply α) (want : Bool) :
    find truthy indexValue apply want [] = some none := rfl

@[simp] theorem findIndex_nil (truthy : α → Bool) (indexValue : Nat → α)
    (apply : Callback.Apply α) :
    findIndex truthy indexValue apply [] = some none := rfl

@[simp] theorem any_nil (truthy : α → Bool) (indexValue : Nat → α)
    (apply : Callback.Apply α) :
    any truthy indexValue apply [] = some false := rfl

@[simp] theorem every_nil (truthy : α → Bool) (indexValue : Nat → α)
    (apply : Callback.Apply α) :
    every truthy indexValue apply [] = some true := rfl

@[simp] theorem findLast_nil (truthy : α → Bool) (indexValue : Nat → α)
    (apply : Callback.Apply α) :
    findLast truthy indexValue apply [] = some none := rfl

variable {α β σ : Type}

/-- Concrete folds compute without losing the index passed to later steps.
Symbolic input lists keep the higher-order linking lemmas applicable. -/
@[simp] theorem reduce_nil (indexValue : Nat → α) (apply : Callback.Apply α) (init : α) :
    reduce indexValue apply init [] = some init := rfl

@[simp] theorem reduce_cons (indexValue : Nat → α) (apply : Callback.Apply α)
    (init x : α) (xs : List α) :
    reduce indexValue apply init (x :: xs) =
      (apply [init, x, indexValue 0]).bind (fun acc =>
        fold (fun i a y => apply [a, y, indexValue i]) 1 acc xs) := rfl

@[simp] theorem fold_nil (step : Nat → σ → α → Option σ) (i : Nat) (a : σ) :
    fold step i a [] = some a := rfl

@[simp] theorem fold_cons (step : Nat → σ → α → Option σ) (i : Nat) (a : σ)
    (x : α) (xs : List α) :
    fold step i a (x :: xs) =
      (step i a x).bind (fun next => fold step (i + 1) next xs) := rfl

theorem map_nil (indexValue : Nat → α) (apply : Callback.Apply α) (start : Nat) :
    map indexValue apply start [] = some [] := rfl

theorem map_cons (indexValue : Nat → α) (apply : Callback.Apply α) (start : Nat)
    (x : α) (xs : List α) :
    map indexValue apply start (x :: xs) = do
      let value ← apply [x, indexValue start]
      let rest ← map indexValue apply (start + 1) xs
      return value :: rest := by
  cases h : apply [x, indexValue start] <;> simp [map, collect, h]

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

/-- One collection proof covers ordinary and indexed mapping, independently
of how callback parameters are bound or how the body is represented. -/
theorem collect_mapIdx_on {χ υ : Type} (step : Nat → χ → Option (Option υ))
    (encX : α → χ) (encY : β → υ) (f : Nat → α → β) (xs : List α) (start : Nat)
    (h : ∀ i x, x ∈ xs → step i (encX x) = some (some (encY (f i x)))) :
    collect step start (xs.map encX) =
      some ((xs.mapIdx fun k => f (start + k)).map encY) := by
  induction xs generalizing start with
  | nil => rfl
  | cons x xs ih =>
    have key : (fun k => f (start + 1 + k)) = fun k => f (start + (k + 1)) := by
      funext k
      rw [Nat.add_assoc, Nat.add_comm 1 k]
    simp [collect, h start x (by simp),
      ih (start + 1) (fun i y hy => h i y (by simp [hy])), List.mapIdx_cons, key]

end tolean.TypeScript.ArrayCallback
