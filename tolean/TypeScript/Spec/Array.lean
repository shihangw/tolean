import Init

/-!
Array methods over an abstract callback. This layer knows neither the
syntax of a function body nor how an interpreter applies a closure.
`Refines` states the interface that connects a compiled callback to its
source callback. All traversals visit elements from left to right.
-/
namespace tolean.TypeScript.Callback

abbrev Apply (α : Type) := List α → Option α

def ResultRefines {α : Type} (a b : Option α) : Prop :=
  ∀ value, a = some value → b = some value

def Refines {α β : Type} (f g : α → Option β) : Prop :=
  ∀ args, ResultRefines (f args) (g args)

theorem ResultRefines.bind {α β : Type} {a b : Option α} {f g : α → Option β}
    (h : ResultRefines a b) (hk : ∀ v, ResultRefines (f v) (g v)) :
    ResultRefines (a.bind f) (b.bind g) := by
  intro out ho
  cases ha : a with
  | none => simp [ha] at ho
  | some value =>
    rw [h _ ha]
    exact hk value out (by simpa [ha] using ho)

theorem ResultRefines.map {α β : Type} {a b : Option α}
    (h : ResultRefines a b) (f : α → β) :
    ResultRefines (f <$> a) (f <$> b) := by
  intro out ho
  cases ha : a with
  | none => simp [ha] at ho
  | some value =>
    rw [h _ ha]
    simpa [ha] using ho

end tolean.TypeScript.Callback

namespace tolean.TypeScript.ArrayCallback

variable {α β σ : Type}

/-- Visit from left to right, collecting zero or one result per element. -/
def collect (step : Nat → α → Option (Option β)) (index : Nat) :
    List α → Option (List β)
  | [] => some []
  | x :: xs => do
    let value ← step index x
    let rest ← collect step (index + 1) xs
    return value.toList ++ rest

/-- All search methods use this traversal. The index and value identify
the first matching element in the traversal order. -/
def search (test : Nat → α → Option Bool) (index : Nat) :
    List α → Option (Option (Nat × α))
  | [] => some none
  | x :: xs => do
    if ← test index x then return some (index, x)
    search test (index + 1) xs

def fold (step : Nat → σ → α → Option σ) (index : Nat) (state : σ) :
    List α → Option σ
  | [] => some state
  | x :: xs => do
    fold step (index + 1) (← step index state x) xs

def map (indexValue : Nat → α) (apply : Callback.Apply α) (start : Nat)
    (xs : List α) : Option (List α) :=
  collect (fun i x => some <$> apply [x, indexValue i]) start xs

def filter (truthy : α → Bool) (indexValue : Nat → α) (apply : Callback.Apply α)
    (xs : List α) : Option (List α) :=
  collect (fun i x => (fun v => if truthy v then some x else none) <$>
    apply [x, indexValue i]) 0 xs

def findPair (truthy : α → Bool) (indexValue : Nat → α) (apply : Callback.Apply α)
    (want : Bool) (xs : List α) : Option (Option (Nat × α)) :=
  search (fun i x => (fun v => truthy v == want) <$> apply [x, indexValue i]) 0 xs

def find (truthy : α → Bool) (indexValue : Nat → α) (apply : Callback.Apply α)
    (want : Bool) (xs : List α) : Option (Option α) :=
  (fun found => found.map (·.2)) <$> findPair truthy indexValue apply want xs

def findIndex (truthy : α → Bool) (indexValue : Nat → α) (apply : Callback.Apply α)
    (xs : List α) : Option (Option Nat) :=
  (fun found => found.map (·.1)) <$> findPair truthy indexValue apply true xs

def any (truthy : α → Bool) (indexValue : Nat → α) (apply : Callback.Apply α)
    (xs : List α) : Option Bool :=
  Option.isSome <$> findPair truthy indexValue apply true xs

def every (truthy : α → Bool) (indexValue : Nat → α) (apply : Callback.Apply α)
    (xs : List α) : Option Bool :=
  Option.isNone <$> findPair truthy indexValue apply false xs

def findLast (truthy : α → Bool) (indexValue : Nat → α) (apply : Callback.Apply α)
    (xs : List α) : Option (Option α) :=
  find truthy (fun i => indexValue (xs.length - 1 - i)) apply true xs.reverse

def reduce (indexValue : Nat → α) (apply : Callback.Apply α)
    (init : α) (xs : List α) : Option α :=
  fold (fun i acc x => apply [acc, x, indexValue i]) 0 init xs

def compare (isUndefined : α → Bool) (sign : α → Option Ordering)
    (apply : Callback.Apply α) (a b : α) : Option Ordering :=
  if isUndefined a then
    if isUndefined b then some .eq else some .gt
  else if isUndefined b then some .lt
  else do sign (← apply [a, b])

def sort (sortValues : (α → α → Option Ordering) → List α → Option (List α))
    (isUndefined : α → Bool) (sign : α → Option Ordering) (apply : Callback.Apply α)
    (xs : List α) : Option (List α) :=
  sortValues (compare isUndefined sign apply) xs

theorem collect_refines {f g : Nat → α → Option (Option β)}
    (h : ∀ i, Callback.Refines (f i) (g i)) :
    ∀ xs i, Callback.ResultRefines (collect f i xs) (collect g i xs) := by
  intro xs
  induction xs with
  | nil => intro i out ho; exact ho
  | cons x xs ih =>
    intro i out ho
    simp only [collect] at ho ⊢
    cases hv : f i x with
    | none => simp [hv] at ho
    | some value =>
      rw [h i x value hv]
      simp only [hv, Option.bind_eq_bind, Option.bind_some] at ho
      cases hr : collect f (i + 1) xs with
      | none => simp [hr] at ho
      | some rest =>
        rw [ih (i + 1) rest hr]
        simpa [hr] using ho

theorem search_refines {f g : Nat → α → Option Bool}
    (h : ∀ i, Callback.Refines (f i) (g i)) :
    ∀ xs i, Callback.ResultRefines (search f i xs) (search g i xs) := by
  intro xs
  induction xs with
  | nil => intro i out ho; exact ho
  | cons x xs ih =>
    intro i out ho
    simp only [search] at ho ⊢
    cases hv : f i x with
    | none => simp [hv] at ho
    | some value =>
      rw [h i x value hv]
      simp only [hv, Option.bind_eq_bind, Option.bind_some] at ho ⊢
      cases value with
      | true => exact ho
      | false => exact ih (i + 1) out ho

theorem fold_refines {f g : Nat → σ → α → Option σ}
    (h : ∀ i s, Callback.Refines (f i s) (g i s)) :
    ∀ xs i s, Callback.ResultRefines (fold f i s xs) (fold g i s xs) := by
  intro xs
  induction xs with
  | nil => intro i s out ho; exact ho
  | cons x xs ih =>
    intro i s out ho
    simp only [fold] at ho ⊢
    cases hv : f i s x with
    | none => simp [hv] at ho
    | some value =>
      rw [h i s x value hv]
      simp only [hv, Option.bind_eq_bind, Option.bind_some] at ho ⊢
      exact ih (i + 1) value out ho

theorem map_refines {f g : Callback.Apply α} (h : Callback.Refines f g)
    (indexValue : Nat → α) (start : Nat) (xs : List α) :
    Callback.ResultRefines (map indexValue f start xs) (map indexValue g start xs) := by
  apply collect_refines
  intro i x
  exact (h _).map Option.some

theorem filter_refines {f g : Callback.Apply α} (h : Callback.Refines f g)
    (truthy : α → Bool) (indexValue : Nat → α) (xs : List α) :
    Callback.ResultRefines (filter truthy indexValue f xs) (filter truthy indexValue g xs) := by
  apply collect_refines
  intro i x
  exact (h _).map fun v => if truthy v then Option.some x else none

theorem findPair_refines {f g : Callback.Apply α} (h : Callback.Refines f g)
    (truthy : α → Bool) (indexValue : Nat → α) (want : Bool) (xs : List α) :
    Callback.ResultRefines (findPair truthy indexValue f want xs)
      (findPair truthy indexValue g want xs) := by
  apply search_refines
  intro i x
  exact (h _).map fun v => truthy v == want

theorem find_refines {f g : Callback.Apply α} (h : Callback.Refines f g)
    (truthy : α → Bool) (indexValue : Nat → α) (want : Bool) (xs : List α) :
    Callback.ResultRefines (find truthy indexValue f want xs) (find truthy indexValue g want xs) := by
  exact (findPair_refines h truthy indexValue want xs).map _

theorem findIndex_refines {f g : Callback.Apply α} (h : Callback.Refines f g)
    (truthy : α → Bool) (indexValue : Nat → α) (xs : List α) :
    Callback.ResultRefines (findIndex truthy indexValue f xs) (findIndex truthy indexValue g xs) := by
  exact (findPair_refines h truthy indexValue true xs).map _

theorem any_refines {f g : Callback.Apply α} (h : Callback.Refines f g)
    (truthy : α → Bool) (indexValue : Nat → α) (xs : List α) :
    Callback.ResultRefines (any truthy indexValue f xs) (any truthy indexValue g xs) := by
  exact (findPair_refines h truthy indexValue true xs).map _

theorem every_refines {f g : Callback.Apply α} (h : Callback.Refines f g)
    (truthy : α → Bool) (indexValue : Nat → α) (xs : List α) :
    Callback.ResultRefines (every truthy indexValue f xs) (every truthy indexValue g xs) := by
  exact (findPair_refines h truthy indexValue false xs).map _

theorem findLast_refines {f g : Callback.Apply α} (h : Callback.Refines f g)
    (truthy : α → Bool) (indexValue : Nat → α) (xs : List α) :
    Callback.ResultRefines (findLast truthy indexValue f xs) (findLast truthy indexValue g xs) := by
  exact find_refines h truthy _ true xs.reverse

theorem reduce_refines {f g : Callback.Apply α} (h : Callback.Refines f g)
    (indexValue : Nat → α) (init : α) (xs : List α) :
    Callback.ResultRefines (reduce indexValue f init xs) (reduce indexValue g init xs) := by
  exact fold_refines (fun _ _ => fun _ _ hv => h _ _ hv) xs 0 init

theorem compare_refines {f g : Callback.Apply α} (h : Callback.Refines f g)
    (isUndefined : α → Bool) (sign : α → Option Ordering) :
    Callback.Refines
      (fun ab : α × α => compare isUndefined sign f ab.1 ab.2)
      (fun ab : α × α => compare isUndefined sign g ab.1 ab.2) := by
  intro ⟨a, b⟩ out ho
  by_cases ha : isUndefined a = true
  · simpa only [compare, ha, ↓reduceIte] using ho
  · by_cases hb : isUndefined b = true
    · simpa only [compare, ha, hb, ↓reduceIte] using ho
    · simp only [compare, ha, hb] at ho ⊢
      exact ((h [a, b]).bind fun _ _ hv => hv) out ho

theorem sort_refines {f g : Callback.Apply α} (h : Callback.Refines f g)
    (sortValues : (α → α → Option Ordering) → List α → Option (List α))
    (isUndefined : α → Bool) (sign : α → Option Ordering) (xs : List α)
    (hsort : ∀ {c₁ c₂}, (∀ x ∈ xs, ∀ y ∈ xs, Callback.ResultRefines (c₁ x y) (c₂ x y)) →
      Callback.ResultRefines (sortValues c₁ xs) (sortValues c₂ xs)) :
    Callback.ResultRefines (sort sortValues isUndefined sign f xs)
      (sort sortValues isUndefined sign g xs) := by
  apply hsort
  intro x _ y _
  exact compare_refines h isUndefined sign (x, y)

end tolean.TypeScript.ArrayCallback

namespace tolean.TypeScript.ArrayCallback

/-- Method names and parameter names are syntax. Only the operation reaches
this layer; indexed and unindexed map use the same operation. -/
inductive Method where
  | map | filter | any | every | find | findIndex | findLast | reduce | sort
deriving Repr, BEq, DecidableEq

/-- The value operations that an array method needs. The two interpreters
use the same instance, so method proofs need only callback refinement. -/
structure Model (α : Type) where
  array : List α → α
  boolean : Bool → α
  number : Int → α
  undefined : α
  truthy : α → Bool
  isUndefined : α → Bool
  sign : α → Option Ordering
  sortValues : (α → α → Option Ordering) → List α → Option (List α)

/-- Invoke a method with its implicit callback arguments. Element methods
pass value, index and the original array; reduce passes accumulator first.
Comparators receive exactly their two elements. The callback binder, not
the method, ignores the arguments beyond its declared parameters. -/
def run (model : Model α) (method : Method) (apply : Callback.Apply α)
    (xs : List α) (init : Option α := none) : Option α :=
  let withArray := fun args => apply (args ++ [model.array xs])
  let index := fun n : Nat => model.number n
  match method with
  | .map => model.array <$> map index withArray 0 xs
  | .filter => model.array <$> filter model.truthy index withArray xs
  | .any => model.boolean <$> any model.truthy index withArray xs
  | .every => model.boolean <$> every model.truthy index withArray xs
  | .find => (·.getD model.undefined) <$> find model.truthy index withArray true xs
  | .findIndex =>
    (fun found => model.number ((found.map Int.ofNat).getD (-1))) <$>
      findIndex model.truthy index withArray xs
  | .findLast => (·.getD model.undefined) <$> findLast model.truthy index withArray xs
  | .reduce => init.bind fun acc => reduce index withArray acc xs
  | .sort => model.array <$> sort model.sortValues model.isUndefined model.sign apply xs

/-- Once application is correct, every array method preserves its result.
The sort premise is supplied by the consistent-sort refinement theorem. -/
theorem run_refines {f g : Callback.Apply α} (h : Callback.Refines f g)
    (model : Model α) (method : Method) (xs : List α) (init : Option α)
    (hsort : ∀ {c₁ c₂}, (∀ x ∈ xs, ∀ y ∈ xs, Callback.ResultRefines (c₁ x y) (c₂ x y)) →
      Callback.ResultRefines (model.sortValues c₁ xs) (model.sortValues c₂ xs)) :
    Callback.ResultRefines (run model method f xs init) (run model method g xs init) := by
  have ha : Callback.Refines
      (fun args => f (args ++ [model.array xs]))
      (fun args => g (args ++ [model.array xs])) := fun args => h _
  cases method with
  | map => exact (map_refines ha _ 0 xs).map model.array
  | filter => exact (filter_refines ha _ _ xs).map model.array
  | any => exact (any_refines ha _ _ xs).map model.boolean
  | every => exact (every_refines ha _ _ xs).map model.boolean
  | find => exact (find_refines ha _ _ true xs).map _
  | findIndex => exact (findIndex_refines ha _ _ xs).map _
  | findLast => exact (findLast_refines ha _ _ xs).map _
  | reduce =>
    exact (show Callback.ResultRefines init init from fun _ hv => hv).bind
      fun acc => reduce_refines ha _ acc xs
  | sort => exact (sort_refines h _ _ _ xs hsort).map model.array

end tolean.TypeScript.ArrayCallback
