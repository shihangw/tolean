import tolean.Go.Spec.Basic

/-!
The contents of a local `map[int]int`. Only its owner may use these operations.
Neither interpreter binds this value to a program variable yet.
-/
namespace tolean.Go

/-- `nil` is the zero value, a nil map. `make` gives a distinct empty map
(Go specification, "Map types", "The zero value" and "Making slices, maps
and channels"). The operations preserve distinct keys
(see `Proof/IntMap.lean`). The list does not specify an iteration order. -/
inductive IntMap where
  | nil
  | live (entries : List (Int × Int))

namespace IntMap

def make : IntMap := .live []

/-- Go specification, "Index expressions". A nil map has no keys. -/
def find (k : Int) : IntMap → Option Int
  | .nil => none
  | .live es => es.lookup k

/-- `v, ok := m[k]` distinguishes an absent key from a stored zero. -/
def lookup (m : IntMap) (k : Int) : Int × Bool :=
  let v := m.find k
  (v.getD 0, v.isSome)

/-- Go specification, "Length and capacity". -/
def len : IntMap → Int
  | .nil => 0
  | .live es => es.length

def put (k v : Int) : List (Int × Int) → List (Int × Int)
  | [] => [(k, v)]
  | (j, w) :: es => if k == j then (j, v) :: es else (j, w) :: put k v es

/-- Go specification, "Assignments" and "Index expressions". The caller
must evaluate the key and the right side before this test for nil. -/
def set (m : IntMap) (k v : Int) : Except Panic IntMap :=
  match m with
  | .nil => .error .nilMapWrite
  | .live es => .ok (.live (put k v es))

def erase (k : Int) : List (Int × Int) → List (Int × Int)
  | [] => []
  | (j, w) :: es => if k == j then es else (j, w) :: erase k es

/-- Go specification, "Deletion of map elements". Deleting from a nil map
leaves it nil. -/
def delete (m : IntMap) (k : Int) : IntMap :=
  match m with
  | .nil => .nil
  | .live es => .live (erase k es)

end IntMap
end tolean.Go
