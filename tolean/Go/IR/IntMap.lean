import tolean.Go.Spec.IntMap

namespace tolean.Go.IR

/-- Operations on an owner's map after operand evaluation. The result type
records which operations can panic. These are separate from `ExprExt` until
both interpreters can prevent an ordinary identifier from copying a map. -/
inductive MapOp : Type → Type where
  | nil : MapOp IntMap
  | make : MapOp IntMap
  | index : MapOp (IntMap → Int → Int)
  | lookup : MapOp (IntMap → Int → Int × Bool)
  | set : MapOp (IntMap → Int → Int → Except Panic IntMap)
  | delete : MapOp (IntMap → Int → IntMap)
  | len : MapOp (IntMap → Int)

def MapOp.eval : MapOp α → α
  | .nil => .nil
  | .make => IntMap.make
  | .index => fun m k => (m.lookup k).1
  | .lookup => IntMap.lookup
  | .set => IntMap.set
  | .delete => IntMap.delete
  | .len => IntMap.len

end tolean.Go.IR
