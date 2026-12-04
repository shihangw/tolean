import Lean

/-!
The callable form shared by array methods. Parameter positions refer to the
argument values supplied by a method; list order is lexical binding order.
The body type is a parameter so a statement-bodied callable can use the same
form without adding an expression-only callable constructor.
-/
namespace tolean.IR

structure Lambda (Ty Body : Type) where
  params : List (Nat × String × Ty)
  body : Body
deriving Repr, Inhabited

/-- Bind declared parameters, ignoring implicit arguments without a binder.
Missing arguments receive the language's undefined value. Captures are
appended by the evaluator, below these local bindings. -/
def Lambda.bind (fn : Lambda Ty Body) (undefined : Value) (args : List Value) :
    List (String × Value) :=
  (fn.params.map fun (index, name, _) => (name, args[index]?.getD undefined)).reverse

def Lambda.param? (fn : Lambda Ty Body) (index : Nat) : Option (String × Ty) :=
  (fn.params.find? (fun p => p.1 == index)).map (fun p => (p.2.1, p.2.2))

end tolean.IR
