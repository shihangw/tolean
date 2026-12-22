import tolean.Go.Syntax.Ast

/-!
Questions about Go syntax that the ordinary translation asks before it writes
code. They read the syntax tree alone, without types.
-/
namespace tolean.Go.Uses

open tolean tolean.Go.Syntax

mutual

/-- Evaluating the expression makes no calls and has no index or division. -/
def isTotal : Expr → Bool
  | .ident .. | .lit .. => true
  | .paren _ a => isTotal a
  | .unary _ op a => (op == "!" || op == "-") && isTotal a
  | .binary _ op a b => !["/", "%", "<<", ">>"].contains op && isTotal a && isTotal b
  | .composite _ (some (.sliceType ..)) es => areTotal es
  | _ => false

def areTotal : List Expr → Bool
  | [] => true
  | e :: es => isTotal e && areTotal es

end

end tolean.Go.Uses
