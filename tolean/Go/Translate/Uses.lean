import tolean.Go.Syntax.Ast

/-!
Questions about Go syntax that the ordinary translation asks before it writes
code. They read the syntax tree alone, without types.
-/
namespace tolean.Go.Uses

open tolean tolean.Go.Syntax

mutual

/-- Each call in an expression: its callee and its arguments. A function
literal counts as a call of itself, because its body can run later. -/
def callsIn : Expr → List (Expr × List Expr)
  | .call _ f args _ => (f, args) :: callsIn f ++ callsInAll args
  | .composite _ _ es => callsInAll es
  | .keyValue _ a b | .index _ a b | .binary _ _ a b => callsIn a ++ callsIn b
  | .paren _ a | .selector _ a _ | .star _ a | .unary _ _ a | .typeAssert _ a _ => callsIn a
  | .sliceExpr _ a lo hi => callsIn a ++ callsInOpt lo ++ callsInOpt hi
  | .funcLit s t b => [(.funcLit s t b, [])]
  | .ident .. | .lit .. | .sliceType .. | .arrayType .. | .mapType .. | .structType ..
  | .interfaceType .. | .funcType .. | .ellipsis .. => []

def callsInAll : List Expr → List (Expr × List Expr)
  | [] => []
  | e :: es => callsIn e ++ callsInAll es

def callsInOpt : Option Expr → List (Expr × List Expr)
  | none => []
  | some e => callsIn e

end

mutual

/-- Evaluating the expression calls nothing but `len`, and cannot panic. -/
def isTotal : Expr → Bool
  | .ident .. | .lit .. => true
  | .paren _ a => isTotal a
  | .selector _ (.ident ..) _ => true
  | .unary _ op a => (op == "!" || op == "-") && isTotal a
  | .binary _ op a b => !["/", "%", "<<", ">>"].contains op && isTotal a && isTotal b
  | .composite _ (some (.sliceType ..)) es => areTotal es
  | .call _ (.ident _ "len") [a] false => isTotal a
  | _ => false

def areTotal : List Expr → Bool
  | [] => true
  | e :: es => isTotal e && areTotal es

end

end tolean.Go.Uses
