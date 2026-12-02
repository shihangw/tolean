import tolean.TypeScript.Proof.ExprBase

namespace CallbackBindings

open tolean
open tolean.TypeScript tolean.TypeScript.Syntax tolean.TypeScript.Translate tolean.TypeScript.Proof

variable {N : Type} [JSNumber N]

private def pairParam : Param :=
  { span := noSpan, name := "", type := none, pattern := some { elems := [some "key", some "value"], rest := none } }

private def holeParam : Param :=
  { span := noSpan, name := "", type := none, pattern := some { elems := [none, some "value"], rest := none } }

example (key value : Eval.Val N) :
    Eval.callbackEnv [] pairParam (.list [key, value]) = some [("value", value), ("key", key)] := rfl

example (key value : Eval.Val N) :
    Eval.callbackEnv [] holeParam (.list [key, value]) = some [("value", value)] := rfl

example : Eval.callbackEnv (N := N) [] holeParam (.list []) = some [("value", .undefined)] := rfl

example : Eval.callbackEnv (N := N) [] pairParam (.int 3) = none := rfl

example (ρs ρo : Eval.Env N) (ha : Agree ρs ρo) :
    Agree ([("value", .int 7), ("key", .int 3)] ++ ρs)
      ([("value", .int 7), ("key", .int 3)] ++ ("value", .list [.int 3, .int 7]) :: ρo) :=
  agree_bindings_shadow ha [("key", .int 3), ("value", .int 7)] "value" _ (by simp)

example (m : Eval.Scope) (fs : List (DeclRef × List String × IR.Body)) (fuel : Nat)
    (env : Translate.Env) (ρs ρo : Eval.Env N) (ha : Agree ρs ρo) (hs : Scoped m env ρs) :
    (do let inner ← Eval.callbackEnv ρs pairParam (.list [.int 3, .int 7])
        Eval.eval m fuel inner (.ident noSpan "value")) = some (.int 7) := by
  have hsim : Sim (N := N) m fs fuel
      (pairParam.boundNames.foldl
        (fun e n => e.add { name := n, binding := .param, type := .bigint }) env)
      (.ident noSpan "value") (.var "value") := by
    intro source output v hag _ hv
    have hlookup : source.lookup "value" = some v :=
      (hag "value").trans (by simpa only [IR.Expr.eval] using hv)
    simp [Eval.eval, hlookup]
  exact tuplePatternBodySim_root_of m fs fuel
    (p := pairParam) (root := .var "value") (argName := "value") (types := [.bigint, .bigint]) (size := 2)
    (values := [.int 3, .int 7])
    (ρread := ("value", .list [.int 3, .int 7]) :: ρo)
    (binding := .param) (typeOf := fun _ => .bigint)
    rfl rfl (by decide) (by simp [pairParam, Param.boundNames, ArrayPattern.names])
    (by simp [IR.Expr.eval, List.lookup])
    (by simp [tuplePlaces, IR.Expr.evalList, IR.Expr.eval, List.lookup])
    hsim ha hs (by simp [tuplePlaces, IR.Expr.eval, List.lookup])

end CallbackBindings
