import tolean.Go.Certify.Tactic

/-! `go_join` proves a long body one statement at a time (#481). It must
prove the right printed code, and reject code that differs in one place. -/

open tolean tolean.Go tolean.Go.Certify

private def ir : List IR.Decl :=
  [.function "F" [("a", .bool), ("b", .bool), ("c", .bool)] .int
    (.let "s" (.int 0) (.let "t" (.int 0)
      (.letState ["s", "t"]
        (.ite (.var "a")
          (.let "s" (.intOp .add (.var "s") (.int 1)) (.state ["s", "t"]))
          (.let "t" (.intOp .sub (.var "t") (.int 1)) (.state ["s", "t"])))
        (.letState ["s", "t"]
          (.ite (.var "b")
            (.let "s" (.intOp .add (.var "s") (.int 2)) (.state ["s", "t"]))
            (.let "t" (.intOp .sub (.var "t") (.int 2)) (.state ["s", "t"])))
          (.letState ["s", "t"]
            (.ite (.var "c") (.throw (.ext (.fault (some .divideByZero)) []))
              (.state ["s", "t"]))
            (.value (.ext .pure [.intOp .sub (.var "s") (.var "t")])))))))]

private def right (a b c : Bool) : Except tolean.Go.Panic Int :=
  let s := 0
  let t := 0
  let (s, t) := if a then (s + 1, t) else (s, t - 1)
  let (s, t) := if b then (s + 2, t) else (s, t - 2)
  (if c then throw tolean.Go.Panic.divideByZero else pure (s, t)) >>= fun (s, t) => pure (s - t)

private def wrongValue (a b c : Bool) : Except tolean.Go.Panic Int :=
  let s := 0
  let t := 0
  let (s, t) := if a then (s + 1, t) else (s, t - 1)
  let (s, t) := if b then (s + 3, t) else (s, t - 2)
  (if c then throw tolean.Go.Panic.divideByZero else pure (s, t)) >>= fun (s, t) => pure (s - t)

private def wrongOrder (a b c : Bool) : Except tolean.Go.Panic Int :=
  let s := 0
  let t := 0
  let (s, t) := if a then (s + 1, t) else (s, t - 1)
  let (t, s) := if b then (s + 2, t) else (s, t - 2)
  (if c then throw tolean.Go.Panic.divideByZero else pure (s, t)) >>= fun (s, t) => pure (s - t)

private def wrongPanic (a b c : Bool) : Except tolean.Go.Panic Int :=
  let s := 0
  let t := 0
  let (s, t) := if a then (s + 1, t) else (s, t - 1)
  let (s, t) := if b then (s + 2, t) else (s, t - 2)
  (if c then throw tolean.Go.Panic.indexOutOfRange else pure (s, t)) >>= fun (s, t) => pure (s - t)

private def noPanic (a b _c : Bool) : Except tolean.Go.Panic Int :=
  let s := 0
  let t := 0
  let (s, t) := if a then (s + 1, t) else (s, t - 1)
  let (s, t) := if b then (s + 2, t) else (s, t - 2)
  pure (s - t)

private abbrev Links (F : Bool → Bool → Bool → Except tolean.Go.Panic Int) : Prop :=
  ∀ a b c, IR.runIn (IR.functions ir) ⟨"", "F"⟩ [.bool a, .bool b, .bool c] =
    some (encExcept Eval.Val.int (F a b c))

macro "join" F:ident : tactic => `(tactic| (intro a b c; go_join [IR.Body.exec, IR.Expr.eval, IR.Expr.evalList,
  go_construct, bindState_nil, tolean.IR.IntOp.apply, List.lookup, pure, Except.pure,
  bind, throw, throwThe, MonadExceptOf.throw, ite_bind_option, ir, $F:ident]))

theorem joined : Links right := by join right

#print axioms joined

example : True := by
  fail_if_success have : Links wrongValue := by join wrongValue
  fail_if_success have : Links wrongOrder := by join wrongOrder
  fail_if_success have : Links wrongPanic := by join wrongPanic
  fail_if_success have : Links noPanic := by join noPanic
  trivial
