import tolean.Go.Proof.PointerPass

/-! A counter with a method that changes it, a method that reads it and a constructor.
These examples check the actual output of the pointer pass for this one package. -/
namespace tolean.Go.Run.PointerExamples
open tolean.Go.Syntax

private def s : Span := default
private def intTy : Expr := .ident s "int"
private def ptr : Expr := .star s (.ident s "Counter")
private def recv : List Field := [.mk s ["c"] ptr none]
private def field : Expr := .selector s (.ident s "c") "n"
private def lit : Expr := .composite s (some (.ident s "Counter")) []
private def inc : Stmt := .incDec s "++" field
private def get : Stmt := .ret s [field]
private def makeCounter : Stmt := .ret s [.unary s "&" lit]

private def decls : List Decl := [
  .gen (.mk s "type" [.type s "Counter" (.structType s [.mk s ["n"] intTy none]) false]),
  .func s (some recv) "Inc" [] none (.block s [inc]),
  .func s (some recv) "Get" [] (some [.mk s [] intTy none]) (.block s [get]),
  .func s none "New" [] (some [.mk s [] ptr none]) (.block s [makeCounter])]

private def p := program {} decls
private def q := Eval.program (Pointers.lower decls)
private def fs : List (String × Kind) := [("n", .int)]
private def sigs : Sigs := {
  funcs := fun _ => none
  structs := fun t => if t = "Counter" then some fs else none
  lenders := fun t g => if (t, g) = ("Counter", "Inc") then some (fs, [], []) else none
  readers := fun t g => if (t, g) = ("Counter", "Get") then some (fs, [], [.int]) else none
  makers := fun g => if g = "New" then some ([], "Counter", fs) else none }

private def ctx (ac : Access) : Ctx := [[("c", .point "Counter" fs ac)], []]

private theorem lender : BasicLender p q sigs "Counter" "Inc" fs [] [] := by
  let update := Stmt.assign s "=" [field] [.binary s ("++".dropEnd 1).toString field (.lit s .int "1")]
  refine ⟨rfl, rfl, rfl, ⟨[("c", ptr)], [], false, [inc]⟩, "c", ptr, [], [update],
    [.ret s [.ident s "c"]], [], [], s, ctx .lent, rfl, rfl, rfl, by decide, by decide,
    .nil, rfl, .inr ⟨rfl, ⟨s, s, rfl⟩, rfl⟩, rfl, .nil, .nil, fun _ _ => rfl, .cons ?_ .nil⟩
  exact .incDecPoint (T := "Counter") (ks := fs) (ac := .lent) (.inl rfl) rfl rfl
    (by intro h; cases h) (by simp [fs]) rfl

private theorem reader : BasicReader p q sigs "Counter" "Get" fs [] [.int] := by
  refine ⟨rfl, rfl, rfl, ⟨[("c", ptr)], [("_", intTy)], false, [get]⟩, "c", ptr, [], [get],
    [], [.num "int" true 64], s, ctx .read, rfl, rfl, rfl, by decide, by decide, .blank .nil,
    rfl, rfl, .cons rfl ⟨"int", rfl⟩ .nil, .nil, fun _ _ => rfl, .cons ?_ .nil⟩
  exact .ret (k := .int) ⟨rfl, rfl, rfl⟩ rfl
    (.pointField (T := "Counter") (ks := fs) (ac := .read) rfl rfl) (.inl rfl)

private theorem maker : BasicMaker p q sigs "New" [] "Counter" fs := by
  refine ⟨rfl, rfl, rfl, ⟨[], [("_", ptr)], false, [makeCounter]⟩, ptr, [.ret s [lit]], s,
    [[], []], rfl, rfl, rfl, rfl, rfl, .nil, fun _ _ => rfl, .cons ?_ .nil⟩
  exact .retNew rfl rfl (.lit (.keyed (ks' := []) rfl .nil .nil rfl rfl
    (by intro i h; cases h) (by intro i h; cases h)))

example : ∀ f, CallsAgree p q sigs f := by
  apply calls_agree rfl
  · intro a h; cases h
  · intro x y r u h; cases h
  · intro r h; cases h
  · intro x k h; cases h
  · intro x i h; cases h
  · intro t ks h
    simp [sigs] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨by simp [fs], ⟨[("n", intTy)], rfl, rfl, rfl⟩, fun _ =>
      ⟨.named "Counter", rfl, rfl, [("n", .num "int" true 64)], rfl, .cons ⟨"int", rfl⟩ .nil⟩⟩
  · intro h; cases h
  · intro x h; cases h
  · refine ⟨?_, ?_, ?_⟩
    · intro te k h; cases h
    · intro h; cases h
    · intro h; cases h
  · intro t k h; cases h
  · intro g ks rs h; cases h
  · intro t g ks rs h; cases h
  · intro a h; cases h
  · intro x r h; cases h
  · intro g ks rs h; cases h
  · intro t g fields ks rs h
    simp [sigs] at h
    obtain ⟨⟨rfl, rfl⟩, rfl, rfl, rfl⟩ := h
    exact lender
  · intro t g fields ks rs h
    simp [sigs] at h
    obtain ⟨⟨rfl, rfl⟩, rfl, rfl, rfl⟩ := h
    exact reader
  · intro g ks t fields h
    simp [sigs] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    exact maker

-- Each call gives a value with finite fuel, so agreement is not just the case of `none`.
private def cells : Memory.Store := [.var (.strct [("n", .int 0)])]
private def zeroFields : List (String × Eval.Val) := [("n", .int 0)]

example : sigs.start.In cells ∧ sigs.start.Fits (· = 0) cells ∧
    Lent p (· = 0) cells "Counter" fs 0 zeroFields := by
  refine ⟨.of_prefix List.nil_prefix, ?_, [("n", .int 0)], [("n", .num "int" true 64)],
    rfl, rfl, .cons ⟨"int", rfl⟩ (.int ⟨"int", rfl⟩ (by unfold InRange; decide)) .nil⟩
  rintro _ rfl
  exact ⟨Nat.le_refl _, Nat.zero_lt_succ _⟩

private def gives (name : String) (args : List Eval.Val) (expected : Eval.Val) : Bool :=
  match applyFunc q 16 name args with
  | some (.ok v) => decide (v = expected)
  | _ => false

#guard gives "Counter.Inc" [.strct zeroFields] (.strct [("n", .int 1)])
#guard gives "Counter.Get" [.strct zeroFields] (.int 0)
#guard gives "New" [] (.strct zeroFields)

-- These are kernel checks of the agreement hypotheses, not translation fixtures.
example : PointerPass.check decls = true := by decide +kernel

private def method (name : String) (ss : List Stmt) (result := false) : Decl :=
  .func s (some recv) name [] (if result then some [.mk s [] intTy none] else none) (.block s ss)

private def localPtr : Stmt := .assign s ":=" [.ident s "p"] [.call s (.ident s "New") [] false]
private def atP (g : String) : Expr := .call s (.selector s (.ident s "p") g) [] false
private def pf : Expr := .selector s (.ident s "p") "n"
private def entry (ss : List Stmt) : Decl :=
  .func s none "F" [] (some [.mk s [] intTy none]) (.block s (localPtr :: ss ++ [.ret s [atP "Get"]]))

private def explicit := method "Bump" [inc, .ret s []]
private def observer := method "Observe" [localPtr, .assign s "=" [pf] [field]]
private def changing := method "Next" [inc, get] true
private def caller := entry [.expr s (atP "Bump"), .assign s "=" [pf] [atP "Next"]]
private def combined := explicit :: observer :: changing :: caller :: decls

example : PointerPass.check (explicit :: decls) = true := by decide +kernel
example : PointerPass.check (observer :: decls) = true := by decide +kernel
example : PointerPass.check combined = true := by decide +kernel

-- The observer reaches the end normally. It does not need to manufacture a result.
#guard match applyReader [] (Eval.program (Pointers.lower combined)) 16 "Counter.Observe" [.strct zeroFields] with
  | some (.ok v) => decide (v = Eval.tupleVal [])
  | _ => false

-- A copied pointer, a reassignment and a receiver method with a package write are outside.
example : PointerPass.check (entry [.assign s ":=" [.ident s "other"] [.ident s "p"],
    .assign s "=" [.selector s (.ident s "other") "n"] [pf]] :: decls) = false := by
  decide +kernel
example : PointerPass.check (entry [.assign s "=" [.ident s "p"] [.unary s "&" lit]] :: decls) = false := by
  decide +kernel
example : PointerPass.check (.gen (.mk s "var" [.value s ["v"] (some intTy) []]) ::
    method "Write" [inc, .assign s "=" [.ident s "v"] [field]] :: decls) = false := by decide +kernel

-- A bare return in a reader is not a normal exit in the value interpreter.
example : PointerPass.check (method "Early" [.ret s []] :: decls) = false := by decide +kernel

-- Pass three different scalar kinds through an entry point, a constructor and a method.
private def scalarParams : List Field :=
  [.mk s ["n"] intTy none, .mk s ["ok"] (.ident s "bool") none, .mk s ["msg"] (.ident s "string") none]
private def scalarArgs : List Expr := [.ident s "n", .ident s "ok", .ident s "msg"]
private def intResults : Option (List Field) := some [.mk s [] intTy none]
private def setN : Stmt := .assign s "=" [field] [.ident s "n"]
private def withInputs : List Decl := [
  .func s (some recv) "Set" scalarParams none (.block s [setN]),
  .func s none "Init" scalarParams (some [.mk s [] ptr none]) (.block s
    [localPtr, .expr s (.call s (.selector s (.ident s "p") "Set") scalarArgs false), .ret s [.ident s "p"]]),
  .func s none "Count" scalarParams intResults (.block s
    [.assign s ":=" [.ident s "p"] [.call s (.ident s "Init") scalarArgs false], .ret s [pf]])]

example : PointerPass.check (withInputs ++ decls) = true := by decide +kernel
example : PointerPass.check (.func s none "Run" [] intResults (.block s [.ret s
    [.call s (.ident s "Count") [.lit s .int "4", .ident s "true", .lit s .string "\"ok\""] false]]) ::
    withInputs ++ decls) = true := by decide +kernel

-- A pointer parameter may alias its caller. The check cannot treat it as a value.
example : PointerPass.check (.func s none "Read" recv intResults (.block s [get]) :: decls) = false := by
  decide +kernel

private def scalarFunc (g result : String) (e : Expr) : Decl :=
  .func s none g scalarParams (some [.mk s [] (.ident s result) none]) (.block s [.ret s [e]])

private def n : Expr := .ident s "n"
private def msg : Expr := .ident s "msg"
private def digit : Expr := .index s msg n
private def arithmetic : Expr := .binary s "*" (.paren s (.binary s "+" n (.lit s .int "1"))) (.unary s "-" n)
private def predicate : Expr := .binary s "&&" (.unary s "!" (.ident s "ok"))
  (.binary s "||" (.binary s "<" n (.lit s .int "0")) (.binary s "==" digit (.lit s .int "65")))

example : PointerPass.check (scalarFunc "Product" "int" arithmetic ::
    scalarFunc "Test" "bool" predicate :: scalarFunc "Pair" "string" (.binary s "+" msg msg) ::
    scalarFunc "Byte" "int" (.call s (.ident s "int") [digit] false) :: decls) = true := by decide +kernel

-- Go computes this sum at arbitrary precision. The agreement proof excludes two untyped operands.
example : PointerPass.check (scalarFunc "Sum" "int" (.binary s "+" (.lit s .int "1") (.lit s .int "2")) ::
    decls) = false := by decide +kernel

private def negative : Expr := .binary s "<" n (.lit s .int "0")
private def early : Decl := .func s (some recv) "MaybeSet" scalarParams none (.block s
  [.ifStmt s none negative (.block s [.ret s []]) none, setN])
private def choose : Decl := .func s (some recv) "Choose" scalarParams intResults (.block s [
  .ifStmt s (some (.assign s ":=" [.ident s "v"] [field])) (.ident s "ok")
    (.block s [.ret s [.ident s "v"]])
    (some (.ifStmt s none negative (.block s [get]) (some (.block s [setN, get]))))])

example : PointerPass.check (early :: choose :: decls) = true := by decide +kernel

-- BasicCode requires the same initializer in both trees, so a rewritten one fails.
example : PointerPass.check (.func s none "Branch" [] intResults (.block s [
    .ifStmt s (some (.assign s ":=" [.ident s "p"] [.unary s "&" lit]))
      (.binary s "<" pf (.lit s .int "0")) (.block s [.ret s [pf]]) none,
    .ret s [.lit s .int "0"]]) :: decls) = false := by decide +kernel

private def counterType (extra : List Field) : Decl :=
  .gen (.mk s "type" [.type s "Counter" (.structType s (.mk s ["n"] intTy none :: extra)) false])
private def enabled : Expr := .selector s (.ident s "c") "enabled"
private def text : Expr := .selector s (.ident s "c") "text"
private def mixed : List Decl := [
  counterType [.mk s ["enabled"] (.ident s "bool") none, .mk s ["text"] (.ident s "string") none],
  .func s (some recv) "Write" scalarParams (some [.mk s [] (.ident s "string") none]) (.block s [
    .assign s "=" [enabled] [.ident s "ok"],
    .ifStmt s none enabled (.block s [.assign s "+=" [text] [msg], inc]) none,
    .ret s [text]])]

example : PointerPass.check (mixed ++ decls.tail) = true := by decide +kernel

-- FieldTypes requires HoldsScalar for each field, even for an empty value struct.
example : PointerPass.check (counterType [.mk s ["other"] (.ident s "Other") none] ::
    .gen (.mk s "type" [.type s "Other" (.structType s []) false]) :: decls.tail) = false := by
  decide +kernel

end tolean.Go.Run.PointerExamples
