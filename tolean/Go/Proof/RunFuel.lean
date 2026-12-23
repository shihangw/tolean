import tolean.Go.Spec.Run

/-!
More fuel does not change the result of a run.

The fuel of `Spec/Run.lean` only bounds the depth of a run. When a run has a
result, a value or a panic with its store, every larger fuel gives the same
result. So a claim about a run can say that some fuel gives a result, without
naming one.
-/
namespace tolean.Go.Run

open tolean.Go.Syntax
open tolean.Go.Memory

/-- Every result of `x` is the result of `y`. -/
def Le {α : Type} (x y : M α) : Prop := ∀ m r, x m = some r → y m = some r

theorem Le.refl {α : Type} (x : M α) : Le x x := fun _ _ h => h

theorem Le.trans {α : Type} {x y z : M α} (h : Le x y) (k : Le y z) : Le x z :=
  fun m r e => k m r (h m r e)

theorem Le.stuck {α : Type} (x : M α) : Le stuck x := fun _ _ h => nomatch h

theorem Le.bind {α β : Type} {x x' : M α} {f f' : α → M β} (h : Le x x')
    (k : ∀ a, Le (f a) (f' a)) : Le (x >>= f) (x' >>= f') := by
  intro m r e
  change (x m).bind _ = _ at e
  change (x' m).bind _ = _
  cases hx : x m with
  | none => rw [hx] at e; cases e
  | some q =>
    rw [hx] at e
    rw [h m q hx]
    obtain ⟨a | a, s⟩ := q
    · exact e
    · exact k a s r e

/-- Each function of the interpreter keeps its results with one more unit of
fuel. -/
structure Grows (p : Program) (n : Nat) : Prop where
  operand : ∀ (env : Env) (e : Expr),
    Le (operand p n env e) (operand p (n + 1) env e)
  eval : ∀ (env : Env) (e : Expr),
    Le (eval p n env e) (eval p (n + 1) env e)
  evalOpt : ∀ (env : Env) (e : Option Expr),
    Le (evalOpt p n env e) (evalOpt p (n + 1) env e)
  evalList : ∀ (env : Env) (es : List Expr),
    Le (evalList p n env es) (evalList p (n + 1) env es)
  evalMulti : ∀ (env : Env) (es : List Expr),
    Le (evalMulti p n env es) (evalMulti p (n + 1) env es)
  element : ∀ (env : Env) (t : Ty) (e : Expr),
    Le (element p n env t e) (element p (n + 1) env t e)
  literal : ∀ (env : Env) (t : Ty) (elts : List Expr),
    Le (literal p n env t elts) (literal p (n + 1) env t elts)
  literalFields : ∀ (env : Env) (fs : List (String × Ty)) (v : Val) (elts : List Expr),
    Le (literalFields p n env fs v elts) (literalFields p (n + 1) env fs v elts)
  literalElems : ∀ (env : Env) (t : Ty) (vs : List Val) (es : List (Nat × Expr)),
    Le (literalElems p n env t vs es) (literalElems p (n + 1) env t vs es)
  literalEntries : ∀ (env : Env) (a : Nat) (k : Ty) (t : Ty) (elts : List Expr),
    Le (literalEntries p n env a k t elts) (literalEntries p (n + 1) env a k t elts)
  call : ∀ (env : Env) (e : Expr),
    Le (call p n env e) (call p (n + 1) env e)
  invoke : ∀ (fn : Func) (args : List TVal) (dots : Bool),
    Le (invoke p n fn args dots) (invoke p (n + 1) fn args dots)
  builtin : ∀ (env : Env) (f : String) (args : List Expr) (dots : Bool),
    Le (builtin p n env f args dots) (builtin p (n + 1) env f args dots)
  exec : ∀ (env : Env) (s : Stmt),
    Le (exec p n env s) (exec p (n + 1) env s)
  execList : ∀ (env : Env) (ss : List Stmt),
    Le (execList p n env ss) (execList p (n + 1) env ss)
  execInit : ∀ (env : Env) (s : Option Stmt),
    Le (execInit p n env s) (execInit p (n + 1) env s)
  operands : ∀ (env : Env) (es : List Expr),
    Le (operands p n env es) (operands p (n + 1) env es)
  declareVars : ∀ (env : Env) (specs : List Spec),
    Le (declareVars p n env specs) (declareVars p (n + 1) env specs)
  declareConsts : ∀ (env : Env) (groups : List (List String × Option Expr × List Expr)),
    Le (declareConsts p n env groups) (declareConsts p (n + 1) env groups)
  execClauses : ∀ (env : Env) (v : TVal) (clauses : List CaseClause) (dflt : Option (List Stmt)),
    Le (execClauses p n env v clauses dflt) (execClauses p (n + 1) env v clauses dflt)
  matchesAny : ∀ (env : Env) (v : TVal) (es : List Expr),
    Le (matches? p n env v es) (matches? p (n + 1) env v es)
  loop : ∀ (env : Env) (cond : Option Expr) (post : Option Stmt) (body : Stmt),
    Le (loop p n env cond post body) (loop p (n + 1) env cond post body)
  execRange : ∀ env op k v e body,
    Le (execRange p n env op k v e body) (execRange p (n + 1) env op k v e body)
  rounds : ∀ env op k v body keyType src i hi,
    Le (rounds p n env op k v body keyType src i hi) (rounds p (n + 1) env op k v body keyType src i hi)

/-- Compare two runs that differ only in the fuel of the calls inside. -/
macro "grow " h:term : tactic => `(tactic|
  repeat' first
    | with_reducible exact Le.refl _
    | exact Le.stuck _
    | with_reducible exact ($h).operand _ _
    | with_reducible exact ($h).eval _ _
    | with_reducible exact ($h).evalOpt _ _
    | with_reducible exact ($h).evalList _ _
    | with_reducible exact ($h).evalMulti _ _
    | with_reducible exact ($h).element _ _ _
    | with_reducible exact ($h).literal _ _ _
    | with_reducible exact ($h).literalFields _ _ _ _
    | with_reducible exact ($h).literalElems _ _ _ _
    | with_reducible exact ($h).literalEntries _ _ _ _ _
    | with_reducible exact ($h).call _ _
    | with_reducible exact ($h).invoke _ _ _
    | with_reducible exact ($h).builtin _ _ _ _
    | with_reducible exact ($h).exec _ _
    | with_reducible exact ($h).execList _ _
    | with_reducible exact ($h).execInit _ _
    | with_reducible exact ($h).operands _ _
    | with_reducible exact ($h).declareVars _ _
    | with_reducible exact ($h).declareConsts _ _
    | with_reducible exact ($h).execClauses _ _ _ _
    | with_reducible exact ($h).matchesAny _ _ _
    | with_reducible exact ($h).loop _ _ _ _
    | with_reducible exact ($h).execRange _ _ _ _ _ _
    | with_reducible exact ($h).rounds _ _ _ _ _ _ _ _ _
    | refine Le.bind ?_ fun _ => ?_
    | split)

/-- Unfold one step on each side, then compare. -/
macro "step " f:ident ih:term : tactic => `(tactic|
  (intros; unfold $f; (try dsimp only); grow $ih))

variable {p : Program} {n : Nat}

theorem operand_succ (ih : Grows p n) : ∀ (env : Env) (e : Expr),
    Le (operand p (n + 1) env e) (operand p (n + 2) env e) := by
  step operand ih

theorem eval_succ (ih : Grows p n) : ∀ (env : Env) (e : Expr),
    Le (eval p (n + 1) env e) (eval p (n + 2) env e) := by
  step eval ih

theorem evalOpt_succ (ih : Grows p n) : ∀ (env : Env) (e : Option Expr),
    Le (evalOpt p (n + 1) env e) (evalOpt p (n + 2) env e) := by
  step evalOpt ih

theorem evalList_succ (ih : Grows p n) : ∀ (env : Env) (es : List Expr),
    Le (evalList p (n + 1) env es) (evalList p (n + 2) env es) := by
  step evalList ih

theorem evalMulti_succ (ih : Grows p n) : ∀ (env : Env) (es : List Expr),
    Le (evalMulti p (n + 1) env es) (evalMulti p (n + 2) env es) := by
  step evalMulti ih

theorem element_succ (ih : Grows p n) : ∀ (env : Env) (t : Ty) (e : Expr),
    Le (element p (n + 1) env t e) (element p (n + 2) env t e) := by
  step element ih

theorem literal_succ (ih : Grows p n) : ∀ (env : Env) (t : Ty) (elts : List Expr),
    Le (literal p (n + 1) env t elts) (literal p (n + 2) env t elts) := by
  step literal ih

theorem literalFields_succ (ih : Grows p n) : ∀ (env : Env) (fs : List (String × Ty)) (v : Val) (elts : List Expr),
    Le (literalFields p (n + 1) env fs v elts) (literalFields p (n + 2) env fs v elts) := by
  step literalFields ih

theorem literalElems_succ (ih : Grows p n) : ∀ (env : Env) (t : Ty) (vs : List Val) (es : List (Nat × Expr)),
    Le (literalElems p (n + 1) env t vs es) (literalElems p (n + 2) env t vs es) := by
  step literalElems ih

theorem literalEntries_succ (ih : Grows p n) : ∀ (env : Env) (a : Nat) (k : Ty) (t : Ty) (elts : List Expr),
    Le (literalEntries p (n + 1) env a k t elts) (literalEntries p (n + 2) env a k t elts) := by
  step literalEntries ih

theorem call_succ (ih : Grows p n) : ∀ (env : Env) (e : Expr),
    Le (call p (n + 1) env e) (call p (n + 2) env e) := by
  step call ih

theorem invoke_succ (ih : Grows p n) : ∀ (fn : Func) (args : List TVal) (dots : Bool),
    Le (invoke p (n + 1) fn args dots) (invoke p (n + 2) fn args dots) := by
  step invoke ih

theorem builtin_succ (ih : Grows p n) : ∀ (env : Env) (f : String) (args : List Expr) (dots : Bool),
    Le (builtin p (n + 1) env f args dots) (builtin p (n + 2) env f args dots) := by
  step builtin ih

theorem exec_succ (ih : Grows p n) : ∀ (env : Env) (s : Stmt),
    Le (exec p (n + 1) env s) (exec p (n + 2) env s) := by
  step exec ih

theorem execList_succ (ih : Grows p n) : ∀ (env : Env) (ss : List Stmt),
    Le (execList p (n + 1) env ss) (execList p (n + 2) env ss) := by
  step execList ih

theorem execInit_succ (ih : Grows p n) : ∀ (env : Env) (s : Option Stmt),
    Le (execInit p (n + 1) env s) (execInit p (n + 2) env s) := by
  step execInit ih

theorem operands_succ (ih : Grows p n) : ∀ (env : Env) (es : List Expr),
    Le (operands p (n + 1) env es) (operands p (n + 2) env es) := by
  step operands ih

theorem declareVars_succ (ih : Grows p n) : ∀ (env : Env) (specs : List Spec),
    Le (declareVars p (n + 1) env specs) (declareVars p (n + 2) env specs) := by
  step declareVars ih

theorem declareConsts_succ (ih : Grows p n) : ∀ (env : Env) (groups : List (List String × Option Expr × List Expr)),
    Le (declareConsts p (n + 1) env groups) (declareConsts p (n + 2) env groups) := by
  step declareConsts ih

theorem execClauses_succ (ih : Grows p n) : ∀ (env : Env) (v : TVal) (clauses : List CaseClause) (dflt : Option (List Stmt)),
    Le (execClauses p (n + 1) env v clauses dflt) (execClauses p (n + 2) env v clauses dflt) := by
  step execClauses ih

theorem matchesAny_succ (ih : Grows p n) : ∀ (env : Env) (v : TVal) (es : List Expr),
    Le (matches? p (n + 1) env v es) (matches? p (n + 2) env v es) := by
  step matches? ih

theorem loop_succ (ih : Grows p n) : ∀ (env : Env) (cond : Option Expr) (post : Option Stmt) (body : Stmt),
    Le (loop p (n + 1) env cond post body) (loop p (n + 2) env cond post body) := by
  step loop ih

theorem execRange_succ (ih : Grows p n) : ∀ env op k v e body,
    Le (execRange p (n + 1) env op k v e body) (execRange p (n + 2) env op k v e body) := by
  step execRange ih

theorem rounds_succ (ih : Grows p n) : ∀ env op k v body keyType src i hi,
    Le (rounds p (n + 1) env op k v body keyType src i hi) (rounds p (n + 2) env op k v body keyType src i hi) := by
  step rounds ih

theorem grows (p : Program) : ∀ n, Grows p n
  | 0 => by constructor <;> (intros; exact Le.stuck _)
  | n + 1 =>
    have ih := grows p n
    ⟨operand_succ ih, eval_succ ih, evalOpt_succ ih, evalList_succ ih, evalMulti_succ ih,
     element_succ ih, literal_succ ih, literalFields_succ ih, literalElems_succ ih,
     literalEntries_succ ih, call_succ ih, invoke_succ ih, builtin_succ ih, exec_succ ih,
     execList_succ ih, execInit_succ ih, operands_succ ih, declareVars_succ ih,
     declareConsts_succ ih, execClauses_succ ih, matchesAny_succ ih, loop_succ ih,
     execRange_succ ih, rounds_succ ih⟩

theorem Le.foldlM {α β : Type} {f f' : β → α → M β} (h : ∀ b a, Le (f b a) (f' b a)) :
    ∀ (as : List α) (b : β), Le (as.foldlM f b) (as.foldlM f' b)
  | [], _ => Le.refl _
  | a :: as, b => by
    simp only [List.foldlM_cons]
    exact Le.bind (h b a) fun b => Le.foldlM h as b

theorem Le.forM {α : Type} {f f' : α → M PUnit} (h : ∀ a, Le (f a) (f' a)) :
    ∀ as : List α, Le (as.forM f) (as.forM f')
  | [] => Le.refl _
  | a :: as => Le.bind (h a) fun _ => Le.forM h as

theorem start_succ (p : Program) (n : Nat) : Le (start p n) (start p (n + 1)) := by
  unfold start
  refine Le.bind (Le.refl _) fun p => Le.bind (Le.refl _) fun vs => ?_
  refine Le.bind (Le.foldlM (fun p v => ?_) _ _) fun p => ?_
  · exact Le.bind ((grows p n).evalMulti _ _) fun _ => Le.refl _
  · exact Le.bind (Le.forM (fun f => Le.bind ((grows p n).invoke _ _ _) fun _ => Le.refl _) _)
      fun _ => Le.refl _

/-- When a run has a result with some fuel, it has the same result with more. -/
theorem run_mono {p : Program} {n k : Nat} (le : n ≤ k) {name : String} {args : List TVal}
    {m : Store} {r : Except Panic (List TVal) × Store} (h : run p n name args m = some r) :
    run p k name args m = some r := by
  induction le with
  | refl => exact h
  | @step k _ ih =>
    simp only [run, Option.bind_eq_bind, Option.bind_eq_some_iff] at ih ⊢
    obtain ⟨f, hf, h⟩ := ih
    exact ⟨f, hf, (Le.bind (start_succ p k) fun p => (grows p k).invoke _ _ _) m r h⟩

end tolean.Go.Run
