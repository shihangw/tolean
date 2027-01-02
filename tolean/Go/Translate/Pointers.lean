import tolean.Go.Spec.Eval
import tolean.Go.Syntax.Names

/-!
The pass that writes pointers in the owner form.

A Go method with a pointer receiver can change the struct of its caller. In
the owner form it takes the struct and returns it after its results, so the
output needs no memory:

- `func (c *C) Add(n int) int { c.t += n; return c.t }` becomes
  `func (c C) Add(n int) (int, C) { c.t = c.t + n; return c.t, c }`;
- `x := c.Add(2)` becomes `x, c' := c.Add(2)`, then `c = c'`;
- `c := &C{}` becomes `c := C{}`, and a function that returns a new `*C`
  returns a `C`.

This is exact only when one name can reach the struct. So the pass keeps a
declaration as it is, for the older string translation, unless each use of a
pointer is one of these: the read or the assignment of a field, the call of a
method, and `return p` of a local pointer. A name that the function declares
twice is left out too, so a name always means one variable.

`Proof/PointerPass.lean` checks the result of this pass for a subset of
programs. For that subset the certificate relates the store interpreter on
the original declarations to the printed functions. See `docs/decisions/2026-12-31-go-pointer-receivers.md`.
-/
namespace tolean.Go.Pointers

open tolean.Go.Syntax

/-- What the pass knows about the package. -/
structure Info where
  /-- The methods with a pointer receiver, by a name that no other method has. -/
  methods : List String
  /-- Those of `methods` that change their receiver. -/
  changing : List String := []
  /-- The functions whose one result is a new `*T`. -/
  makers : List String
  /-- The functions and methods that the pass leaves as they are and that have
  a pointer in their receiver, parameters or results. -/
  refused : List String
  /-- The number of results of each function and method. -/
  arity : List (String × Nat)
  /-- The type `T` of the receiver `*T` of a method, and of the result `*T` of
  a function. -/
  types : List (String × String)
  /-- The named type that a function without a receiver returns, alone. -/
  returned : List (String × String)
  /-- The type of the receiver and the named type of the only result, for a
  method with a value receiver. -/
  methodReturned : List (String × String × String)
  /-- The struct types of the package. -/
  structTypes : List String
deriving BEq

/-- What the pass knows inside one function. -/
structure Ctx extends Info where
  /-- The names of pointers to a struct that this function owns or borrows. -/
  pointers : List String
  /-- The receiver, when it is a pointer. The caller owns its struct. -/
  receiver : Option String
  /-- The names of variables that hold a struct or point to one, each with the
  type of the struct. -/
  structs : List (String × String)
  /-- The receiver goes after the results of each `return`. -/
  returnsReceiver : Bool
  /-- The result is a new pointer. -/
  maker : Bool
  /-- The number of results. -/
  results : Nat

/-- The rewritten syntax, or `none` when the pass leaves the function as it
is. The state is the list of the names whose struct the code changes. -/
abbrev M := StateT (List String) Option

def refuse {α : Type} : M α := fun _ => none

def changed (x : String) : M Unit := modify (x :: ·)

/-- The variable `x` holds the struct type that declares the method `m`, or
points to it. A struct that embeds the type has the method too, but the call
changes only the embedded field then. -/
def Ctx.has (c : Ctx) (x m : String) : Bool :=
  match c.structs.lookup x, c.types.lookup m with
  | some t, some t' => t == t'
  | _, _ => false

/-- A pointer is somewhere in the type. -/
def hasStar : Expr → Bool
  | .star .. => true
  | .paren _ e | .sliceType _ e | .ellipsis _ e | .arrayType _ _ e => hasStar e
  | .mapType _ k v => hasStar k || hasStar v
  | .funcType .. | .structType .. | .interfaceType .. => true
  | _ => false

def fieldsHaveStar (fs : List Field) : Bool := fs.any fun | .mk _ _ t _ => hasStar t

mutual

/-- An expression in which no pointer is used other than to read a field or
to call a method that does not change its receiver. -/
def expr (c : Ctx) : Expr → M Expr
  | .ident s n =>
    if c.pointers.contains n || c.makers.contains n || c.refused.contains n then refuse
    else return .ident s n
  | .lit s k r => return .lit s k r
  | .composite s t es => do
    if t.any hasStar then refuse
    -- The keys of a struct literal name fields.
    return .composite s t (← elements c (t matches some (.ident ..)) es)
  | .keyValue s k v => return .keyValue s (← expr c k) (← expr c v)
  | .paren s e => return .paren s (← expr c e)
  | .call s (.selector s' (.ident s'' x) m) args dots => do
    if c.changing.contains m || c.refused.contains m then refuse
    let args ← exprs c args
    if c.methods.contains m && !c.has x m then refuse
    if c.methods.contains m || c.pointers.contains x then
      return .call s (.selector s' (.ident s'' x) m) args dots
    return .call s (.selector s' (← expr c (.ident s'' x)) m) args dots
  | .call s f args dots => return .call s (← expr c f) (← exprs c args) dots
  | .selector s (.ident s' x) f =>
    if c.methods.contains f || c.refused.contains f then refuse
    else if c.pointers.contains x then return .selector s (.ident s' x) f
    else return .selector s (← expr c (.ident s' x)) f
  | .selector s e f =>
    if c.methods.contains f || c.refused.contains f then refuse
    else return .selector s (← expr c e) f
  | .index s e i => return .index s (← expr c e) (← expr c i)
  | .sliceExpr s e l h => return .sliceExpr s (← expr c e) (← optExpr c l) (← optExpr c h)
  | .unary s op e => if op == "&" then refuse else return .unary s op (← expr c e)
  | .binary s op l r => return .binary s op (← expr c l) (← expr c r)
  | .sliceType s e => if hasStar e then refuse else return .sliceType s e
  | _ => refuse

def exprs (c : Ctx) : List Expr → M (List Expr)
  | [] => return []
  | e :: es => return (← expr c e) :: (← exprs c es)

def optExpr (c : Ctx) : Option Expr → M (Option Expr)
  | none => return none
  | some e => return some (← expr c e)

/-- The elements of a composite literal. `fields` says that the keys are
the names of fields. -/
def elements (c : Ctx) (fields : Bool) : List Expr → M (List Expr)
  | [] => return []
  | .keyValue s k v :: es => do
    let k ← if fields then pure k else expr c k
    return .keyValue s k (← expr c v) :: (← elements c fields es)
  | e :: es => return (← expr c e) :: (← elements c fields es)

end

/-- A new struct that a pointer points to: `&T{…}`, or a call of a function
that returns one. -/
def newStruct (c : Ctx) : Expr → M Expr
  | .unary _ "&" (.composite s (some (.ident s' t)) es) => expr c (.composite s (some (.ident s' t)) es)
  | .call s (.ident s' f) args false =>
    if c.makers.contains f then return .call s (.ident s' f) (← exprs c args) false else refuse
  | _ => refuse

/-- The variable and the call, for a call `x.m(…)` of a method that changes
its receiver. The name of the variable is in the list of changed names then. -/
def changingCall (c : Ctx) : Expr → M (Option (String × Nat × Expr))
  | .call s (.selector s' (.ident s'' x) m) args false =>
    if c.changing.contains m then do
      unless c.has x m do refuse
      changed x
      return some (x, (c.arity.lookup m).getD 0,
        .call s (.selector s' (.ident s'' x) m) (← exprs c args) false)
    else return none
  | _ => return none

/-- A target of an assignment. -/
def target (c : Ctx) : Expr → M Expr
  | .selector s (.ident s' x) f => do
    if c.pointers.contains x then changed x
    expr c (.selector s (.ident s' x) f)
  | e => expr c e

def targets (c : Ctx) : List Expr → M (List Expr)
  | [] => return []
  | e :: es => return (← target c e) :: (← targets c es)

/-- The name of the new struct of `x` that the call at `sp` returns. No Go
name has a `'`. -/
def newName (x : String) (sp : Span) : String := Eval.stateName x sp

/-- The new variable that has result `i` of the call at `sp` for a moment. No
name of Go has a `'`, so it differs from `newName x sp` for each variable `x`. -/
def resultName (i : Nat) (sp : Span) : String := newName s!"result'{i}" sp

/-- `return es`, with the receiver at the end when the function returns it. -/
def ret (c : Ctx) (s : Span) (es : List Expr) : List Expr :=
  if c.returnsReceiver then es ++ (c.receiver.map (.ident s)).toList else es

/-- `p.f op= e` and `p.f++` as `p.f = p.f op e`: reading the field of an
owned struct has no effect, so it can stand twice. -/
def update (c : Ctx) (s : Span) (op : String) (t e : Expr) : M (Option Stmt) :=
  match t with
  | .selector _ (.ident _ x) _ =>
    if c.pointers.contains x then do
      let t ← target c t
      return some (.assign s "=" [t] [.binary s op t (← expr c e)])
    else return none
  | _ => return none

/-- One statement of the list, for a place that takes only one. -/
def single : List Stmt → M Stmt
  | [s] => return s
  | _ => refuse

mutual

/-- The statement in the owner form. -/
def stmt (c : Ctx) : Stmt → M (List Stmt)
  | .block s ss => return [.block s (← stmts c ss)]
  | .expr s e => do
    match ← changingCall c e with
    | some (x, n, e) => return [.assign s "=" (List.replicate n (.ident s "_") ++ [.ident s x]) [e]]
    | none => return [.expr s (← expr c e)]
  | .assign s op lhs [e] => do
    match ← changingCall c e with
    | some (x, _, e) =>
      if op == ":=" then
        return [.assign s ":=" (lhs ++ [.ident s (newName x s)]) [e],
          .assign s "=" [.ident s x] [.ident s (newName x s)]]
      else if op != "=" then refuse
      else
        match lhs with
        -- `y.f = x.m()` sets the field after the call, so in the new struct
        -- when `y` is `x`.
        | [.selector s' (.ident s'' y) f] =>
          let t ← target c (.selector s' (.ident s'' y) f)
          return [.assign s ":=" [.ident s (resultName 0 s), .ident s (newName x s)] [e],
            .assign s "=" [.ident s x] [.ident s (newName x s)],
            .assign s "=" [t] [.ident s (resultName 0 s)]]
        | _ =>
          if (lhs.flatMap Eval.Expr.idents).contains x then refuse
          return [.assign s "=" ((← targets c lhs) ++ [.ident s x]) [e]]
    | none =>
      match lhs with
      | [.ident s' p] =>
        if c.pointers.contains p then
          -- A new struct for the receiver would not reach the caller.
          if (op == ":=" || op == "=") && c.receiver != some p then
            return [.assign s op [.ident s' p] [← newStruct c e]]
          else refuse
        else return [.assign s op [.ident s' p] [← expr c e]]
      | [t] =>
        if op == "=" then return [.assign s op [← target c t] [← expr c e]]
        else
          match ← update c s (op.dropEnd 1).toString t e with
          | some s => return [s]
          | none => return [.assign s op [← expr c t] [← expr c e]]
      | _ => return [.assign s op (← targets c lhs) [← expr c e]]
  | .assign s op lhs es => return [.assign s op (← targets c lhs) (← exprs c es)]
  | .incDec s op t => do
    match ← update c s (op.dropEnd 1).toString t (.lit s .int "1") with
    | some s => return [s]
    | none => return [.incDec s op (← expr c t)]
  | .decl s (.mk s' k specs) => return [.decl s (.mk s' k (← specList c specs))]
  | .ret s [e] => do
    if c.maker then
      match e with
      | .ident s' p =>
        if c.pointers.contains p && c.receiver != some p then return [.ret s [.ident s' p]] else refuse
      | e => return [.ret s [← newStruct c e]]
    else
      match ← changingCall c e with
      | some (x, n, e) =>
        let rs := (List.range n).map fun i => resultName i s
        return [.assign s ":=" ((rs ++ [newName x s]).map (.ident s)) [e],
          .assign s "=" [.ident s x] [.ident s (newName x s)],
          .ret s (ret c s (rs.map (.ident s)))]
      | none =>
        if c.returnsReceiver && c.results != 1 then refuse
        return [.ret s (ret c s [← expr c e])]
  | .ret s es => do
    if c.returnsReceiver && c.results != es.length then refuse
    return [.ret s (ret c s (← exprs c es))]
  | .brk s => return [.brk s]
  | .cont s => return [.cont s]
  | .ifStmt s i t b e =>
    return [.ifStmt s (← optStmt c i) (← expr c t) (← single (← stmt c b)) (← optStmt c e)]
  | .forStmt s i t p b =>
    return [.forStmt s (← optStmt c i) (← optExpr c t) (← optStmt c p) (← single (← stmt c b))]
  | .range s op k v x b =>
    return [.range s op (← optExpr c k) (← optExpr c v) (← expr c x) (← single (← stmt c b))]
  | .switchStmt s i t s' cs =>
    return [.switchStmt s (← optStmt c i) (← optExpr c t) s' (← clauses c cs)]
  | .typeSwitch .. | .deferStmt .. => refuse

def stmts (c : Ctx) : List Stmt → M (List Stmt)
  | [] => return []
  | s :: ss => return (← stmt c s) ++ (← stmts c ss)

def optStmt (c : Ctx) : Option Stmt → M (Option Stmt)
  | none => return none
  | some s => return some (← single (← stmt c s))

def clauses (c : Ctx) : List CaseClause → M (List CaseClause)
  | [] => return []
  | .mk s es body :: cs => do
    let es ← match es with
      | some es => some <$> exprs c es
      | none => pure none
    return .mk s es (← stmts c body) :: (← clauses c cs)

def specList (c : Ctx) : List Spec → M (List Spec)
  | [] => return []
  | .value s ns t vs :: rest => do
    if t.any hasStar then refuse
    return .value s ns t (← exprs c vs) :: (← specList c rest)
  | _ :: _ => refuse

end

mutual

/-- The names that a statement declares as a pointer to a new struct, with
the type of the struct. -/
def pointersOf (info : Info) : Stmt → List (String × String)
  | .assign _ ":=" [.ident _ p] [.unary _ "&" (.composite _ (some (.ident _ t)) _)] => [(p, t)]
  | .assign _ ":=" [.ident _ p] [.call _ (.ident _ f) _ false] =>
    if info.makers.contains f then [(p, (info.types.lookup f).getD "")] else []
  | .block _ ss => pointersOfList info ss
  | .ifStmt _ i _ b e => pointersOfOption info i ++ pointersOf info b ++ pointersOfOption info e
  | .forStmt _ i _ _ b => pointersOfOption info i ++ pointersOf info b
  | .range _ _ _ _ _ b => pointersOf info b
  | .switchStmt _ i _ _ cs => pointersOfOption info i ++ pointersOfClauses info cs
  | _ => []

def pointersOfList (info : Info) : List Stmt → List (String × String)
  | [] => []
  | s :: ss => pointersOf info s ++ pointersOfList info ss

def pointersOfOption (info : Info) : Option Stmt → List (String × String)
  | none => []
  | some s => pointersOf info s

def pointersOfClauses (info : Info) : List CaseClause → List (String × String)
  | [] => []
  | .mk _ _ body :: cs => pointersOfList info body ++ pointersOfClauses info cs

/-- The names that a statement declares as a variable with a value of a named
type, with the type. `known` has the variables that are declared before it. -/
def structsOf (info : Info) (known : List (String × String)) : Stmt → List (String × String)
  | .assign _ ":=" [.ident _ x] [.composite _ (some (.ident _ t)) _] => [(x, t)]
  | .assign _ ":=" [.ident _ x] [.ident _ y] => ((known.lookup y).map (x, ·)).toList
  | .assign _ ":=" [.ident _ x] [.call _ (.ident _ f) _ false] =>
    ((info.returned.lookup f).map (x, ·)).toList
  | .assign _ ":=" [.ident _ x] [.call _ (.selector _ (.ident _ y) m) _ false] =>
    match known.lookup y, info.methodReturned.lookup m with
    | some t, some (t', u) => if t == t' then [(x, u)] else []
    | _, _ => []
  | .decl _ (.mk _ "var" specs) => specs.flatMap fun
    | .value _ ns (some (.ident _ t)) _ => ns.map (·, t)
    | _ => []
  | .block _ ss => structsOfList info known ss
  | .ifStmt _ i _ b e =>
    let i := structsOfOption info known i
    i ++ structsOf info (i ++ known) b ++ structsOfOption info (i ++ known) e
  | .forStmt _ i _ _ b =>
    let i := structsOfOption info known i
    i ++ structsOf info (i ++ known) b
  | .range _ _ _ _ _ b => structsOf info known b
  | .switchStmt _ i _ _ cs =>
    let i := structsOfOption info known i
    i ++ structsOfClauses info (i ++ known) cs
  | _ => []

def structsOfList (info : Info) (known : List (String × String)) : List Stmt → List (String × String)
  | [] => []
  | s :: ss =>
    let new := structsOf info known s
    new ++ structsOfList info (new ++ known) ss

def structsOfOption (info : Info) (known : List (String × String)) : Option Stmt → List (String × String)
  | none => []
  | some s => structsOf info known s

def structsOfClauses (info : Info) (known : List (String × String)) :
    List CaseClause → List (String × String)
  | [] => []
  | .mk _ _ body :: cs => structsOfList info known body ++ structsOfClauses info known cs

end

/-- The receiver `(r *T)`: its name, its place and `T`. -/
def pointerReceiver? : List Field → Option (Option String × Span × String)
  | [.mk s [r] (.star _ (.ident _ t)) _] => some (some r, s, t)
  | [.mk s [] (.star _ (.ident _ t)) _] => some (none, s, t)
  | _ => none

/-- The result `*T`, when it is the only one and has no name. -/
def pointerResult? : Option (List Field) → Option (Span × String)
  | some [.mk s [] (.star _ (.ident _ t)) _] => some (s, t)
  | _ => none

/-- The parameters that hold a value of a named type, with the type. -/
def structParams (fs : List Field) : List (String × String) :=
  fs.flatMap fun
    | .mk _ ns (.ident _ t) _ => ns.map (·, t)
    | _ => []

/-- The last statement is a `return`. -/
def returns : List Stmt → Bool
  | [] => false
  | [.ret ..] => true
  | _ :: ss => returns ss

/-- The function in the owner form, and whether it changes its receiver. -/
def func (info : Info) : Decl → Option (Decl × Bool)
  | .func s recv name params results (.block sb body) => do
    let own := recv.bind pointerReceiver?
    let made := if recv.isNone then pointerResult? results else none
    if fieldsHaveStar params || (made.isNone && fieldsHaveStar (results.getD [])) ||
      (own.isNone && fieldsHaveStar (recv.getD [])) then none
    let receiver := own.bind (·.1)
    let names := Eval.fieldNames (recv.getD []) ++ Eval.fieldNames params ++
      Eval.fieldNames (results.getD []) ++ Eval.stmtsDeclares body
    let pointed := (own.bind fun (r, _, t) => r.map (·, t)).toList ++ pointersOfList info body
    let pointers := pointed.map (·.1)
    let known := pointed ++ structParams params ++ structParams (recv.getD [])
    let structs := known ++ structsOfList info known body
    let once := fun x => x != "_" && names.count x == 1
    unless pointed.all fun (p, t) => once p && info.structTypes.contains t do none
    let changes := own.isSome && info.changing.contains name
    -- A bare `return` of named results would lose the receiver.
    if changes && !(Eval.fieldNames (results.getD [])).isEmpty then none
    let c : Ctx := { info with
      pointers, receiver, structs := structs.filter fun (x, t) => once x && info.structTypes.contains t,
      returnsReceiver := changes,
      maker := made.isSome, results := Eval.resultCount results }
    let (body, touched) ← (stmts c body).run []
    let body := if changes && results.isNone && !returns body then body ++ [.ret default (ret c default [])]
      else body
    let recv := match own with
      | some (r, s, t) => some [.mk s r.toList (.ident s t) none]
      | none => recv
    let results := match own, made with
      | some (_, s, t), _ => if changes then some (results.getD [] ++ [.mk s [] (.ident s t) none]) else results
      | none, some (s, t) => some [.mk s [] (.ident s t) none]
      | none, none => results
    return (.func s recv name params results (.block sb body), receiver.any touched.contains)
  | _ => none

/-- The declaration has a pointer in its receiver, parameters or results. -/
def signatureHasStar : Decl → Bool
  | .func _ recv _ params results _ =>
    fieldsHaveStar (recv.getD []) || fieldsHaveStar params || fieldsHaveStar (results.getD [])
  | .gen _ => false

/-- Look for a pointer signature or a local that starts with a struct address.
The certificate command uses this test to decide whether to check the pass.
A constructor has a pointer signature, so we need no constructor table. -/
def usesPointers : Decl → Bool
  | d@(.func _ _ _ _ _ body) =>
    let empty : Info := {
      methods := [], makers := [], refused := [], arity := [],
      types := [], returned := [], methodReturned := [], structTypes := [] }
    signatureHasStar d || !(pointersOf empty body).isEmpty
  | .gen _ => false

def nameOf : Decl → String
  | .func _ _ name .. => name
  | .gen _ => ""

/-- The names that a declaration mentions, also those after a dot. -/
def mentioned : Decl → List String
  | .func _ _ _ _ _ body => stmtIdents body
  | .gen (.mk _ _ specs) => specsNames specs

/-- One round of the search for the functions with pointers that the pass can
write: it leaves out those that it cannot write with what `info` says, and
adds the methods that change their receiver. A declaration that the pass
cannot write keeps its calls as they are, so the methods and functions that it
mentions have to stay as they are too. -/
def step (decls : List Decl) (info : Info) : Info :=
  let results := decls.map fun d => (d, func info d)
  let failed := results.flatMap fun (d, r) =>
    if r.isSome then []
    else (if signatureHasStar d then [nameOf d] else []) ++
      (mentioned d).filter fun n => info.methods.contains n || info.makers.contains n
  let changes := results.filterMap fun (d, r) => if r.any (·.2) then some (nameOf d) else none
  { info with
    methods := info.methods.filter (!failed.contains ·)
    makers := info.makers.filter (!failed.contains ·)
    refused := (info.refused ++ failed).eraseDups
    changing := ((info.changing ++ changes).filter (!failed.contains ·)).eraseDups }

/-- Rounds until one changes nothing, at most as many as the number says. -/
def rounds (decls : List Decl) : Nat → Info → Info
  | 0, info => info
  | n + 1, info =>
    let next := step decls info
    if next == info then info
    else rounds decls n next

/-- The declarations in the owner form. A declaration that the pass cannot
write stays as it is. -/
def lower (decls : List Decl) : List Decl :=
  let names := decls.map nameOf
  let pointed := decls.filter signatureHasStar
  let single := fun n => n != "_" && names.count n == 1
  let methods := pointed.filterMap fun
    | .func _ (some recv) n .. => if single n && (pointerReceiver? recv).isSome then some n else none
    | _ => none
  let makers := pointed.filterMap fun
    | .func _ none n _ results _ => if single n && (pointerResult? results).isSome then some n else none
    | _ => none
  let start : Info := {
    methods, makers
    refused := (pointed.map nameOf).filter fun n => !methods.contains n && !makers.contains n
    arity := decls.filterMap fun
      | .func _ _ n _ results _ => some (n, Eval.resultCount results)
      | .gen _ => none
    types := decls.filterMap fun
      | .func _ recv n _ results _ =>
        match recv.bind pointerReceiver?, pointerResult? results with
        | some (_, _, t), _ => some (n, t)
        | none, some (_, t) => if recv.isNone then some (n, t) else none
        | none, none => none
      | .gen _ => none
    returned := decls.filterMap fun
      | .func _ none n _ (some [.mk _ [] (.ident _ t) _]) _ => some (n, t)
      | _ => none
    methodReturned := decls.filterMap fun
      | .func _ (some [.mk _ _ (.ident _ t) _]) n _ (some [.mk _ [] (.ident _ u) _]) _ =>
        if single n then some (n, t, u) else none
      | _ => none
    structTypes := decls.flatMap fun
      | .gen (.mk _ _ specs) => specs.filterMap fun
        | .type _ n (.structType ..) _ => some n
        | _ => none
      | _ => [] }
  -- Each round but the last moves a name from one list to another.
  let info := rounds decls (2 * pointed.length + 1) start
  decls.map fun d => ((func info d).map (·.1)).getD d

end tolean.Go.Pointers
