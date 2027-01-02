import Lean.Data.Name
import tolean.Go.Syntax.Names
import tolean.Go.Syntax.Parser
import tolean.Go.Translate.ModelNames
import tolean.Go.Translate.Pointers
import tolean.Go.Translate.Pure
import tolean.Go.Translate.Uses

/-!
The Go translator. It reads the files of one Go package, keeps the root
functions and the declarations they reach, and writes them as Lean
definitions over the model in `tolean/Go/Spec/Basic.lean`.

- A function that calls a method on an interface parameter, such as a store,
  becomes a function in `StateM State`. The interface becomes a structure of the
  methods the code calls, each a step in `StateM State`, so a model of the store
  can be plugged in later.
- A `range` loop becomes its own recursive function over the list.
  `continue` is the recursive call, `break` returns the locals that the loop
  changes, and `return` leaves the function with its result.
- `int` and `int64` arithmetic wraps as Go's does, through `Go.wrap64`.
- Code that only feeds observability, such as tracing and timing, is erased:
  statements that read a value of an erased type or call an erased package.
  An erased statement may only assign through the erased value, so erasing it
  cannot change any other value.

Everything else is refused with a position and a reason.
-/
namespace tolean.Go.Translate

open tolean tolean.Go.Syntax

/-! ## Types -/

inductive Ty where
  | int
  | bool
  | string
  | byte
  | named (name : String)
  | slice (elem : Ty)
  | array (len : Nat) (elem : Ty)
  | error
  | context
  /-- A value that the translation erases. -/
  | erased
  | nil
  | tuple (items : List Ty)
  | localMap (key value : Ty)
  /-- A fresh struct that a function allocates and hands to its caller. -/
  | pointer (name : String)
  /-- A type parameter of the function being written. -/
  | param (name : String)
  /-- A function parameter. -/
  | func (params results : List Ty)
deriving BEq, Inhabited, Repr

structure Config where
  roots : List String
  /-- Named types whose values are erased, such as a trace collector. -/
  eraseTypes : List String
  /-- Packages whose calls are erased, such as `time`. -/
  erasePackages : List String

structure FuncDef where
  file : String
  name : String
  /-- The receiver's name and type name, for a method. -/
  recv : Option (String × String)
  pointerReceiver : Bool := false
  params : List (String × Expr)
  results : List Expr
  body : Stmt
  span : Span
  typeParams : List String := []

structure TypeDef where
  file : String
  name : String
  type : Expr
  alias : Bool

structure ValueDef where
  file : String
  name : String
  keyword : String
  type : Option Expr
  value : Option Expr
  span : Span

structure Pkg where
  name : String
  types : List TypeDef := []
  funcs : List FuncDef := []
  values : List ValueDef := []
  /-- Each file's imports: the name an import binds, and its full path. -/
  imports : List (String × List (String × String)) := []

structure Local where
  go : String
  lean : String
  ty : Ty
  ownedPointer : Bool := false
  rangeBinder : Bool := false
  mapFields : List (String × Ty) := []
  /-- A pointer receiver: the caller still owns the struct. -/
  borrowed : Bool := false
  /-- A slice that started as `[]T{…}`, `make` or `var`. -/
  freshSlice : Bool := false
  /-- A parameter of the function being written. -/
  isParam : Bool := false
deriving Inhabited

/-- What `return`, `break` and `continue` mean where a statement stands. -/
inductive Mode where
  | top
  /-- In the body of the loop function `name`. `fixed` are the arguments
  passed unchanged, `next` the index and list for the next iteration, and
  `written` the loop's changing locals. -/
  | loop (name : String) (fixed : List String) (next : String) (written : List Local)

structure TState where
  pkg : Pkg
  /-- The Lean namespace of the output. -/
  ns : String := ""
  /-- The type names that a field of the structure being written hides. -/
  hidden : List String := []
  /-- The names that need their full form (`capturedModelNames`). -/
  captured : List String := []
  /-- The names that the function being written declares. -/
  locals : List String := []
  cfg : Config
  file : String := ""
  scopes : List (List Local) := [[]]
  used : List String := []
  mutNames : List String := []
  aux : Array String := #[]
  loopCount : Nat := 0
  fnName : String := ""
  effectful : List String := []
  /-- The interface methods the translated code calls. -/
  methods : List (String × String) := []
  inEffectful : Bool := false
  /-- The functions whose output returns an `Except`, because they can panic:
  those that the proved path writes so, and those here that call one. -/
  panicking : List String := []
  inPanicking : Bool := false
  /-- The state type parameter of effectful functions: `State`, or a fresh
  name when the package uses `State`. -/
  stateVar : String := "State"
  results : List Ty := []
  /-- The type parameters in scope. -/
  typeParams : List String := []
  /-- The receiver and the slice parameters that the function being written
  changes. It returns them after its results. -/
  changed : List Local := []
  mapOwners : List String := []
  /-- The pointer methods that change their receiver, as `T.m`. -/
  updating : List String := []
  /-- The output passes a local struct as an interface value. -/
  adapts : Bool := false
  /-- The functions that write to a slice parameter, and which parameters. -/
  mutating : List (String × List Nat) := []
  /-- The functions that keep no slice they are given. -/
  keepsNone : List String := []
  /-- The names that can share a slice in the function being written. -/
  shared : List String := []
  /-- The Go name of the function being written. -/
  current : String := ""
  /-- Functions whose own code checks for a panic, such as at an index. -/
  indexes : List String := []
  /-- The kinds of the panics that the operands of the statement so far can
  cause, without those of calls. -/
  panicKinds : List Panic := []
  /-- The statement so far holds a call that can panic. -/
  sawCall : Bool := false
  /-- A trailing argument of fmt.Errorf. The output drops only its value. -/
  formatArg : Bool := false
  /-- The number of expression steps that need a monadic bind. -/
  steps : Nat := 0
  /-- The package's constants as `Eval.constExpr` reads them, with the names
  and type names that the package declares. -/
  goConsts : List (String × Option String × Eval.Val) := []
  goNames : List String := []
  goTypes : List (String × String) := []
  /-- The functions and variables of the package that the output already
  defines. -/
  written : List String := []
  /-- The functions that append to a slice parameter, with the positions of
  those parameters. -/
  appending : List (String × List Nat) := []
  /-- The local slices that the statement being written may append to. -/
  appendTo : List String := []

abbrev TM := StateT TState (Except String)

def fail {A : Type} (span : Span) (message : String) : TM A := do
  let s ← get
  throw s!"{s.file}:{span.start.line}:{span.start.col}: {message}"

/-- Run `act` on syntax from `file`, so that an error names that file. -/
def inFile {A : Type} (file : String) (act : TM A) : TM A := do
  let saved := (← get).file
  modify fun s => { s with file }
  let result ← act
  modify fun s => { s with file := saved }
  return result

/-- The names that the output writes in the body of a function, such as
`Id.run`, which a local of the function would take the place of. -/
def shadowable : List String := ["Id", "ForInStep", "pure"]

/-- `name`, a name that the output takes from Lean or from the model, as `full`
when something could capture the short form: the namespace or a declaration of
the output (`captured`), or a field of the structure that is being written, a
type of the package or a local of the function (`shadowable`) with the name
`head`. -/
def outside (head name : String) (full : String := "_root_." ++ name) : TM String := do
  let s ← get
  return if s.captured.contains name || s.hidden.contains head ||
    s.pkg.types.any (·.name == head) || (shadowable.contains head && s.locals.contains head)
    then full else name

/-- The name `name` of the model, such as `Go.wrap64`. Each one that the string
translation writes short goes through here. -/
def model (name : String) (head : String := "") : TM String :=
  outside head name s!"_root_.tolean.{name}"

/-- `pure` as the function being written names it. -/
def pureName : TM String := outside "pure" "pure" "_root_.Pure.pure"

/-- The monad of the function being written: `StateM` for effects, and
`Except Go.Panic` over it when the function can panic. -/
def monadText : TM String := do
  let st ← get
  let panic ← model "Go.Panic"
  match st.inEffectful, st.inPanicking with
    | true, true => return s!"{← outside "ExceptT" "ExceptT"} {panic} ({← outside "StateM" "StateM"} {st.stateVar})"
    | true, false => return s!"{← outside "StateM" "StateM"} {st.stateVar}"
    | false, true => return s!"{← outside "Except" "Except"} {panic}"
    | false, false => outside "Id" "Id"

/-! ## Names -/

def leanKeywords : List String := Pure.leanKeywords

def leanName (n : String) : String := if leanKeywords.contains n then s!"«{n}»" else n

/-! ## Reading the package -/

def fieldNames (fields : List Field) : List (String × Expr) :=
  fields.flatMap fun
    | .mk _ [] ty _ => [("_", ty)]
    | .mk _ names ty _ => names.map (·, ty)

/-- The fields of a struct. An embedded field has the name of its type. -/
def structFieldNames (fields : List Field) : List (String × Expr) :=
  fields.flatMap fun
    | .mk _ [] ty _ => match ty with
      | .ident _ n | .star _ (.ident _ n) | .selector _ _ n => [(n, ty)]
      | _ => [("_", ty)]
    | .mk _ names ty _ => names.map (·, ty)

/-- The names of the embedded fields of a struct. -/
def embeddedNames (fields : List Field) : List String :=
  fields.flatMap fun
    | .mk _ [] ty _ => (structFieldNames [.mk default [] ty none]).map (·.1)
    | _ => []

def typeNameOf : Expr → Option String
  | .ident _ n => some n
  | .star _ (.ident _ n) => some n
  | _ => none

def readPkg (files : List (String × File)) : Except String Pkg := do
  let mut pkg : Pkg := { name := (files.head?.map (·.2.package)).getD "" }
  for (path, f) in files do
    if f.decls.any Eval.importFails then
      throw s!"{path}: an import path does not decode to UTF-8 text"
    pkg := { pkg with imports := pkg.imports ++ [(path, f.decls.flatMap Eval.importBindings)] }
    for d in f.decls do
      match d with
      | .func span recv name params results body =>
        let recv? := match recv with
          | some [.mk _ [r] ty _] => (typeNameOf ty).map (r, ·)
          | some [.mk _ [] ty _] => (typeNameOf ty).map ("_", ·)
          | _ => none
        let fname := match recv? with
          | some (_, t) => s!"{t}.{name}"
          | none => name
        pkg := { pkg with funcs := pkg.funcs ++ [{
          file := path, name := fname, recv := recv?, params := fieldNames params,
          pointerReceiver := recv matches some [.mk _ _ (.star ..) _],
          results := ((results.getD []).flatMap fun
            | .mk _ [] ty _ => [ty]
            | .mk _ names ty _ => names.map fun _ => ty),
          body, span }] }
      | .gen (.mk _ kw specs) =>
        for spec in specs do
          match spec with
          | .type _ name ty alias =>
            pkg := { pkg with types := pkg.types ++ [{ file := path, name, type := ty, alias }] }
          | .value span names ty values =>
            for (n, i) in names.zipIdx do
              pkg := { pkg with values := pkg.values ++ [{
                file := path, name := n, keyword := kw, type := ty, value := values[i]?, span }] }
          | .import .. => pure ()
  return pkg

/-- Whether the name `q` in `file` is an import of the package at `path`.
A package such as `example.com/errors` also binds `errors`, so the name
alone does not tell the standard library apart. -/
def Pkg.importsAs (pkg : Pkg) (file q path : String) : Bool :=
  (((pkg.imports.lookup file).getD []).lookup q) == some path

/-! ## Walking the syntax tree -/

/-- Every name a declaration mentions, for the dependency closure. -/
def FuncDef.idents (f : FuncDef) : List String :=
  (f.recv.map (·.2)).toList ++ f.params.flatMap (exprIdents ·.2) ++ f.results.flatMap exprIdents ++
    stmtIdents f.body

/-- The names a type declaration mentions. An interface mentions only the
signatures of the methods named in `mentioned`, the ones the code calls. -/
def typeIdents (mentioned : List String) (td : TypeDef) : List String :=
  match td.type with
  | .interfaceType _ methods =>
    methods.flatMap fun
      | f@(.mk _ [name] _ _) => if mentioned.contains name then fieldIdents f else []
      | f => fieldIdents f
  | ty => exprIdents ty

/-- A binding records the declared type when we can recover it without a
Go type checker. A local of unknown type still hides the package name. -/
private abbrev Bindings := List (String × Option String)

private def literalType : Expr → Option String
  | .composite _ (some ty) _ => typeNameOf ty
  | .paren _ e | .unary _ "&" e => literalType e
  | _ => none

private def receiverType (env : Bindings) : Expr → Option String
  | .paren _ e => receiverType env e
  | .ident _ name => (env.lookup name).join
  | e => literalType e

private def bindingsAfter (env : Bindings) : Stmt → Bindings
  | .assign _ ":=" lhs rhs => lhs.zipIdx.foldl (fun acc (e, i) => match e with
    | .ident _ n => (n, rhs[i]?.bind (receiverType env)) :: acc
    | _ => acc) env
  | .decl _ (.mk _ _ specs) => specs.foldl (fun acc spec => match spec with
    | .value _ ns ty _ => ns.map (·, ty.bind typeNameOf) ++ acc
    | _ => acc) env
  | _ => env

/-- The names of the types in `e` that no local of `env` hides. -/
private def typeNamesIn (env : Bindings) (e : Expr) : List String :=
  (exprIdents e).filter fun n => (env.lookup n).isNone

mutual

/-- The package-level names an expression mentions. A method call adds
`T.m` when the receiver's type `T` is known, and `.m` otherwise. The key `k`
of an element `k: v` adds `:k`, because it can be a constant or a field. -/
private def referenceNames (env : Bindings) : Expr → List String
  | .ident _ n => if (env.lookup n).isSome then [] else [n]
  | .lit .. => []
  | .selector _ obj _ => referenceNames env obj
  | .composite _ ty elts => optTypes env ty ++ referencesIn env elts
  | .keyValue _ k v => (match k with
    | .ident _ n => if (env.lookup n).isSome then [] else [":" ++ n]
    | _ => []) ++ (if k matches .ident .. then [] else referenceNames env k) ++ referenceNames env v
  | .paren _ e | .star _ e | .unary _ _ e => referenceNames env e
  | .index _ a b | .binary _ _ a b => referenceNames env a ++ referenceNames env b
  | .sliceExpr _ e lo hi => referenceNames env e ++ optReferences env lo ++ optReferences env hi
  | .call _ f args _ =>
    let names := referenceNames env f ++ referencesIn env args
    match f with
    | .selector _ obj n => ((receiverType env obj).getD "" ++ "." ++ n) :: names
    | _ => names
  | .typeAssert _ e t => referenceNames env e ++ optTypes env t
  | .funcLit _ t b =>
    let params := match t with
      | .funcType _ ps _ => fieldNames ps
      | _ => []
    typeNamesIn env t ++ references (params.map (fun (n, ty) => (n, typeNameOf ty)) ++ env) b
  | .sliceType s e => typeNamesIn env (.sliceType s e)
  | .arrayType s n e => typeNamesIn env (.arrayType s n e)
  | .mapType s k v => typeNamesIn env (.mapType s k v)
  | .structType s fs => typeNamesIn env (.structType s fs)
  | .interfaceType s fs => typeNamesIn env (.interfaceType s fs)
  | .funcType s ps rs => typeNamesIn env (.funcType s ps rs)
  | .ellipsis s e => typeNamesIn env (.ellipsis s e)

private def optTypes (env : Bindings) : Option Expr → List String
  | none => []
  | some e => typeNamesIn env e

private def optReferences (env : Bindings) : Option Expr → List String
  | none => []
  | some e => referenceNames env e

private def referencesIn (env : Bindings) : List Expr → List String
  | [] => []
  | e :: es => referenceNames env e ++ referencesIn env es

private def references (env : Bindings) : Stmt → List String
  | .block _ ss => stmtReferences env ss
  | .expr _ e | .deferStmt _ e | .incDec _ _ e => referenceNames env e
  | .ret _ es => referencesIn env es
  | .assign _ op lhs rhs =>
    (if op == ":=" then [] else referencesIn env lhs) ++ referencesIn env rhs
  | .decl _ (.mk _ _ specs) => specReferences env specs
  | .ifStmt _ i c b e =>
    let inner := (i.map (bindingsAfter env)).getD env
    optStmtReferences env i ++ referenceNames inner c ++ references inner b ++
      optStmtReferences inner e
  | .range _ op k v xs b =>
    let inner := if op == some ":=" then
      bindingsAfter env (.assign default ":=" (k.toList ++ v.toList) []) else env
    (if op == some ":=" then [] else optReferences env k ++ optReferences env v) ++
      referenceNames env xs ++ references inner b
  | .forStmt _ i c p b =>
    let inner := (i.map (bindingsAfter env)).getD env
    optStmtReferences env i ++ optReferences inner c ++ optStmtReferences inner p ++
      references inner b
  | .switchStmt _ i t _ cs =>
    let inner := (i.map (bindingsAfter env)).getD env
    optStmtReferences env i ++ optReferences inner t ++ clauseReferences inner cs
  | .typeSwitch _ i g _ cs =>
    let inner := (i.map (bindingsAfter env)).getD env
    optStmtReferences env i ++ references inner g ++ clauseReferences (bindingsAfter inner g) cs
  | .brk _ | .cont _ => []

private def optStmtReferences (env : Bindings) : Option Stmt → List String
  | none => []
  | some s => references env s

private def stmtReferences (env : Bindings) : List Stmt → List String
  | [] => []
  | s :: ss => references env s ++ stmtReferences (bindingsAfter env s) ss

private def specReferences (env : Bindings) : List Spec → List String
  | [] => []
  | .value _ _ ty vs :: rest => optTypes env ty ++ referencesIn env vs ++ specReferences env rest
  | .type _ _ ty _ :: rest => typeNamesIn env ty ++ specReferences env rest
  | .import .. :: rest => specReferences env rest

private def clauseReferences (env : Bindings) : List CaseClause → List String
  | [] => []
  | .mk _ es body :: cs => (match es with
    | some es => referencesIn env es
    | none => []) ++ stmtReferences env body ++ clauseReferences env cs

end

/-- The package-level names a function's signature and body mention. -/
private def FuncDef.references (f : FuncDef) : List String :=
  let bindings := f.params.map (fun (n, ty) => (n, typeNameOf ty)) ++
    f.recv.toList.map (fun (n, t) => (n, some t))
  (f.recv.map (·.2)).toList ++ f.params.flatMap (exprIdents ·.2) ++ f.results.flatMap exprIdents ++
    Translate.references bindings f.body

/-- Whether `refs` can call the method `f`. A name `T.m` that no method has,
as when `T` is an interface, can stand for any method `m`. -/
private def callsMethod (pkg : Pkg) (refs : List String) (f : FuncDef) : Bool :=
  match f.recv with
  | none => false
  | some (_, t) =>
    let suffix := (f.name.drop t.length).toString
    refs.any fun r => r == f.name ||
      (r.endsWith suffix && r.length ≥ suffix.length && !pkg.funcs.any (·.name == r))

/-- The roots and every package-level declaration they reach. A method is
reached when its receiver type is reached and a reached body can call it. -/
def closure (pkg : Pkg) (roots : List String) : List String := Id.run do
  let mut reached : List String := roots
  let mut fuel := 1000
  let mut changed := true
  while changed && fuel > 0 do
    fuel := fuel - 1
    changed := false
    let funcs := pkg.funcs.filter (reached.contains ·.name)
    let values := pkg.values.filter (reached.contains ·.name)
    let mentioned := funcs.flatMap FuncDef.idents ++ values.flatMap fun v =>
      (v.type.map exprIdents).getD [] ++ (v.value.map exprIdents).getD []
    let refs := funcs.flatMap FuncDef.references ++
      values.flatMap (fun v => (v.type.map exprIdents).getD [] ++
        v.value.toList.flatMap (referenceNames [])) ++
      (pkg.types.filter (reached.contains ·.name)).flatMap (typeIdents mentioned)
    let next := (pkg.types.map (·.name)).filter refs.contains ++
      (pkg.values.map (·.name)).filter (fun n => refs.contains n || refs.contains (":" ++ n)) ++
      pkg.funcs.filterMap fun f => match f.recv with
        | none => if refs.contains f.name then some f.name else none
        | some (_, t) => if reached.contains t && callsMethod pkg refs f then some f.name else none
    for m in next do
      if !reached.contains m then
        reached := reached ++ [m]
        changed := true
  return reached

/-! ## Type expressions -/

def lookupType (n : String) : TM (Option TypeDef) := do
  return (← get).pkg.types.find? (·.name == n)

partial def resolveType (e : Expr) : TM Ty := do
  let cfg := (← get).cfg
  match e with
  | .ident s n =>
    if (← get).typeParams.contains n then return .param n
    match n with
    | "int" | "int64" => return .int
    | "bool" => return .bool
    | "string" => return .string
    | "byte" | "uint8" => return .byte
    | "error" => return .error
    | _ =>
      if (← get).typeParams.contains n then return .param n
      if cfg.eraseTypes.contains n then return .erased
      match ← lookupType n with
      | some { type := .structType _ fields, file, .. } =>
        for (_, ft) in structFieldNames fields do
          if ft matches .mapType .. then
            return ← inFile file (fail ft.span "this type is not supported outside a fresh local map owner")
        return .named n
      | some _ => return .named n
      | none => fail s s!"the type '{n}' is not supported"
  | .selector _ (.ident _ "context") "Context" => return .context
  | .star s inner =>
    match inner with
    | .ident _ n => if cfg.eraseTypes.contains n then return .erased else fail s "pointers are not supported"
    | _ => fail s "pointers are not supported"
  | .sliceType _ elem => return .slice (← resolveType elem)
  | .arrayType s (.lit _ .int raw) elem =>
    match raw.toNat? with
    | some n => return .array n (← resolveType elem)
    | none => fail s "an array length must be a decimal literal"
  | .paren _ inner => resolveType inner
  | other => fail other.span "this type is not supported"

/-- The Lean name of the package's type `n`. -/
def typeText (n : String) : TM String := do
  let s ← get
  -- A local with the name of the type would capture it.
  return if s.hidden.contains n || s.locals.contains n then s!"_root_.{s.ns}.{leanName n}" else leanName n

/-- Names that the output uses. A local with such a name gets another one. -/
def outputNames : List String :=
  ["true", "false", "none", "some", "default", "pure", "decide", "Go", "Int", "Bool", "String",
    "UInt8", "List", "Vector", "Sum", "Id", "Except", "ExceptT", "StateM", "Unit"]

/-- A field or a method is in the namespace of its struct, and so is each
method. One with the name of a Lean type or value that the output uses, such
as `Int`, or of a declaration of the package would capture that name there.
The output declares it `protected`, so that only `x.Int` and `T.Int` name it. -/
def captures (pkg : Pkg) (name : String) : Bool :=
  outputNames.contains name || pkg.types.any (·.name == name) ||
    pkg.funcs.any (·.name == name) || pkg.values.any (·.name == name)

/-- The components of the Lean namespace `ns`, and `ns` without the space
around it. -/
def parseNamespace (ns : String) : Except String (List String × String) := do
  let ns := ns.trimAscii.toString
  let components := ns.toName.components
  if components.isEmpty || components.any (fun c => c matches .num .. || c == `_root_) then
    throw s!"'{ns}' is not the name of a Lean namespace"
  return (components.map (·.toString (escape := false)), ns)

/-- The namespace of the certificate of a translation in the namespace `ns`.
`«Go»Cert` is not a name, so the suffix goes inside the quotes. -/
def certNamespace (ns : String) : String :=
  if ns.endsWith "»" then s!"{(ns.dropEnd 1).toString}Cert»" else ns ++ "Cert"

/-- The full names, as components, that the translation of `pkg` declares in
the namespace with the components `ns`. Of the methods of the interfaces, the
output declares those in `methods`; `none` counts every one. -/
def declaredNames (pkg : Pkg) (cfg : Config) (ns : List String)
    (methods : Option (List (String × String))) : List (List String) :=
  let reached := closure pkg cfg.roots
  let types := pkg.types.filter fun t => reached.contains t.name && !cfg.eraseTypes.contains t.name
  let members := types.flatMap fun t => match t.type with
    | .structType _ fields => (structFieldNames fields).map fun f => [t.name, f.1]
    | .interfaceType _ ms => match methods with
      | some used => (used.filter (·.1 == t.name)).map fun m => [t.name, m.2]
      | none => ms.filterMap fun
        | .mk _ [m] _ _ => some [t.name, m]
        | _ => none
    | _ => []
  let declared := members ++ types.map (fun t => [t.name]) ++
    (pkg.funcs.filter (reached.contains ·.name)).map (·.name.splitOn ".") ++
    (pkg.values.filter (reached.contains ·.name)).map (fun v => [v.name])
  declared.map (ns ++ ·)

/-- The names that need their full form in the translation of `pkg` in the
namespace `ns`, written from the namespaces `writing` or from one of the types
in `ns`. It includes `tolean` when `open tolean` could open a namespace of the
output. -/
def capturedModelNames (pkg : Pkg) (cfg : Config) (ns : List String)
    (writing : List (List String)) (methods : Option (List (String × String)) := none) :
    List String :=
  let declared := declaredNames pkg cfg ns methods
  let writing := writing ++ pkg.types.map (fun t => ns ++ [t.name])
  let hidesModel := writing.any fun w => (List.range w.length).any fun k =>
    k > 0 && (ns :: declared).any ((w.take k ++ ["tolean"]).isPrefixOf ·)
  (if hidesModel then ["tolean"] else []) ++ tolean.Go.IR.capturedNames writing declared

/-- `open tolean`, from the root when the output could hide the namespace. -/
def openModel (captured : List String) : String :=
  if captured.contains "tolean" then "open _root_.tolean" else "open tolean"

/-- The name that the translation reads for the Go identifier `name`. Lean
reads `_root_` in a name as the root, also in quotes, so the identifier gets a
`'`, which no Go identifier has. -/
def goName (name : String) : String := if name == "_root_" then "_root_'" else name

/-- `cfg` with its Go identifiers as the translation reads them. -/
def Config.goNames (cfg : Config) : Config :=
  { roots := cfg.roots.map goName, eraseTypes := cfg.eraseTypes.map goName,
    erasePackages := cfg.erasePackages.map goName }

/-- The tokens of a Go file, with the identifiers as the translation reads
them. -/
def lexGo (source : String) : Except ParseError (Array Token) := do
  return (← lex source).map fun t => match t.kind with
    | .ident name => { t with kind := .ident (goName name) }
    | _ => t

def parseGo (source : String) : Except ParseError File := do
  match Parse.parseFile.run { tokens := ← lexGo source } with
  | .ok f _ => .ok f
  | .error e _ => .error e

/-- `protected ` when `f` is a method whose name would capture another. -/
def methodMark (pkg : Pkg) (f : FuncDef) : String :=
  match f.recv with
  | some (_, t) => if captures pkg (f.name.drop (t.length + 1)).toString then "protected " else ""
  | none => ""

/-- The Lean name `lt` of the type `t`. A type of the package named `Int` cannot
hide the basic type. -/
def rootName (t : Ty) (lt : String) : String :=
  if [Ty.int, .bool, .byte, .string].contains t && !lt.startsWith "_root_." then "_root_." ++ lt
  else lt

/-- The Lean type for `t`. `State` is the state type of the current function, for
interface types. -/
partial def leanType (t : Ty) : TM String := do
  match t with
  | .int => outside "Int" "Int"
  | .bool => outside "Bool" "Bool"
  | .string => outside "String" "String"
  | .byte => outside "UInt8" "UInt8"
  | .error => model "Go.error" (head := "Go")
  | .context => model "Go.Context" (head := "Go")
  | .slice e => return s!"({← outside "List" "List"} {← leanType e})"
  | .array n e => return s!"({← outside "Vector" "Vector"} {← leanType e} {n})"
  | .localMap k v =>
    let part := fun t => do return rootName t (← leanType t)
    return s!"(_root_.List ({← part k} × {← part v}))"
  | .tuple [] => outside "Unit" "Unit"
  | .tuple ts => return "(" ++ " × ".intercalate (← ts.mapM leanType) ++ ")"
  | .named n =>
    match ← lookupType n with
    | some { type := .interfaceType .., .. } => return s!"({← typeText n} {(← get).stateVar})"
    | _ => typeText n
  | .pointer n => typeText n
  | .param n => return leanName n
  | .func ps rs => do
    let r ← leanType (match rs with
      | [t] => t
      | ts => .tuple ts)
    return s!"({" → ".intercalate ((← ps.mapM leanType) ++ [r])})"
  | .erased | .nil => outside "Unit" "Unit"

/-- The underlying type of a named type, through aliases and definitions. -/
partial def underlying (t : Ty) : TM Ty := do
  match t with
  | .named n =>
    match ← lookupType n with
    | some { type := .structType .., .. } | some { type := .interfaceType .., .. } => return t
    | some td => underlying (← inFile td.file (resolveType td.type))
    | none => return t
  | _ => return t

/-- The struct type whose methods a value or pointer of type `t` has. A type
that is defined as another struct type has none of its methods, and its own
are not supported. An alias has the methods of its type. -/
def methodStruct? (t : Ty) : TM (Option String) := do
  let mut t := t
  for _ in [0:(← get).pkg.types.length + 1] do
    let some n := (match t with
      | .named n | .pointer n => some n
      | _ => none) | return none
    match ← lookupType n with
    | some { type := .structType .., .. } => return some n
    | some td =>
      unless td.alias do return none
      t ← inFile td.file (resolveType td.type)
    | none => return none
  return none

partial def zeroOf (t : Ty) : TM String := do
  match ← underlying t with
  | .int => return "0"
  | .bool => outside "false" "false" "_root_.Bool.false"
  | .string => return "\"\""
  | .byte => return "0"
  | .error => return s!"({← outside "none" "none" "_root_.Option.none"} : {← leanType .error})"
  | .slice _ => return "[]"
  | .array n e => return s!"({← outside "Vector" "Vector.replicate" "_root_.Vector.replicate"} {n} {← zeroOf e})"
  | .named n => return "({} : " ++ (← typeText n) ++ ")"
  | _ => outside "default" "default" "_root_.Inhabited.default"

/-- The fields of a struct type, by name. -/
def structFields (n : String) : TM (List (String × Ty)) := do
  match ← lookupType n with
  | some { type := .structType _ fields, file, .. } => inFile file do
    (structFieldNames fields).mapM fun (fname, ty) => do return (fname, ← resolveType ty)
  | _ => return []

/-- The path of fields from the struct `n` to the field `name`, and its type.
Go looks for a promoted field at the smallest depth of embedding. A method
with that name at a smaller depth, or two fields at the same depth, give
`none`. -/
def fieldPath (n name : String) : TM (Option (List String × Ty)) := do
  let mut level : List (List String × String) := [([], n)]
  -- Each level goes one embedded struct deeper, and Go refuses a cycle.
  for _ in [0:(← get).pkg.types.length + 1] do
    let mut found := []
    let mut next := []
    for (path, tn) in level do
      let .named tn ← underlying (.named tn) | continue
      if (← get).pkg.funcs.any (·.name == s!"{tn}.{name}") then return none
      let fields ← structFields tn
      if let some (_, t) := fields.find? (·.1 == name) then found := (path ++ [name], t) :: found
      if let some { type := .structType _ fs, .. } ← lookupType tn then
        for e in embeddedNames fs do
          if let some (_, .named inner) := fields.find? (·.1 == e) then
            next := next ++ [(path ++ [e], inner)]
    match found with
    | [one] => return some one
    | _ :: _ => return none
    | [] => level := next
  return none

/-- A method of an interface or of one that it embeds: its parameter types and
result types. -/
def ifaceMethod (iface method : String) : TM (Option (List Ty × List Ty)) := do
  let mut pending := [iface]
  let mut seen := []
  for _ in [0:(← get).pkg.types.length + 1] do
    let mut next := []
    for n in pending do
      if seen.contains n then continue
      seen := n :: seen
      let some td ← lookupType n | continue
      match td.type with
      | .interfaceType _ ms =>
        for m in ms do
          match m with
          | .mk _ [name] (.funcType _ ps rs) _ =>
            if name == method then
              return ← inFile td.file do
                let params ← (fieldNames ps).mapM fun (_, t) => resolveType t
                let results ← ((rs.getD []).flatMap fun
                    | .mk _ [] t _ => [t]
                    | .mk _ ns t _ => ns.map fun _ => t).mapM resolveType
                return some (params, results)
          | .mk _ [] (.ident _ inner) _ => next := next ++ [inner]
          | _ => pure ()
      | .ident _ inner => next := next ++ [inner]
      | _ => pure ()
    pending := next
  return none

/-- Run `act` with the file and the type parameters of `f` in scope. -/
def inSignature {A : Type} (f : FuncDef) (act : TM A) : TM A := do
  let saved := (← get).typeParams
  modify fun s => { s with typeParams := f.typeParams }
  let result ← inFile f.file act
  modify fun s => { s with typeParams := saved }
  return result

/-- One type for each parameter or result of a function type. -/
def resultFields (fields : List Field) : List Expr :=
  fields.flatMap fun
    | .mk _ [] t _ => [t]
    | .mk _ ns t _ => ns.map fun _ => t

/-- The type of a parameter of `f`. -/
def paramType (f : FuncDef) (ty : Expr) : TM Ty := inSignature f do
  match ty with
  | .funcType s ps (some rs) =>
    let ts := fun fs => (resultFields fs).mapM resolveType
    if rs.isEmpty then fail s "a function parameter needs a result"
    return .func (← ts ps) (← ts rs)
  | .funcType s _ none => fail s "a function parameter needs a result"
  | _ => resolveType ty

/-- The result types of `f`. -/
def resultTypes (f : FuncDef) : TM (List Ty) := inSignature f do
  match f.results with
  | [.star s (.ident ts n)] =>
    match ← lookupType n with
    | some { type := .structType .., .. } =>
      if (← get).cfg.eraseTypes.contains n then return [.erased]
      discard (resolveType (.ident ts n))
      return [.pointer n]
    | _ => return [← resolveType (.star s (.ident ts n))]
  | rs => rs.mapM resolveType

def isIface (t : Ty) : TM Bool := do
  match t with
  | .named n =>
    match ← lookupType n with
    | some { type := .interfaceType .., .. } => return true
    | _ => return false
  | _ => return false

/-- `t` with a type for each type parameter. -/
def Ty.instantiate (types : List (String × Ty)) : Ty → Ty
  | .param n => (types.lookup n).getD (.param n)
  | .slice e => .slice (e.instantiate types)
  | .array n e => .array n (e.instantiate types)
  | .func ps rs => .func (ps.map (·.instantiate types)) (rs.map (·.instantiate types))
  | .tuple ts => .tuple (ts.map (·.instantiate types))
  | t => t

/-- The type parameters in `t`. -/
def Ty.params : Ty → List String
  | .param n => [n]
  | .slice e | .array _ e => e.params
  | .func ps rs => ps.flatMap Ty.params ++ rs.flatMap Ty.params
  | .tuple ts => ts.flatMap Ty.params
  | _ => []

/-- The types that make the parameter type `t` equal to the argument type
`arg`, added to `types`. -/
def Ty.infer (types : List (String × Ty)) : Ty → Ty → Option (List (String × Ty))
  | .param n, arg => match types.lookup n with
    | some t => if t == arg then some types else none
    | none => some ((n, arg) :: types)
  | .slice t, .slice arg => t.infer types arg
  | .array _ t, .array _ arg => t.infer types arg
  | _, _ => some types

def resultTy : List Ty → Ty
  | [t] => t
  | ts => .tuple ts

/-! ## Scopes -/

def lookupLocal (n : String) : TM (Option Local) := do
  for scope in (← get).scopes do
    if let some l := scope.find? (·.go == n) then return some l
  return none

/-- A Lean name that no local uses. Except for the own name of a Go local, it
also avoids each name of the package. `base` can be a Lean name in quotes, and
a number goes inside them. -/
def freshName (base : String) (added := true) : TM String := do
  let s ← get
  let base := String.ofList (base.toList.filter fun c => c != '«' && c != '»')
  let package := s.pkg.values.map (leanName ·.name) ++ s.pkg.funcs.map (leanName ·.name) ++
    s.pkg.types.map (leanName ·.name)
  let mut name := leanName base
  let mut k := 1
  -- Even a quoted local can capture the prefix of an absolute model name.
  while name == "«_root_»" || outputNames.contains name || s.used.contains name ||
      ((added || k > 1) && package.contains name) do
    k := k + 1
    name := leanName s!"{base}_{k}"
  modify fun s => { s with used := name :: s.used }
  return name

def declare (go : String) (ty : Ty) (ownedPointer := false) (rangeBinder := false)
    (mapFields : List (String × Ty) := []) (borrowed := false) (freshSlice := false)
    (isParam := false) : TM Local := do
  let lean ← if go == "_" then pure "_" else freshName go (added := false)
  let l : Local := { go, lean, ty, ownedPointer, rangeBinder, mapFields, borrowed, freshSlice, isParam }
  modify fun s => match s.scopes with
    | top :: rest => { s with scopes := (l :: top) :: rest }
    | [] => { s with scopes := [[l]] }
  return l

def pushScope : TM Unit := modify fun s => { s with scopes := [] :: s.scopes }
def popScope : TM Unit := modify fun s => { s with scopes := s.scopes.tail! }

def inCurrentScope (n : String) : TM (Option Local) := do
  return ((← get).scopes.head?.bind (·.find? (·.go == n)))

/-! ## Expressions -/

def stripUnderscores (s : String) : String := s.foldl (fun acc c => if c == '_' then acc else acc.push c) ""

def intLiteral (span : Span) (raw : String) : TM String := do
  let raw := stripUnderscores raw
  -- Go reads `017` as octal.
  if raw.length > 1 && raw.startsWith "0" && (raw.toList.all Char.isDigit) then
    let v := raw.toList.drop 1 |>.foldl (fun acc c => acc * 8 + (c.toNat - '0'.toNat)) 0
    return toString v
  if raw.startsWith "0x" || raw.startsWith "0X" || raw.startsWith "0b" || raw.startsWith "0B" ||
      raw.startsWith "0o" || raw.startsWith "0O" || raw.toList.all Char.isDigit then
    return raw.toLower
  fail span s!"the literal {raw} is not supported"

/-- The value of a Go string literal, raw or interpreted. -/
def stringValue (span : Span) (raw : String) : TM String := do
  let cs := raw.toList
  if cs.head? == some '`' then return String.ofList (cs.drop 1 |>.dropLast)
  let body := (cs.drop 1).dropLast
  let rec go : List Char → String → Except String String
    | [], acc => .ok acc
    | '\\' :: c :: rest, acc =>
      match c with
      | 'n' => go rest (acc.push '\n')
      | 't' => go rest (acc.push '\t')
      | 'r' => go rest (acc.push '\r')
      | '\\' => go rest (acc.push '\\')
      | '"' => go rest (acc.push '"')
      | '\'' => go rest (acc.push '\'')
      | _ => .error s!"the escape \\{c} is not supported"
    | c :: rest, acc => go rest (acc.push c)
  match go body "" with
  | .ok v => return v
  | .error m => fail span m

def arithOps : List String := ["+", "-", "*"]
def compareOps : List String := ["==", "!=", "<", "<=", ">", ">="]

/-- The names that an integer constant expression reads, when `e` has the
form of one (Go specification, "Constant expressions"): integer literals,
names, and the arithmetic and comparison operators on them. Whether each
name is a constant is for the caller to check. `none` for any other form. -/
def constLeaves : Expr → Option (List String)
  | .lit _ .int _ => some []
  | .ident _ n => some [n]
  | .paren _ e => constLeaves e
  | .unary _ op a => if op == "-" || op == "+" then constLeaves a else none
  | .binary _ op a b =>
    if arithOps.contains op || compareOps.contains op || op == "/" || op == "%" then
      match constLeaves a, constLeaves b with
      | some x, some y => some (x ++ y)
      | _, _ => none
    else none
  | _ => none

/-- Whether `q` names the import of the standard library package `path`
in the current file, and no local hides it. -/
def stdImport (q path : String) : TM Bool := do
  if (← lookupLocal q).isSome then return false
  let st ← get
  return st.pkg.importsAs st.file q path

/-- `errors.New` or `fmt.Errorf` when the callee is that function of the
standard library. -/
def stdCallee : Expr → TM (Option String)
  | .selector _ (.ident _ q) "New" => do
    return if ← stdImport q "errors" then some "errors.New" else none
  | .selector _ (.ident _ q) "Errorf" => do
    return if ← stdImport q "fmt" then some "fmt.Errorf" else none
  | _ => return none

/-- The text of `errors.New(text)` when the package-level variable `v` starts
with that call of the standard library. Such a variable holds one error for
the whole run, so its name identifies the value. -/
def sentinelText? (v : ValueDef) : TM (Option String) := do
  match v.keyword, v.value with
  | "var", some (.call _ (.selector _ (.ident _ q) "New") [.lit ls .string raw] _) =>
    if (← get).pkg.importsAs v.file q "errors" then return some (← stringValue ls raw)
    return none
  | _, _ => return none

/-- Whether `e` names a package-level variable that `sentinelText?` reads. -/
def isSentinelVar : Expr → TM Bool
  | .paren _ e => isSentinelVar e
  | .ident _ n => do
    if (← lookupLocal n).isSome then return false
    match (← get).pkg.values.find? (·.name == n) with
    | some v => return (← sentinelText? v).isSome
    | none => return false
  | _ => return false

/-- Whether a value of type `t` holds an error: the type `error`, or a struct
or an array with such a part. Without fuel the answer is yes, which refuses. -/
def holdsError : Nat → Ty → TM Bool
  | 0, _ => return true
  | fuel + 1, t => do
    match ← underlying t with
    | .error => return true
    | .array _ e => holdsError fuel e
    | .named n => (← structFields n).anyM fun (_, ft) => holdsError fuel ft
    | _ => return false

/-- Refuses `lhs == rhs` when Lean's equality would not be Go's. Go compares
two errors by identity: two calls of `errors.New` give different values,
also for one text (Go specification, "Comparison operators"; package
`errors`, `New`). The output keeps an identity only for a package-level
variable that `errors.New` initializes, so one side must be such a variable
or `nil`. A struct or an array with an error inside has no such side. -/
def equalityGuard (s : Span) (lhs rhs : Expr) (ta tb : Ty) : TM Unit := do
  if ta == .nil || tb == .nil then
    unless (← underlying (if ta == .nil then tb else ta)) == .error do
      fail s "the output cannot tell nil from an empty value of this type, so only an error compares with nil"
    return
  if (← underlying ta) == .error || (← underlying tb) == .error then
    unless (← isSentinelVar lhs) || (← isSentinelVar rhs) do
      fail s "Go compares two errors by identity, which the output keeps only for a package-level variable from errors.New; compare with such a variable or with nil"
  else if (← holdsError 64 ta) || (← holdsError 64 tb) then
    fail s "Go compares the errors inside these values by identity, which the output does not keep"

/-- Keys must compare by value. The fields of a struct key must all count
in that comparison, so a blank field rules it out. -/
def mapPart (t : Ty) : TM Bool := do
  let basic := fun x => [Ty.int, .bool, .string, .byte].contains x
  match ← underlying t with
  | .array _ e => return basic (← underlying e)
  | .named n =>
    if ← isIface (.named n) then return false
    for (field, ft) in ← structFields n do
      if field == "_" || !basic (← underlying ft) then return false
    return true
  | x => return basic x

def mapType (s : Span) (k v : Expr) : TM Ty := do
  let kt ← resolveType k
  let vt ← resolveType v
  unless (← mapPart kt) && (← mapPart vt) do fail s "local maps need value keys and values"
  return .localMap kt vt

/-- Fail unless the output defines `n` before this use. Its definitions come
in the order of their uses, so only recursion prevents that. -/
def mustFollow (s : Span) (n : String) : TM Unit := do
  unless (← get).written.contains n do
    fail s s!"the output must define '{n}' before this use, which recursion prevents; a recursive function is not supported"

/-- Fail when a call of `f` can append to an array that another name shares.
`append` writes past the length of its argument when the capacity allows it
(Go specification, "Appending to and copying slices"), so the argument must
be a new slice. -/
def guardAppending (f : FuncDef) (args : List Expr) : TM Unit := do
  for i in ((← get).appending.lookup f.name).getD [] do
    if let some a := args[i]? then
      unless Uses.isNewSlice a do
        fail a.span s!"'{f.name}' appends to this argument, and another name can share its array, so the argument must be a new slice"

def builtin (n : String) : TM Bool := do
  let pkg := (← get).pkg
  return (← lookupLocal n).isNone && !(← get).typeParams.contains n && !pkg.funcs.any (·.name == n) &&
    !pkg.values.any (·.name == n) && !pkg.types.any (·.name == n)

/-- The hint affects allocation alone. Ignore it only if evaluating it
cannot change the result or panic. -/
def madeMap (e : Expr) : TM Ty := do
  let .call s (.ident _ "make") (.mapType _ k v :: hints) false := e
    | fail e.span "a local map field needs make"
  unless ← builtin "make" do fail s "expected the built-in make"
  for h in hints do
    unless h matches .ident .. | .lit .. do fail h.span "unsupported map size hint"
  mapType s k v

structure MapPlace where
  owner : String
  field : Option String
  key : Ty
  value : Ty

def MapPlace.read (m : MapPlace) : String :=
  m.owner ++ (m.field.map ("." ++ ·)).getD ""

def MapPlace.write (m : MapPlace) (pair : String) : String :=
  let entries := s!"{pair} :: {m.read}"
  match m.field with
  | none => s!"{m.owner} := {entries}"
  | some f => s!"{m.owner} := \{ {m.owner} with {f} := {entries} }"

def mapPlace? (e : Expr) : TM (Option MapPlace) := do
  match e with
  | .ident _ n =>
    let some l ← lookupLocal n | return none
    let .localMap k v := l.ty | return none
    return some ⟨l.lean, none, k, v⟩
  | .selector _ (.ident _ n) f =>
    let some l ← lookupLocal n | return none
    let some (.localMap k v) := l.mapFields.lookup f | return none
    return some ⟨l.lean, some (leanName f), k, v⟩
  | _ => return none

def mapZero (v : Ty) : TM String := do
  if (← underlying v) == .bool then return ".false"
  zeroOf v

/-- Record a step that panics with `kind` when it fails. `before` holds the
kinds of the operands before the whole step, whose order Go leaves open (Go
specification, "Order of evaluation"), so they must be the same kind. A call
can panic in any way, so an expression with both is refused. -/
def panicStep (s : Span) (before : List Panic) (kind : Panic) : TM Unit := do
  let st ← get
  if st.current.isEmpty then fail s "a package-level value cannot index a slice"
  if st.sawCall then fail s "an index and a call that can panic need separate statements"
  if before.any (· != kind) then
    fail s Pure.orderRefusal
  modify fun st => { st with steps := st.steps + 1, panicKinds := kind :: st.panicKinds, indexes := st.current :: st.indexes }

/-- A named function, or a function parameter, where a function of type `t`
stands. The output type is a pure function, so a function that has effects,
can panic or changes an argument is refused. -/
def functionArg (a : Expr) (t : Ty) : TM String := do
  let .ident s n := a | fail a.span "only a named function can be passed here"
  if let some l ← lookupLocal n then
    unless l.ty == t do fail s s!"'{n}' has another function type"
    return l.lean
  let st ← get
  let some f := st.pkg.funcs.find? (·.name == n) | fail s "only a named function can be passed here"
  if st.effectful.contains n || st.panicking.contains n || (st.mutating.lookup n).isSome ||
      (st.appending.lookup n).isSome then
    fail s s!"'{n}' has effects, can panic or writes to an argument, so it cannot be passed as a value"
  unless f.typeParams.isEmpty do fail s "a generic function cannot be passed as a value"
  unless (← f.params.mapM fun (_, ty) => paramType f ty) == (match t with | .func ps _ => ps | _ => []) &&
      (← resultTypes f) == (match t with | .func _ rs => rs | _ => []) do
    fail s s!"'{n}' has another function type"
  mustFollow s n
  return leanName n

def newStatement : TM Unit :=
  modify fun st => { st with panicKinds := [], sawCall := false }

/-- The exact value of an operator on integer constants (Go specification,
"Constant expressions": "Constant expressions are always evaluated exactly").
`Go.wrap64` on such an operator would wrap a value that Go does not wrap, so
`9223372036854775807+1 > 0` would be `false`. `none` when an operand is no
integer constant: a local, a variable, or a constant of another kind. An
integer constant expression that `Eval.constExpr` does not evaluate is
refused. -/
def constFold? (e : Expr) : TM (Option (String × Ty)) := do
  let some leaves := constLeaves e | return none
  let st ← get
  for n in leaves do
    if (← lookupLocal n).isSome then return none
    unless (st.goConsts.lookup n) matches some (_, .int _) do return none
  let int ← outside "Int" "Int"
  match Eval.constExpr st.goNames st.goTypes st.goConsts none e with
  | some (.int n, t) =>
    let ty ← match t with
      | some t => resolveType (.ident e.span t)
      | none => pure .int
    return some (if n < 0 then s!"({n} : {int})" else toString n, ty)
  | some (.bool b, _) => return some (toString b, .bool)
  | _ => fail e.span "this constant expression is not supported"

/-- Go converts an untyped constant to the other operand's type ("Operators").
A named integer constant has type Int in the output. Use its numeral in a
byte operation so Lean gives it type UInt8 instead. -/
def byteOperand (e : Expr) (code : String) (ty : Ty) : TM String := do
  if ty == .int then
    if let some (v, _) ← constFold? e then return v
  return code

/-- Go specification, "Integer overflow" and "IncDec statements". UInt8
already wraps modulo 256. Only Int needs an explicit wrap. -/
def localArithmetic (s : Span) (ty : Ty) (a op b : String) : TM String := do
  let sym := (op.take 1).toString
  match ← underlying ty with
  | .byte => return s!"{a} {sym} {b}"
  | .string =>
    unless op == "+=" do fail s s!"the operator '{op}' is not supported on strings"
    return s!"{a} ++ {b}"
  | _ => return s!"{← model "Go.wrap64"} ({a} {sym} {b})"

/-- The expression inside its parentheses. -/
def unparen : Expr → Expr
  | .paren _ e => unparen e
  | e => e

/-- Facts needed when a call drops an argument. `plain` rules out code
run by formatting the value, including a user-defined method. A value may
be safe to evaluate even if the translator cannot print its type. -/
private structure Inert where
  ty : Ty := .nil
  plain : Bool := false
  unsigned : Bool := false

private def inertValue (t : Ty) : Inert :=
  { ty := t, plain := [Ty.int, .byte, .bool, .string].contains t, unsigned := t == .byte }

/-- An integer constant, not a local that shadows one. -/
private def constantInt (e : Expr) : TM (Option Int) := do
  for n in exprIdents e do
    if (← lookupLocal n).isSome then return none
  let st ← get
  let some (.int i, _) := Eval.constExpr st.goNames st.goTypes st.goConsts none e | return none
  return some i

/-- The model assumes room for the resulting string. A negative count
panics independently of its length. Keep even constant counts small. -/
private def safeRepeat (args : List Expr) : TM Bool := do
  let [_, n] := args | return false
  let some count ← constantInt n | return false
  return 0 ≤ count && count < 2 ^ 16

/-- A rule for dropping a call, not its operands. Only `format` can
invoke formatting methods. `floating` records a typed floating result. -/
private inductive DropRule where
  | total | floating | bessel | format | repeatString | pairs | mapper | predicate
  | base | precision | complexPrecision | append | appendBase | appendPrecision | encode
  | quotient | remainder | rangeTable | ranges | rangeList
  | errorJoin | errorIs | errorAs | unwrap | asType
deriving BEq

/-- Exported package functions, grouped by the check they need. The model
assumes room for results and string lengths that fit in int. FieldsFuncSeq
only builds an iterator (strings/iter.go); other callbacks need a check. -/
private def dropRules : List (String × DropRule × List String) := [
  ("fmt", .format, ["Sprint", "Sprintf", "Sprintln"]),
  ("math", .floating, ["Abs", "Acos", "Acosh", "Asin", "Asinh", "Atan", "Atan2", "Atanh", "Cbrt",
    "Ceil", "Copysign", "Cos", "Cosh", "Dim", "Erf", "Erfc", "Erfcinv", "Erfinv", "Exp", "Exp2",
    "Expm1", "FMA", "Float32frombits", "Float64frombits", "Floor", "Gamma", "Hypot", "Inf", "J0",
    "J1", "Ldexp", "Log", "Log10", "Log1p", "Log2", "Logb", "Max", "Min", "Mod", "NaN",
    "Nextafter", "Nextafter32", "Pow", "Pow10", "Remainder", "Round", "RoundToEven", "Sin", "Sinh",
    "Sqrt", "Tan", "Tanh", "Trunc", "Y0", "Y1"]),
  ("math", .bessel, ["Jn", "Yn"]),
  ("math", .total, ["Float32bits", "Float64bits", "Frexp", "Ilogb", "IsInf", "IsNaN", "Lgamma",
    "Modf", "Signbit", "Sincos"]),
  ("strings", .total, ["Clone", "Compare", "Contains", "ContainsAny", "ContainsRune", "Count",
    "Cut", "CutPrefix", "CutSuffix", "EqualFold", "Fields", "FieldsFuncSeq", "FieldsSeq",
    "HasPrefix", "HasSuffix", "Index", "IndexAny", "IndexByte", "IndexRune", "Join", "LastIndex",
    "LastIndexAny", "LastIndexByte", "Lines", "NewReader", "Replace", "ReplaceAll", "Split",
    "SplitAfter", "SplitAfterN", "SplitAfterSeq", "SplitN", "SplitSeq", "Title", "ToLower",
    "ToLowerSpecial", "ToTitle", "ToTitleSpecial", "ToUpper", "ToUpperSpecial", "ToValidUTF8",
    "Trim", "TrimLeft", "TrimPrefix", "TrimRight", "TrimSpace", "TrimSuffix"]),
  ("strings", .mapper, ["Map"]),
  ("strings", .predicate, ["ContainsFunc", "FieldsFunc", "IndexFunc", "LastIndexFunc", "TrimFunc",
    "TrimLeftFunc", "TrimRightFunc"]),
  ("strings", .repeatString, ["Repeat"]), ("strings", .pairs, ["NewReplacer"]),
  ("strconv", .total, ["Atoi", "CanBackquote", "FormatBool", "IsGraphic", "IsPrint", "Itoa",
    "ParseBool", "ParseComplex", "ParseFloat", "ParseInt", "ParseUint", "Quote", "QuoteRune",
    "QuoteRuneToASCII", "QuoteRuneToGraphic", "QuoteToASCII", "QuoteToGraphic", "QuotedPrefix",
    "Unquote", "UnquoteChar"]),
  ("strconv", .append, ["AppendBool", "AppendQuote", "AppendQuoteRune", "AppendQuoteRuneToASCII",
    "AppendQuoteRuneToGraphic", "AppendQuoteToASCII", "AppendQuoteToGraphic"]),
  ("strconv", .base, ["FormatInt", "FormatUint"]), ("strconv", .appendBase, ["AppendInt", "AppendUint"]),
  ("strconv", .precision, ["FormatFloat"]), ("strconv", .appendPrecision, ["AppendFloat"]),
  ("strconv", .complexPrecision, ["FormatComplex"]),
  ("unicode", .total, ["IsControl", "IsDigit", "IsGraphic", "IsLetter", "IsLower", "IsMark", "IsNumber",
    "IsPrint", "IsPunct", "IsSpace", "IsSymbol", "IsTitle", "IsUpper", "SimpleFold", "To", "ToLower",
    "ToTitle", "ToUpper"]),
  ("unicode", .rangeTable, ["Is"]), ("unicode", .ranges, ["In"]), ("unicode", .rangeList, ["IsOneOf"]),
  ("unicode/utf8", .total, ["DecodeLastRune", "DecodeLastRuneInString", "DecodeRune", "DecodeRuneInString",
    "FullRune", "FullRuneInString", "RuneCount", "RuneCountInString", "RuneLen", "RuneStart", "Valid",
    "ValidRune", "ValidString"]),
  ("unicode/utf8", .append, ["AppendRune"]), ("unicode/utf8", .encode, ["EncodeRune"]),
  ("math/bits", .total, ["Add", "Add32", "Add64", "LeadingZeros", "LeadingZeros16", "LeadingZeros32",
    "LeadingZeros64", "LeadingZeros8", "Len", "Len16", "Len32", "Len64", "Len8", "Mul", "Mul32", "Mul64",
    "OnesCount", "OnesCount16", "OnesCount32", "OnesCount64", "OnesCount8", "Reverse", "Reverse16",
    "Reverse32", "Reverse64", "Reverse8", "ReverseBytes", "ReverseBytes16", "ReverseBytes32", "ReverseBytes64",
    "RotateLeft", "RotateLeft16", "RotateLeft32", "RotateLeft64", "RotateLeft8", "Sub", "Sub32", "Sub64",
    "TrailingZeros", "TrailingZeros16", "TrailingZeros32", "TrailingZeros64", "TrailingZeros8"]),
  ("math/bits", .quotient, ["Div", "Div32", "Div64"]), ("math/bits", .remainder, ["Rem", "Rem32", "Rem64"]),
  ("errors", .total, ["New"]), ("errors", .errorJoin, ["Join"]), ("errors", .errorIs, ["Is"]),
  ("errors", .errorAs, ["As"]), ("errors", .unwrap, ["Unwrap"]), ("errors", .asType, ["AsType"])]

private def dropRule (q fn : String) : TM (Option DropRule) := do
  if (← lookupLocal q).isSome then return none
  let st ← get
  let some path := ((st.pkg.imports.lookup st.file).getD []).lookup q | return none
  return dropRules.findSome? fun (p, rule, names) =>
    if path == p && names.contains fn then some rule else none

private def nilArg (a : Expr) : TM Bool := do
  return (unparen a matches .ident _ "nil") && (← builtin "nil")

/-- Appending can write through another slice's backing array. Keep only
fresh destinations. EncodeRune also needs space for the longest rune. -/
private def freshBytes (e : Expr) (encode : Bool) : TM Bool := do
  match unparen e with
  | .composite _ (some (.sliceType ..)) fields => return !encode || fields.length ≥ 4
  | .call _ (.ident _ "make") (.sliceType .. :: n :: _) false =>
    unless ← builtin "make" do return false
    return !encode || (← constantInt n).any (· ≥ 4)
  | .call _ (.sliceType ..) [s] false =>
    if ← nilArg s then return !encode
    if let .ident _ n := unparen s then
      if let some l ← lookupLocal n then return !encode && (← underlying l.ty) == .string
    let .lit _ .string raw := unparen s | return false
    let some text := Eval.stringLit? raw | return false
    return !encode || text.utf8ByteSize ≥ 4
  | _ => return !encode && (← nilArg e)

/-- errors/wrap.go can call methods on each error it visits. Only follow
standard constructors, never an error parameter whose implementation is unknown. -/
private def standardError : Nat → Expr → TM Bool
  | 0, _ => return false
  | fuel + 1, e => do
    if (← nilArg e) || (← isSentinelVar e) then return true
    let .call _ (.selector _ (.ident _ q) fn) args false := unparen e | return false
    unless ← stdImport q "errors" do return false
    return fn == "New" || (["Join", "Unwrap"].contains fn && (← args.allM (standardError fuel)))

private def newTarget (e : Expr) : TM Bool := do
  let .call _ (.ident _ "new") [.ident _ n] false := unparen e | return false
  return ["any", "error"].contains n && (← builtin "new") && (← builtin n)

private def unicodeTable (e : Expr) : TM Bool := do
  let .selector _ (.ident _ q) _ := unparen e | return false
  return ← stdImport q "unicode"

/-- The extra conditions in the library contracts. Callers must separately
check or emit the operands, in order. -/
private def safeCall (rule : DropRule) (args : List Expr) : TM Bool := do
  let first := fun (f : Expr → TM Bool) => match args with
    | a :: _ => f a
    | [] => pure false
  match rule with
  | .total | .floating | .format | .errorJoin => return true
  | .mapper | .predicate =>
    let [x, y] := args | return false
    let .selector _ (.ident _ q) fn := unparen (if rule == .mapper then x else y) | return false
    return (← stdImport q "unicode") && (← dropRule q fn) == some .total
  | .pairs => return args.length % 2 == 0
  -- math/jn.go uses a recurrence with up to |n| steps. Unlike the counts
  -- in strings.Replace and SplitN, the order is not capped by input length.
  | .bessel => first fun order => do
    let some n ← constantInt order | return false
    return n.natAbs < 2 ^ 16
  | .repeatString => safeRepeat args
  | .append | .encode => first fun a => freshBytes a (rule == .encode)
  | .base | .appendBase =>
    let some base := args.getLast? | return false
    let some b ← constantInt base | return false
    return 2 ≤ b && b ≤ 36 && (rule == .base || (← first (freshBytes · false)))
  | .precision | .complexPrecision | .appendPrecision =>
    let b :: p :: _ := args.reverse | return false
    let some bits ← constantInt b | return false
    let some prec ← constantInt p | return false
    -- internal/strconv/{ftoa,ctoa}.go: precision sizes a buffer.
    let sizes := if rule == .complexPrecision then [64, 128] else [32, 64]
    return sizes.contains bits && -1 ≤ prec && prec ≤ 65536 &&
      (rule != .appendPrecision || (← first (freshBytes · false)))
  | .quotient | .remainder =>
    let [hi, _, divisor] := args | return false
    let some d ← constantInt divisor | return false
    if rule == .remainder then return d > 0
    let some h ← constantInt hi | return false
    return 0 ≤ h && h < d
  | .rangeTable => first unicodeTable
  | .ranges => args.tail.allM unicodeTable
  | .rangeList =>
    let some tables := args.head? | return false
    if ← nilArg tables then return true
    let .composite _ (some (.sliceType ..)) fields := unparen tables | return false
    return ← fields.allM unicodeTable
  | .unwrap | .asType => first (standardError 64)
  | .errorIs =>
    -- With either operand nil, Is only compares the interfaces with nil.
    return (← args.anyM nilArg) || (← args.allM (standardError 64))
  | .errorAs =>
    let [e, target] := args | return false
    -- As can panic on a bad target or write through a good one.
    return (← nilArg e) || ((← standardError 64 e) && (← newTarget target))

/-- A typed float operand forces floating division. A literal such as 1.0
alone does not: in 1.0/x with x of type int, Go performs integer division. -/
private def floatingOperand : Nat → Expr → TM Bool
  | 0, _ => return false
  | fuel + 1, e => do
    match unparen e with
    | .call _ (.ident _ n) args false =>
      unless ← builtin n do return false
      return ["float32", "float64"].contains n ||
        (["min", "max"].contains n && (← args.anyM (floatingOperand fuel)))
    | .call _ (.selector _ (.ident _ q) fn) _ false =>
      return [some .floating, some .bessel].contains (← dropRule q fn)
    | .unary _ op a => return ["+", "-"].contains op && (← floatingOperand fuel a)
    | .binary _ op a b => return ["+", "-", "*", "/"].contains op &&
        ((← floatingOperand fuel a) || (← floatingOperand fuel b))
    | _ => return false

/-- Hashing an interface, even inside a struct or array key, can panic. -/
private def safeKey : Nat → Expr → TM Bool
  | 0, _ => return false
  | fuel + 1, e => do
    match unparen e with
    | .ident _ n =>
      if let some td ← lookupType n then return ← safeKey fuel td.type
      return !["any", "error"].contains n && (← builtin n)
    | .arrayType _ _ a => safeKey fuel a
    | .structType _ fields => (structFieldNames fields).allM fun (_, t) => safeKey fuel t
    | .star .. => return true
    | _ => return false

/-- Go specification, "Length and capacity". An array operand without
receives or calls is not evaluated, even if indexing or slicing would panic.
Conversions are not calls. -/
private def noCallOrReceive : Nat → Expr → TM Bool
  | 0, _ => return false
  | fuel + 1, e => do
    let check := noCallOrReceive fuel
    match e with
    | .ident .. | .lit .. | .funcLit .. => return true
    | .paren _ a | .selector _ a _ | .star _ a => check a
    | .unary _ op a => return op != "<-" && (← check a)
    | .binary _ _ a b | .index _ a b | .keyValue _ a b => return (← check a) && (← check b)
    | .sliceExpr _ x lo hi => (x :: lo.toList ++ hi.toList).allM check
    | .composite _ _ fields => fields.allM check
    | .call _ f [a] false =>
      match unparen f with
      | .ident _ n =>
        let scalar := ["bool", "int", "int8", "int16", "int32", "int64", "uint", "uint8", "uint16",
          "uint32", "uint64", "uintptr", "rune", "byte", "string", "float32", "float64", "complex64",
          "complex128", "any", "error"].contains n && (← builtin n)
        return (scalar || ((← lookupLocal n).isNone && (← lookupType n).isSome)) && (← check a)
      | .sliceType .. | .arrayType .. => check a
      | _ => return false
    | _ => return false

/-- Recover the type of an array operand without translating its subexpressions.
For example, len(A(xs[i:])) must not run either length check. -/
private def staticOperand : Nat → Expr → TM (Option Ty)
  | 0, _ => return none
  | fuel + 1, e => do
    match unparen e with
    | .ident _ n =>
      if let some l ← lookupLocal n then return some l.ty
      let some v := (← get).pkg.values.find? (·.name == n) | return none
      let some ty := v.type | return none
      some <$> inFile v.file (resolveType ty)
    | .call _ f [_] false => some <$> resolveType f
    | .composite _ (some ty) _ => some <$> resolveType ty
    | .selector _ a field =>
      let some t ← staticOperand fuel a | return none
      let .named n ← underlying t | return none
      return (← fieldPath n field).map (·.2)
    | .index _ a _ =>
      let some t ← staticOperand fuel a | return none
      match ← underlying t with
      | .array _ elem | .slice elem | .localMap _ elem => return some elem
      | _ => return none
    | _ => return none

private def arrayLength? (e : Expr) : TM (Option Nat) := do
  unless ← noCallOrReceive 64 e do return none
  tryCatch (do
    let some t ← staticOperand 64 e | return none
    let .array n _ ← underlying t | return none
    return some n) fun _ => pure none

private def plainMapPart (e : Expr) : TM Bool := do
  let .ident _ n := unparen e | return false
  return !["any", "error"].contains n && (← builtin n)

/-- Go specification, "Selectors", "Composite literals", "Conversions",
"Arithmetic operators" and "Calls". A discarded expression need not have
Lean syntax. If a subexpression needs a check, leave it to `transExpr`.
The fuel bounds the inspection of a nested expression. -/
private def inertArg : Nat → Expr → TM (Option Inert)
  | 0, _ => return none
  | fuel + 1, e => do
    let st ← get
    match e with
    | .ident _ n =>
      if let some l ← lookupLocal n then return some (inertValue l.ty)
      if let some v := st.pkg.values.find? (·.name == n) then
        if let some t := v.type then return some (inertValue (← inFile v.file (resolveType t)))
        if (← sentinelText? v).isSome then return some (inertValue .error)
        if v.value.any (· matches .lit ..) then return some { plain := true }
      return some { plain := ["true", "false", "nil"].contains n }
    | .lit .. | .funcLit .. => return some { plain := true }
    | .paren _ a => inertArg fuel a
    | .selector _ obj field =>
      if let .ident _ q := obj then
        if (← lookupLocal q).isNone && ((st.pkg.imports.lookup st.file).getD []).any (·.1 == q) then
          return some {}
      let some v ← inertArg fuel obj | return none
      let .named n ← underlying v.ty | return none
      let some (_, t) ← fieldPath n field | return none
      return some (inertValue t)
    | .unary _ op a =>
      if !["&", "+", "-", "!", "^"].contains op then return none
      let some v ← inertArg fuel a | return none
      return some (if op == "&" then {} else v)
    | .binary _ op a b =>
      let some x ← inertArg fuel a | return none
      let some y ← inertArg fuel b | return none
      if ["==", "!="].contains op && !Uses.comparesSafely a && !Uses.comparesSafely b &&
          ![Ty.int, .byte, .string, .bool].contains x.ty && ![Ty.int, .byte, .string, .bool].contains y.ty then
        return none
      if ["/", "%"].contains op && !(← floatingOperand 64 e) then
        -- A simple nonzero decimal of this size stays nonzero even in float32.
        let decimal := match unparen b with
          | .lit _ .float raw => raw.length ≤ 32 && raw.toList.all (fun c => c.isDigit || c == '.') &&
            raw.toList.any (fun c => c.isDigit && c != '0')
          | _ => false
        unless decimal do
          let some n ← constantInt b | return none
          if n == 0 then return none
      if ["<<", ">>"].contains op && !y.unsigned then
        let some n ← constantInt b | return none
        if n < 0 then return none
      if compareOps.contains op then return some (inertValue .bool)
      return some { plain := x.plain && y.plain, unsigned := x.unsigned }
    | .composite _ (some (.mapType _ key value)) fields =>
      unless ← safeKey 64 key do return none
      let mut plain := (← plainMapPart key) && (← plainMapPart value)
      for field in fields do
        let .keyValue _ k v := field | return none
        let some x ← inertArg fuel k | return none
        let some y ← inertArg fuel v | return none
        plain := plain && x.plain && y.plain
      return some {plain}
    | .composite _ (some t) fields =>
      match t with
      | .ident _ n =>
        let some { type := .structType .., .. } ← lookupType n | return none
      | .structType .. | .sliceType .. | .arrayType .. => pure ()
      | _ => return none
      for field in fields do
        let a := match field with | .keyValue _ _ v => v | v => v
        if (← inertArg fuel a).isNone then return none
      if let .ident _ n := t then return some (inertValue (.named n))
      if let .sliceType _ (.ident _ n) := t then
        if ["int", "bool", "byte", "string", "uint8", "int64"].contains n && (← builtin n) then
          return some { plain := true }
      return some {}
    | .call _ (.ident _ n) [a] false =>
      if ← newTarget e then return some {}
      if ["len", "cap"].contains n && (← builtin n) && (← arrayLength? a).isSome then
        return some (inertValue .int)
      let some v ← inertArg fuel a | return none
      if ← builtin n then
        if ["any", "error"].contains n then return some { plain := v.plain }
        if ["int", "int8", "int16", "int32", "int64", "rune", "float32", "float64", "string",
            "bool", "len", "cap", "real", "imag"].contains n then return some { plain := true }
        if ["uint", "uint8", "uint16", "uint32", "uint64", "uintptr", "byte"].contains n then
          return some { plain := true, unsigned := true }
      if (← lookupLocal n).isNone then
        if let some td ← lookupType n then
          if td.type matches .ident .. then
            let t ← underlying (.named n)
            if [Ty.int, .bool, .string, .byte].contains t then return some (inertValue (.named n))
      return none
    | .call _ (.sliceType _ _) [.ident _ "nil"] false =>
      if ← builtin "nil" then return some {}
      return none
    | .call _ (.sliceType _ (.ident _ n)) [a] false =>
      if ["byte", "uint8", "rune", "int32"].contains n && (← builtin n) &&
          (← inertArg fuel a).isSome then return some { plain := true }
      return none
    | .call _ (.index _ (.selector _ (.ident _ q) fn) (.ident _ "error")) [a] false =>
      -- AsType[error] can return only the original standard error or nil.
      -- A different type argument could introduce methods on the zero value.
      if (← builtin "error") && (← dropRule q fn) == some .asType &&
          (← safeCall .asType [a]) && (← inertArg fuel a).isSome then return some { plain := true }
      return none
    | .call _ (.selector _ (.ident _ q) fn) args false =>
      let vs ← args.mapM (inertArg fuel)
      if let some rule ← dropRule q fn then
        if vs.all Option.isSome && (← safeCall rule args) then
          if rule == .format && !(vs.filterMap id).all (·.plain) then return none
          return some { plain := rule != .errorJoin || (← standardError 64 e) }
      if fn == "Error" && args.isEmpty && (← isSentinelVar (.ident e.span q)) then
        return some (inertValue .string)
      return none
    | .call _ (.ident _ n) args false =>
      if ["min", "max", "complex"].contains n && (← builtin n) then
        let vs ← args.mapM (inertArg fuel)
        if vs.all Option.isSome then return some { plain := (vs.filterMap id).all (·.plain) }
      return none
    | _ => return none

/-- The erased parameter has no Lean argument. A constructor that returns
one inert value also needs no evaluation. Inspect it in its own scope. -/
private def erasedArg (e : Expr) : TM Bool := do
  if (← inertArg 64 e).isSome then return true
  let rec fields : Expr → Expr × List String
    | .paren _ a => fields a
    | .selector _ a name => let (x, ns) := fields a; (x, ns ++ [name])
    | a => (a, [])
  let (.call _ (.ident _ n) args false, path) := fields e | return false
  if (← lookupLocal n).isSome then return false
  let st ← get
  let some f := st.pkg.funcs.find? (·.name == n) | return false
  let .block _ [.ret _ [r]] := f.body | return false
  unless args.length == f.params.length && f.typeParams.isEmpty do return false
  for a in args do
    if (← inertArg 64 a).isNone then return false
  let params ← f.params.mapM fun (x, ty) => do
    return ({ go := x, lean := x, ty := ← paramType f ty } : Local)
  let .ok (value, _) := (inertArg 64 r).run { st with file := f.file, scopes := [params] } | return false
  if value.isNone then return false
  if path.isEmpty then return true
  let [result] ← resultTypes f | return false
  let mut t := result
  for name in path do
    let .named owner ← underlying t | return false
    let some (_, ty) ← fieldPath owner name | return false
    t := ty
  return true

/-- Calls that cannot run checks in an erased argument require it to be
inert. Ordinary calls instead run the checks in `transArgs`. -/
def guardCall (s : Span) (f : FuncDef) (args : List Expr) : TM Unit := do
  mustFollow s f.name
  guardAppending f args
  unless (← get).cfg.eraseTypes.isEmpty do
    for ((_, ty), a) in f.params.zip args do
      if (← paramType f ty) == .erased && !(← erasedArg a) then
        fail a.span "an erased argument could panic or have effects"

/-- A call with effects: a method on an interface value, or a function with
effects. Returns the Lean action and its result types. -/
private def effectCallWith (transExpr : Expr → TM (String × Ty)) (e : Expr) : TM (Option (String × List Ty)) := do
  if let .call _ (.ident _ name) _ _ := e then
    if (← lookupLocal name).isSome then return none
  match e with
  | .call s (.selector _ (.ident _ obj) method) args _ =>
    match ← lookupLocal obj with
    | some l =>
      if ← isIface l.ty then
        let .named iface := l.ty | return none
        match ← ifaceMethod iface method with
        | some (_, results) =>
          modify fun st => if st.methods.contains (iface, method) then st
            else { st with methods := st.methods ++ [(iface, method)] }
          let argStrs ← args.mapM fun a => do return (← transExpr a).1
          return some (s!"{l.lean}.{leanName method} {" ".intercalate argStrs}", results)
        | none => fail s s!"'{iface}' has no method '{method}'"
      return none
    | none => return none
  | .call _ (.ident _ name) args _ =>
    if !(← get).effectful.contains name then return none
    unless (← get).inEffectful do
      fail e.span "an interface argument must be a pointer to a local struct"
    let some f := (← get).pkg.funcs.find? (·.name == name) | return none
    unless f.typeParams.isEmpty do fail e.span "a generic function with effects is not supported"
    guardCall e.span f args
    let mut argStrs := #[]
    for ((_, pty), a) in f.params.zip args do
      if (← paramType f pty) == .erased then continue
      argStrs := argStrs.push (← transExpr a).1
    let results ← resultTypes f
    return some (s!"{leanName name} {" ".intercalate argStrs.toList}", results)
  | _ => return none

/-- Formatting a struct or slice also visits its members. Rule out user
methods at every level, not just on the outer value (package fmt). -/
private def plainFormatType : Nat → Ty → TM Bool
  | 0, _ => return false
  | fuel + 1, t => do
    match t with
    | .int | .bool | .byte | .string => return true
    | .slice a | .array _ a => plainFormatType fuel a
    | .named n =>
      if (← get).pkg.funcs.any (fun f => f.recv.any (·.2 == n)) then return false
      let some td ← lookupType n | return false
      if td.type matches .structType .. then
        return ← (← structFields n).allM fun (_, a) => plainFormatType fuel a
      plainFormatType fuel (← inFile td.file (resolveType td.type))
    | _ => return false

/-- A discarded argument may need checks even when it is inside another
format call. Keep those steps in argument order. No step computes a string
that could stand for the result of Error or Sprint elsewhere. -/
private def formatSteps (transExpr : Expr → TM (String × Ty)) :
    Nat → Bool → Expr → TM (List String)
  | 0, _, e => fail e.span "too many nested format calls"
  | fuel + 1, nested, e => do
    let arg := unparen e
    if let some i ← inertArg 64 arg then
      unless !nested || i.plain || (← plainFormatType 64 i.ty) do
        fail arg.span "formatting this argument could call a user method"
      return []
    if let .call _ (.selector _ (.ident _ q) fn) args false := arg then
      if let some rule ← dropRule q fn then
        unless ← safeCall rule args do fail arg.span s!"cannot discard this call of {q}.{fn}"
        if nested && rule == .errorJoin && !(← standardError 64 arg) then
          fail arg.span "formatting this argument could call a user method"
        return (← args.mapM (formatSteps transExpr fuel (rule == .format))).flatten
    if let .composite _ (some (.mapType _ key value)) fields := arg then
      if nested && (!(← plainMapPart key) || !(← plainMapPart value)) then
        fail arg.span "formatting this map could call a user method"
      unless ← safeKey 64 key do fail arg.span "hashing an interface key could panic"
      let mut steps := []
      for field in fields do
        let .keyValue _ k v := field | fail field.span "expected a map entry"
        steps := steps ++ (← formatSteps transExpr fuel nested k) ++ (← formatSteps transExpr fuel nested v)
      return steps
    -- A total operation needs no Lean result here. Keep its operands in Go
    -- order. Do not flatten short-circuit operators, or comparisons of
    -- interfaces, which can themselves panic. Preserve the check for user
    -- methods when the result can keep an operand's type.
    if let .binary _ op a b := arg then
      if ["+", "-", "*", "|", "&", "&^", "^"].contains op || (op == "/" && (← floatingOperand 64 arg)) then
        return (← formatSteps transExpr fuel nested a) ++ (← formatSteps transExpr fuel nested b)
    if let .call _ (.sliceType _ (.ident _ n)) [a] false := arg then
      if ["byte", "uint8", "rune", "int32"].contains n && (← builtin n) then
        return ← formatSteps transExpr fuel false a
    if let .call _ (.ident _ n) args false := arg then
      if ["min", "max", "complex"].contains n && (← builtin n) then
        return (← args.mapM (formatSteps transExpr fuel nested)).flatten
    if let .call _ (.ident _ n) [a] false := arg then
      if (← builtin n) && ["int", "int8", "int16", "int32", "int64", "rune", "float32", "float64",
          "complex64", "complex128", "string", "bool", "real", "imag", "uint", "uint8", "uint16",
          "uint32", "uint64", "uintptr", "byte", "any", "error"].contains n then
        return ← formatSteps transExpr fuel (nested && ["any", "error"].contains n) a
      if ["len", "cap"].contains n && (← builtin n) && (unparen a matches .sliceExpr ..) then
        return ← formatSteps transExpr fuel false a
    let st ← get
    if let .sliceExpr pos obj lo none := arg then
      if let .ok ((str, ty), after) := (transExpr obj).run st then
        if (← underlying ty) == .string then
          set after
          let some a := lo | return if after.steps > st.steps then [str] else []
          let (i, it) ← transExpr a
          unless (← underlying it) == .int do fail pos "the low bound must be an integer"
          panicStep pos st.panicKinds .sliceOutOfRange
          -- The suffix can start inside a UTF-8 sequence. Check its byte length only.
          return [s!"(← {← model "Go.checkedSuffix"} ({← model "Go.bytes"} {str}) {i})"]
    if let .call pos (.selector _ obj "Error") [] false := arg then
      if let .call _ callee _ _ := unparen obj then
        if (← stdCallee callee) == some "errors.New" then
          return ← formatSteps transExpr fuel false obj
      if let .ok ((err, .error), after) := (transExpr obj).run st then
        if ← builtin "error" then
          set after
          panicStep pos st.panicKinds .nilDereference
          return [s!"(← {← model "Go.checkError"} {err})"]
    let (value, t) ← transExpr arg
    if nested && !(← plainFormatType 64 t) then
      fail arg.span "formatting this argument could call a user method"
    return if (← get).steps > st.steps then [value] else []

/-- Go specification, "Conversions from slice to array or array pointer".
Both named and literal array types need the same check. Other supported
named conversions leave the Lean value unchanged. -/
private def transConversion (transExpr : Expr → TM (String × Ty)) (s : Span)
    (target : Ty) (args : List Expr) : TM (String × Ty) := do
  let [arg] := args | fail s "a conversion needs one operand"
  let before := (← get).panicKinds
  let (x, source) ← transExpr arg
  if let .array n _ ← underlying target then
    match ← underlying source with
    | .slice _ =>
      panicStep s before .sliceToArray
      return (s!"(← {← model "Go.checkedArray"} {n} {x})", target)
    | .array .. => pure ()
    | _ => fail s "expected a slice or array"
  return (s!"({x} : {← leanType target})", target)

mutual

/-- An expression and its type. Statements bind calls with effects, except
inside a trailing format argument, which keeps the action but not its value. -/
partial def transExpr (e : Expr) : TM (String × Ty) := do
  match e with
  | .ident s n =>
    if let some l ← lookupLocal n then
      if l.ty == .erased then fail s s!"'{n}' is erased and cannot be used here"
      if l.ty matches .func .. then fail s "a function parameter can only be called or passed on"
      if l.ownedPointer then fail s "a local pointer cannot be copied or escape"
      if !l.mapFields.isEmpty || (l.ty matches .localMap ..) then fail s "a local map cannot be copied or escape"
      return (l.lean, l.ty)
    let pkg := (← get).pkg
    if let some v := pkg.values.find? (·.name == n) then
      mustFollow s n
      let ty ← match v.type with
        | some t => inFile v.file (resolveType t)
        | none => match v.value with
          | some (.call _ (.selector _ (.ident _ q) "New") _ _) =>
            if pkg.importsAs v.file q "errors" then pure .error
            else fail s s!"'{n}' calls {q}.New, which is not errors.New of the standard library"
          | some val => do
            -- The initializer belongs to the package scope of its own
            -- file, not to the caller: no local of the caller hides an
            -- import, and the file's imports are the ones that count.
            let saved ← get
            modify fun st => { st with file := v.file, scopes := [[]] }
            let (_, t) ← transExpr val
            modify fun st => { st with file := saved.file, scopes := saved.scopes }
            pure t
          | none => fail s s!"'{n}' has no type"
      return (leanName n, ty)
    match n with
    | "true" => return ("true", .bool)
    | "false" => return ("false", .bool)
    | "nil" => return ("none", .nil)
    | _ => fail s s!"unknown name '{n}'"
  | .lit s .int raw => return (← intLiteral s raw, .int)
  | .lit s .string raw => return ((← stringValue s raw).quote, .string)
  | .lit s _ _ => fail s "this literal is not supported"
  | .paren _ inner =>
    let (x, t) ← transExpr inner
    return (s!"({x})", t)
  | .selector s obj name => do
    let (x, t) ← match obj with
      | .ident _ n => do
        if let some l ← lookupLocal n then
          if l.ownedPointer then pure (l.lean, l.ty) else transExpr obj
        else transExpr obj
      | _ => transExpr obj
    match ← underlying t with
    | .named tn =>
      match ← fieldPath tn name with
      | some (path, ft) => return (".".intercalate (x :: path.map leanName), ft)
      | none => fail s s!"'{tn}' has no field '{name}'"
    | _ => fail s s!"cannot read the field '{name}' here"
  | .sliceExpr s obj lo hi => do
    unless (← get).formatArg do fail s "this expression is not supported"
    if let some h := hi then
      let .call _ (.ident _ "len") [.ident _ y] false := h | fail s "a high bound can depend on capacity"
      let .ident _ x := obj | fail s "expected a slice variable"
      unless x == y && (← builtin "len") do fail s "a high bound can depend on capacity"
    let before := (← get).panicKinds
    let (xs, t) ← transExpr obj
    unless (← underlying t) matches .slice .. do fail s "expected a slice"
    let some a := lo | return (xs, t)
    let (i, it) ← transExpr a
    unless (← underlying it) == .int do fail s "the low bound must be an integer"
    panicStep s before .sliceOutOfRange
    return (s!"(← {← model "Go.checkedSuffix"} {xs} {i})", t)
  | .index s obj key => do
    let before := (← get).panicKinds
    let some m ← mapPlace? obj | do
      let (xs, t) ← transExpr obj
      let kind ← underlying t
      let (i, it) ← transExpr key
      unless (← underlying it) == .int do fail key.span "an index must be an int"
      if (← get).formatArg && kind == .string then
        panicStep s before .indexOutOfRange
        return (s!"(← {← model "Go.checkedByte"} {xs} {i}).toNat.toUInt8", .byte)
      let (xs, elem) ← match kind with
        | .slice elem => pure (xs, elem)
        | .array _ elem => pure (s!"(_root_.Vector.toList {xs})", elem)
        | _ => fail s "this expression is not supported"
      panicStep s before .indexOutOfRange
      return (s!"(← _root_.tolean.Go.index {xs} {i})", elem)
    let k ← transExprAs key m.key
    return (s!"((_root_.List.lookup {k} {m.read}).getD {← mapZero m.value})", m.value)
  | .unary s op arg =>
    if let some folded ← constFold? e then return folded
    let (x, t) ← transExpr arg
    match op with
    | "!" => return (s!"(!{x})", .bool)
    | "-" =>
      if (← underlying t) == .byte then return (s!"(-{x})", t)
      return (s!"({← model "Go.wrap64"} (-{x}))", t)
    | _ => fail s s!"the operator '{op}' is not supported"
  | .binary s op lhs rhs => do
    if let some folded ← constFold? e then return folded
    let before := (← get).panicKinds
    let (a, ta) ← transExpr lhs
    let left := (← get).panicKinds
    -- The right operand of `&&` or `||` follows the left one.
    if op == "&&" || op == "||" then modify fun st => { st with panicKinds := before }
    let steps := (← get).steps
    let (b, tb) ← transExpr rhs
    if op == "&&" || op == "||" then
      let inRhs := (← get).steps > steps
      modify fun st => { st with panicKinds := left ++ st.panicKinds }
      -- An inner `do` keeps the right operand from running early.
      if inRhs && op == "&&" then
        return (s!"(← (if {a} then (do return {b}) else {← pureName} false))", .bool)
      if inRhs then return (s!"(← (if {a} then {← pureName} true else (do return {b})))", .bool)
      return (s!"({a} {op} {b})", .bool)
    if (← get).formatArg && ["<<", ">>", "/", "%"].contains op then
      let shift := op == "<<" || op == ">>"
      let result := if !shift && ta == .int then tb else ta
      let intArg := fun (code : String) (t : Ty) => do
        match ← underlying t with
        | .int => pure code
        | .byte => pure s!"(_root_.Int.ofNat ({code}).toNat)"
        | _ => fail s "a checked arithmetic operation needs integer operands"
      let a ← intArg a ta
      let b ← intArg b tb
      let narrow := fun (code : String) => do
        if (← underlying result) == .byte then return s!"({code}).toNat.toUInt8"
        return code
      if shift then
        panicStep s before .negativeShift
        return (← narrow s!"(← {← model "Go.checkedShift"} {op == "<<"} {a} {b})", ta)
      let fn := if op == "/" then "_root_.Int.tdiv" else "_root_.Int.tmod"
      if let some (n, _) ← constFold? rhs then
        if n != "0" then return (← narrow s!"({← model "Go.wrap64"} ({fn} {a} {b}))", result)
      panicStep s before .divideByZero
      return (← narrow s!"(← {← model "Go.checkedDivision"} {fn} {a} {b})", result)
    if op == "==" || op == "!=" then equalityGuard s lhs rhs ta tb
    if op == "!=" && tb == .nil then return (s!"({a}).isSome", .bool)
    if op == "==" && tb == .nil then return (s!"({a}).isNone", .bool)
    if compareOps.contains op then
      let a ← if (← underlying tb) == .byte then byteOperand lhs a ta else pure a
      let b ← if (← underlying ta) == .byte then byteOperand rhs b tb else pure b
      if op == "==" || op == "!=" then return (s!"({a} {op} {b})", .bool)
      return (s!"(decide ({a} {op} {b}))", .bool)
    let t := if ta == .int then ta else tb
    if arithOps.contains op then
      match ← underlying t with
      | .int =>
        -- This also covers ++ and op= on fields and slice elements. The
        -- other operand can be a byte even when the literal looks like Int.
        if (← underlying ta) == .string then fail s "string concatenation needs two strings"
        if (← underlying ta) == .byte then return (s!"({a} {op} {← byteOperand rhs b tb})", ta)
        if (← underlying tb) == .byte then return (s!"({← byteOperand lhs a ta} {op} {b})", tb)
        let result := if (← get).formatArg then (if ta == .int then tb else ta) else t
        return (s!"({← model "Go.wrap64"} ({a} {op} {b}))", result)
      | .string => if op == "+" then return (s!"({a} ++ {b})", t) else fail s "not supported"
      | _ => fail s s!"the operator '{op}' is not supported on this type"
    fail s s!"the operator '{op}' is not supported"
  | .composite s (some ty) elts => transComposite s ty elts
  | .call s callee args spread =>
    if spread then fail s "passing a slice with '...' is not supported"
    let before := !(← get).panicKinds.isEmpty && !(← get).sawCall
    if (← get).formatArg then
      if let some (act, results) ← effectCallWith transExpr e then
        if before then fail s Pure.orderRefusal
        modify fun st => { st with sawCall := true, steps := st.steps + 1 }
        return (s!"(← {act})", resultTy results)
    let (x, t) ← transPureCall s callee args
    if before && (← get).sawCall then fail s "an index and a call that can panic need separate statements"
    if t matches .pointer .. then fail s "a new pointer needs its own local"
    return (x, t)
  | other => fail other.span "this expression is not supported"

/-- An expression where a value of type `expected` stands, so that `nil` gets
the right zero value: `none` for an error, `[]` for a slice. -/
partial def transExprAs (e : Expr) (expected : Ty) : TM String := do
  match e with
  | .ident _ "nil" =>
    if (← lookupLocal "nil").isSome || (← get).pkg.values.any (·.name == "nil") then return (← transExpr e).1
    zeroOf expected
  | _ => return (← transExpr e).1

partial def transComposite (s : Span) (tyExpr : Expr) (elts : List Expr) : TM (String × Ty) := do
  let ty ← resolveType tyExpr
  match ← underlying ty with
  | .array .. =>
    if !elts.isEmpty then fail s "array literals with elements are not supported"
    return (s!"({← zeroOf ty} : {← leanType ty})", ty)
  | .slice elem =>
    let items ← elts.mapM fun e => return (← transExpr e).1
    return (s!"([{", ".intercalate items}] : {← outside "List" "List"} {← leanType elem})", ty)
  | .named tn =>
    let fields ← structFields tn
    let mut parts := #[]
    for elt in elts do
      match elt with
      | .keyValue _ (.ident _ fname) v =>
        match fields.find? (·.1 == fname) with
        | some (_, fty) => parts := parts.push s!"{leanName fname} := {← transExprAs v fty}"
        | none => fail s s!"'{tn}' has no field '{fname}'"
      | other => fail other.span "struct literals must name their fields"
    return (s!"(\{ {", ".intercalate parts.toList} } : {← typeText tn})", ty)
  | _ => fail s "this composite literal is not supported"

partial def transPureCall (s : Span) (callee : Expr) (args : List Expr) : TM (String × Ty) := do
  match ← stdCallee callee, callee with
  | some "fmt.Errorf", _ =>
    match args with
    | .lit fs .string raw :: inner :: rest =>
      if (← stringValue fs raw).startsWith "%w" then
        -- Go evaluates every argument before the call ("Calls", "Order of
        -- evaluation"). The model keeps only the wrapped error. Take the
        -- first field of a tuple so Lean binds the other actions after it.
        let (first, _) ← transExpr inner
        let saved := (← get).formatArg
        modify fun st => { st with formatArg := true }
        let needed ← rest.mapM (formatSteps transExpr 64 false)
        let needed := needed.flatten
        modify fun st => { st with formatArg := saved }
        let x := if needed.isEmpty then first else s!"({first}, {", ".intercalate needed}).1"
        return (s!"({← model "Go.errorf" (head := "Go")} {x})", .error)
      fail s "only fmt.Errorf with a leading %w is supported"
    | _ => fail s "only fmt.Errorf with a leading %w is supported"
  | some "errors.New", _ =>
    match args with
    | [.lit ls .string raw] =>
      let new ← model "Go.errorsNew" (head := "Go")
      return (s!"({new} {(← stringValue ls raw).quote})", .error)
    | _ => fail s "errors.New takes a string literal"
  | _, .arrayType .. => transConversion transExpr s (← resolveType callee) args
  | _, .paren .. =>
    match unparen callee with
    | .ident _ n =>
      unless (← lookupLocal n).isNone && (← lookupType n).isSome do fail s "this call is not supported"
    | .arrayType .. => pure ()
    | _ => fail s "this call is not supported"
    transConversion transExpr s (← resolveType callee) args
  | _, .ident _ name =>
    if let some l ← lookupLocal name then
      let .func ps rs := l.ty | fail s s!"'{name}' is not a function here"
      let xs ← (args.zip ps).mapM fun (a, t) => transExprAs a t
      if xs.length != ps.length || args.length != ps.length then fail s "the number of arguments does not match"
      return (s!"({" ".intercalate (l.lean :: xs)})", resultTy rs)
    if (← get).formatArg && ["int", "int64", "byte", "uint8"].contains name && (← builtin name) then
      let [a] := args | fail s "expected one operand"
      let (x, t) ← transExpr a
      let byte := name == "byte" || name == "uint8"
      match ← underlying t with
      | .int =>
        if byte then return (s!"((({x} : _root_.Int) % 256).toNat.toUInt8)", .byte)
        return (x, .int)
      | .byte =>
        if byte then return (x, .byte)
        return (s!"(_root_.Int.ofNat ({x}).toNat)", .int)
      | _ => fail s "expected an integer operand"
    let pkg := (← get).pkg
    if let some td := pkg.types.find? (·.name == name) then
      return ← transConversion transExpr s (.named td.name) args
    if (← get).effectful.contains name then fail s s!"'{name}' has effects; call it in its own statement"
    if ((← get).mutating.lookup name).isSome then
      fail s s!"'{name}' writes to a slice argument; call it in its own statement"
    match pkg.funcs.find? (·.name == name) with
    | some f =>
      let (call, types) ← transArgs s f args (leanName name)
      let results := (← resultTypes f).map (·.instantiate types)
      -- A function that can panic returns an `Except`: `←` binds its value,
      -- and its panic ends the caller.
      if (← get).panicking.contains name then
        return (s!"(← {call})", resultTy results)
      return (s!"({call})", resultTy results)
    | none =>
      if name == "append" then
        unless Uses.isNewSlice args.head! do
          let allowed ← match args.head! with
            | .ident _ n => do
              let st ← get
              modify fun st => { st with appendTo := st.appendTo.erase n }
              pure (st.appendTo.contains n)
            | _ => pure false
          unless allowed do
            fail s "append can write to an array that another slice shares, so only a new slice, 'xs = append(xs, …)' and 'return append(xs, …)' on a local slice are supported"
        let (xs, t) ← transExpr args.head!
        let items ← args.tail.mapM fun a => return (← transExpr a).1
        return (s!"({xs} ++ [{", ".intercalate items}])", t)
      if name == "make" then
        let ty ← resolveType args.head!
        let .slice elem ← underlying ty | fail s "this use of make is not supported"
        if (← get).formatArg then
          for size in args.tail do
            if let some n ← constantInt size then
              if n ≥ 2 ^ 32 then fail size.span "the constant slice size is too large"
        let isLen : Expr → Bool := fun e => e matches .call _ (.ident _ "len") [.ident ..] _
        match args.tail with
        | .lit _ .int "0" :: hints =>
          let empty := s!"([] : {← leanType ty})"
          let [h] := hints | return (empty, ty)
          if (h matches .lit _ .int _) || (isLen h && (← builtin "len")) then return (empty, ty)
          -- Go panics when the capacity is negative.
          let before := (← get).panicKinds
          let (cap, ct) ← transExpr h
          unless (← underlying ct) == .int do fail h.span "a capacity must be an int"
          panicStep s before .makeSliceSize
          return (s!"(← _root_.tolean.Go.makeEmpty {cap} {empty})", ty)
        | [n] =>
          let before := (← get).panicKinds
          let (len, lt) ← transExpr n
          unless (← underlying lt) == .int do fail n.span "a length must be an int"
          unless elem.params.isEmpty do fail s "the zero value of a type parameter is not supported"
          let zero := s!"({← zeroOf elem} : {← leanType elem})"
          if (n matches .lit ..) || (isLen n && (← builtin "len")) then
            return (s!"(_root_.List.replicate ({len} : {← outside "Int" "Int"}).toNat {zero})", ty)
          panicStep s before .makeSliceSize
          return (s!"(← _root_.tolean.Go.makeSlice {len} {zero})", ty)
        | _ => fail s "only make([]T, n) and make([]T, 0, …) are supported"
      if ["len", "cap"].contains name && (← builtin name) then
        if let some n ← arrayLength? args.head! then return (s!"({n} : _root_.Int)", .int)
      if name == "len" then
        if let some m ← mapPlace? args.head! then
          unless ← builtin name do fail s "expected the built-in len"
          return (s!"(_root_.Int.ofNat (_root_.List.eraseDups (_root_.List.map _root_.Prod.fst {m.read})).length)", .int)
        let (x, ty) ← transExpr args.head!
        if (← underlying ty) matches .array .. then
          fail s "the array length operand could contain a function call"
        if (← underlying ty) == .string then return (s!"(_root_.tolean.Go.byteLen {x})", .int)
        return (s!"({← outside "Int" "Int.ofNat"} ({x}).length)", .int)
      fail s s!"unknown function '{name}'"
  | _, .selector _ obj method =>
    -- A receiver, like an argument, is evaluated before the method runs.
    let beforeReceiver := !(← get).panicKinds.isEmpty
    let owned : Option Local ← match obj with
      | .ident _ n => (·.filter (·.ownedPointer)) <$> lookupLocal n
      | _ => pure none
    let (x, t) ← match owned with
      | some l => pure (l.lean, l.ty)
      | none => transExpr obj
    if (← get).formatArg then
      if let .named n := t then
        if (← underlying t) == .int then
          let some f := (← get).pkg.funcs.find? (·.name == s!"{n}.{method}")
            | fail s "unknown integer method"
          if f.pointerReceiver then fail s "expected a value receiver"
          let callee := s!"_root_.{(← get).ns}.{leanName n}.{leanName method} {x}"
          let (call, _) ← transArgs s f args callee (some beforeReceiver)
          let bind := if (← get).panicking.contains f.name then "← " else ""
          return (s!"({bind}{call})", resultTy (← resultTypes f))
    match ← underlying t with
    | .named tn =>
      unless (← methodStruct? t) == some tn do
        fail s "a method of a type defined as another struct type is not supported"
      match (← get).pkg.funcs.find? (·.name == s!"{tn}.{method}") with
      | some f =>
        if (← get).updating.contains f.name then
          fail s "a call that updates its receiver needs its own statement"
        let (call, _) ← transArgs s f args s!"{x}.{leanName method}" (some beforeReceiver)
        let results ← resultTypes f
        if (← get).panicking.contains f.name then
          return (s!"(← {call})", resultTy results)
        return (s!"({call})", resultTy results)
      | none => fail s s!"unknown method '{method}'"
    | _ => fail s "this call is not supported"
  | _, _ => fail s "this call is not supported"

/-- The call of `f`, without the arguments of erased types, and the
type for each type parameter. When `f` can panic, its arguments run first, and
no index may stand before the call in the statement. -/
partial def transArgs (s : Span) (f : FuncDef) (args : List Expr) (callee : String) (beforeReceiver : Option Bool := none) :
    TM (String × List (String × Ty)) := do
  mustFollow s f.name
  guardAppending f args
  let before := beforeReceiver.getD (!(← get).panicKinds.isEmpty)
  let mut out : Array (String ⊕ (Expr × Ty)) := #[]
  let mut checks := #[]
  let mut typed : List (Expr × Ty × Ty) := []
  for ((_, pty), a) in f.params.zip args do
    let t ← paramType f pty
    if t == .erased then
      if ← erasedArg a then continue
      -- An erased struct literal has no Lean value. Run checks in its
      -- fields at this argument position, not before the other arguments.
      let lit := match unparen a with | .unary _ "&" x => unparen x | x => x
      let .composite _ (some (.ident _ n)) fields := lit
        | fail a.span "an erased argument could panic or have effects"
      let some {type := .structType .., ..} ← lookupType n
        | fail a.span "an erased argument could panic or have effects"
      let saved := (← get).formatArg
      modify fun st => { st with formatArg := true }
      for field in fields do
        let value := match field with | .keyValue _ _ v => v | v => v
        let steps ← formatSteps transExpr 64 false value
        unless steps.isEmpty do checks := checks.push (out.size, steps)
      modify fun st => { st with formatArg := saved }
      continue
    if t matches .func .. then
      out := out.push (.inr (a, t))
      continue
    let (x, xt) ← transExpr a
    out := out.push (.inl x)
    unless t.params.isEmpty do typed := typed ++ [(a, t, xt)]
  -- An untyped literal takes its type from the other arguments.
  let isLit := fun (a : Expr) => a matches .lit .. | .unary _ _ (.lit ..)
  let mut types : List (String × Ty) := []
  for (a, t, xt) in typed.filter (!isLit ·.1) ++ typed.filter (isLit ·.1) do
    if xt == .nil then fail a.span "cannot infer a type parameter from nil"
    match t.infer types xt with
    | some found => types := found
    | none => unless isLit a do fail a.span "the arguments give a type parameter two types"
  for p in f.typeParams do
    if (types.lookup p).isNone then fail s s!"cannot infer the type parameter '{p}' from the arguments"
  let mut texts := callee
  for i in [:out.size + 1] do
    for (position, steps) in checks do
      if i == position then texts := s!"({texts}, {", ".intercalate steps}).1"
    let some x := out[i]? | continue
    texts := texts ++ " " ++ (← match x with
      | .inl x => pure x
      | .inr (a, t) => functionArg a (t.instantiate types))
  if (← get).panicking.contains f.name then
    if before then fail s "an index and a call that can panic need separate statements"
    modify fun st => { st with sawCall := true, steps := st.steps + 1 }
  return (texts, types)

end

/-! ## Effects and erasure -/

def transEffectCall? (e : Expr) : TM (Option (String × List Ty)) := effectCallWith transExpr e

/-- The names in an expression, except bare names passed as call arguments:
an argument of an erased type is dropped from the call, not erased with it. -/
partial def usedIdents : Expr → List String
  | .call _ f args _ =>
    usedIdents f ++ args.flatMap fun
      | .ident .. => []
      | a => usedIdents a
  | .binary _ _ a b => usedIdents a ++ usedIdents b
  | .unary _ _ a | .paren _ a => usedIdents a
  | e => exprIdents e

/-- The names in a statement's own expressions. For a compound statement,
these are its header, not the statements inside it, which are erased or kept
one by one. -/
partial def ownIdents (st : Stmt) : List String :=
  match st with
  | .block .. => []
  | .ifStmt _ init cond _ _ => ((init.map ownIdents).getD []) ++ usedIdents cond
  | .range _ _ k v x _ => ((k.map exprIdents).getD []) ++ ((v.map exprIdents).getD []) ++ exprIdents x
  | .forStmt _ init cond post _ =>
    ((init.map stmtIdents).getD []) ++ ((cond.map exprIdents).getD []) ++ ((post.map stmtIdents).getD [])
  | .switchStmt _ init tag _ _ => ((init.map stmtIdents).getD []) ++ ((tag.map exprIdents).getD [])
  | .assign _ _ lhs rhs => lhs.flatMap exprIdents ++ rhs.flatMap usedIdents
  | .expr _ e => usedIdents e
  | .ret _ es => es.flatMap usedIdents
  | _ => stmtIdents st

/-- The statement reads an erased value or calls an erased package. -/
def mentionsErased (st : Stmt) : TM Bool := do
  let names := ownIdents st
  let pkgs := (← get).cfg.erasePackages
  if names.any pkgs.contains then return true
  for n in names do
    if let some l ← lookupLocal n then
      if l.ty == .erased then return true
  return false

/-- The root variable of an assignment target. -/
def targetRoot : Expr → Option String
  | .ident _ n => some n
  | .selector _ e _ | .index _ e _ | .paren _ e | .star _ e => targetRoot e
  | _ => none

/-- Only the named package can supply an erased call. A local with the same
name, or a call in an argument, must not disappear with it. -/
def erasedCall (e : Expr) : TM Bool := do
  let .call _ (.selector _ (.ident _ q) _) args _ := e | return false
  let st ← get
  return st.cfg.erasePackages.contains q && (← lookupLocal q).isNone &&
    ((st.pkg.imports.lookup st.file).getD []).any (fun p => p.1 == q) && args.all Uses.isTotal

/-- A write through an erased pointer is safe only inside its nil check.
Keep the Lean name so a new binding cannot inherit the check. -/
partial def checkErasable (st : Stmt) (guarded : List String := []) : TM Unit := do
  let writable : Expr → TM Bool := fun e => do
    let .selector _ (.ident _ n) _ := e | return false
    let some l ← lookupLocal n | return false
    return l.ty == .erased && guarded.contains l.lean
  if (← lookupLocal "nil").isSome || (← get).pkg.values.any (·.name == "nil") then
    fail st.span "this statement cannot be erased"
  match st with
  | .assign s ":=" [.ident _ n] [rhs] =>
    unless ← erasedCall rhs do fail s "this statement cannot be erased"
    discard (declare n .erased)
  | .assign s op [t] [r] =>
    unless ["=", "+=", "-=", "*="].contains op && (← writable t) &&
        (Uses.isTotal r || (← erasedCall r)) do fail s "this statement cannot be erased"
  | .incDec s _ t =>
    unless ← writable t do fail s "this statement cannot be erased"
  | .ifStmt s none (.binary _ "!=" (.ident _ n) (.ident _ "nil")) body none =>
    let some l ← lookupLocal n | fail s "this statement cannot be erased"
    checkErasable body (if l.ty == .erased then l.lean :: guarded else guarded)
  | .ifStmt s none cond body els =>
    unless Uses.isTotal cond do fail s "this statement cannot be erased"
    checkErasable body guarded
    if let some e := els then checkErasable e guarded
  | .range s op key value iterable body =>
    unless (op.isNone || op == some ":=") && Uses.isTotal iterable do
      fail s "this statement cannot be erased"
    let saved := (← get).scopes
    modify fun st => { st with scopes := [] :: saved }
    for v in key.toList ++ value.toList do
      if let .ident _ n := v then discard (declare n .erased)
    checkErasable body guarded
    modify fun st => { st with scopes := saved }
  | .block _ ss =>
    let saved := (← get).scopes
    modify fun st => { st with scopes := [] :: saved }
    for x in ss do checkErasable x guarded
    modify fun st => { st with scopes := saved }
  | other => fail other.span "this statement cannot be erased"

/-! ## Statements -/

def indent (n : Nat) (line : String) : String := "".pushn ' ' (2 * n) ++ line

/-- A target inside an element, such as `xs[i]` or `xs[i].N`. -/
def inElement : Expr → Bool
  | .index .. => true
  | .selector _ e _ | .paren _ e => inElement e
  | _ => false

def fieldRoot (e : Expr) : Option String := if e matches .selector .. then targetRoot e else none
def elementRoot (e : Expr) : Option String := if inElement e then targetRoot e else none
def nameRoot (e : Expr) : Option String := if e matches .ident .. then targetRoot e else none

/-- Locals declared outside `body` that it assigns with `=`, `op=` or `++`,
as `target` reads them, and those that `called` finds in a call that is a statement, the only value of
an assignment, or a result. -/
partial def assignedNames (target : Expr → Option String) (called : Expr → List String) :
    Stmt → List String
  | .assign _ ":=" [a, b] [.index ..] => [a, b].filterMap target
  | .assign _ op lhs rhs =>
    (if op == ":=" then [] else lhs.filterMap target) ++ rhs.flatMap called
  | .incDec _ _ t => (target t).toList
  | .expr _ e => called e
  | .ret _ es => es.flatMap called
  | .block _ ss => ss.flatMap (assignedNames target called)
  | .ifStmt _ i _ b e =>
    (i.toList ++ [b] ++ e.toList).flatMap (assignedNames target called)
  | .forStmt _ i _ p b =>
    (i.toList ++ p.toList ++ [b]).flatMap (assignedNames target called)
  | .range _ _ _ _ _ b => assignedNames target called b
  | .switchStmt _ i _ _ cs =>
    (i.toList ++ cs.flatMap fun (.mk _ _ body) => body).flatMap (assignedNames target called)
  | _ => []

mutual

/-- The locals that a `:=` in the statement assigns instead of declares,
because the same block already declares them (Go specification, "Short
variable declarations"). -/
def redeclared : Stmt → List String
  | .block _ ss => redeclaredIn [] ss
  | .ifStmt _ _ _ b e => redeclared b ++ optRedeclared e
  | .forStmt _ _ _ _ b => redeclared b
  | .range _ _ _ _ _ b => redeclared b
  | .switchStmt _ _ _ _ cs => clausesRedeclared cs
  | .typeSwitch _ _ _ _ cs => clausesRedeclared cs
  | _ => []

def optRedeclared : Option Stmt → List String
  | none => []
  | some s => redeclared s

/-- `redeclared` of the statements of one block, which already declares
`seen`. -/
def redeclaredIn (seen : List String) : List Stmt → List String
  | [] => []
  | s :: ss =>
    let declares := match s with
      | .assign .. | .decl .. => (Eval.Stmt.declares s).filter (· != "_")
      | _ => []
    declares.filter seen.contains ++ redeclared s ++ redeclaredIn (declares ++ seen) ss

def clausesRedeclared : List CaseClause → List String
  | [] => []
  | .mk _ _ body :: cs => redeclaredIn [] body ++ clausesRedeclared cs

end

/-- The parameters of `f` whose type is an interface of the package. -/
def ifaceParams (pkg : Pkg) (f : FuncDef) : List Bool :=
  f.params.map fun (_, ty) => match ty with
    | .ident _ n => pkg.types.any fun t => t.name == n && (t.type matches .interfaceType ..)
    | _ => false

/-- The locals that a call can change through a pointer: the receiver of a
method in `updating`, and a local struct that stands for an interface. -/
def updatedByCall (pkg : Pkg) (updating : List String) : Expr → List String
  | .call _ (.selector _ (.ident _ n) m) _ _ =>
    if updating.any (·.endsWith ("." ++ m)) then [n] else []
  | .call _ (.ident _ name) args _ =>
    match pkg.funcs.find? (·.name == name) with
    | some f => (args.zip (ifaceParams pkg f)).filterMap fun
      | (.ident _ n, true) | (.unary _ "&" (.ident _ n), true) => some n
      | _ => none
    | none => []
  | _ => []

/-- The pointer methods that change their receiver, directly or through a
method that they call on it. -/
def findUpdating (pkg : Pkg) : List String := Id.run do
  let mut updating := []
  for _ in pkg.funcs do
    updating := pkg.funcs.filterMap fun f =>
      if f.pointerReceiver && f.recv.any fun (r, _) =>
          (assignedNames fieldRoot (updatedByCall pkg updating) f.body).contains r
      then some f.name else none
  return updating

/-- The names whose slice a call writes to: `sort.SliceStable(xs, …)`, and an
argument that a function in `mutating` changes. -/
def slicesInCall (mutating : List (String × List Nat)) (e : Expr) : List String :=
  match e with
  | .call _ (.ident _ f) args _ =>
    ((mutating.lookup f).getD []).filterMap fun (i : Nat) => match (args[i]? : Option Expr) with
      | some (.ident _ n) => some n
      | _ => none
  | _ => (Uses.stableSort? e).toList

def isSliceSyntax (pkg : Pkg) : Expr → Bool
  | .sliceType .. => true
  | .ident _ n => pkg.types.any fun t => t.name == n && (t.type matches .sliceType ..)
  | _ => false

/-- The functions that write to an element of a slice parameter, directly or
through another such function, with the positions of those parameters. -/
def findMutating (pkg : Pkg) : List (String × List Nat) := Id.run do
  let mut mutating := []
  for _ in pkg.funcs do
    mutating := pkg.funcs.filterMap fun f =>
      if f.recv.isSome || !f.typeParams.isEmpty then none else
        let written := assignedNames elementRoot (slicesInCall mutating) f.body
        let at_ := f.params.zipIdx.filterMap fun ((n, ty), i) =>
          if isSliceSyntax pkg ty && written.contains n then some i else none
        if at_.isEmpty then none else some (f.name, at_)
  return mutating

/-- Whether `callee` keeps no slice that it is given. -/
def keepsNoneIn (names : List String) : Expr → Bool
  | .ident _ f => names.contains f
  | _ => false

/-- The functions that return `append(p, …)` for a slice parameter `p`, with
the positions of those parameters. Such a call can write to the array of its
argument, past the argument's length. -/
def findAppending (pkg : Pkg) : List (String × List Nat) :=
  pkg.funcs.filterMap fun f =>
    let grown := assignedNames (fun _ => none) (fun
      | .call _ (.ident _ "append") (.ident _ n :: _) _ => [n]
      | _ => []) f.body
    let at_ := f.params.zipIdx.filterMap fun ((n, _), i) => if grown.contains n then some i else none
    if at_.isEmpty then none else some (f.name, at_)

/-- The functions that neither store nor return a parameter, and `len`. -/
def findKeepsNone (pkg : Pkg) : List String := Id.run do
  let appending := (findAppending pkg).map (·.1)
  let mut names := if pkg.funcs.any (·.name == "len") then [] else ["len"]
  for _ in pkg.funcs do
    names := names ++ pkg.funcs.filterMap fun f =>
      if f.recv.isSome || names.contains f.name || appending.contains f.name then none else
        let kept := Uses.shared (keepsNoneIn (names.filter fun n => !f.params.any (·.1 == n))) f.body ++
          assignedNames (fun _ => none) (fun e => match e with
            | .ident _ n => [n]
            | _ => []) f.body
        if f.params.any fun (n, ty) => kept.contains n &&
            !(ty matches .ident _ "int" | .ident _ "int64" | .ident _ "bool" | .ident _ "string" | .ident _ "byte" | .ident _ "error")
        then none else some f.name
  return names

/-- Whether a copy of a value of type `t` shares nothing with it. -/
def isValue (t : Ty) : TM Bool := do
  let mut pending := [t]
  for _ in [0:(← get).pkg.types.length + 2] do
    let mut next := []
    for t in pending do
      match ← underlying t with
      | .int | .bool | .string | .byte | .error => pure ()
      | .array _ e => next := e :: next
      | .named n =>
        unless (← lookupType n).any (·.type matches .structType ..) do return false
        next := (← structFields n).map (·.2) ++ next
      | _ => return false
    pending := next
  return pending.isEmpty

/-- The local slice `n`, when a write to it changes no other name. -/
def writableSlice (s : Span) (n : String) : TM (Local × Ty) := do
  let some l ← lookupLocal n | fail s s!"'{n}' is not a local slice"
  let .slice elem ← underlying l.ty | fail s s!"'{n}' is not a local slice"
  unless l.freshSlice && !(← get).shared.contains n do
    fail s s!"another name can share the slice '{n}', so this write is not supported"
  -- `Uses.shared` takes these names as the built-in functions.
  for name in ["append", "make"] do
    if (← get).pkg.funcs.any fun f => f.name == name || f.params.any (·.1 == name) then
      fail s s!"a write to a slice needs the built-in '{name}'"
  return (l, elem)

/-- Allows `return append(xs, …)` when no other name of the function can share
`xs`. A parameter counts, because `guardAppending` checks its callers. -/
def allowReturnedAppends (results : List Expr) : TM Unit := do
  let mut names := []
  if ← builtin "append" then
    for r in results do
      if let .call _ (.ident _ "append") (.ident _ n :: _) _ := r then
        if let some l ← lookupLocal n then
          if (l.freshSlice || l.isParam) && !(← get).shared.contains n then names := n :: names
  modify fun st => { st with appendTo := names }

/-- The slice, the index and the fields of a target such as `xs[i].V.N`. -/
def elementTarget : Expr → Option (String × Expr × List String)
  | .index _ (.ident _ n) i => some (n, i, [])
  | .selector _ e f => (elementTarget e).map fun (n, i, fs) => (n, i, fs ++ [f])
  | .paren _ e => elementTarget e
  | _ => none

/-- The names that a loop bound reads, and those whose length it reads. -/
def boundReads : Expr → Option (List String × List String)
  | .lit _ .int _ => some ([], [])
  | .ident _ n => some ([n], [])
  | .paren _ e => boundReads e
  | .call _ (.ident _ "len") [.ident _ n] _ => some ([], [n])
  | .binary _ op a b => do
    unless arithOps.contains op do none
    let (x, y) ← boundReads a
    let (z, w) ← boundReads b
    return (x ++ z, y ++ w)
  | _ => none

/-- Whether `l` holds a struct of its own that a statement can change. -/
def isOwnStruct (l : Local) : TM Bool := do
  if l.rangeBinder || !l.mapFields.isEmpty then return false
  let .named n ← underlying l.ty | return false
  return (← lookupType n).any (·.type matches .structType ..)

/-- The local and the fields of a target such as `b.V.N`. -/
def fieldTarget : Expr → Option (String × List String)
  | .selector _ (.ident _ n) field => some (n, [field])
  | .selector _ e field => (fieldTarget e).map fun (n, fields) => (n, fields ++ [field])
  | .paren _ e => fieldTarget e
  | _ => none

/-- The struct `base` with `value` at the end of a path of fields. -/
def withField (base : String) (path : List String) (value : String) : String :=
  match path with
  | [] => value
  | f :: rest => s!"\{ {base} with {leanName f} := {withField s!"{base}.{leanName f}" rest value} }"

/-- The results of the function being written: those of the Go function, and
the receiver or slices that it changed. -/
def leanResults : TM (List Ty) := do
  let st ← get
  return st.results ++ st.changed.map (·.ty)

mutual

/-- The statement can run a `break` that ends the statement around it. A `break`
in a nested loop or `switch` ends that one instead, and one after a statement
that `exits` never runs. -/
def breaks : Stmt → Bool
  | .brk _ => true
  | .block _ ss => anyBreaks ss
  | .ifStmt _ _ _ t e => breaks t || optBreaks e
  | _ => false

def anyBreaks : List Stmt → Bool
  | [] => false
  | s :: ss => breaks s || (!exits s && anyBreaks ss)

def optBreaks : Option Stmt → Bool
  | none => false
  | some s => breaks s

/-- The statement after this one never runs (Go specification, "Terminating
statements"). A `break` or a `continue` counts too. -/
def exits : Stmt → Bool
  | .ret .. | .brk _ | .cont _ => true
  | .block _ body => anyExits body
  | .ifStmt _ _ _ yes no => exits yes && optExits no
  | .switchStmt _ _ _ _ clauses =>
    clauses.any (fun (.mk _ es _) => es.isNone) && clausesExit clauses
  | _ => false

def anyExits : List Stmt → Bool
  | [] => false
  | s :: ss => exits s || anyExits ss

def optExits : Option Stmt → Bool
  | none => false
  | some s => exits s

/-- Each clause leaves the statements around the `switch`. A `break` only leaves
the `switch`. -/
def clausesExit : List CaseClause → Bool
  | [] => true
  | .mk _ _ body :: rest => anyExits body && !anyBreaks body && clausesExit rest

end

mutual

/-- The statements of a clause without the `break` statements that end its
`switch`. What follows an `if` that breaks moves into the other branch. Gives the
place of an `if` or a block that this cannot rewrite. The block of the moved
statements has the span of the `if`, so that `transBlock` knows it. -/
def leaveSwitch : List Stmt → Except Span (List Stmt)
  | [] => pure []
  | .brk _ :: _ => pure []
  | s :: rest => do
    if !breaks s then
      if exits s then return [s]
      return s :: (← leaveSwitch rest)
    -- Each `break` in the last statement only ends its own branch.
    if rest.isEmpty || exits s then return [← leaveStmt s]
    let rest ← leaveSwitch rest
    match s with
    | .ifStmt sp none c t none =>
      unless exits t do throw sp
      return [.ifStmt sp none c (← leaveStmt t) (some (.block sp rest))]
    | .ifStmt sp none c t (some e) =>
      if exits t && !breaks e then
        return [.ifStmt sp none c (← leaveStmt t) (some (.block sp (e :: rest)))]
      unless exits e && !breaks t do throw sp
      return [.ifStmt sp none c (.block sp (t :: rest)) (some (← leaveStmt e))]
    | other => throw other.span

def leaveStmt : Stmt → Except Span Stmt
  | .block sp ss => return .block sp (← leaveSwitch ss)
  | .ifStmt sp i c t e => return .ifStmt sp i c (← leaveStmt t) (← leaveOption e)
  | .brk sp => return .block sp []
  | s => pure s

def leaveOption : Option Stmt → Except Span (Option Stmt)
  | none => pure none
  | some s => return some (← leaveStmt s)

end

def tupleOf : List String → String
  | [] => "()"
  | [x] => x
  | xs => "(" ++ ", ".intercalate xs ++ ")"

/-- An expression for a struct that nothing else can reach: a new one, a call
that returns one, or a local that the function gives up when it returns. -/
def transPointer (e : Expr) : TM (String × Ty) := do
  match e with
  | .unary _ "&" (.composite s (some ty) elts) =>
    let (v, t) ← transComposite s ty elts
    let .named _ := t | fail s "expected a struct"
    return (v, t)
  | .call s callee args _ =>
    let (v, .pointer n) ← transPureCall s callee args | fail s "expected a new pointer"
    return (v, .named n)
  | .ident s n =>
    let some l ← lookupLocal n | fail s "expected a new pointer"
    unless l.ownedPointer && !l.borrowed do fail s "expected a new pointer"
    return (l.lean, l.ty)
  | other => fail other.span "expected a new pointer"

/-- Whether `e` allocates a struct: `&T{…}`, or a call that returns one. -/
def isNewPointer (e : Expr) : TM Bool := do
  match e with
  | .unary _ "&" (.composite ..) => return true
  | .call _ (.ident _ n) _ _ =>
    if (← lookupLocal n).isSome || (← get).effectful.contains n then return false
    let some f := (← get).pkg.funcs.find? (·.name == n) | return false
    return ((← resultTypes f) matches [.pointer _])
  | _ => return false

/-- The interface value `iface` whose state is a struct `tn`. Each method that
the code calls runs the method of `tn` on the state. -/
def adapter (s : Span) (iface tn : String) : TM String := do
  let mut fields := #[]
  for (_, m) in (← get).methods.filter (·.1 == iface) do
    let some f := (← get).pkg.funcs.find? (·.name == s!"{tn}.{m}")
      | fail s s!"'{tn}' has no method '{m}'"
    let st ← get
    if st.effectful.contains f.name || st.panicking.contains f.name then
      fail s s!"'{f.name}' cannot stand for an interface method"
    let some (params, results) ← ifaceMethod iface m | fail s s!"'{iface}' has no method '{m}'"
    if params.contains .erased || (← f.params.anyM fun (_, ty) => do
        return (← paramType f ty) == .erased) then
      fail s s!"'{f.name}' has an erased parameter"
    let xs := (List.range params.length).map (s!"x{· + 1}")
    let rs := (List.range results.length).map (s!"r{· + 1}")
    let call := " ".intercalate (s!"_root_.{st.ns}.{leanName tn}.{leanName m}" :: "s" :: xs)
    let body := if !st.updating.contains f.name then
        if rs.isEmpty then "((), s)" else s!"({call}, s)"
      else if rs.isEmpty then s!"((), {call})"
      else s!"let {tupleOf (rs ++ ["t"])} := {call}; ({tupleOf rs}, t)"
    fields := fields.push s!"{leanName m} := fun {" ".intercalate (xs ++ ["s"])} => {body}"
  modify fun st => { st with adapts := true }
  return s!"(\{ {", ".intercalate fields.toList} } : {← typeText iface} {← typeText tn})"

/-- A call that changes a local struct: a method that updates its receiver, or
a function that takes the struct as an interface. Returns the lines that run
it, and its results. -/
def transUpdateCall? (depth : Nat) (e : Expr) : TM (Option (List String × List (String × Ty))) := do
  let bind := fun (l : Local) (action : String) (results : List Ty) (nested : Bool) => do
    let temps ← results.mapM fun _ => freshName "result"
    let next ← freshName l.go
    let pattern := if nested then s!"({tupleOf temps}, {next})" else tupleOf (temps ++ [next])
    return some ([indent depth s!"let {pattern} := {action}", indent depth s!"{l.lean} := {next}"],
      temps.zip results)
  match e with
  | .call s (.selector _ (.ident _ n) method) args _ =>
    let some l ← lookupLocal n | return none
    let some tn ← methodStruct? l.ty | return none
    let some f := (← get).pkg.funcs.find? (·.name == s!"{tn}.{method}") | return none
    unless (← get).updating.contains f.name do return none
    unless (← isOwnStruct l) && args.length == f.params.length do
      fail s "a pointer update needs a local struct"
    if (← get).effectful.contains f.name then fail s "unsupported pointer receiver update"
    let (call, _) ← transArgs s f args s!"{l.lean}.{leanName method}"
    let call := if (← get).panicking.contains f.name then s!"(← {call})" else call
    let results ← resultTypes f
    if results.any (fun t => t matches .pointer _) then fail s "a pointer update cannot return a pointer"
    if results.isEmpty then return some ([indent depth s!"{l.lean} := {call}"], [])
    bind l call results false
  | .call s (.ident _ name) args _ =>
    if (← lookupLocal name).isSome then return none
    let pkg := (← get).pkg
    let some f := pkg.funcs.find? (·.name == name) | return none
    if let some positions := (← get).mutating.lookup name then
      guardCall s f args
      let before := !(← get).panicKinds.isEmpty
      let mut argStrs := #[]
      let mut targets := []
      for (((_, pty), a), i) in (f.params.zip args).zipIdx do
        if positions.contains i then
          let .ident _ n := a | fail a.span s!"'{name}' writes to this argument, so it must be a local slice"
          let (l, _) ← writableSlice a.span n
          if (args.filter fun | .ident _ m => m == n | _ => false).length != 1 then
            fail a.span s!"'{name}' writes to '{n}', so another argument cannot be '{n}'"
          targets := targets ++ [l]
          argStrs := argStrs.push l.lean
        else if (← paramType f pty) != .erased then argStrs := argStrs.push (← transExpr a).1
      let results ← resultTypes f
      if results.any (fun t => t matches .pointer _) then fail s s!"'{name}' cannot also return a pointer"
      let call := s!"{leanName name} {" ".intercalate argStrs.toList}"
      let panics := (← get).panicking.contains name
      if panics then
        if before then fail s "an index and a call that can panic need separate statements"
        modify fun st => { st with sawCall := true }
      let temps ← results.mapM fun _ => freshName "result"
      let nexts ← targets.mapM fun l => freshName l.go
      let line := indent depth s!"let {tupleOf (temps ++ nexts)} {if panics then "←" else ":="} {call}"
      return some (line :: (targets.zip nexts).map fun (l, n) => indent depth s!"{l.lean} := {n}", temps.zip results)
    unless (ifaceParams pkg f).any id do return none
    let mut target : Option (Local × String) := none
    let mut argStrs := #[]
    for (((_, pty), isIface), a) in (f.params.zip (ifaceParams pkg f)).zip args do
      let some n := (match a with
          | .ident _ n | .unary _ "&" (.ident _ n) => if isIface then some n else none
          | _ => none) | do
        if isIface then return none
        if (← paramType f pty) != .erased then argStrs := argStrs.push (← transExpr a).1
        continue
      let some l ← lookupLocal n | return none
      unless ← isOwnStruct l do return none
      -- A struct value in an interface is a copy, so only a pointer counts.
      unless l.ownedPointer != (a matches .unary ..) do
        fail a.span "an interface argument must be a pointer to a local struct"
      if target.isSome then fail s "only one interface argument can be a local struct"
      let .named iface := (← paramType f pty) | return none
      let some tn ← methodStruct? l.ty | return none
      target := some (l, tn)
      argStrs := argStrs.push (← adapter a.span iface tn)
    let some (l, _) := target | return none
    guardCall s f args
    if ((ifaceParams pkg f).filter id).length != 1 then
      fail s "only one interface argument can be a local struct"
    if (← get).panicking.contains name then fail s s!"'{name}' can panic, so it cannot take a local struct"
    let results ← resultTypes f
    if ← results.anyM isIface then fail s s!"'{name}' returns an interface value"
    let action := s!"{← outside "Id" "Id.run"} ((_root_.{(← get).ns}.{leanName name} {" ".intercalate argStrs.toList}).run {l.lean})"
    bind l action results true
  | _ => return none

/-- `sort.SliceStable(xs, less)`, where `less` compares one field of two
elements, or the elements themselves, with one `<` or `>`. -/
def transSort? (depth : Nat) (e : Expr) : TM (Option (List String)) := do
  let some n := Uses.stableSort? e | return none
  let .call s _ [_, .funcLit fs (.funcType _ ps _) body] _ := e | return none
  unless ← stdImport "sort" "sort" do return none
  let (l, elem) ← writableSlice s n
  let refuse : TM (Option (List String)) := fail fs "the function must return one '<' or '>' between the two elements"
  let [(i, _), (j, _)] := fieldNames ps | refuse
  let .block _ [.ret _ [.binary _ op a b]] := body | refuse
  let some (na, .ident _ ia, pa) := elementTarget a | refuse
  let some (nb, .ident _ ib, pb) := elementTarget b | refuse
  unless na == n && nb == n && pa == pb && i != j && i != n && j != n &&
    ((ia == i && ib == j) || (ia == j && ib == i)) && (op == "<" || op == ">") do return ← refuse
  let mut path := []
  let mut ty := elem
  for field in pa do
    let .named tn ← underlying ty | return ← refuse
    let some (steps, t) ← fieldPath tn field | return ← refuse
    path := path ++ steps
    ty := t
  let side := fun x => ".".intercalate ((if x == i then "a" else "b") :: path.map leanName)
  let less ← match ← underlying ty with
    | .int | .byte => pure s!"decide ({side ia} {op} {side ib})"
    | .string =>
      let (x, y) := if op == "<" then (ia, ib) else (ib, ia)
      pure s!"_root_.tolean.Go.strLt {side x} {side y}"
    | _ => return ← refuse
  return some [indent depth s!"{l.lean} := _root_.tolean.Go.sortStable (fun a b => {less}) {l.lean}"]

def bindMut (name : String) : TM String := do
  return if (← get).mutNames.contains name then "let mut " else "let "

/-- Return `vals`, and after them what the function changes for its caller. -/
def returnValues (mode : Mode) (depth : Nat) (vals : List String) : TM (List String) := do
  let v := tupleOf (vals ++ (← get).changed.map (·.lean))
  match mode with
  | .top => return [indent depth s!"return {v}"]
  | .loop .. => return [indent depth s!"return .inr {v}"]

/-- Start the second operand of an assignment, such as `v` in `xs[i] = v`.
The action that this gives refuses it when the two operands can panic in
different ways, because Go leaves their order open. -/
def secondOperand (s : Span) : TM (TM Unit) := do
  let first ← get
  newStatement
  return do
    let second ← get
    let panics := fun (st : TState) => !st.panicKinds.isEmpty || st.sawCall
    if panics first && panics second && (first.sawCall || second.sawCall ||
        first.panicKinds.any fun k => second.panicKinds.any (· != k)) then
      fail s "the two sides can panic in different ways, so they need separate statements"

/-- `xs[i] = v` or `xs[i].N = v` on a local slice. Go evaluates `i` and `v`
before it tests the index. In `compound`, `v` already reads the same element. -/
def writeElement (depth : Nat) (s : Span) (target value : Expr) (compound : Bool) :
    TM (List String) := do
  let some (n, i, fields) := elementTarget target | fail s "only local map and slice writes are supported here"
  let (l, elem) ← writableSlice s n
  unless ← isValue elem do fail s "only a slice of plain values can be written"
  let (k, kt) ← transExpr i
  unless (← underlying kt) == .int do fail i.span "an index must be an int"
  let mut path := []
  let mut ty := elem
  for field in fields do
    let .named tn ← underlying ty | fail s s!"cannot assign the field '{field}' here"
    let some (steps, t) ← fieldPath tn field | fail s s!"'{tn}' has no field '{field}'"
    path := path ++ steps
    ty := t
  let check ← secondOperand s
  let v ← transExprAs value ty
  unless compound do check
  modify fun st => { st with indexes := st.current :: st.indexes }
  if path.isEmpty then
    return [indent depth s!"{l.lean} := (← _root_.tolean.Go.indexSet {l.lean} {k} {v})"]
  let val ← freshName "value"
  let index ← freshName "index"
  let element ← freshName "element"
  return [indent depth s!"let {val} : {← leanType ty} := {v}",
    indent depth s!"let {index} : {← outside "Int" "Int"} := {k}",
    indent depth s!"let {element} ← _root_.tolean.Go.index {l.lean} {index}",
    indent depth s!"{l.lean} := (← _root_.tolean.Go.indexSet {l.lean} {index} {withField element path val})"]

/-- Assign or declare the targets `lhs` with values that are already
evaluated. -/
def assignValues (depth : Nat) (s : Span) (op : String) (lhs : List Expr)
    (vals : List (String × Ty)) : TM (List String) := do
  unless op == ":=" || op == "=" do fail s "expected an assignment"
  if lhs.length != vals.length then fail s "the number of values does not match"
  let mut lines := []
  for (l, (v, t)) in lhs.zip vals do
    match l with
    -- The value can still panic.
    | .ident _ "_" => lines := lines ++ [indent depth s!"let _ := {v}"]
    | .ident _ n =>
      let existing ← if op == ":=" then inCurrentScope n else lookupLocal n
      match existing with
      | some loc => lines := lines ++ [indent depth s!"{loc.lean} := {v}"]
      | none =>
        if op == "=" then fail s s!"unknown name '{n}'"
        let ty := if t == .nil then .error else t
        let loc ← declare n ty
        lines := lines ++ [indent depth s!"{← bindMut n}{loc.lean} := {v}"]
    | other => fail other.span "only locals can be assigned"
  return lines

/-- The statements of a clause of a `switch`. `break` in the output would leave
the loop around the `switch`, so the statements must not hold one. -/
def clauseBody (ss : List Stmt) : TM (List Stmt) :=
  match leaveSwitch ss with
  | .ok ss => pure ss
  | .error sp => fail sp "this 'break' in a switch is not supported, because code after it still has to run"

/-- Lean 4.30's legacy do elaborator can infer the wrong result type for
an early return in a loop match after a local declaration in a branch
(#619). Use the new elaborator only for the enclosing definition. Look
at the emitted indentation: a Go block need not start a Lean block.
Keep bindings in the current branch and all enclosing branches. -/
private def loopElaborator (depth : Nat) (lines : List String) : String := Id.run do
  let mut bound := []
  for line in lines do
    let stmt := line.trimAsciiStart
    let col := line.utf8ByteSize - stmt.utf8ByteSize
    bound := bound.filter (· ≤ col)
    if col > 2 * depth && stmt.startsWith "let " then bound := col :: bound
    if stmt.startsWith "match (← " && !bound.isEmpty then
      return "set_option backward.do.legacy false in\n"
  return ""

mutual

partial def transStmts (mode : Mode) (depth : Nat) (ss : List Stmt) : TM (List String) := do
  let mut out := []
  for st in ss do
    let lines ← transStmt mode depth st
    out := out ++ lines
    -- Lean refuses code that cannot run, so leave it out. A statement that the
    -- output erases has no lines.
    if exits st && !lines.isEmpty then break
  return out

/-- The branch of an `if` with the span `ifSpan`, or another block. `leaveSwitch`
moves the code after an `if` into a block with the span of the whole `if`. That
code stays in the scope around the `if`, so a `:=` in it still assigns to the
names of that scope. -/
partial def transBlock (mode : Mode) (depth : Nat) (body : Stmt) (ifSpan : Option Span := none) :
    TM (List String) := do
  let moved := (body matches .block ..) && ifSpan == some body.span
  let before := ((← get).scopes.headD []).length
  unless moved do pushScope
  let lines ← match body with
    | .block _ ss => transStmts mode depth ss
    | other => transStmt mode depth other
  if moved then modify fun s => { s with scopes := s.scopes.modifyHead fun ls => ls.drop (ls.length - before) }
  else popScope
  let unit := s!"{← pureName} ()"
  return if lines.isEmpty then [indent depth unit] else lines

partial def transReturn (mode : Mode) (depth : Nat) (s : Span) (results : List Expr) :
    TM (List String) := do
  let expected := (← get).results
  if results.length != expected.length then fail s "the number of results does not match"
  let vals ← (results.zip expected).mapM fun (r, t) => do
    match t with
    | .pointer _ => return (← transPointer r).1
    | .erased =>
      unless ← erasedArg r do fail r.span "an erased result could panic or have effects"
      return "default"
    | _ => transExprAs r t
  returnValues mode depth vals

partial def transStmt (mode : Mode) (depth : Nat) (st : Stmt) : TM (List String) := do
  newStatement
  if ← mentionsErased st then
    checkErasable st
    return []
  match st with
  | .block _ _ => transBlock mode depth st
  | .expr s e =>
    if let some lines ← transSort? depth e then return lines
    if let some (lines, _) ← transUpdateCall? depth e then return lines
    match ← transEffectCall? e with
    | some (action, _) => return [indent depth s!"let _ ← {action}"]
    | none => fail s "only calls with effects can stand alone"
  | .ret s results =>
    allowReturnedAppends results
    if let [r] := results then
      if let some (lines, vals) ← transUpdateCall? depth r then
        if vals.length != (← get).results.length then fail s "the number of results does not match"
        return lines ++ (← returnValues mode depth (vals.map (·.1)))
    -- `return f(…)` where `f` has effects.
    if let [r] := results then
      if let some (action, _) ← transEffectCall? r then
        let t ← freshName "result"
        let ret := match mode with
          | .top => s!"return {t}"
          | .loop .. => s!"return .inr {t}"
        return [indent depth s!"let {t} ← {action}", indent depth ret]
    transReturn mode depth s results
  | .brk s =>
    match mode with
    | .loop _ _ _ written => return [indent depth s!"return .inl {tupleOf (written.map (·.lean))}"]
    | .top => fail s "'break' outside a loop"
  | .cont s =>
    match mode with
    | .loop name fixed next written =>
      let args := " ".intercalate (fixed ++ [next] ++ written.map (·.lean))
      return [indent depth s!"return (← {name} {args})"]
    | .top => fail s "'continue' outside a loop"
  | .assign s op lhs rhs => transAssign depth s op lhs rhs
  | .incDec s op target =>
    if target matches .index .. then
      return ← transAssign depth s (if op == "++" then "+=" else "-=") [target] [.lit s .int "1"]
    if target matches .selector .. then
      let sym := if op == "++" then "+" else "-"
      return ← transAssign depth s "=" [target] [.binary s sym target (.lit s .int "1")] true
    match target with
    | .ident _ n =>
      let some l ← lookupLocal n | fail s s!"unknown name '{n}'"
      return [indent depth s!"{l.lean} := {← localArithmetic s l.ty l.lean op "1"}"]
    | _ => fail s "only a local can be incremented"
  | .decl s (.mk _ "var" specs) =>
    let mut out := []
    for spec in specs do
      match spec with
      | .value _ names (some ty) [] =>
        let t ← resolveType ty
        unless t.params.isEmpty do fail s "the zero value of a type parameter is not supported"
        for n in names do
          let l ← declare n t (freshSlice := (← underlying t) matches .slice _)
          out := out ++ [indent depth s!"{← bindMut n}{l.lean} : {← leanType t} := {← zeroOf t}"]
      | .value _ [n] ty [init] =>
        let (x, t) ← transExpr init
        let target ← match ty with | some te => resolveType te | none => pure t
        unless (← underlying target) matches .array .. do fail s "only 'var x T' is supported here"
        let l ← declare n target
        out := out ++ [indent depth s!"{← bindMut n}{l.lean} : {← leanType target} := {x}"]
      | _ => fail s "only 'var x T' is supported here"
    return out
  | .ifStmt s init cond body els =>
    if init.isSome then pushScope
    let initLines ← match init with
      | some i => transStmt mode depth i
      | none => pure []
    newStatement
    let (c, _) ← transExpr cond
    let thenLines ← transBlock mode (depth + 1) body s
    let elseLines ← match els with
      | some e => do
        let ls ← transBlock mode (depth + 1) e s
        pure ([indent depth "else"] ++ ls)
      | none => pure []
    if init.isSome then popScope
    return initLines ++ [indent depth s!"if {c} then"] ++ thenLines ++ elseLines
  | .switchStmt s init (some tag) _ clauses =>
    pushScope
    let initLines ← match init with
      | some i => transStmt mode depth i
      | none => pure []
    newStatement
    let (t, tagTy) ← transExpr tag
    let tagName ← freshName "tag"
    let mut lines := initLines ++ [indent depth s!"let {tagName} := {t}"]
    let cases := clauses.filter fun (.mk _ es _) => es.isSome
    let dflt := clauses.find? fun (.mk _ es _) => es.isNone
    let mut d := depth
    for (.mk _ es body) in cases do
      newStatement
      let conds ← (es.getD []).mapM fun e => do
        let (c, ct) ← transExpr e
        equalityGuard e.span tag e tagTy ct
        let c ← if (← underlying tagTy) == .byte then byteOperand e c ct else pure c
        return s!"{tagName} == {c}"
      if conds.length > 1 && (!(← get).panicKinds.isEmpty || (← get).sawCall) then
        fail s "a case with several values cannot index or call a function that can panic"
      lines := lines ++ [indent d s!"if {" || ".intercalate conds} then"]
      pushScope
      let bodyLines ← transStmts mode (d + 1) (← clauseBody body)
      popScope
      let unit := s!"{← pureName} ()"
      lines := lines ++ (if bodyLines.isEmpty then [indent (d + 1) unit] else bodyLines)
      lines := lines ++ [indent d "else"]
      d := d + 1
    match dflt with
    | some (.mk _ _ body) =>
      pushScope
      let bodyLines ← transStmts mode d (← clauseBody body)
      popScope
      let unit := s!"{← pureName} ()"
      lines := lines ++ (if bodyLines.isEmpty then [indent d unit] else bodyLines)
    | none => lines := lines ++ [indent d s!"{← pureName} ()"]
    popScope
    return lines
  | .range s op key value iterable body =>
    transRange mode depth s op key value iterable body
  | .forStmt s (some (.assign _ ":=" [.ident ispan i] [start])) (some (.binary _ op (.ident _ c) stop))
      (some (.incDec _ step (.ident _ p))) body =>
    let refuse : TM (List String) := fail s "a counted loop needs the form 'for i := a; i < b; i++' or 'for i := a; i > b; i--'"
    unless c == i && p == i do return ← refuse
    let (updating, mutating, pkg) := ((← get).updating, (← get).mutating, (← get).pkg)
    let assigned := assignedNames targetRoot
      (fun e => updatedByCall pkg updating e ++ slicesInCall mutating e) body
    if assigned.contains i then fail s "the body of a counted loop cannot assign its counter"
    let some (names, lens) := boundReads stop | fail stop.span "this loop bound is not supported"
    if names.any (fun n => n == i || assigned.contains n) ||
        lens.any (assignedNames nameRoot (fun _ => []) body).contains ||
        (← lens.anyM fun n => return assigned.contains n && (← mapPlace? (.ident stop.span n)).isSome) then
      fail stop.span "the body of a counted loop cannot change its bound"
    unless lens.isEmpty || (← builtin "len") do fail stop.span "expected the built-in len"
    let (a, ta) ← transExpr start
    let (b, tb) ← transExpr stop
    unless (← underlying ta) == .int && (← underlying tb) == .int do
      fail s "the counter of a loop must be an int"
    -- With `<=` and `>=` the counter could wrap and the loop could run forever.
    let small : Bool := match stop with
      | .lit _ .int raw => raw.length < 18
      | .call .. => true
      | _ => false
    let items ← match op, step with
      | "<", "++" => pure s!"(_root_.tolean.Go.upTo {a} {b})"
      | ">", "--" => pure s!"(_root_.tolean.Go.downTo {a} {b})"
      | "<=", "++" => if small then pure s!"(_root_.tolean.Go.upTo {a} ({b} + 1))" else
          fail stop.span "'<=' needs a literal or a length as its bound"
      | ">=", "--" => if small then pure s!"(_root_.tolean.Go.downTo {a} ({b} - 1))" else
          fail stop.span "'>=' needs a literal or a length as its bound"
      | _, _ => return ← refuse
    transRange mode depth s (some ":=") none (some (.ident ispan i)) stop body (some (items, ta))
  | other => fail other.span "this statement is not supported"

partial def transAssign (depth : Nat) (s : Span) (op : String) (lhs rhs : List Expr)
    (compound := false) : TM (List String) := do
  modify fun st => { st with appendTo := [] }
  if let ("=", [.ident ns n], [.call _ (.ident _ "append") (.ident _ m :: _) _]) := (op, lhs, rhs) then
    if n == m && (← builtin "append") then
      discard (writableSlice ns n)
      modify fun st => { st with appendTo := [n] }
  for target in lhs do
    if let .ident _ n := target then
      let dst ← if op == ":=" then inCurrentScope n else lookupLocal n
      if let some l := dst then
        if l.rangeBinder then fail s "cannot assign to a range variable"
        if l.ownedPointer || !l.mapFields.isEmpty || (l.ty matches .localMap ..) then fail s "cannot reassign a local pointer or map"
  if let (":=", [.ident _ n], [e]) := (op, lhs, rhs) then
    if ← isNewPointer e then
      let (v, t) ← transPointer e
      unless n != "_" && (← inCurrentScope n).isNone do
        fail s "expected a fresh local struct pointer"
      let l ← declare n t true
      return [indent depth s!"let mut {l.lean} := {v}"]
  if let [e] := rhs then
    if let some (lines, vals) ← transUpdateCall? depth e then
      return lines ++ (← assignValues depth s op lhs vals)
  match op, lhs, rhs with
  | "+=", [target@(.selector ..)], [value]
  | "-=", [target@(.selector ..)], [value]
  | "*=", [target@(.selector ..)], [value] =>
    return ← transAssign depth s "=" [target] [.binary s (op.dropEnd 1).toString target value] true
  | "=", [target@(.selector ..)], [value] =>
    if inElement target then return ← writeElement depth s target value compound
    let some (n, fields) := fieldTarget target | fail s "only a field of a local can be assigned"
    let some l ← lookupLocal n | fail s s!"unknown name '{n}'"
    unless ← isOwnStruct l do fail s "only a field of a local struct can be assigned"
    let mut path := []
    let mut ty := l.ty
    for field in fields do
      let .named tn ← underlying ty | fail s s!"cannot assign the field '{field}' here"
      let some (steps, t) ← fieldPath tn field | fail s s!"'{tn}' has no field '{field}'"
      path := path ++ steps
      ty := t
    return [indent depth s!"{l.lean} := {withField l.lean path (← transExprAs value ty)}"]
  | ":=", [.ident _ n], [e@(.call _ (.ident _ "make") (.mapType .. :: _) _)] =>
    let t ← madeMap e
    let l ← declare n t
    return [indent depth s!"let mut {l.lean} : {← leanType l.ty} := []"]
  | ":=", [.ident _ n], [.composite _ (some (.ident _ tn)) elts] =>
    if let some { type := .structType _ fs, file, .. } ← lookupType tn then
      let fields := structFieldNames fs
      if fields.any (fun f => f.2 matches .mapType ..) then
        let mut maps := []
        for (field, ty) in fields do
          let .mapType pos k v := ty | fail ty.span "only map fields are supported here"
          let t ← inFile file (mapType pos k v)
          let some init := elts.findSome? (fun e => match e with
            | .keyValue _ (.ident _ f) val => if f == field then some val else none
            | _ => none) | fail s "a local map field needs make"
          unless (← madeMap init) == t do fail s "expected the declared map type"
          maps := (field, t) :: maps
        modify fun st => { st with mapOwners := tn :: st.mapOwners }
        let l ← declare n (.named tn) (mapFields := maps)
        return [indent depth s!"let mut {l.lean} : {← typeText tn} := \{}"]
  | _, [.index _ obj key], [value] =>
    let some m ← mapPlace? obj | do
      let target := Expr.index s obj key
      if op == "=" then return ← writeElement depth s target value false
      unless ["+=", "-=", "*="].contains op do fail s s!"the operator '{op}' is not supported"
      return ← writeElement depth s target (.binary s (op.dropEnd 1).toString target value) true
    let k ← transExprAs key m.key
    let check ← secondOperand s
    let v ← transExprAs value m.value
    check
    if op == "=" then return [indent depth (m.write s!"({k}, {v})")]
    let sym := (op.dropEnd 1).toString
    unless arithOps.contains sym && (← underlying m.value) == .int do
      fail s "unsupported map update"
    let tmp ← freshName "mapKey"
    let old := s!"((_root_.List.lookup {tmp} {m.read}).getD 0)"
    let pair := s!"({tmp}, _root_.tolean.Go.wrap64 ({old} {sym} {v}))"
    return [indent depth s!"let {tmp} : {rootName m.key (← leanType m.key)} := {k}", indent depth (m.write pair)]
  | _, [a, b], [.index _ obj key] =>
    if let some m ← mapPlace? obj then
        let kt := m.key
        let vt := m.value
        unless op == ":=" || op == "=" do fail s "expected a map lookup assignment"
        let tmp ← freshName "entry"
        let zero ← mapZero vt
        let mut lines := [indent depth s!"let {tmp} := _root_.List.lookup {← transExprAs key kt} {m.read}"]
        for (target, ty, value) in [(a, vt, s!"{tmp}.getD {zero}"), (b, Ty.bool, s!"{tmp}.isSome")] do
          let .ident _ name := target | fail s "map lookup results need local names"
          if name == "_" then continue
          let existing ← if op == ":=" then inCurrentScope name else lookupLocal name
          if let some dst := existing then
            lines := lines ++ [indent depth s!"{dst.lean} := {value}"]
          else
            if op == "=" then fail s "unknown map lookup destination"
            let dst ← declare name ty
            lines := lines ++ [indent depth s!"{← bindMut name}{dst.lean} := {value}"]
        return lines
  | _, _, _ => pure ()
  -- `a, b := f(…)` or `a, b = f(…)` where `f` has effects.
  if let [r] := rhs then
    if let some (action, results) ← transEffectCall? r then
      if results.length != lhs.length then fail s "the number of values does not match"
      let mut binders := #[]
      let mut after := #[]
      for (l, t) in lhs.zip results do
        match l with
        | .ident _ "_" => binders := binders.push "_"
        | .ident _ n =>
          let existing ← if op == ":=" then inCurrentScope n else lookupLocal n
          match existing with
          | some loc =>
            let tmp ← freshName n
            binders := binders.push tmp
            after := after.push (indent depth s!"{loc.lean} := {tmp}")
          | none =>
            let loc ← declare n t
            if (← get).mutNames.contains n then
              let tmp ← freshName n
              binders := binders.push tmp
              after := after.push (indent depth s!"let mut {loc.lean} := {tmp}")
            else binders := binders.push loc.lean
        | other => fail other.span "only locals can be assigned here"
      return [indent depth s!"let {tupleOf binders.toList} ← {action}"] ++ after.toList
  match op with
  | ":=" | "=" =>
    if lhs.length != rhs.length then fail s "the number of values does not match"
    let vals ← (lhs.zip rhs).mapM fun (l, r) => do
      -- `nil` has no type of its own, so it takes the type of the local.
      if let (.ident _ n, .ident _ "nil") := (l, unparen r) then
        if let some loc ← if op == ":=" then inCurrentScope n else lookupLocal n then
          if (← transExpr r).2 == .nil then
            unless (← underlying loc.ty) matches .error | .slice _ do
              fail r.span s!"only a slice or an error can be set to nil, and '{n}' is neither"
            let zero ← zeroOf loc.ty
            let text ← leanType loc.ty
            return (if zero.startsWith "(" then zero else s!"({zero} : {text})", loc.ty)
      transExpr r
    -- Go evaluates every value before it assigns the first target.
    if vals.length > 1 && (← lhs.anyM fun
        | .ident _ n => do
          -- A new local can hide a function or value that a later value names.
          return (← if op == ":=" then inCurrentScope n else lookupLocal n).isSome ||
            (rhs.flatMap exprIdents).contains n
        | _ => return false) then
      let temps ← vals.mapM fun _ => freshName "value"
      let lines := (temps.zip vals).map fun (x, v, _) => indent depth s!"let {x} := {v}"
      return lines ++ (← assignValues depth s op lhs (temps.zip (vals.map (·.2))))
    let lines ← assignValues depth s op lhs vals
    if let (":=", [.ident _ n], [e]) := (op, lhs, rhs) then
      if Uses.isNewSlice e then
        let mark := fun (l : Local) => if l.go == n then { l with freshSlice := true } else l
        modify fun st => { st with scopes := st.scopes.modifyHead (·.map mark) }
    return lines
  | _ =>
    let sym := (op.dropEnd 1).toString
    match lhs, rhs with
    | [.ident _ n], [r] =>
      let some loc ← lookupLocal n | fail s s!"unknown name '{n}'"
      let (v, ty) ← transExpr r
      if arithOps.contains sym then
        let rhs ← if (← underlying loc.ty) == .byte then byteOperand r v ty else pure v
        return [indent depth s!"{loc.lean} := {← localArithmetic s loc.ty loc.lean op rhs}"]
      fail s s!"the operator '{op}' is not supported"
    | _, _ => fail s s!"'{op}' takes one local"

partial def transRange (mode : Mode) (depth : Nat) (s : Span) (op : Option String)
    (key value : Option Expr) (iterable : Expr) (body : Stmt)
    (counted : Option (String × Ty) := none) : TM (List String) := do
  if op == some "=" then fail s "range with '=' is not supported"
  if op == some ":=" && counted.isNone && (key.toList ++ value.toList).all (fun
      | .ident _ "_" => true
      | _ => false) then
    fail s "this range with ':=' declares no variable"
  let called := slicesInCall (← get).mutating
  let (xs, elemTy) ← match counted with
    | some items => pure items
    | none => do
      let (xs, xsTy) ← transExpr iterable
      let .slice e ← underlying xsTy | fail iterable.span "only a range over a slice is supported"
      -- Go reads each element when its turn comes, but the output reads them
      -- all before the loop.
      if value.isSome && (Uses.names iterable).any (assignedNames elementRoot called body).contains then
        fail s "the body writes to the slice of this range"
      pure (xs, e)
  let st ← get
  let loopName := s!"{st.fnName}.loop{st.loopCount + 1}"
  -- A local with the first part of the name would capture the first call, as in
  -- `func sum(sum []int)`, where `sum.loop1` is then a field of the list. Lean
  -- reads the short name as the function itself in the recursive calls.
  let captured := st.locals.contains ((st.current.splitOn ".").headD "")
  let loopRef := if captured then s!"_root_.{st.ns}.{loopName}" else loopName
  modify fun st => { st with loopCount := st.loopCount + 1 }
  -- The visible locals the body mentions, and those it assigns.
  let mentioned := stmtIdents body
  let assigned := assignedNames targetRoot called body
  let updated := assignedNames targetRoot (updatedByCall st.pkg st.updating) body
  let visible := st.scopes.flatten
  -- Each `return` in the body also returns a receiver that changes.
  for r in st.changed do
    unless (visible.find? (·.go == r.go)).any (·.lean == r.lean) do
      fail s s!"a local hides '{r.go}', which the function changes for its caller"
  let mut seen : List String := []
  let mut fixed : Array Local := #[]
  let mut written : Array Local := #[]
  for l in visible do
    if seen.contains l.go || l.ty == .erased then continue
    seen := l.go :: seen
    if assigned.contains l.go || (updated.contains l.go && (← isOwnStruct l)) then
      written := written.push l
    else if mentioned.contains l.go || st.changed.any (·.go == l.go) then fixed := fixed.push l
  let monad ← monadText
  let writtenTy ← if written.size == 1 then leanType written[0]!.ty
    else leanType (.tuple (written.toList.map (·.ty)))
  let resTy ← leanType (resultTy (← leanResults))
  -- The loop function.
  let savedScopes := st.scopes
  let savedUsed := st.used
  -- Erased locals stay known as erased, so that statements reading them are
  -- erased inside the loop too.
  let erasedLocals := visible.filter (·.ty == .erased)
  modify fun st => { st with scopes := [[], fixed.toList ++ written.toList ++ erasedLocals] }
  modify fun st => { st with used := st.typeParams.map leanName ++ (fixed.toList ++ written.toList).map (·.lean) }
  let idx ← match key with
    | some (.ident _ k) => if k == "_" then freshName "i" else (declare k .int (rangeBinder := true)) >>= fun l => pure l.lean
    | _ => freshName "i"
  let elem ← match value with
    | some (.ident _ v) => if v == "_" then freshName "x" else (declare v elemTy (rangeBinder := true)) >>= fun l => pure l.lean
    | _ => freshName "x"
  let restName ← freshName "rest"
  let fixedNames := fixed.toList.map (·.lean)
  let next := s!"({idx} + 1) {restName}"
  -- Lean cannot infer a type parameter that only the body mentions.
  let loopCall := loopName ++ String.join (st.typeParams.map fun p =>
    if mentioned.contains p then s!" ({leanName p} := {leanName p})" else "")
  let loopMode := Mode.loop loopCall fixedNames next written.toList
  let bodyStmts := match body with
    | .block _ ss => ss
    | other => [other]
  pushScope
  let bodyLines ← transStmts loopMode 2 bodyStmts
  popScope
  let tail := if anyExits bodyStmts then []
    else [indent 2 s!"{loopCall} {" ".intercalate (fixedNames ++ [next] ++ written.toList.map (·.lean))}"]
  let shown := (fixed.toList ++ written.toList).map (·.ty) ++ elemTy :: (← leanResults)
  let sigmaBinder := String.join ((st.typeParams.filter fun p => (shown.flatMap Ty.params).contains p || mentioned.contains p).map fun p =>
      s!"\{{leanName p} : Type} ") ++
    if st.inEffectful then s!"\{{st.stateVar} : Type} " else ""
  let fixedParams ← fixed.toList.mapM fun l => do return s!"({l.lean} : {← leanType l.ty})"
  let unitTy ← leanType (.tuple [])
  let header := s!"def {loopName} {sigmaBinder}{" ".intercalate fixedParams} :\n    {← outside "Int" "Int"} → {← outside "List" "List"} {← leanType elemTy} → " ++
    String.join (← written.toList.mapM fun l => do return s!"{← leanType l.ty} → ") ++
    s!"{monad} ({← outside "Sum" "Sum"} {if written.isEmpty then unitTy else writtenTy} {resTy})"
  let ws := written.toList.map (·.lean)
  let pure_ ← pureName
  let nilCase := if ws.isEmpty then indent 1 s!"| _, [] => {pure_} (.inl ())" else
    indent 1 s!"| _, [], {", ".intercalate ws} => {pure_} (.inl {tupleOf ws})"
  let consHead := indent 1 s!"| {idx}, {elem} :: {restName}{String.join (ws.map (", " ++ ·))} => do"
  let rebinds := ws.map fun w => indent 2 s!"let mut {w} := {w}"
  let defText := loopElaborator 2 bodyLines ++ "\n".intercalate ([header, nilCase, consHead] ++ rebinds ++ bodyLines ++ tail)
  modify fun st => { st with aux := st.aux.push defText, scopes := savedScopes, used := savedUsed ++ st.used }
  -- The call, and the locals it changed.
  let resultName ← freshName "loop"
  let args := " ".intercalate (fixedNames ++ ["0", xs] ++ ws)
  let typeArgs := loopCall.drop loopName.length
  let mut lines := [indent depth s!"match (← {loopRef}{typeArgs} {args}) with",
    indent depth s!"| .inr {resultName} => " ++ (match mode with
      | .top => s!"return {resultName}"
      | .loop .. => s!"return .inr {resultName}")]
  let fresh ← ws.mapM fun w => freshName w
  lines := lines ++ [indent depth s!"| .inl {tupleOf fresh} =>"]
  for (w, f) in ws.zip fresh do
    lines := lines ++ [indent (depth + 1) s!"{w} := {f}"]
  if ws.isEmpty then lines := lines ++ [indent (depth + 1) s!"{← pureName} ()"]
  return lines

end

/-! ## Declarations -/

def transType (td : TypeDef) : TM String := do
  modify fun s => { s with file := td.file }
  match td.type with
  | .structType _ fields =>
    let mut lines := [s!"structure {leanName td.name} where"]
    -- A structure of `Int`, `Bool` and `String` fields, directly or through
    -- named types over them, also derives
    -- `DecidableEq`, so that the output can compare two of them with `=`.
    let mut basic := true
    let mut names := []
    for (fname, ty) in structFieldNames fields do
      if tolean.IR.structureNames.contains fname then
        fail ty.span s!"a field cannot have the name '{fname}', which Lean declares for every structure; choose another name"
      let t ← match ty with
        | .mapType pos k v => do
          unless (← get).mapOwners.contains td.name do fail pos "this type is not supported"
          mapType pos k v
        | _ => resolveType ty
      let lt ← leanType t
      -- A field hides a type with its name in its own default value and in
      -- the lines after it.
      names := fname :: names
      modify fun s => { s with hidden := names }
      -- A named type over a basic type, such as `type N int`, is an
      -- `abbrev` of it, so it counts as its underlying type.
      match ← underlying t with
      | .int | .bool | .string | .byte => pure ()
      | _ => basic := false
      -- A method is in the namespace of its struct, where the field would
      -- capture the name (`captures`).
      let pkg := (← get).pkg
      let method := pkg.funcs.any fun f => f.recv.any (·.2 == td.name)
      let mark := if method && captures pkg fname then "protected " else ""
      lines := lines ++ [s!"  {mark}{leanName fname} : {lt} := {← zeroOf t}"]
    modify fun s => { s with hidden := [] }
    return "\n".intercalate lines ++
      (if basic then "\nderiving Inhabited, DecidableEq" else "\nderiving Inhabited")
  | .interfaceType .. =>
    let used := (← get).methods.filter (·.1 == td.name)
    let stateVar := (← get).stateVar
    let mut lines := [s!"structure {leanName td.name} ({stateVar} : Type) where"]
    for (_, m) in used do
      if tolean.IR.structureNames.contains m then
        fail td.type.span s!"an interface method cannot have the name '{m}', which Lean declares for every structure; choose another name"
      let some (params, results) ← ifaceMethod td.name m | fail td.type.span s!"no method {m}"
      -- A method is a field here, which hides a type with its name in its own
      -- line and in the lines after it.
      modify fun s => { s with hidden := m :: s.hidden }
      let ps ← params.mapM leanType
      let r ← leanType (resultTy results)
      let stateM ← outside "StateM" "StateM"
      lines := lines ++ [s!"  {leanName m} : {String.join (ps.map (· ++ " → "))}{stateM} {stateVar} {r}"]
    modify fun s => { s with hidden := [] }
    return "\n".intercalate lines
  | other =>
    let t ← resolveType other
    return s!"abbrev {leanName td.name} := {← leanType t}"

def transValue (v : ValueDef) (known : Option (Option Expr × Eval.Val) := none) :
    TM String := do
  modify fun s => { s with file := v.file, scopes := [[]], current := "", sawCall := false }
  -- A constant whose value the interpreter computes, such as one with
  -- `iota`, one that repeats the spec before it, or one from other
  -- constants: its value, with the type of its spec.
  if v.keyword == "const" then
    let int ← outside "Int" "Int"
    if let some (te, val) := known then
      let lit? : Option (String × Ty) := match val with
        | .int n => some (if n < 0 then s!"({n} : {int})" else toString n, .int)
        | .bool b => some (toString b, .bool)
        | .str s => some (s.quote, .string)
        | _ => none
      if let some (lit, t) := lit? then
        let t ← match te with
          | some te => resolveType te
          | none => pure t
        return s!"def {leanName v.name} : {← leanType t} := {lit}"
  -- `var x T` starts at the zero value of `T` (Go specification, "The zero
  -- value").
  let some value := v.value | do
    let some te := v.type | fail v.span "a package-level value needs an initializer"
    let t ← resolveType te
    return s!"def {leanName v.name} : {← leanType t} := {← zeroOf t}"
  if let some text ← sentinelText? v then
    return s!"def {leanName v.name} : {← model "Go.error"} := ({← model "Go.errorNamed"} {v.name.quote} {text.quote})"
  if let .call _ (.selector _ (.ident _ q) "New") _ _ := value then
    unless (← get).pkg.importsAs v.file q "errors" do
      fail v.span s!"'{v.name}' calls {q}.New, which is not errors.New of the standard library"
  let (x, t) ← transExpr value
  -- Go ends the program when an initializer panics, before any function runs.
  let { panicking, .. } ← get
  if (exprIdents value).any fun n => panicking.any fun g => g == n || g.endsWith ("." ++ n) then
    fail v.span s!"the first value of '{v.name}' can panic, which the output cannot write"
  let t ← match v.type with
    | some te => resolveType te
    | none => pure t
  return s!"def {leanName v.name} : {← leanType t} := {x}"

/-- The names that a function declares: its receiver, parameters and locals. -/
def FuncDef.declares (f : FuncDef) : List String :=
  (f.recv.map (·.1)).toList ++ f.params.map (·.1) ++ Eval.Stmt.declares f.body

def transFunc (f : FuncDef) : TM String := do
  let isEff := (← get).effectful.contains f.name
  let update := (← get).updating.contains f.name
  let s ← get
  let positions := (s.mutating.lookup f.name).getD []
  let assigned := assignedNames targetRoot (slicesInCall (← get).mutating) f.body ++
    (if update then (f.recv.map (·.1)).toList else []) ++
    -- The parameters are in the block of the body.
    redeclaredIn ((f.recv.map (·.1)).toList ++ f.params.map (·.1)) (match f.body with
      | .block _ ss => ss
      | other => [other])
  let updated := assignedNames targetRoot (updatedByCall (← get).pkg (← get).updating) f.body
  modify fun s => { s with file := f.file, scopes := [[]], used := f.typeParams.map leanName ++ s.pkg.values.map (leanName ·.name), changed := [] }
  modify fun s => { s with
    fnName := leanName f.name, loopCount := 0, current := f.name,
    shared := Uses.shared (keepsNoneIn (s.keepsNone.filter fun n => !f.params.any (·.1 == n))) f.body,
    typeParams := f.typeParams, locals := f.declares }
  unless positions.isEmpty do
    if (← get).cfg.roots.contains f.name then
      fail f.span "a root cannot write to its slice argument, because the result would not show the write"
    if isEff then fail f.span "a function with an interface parameter cannot write to a slice argument"
  let isPanic := (← get).panicking.contains f.name
  modify fun s => { s with inEffectful := isEff, inPanicking := isPanic, mutNames := assigned ++ updated }
  let results ← resultTypes f
  modify fun s => { s with results }
  let mut params := #[]
  if let some (r, t) := f.recv then
    let _ ← resolveType (.ident f.span t)
    let l ← declare r (.named t) f.pointerReceiver (borrowed := f.pointerReceiver)
    if update then
      if isEff || r == "_" then fail f.span "unsupported pointer receiver update"
      modify fun st => { st with changed := [l] }
    params := params.push s!"({l.lean} : {← typeText t})"
  for p in f.typeParams do
    if (s.pkg.types.map (·.name) ++ s.pkg.values.map (·.name) ++ s.pkg.funcs.map (·.name)).contains p then
      fail f.span s!"the type parameter '{p}' hides a name of the package"
    if ("tolean" :: "_root_" :: outputNames).contains p then
      fail f.span s!"the type parameter '{p}' hides a name that the output uses"
  for ((n, ty), i) in f.params.zipIdx do
    let t ← paramType f ty
    if (t matches .func ..) && s.cfg.roots.contains f.name then
      fail f.span "a root cannot take a function"
    if t == .erased then
      discard (declare n .erased)
      continue
    let written := positions.contains i
    let l ← declare n t (freshSlice := written) (isParam := true)
    if written then
      if (assignedNames nameRoot (fun _ => []) f.body).contains n then
        fail f.span s!"'{n}' is a slice argument that the function both writes to and replaces"
      modify fun st => { st with changed := st.changed ++ [l] }
    params := params.push s!"({l.lean} : {← leanType t})"
  let resTy ← leanType (resultTy (← leanResults))
  let stateVar := (← get).stateVar
  let m ← monadText
  let monad := if isEff || isPanic then s!"{m} {resTy}" else resTy
  let sigma := String.join (f.typeParams.map fun p => s!"\{{leanName p} : Type} ") ++
    if isEff then s!"\{{stateVar} : Type} " else ""
  let body := match f.body with
    | .block _ ss => ss
    | other => [other]
  -- Parameters that the body assigns need `let mut`.
  let rebinds ← (← get).scopes.head!.reverse.filterMapM fun l => do
    if l.ty != .erased && (assigned.contains l.go || (updated.contains l.go && (← isOwnStruct l))) then
      return some (indent 1 s!"let mut {l.lean} := {l.lean}")
    return none
  let mut lines ← transStmts .top 1 body
  let changed := (← get).changed
  if !changed.isEmpty && results.isEmpty && !exits f.body then
    lines := lines ++ [indent 1 s!"return {tupleOf (changed.map (·.lean))}"]
  let idRun ← outside "Id" "Id.run"
  let open_ := if isEff || isPanic then "do" else s!"{idRun} do"
  let name := match f.recv with
    | some (_, t) => s!"{leanName t}.{leanName (f.name.drop (t.length + 1)).toString}"
    | none => leanName f.name
  let aux := (← get).aux
  modify fun s => { s with aux := #[], locals := [] }
  let defText := loopElaborator 1 lines ++ s!"{methodMark (← get).pkg f}def {name} {sigma}{" ".intercalate params.toList} : {monad} := {open_}\n" ++
    "\n".intercalate (rebinds ++ lines)
  return "\n\n".intercalate (aux.toList ++ [defText])

/-- Functions with effects: those with an interface parameter. A function
without one can call them only with a local struct as the interface, and then
the state is that struct. -/
def findEffectful (pkg : Pkg) (names : List String) : List String :=
  (pkg.funcs.filter fun f => names.contains f.name && (ifaceParams pkg f).any id).map (·.name)

/-- Order declarations so that each comes after those it mentions. -/
def topoOrder (names : List String) (deps : String → List String) : List String := Id.run do
  let mut done : List String := []
  let mut fuel := names.length * names.length + 10
  while done.length < names.length && fuel > 0 do
    fuel := fuel - 1
    for n in names do
      if !done.contains n && (deps n).all fun d => d == n || done.contains d || !names.contains d then
        done := done ++ [n]
  return done ++ names.filter (!done.contains ·)

/-- What a declaration of the package names. -/
def declDeps (pkg : Pkg) (n : String) : List String :=
  (pkg.funcs.filter (·.name == n)).flatMap FuncDef.idents ++
    (pkg.types.filter (·.name == n)).flatMap (exprIdents ·.type) ++
    (pkg.values.filter (·.name == n)).flatMap fun v => (v.value.map exprIdents).getD []

/-- The reached variables whose first value names a function or a variable of
the package, each with every declaration that the value reaches. -/
def valueNeeds (pkg : Pkg) (reached : List String) : List (String × List String) :=
  pkg.values.filterMap fun v =>
    let refs := v.value.toList.flatMap (referenceNames [])
    let names := pkg.funcs.any (·.recv.isSome) || refs.any fun r =>
      pkg.funcs.any (·.name == r) || pkg.values.any (·.name == r)
    if reached.contains v.name && !refs.isEmpty && names then
      some (v.name, (closure pkg [v.name]).filter (· != v.name))
    else none

/-- The functions that the roots reach, each after the functions it calls and
after those that the first value of a variable it reads calls. -/
def funcOrderOf (pkg : Pkg) (cfg : Config) : List String :=
  let reached := closure pkg cfg.roots
  let funcs := pkg.funcs.filter fun f => reached.contains f.name
  let needs := valueNeeds pkg reached
  topoOrder (funcs.map (·.name)) fun n =>
    let deps := declDeps pkg n
    let refs := (funcs.find? (·.name == n)).toList.flatMap FuncDef.references
    let methods := (funcs.filter (callsMethod pkg refs)).map (·.name)
    let initial := needs.flatMap fun (v, ns) => if refs.contains v || refs.contains (":" ++ v) then ns else []
    deps ++ methods ++ initial

/-- The order in which `Pure` translates the functions that it may accept:
those without effects, each after the functions it calls. A certificate
runs `Pure.translateFuncs` in this order, as `translatePkg` does. -/
def pureOrder (pkg : Pkg) (cfg : Config) : List String :=
  let effectful := findEffectful pkg (closure pkg cfg.roots)
  -- A pointer constructor lowered to its owner's value would refer to an
  -- omitted structure. Keep value results on the proved path: in particular,
  -- a named integer has the same translation and certificate as before.
  let erased := pkg.funcs.filterMap fun f => match f.results with
    | [.star _ (.ident _ t)] => if cfg.eraseTypes.contains t then some f.name else none
    | _ => none
  (funcOrderOf pkg cfg).filter (fun n => !effectful.contains n && !erased.contains n)

/-- Whether an expression gives a value that no other name can change. The
binary operators and the unary operators other than `&` and `<-` give numbers,
strings and booleans (Go specification, "Operators"). A constant is one of
these too, and nothing changes an error after `errors.New` or `fmt.Errorf`
makes it. -/
def isPlainValue (pkg : Pkg) (file : String) : Expr → Bool
  | .lit .. | .binary .. => true
  | .unary _ op _ => op != "&" && op != "<-"
  | .paren _ e => isPlainValue pkg file e
  | .ident _ n => ["true", "false"].contains n ||
      pkg.values.any fun u => u.name == n && u.keyword == "const"
  | .call _ (.selector _ (.ident _ q) "New") _ _ => pkg.importsAs file q "errors"
  | .call _ (.selector _ (.ident _ q) "Errorf") _ _ => pkg.importsAs file q "fmt"
  | _ => false

/-- Whether a package-level variable holds a value that no other name can
change, by its type or, without a type, by its first value. Anything else
may be a slice, a map or a pointer. -/
def holdsNoReference (pkg : Pkg) (v : ValueDef) : Bool :=
  match v.type, v.value with
  | some (.ident _ t), _ =>
    ["int", "int64", "bool", "string", "error"].contains t && !pkg.types.any (·.name == t)
  | none, some e => isPlainValue pkg v.file e
  | _, _ => false

/-- Whether a value of the type can share memory with another value: a slice,
a map, a pointer, a function or an interface, or a part that is one. A type
that the package does not declare counts, unless it is a basic type. Without
fuel the answer is yes, which refuses. -/
def canShare (pkg : Pkg) : Nat → Expr → Bool
  | 0, _ => true
  | fuel + 1, e => match e with
    | .paren _ e | .arrayType _ _ e => canShare pkg fuel e
    | .structType _ fs => (structFieldNames fs).any fun (_, t) => canShare pkg fuel t
    | .ident _ n => match pkg.types.find? (·.name == n) with
      | some td => canShare pkg fuel td.type
      | none => !["int", "int8", "int16", "int32", "int64", "uint", "uint8", "uint16", "uint32", "uint64",
          "uintptr", "byte", "rune", "float32", "float64", "bool", "string", "error"].contains n
    | _ => true

/-- Whether a function can store a value that shares memory where its caller
finds it, through a parameter of this type. A slice of numbers has no room for
one, but a slice of slices does. -/
def canReceive (pkg : Pkg) : Nat → Expr → Bool
  | 0, _ => true
  | fuel + 1, e => match e with
    | .paren _ e | .arrayType _ _ e => canReceive pkg fuel e
    | .sliceType _ e | .star _ e | .mapType _ _ e | .ellipsis _ e => canShare pkg fuel e
    | .structType _ fs => (structFieldNames fs).any fun (_, t) => canReceive pkg fuel t
    | .ident _ n => match pkg.types.find? (·.name == n) with
      | some td => canReceive pkg fuel td.type
      | none => canShare pkg (fuel + 1) e
    | _ => true

/-- The package-level names that the first value of a variable mentions. -/
def valueRefs (v : ValueDef) : List String :=
  v.value.toList.flatMap (referenceNames [])

/-- The functions and variables that can get the value of the package-level
variable `v`: those that name it, and those that name a function or variable
that can hand it on. A function can do that through a result, or through
what it stores in an argument. -/
def sharersOf (pkg : Pkg) (v : String) : List String := Id.run do
  let fuel := pkg.types.length + 8
  let handsOn := fun (f : FuncDef) =>
    f.results.any (canShare pkg fuel) || f.params.any (canReceive pkg fuel ·.2) ||
      f.recv.any fun (_, t) =>
        let recv := Expr.ident default t
        if f.pointerReceiver then canShare pkg fuel recv else canReceive pkg fuel recv
  -- A method can be named without a call, as in `get := t.Get`, so any
  -- selector with the method's name counts.
  let names := fun (sources refs idents : List String) =>
    (refs.any fun r => sources.any fun n => r == n || r == ":" ++ n) ||
      pkg.funcs.any fun g => sources.contains g.name && g.recv.any fun (_, t) =>
        idents.contains (g.name.drop (t.length + 1)).toString
  let mut sources := [v]
  let mut found : List String := []
  for _ in [0:pkg.funcs.length + pkg.values.length + 1] do
    let before := found.length
    for f in pkg.funcs do
      -- Two `init` functions can share this name, and one entry covers both.
      if !found.contains f.name then
        if names sources f.references f.idents then
          found := f.name :: found
          if handsOn f then sources := f.name :: sources
    for u in pkg.values do
      if u.name != v && !found.contains u.name then
        if names sources (valueRefs u) ((u.value.map exprIdents).getD []) then
          found := u.name :: found
          sources := u.name :: sources
    if found.length == before then break
  return found

/-! ## Package initialization

Go computes every package-level variable and runs the `init` functions before
any other function runs (Go specification, "Package initialization"). The
output writes only what the roots reach. `checkInitialization` walks all of
it. It refuses the package at an operation that can panic, exit or never end,
unless it can show that it does not. At code that it does not know, such as a
call into another library, it notes the assumption that this part finishes
normally. The checks above already refuse code that can change a variable
that the roots read. -/

/-- Library calls that cannot panic, beside those of `dropRules`. Their
operands are printed by no user method (`safeStartupCall`). -/
private def startupCalls : List (String × List String) := [
  ("bytes", ["NewBuffer", "NewBufferString", "NewReader"]), ("context", ["Background", "TODO"]),
  ("fmt", ["Errorf", "Print", "Printf", "Println"]),
  ("log", ["New", "Print", "Printf", "Println", "SetFlags", "SetPrefix"]), ("math/big", ["NewInt"]),
  ("os", ["Getenv", "LookupEnv"]), ("reflect", ["TypeOf"]),
  ("sync", ["OnceFunc", "OnceValue", "OnceValues"]), ("time", ["Duration", "Now", "Unix"])]

/-- Go lets a `\` escape any ASCII punctuation. -/
private def regexpPunct (c : Char) : Bool := c.val < 128 && !c.isAlphanum

/-- The items of a character class, after its `[` and `^`. Gives the rest of
the pattern after the `]`. -/
private def regexpClass : Nat → Bool → List Char → Option (List Char)
  | 0, _, _ => none
  | _ + 1, false, ']' :: rest => some rest
  | n + 1, _, '\\' :: c :: rest =>
    if "dswDSW".contains c || regexpPunct c then regexpClass n false rest else none
  | n + 1, _, lo :: '-' :: hi :: rest =>
    if lo == '[' || lo == ']' then none
    else if hi == ']' then regexpClass n false ('-' :: hi :: rest)
    else if hi == '\\' || hi == '[' || lo > hi then none
    else regexpClass n false rest
  | n + 1, _, c :: rest => if c == '[' || c == ']' then none else regexpClass n false rest
  | _, _, [] => none

/-- A count `{n}`, `{n,}` or `{n,m}` after its `{`, at most 1000. -/
private def regexpCount (cs : List Char) : Option (List Char) := do
  let low := cs.takeWhile Char.isDigit
  let lo ← (String.ofList low).toNat?
  guard (lo ≤ 1000)
  match cs.drop low.length with
  | '}' :: rest => some rest
  | ',' :: rest =>
    let high := rest.takeWhile Char.isDigit
    match rest.drop high.length with
    | '}' :: after =>
      if high.isEmpty then some after else
        let hi ← (String.ofList high).toNat?
        guard (lo ≤ hi && hi ≤ 1000)
        some after
    | _ => none
  | _ => none

/-- Whether `regexp.MustCompile` accepts the pattern, for a part of the RE2
syntax. `open_` counts the groups, and `atom` says what a quantifier can
follow: nothing, one character or class, or a group, which takes no count,
because Go limits the product of nested counts. -/
private def regexpOK : Nat → Nat → Nat → List Char → Bool
  | 0, _, _, _ => false
  | _ + 1, open_, _, [] => open_ == 0
  | n + 1, open_, atom, c :: rest =>
    let lazy := fun (cs : List Char) => match cs with
      | '?' :: after => after
      | cs => cs
    match c with
    | '*' | '+' | '?' => atom != 0 && regexpOK n open_ 0 (lazy rest)
    | '{' => atom == 1 && (match regexpCount rest with
      | some after => regexpOK n open_ 0 (lazy after)
      | none => false)
    | '}' | ']' => false
    | '[' =>
      let body := match rest with
        | '^' :: r => r
        | r => r
      -- A `]` cannot come first.
      match body with
      | ']' :: _ => false
      | _ => match regexpClass n true body with
        | some after => regexpOK n open_ 1 after
        | none => false
    | '(' => match rest with
      | '?' :: r =>
        -- Flags, as in `(?i)` and `(?i:…)`.
        let flags := r.takeWhile ['i', 'm', 's', 'U'].contains
        match r.drop flags.length with
        | ':' :: after => regexpOK n (open_ + 1) 0 after
        | ')' :: after => !flags.isEmpty && regexpOK n open_ 0 after
        | _ => false
      | r => regexpOK n (open_ + 1) 0 r
    | ')' => open_ != 0 && regexpOK n (open_ - 1) 2 rest
    | '|' | '^' | '$' => regexpOK n open_ 0 rest
    | '\\' => match rest with
      | e :: r =>
        if "dswDSWntrfv".contains e || regexpPunct e then regexpOK n open_ 1 r
        else "bBAz".contains e && regexpOK n open_ 0 r
      | [] => false
    | _ => regexpOK n open_ 1 rest

/-- A regular expression that `regexp.MustCompile` refuses for sure: its
brackets do not match, or it starts with a repetition. -/
private def regexpBroken : Nat → Nat → Bool → List Char → Bool
  | 0, _, _, _ => false
  | _ + 1, open_, _, [] => open_ != 0
  | n + 1, open_, atStart, c :: rest =>
    -- The rest of a class after its first character, or `none` without `]`.
    let rec classEnd : Nat → List Char → Option (List Char)
      | 0, _ => none
      | _ + 1, [] => none
      | n + 1, '\\' :: _ :: r => classEnd n r
      | n + 1, '[' :: ':' :: r => classEnd n r
      | _ + 1, ']' :: r => some r
      | n + 1, _ :: r => classEnd n r
    match c with
    | '\\' => match rest with
      | 'Q' :: _ => false
      | _ :: r => regexpBroken n open_ false r
      | [] => true
    | '[' =>
      let body := match rest with
        | '^' :: r => r
        | r => r
      -- A `]` that comes first is a character of the class.
      let body := match body with
        | ']' :: r => r
        | r => r
      match classEnd (body.length + 1) body with
      -- `[[:alpha:]]` has a `]` of its own.
      | some r => regexpBroken n open_ false r
      | none => true
    | '(' => match rest with
      | '?' :: r => regexpBroken n (open_ + 1) false r
      | r => regexpBroken n (open_ + 1) true r
    | ')' => open_ == 0 || regexpBroken n (open_ - 1) false rest
    | '|' => regexpBroken n open_ true rest
    | '*' | '+' | '?' => atStart || regexpBroken n open_ false rest
    | _ => regexpBroken n open_ false rest

/-- A body that the parser skipped and that names one of these can panic or
exit. -/
private def exitNames : List String :=
  ["panic", "Exit", "Fatal", "Fatalf", "Fatalln", "Panic", "Panicf", "Panicln", "Goexit"]

/-- Whether a value that can be nil is nil. `zero` is nil because nothing
set it, and `unknown` comes from code that the check does not read. -/
private inductive Nilness where
  | no | zero | unknown
deriving BEq, Inhabited

private def Nilness.join : Nilness → Nilness → Nilness
  | .zero, _ | _, .zero => .zero
  | .unknown, _ | _, .unknown => .unknown
  | .no, .no => .no

/-- What the check knows about a value. -/
private structure Val where
  /-- The Go type, as syntax. -/
  type : Option Expr := none
  nil : Nilness := .unknown
  /-- The length of a slice, an array or a string. -/
  len : Option Nat := none
  /-- An integer from 0 that is less than this. -/
  bound : Option Nat := none
  /-- An integer from 0 that indexes the slice with this name, at this
  number of assignments to it. -/
  within : Option (String × Nat) := none
  nonneg : Bool := false
  /-- The elements of a slice or a map: all of them, joined. -/
  elem : Option Val := none
  /-- The fields of a struct. -/
  fields : List (String × Val) := []
  /-- A function literal, or the name of a function of the package. -/
  literal : Option Expr := none
  func : Option String := none
  /-- The receiver of a method value. -/
  recv : Option Val := none
deriving Inhabited

private partial def Val.join (a b : Val) : Val :=
  { type := a.type.orElse fun _ => b.type
    nil := a.nil.join b.nil
    len := if a.len == b.len then a.len else none
    nonneg := a.nonneg && b.nonneg
    elem := match a.elem, b.elem with
      | some x, some y => some (x.join y)
      | _, _ => none
    fields := a.fields.filterMap fun (n, x) => (b.fields.lookup n).map fun y => (n, x.join y) }

private structure Walk where
  /-- The functions whose bodies the parser skipped, with their names. -/
  deferred : List (String × List String)
  /-- The declaration that is being walked, for messages. -/
  what : String := ""
  /-- The first thing that the walk of it could not follow. -/
  assumed : Option String := none
  notes : List String := []
  locals : List (List (String × Val)) := [[]]
  globals : List (String × Val) := []
  /-- How many times each variable has been assigned. -/
  versions : List (String × Nat) := []
  /-- How many conditions stand around the code. -/
  branch : Nat := 0
  /-- The functions being walked, with `branch` at their calls. -/
  running : List (String × Nat) := []
  /-- A bound on the calls to walk, since each call walks the body again. -/
  calls : Nat := 5000
  returns : List Val := []
  /-- The variables whose address something took. -/
  shared : List String := []
  /-- The fields, and `[]` for elements, that another name of the same data
  may have changed. -/
  aliased : List String := []
  /-- Those of them that something set to nil. -/
  aliasedNil : List String := []

private abbrev W := StateT Walk TM

private def walkAt (s : Span) : W String := do
  return s!"{(← getThe TState).file}:{s.start.line}:{s.start.col}"

/-- Refuse the package: the code at `s` can fail. -/
private def hazard {A : Type} (s : Span) (reason : String) : W A := do
  let at_ ← walkAt s
  let what := (← get).what
  throwThe String (s!"{at_}: tolean cannot show that {what} does not panic, exit or run forever: " ++
    s!"{reason}. Go runs it before any other function, and the output leaves it out")

/-- Go on, and assume that the code at `s` finishes normally. -/
private def assume (s : Span) (reason : String) : W Unit := do
  if (← get).assumed.isSome then return
  let note := s!"{← walkAt s}: {reason}"
  modify fun w => { w with assumed := some note }

private def deref (s : Span) (v : Val) (what : String) : W Unit := do
  match v.nil with
  | .no => pure ()
  | .zero => hazard s s!"{what} can use a nil pointer, map or function"
  | .unknown => assume s s!"{what} uses a value that tolean does not follow, which could be nil"

private def namedTypes : List String :=
  ["int", "int8", "int16", "int32", "int64", "uint", "uint8", "uint16", "uint32", "uint64", "uintptr",
    "byte", "rune", "float32", "float64", "complex64", "complex128", "bool", "string", "error", "any"]

/-- The type behind the names that the package declares. -/
private partial def structural (t : Expr) (fuel : Nat := 32) : W Expr := do
  match t with
  | .paren _ a => structural a fuel
  | .ident _ n =>
    let some td := (← getThe TState).pkg.types.find? (·.name == n) | return t
    if fuel == 0 then return t
    structural td.type (fuel - 1)
  | _ => return t

private def kindOf (v : Val) : W (Option Expr) := v.type.mapM fun t => structural t

private def named (n : String) : Expr := .ident default n

private def isInterface (v : Val) : W Bool := do
  return match ← kindOf v with
    | some (.interfaceType ..) => true
    | some (.ident _ n) => n == "error" || n == "any"
    | _ => false

private def isFloat (v : Val) : W Bool := do
  return (← kindOf v) matches some (.ident _ "float32") | some (.ident _ "float64")

private def isUnsigned (v : Val) : W Bool := do
  let some (.ident _ n) ← kindOf v | return false
  return ["uint", "uint8", "uint16", "uint32", "uint64", "uintptr", "byte"].contains n

private def arraySize (len : Expr) : W (Option Nat) := do
  return ((← constantInt len : Option Int)).map (·.toNat)

/-- The zero value of the type. -/
private partial def zeroVal (t : Expr) (fuel : Nat := 8) : W Val := do
  let v : Val := { type := some t, nil := .no }
  if fuel == 0 then return v
  match ← structural t with
  | .star .. | .funcType .. | .interfaceType .. => return { v with nil := .zero }
  | .mapType _ _ e => return { v with nil := .zero, elem := some (← zeroVal e (fuel - 1)) }
  | .sliceType .. => return { v with nil := .zero, len := some 0 }
  | .arrayType _ n e => return { v with len := ← arraySize n, elem := some (← zeroVal e (fuel - 1)) }
  | .structType _ fields =>
    let fs ← (structFieldNames fields).mapM fun (n, ft) => do return (n, ← zeroVal ft (fuel - 1))
    return { v with fields := fs }
  | .ident _ n =>
    if n == "error" || n == "any" then return { v with nil := .zero }
    return { v with len := if n == "string" then some 0 else none, nonneg := true }
  -- A type of another package can be an interface.
  | _ => return { v with nil := .unknown }

/-- A value of the type that comes from code that the check does not read. -/
private def unknownVal (t : Option Expr) : W Val := do
  let some t := t | return {}
  let nil ← match ← structural t with
    | .star .. | .funcType .. | .interfaceType .. | .mapType .. => pure Nilness.unknown
    | .ident _ n => pure (if n == "error" || n == "any" then .unknown else .no)
    | .selector .. => pure .unknown
    | _ => pure .no
  let len ← match ← structural t with
    | .arrayType _ n _ => arraySize n
    | _ => pure none
  return { type := some t, nil, len }

/-- What is left of the facts about a value that a pointer may have changed. -/
private def degrade (v : Val) : W Val := do
  if v.nil == .zero then return { type := v.type, nil := .zero }
  unknownVal v.type

private def throughAlias (key : String) (v : Val) : W Val := do
  unless (← get).aliased.contains key do return v
  let u ← degrade v
  if (← get).aliasedNil.contains key && u.nil == .unknown then return { u with nil := .zero }
  return u

/-- The variable `name` with the value `v`, which a pointer may have changed. -/
private def throughShare (name : String) (v : Val) : W Val := do
  unless (← get).shared.contains name do return v
  let u ← degrade v
  if (← get).aliasedNil.contains "*" && u.nil == .unknown then return { u with nil := .zero }
  return u

private def markAliased (key : String) (value : Option Val := none) : W Unit :=
  modify fun w => { w with
    aliased := key :: w.aliased
    aliasedNil := if value.any (·.nil == .zero) then key :: w.aliasedNil else w.aliasedNil }

/-- `&e` gives a pointer that can change what `e` holds. -/
private def share (e : Expr) : W Unit := do
  match unparen e with
  | .ident _ n => modify fun w => { w with shared := n :: w.shared }
  | .selector _ _ f => markAliased f
  | .index .. => markAliased "[]"
  | _ => pure ()

private def bind (name : String) (v : Val) : W Unit := do
  if name == "_" then return
  -- The table's checks read the names of the locals from the translator.
  modifyThe TState fun s => { s with scopes := match s.scopes with
    | top :: rest => ({ go := name, lean := name, ty := .nil } :: top) :: rest
    | [] => [[{ go := name, lean := name, ty := .nil }]] }
  modify fun w => { w with locals := match w.locals with
    | top :: rest => ((name, v) :: top) :: rest
    | [] => [[(name, v)]] }

private def inScope {A : Type} (act : W A) : W A := do
  let scopes := (← getThe TState).scopes
  let depth := (← get).locals.length
  modifyThe TState fun s => { s with scopes := [] :: s.scopes }
  modify fun w => { w with locals := [] :: w.locals }
  let result ← act
  modifyThe TState fun s => { s with scopes }
  modify fun w => { w with locals := w.locals.drop (w.locals.length - depth) }
  return result

private def conditional {A : Type} (act : W A) : W A := do
  modify fun w => { w with branch := w.branch + 1 }
  let result ← act
  modify fun w => { w with branch := w.branch - 1 }
  return result

private def localVal (name : String) : W (Option Val) := do
  return (← get).locals.findSome? (·.lookup name)

private def version (name : String) : W Nat := do
  return ((← get).versions.lookup name).getD 0

/-- Give the variable `name` the value `v`. Under a condition, it may also
keep the value that it had. -/
private def assign (name : String) (v : Val) : W Unit := do
  let n ← version name
  modify fun w => { w with versions := (name, n + 1) :: w.versions }
  let branch := (← get).branch
  let merge := fun (old : Val) => if branch == 0 then { v with type := old.type.orElse fun _ => v.type }
    else old.join v
  if (← localVal name).isSome then
    let rec update : List (List (String × Val)) → List (List (String × Val))
      | [] => []
      | scope :: rest => match scope.lookup name with
        | some old => ((name, merge old) :: scope) :: rest
        | none => scope :: update rest
    modify fun w => { w with locals := update w.locals }
  else if let some old := (← get).globals.lookup name then
    modify fun w => { w with globals := (name, merge old) :: w.globals }

/-- A value that the check no longer follows, after other code got it. -/
private def forget (name : String) : W Unit := do
  let some v := (← localVal name).orElse fun _ => none | do
    if let some old := (← get).globals.lookup name then
      assign name { type := old.type, nil := old.nil.join .unknown }
  assign name { type := v.type, nil := v.nil.join .unknown }

/-- The names that the statement assigns as a whole. -/
private partial def assigned : Stmt → List String
  | .assign _ _ l _ => l.filterMap fun
    | .ident _ n => some n
    | _ => none
  | .incDec _ _ (.ident _ n) => [n]
  | .block _ ss => ss.flatMap assigned
  | .ifStmt _ i _ b e => (i.toList ++ e.toList).flatMap assigned ++ assigned b
  | .forStmt _ i _ p b => (i.toList ++ p.toList).flatMap assigned ++ assigned b
  | .range _ _ _ _ _ b => assigned b
  | .switchStmt _ i _ _ cs => i.toList.flatMap assigned ++ cs.flatMap fun (.mk _ _ b) => b.flatMap assigned
  | .typeSwitch _ i _ _ cs => i.toList.flatMap assigned ++ cs.flatMap fun (.mk _ _ b) => b.flatMap assigned
  | _ => []

/-- Whether the statement can leave the loop or function around it. -/
private partial def leaves : Stmt → Bool
  | .ret .. | .brk _ => true
  | .block _ ss => ss.any leaves
  | .ifStmt _ _ _ b e => leaves b || e.any leaves
  | .forStmt _ _ _ _ b | .range _ _ _ _ _ b => leaves b
  | .switchStmt _ _ _ _ cs | .typeSwitch _ _ _ _ cs => cs.any fun (.mk _ _ b) => b.any leaves
  | _ => false

private partial def hasReturn : Stmt → Bool
  | .ret .. => true
  | .block _ ss => ss.any hasReturn
  | .ifStmt _ _ _ b e => hasReturn b || e.any hasReturn
  | .forStmt _ _ _ _ b | .range _ _ _ _ _ b => hasReturn b
  | .switchStmt _ _ _ _ cs | .typeSwitch _ _ _ _ cs => cs.any fun (.mk _ _ b) => b.any hasReturn
  | _ => false

private def resultExprs (t : Expr) : List Expr :=
  match t with
  | .funcType _ _ (some rs) => rs.flatMap fun
    | .mk _ [] ty _ => [ty]
    | .mk _ names ty _ => names.map fun _ => ty
  | _ => []

private def paramExprs (t : Expr) : List (String × Expr) :=
  match t with
  | .funcType _ ps _ => fieldNames ps
  | _ => []

/-- The integer that `e` gives, when the package's constants decide it. -/
private def known (e : Expr) : W (Option Int) := constantInt e

mutual

/-- The value of `e`, after checking everything that it runs. -/
private partial def walk (e : Expr) : W Val := do
  let st ← getThe TState
  match e with
  | .paren _ a => walk a
  | .ident _ n =>
    if let some v ← localVal n then return ← throughShare n v
    if st.pkg.values.any (·.name == n) then return ← throughShare n (← global n)
    if st.pkg.funcs.any (fun f => f.name == n && f.recv.isNone) then return { func := some n, nil := .no }
    if n == "nil" then return { nil := .zero, len := some 0 }
    if n == "true" || n == "false" then return { type := some (named "bool"), nil := .no }
    if n == "iota" then return { type := some (named "int"), nil := .no, nonneg := true }
    return {}
  | .lit _ kind raw =>
    let v : Val := { nil := .no }
    match kind with
    | .int => return { v with type := some (named "int"), nonneg := true }
    | .float => return { v with type := some (named "float64") }
    | .string => return { v with type := some (named "string"), len := (Eval.stringLit? raw).map (·.utf8ByteSize) }
    | _ => return v
  | .funcLit .. => return { literal := some e, nil := .no }
  | .composite _ t elts => composite t elts
  | .keyValue _ _ v => walk v
  | .unary s op a =>
    if op == "&" then
      let v ← walk a
      share a
      let type := v.type.map fun t => Expr.star s t
      return { v with type, nil := .no }
    let v ← walk a
    if op == "<-" then hazard s "a channel receive can wait forever"
    return { type := v.type, nil := .no }
  | .binary s op a b =>
    let x ← walk a
    let y ← if op == "&&" || op == "||" then conditional (walk b) else walk b
    let type := x.type.orElse fun _ => y.type
    if op == "/" || op == "%" then
      unless (← isFloat x) || (← isFloat y) do
        unless (← known b : Option Int).any (· != 0) do hazard s "the divisor can be zero"
    if op == "<<" || op == ">>" then
      unless (← isUnsigned y) || (← known b : Option Int).any (0 ≤ ·) do hazard s "the shift count can be negative"
    if compareOps.contains op then
      if (op == "==" || op == "!=") && (← isInterface x) && (← isInterface y) then
        hazard s "comparing two interface values can panic"
      return { type := some (named "bool"), nil := .no }
    let nonneg := (op == "+" || op == "*") && x.nonneg && y.nonneg
    let len := if op == "+" then do some ((← x.len) + (← y.len)) else none
    return { type, nil := .no, nonneg, len }
  | .star s a =>
    let v ← walk a
    deref s v "reading through a pointer"
    let type ← match ← kindOf v with
      | some (.star _ t) => pure (some t)
      | _ => pure none
    if v.fields.isEmpty then unknownVal type else return { type, nil := .no, fields := v.fields }
  | .selector s obj name => selector s obj name
  | .index s obj key => index s obj key
  | .sliceExpr s obj lo hi =>
    let v ← walk obj
    let mut bounds := []
    for b in lo.toList ++ hi.toList do
      discard <| walk b
      bounds := bounds ++ [← known b]
    let low : Option Int ← match lo with
      | some l => known l
      | none => pure (some 0)
    let high : Option Int ← match hi with
      | some h => known h
      | none => pure (v.len.map Int.ofNat)
    unless lo.isNone && hi.isNone do
      let safe := match low, high, v.len with
        | some l, some h, some n => 0 ≤ l && l ≤ h && h ≤ n
        | _, _, _ => false
      unless safe do hazard s "the bounds of a slice expression can be out of range"
    let len := match low, high with
      | some l, some h => some (h - l).toNat
      | _, _ => none
    let type ← match ← kindOf v with
      | some (.arrayType sp _ t) => pure (some (Expr.sliceType sp t))
      | _ => pure v.type
    return { type, nil := .no, len, elem := v.elem }
  | .call s callee args spread => call s callee args spread
  | .typeAssert s obj _ =>
    discard <| walk obj
    hazard s "a type assertion with one result can panic"
  | _ => return {}

private partial def selector (s : Span) (obj : Expr) (name : String) : W Val := do
  let st ← getThe TState
  let receiver := match unparen obj with
    | .star _ a => a
    | a => a
  if let .ident _ n := receiver then
    if (← localVal n).isNone then
      -- A method expression, as `T.M` or `(*T).M`.
      if st.pkg.types.any (·.name == n) then return { func := some s!"{n}.{name}", nil := .no }
      if !st.pkg.values.any (·.name == n) &&
          ((st.pkg.imports.lookup st.file).getD []).any (·.1 == n) then
        return {}
  let v ← walk obj
  let mut type := v.type
  if let some (.star _ t) ← kindOf v then
    deref s v s!"reading '{name}' through a pointer"
    type := some t
  else if ← isInterface v then
    deref s v s!"reading '{name}' of an interface"
  if let some f := v.fields.lookup name then return ← throughAlias name f
  if let some (.ident _ n) := type then
    if st.pkg.funcs.any (·.name == s!"{n}.{name}") then
      shareReceiver s!"{n}.{name}" obj v
      return { func := some s!"{n}.{name}", recv := some v, nil := .no }
  if let some t := type then
    if let .structType _ fields ← structural t then
      if let some (_, ft) := (structFieldNames fields).find? (·.1 == name) then
        return ← unknownVal (some ft)
      assume s s!"'{name}' can come through an embedded pointer"
  return {}

/-- The value of `obj[key]`, after checking that the index cannot panic. -/
private partial def index (s : Span) (obj key : Expr) : W Val := do
  let st ← getThe TState
  -- An instantiation of a generic function.
  if let .ident _ n := unparen obj then
    if (← localVal n).isNone && st.pkg.funcs.any (·.name == n) then return { func := some n, nil := .no }
  let v ← walk obj
  let k ← walk key
  let mut kind ← kindOf v
  if let some (.star _ t) := kind then
    deref s v "indexing through a pointer"
    kind := some (← structural t)
  match kind with
  | some (.mapType _ keyType elemType) =>
    let keyKind ← structural keyType
    let hashable := match keyKind with
      | .ident _ n => n != "error" && n != "any"
      | .star .. => true
      | _ => false
    unless hashable || (key matches .lit ..) || (← known key : Option Int).isSome do
      hazard s "a map key of this type can be a value that cannot be hashed"
    -- A key that is missing gives the zero value.
    let zero ← zeroVal elemType
    throughAlias "[]" (match v.elem with
      | some x => x.join zero
      | none => zero)
  | some (.sliceType _ t) | some (.arrayType _ _ t) =>
    checkBounds s obj v key k
    match v.elem with
    | some x => throughAlias "[]" x
    | none => unknownVal (some t)
  | some (.ident _ "string") =>
    checkBounds s obj v key k
    return { type := some (named "byte"), nil := .no, nonneg := true }
  | _ => hazard s "an index into a value that tolean does not follow can panic"

private partial def checkBounds (s : Span) (obj : Expr) (v : Val) (key : Expr) (k : Val) : W Unit := do
  if let some i := (← known key : Option Int) then
    unless v.len.any (fun n => 0 ≤ i && i < n) do hazard s "the index can be out of range"
    return
  if k.bound.any (fun b => v.len.any (b ≤ ·)) then return
  -- `x[len(x)-1]`, where `x` has at least that many elements.
  if let (.binary _ "-" (.call _ (.ident _ "len") [x] false) back, .ident _ n) := (unparen key, unparen obj) then
    if let .ident _ m := unparen x then
      if m == n && (← known back : Option Int).any (fun b => 1 ≤ b && v.len.any fun n => b ≤ Int.ofNat n) then return
  if let (some (name, at_), .ident _ n) := (k.within, unparen obj) then
    if name == n && at_ == (← version n) then return
  if let some (.ident _ t) ← kindOf k then
    if (t == "byte" || t == "uint8") && v.len.any (256 ≤ ·) then return
  hazard s "the index can be out of range"

private partial def composite (t : Option Expr) (elts : List Expr) : W Val := do
  let kind ← t.mapM fun t => structural t
  let mut values := []
  let mut position := 0
  let mut length := 0
  for e in elts do
    match e with
    | .keyValue s k v =>
      let x ← element kind v
      match kind with
      | some (.mapType _ keyType _) =>
        discard <| element (some (.sliceType default keyType)) k
        let keyKind ← structural keyType
        let hashable := match keyKind with
          | .ident _ n => n != "error" && n != "any"
          | _ => false
        unless hashable || (k matches .lit ..) || (← known k : Option Int).isSome do
          hazard s "a map key of this type can be a value that cannot be hashed"
        values := values ++ [(none, x)]
      | some (.sliceType ..) | some (.arrayType ..) =>
        position := ((← known k : Option Int).map (·.toNat)).getD position + 1
        values := values ++ [(none, x)]
      | _ =>
        -- The key of a struct literal is the name of a field.
        match k with
        | .ident _ n => values := values ++ [(some n, x)]
        | k =>
          discard <| walk k
          values := values ++ [(none, x)]
    | e =>
      values := values ++ [(none, ← element kind e)]
      position := position + 1
    length := max length position
  let elem := match values.map (·.2) with
    | [] => none
    | x :: xs => some (xs.foldl Val.join x)
  let v : Val := { type := t, nil := .no }
  match kind with
  | some (.sliceType _ _) =>
    return { v with len := some length, elem }
  | some (.arrayType _ n et) =>
    let size ← arraySize n
    let zero ← zeroVal et
    let full := size == some values.length
    return { v with len := size, elem := some (match elem with
      | some x => if full then x else x.join zero
      | none => zero) }
  | some (.mapType ..) => return { v with elem }
  | some (.structType _ fields) =>
    let names := structFieldNames fields
    let fs ← names.zipIdx.mapM fun ((name, ft), i) => do
      let given := (values.find? (·.1 == some name)).map (·.2)
      let given := given.orElse fun _ => do
        let (none, x) ← values[i]? | none
        some x
      let value ← match given with
        | some x => pure { x with type := some ft }
        | none => zeroVal ft
      return (name, value)
    return { v with fields := fs }
  | _ => return v

/-- An element of a composite literal, which can leave out its type. -/
private partial def element (outer : Option Expr) (e : Expr) : W Val := do
  let inner := match outer with
    | some (.sliceType _ t) | some (.arrayType _ _ t) | some (.mapType _ _ t) => some t
    | _ => none
  match e with
  | .composite _ none elts =>
    match inner with
    | some (.star s t) =>
      let v ← composite (some t) elts
      return { v with type := some (.star s t) }
    | _ => composite inner elts
  | e =>
    let v ← walk e
    return { v with type := v.type.orElse fun _ => inner }

private partial def arguments (args : List Expr) : W (List Val) := args.mapM walk

/-- Code that the check does not read runs with `args`. It can change what a
pointer or a map among them holds. -/
private partial def external (s : Span) (reason : String) (args : List Expr) : W Val := do
  for a in args do
    let a := match unparen a with
      | .unary _ "&" x => x
      | x => x
    if let .ident _ n := a then forget n
    if let .funcLit _ _ body := a then
      for n in assigned body do forget n
  markAliased "[]"
  assume s reason
  return {}

private partial def call (s : Span) (callee : Expr) (args : List Expr) (spread : Bool) : W Val := do
  let st ← getThe TState
  match unparen callee with
  | .ident _ n =>
    if let some v ← localVal n then return ← apply s v args
    if st.pkg.values.any (·.name == n) then return ← apply s (← global n) args
    if st.pkg.funcs.any (fun f => f.name == n && f.recv.isNone) ||
        ((← get).deferred.lookup n).isSome then
      return ← invoke s n none args
    if st.pkg.types.any (·.name == n) then return ← convert s (named n) args
    if namedTypes.contains n then return ← convert s (named n) args
    builtinCall s n args spread
  | .funcLit _ type body => inline s type body args
  | .selector _ obj fn =>
    if let .ident _ q := unparen obj then
      if (← localVal q).isNone && !st.pkg.values.any (·.name == q) && !st.pkg.types.any (·.name == q) then
        if let some path := ((st.pkg.imports.lookup st.file).getD []).lookup q then
          return ← library s q path fn args
    method s obj fn args
  | .index _ f _ =>
    -- A generic function with a type argument, or an element that is a function.
    if let .ident _ n := unparen f then
      if st.pkg.funcs.any (·.name == n) then return ← invoke s n none args
    let v ← walk callee
    apply s v args
  | .star .. | .sliceType .. | .arrayType .. | .mapType .. | .funcType .. =>
    convert s (unparen callee) args
  | c =>
    let v ← walk c
    apply s v args

/-- A call of a function value. -/
private partial def apply (s : Span) (f : Val) (args : List Expr) : W Val := do
  if let some (.funcLit _ type body) := f.literal then return ← inline s type body args
  if let some n := f.func then return ← invoke s n f.recv args
  discard <| arguments args
  deref s f "calling a function value"
  external s "tolean does not follow this function value" args

/-- A method with a pointer receiver can assign all of a variable that is not
a struct, so its facts no longer hold. -/
private partial def shareReceiver (method : String) (obj : Expr) (v : Val) : W Unit := do
  let some f := (← getThe TState).pkg.funcs.find? (·.name == method) | return
  let some (_, t) := f.recv | return
  if f.pointerReceiver && !((← kindOf v) matches some (.star ..)) &&
      !((← structural (named t)) matches .structType ..) then
    share obj

private partial def method (s : Span) (obj : Expr) (fn : String) (args : List Expr) : W Val := do
  let st ← getThe TState
  -- A method expression takes its receiver first.
  let receiver := match unparen obj with
    | .star _ a => a
    | a => a
  if let .ident _ n := receiver then
    if (← localVal n).isNone && st.pkg.types.any (·.name == n) then
      let r :: rest := args | return ← external s s!"'{n}.{fn}' has no receiver here" args
      return ← invoke s s!"{n}.{fn}" (some (← walk r)) rest
  let v ← walk obj
  let mut type := v.type
  let mut pointer := false
  if let some (.star _ t) ← kindOf v then
    type := some t
    pointer := true
  if let some (.ident _ n) := type then
    if let some f := st.pkg.funcs.find? (·.name == s!"{n}.{fn}") then
      -- A value receiver reads through the pointer at once.
      if pointer && !f.pointerReceiver then deref s v s!"calling '{fn}'"
      let result ← invoke s f.name (some { v with type := some (named n) }) args (pointer := pointer)
      shareReceiver f.name obj v
      return result
    if ((← get).deferred.lookup s!"{n}.{fn}").isSome then return ← invoke s s!"{n}.{fn}" (some v) args
  if pointer || (← isInterface v) then deref s v s!"calling '{fn}'"
  if let some f := v.fields.lookup fn then return ← apply s f args
  discard <| arguments args
  external s s!"tolean does not know what the method '{fn}' does" (obj :: args)

private partial def library (s : Span) (q path fn : String) (args : List Expr) : W Val := do
  let st ← getThe TState
  let values ← arguments args
  if st.cfg.erasePackages.contains q then return {}
  let exits := [("os", ["Exit"]), ("syscall", ["Exit"]), ("runtime", ["Goexit"]),
    ("log", ["Fatal", "Fatalf", "Fatalln", "Panic", "Panicf", "Panicln"])]
  if (exits.lookup path).any (·.contains fn) then hazard s s!"{q}.{fn} stops the program"
  let call := s!"tolean does not know what {q}.{fn} does"
  if path == "regexp" && (fn == "MustCompile" || fn == "MustCompilePOSIX") then
    let [.lit _ .string raw] := args | return ← external s call args
    let some text := Eval.stringLit? raw | return ← external s call args
    let cs := text.toList
    if regexpBroken (cs.length + 1) 0 true cs then hazard s "regexp.MustCompile refuses this pattern"
    unless cs.length ≤ 1000 && regexpOK (cs.length + 1) 0 0 cs do
      assume s "tolean does not check this regular expression"
    return { nil := .no }
  if let some rule ← (dropRule q fn : TM _) then
    if rule == .repeatString then
      if let some n := args[1]? then
        if (← known n : Option Int).any (· < 0) then hazard s "strings.Repeat panics on a negative count"
    let printable ← if rule == .format then values.allM (fun v => do return v.literal.isNone && !(← isInterface v))
      else pure true
    if (← (safeCall rule args : TM _)) && printable then return ← libraryResult path fn
    return ← external s call args
  if startupCalls.any (fun (p, names) => p == path && names.contains fn) then
    return ← libraryResult path fn
  external s call args

private partial def libraryResult (path fn : String) : W Val := do
  let type := match path with
    | "math" => some (named "float64")
    | "errors" => some (named "error")
    | "fmt" => if fn == "Errorf" then some (named "error") else if fn.startsWith "S" then some (named "string") else none
    | "strings" => if ["ToUpper", "ToLower", "Replace", "ReplaceAll", "Join", "TrimSpace", "Repeat"].contains fn then
        some (named "string") else none
    | "strconv" => if ["Itoa", "Quote", "FormatInt", "FormatBool"].contains fn then some (named "string") else none
    | _ => none
  return { type, nil := .no }

private partial def convert (s : Span) (target : Expr) (args : List Expr) : W Val := do
  let [a] := args | discard <| arguments args; external s "this conversion is not known" args
  let v ← walk a
  let mut kind ← structural target
  if let .star _ t := kind then kind := ← structural t
  if let .arrayType _ n _ := kind then
    unless (← kindOf v) matches some (.arrayType ..) do
      let size ← arraySize n
      unless size.any (fun n => v.len.any (n ≤ ·)) do
        hazard s "a conversion of a slice to an array can panic"
  return { v with type := some target }

private partial def builtinCall (s : Span) (n : String) (args : List Expr) (spread : Bool) : W Val := do
  let int : Val := { type := some (named "int"), nil := .no, nonneg := true }
  match n, args with
  | "panic", _ =>
    discard <| arguments args
    hazard s "it calls panic"
  | "make", t :: sizes =>
    let mut len : Option Nat := some 0
    for (a, i) in sizes.zipIdx do
      let v ← walk a
      match (← known a : Option Int) with
      | some k =>
        if k < 0 || 2 ^ 48 ≤ k then hazard s "the size of make is out of range"
        if 2 ^ 24 ≤ k then assume s "this allocation is large"
        if i == 0 then len := some k.toNat
      | none =>
        if i == 0 then len := none
        unless v.nonneg do
          if (unparen a) matches .call .. then assume s "tolean does not follow the size of this make"
          else hazard s "the size of make can be negative"
    let v : Val := { type := some t, nil := .no }
    match ← structural t with
    | .sliceType _ e => return { v with len, elem := some (← zeroVal e) }
    | _ => return v
  | "new", [t] =>
    let .star _ type ← pure (Expr.star s t) | return {}
    let v ← zeroVal type
    return { type := some (Expr.star s type), nil := .no, fields := v.fields }
  | "append", dst :: rest =>
    let d ← walk dst
    let values ← arguments rest
    let len := if spread then none else d.len.map (· + rest.length)
    -- An empty slice has no element that the result could keep.
    let old := if d.len == some 0 then [] else d.elem.toList
    let elem := if spread || (old.isEmpty && d.len != some 0) then none else match old ++ values with
      | x :: xs => some (xs.foldl Val.join x)
      | [] => none
    return { type := d.type, nil := .no, len, elem }
  | "len", [a] | "cap", [a] =>
    let v ← walk a
    return { int with bound := none, len := none, within := none, literal := none, func := none, nonneg := true, elem := v.len.map fun _ => int }
  | _, _ =>
    let values ← arguments args
    if n == "copy" then markAliased "[]"
    if ["print", "println", "recover", "copy", "delete", "clear", "close", "min", "max", "complex",
        "real", "imag"].contains n then
      return { type := values.head?.bind (·.type), nil := .no }
    external s s!"tolean does not know the function '{n}'" args

/-- A call of the function or method `name` of the package. -/
private partial def invoke (s : Span) (name : String) (recv : Option Val) (args : List Expr)
    (pointer : Bool := false) : W Val := do
  let st ← getThe TState
  let values ← arguments args
  if let some skipped := (← get).deferred.lookup name then
    if skipped.any exitNames.contains then
      hazard s s!"'{name}' can panic or exit"
    return ← external s s!"tolean does not read all of '{name}'" args
  let some f := st.pkg.funcs.find? (·.name == name) | return ← external s s!"tolean does not find '{name}'" args
  if let some (_, depth) := (← get).running.find? (·.1 == name) then
    if depth == (← get).branch then hazard s s!"'{name}' calls itself without a condition"
    return ← external s s!"'{name}' is recursive" args
  if (← get).calls == 0 then return ← external s "there are too many calls to follow" args
  let file := st.file
  let scopes := st.scopes
  let saved ← get
  modifyThe TState fun t => { t with file := f.file, scopes := [[]] }
  modify fun w => { w with
    locals := [[]], returns := [], running := (name, w.branch) :: w.running, calls := w.calls - 1 }
  if let (some (r, t), some v) := (f.recv, recv) then
    let type := if f.pointerReceiver then Expr.star default (named t) else named t
    bind r { v with type := some type, nil := if pointer && f.pointerReceiver then v.nil else .no }
  for ((x, t), i) in f.params.zipIdx do
    let v ← match t with
      | .ellipsis sp et => pure { type := some (.sliceType sp et), nil := .no, len := some (values.length - i) : Val }
      | _ => match values[i]? with
        | some v => pure { v with type := some t }
        | none => unknownVal (some t)
    bind x v
  runStmt f.body
  let returned := (← get).returns
  modify fun w => { w with
    locals := saved.locals, returns := saved.returns, running := saved.running, branch := saved.branch }
  modifyThe TState fun t => { t with file, scopes }
  result returned f.results

private partial def result (returned : List Val) (types : List Expr) : W Val := do
  match returned, types with
  | v :: vs, [t] => return { vs.foldl Val.join v with type := some t }
  | _, [t] => unknownVal (some t)
  | _, _ => return {}

/-- A call of a function literal, which sees the locals around it. -/
private partial def inline (s : Span) (type : Expr) (body : Stmt) (args : List Expr) : W Val := do
  let values ← arguments args
  if (← get).calls == 0 then return ← external s "there are too many calls to follow" args
  let saved ← get
  modify fun w => { w with returns := [], calls := w.calls - 1 }
  inScope do
    for ((x, t), i) in (paramExprs type).zipIdx do
      bind x (← match values[i]? with
        | some v => pure { v with type := some t }
        | none => unknownVal (some t))
    runStmt body
  let returned := (← get).returns
  modify fun w => { w with returns := saved.returns, branch := saved.branch }
  result returned (resultExprs type)

/-- The value of the package variable `name`. Its first value is walked
when something first needs it, as Go orders initialization. -/
private partial def global (name : String) : W Val := do
  if let some v := (← get).globals.lookup name then return v
  let st ← getThe TState
  let some d := st.pkg.values.find? (·.name == name) | return {}
  -- A constant, or a variable without a value.
  modify fun w => { w with globals := (name, {}) :: w.globals }
  let file := st.file
  let scopes := st.scopes
  let saved ← get
  modifyThe TState fun t => { t with file := d.file, scopes := [[]] }
  modify fun w => { w with
    locals := [[]], branch := 0, running := [], returns := [], assumed := none,
    what := s!"the first value of the package-level variable '{name}'" }
  let value ← match d.value with
    | some e => do
      let v ← walk e
      -- One call gives several variables.
      let several := d.type.isNone && (e matches .call ..) &&
        st.pkg.values.any fun u => u.name != name && u.span.start.line == d.span.start.line &&
          u.span.start.col == d.span.start.col && u.value.isNone
      let v := if several then {} else v
      pure (match d.type with
        | some t => { v with type := some t }
        | none => v)
    | none => match d.type with
      | some t => do
        -- The other names of one call share its result.
        let shared := st.pkg.values.any fun u => u.file == d.file && u.value.isSome &&
          u.span.start.line == d.span.start.line && u.span.start.col == d.span.start.col
        if shared then unknownVal (some t) else zeroVal t
      | none => pure {}
  if let some note := (← get).assumed then
    let line := s!"-- tolean: assumes that the first value of the package-level variable '{name}' " ++
      s!"finishes normally ({note})"
    modify fun w => { w with notes := w.notes ++ [line] }
  modify fun w => { w with
    locals := saved.locals, branch := saved.branch, running := saved.running,
    returns := saved.returns, assumed := saved.assumed, what := saved.what,
    globals := (name, value) :: w.globals }
  modifyThe TState fun t => { t with file, scopes }
  return value

/-- Assign `v` to `target`, after checking that the write cannot panic. -/
private partial def store (target : Expr) (v : Val) : W Unit := do
  match unparen target with
  | .ident _ "_" => pure ()
  | .ident _ n =>
    if (← localVal n).isNone && (← getThe TState).pkg.values.any (·.name == n) then discard <| global n
    assign n v
  | .selector s obj name =>
    let x ← walk obj
    let pointer := (← kindOf x) matches some (.star ..)
    if pointer then deref s x s!"writing '{name}' through a pointer"
    if pointer || !(unparen obj matches .ident ..) then markAliased name v
    if let .ident _ n := unparen obj then
      let fields := x.fields.map fun (f, old) => (f, if f == name then v else old)
      let old := x.fields.lookup name
      unless old.isNone do assign n { x with fields }
  | .index s obj key =>
    let x ← walk obj
    let kind ← kindOf x
    if let some (.mapType ..) := kind then
      discard <| index s obj key
      match x.nil with
      | .no => pure ()
      | .zero => hazard s "a write into a nil map panics"
      | .unknown => assume s "tolean does not follow this map, which could be nil"
    else discard <| index s obj key
    if v.nil != .no || (← kindOf v) matches some (.sliceType ..) then markAliased "[]" v
    if let .ident _ n := unparen obj then
      assign n { x with elem := some (match x.elem with
        | some old => old.join v
        | none => v) }
  | .star s a =>
    let x ← walk a
    deref s x "writing through a pointer"
    for (f, _) in v.fields do markAliased f
    markAliased "[]"
    if v.nil == .zero then markAliased "*" v
    if let .ident _ n := unparen a then forget n
  | t => discard <| walk t

private partial def runStmts (ss : List Stmt) : W Unit := do
  for s in ss do runStmt s

private partial def runStmt (s : Stmt) : W Unit := do
  match s with
  | .block _ ss => inScope (runStmts ss)
  | .expr _ e => discard <| walk e
  | .assign sp op lhs rhs =>
    let commaOk := lhs.length == 2 && rhs.length == 1
    let values ← rhs.mapM fun r => match unparen r with
      | .typeAssert _ x _ => if commaOk then walk x else walk r
      | _ => walk r
    let several := lhs.length != rhs.length
    for (l, i) in lhs.zipIdx do
      let mut v := if several then {} else (values[i]?).getD {}
      if op != "=" && op != ":=" then
        let [r] := rhs | pure ()
        v ← walk (.binary sp (op.dropEnd 1).toString l r)
      if op == ":=" then
        let .ident _ n := l | pure ()
        if ((← get).locals.head?.bind (·.lookup n)).isSome then assign n v else bind n v
      else store l v
  | .incDec sp _ target =>
    discard <| walk target
    store target { type := some (named "int"), nil := .no }
    discard <| pure sp
  | .decl _ (.mk _ _ specs) =>
    for spec in specs do
      let .value _ names type values := spec | pure ()
      let vs ← arguments values
      for (n, i) in names.zipIdx do
        let v ← match vs[i]?, type with
          | some v, some t => pure { v with type := some t }
          | some v, none => pure (if names.length == vs.length then v else {})
          | none, some t => if vs.isEmpty then zeroVal t else unknownVal (some t)
          | none, none => pure {}
        bind n v
  | .ret _ results =>
    let vs ← arguments results
    if let [v] := vs then modify fun w => { w with returns := w.returns ++ [v] }
    else modify fun w => { w with returns := w.returns ++ [{}] }
  | .brk _ | .cont _ => pure ()
  | .ifStmt _ init cond body els =>
    inScope do
      if let some i := init then runStmt i
      discard <| walk cond
      conditional (runStmt body)
      if let some e := els then conditional (runStmt e)
    -- What follows a `return` under a condition runs under it too.
    if hasReturn s then modify fun w => { w with branch := w.branch + 1 }
  | .forStmt sp init cond post body => inScope do
    if let some i := init then runStmt i
    -- `for i := a; i < b; i++` with `a` and the step not negative.
    let mut counted := false
    if let (some (.assign _ ":=" [.ident _ i] [a]), some (.binary _ op (.ident _ j) stop), some step) :=
        (init, cond, post) then
      let up := match step with
        | .incDec _ "++" (.ident _ k) => k == i
        | .assign _ "+=" [.ident _ k] [d] => k == i && (d matches .lit _ .int _)
        | _ => false
      let start : Option Int ← known a
      if up && i == j && (op == "<" || op == "<=") && start.any (0 ≤ ·) && !(assigned body).contains i then
        let extra := if op == "<=" then 1 else 0
        let limit : Option Int ← known stop
        if let some b := limit then
          if b < 2 ^ 24 then
            counted := true
            assign i { type := some (named "int"), nil := .no, nonneg := true, bound := some (b.toNat + extra) }
        else if let .call _ (.ident _ "len") [x] false := unparen stop then
          if op == "<" then
            counted := true
            let v ← walk x
            let within ← match unparen x with
              | .ident _ t => do
                if (assigned body).contains t then pure none else pure (some (t, ← version t))
              | _ => pure none
            assign i { type := some (named "int"), nil := .no, nonneg := true, bound := v.len, within }
    unless counted do
      if let some c := cond then discard <| walk c
      let forever := match cond with
        | none => true
        | some (.ident _ "true") => true
        | _ => false
      let idents := stmtIdents body
      if forever && !leaves body && !idents.any ["panic", "Exit", "Fatal", "Fatalf"].contains then
        hazard sp "this loop does not end"
      assume sp "tolean cannot show that this loop ends"
    -- A later run of the body sees what an earlier one assigned.
    for n in assigned body do
      if !counted then forget n
    -- The second walk sees what the calls of the first one changed.
    conditional (runStmt body)
    conditional (runStmt body)
    if !counted then
      if let some p := post then conditional (runStmt p)
    if hasReturn body then modify fun w => { w with branch := w.branch + 1 }
  | .range sp op key value iterable body => inScope do
    let v ← walk iterable
    let mut kind ← kindOf v
    if let some (.star _ t) := kind then
      deref sp v "a range through a pointer"
      kind := some (← structural t)
    let int : Val := { type := some (named "int"), nil := .no, nonneg := true }
    let (k, x) ← match kind with
      | some (.sliceType _ t) | some (.arrayType _ _ t) => do
        let within ← match unparen iterable with
          | .ident _ n => do
            if (assigned body).contains n then pure none else pure (some (n, ← version n))
          | _ => pure none
        let element ← match v.elem with
          | some e => pure e
          | none => unknownVal (some t)
        pure ({ int with bound := v.len, within }, element)
      | some (.mapType _ kt vt) =>
        let element ← match v.elem with
          | some e => pure e
          | none => unknownVal (some vt)
        pure (← unknownVal (some kt), element)
      | some (.ident _ "string") => pure ({ int with bound := v.len }, { type := some (named "rune"), nil := .no })
      | some (.ident _ _) => do
        let limit : Option Int ← known iterable
        let short := limit.any (· < 2 ^ 24) || (unparen iterable matches .call _ (.ident _ "len") ..)
        unless short do assume sp "this loop can run very long"
        pure ({ int with bound := limit.map (·.toNat) }, {})
      | _ =>
        assume sp "tolean does not know what this loop ranges over"
        pure ({}, {})
    for (target, val) in [(key, k), (value, x)] do
      let some target := target | continue
      if op == some ":=" then
        let .ident _ n := target | continue
        bind n val
      else store target val
    for n in assigned body do
      let some old ← localVal n | pure ()
      if old.nil != .no then forget n
    -- The body of a range over an empty slice never runs.
    unless (kind matches some (.sliceType ..)) && v.len == some 0 do
      conditional (runStmt body)
      conditional (runStmt body)
    if hasReturn body then modify fun w => { w with branch := w.branch + 1 }
  | .switchStmt _ init tag _ clauses => do
    inScope do
      if let some i := init then runStmt i
      if let some t := tag then discard <| walk t
      for (.mk _ exprs body) in clauses do
        conditional <| inScope do
          discard <| arguments (exprs.getD [])
          runStmts body
    if hasReturn s then modify fun w => { w with branch := w.branch + 1 }
  | .typeSwitch _ init guard _ clauses => do
    inScope do
      if let some i := init then runStmt i
      let (name, subject) := match guard with
        | .assign _ ":=" [.ident _ n] [.typeAssert _ x none] => (some n, some x)
        | .expr _ (.typeAssert _ x none) => (none, some x)
        | _ => (none, none)
      if let some x := subject then discard <| walk x
      for (.mk _ _ body) in clauses do
        conditional <| inScope do
          if let some n := name then bind n {}
          runStmts body
    if hasReturn s then modify fun w => { w with branch := w.branch + 1 }
  | .deferStmt _ e => conditional (discard <| walk e)

end

/-- Walk the variables and `init` functions of the package. Gives the comment
lines for what the walk assumes, and refuses what can fail. `deferred` gives
the functions whose bodies the parser skipped, with the names in them. -/
private def checkInitialization (pkg : Pkg) (cfg : Config) (decls : List Decl)
    (deferred : List (String × List String))
    (skippedInits : List (String × Span × List String)) : Except String (List String) := do
  let reached := closure pkg cfg.roots
  let all : W Unit := do
    for v in pkg.values do
      if v.keyword != "var" then continue
      if v.name != "_" && reached.contains v.name then
        -- The translation of a variable that the roots reach keeps its panics.
        let before ← get
        let scopes := (← getThe TState).scopes
        let file := (← getThe TState).file
        tryCatch (discard <| global v.name) fun _ => do
          set { before with globals := (v.name, {}) :: before.globals }
          modifyThe TState fun t => { t with file, scopes }
      else if v.name == "_" then
        let some e := v.value | continue
        modifyThe TState fun t => { t with file := v.file, scopes := [[]] }
        modify fun w => { w with
          locals := [[]], branch := 0, running := [], returns := [], assumed := none
          what := "the first value of the package-level variable '_'" }
        discard <| walk e
        if let some note := (← get).assumed then
          modify fun w => { w with notes := w.notes ++
            [s!"-- tolean: assumes that the first value of the package-level variable '_' finishes normally ({note})"] }
      else discard <| global v.name
    -- The parser skipped these bodies, so only their names are known.
    for (file, span, names) in skippedInits do
      modifyThe TState fun t => { t with file }
      modify fun w => { w with assumed := none, what := "this 'init' function" }
      if names.any exitNames.contains then hazard span "it can panic or exit"
      assume span "tolean does not read all of its body"
      if let some note := (← get).assumed then
        let line := s!"-- tolean: assumes that the 'init' function at {file}:{span.start.line}:{span.start.col} " ++
          s!"finishes normally ({note})"
        modify fun w => { w with notes := w.notes ++ [line] }
    for f in pkg.funcs do
      unless f.name == "init" && f.recv.isNone do continue
      modifyThe TState fun t => { t with file := f.file, scopes := [[]] }
      modify fun w => { w with
        locals := [[]], branch := 0, running := [], returns := [], assumed := none
        what := "this 'init' function" }
      runStmt f.body
      if let some note := (← get).assumed then
        let line := s!"-- tolean: assumes that the 'init' function at {f.file}:{f.span.start.line}:{f.span.start.col} " ++
          s!"finishes normally ({note})"
        modify fun w => { w with notes := w.notes ++ [line] }
  let prog := Eval.program decls
  let start : TState := {
    pkg, cfg
    goConsts := Eval.constEnv (Eval.packageConsts prog.names prog.types [] decls)
    goNames := prog.names
    goTypes := prog.types }
  let ((_, walked), _) ← (all.run { deferred }).run start
  return walked.notes

def translatePkg (pkg : Pkg) (cfg : Config) (ns : String) (sources : List String)
    (idents : List String := []) (decls : List Decl := []) : Except String String := do
  let reached := closure pkg cfg.roots
  for r in cfg.roots do
    if !(pkg.funcs.any (·.name == r)) then throw s!"no function '{r}' in the package"
  let values := pkg.values.filter fun v => reached.contains v.name
  let funcs := pkg.funcs.filter fun f => reached.contains f.name
  let pure := Pure.translateFuncs decls (pureOrder pkg cfg)
  -- A proved function that returns an erased struct by value still has
  -- that structure in its signature. Its declaration must accompany it.
  let kept := funcs.filterMap fun f => match f.results with
    | [.ident _ t] => if pure.any (·.2.name == f.name) then some t else none
    | _ => none
  let types := pkg.types.filter fun t => reached.contains t.name &&
    (!cfg.eraseTypes.contains t.name || (kept.contains t.name && (t.type matches .structType ..)))
  -- A method `T.M` is the definition `T.M`, so on a struct type its name has the
  -- same limit as the name of a field.
  for f in funcs do
    let some (_, t) := f.recv | continue
    let m := f.name.drop (t.length + 1) |>.toString
    if tolean.IR.structureNames.contains m && types.any (fun td => td.name == t && td.type matches .structType ..) then
      throw s!"{f.file}:{f.span.start.line}:{f.span.start.col}: a method of a struct type cannot have the name '{m}', which Lean declares for every structure; choose another name"
  let effectful := findEffectful pkg reached
  let typeOrder := topoOrder (types.map (·.name)) (declDeps pkg)
  let funcOrder := funcOrderOf pkg cfg
  -- A function that can panic returns an `Except`. Those that the proved
  -- path writes so, then each function here that calls one, until none is
  -- added.
  let grow := fun (start : List String) => Id.run do
    let mut panicking := start
    for _ in funcs do
      for f in funcs do
        if !panicking.contains f.name && !(pure.any (·.2.name == f.name)) &&
            f.idents.any (fun n => panicking.any fun g => g == n || g.endsWith ("." ++ n)) then
          panicking := panicking ++ [f.name]
    return panicking
  let panicking := grow (pure.filter (·.2.panics) |>.map (·.2.name))
  let (components, _) ← parseNamespace ns
  let capturedWith := fun methods => capturedModelNames pkg cfg components [components] (some methods)
  let captured := capturedWith []
  -- When the proved path passes the package-level variables that change, a
  -- function that it leaves out may not use one, or call a function that does.
  -- When it leaves out every function that uses them, the string translation
  -- keeps them as before.
  let prog := Eval.program decls
  let threaded := pure.any fun r => prog.stateful.contains r.2.name
  -- The output writes any other package-level variable as a definition with
  -- its first value. That is the variable's value only if no code of the
  -- package changes it after its initializer has run. An `init` function
  -- runs before any other function (Go specification, "Package
  -- initialization"), and a function that the roots do not reach can run
  -- before a root does, so their writes count as well.
  for v in values do
    if v.keyword != "var" then continue
    let at_ := s!"{v.file}:{v.span.start.line}:{v.span.start.col}"
    -- The rule after this loop covers the writers of a variable that the
    -- proved path passes as a parameter.
    let passed := prog.vars.any (·.1 == v.name)
    if let some w := pkg.funcs.find? fun f => !(passed && prog.writers.contains f.name) &&
        (Eval.Stmt.writes f.body).contains v.name && f.references.contains v.name then
      throw s!"{at_}: '{w.name}' may assign the package-level variable '{v.name}' or take its address, and the output would read its first value"
    if let some w := pkg.values.find? fun u =>
        ((u.value.map Eval.Expr.writes).getD []).contains v.name ||
          (passed && (valueRefs u).any prog.writers.contains) then
      throw s!"{at_}: the first value of '{w.name}' may assign the package-level variable '{v.name}' or take its address, and the output would read its first value"
    -- A slice, a map or a pointer can change through another name, which
    -- `Stmt.writes` does not see. The translation checks each reached
    -- function for such a write, so every declaration that can get the
    -- variable's value must be reached, and `init` never is.
    unless holdsNoReference pkg v do
      let sharers := sharersOf pkg v.name
      if let some w := pkg.funcs.find? fun f =>
          (f.name == "init" || !reached.contains f.name) && sharers.contains f.name then
        throw s!"{at_}: '{w.name}' can get the value of the package-level variable '{v.name}' and change it through another name, and the roots do not reach it"
      if let some w := pkg.values.find? fun u => !reached.contains u.name && sharers.contains u.name then
        throw s!"{at_}: the variable '{w.name}' can share the value of '{v.name}', and the roots do not reach it"
  -- Every function that assigns one of these variables must be on the proved
  -- path when a reached function uses one; otherwise the output would read
  -- the variable as its initial value.
  let users := funcs.filter fun f =>
    f.idents.any fun n => prog.vars.any (·.1 == n) || prog.stateful.contains n
  if !users.isEmpty then
    for w in prog.writers do
      if pure.any (·.2.name == w) then continue
      let known := pure.map (·.2)
      let reason := match Pure.findFunc decls w with
        | none => "it is not a function the proved path can find"
        | some d =>
          if !funcs.any (·.name == w) then s!"it is not reached from the roots; add --root {w}"
          else match Pure.translateFunc ⟨prog, known⟩ d with
            | .error e => s!"the proved path refuses it: {e}"
            | .ok _ => "it calls a function that the proved path refuses"
      let what := match (users.find? (!prog.writers.contains ·.name)).orElse fun _ => users.find? (·.name != w),
          users.find? (·.name == w) with
        | some u, _ => some (u, s!"'{u.name}' uses a package-level variable that '{w}' assigns")
        | none, some u => some (u, s!"'{w}' assigns a package-level variable")
        | none, none => none
      if let some (u, what) := what then
        throw s!"{u.file}:{u.span.start.line}:{u.span.start.col}: {what}, and every function that assigns one must be on the proved path, but {reason}"
  for f in funcs do
    if threaded && !(pure.any (·.2.name == f.name)) &&
        f.idents.any (fun n => prog.vars.any (·.1 == n) || prog.stateful.contains n) then
      throw s!"{f.file}:{f.span.start.line}:{f.span.start.col}: '{f.name}' uses a package-level variable that changes, and only the proved path models those; the proved path refuses it"
  -- A function or a value of the package with one of these names would hide the
  -- one that the output of the functions below uses.
  if funcs.any fun f => !pure.any (·.2.name == f.name) then
    for (file, name, span) in funcs.map (fun f => (f.file, f.name, f.span)) ++
        values.map (fun v => (v.file, v.name, v.span)) do
      if outputNames.contains name then
        throw s!"{file}:{span.start.line}:{span.start.col}: the output uses the name '{name}', so a package-level '{name}' is not supported here"
  -- A declaration with a full name of the model cannot be in one environment
  -- with it, and no form of a reference helps.
  for d in declaredNames pkg cfg components (some []) do
    if modelDeclarations.contains d then
      throw s!"the output would declare '{".".intercalate d}', which the model of tolean declares; use another namespace"
  let run : TM String := do
    let names : tolean.IR.Names :=
      { clashes := (Eval.program decls).names ++ (← get).captured }
    -- Functions and variables first, so the interface methods they call are
    -- known. Each comes after those that it uses. Go initializes the
    -- variables in the order of their dependencies (Go specification,
    -- "Package initialization"). No first value here has an effect, so any
    -- order that respects the dependencies gives the same values.
    let needs := valueNeeds pkg reached
    let ordered := values.map (·.name) ++ funcOrder
    let mut texts := #[]
    let mut pending := values
    for next in (funcOrder.map some ++ [none] : List (Option String)) do
      for _ in values do
        for v in pending do
          let { written, .. } ← get
          if ((needs.lookup v.name).getD []).all fun d => !ordered.contains d || written.contains d then
            texts := texts.push (← transValue v (prog.consts.lookup v.name))
            modify fun st => { st with written := v.name :: st.written }
        let { written, .. } ← get
        let rest := pending.filter (!written.contains ·.name)
        if rest.length == pending.length then break
        pending := rest
      let some n := next | continue
      let some f := funcs.find? (·.name == n) | continue
      match pure.find? (·.2.name == n) with
      | some (d, _) =>
        -- A local with the name of a type of the package would capture the
        -- type, and the functions in the type's namespace.
        let captured := f.declares.any fun x => pkg.types.any (·.name == x)
        let names := { names with clashes := names.clashes ++ f.declares.filter shadowable.contains }
        texts := texts.push (methodMark pkg f ++ tolean.IR.Decl.print
          (if captured then { names with namespacePrefix := s!"_root_.{ns}." } else names) d)
      | none =>
        let text ← tryCatch (transFunc f) fun e => do
          -- The string translation may refuse the same function for a reason that
          -- says less, such as a conversion that only the proved path has.
          let some d := Pure.findFunc decls n | throw e
          match Pure.translateFunc ⟨prog, pure.map (·.2)⟩ d with
          | .error why => if why.endsWith Pure.orderRefusal then throw s!"{f.file}:{why}" else throw e
          | .ok _ => throw e
        texts := texts.push text
      modify fun st => { st with written := n :: st.written }
    for v in pending do
      texts := texts.push (← transValue v (prog.consts.lookup v.name))
    let mut typeTexts := #[]
    for n in typeOrder do
      let some td := types.find? (·.name == n) | continue
      typeTexts := typeTexts.push (← transType td)
    let header := s!"-- Generated by tolean from {", ".intercalate sources}. Do not edit.\n" ++
      "import tolean.Go.Spec.Basic\n\nset_option linter.unusedVariables false\n\n" ++
      s!"namespace {ns}\n\n{openModel (← get).captured}\n\n"
    let code := "\n\n".intercalate (typeTexts.toList ++ texts.toList)
    return header ++ code ++ s!"\n\nend {ns}\n"
  let stateVar := ("State" :: (List.range 1000).map (s!"State{· + 1}")).find? (!idents.contains ·)
  let init : TState := {
    pkg, ns, cfg, effectful, panicking, captured
    goConsts := Eval.constEnv (Eval.packageConsts prog.names prog.types [] decls)
    goNames := prog.names
    goTypes := prog.types
    updating := findUpdating pkg
    mutating := findMutating pkg
    keepsNone := findKeepsNone pkg
    appending := findAppending pkg
    stateVar := stateVar.getD "State" }
  let (text, final) ← run.run init
  -- A struct that stands for an interface needs every method that the code
  -- calls, and a later function can call more of them.
  -- A function that indexes a slice can panic, and so can its callers.
  -- A method of an interface that the output declares can capture a name.
  let captured := capturedWith final.methods
  if !final.adapts && final.indexes.isEmpty && captured == init.captured then return text
  let methods := if final.adapts then final.methods else []
  let panicking := grow (panicking ++ final.indexes.eraseDups)
  return (← run.run { init with methods, panicking, captured }).1

/-- The names that Go declares outside every package. -/
def predeclared : List String :=
  ["any", "bool", "byte", "comparable", "complex64", "complex128", "error", "float32", "float64",
   "int", "int8", "int16", "int32", "int64", "rune", "string", "uint", "uint8", "uint16", "uint32",
   "uint64", "uintptr", "true", "false", "iota", "nil", "append", "cap", "clear", "close", "complex",
   "copy", "delete", "imag", "len", "make", "max", "min", "new", "panic", "print", "println", "real",
   "recover"]

/-- Translate the Go files `files` (path and source) of one package. -/
def translate (files : List (String × String)) (cfg : Config) (ns : String) : Except String String := do
  let (_, ns) ← parseNamespace ns
  let cfg := cfg.goNames
  let mut parsed := []
  let mut deferred := []
  for (path, src) in files do
    let tokens ← (lexGo src).mapError (·.render path)
    match Parse.parseFile.run { tokens, deferred := some [] } with
    | .ok f st =>
      parsed := parsed ++ [(path, f)]
      deferred := deferred ++ (st.deferred.getD []).map (path, ·)
    | .error e _ => throw (e.render path)
  let all ← readPkg parsed
  let reached := closure all cfg.roots
  -- The proved path does not see a generic function, so it would take a call to
  -- one named `len` as a call to the built-in function.
  let generic := (deferred.filter fun (_, d) => !d.typeParams.isEmpty &&
    !predeclared.contains d.name && !(all.types.any (·.name == "any"))).map fun (_, d) => (d.name, d.typeParams)
  for (path, d) in deferred do
    let initializes := all.values.any fun v =>
      reached.contains v.name && (v.value.map exprIdents |>.getD []).contains d.name
    if reached.contains d.name && (initializes || (generic.lookup d.name).isNone) then throw (d.error.render path)
    -- The output of the reached functions would keep the initial value of a
    -- variable that the function left out might assign.
    -- A write can hide in a function literal or a `range` header, so any
    -- mention of the variable counts.
    let mentioned := d.skipped ++
      (all.funcs.filter (·.name == d.name)).flatMap (stmtIdents ·.body)
    if all.values.any fun v => v.keyword == "var" && reached.contains v.name && mentioned.contains v.name then
      throw (d.error.render path)
  let names := deferred.map (·.2.name)
  -- The proved path does not know type parameters, so `parsed` leaves these out.
  let refused := (deferred.filter fun (_, d) => d.typeParams.isEmpty || (generic.lookup d.name).isNone).map (·.2.name)
  let pkg := { all with funcs := (all.funcs.filter (!refused.contains ·.name)).map fun f =>
    { f with typeParams := (generic.lookup f.name).getD [] } }
  parsed := parsed.map fun (path, f) => (path, { f with decls := f.decls.filter fun
    | .func _ recv n .. =>
      let owner := match recv with
        | some [.mk _ _ ty _] => ((typeNameOf ty).map (· ++ ".")).getD ""
        | _ => ""
      !names.contains (owner ++ n)
    | _ => true })
  -- Every identifier in the package, so the state type parameter avoids them.
  let idents := files.flatMap fun (_, src) => match lexGo src with
    | .ok tokens => tokens.toList.filterMap fun (t : Token) => match t.kind with
      | .ident name => some name
      | _ => none
    | .error _ => []
  -- The proved path reads the pointers in the owner form.
  let decls := Pointers.lower (parsed.flatMap (·.2.decls))
  let text ← translatePkg pkg cfg ns (files.map (·.1)) idents decls
  -- After the translation, whose errors say more.
  let skipped := (deferred.map (·.2)).filter (fun d => refused.contains d.name)
  let inits := deferred.filter (·.2.name == "init")
  let notes ← checkInitialization all cfg decls (skipped.map fun d => (d.name, d.skipped))
    (inits.map fun (path, d) => (path, d.error.span, d.skipped))
  -- The notes follow the first line, which says where the output comes from.
  let (first, rest) := match text.splitOn "\n" with
    | first :: rest => (first, rest)
    | [] => (text, [])
  return "\n".intercalate (first :: notes ++ rest)

/-- The exported top-level functions of a package: the default roots. -/
def exportedFunctions (files : List (String × String)) : Except String (List String) := do
  let parsed ← files.mapM fun (path, src) =>
    match parseGo src with
    | .ok f => .ok (path, f)
    | .error e => .error (e.render path)
  let pkg ← readPkg parsed
  return pkg.funcs.filterMap fun f =>
    if !f.name.contains '.' && (f.name.front.isUpper) then some f.name else none

end tolean.Go.Translate
