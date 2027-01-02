import tolean.Go.Proof.LoopFrame
import tolean.Go.Proof.Bound

/-!
The translation of a package's pure functions means what the functions mean.

`translate_sound` states it for `translateFuncs`: when a function of the
output returns a value for a call, or throws, the interpreter returns the
same value for the same call of the source's function, or panics with the
same panic. It holds for every package, every order,
every input and every amount of fuel. The translator never fails as a whole,
because it leaves out each function that it refuses, so the theorem needs no
hypothesis about it.

The theorem is about the IR, so a package still trusts the printer: the
printed Lean computes what the IR's evaluator gives, and the evaluator gives
a value where the printed Lean does. It also trusts the parser, which
`tests/go/check` tests against `go/parser`.
-/
namespace tolean.Go.Proof

open tolean.Go tolean.Go.Syntax tolean.Go.Pure
open tolean.Go.Eval (Val Outcome)

/-! ### Functions -/

theorem paramList_names {ctx : Ctx} :
    ∀ {fields : List Field} {ps : List (String × Ty)}, paramList ctx fields = some ps →
      ps.map (·.1) = Eval.paramNames fields
  | [], ps, h => by
    simp only [paramList, Option.some.injEq] at h
    subst h
    simp [Eval.paramNames]
  | .mk sp [] te tag :: rest, ps, h => by
    simp only [paramList] at h
    cases ht : resolveType ctx te with
    | none => simp [ht] at h
    | some t =>
      cases hr : paramList ctx rest with
      | none => simp [ht, hr] at h
      | some ps' =>
        simp only [ht, hr, Option.bind_eq_bind, Option.bind_some] at h
        change some _ = some ps at h
        simp only [Option.some.injEq] at h
        subst h
        have := paramList_names hr
        simp only [Eval.paramNames] at this ⊢
        simp [this]
  | .mk sp (n :: names) te tag :: rest, ps, h => by
    simp only [paramList] at h
    cases ht : resolveType ctx te with
    | none => simp [ht] at h
    | some t =>
      cases hr : paramList ctx rest with
      | none => simp [ht, hr] at h
      | some ps' =>
        simp only [ht, hr, Option.bind_eq_bind, Option.bind_some] at h
        change some _ = some ps at h
        simp only [Option.some.injEq] at h
        subst h
        have := paramList_names hr
        simp only [Eval.paramNames] at this ⊢
        simp [this, Function.comp_def]

theorem stateParams_names {ctx : Ctx} :
    ∀ {vs : List (String × Option Expr × Val)} {st : List (String × Ty)},
      stateParams ctx vs = some st → st.map (·.1) = vs.map (·.1)
  | [], st, h => by simp only [stateParams, Option.some.injEq] at h; subst h; rfl
  | (x, te, v) :: rest, st, h => by
    simp only [stateParams] at h
    obtain ⟨t, -, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨st', hr, h⟩ := Option.bind_eq_some_iff.mp h
    have h : _ = st := Option.some.inj h
    subst h
    simp [stateParams_names hr]

/-- The function that `Eval.funcOf` gives for a declaration, with the
program's state. -/
abbrev funcOfP (p : Eval.Program) : Decl → Option (String × List String × Stmt) :=
  Eval.funcOf (p.vars.map (·.1)) p.stateful p.writers p.arities

/-- What `funcShape` gives is what `Eval.funcOf` gives. -/
theorem funcShape_ok {ctx : Ctx} {sp : Span} {name : String} {params : List Field}
    {results : Option (List Field)}
    {bsp : Span} {body : List Stmt} {ps : List (String × Ty)} {result : Ty} {ss : List Stmt}
    (h : funcShape ctx sp name params results bsp body = .ok (ps, result, ss))
    (hn : (name == "init" || name == "_") = false) :
    ∃ bsp', funcOfP ctx.program (.func sp none name params results (.block bsp body)) =
      some (name, ps.map (·.1), .block bsp' ss) := by
  unfold funcShape at h
  cases hps : paramList ctx params with
  | none => simp [hps] at h <;> exact absurd h reject_ne_ok
  | some ps₀ =>
  cases hrs : resultList ctx (results.getD []) with
  | none => simp [hps, hrs] at h <;> exact absurd h reject_ne_ok
  | some rs =>
  simp only [hps, hrs] at h
  cases hst : ctx.program.stateful.contains name
  · rw [hst] at h
    simp only [Bool.not_false, ↓reduceIte] at h
    tm_simp at h
    obtain ⟨-, rfl, -, rfl⟩ := h
    refine ⟨bsp, ?_⟩
    have hst' : name ∉ ctx.program.stateful := by simpa using hst
    simp [funcOfP, Eval.funcOf, hn, hst', paramList_names hps, Eval.withResults]
  · rw [hst] at h
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    split at h
    · exact absurd h reject_ne_ok
    next hsh =>
      split at h
      rotate_left
      · exact absurd h reject_ne_ok
      next hco =>
      cases hsp : stateParams ctx ctx.program.vars with
      | none => simp [hsp] at h <;> exact absurd h reject_ne_ok
      | some st =>
      simp only [hsp] at h
      tm_simp at h
      obtain ⟨-, h⟩ := h
      split at h
      · next bsp' ss' hb =>
        tm_simp at h
        obtain ⟨rfl, -, rfl⟩ := h
        refine ⟨bsp', ?_⟩
        have hst' : name ∈ ctx.program.stateful := by simpa using hst
        have hsh' := hsh
        simp only [Bool.not_eq_true] at hsh'
        have hco' : Eval.Stmt.callsOK ctx.program.writers (.block bsp body) = true := by
          simpa using hco
        simp only [funcOfP, Eval.funcOf, hn, hst, hsh', hco', Bool.not_true, Bool.or_false,
          Bool.false_eq_true, ↓reduceIte, hb, Option.some.injEq, Prod.mk.injEq, true_and, and_true]
        simp [stateParams_names hsp, paramList_names hps]
        all_goals simpa using hsh'
      · exact absurd h reject_ne_ok

/-- What `translateFunc` gives for a function that it accepts. -/
theorem translateFunc_ok {ctx : Ctx} {d : Decl} {decl : IR.Decl} {sig : FnSig}
    (h : translateFunc ctx d = .ok (decl, sig)) :
    ∃ name bsp ss, ∃ (ps : List (String × Ty)) (result : Ty) (monadic : Bool)
      (ret : IR.Ty) (b : IR.Body),
      funcOfP ctx.program d = some (name, ps.map (·.1), .block bsp ss) ∧
      (∃ sp params results body, d = .func sp none name params results body) ∧
      decl = .function name (ps.map fun (n, t) => (n, t.lean)) ret b ∧
      sig.name = name ∧
      translateTop ctx (ps.map fun (n, t) => Local.mk n t) result monadic ss = .ok b := by
  unfold translateFunc at h
  split at h
  · next sp name params rt bsp body =>
    tm_simp at h
    obtain ⟨hok, ⟨ps, result, ss⟩, hsh, -, -, -, b, hb, h⟩ := h
    have hn : (name == "init" || name == "_") = false := by
      have hi : name ≠ "init" := by rintro rfl; exact absurd hok (by decide)
      have hu : name ≠ "_" := by rintro rfl; exact absurd hok (by decide)
      simp [hi, hu]
    obtain ⟨bsp', hf⟩ := funcShape_ok hsh hn
    rcases h with ⟨-, h⟩ | ⟨-, -, b', hb', h⟩
    · simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨name, bsp', ss, ps, result, false, _, b, hf, ⟨_, _, _, _, rfl⟩, rfl, rfl, hb⟩
    · simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨name, bsp', ss, ps, result, true, _, b', hf, ⟨_, _, _, _, rfl⟩, rfl, rfl, hb'⟩
  · exact absurd h reject_ne_ok
  · exact absurd h throw_ne_ok

/-- The function that a search of the declarations `ds` finds is the one that
a call finds among their functions. -/
theorem find_lookup {V S W : List String} {A : List (String × Nat)} :
    ∀ {ds : List Decl} {name : String} {d : Decl} {x : List String × Stmt},
      ds.find? (fun
        | .func _ none n .. => n == name && !(n == "init" || n == "_")
        | _ => false) = some d → Eval.funcOf V S W A d = some (name, x) →
      (ds.filterMap (Eval.funcOf V S W A)).lookup name = some x
  | [], _, _, _, h, _ => by simp at h
  | d' :: ds, name, d, x, h, hd => by
    simp only [List.find?_cons] at h
    simp only [List.filterMap_cons]
    split at h
    · simp only [Option.some.injEq] at h
      subst h
      simp [hd]
    · next hne =>
      have ih := find_lookup (V := V) (S := S) (W := W) (A := A) (ds := ds) h hd
      cases hf : Eval.funcOf V S W A d' with
      | none => simpa using ih
      | some y =>
        obtain ⟨n', y'⟩ := y
        have hn' : n' ≠ name := by
          intro heq; subst heq
          cases d' with
          | gen _ => simp [Eval.funcOf] at hf
          | func _ r n _ _ _ =>
            cases r with
            | some _ => simp [Eval.funcOf] at hf
            | none =>
              simp only [Eval.funcOf] at hf
              split at hf
              · simp at hf
              · split at hf <;> (try split at hf) <;> simp_all
        have : (name == n') = false := by simpa using Ne.symm hn'
        simp [List.lookup, this, ih]

/-- The function that `findFunc` finds is the one that a call finds. -/
theorem findFunc_lookup {decls : List Decl} {name : String} {d : Decl}
    {x : List String × Stmt} (h : findFunc decls name = some d)
    (hd : funcOfP (Eval.program decls) d = some (name, x)) :
    (Eval.program decls).funcs.lookup name = some x :=
  find_lookup h hd

/-! ### The output's functions -/

theorem lookup_functions {key : DeclRef} {x : List String × IR.Body} :
    ∀ {decls : List IR.Decl}, (IR.functions decls).lookup key = some x →
      ∃ name params ret body, IR.Decl.function name params ret body ∈ decls ∧
        key = ⟨"", name⟩ ∧ x = (params.map (·.1), body)
  | [], h => by simp [IR.functions] at h
  | d :: ds, h => by
    cases d with
    | function name params ret body =>
      simp only [IR.functions, List.filterMap_cons, List.lookup] at h
      split at h
      · next hk =>
        simp only [Option.some.injEq] at h
        exact ⟨name, params, ret, body, List.mem_cons_self .., by cases key; simpa using hk, h.symm⟩
      · obtain ⟨n, ps, r, b, hm, hk, hx⟩ := lookup_functions (decls := ds) h
        exact ⟨n, ps, r, b, List.mem_cons_of_mem _ hm, hk, hx⟩
    | _ =>
      simp only [IR.functions, List.filterMap_cons] at h
      obtain ⟨n, ps, r, b, hm, hk, hx⟩ := lookup_functions (decls := ds) h
      exact ⟨n, ps, r, b, List.mem_cons_of_mem _ hm, hk, hx⟩

/-- Each function of the output is the translation of the function that a
call of its name finds. -/
def Accepted (decls : List Decl) (out : List (IR.Decl × FnSig)) : Prop :=
  ∀ r ∈ out, ∃ d ks, findFunc decls r.2.name = some d ∧
    translateFunc ⟨Eval.program decls, ks⟩ d = .ok r

theorem translateFuncsFrom_accepted (decls : List Decl) :
    ∀ (order : List String) (acc : List (IR.Decl × FnSig)), Accepted decls acc →
      Accepted decls (translateFuncsFrom decls (Eval.program decls) order acc)
  | [], acc, h => by simpa [translateFuncsFrom] using h
  | n :: ns, acc, h => by
    simp only [translateFuncsFrom]
    split
    · exact translateFuncsFrom_accepted decls ns acc h
    · split
      · exact translateFuncsFrom_accepted decls ns acc h
      · next d hd =>
        split
        · exact translateFuncsFrom_accepted decls ns acc h
        split
        · next r hr =>
          split
          · next hn =>
            refine translateFuncsFrom_accepted decls ns _ fun q hq => ?_
            rcases List.mem_append.mp hq with hq | hq
            · exact h q hq
            · simp only [List.mem_singleton] at hq
              subst hq
              have : q.2.name = n := by simpa using hn
              exact ⟨d, _, this ▸ hd, hr⟩
          · exact translateFuncsFrom_accepted decls ns acc h
        · exact translateFuncsFrom_accepted decls ns acc h

/-! ### Calls -/

theorem lookup_isSome (l : Eval.Env) (n : String) : (l.lookup n).isSome = (l.map (·.1)).contains n := by
  induction l with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨k, w⟩ := p
    by_cases hk : n = k
    · subst hk; simp [List.lookup]
    · rw [lookup_cons_ne _ _ hk, ih]
      have : (n == k) = false := by simpa using hk
      simp [hk]

theorem has_map (ps : List (String × Ty)) (n : String) :
    Pure.Env.has (ps.map fun (x, t) => Local.mk x t) n = (ps.map (·.1)).contains n := by
  simp only [Pure.Env.has, Pure.Env.lookup, List.find?_map]
  induction ps with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨x, t⟩ := p
    by_cases hx : x = n
    · subst hx; simp
    · simp only [List.find?_cons, Function.comp_apply, List.map_cons, List.contains_cons]
      have : (x == n) = false := by simpa using hx
      simp only [this, ih]
      have : (n == x) = false := by simpa using Ne.symm hx
      simp [this]

/-- The interpreter's environment at the start of a call binds the names of
the parameters. -/
theorem scoped_params (ps : List (String × Ty)) (vs : List Val) (hlen : ps.length = vs.length) :
    Scoped (ps.map fun (x, t) => Local.mk x t) ((ps.map (·.1)).zip vs).reverse := by
  intro n
  rw [lookup_isSome, has_map, List.map_reverse, List.map_fst_zip (by simp [hlen])]
  simp

/-- A call of the output that gives a value finds the function, passes as
many arguments as it has parameters, and its body returns the value. -/
theorem callO_some {fs : Funcs} {fuel : Nat} {ref : DeclRef} {vs : List Val} {v : Val}
    (h : callO fs (fuel + 1) ref vs = some v) :
    ∃ ps b, fs.lookup ref = some (ps, b) ∧ ps.length = vs.length ∧
      IR.Body.exec fs fuel (ps.zip vs).reverse b = some (.ret v) := by
  simp only [callO] at h
  cases hl : fs.lookup ref with
  | none => simp [hl] at h
  | some x =>
    obtain ⟨ps, b⟩ := x
    refine ⟨ps, b, rfl, ?_⟩
    by_cases hlen : ps.length = vs.length
    · refine ⟨hlen, ?_⟩
      cases hex : IR.Body.exec fs fuel (ps.zip vs).reverse b with
      | none => simp [hl, hlen, hex] at h
      | some o =>
        cases o with
        | normal _ => simp [hl, hlen, hex] at h
        | panic _ => simp [hl, hlen, hex] at h
        | brk _ => simp [hl, hlen, hex] at h
        | cont _ => simp [hl, hlen, hex] at h
        | ret w => simp [hl, hlen, hex] at h; rw [h]
    · simp [hl, hlen] at h

variable (decls : List Decl) (order : List String)

/-- The body of a function of the output, run with calls that agree, ends as
the body of the source's function does, when it returns or panics. -/
theorem body_agree (late : Expr → Bool) (fuel : Nat)
    (hc : CallsAgree ((Eval.program decls).ordered late) (IR.functions ((translateFuncs decls order).map (·.1))) fuel)
    {f : String} {psO : List String} {b : IR.Body} {vs : List Val}
    (hl : (IR.functions ((translateFuncs decls order).map (·.1))).lookup ⟨"", f⟩ = some (psO, b))
    (hlen : psO.length = vs.length) :
    ∃ ps st, (Eval.program decls).funcs.lookup f = some (ps, st) ∧ ps.length = vs.length ∧
      ∀ o, IR.Body.exec (IR.functions ((translateFuncs decls order).map (·.1))) fuel
          (psO.zip vs).reverse b = some o → (∀ ρ, o ≠ .normal ρ) →
        Eval.execStmt ((Eval.program decls).ordered late) fuel (ps.zip vs).reverse st = some o := by
  obtain ⟨n, params, ret, b'', hmem, hkey, hx⟩ := lookup_functions hl
  simp only [DeclRef.mk.injEq, true_and] at hkey
  subst hkey
  simp only [Prod.mk.injEq] at hx
  obtain ⟨rfl, rfl⟩ := hx
  obtain ⟨r, hr, hr1⟩ := List.mem_map.mp hmem
  have hr' : r ∈ translateFuncsFrom decls (Eval.program decls) order [] := by
    simp only [translateFuncs] at hr
    split at hr
    · exact hr
    · exact (List.mem_filter.mp hr).1
  obtain ⟨d, ks, hfind, htr⟩ := translateFuncsFrom_accepted decls order [] (by simp [Accepted]) r hr'
  obtain ⟨name, bsp, ss, ps, result, monadic, ret', b', hfo, -, hdecl, hsig, hstmts⟩ :=
    translateFunc_ok htr
  rw [hr1] at hdecl
  simp only [IR.Decl.function.injEq] at hdecl
  obtain ⟨rfl, rfl, -, rfl⟩ := hdecl
  rw [hsig] at hfind
  have hsim := top_sound ((Eval.program decls).ordered late) _ fuel (ctx := ⟨Eval.program decls, ks⟩) rfl hc hstmts
  have hps : List.map (fun x => x.fst) (List.map (fun x : String × Ty => (x.1, x.2.lean)) ps) =
      ps.map (·.1) := by simp
  rw [hps] at hlen ⊢
  have hlen' : ps.length = vs.length := by simpa using hlen
  refine ⟨_, _, findFunc_lookup hfind hfo, hlen, fun o hex hno => ?_⟩
  have hb := hsim _ _ (Agree.refl _) (scoped_params ps vs hlen')
  rw [execStmt_block]
  cases o with
  | ret v => rw [hb.1 v hex]; rfl
  | panic x => rw [hb.2.2 x hex]; rfl
  | normal ρ => exact absurd rfl (hno ρ)
  | brk ρ =>
    obtain ⟨_, _, _, impossible, -⟩ := hb.2.1 true ρ hex
    simp [Tail.Allows] at impossible
  | cont ρ => exact absurd hex (LoopFrame.exec_ne_cont _ fuel _ b ρ)

/-- Every call of the output agrees with the interpreter, by induction on the
fuel: a call at `fuel + 1` runs a body whose calls have `fuel`. -/
theorem calls_agree (late : Expr → Bool) : ∀ fuel, CallsAgree ((Eval.program decls).ordered late)
    (IR.functions ((translateFuncs decls order).map (·.1))) fuel
  | 0 => ⟨rfl, fun f vs r h => by simp [callR] at h⟩
  | fuel + 1 => ⟨rfl, fun f vs r h => by
    simp only [callR] at h
    cases hl : (IR.functions ((translateFuncs decls order).map (·.1))).lookup ⟨"", f⟩ with
    | none => simp [hl] at h
    | some x =>
      obtain ⟨psO, b⟩ := x
      by_cases hlen : psO.length = vs.length
      · obtain ⟨ps, st, hl', hlen', hst⟩ := body_agree decls order late fuel (calls_agree late fuel) hl hlen
        cases hex : IR.Body.exec (IR.functions ((translateFuncs decls order).map (·.1))) fuel
            (psO.zip vs).reverse b with
        | none => simp [hl, hlen, hex] at h
        | some o =>
          cases o with
          | normal _ => simp [hl, hlen, hex] at h
          | brk _ => simp [hl, hlen, hex] at h
          | cont _ => simp [hl, hlen, hex] at h
          | ret v =>
            simp [hl, hlen, hex] at h
            subst h
            have hr := hst _ hex (fun _ h => by cases h)
            simp only [Eval.Program.ordered] at hr
            simp [callS, Eval.Program.ordered, hl', hlen', hr]
          | panic x =>
            simp [hl, hlen, hex] at h
            subst h
            have hr := hst _ hex (fun _ h => by cases h)
            simp only [Eval.Program.ordered] at hr
            simp [callS, Eval.Program.ordered, hl', hlen', hr]
      · simp [hl, hlen] at h⟩

/-- The pure functions that the translator writes as IR mean what the
source's functions mean: a call of one of them returns a value or panics only
when the interpreter returns the same value or panics in the same way
for the same call, in every order of evaluation `late`. -/
theorem translate_sound (late : Expr → Bool) (name : String) (args : List Val) (fuel : Nat) (r : Except Val Val)
    (hv : IR.runIn (IR.functions ((translateFuncs decls order).map (·.1))) ⟨"", name⟩ args fuel =
      some r) :
    Eval.runIn ((Eval.program decls).ordered late) name args fuel = some r := by
  simp only [IR.runIn] at hv
  cases hl : (IR.functions ((translateFuncs decls order).map (·.1))).lookup ⟨"", name⟩ with
  | none => simp [hl] at hv
  | some x =>
    obtain ⟨psO, b⟩ := x
    by_cases hlen : psO.length = args.length
    · obtain ⟨ps, st, hl', hlen', hst⟩ := body_agree decls order late fuel (calls_agree decls order late fuel) hl hlen
      cases hex : IR.Body.exec (IR.functions ((translateFuncs decls order).map (·.1))) fuel
          (psO.zip args).reverse b with
      | none => simp [hl, hlen, hex] at hv
      | some o =>
        cases o with
        | normal _ => simp [hl, hlen, hex] at hv
        | brk _ => simp [hl, hlen, hex] at hv
        | cont _ => simp [hl, hlen, hex] at hv
        | ret v =>
          simp [hl, hlen, hex] at hv
          subst hv
          have hr := hst _ hex (fun _ h => by cases h)
          simp only [Eval.Program.ordered] at hr
          simp [Eval.runIn, Eval.Program.ordered, hl', hlen', hr]
        | panic x =>
          simp [hl, hlen, hex] at hv
          subst hv
          have hr := hst _ hex (fun _ h => by cases h)
          simp only [Eval.Program.ordered] at hr
          simp [Eval.runIn, Eval.Program.ordered, hl', hlen', hr]
    · simp [hl, hlen] at hv

end tolean.Go.Proof
