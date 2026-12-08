import tolean.TypeScript.Proof.Expr
import tolean.TypeScript.Interpret

/-! # §16 ECMAScript Language: Scripts and Modules {#sec-ecmascript-language-scripts-and-modules} -/
namespace tolean.TypeScript.Coverage

open tolean.TypeScript tolean.TypeScript.Syntax tolean.TypeScript.Translate tolean.TypeScript.Proof

/-! ### §16.2.1.6.4 InitializeEnvironment {#sec-source-text-module-record-initialize-environment}

A module binds each of its function declarations in the module's
environment, and the outer environment of that one is the global one. So a
function of the module hides a global of the same name. -/

/-- A function or an interface is never named `NaN`, `Infinity`, `Number` or `undefined`,
which would hide the global that the subset reads under that name. -/
theorem declareTopLevel_not_global {sp : Span} {name : String} {s s' : Ctx} {u : Unit}
    (h : declareTopLevel sp name s = .ok u s') :
    name ≠ "NaN" ∧ name ≠ "Infinity" ∧ name ≠ "Number" ∧ name ≠ "undefined" := by
  simp only [declareTopLevel, bind_ok, get_ok, ite_state] at h
  obtain ⟨c, s₁, ⟨rfl, rfl⟩, h⟩ := h
  split at h
  · simp at h
  · simp only [pure_bind, ite_state] at h
    split at h
    · simp at h
    · rename_i hg
      refine ⟨?_, ?_, ?_, ?_⟩ <;> rintro rfl <;> simp [isGlobalName, isNumberName] at hg

/-! ### §16.2.1.8 HostLoadImportedModule {#sec-HostLoadImportedModule}

ECMA-262 leaves it to the host to find the module that a specifier names.
The subset follows Node, where the specifier names the `.ts` file itself by a
relative path. Node reads the specifier as a URL, so the translator and the
interpreter refuse a specifier that Node would read another way. -/

/-- A source with `%`, `?`, `#` or `\` names no file: Node reads a percent
escape, a query, a fragment and a backslash otherwise. -/
theorem resolvePath_url {file source : String}
    (h : (source.toList.any fun c => c == '%' || c == '?' || c == '#' || c == '\\') = true) :
    Eval.resolvePath file source = none := by
  simp [Eval.resolvePath, h]

/-- A source that does not start with `./` or `../` names no file. -/
theorem resolvePath_relative {file source : String}
    (h₁ : (Eval.splitPath source).head? ≠ some ".") (h₂ : (Eval.splitPath source).head? ≠ some "..") :
    Eval.resolvePath file source = none := by
  unfold Eval.resolvePath
  split
  · rfl
  · simp [h₁, h₂]

/-- A source whose last segment is not a `.ts` file's name names no file, such
as `"./b.js"`, `"./b"` and `"./b.ts/."`, which names a directory in Node. -/
theorem resolvePath_last {file source raw : String} (hraw : (Eval.splitPath source).getLast? = some raw)
    (h : raw.endsWith ".ts" = false ∨ raw = ".ts") :
    Eval.resolvePath file source = none := by
  rcases h with h | h
  · simp [Eval.resolvePath, hraw, h]
  · subst h
    simp [Eval.resolvePath, hraw]

#guard Eval.resolvePath "a/b.ts" "./c.ts" == some "a/c.ts"
#guard Eval.resolvePath "a/b.ts" "../c.ts" == some "c.ts"
#guard Eval.resolvePath "a/b.ts" "../../c.ts" == none
-- The importing file's own path is normalized first.
#guard Eval.resolvePath "a/./b.ts" "./c.ts" == some "a/c.ts"
#guard Eval.resolvePath "./x.ts" "../y.ts" == none
#guard Eval.resolvePath "x.ts" "./y.js" == none
#guard Eval.resolvePath "x.ts" "./y" == none
#guard Eval.resolvePath "x.ts" "./y.ts/." == none
#guard Eval.splitPath "./a//b.ts" == "./a//b.ts".splitOn "/"
#guard Eval.splitPath "" == "".splitOn "/"
#guard Eval.splitPath "a/" == "a/".splitOn "/"
#guard Eval.resolvePath "x.ts" "./y.ts?v=1" == none
#guard Eval.resolvePath "x.ts" "./y.ts#a" == none
#guard Eval.resolvePath "x.ts" "./y%2Ets" == none
#guard Eval.resolvePath "x.ts" "./sub\\y.ts" == none
#guard Eval.resolvePath "x.ts" "y.ts" == none

namespace SplitPath

/-- The number of bytes in the UTF-8 encoding of `l`. -/
private def bytes : List Char → Nat
  | [] => 0
  | c :: l => c.utf8Size + bytes l

/-- The bytes of `l ++ l'` are those of `l` and then those of `l'`. -/
private theorem bytes_append (l l' : List Char) : bytes (l ++ l') = bytes l + bytes l' := by
  induction l with
  | nil => simp [bytes]
  | cons c l ih => simp [bytes, ih]; omega

/-- A string has as many bytes as its characters encode to. -/
private theorem bytes_toList (s : String) : s.utf8ByteSize = bytes s.toList := by
  induction s using String.push_induction with
  | empty => simp [bytes]
  | push s c ih => simp [ih, bytes_append, bytes, String.utf8ByteSize_push]

/-- `Pos.Raw.get` finds the character after the bytes of `pre`. -/
private theorem getAux (pre rest : List Char) (c : Char) (i : Nat) :
    String.Pos.Raw.utf8GetAux (pre ++ c :: rest) ⟨i⟩ ⟨i + bytes pre⟩ = c := by
  induction pre generalizing i with
  | nil => simp [String.Pos.Raw.utf8GetAux, bytes]
  | cons d pre ih =>
    have := d.utf8Size_pos
    have h := ih (i + d.utf8Size)
    simp only [List.cons_append, String.Pos.Raw.utf8GetAux, bytes]
    rw [if_neg (by intro hh; have := congrArg String.Pos.Raw.byteIdx hh; dsimp at this; omega)]
    have e : (String.Pos.Raw.mk i + d) = String.Pos.Raw.mk (i + d.utf8Size) := rfl
    rw [e, show i + (d.utf8Size + bytes pre) = i + d.utf8Size + bytes pre by omega]; exact h

/-- The second loop of `Pos.Raw.extract` takes the characters before the end position. -/
private theorem go₂ (mid rest : List Char) (i : Nat) :
    String.Pos.Raw.extract.go₂ (mid ++ rest) ⟨i⟩ ⟨i + bytes mid⟩ = mid := by
  induction mid generalizing i with
  | nil => cases rest <;> simp [String.Pos.Raw.extract.go₂, bytes]
  | cons d mid ih =>
    have := d.utf8Size_pos
    have h := ih (i + d.utf8Size)
    simp only [List.cons_append, String.Pos.Raw.extract.go₂, bytes]
    rw [if_neg (by intro hh; have := congrArg String.Pos.Raw.byteIdx hh; dsimp at this; omega)]
    have e : (String.Pos.Raw.mk i + d) = String.Pos.Raw.mk (i + d.utf8Size) := rfl
    rw [e, show i + (d.utf8Size + bytes mid) = i + d.utf8Size + bytes mid by omega, h]

/-- The first loop of `Pos.Raw.extract` skips the characters before the start position. -/
private theorem go₁ (pre mid rest : List Char) (i : Nat) (h : mid ≠ []) :
    String.Pos.Raw.extract.go₁ (pre ++ mid ++ rest) ⟨i⟩ ⟨i + bytes pre⟩ ⟨i + bytes pre + bytes mid⟩
      = mid := by
  induction pre generalizing i with
  | nil =>
    obtain ⟨d, mid', rfl⟩ := List.exists_cons_of_ne_nil h
    simp only [List.nil_append, bytes, Nat.add_zero, List.cons_append, String.Pos.Raw.extract.go₁]
    rw [if_pos trivial, ← List.cons_append]
    exact go₂ (d :: mid') rest i
  | cons d pre ih =>
    have := d.utf8Size_pos
    simp only [List.cons_append, List.append_assoc, String.Pos.Raw.extract.go₁, bytes] at ih ⊢
    rw [if_neg (by intro hh; have := congrArg String.Pos.Raw.byteIdx hh; dsimp at this; omega)]
    have e : (String.Pos.Raw.mk i + d) = String.Pos.Raw.mk (i + d.utf8Size) := rfl
    rw [e, show i + (d.utf8Size + bytes pre) = i + d.utf8Size + bytes pre by omega]
    exact ih (i + d.utf8Size)

/-- `Pos.Raw.extract` gives the characters between two positions that a split of
the string marks. -/
private theorem extract (s : String) (pre mid rest : List Char) (hs : s.toList = pre ++ mid ++ rest) :
    String.Pos.Raw.extract s ⟨bytes pre⟩ ⟨bytes pre + bytes mid⟩ = String.ofList mid := by
  simp only [String.Pos.Raw.extract]
  by_cases hm : mid = []
  · subst hm; simp [bytes]
  · have : 0 < bytes mid := by
      obtain ⟨d, mid', rfl⟩ := List.exists_cons_of_ne_nil hm
      have := d.utf8Size_pos; simp [bytes]; omega
    rw [if_neg (by omega), hs]
    have := go₁ pre mid rest 0 hm
    simp only [Nat.zero_add] at this
    rw [show (0 : String.Pos.Raw) = ⟨0⟩ from rfl, this]

/-- `splitOnAux` with the separator `"/"`, part way through: `pre` comes before the
current piece, `cur` is the current piece so far, and `r` holds the finished
pieces in reverse. -/
private theorem aux (s : String) (pre cur rest : List Char) (r : List String)
    (hs : s.toList = pre ++ cur ++ rest) :
    String.splitOnAux s "/" ⟨bytes pre⟩ ⟨bytes pre + bytes cur⟩ 0 r
      = r.reverse ++ (Eval.splitPathChars rest cur.reverse).map String.ofList := by
  induction rest generalizing pre cur r with
  | nil =>
    rw [String.splitOnAux, if_pos]
    · simp [Eval.splitPathChars, extract s pre cur [] hs]
    · simp [String.Pos.Raw.atEnd, bytes_toList, hs, bytes_append]
  | cons c rest ih =>
    have hc := c.utf8Size_pos
    rw [String.splitOnAux, if_neg (by simp [String.Pos.Raw.atEnd, bytes_toList, hs, bytes_append, bytes]; omega)]
    have hget : String.Pos.Raw.get s ⟨bytes pre + bytes cur⟩ = c := by
      unfold String.Pos.Raw.get
      rw [hs, List.append_assoc, ← List.append_assoc]
      have := getAux (pre ++ cur) rest c 0
      simpa [bytes_append] using this
    have hsep : String.Pos.Raw.get "/" 0 = '/' := by decide
    have hnext : String.Pos.Raw.next s ⟨bytes pre + bytes cur⟩ = ⟨bytes pre + bytes cur + c.utf8Size⟩ := by
      simp [String.Pos.Raw.next, hget, String.Pos.Raw.ext_iff, String.Pos.Raw.byteIdx_add_char]
    rw [hget, hsep]
    by_cases h : c = '/'
    · subst h
      have h1 : String.Pos.Raw.next "/" 0 = ⟨1⟩ := by decide
      have h2 : String.Pos.Raw.atEnd "/" ⟨1⟩ = true := by decide
      have hsl : '/'.utf8Size = 1 := by decide
      simp only [beq_self_eq_true, if_true, hnext, h1, h2]
      have hu : (String.Pos.Raw.unoffsetBy ⟨bytes pre + bytes cur + '/'.utf8Size⟩ ⟨1⟩)
          = ⟨bytes pre + bytes cur⟩ := by
        simp [String.Pos.Raw.unoffsetBy, hsl]
      rw [hu, extract s pre cur ('/' :: rest) hs]
      have := ih (pre ++ cur ++ ['/']) [] (String.ofList cur :: r) (by simp [hs])
      simp only [bytes_append, bytes, Nat.add_zero, hsl] at this
      simp only [hsl]
      rw [this]
      simp [Eval.splitPathChars]
    · have hb : (c == '/') = false := by simpa using h
      simp only [hb]
      have hu : (String.Pos.Raw.unoffsetBy ⟨bytes pre + bytes cur⟩ 0) = ⟨bytes pre + bytes cur⟩ := by
        simp [String.Pos.Raw.unoffsetBy]
      rw [hu, hnext]
      have := ih pre (cur ++ [c]) r (by simp [hs])
      simp only [bytes_append, bytes, Nat.add_zero] at this
      rw [show bytes pre + bytes cur + c.utf8Size = bytes pre + (bytes cur + c.utf8Size) by omega, this]
      simp [Eval.splitPathChars, hb]

end SplitPath

/-- `Eval.splitPath` splits a string at its slashes exactly as `String.splitOn "/"`
does, so the interpreter can use it in place of `splitOn`. -/
theorem splitPath_eq_splitOn (s : String) : Eval.splitPath s = s.splitOn "/" := by
  have := SplitPath.aux s [] [] s.toList [] (by simp)
  simp only [SplitPath.bytes, Nat.add_zero] at this
  simp only [String.splitOn, Eval.splitPath]
  rw [if_neg (by decide)]
  have := this.symm
  simp only [List.reverse_nil, List.nil_append] at this
  exact this

/-! ### Error classes keep their origin across files

Two files may each declare an error class named `ValidationError`. JavaScript
makes them two classes, and so do the interpreter and the IR: an error holds
its class's origin, the file that declares the class and the name it has
there. Each call below throws an error with the message `"bad"` and no
other field, so only the origin tells the two errors apart. The IR's lift
of each call's error keeps the origin. -/

private def originFiles : List (String × String) :=
  [("address.ts", "export class ValidationError extends Error {}\n" ++
      "export function checkAddress(): string { throw new ValidationError('bad'); }\n"),
   ("count.ts", "export class ValidationError extends Error {}\n" ++
      "export function checkCount(): string { throw new ValidationError('bad'); }\n"),
   ("app.ts", "import { checkAddress } from './address.ts';\n" ++
      "import { checkCount } from './count.ts';\n" ++
      "export function address(): string { const s = checkAddress(); return s; }\n" ++
      "export function count(): string { return checkCount(); }\n")]

/-- Translate the files in order, each with the ones before it: the
interpreter's program and the output of each file. -/
private def translateOrigins : Except String (Eval.Program × List (String × List IR.Decl)) := do
  let (p, outs, _) ← originFiles.foldlM (init := ([], [], [])) fun
      ((p, outs, deps) : Eval.Program × List (String × List IR.Decl) × List (String × Translate.Dependency))
      (path, source) => do
    let (m, _, decls, iface) ← Translate.translateFile path source .default deps
    let ns := "File" ++ toString deps.length
    let dep : Translate.Dependency :=
      { module := ns, ns, exports := iface, imports := Translate.importedFiles path m }
    pure (p ++ [(path, m)], outs ++ [(path, decls)], deps ++ [(path, dep)])
  pure (p, outs)

/-- The origin and the fields of the error that a call of `name` of `app.ts`
throws, in the interpreter and in the IR. -/
private def thrownBy (name : String) : Option ((DeclRef × List (String × String)) × (DeclRef × List (String × String))) :=
  let fields : List (String × Eval.Val Float) → List (String × String) :=
    List.map fun (k, v) => (k, match v with | .str s => s.toString | _ => "?")
  match translateOrigins with
  | .ok (p, outs) =>
    match Eval.callIn (N := Float) p ⟨"app.ts", name⟩ [],
        IR.callProgramIn (N := Float) outs ⟨"app.ts", name⟩ [] with
    | some (.error (.error c fs)), some (.error (.error c' fs')) => some ((c, fields fs), (c', fields fs'))
    | _, _ => none
  | .error _ => none

#guard thrownBy "address" == some ((⟨"address.ts", "ValidationError"⟩, [("message", "bad")]),
  (⟨"address.ts", "ValidationError"⟩, [("message", "bad")]))
#guard thrownBy "count" == some ((⟨"count.ts", "ValidationError"⟩, [("message", "bad")]),
  (⟨"count.ts", "ValidationError"⟩, [("message", "bad")]))
-- The two errors have the same class name and the same fields, but they
-- are different values, because their origins differ.
#guard (thrownBy "address").map (·.1.1) != (thrownBy "count").map (·.1.1)

end tolean.TypeScript.Coverage
