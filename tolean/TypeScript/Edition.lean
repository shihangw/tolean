/-!
Editions of ECMA-262, the JavaScript standard, and the JS features that Tolean
relies on.

A translation is for one target edition. The parser and the translator refuse a
feature that the target does not have, because Tolean translates the source as
it runs: type stripping leaves the syntax as it is, so the engine must support
it, and the meaning that a translation assumes must be the one the target
specifies.

Each feature names the first edition that specifies it as Tolean reads it, and
the ECMA-262 production or operation that does. Section numbers move between
editions; these names do not.

An optional nullable annotation is erased before runtime. Its three values
use Undefined and Null (ES2015 and ES2024 §6.1.2 and §6.1.3).
Reading an absent field uses OrdinaryGet (ES2024 §10.1.8.1), and omitted
arguments use FunctionDeclarationInstantiation (§10.2.11). These operations
are available in every supported target. Coalescing and optional chaining
retain their existing ES2020 gates (§13.13.1 and §13.3.9 in ES2024).

A counted `for` loop uses `ForStatement` and `ForBodyEvaluation`
(ES2024 §14.7.4.2). ES2015, the oldest supported target, specifies these
operations.

A `for … of` loop creates a lexical binding for each value
(ES2024 §14.7.5.7). `PutValue` (§6.2.5.6) throws when the body assigns a
`const` binding, and every supported edition specifies these operations.

A feature whose meaning changes in a later edition gets a new feature for the
new meaning, never a second meaning for the same one. An edition joins `all`
only after a review of what it changed.

TypeScript's `parameter is Type` return annotation is erased before runtime.
It adds no ECMAScript feature or edition gate. Its function declaration uses
`FunctionDeclaration` (ES2015 §14.1, ES2024 §15.2), and a strict tag test uses
`Strict Equality Comparison` (ES2015 §7.2.13, `IsStrictlyEqual` in ES2024
§7.2.15). Both are available in every target that this module lists.
Generic function type parameters and interface declarations are erased before
runtime too. The remaining function declaration uses `FunctionDeclaration`
(ES2015 §14.1, ES2024 §15.2), and a call uses `EvaluateCall` (ES2024
§13.3.6.2). These operations exist in every supported target, so generic
certificates add no edition gate.

Try statements with a catch binding use TryStatement and CatchClause
(ES2015 §13.15; ES2024 §14.15). Every supported target includes them.
The initial subset requires a catch binding and does not include `finally`
or the optional catch binding introduced in ES2019.

Structural recursion adds no runtime operation. Its calls use `EvaluateCall`
(ES2015 §12.3.4, ES2024 §13.3.6.2), and recursive interfaces erase with the
other TypeScript type declarations. Every supported edition specifies the
runtime operation.

An array pattern as the parameter of a callback, such as
`entries.map(([k, v]) => v)`, binds its names when the callback runs, through
FunctionDeclarationInstantiation (ES2015 §9.2.12, ES2024 §10.2.11) and
IteratorBindingInitialization of an ArrayBindingPattern (ES2015 §13.3.3.6,
ES2024 §8.6.3). The callbacks of `map`, `filter`, `find`, `some`, `every` and
`reduce` accept it on an array of tuples. ES2015 specifies both operations,
so the form adds no edition gate.

A callback with a block body uses ArrowFunction and ConciseBody
(ES2015 §14.2; ES2024 §15.3). A FunctionBody runs its statements and
ReturnStatement supplies the callback's result (ES2015 §13.10;
ES2024 §14.10). A line break may occur inside the body, but not before
`=>`. ES2015 specifies these rules, so block callbacks add no edition gate.
The translated callback subset also uses lexical declarations
(ES2015 §13.3.1; ES2024 §14.3.1). These declarations add no edition gate.
Both body forms use the same method algorithms and parameter binding.
Callback invocation follows the Call abstract operation in ES2024 §7.3;
the array algorithms are in ES2024 §23.1.3 (every, filter, find,
findIndex, findLast, map, reduce, some, sort and toSorted).
Their existing method edition
gates are unchanged; accepting a block body adds no new edition requirement.

Flat object binding patterns use BindingInitialization and
KeyedBindingInitialization (ES2015 §13.3.3.5 and §13.3.3.7; ES2024 §14.3.3.3
and §14.3.3.4). They evaluate the source once and read the named properties
in source order. Every supported edition has these operations. Defaults,
nested patterns and destructured parameters remain refused. Object rest is
a separate ES2018 operation and remains refused too.

Guard calls use `EvaluateCall` (ES2024 §13.3.6.2), and their branches use
`IfStatement` (§14.6). A primitive guard uses `typeof` (§13.5.3). These
operations also exist in ES2015, the oldest target.

The annotation `T | undefined` erases at runtime. Its optional value uses the Undefined
type (ES2015, §6.1.1; unchanged in ES2024), and a strict test of it uses
IsStrictlyEqual (ES2024 §7.2.15). These operations need no edition gate because
every supported edition specifies them.

A type-only re-export erases before execution. Its module dependency follows
the ExportDeclaration grammar (ES2015 §15.2.3; ES2024 §16.2.3). It introduces
no local binding and preserves the type's identity in the defining module.

A value re-export follows the same grammar. A call through it resolves the
name with ResolveExport (ES2015 §15.2.1.16.3; ES2024 §16.2.1.6.3), which
follows each re-export to the module that declares the binding. A module may
export a name only once, an early error of the module grammar (ES2015
§15.2.1.1; ES2024 §16.2.1.1). Every supported edition specifies both, so
value re-exports add no edition gate.

A renamed import, `import { a as b }`, and a renamed export, `export { a as b }`
with or without `from`, follow the ImportSpecifier and ExportSpecifier grammar
(ES2015 §15.2.2 and §15.2.3; ES2024 §16.2.2 and §16.2.3). The import binds the
local name `b` to the export `a` of the other module, and the export lists
`b` as the export name of the binding `a`, the ImportEntry and ExportEntry
records of ParseModule (ES2015 §15.2.1.16.4 and Table 39; ES2024 §16.2.1.6.1
and Table 61). ResolveExport follows a renamed re-export to the name before
`as`. ES2015 specifies all of it, so renames add no edition gate. A string
literal as a name, `export { a as "b" }`, came in ES2022 and remains refused.

An error class that another module exports is a value like a function. Its
ClassDeclaration (ES2015 §14.5; ES2024 §15.7) binds the class in the module
that declares it. An import of it is an indirect binding, which
CreateImportBinding makes (ES2015 §8.1.1.5.5; ES2024 §9.1.1.5.5), so every
module that imports the class reads the same constructor. So `new C(…)` in
the module that imports it makes an instance of that class (EvaluateNew,
ES2015 §12.3.3.1.1; ES2024 §13.3.5.1.1), whose name is the declared one.
That holds under a renamed import or re-export too, because ResolveExport
follows the rename to the declaring module's binding.
ES2015 specifies all of it, so imported error classes add no edition gate.

An ordinary class that another module exports is imported the same way. Its
ClassDeclaration binds the class in the declaring module, and an import binds
the same constructor indirectly, under any name that a renamed import or
re-export gives it. So `new C(…)` in the importing module runs the declaring
module's constructor, and a method call finds the method on that class's
prototype (EvaluateNew and EvaluateCall, ES2015 §12.3.3.1.1 and §12.3.4.1;
ES2024 §13.3.5.1.1 and §13.3.6.1). Tolean elaborates the class into its parts,
which the declaring module exports: an interface, a constructor function and
one function for each method. The importing module imports the parts in place
of the class. Ordinary classes already need ES2022 for their fields, and a
module may import only from a module of an edition no newer than its own, so
imported classes add no gate of their own.

A call of an imported function that throws propagates the thrown value
unchanged (ThrowStatement, ES2015 §13.14.1; ES2024 §14.14.1, and
EvaluateCall, ES2015 §12.3.4.2; ES2024 §13.3.6.2). The value is the instance
that the callee made, so its class and fields stay those of the declaring
module. The generated Lean lift between the two files' Thrown types maps
each case to the case of the same class with the same fields, so it adds no
edition gate. Lean type checking and the Node tests check the lift's case
map, not program_sound. Errors in the spec and the IR carry a class name
and fields but no declaring file. They cannot distinguish same-named
classes from different files when the fields agree. Accepted programs
cannot observe that difference today, because instanceof of an error class
and constructor identity checks stay refused.

Optional element access follows OptionalExpression and ChainEvaluation
(ES2020 §12.3.9; ES2024 §13.3.9). An absent receiver skips the index and
gives undefined. A present array uses the existing array-index operation.

Expression narrowing follows the strict equality test and the selected
branch of LogicalANDExpression, LogicalORExpression and ConditionalExpression
(ES2024 §13.13 and §13.14). Logical NOT (§13.5.7) reverses the test. ES2015
already specifies these operations, so all supported targets allow them.

Ordinary readonly classes use ClassDefinitionEvaluation (ES2024 §15.7.14),
ClassFieldDefinitionEvaluation (§15.7.13), InitializeInstanceElements
(§7.3.33), and EvaluateNew (§13.3.5.1). Public field declarations require
ES2022. The accepted slice has no observable prototype lookup: elaboration
replaces construction and statically resolved methods before evaluation.

Indexed access annotations erase before execution. TypeScript 2.1 introduced
them; the TypeScript Handbook describes them under Indexed Access Types.
Resolving a literal string key adds no runtime operation or edition gate.
Reading the corresponding field uses OrdinaryGet (ES2024 §10.1.8.1), which
also exists in ES2015. A comparison of its value uses IsStrictlyEqual
(ES2024 §7.2.15; Strict Equality Comparison in ES2015 §7.2.13).

An error constructor may assign a separately declared readonly field from
its same-name parameter after `super(message)`. The annotation erases before
execution. The assignment uses `PutValue` (ES2015 §6.2.3.2, ES2024 §6.2.5.6),
and the derived constructor uses `SuperCall` (ES2015 §12.3.5, ES2024 §13.3.7).
These operations exist in every supported edition. Native field declarations
use `InitializeInstanceElements` (ES2022 §7.3.33) after `super` returns.
The accepted constructor cannot observe the intermediate undefined values,
so its final fields agree with the existing parameter-property model.
Both field forms refuse `__proto__`: downlevel assignment invokes the
inherited setter rather than defining an own field. Plain parameters with
that name remain legal because they do not assign a field.

An error may assign its own `name` property with a string literal. This uses
`PutValue` (ES2024 §6.2.5.6), not the constructor's identity. Without an own
name, `OrdinaryGet` (§10.1.8.1) reads Error.prototype.name, whose value is
`"Error"` (§20.5.3.4, ES2015 §19.5.3.4). These operations exist in every
supported edition. Before ES2022, the parser requires the name assignment
after separately declared fields because downlevel field assignments create
those properties. From ES2022, native field initialization creates them
before the constructor body resumes after `super`.

An error field may also have a literal union of strings or a readonly
interface as its type. The annotation erases before execution, so the field
stores its argument with the same `PutValue` or field definition as a
primitive field. An object literal argument uses the evaluation of
ObjectLiteral (ES2015 §12.2.6.8, ES2024 §13.2.5.4). That creates an
ordinary object whose prototype is %Object.prototype% and defines its own
properties in source order. These operations exist in every supported
edition, so neither form needs an edition gate.

An error field may hold any readonly type that an interface field may hold,
such as `Readonly<Record<string, V>>`, `ReadonlyMap` or `ReadonlySet`. An
object literal argument builds the Record with the same ObjectLiteral
evaluation, so its own keys follow OrdinaryOwnPropertyKeys (ES2015 §9.1.12,
ES2024 §10.1.11.1). `new Map(iterable)` and `new Set(iterable)` (ES2015
§23.1.1.1 and §23.2.1.1, ES2024 §24.1.1.1 and §24.2.1.1) build the others.
A module constant of a `Readonly<Record<K, V>>` type is built by the same
ObjectLiteral evaluation, once, when the module runs.
Every supported edition has these operations, so no edition gate applies.
-/
namespace tolean.TypeScript

inductive Edition where
  | es2015 | es2016 | es2017 | es2018 | es2019 | es2020 | es2021 | es2022 | es2023 | es2024
  | es2025
deriving BEq, DecidableEq, ReflBEq, LawfulBEq, Repr, Inhabited

def Edition.year : Edition → Nat
  | .es2015 => 2015 | .es2016 => 2016 | .es2017 => 2017 | .es2018 => 2018
  | .es2019 => 2019 | .es2020 => 2020 | .es2021 => 2021 | .es2022 => 2022
  | .es2023 => 2023 | .es2024 => 2024 | .es2025 => 2025

def Edition.all : List Edition :=
  [.es2015, .es2016, .es2017, .es2018, .es2019, .es2020, .es2021, .es2022, .es2023, .es2024,
   .es2025]

def Edition.name (e : Edition) : String := s!"ES{e.year}"

/-- `ES2022` or `es2022`. -/
def Edition.parse? (s : String) : Option Edition :=
  Edition.all.find? fun e => e.name.toLower == s.toLower

/-- ES2024, what Node 22 supports: the oldest Node release line still
maintained. -/
def Edition.default : Edition := .es2024

inductive Feature where
  /-- Object.hasOwn (ES2022 §20.1.2.13), which tests an own property without
  consulting Object.prototype. -/
  | objectHasOwn
  /-- A Record that `/** @tolean trusted */` marks, an object with no
  prototype. ObjectCreate with a null prototype (OrdinaryObjectCreate,
  §10.1.12) makes one, and OrdinaryGet (§10.1.8.1) then reads only its own
  properties, because [[GetPrototypeOf]] gives null. ES2015 specifies both,
  with `Object.create` (§19.1.2.2 in ES2015, §20.1.2.2 in ES2024). -/
  | trustedRecord
  /-- A Record read with no guard whose key is a literal that names no
  property of Object.prototype (§20.1.3), such as `r["apple"]`, or a local
  that a `const` (LexicalDeclaration, §14.3.1) binds once to a key with a
  safe literal prefix, written as a template literal (§13.2.8) or with `+`
  (§13.15.3). OrdinaryGet (§10.1.8.1) then finds an own property or reaches
  the end of the prototype chain without a match, so the read gives an own
  value or `undefined`. ES2015 specifies all of these. -/
  | recordSafeKeyForms
  /-- An `Object.hasOwn(r, k)` guard (ES2022 §20.1.2.13) covers reads
  inside a loop or array callback when both bindings stay unchanged.
  ForIn/OfBodyEvaluation (§14.7.5.7) and ForBodyEvaluation (§14.7.4.3)
  preserve the guard across steps that do not replace either binding.
  Array callbacks (§23.1.3), including `reduce` (§23.1.3.24), close over
  those same bindings (§10.2) and run before the array call returns. Block
  bodies use ordinary statement evaluation (§14.2). -/
  | recordOuterGuard
  | readonlyClasses
  /-- The counted `for` loop: `ForStatement` and `ForBodyEvaluation`
  (§14.7.4.2 in ES2024). -/
  | countedFor
  /-- A local call returns a value and writes captured bindings:
  [[Call]] (§10.2.1), SetMutableBinding (§9.1.1.1.5), and ReturnStatement
  (§14.10), with section numbers from ES2024. ES2015 is the oldest target. -/
  | localReturnState
  /-- Calls between local declarations: FunctionDeclarationInstantiation
  (§10.2.11) and [[Call]] (§10.2.1), with ES2024 section numbers. A caller
  that changes captured bindings only through a sibling's call statement
  sees them through the same environment record: ExpressionStatement
  evaluation (§14.5.1), then GetValue (§6.2.5.5) of the binding that the
  callee's SetMutableBinding (§9.1.1.1.5) wrote. -/
  | localSiblingCalls
  /-- A local call that changes captured bindings and returns the value of a
  final expression over its parameters and captured bindings: the body's
  ReturnStatement (§14.10) evaluates the expression with GetValue (§6.2.5.5)
  in the function's environment record after the earlier statements ran, and
  the caller sees the bindings that SetMutableBinding (§9.1.1.1.5) wrote.
  Section numbers are from ES2024. ES2015 is the oldest target. -/
  | localReturnValue
  /-- A state-writing local function whose body starts with guards,
  `if (c) return e;`: IfStatement evaluation (§14.6.2) runs the guard's
  ReturnStatement (§14.10) where the test holds, before any statement of the
  body changed a captured binding, and the caller sees the bindings that the
  body left. Section numbers are from ES2024. ES2015 is the oldest target. -/
  | localGuardReturn
  /-- RegExp patterns and `test`: Pattern Semantics, RepeatMatcher and
  RegExpBuiltinExec (ES2024 §22.2.2, §22.2.2.3.1 and §22.2.7.2), with the
  flags `i` and `m` (§22.2.2.7.3 and §22.2.2.6), and `g` on the pattern of
  `replace` or the receiver of `test` (`s` is `regexpDotAll` and `y` is
  `regexpSticky`, and `u` is `regexpUnicode`). The translator accepts these from
  ES2015. -/
  | regexp
  /-- String.prototype.replace and RegExp.prototype[@@replace],
  with a literal replacement template that GetSubstitution expands
  (ES2024 §22.1.3.19, §22.2.6.11 and §22.1.3.19.1). The translator refuses
  `$0` and a `$n` or `$nn` past the last capture, because ES2015 to ES2022
  leave them to the engine. -/
  | regexpReplace
  /-- String.prototype.match with a regular expression (ES2024
  §22.1.3.13), which calls RegExp.prototype[@@match] (§22.2.6.8): without
  `g`, RegExpExec and the array of RegExpBuiltinExec (§22.2.7.2), the
  match and then its captures, `undefined` for one that did not take part;
  with `g`, the loop over every match, which advances past an empty match
  with AdvanceStringIndex (§22.2.7.3); `null` when nothing matches. The
  subset leaves out the properties `index`, `input` and `groups`. -/
  | regexpMatch
  /-- The regular expression flag `s` (dotAll), with which `.` also matches
  a line terminator: RegExpInitialize and CharacterClassEscape
  (ES2024 §22.2.3.1 and §22.2.2.7). It dates from ES2018. -/
  | regexpDotAll
  /-- The regular expression flag `y` (sticky), with which a match must
  start at `lastIndex`: RegExpInitialize and RegExpBuiltinExec
  (ES2024 §22.2.3.1 and §22.2.7.2). It dates from ES2015. -/
  | regexpSticky
  /-- The regular expression flag `u` (unicode), without `i`: the pattern
  grammar with UnicodeMode, including `\u{…}` (ES2024 §22.2.1), matching on
  the code points of the input (§22.2.2 and CodePointAt, §11.1.4), and
  AdvanceStringIndex by code points (§22.2.7.3). It dates from ES2015. -/
  | regexpUnicode
  /-- String.prototype.replaceAll with a global regular expression
  (ES2024 §22.1.3.20), which calls RegExp.prototype[@@replace]
  (§22.2.6.11). It dates from ES2021. -/
  | stringReplaceAll
  /-- A call changes one or more exclusively owned Map arguments: `EvaluateCall`,
  `OrdinaryCallBindThis`, `FunctionDeclarationInstantiation`,
  `Map.prototype.set`, `Map.prototype.delete` and `ReturnStatement`.
  Copying the final maps back
  models the shared object without exposing an alias. Maps date to ES2015. -/
  | mapBorrow
  /-- `**` and `**=`: `ExponentiationExpression`. -/
  | exponent
  /-- `{ ...e }`: `PropertyDefinition : ... AssignmentExpression`. -/
  | objectSpread
  /-- bigint literals, the `bigint` type, and its `+ - *` and comparisons:
  the `BigInt` type. -/
  | bigint
  /-- bigint `/` truncates toward zero and `%` takes the sign of the dividend:
  `BigInt::divide` and `BigInt::remainder`. -/
  | bigintDivision
  /-- bigint `**`, `&`, `|`, `^`, `<<`, `>>` and `~`: BigInt::exponentiate,
  BigInt::bitwiseAND, BigInt::bitwiseOR, BigInt::bitwiseXOR,
  BigInt::leftShift, BigInt::signedRightShift and BigInt::bitwiseNOT. -/
  | bigintBitwise
  /-- bigint `**` whose exponent is not a literal, which throws a `RangeError`
  when the exponent is negative: BigInt::exponentiate (ES2020 §6.1.6.2.3,
  ES2024 §6.1.6.2.3) and the NativeError `RangeError` (ES2020 §19.5.5.2,
  ES2024 §20.5.5.2). The engine chooses the message. -/
  | bigintRangeError
  /-- A catch handler that reads `e.name` or tests `e instanceof RangeError`
  on its binding: Error.prototype.name (ES2015 §19.5.3.3, ES2024 §20.5.3.3),
  NativeError.prototype.name (ES2015 §19.5.6.3.3, ES2024 §20.5.6.3.3) and
  InstanceofOperator (ES2015 §12.9.4, ES2024 §13.10.2). -/
  | caughtError
  /-- `BigInt(x)` on a number, which throws a `RangeError` when `x` is not
  integral: the BigInt constructor (ES2020 §20.2.1.1, ES2024 §21.2.1.1) and
  NumberToBigInt (ES2020 §20.2.1.1.1, ES2024 §21.2.1.1.1). -/
  | bigintOfNumber
  /-- `d.toISOString()`, which throws a `RangeError` for an invalid date:
  Date.prototype.toISOString (ES2015 §20.3.4.36, ES2024 §21.4.4.36) and the
  Date Time String Format with expanded years (ES2015 §20.3.1.16, ES2024
  §21.4.1.32). -/
  | dateToISOString
  /-- `JSON.stringify` of a `Date`, which writes `null` for an invalid date
  and the text of `toISOString` otherwise: Date.prototype.toJSON (ES2015
  §20.3.4.37, ES2024 §21.4.4.37). -/
  | dateToJSON
  /-- `??`: `CoalesceExpression`. -/
  | nullishCoalescing
  /-- `x?.f`: `OptionalExpression`. -/
  | optionalChaining
  /-- `&&=`, `||=` and `??=`: logical assignment in `AssignmentExpression`. -/
  | logicalAssignment
  /-- `1_000`: `NumericLiteralSeparator`. -/
  | numericSeparators
  /-- `xs.includes(v)`, which compares by SameValueZero:
  `Array.prototype.includes`. -/
  | arrayIncludes
  /-- `xs.at(k)`, which counts a negative `k` from the end:
  `Array.prototype.at`. -/
  | arrayAt
  /-- `xs.findLast(x => p)`, which looks from the end:
  `Array.prototype.findLast`. -/
  | arrayFindLast
  /-- `s.trim()` with the white space of Unicode 8.0 or later, which ES2016
  names. ES2015 names Unicode 5.1, where U+180E is white space too. -/
  | trimWhiteSpace
  /-- `s.trimStart()` and `s.trimEnd()`: `String.prototype.trimStart` and
  `trimEnd`. -/
  | trimStartEnd
  /-- `s.padStart(n)` and `s.padEnd(n)`: `String.prototype.padStart` and
  `padEnd`. -/
  | stringPad
  /-- `s.at(k)`, which counts a negative `k` from the end:
  `String.prototype.at`. -/
  | stringAt
  /-- Number arguments of string methods: `ToIntegerOrInfinity` (§7.1.5
  in ES2024), and `ToUint32` (§7.1.7) for `String.prototype.split`.
  ES2015 calls the first operation `ToInteger`; the behavior is unchanged. -/
  | stringNumberArguments
  /-- `Date.parse` (§21.4.3.2) on the Date Time String Format
  (§21.4.1.32). Date-only forms use UTC from ES2016 onward. -/
  | dateParseFormat
  /-- `xs.sort(cmp)` keeps the order of elements that `cmp` calls equal:
  `SortIndexedProperties` (§23.1.3.30.1 in ES2024), which is stable since
  ES2019. Project proofs establish consistency for additional comparator
  shapes; they do not change this edition requirement. -/
  | stableSort
  /-- `xs.toSorted(cmp)`: `Array.prototype.toSorted`. -/
  | arrayToSorted
deriving BEq, Repr, Inhabited

def Feature.since : Feature → Edition
  | .objectHasOwn => .es2022
  | .trustedRecord => .es2015
  | .recordSafeKeyForms => .es2015
  | .recordOuterGuard => .es2022
  | .readonlyClasses => .es2022
  | .countedFor | .caughtError => .es2015
  | .regexp => .es2015
  | .regexpReplace => .es2015
  | .regexpMatch => .es2015
  | .regexpDotAll => .es2018
  | .regexpSticky => .es2015
  | .regexpUnicode => .es2015
  | .stringReplaceAll => .es2021
  | .stringNumberArguments => .es2015
  | .dateParseFormat => .es2016
  | .dateToISOString => .es2015
  | .dateToJSON => .es2015
  | .localReturnState | .localSiblingCalls | .localReturnValue | .localGuardReturn => .es2015
  | .mapBorrow => .es2015
  | .exponent | .arrayIncludes | .trimWhiteSpace => .es2016
  | .stringPad => .es2017
  | .objectSpread => .es2018
  | .trimStartEnd | .stableSort => .es2019
  | .bigint | .bigintDivision | .bigintBitwise | .bigintRangeError | .bigintOfNumber | .nullishCoalescing | .optionalChaining => .es2020
  | .logicalAssignment | .numericSeparators => .es2021
  | .arrayAt | .stringAt => .es2022
  | .arrayFindLast | .arrayToSorted => .es2023

def Feature.describe : Feature → String
  | .objectHasOwn => "Object.hasOwn"
  | .trustedRecord => "a trusted Record, an object with no prototype"
  | .recordSafeKeyForms => "a Record read of a safe literal key or a const safe-prefix key"
  | .recordOuterGuard => "an Object.hasOwn guard around a loop or array callback"
  | .readonlyClasses => "ordinary readonly classes"
  | .countedFor => "a counted 'for' loop"
  | .localReturnState => "a local function that returns a value and changes captured variables"
  | .localSiblingCalls => "calls between local functions, also along a chain of siblings, including a value-returning caller that changes captured variables only by calling a sibling as a statement"
  | .localReturnValue => "a local function that changes captured variables and ends by returning an expression, which may read its own locals and call functions"
  | .localGuardReturn => "a local function that changes captured variables and starts with guards, 'if (c) return e;', that return early"
  | .regexp => "regular expressions"
  | .regexpReplace => "regular expression replacement"
  | .regexpMatch => "String.prototype.match with a regular expression"
  | .regexpDotAll => "the regular expression flag 's'"
  | .regexpSticky => "the regular expression flag 'y'"
  | .regexpUnicode => "the regular expression flag 'u'"
  | .stringReplaceAll => "String.prototype.replaceAll"
  | .mapBorrow => "a call that changes exclusively owned Map arguments, also of an imported function, with branches, loops with break and continue, a return in the final loop of a void function, a switch whose clauses end in break or return, also with a default that checks exhaustiveness with never, throws, early returns, also of a value, and nested forwarding calls, and may return a value"
  | .exponent => "'**'"
  | .objectSpread => "object spread '...'"
  | .bigint => "bigint"
  | .bigintDivision => "bigint '/' and '%'"
  | .bigintBitwise => "bigint '**' and the bitwise operators"
  | .bigintRangeError => "bigint '**' with an exponent that is not a literal"
  | .caughtError => "e.name and instanceof RangeError on a caught error"
  | .bigintOfNumber => "BigInt(x) on a number"
  | .dateToISOString => "Date.prototype.toISOString"
  | .dateToJSON => "JSON.stringify of a Date"
  | .nullishCoalescing => "'??'"
  | .optionalChaining => "'?.'"
  | .logicalAssignment => "'&&=', '||=' and '??='"
  | .numericSeparators => "numeric separators"
  | .arrayIncludes => "Array.prototype.includes"
  | .arrayAt => "Array.prototype.at"
  | .arrayFindLast => "Array.prototype.findLast"
  | .trimWhiteSpace => "the white space of String.prototype.trim without U+180E"
  | .trimStartEnd => "String.prototype.trimStart and trimEnd"
  | .stringPad => "String.prototype.padStart and padEnd"
  | .stringAt => "String.prototype.at"
  | .stringNumberArguments => "number arguments of string methods"
  | .dateParseFormat => "Date.parse on the Date Time String Format"
  | .stableSort => "a stable Array.prototype.sort"
  | .arrayToSorted => "Array.prototype.toSorted"

def Edition.supports (target : Edition) (f : Feature) : Bool := f.since.year ≤ target.year

/-- Why the target refuses `f`. -/
def Feature.refusal (f : Feature) (target : Edition) : String :=
  s!"the target {target.name} does not have {f.describe} (added in {f.since.name})"

end tolean.TypeScript

-- Function types such as `(x: bigint) => bigint` erase before runtime, so they
-- add no edition gate. The parser reads them (Syntax/Parser.lean). The
-- translator accepts one as the type of a parameter (Translate.lean,
-- `functionParamType`), and a call `f(x)` of such a parameter is a Call
-- (ES2015 §12.3.4, ES2024 §13.3.6), which every edition has, so it adds no
-- gate either.
-- The interpreter runs a function value that a call passes (Spec/Eval.lean,
-- `fnValue`), and the translator admits one where a parameter of a function
-- type expects it (Translate.lean, `fnValueBody`). Its arrow function is an
-- ArrowFunction (ES2015 §14.2, ES2024 §15.3), and InstantiateArrowFunctionExpression
-- (ES2015 §14.2.16, ES2024 §15.3.4) makes the value. ES2015 specifies both, as
-- for the callbacks above, so function values add no edition gate. The IR
-- evaluator makes the same value from the source that the output holds
-- (IR/Eval.lean, `ExprExt.lam`), and a call of the value runs the output of
-- the arrow function's body (`ExprExt.applyFn`, `findLam`), which is a
-- Call as above. Neither needs an edition.

-- Inline object-type annotations erase before runtime, so they add no edition
-- gate. Their values use Object Initializer (ES2015 §12.2.6, ES2024 §13.2.5)
-- and Property Accessors (ES2015 §12.3.2, ES2024 §13.3.2). An omitted optional
-- field uses OrdinaryGet (ES2024 §10.1.8.1). A named union of anonymous shapes
-- uses the existing strict tag tests and SwitchStatement (ES2024 §14.12).
-- Every supported target has these operations.

-- A case clause with no statements, as in `case 'a': case 'b': return 1;`,
-- shares the body of the next clause, because CaseBlockEvaluation (ES2015
-- §13.12.9, ES2024 §14.12.4) runs on from a matched clause until a clause
-- completes abruptly. An empty clause completes normally, so it adds no
-- edition gate. Every supported target has this rule.

-- A module-level `const` whose initializer is a primitive literal, or a negated
-- number or bigint literal, uses LexicalDeclaration (ES2015 §13.3.1, ES2024
-- §14.3.1) and module environment records (ES2024 §9.1.1.5). An import or
-- re-export of such a constant uses ImportDeclaration and ExportDeclaration
-- (ES2015 §15.2.2 and §15.2.3, ES2024 §16.2.2 and §16.2.3). A read before the
-- local binding that shadows it is initialized throws a ReferenceError
-- (ES2024 §9.1.1.1.6, GetBindingValue), and the translator refuses that body.
-- Every supported target has these operations, so they add no edition gate.

-- The initializer of a module-level `const` may be a constant expression:
-- literals, earlier constants of the same file, and the additive,
-- multiplicative, shift, bitwise, relational and equality operators, `&&`,
-- `||`, `!`, unary minus and `?:` (ES2015 §12.5 to §12.13, ES2024 §13.5 to
-- §13.14). BigInt operands need ES2020, and the bigint literal gate already
-- covers them. An array literal (ES2015 §12.2.5, ES2024 §13.2.4) or object
-- literal (ES2015 §12.2.6, ES2024 §13.2.5) with a readonly type, or an array
-- with `as const`, is allowed too. The module evaluates the initializers in
-- source order (ES2024 §16.2.1.6.4). Every supported target has these
-- operations, so they add no edition gate beyond the bigint one.

-- A module-level `const` may also be a readonly Map or Set built from an
-- array literal of its entries, `new Map([...])` or `new Set([...])` (ES2015
-- §23.1.1.1 and §23.2.1.1, ES2024 §24.1.1.1 and §24.2.1.1). Its reads use
-- Map.prototype.get, has and size, Set.prototype.has and size, and iteration
-- (ES2024 §24.1.3 and §24.2.3). A destructuring `const` with an array or
-- object pattern binds each name by BindingInitialization (ES2015 §13.3.3,
-- ES2024 §14.3.3): an array pattern iterates the value (§8.6.3), and an object
-- pattern reads each key (§14.3.3.3). ES2015, the oldest supported target,
-- has all of these, so they add no edition gate.
