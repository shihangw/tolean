import tolean.TypeScript.Spec.String

/-!
The model of the error that `throw new Error(message)` throws.

`new Error(message)` makes an object whose own property `message` holds the
message (ECMA-262 §20.5.1.1, the `Error` constructor). A translated function
that can throw returns `Except JSError T`, and `throw new Error(m)` becomes
`throw (JSError.mk m)`. The object also has a `stack` property in Node, but
ECMA-262 does not define it, so the model leaves it out.

Some built-in operations throw a `RangeError` (ECMA-262 §20.5.5.2, NativeError
objects), such as `a ** b` on bigints when `b` is negative (BigInt::exponentiate,
§6.1.6.2.3). The engine chooses its message, so `rangeError` carries none:
the model gives no value for a program that reads it.

Editions: every edition Tolean supports. The `Error` constructor and its
`message` property are in the first edition. `RangeError` is too; bigint
`**` comes in ES2020.
-/
namespace tolean.TypeScript

/-- What a translated function throws: an object that `new Error(message)`
makes, with its message, or a `RangeError` that a built-in operation throws,
whose message the engine chooses. -/
inductive JSError where
  | mk (message : JSString)
  | rangeError
deriving DecidableEq, Repr, Inhabited

/-- `e.name` on a caught error: `"Error"`, which an error of `new Error(m)`
inherits from Error.prototype (ECMA-262 §20.5.3.3), or `"RangeError"`, from
RangeError.prototype (§20.5.6.3.3). -/
def JSError.name : JSError → JSString
  | .mk _ => JSString.ofString "Error"
  | .rangeError => JSString.ofString "RangeError"

/-- `e instanceof RangeError` on a caught error (§13.10.2). -/
def JSError.isRangeError : JSError → Bool
  | .mk _ => false
  | .rangeError => true

end tolean.TypeScript
