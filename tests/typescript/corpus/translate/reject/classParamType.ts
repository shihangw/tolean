// expect: 3:39 an error field must have a type that no alias can change
// A field of an error holds a value that no alias can change.
class Bad extends Error { constructor(readonly xs: bigint[]) { super("bad"); } }
export function f(n: bigint): bigint { return n; }
