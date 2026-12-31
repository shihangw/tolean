// expect: 3:19 name 'repeat' is reserved in Lean
// Lean reads `repeat` as a keyword, so the output could not name the parameter.
export function f(repeat: bigint): bigint {
  return repeat;
}
