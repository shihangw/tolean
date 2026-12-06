// expect: 4:30 only parameters and locals may be referenced
function apply(f: (x: bigint) => bigint, x: bigint): bigint { return f(x); }
export function c(x: bigint): bigint {
  const r = apply((v) => v + later, x);
  const later = 1n;
  return r + later;
}
