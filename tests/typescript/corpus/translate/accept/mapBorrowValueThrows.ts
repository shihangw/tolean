// A borrow that returns a value passes a throw out of its body on.
function check(x: bigint): bigint {
  if (x < 0n) {
    throw new Error("negative");
  }
  return x;
}
function put(m: Map<bigint, bigint>, x: bigint): bigint {
  check(x);
  m.set(1n, x);
  return x;
}
export function f(x: bigint): bigint {
  const m = new Map<bigint, bigint>();
  const y = put(m, x);
  return y + (m.get(1n) ?? 0n);
}
