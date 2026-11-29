// expect: 16:3 a call of 'put' may throw, and a borrow that returns a value cannot pass a throw on yet
// A borrow that returns a value cannot pass a throw on yet.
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
