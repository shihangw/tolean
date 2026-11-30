// expect: 2:1 'BigInt' would hide the global BigInt
function BigInt(x: number): bigint {
  return 1n;
}
export function f(x: number): bigint {
  return BigInt(x);
}
