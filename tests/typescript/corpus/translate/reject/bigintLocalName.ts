// expect: 3:3 'BigInt' would hide the function or global BigInt
export function f(x: number): number {
  const BigInt = x + 1;
  return BigInt;
}
