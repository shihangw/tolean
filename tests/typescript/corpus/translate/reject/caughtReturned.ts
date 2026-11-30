// expect: 7:12 the value does not have the function's return type
export function f(a: bigint, b: bigint): string {
  try {
    const p = a ** b;
    return "ok";
  } catch (e) {
    return e;
  }
}
