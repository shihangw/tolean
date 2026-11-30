// expect: 7:12 a caught error may be read only through e.name
export function f(a: bigint, b: bigint): string {
  try {
    const p = a ** b;
    return "ok";
  } catch (e) {
    return e.message;
  }
}
