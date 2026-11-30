// expect: 4:3 a handler may read its binding only in a file without error classes
export class Negative extends Error {}
export function f(a: bigint, b: bigint): string {
  try {
    const p = a ** b;
    return "ok";
  } catch (e) {
    return e.name;
  }
}
