// A function that throws a plain Error, which needs no lift.
export function divide(a: number, b: number): number {
  if (b === 0) throw new Error("division by zero");
  return a / b;
}
