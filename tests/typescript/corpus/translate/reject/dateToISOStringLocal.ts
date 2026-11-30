// expect: 3:3 a local function may not throw
export function f(d: Date): string {
  const g = (): string => {
    return d.toISOString();
  };
  return g();
}
