// expect: 3:3 a function that returns void must be a map borrow, which changes its Map parameters: a map borrow may hold onl
function step(m: Map<string, bigint>, k: string): void {
  switch (k) {
    case 'x':
      const v = 1n;
      m.set(k, v);
      break;
    case 'y':
      const v = 2n;
      m.set(k, v);
      break;
  }
}
export function f(k: string): bigint {
  const m = new Map<string, bigint>();
  step(m, k);
  return m.get(k) ?? 0n;
}
