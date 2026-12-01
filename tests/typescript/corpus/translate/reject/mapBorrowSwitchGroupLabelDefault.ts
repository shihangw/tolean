// expect: 3:3 a function that returns void must be a map borrow, which changes its Map parameters: a map borrow may hold onl
function step(m: Map<string, bigint>, k: string): void {
  switch (k) {
    case 'x':
      m.set(k, 2n);
      break;
    case (m.delete('a') ? 'y' : 'z'):
    default:
      m.set('d', 1n);
      break;
  }
}
export function f(k: string): bigint {
  const m = new Map<string, bigint>();
  m.set('a', 1n);
  step(m, k);
  return (m.get('a') ?? 0n) + (m.get('d') ?? 0n);
}
