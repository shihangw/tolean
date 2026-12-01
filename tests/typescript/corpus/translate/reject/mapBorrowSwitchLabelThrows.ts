// expect: 3:3 an if without a return must change a local
function step(m: Map<string, bigint>, k: bigint): void {
  switch (k) {
    case 1n:
      m.set('a', k);
      break;
    case 1n / 0n:
      break;
  }
}
export function f(k: bigint): bigint {
  const m = new Map<string, bigint>();
  step(m, k);
  return m.get('a') ?? 0n;
}
