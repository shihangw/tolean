// expect: 6:9 'break' outside a loop
function post(m: Map<string, bigint>, k: string, x: bigint): void {
  switch (k) {
    case 'a':
      if (x > 0n) {
        break;
      }
      m.set(k, x);
      break;
  }
}

export function f(k: string, x: bigint): bigint {
  const m = new Map<string, bigint>();
  post(m, k, x);
  return m.get(k) ?? 0n;
}
