function post(m: Map<string, bigint>, k: string, delta: bigint): void {
  switch (k) {
    case 'a':
      m.set(k, delta);
      return;
  }
}
export function f(): bigint {
  const m = new Map<string, bigint>();
  post(m, 'a', 1n);
  return m.get('a') ?? 0n;
}
