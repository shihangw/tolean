export interface Add {
  readonly kind: 'add';
  readonly key: string;
  readonly n: bigint;
}
export interface Remove {
  readonly kind: 'remove';
  readonly key: string;
}
export type Event = Add | Remove;

function step(m: Map<string, bigint>, e: Event): void {
  switch (e.kind) {
    case 'add':
      m.set(e.key, (m.get(e.key) ?? 0n) + e.n);
      break;
    case 'remove':
      m.delete(e.key);
      break;
    default: {
      const never: never = e;
      throw new Error('unknown event');
    }
  }
}

export function run(events: ReadonlyArray<Event>): Map<string, bigint> {
  const m = new Map<string, bigint>();
  for (const e of events) {
    step(m, e);
  }
  return m;
}
