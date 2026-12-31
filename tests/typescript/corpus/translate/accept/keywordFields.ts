// Fields whose names Lean reads as keywords, which the output has to quote.
interface Pause {
  readonly until: bigint;
  readonly matches: boolean;
}

export function extend(p: Pause, by_: bigint): Pause {
  return { until: p.until + by_, matches: p.matches };
}
