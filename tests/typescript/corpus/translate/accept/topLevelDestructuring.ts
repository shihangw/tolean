interface Range {
  readonly lo: number;
  readonly hi: number;
}

const [BASE, , SCALE]: readonly [number, string, number] = [2, "unused", 3];
const RANGE: Range = { lo: 1, hi: 4 };
const { lo, hi: TOP } = RANGE;

export function clamp(n: number): number {
  const m = n * SCALE + BASE;
  return m < lo ? lo : m > TOP ? TOP : m;
}
