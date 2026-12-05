// certify: required
type NarrowCounts = Record<string, number>;

export function narrowed(r: NarrowCounts, k: string, xs: Array<number | null>): number {
  let sum = 0;
  if (!Object.hasOwn(r, k)) return 0;
  for (const x of xs) {
    if (x === null) continue;
    sum += (r[k] ?? 0) + x;
  }
  return sum;
}

interface Left { kind: "left"; value: number; }
interface Right { kind: "right"; other: number; }
type Item = Left | Right;

export function tagged(r: NarrowCounts, k: string, xs: Item[]): number {
  let sum = 0;
  if (!Object.hasOwn(r, k)) return 0;
  for (const x of xs) {
    if (x.kind === "left") {
      sum += (r[k] ?? 0) + x.value;
    } else {
      sum += (r[k] ?? 0) + x.other;
    }
  }
  return sum;
}
