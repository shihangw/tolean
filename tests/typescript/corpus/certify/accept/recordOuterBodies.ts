// certify: required
type Counts = Record<string, number>;
type Prices = Record<string, number | undefined>;

export function forOf(r: Counts, k: string, xs: number[]): number {
  let sum = 0;
  if (Object.hasOwn(r, k)) {
    for (const x of xs) {
      sum += (r[k] ?? 0) + x;
    }
  }
  return sum;
}

export function counted(r: Counts, k: string, xs: number[]): number {
  let sum = 0;
  if (Object.hasOwn(r, k)) {
    for (let i = 0; i < xs.length; i++) {
      sum += (r[k] ?? 0) + i;
    }
  }
  return sum;
}

export function block(r: Counts, k: string, xs: number[]): number[] {
  if (Object.hasOwn(r, k)) {
    return xs.map((x) => {
      const y = (r[k] ?? 0) + x;
      return y;
    });
  }
  return [];
}

export function reduce(r: Counts, k: string, xs: number[]): number {
  if (Object.hasOwn(r, k)) {
    return xs.reduce((a, x) => {
      const y = (r[k] ?? 0) + x;
      return a + y;
    }, 0);
  }
  return 0;
}

export function nested(r: Counts, k: string, xs: number[]): number {
  let sum = 0;
  if (Object.hasOwn(r, k)) {
    for (const x of xs) {
      for (const y of xs) {
        sum += (r[k] ?? 0) + x + y;
      }
    }
  }
  return sum;
}

export function loopCallback(r: Counts, k: string, xs: number[]): number {
  let sum = 0;
  if (!Object.hasOwn(r, k)) return 0;
  for (const x of xs) {
    const ys = xs.map((y) => {
      return (r[k] ?? 0) + y;
    });
    sum += ys.length + x;
  }
  return sum;
}

export function nestedCallbacks(r: Counts, k: string, xs: number[]): number[][] {
  if (Object.hasOwn(r, k)) {
    return xs.map((x) => {
      return xs.map((y) => {
        return (r[k] ?? 0) + x + y;
      });
    });
  }
  return [];
}

export function optional(r: Prices, k: string, xs: number[]): number {
  let sum = 0;
  if (Object.hasOwn(r, k)) {
    for (const x of xs) {
      sum += (r[k] ?? 0) + x;
    }
  }
  return sum;
}

export function exits(r: Counts, k: string, xs: number[]): number {
  let sum = 0;
  if (!Object.hasOwn(r, k)) return 0;
  for (const x of xs) {
    if (x < 0) continue;
    if (x > 10) break;
    sum += r[k] ?? 0;
    if (sum > 20) return sum;
  }
  return sum;
}

export function reduceExpression(r: Counts, k: string, xs: number[]): number {
  if (Object.hasOwn(r, k)) {
    return xs.reduce((a, x) => a + (r[k] ?? 0) + x, 0);
  }
  return 0;
}
