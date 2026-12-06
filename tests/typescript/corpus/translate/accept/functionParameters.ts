// A parameter of a function type holds a function value. The function may
// call it, pass it on to a parameter of the same type, or call it inside an
// array callback or a local function.
export function apply(f: (x: bigint) => bigint, x: bigint): bigint {
  return f(x);
}

export function twice(f: (x: bigint) => bigint, x: bigint): bigint {
  return apply(f, apply(f, x));
}

export function pick(useFirst: boolean, f: (x: bigint) => bigint, g: (x: bigint) => bigint): bigint {
  return apply(useFirst ? f : g, 1n);
}

export function shout(message: () => string): string {
  return message() + "!";
}

export function sumWith(xs: bigint[], weight: (x: bigint, scale: number) => bigint): bigint {
  let total = 0n;
  for (const x of xs) total += weight(x, 2);
  return total;
}

export function mapWith(xs: bigint[], f: (x: bigint) => bigint): bigint[] {
  return xs.map((x) => f(x));
}

export function firstMatch(xs: string[], keep: (s: string) => boolean): string | null {
  for (const s of xs) {
    if (keep(s)) return s;
  }
  return null;
}

export function viaLocal(f: (x: bigint) => bigint): bigint {
  function inner(): bigint {
    return f(1n);
  }
  return inner();
}
