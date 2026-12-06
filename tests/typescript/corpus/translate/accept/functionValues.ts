// An arrow function that a call passes to a parameter of a function type is a
// function value. It may read a const, a parameter that the function never
// assigns, or another function value, when each holds a primitive or a
// function value. Its body may use a block of its own.
export function apply(f: (x: bigint) => bigint, x: bigint): bigint {
  return f(x);
}

export function combine(f: (x: bigint, y: bigint) => bigint, x: bigint, y: bigint): bigint {
  return f(x, y);
}

export function shout(message: () => string): string {
  return message() + "!";
}

export function inc(x: bigint): bigint {
  return apply((v) => v + 1n, x);
}

export function addTo(step: bigint, x: bigint): bigint {
  const offset = step * 2n;
  return apply((v: bigint) => v + offset, x);
}

export function product(x: bigint, y: bigint): bigint {
  return combine((a, b) => a * b, x, y);
}

export function greet(name: string): string {
  return shout(() => "hello " + name);
}

export function composed(f: (x: bigint) => bigint, x: bigint): bigint {
  return apply((v) => f(f(v)), x);
}

export function clamp(limit: bigint, xs: bigint[]): bigint[] {
  return xs.map((x) => apply((v) => {
    if (v > limit) return limit;
    return v;
  }, x));
}

export function nested(x: bigint): bigint {
  const k = 3n;
  return apply((v) => apply((w) => w * k, v) + 1n, x);
}
