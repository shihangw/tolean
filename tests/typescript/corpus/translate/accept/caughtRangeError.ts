// A handler reads the name of a caught error, and tests whether it is the
// RangeError of a built-in operation. Its message stays refused, because
// the engine chooses it.
export function power(a: bigint, b: bigint): string {
  try {
    const p = a ** b;
    if (p === 0n) {
      return "zero";
    }
    return "ok";
  } catch (e) {
    return e.name;
  }
}

export function isRange(a: bigint, b: bigint, fail: boolean): boolean {
  try {
    if (fail) {
      throw new Error("failed");
    }
    const p = a ** b;
    return p === 0n;
  } catch (e) {
    return e instanceof RangeError;
  }
}

export function both(a: bigint, b: bigint, fail: boolean): string {
  try {
    if (fail) {
      throw new Error("failed");
    }
    const p = a ** b;
    if (p === 1n) {
      return "one";
    }
    return "other";
  } catch (err) {
    if (err instanceof RangeError) {
      return "range " + err.name;
    }
    return err.name;
  }
}
