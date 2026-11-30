// A final return computes a value from the parameters and the captured
// state after the body changed it.
export function f(x: bigint): bigint {
  let total = 0n;
  function add(y: bigint): bigint {
    total += y;
    return total + 1n;
  }
  const result = add(x);
  return result + total;
}

export function returnCall(start: bigint, amount: bigint): bigint {
  let total = start;
  function scale(k: bigint): bigint {
    total *= k;
    return total - k;
  }
  return scale(amount);
}

export function loopCalls(xs: ReadonlyArray<bigint>, limit: bigint): bigint {
  let total = 0n;
  let count = 0n;
  let result = 0n;
  function add(x: bigint): bigint {
    if (x > limit) {
      count += 1n;
    }
    total += x;
    return total > limit ? count : -total;
  }
  for (const x of xs) {
    const value = add(x);
    result += value;
  }
  return result + total + count;
}

export function flags(n: number): boolean {
  let seen = 0;
  function visit(step: number): boolean {
    seen += step;
    return !(seen > n) && seen !== 0;
  }
  const first = visit(1);
  const second = visit(n);
  return first && !second;
}

export function sibling(x: bigint): bigint {
  let total = 0n;
  function add(y: bigint): void {
    total += y;
  }
  function addTwice(y: bigint): bigint {
    add(y);
    add(y);
    return total * y;
  }
  const value = addTwice(x);
  return value + total;
}

export function bodyLocal(x: bigint): bigint {
  let total = 0n;
  function add(y: bigint): bigint {
    const before = total;
    total += y;
    return before * 2n + total;
  }
  const result = add(x);
  return result + total;
}

function double(n: bigint): bigint {
  return n * 2n;
}

export function callResult(x: bigint): bigint {
  let total = 1n;
  function add(y: bigint): bigint {
    total += y;
    return double(total) - y;
  }
  const value = add(x);
  return value + total;
}
