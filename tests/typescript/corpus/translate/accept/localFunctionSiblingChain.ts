// A local function calls a sibling that calls another sibling. Each caller
// names every variable and sibling that its callees capture.
export function f(x: bigint): bigint {
  function first(value: bigint): bigint {
    return value + 1n;
  }
  function second(value: bigint): bigint {
    const a = first(value);
    return a * 2n;
  }
  function third(value: bigint): bigint {
    const a = second(value);
    const b = first(value);
    return a + b;
  }
  return third(x);
}

export function g(x: bigint): bigint {
  let total = 0n;
  function add(y: bigint): void {
    total += y;
  }
  function addTwice(y: bigint): void {
    add(y);
    total *= 2n;
  }
  function addFour(y: bigint): void {
    addTwice(y);
    add(y);
    total += y;
  }
  addFour(x);
  return total;
}
