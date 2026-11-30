// expect: 8:3 a value-returning local function that changes captured state must write a captured variable or call a sibling as a statement
export function f(x: bigint): bigint {
  let total = 0n;
  const add = (value: bigint): bigint => {
    total += value;
    return total;
  };
  function apply(value: bigint): bigint {
    const added = add(value);
    return total;
  }
  const result = apply(x);
  return result + total;
}
