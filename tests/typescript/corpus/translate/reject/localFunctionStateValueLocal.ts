// expect: 7:12 the final return of a state-writing local function may read only its parameters and captured variables
export function f(x: bigint): bigint {
  let total = 0n;
  function add(y: bigint): bigint {
    const before = total;
    total += y;
    return before + total;
  }
  const result = add(x);
  return result + total;
}
