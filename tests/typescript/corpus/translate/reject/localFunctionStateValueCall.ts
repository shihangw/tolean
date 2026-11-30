// expect: 6:12 a state-writing local function may end by returning only names, literals, and operators on them
export function f(x: bigint): bigint {
  let total = 0n;
  function add(y: bigint): bigint {
    total += y;
    return [total, y][1];
  }
  const result = add(x);
  return result + total;
}
