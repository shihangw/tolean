// Guards at the start of a state-writing local function return early,
// before the body changes the captured state.
export function f(x: bigint, limit: bigint): bigint {
  let total = 0n;
  function add(y: bigint): bigint {
    if (y < 0n) return -1n;
    if (total + y > limit) {
      return total;
    }
    total += y;
    return total * 2n;
  }
  const a = add(x);
  const b = add(limit - x);
  const c = add(x);
  return a + b + c + total;
}

export function g(start: bigint, k: bigint): bigint {
  let total = start;
  function scale(m: bigint): bigint {
    if (m === 0n) {
      return 0n;
    }
    total *= m;
    return total - m;
  }
  const r = scale(k);
  const s = scale(k - start);
  return r + s + total;
}
