// The rows of #476: a local function reads a name that a binding between
// the function and its call hides. JS reads the binding of the function's scope.
const m = 1n;

export function block(): bigint {
  const k = 1n;
  function g(): bigint { return k; }
  { const k = 2n; return g(); }
}

export function arrow(): bigint {
  const k = 1n;
  const g = (): bigint => { return k; };
  { const k = 2n; return g(); }
}

export function callbackParameter(xs: ReadonlyArray<bigint>): ReadonlyArray<bigint> {
  const k = 1n;
  function g(): bigint { return k; }
  return xs.map((k) => g());
}

export function loop(xs: ReadonlyArray<bigint>): bigint {
  const k = 1n;
  function g(): bigint { return k; }
  for (const k of xs) { return g(); }
  return 0n;
}

export function callbackLocal(xs: ReadonlyArray<bigint>): ReadonlyArray<bigint> {
  const k = 1n;
  function g(): bigint { return k; }
  return xs.map((x) => { const k = x; return g(); });
}

export function nested(): bigint {
  const k = 1n;
  function outer(): bigint {
    function inner(): bigint { return k; }
    { const k = 2n; return inner(); }
  }
  return outer();
}

export function sibling(): bigint {
  const k = 1n;
  function g(): bigint { return k; }
  function h(k: bigint): bigint { return g(); }
  return h(2n);
}

export function moduleConstant(xs: ReadonlyArray<bigint>): ReadonlyArray<bigint> {
  function g(): bigint { return m; }
  return xs.map((m) => g());
}

export function conditional(c: boolean): bigint {
  const k = 1n;
  function g(): bigint { return k; }
  if (c) { const k = 2n; return g(); }
  return g();
}

export function reassigned(): bigint {
  let k = 1n;
  const g = (): bigint => { return k; };
  k = 2n;
  return g();
}

export function laterDeclaration(): bigint {
  function g(): bigint { return y; }
  const y = 3n;
  return g();
}
