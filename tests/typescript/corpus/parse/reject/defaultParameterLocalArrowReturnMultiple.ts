// expect: 3:16 default parameter values are not supported; remove the default and pass the value explicitly at each call
function outer() {
  const f = (x = 0n, y: bigint): bigint => { return y; };
}
