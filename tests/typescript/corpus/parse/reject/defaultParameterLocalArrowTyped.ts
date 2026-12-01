// expect: 3:24 default parameter values are not supported; remove the default and pass the value explicitly at each call
function outer() {
  const f = (x: bigint = 0n) => { return x; };
}
