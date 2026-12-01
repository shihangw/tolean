// expect: 2:22 default parameter values are not supported; remove the default and pass the value explicitly at each call
const f = (x: bigint = 0n) => x;
