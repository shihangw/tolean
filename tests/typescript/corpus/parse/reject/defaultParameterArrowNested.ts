// expect: 2:14 default parameter values are not supported; remove the default and pass the value explicitly at each call
const f = (x = (1n + 2n), y: bigint) => x + y;
