// expect: 2:18 default parameter values are not supported; remove the default and pass the value explicitly at each call
const f = use((x = 0n): bigint => x);
