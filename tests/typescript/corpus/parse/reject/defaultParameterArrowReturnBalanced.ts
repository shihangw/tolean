// expect: 2:14 default parameter values are not supported; remove the default and pass the value explicitly at each call
const f = (x = 0n): { value: Array<readonly [bigint, (bigint | null)]>; other: bigint } => ({ value: [[x, null]], other: x });
