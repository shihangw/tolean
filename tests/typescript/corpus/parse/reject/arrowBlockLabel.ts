// expect: 2:28 JavaScript labels are not supported; an arrow body starting with { is a block, so write => ({ a: 1 }) to return an object
export const f = (x) => { a: 1 }
