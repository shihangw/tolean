// expect: 3:1 a destructured constant's object pattern must read the fields of an interface-typed value
const PAIR: readonly [number, string] = [4, "four"];
const { length } = PAIR;
export function read(): number { return length; }
