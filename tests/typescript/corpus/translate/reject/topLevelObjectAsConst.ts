// expect: 3:11 an object literal must build an interface declared in this file
interface Tier { readonly name: string; readonly limit: number; }
const T = { name: 'a', limit: 1 } as const;
export function read(): number { return T.limit; }
