export type Unary = (x: bigint) => bigint;
export type Thunk = () => void;
export type Pair = (a: bigint, b: string) => boolean;
export type Curried = (f: (x: bigint) => bigint) => (y: bigint) => bigint;
export type MaybeArg = (x: bigint | null) => void;
export type MaybeResult = (x: bigint) => bigint | null;
export type Table = ReadonlyArray<(x: bigint) => bigint>;
export type List = ((x: bigint) => bigint)[];
export type Boxed = () => ({ readonly a: bigint });
export type Grouped = (bigint | string)[];
export type Plain = (bigint);
export interface Options { readonly f?: (x: bigint) => bigint; }
export function apply(f: (x: bigint) => bigint, x: bigint): bigint { return f(x); }
