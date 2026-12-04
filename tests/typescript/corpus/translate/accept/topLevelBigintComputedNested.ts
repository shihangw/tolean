const D = 2n;
const NOT_EQUAL = !(6n / D === 3n);
const ORDERED = 6n / D > 2n && 7n % D === 1n;
const CHOSEN = true ? 6n / D : 0n;
const CHOSEN_LATE = D > 5n ? 0n : D ** (D + 1n);
const MAYBE: bigint | null = D > 1n ? -7n / D : null;
const LIST: ReadonlyArray<bigint> = [6n / D, -7n % D, D ** D];
const NULLABLE_LIST: ReadonlyArray<bigint | null> = [6n / D, null];
const PAIR: readonly [bigint, number] = [7n % (D + 1n), -(1 / 4)];
const NESTED: ReadonlyArray<ReadonlyArray<bigint>> = [[6n / D], [D > 1n ? 9n % D : 0n]];

export function notEqual(): boolean { return NOT_EQUAL; }
export function ordered(): boolean { return ORDERED; }
export function chosen(): bigint { return CHOSEN; }
export function chosenLate(): bigint { return CHOSEN_LATE; }
export function maybe(): bigint | null { return MAYBE; }
export function list(): ReadonlyArray<bigint> { return LIST; }
export function nullableList(): ReadonlyArray<bigint | null> { return NULLABLE_LIST; }
export function pair(): readonly [bigint, number] { return PAIR; }
export function nested(): ReadonlyArray<ReadonlyArray<bigint>> { return NESTED; }
