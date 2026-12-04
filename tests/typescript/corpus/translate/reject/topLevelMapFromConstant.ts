// expect: 3:40 must be built from an array literal
const PAIRS: ReadonlyArray<readonly [string, number]> = [["a", 1]];
const M: ReadonlyMap<string, number> = new Map(PAIRS);
export function read(): number { return M.get("a") ?? 0; }
