// expect: nested callback on a match-fed path
export function reduceSeed(s: string): number {
  const seed: ReadonlyArray<string | undefined> = s.match(/(?:ab)/g) ?? [];
  return [1].reduce((acc, item) => acc.filter(x => x !== undefined), seed).length;
}
