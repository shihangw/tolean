// certify: required
// A match read does not taint callbacks on an unrelated parameter.
export function unrelated(s: string, limit: number,
  controls: ReadonlyArray<ReadonlyArray<number>>): number {
  const r = s.match(/(?:ab)/g);
  return controls.map(xs => xs.filter(x => x > limit).length).length +
    (r ?? []).length;
}
