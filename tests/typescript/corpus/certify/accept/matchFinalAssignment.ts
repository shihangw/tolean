// certify: required
export function finalAssignment(s: string): number {
  let xs = s.match(/(?:ab)/g) ?? [];
  xs = xs.filter(x => x !== undefined);
  return xs.length;
}
