// expect: match-fed certificate outside the checked grammar
export function nested(s: string, needle: string): string {
  return (s.match(/(?:ab|ac|)/g) ?? []).map(x => {
    const z = x ?? "";
    if (z === "") return "";
    const m = z.match(/(?:a|b|c|)/g) ?? [];
    return m.map(y => {
      const unit = y ?? "";
      if (unit === "") return "";
      return unit;
    }).find(y => {
      if (y === "") return false;
      if (y === needle) return true;
      return false;
    }) ?? "";
  }).findLast(x => {
    if (x === "") return false;
    return x === needle;
  }) ?? "";
}
