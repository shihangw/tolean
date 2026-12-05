// expect: match-fed certificate outside the checked grammar
export function nested(s: string, n: number): boolean {
  return (s.match(/(?:ab|ac|)/g) ?? []).map(x => x ?? "").filter(x => {
    const ys = (x.match(/(?:a|b|c)/g) ?? []).map(y => y ?? "");
    return ys.every(y => {
      if (y === "") return false;
      return y.length <= n;
    });
  }).some(x => x.length > n);
}
