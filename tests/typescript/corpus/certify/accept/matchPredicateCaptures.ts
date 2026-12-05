// certify: required
export function captured(s: string, limit: number, needle: string): boolean {
  const threshold = limit + 1;
  if (limit < 0 && needle === "") return false;
  const m = s.match(/(?:ab)/g);
  const alias = m;
  const answer = (alias ?? []).map(x => x ?? "").some(x => {
    if (x === "") return false;
    return x.length > threshold && x.includes(needle);
  });
  return answer || limit < 0;
}

export function assigned(s: string, limit: number): boolean {
  const m = s.match(/(?:ab)/g);
  let answer = false;
  if (m !== null) {
    answer = m.every(x => {
      const y = (x ?? "").length > limit;
      return y;
    });
  }
  return answer;
}
