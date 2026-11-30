// The text '/*' and a quote in a regular expression literal start no
// comment: which alias is trusted comes only from the JSDoc comment that the
// lexer finds right before the alias.
export function uncomment(s: string): string {
  return s.replace(/(?:[/*'])/, '');
}

/** @tolean trusted */
type Counts = Record<string, number>;

export function countOf(counts: Counts, key: string): number {
  return counts[key] ?? 0;
}
