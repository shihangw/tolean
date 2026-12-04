// The flag u: the pattern is read as code points, and matching, classes,
// quantifiers and the step past an empty match work on whole code points.
export function oneCharacter(s: string): boolean {
  return /(?:^.$)/u.test(s);
}

export function emojiRun(s: string): boolean {
  return /(?:^[😀-😏]+$)/u.test(s);
}

export function astralEscape(s: string): boolean {
  return /(?:\u{1F600}|\uD83D\uDE0E)/u.test(s);
}

export function loneLead(s: string): boolean {
  return /(?:\uD83D)/u.test(s);
}

export function markCharacters(s: string): string {
  return s.replace(/(?:)/gu, "|");
}

export function leadingNonDigits(s: string): string {
  return s.replaceAll(/(?:\D)/guy, "[$&]");
}
