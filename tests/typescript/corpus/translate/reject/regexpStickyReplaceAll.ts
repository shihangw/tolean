// expect: 3:10 'replaceAll' needs a direct regular expression literal, with the flag 'g' for 'replaceAll', and a literal replacement; '$0' and '$n' past the last capture are refused because ES2015 to ES2022 leave them to the engine
export function f(s: string): string {
  return s.replaceAll(/(?:a)/y, "x");
}
