// expect: 4:14 JavaScript labels are not supported
export function f(xs: number[]): void {
  for (const x of xs) {
    continue outer
  }
}
