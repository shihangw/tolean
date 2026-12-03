export function swap(s: string): string {
  return s.replace(/(?:(a+)-(b+))/, "$2-$1 ($$, $&, $`, $')");
}
