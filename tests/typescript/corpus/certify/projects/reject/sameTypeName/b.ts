import { make } from "./a.ts";

interface Box {
  inner: number;
}

export function wrap(n: number): Box {
  return { inner: make(n).value };
}
