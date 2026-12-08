// Two classes with one name from two files. One import renames its class, so
// each method call reaches the class that its receiver was built from.
import { Length } from "./feet.ts";
import { Length as YardLength } from "./yards.ts";

export function sum(feet: number, yards: number): number {
  const a = new Length(feet);
  const b = new YardLength(yards);
  return a.scaled() + b.scaled();
}
