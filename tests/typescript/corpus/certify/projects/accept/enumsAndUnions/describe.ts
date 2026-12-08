// Reads values of the types that another file declares.
import { Color, type Size, type Shape } from "./kinds.ts";

export function isRed(c: Color): boolean {
  return c === Color.Red;
}

export function grow(s: Size): Size {
  return s === "small" ? "large" : s;
}

export function width(s: Shape): number {
  switch (s.kind) {
    case "circle":
      return s.radius * 2;
    case "square":
      return s.side;
  }
}
