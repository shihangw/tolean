// A string enum, a union of string literals and a tagged union.
export enum Color {
  Red = "red",
  Green = "green",
}

export type Size = "small" | "large";

export interface Circle {
  kind: "circle";
  radius: number;
}

export interface Square {
  kind: "square";
  side: number;
}

export type Shape = Circle | Square;
