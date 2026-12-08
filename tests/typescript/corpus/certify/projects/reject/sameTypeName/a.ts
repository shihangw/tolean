export interface Box {
  value: number;
}

export function make(value: number): Box {
  return { value };
}
