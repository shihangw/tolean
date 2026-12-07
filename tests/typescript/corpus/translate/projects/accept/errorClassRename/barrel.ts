// A re-export may rename an error class with 'as'. The class keeps the name
// that errors.ts declares it under.
export { ShipError as Failure } from "./errors.ts";
