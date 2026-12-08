/**
 * The interpreter of `tolean/TypeScript/Spec/Eval.lean` against Node, on
 * random programs.
 *
 * Every certificate and `program_sound` hold relative to the interpreter, so it
 * is trusted. This test is evidence that it means what JavaScript means. It
 * runs random programs of the subset (`gen.ts`) with random arguments in the
 * interpreter, through `tolean interpret`, and in Node, and requires two
 * things:
 *
 * - When the interpreter gives a value, Node returns the same value. This
 *   holds for every program that the parser accepts, in the subset or not,
 *   except for two gaps that the random programs do not reach. The first is a
 *   call of a local function before its declaration, where a function of the
 *   module has the same name: JS binds the local function when its block
 *   starts, but the interpreter binds it where the declaration stands, so
 *   the call runs the function of the module. The second is a declaration,
 *   between a local function and a call of it, that hides a name the local
 *   function reads, in a function that changes a collection its caller
 *   passes: JS keeps the variable of the declaration, and the interpreter
 *   takes the one in scope at the call. Any other function runs with a name
 *   of its own for each binding in that case (#476), and a test below checks
 *   it. The translator refuses both. An assignment to a `for (const x of xs)` binding is checked
 *   separately below.
 * - When the interpreter says that a call throws a value, Node throws the
 *   same value. An `Error` compares by its class and its message.
 * - When the translator accepts the program and the interpreter gives no
 *   value, Node throws unless the program has a comparator proof obligation,
 *   sorts by a `number` key, or has a
 *   counted loop whose bound fails the certificate's precondition. A numeric
 *   sort needs a consistent comparator, and a counted loop needs a bound for
 *   which `countUp?` gives a value. The translation makes no claim when either
 *   condition fails.
 *
 * The parser accepts some programs that Node does not load, because they break
 * an early error rule of ECMA-262, such as a name declared twice in a block.
 * The interpreter does not check those rules, so the test skips such a
 * program, but the translator must refuse it.
 *
 * Numbers compare by their 64 bits, so `-0` and `0` differ, and every `NaN` is
 * the same value. `nix run .#test-engines` runs this file on every maintained
 * Node release line. Set `TOLEAN_SEED` to repeat a run, and `TOLEAN_PROGRAMS`
 * to run more programs. The interpreter is `.lake/build/bin/tolean`, or
 * `$TOLEAN`.
 */
import { expect, test } from 'vitest';

import { spawnSync } from 'node:child_process';
import { mkdtempSync, readFileSync, rmSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';
import fc from 'fast-check';
import ts from 'typescript';

import { Gen, type Signatures, type Ty } from './gen.ts';
import { dateParseCases } from './dateParseCases.ts';
import { checkRegexpModel } from './regexpModel.ts';
import { callbackProbeRefusalCases, callbackRoundTripCases } from './parserDifferentialInputs.ts';

const root = fileURLToPath(new URL('../../', import.meta.url));
const tolean = process.env.TOLEAN ?? join(root, '.lake/build/bin/tolean');
const seed = Number(process.env.TOLEAN_SEED ?? Math.floor(Math.random() * 1e9));
const programCount = Number(process.env.TOLEAN_PROGRAMS ?? 1000);
const callsPerFunction = 5;

test.each(callbackProbeRefusalCases)('block callbacks inside a less-than probe are refused: %s', (_name, source) => {
  const dir = mkdtempSync(join(tmpdir(), 'tolean-block-probe-refusal-'));
  try {
    const path = join(dir, 'input.ts');
    writeFileSync(path, source);
    const run = spawnSync(tolean, ['parse', path], {
      encoding: 'utf8',
      timeout: 30_000,
    });
    expect(run.error, run.stderr).toBeUndefined();
    expect(run.status).not.toBe(0);
    expect(run.stderr).toContain(
      'a block-bodied arrow function inside the right operand of < is not supported; move it into a const',
    );
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
});

test.each(callbackRoundTripCases)('block callback declaration boundaries round-trip: %s', (_name, source) => {
  const dir = mkdtempSync(join(tmpdir(), 'tolean-block-decl-round-trip-'));
  try {
    const path = join(dir, 'input.ts');
    writeFileSync(path, source);
    const run = spawnSync(tolean, ['parse', '--round-trip', path], {
      encoding: 'utf8',
      timeout: 30_000,
    });
    expect(run.error, run.stderr).toBeUndefined();
    expect(run.status, run.stderr).toBe(0);
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
});

test('the flagless RegExp parser and matcher agree with Node on patterns and UTF-16 inputs', () => {
  checkRegexpModel(seed);
}, 200_000);

/** A value as `tolean interpret` writes it (see `Interpret.lean`). */
type Value =
  | { bigint: string }
  | { number: string }
  | boolean
  | string
  | null
  | { undefined: true }
  /** A string that holds a lone surrogate, as its UTF-16 code units. A JSON
   * string cannot hold one exactly, so the interpreter writes it this way. */
  | { utf16: Array<number> }
  | Array<Value>
  | { object: Array<[string, Value]> }
  | { map: Array<[Value, Value]> }
  | { set: Array<Value> }
  | { error: [string, Array<[string, Value]>] };

const bitsOf = (x: number): string => {
  const view = new DataView(new ArrayBuffer(8));
  view.setFloat64(0, x);
  return view.getBigUint64(0).toString();
};

const ofBits = (bits: string): number => {
  const view = new DataView(new ArrayBuffer(8));
  view.setBigUint64(0, BigInt(bits));
  return view.getFloat64(0);
};

function encode(x: unknown): Value {
  switch (typeof x) {
    case 'bigint':
      return { bigint: x.toString() };
    case 'number':
      return { number: bitsOf(x) };
    case 'boolean':
      return x;
    case 'string':
      return x.isWellFormed() ? x : { utf16: Array.from({ length: x.length }, (_, i) => x.charCodeAt(i)) };
    case 'undefined':
      return { undefined: true };
    case 'object':
      if (x === null) return null;
      if (Array.isArray(x)) return x.map(encode);
      if (x instanceof Map) return { map: [...x].map(([k, v]): [Value, Value] => [encode(k), encode(v)]) };
      if (x instanceof Set) return { set: [...x].map(encode) };
      return { object: Object.entries(x).map(([k, v]): [string, Value] => [k, encode(v)]) };
    default:
      throw new Error(`no value of the subset: ${String(x)}`);
  }
}

function decode(v: Value): unknown {
  if (v === null || typeof v === 'boolean' || typeof v === 'string') return v;
  if (Array.isArray(v)) return v.map(decode);
  if ('undefined' in v) return undefined;
  if ('utf16' in v) return String.fromCharCode(...v.utf16);
  if ('bigint' in v) return BigInt(v.bigint);
  if ('number' in v) return ofBits(v.number);
  if ('error' in v) throw new Error('an error object is never an argument');
  if ('map' in v) return new Map(v.map.map(([k, x]) => [decode(k), decode(x)]));
  if ('set' in v) return new Set(v.set.map(decode));
  return Object.fromEntries(v.object.map(([k, x]) => [k, decode(x)]));
}

/** `v` as text, with every `NaN` written the same way. */
function canonical(v: Value): string {
  const strip = (w: Value): unknown => {
    if (w === null || typeof w === 'boolean' || typeof w === 'string') return w;
    if (Array.isArray(w)) return w.map(strip);
    if ('number' in w) return { number: Number.isNaN(ofBits(w.number)) ? 'NaN' : w.number };
    if ('bigint' in w || 'undefined' in w || 'utf16' in w) return w;
    if ('error' in w) return { error: [w.error[0], w.error[1].map(([k, x]) => [k, strip(x)])] };
    if ('map' in w) return { map: w.map.map(([k, x]) => [strip(k), strip(x)]) };
    if ('set' in w) return { set: w.set.map(strip) };
    return { object: w.object.map(([k, x]) => [k, strip(x)]) };
  };
  return JSON.stringify(strip(v));
}

// Edges first: zeros, the ends of the safe range and past them, and the
// special values.
const bigints = fc.oneof(
  fc.constantFrom(0n, 1n, -1n, 7n, 2n ** 53n, -(2n ** 64n) + 1n),
  fc.bigInt({ min: -(2n ** 70n), max: 2n ** 70n }),
);
const numbers = fc.oneof(
  fc.constantFrom(0, -0, 1, -1, 0.5, -2.5, 2 ** 53 - 1, 2 ** 53, 2 ** 53 + 2, 1e308, -1e308, 5e-324, NaN, Infinity, -Infinity),
  fc.integer({ min: -1000, max: 1000 }),
  fc.double(),
);

function arbitrary(t: Ty, sig: Signatures): fc.Arbitrary<unknown> {
  switch (t.k) {
    case 'bigint':
      return bigints;
    case 'number':
      return numbers;
    case 'boolean':
      return fc.boolean();
    case 'string':
      return fc.oneof(fc.constantFrom('', 'a', 'ab', 'é', '😀', '\uFFFF', ' a,b ', '\u00A0x\u2028', ','), fc.string({ unit: 'grapheme', maxLength: 4 }));
    case 'nullable':
      return fc.option(arbitrary(t.of, sig), { nil: null });
    case 'optional':
      return fc.option(arbitrary(t.of, sig), { nil: undefined });
    case 'array':
      return fc.array(arbitrary(t.of, sig), { maxLength: 3 });
    case 'struct': {
      const fields = sig.structs.find((s) => s.name === t.name)?.fields ?? [];
      // A tuple, so that the object has its fields in the interface's order.
      return fc
        .tuple(...fields.map(([, ty]) => arbitrary(ty, sig)))
        .map((values) => Object.fromEntries(fields.map(([f], i) => [f, values[i]])));
    }
  }
}

type Call = { function: string; args: Array<Value> };
type Program = { seed: number; source: string; calls: Array<Call>; sortsByNumber: boolean };
/** A result is `null` when the interpreter gives no value. */
type Interpreted =
  | { parsed: false }
  | { parsed: true; accepted: boolean; sortObligations: boolean; results: Array<{ value: Value } | { throws: Value } | null> };
type NodeResult = { returns: unknown } | { throws: string; thrown: unknown };

/** What Node threw, as `tolean interpret` writes it: an `Error` as its class,
 * its message and its own enumerable properties, which are the fields of an
 * error class, and any other value as itself. */
function shownThrow(x: unknown): string {
  if (x instanceof Error) {
    const fields: Array<[string, Value]> = [
      ['message', encode(x.message)],
      ...Object.entries(x).map(([k, v]): [string, Value] => [k, encode(v)]),
    ];
    return canonical({ error: [x.constructor.name, fields] });
  }
  return shown(x);
}

/** `x` as text, or why it is no value of the subset. */
function shown(x: unknown): string {
  try {
    return canonical(encode(x));
  } catch (e) {
    return e instanceof Error ? e.message : String(e);
  }
}

test('top-level literal constants and local shadows agree with Node', async () => {
  const source = readFileSync(new URL(
    './corpus/translate/accept/topLevelLiterals.ts', import.meta.url,
  ), 'utf8');
  const inputs = fc.sample(fc.integer({ min: -1000, max: 1000 }), { seed, numRuns: 50 });
  const calls = [
    ...inputs.flatMap(n => [
      { function: 'clamp', args: [n] },
      { function: 'parameterShadow', args: [n] },
    ]),
    ...['minimum', 'big', 'label', 'flag', 'nothing', 'negativeZero', 'numberModelShadow', 'localShadow', 'later']
      .map(name => ({ function: name, args: [] as Array<unknown> })),
  ];
  const run = spawnSync(tolean, ['interpret'], {
    input: JSON.stringify({ programs: [{ source, calls: calls.map(call => ({
      function: call.function, args: call.args.map(encode),
    })) }] }), encoding: 'utf8',
  });
  expect(run.status, run.stderr).toBe(0);
  const result = (JSON.parse(run.stdout) as { programs: Array<Interpreted> }).programs[0];
  expect(result?.parsed).toBe(true);
  if (!result?.parsed) throw new Error('literal constants did not parse');
  expect(result.accepted).toBe(true);
  const dir = mkdtempSync(join(tmpdir(), 'tolean-literal-constants-'));
  const path = join(dir, 'main.mjs');
  writeFileSync(path, ts.transpileModule(source, {
    compilerOptions: { target: ts.ScriptTarget.ESNext, module: ts.ModuleKind.ESNext },
  }).outputText);
  const mod = await import(pathToFileURL(path).href) as Record<string, (...args: Array<unknown>) => unknown>;
  for (const [index, call] of calls.entries()) {
    expect(result.results[index]).toEqual({ value: encode(mod[call.function]!(...call.args)) });
  }
});

test('top-level literal constants resolve through imports and re-exports as Node does', async () => {
  const files = [
    { path: 'origin.ts', source: `
const PRIVATE = 17n;
export const VALUE: bigint = 23n;
export const TEXT = "constant";
export { PRIVATE as exposed };
` },
    { path: 'barrel.ts', source: `
export { VALUE as renamed, TEXT, exposed } from "./origin.ts";
` },
    { path: 'relay.ts', source: `
export { renamed as forwarded, TEXT, exposed } from "./barrel.ts";
` },
  ];
  const source = `
export function beforeImport(): bigint { return VALUE; }
import { VALUE } from "./origin.ts";
import { forwarded as RENAMED, TEXT, exposed } from "./relay.ts";
export function direct(): bigint { return VALUE; }
export function renamed(): bigint { return RENAMED; }
export function text(): string { return TEXT; }
export function localExport(): bigint { return exposed; }
export function shadow(VALUE: bigint): bigint { return VALUE; }
`;
  const calls = [
    ...['beforeImport', 'direct', 'renamed', 'text', 'localExport'].map(name => ({
      function: name, args: [] as Array<unknown>,
    })),
    ...fc.sample(fc.bigInt(), { seed, numRuns: 20 }).map(value => ({
      function: 'shadow', args: [value],
    })),
  ];
  const run = spawnSync(tolean, ['interpret'], {
    input: JSON.stringify({ programs: [{
      source, files, calls: calls.map(call => ({
        function: call.function, args: call.args.map(encode),
      })),
    }] }), encoding: 'utf8',
  });
  expect(run.status, run.stderr).toBe(0);
  const result = (JSON.parse(run.stdout) as { programs: Array<Interpreted> }).programs[0];
  expect(result?.parsed).toBe(true);
  if (!result?.parsed) throw new Error('constant imports did not parse');
  expect(result.accepted).toBe(true);
  const dir = mkdtempSync(join(tmpdir(), 'tolean-literal-constant-imports-'));
  for (const file of [...files, { path: 'main.ts', source }]) {
    const js = ts.transpileModule(file.source, {
      compilerOptions: { target: ts.ScriptTarget.ESNext, module: ts.ModuleKind.ESNext },
    }).outputText.replace(/(from\s+["'][^"']*)\.ts(["'])/g, '$1.mjs$2');
    writeFileSync(join(dir, file.path.replace(/\.ts$/, '.mjs')), js);
  }
  const mod = await import(pathToFileURL(join(dir, 'main.mjs')).href) as
    Record<string, (...args: Array<unknown>) => unknown>;
  for (const [index, call] of calls.entries()) {
    expect(result.results[index]).toEqual({ value: encode(mod[call.function]!(...call.args)) });
  }
});

// Plan step 33: an arrow function that a call of a named function passes is a
// function value, which copies the primitives and function values it reads.
// The interpreter gives no value where the copy could differ from what Node
// reads: a binding that the function assigns, a captured collection, or a
// read in the temporal dead zone, also of a local that hides a module
// constant. A function that makes no other trouble runs as written, so a
// function value finds a module constant and runs inside a local function.
// The copy lists each name once, in sorted order, so a block that hides a
// parameter gives the copy the inner binding.
test('function values agree with Node', async () => {
  const source = `
function apply(f: (x: bigint) => bigint, x: bigint): bigint { return f(x); }
function twice(f: (x: bigint) => bigint, x: bigint): bigint { return f(f(x)); }
function compose(f: (x: bigint) => bigint, g: (x: bigint) => bigint, x: bigint): bigint {
  return apply((y: bigint) => f(g(y)), x);
}
function kind(f: (x: bigint) => bigint): string { return typeof f; }
export function addK(k: bigint, x: bigint): bigint { return apply((y: bigint) => y + k, x); }
export function nested(k: bigint, x: bigint): bigint {
  const j = k * 2n;
  return compose((y: bigint) => y + j, (y: bigint) => y * k, x);
}
export function block(k: bigint, x: bigint): bigint {
  return twice((y: bigint) => { const z = y - k; return z * z; }, x);
}
export function loopCaptures(xs: bigint[]): bigint {
  let total = 0n;
  for (const x of xs) { total = total + apply((y: bigint) => y * x, 2n); }
  return total;
}
export function throwsIn(k: bigint): bigint {
  return apply((y: bigint) => { if (y < 0n) { throw new Error("negative"); } return y; }, k);
}
export function typeOf(): string { return kind((y: bigint) => y); }
export function stale(k: bigint): bigint {
  let a = k;
  const r = apply((y: bigint) => y + a, 1n);
  a = a + 1n;
  return r;
}
function count(f: () => number): number { return f(); }
export function collection(xs: bigint[]): number { return count(() => xs.length); }
export function later(): bigint { const r = apply((y: bigint) => y + w, 1n); const w = 2n; return r; }
const m = 10n;
export function moduleRead(k: bigint): bigint { return apply((y: bigint) => y + m + k, 1n); }
export function moduleLater(): bigint { const r = apply((y: bigint) => y + m, 1n); const m = 2n; return r; }
export function inLocal(k: bigint, x: bigint): bigint {
  function inner(z: bigint): bigint { return apply((y: bigint) => y * k, z); }
  return inner(x) + 1n;
}
export function hidden(k: bigint, x: bigint): bigint {
  const b = 3n;
  if (x > 0n) { const k = x * 2n; return apply((y: bigint) => y + k * b, 1n); }
  return apply((y: bigint) => y + b * k, 1n);
}
`;
  const ints = fc.sample(fc.bigInt({ min: -50n, max: 50n }), { seed, numRuns: 20 });
  const given = [
    ...ints.flatMap((k, i) => {
      const x = ints[(i + 1) % ints.length]!;
      return [
        { function: 'addK', args: [k, x] },
        { function: 'nested', args: [k, x] },
        { function: 'block', args: [k, x] },
        { function: 'throwsIn', args: [k] },
        { function: 'moduleRead', args: [k] },
        { function: 'inLocal', args: [k, x] },
        { function: 'hidden', args: [k, x] },
      ];
    }),
    { function: 'loopCaptures', args: [ints] },
    { function: 'typeOf', args: [] },
  ];
  const refused = [
    { function: 'stale', args: [3n] },
    { function: 'collection', args: [[1n, 2n]] },
    { function: 'later', args: [] },
    { function: 'moduleLater', args: [] },
  ];
  const calls = [...given, ...refused];
  const run = spawnSync(tolean, ['interpret'], {
    input: JSON.stringify({ programs: [{ source, calls: calls.map(call => ({
      function: call.function, args: call.args.map(encode),
    })) }] }), encoding: 'utf8',
  });
  expect(run.status, run.stderr).toBe(0);
  const result = (JSON.parse(run.stdout) as { programs: Array<Interpreted> }).programs[0];
  if (!result?.parsed) throw new Error('function values did not parse');
  const dir = mkdtempSync(join(tmpdir(), 'tolean-function-values-'));
  const path = join(dir, 'main.mjs');
  writeFileSync(path, ts.transpileModule(source, {
    compilerOptions: { target: ts.ScriptTarget.ESNext, module: ts.ModuleKind.ESNext },
  }).outputText);
  const mod = await import(pathToFileURL(path).href) as Record<string, (...args: Array<unknown>) => unknown>;
  for (const [index, call] of given.entries()) {
    let expected: unknown;
    try {
      expected = { value: encode(mod[call.function]!(...call.args)) };
    } catch (e) {
      expected = { throws: JSON.parse(shownThrow(e)) as unknown };
    }
    expect(result.results[index], call.function).toEqual(expected);
  }
  for (const [index, call] of refused.entries()) {
    expect(result.results[given.length + index], call.function).toBeNull();
  }
  rmSync(dir, { recursive: true, force: true });
});

// Plan step 33: the translator admits an arrow function that a call passes to
// a parameter of a function type. These are the functions of
// corpus/translate/accept/functionValues.ts that take no function value.
test('admitted function values agree with Node', async () => {
  const source = readFileSync(join(import.meta.dirname, 'corpus/translate/accept/functionValues.ts'), 'utf8');
  const ints = fc.sample(fc.bigInt({ min: -50n, max: 50n }), { seed, numRuns: 20 });
  const calls = [
    ...ints.flatMap((k, i) => {
      const x = ints[(i + 1) % ints.length]!;
      return [
        { function: 'inc', args: [x] },
        { function: 'addTo', args: [k, x] },
        { function: 'product', args: [k, x] },
        { function: 'greet', args: [`n${k}`] },
        { function: 'nested', args: [x] },
      ];
    }),
    { function: 'clamp', args: [ints[0]!, ints] },
  ];
  const run = spawnSync(tolean, ['interpret'], {
    input: JSON.stringify({ programs: [{ source, calls: calls.map(call => ({
      function: call.function, args: call.args.map(encode),
    })) }] }), encoding: 'utf8',
  });
  expect(run.status, run.stderr).toBe(0);
  const result = (JSON.parse(run.stdout) as { programs: Array<Interpreted> }).programs[0];
  if (!result?.parsed) throw new Error('function values did not parse');
  const dir = mkdtempSync(join(tmpdir(), 'tolean-admitted-function-values-'));
  const path = join(dir, 'main.mjs');
  writeFileSync(path, ts.transpileModule(source, {
    compilerOptions: { target: ts.ScriptTarget.ESNext, module: ts.ModuleKind.ESNext },
  }).outputText);
  const mod = await import(pathToFileURL(path).href) as Record<string, (...args: Array<unknown>) => unknown>;
  for (const [index, call] of calls.entries()) {
    expect(result.results[index], call.function).toEqual({ value: encode(mod[call.function]!(...call.args)) });
  }
  rmSync(dir, { recursive: true, force: true });
});

// Plan step 33: the translator admits a parameter of a function type, which
// the function may call, pass on to another such parameter, or call in an
// array callback, a loop or a local function. These are the forms of
// corpus/translate/accept/functionParameters.ts, driven by calls that pass
// arrow functions.
test('function-typed parameters agree with Node', async () => {
  const source = `
function apply(f: (x: bigint) => bigint, x: bigint): bigint { return f(x); }
function twice(f: (x: bigint) => bigint, x: bigint): bigint { return apply(f, apply(f, x)); }
function pick(useFirst: boolean, f: (x: bigint) => bigint, g: (x: bigint) => bigint): bigint {
  return apply(useFirst ? f : g, 1n);
}
function shout(message: () => string): string { return message() + "!"; }
function sumWith(xs: bigint[], weight: (x: bigint, scale: number) => bigint): bigint {
  let total = 0n;
  for (const x of xs) total += weight(x, 2);
  return total;
}
function mapWith(xs: bigint[], f: (x: bigint) => bigint): bigint[] { return xs.map((x) => f(x)); }
function firstMatch(xs: string[], keep: (s: string) => boolean): string | null {
  for (const s of xs) { if (keep(s)) return s; }
  return null;
}
function viaLocal(f: (x: bigint) => bigint): bigint {
  function inner(): bigint { return f(1n); }
  return inner();
}
export function runTwice(k: bigint, x: bigint): bigint { return twice((y: bigint) => y * 2n + k, x); }
export function runPick(b: boolean, k: bigint): bigint { return pick(b, (y: bigint) => y + k, (y: bigint) => y - k); }
export function runShout(s: string): string { return shout(() => s); }
export function runSum(xs: bigint[], k: bigint): bigint {
  return sumWith(xs, (x: bigint, scale: number) => x * BigInt(scale) + k);
}
export function runMap(xs: bigint[], k: bigint): bigint[] { return mapWith(xs, (y: bigint) => y * k); }
export function runFirst(xs: string[], p: string): string | null { return firstMatch(xs, (s: string) => s.startsWith(p)); }
export function runLocal(k: bigint): bigint { return viaLocal((y: bigint) => y + k); }
`;
  const ints = fc.sample(fc.bigInt({ min: -50n, max: 50n }), { seed, numRuns: 20 });
  const words = ['apple', 'avocado', 'banana', 'blueberry', ''];
  const given = [
    ...ints.flatMap((k, i) => {
      const x = ints[(i + 1) % ints.length]!;
      return [
        { function: 'runTwice', args: [k, x] },
        { function: 'runPick', args: [i % 2 === 0, k] },
        { function: 'runSum', args: [ints.slice(0, i % 5), k] },
        { function: 'runMap', args: [ints.slice(i % 7), k] },
        { function: 'runLocal', args: [k] },
      ];
    }),
    ...words.map(w => ({ function: 'runShout', args: [w] })),
    ...['a', 'b', 'c', ''].map(p => ({ function: 'runFirst', args: [words, p] })),
  ];
  const run = spawnSync(tolean, ['interpret'], {
    input: JSON.stringify({ programs: [{ source, calls: given.map(call => ({
      function: call.function, args: call.args.map(encode),
    })) }] }), encoding: 'utf8',
  });
  expect(run.status, run.stderr).toBe(0);
  const result = (JSON.parse(run.stdout) as { programs: Array<Interpreted> }).programs[0];
  if (!result?.parsed) throw new Error('function-typed parameters did not parse');
  const dir = mkdtempSync(join(tmpdir(), 'tolean-function-parameters-'));
  const path = join(dir, 'main.mjs');
  writeFileSync(path, ts.transpileModule(source, {
    compilerOptions: { target: ts.ScriptTarget.ESNext, module: ts.ModuleKind.ESNext },
  }).outputText);
  const mod = await import(pathToFileURL(path).href) as Record<string, (...args: Array<unknown>) => unknown>;
  for (const [index, call] of given.entries()) {
    const expected = { value: encode(mod[call.function]!(...call.args)) };
    expect(result.results[index], call.function).toEqual(expected);
  }
  rmSync(dir, { recursive: true, force: true });
});

test('top-level constant expressions and readonly values agree with Node', async () => {
  const keys = ['low', 'high', 'mid', 'a', 'e', ''];
  const fixtures: Array<{ file: string; source?: string; calls: Array<{ function: string; args: Array<unknown> }> }> = [
    {
      // corpus/translate/reject/topLevelNumberExpressions.ts without its
      // 'as const' on (BASE + 1), which TypeScript refuses (TS1355).
      file: 'number expressions',
      source: [
        'const BASE = 10;',
        'const LIMIT = BASE * 2 + 1;',
        'const HALF = LIMIT / 2;',
        'const SHIFTED = BASE << 3 >> 1 >>> 0;',
        'const MASK = BASE & 6 | 1 ^ 3;',
        'const NEG = -BASE;',
        'const NEGATIVE_ZERO = -(BASE - BASE);',
        'const PAREN = (BASE + 1);',
        'export function numbers(): number { return LIMIT + HALF + NEG + PAREN + SHIFTED + MASK; }',
        'export function negativeZero(): number { return NEGATIVE_ZERO; }',
        'export function scaled(n: number): number { return n * LIMIT - HALF; }',
      ].join('\n'),
      calls: [
        ...['numbers', 'negativeZero']
          .map(name => ({ function: name, args: [] as Array<unknown> })),
        ...fc.sample(fc.integer({ min: -1000, max: 1000 }), { seed, numRuns: 20 })
          .map(n => ({ function: 'scaled', args: [n] as Array<unknown> })),
      ],
    },
    {
      file: 'topLevelTextExpressions.ts',
      calls: ['label', 'bigints'].map(name => ({ function: name, args: [] as Array<unknown> })),
    },
    {
      file: 'topLevelBigintArithmetic.ts',
      calls: ['quotient', 'negQuotient', 'negDivisor', 'remainder', 'negRemainder', 'remainderNegDivisor', 'powers']
        .map(name => ({ function: name, args: [] as Array<unknown> })),
    },
    {
      file: 'topLevelBigintComputedGuards.ts',
      calls: ['quotient', 'negQuotient', 'negDivisor', 'remainder', 'negRemainder', 'remainderNegDivisor', 'powers']
        .map(name => ({ function: name, args: [] as Array<unknown> })),
    },
    {
      file: 'topLevelBigintComputedNested.ts',
      calls: ['notEqual', 'ordered', 'chosen', 'chosenLate', 'maybe', 'list', 'nullableList', 'pair', 'nested']
        .map(name => ({ function: name, args: [] as Array<unknown> })),
    },
    {
      file: 'topLevelNumberNegatedDivision.ts',
      calls: ['half', 'negZero', 'negZeroIsZero', 'negZeroInverse', 'negZeroDividend', 'negInfinity', 'notANumber', 'chosen']
        .map(name => ({ function: name, args: [] as Array<unknown> })),
    },
    {
      file: 'topLevelBooleanExpressions.ts',
      calls: ['flags', 'pick'].map(name => ({ function: name, args: [] as Array<unknown> })),
    },
    {
      file: 'topLevelReadonlyValues.ts',
      calls: ['defaultLimit', 'total', 'names'].map(name => ({ function: name, args: [] as Array<unknown> })),
    },
    {
      file: 'topLevelMapTable.ts',
      calls: [
        { function: 'total', args: [] },
        ...keys.map(key => ({ function: 'known', args: [key] as Array<unknown> })),
      ],
    },
    {
      file: 'topLevelSetTable.ts',
      calls: [
        { function: 'count', args: [] },
        ...keys.map(key => ({ function: 'isVowel', args: [key] as Array<unknown> })),
      ],
    },
    {
      file: 'topLevelDestructuring.ts',
      calls: fc.sample(fc.integer({ min: -10, max: 10 }), { seed, numRuns: 20 })
        .map(n => ({ function: 'clamp', args: [n] as Array<unknown> })),
    },
    {
      file: 'topLevelDestructuringComputedBigint.ts',
      calls: ['quotient', 'power', 'remainder', 'nested'].map(name => ({ function: name, args: [] as Array<unknown> })),
    },
    {
      // TypeScript types a const-asserted literal by the mutable annotation
      // that it fills, and a readonly annotation may receive a constant.
      file: 'readonly controls',
      source: [
        'const XS: number[] = [1, 2] as const;',
        'const T: readonly [ReadonlySet<number>, number] = [new Set([1, 2]), 3];',
        'const P: readonly [number, string] = [4, "s"];',
        'const [A]: readonly [number, string] = P;',
        'const [B] = P;',
        'export function read(): number { return XS.length + T[1] + A + B; }',
      ].join('\n'),
      calls: [{ function: 'read', args: [] }],
    },
    {
      // Main accepts these, and tsc does too: a source with a mutable
      // declared type, or a fresh literal, may fill a mutable type.
      file: 'mutable sources',
      source: [
        'interface Box { readonly xs: number[]; readonly n: number; }',
        'interface Pair { readonly xs: ReadonlyArray<number>; n: number; }',
        'const XS: number[] = [1, 2] as const;',
        'const YS: number[] = XS;',
        'const ZS = XS;',
        'const WS: number[] = ZS;',
        'const P: [number, string] = [4, "s"] as const;',
        'const Q: [number, string] = P;',
        'const [A, B]: [number, string] = P;',
        'const R: [number, string] = [5, "t"] as const;',
        'const C: [number, string] = false ? P : R;',
        'const RO: ReadonlyArray<number> = [7];',
        'const BOX: Box = { xs: XS, n: 1 } as const;',
        'const FRESH: Box = { xs: [1, 2, 3], n: 2 } as const;',
        'const PAIR: Pair = { xs: RO, n: 3 } as const;',
        'const N = -1 as const;',
        'const LIST = ([1, 2]) as const;',
        'const Q2 = ((P));',
        'const [D]: [number, string] = Q2;',
        'const M2 = true ? P : R;',
        'const [E]: [number, string] = M2;',
        'type Inner = readonly [readonly [number, number], number];',
        'const NEST: Inner = [[1, 2], 3];',
        'const [, F]: Inner = NEST;',
        'const [G, H]: readonly [number, string] = [4, "s"] as const;',
        'export function read(): number {',
        '  return YS.length + WS.length + Q[0] + A + C[0] + BOX.xs.length + FRESH.xs.length + PAIR.n + N + LIST.length +',
        '    D + E + F + G + H.length;',
        '}',
      ].join('\n'),
      calls: [{ function: 'read', args: [] }],
    },
    {
      // The certificate cannot yet link `Map.get` (as for a local map), so
      // this one has no fixture file.
      file: 'map get',
      source: [
        'const LIMITS: ReadonlyMap<string, number> = new Map([["low", 1], ["high", 9], ["low", 3]]);',
        'const EMPTY: ReadonlySet<number> = new Set();',
        'const [FOUR]: readonly [number, string] = [4, "four"];',
        'export function limit(key: string): number { return (LIMITS.get(key) ?? 0) + EMPTY.size + FOUR; }',
      ].join('\n'),
      calls: keys.map(key => ({ function: 'limit', args: [key] as Array<unknown> })),
    },
  ];
  for (const fixture of fixtures) {
    const source = fixture.source ??
      readFileSync(new URL(`./corpus/translate/accept/${fixture.file}`, import.meta.url), 'utf8');
    const run = spawnSync(tolean, ['interpret'], {
      input: JSON.stringify({ programs: [{ source, calls: fixture.calls.map(call => ({
        function: call.function, args: call.args.map(encode),
      })) }] }), encoding: 'utf8',
    });
    expect(run.status, run.stderr).toBe(0);
    const result = (JSON.parse(run.stdout) as { programs: Array<Interpreted> }).programs[0];
    expect(result?.parsed).toBe(true);
    if (!result?.parsed) throw new Error(`${fixture.file} did not parse`);
    expect(result.accepted).toBe(true);
    const dir = mkdtempSync(join(tmpdir(), 'tolean-constant-expressions-'));
    const path = join(dir, 'main.mjs');
    writeFileSync(path, ts.transpileModule(source, {
      compilerOptions: { target: ts.ScriptTarget.ESNext, module: ts.ModuleKind.ESNext },
    }).outputText);
    const mod = await import(pathToFileURL(path).href) as Record<string, (...args: Array<unknown>) => unknown>;
    for (const [index, call] of fixture.calls.entries()) {
      expect(result.results[index]).toEqual({ value: encode(mod[call.function]!(...call.args)) });
    }
  }
});

test('the translator refuses constant initializers that depend on time, order or aliasing', () => {
  // Main accepts a readonly constant in a mutable place when the module has
  // no table and no pattern, and such a module keeps main's behavior. So
  // these refusals put a pattern in the module.
  const PATTERN = 'const [Z0, Z1]: readonly [number, number] = [0, 1];\n';
  const sources = [
    'const A = Date.now();\nexport function read(): number { return A; }',
    'const A = Math.random();\nexport function read(): number { return A; }',
    'const A = B + 1;\nconst B = 2;\nexport function read(): number { return A; }',
    'const A = A + 1;\nexport function read(): number { return A; }',
    'const A = NaN;\nexport function read(): number { return A; }',
    'const A: number | null = null;\nconst B = A ?? 1;\nexport function read(): number { return B; }',
    'const XS: Array<number> = [1, 2];\nexport function read(): number { return XS.length; }',
    'const XS = [1, 2];\nexport function read(): number { return XS.length; }',
    'const XS = [...[1]] as const;\nexport function read(): number { return XS.length; }',
    'interface T { name: string; }\nconst V: T = { name: "a" };\nexport function read(): string { return V.name; }',
    'const M: Map<string, number> = new Map([["a", 1]]);\nexport function read(): number { return M.size; }',
    'const M = new Map([["a", 1]]);\nexport function read(): number { return M.size; }',
    'const PAIRS = [["a", 1]] as const;\nconst M: ReadonlyMap<string, number> = new Map(PAIRS);\nexport function read(): number { return M.size; }',
    'const S: ReadonlySet<number> = new Set([...[1]]);\nexport function read(): number { return S.size; }',
    'let [A] = [1] as const;\nexport function read(): number { return A; }',
    'const [A, ...R]: readonly [number, number] = [1, 2];\nexport function read(): number { return A; }',
    'const [A] = [1, 2] as const;\nexport function read(): number { return A; }',
    'const { a } = { a: [1] };\nexport function read(): number { return a.length; }',
    'const PAIR: readonly [number, string] = [4, "four"];\nconst { length } = PAIR;\nexport function read(): number { return length; }',
    // TypeScript refuses `as const` on a `new` expression (TS1355), and
    // `as const` on an array does not make a table inside it readonly.
    'const M: Map<string, number> = new Map([["a", 1]]) as const;\nexport function read(): number { return M.size; }',
    'const M: ReadonlyMap<string, number> = new Map([["a", 1]]) as const;\nexport function read(): number { return M.size; }',
    'const S = new Set<number>([1]) as const;\nexport function read(): number { return S.size; }',
    'const T = [new Set<number>([1])] as const;\nexport function read(): number { return T.length; }',
    // A readonly constant cannot fill a mutable annotation (TS4104, TS2740).
    'const P: readonly [number, string] = [4, "s"];\nconst [A, B]: [number, string] = P;\nexport function read(): number { return A; }',
    PATTERN + 'const P: readonly [number, string] = [4, "s"];\nconst Q: [number, string] = P;\nexport function read(): number { return Q[0]; }',
    'const M: ReadonlyMap<string, number> = new Map([["a", 1]]);\nconst N: Map<string, number> = M;\nexport function read(): number { return N.size; }',
    // Parentheses do not hide the operand of `as const` (TS1355).
    'const M: ReadonlyMap<string, number> = (new Map([["a", 1]])) as const;\nexport function read(): number { return M.size; }',
    'const S: ReadonlySet<number> = ((new Set([1]))) as const;\nexport function read(): number { return S.size; }',
    'const T: readonly [ReadonlySet<number>, number] = [(new Set([1])) as const, 2];\nexport function read(): number { return T[1]; }',
    'const S: ReadonlySet<number> = (true ? new Set([1]) : new Set([2])) as const;\nexport function read(): number { return S.size; }',
    // A source whose declared or inferred type is readonly cannot fill a
    // mutable type (TS4104), also through an alias, a field or a pattern.
    PATTERN + 'const P = [1, 2] as const;\nconst Q: number[] = P;\nexport function read(): number { return Q.length; }',
    'const P: readonly [number, string] = [4, "s"];\nconst Q = P;\nconst [A, B]: [number, string] = Q;\nexport function read(): number { return A; }',
    PATTERN + 'const P: readonly [number, string] = [4, "s"];\nconst R: [number, string] = [5, "t"] as const;\nconst Q: [number, string] = true ? R : P;\nexport function read(): number { return Q[0]; }',
    PATTERN + 'interface Box { readonly xs: number[]; readonly n: number; }\nconst XS: ReadonlyArray<number> = [1, 2];\nconst B: Box = { xs: XS, n: 1 } as const;\nexport function read(): number { return B.n; }',
    'const [P, N]: readonly [readonly [number, number], number] = [[1, 2], 3];\nconst Q: [number, number] = P;\nexport function read(): number { return Q[0] + N; }',
    PATTERN + 'type Pair = [number, string];\nconst P: readonly [number, string] = [4, "s"];\nconst Q: Pair = P;\nexport function read(): number { return Q[0]; }',
    // The source analysis fails closed: parentheses, conditionals, field
    // aliases, long alias chains and target aliases keep a readonly source.
    'const P: readonly [number, string] = [4, "s"];\nconst Q = ((P));\nconst [A, B]: [number, string] = Q;\nexport function read(): number { return A; }',
    'const P: readonly [number, string] = [4, "s"];\nconst R: [number, string] = [5, "t"] as const;\nconst Q = true ? R : P;\nconst [A, B]: [number, string] = Q;\nexport function read(): number { return A; }',
    'interface Box { readonly xs: readonly [number, number]; readonly n: number; }\ntype B2 = Box;\nconst B: B2 = { xs: [1, 2], n: 1 };\nconst { xs } = B;\nconst YS: [number, number] = xs;\nexport function read(): number { return YS[0]; }',
    ['const P: readonly [number, string] = [4, "s"];', 'const A0 = P;',
      ...Array.from({ length: 40 }, (_, i) => `const A${i + 1} = A${i};`),
      'const [X, Y]: [number, string] = A40;', 'export function read(): number { return X; }'].join('\n'),
    'type T = readonly [[number, number], number];\nconst P: readonly [readonly [number, number], number] = [[1, 2], 3];\nconst [A, B]: T = P;\nexport function read(): number { return B; }',
    'const P: readonly [readonly [number, number], number] = [[1, 2], 3];\nconst [A, B]: readonly [[number, number], number] = P;\nexport function read(): number { return B; }',
    // `as const` on an operand that is not a literal, in a new table or
    // pattern form (TS1355).
    'const M: ReadonlyMap<string, number> = new Map([["a", 1]]);\nconst N: ReadonlyMap<string, number> = M as const;\nexport function read(): number { return N.size; }',
    'const P: readonly [number, string] = [4, "s"];\nconst [A, B]: readonly [number, string] = P as const;\nexport function read(): number { return A; }',
    'const M: ReadonlyMap<string, number> = new Map([["a", 1]]);\nconst N: ReadonlyMap<string, number> = (true ? M : M) as const;\nexport function read(): number { return N.size; }',
    // A computed bigint divisor of zero or a negative exponent throws in JS.
    'const D = 1n - 1n;\nconst [A, B]: readonly [bigint, bigint] = [6n / D, 0n];\nexport function read(): number { return 0; }',
    'const D = 2n - 3n;\nconst [A, B]: readonly [bigint, bigint] = [2n ** D, 1n];\nexport function read(): number { return 0; }',
  ];
  const run = spawnSync(tolean, ['interpret'], {
    input: JSON.stringify({ programs: sources.map(source => ({
      source, calls: [{ function: 'read', args: [] }],
    })) }), encoding: 'utf8',
  });
  expect(run.status, run.stderr).toBe(0);
  const results = (JSON.parse(run.stdout) as { programs: Array<Interpreted> }).programs;
  for (const [index, result] of results.entries()) {
    expect(result?.parsed, sources[index]).toBe(true);
    if (!result?.parsed) continue;
    expect(result.accepted, sources[index]).toBe(false);
  }
});

// The review probes of the module constant tables, with tsc's diagnostics,
// main's verdict and the translator's verdict. A probe that tsc refuses
// stays refused, unless main accepted the same program, because a module
// that main accepts keeps main's behavior. Each accepted probe returns what
// Node returns.
test('the review probes of module constant tables keep their verdicts and agree with Node', async () => {
  const probes = JSON.parse(readFileSync(new URL('./constantTableProbes.json', import.meta.url), 'utf8')) as
    Array<{ name: string; source: string; tsc: Array<number>; mainAccepted: boolean; accepted: boolean }>;
  const run = spawnSync(tolean, ['interpret'], {
    input: JSON.stringify({ programs: probes.map(probe => ({
      source: probe.source, calls: [{ function: 'read', args: [] }],
    })) }), encoding: 'utf8',
  });
  expect(run.status, run.stderr).toBe(0);
  const results = (JSON.parse(run.stdout) as { programs: Array<Interpreted> }).programs;
  for (const [index, probe] of probes.entries()) {
    const result = results[index];
    if (probe.tsc.length > 0 && probe.accepted) expect(probe.mainAccepted, probe.name).toBe(true);
    // TypeScript refuses 'as const' on an operand that is not a literal
    // (TS1355), and so does the translator, in every module.
    if (probe.tsc.includes(1355)) expect(probe.accepted, probe.name).toBe(false);
    if (probe.mainAccepted && probe.tsc.length === 0) expect(probe.accepted, probe.name).toBe(true);
    if (!result?.parsed) {
      expect(probe.accepted, probe.name).toBe(false);
      continue;
    }
    expect(result.accepted, probe.name).toBe(probe.accepted);
    if (!result.accepted) continue;
    const dir = mkdtempSync(join(tmpdir(), 'tolean-table-probe-'));
    const path = join(dir, 'main.mjs');
    writeFileSync(path, ts.transpileModule(probe.source, {
      compilerOptions: { target: ts.ScriptTarget.ESNext, module: ts.ModuleKind.ESNext },
    }).outputText);
    const mod = await import(pathToFileURL(path).href) as { read: () => unknown };
    expect(result.results, probe.name).toEqual([{ value: encode(mod.read()) }]);
  }
});

test('a module binding named undefined still resolves as Node does', async () => {
  const source = `
const undefined = 1n;
export function value(): bigint { return undefined; }
`;
  const run = spawnSync(tolean, ['interpret'], {
    input: JSON.stringify({ programs: [{
      source, calls: [{ function: 'value', args: [] }],
    }] }), encoding: 'utf8',
  });
  expect(run.status, run.stderr).toBe(0);
  const result = (JSON.parse(run.stdout) as { programs: Array<Interpreted> }).programs[0];
  expect(result?.parsed).toBe(true);
  if (!result?.parsed) throw new Error('the module binding named undefined did not parse');
  // The translator reserves this name, but the interpreter still observes it.
  expect(result.accepted).toBe(false);
  const dir = mkdtempSync(join(tmpdir(), 'tolean-module-undefined-'));
  const path = join(dir, 'main.mjs');
  writeFileSync(path, ts.transpileModule(source, {
    compilerOptions: { target: ts.ScriptTarget.ESNext, module: ts.ModuleKind.ESNext },
  }).outputText);
  const mod = await import(pathToFileURL(path).href) as { value: () => bigint };
  expect(mod.value()).toBe(1n);
  expect(result.results).toEqual([{ value: encode(mod.value()) }]);
});

test('top-level bigint divisions by 0n and negative powers stay refused, literal or computed, where Node throws', async () => {
  const sources = [
    '6n / 0n', '6n % 0n', '2n ** -1n', '-(6n) % -(0n)',
    'D / (D - D)', '7n % (D - 2n)', '2n ** (D - 3n)', '(D ** 2n) / (D * D - 4n)',
    '!(6n / (D - D) === 1n)', 'D > 1n ? 6n % (D - D) : 1n', '6n / D > 2n && 2n ** -D === 1n',
  ].map(value => `const D = 2n;\nconst A = ${value};\nexport function read(): bigint { return A; }\n`);
  const run = spawnSync(tolean, ['interpret'], {
    input: JSON.stringify({ programs: sources.map(source => ({
      source, calls: [{ function: 'read', args: [] }],
    })) }), encoding: 'utf8',
  });
  expect(run.status, run.stderr).toBe(0);
  const programs = (JSON.parse(run.stdout) as { programs: Array<Interpreted> }).programs;
  for (const [index, source] of sources.entries()) {
    const result = programs[index];
    expect(result?.parsed).toBe(true);
    if (!result?.parsed) throw new Error(`${source} did not parse`);
    expect(result.accepted).toBe(false);
    expect(result.results).toEqual([null]);
    const dir = mkdtempSync(join(tmpdir(), 'tolean-bigint-throws-'));
    const path = join(dir, 'main.mjs');
    writeFileSync(path, ts.transpileModule(source, {
      compilerOptions: { target: ts.ScriptTarget.ESNext, module: ts.ModuleKind.ESNext },
    }).outputText);
    await expect(import(pathToFileURL(path).href)).rejects.toThrow(RangeError);
  }
});

test('module constants do not bypass a local temporal dead zone or permit assignment', async () => {
  const source = `
const VALUE = 7n;
export function self(): bigint {
  const VALUE = VALUE;
  return VALUE;
}
export function later(): bigint {
  const result = VALUE;
  const VALUE = 2n;
  return result;
}
export function nestedSelf(): bigint {
  { const VALUE = VALUE; return VALUE; }
}
export function nestedLater(): bigint {
  { const result = VALUE; const VALUE = 2n; return result; }
}
export function helperSelf(): bigint {
  function inner(): bigint { const VALUE = VALUE; return VALUE; }
  return inner();
}
export function iterable(): bigint {
  for (const VALUE of [VALUE]) { }
  return VALUE;
}
export function assignment(): bigint {
  VALUE = 9n;
  return VALUE;
}
`;
  const names = ['self', 'later', 'nestedSelf', 'nestedLater', 'helperSelf', 'iterable', 'assignment'];
  const run = spawnSync(tolean, ['interpret'], {
    input: JSON.stringify({ programs: [{
      source, calls: names.map(name => ({ function: name, args: [] })),
    }] }), encoding: 'utf8',
  });
  expect(run.status, run.stderr).toBe(0);
  const result = (JSON.parse(run.stdout) as { programs: Array<Interpreted> }).programs[0];
  expect(result?.parsed).toBe(true);
  if (!result?.parsed) throw new Error('module constant shadow cases did not parse');
  expect(result.accepted).toBe(false);
  expect(result.results).toEqual(names.map(() => null));
  const dir = mkdtempSync(join(tmpdir(), 'tolean-module-constant-shadows-'));
  const path = join(dir, 'main.mjs');
  writeFileSync(path, ts.transpileModule(source, {
    compilerOptions: { target: ts.ScriptTarget.ESNext, module: ts.ModuleKind.ESNext },
  }).outputText);
  const mod = await import(pathToFileURL(path).href) as Record<string, () => unknown>;
  for (const name of names) {
    expect(mod[name]).toThrow(name === 'assignment' ? TypeError : ReferenceError);
  }
});

test('read-only try bodies and ignored catches agree with Node', async () => {
  const source = readFileSync(new URL('./corpus/translate/accept/tryCatch.ts', import.meta.url), 'utf8');
  const calls: Array<{ function: string; args: Array<unknown> }> = [];
  for (const value of [-19n, 0n, 27n, 2n ** 80n]) {
    for (const flag of [false, true]) calls.push({ function: 'recover', args: [flag, value] });
    calls.push({ function: 'entryScope', args: [value] });
    calls.push({ function: 'returnSkipsCatch', args: [value] });
  }
  calls.push({ function: 'handlerThrows', args: [] });
  calls.push({ function: 'returningBranch', args: [false] });
  calls.push({ function: 'returningBranch', args: [true] });
  const run = spawnSync(tolean, ['interpret'], {
    input: JSON.stringify({ programs: [{ source, calls: calls.map(c => ({
      function: c.function, args: c.args.map(encode),
    })) }] }),
    encoding: 'utf8',
  });
  expect(run.status, run.stderr).toBe(0);
  const result = (JSON.parse(run.stdout) as { programs: Array<Interpreted> }).programs[0];
  expect(result?.parsed).toBe(true);
  if (result === undefined || !result.parsed) throw new Error('try fixture did not parse');
  expect(result.accepted).toBe(true);
  const dir = mkdtempSync(join(tmpdir(), 'tolean-try-catch-'));
  const path = join(dir, 'index.mjs');
  writeFileSync(path, ts.transpileModule(source, {
    compilerOptions: { target: ts.ScriptTarget.ESNext, module: ts.ModuleKind.ESNext },
  }).outputText);
  const mod = await import(pathToFileURL(path).href) as Record<string, (...xs: Array<unknown>) => unknown>;
  for (const [i, call] of calls.entries()) {
    const fn = mod[call.function];
    if (fn === undefined) throw new Error(`missing export ${call.function}`);
    let actual: NodeResult;
    try {
      actual = { returns: fn(...call.args) };
    } catch (error) {
      actual = { throws: 'Error', thrown: error };
    }
    const expected = result.results[i];
    expect(expected).not.toBeNull();
    if (expected === undefined || expected === null) throw new Error('try fixture has no modeled result');
    if ('returns' in actual) {
      expect(expected).toEqual({ value: encode(actual.returns) });
    } else {
      expect('throws' in expected).toBe(true);
      if (!('throws' in expected)) throw new Error('handler error was not propagated');
      expect(canonical(expected.throws)).toBe(shownThrow(actual.thrown));
    }
  }
});

test('bigint ** with an exponent that is not a literal throws a RangeError as Node does', async () => {
  // Node's message for the RangeError is up to the engine, so the model's
  // error has no message, and the test compares only the class.
  const files = ['bigintPowRange.ts', 'bigintPowThrown.ts'];
  for (const file of files) {
    const source = readFileSync(new URL(`./corpus/translate/accept/${file}`, import.meta.url), 'utf8');
    const calls: Array<{ function: string; args: Array<unknown> }> = [];
    for (const a of [-3n, 0n, 2n, 5n]) {
      for (const b of [-2n, -1n, 0n, 1n, 3n]) {
        calls.push({ function: 'power', args: [a, b] });
        if (file === 'bigintPowRange.ts') {
          calls.push({ function: 'scaled', args: [a, b] });
          calls.push({ function: 'caller', args: [a, b] });
        }
      }
      if (file === 'bigintPowRange.ts') calls.push({ function: 'always', args: [a] });
    }
    const run = spawnSync(tolean, ['interpret'], {
      input: JSON.stringify({ programs: [{ source, calls: calls.map(c => ({
        function: c.function, args: c.args.map(encode),
      })) }] }),
      encoding: 'utf8',
    });
    expect(run.status, run.stderr).toBe(0);
    const result = (JSON.parse(run.stdout) as { programs: Array<Interpreted> }).programs[0];
    if (result === undefined || !result.parsed) throw new Error(`${file} did not parse`);
    expect(result.accepted).toBe(true);
    const dir = mkdtempSync(join(tmpdir(), 'tolean-bigint-pow-'));
    const path = join(dir, 'index.mjs');
    writeFileSync(path, ts.transpileModule(source, {
      compilerOptions: { target: ts.ScriptTarget.ESNext, module: ts.ModuleKind.ESNext },
    }).outputText);
    const mod = await import(pathToFileURL(path).href) as Record<string, (...xs: Array<unknown>) => unknown>;
    let ranges = 0;
    for (const [i, call] of calls.entries()) {
      const fn = mod[call.function];
      if (fn === undefined) throw new Error(`missing export ${call.function}`);
      const expected = result.results[i];
      if (expected === undefined || expected === null) throw new Error(`no modeled result for ${call.function}`);
      let returned: { value: unknown } | undefined;
      let thrown: unknown;
      try {
        returned = { value: fn(...call.args) };
      } catch (error) {
        thrown = error;
      }
      if (returned !== undefined) {
        expect(expected).toEqual({ value: encode(returned.value) });
      } else if (thrown instanceof RangeError) {
        ranges++;
        expect(expected).toEqual({ throws: { error: ['RangeError', []] } });
      } else {
        if (!('throws' in expected)) throw new Error(`${call.function} threw in Node only`);
        expect(canonical(expected.throws)).toBe(shownThrow(thrown));
      }
    }
    expect(ranges).toBeGreaterThan(0);
  }
});

test('BigInt(x) on a number throws a RangeError where Node does, and is exact otherwise', async () => {
  const source = readFileSync(new URL('./corpus/translate/accept/bigintOfNumber.ts', import.meta.url), 'utf8');
  // Integral doubles far past the safe range check that the model's integer
  // is exact; fractions, NaN and the infinities throw.
  const xs: Array<number> = [
    0, -0, 1, -1, 0.5, -2.5, 3, 2 ** 53, 2 ** 53 + 2, -(2 ** 60), 1e21, 1.5e300, -1.7976931348623157e308,
    5e-324, NaN, Infinity, -Infinity,
    ...fc.sample(fc.double(), { numRuns: 200, seed: 12 }),
    ...fc.sample(fc.integer({ min: -(2 ** 31), max: 2 ** 31 }), { numRuns: 50, seed: 13 }),
  ];
  const calls = xs.flatMap((x) => ['toBig', 'doubled', 'caller'].map((f) => ({ function: f, args: [x] })));
  const run = spawnSync(tolean, ['interpret'], {
    input: JSON.stringify({ programs: [{ source, calls: calls.map((c) => ({
      function: c.function, args: c.args.map(encode),
    })) }] }),
    encoding: 'utf8',
    maxBuffer: 64 * 1024 * 1024,
  });
  expect(run.status, run.stderr).toBe(0);
  const result = (JSON.parse(run.stdout) as { programs: Array<Interpreted> }).programs[0];
  if (result === undefined || !result.parsed) throw new Error('bigintOfNumber.ts did not parse');
  expect(result.accepted).toBe(true);
  const dir = mkdtempSync(join(tmpdir(), 'tolean-bigint-of-number-'));
  const path = join(dir, 'index.mjs');
  writeFileSync(path, ts.transpileModule(source, {
    compilerOptions: { target: ts.ScriptTarget.ESNext, module: ts.ModuleKind.ESNext },
  }).outputText);
  const mod = await import(pathToFileURL(path).href) as Record<string, (...xs: Array<unknown>) => unknown>;
  let ranges = 0;
  let large = 0;
  for (const [i, call] of calls.entries()) {
    const fn = mod[call.function];
    if (fn === undefined) throw new Error(`missing export ${call.function}`);
    const expected = result.results[i];
    if (expected === undefined || expected === null) throw new Error(`no modeled result for ${call.function}(${call.args[0]})`);
    try {
      const value = fn(...call.args);
      expect(expected, `${call.function}(${call.args[0]})`).toEqual({ value: encode(value) });
      if (typeof value === 'bigint' && (value > 2n ** 53n || value < -(2n ** 53n))) large++;
    } catch (error) {
      if (!(error instanceof RangeError)) throw error;
      ranges++;
      expect(expected, `${call.function}(${call.args[0]})`).toEqual({ throws: { error: ['RangeError', []] } });
    }
  }
  expect(ranges).toBeGreaterThan(0);
  expect(large).toBeGreaterThan(0);
});

test('a handler reads e.name and tests instanceof RangeError on a caught error as Node does', async () => {
  const source = readFileSync(new URL('./corpus/translate/accept/caughtRangeError.ts', import.meta.url), 'utf8');
  const calls: Array<{ function: string; args: Array<unknown> }> = [];
  for (const a of [-3n, 0n, 1n, 2n]) {
    for (const b of [-2n, -1n, 0n, 1n, 3n]) {
      calls.push({ function: 'power', args: [a, b] });
      for (const fail of [false, true]) {
        calls.push({ function: 'isRange', args: [a, b, fail] });
        calls.push({ function: 'both', args: [a, b, fail] });
      }
    }
  }
  const run = spawnSync(tolean, ['interpret'], {
    input: JSON.stringify({ programs: [{ source, calls: calls.map(c => ({
      function: c.function, args: c.args.map(encode),
    })) }] }),
    encoding: 'utf8',
  });
  expect(run.status, run.stderr).toBe(0);
  const result = (JSON.parse(run.stdout) as { programs: Array<Interpreted> }).programs[0];
  if (result === undefined || !result.parsed) throw new Error('caughtRangeError.ts did not parse');
  expect(result.accepted).toBe(true);
  const dir = mkdtempSync(join(tmpdir(), 'tolean-caught-range-'));
  const path = join(dir, 'index.mjs');
  writeFileSync(path, ts.transpileModule(source, {
    compilerOptions: { target: ts.ScriptTarget.ESNext, module: ts.ModuleKind.ESNext },
  }).outputText);
  const mod = await import(pathToFileURL(path).href) as Record<string, (...xs: Array<unknown>) => unknown>;
  const seen = new Set<string>();
  for (const [i, call] of calls.entries()) {
    const fn = mod[call.function];
    if (fn === undefined) throw new Error(`missing export ${call.function}`);
    const expected = result.results[i];
    if (expected === undefined || expected === null) throw new Error(`no modeled result for ${call.function}`);
    // Every function catches what its try body throws, so Node returns.
    const value = fn(...call.args);
    seen.add(String(value));
    expect(expected, `${call.function}(${call.args.join(', ')})`).toEqual({ value: encode(value) });
  }
  // Both kinds of error reach the handlers.
  for (const v of ['RangeError', 'Error', 'range RangeError', 'true', 'false']) expect(seen).toContain(v);
});

test('d.toISOString() gives the text that Node gives, and throws a RangeError on an invalid date', async () => {
  const source = readFileSync(new URL('./corpus/translate/accept/dateToISOString.ts', import.meta.url), 'utf8');
  // Years 0 and 9999 have four digits, and the years past them a sign and
  // six digits. The ends of the time range and the times just past them check
  // the invalid dates, as does NaN.
  const times: Array<number> = [
    0, -1, 1, 1.9, -1.5, 1709622489010, -62167219200000, -62167219200001, 253402300799999, 253402300800000,
    -8.64e15, 8.64e15, -8.64e15 - 1, 8.64e15 + 1, NaN, Infinity, -Infinity, 951782400000, 4107542400000,
  ];
  for (let i = 0; i < 40; i++) times.push(Math.round((Math.random() * 2 - 1) * 8.64e15));
  const calls = times.flatMap(t => [{ function: 'iso', args: [t] }, { function: 'isoYear', args: [t] }]);
  const run = spawnSync(tolean, ['interpret'], {
    input: JSON.stringify({ programs: [{ source, calls: calls.map(c => ({
      function: c.function, args: c.args.map(encode),
    })) }] }),
    encoding: 'utf8',
  });
  expect(run.status, run.stderr).toBe(0);
  const result = (JSON.parse(run.stdout) as { programs: Array<Interpreted> }).programs[0];
  if (result === undefined || !result.parsed) throw new Error('dateToISOString.ts did not parse');
  expect(result.accepted).toBe(true);
  const dir = mkdtempSync(join(tmpdir(), 'tolean-iso-'));
  const path = join(dir, 'index.mjs');
  writeFileSync(path, ts.transpileModule(source, {
    compilerOptions: { target: ts.ScriptTarget.ESNext, module: ts.ModuleKind.ESNext },
  }).outputText);
  const mod = await import(pathToFileURL(path).href) as Record<string, (...xs: Array<unknown>) => unknown>;
  let ranges = 0;
  for (const [i, call] of calls.entries()) {
    const fn = mod[call.function];
    if (fn === undefined) throw new Error(`missing export ${call.function}`);
    const expected = result.results[i];
    const label = `${call.function}(${call.args[0]})`;
    if (expected === undefined || expected === null) throw new Error(`no modeled result for ${label}`);
    try {
      const value = fn(...call.args);
      expect(expected, label).toEqual({ value: encode(value) });
    } catch (error) {
      if (!(error instanceof RangeError)) throw error;
      ranges++;
      expect(expected, label).toEqual({ throws: { error: ['RangeError', []] } });
    }
  }
  expect(ranges).toBeGreaterThan(0);
});

test('JSON.stringify of a date gives the text that Node gives', async () => {
  const source = readFileSync(new URL('./corpus/translate/accept/dateJSON.ts', import.meta.url), 'utf8');
  // Valid dates near the year boundaries of toISOString, and invalid ones,
  // which JSON.stringify writes as null.
  const times: Array<number> = [
    0, -1, 1709622489010, -62167219200001, 253402300800000, 8.64e15, -8.64e15 - 1, 8.64e15 + 1, NaN, Infinity,
  ];
  for (let i = 0; i < 20; i++) times.push(Math.round((Math.random() * 2 - 1) * 8.64e15));
  const calls = times.flatMap((t, i) => [
    { function: 'json', args: [t] },
    { function: 'jsonPair', args: [t, times[(i + 1) % times.length] ?? 0] },
  ]);
  const run = spawnSync(tolean, ['interpret'], {
    input: JSON.stringify({ programs: [{ source, calls: calls.map(c => ({
      function: c.function, args: c.args.map(encode),
    })) }] }),
    encoding: 'utf8',
  });
  expect(run.status, run.stderr).toBe(0);
  const result = (JSON.parse(run.stdout) as { programs: Array<Interpreted> }).programs[0];
  if (result === undefined || !result.parsed) throw new Error('dateJSON.ts did not parse');
  expect(result.accepted).toBe(true);
  const dir = mkdtempSync(join(tmpdir(), 'tolean-date-json-'));
  const path = join(dir, 'index.mjs');
  writeFileSync(path, ts.transpileModule(source, {
    compilerOptions: { target: ts.ScriptTarget.ESNext, module: ts.ModuleKind.ESNext },
  }).outputText);
  const mod = await import(pathToFileURL(path).href) as Record<string, (...xs: Array<unknown>) => unknown>;
  let nulls = 0;
  for (const [i, call] of calls.entries()) {
    const fn = mod[call.function];
    if (fn === undefined) throw new Error(`missing export ${call.function}`);
    const value = fn(...call.args);
    if (typeof value === 'string' && value.includes('null')) nulls++;
    expect(result.results[i], `${call.function}(${call.args.join(', ')})`).toEqual({ value: encode(value) });
  }
  expect(nulls).toBeGreaterThan(0);
});

test('assignments to for-of const bindings have no interpreter value', async () => {
  const cases = [
    {
      name: 'assign',
      source: `export function run(xs: ReadonlyArray<bigint>): bigint {
        for (const x of xs) { x = 3n; }
        return 0n;
      }`,
      args: [[1n]],
      nodeThrows: true,
    },
    {
      name: 'increment',
      source: `export function run(xs: ReadonlyArray<bigint>): bigint {
        for (const x of xs) { x++; }
        return 0n;
      }`,
      args: [[1n]],
      nodeThrows: true,
    },
    {
      name: 'postfix decrement',
      source: `export function run(xs: ReadonlyArray<bigint>): bigint {
        for (const x of xs) { x--; }
        return 0n;
      }`,
      args: [[1n]],
      nodeThrows: true,
    },
    {
      name: 'prefix decrement',
      source: `export function run(xs: ReadonlyArray<bigint>): bigint {
        for (const x of xs) { --x; }
        return 0n;
      }`,
      args: [[1n]],
      nodeThrows: true,
    },
    {
      name: 'destructure',
      source: `export function run(rows: ReadonlyArray<readonly [bigint]>): bigint {
        for (const [x] of rows) { x += 1n; }
        return 0n;
      }`,
      args: [[[1n]]],
      nodeThrows: true,
    },
    {
      name: 'nested loop writes the outer binding',
      source: `export function run(xs: ReadonlyArray<bigint>, ys: ReadonlyArray<bigint>): bigint {
        for (const x of xs) {
          for (const y of ys) { x--; }
        }
        return 0n;
      }`,
      args: [[1n], [1n]],
      nodeThrows: true,
    },
    {
      name: 'shadowed binding',
      source: `export function run(xs: ReadonlyArray<bigint>): bigint {
        for (const x of xs) { { let x = 2n; x--; } }
        return 0n;
      }`,
      args: [[1n]],
      nodeThrows: false,
    },
    {
      name: 'uninvoked closure writes the outer binding',
      source: `export function run(xs: ReadonlyArray<bigint>): bigint {
        for (const x of xs) {
          function deferred() { x--; }
        }
        return 0n;
      }`,
      args: [[1n]],
      nodeThrows: false,
    },
  ] satisfies Array<{
    name: string;
    source: string;
    args: Array<unknown>;
    nodeThrows: boolean;
  }>;
  const programs = cases.map((scenario) => ({
    source: scenario.source,
    calls: [{ function: 'run', args: scenario.args.map(encode) }],
  }));
  const run = spawnSync(tolean, ['interpret'], {
    input: JSON.stringify({ programs }),
    encoding: 'utf8',
  });
  expect(run.status, run.stderr).toBe(0);
  const results = (JSON.parse(run.stdout) as { programs: Array<Interpreted> }).programs;
  expect(results).toHaveLength(cases.length);
  for (const [i, scenario] of cases.entries()) {
    const result = results[i];
    expect(result?.parsed, scenario.name).toBe(true);
    if (result === undefined || !result.parsed) throw new Error(`${scenario.name} fixture did not parse`);
    expect(result.accepted, scenario.name).toBe(false);
    expect(result.results, scenario.name).toEqual([null]);
  }

  const dir = mkdtempSync(join(tmpdir(), 'tolean-const-loop-'));
  for (const [i, scenario] of cases.entries()) {
    const path = join(dir, `${i}.mjs`);
    writeFileSync(path, ts.transpileModule(scenario.source, {
      compilerOptions: { target: ts.ScriptTarget.ESNext, module: ts.ModuleKind.ESNext },
    }).outputText);
    const mod = await import(pathToFileURL(path).href) as Record<string, (...xs: Array<unknown>) => unknown>;
    const fn = mod.run;
    if (fn === undefined) throw new Error(`missing export for ${scenario.name}`);
    if (scenario.nodeThrows) {
      expect(() => fn(...scenario.args)).toThrow(TypeError);
    } else {
      expect(fn(...scenario.args)).toBe(0n);
    }
  }
});

test('checked guards and inline narrowing in try and catch agree with Node', async () => {
  const source = readFileSync(new URL('./corpus/translate/accept/tryCatchGuards.ts', import.meta.url), 'utf8');
  const calls: Array<{ function: string; args: Array<unknown> }> = [];
  for (const value of ['plain text', 27n]) {
    calls.push({ function: 'typeofInTry', args: [value] });
    calls.push({ function: 'typeofInCatch', args: [value] });
    calls.push({ function: 'checkedGuardInCatch', args: [value] });
  }
  for (const value of ['plain text', null]) {
    calls.push({ function: 'nullTestInTry', args: [value] });
    calls.push({ function: 'nullTestInCatch', args: [value] });
  }
  const run = spawnSync(tolean, ['interpret'], {
    input: JSON.stringify({ programs: [{ source, calls: calls.map(c => ({
      function: c.function, args: c.args.map(encode),
    })) }] }),
    encoding: 'utf8',
  });
  expect(run.status, run.stderr).toBe(0);
  const result = (JSON.parse(run.stdout) as { programs: Array<Interpreted> }).programs[0];
  expect(result?.parsed).toBe(true);
  if (result === undefined || !result.parsed) throw new Error('guarded try fixture did not parse');
  expect(result.accepted).toBe(true);
  const dir = mkdtempSync(join(tmpdir(), 'tolean-try-guards-'));
  const path = join(dir, 'index.mjs');
  writeFileSync(path, ts.transpileModule(source, {
    compilerOptions: { target: ts.ScriptTarget.ESNext, module: ts.ModuleKind.ESNext },
  }).outputText);
  const mod = await import(pathToFileURL(path).href) as Record<string, (...xs: Array<unknown>) => unknown>;
  for (const [i, call] of calls.entries()) {
    const fn = mod[call.function];
    if (fn === undefined) throw new Error(`missing export ${call.function}`);
    const expected = result.results[i];
    expect(expected).not.toBeNull();
    if (expected === undefined || expected === null) throw new Error('guarded try fixture has no modeled result');
    expect(expected).toEqual({ value: encode(fn(...call.args)) });
  }
});

test('certified local functions agree with Node on random arguments', async () => {
  const source = ['localFunctionCertificate', 'localFunctionLoopCertificates'].map(name =>
    readFileSync(new URL(`./corpus/translate/accept/${name}.ts`, import.meta.url), 'utf8')).join('\n');
  const inputs = fc.sample(fc.tuple(fc.bigInt(), fc.bigInt()), { seed, numRuns: 50 });
  const calls = inputs.flatMap(([start, amount]) => [
    { function: 'tally', args: [encode(start), encode(amount)] },
    { function: 'twice', args: [encode([start, amount])] },
    { function: 'localLoopSum', args: [encode([start, amount]), encode(amount)] },
    { function: 'localLoopUpdate', args: [encode([start, amount])] },
    { function: 'localLoopNested', args: [encode([start, amount])] },
  ]);
  const run = spawnSync(tolean, ['interpret'], {
    input: JSON.stringify({ programs: [{ source, calls }] }), encoding: 'utf8',
  });
  expect(run.status, run.stderr).toBe(0);
  const result = (JSON.parse(run.stdout) as { programs: Array<Interpreted> }).programs[0];
  expect(result?.parsed).toBe(true);
  if (!result?.parsed) return;
  expect(result.accepted).toBe(true);
  const dir = mkdtempSync(join(tmpdir(), 'tolean-local-certificate-'));
  const path = join(dir, 'local.mjs');
  writeFileSync(path, ts.transpileModule(source, {
    compilerOptions: { target: ts.ScriptTarget.ESNext, module: ts.ModuleKind.ESNext },
  }).outputText);
  const mod = await import(pathToFileURL(path).href) as {
    tally: (start: bigint, amount: bigint) => bigint;
    twice: (xs: Array<bigint>) => Array<bigint>;
    localLoopSum: (xs: Array<bigint>, fee: bigint) => bigint;
    localLoopUpdate: (xs: Array<bigint>) => bigint;
    localLoopNested: (xs: Array<bigint>) => bigint;
  };
  for (const [i, [start, amount]] of inputs.entries()) {
    expect(result.results[5 * i]).toEqual({ value: encode(mod.tally(start, amount)) });
    expect(result.results[5 * i + 1]).toEqual({ value: encode(mod.twice([start, amount])) });
    expect(result.results[5 * i + 2]).toEqual({ value: encode(mod.localLoopSum([start, amount], amount)) });
    expect(result.results[5 * i + 3]).toEqual({ value: encode(mod.localLoopUpdate([start, amount])) });
    expect(result.results[5 * i + 4]).toEqual({ value: encode(mod.localLoopNested([start, amount])) });
  }
});

test('value re-exports agree with Node through a chain of files', async () => {
  const project = new URL('./corpus/translate/projects/accept/valueReexport/', import.meta.url);
  const read = (name: string) => readFileSync(new URL(name, project), 'utf8');
  // `use.ts` runs as the program's `main.ts`; the others come before it, each
  // after the files it re-exports from.
  const files = ['origin.ts', 'barrel.ts', 'relay.ts'].map(path => ({ path, source: read(path) }));
  const source = read('use.ts');
  const inputs = fc.sample(fc.tuple(fc.bigInt(), fc.boolean()), { seed, numRuns: 50 });
  const calls = inputs.flatMap(([n, red]) => [
    { function: 'quadruple', args: [encode(n)] },
    { function: 'redFirst', args: [encode(red)] },
    { function: 'unchanged', args: [encode(n)] },
  ]);
  const run = spawnSync(tolean, ['interpret'], {
    input: JSON.stringify({ programs: [{ source, files, calls }] }), encoding: 'utf8',
  });
  expect(run.status, run.stderr).toBe(0);
  const result = (JSON.parse(run.stdout) as { programs: Array<Interpreted> }).programs[0];
  expect(result?.parsed).toBe(true);
  if (!result?.parsed) return;
  expect(result.accepted).toBe(true);
  const dir = mkdtempSync(join(tmpdir(), 'tolean-value-reexport-'));
  for (const { path, source: text } of [...files, { path: 'main.ts', source }]) {
    const js = ts.transpileModule(text, {
      compilerOptions: { target: ts.ScriptTarget.ESNext, module: ts.ModuleKind.ESNext },
    }).outputText.replace(/(from\s+["'][^"']*)\.ts(["'])/g, '$1.mjs$2');
    writeFileSync(join(dir, path.replace(/\.ts$/, '.mjs')), js);
  }
  const mod = await import(pathToFileURL(join(dir, 'main.mjs')).href) as {
    quadruple: (n: bigint) => bigint;
    redFirst: (red: boolean) => boolean;
    unchanged: (n: bigint) => bigint;
  };
  for (const [i, [n, red]] of inputs.entries()) {
    expect(result.results[3 * i]).toEqual({ value: encode(mod.quadruple(n)) });
    expect(result.results[3 * i + 1]).toEqual({ value: encode(mod.redFirst(red)) });
    expect(result.results[3 * i + 2]).toEqual({ value: encode(mod.unchanged(n)) });
  }
});

// `importedErrorClasses` imports error classes directly and through a
// re-export. `errorClassRename` renames one with 'as' in an import and in a
// re-export, next to its own class of the same name. `sameNamedErrorClasses`
// throws two classes with one name from two files.
test.each([
  ['importedErrorClasses', ['errors.ts', 'barrel.ts']],
  ['errorClassRename', ['errors.ts', 'barrel.ts']],
  ['sameNamedErrorClasses', ['address.ts', 'count.ts']],
] as Array<[string, string[]]>)('error classes thrown across files agree with Node: %s', async (name, paths) => {
  const project = new URL(`./corpus/translate/projects/accept/${name}/`, import.meta.url);
  const read = (name: string) => readFileSync(new URL(name, project), 'utf8');
  // `ship.ts` runs as the program's `main.ts`.
  const files = paths.map(path => ({ path, source: read(path) }));
  const source = read('ship.ts');
  const inputs = [
    ...fc.sample(fc.tuple(fc.string(), fc.bigInt({ min: -200n, max: 200n })), { seed, numRuns: 50 }),
    ['', 5n], ['box', -1n], ['box', 101n], ['', 101n], ['box', 100n],
  ] as Array<[string, bigint]>;
  const calls = inputs.map(([sku, count]) => ({ function: 'ship', args: [encode(sku), encode(count)] }));
  const run = spawnSync(tolean, ['interpret'], {
    input: JSON.stringify({ programs: [{ source, files, calls }] }), encoding: 'utf8',
  });
  expect(run.status, run.stderr).toBe(0);
  const result = (JSON.parse(run.stdout) as { programs: Array<Interpreted> }).programs[0];
  expect(result?.parsed).toBe(true);
  if (!result?.parsed) return;
  expect(result.accepted).toBe(true);
  const dir = mkdtempSync(join(tmpdir(), 'tolean-error-classes-'));
  for (const { path, source: text } of [...files, { path: 'main.ts', source }]) {
    const js = ts.transpileModule(text, {
      compilerOptions: { target: ts.ScriptTarget.ESNext, module: ts.ModuleKind.ESNext },
    }).outputText.replace(/(from\s+["'][^"']*)\.ts(["'])/g, '$1.mjs$2');
    writeFileSync(join(dir, path.replace(/\.ts$/, '.mjs')), js);
  }
  const mod = await import(pathToFileURL(join(dir, 'main.mjs')).href) as {
    ship: (sku: string, count: bigint) => bigint;
  };
  for (const [i, [sku, count]] of inputs.entries()) {
    const got = result.results[i];
    try {
      const value = mod.ship(sku, count);
      expect(got).toEqual({ value: encode(value) });
    } catch (e) {
      expect(got !== null && got !== undefined && 'throws' in got ? canonical(got.throws) : 'did not throw')
        .toBe(shownThrow(e));
    }
  }
});

// Calls of functions of other files that throw error classes. Each project
// runs one file as the program's `main.ts`, with the files it imports.
// `crossFileThrow` is the program of #499. `crossFileThrowChain` lets an
// error pass through two files, `crossFileThrowSameName` calls two files
// whose classes share a name, and `crossFileThrowOwnClasses` mixes its own
// class with a callee's class and a plain Error of a file without classes.
const skus = ['', 'box', 'crate'];
const counts = [-3n, -1n, 0n, 1n, 2n, 3n, 4n, 9n, 10n, 11n, 50n];
test.each([
  ['crossFileThrow', 'shipTwice', 'app.ts', ['errors.ts', 'ship.ts'],
    skus.flatMap(sku => counts.map(count => [sku, count]))],
  ['crossFileThrow', 'shipOrFail', 'app.ts', ['errors.ts', 'ship.ts'],
    skus.flatMap(sku => counts.map(count => [sku, count]))],
  ['crossFileThrowChain', 'checkout', 'app.ts', ['errors.ts', 'stock.ts', 'order.ts'],
    counts.map(count => [count])],
  ['crossFileThrowSameName', 'label', 'ship.ts', ['address.ts', 'count.ts'],
    skus.flatMap(sku => counts.map(count => [sku, count]))],
  ['crossFileThrowOwnClasses', 'place', 'app.ts', ['errors.ts', 'ship.ts', 'parse.ts'],
    skus.flatMap(sku => ['one', 'five', 'six', ''].map(text => [sku, text]))],
  ['calleeErrorClass', 'twice', 'app.ts', ['lib.ts'], counts.map(count => [count])],
] as Array<[string, string, string, string[], unknown[][]]>)(
  'calls that throw across files agree with Node: %s %s', async (name, fn, main, paths, inputs) => {
  const project = new URL(`./corpus/translate/projects/accept/${name}/`, import.meta.url);
  const read = (name: string) => readFileSync(new URL(name, project), 'utf8');
  const files = paths.map(path => ({ path, source: read(path) }));
  const source = read(main);
  const calls = inputs.map(args => ({ function: fn, args: args.map(encode) }));
  const run = spawnSync(tolean, ['interpret'], {
    input: JSON.stringify({ programs: [{ source, files, calls }] }), encoding: 'utf8',
  });
  expect(run.status, run.stderr).toBe(0);
  const result = (JSON.parse(run.stdout) as { programs: Array<Interpreted> }).programs[0];
  expect(result?.parsed).toBe(true);
  if (!result?.parsed) return;
  expect(result.accepted).toBe(true);
  const dir = mkdtempSync(join(tmpdir(), 'tolean-cross-file-throw-'));
  for (const { path, source: text } of [...files, { path: 'main.ts', source }]) {
    const js = ts.transpileModule(text, {
      compilerOptions: { target: ts.ScriptTarget.ESNext, module: ts.ModuleKind.ESNext },
    }).outputText.replace(/(from\s+["'][^"']*)\.ts(["'])/g, '$1.mjs$2');
    writeFileSync(join(dir, path.replace(/\.ts$/, '.mjs')), js);
  }
  const mod = await import(pathToFileURL(join(dir, 'main.mjs')).href) as
    Record<string, (...args: unknown[]) => unknown>;
  let thrown = 0;
  for (const [i, args] of inputs.entries()) {
    const got = result.results[i];
    try {
      const value = mod[fn]!(...args);
      expect(got).toEqual({ value: encode(value) });
    } catch (e) {
      thrown++;
      expect(got !== null && got !== undefined && 'throws' in got ? canonical(got.throws) : 'did not throw')
        .toBe(shownThrow(e));
    }
  }
  // Each function both returns and throws on these inputs.
  expect(thrown).toBeGreaterThan(0);
  expect(thrown).toBeLessThan(inputs.length);
});

test('renamed imports and exports agree with Node', async () => {
  const project = new URL('./corpus/translate/projects/accept/renamedImports/', import.meta.url);
  const read = (name: string) => readFileSync(new URL(name, project), 'utf8');
  // `use.ts` runs as the program's `main.ts`. It calls `triple` of origin.ts
  // through two renames, `thrice` and `times3`, and `double` as `twice` and
  // as `dbl`, beside its own `double`.
  const files = ['origin.ts', 'relay.ts'].map(path => ({ path, source: read(path) }));
  const source = read('use.ts');
  const inputs = fc.sample(fc.tuple(fc.bigInt(), fc.boolean()), { seed, numRuns: 50 });
  const calls = inputs.flatMap(([n, red]) => [
    { function: 'six', args: [encode(n)] },
    { function: 'eight', args: [encode(n)] },
    { function: 'isRed', args: [encode(red ? 'red' : 'blue')] },
  ]);
  const run = spawnSync(tolean, ['interpret'], {
    input: JSON.stringify({ programs: [{ source, files, calls }] }), encoding: 'utf8',
  });
  expect(run.status, run.stderr).toBe(0);
  const result = (JSON.parse(run.stdout) as { programs: Array<Interpreted> }).programs[0];
  expect(result?.parsed).toBe(true);
  if (!result?.parsed) return;
  expect(result.accepted).toBe(true);
  const dir = mkdtempSync(join(tmpdir(), 'tolean-renamed-imports-'));
  for (const { path, source: text } of [...files, { path: 'main.ts', source }]) {
    const js = ts.transpileModule(text, {
      compilerOptions: { target: ts.ScriptTarget.ESNext, module: ts.ModuleKind.ESNext },
    }).outputText.replace(/(from\s+["'][^"']*)\.ts(["'])/g, '$1.mjs$2');
    writeFileSync(join(dir, path.replace(/\.ts$/, '.mjs')), js);
  }
  const mod = await import(pathToFileURL(join(dir, 'main.mjs')).href) as {
    six: (n: bigint) => bigint;
    eight: (n: bigint) => bigint;
    isRed: (c: string) => boolean;
  };
  for (const [i, [n, red]] of inputs.entries()) {
    expect(result.results[3 * i]).toEqual({ value: encode(mod.six(n)) });
    expect(result.results[3 * i + 1]).toEqual({ value: encode(mod.eight(n)) });
    expect(result.results[3 * i + 2]).toEqual({ value: encode(mod.isRed(red ? 'red' : 'blue')) });
  }
});

// `importedClasses` constructs the classes of point.ts and calls their methods
// through an import, a re-export, a renamed import and a renamed re-export.
// `sameNamedClasses` uses two classes named Length from two files. Each call
// must reach the methods of the class that built its receiver.
test.each([
  ['importedClasses', ['point.ts', 'barrel.ts']],
  ['sameNamedClasses', ['feet.ts', 'yards.ts']],
] as Array<[string, string[]]>)('imported ordinary classes agree with Node: %s', async (name, paths) => {
  const project = new URL(`./corpus/translate/projects/accept/${name}/`, import.meta.url);
  const read = (name: string) => readFileSync(new URL(name, project), 'utf8');
  // `app.ts` runs as the program's `main.ts`.
  const files = paths.map(path => ({ path, source: read(path) }));
  const source = read('app.ts');
  const inputs = fc.sample(fc.tuple(fc.bigInt({ min: -1000n, max: 1000n }), fc.bigInt(),
    fc.integer(), fc.integer()), { seed, numRuns: 50 });
  const calls: Array<{ function: string, args: unknown[] }> = [];
  const expected: Array<() => unknown> = [];
  const dir = mkdtempSync(join(tmpdir(), 'tolean-imported-classes-'));
  for (const { path, source: text } of [...files, { path: 'main.ts', source }]) {
    const js = ts.transpileModule(text, {
      compilerOptions: { target: ts.ScriptTarget.ESNext, module: ts.ModuleKind.ESNext },
    }).outputText.replace(/(from\s+["'][^"']*)\.ts(["'])/g, '$1.mjs$2');
    writeFileSync(join(dir, path.replace(/\.ts$/, '.mjs')), js);
  }
  const mod = await import(pathToFileURL(join(dir, 'main.mjs')).href) as Record<string, (...args: never[]) => unknown>;
  const call = (fn: string, ...args: Array<bigint | number>) => {
    calls.push({ function: fn, args: args.map(encode) });
    expected.push(() => (mod[fn] as (...a: Array<bigint | number>) => unknown)(...args));
  };
  for (const [a, b, n, m] of inputs) {
    if (name === 'importedClasses') {
      call('total', a, b);
      call('describe', a);
      call('count', n, m);
    } else {
      call('sum', n, m);
    }
  }
  const run = spawnSync(tolean, ['interpret'], {
    input: JSON.stringify({ programs: [{ source, files, calls }] }), encoding: 'utf8',
  });
  expect(run.status, run.stderr).toBe(0);
  const result = (JSON.parse(run.stdout) as { programs: Array<Interpreted> }).programs[0];
  expect(result?.parsed).toBe(true);
  if (!result?.parsed) return;
  expect(result.accepted).toBe(true);
  for (const [i, value] of expected.entries()) {
    expect(result.results[i]).toEqual({ value: encode(value()) });
  }
});

test('imported map borrows agree with Node', async () => {
  const project = new URL('./corpus/translate/projects/accept/importedMapBorrow/', import.meta.url);
  const read = (name: string) => readFileSync(new URL(name, project), 'utf8');
  // `user.ts` runs as the program's `main.ts`. It calls the borrowing
  // functions of lib.ts directly, under a new name, and through the
  // re-export of relay.ts.
  const files = ['lib.ts', 'relay.ts'].map(path => ({ path, source: read(path) }));
  const source = read('user.ts');
  const inputs = fc.sample(fc.string({ maxLength: 4 }), { seed, numRuns: 50 });
  const calls = inputs.map(k => ({ function: 'f', args: [encode(k)] }));
  const run = spawnSync(tolean, ['interpret'], {
    input: JSON.stringify({ programs: [{ source, files, calls }] }), encoding: 'utf8',
  });
  expect(run.status, run.stderr).toBe(0);
  const result = (JSON.parse(run.stdout) as { programs: Array<Interpreted> }).programs[0];
  expect(result?.parsed).toBe(true);
  if (!result?.parsed) return;
  expect(result.accepted).toBe(true);
  const dir = mkdtempSync(join(tmpdir(), 'tolean-imported-borrows-'));
  for (const { path, source: text } of [...files, { path: 'main.ts', source }]) {
    const js = ts.transpileModule(text, {
      compilerOptions: { target: ts.ScriptTarget.ESNext, module: ts.ModuleKind.ESNext },
    }).outputText.replace(/(from\s+["'][^"']*)\.ts(["'])/g, '$1.mjs$2');
    writeFileSync(join(dir, path.replace(/\.ts$/, '.mjs')), js);
  }
  const mod = await import(pathToFileURL(join(dir, 'main.mjs')).href) as { f: (k: string) => bigint };
  for (const [i, k] of inputs.entries()) {
    expect(result.results[i]).toEqual({ value: encode(mod.f(k)) });
  }
});

test('structural recursion agrees with Node', async () => {
  const source = readFileSync(new URL('./corpus/translate/accept/structuralRecursion.ts', import.meta.url), 'utf8');
  const node = { value: 2n, next: { value: 5n, next: { value: 8n, next: null } } };
  const tree = {
    value: 2n,
    children: [{ value: 5n, children: [] }, { value: 8n, children: [{ value: 11n, children: [] }] }],
  };
  const folder = {
    name: 'root',
    entries: [
      ['file', null],
      ['sub', { name: 'sub', parent: { name: 'root', entries: [] }, entries: [['nested', null]] }],
    ],
  };
  const calls = [
    { function: 'length', args: [node] },
    { function: 'sumFrom', args: [node] },
    { function: 'sumFrom', args: [null] },
    { function: 'nth', args: [1n, node] },
    { function: 'size', args: [tree] },
    { function: 'sizes', args: [tree] },
    { function: 'allPositive', args: [tree] },
    { function: 'hasLarge', args: [tree, 7n] },
    { function: 'firstLarge', args: [tree, 7n] },
    { function: 'files', args: [folder] },
    { function: 'depth', args: [folder.entries[1]![1]] },
  ];
  const run = spawnSync(tolean, ['interpret'], {
    input: JSON.stringify({ programs: [{ source, calls: calls.map(call => ({
      function: call.function, args: call.args.map(encode),
    })) }] }),
    encoding: 'utf8',
  });
  expect(run.status, run.stderr).toBe(0);
  const result = (JSON.parse(run.stdout) as { programs: Array<Interpreted> }).programs[0];
  expect(result?.parsed).toBe(true);
  if (!result?.parsed) return;
  expect(result.accepted).toBe(true);
  const dir = mkdtempSync(join(tmpdir(), 'tolean-recursion-'));
  const path = join(dir, 'recursive.mjs');
  writeFileSync(path, ts.transpileModule(source, {
    compilerOptions: { target: ts.ScriptTarget.ESNext, module: ts.ModuleKind.ESNext },
  }).outputText);
  const mod = await import(pathToFileURL(path).href) as Record<string, (...args: Array<unknown>) => unknown>;
  expect(result.results.map(item => item.value)).toEqual(
    calls.map(call => encode(mod[call.function]!(...call.args))),
  );
});

test('counted-loop certificates agree with Node for parameter and literal bounds', async () => {
  const source = readFileSync(new URL('./corpus/translate/accept/countedLoopCertificate.ts', import.meta.url), 'utf8');
  expect(source).toContain('// certify: required');
  const limits = fc.sample(fc.integer({ min: 0, max: 30 }), { seed, numRuns: 50 });
  const arrays = fc.sample(fc.array(fc.bigInt(), { maxLength: 20 }), { seed, numRuns: 50 });
  const calls = [
    ...limits.map(limit => ({ function: 'sum', args: [encode(limit)] })),
    ...arrays.map(xs => ({ function: 'length', args: [encode(xs)] })),
    { function: 'literal', args: [] },
    { function: 'nearSafe', args: [encode(2 ** 53)] },
  ];
  const run = spawnSync(tolean, ['interpret'], {
    input: JSON.stringify({ programs: [{ source, calls }] }), encoding: 'utf8',
  });
  expect(run.status, run.stderr).toBe(0);
  const result = (JSON.parse(run.stdout) as { programs: Array<Interpreted> }).programs[0];
  expect(result?.parsed).toBe(true);
  if (result === undefined || !result.parsed) return;
  expect(result.accepted).toBe(true);
  const dir = mkdtempSync(join(tmpdir(), 'tolean-counted-loop-certificate-'));
  const path = join(dir, 'counted.mjs');
  writeFileSync(path, ts.transpileModule(source, {
    compilerOptions: { target: ts.ScriptTarget.ESNext, module: ts.ModuleKind.ESNext },
  }).outputText);
  const mod = (await import(pathToFileURL(path).href)) as {
    sum: (limit: number) => number;
    length: (xs: ReadonlyArray<bigint>) => number;
    literal: () => number;
    nearSafe: (limit: number) => number;
  };
  for (const [i, limit] of limits.entries()) {
    expect(result.results[i]).toEqual({ value: encode(mod.sum(limit)) });
  }
  for (const [i, xs] of arrays.entries()) {
    expect(result.results[limits.length + i]).toEqual({ value: encode(mod.length(xs)) });
  }
  expect(result.results.at(-2)).toEqual({ value: encode(mod.literal()) });
  expect(result.results.at(-1)).toBeNull();
  expect(mod.nearSafe(2 ** 53)).toBe(2);
});

test('counted-loop narrowing and nesting preserve safe results and unsafe refusals', async () => {
  const source = readFileSync(new URL('./corpus/certify/accept/countedLoopScopes.ts', import.meta.url), 'utf8');
  expect(source).toContain('// certify: required');
  const limits = fc.sample(fc.integer({ min: 0, max: 12 }), { seed, numRuns: 20 });
  const calls: Array<{ function: string; args: Array<unknown> }> = [
    { function: 'nullable', args: [null] },
    { function: 'optional', args: [undefined] },
    { function: 'nullableRecord', args: [null] },
    { function: 'narrowedNested', args: [[1n], null] },
    { function: 'narrowedInLoop', args: [[1n], null] },
    ...limits.flatMap(limit => [
      { function: 'nullable', args: [limit] },
      { function: 'optional', args: [limit] },
      { function: 'nullableRecord', args: [{ value: limit }] },
      { function: 'narrowedNested', args: [[1n, 2n], limit] },
      { function: 'narrowedInLoop', args: [[1n, 2n], { value: limit }] },
    ]),
    { function: 'inForOf', args: [[1n], Number.MAX_SAFE_INTEGER] },
    { function: 'inCounted', args: [2, Number.MAX_SAFE_INTEGER] },
    { function: 'deeper', args: [[1n, 2n], 2, Number.MAX_SAFE_INTEGER] },
  ];
  const unsafe = [
    { function: 'inForOf', args: [[1n], Infinity] },
    { function: 'inCounted', args: [1, Infinity] },
    { function: 'deeper', args: [[1n], 1, Infinity] },
  ];
  const run = spawnSync(tolean, ['interpret'], {
    input: JSON.stringify({ programs: [{
      source, calls: [...calls, ...unsafe].map(call => ({
        function: call.function, args: call.args.map(encode),
      })),
    }] }), encoding: 'utf8',
  });
  expect(run.status, run.stderr).toBe(0);
  const result = (JSON.parse(run.stdout) as { programs: Array<Interpreted> }).programs[0];
  expect(result?.parsed).toBe(true);
  if (result === undefined || !result.parsed) return;
  expect(result.accepted).toBe(true);
  const dir = mkdtempSync(join(tmpdir(), 'tolean-counted-scopes-'));
  const path = join(dir, 'scopes.mjs');
  writeFileSync(path, ts.transpileModule(source, {
    compilerOptions: { target: ts.ScriptTarget.ESNext, module: ts.ModuleKind.ESNext },
  }).outputText);
  const mod = await import(pathToFileURL(path).href) as Record<string, (...args: Array<unknown>) => unknown>;
  expect(result.results.slice(0, calls.length)).toEqual(
    calls.map(call => ({ value: encode(mod[call.function]!(...call.args)) })),
  );
  expect(result.results.slice(calls.length)).toEqual(unsafe.map(() => null));
});

test('local returns and sibling calls preserve captured state and agree with Node', async () => {
  const source = ['localFunctionReturnsAndChanges', 'localFunctionSiblingCalls'].map(name =>
    readFileSync(new URL(`./corpus/translate/accept/${name}.ts`, import.meta.url), 'utf8')).join('\n');
  const inputs = fc.sample(fc.tuple(fc.bigInt(), fc.bigInt()), { seed, numRuns: 50 });
  const calls = inputs.flatMap(([start, amount]) => [
    { function: 'f', args: [encode(start)] },
    { function: 'tally', args: [encode(start), encode(amount)] },
    { function: 'returnCall', args: [encode(start), encode(amount)] },
    { function: 'loopCalls', args: [encode([start, amount])] },
    { function: 'capturedTotal', args: [encode([start, amount])] },
    { function: 'calculate', args: [encode(start)] },
    { function: 'accumulate', args: [encode([start, amount])] },
    { function: 'captured', args: [encode(start), encode(amount)] },
    { function: 'siblingState', args: [encode(start), encode(amount)] },
    { function: 'indirectState', args: [encode(start)] },
    { function: 'indirectLoop', args: [encode([start, amount]), encode(amount)] },
  ]);
  const run = spawnSync(tolean, ['interpret'], {
    input: JSON.stringify({ programs: [{ source, calls }] }), encoding: 'utf8',
  });
  expect(run.status, run.stderr).toBe(0);
  const result = (JSON.parse(run.stdout) as { programs: Array<Interpreted> }).programs[0];
  expect(result?.parsed).toBe(true);
  if (!result?.parsed) return;
  expect(result.accepted).toBe(true);
  const dir = mkdtempSync(join(tmpdir(), 'tolean-local-return-state-'));
  const path = join(dir, 'local.mjs');
  writeFileSync(path, ts.transpileModule(source, {
    compilerOptions: { target: ts.ScriptTarget.ESNext, module: ts.ModuleKind.ESNext },
  }).outputText);
  const mod = await import(pathToFileURL(path).href) as {
    f: (x: bigint) => bigint;
    tally: (start: bigint, amount: bigint) => bigint;
    returnCall: (start: bigint, amount: bigint) => bigint;
    loopCalls: (xs: Array<bigint>) => bigint;
    capturedTotal: (xs: Array<bigint>) => bigint;
    calculate: (x: bigint) => bigint;
    accumulate: (xs: Array<bigint>) => bigint;
    captured: (factor: bigint, x: bigint) => bigint;
    siblingState: (start: bigint, amount: bigint) => bigint;
    indirectState: (x: bigint) => bigint;
    indirectLoop: (xs: Array<bigint>, last: bigint) => bigint;
  };
  for (const [i, [start, amount]] of inputs.entries()) {
    expect(result.results[11 * i]).toEqual({ value: encode(mod.f(start)) });
    expect(result.results[11 * i + 1]).toEqual({ value: encode(mod.tally(start, amount)) });
    expect(result.results[11 * i + 2]).toEqual({ value: encode(mod.returnCall(start, amount)) });
    expect(result.results[11 * i + 3]).toEqual({ value: encode(mod.loopCalls([start, amount])) });
    expect(result.results[11 * i + 4]).toEqual({ value: encode(mod.capturedTotal([start, amount])) });
    expect(result.results[11 * i + 5]).toEqual({ value: encode(mod.calculate(start)) });
    expect(result.results[11 * i + 6]).toEqual({ value: encode(mod.accumulate([start, amount])) });
    expect(result.results[11 * i + 7]).toEqual({ value: encode(mod.captured(start, amount)) });
    expect(result.results[11 * i + 8]).toEqual({ value: encode(mod.siblingState(start, amount)) });
    expect(result.results[11 * i + 9]).toEqual({ value: encode(mod.indirectState(start)) });
    expect(result.results[11 * i + 10]).toEqual({ value: encode(mod.indirectLoop([start, amount], amount)) });
  }
});

test('a chain of sibling local functions agrees with Node', async () => {
  const source = readFileSync(new URL('./corpus/translate/accept/localFunctionSiblingChain.ts', import.meta.url), 'utf8');
  const inputs = fc.sample(fc.bigInt(), { seed, numRuns: 50 });
  const calls = inputs.flatMap((x) => [
    { function: 'f', args: [encode(x)] },
    { function: 'g', args: [encode(x)] },
  ]);
  const run = spawnSync(tolean, ['interpret'], {
    input: JSON.stringify({ programs: [{ source, calls }] }), encoding: 'utf8',
  });
  expect(run.status, run.stderr).toBe(0);
  const result = (JSON.parse(run.stdout) as { programs: Array<Interpreted> }).programs[0];
  expect(result?.parsed).toBe(true);
  if (!result?.parsed) return;
  expect(result.accepted).toBe(true);
  const dir = mkdtempSync(join(tmpdir(), 'tolean-sibling-chain-'));
  const path = join(dir, 'chain.mjs');
  writeFileSync(path, ts.transpileModule(source, {
    compilerOptions: { target: ts.ScriptTarget.ESNext, module: ts.ModuleKind.ESNext },
  }).outputText);
  const mod = await import(pathToFileURL(path).href) as {
    f: (x: bigint) => bigint;
    g: (x: bigint) => bigint;
  };
  for (const [i, x] of inputs.entries()) {
    expect(result.results[2 * i]).toEqual({ value: encode(mod.f(x)) });
    expect(result.results[2 * i + 1]).toEqual({ value: encode(mod.g(x)) });
  }
});

test('guards at the start of a state-writing local function agree with Node', async () => {
  const source = readFileSync(new URL('./corpus/translate/accept/localFunctionGuardReturn.ts', import.meta.url), 'utf8');
  const inputs = fc.sample(fc.tuple(fc.bigInt({ min: -50n, max: 50n }), fc.bigInt({ min: -50n, max: 50n })),
    { seed, numRuns: 50 });
  const calls = inputs.flatMap(([x, y]) => [
    { function: 'f', args: [encode(x), encode(y)] },
    { function: 'g', args: [encode(x), encode(y)] },
  ]);
  const run = spawnSync(tolean, ['interpret'], {
    input: JSON.stringify({ programs: [{ source, calls }] }), encoding: 'utf8',
  });
  expect(run.status, run.stderr).toBe(0);
  const result = (JSON.parse(run.stdout) as { programs: Array<Interpreted> }).programs[0];
  expect(result?.parsed).toBe(true);
  if (!result?.parsed) return;
  expect(result.accepted).toBe(true);
  const dir = mkdtempSync(join(tmpdir(), 'tolean-guard-return-'));
  const path = join(dir, 'guard.mjs');
  writeFileSync(path, ts.transpileModule(source, {
    compilerOptions: { target: ts.ScriptTarget.ESNext, module: ts.ModuleKind.ESNext },
  }).outputText);
  const mod = await import(pathToFileURL(path).href) as {
    f: (x: bigint, y: bigint) => bigint;
    g: (x: bigint, y: bigint) => bigint;
  };
  for (const [i, [x, y]] of inputs.entries()) {
    expect(result.results[2 * i]).toEqual({ value: encode(mod.f(x, y)) });
    expect(result.results[2 * i + 1]).toEqual({ value: encode(mod.g(x, y)) });
  }
});

test('a local that changes state and returns an expression agrees with Node', async () => {
  const source = readFileSync(new URL('./corpus/translate/accept/localFunctionStateValue.ts', import.meta.url), 'utf8');
  const inputs = fc.sample(fc.tuple(fc.bigInt(), fc.bigInt(), fc.integer({ min: -1000, max: 1000 })),
    { seed, numRuns: 50 });
  const calls = inputs.flatMap(([start, amount, n]) => [
    { function: 'f', args: [encode(start)] },
    { function: 'returnCall', args: [encode(start), encode(amount)] },
    { function: 'loopCalls', args: [encode([start, amount, start]), encode(amount)] },
    { function: 'flags', args: [encode(n)] },
    { function: 'sibling', args: [encode(start)] },
    { function: 'bodyLocal', args: [encode(start)] },
    { function: 'callResult', args: [encode(start)] },
  ]);
  const run = spawnSync(tolean, ['interpret'], {
    input: JSON.stringify({ programs: [{ source, calls }] }), encoding: 'utf8',
  });
  expect(run.status, run.stderr).toBe(0);
  const result = (JSON.parse(run.stdout) as { programs: Array<Interpreted> }).programs[0];
  expect(result?.parsed).toBe(true);
  if (!result?.parsed) return;
  expect(result.accepted).toBe(true);
  const dir = mkdtempSync(join(tmpdir(), 'tolean-local-state-value-'));
  const path = join(dir, 'local.mjs');
  writeFileSync(path, ts.transpileModule(source, {
    compilerOptions: { target: ts.ScriptTarget.ESNext, module: ts.ModuleKind.ESNext },
  }).outputText);
  const mod = await import(pathToFileURL(path).href) as {
    f: (x: bigint) => bigint;
    returnCall: (start: bigint, amount: bigint) => bigint;
    loopCalls: (xs: Array<bigint>, limit: bigint) => bigint;
    flags: (n: number) => boolean;
    sibling: (x: bigint) => bigint;
    bodyLocal: (x: bigint) => bigint;
    callResult: (x: bigint) => bigint;
  };
  for (const [i, [start, amount, n]] of inputs.entries()) {
    expect(result.results[7 * i]).toEqual({ value: encode(mod.f(start)) });
    expect(result.results[7 * i + 1]).toEqual({ value: encode(mod.returnCall(start, amount)) });
    expect(result.results[7 * i + 2]).toEqual({ value: encode(mod.loopCalls([start, amount, start], amount)) });
    expect(result.results[7 * i + 3]).toEqual({ value: encode(mod.flags(n)) });
    expect(result.results[7 * i + 4]).toEqual({ value: encode(mod.sibling(start)) });
    expect(result.results[7 * i + 5]).toEqual({ value: encode(mod.bodyLocal(start)) });
    expect(result.results[7 * i + 6]).toEqual({ value: encode(mod.callResult(start)) });
  }
});

test('a call that changes state only through a sibling has no value inside an expression', () => {
  // `apply` changes `total` only by calling `add`. JS gives 2x; an
  // interpreter that dropped the change would give x. The interpreter
  // keeps no state for a call inside an expression, so it gives no value,
  // and the translator refuses the program.
  const source =
    'export function f(x: bigint): bigint {\n' +
    '  let total = 0n;\n' +
    '  function add(value: bigint): void {\n' +
    '    total += value;\n' +
    '  }\n' +
    '  function apply(value: bigint): bigint {\n' +
    '    add(value);\n' +
    '    return total;\n' +
    '  }\n' +
    '  return apply(x) + total;\n' +
    '}\n';
  const run = spawnSync(tolean, ['interpret'], {
    input: JSON.stringify({ programs: [{ source, calls: [{ function: 'f', args: [encode(5n)] }] }] }),
    encoding: 'utf8',
  });
  expect(run.status, run.stderr).toBe(0);
  const result = (JSON.parse(run.stdout) as { programs: Array<Interpreted> }).programs[0];
  expect(result?.parsed).toBe(true);
  if (!result?.parsed) return;
  expect(result.accepted).toBe(false);
  expect(result.results).toEqual([null]);
});

test(`the interpreter agrees with Node ${process.version} on random programs`, async () => {
  // First, so that the seed shows when a step below fails.
  console.log(`interpreter: ${programCount} programs from seed ${seed} on Node ${process.version}`);
  const programs: Array<Program> = [];
  for (let i = 0; i < programCount; i++) {
    // The program and its arguments come from its own seed only, so
    // `TOLEAN_SEED=<that seed>` repeats both.
    const programSeed = seed + i;
    const gen = new Gen(programSeed);
    const source = gen.program();
    const sig = gen.signatures();
    const calls = sig.functions.flatMap((f, j) =>
      fc
        .sample(fc.tuple(...f.params.map((p) => arbitrary(p, sig))), { numRuns: callsPerFunction, seed: programSeed * 7 + j })
        .map((args) => ({ function: f.name, args: args.map(encode) })),
    );
    programs.push({ seed: programSeed, source, calls, sortsByNumber: gen.sortsByNumber });
  }

  // A few hundred programs at a time, so that no pipe holds a large input.
  const interpreted: Array<Interpreted> = [];
  for (let start = 0; start < programs.length; start += 500) {
    const batch = programs.slice(start, start + 500).map(({ source, calls }) => ({ source, calls }));
    const run = spawnSync(tolean, ['interpret'], { input: JSON.stringify({ programs: batch }), encoding: 'utf8', maxBuffer: 1 << 28 });
    expect(run.status, run.stderr).toBe(0);
    interpreted.push(...(JSON.parse(run.stdout) as { programs: Array<Interpreted> }).programs);
  }

  const dir = mkdtempSync(join(tmpdir(), 'tolean-interpreter-'));
  const failures: Array<string> = [];
  const tally = { parsed: 0, accepted: 0, unloaded: 0, values: 0, throws: 0 };
  for (const [i, program] of programs.entries()) {
    const lean = interpreted[i];
    if (lean === undefined || !lean.parsed) continue;
    tally.parsed++;
    if (lean.accepted) tally.accepted++;
    const path = join(dir, `case${program.seed}.mjs`);
    const js = ts.transpileModule(program.source, {
      compilerOptions: { target: ts.ScriptTarget.ESNext, module: ts.ModuleKind.ESNext },
    }).outputText;
    writeFileSync(path, js);
    writeFileSync(join(dir, `case${program.seed}.ts`), program.source);
    let mod: Record<string, (...args: Array<unknown>) => unknown>;
    try {
      mod = (await import(pathToFileURL(path).href)) as typeof mod;
    } catch (e) {
      tally.unloaded++;
      if (lean.accepted) {
        failures.push(`seed ${program.seed} (${join(dir, `case${program.seed}.ts`)}): the translator accepts a program that Node does not load: ${String(e)}`);
      }
      continue;
    }
    for (const [j, call] of program.calls.entries()) {
      const expected = lean.results[j] ?? null;
      const where = `seed ${program.seed} (${join(dir, `case${program.seed}.ts`)}): ${call.function}(${JSON.stringify(call.args)})`;
      const fn = mod[call.function];
      if (typeof fn !== 'function') {
        failures.push(`${where}: Node's module exports no function ${call.function}`);
        continue;
      }
      // Only the call is in the `try`, so that a throw is Node's.
      let actual: NodeResult;
      try {
        actual = { returns: fn(...call.args.map(decode)) };
      } catch (e) {
        actual = { throws: e instanceof Error ? e.name : String(e), thrown: e };
      }
      if (expected !== null && 'throws' in expected) {
        tally.throws++;
        if ('returns' in actual) {
          failures.push(`${where}: the interpreter throws ${canonical(expected.throws)}, Node ${shown(actual.returns)}`);
        } else if (shownThrow(actual.thrown) !== canonical(expected.throws)) {
          failures.push(`${where}: the interpreter throws ${canonical(expected.throws)}, Node throws ${shownThrow(actual.thrown)}`);
        }
      } else if (expected !== null) {
        tally.values++;
        if (!('returns' in actual)) {
          failures.push(`${where}: the interpreter gives ${canonical(expected.value)}, Node throws ${actual.throws}`);
        } else if (shown(actual.returns) !== canonical(expected.value)) {
          failures.push(`${where}: the interpreter gives ${canonical(expected.value)}, Node ${shown(actual.returns)}`);
        }
      } else if (lean.accepted && !lean.sortObligations && !program.sortsByNumber) {
        tally.throws++;
        if ('returns' in actual) {
          failures.push(`${where}: the interpreter gives no value, Node ${shown(actual.returns)}`);
        }
      }
    }
  }
  console.log(
    `interpreter: ${tally.parsed} parsed, ${tally.accepted} translated, ${tally.unloaded} that Node does not load; ` +
      `${tally.values} calls with a value, ${tally.throws} that throw`,
  );
  expect(failures).toEqual([]);
}, 600_000);

test('indexed access resolves the named literal union of a field', async () => {
  const source = `
    export type Kind = 'circle' | 'square';
    export interface Shape {
      readonly kind: Kind;
      readonly size: number;
    }
    export function hasKind(s: Shape, kind: Shape['kind']): boolean {
      return s.kind === kind;
    }
    interface Box<T> { readonly value: T; }
    export function identity<T>(value: Box<T>['value']): T {
      return value;
    }
  `;
  const kinds = ['circle', 'square'] as const;
  const inputs = kinds.flatMap((kind) => kinds.map((expected) =>
    [{ kind, size: 1 }, expected] as const));
  const calls = inputs.map(([shape, kind]) =>
    ({ function: 'hasKind', args: [encode(shape), encode(kind)] }));
  calls.push({ function: 'identity', args: [encode(7n)] });
  const run = spawnSync(tolean, ['interpret'], {
    input: JSON.stringify({ programs: [{ source, calls }] }), encoding: 'utf8',
  });
  expect(run.status, run.stderr).toBe(0);
  const result = (JSON.parse(run.stdout) as { programs: Array<Interpreted> }).programs[0];
  expect(result?.parsed).toBe(true);
  if (!result?.parsed) return;
  expect(result.accepted).toBe(true);
  const dir = mkdtempSync(join(tmpdir(), 'tolean-field-type-'));
  const path = join(dir, 'shape.mjs');
  writeFileSync(path, ts.transpileModule(source, {
    compilerOptions: { target: ts.ScriptTarget.ESNext, module: ts.ModuleKind.ESNext },
  }).outputText);
  const mod = await import(pathToFileURL(path).href) as {
    hasKind: (shape: { kind: typeof kinds[number]; size: number }, kind: typeof kinds[number]) => boolean;
    identity: (value: bigint) => bigint;
  };
  for (const [i, [shape, kind]] of inputs.entries()) {
    expect(result.results[i]).toEqual({ value: encode(mod.hasKind(shape, kind)) });
  }
  expect(result.results[inputs.length]).toEqual({ value: encode(mod.identity(7n)) });
});

test('predicate annotations do not change what a guard computes', async () => {
  const bodies = [
    'return value.kind === "circle";',
    'return true;',
    'if (value.kind === "circle") { return value.radius > 0n; } return false;',
    'if (value.kind === "circle") { return true; } else { return false; }',
  ];
  const args = fc.sample(fc.oneof(
    bigints.map((radius) => ({ kind: 'circle', radius })),
    bigints.map((side) => ({ kind: 'square', side })),
  ), { seed, numRuns: 100 });
  const sources = bodies.map((body) => `
    interface Circle { readonly kind: "circle"; readonly radius: bigint; }
    interface Square { readonly kind: "square"; readonly side: bigint; }
    type Shape = Circle | Square;
    export function guard(value: Shape): value is Circle { ${body} }
    export function caller(value: Shape): boolean {
      if (guard(value)) { return true; } else { return false; }
    }
  `);
  const calls = args.flatMap((arg) => ['guard', 'caller'].map((name) =>
    ({ function: name, args: [encode(arg)] })));
  const run = spawnSync(tolean, ['interpret'], {
    input: JSON.stringify({ programs: sources.map((source) => ({ source, calls })) }),
    encoding: 'utf8',
  });
  expect(run.status, run.stderr).toBe(0);
  const results = (JSON.parse(run.stdout) as { programs: Array<Interpreted> }).programs;
  const dir = mkdtempSync(join(tmpdir(), 'tolean-predicate-'));
  for (const [i, source] of sources.entries()) {
    const lean = results[i];
    expect(lean?.parsed, source).toBe(true);
    if (lean === undefined || !lean.parsed) continue;
    expect(lean.accepted, source).toBe(i === 0 || i === 3);
    const path = join(dir, `case${i}.mjs`);
    writeFileSync(path, ts.transpileModule(source, {
      compilerOptions: { target: ts.ScriptTarget.ESNext, module: ts.ModuleKind.ESNext },
    }).outputText);
    const mod = await import(pathToFileURL(path).href);
    for (const [j, arg] of args.entries()) {
      for (const [k, name] of ['guard', 'caller'].entries()) {
        const value = lean.results[2 * j + k]?.value;
        expect(value === undefined ? 'no value' : canonical(value), source)
          .toBe(canonical(encode(mod[name](arg))));
      }
    }
  }
});

test('checked guards narrow both branches, aliases, local calls, and tag chains', async () => {
  const templates = [
    { file: 'typeGuards', names: ['isCircle', 'isSquare', 'size', 'squareSize', 'circleValue', 'aliasSize'], three: false },
    { file: 'typeGuardsLocal', names: ['localSize', 'arrowSize'], three: false },
    { file: 'typeGuardsThree', names: ['size'], three: true },
  ];
  const generated = fc.sample(fc.tuple(fc.nat({ max: 10000 }), bigints, bigints, bigints), { seed, numRuns: 20 });
  const cases = templates.flatMap((template) => generated.map(([tag, radius, side, height]) => {
    const circle = `circle${tag}`;
    const square = `square${tag}`;
    const triangle = `triangle${tag}`;
    const source = readFileSync(new URL(`./corpus/translate/accept/${template.file}.ts`, import.meta.url), 'utf8')
      .replaceAll('"circle"', JSON.stringify(circle))
      .replaceAll('"square"', JSON.stringify(square))
      .replaceAll('"triangle"', JSON.stringify(triangle));
    const args: Array<unknown> = [{ kind: circle, radius }, { kind: square, side }];
    if (template.three) args.push({ kind: triangle, height });
    const calls: Array<{ name: string; arg: unknown }> =
      args.flatMap((arg) => template.names.map((name) => ({ name, arg })));
    if (template.file === 'typeGuards') {
      for (const arg of [circle, radius]) {
        calls.push({ name: 'isText', arg }, { name: 'text', arg });
      }
    }
    return { source, calls };
  }));
  const run = spawnSync(tolean, ['interpret'], {
    input: JSON.stringify({ programs: cases.map(({ source, calls }) => ({
      source, calls: calls.map(({ name, arg }) => ({ function: name, args: [encode(arg)] })),
    })) }),
    encoding: 'utf8',
    maxBuffer: 16 * 1024 * 1024,
  });
  expect(run.status, run.stderr).toBe(0);
  const results = (JSON.parse(run.stdout) as { programs: Array<Interpreted> }).programs;
  const dir = mkdtempSync(join(tmpdir(), 'tolean-checked-guard-'));
  for (const [i, { source, calls }] of cases.entries()) {
    const lean = results[i];
    expect(lean?.parsed, source).toBe(true);
    if (lean === undefined || !lean.parsed) continue;
    expect(lean.accepted, source).toBe(true);
    const path = join(dir, `case${i}.mjs`);
    writeFileSync(path, ts.transpileModule(source, {
      compilerOptions: { target: ts.ScriptTarget.ESNext, module: ts.ModuleKind.ESNext },
    }).outputText);
    const mod = await import(pathToFileURL(path).href);
    for (const [j, { name, arg }] of calls.entries()) {
      const value = lean.results[j]?.value;
      expect(value === undefined ? 'no value' : canonical(value), `${source}\n${name}`)
        .toBe(canonical(encode(mod[name](arg))));
    }
  }
});

test('declared error fields agree with Node after same-name assignments', async () => {
  const original = readFileSync(new URL('./corpus/translate/accept/errorDeclaredFields.ts', import.meta.url), 'utf8');
  const mixed = original.replace('message: string, line:', 'message: string, readonly code: string, line:')
    .replace('new ParseError("negative line", line', 'new ParseError("negative line", "code", line');
  for (const source of [original, mixed]) {
    for (const target of [ts.ScriptTarget.ES2015, ts.ScriptTarget.ESNext]) {
      const values = [-12, -1, 0, 9];
      const run = spawnSync(tolean, ['interpret'], {
        input: JSON.stringify({ programs: [{ source,
          calls: values.map((line) => ({ function: 'check', args: [encode(line)] })) }] }),
        encoding: 'utf8',
      });
      expect(run.status, run.stderr).toBe(0);
      const lean = (JSON.parse(run.stdout) as { programs: Array<Interpreted> }).programs[0];
      expect(lean?.parsed).toBe(true);
      if (lean === undefined || !lean.parsed) continue;
      expect(lean.accepted).toBe(true);
      const dir = mkdtempSync(join(tmpdir(), 'tolean-error-fields-'));
      const path = join(dir, 'case.mjs');
      writeFileSync(path, ts.transpileModule(source, {
        compilerOptions: { target, module: ts.ModuleKind.ESNext },
      }).outputText);
      const mod = await import(pathToFileURL(path).href);
      for (const [i, line] of values.entries()) {
        let actual: { value: unknown } | { throws: unknown };
        try { actual = { value: mod.check(line) }; } catch (error) { actual = { throws: error }; }
        const result = lean.results[i];
        expect(result).not.toBeNull();
        if ('throws' in actual) {
          expect(result !== null && result !== undefined && 'throws' in result
            ? canonical(result.throws) : 'did not throw').toBe(shownThrow(actual.throws));
          expect((actual.throws as Error).name).toBe('Error');
        } else {
          expect(result !== null && result !== undefined && 'value' in result
            ? canonical(result.value) : 'did not return').toBe(canonical(encode(actual.value)));
        }
      }
    }
  }
});

test('error fields of literal unions and readonly interfaces agree with Node', async () => {
  const fixtures: Array<{ file: string; name: string; calls: Array<Array<unknown>> }> = [
    { file: 'errorFieldLiteralUnion.ts', name: 'check',
      calls: [[-1n, 'too_large'], [101n, 'negative'], [5n, 'negative']] },
    { file: 'errorFieldInterface.ts', name: 'ship',
      calls: [
        [{ sku: 'a-1', count: { value: 3n } }, -2n],
        [{ sku: 'b', count: { value: 3n } }, 4n],
        [{ sku: 'c', count: { value: 3n } }, 1n],
      ] },
  ];
  for (const { file, name, calls } of fixtures) {
    const source = readFileSync(new URL(`./corpus/translate/accept/${file}`, import.meta.url), 'utf8');
    const run = spawnSync(tolean, ['interpret'], {
      input: JSON.stringify({ programs: [{ source,
        calls: calls.map((args) => ({ function: name, args: args.map(encode) })) }] }),
      encoding: 'utf8',
    });
    expect(run.status, run.stderr).toBe(0);
    const lean = (JSON.parse(run.stdout) as { programs: Array<Interpreted> }).programs[0];
    expect(lean?.parsed).toBe(true);
    if (lean === undefined || !lean.parsed) continue;
    expect(lean.accepted).toBe(true);
    // Downlevel classes assign fields; native ones define them. The
    // complete thrown values, fields unsorted, must agree at both targets.
    for (const target of [ts.ScriptTarget.ES2015, ts.ScriptTarget.ESNext]) {
      const dir = mkdtempSync(join(tmpdir(), 'tolean-error-object-fields-'));
      const path = join(dir, 'case.mjs');
      writeFileSync(path, ts.transpileModule(source, {
        compilerOptions: { target, module: ts.ModuleKind.ESNext },
      }).outputText);
      const mod = await import(pathToFileURL(path).href);
      for (const [i, args] of calls.entries()) {
        let actual: { value: unknown } | { throws: unknown };
        try { actual = { value: mod[name](...args) }; } catch (error) { actual = { throws: error }; }
        const result = lean.results[i];
        expect(result).not.toBeNull();
        if ('throws' in actual) {
          expect(result !== null && result !== undefined && 'throws' in result
            ? canonical(result.throws) : 'did not throw', `${file} ${i}`).toBe(shownThrow(actual.throws));
        } else {
          expect(result !== null && result !== undefined && 'value' in result
            ? canonical(result.value) : 'did not return', `${file} ${i}`).toBe(canonical(encode(actual.value)));
        }
      }
    }
  }
});

test('error fields and values of Records, maps and sets agree with Node', async () => {
  const fixtures: Array<{ file: string; name: string; calls: Array<Array<unknown>> }> = [
    { file: 'errorFieldRecordDetail.ts', name: 'ship',
      calls: [['a-1', -2n, 5, 10], ['b', 3n, 11.5, 10], ['c', 3n, 1, 10]] },
    { file: 'errorFieldCollections.ts', name: 'stock',
      calls: [['a', -1n, 2.5], ['b', 4n, 0]] },
    { file: 'recordFieldPositions.ts', name: 'box', calls: [['a', 1], ['', -0]] },
    { file: 'recordFieldPositions.ts', name: 'inline', calls: [['s']] },
    { file: 'recordFieldPositions.ts', name: 'named', calls: [['s']] },
    { file: 'recordFieldPositions.ts', name: 'pair', calls: [['s']] },
    { file: 'moduleConstRecord.ts', name: 'weightCount', calls: [[]] },
    { file: 'moduleConstRecord.ts', name: 'limit', calls: [['small'], ['large']] },
    { file: 'moduleConstRecord.ts', name: 'ship', calls: [[5n], [101n]] },
  ];
  for (const { file, name, calls } of fixtures) {
    const source = readFileSync(new URL(`./corpus/translate/accept/${file}`, import.meta.url), 'utf8');
    const run = spawnSync(tolean, ['interpret'], {
      input: JSON.stringify({ programs: [{ source,
        calls: calls.map((args) => ({ function: name, args: args.map(encode) })) }] }),
      encoding: 'utf8',
    });
    expect(run.status, run.stderr).toBe(0);
    const lean = (JSON.parse(run.stdout) as { programs: Array<Interpreted> }).programs[0];
    expect(lean?.parsed).toBe(true);
    if (lean === undefined || !lean.parsed) continue;
    expect(lean.accepted, file).toBe(true);
    for (const target of [ts.ScriptTarget.ES2015, ts.ScriptTarget.ESNext]) {
      const dir = mkdtempSync(join(tmpdir(), 'tolean-record-fields-'));
      const path = join(dir, 'case.mjs');
      writeFileSync(path, ts.transpileModule(source, {
        compilerOptions: { target, module: ts.ModuleKind.ESNext },
      }).outputText);
      const mod = await import(pathToFileURL(path).href);
      for (const [i, args] of calls.entries()) {
        let actual: { value: unknown } | { throws: unknown };
        try { actual = { value: mod[name](...args) }; } catch (error) { actual = { throws: error }; }
        const result = lean.results[i];
        expect(result).not.toBeNull();
        if ('throws' in actual) {
          expect(result !== null && result !== undefined && 'throws' in result
            ? canonical(result.throws) : 'did not throw', `${file} ${i}`).toBe(shownThrow(actual.throws));
        } else {
          expect(result !== null && result !== undefined && 'value' in result
            ? canonical(result.value) : 'did not return', `${file} ${i}`).toBe(canonical(encode(actual.value)));
        }
      }
    }
  }
});

test('a reader outside the translated file lists the error detail with Object.entries (#484)', async () => {
  const source = readFileSync(new URL('./corpus/translate/accept/errorFieldRecordDetail.ts', import.meta.url), 'utf8');
  const calls: Array<[string, bigint, number, number]> = [['a-1', -2n, 5, 10], ['b', 3n, 11.5, 10]];
  const run = spawnSync(tolean, ['interpret'], {
    input: JSON.stringify({ programs: [{ source,
      calls: calls.map((args) => ({ function: 'ship', args: args.map(encode) })) }] }),
    encoding: 'utf8',
  });
  expect(run.status, run.stderr).toBe(0);
  const lean = (JSON.parse(run.stdout) as { programs: Array<Interpreted> }).programs[0];
  if (lean === undefined || !lean.parsed) throw new Error('not parsed');
  expect(lean.accepted).toBe(true);
  // The reader of the issue, outside the translated file.
  const describe = (detail: object): string =>
    Object.entries(detail).map(([key, value]) => `${key}=${String(value)}`).join(' ');
  const dir = mkdtempSync(join(tmpdir(), 'tolean-record-reader-'));
  writeFileSync(join(dir, 'detail.mjs'), ts.transpileModule(source, {
    compilerOptions: { target: ts.ScriptTarget.ES2022, module: ts.ModuleKind.ESNext },
  }).outputText);
  writeFileSync(join(dir, 'reader.mjs'), `import { ShipError } from './detail.mjs';
export function describe(error) {
  if (error instanceof ShipError) {
    return Object.entries(error.detail).map(([key, value]) => key + '=' + String(value)).join(' ');
  }
  return 'unknown';
}
export { ship } from './detail.mjs';
`);
  const mod = await import(pathToFileURL(join(dir, 'reader.mjs')).href);
  const expected = ['sku=a-1 count=-2', 'atMs=11.5 cutoffMs=10 carrier=null'];
  for (const [i, args] of calls.entries()) {
    let line = 'did not throw';
    try { mod.ship(...args); } catch (error) { line = mod.describe(error); }
    expect(line).toBe(expected[i]);
    const result = lean.results[i];
    if (result === null || result === undefined || !('throws' in result)) throw new Error('Lean did not throw');
    const thrown = result.throws;
    if (thrown === null || typeof thrown !== 'object' || !('error' in thrown)) throw new Error('not an error');
    const detail = thrown.error[1].find(([k]) => k === 'detail')?.[1];
    if (detail === undefined) throw new Error('no detail');
    expect(describe(decode(detail) as object)).toBe(expected[i]);
  }
});

test('a module constant thrown as an error detail lists its entries in Node order (#484)', async () => {
  const source = readFileSync(new URL('./corpus/translate/accept/moduleConstRecord.ts', import.meta.url), 'utf8');
  const run = spawnSync(tolean, ['interpret'], {
    input: JSON.stringify({ programs: [{ source, calls: [{ function: 'ship', args: [encode(101n)] }] }] }),
    encoding: 'utf8',
  });
  expect(run.status, run.stderr).toBe(0);
  const lean = (JSON.parse(run.stdout) as { programs: Array<Interpreted> }).programs[0];
  if (lean === undefined || !lean.parsed) throw new Error('not parsed');
  expect(lean.accepted).toBe(true);
  const describe = (detail: object): string =>
    Object.entries(detail).map(([key, value]) => `${key}=${String(value)}`).join(' ');
  const dir = mkdtempSync(join(tmpdir(), 'tolean-const-record-'));
  const path = join(dir, 'case.mjs');
  writeFileSync(path, ts.transpileModule(source, {
    compilerOptions: { target: ts.ScriptTarget.ES2022, module: ts.ModuleKind.ESNext },
  }).outputText);
  const mod = await import(pathToFileURL(path).href);
  let expected = 'did not throw';
  try { mod.ship(101n); } catch (error) { expected = describe((error as { detail: object }).detail); }
  expect(expected).toBe('zone=3 attempt=1');
  const result = lean.results[0];
  if (result === null || result === undefined || !('throws' in result)) throw new Error('Lean did not throw');
  const thrown = result.throws;
  if (thrown === null || typeof thrown !== 'object' || !('error' in thrown)) throw new Error('not an error');
  const detail = thrown.error[1].find(([k]) => k === 'detail')?.[1];
  if (detail === undefined) throw new Error('no detail');
  expect(describe(decode(detail) as object)).toBe(expected);
});

test('declared error classes take precedence over built-in constructors in the interpreter', async () => {
  const cases: Array<{ name: string; source: string; accepted: boolean; args?: Array<unknown> }> = [
    { name: 'Set', source: `class Set extends Error {}
      export function check(): number { throw new Set("ab"); }`,
      accepted: false },
    ...['Set', 'Map', 'Date'].map((name) => ({
      name,
      source: `class ${name} extends Error {}
        export function check(): number { throw new ${name}(); }`,
      accepted: false,
    })),
    ...['Set', 'Map', 'Date'].map((name) => ({
      name,
      source: `class ${name} extends Error {
        constructor(message: string, readonly code: number) { super(message); }
      }
      export function check(): number { throw new ${name}("ab", 7); }`,
      accepted: false,
    })),
    {
      name: 'error class without a constructor',
      source: `class E extends Error {}
        export function check(n: number): number {
          if (n < 0) { throw new E(); }
          return n;
        }`,
      args: [-1],
      accepted: true,
    },
    { name: 'built-in Set', source: `export function check(): number {
      return new Set(["a", "b"]).size;
    }`, accepted: true },
  ];
  const targets = [
    { name: 'ES2015', target: ts.ScriptTarget.ES2015 },
    { name: 'ES2022', target: ts.ScriptTarget.ES2022 },
    { name: 'ES2024', target: ts.ScriptTarget.ES2024 },
  ];
  const programs = cases.flatMap(({ source, args }) => targets.map(({ name }) => ({
    source, target: name, calls: [{ function: 'check', args: (args ?? []).map(encode) }],
  })));
  const run = spawnSync(tolean, ['interpret'], {
    input: JSON.stringify({ programs }),
    encoding: 'utf8',
  });
  expect(run.status, run.stderr).toBe(0);
  const interpreted = (JSON.parse(run.stdout) as { programs: Array<Interpreted> }).programs;
  expect(interpreted).toHaveLength(programs.length);
  const dir = mkdtempSync(join(tmpdir(), 'tolean-shadowed-error-class-'));
  for (const [i, scenario] of cases.entries()) {
    for (const [j, target] of targets.entries()) {
      const result = interpreted[i * targets.length + j];
      expect(result?.parsed, scenario.source).toBe(true);
      if (result === undefined || !result.parsed) continue;
      expect(result.accepted, scenario.source).toBe(scenario.accepted);
      const path = join(dir, `case${i}-${target.name}.mjs`);
      writeFileSync(path, ts.transpileModule(scenario.source, {
        compilerOptions: { target: target.target, module: ts.ModuleKind.ESNext },
      }).outputText);
      const mod = await import(pathToFileURL(path).href);
      let actual: { value: unknown } | { throws: unknown };
      try { actual = { value: mod.check(...(scenario.args ?? [])) }; } catch (error) { actual = { throws: error }; }
      const interpretedResult = result.results[0];
      if ('throws' in actual) {
        const thrown = interpretedResult !== null && interpretedResult !== undefined && 'throws' in interpretedResult
          ? interpretedResult.throws : undefined;
        expect(thrown !== undefined && thrown !== null && typeof thrown === 'object' && 'error' in thrown
          ? canonical(thrown) : 'did not throw a declared error', scenario.source).toBe(shownThrow(actual.throws));
      } else {
        expect(interpretedResult !== null && interpretedResult !== undefined && 'value' in interpretedResult
          ? canonical(interpretedResult.value) : 'did not return', scenario.source).toBe(canonical(encode(actual.value)));
      }
    }
  }
});

test('error fields refuse unsupported names but allow plain parameters', async () => {
  const cases: Array<{ fields: string; params: string; body: string; accepted: boolean;
    es2015Keys?: string[]; esNextKeys?: string[]; className?: string; skipKeys?: boolean }> = [
    { fields: 'readonly __proto__: number;', params: '__proto__: number',
      body: 'this.__proto__ = __proto__;', accepted: false,
      es2015Keys: [], esNextKeys: ['__proto__'] },
    { fields: '', params: 'readonly __proto__: number',
      body: '', accepted: false, es2015Keys: [], esNextKeys: ['__proto__'] },
    { fields: '', params: 'readonly __proto__: number',
      body: '', className: 'Date', accepted: false,
      es2015Keys: [], esNextKeys: ['__proto__'] },
    { fields: '', params: 'readonly __proto__: number',
      body: '', className: 'Set', accepted: false,
      es2015Keys: [], esNextKeys: ['__proto__'] },
    { fields: '', params: 'readonly message: string',
      body: '', accepted: false, skipKeys: true },
    { fields: '', params: 'readonly stack: string',
      body: '', accepted: false, skipKeys: true },
    { fields: 'readonly code: number;', params: 'code: number',
      body: 'this.code = code;', accepted: true,
      es2015Keys: ['code'], esNextKeys: ['code'] },
    { fields: '', params: 'readonly code: number',
      body: '', accepted: true, es2015Keys: ['code'], esNextKeys: ['code'] },
    { fields: '', params: '__proto__: number',
      body: '', accepted: true, es2015Keys: [], esNextKeys: [] },
  ];
  const dir = mkdtempSync(join(tmpdir(), 'tolean-proto-error-'));
  for (const [i, entry] of cases.entries()) {
    const className = entry.className ?? 'E';
    const source = `class ${className} extends Error {
      ${entry.fields}
      constructor(${entry.params}) { super("bad"); ${entry.body} }
    }
    export function check(): number { throw new ${className}(7); }`;
    const programs = ['ES2015', 'ES2022', 'ES2024'].map(target => ({
      source, target, calls: [{ function: 'check', args: [] }],
    }));
    const run = spawnSync(tolean, ['interpret'], {
      input: JSON.stringify({ programs }),
      encoding: 'utf8',
    });
    expect(run.status, run.stderr).toBe(0);
    const interpreted = (JSON.parse(run.stdout) as { programs: Array<Interpreted> }).programs;
    expect(interpreted).toHaveLength(programs.length);
    for (const result of interpreted) {
      expect(result.parsed, source).toBe(true);
      if (!result.parsed) continue;
      expect(result.accepted, source).toBe(entry.accepted);
      if (!entry.accepted) expect(result.results, source).toEqual([null]);
    }
    const lean = interpreted[0];
    expect(lean?.parsed, source).toBe(true);
    if (lean === undefined || !lean.parsed) continue;
    expect(lean.accepted, source).toBe(entry.accepted);
    for (const target of [ts.ScriptTarget.ES2015, ts.ScriptTarget.ESNext]) {
      const path = join(dir, `case${i}-${target}.mjs`);
      writeFileSync(path, ts.transpileModule(source, {
        compilerOptions: { target, module: ts.ModuleKind.ESNext },
      }).outputText);
      const mod = await import(pathToFileURL(path).href);
      let thrown: unknown;
      try { mod.check(); } catch (error) { thrown = error; }
      expect(thrown).toBeInstanceOf(Error);
      if (!entry.skipKeys) {
        const keys = (target === ts.ScriptTarget.ES2015 ? entry.es2015Keys : entry.esNextKeys) ?? [];
        expect(Object.keys(thrown as Error)).toEqual(keys);
        expect(Object.hasOwn(thrown as Error, '__proto__')).toBe(keys.includes('__proto__'));
      }
      if (entry.accepted) {
        const result = lean.results[0];
        expect(result !== null && result !== undefined && 'throws' in result
          ? canonical(result.throws) : 'did not throw').toBe(shownThrow(thrown));
      }
    }
  }
});

test('error field normalization refuses missing, repeated and computed assignments', () => {
  const cases = [
    ['readonly line: number;', 'line: number', ''],
    ['readonly line: number;', 'line: number', 'this.line = line; this.line = line;'],
    ['readonly line: number;', 'line: number', 'if (line > 0) this.line = line;'],
    ['readonly line: number;', 'line: number', 'this.line = line + 1;'],
    ['readonly line: number;', 'other: number', 'this.line = other;'],
    ['readonly line: string;', 'line: number', 'this.line = line;'],
    ['readonly line: number; readonly line: number;', 'line: number', 'this.line = line;'],
    ['readonly line: number;', 'readonly line: number', 'this.line = line;'],
    ['readonly line?: number;', 'line: number', 'this.line = line;'],
    ['', 'line: number', 'this.line = line;'],
    ['readonly a: number; readonly b: number;', 'b: number, a: number', 'this.a = a; this.b = b;'],
    ['readonly a: number;', 'a: number, readonly b: number', 'this.a = a;'],
    ['readonly a: number; readonly b: number;', 'a: number, b: number', 'this.b = b; this.a = a;'],
  ];
  const programs = cases.map(([fields, params, assignments]) => ({
    source: `class ParseError extends Error { ${fields}
      constructor(${params}) { super("bad"); ${assignments} } }`,
    calls: [],
  }));
  const run = spawnSync(tolean, ['interpret'], { input: JSON.stringify({ programs }), encoding: 'utf8' });
  expect(run.status, run.stderr).toBe(0);
  const results = (JSON.parse(run.stdout) as { programs: Array<Interpreted> }).programs;
  expect(results).toHaveLength(cases.length);
  for (const [i, result] of results.entries()) expect(result.parsed, programs[i].source).toBe(false);
});

test('error names are ordinary properties, not constructor tags', async () => {
  const prefix = `class ParseError extends Error {
    readonly line: number;
    constructor(message: string, line: number) {
      super(message);
      ASSIGNMENTS
    }
  }
  export function check(line: number): number {
    if (line < 0) throw new ParseError("negative line", line);
    return line;
  }`;
  const cases = [undefined, 'ParseError', 'DifferentError', 'Error', '', '名字 😀', 'quote"\\\n']
    .flatMap((name) => [false, true].flatMap((before) =>
      [ts.ScriptTarget.ES2015, ts.ScriptTarget.ES2024].map((target) => {
        const assignment = name === undefined ? '' : `this.name = ${JSON.stringify(name)};`;
        const assignments = before ? `${assignment} this.line = line;` : `this.line = line; ${assignment}`;
        return { name, source: prefix.replace('ASSIGNMENTS', assignments), target,
          refused: name !== undefined && before && target < ts.ScriptTarget.ES2022 };
      })));
  const run = spawnSync(tolean, ['interpret'], {
    input: JSON.stringify({ programs: cases.map(({ source, target }) => ({
      source, target: target === ts.ScriptTarget.ES2015 ? 'ES2015' : 'ES2024',
      calls: [{ function: 'check', args: [encode(-3)] }],
    })) }), encoding: 'utf8',
  });
  expect(run.status, run.stderr).toBe(0);
  const results = (JSON.parse(run.stdout) as { programs: Array<Interpreted> }).programs;
  const dir = mkdtempSync(join(tmpdir(), 'tolean-error-names-'));
  for (const [i, { name, source, target, refused }] of cases.entries()) {
    const lean = results[i];
    expect(lean?.parsed, source).toBe(!refused);
    if (refused || lean === undefined || !lean.parsed) continue;
    expect(lean.accepted, source).toBe(true);
    const path = join(dir, `case${i}.mjs`);
    writeFileSync(path, ts.transpileModule(source, {
      compilerOptions: { target, module: ts.ModuleKind.ESNext },
    }).outputText);
    const mod = await import(pathToFileURL(path).href);
    let actual: unknown;
    try { mod.check(-3); } catch (error) { actual = error; }
    expect(actual).toBeInstanceOf(Error);
    expect((actual as Error).name).toBe(name ?? 'Error');
    expect((actual as Error).constructor.name).toBe('ParseError');
    const result = lean.results[0];
    expect(result !== undefined && result !== null && 'throws' in result
      ? canonical(result.throws) : 'did not throw', source).toBe(shownThrow(actual));
  }
});

test('error constructors refuse repeated, computed and conditional names', () => {
  const assignments = [
    'this.name = label;',
    'this.name = "a" + "b";',
    'this.name = "a"; this.name = "b";',
    'if (label === "x") this.name = "a";',
    'this["name"] = "a";',
  ];
  const programs = assignments.map((assignment) => ({
    source: `class E extends Error { constructor(label: string) { super(label); ${assignment} } }`,
    calls: [],
  }));
  const run = spawnSync(tolean, ['interpret'], { input: JSON.stringify({ programs }), encoding: 'utf8' });
  expect(run.status, run.stderr).toBe(0);
  const results = (JSON.parse(run.stdout) as { programs: Array<Interpreted> }).programs;
  for (const [i, result] of results.entries()) expect(result.parsed, programs[i].source).toBe(false);
});

test('the evaluator reads modeled error fields outside the translated subset', async () => {
  const sources = [
    'export function name(): string { return new Error("message").name; }',
    `class E extends Error { constructor(text: string) { super(text); this.name = "Different"; } }
      export function name(): string { return new E("message").name; }`,
    'export function name(): string { return new Error("message").message; }',
    `class E extends Error { constructor(text: string, readonly detail: string) { super(text); } }
      export function name(): string { return new E("message", "detail").detail; }`,
  ];
  const run = spawnSync(tolean, ['interpret'], {
    input: JSON.stringify({ programs: sources.map((source) => ({
      source, calls: [{ function: 'name', args: [] }],
    })) }), encoding: 'utf8',
  });
  expect(run.status, run.stderr).toBe(0);
  const results = (JSON.parse(run.stdout) as { programs: Array<Interpreted> }).programs;
  const dir = mkdtempSync(join(tmpdir(), 'tolean-error-name-read-'));
  for (const [i, source] of sources.entries()) {
    const lean = results[i];
    expect(lean?.parsed).toBe(true);
    if (lean === undefined || !lean.parsed) continue;
    // General construction of error values is still outside translation.
    expect(lean.accepted).toBe(false);
    const path = join(dir, `case${i}.mjs`);
    writeFileSync(path, ts.transpileModule(source, {
      compilerOptions: { target: ts.ScriptTarget.ESNext, module: ts.ModuleKind.ESNext },
    }).outputText);
    const mod = await import(pathToFileURL(path).href);
    const result = lean.results[0];
    expect(result !== undefined && result !== null && 'value' in result
      ? canonical(result.value) : 'did not return').toBe(canonical(encode(mod.name())));
  }
});

test('unmodeled Error member reads are refused by the interpreter and translator', () => {
  const programs = ['stack', '__proto__', 'constructor', 'toString', 'cause', 'missing']
    .flatMap((property) => [
      `export function read(): string { return new Error("message").${property}; }`,
      `class E extends Error {
        constructor(text: string, readonly line: number) {
          super(text); this.name = "Different";
        }
      }
      export function read(): string { return new E("message", 1).${property}; }`,
    ]).map((source) => ({ source, calls: [{ function: 'read', args: [] }] }));
  const run = spawnSync(tolean, ['interpret'], {
    input: JSON.stringify({ programs }), encoding: 'utf8',
  });
  expect(run.status, run.stderr).toBe(0);
  const results = (JSON.parse(run.stdout) as { programs: Array<Interpreted> }).programs;
  expect(results).toHaveLength(programs.length);
  for (const [i, result] of results.entries()) {
    expect(result.parsed, programs[i].source).toBe(true);
    if (!result.parsed) continue;
    expect(result.accepted, programs[i].source).toBe(false);
    expect(result.results, programs[i].source).toEqual([null]);
  }
});

test('type re-exports introduce no runtime binding', async () => {
  const source = 'export type { Point } from "./origin.ts"; export function f(n: bigint): bigint { return n + 1n; }';
  const input = { programs: [{ source, calls: [{ function: 'f', args: [encode(4n)] }] }] };
  const run = spawnSync(tolean, ['interpret'], { input: JSON.stringify(input), encoding: 'utf8' });
  expect(run.status, run.stderr).toBe(0);
  const result = (JSON.parse(run.stdout) as { programs: Array<Interpreted> }).programs[0];
  expect(result?.parsed).toBe(true);
  if (result === undefined || !result.parsed) return;
  const dir = mkdtempSync(join(tmpdir(), 'tolean-type-reexport-'));
  writeFileSync(join(dir, 'origin.ts'), 'export interface Point { readonly x: bigint }');
  const path = join(dir, 'barrel.mjs');
  writeFileSync(path, ts.transpileModule(source, { compilerOptions: { target: ts.ScriptTarget.ES2022, module: ts.ModuleKind.ESNext } }).outputText);
  const mod = await import(pathToFileURL(path).href) as { f: (n: bigint) => bigint };
  const value = result.results[0]?.value;
  expect(value === undefined ? 'no value' : canonical(value)).toBe(canonical(encode(mod.f(4n))));
});

test('the interpreter reads comparisons separated by expression operators as Node does', async () => {
  const sources = [
    'export function f(a: number, b: number, c: number, d: number): boolean { return a < b && c > d; }',
    'export function f(a: number, b: number, c: number, d: number): boolean { return a < b || c > d; }',
    'export function f(x: number, n: number): boolean { return x < n && n > 0; }',
    'export function f(p: boolean, q: number, r: number, s: number, u: number): boolean { return p === q < r === s > u; }',
    ...['===', '!=='].map(
      (op) => `export function f(a: number, b: number, c: number, d: number) { return a < b ${op} c > d; }`,
    ),
    ...['+', '*', '/'].map(
      (op) => `export function f(a: number, b: number, c: number, d: number) { return a < b ${op} c === d > 0; }`,
    ),
  ];
  const inputs = [[1, 2, 4, 3, 2], [2, 1, 4, 3, 4], [1, 2, 3, 4, 5], [NaN, 2, 4, 3, 0], [1, Infinity, 4, 3, 1]];
  const argumentsFor = (i: number, args: Array<number>): Array<number | boolean> =>
    i === 3 ? [args[0] === 1, ...args.slice(1)] : args.slice(0, i === 2 ? 2 : 4);
  const dir = mkdtempSync(join(tmpdir(), 'tolean-comparisons-'));
  const paths = sources.map((source, i) => {
    const path = join(dir, `case${i}.ts`);
    writeFileSync(path, source);
    return path;
  });
  const program = ts.createProgram(paths, {
    target: ts.ScriptTarget.ES2024, noEmit: true, strict: true, types: [], skipLibCheck: true,
  });
  expect(ts.getPreEmitDiagnostics(program).map((d) => ts.flattenDiagnosticMessageText(d.messageText, '\n'))).toEqual([]);
  const input = {
    programs: sources.map((source, i) => ({
      source,
      calls: inputs.map((args) => ({ function: 'f', args: argumentsFor(i, args).map(encode) })),
    })),
  };
  const run = spawnSync(tolean, ['interpret'], { input: JSON.stringify(input), encoding: 'utf8' });
  expect(run.status, run.stderr).toBe(0);
  const results = (JSON.parse(run.stdout) as { programs: Array<Interpreted> }).programs;
  for (const [i, source] of sources.entries()) {
    const lean = results[i];
    expect(lean?.parsed, source).toBe(true);
    if (lean === undefined || !lean.parsed) continue;
    const path = join(dir, `case${i}.mjs`);
    writeFileSync(path, ts.transpileModule(source, { compilerOptions: { target: ts.ScriptTarget.ESNext, module: ts.ModuleKind.ESNext } }).outputText);
    const mod = (await import(pathToFileURL(path).href)) as { f: (...args: Array<number | boolean>) => boolean };
    for (const [j, args] of inputs.entries()) {
      expect(lean.results[j]?.value, source).toBe(mod.f(...argumentsFor(i, args)));
    }
  }
});

// TypeScript 6.0.3 reads `g(a < b, c > d)` as two comparisons, because `d`
// cannot follow type arguments. It reads `c >= d` as one token, which cannot
// close them. Tolean reads both the same way.
test('the interpreter reads comparison arguments as Node does', async () => {
  const sources = [' > d', ' > -d', ' >= d'].map((rest) => [
    'function g(l: boolean, r: boolean): boolean { return l && !r; }',
    `export function f(a: number, b: number, c: number, d: number): boolean { return g(a < b, c${rest}); }`,
  ].join('\n'));
  const inputs = [[1, 2, 4, 3], [2, 1, 4, 3], [1, 2, 3, 4], [NaN, 2, 4, 3], [1, Infinity, -4, -3]];
  const dir = mkdtempSync(join(tmpdir(), 'tolean-comparison-arguments-'));
  const paths = sources.map((source, i) => {
    const path = join(dir, `case${i}.ts`);
    writeFileSync(path, source);
    return path;
  });
  const program = ts.createProgram(paths, {
    target: ts.ScriptTarget.ES2024, noEmit: true, strict: true, types: [], skipLibCheck: true,
  });
  expect(ts.getPreEmitDiagnostics(program).map((d) => ts.flattenDiagnosticMessageText(d.messageText, '\n'))).toEqual([]);
  const input = {
    programs: sources.map((source) => ({
      source,
      calls: inputs.map((args) => ({ function: 'f', args: args.map(encode) })),
    })),
  };
  const run = spawnSync(tolean, ['interpret'], { input: JSON.stringify(input), encoding: 'utf8' });
  expect(run.status, run.stderr).toBe(0);
  const results = (JSON.parse(run.stdout) as { programs: Array<Interpreted> }).programs;
  for (const [i, source] of sources.entries()) {
    const lean = results[i];
    expect(lean?.parsed, source).toBe(true);
    if (lean === undefined || !lean.parsed) continue;
    const path = join(dir, `case${i}.mjs`);
    writeFileSync(path, ts.transpileModule(source, { compilerOptions: { target: ts.ScriptTarget.ESNext, module: ts.ModuleKind.ESNext } }).outputText);
    const mod = (await import(pathToFileURL(path).href)) as { f: (...args: Array<number>) => boolean };
    for (const [j, args] of inputs.entries()) {
      expect(lean.results[j]?.value, source).toBe(mod.f(...args));
    }
  }
});

// A parameter that a call leaves out is `undefined`, both for a call inside
// the program and for the call that runs it, as in Node.
test('the interpreter binds a parameter that a call leaves out to undefined', async () => {
  const cases: Array<{ source: string; args: Array<unknown> }> = [
    ...[[], [null], [0n], [5n]].map((args) => ({
      source: 'export function f(x?: bigint | null): bigint { return x ?? 10n; }',
      args,
    })),
    ...[[], [null], [5n]].map((args) => ({
      source: 'export function f(x?: bigint | null): boolean { return x === null; }',
      args,
    })),
    ...[[], [null], [5n]].map((args) => ({
      source: 'export function f(x?: bigint | null): boolean { return x == null; }',
      args,
    })),
    ...[[], [null], [5n]].map((args) => ({
      source: 'export function f(x?: bigint | null): boolean { return x === undefined; }',
      args,
    })),
    ...[[], [null], [5n]].map((args) => ({
      source: 'export function f(x?: bigint | null): bigint { if (x != null) return x; return 0n; }',
      args,
    })),
    ...[[], [null], [5n]].map((args) => ({
      source: 'export function f(x?: bigint | null): bigint { if (x !== null) return x ?? 10n; return 0n; }',
      args,
    })),
    ...[[], [null], [5n]].map((args) => ({
      source: 'export function f(x?: bigint | null): bigint { if (x === null) return 1n; return 0n; }',
      args,
    })),
    ...[[], [null], [5n]].map((args) => ({
      source: 'export function f(x?: bigint | null): bigint { if (x === undefined) return 1n; return 0n; }',
      args,
    })),
    {
      source:
        'function g(x?: bigint | null): bigint { return x ?? 10n; }\n' +
        'export function f(): bigint { return g(); }',
      args: [],
    },
    ...[
      'value === null || false',
      'value !== null && true',
      'value === undefined || false',
      'value !== undefined && true',
    ].flatMap((expression) => [[], [undefined], [null], [5n]].map((args) => ({
      source: `export function f(value?: bigint | null): boolean { return ${expression}; }`,
      args,
    }))),
    ...[[], [null], [5n]].map((args) => ({
      source: 'export function f(x?: bigint | null): bigint { if (x === undefined) return 0n; if (x === null) return 1n; return x; }',
      args,
    })),
    ...[{}, { limit: null }, { limit: 5n }].map((value) => ({
      source: 'interface Settings { readonly limit?: bigint | null; } export function f(s: Settings): bigint { return s.limit ?? 10n; }',
      args: [value],
    })),
    ...[{}, { limit: null }, { limit: 5n }].map((value) => ({
      source: 'interface JSNullish { readonly limit?: bigint | null; } export function f(s: JSNullish): bigint { return s.limit ?? 10n; }',
      args: [value],
    })),
    ...[{}, { limit: null }, { limit: 5n }].map((value) => ({
      source: 'interface Settings { readonly limit?: bigint | null; } export function f(s: Settings): boolean { return s.limit === null; }',
      args: [value],
    })),
    ...[{}, { limit: null }, { limit: 5n }].map((value) => ({
      source: 'interface Settings { readonly limit?: bigint | null; } export function f(s: Settings): boolean { return s.limit == null; }',
      args: [value],
    })),
    ...[{}, { limit: null }, { limit: 5n }].map((value) => ({
      source: 'interface Settings { readonly limit?: bigint | null; } export function f(s: Settings): boolean { return s.limit === undefined; }',
      args: [value],
    })),
    ...[[], [null], [{ count: null }], [{ count: 5n }]].map((args) => ({
      source: 'interface Inner { readonly count: bigint | null; } export function f(x?: Inner | null): bigint { return x?.count ?? 10n; }',
      args,
    })),
    ...[null, {}, { count: null }, { count: 5n }].map((value) => ({
      source: 'interface Inner { readonly count?: bigint | null; } export function f(x: Inner | null): bigint { return x?.count ?? 10n; }',
      args: [value],
    })),
    ...[[], [null], [{}], [{ count: null }], [{ count: 5n }]].map((args) => ({
      source: 'interface Inner { readonly count?: bigint | null; } export function f(x?: Inner | null): bigint { return x?.count ?? 10n; }',
      args,
    })),
    ...[{}, { value: null }, { value: 5n }].map((value) => ({
      source: 'type Maybe<T> = T | null; interface Settings { readonly value?: Maybe<bigint | null>; } export function f(s: Settings): bigint { return s.value ?? 10n; }',
      args: [value],
    })),
    { source: 'export function f(a: bigint, b?: bigint): bigint { return a + (b ?? 10n); }', args: [1n] },
    {
      source:
        'function h(a: bigint, b?: bigint): bigint { if (b === undefined) { return a; } return a + b; }\n' +
        'export function f(a: bigint): bigint { return h(a) + h(a, 2n) + h(a, undefined); }',
      args: [3n],
    },
    { source: 'export function f(a?: boolean): boolean { return a !== undefined; }', args: [] },
    { source: 'export function f(a?: number): number | null { return a ?? null; }', args: [] },
    { source: 'export function f(): bigint | undefined { return undefined; }', args: [] },
    { source: 'export function f(a: bigint): undefined | bigint { return a; }', args: [7n] },
    {
      source: 'export function f(a: bigint): bigint { let x: bigint | undefined = undefined; x = a; return x ?? 0n; }',
      args: [9n],
    },
    { source: 'export function f(a?: bigint): bigint | undefined { const x: bigint | undefined = a; return x; }', args: [] },
    { source: 'export function f(a?: bigint): bigint | undefined { const x: bigint | undefined = a; return x; }', args: [0n] },
    ...[
      'x !== undefined && x > 0n',
      'undefined === x || x > 0n',
      '!(x === undefined) && x > 0n',
      '!(undefined !== x) || x > 0n',
      'x === undefined ? false : x > 0n',
      '!(x === undefined) ? x > 0n : false',
    ].flatMap((body) => [[], [-1n], [0n], [1n]].map((args) => ({
      source: `export function f(x?: bigint): boolean { return ${body}; }`,
      args,
    }))),
  ];
  const input = {
    programs: cases.map(({ source, args }) => ({ source, calls: [{ function: 'f', args: args.map(encode) }] })),
  };
  const run = spawnSync(tolean, ['interpret'], { input: JSON.stringify(input), encoding: 'utf8' });
  expect(run.status, run.stderr).toBe(0);
  const results = (JSON.parse(run.stdout) as { programs: Array<Interpreted> }).programs;
  const dir = mkdtempSync(join(tmpdir(), 'tolean-optional-'));
  for (const [i, { source, args }] of cases.entries()) {
    const lean = results[i];
    expect(lean?.parsed, source).toBe(true);
    if (lean === undefined || !lean.parsed) continue;
    const path = join(dir, `case${i}.mjs`);
    writeFileSync(path, ts.transpileModule(source, { compilerOptions: { target: ts.ScriptTarget.ESNext, module: ts.ModuleKind.ESNext } }).outputText);
    const mod = (await import(pathToFileURL(path).href)) as { f: (...a: Array<unknown>) => unknown };
    const value = lean.results[0]?.value;
    expect(value === undefined ? 'no value' : canonical(value), source).toBe(canonical(encode(mod.f(...args))));
  }
});

// `at` and `slice` read a number argument with `ToIntegerOrInfinity`: a
// fraction rounds toward zero, `NaN` is 0, and an infinite or huge number lands
// past an end of the array. Random programs rarely pass such an index, so
// these cases run each shape on each kind of number.
test('the interpreter reads the index of at and slice as Node does', async () => {
  const sources = [
    'export function f(xs: ReadonlyArray<bigint>, i: number): bigint | null { return xs.at(i) ?? null; }',
    'export function f(xs: ReadonlyArray<bigint>, i: number): ReadonlyArray<bigint> { return xs.slice(i); }',
    'export function f(xs: ReadonlyArray<bigint>, i: number): ReadonlyArray<bigint> { return xs.slice(1, i); }',
    'export function f(xs: ReadonlyArray<bigint>, i: number): ReadonlyArray<bigint> { return xs.slice(i, -1); }',
  ];
  const indexes = [0, -0, 1, -1, 0.5, -0.5, 2.7, -2.7, 3, 9, -9, NaN, Infinity, -Infinity, 2 ** 53, -(2 ** 53), 1e308, -1e308];
  const xs = [10n, 20n, 30n, 40n];
  const cases = sources.flatMap((source) => indexes.map((i) => ({ source, args: [xs, i] })));
  const input = {
    programs: cases.map(({ source, args }) => ({ source, calls: [{ function: 'f', args: args.map(encode) }] })),
  };
  const run = spawnSync(tolean, ['interpret'], { input: JSON.stringify(input), encoding: 'utf8' });
  expect(run.status, run.stderr).toBe(0);
  const results = (JSON.parse(run.stdout) as { programs: Array<Interpreted> }).programs;
  const dir = mkdtempSync(join(tmpdir(), 'tolean-index-'));
  for (const [k, source] of sources.entries()) {
    const path = join(dir, `case${k}.mjs`);
    writeFileSync(path, ts.transpileModule(source, { compilerOptions: { target: ts.ScriptTarget.ESNext, module: ts.ModuleKind.ESNext } }).outputText);
    const mod = (await import(pathToFileURL(path).href)) as { f: (...a: Array<unknown>) => unknown };
    for (const [j, i] of indexes.entries()) {
      const lean = results[k * indexes.length + j];
      expect(lean?.parsed, source).toBe(true);
      if (lean === undefined || !lean.parsed) continue;
      const value = lean.results[0]?.value;
      expect(value === undefined ? 'no value' : canonical(value), `${source} with ${i}`).toBe(canonical(encode(mod.f(xs, i))));
    }
  }
});

test('object bindings agree with Node destructuring', async () => {
  const source = `
    export interface Span { readonly start: number; readonly end: number; }
    export function length(s: Span): number {
      const { start, end } = s;
      return end - start;
    }
  `;
  const spans = [
    { start: 2, end: 9 },
    { start: -5, end: 3 },
    { start: 0, end: -0 },
    { start: Infinity, end: Infinity },
    { start: NaN, end: 1 },
  ];
  const run = spawnSync(tolean, ['interpret'], {
    input: JSON.stringify({
      programs: [{ source, calls: spans.map(s => ({ function: 'length', args: [encode(s)] })) }],
    }),
    encoding: 'utf8',
  });
  expect(run.status, run.stderr).toBe(0);
  const result = (JSON.parse(run.stdout) as { programs: Array<Interpreted> }).programs[0];
  expect(result?.parsed).toBe(true);
  if (result === undefined || !result.parsed) return;
  for (const [i, span] of spans.entries()) {
    const { start, end } = span;
    const value = result.results[i]?.value;
    expect(value === undefined ? 'no value' : canonical(value))
      .toBe(canonical(encode(end - start)));
  }
});

test('renamed, partial and call-source object bindings agree with Node', async () => {
  const header = `
    export interface Pair { readonly a: number; readonly b: number; readonly extra: number; }
    export function getPair(o: Pair): Pair { return o; }
  `;
  const bodies = [
    'const { a: b, b: a } = o; return a - b;',
    'const { b: x } = o; return x;',
    'const { a: x, a: y } = o; return x + y;',
    'const { a, b } = getPair(o); return a - b;',
    'let { a: x, b } = o; x = x + b; return x;',
    'const _objectField0 = 7; const { a, b } = o; return a + b + _objectField0;',
    'const { a: by, b: match } = o; return match - by;',
  ];
  const sources = bodies.map(body => `${header} export function f(o: Pair): number { ${body} }`);
  const inputs = [{ a: 2, b: 9, extra: 11 }, { a: -5, b: 3, extra: 0 }, { a: 0, b: -0, extra: 1 }];
  const run = spawnSync(tolean, ['interpret'], {
    input: JSON.stringify({
      programs: sources.map(source => ({
        source, calls: inputs.map(o => ({ function: 'f', args: [encode(o)] })),
      })),
    }),
    encoding: 'utf8',
  });
  expect(run.status, run.stderr).toBe(0);
  const results = (JSON.parse(run.stdout) as { programs: Array<Interpreted> }).programs;
  const dir = mkdtempSync(join(tmpdir(), 'tolean-object-bindings-'));
  for (const [i, source] of sources.entries()) {
    const path = join(dir, `case${i}.mjs`);
    writeFileSync(path, ts.transpileModule(source, {
      compilerOptions: { target: ts.ScriptTarget.ESNext, module: ts.ModuleKind.ESNext },
    }).outputText);
    const mod = (await import(pathToFileURL(path).href)) as { f: (o: unknown) => unknown };
    const result = results[i];
    expect(result?.parsed, source).toBe(true);
    if (result === undefined || !result.parsed) continue;
    for (const [j, input] of inputs.entries()) {
      const value = result.results[j]?.value;
      expect(value === undefined ? 'no value' : canonical(value), source)
        .toBe(canonical(encode(mod.f(input))));
    }
  }
});

test('object bindings inside try bodies are refused', () => {
  const source = readFileSync(new URL('./corpus/translate/reject/tryObjectDestructure.ts', import.meta.url), 'utf8');
  const run = spawnSync(tolean, ['interpret'], {
    input: JSON.stringify({ programs: [{ source, calls: [{
      function: 'inTry', args: [encode({ a: 3n, b: 5n })],
    }] }] }),
    encoding: 'utf8',
  });
  expect(run.status, run.stderr).toBe(0);
  const result = (JSON.parse(run.stdout) as { programs: Array<Interpreted> }).programs[0];
  expect(result?.parsed).toBe(true);
  if (result === undefined || !result.parsed) throw new Error('try refusal fixture did not parse');
  expect(result.accepted).toBe(false);
  expect(result.results[0]?.value).toBeUndefined();
});

test('object bindings compose with catch and indexed access in Node', async () => {
  const source = readFileSync(new URL('./corpus/translate/accept/objectDestructureComposition.ts', import.meta.url), 'utf8');
  const calls: Array<{ function: string; args: Array<unknown> }> = [];
  for (const [a, b] of [[0n, 0n], [-19n, 27n], [2n ** 80n, -3n]]) {
    const pair = { a, b };
    for (const fail of [false, true]) calls.push({ function: 'inCatch', args: [pair, fail] });
    calls.push({ function: 'fromIndex', args: [{ pair, other: { a: b, b: a } }] });
  }
  const run = spawnSync(tolean, ['interpret'], {
    input: JSON.stringify({ programs: [{ source, calls: calls.map(c => ({
      function: c.function, args: c.args.map(encode),
    })) }] }),
    encoding: 'utf8',
  });
  expect(run.status, run.stderr).toBe(0);
  const result = (JSON.parse(run.stdout) as { programs: Array<Interpreted> }).programs[0];
  expect(result?.parsed).toBe(true);
  if (result === undefined || !result.parsed) throw new Error('composition fixture did not parse');
  expect(result.accepted).toBe(true);
  const dir = mkdtempSync(join(tmpdir(), 'tolean-object-composition-'));
  const path = join(dir, 'index.mjs');
  writeFileSync(path, ts.transpileModule(source, {
    compilerOptions: { target: ts.ScriptTarget.ESNext, module: ts.ModuleKind.ESNext },
  }).outputText);
  const mod = await import(pathToFileURL(path).href) as Record<string, (...xs: Array<unknown>) => unknown>;
  for (const [i, call] of calls.entries()) {
    const value = result.results[i]?.value;
    expect(value === undefined ? 'no value' : canonical(value), call.function)
      .toBe(canonical(encode(mod[call.function](...call.args))));
  }
});

test('an object binding cannot read its own name in its initializer', async () => {
  const source = `
    export interface Pair { readonly a: number; readonly b: number; }
    export function f(s: Pair): number {
      if (true) { const { a: s, b } = s; return s + b; }
      else { return 0; }
    }
  `;
  const run = spawnSync(tolean, ['interpret'], {
    input: JSON.stringify({ programs: [{
      source, calls: [{ function: 'f', args: [encode({ a: 2, b: 9 })] }],
    }] }),
    encoding: 'utf8',
  });
  expect(run.status, run.stderr).toBe(0);
  const result = (JSON.parse(run.stdout) as { programs: Array<Interpreted> }).programs[0];
  expect(result?.parsed).toBe(true);
  if (result === undefined || !result.parsed) return;
  expect(result.results[0]?.value).toBeUndefined();
  const dir = mkdtempSync(join(tmpdir(), 'tolean-object-tdz-'));
  const path = join(dir, 'case.mjs');
  writeFileSync(path, ts.transpileModule(source, {
    compilerOptions: { target: ts.ScriptTarget.ESNext, module: ts.ModuleKind.ESNext },
  }).outputText);
  const mod = (await import(pathToFileURL(path).href)) as { f: (s: unknown) => unknown };
  expect(() => mod.f({ a: 2, b: 9 })).toThrow(ReferenceError);
});

test('optional array indexing agrees with Node', async () => {
  const sources = [
    'export function f(xs: ReadonlyArray<bigint> | null): bigint { return xs?.[0] ?? 7n; }',
    'export function f(xs?: ReadonlyArray<bigint>): bigint { return xs?.[1] ?? 9n; }',
  ];
  const arrays = fc.sample(fc.array(fc.bigInt(), { maxLength: 8 }), { seed, numRuns: 50 });
  const args: Array<unknown> = [null, undefined, [], ...arrays];
  const input = {
    programs: sources.map(source => ({
      source,
      calls: args.map(xs => ({ function: 'f', args: [encode(xs)] })),
    })),
  };
  const run = spawnSync(tolean, ['interpret'], { input: JSON.stringify(input), encoding: 'utf8' });
  expect(run.status, run.stderr).toBe(0);
  const results = (JSON.parse(run.stdout) as { programs: Array<Interpreted> }).programs;
  const dir = mkdtempSync(join(tmpdir(), 'tolean-optional-index-'));
  for (const [i, source] of sources.entries()) {
    const path = join(dir, `case${i}.mjs`);
    writeFileSync(path, ts.transpileModule(source, {
      compilerOptions: { target: ts.ScriptTarget.ESNext, module: ts.ModuleKind.ESNext },
    }).outputText);
    const mod = (await import(pathToFileURL(path).href)) as { f: (xs: unknown) => unknown };
    const result = results[i];
    expect(result?.parsed, source).toBe(true);
    if (result === undefined || !result.parsed) continue;
    for (const [j, xs] of args.entries()) {
      const value = result.results[j]?.value;
      expect(value === undefined ? 'no value' : canonical(value), source)
        .toBe(canonical(encode(mod.f(xs))));
    }
  }
});

test('an absent optional receiver skips the index expression', async () => {
  const source = 'export function f(xs: ReadonlyArray<bigint> | null): bigint { return xs?.[missing()] ?? 11n; }';
  const run = spawnSync(tolean, ['interpret'], {
    input: JSON.stringify({ programs: [{ source, calls: [{ function: 'f', args: [null] }] }] }),
    encoding: 'utf8',
  });
  expect(run.status, run.stderr).toBe(0);
  const result = (JSON.parse(run.stdout) as { programs: Array<Interpreted> }).programs[0];
  expect(result?.parsed).toBe(true);
  if (result === undefined || !result.parsed) return;
  const dir = mkdtempSync(join(tmpdir(), 'tolean-optional-index-skip-'));
  const path = join(dir, 'skip.mjs');
  writeFileSync(path, ts.transpileModule(source, {
    compilerOptions: { target: ts.ScriptTarget.ESNext, module: ts.ModuleKind.ESNext },
  }).outputText);
  const mod = (await import(pathToFileURL(path).href)) as { f: (xs: null) => unknown };
  const value = result.results[0]?.value;
  expect(value === undefined ? 'no value' : canonical(value)).toBe(canonical(encode(mod.f(null))));
});

test('optional indexed member access handles every kind of number index', async () => {
  const source = 'export interface Item { readonly value: bigint; }\nexport function f(xs: ReadonlyArray<Item> | null, i: number): bigint { return xs?.[i]?.value ?? 17n; }';
  const arrays: Array<unknown> = [null, undefined, [], [{ value: 3n }, { value: 5n }, { value: 8n }]];
  const indexes = [NaN, Infinity, -Infinity, -0, 0, 1, 2, 3, -1, 0.5, Number.MAX_SAFE_INTEGER];
  const args = arrays.flatMap(xs => indexes.map(i => [xs, i]));
  const run = spawnSync(tolean, ['interpret'], {
    input: JSON.stringify({ programs: [{ source, calls: args.map(a => ({
      function: 'f', args: a.map(encode),
    })) }] }),
    encoding: 'utf8',
  });
  expect(run.status, run.stderr).toBe(0);
  const result = (JSON.parse(run.stdout) as { programs: Array<Interpreted> }).programs[0];
  expect(result?.parsed).toBe(true);
  if (result === undefined || !result.parsed) return;
  const dir = mkdtempSync(join(tmpdir(), 'tolean-optional-number-index-'));
  const path = join(dir, 'index.mjs');
  writeFileSync(path, ts.transpileModule(source, {
    compilerOptions: { target: ts.ScriptTarget.ESNext, module: ts.ModuleKind.ESNext },
  }).outputText);
  const mod = (await import(pathToFileURL(path).href)) as { f: (...xs: Array<unknown>) => unknown };
  for (const [j, a] of args.entries()) {
    const value = result.results[j]?.value;
    expect(value === undefined ? 'no value' : canonical(value))
      .toBe(canonical(encode(mod.f(...a))));
  }
});

test('strict-null expression and statement arms agree with Node', async () => {
  for (const fixture of ['optionalNullableStrictNullExpression', 'optionalNullableStrictNullReturn']) {
    const source = readFileSync(new URL(`./corpus/translate/accept/${fixture}.ts`, import.meta.url), 'utf8');
    expect(source).toContain('// certify: required');
    const calls = [null, undefined, 0n, -3n].flatMap(x => [
      { function: 'f', args: [x] },
      { function: 'inverted', args: [x] },
      { function: 'guardedSort', args: [[3, -1, 2], x] },
    ]);
    const run = spawnSync(tolean, ['interpret'], {
      input: JSON.stringify({ programs: [{ source, calls: calls.map(call => ({
        function: call.function, args: call.args.map(encode),
      })) }] }),
      encoding: 'utf8',
    });
    expect(run.status, run.stderr).toBe(0);
    const result = (JSON.parse(run.stdout) as { programs: Array<Interpreted> }).programs[0];
    expect(result?.parsed).toBe(true);
    if (result === undefined || !result.parsed) return;
    const dir = mkdtempSync(join(tmpdir(), 'tolean-strict-null-'));
    const path = join(dir, 'fixture.mjs');
    writeFileSync(path, ts.transpileModule(source, {
      compilerOptions: { target: ts.ScriptTarget.ESNext, module: ts.ModuleKind.ESNext },
    }).outputText);
    const mod = (await import(pathToFileURL(path).href)) as Record<string, (...args: unknown[]) => unknown>;
    for (const [i, call] of calls.entries()) {
      const value = result.results[i]?.value;
      expect(value === undefined ? 'no value' : canonical(value), `${fixture}.${call.function}`)
        .toBe(canonical(encode(mod[call.function]!(...call.args))));
    }
  }
});

test('optional tuple and Record indices agree with Node', async () => {
  const source = readFileSync(new URL('./corpus/translate/accept/optionalTupleRecordIndex.ts', import.meta.url), 'utf8');
  const calls: Array<{ function: string; args: Array<unknown> }> = [];
  const values = [undefined, 0n, -3n, ...fc.sample(fc.bigInt(), { seed, numRuns: 20 })];
  for (const value of values) {
    calls.push({ function: 'optionalValue', args: [[value, 'text']] });
    for (const key of ['apple', 'pear']) {
      calls.push({ function: 'optionalRecordValue', args: [{ apple: value, pear: 5n }, key] });
    }
  }
  for (const absent of [null, undefined]) {
    for (const name of ['first', 'last', 'literal', 'optionalValue']) {
      calls.push({ function: name, args: [absent] });
    }
    calls.push({ function: 'record', args: [absent, 'apple'] });
    calls.push({ function: 'optionalRecordValue', args: [absent, 'pear'] });
    calls.push({ function: 'shadowed', args: [true, absent] });
  }
  calls.push({ function: 'first', args: [[19n, 'value']] });
  calls.push({ function: 'last', args: [[19n, 'value']] });
  calls.push({ function: 'record', args: [{ apple: 3n, pear: 7n }, 'pear'] });
  calls.push({ function: 'literal', args: [{ apple: 3n, pear: 7n }] });
  const run = spawnSync(tolean, ['interpret'], {
    input: JSON.stringify({ programs: [{ source, calls: calls.map(c => ({
      function: c.function, args: c.args.map(encode),
    })) }] }),
    encoding: 'utf8',
  });
  expect(run.status, run.stderr).toBe(0);
  const result = (JSON.parse(run.stdout) as { programs: Array<Interpreted> }).programs[0];
  expect(result?.parsed).toBe(true);
  if (result === undefined || !result.parsed) return;
  const dir = mkdtempSync(join(tmpdir(), 'tolean-optional-tuple-record-'));
  const path = join(dir, 'index.mjs');
  writeFileSync(path, ts.transpileModule(source, {
    compilerOptions: { target: ts.ScriptTarget.ESNext, module: ts.ModuleKind.ESNext },
  }).outputText);
  const mod = (await import(pathToFileURL(path).href)) as Record<string, (...xs: Array<unknown>) => unknown>;
  for (const [i, call] of calls.entries()) {
    const fn = mod[call.function];
    if (fn === undefined) throw new Error(`missing export ${call.function}`);
    const value = result.results[i]?.value;
    expect(value === undefined ? 'no value' : canonical(value))
      .toBe(canonical(encode(fn(...call.args))));
  }
});

test('nullable conditional Record receivers agree with Node for both keys', async () => {
  const source = readFileSync(new URL('./corpus/translate/accept/nullableConditionalRecordIndex.ts', import.meta.url), 'utf8');
  const record = { a: 3n, b: 5n };
  const calls: Array<{ function: string; args: Array<unknown> }> = [];
  for (const key of ['a', 'b']) {
    calls.push({ function: 'f', args: [true, record, key] });
    calls.push({ function: 'f', args: [false, record, key] });
  }
  const run = spawnSync(tolean, ['interpret'], {
    input: JSON.stringify({ programs: [{ source, calls: calls.map(c => ({
      function: c.function, args: c.args.map(encode),
    })) }] }),
    encoding: 'utf8',
  });
  expect(run.status, run.stderr).toBe(0);
  const result = (JSON.parse(run.stdout) as { programs: Array<Interpreted> }).programs[0];
  expect(result?.parsed).toBe(true);
  if (result === undefined || !result.parsed) return;
  expect(result.accepted).toBe(true);
  const dir = mkdtempSync(join(tmpdir(), 'tolean-nullable-record-index-'));
  const path = join(dir, 'index.mjs');
  writeFileSync(path, ts.transpileModule(source, {
    compilerOptions: { target: ts.ScriptTarget.ESNext, module: ts.ModuleKind.ESNext },
  }).outputText);
  const mod = (await import(pathToFileURL(path).href)) as Record<string, (...xs: Array<unknown>) => unknown>;
  for (const [i, call] of calls.entries()) {
    const fn = mod[call.function];
    if (fn === undefined) throw new Error(`missing export ${call.function}`);
    const value = result.results[i]?.value;
    expect(value === undefined ? 'no value' : canonical(value))
      .toBe(canonical(encode(fn(...call.args))));
  }
});

// A missing key that names a property of Object.prototype, such as
// 'toString', makes an unguarded Record read return the inherited property,
// so `?? 0` does not apply. The interpreter leaves the model there, while a
// read guarded by Object.hasOwn gives the fallback, as Node does.
test('Record reads with an Object.prototype key agree with Node', async () => {
  const source = `type Counts = Record<string, number>;

export function unguarded(r: Counts, key: string): number {
  return r[key] ?? 0;
}

export function guarded(r: Counts, key: string): number {
  if (Object.hasOwn(r, key)) {
    return r[key] ?? 0;
  }
  return 0;
}
`;
  const record = { apple: 3, toLocaleString: 5 };
  const inherited = ['toString', 'constructor', 'valueOf', '__proto__', 'hasOwnProperty'];
  const keys = ['apple', 'toLocaleString', 'missing', ...inherited];
  const calls = keys.flatMap(key => ['unguarded', 'guarded'].map(f => ({ function: f, args: [record, key] })));
  const run = spawnSync(tolean, ['interpret'], {
    input: JSON.stringify({ programs: [{ source, calls: calls.map(c => ({
      function: c.function, args: c.args.map(encode),
    })) }] }),
    encoding: 'utf8',
  });
  expect(run.status, run.stderr).toBe(0);
  const result = (JSON.parse(run.stdout) as { programs: Array<Interpreted> }).programs[0];
  expect(result?.parsed).toBe(true);
  if (result === undefined || !result.parsed) return;
  const dir = mkdtempSync(join(tmpdir(), 'tolean-record-prototype-'));
  const path = join(dir, 'index.mjs');
  writeFileSync(path, ts.transpileModule(source, {
    compilerOptions: { target: ts.ScriptTarget.ESNext, module: ts.ModuleKind.ESNext },
  }).outputText);
  const mod = (await import(pathToFileURL(path).href)) as Record<string, (...xs: Array<unknown>) => unknown>;
  for (const [i, call] of calls.entries()) {
    const fn = mod[call.function];
    if (fn === undefined) throw new Error(`missing export ${call.function}`);
    const node = fn(...call.args);
    const value = result.results[i];
    const label = `${call.function}(${String(call.args[1])})`;
    if (call.function === 'unguarded' && inherited.includes(call.args[1] as string)) {
      // Node returns the inherited property, which is not a number.
      expect(typeof node, label).not.toBe('number');
      expect(value === null || !('value' in value), label).toBe(true);
    } else {
      expect(value !== null && 'value' in value ? canonical(value.value) : 'no value', label)
        .toBe(canonical(encode(node)));
    }
  }
});

// A trusted Record is an object with no prototype in the spec, the value
// that `Object.create(null)` makes. Node reads only its own properties, so an
// unguarded read with the key 'toString' gives the fallback, and the
// interpreter, given the same object as a `dict`, agrees for every key.
test('trusted Record reads agree with Node on an object with no prototype', async () => {
  const source = `/** @tolean trusted */
type Counts = Readonly<Record<string, number>>;

export function count(r: Counts, key: string): number {
  return r[key] ?? 0;
}

export function maybe(key: string, r?: Counts): number {
  return r?.[key] ?? -1;
}

export function present(r: Counts, key: string): boolean {
  return r[key] !== undefined;
}

export function owns(r: Counts, key: string): boolean {
  return Object.hasOwn(r, key);
}

export function names(r: Counts): string[] {
  return Object.keys(r);
}
`;
  const record = Object.assign(Object.create(null) as Record<string, number>, { apple: 3, toLocaleString: 5, 7: 1 });
  const dict = { dict: Object.entries(record).map(([k, v]): [string, Value] => [k, encode(v)]) } as unknown as Value;
  const keys = ['apple', 'toLocaleString', '7', 'missing', 'toString', 'constructor', 'valueOf', '__proto__', 'hasOwnProperty'];
  const calls: Array<{ function: string; args: Array<unknown>; encoded: Array<Value> }> = [
    ...keys.flatMap(key => ['count', 'present', 'owns'].map(f => ({ function: f, args: [record, key], encoded: [dict, encode(key)] }))),
    ...keys.map(key => ({ function: 'maybe', args: [key, record], encoded: [encode(key), dict] })),
    ...keys.map(key => ({ function: 'maybe', args: [key], encoded: [encode(key)] })),
    { function: 'names', args: [record], encoded: [dict] },
  ];
  const run = spawnSync(tolean, ['interpret'], {
    input: JSON.stringify({ programs: [{ source, calls: calls.map(c => ({ function: c.function, args: c.encoded })) }] }),
    encoding: 'utf8',
  });
  expect(run.status, run.stderr).toBe(0);
  const result = (JSON.parse(run.stdout) as { programs: Array<Interpreted> }).programs[0];
  expect(result?.parsed).toBe(true);
  if (result === undefined || !result.parsed) return;
  const dir = mkdtempSync(join(tmpdir(), 'tolean-trusted-record-'));
  const path = join(dir, 'index.mjs');
  writeFileSync(path, ts.transpileModule(source, {
    compilerOptions: { target: ts.ScriptTarget.ESNext, module: ts.ModuleKind.ESNext },
  }).outputText);
  const mod = (await import(pathToFileURL(path).href)) as Record<string, (...xs: Array<unknown>) => unknown>;
  for (const [i, call] of calls.entries()) {
    const fn = mod[call.function];
    if (fn === undefined) throw new Error(`missing export ${call.function}`);
    const value = result.results[i];
    const label = `${call.function}(${call.args.map(a => typeof a === 'string' ? a : 'r').join(', ')})`;
    expect(value !== null && 'value' in value ? canonical(value.value) : 'no value', label)
      .toBe(canonical(encode(fn(...call.args))));
  }
});

// The wider Object.hasOwn guards: an enclosing guard, an early return, a
// local bound to the guard, a reduce callback and a loop that skips with
// `continue`. Each gives the fallback for an inherited key such as
// 'toString', as Node does, so the interpreter agrees for every key.
test('wider Object.hasOwn guards agree with Node on Object.prototype keys', async () => {
  const source = `type Counts = Record<string, number>;

export function enclosing(r: Counts, key: string): number {
  if (Object.hasOwn(r, key)) {
    const base = 2;
    return (r[key] ?? 0) + base;
  }
  return 0;
}

export function early(r: Counts, key: string): number {
  if (!Object.hasOwn(r, key)) {
    return -1;
  }
  return r[key] ?? 0;
}

export function bound(r: Counts, key: string): number {
  const has = Object.hasOwn(r, key);
  if (has) {
    return r[key] ?? 0;
  }
  return -2;
}

export function sum(r: Counts, key: string): number {
  return [key, key].reduce((acc, k) => Object.hasOwn(r, k) ? acc + (r[k] ?? 0) : acc, 0);
}

export function loop(r: Counts, key: string): number {
  let total = 0;
  for (const k of [key, 'apple']) {
    if (!Object.hasOwn(r, k)) {
      continue;
    }
    total += r[k] ?? 0;
  }
  return total;
}
`;
  const record = { apple: 3, toLocaleString: 5 };
  const keys = ['apple', 'toLocaleString', 'missing', 'toString', 'constructor', 'valueOf', '__proto__', 'hasOwnProperty'];
  const functions = ['enclosing', 'early', 'bound', 'sum', 'loop'];
  const calls = keys.flatMap(key => functions.map(f => ({ function: f, args: [record, key] })));
  const run = spawnSync(tolean, ['interpret'], {
    input: JSON.stringify({ programs: [{ source, calls: calls.map(c => ({
      function: c.function, args: c.args.map(encode),
    })) }] }),
    encoding: 'utf8',
  });
  expect(run.status, run.stderr).toBe(0);
  const result = (JSON.parse(run.stdout) as { programs: Array<Interpreted> }).programs[0];
  expect(result?.parsed).toBe(true);
  if (result === undefined || !result.parsed) return;
  const dir = mkdtempSync(join(tmpdir(), 'tolean-record-guards-'));
  const path = join(dir, 'index.mjs');
  writeFileSync(path, ts.transpileModule(source, {
    compilerOptions: { target: ts.ScriptTarget.ESNext, module: ts.ModuleKind.ESNext },
  }).outputText);
  const mod = (await import(pathToFileURL(path).href)) as Record<string, (...xs: Array<unknown>) => unknown>;
  for (const [i, call] of calls.entries()) {
    const fn = mod[call.function];
    if (fn === undefined) throw new Error(`missing export ${call.function}`);
    const node = fn(...call.args);
    expect(typeof node, `${call.function}(${String(call.args[1])})`).toBe('number');
    const value = result.results[i];
    expect(value !== null && 'value' in value ? canonical(value.value) : 'no value', `${call.function}(${String(call.args[1])})`)
      .toBe(canonical(encode(node)));
  }
});

// A key with a literal prefix that starts no name of Object.prototype needs
// no guard. Node reads undefined for 'item:toString', so the interpreter
// agrees with it on every id, including the names of Object.prototype.
test('Record reads of safe-prefix keys agree with Node on Object.prototype names', async () => {
  const source = `type Counts = Record<string, number>;

export function count(r: Counts, id: string): number {
  return r[\`item:\${id}\`] ?? 0;
}

export function plus(r: Counts, id: string): number {
  return r["item:" + id] ?? -1;
}

export function nested(r: Counts, id: string): number {
  return r[\`item:\${id}:\${2}\`] ?? -2;
}

export function each(r: Counts, id: string): number[] {
  return [id, 'apple'].map((k) => r[\`item:\${k}\`] ?? 0);
}
`;
  const record = { 'item:apple': 3, 'item:toString': 5, 'item:apple:2': 7 };
  const ids = ['apple', 'toString', 'missing', 'constructor', 'valueOf', '__proto__', 'hasOwnProperty', ''];
  const functions = ['count', 'plus', 'nested', 'each'];
  const calls = ids.flatMap(id => functions.map(f => ({ function: f, args: [record, id] })));
  const run = spawnSync(tolean, ['interpret'], {
    input: JSON.stringify({ programs: [{ source, calls: calls.map(c => ({
      function: c.function, args: c.args.map(encode),
    })) }] }),
    encoding: 'utf8',
  });
  expect(run.status, run.stderr).toBe(0);
  const result = (JSON.parse(run.stdout) as { programs: Array<Interpreted> }).programs[0];
  expect(result?.parsed).toBe(true);
  if (result === undefined || !result.parsed) return;
  const dir = mkdtempSync(join(tmpdir(), 'tolean-record-safe-keys-'));
  const path = join(dir, 'index.mjs');
  writeFileSync(path, ts.transpileModule(source, {
    compilerOptions: { target: ts.ScriptTarget.ESNext, module: ts.ModuleKind.ESNext },
  }).outputText);
  const mod = (await import(pathToFileURL(path).href)) as Record<string, (...xs: Array<unknown>) => unknown>;
  for (const [i, call] of calls.entries()) {
    const fn = mod[call.function];
    if (fn === undefined) throw new Error(`missing export ${call.function}`);
    const node = fn(...call.args);
    const value = result.results[i];
    expect(value !== null && 'value' in value ? canonical(value.value) : 'no value', `${call.function}(${String(call.args[1])})`)
      .toBe(canonical(encode(node)));
  }
});

// Three more read forms need no guard of their own: a local that a const
// binds to a safe-prefix key, a literal key that names no Object.prototype
// property, and a read in an array callback that an enclosing
// Object.hasOwn guard covers. The interpreter agrees with Node on each, and
// the certificate generator accepts them with no success premise for the
// first two. Rebinding the key, a prototype-name prefix, a safe local read
// in a callback stay refused.
test('Record reads of const keys, literal keys and outer guards agree with Node', async () => {
  const source = `type Counts = Record<string, number>;

export function viaLocal(r: Counts, id: string): number {
  const key = \`item:\${id}\`;
  return r[key] ?? 0;
}

export function literal(r: Counts, id: string): number {
  return (r["apple"] ?? 0) + id.length;
}

export function shift(r: Counts, id: string): number[] {
  if (Object.hasOwn(r, id)) {
    return [1, 2].map((x) => (r[id] ?? 0) + x);
  }
  return [];
}

export function shiftIndexed(r: Counts, id: string): number[] {
  if (Object.hasOwn(r, id)) {
    return [1, 2].map((x, i) => (r[id] ?? 0) + x + i);
  }
  return [];
}

export function shiftPairs(r: Counts, id: string): number[] {
  const pairs: [number, number][] = [[1, 2], [3, 4]];
  if (Object.hasOwn(r, id)) {
    return pairs.map(([x, y]) => (r[id] ?? 0) + x + y);
  }
  return [];
}
`;
  const record = { 'item:apple': 3, 'item:toString': 5, apple: 4, toString: 6 };
  const ids = ['apple', 'toString', 'missing', 'constructor', 'valueOf', '__proto__', 'hasOwnProperty', ''];
  const functions = ['viaLocal', 'literal', 'shift', 'shiftIndexed', 'shiftPairs'];
  const calls = ids.flatMap(id => functions.map(f => ({ function: f, args: [record, id] })));
  const run = spawnSync(tolean, ['interpret'], {
    input: JSON.stringify({ programs: [{ source, calls: calls.map(c => ({
      function: c.function, args: c.args.map(encode),
    })) }] }),
    encoding: 'utf8',
  });
  expect(run.status, run.stderr).toBe(0);
  const result = (JSON.parse(run.stdout) as { programs: Array<Interpreted> }).programs[0];
  expect(result?.parsed).toBe(true);
  if (result === undefined || !result.parsed) return;
  const dir = mkdtempSync(join(tmpdir(), 'tolean-record-key-forms-'));
  const path = join(dir, 'index.mjs');
  writeFileSync(path, ts.transpileModule(source, {
    compilerOptions: { target: ts.ScriptTarget.ESNext, module: ts.ModuleKind.ESNext },
  }).outputText);
  const mod = (await import(pathToFileURL(path).href)) as Record<string, (...xs: Array<unknown>) => unknown>;
  for (const [i, call] of calls.entries()) {
    const fn = mod[call.function];
    if (fn === undefined) throw new Error(`missing export ${call.function}`);
    const node = fn(...call.args);
    const value = result.results[i];
    expect(value !== null && 'value' in value ? canonical(value.value) : 'no value', `${call.function}(${String(call.args[1])})`)
      .toBe(canonical(encode(node)));
  }

  const fixture = join(dir, 'forms.ts');
  writeFileSync(fixture, source);
  const translated = spawnSync(tolean, ['translate', fixture, join(dir, 'Forms.lean'), 'Forms'], { encoding: 'utf8' });
  expect(translated.status, translated.stderr).toBe(0);
  const certificate = join(dir, 'FormsCert.lean');
  const certified = spawnSync(tolean, ['certify', fixture, 'Forms', 'Forms', certificate, 'FormsCert'], { encoding: 'utf8' });
  expect(certified.status, certified.stderr).toBe(0);
  const text = readFileSync(certificate, 'utf8');
  expect(text).not.toMatch(/viaLocal_record_success/);
  expect(text).not.toMatch(/literal_record_success/);
  expect(text).toMatch(/hown0 : tolean\.TypeScript\.JSRecord\.hasOwn/);

  const refused = [
    'export function f(r: Counts, id: string): number {\n  let key = `item:${id}`;\n  key = id;\n  return r[key] ?? 0;\n}',
    'export function f(r: Counts, id: string): number {\n  const key = `to${id}`;\n  return r[key] ?? 0;\n}',
    'export function f(r: Counts, id: string, xs: number[]): number[] {\n  const key = `item:${id}`;\n  return xs.map((x) => (r[key] ?? 0) + x);\n}',
  ];
  for (const [i, body] of refused.entries()) {
    const file = join(dir, `refused${i}.ts`);
    writeFileSync(file, `type Counts = Record<string, number>;\n${body}\n`);
    const t = spawnSync(tolean, ['translate', file, join(dir, `Refused${i}.lean`), `Refused${i}`], { encoding: 'utf8' });
    expect(t.status, t.stderr).toBe(0);
    const c = spawnSync(tolean, ['certify', file, `Refused${i}`, `Refused${i}`, join(dir, `Refused${i}Cert.lean`), `Refused${i}Cert`], { encoding: 'utf8' });
    expect(c.status, body).not.toBe(0);
    expect(c.stderr + c.stdout, body).toMatch(/an unguarded Record<string, V> read can find an inherited Object\.prototype property/);
  }
});

test('outer Record guards survive unchanged loop and callback captures', async () => {
  const fixture = join(root, 'tests/typescript/corpus/certify/accept/recordOuterBodies.ts');
  const narrowing = join(root, 'tests/typescript/corpus/certify/accept/recordOuterNarrowing.ts');
  const source = readFileSync(fixture, 'utf8') + '\n' + readFileSync(narrowing, 'utf8');
  const functions = ['forOf', 'counted', 'block', 'reduce', 'nested', 'loopCallback',
    'nestedCallbacks', 'optional', 'exits', 'reduceExpression', 'narrowed'];
  const keys = ['apple', 'missing', 'toString', 'constructor', '__proto__', 'hasOwnProperty', ''];
  const records = [
    {},
    { apple: 4, toString: 7, constructor: -2, ['__proto__']: 3, '': 1 },
    { apple: undefined, toString: undefined },
  ];
  const arrays = [[], [1, 2], [-1, 0, 4, 11]];
  const calls = records.flatMap(record => keys.flatMap(key => arrays.flatMap(xs =>
    functions.filter(f => f === 'optional' || !Object.values(record).includes(undefined))
      .map(f => ({ function: f, args: [record, key, xs] })))));
  calls.push(...keys.map(key => ({
    function: 'narrowed', args: [records[1], key, [null, 2, null, -1]],
  })));
  calls.push(...keys.map(key => ({
    function: 'tagged', args: [records[1], key,
      [{ kind: 'left', value: 2 }, { kind: 'right', other: -1 }]],
  })));
  const run = spawnSync(tolean, ['interpret'], {
    input: JSON.stringify({ programs: [{ source, calls: calls.map(c => ({
      function: c.function, args: c.args.map(encode),
    })) }] }),
    encoding: 'utf8',
  });
  expect(run.status, run.stderr).toBe(0);
  const result = (JSON.parse(run.stdout) as { programs: Array<Interpreted> }).programs[0];
  expect(result?.parsed).toBe(true);
  if (result === undefined || !result.parsed) throw new Error('Record fixture did not parse');
  const dir = mkdtempSync(join(tmpdir(), 'tolean-record-outer-bodies-'));
  try {
    const path = join(dir, 'index.mjs');
    writeFileSync(path, ts.transpileModule(source, {
      compilerOptions: { target: ts.ScriptTarget.ESNext, module: ts.ModuleKind.ESNext },
    }).outputText);
    const mod = (await import(pathToFileURL(path).href)) as Record<string, (...xs: unknown[]) => unknown>;
    for (const [i, call] of calls.entries()) {
      const node = mod[call.function]!(...call.args);
      const value = result.results[i];
      expect(value !== null && 'value' in value ? canonical(value.value) : 'no value',
        `${call.function}(${String(call.args[1])})`).toBe(canonical(encode(node)));
    }
    const translated = spawnSync(tolean, ['translate', fixture, join(dir, 'Bodies.lean'), 'Bodies'], { encoding: 'utf8' });
    expect(translated.status, translated.stderr).toBe(0);
    const certificate = spawnSync(tolean, ['certify', fixture, 'Bodies', 'Bodies',
      join(dir, 'BodiesCert.lean'), 'BodiesCert'], { encoding: 'utf8' });
    expect(certificate.status, certificate.stderr).toBe(0);
    const narrowedTranslation = spawnSync(tolean, ['translate', narrowing,
      join(dir, 'Narrowed.lean'), 'Narrowed'], { encoding: 'utf8' });
    expect(narrowedTranslation.status, narrowedTranslation.stderr).toBe(0);
    const narrowedCertificate = spawnSync(tolean, ['certify', narrowing, 'Narrowed', 'Narrowed',
      join(dir, 'NarrowedCert.lean'), 'NarrowedCert'], { encoding: 'utf8' });
    expect(narrowedCertificate.status, narrowedCertificate.stderr).toBe(0);
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
});

// JS binds every function declaration of a block when the block starts, so a
// second declaration of `g` replaces the first for both calls, and Node gives
// 20n. The interpreter binds each where it stands, so it must give no value.
test('the interpreter gives no value for a function declared twice in a block', () => {
  const source = [
    'export function f(): bigint {',
    '  let t = 0n;',
    '  function g(): void { t += 1n; }',
    '  g();',
    '  function g(): void { t += 10n; }',
    '  g();',
    '  return t;',
    '}',
  ].join('\n');
  const input = { programs: [{ source, calls: [{ function: 'f', args: [] }] }] };
  const run = spawnSync(tolean, ['interpret'], { input: JSON.stringify(input), encoding: 'utf8' });
  expect(run.status, run.stderr).toBe(0);
  const [lean] = (JSON.parse(run.stdout) as { programs: Array<Interpreted> }).programs;
  expect(lean?.parsed).toBe(true);
  if (lean === undefined || !lean.parsed) return;
  expect(lean.results).toEqual([null]);
});

// An assignment to a `const` throws a `TypeError` in Node, so the interpreter
// must give no value for it, whatever the operator.
// A difference of keys is consistent only when every key is finite. The spec
// compares each element with itself too, and `Infinity - Infinity` is `NaN`,
// so one infinite key is enough to leave the order to the engine.
test('bigint computed-key comparators agree with Node', () => {
  const source = 'export function f(xs: ReadonlyArray<bigint>): bigint[] { return xs.toSorted((a, b) => a * a < b * b ? -1 : a * a > b * b ? 1 : 0); }';
  const arrays = [[], [3n, -1n, 1n, -3n, 0n], [5n, 5n, -5n], [2n ** 100n, -7n, 8n]];
  const input = { programs: [{ source, calls: arrays.map((xs) => ({ function: 'f', args: [xs.map(encode)] })) }] };
  const run = spawnSync(tolean, ['interpret'], { input: JSON.stringify(input), encoding: 'utf8' });
  expect(run.status, run.stderr).toBe(0);
  const [lean] = (JSON.parse(run.stdout) as { programs: Array<Interpreted> }).programs;
  expect(lean?.parsed).toBe(true);
  if (lean === undefined || !lean.parsed) return;
  expect(lean.accepted).toBe(true);
  for (const [i, xs] of arrays.entries()) {
    expect(lean.results[i]).toEqual({ value: xs.toSorted((a, b) => a * a < b * b ? -1 : a * a > b * b ? 1 : 0).map(encode) });
  }
});

test('number comparison sorts agree with Node on non-NaN keys, including infinities and signed zero', () => {
  const source = 'export function f(xs: ReadonlyArray<number>): number[] { return xs.toSorted((a, b) => (a < b) ? -1 : (a > b) ? 1 : 0); }';
  const arrays = [[], [Infinity, -Infinity, 0, -0], [0, -0, 0, -0], [Number.MIN_VALUE, -Number.MIN_VALUE, 1, 1]];
  const input = { programs: [{ source, calls: arrays.map((xs) => ({ function: 'f', args: [xs.map(encode)] })) }] };
  const run = spawnSync(tolean, ['interpret'], { input: JSON.stringify(input), encoding: 'utf8' });
  expect(run.status, run.stderr).toBe(0);
  const [lean] = (JSON.parse(run.stdout) as { programs: Array<Interpreted> }).programs;
  expect(lean?.parsed).toBe(true);
  if (lean === undefined || !lean.parsed) return;
  for (const [i, xs] of arrays.entries()) {
    expect(lean.results[i]).toEqual({ value: xs.toSorted((a, b) => a < b ? -1 : a > b ? 1 : 0).map(encode) });
  }
});

test('the interpreter sorts by a difference only when every key is finite', () => {
  const source = 'export function f(xs: ReadonlyArray<number>): number[] { return xs.toSorted((a, b) => a - b); }';
  const finite = [[2, 1], [], [Number.MAX_VALUE, -Number.MAX_VALUE, 0, -0],
    [Number.MIN_VALUE, -Number.MIN_VALUE, 1, 1], [-0, 0, -0]];
  const arrays = [...finite, [Infinity], [Infinity, 2], [-Infinity, 2], [NaN, 1]];
  const input = { programs: [{ source, calls: arrays.map((xs) => ({ function: 'f', args: [xs.map(encode)] })) }] };
  const run = spawnSync(tolean, ['interpret'], { input: JSON.stringify(input), encoding: 'utf8' });
  expect(run.status, run.stderr).toBe(0);
  const [lean] = (JSON.parse(run.stdout) as { programs: Array<Interpreted> }).programs;
  expect(lean?.parsed).toBe(true);
  if (lean === undefined || !lean.parsed) return;
  for (const [i, xs] of finite.entries()) {
    expect(lean.results[i]).toEqual({ value: xs.toSorted((a, b) => a - b).map(encode) });
  }
  expect(lean.results.slice(finite.length)).toEqual([null, null, null, null]);
});

test('number sorts compare successive keys against Node', () => {
  const source = 'interface Item { readonly rank: number; readonly time: number; }\n' +
    'export function f(xs: ReadonlyArray<Item>): Item[] { return xs.toSorted((a, b) => (a.rank < b.rank) ? -1 : (a.rank > b.rank) ? 1 : b.time - a.time); }';
  const arrays = [[], [{ rank: Infinity, time: 0 }, { rank: -Infinity, time: -0 }],
    [{ rank: 1, time: Number.MAX_VALUE }, { rank: 1, time: -Number.MAX_VALUE },
      { rank: 0, time: 3 }, { rank: 1, time: Number.MAX_VALUE }]];
  const input = { programs: [{ source, calls: arrays.map((xs) => ({ function: 'f', args: [xs.map(encode)] })) }] };
  const run = spawnSync(tolean, ['interpret'], { input: JSON.stringify(input), encoding: 'utf8' });
  expect(run.status, run.stderr).toBe(0);
  const [lean] = (JSON.parse(run.stdout) as { programs: Array<Interpreted> }).programs;
  expect(lean?.parsed).toBe(true);
  if (lean === undefined || !lean.parsed) return;
  for (const [i, xs] of arrays.entries()) {
    expect(lean.results[i]).toEqual({ value: xs.toSorted((a, b) =>
      a.rank < b.rank ? -1 : a.rank > b.rank ? 1 : b.time - a.time).map(encode) });
  }
});

test('number-sort preconditions pass through forwarding calls', () => {
  const source = 'function sorted(xs: ReadonlyArray<number>): number[] { return xs.toSorted((a, b) => b - a); }\n' +
    'function middle(_unused: boolean, ys: ReadonlyArray<number>): number[] { return sorted(ys); }\n' +
    'export function f(xs: ReadonlyArray<number>): number[] { return middle(true, xs); }';
  const arrays = [[], [2, 1, 2], [Number.MAX_VALUE, -Number.MAX_VALUE, -0, 0]];
  const input = { programs: [{ source, calls: arrays.map((xs) => ({ function: 'f', args: [xs.map(encode)] })) }] };
  const run = spawnSync(tolean, ['interpret'], { input: JSON.stringify(input), encoding: 'utf8' });
  expect(run.status, run.stderr).toBe(0);
  const [lean] = (JSON.parse(run.stdout) as { programs: Array<Interpreted> }).programs;
  expect(lean?.parsed).toBe(true);
  if (lean === undefined || !lean.parsed) return;
  for (const [i, xs] of arrays.entries()) {
    expect(lean.results[i]).toEqual({ value: xs.toSorted((a, b) => b - a).map(encode) });
  }
});

test('number-sort calls compose with a conditional and a map', () => {
  const source = 'function sorted(xs: ReadonlyArray<number>): number[] { return xs.toSorted((a, b) => a - b); }\n' +
    'export function f(xs: ReadonlyArray<number>, flag: boolean): number[] { const ys = flag ? sorted(xs) : xs; return ys.map(x => x + 1); }';
  const xs = [3, -0, 1, 1];
  const input = { programs: [{ source, calls: [false, true].map(flag =>
    ({ function: 'f', args: [xs.map(encode), encode(flag)] })) }] };
  const run = spawnSync(tolean, ['interpret'], { input: JSON.stringify(input), encoding: 'utf8' });
  expect(run.status, run.stderr).toBe(0);
  const [lean] = (JSON.parse(run.stdout) as { programs: Array<Interpreted> }).programs;
  expect(lean?.parsed).toBe(true);
  if (lean === undefined || !lean.parsed) return;
  expect(lean.results).toEqual([false, true].map(flag =>
    ({ value: (flag ? xs.toSorted((a, b) => a - b) : xs).map(x => encode(x + 1)) })));
});

test('number sorts compose with mapped, filtered and sliced inputs', () => {
  const source = 'export function f(xs: ReadonlyArray<number>): number[] { const ys = xs.map(x => x + 1).filter(x => x > 0).slice(1); return ys.toSorted((a, b) => b - a).map(x => x + 1); }';
  const arrays = fc.sample(fc.array(fc.integer({ min: -100, max: 100 }), { maxLength: 12 }), 40);
  const input = { programs: [{ source, calls: arrays.map(xs =>
    ({ function: 'f', args: [xs.map(encode)] })) }] };
  const run = spawnSync(tolean, ['interpret'], { input: JSON.stringify(input), encoding: 'utf8' });
  expect(run.status, run.stderr).toBe(0);
  const [lean] = (JSON.parse(run.stdout) as { programs: Array<Interpreted> }).programs;
  expect(lean?.parsed).toBe(true);
  if (lean === undefined || !lean.parsed) return;
  expect(lean.results).toEqual(arrays.map(xs =>
    ({ value: xs.map(x => x + 1).filter(x => x > 0).slice(1)
      .toSorted((a, b) => b - a).map(x => encode(x + 1)) })));
});

test('number-sort input filters may bind nested some callback elements', () => {
  const source = 'interface Row { readonly key: number; readonly values: ReadonlyArray<number>; }\n' +
    'export function f(xs: ReadonlyArray<Row>): Row[] { return xs.filter(x => x.values.some(y => y > 0)).toSorted((a, b) => a.key - b.key); }';
  const arrays = fc.sample(fc.array(fc.record({
    key: fc.integer({ min: -10, max: 10 }),
    values: fc.array(fc.integer({ min: -5, max: 5 }), { maxLength: 5 }),
  }), { maxLength: 6 }), 30);
  const input = { programs: [{ source, calls: arrays.map(xs =>
    ({ function: 'f', args: [xs.map(encode)] })) }] };
  const run = spawnSync(tolean, ['interpret'], { input: JSON.stringify(input), encoding: 'utf8' });
  expect(run.status, run.stderr).toBe(0);
  const [lean] = (JSON.parse(run.stdout) as { programs: Array<Interpreted> }).programs;
  expect(lean?.parsed).toBe(true);
  if (lean === undefined || !lean.parsed) return;
  expect(lean.results).toEqual(arrays.map(xs => ({ value: xs
    .filter(x => x.values.some(y => y > 0)).toSorted((a, b) => a.key - b.key).map(encode) })));
});

test('nested map and filter callbacks sort only finite input rows', () => {
  const source = 'function sorted(xs: ReadonlyArray<number>): number[] { return xs.toSorted((a, b) => a - b); }\n' +
    'export function f(xs: ReadonlyArray<ReadonlyArray<number>>): number[][] { return xs.filter(row => sorted(row).length > 0).map(row => row.toSorted((a, b) => b - a)); }';
  const arrays = fc.sample(fc.array(fc.array(fc.integer({ min: -100, max: 100 }), { maxLength: 8 }), { maxLength: 5 }), 30);
  arrays.push([[Number.MAX_VALUE, -Number.MAX_VALUE, -0, 0], []]);
  const input = { programs: [{ source, calls: arrays.map(xs =>
    ({ function: 'f', args: [xs.map(encode)] })) }] };
  const run = spawnSync(tolean, ['interpret'], { input: JSON.stringify(input), encoding: 'utf8' });
  expect(run.status, run.stderr).toBe(0);
  const [lean] = (JSON.parse(run.stdout) as { programs: Array<Interpreted> }).programs;
  expect(lean?.parsed).toBe(true);
  if (lean === undefined || !lean.parsed) return;
  expect(lean.results).toEqual(arrays.map(xs => ({ value: xs
    .filter(row => row.toSorted((a, b) => a - b).length > 0)
    .map(row => encode(row.toSorted((a, b) => b - a))) })));
});

test('number sorts in loops agree with Node through break and return', () => {
  const prefix = 'export function f(rows: ReadonlyArray<ReadonlyArray<number>>): ReadonlyArray<number> { ';
  const sources = [
    prefix + 'let result: ReadonlyArray<number> = []; for (const row of rows) { result = [...result, ...row.toSorted((a, b) => a - b)]; if (row.length > 2) { break; } } return result; }',
    prefix + 'for (const row of rows) { if (row.length > 0) { return row.toSorted((a, b) => a - b); } } return []; }',
  ];
  const arrays = fc.sample(fc.array(fc.array(fc.integer({ min: -100, max: 100 }), { maxLength: 5 }), { maxLength: 5 }), 25);
  arrays.push([[], [Number.MAX_VALUE, -Number.MAX_VALUE, -0, 0]]);
  const input = { programs: sources.map(source => ({ source, calls: arrays.map(xs =>
    ({ function: 'f', args: [xs.map(encode)] })) })) };
  const run = spawnSync(tolean, ['interpret'], { input: JSON.stringify(input), encoding: 'utf8' });
  expect(run.status, run.stderr).toBe(0);
  const programs = (JSON.parse(run.stdout) as { programs: Array<Interpreted> }).programs;
  for (const [i, lean] of programs.entries()) {
    expect(lean.parsed).toBe(true);
    if (!lean.parsed) continue;
    expect(lean.results).toEqual(arrays.map(rows => {
      let result: number[] = [];
      for (const row of rows) {
        if (i === 1) {
          if (row.length > 0) { result = row.toSorted((a, b) => a - b); break; }
        } else {
          result = [...result, ...row.toSorted((a, b) => a - b)];
          if (row.length > 2) break;
        }
      }
      return { value: result.map(encode) };
    }));
  }
});

test('records carry calls to number sorts inside map callbacks', () => {
  const source = 'interface Box { readonly values: ReadonlyArray<number>; }\n' +
    'function sorted(xs: ReadonlyArray<number>): number[] { return xs.toSorted((a, b) => a - b); }\n' +
    'export function f(boxes: ReadonlyArray<Box>): Box[] { return boxes.map(box => ({ ...box, values: sorted([...box.values, 0]) })); }';
  const arrays = fc.sample(fc.array(fc.record({
    values: fc.array(fc.integer({ min: -10, max: 10 }), { maxLength: 5 }),
  }), { maxLength: 5 }), 25);
  const input = { programs: [{ source, calls: arrays.map(xs =>
    ({ function: 'f', args: [xs.map(encode)] })) }] };
  const run = spawnSync(tolean, ['interpret'], { input: JSON.stringify(input), encoding: 'utf8' });
  expect(run.status, run.stderr).toBe(0);
  const [lean] = (JSON.parse(run.stdout) as { programs: Array<Interpreted> }).programs;
  expect(lean?.parsed).toBe(true);
  if (lean === undefined || !lean.parsed) return;
  expect(lean.results).toEqual(arrays.map(xs => ({ value: xs.map(box => encode({
    ...box, values: [...box.values, 0].toSorted((a, b) => a - b),
  })) })));
});

test('nullable loop elements guard calls to number sorts', () => {
  const source = 'interface Box { readonly values: ReadonlyArray<number>; }\n' +
    'function sorted(xs: ReadonlyArray<number>): number[] { return xs.toSorted((a, b) => a - b); }\n' +
    'export function f(boxes: ReadonlyArray<Box | null>): ReadonlyArray<number> { let result: ReadonlyArray<number> = []; for (const box of boxes) { if (box !== null) { result = [...result, ...sorted(box.values)]; } } return result; }';
  const arrays = fc.sample(fc.array(fc.option(fc.record({
    values: fc.array(fc.integer({ min: -10, max: 10 }), { maxLength: 5 }),
  }), { nil: null }), { maxLength: 5 }), 25);
  arrays.push([null, { values: [Number.MAX_VALUE, -Number.MAX_VALUE, -0, 0] }]);
  const input = { programs: [{ source, calls: arrays.map(xs =>
    ({ function: 'f', args: [xs.map(encode)] })) }] };
  const run = spawnSync(tolean, ['interpret'], { input: JSON.stringify(input), encoding: 'utf8' });
  expect(run.status, run.stderr).toBe(0);
  const [lean] = (JSON.parse(run.stdout) as { programs: Array<Interpreted> }).programs;
  expect(lean?.parsed).toBe(true);
  if (lean === undefined || !lean.parsed) return;
  expect(lean.results).toEqual(arrays.map(xs => ({ value: xs.flatMap(box =>
    box === null ? [] : box.values.toSorted((a, b) => a - b)).map(encode) })));
});

test('number sorts read local concatenations with literal elements', () => {
  const source = 'export function f(xs: ReadonlyArray<number>, ys: ReadonlyArray<number>): number[] { const first = xs; const both = [...first, ...ys, 0, 1]; return both.toSorted((a, b) => a - b); }';
  const pairs = [[[], []], [[2, -0], [0, 1]],
    [[Number.MAX_VALUE], [-Number.MAX_VALUE, Number.MIN_VALUE]]];
  const input = { programs: [{ source, calls: pairs.map(([xs, ys]) =>
    ({ function: 'f', args: [xs!.map(encode), ys!.map(encode)] })) }] };
  const run = spawnSync(tolean, ['interpret'], { input: JSON.stringify(input), encoding: 'utf8' });
  expect(run.status, run.stderr).toBe(0);
  const [lean] = (JSON.parse(run.stdout) as { programs: Array<Interpreted> }).programs;
  expect(lean?.parsed).toBe(true);
  if (lean === undefined || !lean.parsed) return;
  for (const [i, [xs, ys]] of pairs.entries()) {
    expect(lean.results[i]).toEqual({ value: [...xs!, ...ys!, 0, 1].sort((a, b) => a - b).map(encode) });
  }
});

test('the interpreter gives no value where an assignment to a const throws', async () => {
  const sources = [
    'export function f(): bigint | null { const x: bigint | null = null; x ??= 1n; return x; }',
    'export function f(): bigint { const x = 1n; x = 2n; return x; }',
    'export function f(): bigint { const x = 1n; x += 2n; return x; }',
    'export function f(): bigint { const x = 1n; x++; return x; }',
    'export function f(b: boolean): bigint { const x = 1n; if (b) { x = 2n; } return x; }',
  ];
  const input = { programs: sources.map((source) => ({ source, calls: [{ function: 'f', args: [true] }] })) };
  const run = spawnSync(tolean, ['interpret'], { input: JSON.stringify(input), encoding: 'utf8' });
  expect(run.status, run.stderr).toBe(0);
  const results = (JSON.parse(run.stdout) as { programs: Array<Interpreted> }).programs;
  const dir = mkdtempSync(join(tmpdir(), 'tolean-const-'));
  for (const [i, source] of sources.entries()) {
    const lean = results[i];
    expect(lean?.parsed, source).toBe(true);
    if (lean === undefined || !lean.parsed) continue;
    expect(lean.results[0] ?? null, source).toBeNull();
    const path = join(dir, `case${i}.mjs`);
    writeFileSync(path, ts.transpileModule(source, { compilerOptions: { target: ts.ScriptTarget.ESNext, module: ts.ModuleKind.ESNext } }).outputText);
    const mod = (await import(pathToFileURL(path).href)) as { f: (b: boolean) => unknown };
    expect(() => mod.f(true), source).toThrow(TypeError);
  }
});

test('padding does not allocate an infinity index sentinel', () => {
  for (const method of ['padStart', 'padEnd'] as const) {
    expect(() => 'a'[method](Infinity, 'x')).toThrow(RangeError);
    const source = `export function f(n: number): string { return "a".${method}(n, "x"); }`;
    const input = { programs: [{ source, calls: [{ function: 'f', args: [encode(Infinity)] }] }] };
    const run = spawnSync(tolean, ['interpret'], { input: JSON.stringify(input), encoding: 'utf8' });
    expect(run.status, run.stderr).toBe(0);
    const [lean] = (JSON.parse(run.stdout) as { programs: Array<Interpreted> }).programs;
    expect(lean?.parsed).toBe(true);
    if (lean === undefined || !lean.parsed) continue;
    expect(lean.results).toEqual([null]);
  }
});

test('string number arguments agree with Node, including fractions and infinities', async () => {
  const bodies = [
    's.at(i) ?? null', 's.slice(i)', 's.slice(i, -1)', 's.slice(1, i)',
    's.slice(i, i + 2)', 's.startsWith("a", i)', 's.endsWith("a", i)',
    's.includes("a", i)', 's.indexOf("a", i)', 's.split("a", i)', 's.split("", i)',
  ];
  const indexes = [
    0, -0, 1, -1, 0.5, -0.5, 2.7, -2.7, NaN, Infinity, -Infinity,
    2 ** 32 - 1, 2 ** 32, 2 ** 32 + 1, -(2 ** 32) - 1,
    2 ** 53, -(2 ** 53), 1e308, -1e308,
    ...fc.sample(fc.double({ noNaN: false }), { seed, numRuns: 100 }),
  ];
  const strings = ['', 'ababa', '😀a😀', '\uD800a\uDC00'];
  const inputs = strings.flatMap((s) => indexes.map((i) => [s, i]));
  const sources = bodies.map((body) => `export function f(s: string, i: number) { return ${body}; }`);
  const run = spawnSync(tolean, ['interpret'], {
    input: JSON.stringify({ programs: sources.map((source) => ({
      source, calls: inputs.map((args) => ({ function: 'f', args: args.map(encode) })),
    })) }),
    encoding: 'utf8', maxBuffer: 16 * 1024 * 1024,
  });
  expect(run.status, run.stderr).toBe(0);
  const results = (JSON.parse(run.stdout) as { programs: Array<Interpreted> }).programs;
  for (const [k, body] of bodies.entries()) {
    const node = new Function('s', 'i', `return ${body};`) as (s: unknown, i: unknown) => unknown;
    const lean = results[k];
    expect(lean?.parsed, body).toBe(true);
    if (lean === undefined || !lean.parsed) continue;
    for (const [j, [s, i]] of inputs.entries()) {
      const value = lean.results[j]?.value;
      expect(value === undefined ? 'no value' : canonical(value), `${body} with ${String(i)}`)
        .toBe(canonical(encode(node(s, i))));
    }
  }
});

test('Date.parse accepts only deterministic format literals and agrees with Node', () => {
  const input = { programs: dateParseCases.map((s) => ({
    source: `export function f(): number { return Date.parse(${JSON.stringify(s)}); }`,
    calls: [{ function: 'f', args: [] }],
  })) };
  const run = spawnSync(tolean, ['interpret'], { input: JSON.stringify(input), encoding: 'utf8' });
  expect(run.status, run.stderr).toBe(0);
  const results = (JSON.parse(run.stdout) as { programs: Array<Interpreted> }).programs;
  for (const [i, s] of dateParseCases.entries()) {
    expect(results[i]?.accepted, s).toBe(true);
    expect(results[i]?.results[0]?.value, s).toEqual(encode(Date.parse(s)));
  }
});

test('flagless RegExp.test agrees with Node on UTF-16 strings', () => {
  const patterns = ['^(a|ab)+c$', '(?:){3,}', '^.$', 'a$', '^\\s+$', '[^a-c]*$', '(a?)*b'];
  const inputs = ['', 'a', 'abc', 'ababc', 'b', '\n', '\u2028', '😀', '\uD800', ' \t'];
  const programs = patterns.map((pattern) => ({
    source: `export function f(s: string): boolean {
      const r = /(?:${pattern})/;
      const alias = r;
      return r.test(s) && alias.test(s);
    }`,
    calls: inputs.map((s) => ({ function: 'f', args: [encode(s)] })),
  }));
  const run = spawnSync(tolean, ['interpret'], {
    input: JSON.stringify({ programs }), encoding: 'utf8',
  });
  expect(run.status, run.stderr).toBe(0);
  const results = (JSON.parse(run.stdout) as { programs: Array<Interpreted> }).programs;
  for (const [i, pattern] of patterns.entries()) {
    expect(results[i]?.accepted, pattern).toBe(true);
    for (const [j, s] of inputs.entries()) {
      expect(results[i]?.results[j]?.value, `${pattern}: ${JSON.stringify(s)}`)
        .toEqual(new RegExp(pattern).test(s));
    }
  }
});

test('flagless RegExp replacement agrees with Node on UTF-16 strings', () => {
  const atom = fc.constantFrom('a', 'b', '.', '[a-c]', '[^b]', '(a|ab)', '(a?)', '\\s');
  const generated = fc.sample(fc.tuple(atom, fc.constantFrom('', '*', '+', '?', '{1,3}'), atom), {
    seed, numRuns: 40,
  }).map(([a, quantifier, b]) => `${a}${quantifier}${b}`);
  const patterns = ['^(a|ab)+c$', '(?:){3,}', '^.$', 'a$', '^\\s+$', '[^a-c]*$', '(a?)*b', ...generated];
  const randomInputs = fc.sample(fc.array(fc.constantFrom('a', 'b', 'c', '\n', '\uD800', '\uDC00'), {
    maxLength: 12,
  }), { seed, numRuns: 20 }).map(units => units.join(''));
  const inputs = ['', 'a', 'abc', 'ababc', 'b', '\n', '\u2028', '😀', '\uD800', ' \t', ...randomInputs];
  const replacements = ['', 'x', '😀'];
  const cases = patterns.flatMap(pattern => replacements.map(replacement => ({ pattern, replacement })));
  const programs = cases.map(({ pattern, replacement }) => ({
    source: `export function f(s: string): string {
      return s.replace(/(?:${pattern})/, ${JSON.stringify(replacement)});
    }`,
    calls: inputs.map(s => ({ function: 'f', args: [encode(s)] })),
  }));
  const run = spawnSync(tolean, ['interpret'], { input: JSON.stringify({ programs }), encoding: 'utf8' });
  expect(run.status, run.stderr).toBe(0);
  const results = (JSON.parse(run.stdout) as { programs: Array<Interpreted> }).programs;
  for (const [i, { pattern, replacement }] of cases.entries()) {
    expect(results[i]?.accepted, pattern).toBe(true);
    for (const [j, s] of inputs.entries()) {
      expect(results[i]?.results[j]?.value, `${pattern}: ${JSON.stringify(s)}`)
        .toEqual(encode(s.replace(new RegExp(pattern), replacement)));
    }
  }
});

test('RegExp replacement substitutions agree with Node', () => {
  // Pattern sources with their capture counts.
  const patterns: Array<[string, number]> = [
    ['a', 0], ['(a)(b)?', 2], ['(a|ab)(c?)', 2], ['([a-c])+', 1], ['(a?)*b', 1], ['(?:)', 0],
    ['(a)(b)(c)(a)(b)(c)(a)(b)(c)(a)(b)?', 11],
  ];
  const templates = ['$$', '$&', '$`', "$'", '<$&|$`|$\'>', '$1', '$2', '$01', '$1$1', '[$<x>]', '$',
    'x$', '$a', '$$1', '$10', '$11', '$1x', '$0', '$00', '$3', '$12', '😀$&'];
  // ES2015 to ES2022 leave `$0` and references past the last capture to the engine.
  const stable = (t: string, count: number): boolean => {
    for (let i = 0; i < t.length; i++) {
      if (t[i] !== '$') continue;
      if (t[i + 1] === '$') { i++; continue; }
      const d = t[i + 1] ?? '';
      if (!/[0-9]/.test(d)) continue;
      const e = t[i + 2] ?? '';
      const index = /[0-9]/.test(e) ? Number(d + e) : Number(d);
      if (index < 1 || index > count) return false;
      i += /[0-9]/.test(e) ? 2 : 1;
    }
    return true;
  };
  const inputs = ['', 'a', 'ab', 'abc', 'xabcab', 'bbb', 'abcabcabcab', '\uD800a\uDC00'];
  const cases = patterns.flatMap(([pattern, count]) =>
    templates.map(template => ({ pattern, template, ok: stable(template, count) })));
  const programs = cases.map(({ pattern, template }) => ({
    source: `export function f(s: string): string {
      return s.replace(/(?:${pattern})/, ${JSON.stringify(template)});
    }`,
    calls: inputs.map(s => ({ function: 'f', args: [encode(s)] })),
  }));
  const run = spawnSync(tolean, ['interpret'], { input: JSON.stringify({ programs }), encoding: 'utf8' });
  expect(run.status, run.stderr).toBe(0);
  const results = (JSON.parse(run.stdout) as { programs: Array<Interpreted> }).programs;
  expect(cases.filter(c => !c.ok).length).toBeGreaterThan(10);
  for (const [i, { pattern, template, ok }] of cases.entries()) {
    expect(results[i]?.accepted, `${pattern} ${template}`).toBe(ok);
    if (!ok) continue;
    for (const [j, s] of inputs.entries()) {
      expect(results[i]?.results[j]?.value, `${pattern} ${template}: ${JSON.stringify(s)}`)
        .toEqual(encode(s.replace(new RegExp(pattern), template)));
    }
  }
});

test('RegExp replacement refuses unstable substitutions and dynamic replacements', () => {
  const bodies = [
    's.replace(/(?:a)/, "$0")',
    's.replace(/(?:a)/, "$1")',
    's.replace(/(?:(a))/, "$12")',
    's.replace(/(?:a)/, s)',
    's.replaceAll(/(?:a)/, "x")',
    'const r = /(?:a)/g; return s.replace(r, "x");',
    's.replace(/(?:a)/, () => "x")',
  ];
  const programs = bodies.map(body => ({
    source: `export function f(s: string): string { ${body.startsWith('const') ? body : `return ${body};`} }`,
    calls: [],
  }));
  const run = spawnSync(tolean, ['interpret'], { input: JSON.stringify({ programs }), encoding: 'utf8' });
  expect(run.status, run.stderr).toBe(0);
  const results = (JSON.parse(run.stdout) as { programs: Array<Interpreted> }).programs;
  for (const result of results) expect(result.accepted).not.toBe(true);
});

test('RegExp flags that the model leaves out are refused', () => {
  // The parser reads g, i, m, s, u and y. The translator refuses `u`
  // together with `i`, `g` and `y` on a literal that is not a fresh object
  // (the direct receiver of `test` or the direct pattern of `replace` or
  // `replaceAll`), and `i` on a pattern that is not ASCII.
  const flags = ['gg', 'd', 'v', 'x', '$', 'iu', 'ui', 'giuy'];
  const parsedFlags = ['iu', 'ui', 'giuy'];
  const bodies = flags.map(flags => `return /(?:a)/${flags}.test(s);`)
    .concat(['return /(?:é)/i.test(s);', 'return /(?:\\s)/i.test(s);', 'return /(?:[a-é])/i.test(s);',
      'return s.replaceAll(/(?:a)/u, "x") === s;', 'return s.replaceAll(/(?:a)/y, "x") === s;',
      'const r = /(?:a)/g; return r.test(s);', 'const r = /(?:a)/y; return r.test(s);',
      'const r = /(?:a)/gy; return s.replace(r, "x") === s;', 'return (/(?:a)/g).test(s);',
      'return (/(?:a)/y).test(s);', 'return [/(?:a)/y][0].test(s);']);
  const programs = bodies.map(body => ({
    source: `export function f(s: string): boolean { ${body} }`,
    calls: [],
  }));
  const run = spawnSync(tolean, ['interpret'], { input: JSON.stringify({ programs }), encoding: 'utf8' });
  expect(run.status, run.stderr).toBe(0);
  const results = (JSON.parse(run.stdout) as { programs: Array<Interpreted> }).programs;
  expect(results).toHaveLength(bodies.length);
  for (const [i, body] of bodies.entries()) {
    const parsed = i >= flags.length || parsedFlags.includes(flags[i]);
    expect(results[i]?.parsed, body).toBe(parsed);
    expect(results[i]?.accepted, body).not.toBe(true);
  }
  // The exact diagnostic, with its position, for one case of each refusal.
  const fresh = "the regular expression flags 'g' and 'y' are supported only on a literal that is the direct argument of 'replace', 'replaceAll' or 'match' or the direct receiver of 'test'";
  const diagnostics: Array<[string, string, string]> = [
    ['/(?:a)/iu', 'return /(?:a)/iu.test(s);', "the regular expression flags 'u' and 'i' together are not supported, because case folding with 'u' follows the Unicode version of the engine"],
    ['/(?:a)/g', 'const r = /(?:a)/g; return r.test(s);', fresh],
    ['/(?:a)/y', 'const r = /(?:a)/y; return r.test(s);', fresh],
    ['/(?:a)/gy', 'return (/(?:a)/gy).test(s);', fresh],
    ['/(?:é)/i', 'return /(?:é)/i.test(s);', "the regular expression flag 'i' needs a pattern of ASCII characters and classes; on other characters, case-insensitive matching follows the Unicode version of the engine"],
  ];
  const parseErrors = ['gg', 'd', 'v', 'x', '$'].map(flag =>
    [`/(?:a)/${flag}`, `return /(?:a)/${flag}.test(s);`, `unsupported regular expression flags '${flag}'`] as [string, string, string]);
  const dir = mkdtempSync(join(tmpdir(), 'tolean-regexp-flags-'));
  for (const [i, [literal, body, message]] of [...diagnostics, ...parseErrors].entries()) {
    const path = join(dir, `${i}.ts`);
    const source = `export function f(s: string): boolean { ${body} }`;
    writeFileSync(path, source);
    const translated = spawnSync(tolean, ['translate', path, join(dir, `${i}.lean`), 'Test'],
      { encoding: 'utf8' });
    expect(translated.status, body).toBe(1);
    const diagnostic = i < diagnostics.length ? `${message}: ${literal}` : message;
    const column = source.indexOf(literal) + 1;
    expect(translated.stderr.trim(), body).toBe(`${path}:1:${column}: ${diagnostic}`);
  }
});

test('RegExp u matches code points and agrees with Node, also with g and y', () => {
  // With `u`, a surrogate pair is one character for `.`, classes and
  // quantifiers, a lone surrogate is a character of its own, and an empty
  // match advances by a whole code point.
  const patterns = ['.', '^.$', '^..$', '.+', '[^a]', '^[^a]$', '😀', '😀+', '^😀{2}$', '[😀-😎]', '[\\u{1F600}-\\u{1F64F}]+',
    '\\u{1F600}', '\\uD83D\\uDE00', '\\uD83D', '\\uDE00', '[\\uD83D]', '[\\uDE00]', '^\\uD83D', '\\D', '^\\D$', '\\W', '\\S+',
    '', 'a*', 'x*', '$', '^', '[\\uD800-\\uDFFF]', '[^\\uD800-\\uDFFF]', '\\u{0000000041}', '[\\-]', 'a|😀', '(.)(.)',
    '(😀)?b', '.?', '[\\s\\S]', '\\w+', '[\\u{10000}-\\u{10FFFF}]', '^.{3}$', '\\u{FFFF}', '\\uDBFF\\uDFFF', '\\uDE00\\uD83D'];
  const flagSets = ['u', 'gu', 'uy', 'guy', 'mu', 'su', 'gmsu'];
  const inputs = ['', 'a', '😀', '😀😀', 'a😀b', '\uD83D', '\uDE00', '\uDE00\uD83D', '\uD83Da', 'a\uDE00', '😎x', '\n😀', 'AAA',
    '\uDBFF\uDFFF', '\uD83D\uD83D\uDE00', '😀b', '𐀀', 'ab😀'];
  const cases = patterns.flatMap(pattern => flagSets.flatMap(flags => [
    { pattern, flags, method: 'test', template: '' },
    ...['[$&]', '<$`|$\'>'].flatMap(template => (flags.includes('g') ? ['replace', 'replaceAll'] : ['replace'])
      .map(method => ({ pattern, flags, method, template }))),
  ]));
  const programs = cases.map(({ pattern, flags, method, template }) => ({
    source: method === 'test'
      ? `export function f(s: string): boolean { return /(?:${pattern})/${flags}.test(s); }`
      : `export function f(s: string): string { return s.${method}(/(?:${pattern})/${flags}, ${JSON.stringify(template)}); }`,
    calls: inputs.map(s => ({ function: 'f', args: [encode(s)] })),
  }));
  const run = spawnSync(tolean, ['interpret'], { input: JSON.stringify({ programs }), encoding: 'utf8', maxBuffer: 1 << 28 });
  expect(run.status, run.stderr).toBe(0);
  const results = (JSON.parse(run.stdout) as { programs: Array<Interpreted> }).programs;
  for (const [i, { pattern, flags, method, template }] of cases.entries()) {
    const label = `${method} /${pattern}/${flags} ${template}`;
    expect(results[i]?.accepted, label).toBe(true);
    for (const [j, s] of inputs.entries()) {
      const regex = new RegExp(`(?:${pattern})`, flags);
      const expected = method === 'test' ? regex.test(s)
        : encode(method === 'replace' ? s.replace(regex, template) : s.replaceAll(regex, template));
      expect(results[i]?.results[j]?.value, `${label}: ${JSON.stringify(s)}`).toEqual(expected);
    }
  }
});

test('RegExp u on random patterns and inputs agrees with Node', () => {
  // Random u-mode patterns over astral characters and lone surrogates, on
  // random inputs, with `test`, `replace` and `replaceAll`.
  const atoms = ['a', 'b', '😀', '😎', '.', '\\uD83D', '\\uDE00', '\\u{1F600}', '\\uD83D\\uDE0E', '[^a]', '[a😀]', '[😀-😎]',
    '[\\uD800-\\uDBFF]', '[\\uDC00-\\uDFFF]', '\\D', '\\W', '\\S', '\\w', '[^\\uD83D]', '𐀀', '[\\u{10000}-\\u{1FFFF}]', '^', '$',
    '(?:)', '\\n'];
  const pattern = fc.letrec<{ p: fc.Arbitrary<string> }>(tie => ({
    p: fc.oneof({ depthSize: 'small', withCrossShrink: true },
      fc.constantFrom(...atoms),
      fc.tuple(tie('p'), tie('p')).map(([a, b]) => a + b),
      fc.tuple(tie('p'), tie('p')).map(([a, b]) => `${a}|${b}`),
      tie('p').map(a => `(${a})`),
      fc.tuple(tie('p'), fc.constantFrom('*', '+', '?', '{2}', '{0,2}', '{1,}')).map(([a, q]) => `(?:${a})${q}`)),
  })).p;
  const alphabet = ['a', 'b', '😀', '😎', '\uD83D', '\uDE00', '\n', '𐀀', '\uDBFF', '\uDFFF'];
  const input = fc.array(fc.constantFrom(...alphabet), { maxLength: 6 }).map(xs => xs.join(''));
  const inputs = [...fc.sample(input, { seed, numRuns: 14 }), '', '\uD83D\uD83D\uDE00', '\uDE00\uDE00'];
  const cases = fc.sample(fc.record({
    pattern,
    flags: fc.constantFrom('u', 'gu', 'uy', 'guy', 'mu', 'su', 'gmu'),
    method: fc.constantFrom('test', 'replace', 'replaceAll'),
    template: fc.constantFrom('[$&]', '<$`|$\'>', '-'),
  }), { seed, numRuns: 600 }).filter(c => {
    if (c.method === 'replaceAll' && !c.flags.includes('g')) return false;
    try { new RegExp(c.pattern, c.flags); return true; } catch { return false; }
  });
  const programs = cases.map(({ pattern, flags, method, template }) => ({
    source: method === 'test'
      ? `export function f(s: string): boolean { return /(?:${pattern})/${flags}.test(s); }`
      : `export function f(s: string): string { return s.${method}(/(?:${pattern})/${flags}, ${JSON.stringify(template)}); }`,
    calls: inputs.map(s => ({ function: 'f', args: [encode(s)] })),
  }));
  const run = spawnSync(tolean, ['interpret'], { input: JSON.stringify({ programs }), encoding: 'utf8', maxBuffer: 1 << 28 });
  expect(run.status, run.stderr).toBe(0);
  const results = (JSON.parse(run.stdout) as { programs: Array<Interpreted> }).programs;
  expect(cases.length).toBeGreaterThan(300);
  for (const [i, { pattern, flags, method, template }] of cases.entries()) {
    const label = `${method} /${pattern}/${flags} ${template}`;
    expect(results[i]?.accepted, label).toBe(true);
    for (const [j, s] of inputs.entries()) {
      const regex = new RegExp(`(?:${pattern})`, flags);
      const expected = method === 'test' ? regex.test(s)
        : encode(method === 'replace' ? s.replace(regex, template) : s.replaceAll(regex, template));
      expect(results[i]?.results[j]?.value, `${label}: ${JSON.stringify(s)}`).toEqual(expected);
    }
  }
});

test('RegExp u reads the stricter grammar and refuses what Node refuses', () => {
  // Every body that the translator accepts with `u` is valid in Node with
  // `u`. Identity escapes other than syntax characters and `/`, `\-` outside
  // a class, lone braces and brackets, and a bad `\u{…}` are errors with `u`.
  // Property escapes are valid but stay refused.
  const bodies = ['\\-', '[\\-]', 'a\\-b', '\\a', '\\e', '\\z', '\\_', '\\ ', '\\"', "\\'", '\\c', '\\cA', '\\p{L}', '\\P{L}', '\\k',
    '\\k<a>', '\\u{}', '\\u{110000}', '\\u{10FFFF}', '\\u{0}', '\\u{', '\\u{12', '\\u{g}', '\\u12', '\\x1', '\\x41',
    '\\uD83D\\uDE00', '\\uD83D\\u0041', '\\uD83D\\uZZZZ', '{', '}', ']', 'a{', 'a{1', 'a{1,', 'a{,1}', 'x{2,1}', '\\1', '\\8',
    '\\0', '\\00', '\\01', '[\\0]', '[\\d-z]', '[a-\\d]', '[\\b]', '\\b', '[\\B]', '(?=a)', '(?<n>a)', '\\/', '[/]', '\\.',
    '\\$', '\\^', '\\|', '\\{', '\\}', '\\]', '\\[', '\\(', '\\)', '\\*', '\\+', '\\?', '\\\\', '[\\]]', '[]', '[^]', '[\\s-a]',
    '[\\n-\\r]', 'é', '[é-ü]', '\\é', '\\😀', '[😀]', '😀{2,3}', '\\u{1F600}{2}', '[\\uD83D\\uDE00-\\uD83D\\uDE4F]'];
  const accepted = ['[\\-]', '\\u{10FFFF}', '\\u{0}', '\\x41', '\\uD83D\\uDE00', '\\uD83D\\u0041', '\\0', '[\\0]', '[\\b]',
    '\\/', '[/]', '\\.', '\\$', '\\^', '\\|', '\\{', '\\}', '\\]', '\\[', '\\(', '\\)', '\\*', '\\+', '\\?', '\\\\', '[\\]]',
    '[]', '[^]', '[\\n-\\r]', 'é', '[é-ü]', '[😀]', '😀{2,3}', '\\u{1F600}{2}', '[\\uD83D\\uDE00-\\uD83D\\uDE4F]'];
  const programs = bodies.map(body => ({
    source: `export function f(s: string): boolean { return /(?:${body})/u.test(s); }`,
    calls: [],
  }));
  const run = spawnSync(tolean, ['interpret'], { input: JSON.stringify({ programs }), encoding: 'utf8' });
  expect(run.status, run.stderr).toBe(0);
  const results = (JSON.parse(run.stdout) as { programs: Array<Interpreted> }).programs;
  for (const [i, body] of bodies.entries()) {
    expect(results[i]?.accepted === true, body).toBe(accepted.includes(body));
    if (accepted.includes(body)) expect(() => new RegExp(`(?:${body})`, 'u'), body).not.toThrow();
  }
  // The exact diagnostics of the refusals that are particular to `u`. A body
  // that neither grammar reads is refused by the lexer, which reports the
  // diagnostic of the grammar with `u`; the translator refuses the others and
  // names the literal.
  const diagnostics: Array<[string, string, boolean]> = [
    ['\\-', "with the regular expression flag 'u', '\\-' is an escape only in a character class", true],
    ['\\p{L}', "Unicode property escapes '\\p{…}' and '\\P{…}' are not supported, because their sets follow the Unicode version of the engine", false],
    ['\\a', "with the regular expression flag 'u', this escape is a syntax error or not supported", false],
    ['\\u{110000}', "a regular expression escape '\\u{…}' is past U+10FFFF", false],
    ['\\u{}', "invalid regular expression escape '\\u{}'", false],
  ];
  const dir = mkdtempSync(join(tmpdir(), 'tolean-regexp-u-'));
  for (const [i, [body, message, named]] of diagnostics.entries()) {
    const path = join(dir, `${i}.ts`);
    const literal = `/(?:${body})/u`;
    const source = `export function f(s: string): boolean { return ${literal}.test(s); }`;
    writeFileSync(path, source);
    const translated = spawnSync(tolean, ['translate', path, join(dir, `${i}.lean`), 'Test'], { encoding: 'utf8' });
    expect(translated.status, body).toBe(1);
    const diagnostic = named ? `${message}: ${literal}` : message;
    expect(translated.stderr.trim(), body).toBe(`${path}:1:${source.indexOf(literal) + 1}: ${diagnostic}`);
  }
});

test('RegExp g and y on a literal receiver of test agree with Node', () => {
  // Each evaluation makes a new object whose lastIndex is 0, so `g` changes
  // nothing and `y` matches only at index 0.
  const patterns = ['a', 'b', '^a', 'a$', '', 'a*', 'b|$', '[a-c]+', '.'];
  const flagSets = ['g', 'y', 'gy', 'gi', 'iy', 'my', 'gmsy'];
  const inputs = ['', 'a', 'b', 'ab', 'ba', 'bba', 'A', '\na', 'a\nb'];
  const cases = patterns.flatMap(pattern => flagSets.map(flags => ({ pattern, flags })));
  const programs = cases.map(({ pattern, flags }) => ({
    source: `export function f(s: string): boolean { return /(?:${pattern})/${flags}.test(s); }`,
    calls: inputs.map(s => ({ function: 'f', args: [encode(s)] })),
  }));
  const run = spawnSync(tolean, ['interpret'], { input: JSON.stringify({ programs }), encoding: 'utf8' });
  expect(run.status, run.stderr).toBe(0);
  const results = (JSON.parse(run.stdout) as { programs: Array<Interpreted> }).programs;
  for (const [i, { pattern, flags }] of cases.entries()) {
    expect(results[i]?.accepted, `/${pattern}/${flags}`).toBe(true);
    for (const [j, s] of inputs.entries()) {
      expect(results[i]?.results[j]?.value, `/${pattern}/${flags}: ${JSON.stringify(s)}`)
        .toEqual(new RegExp(pattern, flags).test(s));
    }
  }
});

test('RegExp replace with y and gy agrees with Node, also after empty matches', () => {
  // `y` alone replaces a match at index 0. `gy` replaces matches that follow
  // each other without a gap and stops at the first failure.
  const patterns = ['', 'a', 'a*', 'a?', 'a|', 'b', '^', '$', '(a)(b)?', '.', 'A'];
  const cases = [
    ...patterns.flatMap(pattern => ['y', 'gy', 'iy', 'giy', 'gmy'].map(flags => ({ pattern, flags, method: 'replace' }))),
    ...patterns.flatMap(pattern => ['gy', 'giy'].map(flags => ({ pattern, flags, method: 'replaceAll' }))),
  ];
  const template = '[$&]';
  const inputs = ['', 'a', 'ab', 'aab', 'bab', 'aaba', 'a\nab', 'AaB', 'ba'];
  const programs = cases.map(({ pattern, flags, method }) => ({
    source: `export function f(s: string): string {
      return s.${method}(/(?:${pattern})/${flags}, ${JSON.stringify(template)});
    }`,
    calls: inputs.map(s => ({ function: 'f', args: [encode(s)] })),
  }));
  const run = spawnSync(tolean, ['interpret'], { input: JSON.stringify({ programs }), encoding: 'utf8' });
  expect(run.status, run.stderr).toBe(0);
  const results = (JSON.parse(run.stdout) as { programs: Array<Interpreted> }).programs;
  for (const [i, { pattern, flags, method }] of cases.entries()) {
    const label = `${method} /${pattern}/${flags}`;
    expect(results[i]?.accepted, label).toBe(true);
    for (const [j, s] of inputs.entries()) {
      const regex = new RegExp(pattern, flags);
      const expected = method === 'replace' ? s.replace(regex, template) : s.replaceAll(regex, template);
      expect(results[i]?.results[j]?.value, `${label}: ${JSON.stringify(s)}`).toEqual(encode(expected));
    }
  }
});

test('RegExp flags i, m and s on test agree with Node', () => {
  const patterns = ['^a$', 'a.b', '^[a-c]+$', '[^A-C]', 'B', 'k', '^$', '.$', '^\\d[x-z]', '[_-z]', 'ab|^c'];
  const flagSets = ['', 'i', 'm', 's', 'im', 'is', 'ms', 'ims'];
  const inputs = ['', 'a', 'A', 'b\na', 'a\nb', 'a\rb', 'a\u2028b', 'AB\n', 'K', '\u212A', '\u017F',
    'É', 'é', '_', '[', '^', '1X', 'x\nC', 'c\u2029', '\uD800'];
  const cases = patterns.flatMap(pattern => flagSets.map(flags => ({ pattern, flags })));
  const programs = cases.map(({ pattern, flags }) => ({
    source: `export function f(s: string): boolean { return /(?:${pattern})/${flags}.test(s); }`,
    calls: inputs.map(s => ({ function: 'f', args: [encode(s)] })),
  }));
  const run = spawnSync(tolean, ['interpret'], { input: JSON.stringify({ programs }), encoding: 'utf8' });
  expect(run.status, run.stderr).toBe(0);
  const results = (JSON.parse(run.stdout) as { programs: Array<Interpreted> }).programs;
  for (const [i, { pattern, flags }] of cases.entries()) {
    expect(results[i]?.accepted, `/${pattern}/${flags}`).toBe(true);
    for (const [j, s] of inputs.entries()) {
      expect(results[i]?.results[j]?.value, `/${pattern}/${flags}: ${JSON.stringify(s)}`)
        .toEqual(new RegExp(pattern, flags).test(s));
    }
  }
});

test('RegExp replace and replaceAll with g agree with Node, also after empty matches', () => {
  const patterns = ['', 'a', 'a*', '(a?)*b', 'a|', '^', '$', 'b|$', '(a)(b)?', '^.', '.$', 'A'];
  const flagSets = ['g', 'gi', 'gm', 'gs', 'gims'];
  const templates = ['', 'x', '[$&]', '<$`|$\'>', '😀'];
  const inputs = ['', 'a', 'ab', 'aab', 'bab', 'a\nb\na', 'AaB', '\uD800a\uDC00', 'aaa'];
  const cases = patterns.flatMap(pattern => flagSets.flatMap(flags =>
    templates.flatMap(template => ['replace', 'replaceAll'].map(method => ({ pattern, flags, template, method })))));
  const programs = cases.map(({ pattern, flags, template, method }) => ({
    source: `export function f(s: string): string {
      return s.${method}(/(?:${pattern})/${flags}, ${JSON.stringify(template)});
    }`,
    calls: inputs.map(s => ({ function: 'f', args: [encode(s)] })),
  }));
  const run = spawnSync(tolean, ['interpret'], { input: JSON.stringify({ programs }), encoding: 'utf8' });
  expect(run.status, run.stderr).toBe(0);
  const results = (JSON.parse(run.stdout) as { programs: Array<Interpreted> }).programs;
  for (const [i, { pattern, flags, template, method }] of cases.entries()) {
    const label = `${method} /${pattern}/${flags} ${template}`;
    expect(results[i]?.accepted, label).toBe(true);
    for (const [j, s] of inputs.entries()) {
      const regex = new RegExp(pattern, flags);
      const expected = method === 'replace' ? s.replace(regex, template) : s.replaceAll(regex, template);
      expect(results[i]?.results[j]?.value, `${label}: ${JSON.stringify(s)}`).toEqual(encode(expected));
    }
  }
});

// `s.match(r)` is null or an array: without `g` the match and its captures,
// with `undefined` for a capture that did not take part, and with `g` every
// match. The interpreter writes `undefined` as `{ undefined: true }`, which
// `encode` gives too.
const matchValue = (m: RegExpMatchArray | null): Value => encode(m === null ? null : [...m]);
const matchSource = (literal: string) =>
  `export function f(s: string): Array<string | undefined> | null { return s.match(${literal}); }`;

test('RegExp match agrees with Node with captures, optional groups and empty matches, with every flag', () => {
  const patterns = ['', 'a', 'a*', '(a)|(b)', '(a)?b', '(a?)*b', '(?:(a)|b)+', '((a)|(b))*', '(a)(b)?(c)?', 'a|', '^', '$',
    'b|$', '^.', '.$', '(.)(.)', '(x)*', '(\\d+)-(\\d+)?', 'A', '😀', '(😀)?', '\\uD83D', '[^a]', '\\s*'];
  const flagSets = ['', 'g', 'y', 'gy', 'i', 'gi', 'm', 'gm', 's', 'gs', 'u', 'gu', 'uy', 'guy', 'gmsu'];
  const inputs = ['', 'a', 'ab', 'aab', 'bab', 'abc', 'a\nb\na', 'AaB', '12-34 5-', 'xx', '😀a😀', '\uD83D', 'a\uDE00b', 'ba'];
  const cases = patterns.flatMap(pattern => flagSets.map(flags => ({ pattern, flags }))).filter(({ pattern, flags }) =>
    !(flags.includes('i') && (/[^\x00-\x7f]|\\u|\\s/.test(pattern))));
  const programs = cases.map(({ pattern, flags }) => ({
    source: matchSource(`/(?:${pattern})/${flags}`),
    calls: inputs.map(s => ({ function: 'f', args: [encode(s)] })),
  }));
  const run = spawnSync(tolean, ['interpret'], { input: JSON.stringify({ programs }), encoding: 'utf8', maxBuffer: 1 << 28 });
  expect(run.status, run.stderr).toBe(0);
  const results = (JSON.parse(run.stdout) as { programs: Array<Interpreted> }).programs;
  for (const [i, { pattern, flags }] of cases.entries()) {
    const label = `match /${pattern}/${flags}`;
    expect(results[i]?.accepted, label).toBe(true);
    for (const [j, s] of inputs.entries()) {
      const expected = matchValue(s.match(new RegExp(`(?:${pattern})`, flags)));
      expect(results[i]?.results[j]?.value, `${label}: ${JSON.stringify(s)}`).toEqual(expected);
    }
  }
});

test('RegExp match on random patterns and inputs agrees with Node', () => {
  const atoms = ['a', 'b', 'x', '.', '\\d', '\\w', '[ab]', '[^a]', '^', '$', '(?:)', '\\n', '😀', '\\uD83D', '\\uDE00'];
  const pattern = fc.letrec<{ p: fc.Arbitrary<string> }>(tie => ({
    p: fc.oneof({ depthSize: 'small', withCrossShrink: true },
      fc.constantFrom(...atoms),
      fc.tuple(tie('p'), tie('p')).map(([a, b]) => a + b),
      fc.tuple(tie('p'), tie('p')).map(([a, b]) => `${a}|${b}`),
      fc.tuple(tie('p'), fc.constantFrom('', '?', '*', '+', '{0,2}')).map(([a, q]) => `(${a})${q}`),
      fc.tuple(tie('p'), fc.constantFrom('*', '+', '?', '{2}', '{1,}')).map(([a, q]) => `(?:${a})${q}`)),
  })).p;
  const alphabet = ['a', 'b', 'x', '1', '\n', '😀', '\uD83D', '\uDE00'];
  const input = fc.array(fc.constantFrom(...alphabet), { maxLength: 7 }).map(xs => xs.join(''));
  const inputs = [...fc.sample(input, { seed, numRuns: 14 }), '', 'ab', 'aab'];
  const cases = fc.sample(fc.record({
    pattern,
    flags: fc.constantFrom('', 'g', 'y', 'gy', 'm', 'gm', 's', 'u', 'gu', 'uy', 'guy', 'gmsu'),
  }), { seed, numRuns: 600 }).filter(c => {
    try { new RegExp(c.pattern, c.flags); return true; } catch { return false; }
  });
  const programs = cases.map(({ pattern, flags }) => ({
    source: matchSource(`/(?:${pattern})/${flags}`),
    calls: inputs.map(s => ({ function: 'f', args: [encode(s)] })),
  }));
  const run = spawnSync(tolean, ['interpret'], { input: JSON.stringify({ programs }), encoding: 'utf8', maxBuffer: 1 << 28 });
  expect(run.status, run.stderr).toBe(0);
  const results = (JSON.parse(run.stdout) as { programs: Array<Interpreted> }).programs;
  expect(cases.length).toBeGreaterThan(300);
  for (const [i, { pattern, flags }] of cases.entries()) {
    const label = `match /${pattern}/${flags}`;
    expect(results[i]?.accepted, label).toBe(true);
    for (const [j, s] of inputs.entries()) {
      const expected = matchValue(s.match(new RegExp(`(?:${pattern})`, flags)));
      expect(results[i]?.results[j]?.value, `${label}: ${JSON.stringify(s)}`).toEqual(expected);
    }
  }
});

test('a match result is read by index, optional index, length and iteration as in Node', async () => {
  // An element is `string | undefined`, so indexing it gives the element or
  // `undefined`, both past the end and for a capture that did not take part.
  const source = `
export function first(s: string): string | undefined { return s.match(/(?:(a)|(b))/)?.[1]; }
export function nth(s: string, i: number): string | undefined { return s.match(/(?:(\\d+)-(\\d+)?)/)?.[i]; }
export function second(s: string): string {
  const m = s.match(/(?:(\\d+)-(\\d+)?)/);
  if (m === null) { return 'none'; }
  return (m[1] ?? 'u') + '/' + (m[2] ?? 'u') + '/' + (m[5] ?? 'u');
}
export function count(s: string): number { const m = s.match(/(?:a+)/g) ?? []; return m.length; }
export function missing(s: string): number {
  const m = s.match(/(?:(x)?(y)?z)/);
  let n = 0;
  if (m !== null) { for (const part of m) { if (part === undefined) { n = n + 1; } } }
  return n;
}
export function found(s: string): boolean { return s.match(/(?:a)/) !== null; }
`;
  const re = /(?:(\d+)-(\d+)?)/;
  const node: Record<string, (s: string, i?: number) => unknown> = {
    first: s => s.match(/(?:(a)|(b))/)?.[1],
    nth: (s, i) => s.match(re)?.[i ?? 0],
    second: s => { const m = s.match(re); return m === null ? 'none' : `${m[1] ?? 'u'}/${m[2] ?? 'u'}/${m[5] ?? 'u'}`; },
    count: s => (s.match(/(?:a+)/g) ?? []).length,
    missing: s => { const m = s.match(/(?:(x)?(y)?z)/); return m === null ? 0 : [...m].filter(p => p === undefined).length; },
    found: s => s.match(/(?:a)/) !== null,
  };
  const inputs = ['', 'a', 'b', 'ab', 'aaba', '1-2', 'x12-', 'z', 'xz', 'yz', 'xyz', '3-4-5'];
  const calls = Object.keys(node).flatMap(fn => inputs.flatMap(s => fn === 'nth'
    ? [0, 1, 2, 3, -1, 1.5].map(i => ({ function: fn, args: [encode(s), encode(i)], s, i }))
    : [{ function: fn, args: [encode(s)], s, i: undefined }]));
  const run = spawnSync(tolean, ['interpret'], {
    input: JSON.stringify({ programs: [{ source, calls: calls.map(({ function: f, args }) => ({ function: f, args })) }] }),
    encoding: 'utf8',
  });
  expect(run.status, run.stderr).toBe(0);
  const [lean] = (JSON.parse(run.stdout) as { programs: Array<Interpreted> }).programs;
  expect(lean?.accepted, JSON.stringify(lean)).toBe(true);
  for (const [k, { function: fn, s, i }] of calls.entries()) {
    expect(lean?.results[k]?.value, `${fn}(${JSON.stringify(s)}, ${i})`).toEqual(encode(node[fn]!(s, i)));
  }
});

test('RegExp match refuses what it does not model', () => {
  const cases: Array<[string, string]> = [
    ["return s.match('a');", "'match' takes one regular expression"],
    ['return s.match(/(?:a)/, 1);', "'match' takes one regular expression"],
    ['const re = /(?:a)/g; return s.match(re);', "the regular expression flags 'g' and 'y' are supported only on a literal"],
    ['const m = s.match(/(?:a)/); if (m === null) { return null; } const k = m.index; return null;',
      "the property 'index' of a 'match' result is not supported; only its elements and its length are"],
    ['const m = s.match(/(?:a)/); if (m === null) { return null; } const k = m.input; return null;',
      "the property 'input' of a 'match' result is not supported"],
    ["return s.match(/(?:a)/iu);", "the regular expression flags 'u' and 'i' together are not supported"],
    ["return [...s.matchAll(/(?:a)/g)].map(m => m[0]);", "the string method 'matchAll' is not supported here"],
  ];
  const programs = cases.map(([body]) => ({
    source: `export function f(s: string): Array<string | undefined> | null { ${body} }`,
    calls: [],
  }));
  const run = spawnSync(tolean, ['interpret'], { input: JSON.stringify({ programs }), encoding: 'utf8' });
  expect(run.status, run.stderr).toBe(0);
  const results = (JSON.parse(run.stdout) as { programs: Array<Interpreted> }).programs;
  for (const [i, [body]] of cases.entries()) expect(results[i]?.accepted, body).toBe(false);
  const dir = mkdtempSync(join(tmpdir(), 'tolean-regexp-match-'));
  for (const [i, [body, message]] of cases.entries()) {
    const path = join(dir, `${i}.ts`);
    writeFileSync(path, `export function f(s: string): Array<string | undefined> | null { ${body} }`);
    const translated = spawnSync(tolean, ['translate', path, join(dir, `${i}.lean`), 'Test'], { encoding: 'utf8' });
    expect(translated.status, body).toBe(1);
    expect(translated.stderr, body).toContain(message);
  }
});

test('Date.parse refuses local time and fallback formats', () => {
  const strings = [
    '2000-01-01T00:00', '2000-01-01T00:00:00.000', 'January 1, 2000',
    '-000000-01-01', '2000-1-1', '2000-01-01T00:00:00.00Z',
    '2000-01-01T00:00:00.0000Z', '2000-01-01T00:00Z ',
  ];
  const input = { programs: strings.map((s) => ({
    source: `export function f(): number { return Date.parse(${JSON.stringify(s)}); }`,
    calls: [{ function: 'f', args: [] }],
  })) };
  const run = spawnSync(tolean, ['interpret'], { input: JSON.stringify(input), encoding: 'utf8' });
  expect(run.status, run.stderr).toBe(0);
  const results = (JSON.parse(run.stdout) as { programs: Array<Interpreted> }).programs;
  for (const [i, s] of strings.entries()) {
    expect(results[i]?.accepted, s).toBe(false);
    expect(results[i]?.results[0], s).toBeNull();
  }
});

// `split("")` gives each code unit, so a surrogate pair becomes two lone
// surrogates. The interpreter writes each as its code units, which a JSON
// string could not hold, so Node and the interpreter agree on them.
test('the interpreter keeps the lone surrogates that split gives', async () => {
  const source = 'export function units(s: string): ReadonlyArray<string> { return s.split(""); }';
  const input = { programs: [{ source, calls: [{ function: 'units', args: [encode('😀')] }] }] };
  const run = spawnSync(tolean, ['interpret'], { input: JSON.stringify(input), encoding: 'utf8' });
  expect(run.status, run.stderr).toBe(0);
  const [lean] = (JSON.parse(run.stdout) as { programs: Array<Interpreted> }).programs;
  expect(lean?.accepted).toBe(true);
  const value = lean?.results[0]?.value;
  expect(value).toEqual([{ utf16: [0xd83d] }, { utf16: [0xde00] }]);
  expect(canonical(value as Value)).toBe(canonical(encode('😀'.split(''))));
});

// A spread of a string gives its code points: a surrogate pair stays one
// string, and a lone surrogate is a string of its own, not U+FFFD.
test('the interpreter iterates a string by code point', async () => {
  const source = 'export function chars(s: string): ReadonlyArray<string> { return [...s]; }';
  const s = 'a😀\ud800b\udc00';
  const input = { programs: [{ source, calls: [{ function: 'chars', args: [encode(s)] }] }] };
  const run = spawnSync(tolean, ['interpret'], { input: JSON.stringify(input), encoding: 'utf8' });
  expect(run.status, run.stderr).toBe(0);
  const [lean] = (JSON.parse(run.stdout) as { programs: Array<Interpreted> }).programs;
  expect(lean?.accepted).toBe(true);
  const value = lean?.results[0]?.value;
  expect(value).toEqual(['a', '😀', { utf16: [0xd800] }, 'b', { utf16: [0xdc00] }]);
  expect(canonical(value as Value)).toBe(canonical(encode([...s])));
});

// ToString of a number is abstract in the proofs, but the interpreter writes
// it, and it must write what Node writes: the fewest digits that read back as
// the same double, in the format of Number::toString.
test('the interpreter converts numbers to strings as Node does', async () => {
  const source = 'export function text(x: number): string { return "" + x; }';
  const xs = [0.1, 0.1 + 0.2, 1 / 3, -0, NaN, Infinity, -Infinity, 1e21, 1e20, 123e-20, 1e-6, 1e-7,
    5e-324, Number.MAX_VALUE, 2 ** 53, 2 ** -1022, -1.5, 4.35, 100, 9007199254740993];
  for (let i = 0; i < 200; i++) xs.push(Math.random() * 10 ** Math.floor(Math.random() * 60 - 30));
  const input = { programs: [{ source, calls: xs.map((x) => ({ function: 'text', args: [encode(x)] })) }] };
  const run = spawnSync(tolean, ['interpret'], { input: JSON.stringify(input), encoding: 'utf8' });
  expect(run.status, run.stderr).toBe(0);
  const [lean] = (JSON.parse(run.stdout) as { programs: Array<Interpreted> }).programs;
  expect(lean?.accepted).toBe(true);
  expect(lean?.results.map((r) => r.value)).toEqual(xs.map((x) => encode(String(x))));
});

// `JSON.stringify` is opaque in the proofs, but the interpreter writes its
// text, which must be the text that Node writes: an optional field that is
// missing is left out, and quotes, control characters and lone surrogates
// are escaped. The translator refuses an object here, because a caller
// chooses the order of its keys, but the interpreter runs it.
test('the interpreter writes the text of JSON.stringify', async () => {
  const source = [
    'export interface P { readonly name: string; readonly tags: ReadonlyArray<boolean>; readonly note?: string }',
    'export function render(p: P): string { return JSON.stringify(p); }',
  ].join('\n');
  const p = { name: 'a"b\\c\n\u0001\ud800😀', tags: [true, false] };
  const input = { programs: [{ source, calls: [{ function: 'render', args: [encode(p)] }] }] };
  const run = spawnSync(tolean, ['interpret'], { input: JSON.stringify(input), encoding: 'utf8' });
  expect(run.status, run.stderr).toBe(0);
  const [lean] = (JSON.parse(run.stdout) as { programs: Array<Interpreted> }).programs;
  expect(canonical(lean?.results[0]?.value as Value)).toBe(canonical(encode(JSON.stringify(p))));
});

test('interface fields describe the values at each call, not aliases between calls', async () => {
  const source = [
    'export interface P { value: bigint; extra?: bigint; }',
    'export function identity(p: P): P { return p; }',
    'export function total(ps: ReadonlyArray<P>): bigint {',
    '  let n = 0n;',
    '  for (const p of ps) { n += p.value + (p.extra ?? 0n); }',
    '  return n;',
    '}',
  ].join('\n');
  const dir = mkdtempSync(join(tmpdir(), 'tolean-interface-'));
  const path = join(dir, 'case.mjs');
  writeFileSync(path, ts.transpileModule(source, { compilerOptions: { target: ts.ScriptTarget.ESNext, module: ts.ModuleKind.ESNext } }).outputText);
  type P = { value: bigint; extra?: bigint };
  const mod = (await import(pathToFileURL(path).href)) as {
    identity: (p: P) => P;
    total: (ps: ReadonlyArray<P>) => bigint;
  };
  const p: P = { value: 1n };
  const ps = [p, p];
  const calls = [{ function: 'identity', args: [encode(p)] }, { function: 'total', args: [encode(ps)] }];
  const expected = [encode(mod.identity(p)), encode(mod.total(ps))];
  expect(mod.identity(p)).toBe(p);
  p.value = 4n;
  p.extra = 2n;
  calls.push({ function: 'total', args: [encode(ps)] });
  expected.push(encode(mod.total(ps)));
  delete p.extra;
  calls.push({ function: 'total', args: [encode(ps)] });
  expected.push(encode(mod.total(ps)));
  const input = { programs: [{ source, calls }] };
  const run = spawnSync(tolean, ['interpret'], { input: JSON.stringify(input), encoding: 'utf8' });
  expect(run.status, run.stderr).toBe(0);
  const [lean] = (JSON.parse(run.stdout) as { programs: Array<Interpreted> }).programs;
  expect(lean?.accepted).toBe(true);
  expect(lean?.results.map((r) => r.value)).toEqual(expected);
});

test('readonly ordinary classes desugar to the same values as Node', async () => {
  const source = `
    class Counter {
      readonly value: bigint;
      constructor(value) { this.value = value; }
      plus(x: bigint): bigint { return this.value + x; }
      twice(): bigint { return this.plus(this.value); }
    }
    class Pair {
      readonly left: bigint;
      readonly right: bigint;
      constructor(left: bigint, right: bigint) {
        this.right = right + 1n;
        this.left = left;
      }
      sum(): bigint { return this.left + this.right; }
    }
    class ParamField {
      readonly other: bigint;
      constructor(readonly value: bigint) { this.other = value + 1n; }
      read(): bigint { return this.value; }
    }
    export function add(x: bigint, y: bigint): bigint {
      const c = new Counter(x);
      return c.plus(y);
    }
    export function twice(x: bigint): bigint {
      const c: Counter = new Counter(x);
      return c.twice();
    }
    export function pair(x: bigint, y: bigint): bigint {
      const p = new Pair(x, y);
      return p.sum();
    }
    export function make(x: bigint): Counter { return new Counter(x); }
    export function fromCall(x: bigint): bigint { return make(x).plus(2n); }
    export function paramField(x: bigint): ParamField { return new ParamField(x); }
    export function readParam(x: bigint): bigint { return new ParamField(x).read(); }
  `;
  const calls = [
    { function: 'add', args: [4n, -7n] },
    { function: 'twice', args: [11n] },
    { function: 'pair', args: [3n, 8n] },
    { function: 'make', args: [9n] },
    { function: 'fromCall', args: [10n] },
    { function: 'paramField', args: [12n] },
    { function: 'readParam', args: [13n] },
  ];
  const run = spawnSync(tolean, ['interpret'], {
    input: JSON.stringify({ programs: [{ source, calls: calls.map(call => ({
      function: call.function, args: call.args.map(encode),
    })) }] }),
    encoding: 'utf8',
  });
  expect(run.status, run.stderr).toBe(0);
  const result = (JSON.parse(run.stdout) as { programs: Array<Interpreted> }).programs[0];
  expect(result?.parsed).toBe(true);
  if (result === undefined || !result.parsed) return;
  expect(result.accepted).toBe(true);
  const dir = mkdtempSync(join(tmpdir(), 'tolean-readonly-class-'));
  const path = join(dir, 'classes.mjs');
  writeFileSync(path, ts.transpileModule(source, {
    compilerOptions: { target: ts.ScriptTarget.ESNext, module: ts.ModuleKind.ESNext },
  }).outputText);
  const mod = await import(pathToFileURL(path).href) as Record<string, (...args: Array<unknown>) => unknown>;
  expect(result.results.map(r => r.value)).toEqual(calls.map(call => encode(mod[call.function]!(...call.args))));
});

test('ordinary classes refuse observable prototypes and non-static dispatch', () => {
  const classSource = `class C {
    readonly value: bigint;
    constructor(value: bigint) { this.value = value; }
    get(): bigint { return this.value; }
  }`;
  const sources = [
    `${classSource} export function f(x: C | null): bigint { return x.get(); }`,
    `${classSource} export function f(x: any): bigint { return x.get(); }`,
    `${classSource} export function f(x: bigint): boolean { return new C(x) instanceof C; }`,
    `${classSource} export function f(x: bigint) { return new C(x).constructor; }`,
    `${classSource} export function f(x: bigint) { return new C(x).get; }`,
    `${classSource} export function f() { return C; }`,
    `class C { readonly value: bigint;
      constructor(value: bigint) { this.value = value; }
      escape(): C { return this; }
    } export function f(x: bigint): C { return new C(x).escape(); }`,
    `class C { readonly value: bigint;
      constructor(value: bigint) { this.value = value; this.value = value; }
    } export function f(x: bigint): C { return new C(x); }`,
  ];
  const run = spawnSync(tolean, ['interpret'], {
    input: JSON.stringify({ programs: sources.map(source => ({
      source, calls: [{ function: 'f', args: [{ bigint: '1' }] }],
    })) }),
    encoding: 'utf8',
  });
  expect(run.status, run.stderr).toBe(0);
  const results = (JSON.parse(run.stdout) as { programs: Array<Interpreted> }).programs;
  expect(results).toHaveLength(sources.length);
  for (const result of results) {
    expect(result.parsed).toBe(true);
    if (result.parsed) expect(result.accepted).toBe(false);
  }
});

test('readonly classes still reject destructured method keys and method calls', () => {
  const sources = ['readonlyClassObjectDestructure', 'readonlyClassPlainObjectDestructure'];
  const run = spawnSync(tolean, ['interpret'], {
    input: JSON.stringify({ programs: sources.map(name => ({
      source: readFileSync(new URL(`./corpus/translate/reject/${name}.ts`, import.meta.url), 'utf8'),
      calls: [{ function: 'f', args: [] }],
    })) }),
    encoding: 'utf8',
  });
  expect(run.status, run.stderr).toBe(0);
  const results = (JSON.parse(run.stdout) as { programs: Array<Interpreted> }).programs;
  expect(results).toHaveLength(sources.length);
  for (const result of results) {
    expect(result.parsed).toBe(true);
    if (result.parsed) expect(result.accepted).toBe(false);
  }
});

test('readonly class fields can be destructured and agree with Node', async () => {
  const source = readFileSync(new URL('./corpus/translate/accept/readonlyClassObjectDestructure.ts', import.meta.url), 'utf8');
  const inputs = [7n, -3n];
  const run = spawnSync(tolean, ['interpret'], {
    input: JSON.stringify({ programs: [{
      source, calls: inputs.map(value => ({ function: 'f', args: [encode(value)] })),
    }] }),
    encoding: 'utf8',
  });
  expect(run.status, run.stderr).toBe(0);
  const result = (JSON.parse(run.stdout) as { programs: Array<Interpreted> }).programs[0];
  expect(result?.parsed).toBe(true);
  if (result === undefined || !result.parsed) throw new Error('class destructuring fixture did not parse');
  expect(result.accepted).toBe(true);

  const dir = mkdtempSync(join(tmpdir(), 'tolean-readonly-class-destructure-'));
  const path = join(dir, 'index.mjs');
  writeFileSync(path, ts.transpileModule(source, {
    compilerOptions: { target: ts.ScriptTarget.ESNext, module: ts.ModuleKind.ESNext },
  }).outputText);
  const mod = await import(pathToFileURL(path).href) as { f: (value: bigint) => bigint };
  for (const [i, value] of inputs.entries()) {
    const actual = result.results[i]?.value;
    expect(actual === undefined ? 'no value' : canonical(actual))
      .toBe(canonical(encode(mod.f(value))));
  }
});

test('readonly classes traverse catch handlers and leave array operations to the checker', async () => {
  const accepted = ['readonlyClassArrayNames', 'readonlyClassCatch'];
  const calls = [
    ['literal', 'inferred', 'annotated', 'length', 'dispatched'],
    ['f', 'localCatch', 'untouched'],
  ];
  for (const [index, name] of accepted.entries()) {
    const source = readFileSync(new URL(`./corpus/translate/accept/${name}.ts`, import.meta.url), 'utf8');
    const functions = calls[index]!;
    const run = spawnSync(tolean, ['interpret'], {
      input: JSON.stringify({ programs: [{ source, calls: functions.map(fn => ({ function: fn, args: [] })) }] }),
      encoding: 'utf8',
    });
    expect(run.status, run.stderr).toBe(0);
    const result = (JSON.parse(run.stdout) as { programs: Array<Interpreted> }).programs[0];
    expect(result?.parsed).toBe(true);
    if (!result?.parsed) throw new Error('class regression fixture did not parse');
    expect(result.accepted).toBe(true);
    const path = join(mkdtempSync(join(tmpdir(), 'tolean-class-catch-array-')), `${name}.mjs`);
    writeFileSync(path, ts.transpileModule(source, {
      compilerOptions: { target: ts.ScriptTarget.ESNext, module: ts.ModuleKind.ESNext },
    }).outputText);
    const mod = await import(pathToFileURL(path).href) as Record<string, () => unknown>;
    expect(result.results).toEqual(functions.map(fn => ({ value: encode(mod[fn]!()) })));
  }
  for (const name of ['CatchReturn', 'CatchAlias', 'CatchMethod', 'CatchLocal', 'CatchShadow', 'TryReturn']) {
    const source = readFileSync(new URL(`./corpus/translate/reject/readonlyClass${name}.ts`, import.meta.url), 'utf8');
    const run = spawnSync(tolean, ['interpret'], {
      input: JSON.stringify({ programs: [{ source, calls: [{ function: 'f', args: [] }] }] }),
      encoding: 'utf8',
    });
    expect(run.status, run.stderr).toBe(0);
    const result = (JSON.parse(run.stdout) as { programs: Array<Interpreted> }).programs[0];
    expect(result?.parsed).toBe(true);
    if (!result?.parsed) throw new Error('class refusal fixture did not parse');
    expect(result.accepted).toBe(false);
  }
});

test('readonly classes preserve provenance and do not blacklist Map methods', async () => {
  const sources = [
    `class C {
      readonly value: bigint;
      constructor(value: bigint) { this.value = value; }
      get(): bigint { return this.value; }
    }
    export function f(): bigint { const c: C = { value: 7n }; return c.get(); }`,
    `class C {
      readonly value: bigint;
      constructor(value: bigint) { this.value = value; }
      get(): bigint { return this.value; }
    }
    type A = C;
    export function f(): bigint {
      const c: A = new C(7n);
      const fake: C = { ...c };
      return fake.get();
    }`,
    `class C {
      readonly value: bigint;
      constructor(value: bigint) { this.value = value; }
      get(): bigint { return this.value; }
    }
    type A = C;
    function make(): A { return { value: 7n }; }
    export function f(): bigint { const c: A = make(); return c.get(); }`,
    `class C {
      readonly value: bigint;
      constructor(value: bigint) { this.value = value; }
      get(): bigint { return this.value; }
    }
    export function f(c: C): bigint { return c.get(); }`,
  ];
  const rejected = spawnSync(tolean, ['interpret'], {
    input: JSON.stringify({ programs: sources.map(source => ({
      source, calls: [{ function: 'f', args: [] }],
    })) }),
    encoding: 'utf8',
  });
  expect(rejected.status, rejected.stderr).toBe(0);
  const rejectedPrograms = (JSON.parse(rejected.stdout) as { programs: Array<Interpreted> }).programs;
  expect(rejectedPrograms).toHaveLength(sources.length);
  for (const [index, result] of rejectedPrograms.entries()) {
    expect(result.parsed).toBe(true);
    expect(result.accepted).toBe(false);
    const path = join(mkdtempSync(join(tmpdir(), 'tolean-class-provenance-')), `case${index}.mjs`);
    writeFileSync(path, ts.transpileModule(sources[index]!, {
      compilerOptions: { target: ts.ScriptTarget.ESNext, module: ts.ModuleKind.ESNext },
    }).outputText);
    const mod = await import(pathToFileURL(path).href) as { f: (...args: Array<unknown>) => unknown };
    if (index === 3) {
      expect(() => mod.f({ value: 7n })).toThrow(TypeError);
    } else {
      expect(() => mod.f()).toThrow(TypeError);
    }
  }

  const source = `class C {
    readonly value: bigint;
    constructor(value: bigint) { this.value = value; }
    get(): bigint { return this.value; }
  }
  export function f(): bigint | undefined {
    const m = new Map<string, bigint>();
    m.set("x", 7n);
    return m.get("x");
  }`;
  const accepted = spawnSync(tolean, ['interpret'], {
    input: JSON.stringify({ programs: [{ source, calls: [{ function: 'f', args: [] }] }] }),
    encoding: 'utf8',
  });
  expect(accepted.status, accepted.stderr).toBe(0);
  const program = (JSON.parse(accepted.stdout) as { programs: Array<Interpreted> }).programs[0];
  expect(program?.accepted).toBe(true);
  if (program === undefined || !program.accepted) return;
  const path = join(mkdtempSync(join(tmpdir(), 'tolean-class-map-')), 'map.mjs');
  writeFileSync(path, ts.transpileModule(source, {
    compilerOptions: { target: ts.ScriptTarget.ESNext, module: ts.ModuleKind.ESNext },
  }).outputText);
  const mod = await import(pathToFileURL(path).href) as { f: () => unknown };
  expect(program.results.map(result => result.value)).toEqual([encode(mod.f())]);
});

test('generic functions and interfaces agree with Node', async () => {
  const source = readFileSync(new URL('./corpus/certify/accept/genericCertificates.ts', import.meta.url), 'utf8');
  expect(source).toContain('// certify: required');
  const calls = [
    { function: 'identity', args: [11n] },
    { function: 'identity', args: [null] },
    { function: 'pair', args: [{ value: 12n }, ['x', true]] },
    { function: 'box', args: [13n] },
    { function: 'unbox', args: [{ value: 14n, extra: null }] },
    { function: 'unbox', args: [{ value: 15n, extra: undefined }] },
    { function: 'choose', args: [null, 16n] },
    { function: 'choose', args: [17n, 18n] },
    { function: 'isNull', args: [] },
    { function: 'isNull', args: [undefined] },
    { function: 'isNull', args: [null] },
    { function: 'isNull', args: [19n] },
    { function: 'count', args: [[1n, 2n, 3n]] },
    { function: 'collisionPair', args: [11n, true, 0n] },
    { function: 'collisionBox', args: [11n, true, 'third', 0n, 1n] },
    { function: 'collisionUnbox', args: [{
      first: 11n, second: true, third: 'third', toleanCodec_T: 0n, toleanCodec_T_: 1n,
    }] },
  ];
  const run = spawnSync(tolean, ['interpret'], {
    input: JSON.stringify({ programs: [{ source, calls: calls.map(call => ({
      function: call.function, args: call.args.map(encode),
    })) }] }),
    encoding: 'utf8',
  });
  expect(run.status, run.stderr).toBe(0);
  const result = (JSON.parse(run.stdout) as { programs: Array<Interpreted> }).programs[0];
  expect(result?.parsed).toBe(true);
  if (result === undefined || !result.parsed) return;
  const dir = mkdtempSync(join(tmpdir(), 'tolean-generic-certificate-'));
  const path = join(dir, 'generic.mjs');
  writeFileSync(path, ts.transpileModule(source, {
    compilerOptions: { target: ts.ScriptTarget.ESNext, module: ts.ModuleKind.ESNext },
  }).outputText);
  const mod = await import(pathToFileURL(path).href) as Record<string, (...args: Array<unknown>) => unknown>;
  const expected = calls.map(call => encode(mod[call.function]!(...call.args)));
  expect(result.results.map((r) => r.value)).toEqual(expected);
});

test('loop matches read their scrutinees without reading their payloads', async () => {
  const fixture = fileURLToPath(new URL('./corpus/certify/accept/matchLoopReads.ts', import.meta.url));
  const source = readFileSync(fixture, 'utf8');
  expect(source).toContain('// certify: required');
  const left = { kind: 'left', value: 1n };
  const right = { kind: 'right', value: 2n };
  const calls = [
    { function: 'countNulls', args: [[]] },
    { function: 'countNulls', args: [[null, 1n, null, 2n]] },
    { function: 'capturedNull', args: [[1n, 2n], null] },
    { function: 'capturedNull', args: [[1n, 2n], 3n] },
    { function: 'countLeft', args: [[left, right, left]] },
    { function: 'capturedTag', args: [[1n, 2n], left] },
    { function: 'capturedTag', args: [[1n, 2n], right] },
    { function: 'independentCount', args: [[null, 1n, null]] },
  ];
  const run = spawnSync(tolean, ['interpret'], {
    input: JSON.stringify({ programs: [{ source, calls: calls.map(call => ({
      function: call.function, args: call.args.map(encode),
    })) }] }), encoding: 'utf8',
  });
  expect(run.status, run.stderr).toBe(0);
  const result = (JSON.parse(run.stdout) as { programs: Array<Interpreted> }).programs[0];
  expect(result?.parsed).toBe(true);
  if (result === undefined || !result.parsed) return;
  expect(result.accepted).toBe(true);
  const dir = mkdtempSync(join(tmpdir(), 'tolean-match-loop-'));
  const path = join(dir, 'matches.mjs');
  writeFileSync(path, ts.transpileModule(source, {
    compilerOptions: { target: ts.ScriptTarget.ESNext, module: ts.ModuleKind.ESNext },
  }).outputText);
  const mod = await import(pathToFileURL(path).href) as Record<string, (...args: Array<unknown>) => unknown>;
  expect(result.results.map(r => r.value)).toEqual(
    calls.map(call => encode(mod[call.function]!(...call.args))));

  const certificate = join(dir, 'MatchesCert.lean');
  const certified = spawnSync(tolean, [
    'certify', fixture, 'Matches', 'Matches', certificate, 'MatchesCert',
  ], { encoding: 'utf8' });
  expect(certified.status, certified.stderr).toBe(0);
  const text = readFileSync(certificate, 'utf8');
  for (const name of ['countNulls', 'capturedNull', 'countLeft', 'capturedTag']) {
    expect(text).toMatch(new RegExp(`theorem ${name}_loop\\d+\\b`));
    expect(text).not.toMatch(new RegExp(`${name}_loop\\d+_untyped`));
  }
  expect(text).toMatch(/theorem independentCount_loop\d+_untyped\b/);
});

test('inline object shapes and tagged unions agree with Node', async () => {
  const fixtures: Array<{ name: string; calls: Array<{ function: string; args: Array<unknown> }> }> = [
    {
      name: 'inlineObjects',
      calls: [
        { function: 'id', args: [{ n: 7n }] },
        { function: 'make', args: [8n] },
        { function: 'use', args: [9n] },
        { function: 'reordered', args: [{ a: 3n, b: true }] },
        { function: 'aliases', args: [{ n: 10n }] },
        { function: 'generic', args: [{ value: 11n }] },
        { function: 'alpha', args: [{ value: 12n }] },
        { function: 'concrete', args: [19n] },
        { function: 'typedCell', args: [{ value: 13n }] },
        { function: 'unusedGeneric', args: [{ a: 13n }, false] },
        { function: 'nested', args: [{ child: { n: 2n }, items: [{ n: 3n }, { n: 4n }] }] },
        { function: 'optional', args: [{}] },
        { function: 'optional', args: [{ n: undefined }] },
        { function: 'optional', args: [{ n: null }] },
        { function: 'optional', args: [{ n: 5n }] },
        { function: 'satisfies', args: [14n] },
        { function: 'localValue', args: [15n] },
        { function: 'arrayValue', args: [16n] },
        { function: 'names', args: [{ ToleanInlineType1: 16n }] },
      ],
    },
    {
      name: 'inlineObjectUnion',
      calls: [
        { function: 'size', args: [{ kind: 'circle', r: 3 }] },
        { function: 'size', args: [{ kind: 'square', side: 4 }] },
        { function: 'circle', args: [5] },
        { function: 'pair', args: [6] },
        { function: 'area', args: [{ w: 7, h: 8 }] },
        { function: 'startX', args: [{ start: { x: 9, y: 10 }, items: [{ n: 11 }] }] },
        { function: 'segment', args: [12, 13] },
        { function: 'state', args: [{ kind: 'on', value: 17n }] },
        { function: 'state', args: [{ kind: 'off' }] },
      ],
    },
    {
      name: 'inlineObjectIdentity',
      calls: [
        { function: 'identity', args: [{ n: 1n }] },
        { function: 'made', args: [2n] },
        { function: 'copy', args: [{ inner: { n: 3n } }] },
        { function: 'build', args: [4n] },
        { function: 'total', args: [{ inner: { n: 5n }, extra: null }] },
        { function: 'total', args: [{ inner: { n: 6n }, extra: 7n }] },
        { function: 'empty', args: [] },
      ],
    },
  ];
  const dir = mkdtempSync(join(tmpdir(), 'tolean-inline-objects-'));
  for (const fixture of fixtures) {
    const source = readFileSync(join(root, `tests/typescript/corpus/translate/accept/${fixture.name}.ts`), 'utf8');
    const path = join(dir, `${fixture.name}.mjs`);
    writeFileSync(path, ts.transpileModule(source, {
      compilerOptions: { target: ts.ScriptTarget.ESNext, module: ts.ModuleKind.ESNext },
    }).outputText);
    const mod = await import(pathToFileURL(path).href) as Record<string, (...args: Array<unknown>) => unknown>;
    const expected = fixture.calls.map(call => encode(mod[call.function]!(...call.args)));
    const calls = fixture.calls.map(call => ({ function: call.function, args: call.args.map(encode) }));
    const run = spawnSync(tolean, ['interpret'], {
      input: JSON.stringify({ programs: [{ source, calls }] }), encoding: 'utf8',
    });
    expect(run.status, run.stderr).toBe(0);
    const [lean] = (JSON.parse(run.stdout) as { programs: Array<Interpreted> }).programs;
    expect(lean?.accepted, fixture.name).toBe(true);
    expect(lean?.results.map(result => result.value)).toEqual(expected);
  }
});

// A JS loop over a set, a map or an array sees a change that its body makes
// to what it runs over, and the interpreter takes the values when the loop
// starts. So it must give no value for such a loop, however the iterable
// reaches the collection. A loop over a copy, `new Set(s)`, runs over a new
// set, so a change to `s` does not reach it, and there the interpreter must
// agree with Node.
test('the interpreter gives no value for a loop that changes what it runs over', async () => {
  const start = 'const s = new Set<bigint>(); s.add(1n); s.add(2n); let n = 0n;';
  const loop = (iterable: string) =>
    `export function f(b: boolean): bigint { ${start} for (const x of ${iterable}) { s.delete(2n); n += x; } return n; }`;
  const changing = [
    loop('s'),
    loop('(s)'),
    loop('((s))'),
    loop('s satisfies ReadonlySet<bigint>'),
    loop('b ? s : new Set<bigint>()'),
    // A new map holds `s` as a value, and `get` gives it back.
    loop('new Map<bigint, Set<bigint>>([[0n, s]]).get(0n) ?? new Set<bigint>()'),
    'export function f(b: boolean): bigint { const m = new Map<bigint, bigint>(); m.set(1n, 1n); m.set(2n, 2n); ' +
      'let n = 0n; for (const e of (m)) { m.delete(2n); n += e[1]; } return n; }',
  ];
  const copying = [loop('new Set<bigint>(s)'), loop('(new Set<bigint>(s))')];
  const sources = [...changing, ...copying];
  const input = { programs: sources.map((source) => ({ source, calls: [{ function: 'f', args: [true] }] })) };
  const run = spawnSync(tolean, ['interpret'], { input: JSON.stringify(input), encoding: 'utf8' });
  expect(run.status, run.stderr).toBe(0);
  const results = (JSON.parse(run.stdout) as { programs: Array<Interpreted> }).programs;
  const dir = mkdtempSync(join(tmpdir(), 'tolean-iterable-'));
  for (const [i, source] of sources.entries()) {
    const lean = results[i];
    expect(lean?.parsed, source).toBe(true);
    if (lean === undefined || !lean.parsed) continue;
    if (i < changing.length) {
      expect(lean.results[0] ?? null, source).toBeNull();
      continue;
    }
    const path = join(dir, `case${i}.mjs`);
    writeFileSync(path, ts.transpileModule(source, { compilerOptions: { target: ts.ScriptTarget.ESNext, module: ts.ModuleKind.ESNext } }).outputText);
    const mod = (await import(pathToFileURL(path).href)) as { f: (b: boolean) => unknown };
    const value = lean.results[0]?.value;
    expect(value === undefined ? 'no value' : canonical(value), source).toBe(canonical(encode(mod.f(true))));
  }
});

// The spec holds an array, a map or a set as a value, which is the JS meaning
// only when nothing else holds the object while it changes. So it must give
// no value for a function that changes a collection that another name, a
// parameter, a loop variable or an object may hold, and agree with Node for
// one that it owns.
test('the interpreter gives no value where a changed collection has another holder', async () => {
  // Each result is read through a loop, `has` or an index, which the
  // interpreter has rules for, so the only reason for no value is the check.
  const sum = 'function sum(a: ReadonlyArray<bigint>): bigint { let t = 0n; for (const v of a) { t += v; } return t; }\n';
  const shared = [
    'export function f(b: boolean): boolean { const m = new Map<bigint, bigint>(); const n = m; ' +
      'm.set(1n, 2n); return n.has(1n); }',
    sum + 'export function f(b: boolean): bigint { const xs: Array<bigint> = [0n]; const ys = xs; xs.push(1n); return sum(ys); }',
    'function g(s: Set<bigint>): boolean { s.add(1n); return true; }\n' +
      'export function f(b: boolean): boolean { const s = new Set<bigint>(); const z = g(s); return s.has(1n); }',
    sum + 'export function f(b: boolean): bigint { const xs: Array<Array<bigint>> = [[]]; ' +
      'for (const x of xs) { x.push(1n); } return sum(xs[0]); }',
    'export function f(b: boolean): boolean { const m = new Map<bigint, bigint>(); const o = { m }; ' +
      'm.set(1n, 1n); return o.m.has(1n); }',
  ];
  const owned = [
    sum + 'export function f(b: boolean): bigint { const xs: Array<bigint> = [1n]; xs.push(2n); return sum(xs); }',
    'export function f(b: boolean): boolean { const m = new Map<bigint, bigint>(); m.set(1n, 2n); m.delete(3n); ' +
      'return m.has(1n); }',
    'export function f(b: boolean): boolean { const s = new Set<bigint>(); s.add(1n); const t = new Set<bigint>(s); ' +
      's.add(2n); return t.has(2n); }',
  ];
  const sources = [...shared, ...owned];
  const input = { programs: sources.map((source) => ({ source, calls: [{ function: 'f', args: [true] }] })) };
  const run = spawnSync(tolean, ['interpret'], { input: JSON.stringify(input), encoding: 'utf8' });
  expect(run.status, run.stderr).toBe(0);
  const results = (JSON.parse(run.stdout) as { programs: Array<Interpreted> }).programs;
  const dir = mkdtempSync(join(tmpdir(), 'tolean-owned-'));
  for (const [i, source] of sources.entries()) {
    const lean = results[i];
    expect(lean?.parsed, source).toBe(true);
    if (lean === undefined || !lean.parsed) continue;
    if (i < shared.length) {
      expect(lean.results[0] ?? null, source).toBeNull();
      continue;
    }
    const path = join(dir, `case${i}.mjs`);
    writeFileSync(path, ts.transpileModule(source, { compilerOptions: { target: ts.ScriptTarget.ESNext, module: ts.ModuleKind.ESNext } }).outputText);
    const mod = (await import(pathToFileURL(path).href)) as { f: (b: boolean) => unknown };
    const value = lean.results[0]?.value;
    expect(value === undefined ? 'no value' : canonical(value), source).toBe(canonical(encode(mod.f(true))));
  }
});

test('normal-completion map borrows copy the final map back without aliases', async () => {
  const change = 'function change(m: Map<bigint, bigint>, x: bigint): void { m.set(1n, x); }\n';
  const cases = [
    ...Array.from({ length: 80 }, (_, seed) => ({
      source: new Gen(seed + 1000).borrowProgram(seed % 2 === 1, seed % 3 === 0),
      refused: false,
    })),
    {
      source: change + 'export function f(x: bigint): bigint { const m = new Map<bigint, bigint>(); ' +
        'const alias = m; change(m, x); return alias.get(1n) ?? 0n; }',
      refused: true,
    },
    {
      source: change + 'export function f(x: bigint): bigint { const m = new Map<bigint, bigint>(); ' +
        'const box = { m }; change(m, x); return box.m.get(1n) ?? 0n; }',
      refused: true,
    },
    {
      source: 'function change(m: Map<bigint, bigint>, other: ReadonlyMap<bigint, bigint>): void { m.set(1n, 2n); }\n' +
        'export function f(x: bigint): bigint { const m = new Map<bigint, bigint>(); ' +
        'change(m, m); return m.get(1n) ?? 0n; }',
      refused: true,
    },
    {
      source: 'function change(a: Map<bigint, ReadonlyMap<bigint, bigint>>, b: ReadonlyMap<bigint, bigint>): void { a.set(1n, b); }\n' +
        'export function f(x: bigint): ReadonlyMap<bigint, ReadonlyMap<bigint, bigint>> { ' +
        'const a = new Map<bigint, ReadonlyMap<bigint, bigint>>(); const b = new Map<bigint, bigint>(); ' +
        'change(a, b); b.set(1n, x); return a; }',
      refused: true,
    },
    {
      source: 'function change(a: Map<bigint, ReadonlyMap<bigint, bigint>>, b: ReadonlyMap<bigint, bigint>): void { a.set(1n, b); }\n' +
        'function forward(a: Map<bigint, ReadonlyMap<bigint, bigint>>, b: ReadonlyMap<bigint, bigint>): void { change(a, b); }\n' +
        'export function f(x: bigint): ReadonlyMap<bigint, ReadonlyMap<bigint, bigint>> { ' +
        'const a = new Map<bigint, ReadonlyMap<bigint, bigint>>(); const b = new Map<bigint, bigint>(); ' +
        'forward(a, b); b.set(1n, x); return a; }',
      refused: true,
    },
    {
      source: 'function change(m: Map<bigint, bigint>, other: ReadonlyMap<bigint, bigint>): void { m.set(1n, 2n); }\n' +
        'function forward(m: Map<bigint, bigint>): void { change(m, m); }\n' +
        'export function f(x: bigint): bigint { const m = new Map<bigint, bigint>(); ' +
        'forward(m); return m.get(1n) ?? 0n; }',
      refused: true,
    },
    {
      source: 'type Other = Map<bigint, bigint>;\n' +
        'function change(a: Map<bigint, bigint>, other: ReadonlyMap<bigint, bigint>): void { a.set(1n, 5n); }\n' +
        'function forward(m: Map<bigint, bigint>, b: Other): void { change(b, m); }\n' +
        'export function f(x: bigint): boolean { const a = new Map<bigint, bigint>(); ' +
        'const b = new Map<bigint, bigint>(); forward(a, b); return b.has(1n); }',
      refused: true,
    },
    {
      source: 'function change(x: bigint, m: Map<bigint, bigint>): void { m.set(1n, x); }\n' +
        'function forward(m: Map<bigint, bigint>, x: bigint): void { change(x, m); }\n' +
        'export function f(x: bigint): bigint { const m = new Map<bigint, bigint>(); ' +
        'forward(m, x); return m.get(1n) ?? 0n; }',
    },
    {
      source: 'type Other = Map<bigint, bigint>;\n' +
        'function change(a: Map<bigint, bigint>, other: ReadonlyMap<bigint, bigint>): void { a.set(1n, 5n); }\n' +
        'function forward(m: Map<bigint, bigint>, b: Other): void { change(m, b); }\n' +
        'export function f(x: bigint): boolean { const a = new Map<bigint, bigint>(); ' +
        'const b = new Map<bigint, bigint>(); forward(a, b); return a.has(1n); }',
    },
    {
      source: 'function forward(m: Map<bigint, bigint>, x: bigint): void { change(x, m); }\n' +
        'function change(x: bigint, m: Map<bigint, bigint>): void { m.set(1n, x); }\n' +
        'export function f(x: bigint): bigint { const m = new Map<bigint, bigint>(); ' +
        'forward(m, x); return m.get(1n) ?? 0n; }',
      refused: true,
    },
    {
      source: 'function change(m: Map<bigint, bigint>): void { m.set(1n, 5n); }\n' +
        'function forward(m: Map<bigint, bigint>, change: any, x: bigint): void { change(m); }\n' +
        'export function f(n: bigint): bigint { let x = 0n; ' +
        'function g(z: Map<bigint, bigint>): void { x = 5n; } ' +
        'const m = new Map<bigint, bigint>(); forward(m, g, x); return x; }',
      refused: true,
    },
    ...Array.from({ length: 40 }, (_, seed) => ({
      source: new Gen(seed + 2000).twoMapBorrowProgram(seed % 2 === 1),
      refused: false,
    })),
    {
      source: 'function move(a: Map<bigint, bigint>, b: Map<bigint, bigint>, x: bigint): void { a.delete(1n); b.set(1n, x); }\n' +
        'export function f(x: bigint): bigint { const m = new Map<bigint, bigint>([[1n, 4n]]); ' +
        'move(m, m, x); return m.get(1n) ?? 0n; }',
      refused: true,
    },
  ];
  const inputs = [-9n, 0n, 17n];
  const run = spawnSync(tolean, ['interpret'], {
    input: JSON.stringify({ programs: cases.map(({ source }) => ({
      source, calls: inputs.map(x => ({ function: 'f', args: [encode(x)] })),
    })) }),
    encoding: 'utf8',
  });
  expect(run.status, run.stderr).toBe(0);
  const results = (JSON.parse(run.stdout) as { programs: Array<Interpreted> }).programs;
  const dir = mkdtempSync(join(tmpdir(), 'tolean-map-borrows-'));
  for (const [i, { source, refused }] of cases.entries()) {
    const lean = results[i];
    expect(lean?.parsed, source).toBe(true);
    const path = join(dir, `case${i}.mjs`);
    writeFileSync(path, ts.transpileModule(source, {
      compilerOptions: { target: ts.ScriptTarget.ESNext, module: ts.ModuleKind.ESNext },
    }).outputText);
    const mod = (await import(pathToFileURL(path).href)) as { f: (x: bigint) => bigint };
    if (!lean?.parsed) continue;
    for (const [j, x] of inputs.entries()) {
      const expected = encode(mod.f(x));
      if (refused) expect(lean.results[j] ?? null, source).toBeNull();
      else expect(lean.results[j]?.value, source).toEqual(expected);
    }
  }
});

test('a throw out of a map borrow ends the owner with the same error', async () => {
  const check = 'function check(x: bigint): bigint { if (x < 0n) { throw new Error("negative"); } return x; }\n';
  const cases = [
    {
      source: check +
        'function put(m: Map<bigint, bigint>, x: bigint): void { m.set(1n, x); check(x); m.set(2n, x); }\n' +
        'function forward(m: Map<bigint, bigint>, x: bigint): void { put(m, x); m.delete(1n); }\n' +
        'export function f(x: bigint): bigint { const m = new Map<bigint, bigint>(); ' +
        'forward(m, x); return (m.get(1n) ?? 7n) + (m.get(2n) ?? 0n); }',
      refused: false,
    },
    {
      source: check +
        'function put(m: Map<bigint, bigint>, x: bigint): void { check(x); m.set(1n, x); }\n' +
        'export function f(x: bigint): bigint { const m = new Map<bigint, bigint>(); ' +
        'put(m, x); put(m, x - 5n); return m.get(1n) ?? 0n; }',
      refused: false,
    },
    {
      // A check call may not see the borrowed map.
      source: 'function check(m: ReadonlyMap<bigint, bigint>): bigint { if (m.has(1n)) { throw new Error("full"); } return 0n; }\n' +
        'function put(m: Map<bigint, bigint>, x: bigint): void { check(m); m.set(1n, x); }\n' +
        'export function f(x: bigint): bigint { const m = new Map<bigint, bigint>(); ' +
        'put(m, x); return m.get(1n) ?? 0n; }',
      refused: true,
    },
    {
      // A borrow that returns a value passes the throw on too.
      source: check +
        'function put(m: Map<bigint, bigint>, x: bigint): bigint { m.set(2n, x); check(x); m.set(1n, x); return x + 1n; }\n' +
        'export function f(x: bigint): bigint { const m = new Map<bigint, bigint>(); ' +
        'const y = put(m, x); return y * 10n + (m.get(1n) ?? 7n) + (m.get(2n) ?? 0n); }',
      refused: false,
    },
  ];
  const inputs = [-9n, 0n, 17n];
  const run = spawnSync(tolean, ['interpret'], {
    input: JSON.stringify({ programs: cases.map(({ source }) => ({
      source, calls: inputs.map(x => ({ function: 'f', args: [encode(x)] })),
    })) }),
    encoding: 'utf8',
  });
  expect(run.status, run.stderr).toBe(0);
  const results = (JSON.parse(run.stdout) as { programs: Array<Interpreted> }).programs;
  const dir = mkdtempSync(join(tmpdir(), 'tolean-map-borrow-throws-'));
  for (const [i, { source, refused }] of cases.entries()) {
    const lean = results[i];
    expect(lean?.parsed, source).toBe(true);
    if (!lean?.parsed) continue;
    const path = join(dir, `case${i}.mjs`);
    writeFileSync(path, ts.transpileModule(source, {
      compilerOptions: { target: ts.ScriptTarget.ESNext, module: ts.ModuleKind.ESNext },
    }).outputText);
    const mod = (await import(pathToFileURL(path).href)) as { f: (x: bigint) => bigint };
    for (const [j, x] of inputs.entries()) {
      const got = lean.results[j] ?? null;
      if (refused) {
        expect(got, source).toBeNull();
        continue;
      }
      let actual: NodeResult;
      try {
        actual = { returns: mod.f(x) };
      } catch (thrown) {
        actual = { throws: String(thrown), thrown };
      }
      if ('returns' in actual) expect(got && 'value' in got ? got.value : got, source).toEqual(encode(actual.returns));
      else expect(got && 'throws' in got ? canonical(got.throws) : got, source).toBe(shownThrow(actual.thrown));
    }
  }
});

// Map borrows with throw statements, branches, loops and early returns
// give what Node gives, and the parts that stay refused stay refused.
test('a switch in a map borrow agrees with Node, in one file and across files', async () => {
  // The program of issue #334, verbatim, and the same program split so that
  // the file of applyAll imports apply. `total` reads one entry of the map
  // that applyAll returns.
  const one = new URL('./corpus/translate/accept/mapBorrowSwitch.ts', import.meta.url);
  const project = new URL('./corpus/translate/projects/accept/mapBorrowSwitch/', import.meta.url);
  const read = (name: string) => readFileSync(new URL(name, project), 'utf8');
  const total =
    'export function total(moves: ReadonlyArray<Move>, id: string): bigint {\n' +
    '  const stock = applyAll(moves);\n' +
    '  return stock.get(id) ?? 0n;\n' +
    '}\n';
  const programs = [
    { files: [], source: readFileSync(one, 'utf8') + total },
    {
      files: ['types.ts', 'post.ts', 'stock.ts'].map(path => ({ path, source: read(path) })),
      source: 'import type { Move } from "./types.ts";\nimport { applyAll } from "./stock.ts";\n' + total,
    },
  ];
  const ids = ['a', 'b', 'c'];
  const place = fc.oneof(
    fc.constantFrom(...ids).map(id => ({ kind: 'shelf' as const, id })),
    fc.constant({ kind: 'outside' as const }),
  );
  const move = fc.record({ from: place, to: place, count: fc.bigInt({ min: -9n, max: 9n }) });
  const inputs = fc.sample(fc.tuple(fc.array(move, { maxLength: 5 }), fc.constantFrom(...ids)), { seed, numRuns: 40 });
  const calls = inputs.map(([moves, id]) => ({ function: 'total', args: [encode(moves), encode(id)] }));
  const run = spawnSync(tolean, ['interpret'], {
    input: JSON.stringify({ programs: programs.map(p => ({ ...p, calls })) }), encoding: 'utf8',
  });
  expect(run.status, run.stderr).toBe(0);
  const results = (JSON.parse(run.stdout) as { programs: Array<Interpreted> }).programs;
  for (const [n, program] of programs.entries()) {
    const result = results[n];
    expect(result?.parsed).toBe(true);
    if (!result?.parsed) return;
    expect(result.accepted).toBe(true);
    const dir = mkdtempSync(join(tmpdir(), 'tolean-borrow-switch-'));
    for (const { path, source: text } of [...program.files, { path: 'main.ts', source: program.source }]) {
      const js = ts.transpileModule(text, {
        compilerOptions: { target: ts.ScriptTarget.ESNext, module: ts.ModuleKind.ESNext },
      }).outputText.replace(/(from\s+["'][^"']*)\.ts(["'])/g, '$1.mjs$2');
      writeFileSync(join(dir, path.replace(/\.ts$/, '.mjs')), js);
    }
    const mod = await import(pathToFileURL(join(dir, 'main.mjs')).href) as {
      total: (moves: unknown, id: string) => bigint;
    };
    for (const [i, [moves, id]] of inputs.entries()) {
      expect(result.results[i]).toEqual({ value: encode(mod.total(moves, id)) });
    }
  }
});

test('a switch with an exhaustive never default in a map borrow agrees with Node', async () => {
  // The program of issue #392, whose clauses end in return, and a variant
  // whose clauses end in break and whose default is not the last statement's.
  const read = (name: string) =>
    readFileSync(new URL(`./corpus/translate/accept/${name}.ts`, import.meta.url), 'utf8');
  const ids = ['a', 'b', 'c'];
  const cases = [
    {
      source: read('mapBorrowSwitchNever') +
        'export function total(places: ReadonlyArray<Place>, id: string): bigint {\n' +
        '  return applyAll(places).get(id) ?? 0n;\n' +
        '}\n',
      inputs: fc.sample(fc.tuple(fc.array(fc.oneof(
        fc.constantFrom(...ids).map(id => ({ kind: 'shelf' as const, id })),
        fc.constant({ kind: 'outside' as const }),
      ), { maxLength: 6 }), fc.constantFrom(...ids)), { seed, numRuns: 30 }),
    },
    {
      source: read('mapBorrowSwitchNeverBreak') +
        'export function total(events: ReadonlyArray<Event>, key: string): bigint {\n' +
        '  return run(events).get(key) ?? -1n;\n' +
        '}\n',
      inputs: fc.sample(fc.tuple(fc.array(fc.oneof(
        fc.record({ kind: fc.constant('add' as const), key: fc.constantFrom(...ids), n: fc.bigInt({ min: -5n, max: 5n }) }),
        fc.record({ kind: fc.constant('remove' as const), key: fc.constantFrom(...ids) }),
      ), { maxLength: 6 }), fc.constantFrom(...ids)), { seed, numRuns: 30 }),
    },
  ];
  const run = spawnSync(tolean, ['interpret'], {
    input: JSON.stringify({
      programs: cases.map(c => ({
        source: c.source,
        calls: c.inputs.map(([xs, k]) => ({ function: 'total', args: [encode(xs), encode(k)] })),
      })),
    }),
    encoding: 'utf8',
  });
  expect(run.status, run.stderr).toBe(0);
  const results = (JSON.parse(run.stdout) as { programs: Array<Interpreted> }).programs;
  for (const [n, c] of cases.entries()) {
    const result = results[n];
    expect(result?.parsed).toBe(true);
    if (!result?.parsed) return;
    expect(result.accepted).toBe(true);
    const dir = mkdtempSync(join(tmpdir(), 'tolean-borrow-never-'));
    const js = ts.transpileModule(c.source, {
      compilerOptions: { target: ts.ScriptTarget.ESNext, module: ts.ModuleKind.ESNext },
    }).outputText;
    writeFileSync(join(dir, 'main.mjs'), js);
    const mod = await import(pathToFileURL(join(dir, 'main.mjs')).href) as {
      total: (xs: unknown, k: string) => bigint;
    };
    for (const [i, [xs, k]] of c.inputs.entries()) {
      expect(result.results[i]).toEqual({ value: encode(mod.total(xs, k)) });
    }
  }
});

test('a map borrow switch keeps case-label evaluation and the clauses\' shared scope', async () => {
  // Issues #407 and #408. A final clause that does nothing may not hide a
  // label with an effect or one that throws, and two clauses may not each
  // declare the same const outside braces, which Node refuses as a
  // SyntaxError. Inside braces the declarations are fine, and the result
  // agrees with Node.
  const read = (path: string) =>
    readFileSync(new URL(`./corpus/translate/${path}.ts`, import.meta.url), 'utf8');
  const refused = ['mapBorrowSwitchLabelEffect', 'mapBorrowSwitchLabelThrows', 'mapBorrowSwitchSharedConst']
    .map(n => read(`reject/${n}`));
  const braced = read('accept/mapBorrowSwitchBracedConst');
  const keys = ['x', 'y', 'z'];
  const run = spawnSync(tolean, ['interpret'], {
    input: JSON.stringify({
      programs: [
        ...refused.map(source => ({ source, calls: [] })),
        { source: braced, calls: keys.map(k => ({ function: 'f', args: [encode(k)] })) },
      ],
    }),
    encoding: 'utf8',
  });
  expect(run.status, run.stderr).toBe(0);
  const results = (JSON.parse(run.stdout) as { programs: Array<Interpreted> }).programs;
  for (const [i, source] of refused.entries()) {
    const result = results[i];
    // The shared-scope program does not parse for Node either.
    if (i === 2) {
      expect(() => new Function(ts.transpileModule(source, {
        compilerOptions: { target: ts.ScriptTarget.ESNext, module: ts.ModuleKind.CommonJS },
      }).outputText)).toThrow(SyntaxError);
    }
    expect(result?.parsed && result.accepted).toBe(false);
  }
  const result = results[refused.length];
  expect(result?.parsed).toBe(true);
  if (!result?.parsed) return;
  expect(result.accepted).toBe(true);
  const dir = mkdtempSync(join(tmpdir(), 'tolean-borrow-scope-'));
  writeFileSync(join(dir, 'main.mjs'), ts.transpileModule(braced, {
    compilerOptions: { target: ts.ScriptTarget.ESNext, module: ts.ModuleKind.ESNext },
  }).outputText);
  const mod = await import(pathToFileURL(join(dir, 'main.mjs')).href) as { f: (k: string) => bigint };
  for (const [i, k] of keys.entries()) {
    expect(result.results[i]).toEqual({ value: encode(mod.f(k)) });
  }
});

// Issue #391: a case with no statements groups its label with the next
// clause. The fixtures run in the interpreter and in Node on every member.
test('grouped case labels agree with Node', async () => {
  const fixture = (name: string) =>
    readFileSync(new URL(`./corpus/translate/accept/${name}.ts`, import.meta.url), 'utf8');
  const shapes = [{ kind: 'circle', r: 1 }, { kind: 'square', side: 2 }, { kind: 'point' }];
  const ids = ['a', 'b'];
  const place = fc.oneof(
    fc.constantFrom(...ids).map(id => ({ kind: 'shelf' as const, id })),
    fc.constant({ kind: 'outside' as const }),
    fc.constant({ kind: 'lost' as const }),
  );
  const move = fc.record({ from: place, to: place, count: fc.bigInt({ min: -9n, max: 9n }) });
  const moves = fc.sample(fc.array(move, { maxLength: 5 }), { seed, numRuns: 30 });
  const programs = [
    { name: 'switchGroupedCases', source: fixture('switchGroupedCases'), function: 'hasArea', inputs: shapes },
    { name: 'switchGroupedBreak', source: fixture('switchGroupedBreak'), function: 'corners', inputs: shapes },
    {
      name: 'mapBorrowSwitchGroup',
      source: fixture('mapBorrowSwitchGroup') +
        'export function total(moves: ReadonlyArray<Move>): bigint {\n' +
        '  const stock = applyAll(moves);\n' +
        '  return (stock.get(\'a\') ?? 0n) * 100n + (stock.get(\'b\') ?? 0n);\n' +
        '}\n',
      function: 'total',
      inputs: moves,
    },
  ];
  const run = spawnSync(tolean, ['interpret'], {
    input: JSON.stringify({
      programs: programs.map(p => ({
        files: [], source: p.source, calls: p.inputs.map(x => ({ function: p.function, args: [encode(x)] })),
      })),
    }),
    encoding: 'utf8',
  });
  expect(run.status, run.stderr).toBe(0);
  const results = (JSON.parse(run.stdout) as { programs: Array<Interpreted> }).programs;
  for (const [n, program] of programs.entries()) {
    const result = results[n];
    expect(result?.parsed, program.name).toBe(true);
    if (!result?.parsed) return;
    expect(result.accepted, program.name).toBe(true);
    const dir = mkdtempSync(join(tmpdir(), 'tolean-grouped-cases-'));
    const js = ts.transpileModule(program.source, {
      compilerOptions: { target: ts.ScriptTarget.ESNext, module: ts.ModuleKind.ESNext },
    }).outputText;
    writeFileSync(join(dir, 'main.mjs'), js);
    const mod = await import(pathToFileURL(join(dir, 'main.mjs')).href) as Record<string, (x: unknown) => unknown>;
    for (const [i, x] of program.inputs.entries()) {
      expect(result.results[i], program.name).toEqual({ value: encode(mod[program.function]!(x)) });
    }
  }
});


test('map borrows with control flow agree with Node', async () => {
  const cases = [
    {
      source:
        'function put(m: Map<bigint, bigint>, x: bigint): void {\n' +
        '  if (x < 0n) {\n' +
        '    throw new Error("negative");\n' +
        '  }\n' +
        '  m.set(1n, x);\n' +
        '  if (m.has(2n)) {\n' +
        '    m.delete(2n);\n' +
        '  } else {\n' +
        '    m.set(2n, x);\n' +
        '  }\n' +
        '}\n' +
        'export function f(x: bigint): bigint {\n' +
        '  const m = new Map<bigint, bigint>();\n' +
        '  m.set(2n, 5n);\n' +
        '  put(m, x);\n' +
        '  put(m, x);\n' +
        '  return (m.get(1n) ?? 7n) + (m.get(2n) ?? 0n);\n' +
        '}\n',
      refused: false,
    },
    {
      source:
        'function fill(m: Map<bigint, bigint>, ks: ReadonlyArray<bigint>, x: bigint): void {\n' +
        '  for (const k of ks) {\n' +
        '    if (k === 0n) {\n' +
        '      throw new Error("zero");\n' +
        '    }\n' +
        '    if (!m.has(k)) {\n' +
        '      m.set(k, x);\n' +
        '    }\n' +
        '  }\n' +
        '  m.delete(9n);\n' +
        '}\n' +
        'export function f(x: bigint): bigint {\n' +
        '  const ks: ReadonlyArray<bigint> = [x, 2n, 5n];\n' +
        '  const m = new Map<bigint, bigint>();\n' +
        '  m.set(9n, 1n);\n' +
        '  m.set(2n, 4n);\n' +
        '  fill(m, ks, 3n);\n' +
        '  return (m.has(9n) ? 100n : 0n) + (m.get(2n) ?? 0n) * 10n + (m.get(5n) ?? 0n);\n' +
        '}\n',
      refused: false,
    },
    {
      source:
        'function put(m: Map<bigint, bigint>, x: bigint): void {\n' +
        '  if (m.has(x)) {\n' +
        '    m.delete(x);\n' +
        '    return;\n' +
        '  }\n' +
        '  m.set(x, 1n);\n' +
        '  if (x > 5n) {\n' +
        '    return;\n' +
        '  }\n' +
        '  m.set(0n, x);\n' +
        '}\n' +
        'export function f(x: bigint): bigint {\n' +
        '  const m = new Map<bigint, bigint>();\n' +
        '  m.set(3n, 9n);\n' +
        '  put(m, x);\n' +
        '  return (m.get(0n) ?? 7n) * 100n + (m.get(x) ?? 8n) * 10n + (m.get(3n) ?? 6n);\n' +
        '}\n',
      refused: false,
    },
    {
      source:
        'function bump(m: Map<bigint, bigint>, x: bigint): bigint {\n' +
        '  if (x > 3n) {\n' +
        '    m.set(x, 1n);\n' +
        '  } else {\n' +
        '    m.delete(3n);\n' +
        '  }\n' +
        '  return x;\n' +
        '}\n' +
        'export function f(x: bigint): bigint {\n' +
        '  const m = new Map<bigint, bigint>();\n' +
        '  m.set(3n, 4n);\n' +
        '  const y = bump(m, x);\n' +
        '  return y * 10n + (m.get(3n) ?? 0n);\n' +
        '}\n',
      refused: false,
    },
    {
      source:
        '// A borrow that returns a value may return early.\n' +
        'function bump(m: Map<bigint, bigint>, x: bigint): bigint {\n' +
        '  if (x > 3n) {\n' +
        '    return 0n;\n' +
        '  }\n' +
        '  m.set(x, 1n);\n' +
        '  return x;\n' +
        '}\n' +
        'export function f(x: bigint): bigint {\n' +
        '  const m = new Map<bigint, bigint>();\n' +
        '  const y = bump(m, x);\n' +
        '  return y + (m.get(x) ?? 0n);\n' +
        '}\n',
      refused: false,
    },
    {
      source:
        '// A branch may forward its map.\n' +
        'function put(m: Map<bigint, bigint>, x: bigint): void { m.set(x, 1n); }\n' +
        'function maybe(m: Map<bigint, bigint>, x: bigint): void {\n' +
        '  m.delete(0n);\n' +
        '  if (x > 0n) {\n' +
        '    put(m, x);\n' +
        '  }\n' +
        '}\n' +
        'export function f(x: bigint): bigint {\n' +
        '  const m = new Map<bigint, bigint>();\n' +
        '  maybe(m, x);\n' +
        '  return m.get(x) ?? 0n;\n' +
        '}\n',
      refused: false,
    },
    {
      // Loops and branches forward maps, in a borrow and in its caller.
      source:
        'function put(m: Map<bigint, bigint>, k: bigint, x: bigint): void { m.set(k, x); }\n' +
        'function fill(m: Map<bigint, bigint>, ks: ReadonlyArray<bigint>, x: bigint): bigint {\n' +
        '  for (const k of ks) {\n' +
        '    if (k > x) {\n' +
        '      put(m, k, x);\n' +
        '    } else {\n' +
        '      m.delete(k);\n' +
        '    }\n' +
        '  }\n' +
        '  return x;\n' +
        '}\n' +
        'export function f(x: bigint): bigint {\n' +
        '  const ks: ReadonlyArray<bigint> = [1n, 4n, 9n];\n' +
        '  const m = new Map<bigint, bigint>();\n' +
        '  m.set(1n, 2n);\n' +
        '  if (x !== 3n) {\n' +
        '    put(m, 20n, x);\n' +
        '  }\n' +
        '  for (const k of ks) {\n' +
        '    put(m, k + 10n, k);\n' +
        '  }\n' +
        '  const y = fill(m, ks, x);\n' +
        '  return y * 1000n + (m.get(1n) ?? 5n) * 100n + (m.get(9n) ?? 0n) * 10n + (m.get(20n) ?? 7n) + (m.get(14n) ?? 0n);\n' +
        '}\n',
      refused: false,
    },
    {
      // A branch may not read an alias of a map that a call there changes.
      source:
        'function put(m: Map<bigint, bigint>, x: bigint): void { m.set(x, 1n); }\n' +
        'export function f(x: bigint): bigint {\n' +
        '  const m = new Map<bigint, bigint>();\n' +
        '  const n = m;\n' +
        '  if (x > 0n) {\n' +
        '    put(m, x);\n' +
        '  }\n' +
        '  return n.get(x) ?? 0n;\n' +
        '}\n',
      refused: true,
    },
    {
      // A borrow reads its map and computes what it stores (issue #334).
      source:
        'interface Shelf { readonly kind: "shelf"; readonly id: bigint; }\n' +
        'interface Outside { readonly kind: "outside"; }\n' +
        'type Place = Shelf | Outside;\n' +
        'function post(m: Map<bigint, bigint>, p: Place, delta: bigint): void {\n' +
        '  if (p.kind === "shelf") {\n' +
        '    const next = (m.get(p.id) ?? 0n) + delta;\n' +
        '    m.set(p.id, next > 10n ? 10n : next);\n' +
        '  }\n' +
        '}\n' +
        'export function f(x: bigint): bigint {\n' +
        '  const m = new Map<bigint, bigint>();\n' +
        '  const a: Place = { kind: "shelf", id: 1n };\n' +
        '  const b: Place = { kind: "outside" };\n' +
        '  post(m, a, x);\n' +
        '  post(m, b, x);\n' +
        '  post(m, a, -x * 2n);\n' +
        '  return m.get(1n) ?? 99n;\n' +
        '}\n',
      refused: false,
    },
    {
      // Early returns of a value, with and without braces.
      source:
        'function bump(m: Map<bigint, bigint>, x: bigint): bigint {\n' +
        '  m.set(1n, x);\n' +
        '  if (x < 0n) {\n' +
        '    m.delete(2n);\n' +
        '    return 99n;\n' +
        '  }\n' +
        '  if (m.has(x)) return x * 2n;\n' +
        '  m.set(x, 9n);\n' +
        '  return x;\n' +
        '}\n' +
        'export function f(x: bigint): bigint {\n' +
        '  const m = new Map<bigint, bigint>();\n' +
        '  m.set(2n, 6n);\n' +
        '  m.set(4n, 5n);\n' +
        '  const y = bump(m, x);\n' +
        '  return y * 1000n + (m.get(1n) ?? 0n) * 100n + (m.get(2n) ?? 0n) * 10n + (m.get(x) ?? 0n);\n' +
        '}\n',
      refused: false,
    },
    {
      // A loop in a borrow may break and continue.
      source:
        'function fill(m: Map<bigint, bigint>, ks: ReadonlyArray<bigint>, x: bigint): void {\n' +
        '  for (const k of ks) {\n' +
        '    if (k === x) {\n' +
        '      continue;\n' +
        '    }\n' +
        '    if (m.has(k)) {\n' +
        '      m.delete(k);\n' +
        '      break;\n' +
        '    }\n' +
        '    m.set(k, x);\n' +
        '  }\n' +
        '}\n' +
        'export function f(x: bigint): bigint {\n' +
        '  const m = new Map<bigint, bigint>();\n' +
        '  m.set(4n, 1n);\n' +
        '  const ks: ReadonlyArray<bigint> = [3n, 0n, 4n, 17n];\n' +
        '  fill(m, ks, x);\n' +
        '  return (m.get(3n) ?? 50n) * 10000n + (m.get(0n) ?? 50n) * 100n + (m.has(4n) ? 1n : 0n) * 10n + (m.has(17n) ? 1n : 0n);\n' +
        '}\n',
      refused: false,
    },
    {
      // The final loop of a void borrow may return.
      source:
        'function fill(m: Map<bigint, bigint>, ks: ReadonlyArray<bigint>): void {\n' +
        '  for (const k of ks) {\n' +
        '    if (k === 0n) {\n' +
        '      return;\n' +
        '    }\n' +
        '    m.set(k, 1n);\n' +
        '  }\n' +
        '}\n' +
        'export function f(x: bigint): bigint {\n' +
        '  const m = new Map<bigint, bigint>();\n' +
        '  const ks: ReadonlyArray<bigint> = [1n, x, 3n];\n' +
        '  fill(m, ks);\n' +
        '  return (m.get(1n) ?? 0n) + (m.get(3n) ?? 0n) * 10n;\n' +
        '}\n',
      refused: false,
    },
    {
      // A loop that other statements follow may not return.
      source:
        'function fill(m: Map<bigint, bigint>, ks: ReadonlyArray<bigint>): void {\n' +
        '  for (const k of ks) {\n' +
        '    if (k === 0n) {\n' +
        '      return;\n' +
        '    }\n' +
        '    m.set(k, 1n);\n' +
        '  }\n' +
        '  m.delete(9n);\n' +
        '}\n' +
        'export function f(x: bigint): bigint {\n' +
        '  const m = new Map<bigint, bigint>();\n' +
        '  const ks: ReadonlyArray<bigint> = [1n, x];\n' +
        '  fill(m, ks);\n' +
        '  return m.get(1n) ?? 0n;\n' +
        '}\n',
      refused: true,
    },
  ];
  const inputs = [-9n, 0n, 3n, 4n, 17n];
  const run = spawnSync(tolean, ['interpret'], {
    input: JSON.stringify({ programs: cases.map(({ source }) => ({
      source, calls: inputs.map(x => ({ function: 'f', args: [encode(x)] })),
    })) }),
    encoding: 'utf8',
  });
  expect(run.status, run.stderr).toBe(0);
  const results = (JSON.parse(run.stdout) as { programs: Array<Interpreted> }).programs;
  const dir = mkdtempSync(join(tmpdir(), 'tolean-map-borrow-control-'));
  for (const [i, { source, refused }] of cases.entries()) {
    const lean = results[i];
    expect(lean?.parsed, source).toBe(true);
    if (!lean?.parsed) continue;
    const path = join(dir, `case${i}.mjs`);
    writeFileSync(path, ts.transpileModule(source, {
      compilerOptions: { target: ts.ScriptTarget.ESNext, module: ts.ModuleKind.ESNext },
    }).outputText);
    const mod = (await import(pathToFileURL(path).href)) as { f: (x: bigint) => bigint };
    for (const [j, x] of inputs.entries()) {
      const got = lean.results[j] ?? null;
      if (refused) {
        expect(got, source).toBeNull();
        continue;
      }
      let actual: NodeResult;
      try {
        actual = { returns: mod.f(x) };
      } catch (thrown) {
        actual = { throws: String(thrown), thrown };
      }
      if ('returns' in actual) expect(got && 'value' in got ? got.value : got, source).toEqual(encode(actual.returns));
      else expect(got && 'throws' in got ? canonical(got.throws) : got, source).toBe(shownThrow(actual.thrown));
    }
  }
});

// A borrow that returns a value may only initialize a `const` or `let`
// whose caller owns the map.
test('map calls preserve the boundary between readonly inputs and pending borrows', async () => {
  const change = 'function change(m: Map<bigint, bigint>): boolean { m.set(1n, 2n); return true; }\n';
  const cases = [
    {
      source: change + 'export function f(): boolean { const m = new Map<bigint, bigint>(); ' +
        'const done = change(m); return m.has(1n); }',
      refused: false,
    },
    {
      source: 'function bump(m: Map<bigint, bigint>, k: bigint): bigint { m.set(k, 1n); return k + 1n; }\n' +
        'export function f(): boolean { const m = new Map<bigint, bigint>(); ' +
        'const n = bump(m, 1n); return n === 2n && m.has(1n); }',
      refused: false,
    },
    {
      source: change + 'export function f(): boolean { const m = new Map<bigint, bigint>(); ' +
        'return change(m) && m.has(1n); }',
      refused: true,
    },
    {
      source: change + 'export function f(): boolean { const m = new Map<bigint, bigint>(); const alias = m; ' +
        'const done = change(m); return alias.has(1n); }',
      refused: true,
    },
    {
      source: change + 'export function f(): boolean { const m = new Map<bigint, bigint>(); const box = { m }; ' +
        'const done = change(m); return box.m.has(1n); }',
      refused: true,
    },
    {
      source: 'function change(m: Map<bigint, bigint>, other: ReadonlyMap<bigint, bigint>): boolean { ' +
        'm.set(1n, 2n); return other.has(1n); }\n' +
        'export function f(): boolean { const m = new Map<bigint, bigint>(); return change(m, m); }',
      refused: true,
    },
    {
      source: 'function read(m: ReadonlyMap<bigint, bigint>): boolean { return m.has(1n); }\n' +
        'export function f(): boolean { const m = new Map<bigint, bigint>([[1n, 2n]]); return read(m); }',
      refused: false,
    },
  ];
  const input = { programs: cases.map(({ source }) => ({ source, calls: [{ function: 'f', args: [] }] })) };
  const run = spawnSync(tolean, ['interpret'], { input: JSON.stringify(input), encoding: 'utf8' });
  expect(run.status, run.stderr).toBe(0);
  const results = (JSON.parse(run.stdout) as { programs: Array<Interpreted> }).programs;
  const dir = mkdtempSync(join(tmpdir(), 'tolean-map-calls-'));
  for (const [i, { source, refused }] of cases.entries()) {
    const lean = results[i];
    expect(lean?.parsed, source).toBe(true);
    const path = join(dir, `case${i}.mjs`);
    writeFileSync(path, ts.transpileModule(source, {
      compilerOptions: { target: ts.ScriptTarget.ESNext, module: ts.ModuleKind.ESNext },
    }).outputText);
    const mod = (await import(pathToFileURL(path).href)) as { f: () => boolean };
    expect(mod.f(), source).toBe(true);
    if (lean === undefined || !lean.parsed) continue;
    if (refused) {
      expect(lean.results[0] ?? null, source).toBeNull();
    } else {
      expect(lean.results[0]?.value, source).toEqual(encode(mod.f()));
    }
  }
});

// A map or a set compares number keys with SameValueZero, not `===`: `NaN` is
// the same key as `NaN`, and `0` the same as `-0`. A new key `-0` is stored as
// `0`, which a loop over the keys shows. The random programs rarely build these
// cases, so each one is here, and the interpreter must agree with Node on it.
test('the interpreter compares number keys of a map or a set with SameValueZero', async () => {
  const fn = (ret: string, body: string) => `export function f(b: boolean): ${ret} { ${body} }`;
  const sources = [
    fn('number', 'const s = new Set<number>(); s.add(NaN); s.add(NaN); return s.size;'),
    fn('boolean', 'const s = new Set<number>([NaN]); return s.has(NaN);'),
    fn('number', 'const s = new Set<number>([0, -0]); return s.size;'),
    fn('boolean', 'const s = new Set<number>(); s.add(-0); return s.has(0);'),
    fn('number', 'const s = new Set<number>(); s.add(-0); let x = 1; for (const e of s) { x = e; } return x;'),
    fn('number', 'const s = new Set<number>([NaN, 1]); s.delete(NaN); return s.size;'),
    fn('bigint', 'const m = new Map<number, bigint>(); m.set(NaN, 1n); m.set(NaN, 2n); return m.get(NaN) ?? 0n;'),
    fn('bigint', 'const m = new Map<number, bigint>(); m.set(0, 1n); m.set(-0, 2n); return m.get(0) ?? 0n;'),
    fn('number', 'const m = new Map<number, bigint>([[-0, 1n]]); let x = 1; for (const e of m) { x = e[0]; } return x;'),
    // The entry keeps the key that it has, so a later `set(-0, v)` leaves `0`.
    fn('number', 'const m = new Map<number, bigint>(); m.set(0, 1n); m.set(-0, 2n); let x = 1; for (const e of m) { x = e[0]; } return x;'),
    fn('number', 'const m = new Map<number, bigint>([[NaN, 1n], [2, 2n]]); m.delete(NaN); return m.size;'),
  ];
  const input = { programs: sources.map((source) => ({ source, calls: [{ function: 'f', args: [true] }] })) };
  const run = spawnSync(tolean, ['interpret'], { input: JSON.stringify(input), encoding: 'utf8' });
  expect(run.status, run.stderr).toBe(0);
  const results = (JSON.parse(run.stdout) as { programs: Array<Interpreted> }).programs;
  const dir = mkdtempSync(join(tmpdir(), 'tolean-keys-'));
  for (const [i, source] of sources.entries()) {
    const lean = results[i];
    expect(lean?.accepted, source).toBe(true);
    const path = join(dir, `case${i}.mjs`);
    writeFileSync(path, ts.transpileModule(source, { compilerOptions: { target: ts.ScriptTarget.ESNext, module: ts.ModuleKind.ESNext } }).outputText);
    const mod = (await import(pathToFileURL(path).href)) as { f: (b: boolean) => unknown };
    const value = lean?.results[0]?.value;
    expect(value === undefined ? 'no value' : canonical(value), source).toBe(canonical(encode(mod.f(true))));
  }
});

test('a closure that reads a module constant before a later local shadows it stays refused', async () => {
  // tsc accepts this body, and Node returns the local value. Tolean refuses it,
  // because the output cannot throw a ReferenceError at a read in the dead zone.
  const source = `
const VALUE = 7n;
export function closure(): bigint {
  const read = (): bigint => { return VALUE; };
  const VALUE = 2n;
  return read();
}
`;
  const run = spawnSync(tolean, ['interpret'], {
    input: JSON.stringify({ programs: [{
      source, calls: [{ function: 'closure', args: [] }],
    }] }), encoding: 'utf8',
  });
  expect(run.status, run.stderr).toBe(0);
  const result = (JSON.parse(run.stdout) as { programs: Array<Interpreted> }).programs[0];
  expect(result?.parsed).toBe(true);
  if (!result?.parsed) throw new Error('the closure shadow case did not parse');
  expect(result.accepted).toBe(false);
  expect(result.results).toEqual([null]);
  const dir = mkdtempSync(join(tmpdir(), 'tolean-module-constant-closure-'));
  const path = join(dir, 'main.mjs');
  writeFileSync(path, ts.transpileModule(source, {
    compilerOptions: { target: ts.ScriptTarget.ESNext, module: ts.ModuleKind.ESNext },
  }).outputText);
  const mod = await import(pathToFileURL(path).href) as { closure: () => bigint };
  expect(mod.closure()).toBe(2n);
});

test('multi-line block callbacks agree with Node', async () => {
  const source = readFileSync(new URL('./corpus/parse/accept/scaled.ts', import.meta.url), 'utf8') + `
export function positives(xs: ReadonlyArray<bigint>): ReadonlyArray<bigint> {
  return xs.filter((x) => {
    const positive = x > 0n;
    return positive;
  });
}
export function anyPositive(xs: ReadonlyArray<bigint>): boolean {
  return xs.some((x) => {
    if (x > 0n) {
      return true;
    }
    return false;
  });
}
export function allPositive(xs: ReadonlyArray<bigint>): boolean {
  return xs.every((x) => {
    const positive = x > 0n;
    return positive;
  });
}
export function firstPositive(xs: ReadonlyArray<bigint>): bigint {
  return xs.find((x) => {
    const positive = x > 0n;
    return positive;
  }) ?? -99n;
}
export function nested(xs: ReadonlyArray<bigint>, k: bigint): ReadonlyArray<ReadonlyArray<bigint>> {
  return xs.map((x) => {
    const row = xs.filter((y) => {
      const limit = x + k;
      return y > limit;
    });
    return row.map((y) => {
      const product = x * y;
      return product + k;
    });
  });
}
export function loopReturns(xs: ReadonlyArray<bigint>, k: bigint): ReadonlyArray<bigint> {
  return xs.map((x) => {
    if (x < 0n) {
      return -x;
    }
    let total = 0n;
    for (const n of [x, k]) {
      if (n === 0n) {
        continue;
      }
      total += n;
      if (total > 10n) {
        return total;
      }
    }
    return total + 1n;
  });
}
export function someStops(xs: ReadonlyArray<bigint>): boolean {
  return xs.some((x) => {
    const quotient = 10n / x;
    return quotient > 0n;
  });
}
export function everyStops(xs: ReadonlyArray<bigint>): boolean {
  return xs.every((x) => {
    const quotient = 10n / x;
    return quotient > 0n;
  });
}
export function findStops(xs: ReadonlyArray<bigint>): bigint {
  return xs.find((x) => {
    const quotient = 10n / x;
    return quotient > 0n;
  }) ?? -99n;
}
`;
  const arrays = [
    [], [0n], [-3n, -1n], [1n, 2n], [-2n, 0n, 3n, 3n],
    ...fc.sample(fc.array(fc.bigInt({ min: -12n, max: 12n }), { maxLength: 6 }), { seed, numRuns: 25 }),
  ];
  const calls = arrays.flatMap(xs => [
    ...['positives', 'anyPositive', 'allPositive', 'firstPositive'].map(name => ({
      function: name, args: [xs] as Array<unknown>,
    })),
    ...[-2n, 0n, 3n].flatMap(k => ['scaled', 'nested', 'loopReturns'].map(name => ({
      function: name, args: [xs, k] as Array<unknown>,
    }))),
  ]);
  // A zero after the decisive element would throw if the method failed to stop.
  calls.push(
    { function: 'someStops', args: [[1n, 0n]] },
    { function: 'everyStops', args: [[-1n, 0n]] },
    { function: 'findStops', args: [[1n, 0n]] },
  );
  const run = spawnSync(tolean, ['interpret'], {
    input: JSON.stringify({ programs: [{
      files: [], source, calls: calls.map(c => ({ function: c.function, args: c.args.map(encode) })),
    }] }),
    encoding: 'utf8',
    timeout: 30_000,
  });
  expect(run.error, run.stderr).toBeUndefined();
  expect(run.status, run.stderr).toBe(0);
  const result = (JSON.parse(run.stdout) as { programs: Array<Interpreted> }).programs[0];
  expect(result?.parsed).toBe(true);
  if (!result?.parsed) throw new Error('the block callback program did not parse');
  // The suite includes loops, which still need a callback loop proof before
  // the translator can accept this module.
  expect(result.accepted).toBe(false);
  const dir = mkdtempSync(join(tmpdir(), 'tolean-block-callbacks-'));
  try {
    const path = join(dir, 'main.mjs');
    writeFileSync(path, ts.transpileModule(source, {
      compilerOptions: { target: ts.ScriptTarget.ESNext, module: ts.ModuleKind.ESNext },
    }).outputText);
    const mod = await import(pathToFileURL(path).href) as Record<string, (...args: Array<unknown>) => unknown>;
    for (const [i, c] of calls.entries()) {
      expect(result.results[i], `${c.function}(${c.args.map(String).join(', ')})`)
        .toEqual({ value: encode(mod[c.function]!(...c.args)) });
    }
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
});

test.each([
  ['captured assignment',
    'let seen = 0n; return xs.map(x => { seen = x; return x; });',
    'a callback may not change captured variables'],
  ['loop',
    'return xs.map(x => { let y = 0n; while (y < x) { y += 1n; } return y; });',
    'a loop in a callback branch that continues is not supported'],
  ['no return',
    'return xs.map(x => { const y = x + 1n; });',
    'a block callback must return a value'],
  ['continued branch declaration',
    'return xs.map(x => { let y = x; if (x < 0n) { const z = -x; y = z; } return y; });',
    'a declaration in a callback branch that continues is not supported'],
  ['nested continued branch declaration',
    'return xs.map(x => { let y = x; if (x < 0n) { if (x < -1n) { let z = -x; y = z; } } return y; });',
    'a declaration in a callback branch that continues is not supported'],
  ['const assignment',
    'return xs.map(x => { const y = x; y = 0n; return y; });',
    'a callback may not assign a const'],
  ['unsupported third callback parameter',
    'return xs.map((x, i, all) => { return x; });',
    'does not support this callback parameter count or array pattern'],
])('block callback translation states the remaining boundary: %s', (_name, body, message) => {
  const dir = mkdtempSync(join(tmpdir(), 'tolean-block-callback-boundary-'));
  try {
    const path = join(dir, 'input.ts');
    writeFileSync(path, `export function f(xs: ReadonlyArray<bigint>): ReadonlyArray<bigint> { ${body} }`);
    const run = spawnSync(tolean, ['translate', path, join(dir, 'Refused.lean'), 'Refused'], {
      encoding: 'utf8', timeout: 30_000,
    });
    expect(run.error, run.stderr).toBeUndefined();
    expect(run.status, run.stderr).toBe(1);
    expect(run.stderr).toContain(message);
    if (_name.includes('declaration')) {
      expect(run.stderr).not.toContain('only parameters and locals may be referenced');
    }
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
});

test('translated block callback values agree with Node', async () => {
  const source = readFileSync(new URL('./corpus/translate/accept/scaled.ts', import.meta.url), 'utf8') +
    ['blockCallbacks', 'blockCallbacksNested', 'blockCallbacksAssignments',
      'blockCallbacksSearch', 'blockCallbacksReduceSort'].map(name =>
      readFileSync(new URL(`./corpus/certify/accept/${name}.ts`, import.meta.url), 'utf8')).join('\n');
  const arrays = [
    [], [0n], [-3n, -1n, 0n, 1n, 3n], [2n, 2n, -2n],
    ...fc.sample(fc.array(fc.bigInt({ min: -12n, max: 12n }), { maxLength: 6 }), { seed, numRuns: 20 }),
  ];
  const calls = arrays.flatMap(xs => [-2n, 0n, 3n].flatMap(k =>
    ['scaled', 'mapped', 'filtered', 'somePositive', 'everyPositive', 'found', 'nested',
      'branched', 'guarded', 'reassigned', 'assignedIf', 'assignedBoth', 'nestedAssignments',
      'guardedPredicate', 'indexed', 'foundIndex', 'foundLast', 'accumulated',
      'sortedCopy', 'sortedNew']
      .map(name => ({ function: name, args: [xs, k] as Array<unknown> }))));
  const dir = mkdtempSync(join(tmpdir(), 'tolean-translated-block-callbacks-'));
  try {
    const path = join(dir, 'input.ts');
    const output = join(dir, 'Translated.lean');
    writeFileSync(path, source);
    const translated = spawnSync(tolean, ['translate', path, output, 'Translated'], {
      encoding: 'utf8', timeout: 30_000,
    });
    expect(translated.error, translated.stderr).toBeUndefined();
    expect(translated.status, translated.stderr).toBe(0);
    const js = join(dir, 'main.mjs');
    writeFileSync(js, ts.transpileModule(source, {
      compilerOptions: { target: ts.ScriptTarget.ESNext, module: ts.ModuleKind.ESNext },
    }).outputText);
    const mod = await import(pathToFileURL(js).href) as Record<string, (...args: Array<unknown>) => unknown>;
    const interpreted = spawnSync(tolean, ['interpret'], {
      input: JSON.stringify({ programs: [{
        files: [], source, calls: calls.map(call => ({
          function: call.function, args: call.args.map(encode),
        })),
      }] }),
      encoding: 'utf8', timeout: 30_000, maxBuffer: 4 * 1024 * 1024,
    });
    expect(interpreted.error, interpreted.stderr).toBeUndefined();
    expect(interpreted.status, interpreted.stderr).toBe(0);
    const result = (JSON.parse(interpreted.stdout) as { programs: Array<Interpreted> }).programs[0];
    expect(result?.parsed).toBe(true);
    if (!result?.parsed) throw new Error('the all-method block callback fixture did not parse');
    expect(result.accepted).toBe(true);
    for (const [i, call] of calls.entries()) {
      expect(result.results[i], call.function).toEqual({
        value: encode(mod[call.function]!(...call.args)),
      });
    }
    const leanValue = (value: unknown): string => {
      if (Array.isArray(value)) return `[${value.map(leanValue).join(', ')}]`;
      if (typeof value === 'bigint') return `(${value})`;
      if (typeof value === 'boolean') return String(value);
      if (typeof value === 'number') return `(Float.ofBits ${bitsOf(value)})`;
      throw new Error(`no Lean literal for ${String(value)}`);
    };
    const checks = calls.map(call => {
      const args = call.args.map(leanValue).join(' ');
      const expected = leanValue(mod[call.function]!(...call.args));
      return `#eval (Translated.${call.function} (N := Float) ${args} == ${expected})`;
    });
    writeFileSync(output, 'import tolean.TypeScript.Interpret\n' +
      readFileSync(output, 'utf8') + '\n' + checks.join('\n') + '\n');
    const evaluated = spawnSync('lake', ['env', 'lean', output], {
      cwd: root, encoding: 'utf8', timeout: 180_000, maxBuffer: 4 * 1024 * 1024,
    });
    expect(evaluated.error, evaluated.stdout + evaluated.stderr).toBeUndefined();
    expect(evaluated.status, evaluated.stdout + evaluated.stderr).toBe(0);
    expect(evaluated.stdout.trim().split('\n')).toEqual(calls.map(() => 'true'));
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
}, 200_000);

test('callbacks with tuple patterns agree with Node', async () => {
  // `every` is here, not in the fixture, because its certificate fails (#446).
  const source = readFileSync(new URL('./corpus/translate/accept/callbackTuplePattern.ts', import.meta.url), 'utf8') +
    'export function allPositive(entries: ReadonlyArray<[string, bigint]>): boolean {\n' +
    '  return entries.every(([k, v]) => k !== \'\' && v > 0n);\n' +
    '}\n';
  const pair = fc.tuple(fc.constantFrom('', 'a', 'b'), fc.bigInt({ min: -3n, max: 3n }));
  const triple = fc.tuple(fc.constantFrom('', 'a', 'b'), fc.bigInt({ min: -3n, max: 3n }), fc.boolean());
  const pairs = fc.sample(fc.array(pair, { maxLength: 4 }), { seed, numRuns: 20 });
  const triples = fc.sample(fc.array(triple, { maxLength: 4 }), { seed, numRuns: 20 });
  const calls = [
    ...pairs.map(xs => ({ function: 'labels', args: [xs] as Array<unknown> })),
    ...pairs.map(xs => ({ function: 'large', args: [xs, 0n] })),
    ...pairs.map(xs => ({ function: 'valueOf', args: [xs, 'a'] })),
    ...triples.map(xs => ({ function: 'anyNamed', args: [xs, 'b'] })),
    ...pairs.map(xs => ({ function: 'allPositive', args: [xs] })),
    ...pairs.map(xs => ({ function: 'total', args: [xs] })),
    ...pairs.map(xs => ({ function: 'positions', args: [xs, 'b'] })),
  ];
  const run = spawnSync(tolean, ['interpret'], {
    input: JSON.stringify({ programs: [{ files: [], source, calls: calls.map(c => ({
      function: c.function, args: c.args.map(encode),
    })) }] }),
    encoding: 'utf8',
  });
  expect(run.status, run.stderr).toBe(0);
  const result = (JSON.parse(run.stdout) as { programs: Array<Interpreted> }).programs[0];
  expect(result?.parsed).toBe(true);
  if (!result?.parsed) return;
  expect(result.accepted).toBe(true);
  const dir = mkdtempSync(join(tmpdir(), 'tolean-tuple-callbacks-'));
  const js = ts.transpileModule(source, {
    compilerOptions: { target: ts.ScriptTarget.ESNext, module: ts.ModuleKind.ESNext },
  }).outputText;
  writeFileSync(join(dir, 'main.mjs'), js);
  const mod = await import(pathToFileURL(join(dir, 'main.mjs')).href) as Record<string, (...x: Array<unknown>) => unknown>;
  for (const [i, c] of calls.entries()) {
    expect(result.results[i], c.function).toEqual({ value: encode(mod[c.function]!(...c.args)) });
  }
});

test('a local function reads the binding of its own scope, as in Node (#476)', async () => {
  const source = readFileSync(new URL('./corpus/interpret/closureScope.ts', import.meta.url), 'utf8');
  const xs = [9n];
  const calls: Array<{ function: string, args: Array<unknown> }> = [
    { function: 'block', args: [] },
    { function: 'arrow', args: [] },
    { function: 'callbackParameter', args: [xs] },
    { function: 'loop', args: [xs] },
    { function: 'callbackLocal', args: [xs] },
    { function: 'nested', args: [] },
    { function: 'sibling', args: [] },
    { function: 'moduleConstant', args: [xs] },
    { function: 'conditional', args: [true] },
    { function: 'reassigned', args: [] },
    { function: 'laterDeclaration', args: [] },
  ];
  const run = spawnSync(tolean, ['interpret'], {
    input: JSON.stringify({ programs: [{ source, calls: calls.map((c) => ({ ...c, args: c.args.map(encode) })) }] }),
    encoding: 'utf8',
  });
  expect(run.status, run.stderr).toBe(0);
  const result = (JSON.parse(run.stdout) as { programs: Array<Interpreted> }).programs[0];
  if (!result?.parsed) throw new Error('the closure scope cases did not parse');
  // The translator refuses each function whose local function would find a
  // name in another scope.
  expect(result.accepted).toBe(false);
  const dir = mkdtempSync(join(tmpdir(), 'tolean-closure-scope-'));
  const path = join(dir, 'main.mjs');
  writeFileSync(path, ts.transpileModule(source, {
    compilerOptions: { target: ts.ScriptTarget.ESNext, module: ts.ModuleKind.ESNext },
  }).outputText);
  const mod = await import(pathToFileURL(path).href) as Record<string, (...args: Array<unknown>) => unknown>;
  for (const [i, call] of calls.entries()) {
    const r = result.results[i];
    const value = r && 'value' in r ? r.value : undefined;
    // In `sibling`, the caller's frame leaves out the name that the local
    // function reads, so the interpreter gives no value.
    if (call.function === 'sibling') {
      expect(value, call.function).toBeUndefined();
      continue;
    }
    expect(value === undefined ? 'no value' : canonical(value), call.function)
      .toBe(canonical(encode(mod[call.function]!(...call.args))));
  }
  rmSync(dir, { recursive: true, force: true });
});
