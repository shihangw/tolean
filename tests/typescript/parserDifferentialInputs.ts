import { spawnSync } from 'node:child_process';
import { mkdirSync, readdirSync, writeFileSync } from 'node:fs';
import { join, resolve } from 'node:path';
import { fileURLToPath } from 'node:url';

import { Gen } from './gen.ts';

export const callbackProbeRefusalCases = [
  ['plus', 'function f() { x < (() => { let x: Box<T>\n+1; }); }'],
  ['minus', 'function f() { x < (() => { let x: Box<T>\n-1; }); }'],
  ['binary operand', 'function f() { x < (() => { let x: Box<T>\n+1 * 2; }); }'],
  ['local function brace', 'function f() { x < (() => { function g(): Box<T> {} }); }'],
  ['callback after ASI', 'function f() { x < y\nconst g = h(() => { return 1; }); }'],
  ['let arrow after ASI', 'function f() { x < y\nlet g = () => { return 1; }; }'],
  ['bare parameter after ASI', 'function f() { x < y\nconst g = n => { return n; }; }'],
  ['binding parameter after ASI', 'function f() { x < y\nconst g = ([n]) => { return n; }; }'],
  ['annotated variable after ASI', 'function f() { x < y\nconst g: unknown = () => { return 1; }; }'],
  ['callback inside local arrow', 'function f() { x < y\nconst g = () => { h(() => { return 1; }); }; }'],
] as const;

export const callbackRoundTripCases = [
  ['array boundary', 'function f() { let x: Box<T>; [1]; }'],
  ['parenthesis boundary', 'function f() { let x: Box<T>; (1); }'],
  ['comparison before local arrow', 'function f() { x < y\nconst g = () => {}; }'],
  ['typed local arrow after ASI', 'function f() { x < y\nconst g = (n: number,): number => { return n; }; }'],
  ['nested local arrow after ASI', 'function f() { x < y\nconst g = () => { const h = () => {}; }; }'],
  ['local arrow in branch after ASI', 'function f() { if (true) { x < y\nconst g = () => {}; } }'],
  ['local arrow in loop after ASI', 'function f() { while (true) { x < y\nconst g = () => {}; } }'],
  ['local arrow in switch after ASI', 'function f() { switch (x) { case 0: x < y\nconst g = () => {}; } }'],
  ['callback after local declaration boundary', 'function f() { x < y\nconst g = () => {}; h(() => { return 1; }); }'],
  ['callback after plus stop', 'function f() { x < 0 + (() => { return 1; }); }'],
  ['callback after logical stop', 'function f() { x < 0 && (() => { return 1; }); }'],
] as const;

/** The comparison and generic-call shapes from the original callback audit. */
export function parserShapes(): Array<{ name: string; source: string }> {
  const result: Array<{ name: string; source: string }> = [];
  const bodies = [
    'b', 'b > c', 'b > (c)', 'b > [c]', 'b > c > d', 'b > c < d',
    'b < c', 'b < c > (d)', '(b > c)', '[b > c]', '[(b > c)]',
    '({ k: b > c })', 'b[(c > d)]', 'b[c > (d)]', '() => b > c',
    '() => { return b > c; }', '() => { let x: Box<T>\n+1; }',
    '() => { function g(): Box<T> {} }',
  ];
  for (const body of bodies) {
    const groups = [
      body, `(${body})`, `[${body}]`, `((${body}))`, `[(${body})]`,
      `([${body}])`, `({ k: ${body} })`, `() => (${body})`,
    ];
    for (const group of groups) {
      for (const suffix of ['', ' > (x)', ' > x', ' < x', ' < x < y', ' > (x) < y', ', d > (x)']) {
        result.push({
          name: `comparison-${result.length}.ts`,
          source: `function f() { a < ${group}${suffix}; }\n`,
        });
      }
    }
  }
  for (const type of [
    'T', '(T)', '((T))', '[T]', '[(T)]', '{ k: T }', 'Box<T>',
    '(Box<T>)', '[Box<T>]', '{ k: Box<T> }', '() => T', '(x: T) => U',
  ]) {
    for (const suffix of ['', '(y)', ' < y', ' > y', ', z']) {
      result.push({
        name: `generic-${result.length}.ts`,
        source: `function g() { f<${type}>(x)${suffix}; }\n`,
      });
    }
  }
  for (const expression of [
    'a < (b > c)', 'f<(T)>(x)', 'a < ((b > c))', 'a < [(b > c)]',
    'a < b < c < d', 'a < b > c < d', 'x < (() => {}) > (z)', 'f<() => Box<T>>(x)',
  ]) {
    result.push({
      name: `explicit-${result.length}.ts`,
      source: `function f() { ${expression}; }\n`,
    });
  }
  return result;
}

/** Write a manifest for both parser worktrees. The output directory must be empty. */
export function prepareParserDifferential(directory: string): void {
  mkdirSync(directory, { recursive: true });
  if (readdirSync(directory).length !== 0) throw new Error('the output directory must be empty');
  const root = fileURLToPath(new URL('../../', import.meta.url));
  const tracked = spawnSync('git', [
    '-C', root, 'ls-files', '-z', '--', '*.ts', '*.tsx', '*.mts', '*.cts',
  ], { encoding: 'utf8' });
  if (tracked.error !== undefined) throw tracked.error;
  if (tracked.status !== 0) throw new Error(tracked.stderr);
  const paths = tracked.stdout.split('\0').filter(Boolean).map((path) => join(root, path));
  const corpusCount = paths.length;
  function add(name: string, source: string): void {
    const path = resolve(directory, name);
    writeFileSync(path, source);
    paths.push(path);
  }
  for (let seed = 1; seed <= 1000; seed++) add(`seed-${seed}.ts`, new Gen(seed).program());
  const shapes = parserShapes();
  for (const shape of shapes) add(shape.name, shape.source);
  const regressions = [...callbackProbeRefusalCases, ...callbackRoundTripCases];
  for (const [name, source] of regressions) add(`regression-${name.replaceAll(' ', '-')}.ts`, source);
  writeFileSync(join(directory, 'manifest'), paths.join('\n') + '\n');
  console.log(JSON.stringify({
    corpus: corpusCount, seeds: 1000, shapes: shapes.length, regressions: regressions.length,
    invocations: paths.length * 2,
  }));
}

if (process.argv[1] !== undefined && resolve(process.argv[1]) === fileURLToPath(import.meta.url)) {
  const [directory, ...extra] = process.argv.slice(2);
  if (directory === undefined || extra.length !== 0) {
    throw new Error('usage: node parserDifferentialInputs.ts output-directory');
  }
  prepareParserDifferential(directory);
}
