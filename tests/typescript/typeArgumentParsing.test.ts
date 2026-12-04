import { spawnSync } from 'node:child_process';
import { mkdtempSync, rmSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import { fileURLToPath } from 'node:url';
import { expect, test } from 'vitest';
import ts from 'typescript';

const tolean = process.env.TOLEAN ?? fileURLToPath(new URL('../../.lake/build/bin/tolean', import.meta.url));

function parse(source: string): ts.SourceFile {
  const result = ts.createSourceFile('type-arguments.ts', source, ts.ScriptTarget.ES2024, true, ts.ScriptKind.TS);
  const diagnostics = (result as unknown as { parseDiagnostics: ts.Diagnostic[] }).parseDiagnostics;
  expect(diagnostics.map((d) => ts.flattenDiagnosticMessageText(d.messageText, '\n'))).toEqual([]);
  return result;
}

function expressionsWithTypeArguments(source: ts.SourceFile): ts.Node[] {
  const result: ts.Node[] = [];
  function visit(node: ts.Node): void {
    if ((ts.isCallExpression(node) || ts.isTaggedTemplateExpression(node) ||
        ts.isExpressionWithTypeArguments(node)) && node.typeArguments !== undefined) {
      result.push(node);
    }
    ts.forEachChild(node, visit);
  }
  visit(source);
  return result;
}

test('the ambiguity controls use the recorded TypeScript version', () => {
  expect(ts.version).toBe('6.0.3');
});

test('TypeScript reads the two arguments in f(a < b, c > d) as comparisons', () => {
  const source = parse('f(a < b, c > d);');
  const statement = source.statements[0];
  expect(statement !== undefined && ts.isExpressionStatement(statement)).toBe(true);
  if (statement === undefined || !ts.isExpressionStatement(statement)) return;
  const call = statement.expression;
  expect(ts.isCallExpression(call)).toBe(true);
  if (!ts.isCallExpression(call)) return;
  expect(call.arguments).toHaveLength(2);
  expect(call.arguments.map((arg) => ts.isBinaryExpression(arg) ? arg.operatorToken.kind : undefined))
    .toEqual([ts.SyntaxKind.LessThanToken, ts.SyntaxKind.GreaterThanToken]);
  expect(expressionsWithTypeArguments(source)).toHaveLength(0);
});

test.each([
  ['(x)', true],
  [' `tag`', true],
  [' `tag${x}`', true],
  [' x', false],
  ['\nx', true],
  [' + x', false],
  ['\n+ x', false],
  [' - x', false],
  ['\n- x', false],
  [' <C>x', false],
  ['\n<C>x', false],
  [' << x', true],
  [' <= x', true],
  [' * x', true],
  [' && x', true],
  [' as C', true],
  [' satisfies C', true],
  [' ? x : y', true],
  [';', true],
  [' [x]', false],
  [' import("m")', false],
  [' import.meta', false],
] as const)('TypeScript applies its follow-token test before %j', (suffix, expected) => {
  expect(expressionsWithTypeArguments(parse(`f < A, B >${suffix}`)).length !== 0).toBe(expected);
});

test.each([
  'f(a < b && c > (d));',
  'f(a < b + c > (d));',
  'f(a < b === c > (d));',
])('an allowed following parenthesis cannot repair an invalid type list: %s', (source) => {
  expect(expressionsWithTypeArguments(parse(source))).toHaveLength(0);
});

test.each([
  'f < A<B> > (x);',
  'f<A<B>>(x);',
  'f < A & B, C > (x);',
  'f < -1, B > (x);',
  'f < typeof A, B > (x);',
  'f < (x: A) => B, C > (x);',
  'f < A extends B ? C : D, E > (x);',
  'f < { [K in keyof A]: A[K] }, B > (x);',
  'f < { [Symbol.iterator](): A }, B > (x);',
  'f < { [a + b]: C }, D > (x);',
])('the speculative type-list parse must recognize TypeScript types outside the subset: %s', (source) => {
  expect(expressionsWithTypeArguments(parse(source))).toHaveLength(1);
});

test.each([
  'f(a < b, c >> d);',
  'f(a < b, c >= d);',
  'f(a < b, c >>= d);',
  'f(a < b, c >>> d);',
  'f<T>= d;',
  'f(a < b, c > +d);',
  'f(a < b, c > -d);',
])('TypeScript does not consume a comparison as type arguments: %s', (source) => {
  expect(expressionsWithTypeArguments(parse(source))).toHaveLength(0);
});

test.each([
  'f(a < b, c > (d));',
  'f < A, B > (x);',
  'f < (() => {}) > (x);',
  'f<(T)>(x);',
  'f<((T))>(x);',
  'f<[(T)]>(x);',
  'f<{ k: Box<T> }>(x);',
])('the parser and interpreter still refuse a call that TypeScript reads with type arguments: %s', (source) => {
  expect(expressionsWithTypeArguments(parse(source))).toHaveLength(1);
  const program = `export function check() { return ${source} }`;
  const run = spawnSync(tolean, ['interpret'], {
    input: JSON.stringify({
      programs: [{ source: program, calls: [] }],
    }),
    encoding: 'utf8',
  });
  expect(run.status, run.stderr).toBe(0);
  const result = JSON.parse(run.stdout).programs[0] as { parsed: boolean };
  expect(result.parsed).toBe(false);
  const dir = mkdtempSync(join(tmpdir(), 'tolean-type-argument-control-'));
  try {
    const path = join(dir, 'control.ts');
    writeFileSync(path, program);
    const parsed = spawnSync(tolean, ['parse', '--round-trip', path], { encoding: 'utf8' });
    expect(parsed.status, parsed.stderr).toBe(1);
    expect(parsed.stderr).toContain("tsc may read this '<' as the start of type arguments");
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
});

test.each([
  'f(a < b, c > d);',
  'f(a < b, c > +d);',
  'f(a < b, c > -d);',
  'f(a < b, c >= d);',
  'f(a < b, c >> d);',
  'f(a < b, c >>> d);',
  'a < (b > c);',
  'a < b < c < d;',
])('the parser reads the comparisons that TypeScript reads: %s', (source) => {
  expect(expressionsWithTypeArguments(parse(source))).toHaveLength(0);
  const dir = mkdtempSync(join(tmpdir(), 'tolean-comparison-arguments-'));
  try {
    const path = join(dir, 'comparisons.ts');
    writeFileSync(path, `export function check(f, a, b, c, d) { return ${source} }`);
    const parsed = spawnSync(tolean, ['parse', '--round-trip', path], { encoding: 'utf8' });
    expect(parsed.status, parsed.stderr).toBe(0);
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
});

test.each([
  'a < (b > (c));',
  'a < ((b > (c)));',
  'a < [b > (c)];',
  'a < [(b > (c))];',
  'a < (b > (c)) < d;',
])('the parser refuses diagnosed TypeScript recovery trees: %s', (source) => {
  const tree = ts.createSourceFile('recovery.ts', source, ts.ScriptTarget.ES2024, true, ts.ScriptKind.TS);
  const diagnostics = (tree as unknown as { parseDiagnostics: ts.Diagnostic[] }).parseDiagnostics;
  expect(diagnostics.length).toBeGreaterThan(0);
  expect(expressionsWithTypeArguments(tree).length).toBeGreaterThan(0);
  const dir = mkdtempSync(join(tmpdir(), 'tolean-comparison-arguments-'));
  try {
    const path = join(dir, 'comparisons.ts');
    writeFileSync(path, `export function check(f, a, b, c, d) { return ${source} }`);
    const parsed = spawnSync(tolean, ['parse', '--round-trip', path], { encoding: 'utf8' });
    expect(parsed.status, parsed.stderr).toBe(1);
    expect(parsed.stderr).toContain("tsc may read this '<' as the start of type arguments");
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
});

// TypeScript reads `>` then `=` with a space between them as the end of
// type arguments, so `f<b, c>` would be assigned `d`. Tolean's parser
// refuses it because no expression starts with `=`.
test.each([
  'f(a < b, c > = d);',
  'f<T> = d;',
])('the parser refuses a > and = that TypeScript reads as closing type arguments: %s', (source) => {
  expect(expressionsWithTypeArguments(parse(source))).toHaveLength(1);
  const dir = mkdtempSync(join(tmpdir(), 'tolean-comparison-arguments-'));
  try {
    const path = join(dir, 'spaced.ts');
    writeFileSync(path, `export function check(f, a, b, c, d) { return ${source} }`);
    const parsed = spawnSync(tolean, ['parse', '--round-trip', path], { encoding: 'utf8' });
    expect(parsed.status, parsed.stderr).toBe(1);
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
});

// TypeScript accepts a line break before the token after a closing `>`, so
// it reads `f<b, c>` followed by `d` and reports a missing comma.
test('the parser still refuses a comparison whose closing > is followed by a line break', () => {
  const source = 'f(a < b, c >\nd);';
  const tree = ts.createSourceFile('newline.ts', source, ts.ScriptTarget.ES2024, true, ts.ScriptKind.TS);
  expect(expressionsWithTypeArguments(tree)).toHaveLength(1);
  const diagnostics = (tree as unknown as { parseDiagnostics: ts.Diagnostic[] }).parseDiagnostics;
  expect(diagnostics.map((d) => ts.flattenDiagnosticMessageText(d.messageText, '\n'))).toEqual(["',' expected."]);
  const dir = mkdtempSync(join(tmpdir(), 'tolean-comparison-arguments-'));
  try {
    const path = join(dir, 'newline.ts');
    writeFileSync(path, `export function check() { return ${source} }`);
    const parsed = spawnSync(tolean, ['parse', '--round-trip', path], { encoding: 'utf8' });
    expect(parsed.status, parsed.stderr).toBe(1);
    expect(parsed.stderr).toContain("tsc may read this '<' as the start of type arguments");
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
});

test('Node evaluates the comparison-argument example without erasing either comparison', async () => {
  const source = `
    function f(left: boolean, right: boolean): boolean { return left && right; }
    export function between(a: number, b: number, c: number, d: number): boolean {
      return f(a < b, c > d);
    }`;
  const emitted = ts.transpileModule(source, {
    compilerOptions: { target: ts.ScriptTarget.ES2024, module: ts.ModuleKind.ESNext },
  }).outputText;
  const module = await import(`data:text/javascript,${encodeURIComponent(emitted)}`) as {
    between: (a: number, b: number, c: number, d: number) => boolean;
  };
  const inputs: [number, number, number, number][] = [
    [1, 2, 4, 3], [2, 1, 4, 3], [1, 2, 3, 4],
    [NaN, 2, 4, 3], [-Infinity, Infinity, Infinity, -Infinity],
  ];
  for (const [a, b, c, d] of inputs) {
    expect(module.between(a, b, c, d)).toBe(a < b && c > d);
  }
});
