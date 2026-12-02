import { spawnSync } from 'node:child_process';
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
  'f < (x: A) => B, C > (x);',
  'f < A extends B ? C : D, E > (x);',
  'f < { [K in keyof A]: A[K] }, B > (x);',
  'f < { [Symbol.iterator](): A }, B > (x);',
])('the speculative type-list parse must recognize TypeScript types outside the subset: %s', (source) => {
  expect(expressionsWithTypeArguments(parse(source))).toHaveLength(1);
});

test.each([
  'f(a < b, c >> d);',
  'f(a < b, c >= d);',
  'f(a < b, c > +d);',
  'f(a < b, c > -d);',
])('TypeScript does not consume a comparison as type arguments: %s', (source) => {
  expect(expressionsWithTypeArguments(parse(source))).toHaveLength(0);
});

test.each([
  'f(a < b, c > (d));',
  'f < A, B > (x);',
])('the interpreter still refuses a call that TypeScript reads with type arguments: %s', (source) => {
  expect(expressionsWithTypeArguments(parse(source))).toHaveLength(1);
  const run = spawnSync(tolean, ['interpret'], {
    input: JSON.stringify({
      programs: [{ source: `export function check() { return ${source} }`, calls: [] }],
    }),
    encoding: 'utf8',
  });
  expect(run.status, run.stderr).toBe(0);
  const result = JSON.parse(run.stdout).programs[0] as { parsed: boolean };
  expect(result.parsed).toBe(false);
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
