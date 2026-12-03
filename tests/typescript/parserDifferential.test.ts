import { expect, test } from 'vitest';

import { auditParserSnapshots, type ParserSnapshot } from './checkParserDifferential.ts';
import { tscAst } from './tscAst.ts';
import { parserShapes } from './parserDifferentialInputs.ts';

test('the shape generator retains all comparison and generic-call controls', () => {
  const shapes = parserShapes();
  expect(shapes).toHaveLength(1076);
  expect(new Set(shapes.map((shape) => shape.name)).size).toBe(1076);
  expect(shapes.filter((shape) => shape.name.startsWith('comparison-'))).toHaveLength(1008);
  expect(shapes.filter((shape) => shape.name.startsWith('generic-'))).toHaveLength(60);
  expect(shapes.filter((shape) => shape.name.startsWith('explicit-'))).toHaveLength(8);
});

function invocation(source: string, accepted: boolean): ParserSnapshot {
  const reference = tscAst('input.ts', source, undefined, true);
  return {
    path: 'input.ts',
    source,
    target: 'ES2024',
    result: accepted
      ? { status: 'ok', tree: reference.kind === 'tree' ? reference.sexp : '(recovered)' }
      : { status: 'error', message: 'unsupported' },
  };
}

test('the differential gate checks a newly accepted block callback against the reference tree', () => {
  const source = 'export function f(xs) { return xs.map((x) => {\nreturn x;\n}); }';
  const result = auditParserSnapshots([invocation(source, false)], [invocation(source, true)]);
  expect(result.summary).toMatchObject({ newlyAccepted: 1, matchingStructures: 1, failures: 0 });
});

test('a diagnosed recovery tree fails the gate even if it contains a generic call', () => {
  const source = 'function f() { a < (b > (c)); }';
  const result = auditParserSnapshots([invocation(source, false)], [invocation(source, true)]);
  expect(result.summary).toMatchObject({ newlyAccepted: 1, withDiagnostics: 1, failures: 1 });
  expect(result.results[0]?.typedExpressions.length).toBeGreaterThan(0);
});

test('a valid source with a different tree fails the gate', () => {
  const source = 'function f() { return 1; }';
  const current = invocation(source, true);
  current.result = { status: 'ok', tree: '(wrong)' };
  expect(auditParserSnapshots([invocation(source, false)], [current]).summary.failures).toBe(1);
});

test('main acceptance and structure must not change', () => {
  const baseline = invocation('function f() { return 1; }', true);
  expect(auditParserSnapshots([baseline], [baseline]).summary.unchangedMainAccepts).toBe(1);
  expect(auditParserSnapshots([baseline], [{ ...baseline, result: { status: 'error', message: 'refused' } }])
    .summary.failures).toBe(1);
  expect(auditParserSnapshots([baseline], [{ ...baseline, result: { status: 'ok', tree: '(wrong)' } }])
    .summary.failures).toBe(1);
});

test('the gate refuses incomplete snapshots and changed sources', () => {
  const baseline = invocation('function f() {}', false);
  expect(() => auditParserSnapshots([baseline], [])).toThrow('different invocations');
  expect(() => auditParserSnapshots([baseline], [{ ...baseline, source: 'function g() {}' }]))
    .toThrow('source changed');
  expect(() => auditParserSnapshots([baseline, baseline], [baseline])).toThrow('duplicate');
  expect(() => auditParserSnapshots([], [])).toThrow('empty');
});
