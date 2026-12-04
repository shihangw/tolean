import { expect, test } from 'vitest';
import ts from 'typescript';

import { auditParserSnapshots, type ParserSnapshot } from './checkParserDifferential.ts';
import { tscAst } from './tscAst.ts';
import { callbackProbeRefusalCases, callbackRoundTripCases, parserShapes } from './parserDifferentialInputs.ts';

test('callback probe controls are diagnostic-free TypeScript', () => {
  for (const [name, source] of [...callbackProbeRefusalCases, ...callbackRoundTripCases]) {
    const tree = ts.createSourceFile(`${name}.ts`, source, ts.ScriptTarget.ES2024, true, ts.ScriptKind.TS);
    expect((tree as unknown as { parseDiagnostics: ts.Diagnostic[] }).parseDiagnostics, name).toEqual([]);
  }
  for (const [name, source] of callbackRoundTripCases) {
    expect(tscAst(`${name}.ts`, source, undefined, true).kind, name).toBe('tree');
  }
});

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

test('the translation audit preserves every main output byte', () => {
  const parsed = invocation('export function f(): bigint { return 1n; }', true);
  const baseline: ParserSnapshot = { ...parsed, translation: { status: 'ok', lean: 'def f := 1\n' } };
  const audit = (current: ParserSnapshot) => auditParserSnapshots([baseline], [current], { translations: true });
  expect(audit(baseline).summary).toMatchObject({ unchangedMainTranslations: 1, failures: 0 });
  expect(audit({ ...baseline, translation: { status: 'ok', lean: 'def f := 1' } }).failures)
    .toContainEqual(expect.objectContaining({ reason: 'a successful main translation changed bytes' }));
  expect(audit({ ...baseline, translation: { status: 'error', message: 'refused' } }).failures)
    .toContainEqual(expect.objectContaining({ reason: 'a successful main translation is now refused' }));
});

test('the translation audit counts new translations separately from new parses', () => {
  const parsed = invocation('export function f(): bigint { return 1n; }', true);
  const baseline: ParserSnapshot = { ...parsed, translation: { status: 'error', message: 'unsupported' } };
  const current: ParserSnapshot = { ...parsed, translation: { status: 'ok', lean: 'def f := 1\n' } };
  expect(auditParserSnapshots([baseline], [current], { translations: true }).summary)
    .toMatchObject({ unchangedMainAccepts: 1, unchangedMainTranslations: 0, newlyTranslated: 1, failures: 0 });
});

test('a newly translated parse still has to match diagnostic-free TypeScript', () => {
  const source = 'function f() { a < (b > (c)); }';
  const baseline: ParserSnapshot = {
    ...invocation(source, false), translation: { status: 'error', message: 'unsupported' },
  };
  const current: ParserSnapshot = {
    ...invocation(source, true), translation: { status: 'ok', lean: 'def f := 0\n' },
  };
  expect(auditParserSnapshots([baseline], [current], { translations: true }).summary)
    .toMatchObject({ newlyTranslated: 1, newlyAccepted: 1, withDiagnostics: 1, failures: 1 });
});

test('the translation audit requires complete results and immutable input text', () => {
  const parsed = invocation('export function f(): bigint { return 1n; }', true);
  const valid: ParserSnapshot = { ...parsed, translation: { status: 'ok', lean: 'def f := 1\n' } };
  const audit = (current: ParserSnapshot) => auditParserSnapshots([valid], [current], { translations: true });
  expect(() => audit(parsed)).toThrow('translation status');
  expect(() => audit({ ...valid, source: undefined })).toThrow('archived source');
  expect(() => audit({ ...valid, source: 'changed' })).toThrow('source changed');
  expect(() => audit({ ...valid, translation: { status: 'ok' } } as ParserSnapshot)).toThrow('translated Lean');
  expect(() => audit({ ...valid, translation: { status: 'error' } } as ParserSnapshot)).toThrow('translation refusal');
  expect(() => audit({ ...valid, result: { status: 'error', message: 'refused' } }))
    .toThrow('translation succeeded after a parser refusal');
});
