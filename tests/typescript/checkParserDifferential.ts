/**
 * Audit two parser snapshots with TypeScript 6.0.3.
 *
 * Prepare the corpus, seeds, shapes, and shared round-trip regressions with:
 *   node parserDifferentialInputs.ts output-directory
 * Run parserDifferential.lean from each worktree on output-directory/manifest:
 *   lake env lean --run /path/to/parserDifferential.lean output-directory/manifest
 * Then audit the two JSONL outputs:
 *   node checkParserDifferential.ts main.jsonl branch.jsonl audit.json
 *
 * Each snapshot must contain every invocation, not only the differences.
 * The manifest can combine the corpus, seeded programs, generated shapes,
 * and regressions. Older snapshots without source text read their input
 * files again, so keep those inputs unchanged.
 */
import { readFileSync, writeFileSync } from 'node:fs';
import { resolve } from 'node:path';
import { fileURLToPath } from 'node:url';
import ts from 'typescript';

import { tscAst } from './tscAst.ts';

export type ParserSnapshot = {
  path: string;
  target: string;
  source?: string;
  result: { status: 'ok'; tree: string } | { status: 'error'; message: string };
};

function key(item: ParserSnapshot): string {
  return JSON.stringify([item.path, item.target]);
}

function index(items: ParserSnapshot[]): Map<string, ParserSnapshot> {
  const result = new Map<string, ParserSnapshot>();
  for (const item of items) {
    if (result.has(key(item))) throw new Error(`duplicate invocation: ${key(item)}`);
    if (item.result.status !== 'ok' && item.result.status !== 'error') {
      throw new Error(`invalid parser status: ${key(item)}`);
    }
    if (item.result.status === 'ok' && typeof item.result.tree !== 'string') {
      throw new Error(`missing parser tree: ${key(item)}`);
    }
    result.set(key(item), item);
  }
  return result;
}

export function auditParserSnapshots(baseline: ParserSnapshot[], current: ParserSnapshot[]) {
  if (ts.version !== '6.0.3') throw new Error(`expected TypeScript 6.0.3, found ${ts.version}`);
  if (baseline.length === 0) throw new Error('the parser snapshots are empty');
  const old = index(baseline);
  const now = index(current);
  if (old.size !== now.size || [...old.keys()].some((id) => !now.has(id))) {
    throw new Error('the parser snapshots cover different invocations');
  }
  const failures: Array<{ path: string; target: string; reason: string }> = [];
  const results = [];
  let unchanged = 0;
  let sourceFilesRead = 0;
  for (const item of current) {
    const previous = old.get(key(item))!;
    const fail = (reason: string) => failures.push({ path: item.path, target: item.target, reason });
    if (previous.source !== undefined && item.source !== undefined && previous.source !== item.source) {
      throw new Error(`the source changed between snapshots: ${key(item)}`);
    }
    if (previous.result.status === 'ok') {
      if (item.result.status !== 'ok') fail('a successful main parse is now refused');
      else if (previous.result.tree !== item.result.tree) fail('a successful main parse changed structure');
      else unchanged++;
      continue;
    }
    if (item.result.status !== 'ok') continue;
    const target = ts.ScriptTarget[item.target as keyof typeof ts.ScriptTarget];
    if (typeof target !== 'number') throw new Error(`unknown TypeScript target: ${item.target}`);
    if (item.source === undefined) sourceFilesRead++;
    const source = item.source ?? readFileSync(item.path, 'utf8');
    if (previous.source !== undefined && previous.source !== source) {
      throw new Error(`the archived input changed: ${key(item)}`);
    }
    const tree = ts.createSourceFile(item.path, source, target, true, ts.ScriptKind.TS);
    const diagnostics = (tree as unknown as { parseDiagnostics: ts.Diagnostic[] }).parseDiagnostics.map((d) => ({
      start: d.start,
      length: d.length,
      message: ts.flattenDiagnosticMessageText(d.messageText, '\n'),
    }));
    const typedExpressions: Array<{
      kind: string; expression: string; typeArguments: string[]; arguments?: string[];
    }> = [];
    function visit(node: ts.Node): void {
      if ((ts.isCallExpression(node) || ts.isTaggedTemplateExpression(node) ||
          ts.isExpressionWithTypeArguments(node)) && node.typeArguments !== undefined) {
        typedExpressions.push({
          kind: ts.SyntaxKind[node.kind],
          expression: (ts.isTaggedTemplateExpression(node) ? node.tag : node.expression).getText(tree),
          typeArguments: node.typeArguments.map((arg) => arg.getText(tree)),
          arguments: ts.isCallExpression(node) ? node.arguments.map((arg) => arg.getText(tree)) : undefined,
        });
      }
      ts.forEachChild(node, visit);
    }
    visit(tree);
    const reference = tscAst(item.path, source, target, true);
    const matches = reference.kind === 'tree' && reference.sexp === item.result.tree;
    if (diagnostics.length !== 0) fail(`tsc syntax diagnostics: ${diagnostics.map((d) => d.message).join('; ')}`);
    else if (reference.kind === 'refused') fail(`the reference cannot compare this tree: ${reference.reason}`);
    else if (!matches) fail('the newly accepted tree differs from TypeScript');
    results.push({
      path: item.path, target: item.target, source, diagnostics, typedExpressions, matches,
      actual: item.result.tree, reference,
    });
  }
  return {
    summary: {
      version: ts.version,
      invocations: current.length,
      unchangedMainAccepts: unchanged,
      newlyAccepted: results.length,
      withoutDiagnostics: results.filter((r) => r.diagnostics.length === 0).length,
      withDiagnostics: results.filter((r) => r.diagnostics.length !== 0).length,
      matchingStructures: results.filter((r) => r.matches).length,
      sourceFilesRead,
      failures: failures.length,
    },
    failures,
    results,
  };
}

function readSnapshot(path: string): ParserSnapshot[] {
  return readFileSync(path, 'utf8').split('\n').filter((line) => line.trim() !== '')
    .map((line) => JSON.parse(line) as ParserSnapshot);
}

if (process.argv[1] !== undefined && resolve(process.argv[1]) === fileURLToPath(import.meta.url)) {
  const [baseline, current, report, ...extra] = process.argv.slice(2);
  if (baseline === undefined || current === undefined || report === undefined || extra.length !== 0) {
    throw new Error('usage: node checkParserDifferential.ts main.jsonl branch.jsonl audit.json');
  }
  const audit = auditParserSnapshots(readSnapshot(baseline), readSnapshot(current));
  writeFileSync(report, JSON.stringify(audit, null, 2) + '\n');
  console.log(JSON.stringify(audit.summary, null, 2));
  process.exitCode = audit.failures.length === 0 ? 0 : 1;
}
