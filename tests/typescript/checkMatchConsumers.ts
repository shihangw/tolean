/**
 * Restore the 540 receiver/prepass/search/body/depth/guard variants, then
 * check captures, other statements, aliases, helpers and non-callback uses.
 * Run k/60 shards under the bounded certificate gate after `lake build`.
 */
import { spawnSync } from 'node:child_process';
import { createHash } from 'node:crypto';
import { existsSync, mkdirSync, readFileSync, writeFileSync } from 'node:fs';
import { resolve } from 'node:path';

const root = resolve(import.meta.dirname, '../..');
const [part, total] = (process.argv[2] ?? '1/1').split('/').map(Number);
if (!(part >= 1 && part <= total && Number.isInteger(part) && Number.isInteger(total))) {
  throw new Error('expected a shard k/n');
}
const work = resolve(root, '.lake/match-consumers', `${part}-${total}`);
mkdirSync(work, { recursive: true });
function run(command: string, args: string[], options: object = {}) {
  const r = spawnSync(command, args, {
    cwd: root, encoding: 'utf8', timeout: 90000, ...options,
  });
  if (r.error || r.status !== 0) {
    throw new Error(`${command} ${args.join(' ')}\n${r.error ?? ''}\n${r.stdout}\n${r.stderr}`);
  }
  return r;
}
const leanPath = run('lake', ['env', 'printenv', 'LEAN_PATH']).stdout.trim();
const env = { ...process.env, LEAN_PATH: `${leanPath}:${work}` };
const results: Array<{ name: string; status: string; reason?: string }> = [];
const inputs: string[] = [];
const fingerprint = createHash('sha256')
  .update(readFileSync(resolve(root, '.lake/build/lib/lean/tolean/TypeScript/Proof/Link.olean')))
  .update(readFileSync(resolve(root, '.lake/build/bin/tolean'))).digest('hex');
let index = 0;
function check(name: string, program: string, refusal?: string, optionalSearch = false) {
  if (index++ % total !== part - 1) return;
  const module = `Case${name}`;
  const input = resolve(work, `${module}.ts`);
  const output = resolve(work, `${module}.lean`);
  const cert = resolve(work, `${module}Cert.lean`);
  writeFileSync(input, program);
  inputs.push(input);
  try {
    const checked = resolve(work, `${module}.checked`);
    const key = createHash('sha256').update(fingerprint).update(program).digest('hex');
    if (!refusal && existsSync(checked) && readFileSync(checked, 'utf8') === key) {
      results.push({ name, status: 'proved' });
    } else {
      const translated = spawnSync(resolve(root, '.lake/build/bin/tolean'),
        ['translate', input, output, module], { cwd: root, encoding: 'utf8' });
      if (translated.status === 1) {
        const expected = translated.stderr.includes(
          "'find' on an array of nullable values could give null or undefined") ||
          translated.stderr.includes('only an array has this method');
        if (!optionalSearch || !expected) throw new Error(translated.stderr);
        results.push({ name, status: 'translationRefused', reason: translated.stderr.trim() });
      } else {
        if (translated.status !== 0) throw new Error(translated.stderr);
        const emitted = spawnSync(resolve(root, '.lake/build/bin/tolean'),
          ['certify', input, module, module, cert, `${module}Cert`],
          { cwd: root, encoding: 'utf8' });
        if (emitted.status === 1 && refusal &&
          emitted.stderr.includes('match-fed callback certificate refused:') &&
          emitted.stderr.includes(refusal)) {
          results.push({ name, status: 'certificateRefused', reason: emitted.stderr.trim() });
        } else {
          if (emitted.status !== 0) throw new Error(emitted.stderr);
          run('lake', ['env', 'lean', `--root=${work}`, '-o',
            resolve(work, `${module}.olean`), output], { env });
          run('lake', ['env', 'lean', `--root=${work}`, cert], { env });
          if (refusal) throw new Error(`expected explicit refusal: ${refusal}`);
          writeFileSync(checked, key);
          results.push({ name, status: 'proved' });
        }
      }
    }
  } catch (e) {
    results.push({ name, status: 'failed', reason: String(e) });
  }
  writeFileSync(resolve(work, 'results.json'), JSON.stringify(results, null, 2));
  console.log(`${name}: ${results.at(-1)!.status}`);
}

type Body = 'expression' | 'block' | 'early';
type Guard = 'coalesce' | 'ternary' | 'if';
type Consumer = 'find' | 'findLast' | 'findIndex' | 'some' | 'every';
const bodies: Body[] = ['expression', 'block', 'early'];
const guards: Guard[] = ['coalesce', 'ternary', 'if'];
const consumers: Consumer[] = ['find', 'findLast', 'findIndex', 'some', 'every'];
function callback(body: Body, predicate: boolean, optional = true): string {
  const element = optional ? '(x ?? "")' : 'x';
  const value = predicate ? `${element}.length > 1` : optional ? 'x ?? ""' : 'x';
  if (body === 'expression') return `x => ${value}`;
  if (body === 'block') return `x => { const y = ${value}; return y; }`;
  return predicate
    ? `x => { if (${element} === "") return false; return ${element}.length > 1; }`
    : `x => { if (${optional ? 'x === undefined' : 'x === ""'}) return ""; return x; }`;
}
function guarded(receiver: string, guard: Guard, use: (array: string) => string): string {
  if (guard === 'coalesce') return `return ${use(`(${receiver} ?? [])`)};`;
  if (guard === 'ternary') return `return ${receiver} === null ? false : ${use(receiver)};`;
  return `if (${receiver} !== null) { return ${use(receiver)}; } return false;`;
}
function terminal(array: string, consumer: Consumer, predicate: string): string {
  const call = `${array}.${consumer}(${predicate})`;
  if (consumer === 'find' || consumer === 'findLast') return `((${call} ?? "") !== "")`;
  return consumer === 'findIndex' ? `(${call} >= 0)` : call;
}
function search(array: string, pre: string, consumer: Consumer, body: Body,
  optional = true): string {
  const prefix = pre === 'none' ? array
    : pre === 'map' ? `${array}.map(${callback('expression', false, optional)})`
    : `${array}.filter(x => ${optional ? 'x !== undefined' : 'x !== ""'})`;
  return terminal(prefix, consumer, callback(body, true, optional && pre !== 'map'));
}
const nullable = 'ReadonlyArray<string | undefined> | null';
for (const source of ['match', 'parameter']) {
  for (const pre of ['map', 'filter', 'none']) {
    for (const consumer of consumers) for (const body of bodies) {
      for (const depth of [1, 2]) for (const guard of guards) {
        const name = `${source}_${pre}_${consumer}_${body}_${depth}_${guard}`;
        const parameter = source === 'match' ? 's: string'
          : depth === 1 ? `m: ${nullable}` : `m: ReadonlyArray<${nullable}> | null`;
        const receiver = source === 'match' ? 's.match(/(?:ab)/g)' : 'm';
        const use = (array: string) => {
          if (depth === 1) return search(array, pre, consumer, body);
          const inner = source === 'match' ? '(item ?? "").match(/(?:ab)/g)' : 'item';
          const nested = guarded('n', guard === 'if' ? 'coalesce' : guard,
            xs => search(xs, pre, consumer, body));
          const mapped = `${array}.map(item => { const n = ${inner}; ${nested} })`;
          const strings = `${mapped}.map(x => x ? "ab" + "" : "" + "")`;
          return search(strings, pre, consumer, body, false);
        };
        check(name, `export function f(${parameter}): boolean {\n` +
          `const r = ${receiver};\n${guarded('r', guard, use)}\n}\n`,
          source === 'match' && depth === 2 ? 'nested callback' : undefined,
          pre !== 'map' && (consumer === 'find' || consumer === 'findLast'));
      }
    }
  }
}

// Extra parameters, captures, comparisons, string methods, both Boolean
// connectives, aliases, and statements before and after a shallow chain.
const predicates = ['x.length > threshold', 'x.startsWith(needle)',
  'x.length > threshold && x.includes(needle)', 'x.length > threshold || x.endsWith(needle)'];
for (const source of ['match', 'parameter']) for (const [p, value] of predicates.entries()) {
  for (const consumer of consumers) for (const [b, body] of bodies.entries()) {
    const predicate = body === 'expression' ? `x => ${value}`
      : body === 'block' ? `x => { const y = ${value}; return y; }`
      : `x => { if (x === "") return false; return ${value}; }`;
    const receiver = source === 'match' ? 's.match(/(?:ab)/g)' : 'm';
    const use = (xs: string) => terminal(`${xs}.map(x => x ?? "")`, consumer, predicate);
    const operation = b === 0 ? `const answer = ${use('(alias ?? [])')};`
      : b === 1 ? `const answer = alias === null ? false : ${use('alias')};`
      : `let answer = false; if (alias !== null) { answer = ${use('alias')}; }`;
    check(`extra_${source}_${p}_${consumer}_${body}`,
      `export function f(${source === 'match' ? 's: string' : `m: ${nullable}`}, ` +
      `limit: number, needle: string): boolean {
        const threshold = limit + 1;
        if (limit < 0 && needle === "") return false;
        const r = ${receiver}; const alias = r;
        ${operation}
        return answer || (limit < 0 && needle === "");
      }\n`);
  }
}

const flows = ['direct', 'alias', 'returnHelper', 'argumentHelper'];
function flow(kind: string): { helpers: string; receiver: string; bindings: string } {
  if (kind === 'returnHelper') return {
    helpers: `function matchArray(s: string): ${nullable} { return s.match(/(?:ab)/g); }\n`,
    receiver: 'matchArray(s)', bindings: '',
  };
  if (kind === 'argumentHelper') return {
    helpers: `function relay(m: ${nullable}): ${nullable} { return m; }\n`,
    receiver: 'relay(s.match(/(?:ab)/g))', bindings: '',
  };
  return { helpers: '', receiver: 's.match(/(?:ab)/g)',
    bindings: kind === 'alias' ? 'const alias = r; const xs = alias ?? [];' : 'const xs = r ?? [];' };
}
for (const bad of ['stored', 'nested']) for (const kind of flows) {
  for (const consumer of consumers) for (const body of bodies) {
    const f = flow(kind);
    const bindings = f.bindings || 'const xs = r ?? [];';
    const chain = bad === 'stored'
      ? `const saved = xs.map(x => x ?? "").find(x => x.length > limit) ?? "";
         return ${search('xs', 'map', consumer, body)};`
      : `return ${search('xs.map(item => ((item ?? "").match(/(?:ab)/g) ?? [])' +
        '.some(x => (x ?? "").length > limit) ? "ab" : "")',
      'map', consumer, body, false)};`;
    check(`bad_${bad}_${kind}_${consumer}_${body}`, f.helpers +
      `export function f(s: string, limit: number): boolean {
        const r = ${f.receiver}; ${bindings} ${chain}
      }\n`, bad === 'stored' ? 'stored match-fed callback result' : 'nested callback');
  }
}
// A helper must not hide either a stored result or a nested callback.
for (const bad of ['stored', 'nested']) for (const consumer of consumers) for (const body of bodies) {
  const helper = bad === 'stored'
    ? `function helper(m: ${nullable}): ${nullable} {
         const unused = (m ?? []).map(x => x ?? "").find(x => x === "ab") ?? "";
         return m;
       }`
    : `function helper(m: ${nullable}): boolean {
         return (m ?? []).every(x => (x ?? "").length > 1);
       }`;
  const xs = bad === 'stored' ? '(helper(s.match(/(?:ab)/g)) ?? [])'
    : '(s.match(/(?:ab)/g) ?? []).map(x => helper(m) ? (x ?? "") : "")';
  check(`boundary_${bad}_${consumer}_${body}`, helper +
    `export function f(s: string, m: ${nullable}): boolean {
       return ${search(xs, 'map', consumer, body, bad === 'stored')};
     }\n`, bad === 'stored' ? 'stored match-fed callback result' : 'nested callback');
}
// These never feed a match array to a callback, even when another array has
// nested callbacks. They are deliberately outside the old tiny grammar.
for (const kind of flows) for (const mode of ['index', 'optional', 'length', 'loop', 'return', 'unrelated']) {
  const f = flow(kind);
  const result = mode === 'index' ? 'return r === null ? "" : r[i] ?? "";'
    : mode === 'optional' ? 'return r?.[i] ?? "";'
    : mode === 'length' ? 'return (r ?? []).length + limit;'
    : mode === 'loop' ? 'let n = limit; for (const part of r ?? []) { n += (part ?? "").length; } return n;'
    : mode === 'return' ? 'return r;'
    : 'return controls.map(xs => xs.filter(x => x > limit).length).length + (r ?? []).length;';
  const type = mode === 'return' ? nullable : ['index', 'optional'].includes(mode) ? 'string' : 'number';
  check(`noncallback_${kind}_${mode}`, f.helpers +
    `export function f(s: string, i: number, limit: number,
      controls: ReadonlyArray<ReadonlyArray<number>>): ${type} {
      const r = ${f.receiver};
      ${kind === 'alias' ? 'const firstAlias = r; const receiverAlias = firstAlias;' : ''}
      ${kind === 'alias' ? result.replace(/\br\b/g, 'receiverAlias') : result}
    }\n`);
}

// A reduce initializer feeds its accumulator just as its receiver feeds
// its elements. Concrete and symbolic item lists must both link.
for (const source of ['match', 'parameter']) for (const items of ['literal', 'parameter']) {
  for (const body of bodies) for (const guard of guards) {
    const reducer = body === 'expression' ? '(acc, item) => acc'
      : body === 'block' ? '(acc, item) => { const result = acc; return result; }'
      : '(acc, item) => { if (item < 0) return acc; return acc; }';
    const list = items === 'literal' ? '[1, 2, 3]' : 'items';
    const use = (seed: string) =>
      `${list}.reduce(${reducer}, ${seed}).some(x => (x ?? "").length > limit)`;
    check(`seed_${source}_${items}_${body}_${guard}`,
      `export function f(${source === 'match' ? 's: string' : `m: ${nullable}`},
        items: ReadonlyArray<number>, limit: number): boolean {
        const r = ${source === 'match' ? 's.match(/(?:ab)/g)' : 'm'};
        ${guarded('r', guard, use)}
      }\n`);
  }
}
for (const kind of flows) for (const body of bodies) for (const guard of guards) {
  const f = flow(kind);
  const reducer = body === 'expression' ? '(acc, item) => acc.filter(x => x !== undefined)'
    : body === 'block'
      ? '(acc, item) => { const values = acc; return values.filter(x => x !== undefined); }'
      : '(acc, item) => { if (item < 0) return acc; return acc.filter(x => x !== undefined); }';
  check(`seed_nested_${kind}_${body}_${guard}`, f.helpers +
    `export function f(s: string, limit: number): boolean {
      const r: ${nullable} = ${f.receiver};
      ${kind === 'alias' ? 'const firstAlias = r; const receiverAlias = firstAlias;' : ''}
      ${guarded(kind === 'alias' ? 'receiverAlias' : 'r', guard,
        seed => `[1, 2].reduce(${reducer}, ${seed}).length > limit`)}
    }\n`, 'nested callback');
}

// A guard controls evaluation, not the provenance of the selected value.
// Pair every control-only selector with actual match data in one arm.
const selections = ['ternary', 'compound', 'assignment', 'early', 'and', 'or', 'loop', 'helper'];
for (const selection of selections) for (const kind of flows) {
  for (const mode of ['control', 'nested', 'stored']) {
    const f = flow(kind);
    const arm = mode === 'control' ? 'rows' : 'm';
    const select = selection === 'ternary' ? `return m === null ? rows : ${arm};`
      : selection === 'compound' ? `return m === null ? rows : (limit > 0 ? ${arm} : rows);`
      : selection === 'assignment'
        ? `let xs = rows; if (m !== null) { xs = ${arm}; } else { xs = rows; } return xs;`
      : selection === 'early' ? `if (m === null) return rows; return ${arm};`
      : selection === 'and' ? `return m !== null && limit > 0 ? ${arm} : rows;`
      : selection === 'or' ? `return m === null || limit > 0 ? rows : ${arm};`
      : selection === 'loop'
        ? `let xs = rows;
           for (const item of (m === null ? rows : rows)) {
             if (m === null) break;
             xs = ${arm};
           } return xs;`
      : `if (m !== null) return passRows(${arm}); return passRows(rows);`;
    const chain = mode === 'stored'
      ? `const saved = xs.filter(x => x !== undefined);
         return rows.filter(x => x !== undefined).length;`
      : `return xs.map(x => rows.filter(y => y !== undefined).length).length;`;
    check(`control_${selection}_${kind}_${mode}`, f.helpers +
      `function passRows(rows: ReadonlyArray<string | undefined>): ReadonlyArray<string | undefined> {
         return rows;
       }
       function choose(m: ${nullable}, rows: ReadonlyArray<string | undefined>,
         limit: number): ${nullable} { ${select} }
       export function f(s: string, rows: ReadonlyArray<string | undefined>, limit: number): number {
         const r = ${f.receiver};
         ${kind === 'alias' ? 'const firstAlias = r; const receiverAlias = firstAlias;' : ''}
         const xs = choose(${kind === 'alias' ? 'receiverAlias' : 'r'}, rows, limit) ?? rows;
         ${chain}
       }\n`, mode === 'control' ? undefined
        : mode === 'nested' ? 'nested callback' : 'stored match-fed callback result');
  }
}

run('pnpm', ['exec', 'tsc', '--noEmit', '--strict', '--target', 'ES2023',
  '--module', 'esnext', '--moduleResolution', 'bundler', '--skipLibCheck', ...inputs],
{ cwd: resolve(root, 'tests/typescript') });
const counts = Object.fromEntries(['proved', 'translationRefused', 'certificateRefused', 'failed']
  .map(status => [status, results.filter(r => r.status === status).length]));
console.log(JSON.stringify({ shard: `${part}/${total}`, variants: index, ...counts }));
if (counts.failed) {
  for (const r of results.filter(r => r.status === 'failed')) console.error(r.reason);
  process.exitCode = 1;
}
