/**
 * Check the cross product of nullable receivers and callback search forms.
 * After `lake build`, run `node tests/typescript/checkMatchConsumers.ts 1/36`
 * inside the bounded certificate gate, and repeat for the other shards.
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
const leanPath = run('lake', ['env', 'printenv', 'LEAN_PATH']).stdout.trim();
const env = { ...process.env, LEAN_PATH: `${leanPath}:${work}` };
const results: Array<{ name: string; status: string; reason?: string }> = [];
const inputs: string[] = [];
const fingerprint = createHash('sha256')
  .update(readFileSync(resolve(root, '.lake/build/lib/lean/tolean/TypeScript/Proof/Link.olean')))
  .update(readFileSync(resolve(root, '.lake/build/bin/tolean'))).digest('hex');

function run(command: string, args: string[], options: object = {}) {
  const r = spawnSync(command, args, {
    cwd: root, encoding: 'utf8', timeout: 90000, ...options,
  });
  if (r.error || r.status !== 0) {
    throw new Error(`${command} ${args.join(' ')}\n${r.error ?? ''}\n${r.stdout}\n${r.stderr}`);
  }
  return r;
}

type Body = 'expression' | 'block' | 'early';
type Guard = 'coalesce' | 'ternary' | 'if';
type Consumer = 'find' | 'findLast' | 'findIndex' | 'some' | 'every';
function callback(body: Body, predicate: boolean, optional = true): string {
  const element = optional ? '(x ?? "")' : 'x';
  const value = predicate ? `${element}.length > 1` : optional ? 'x ?? ""' : 'x';
  if (body === 'expression') return `x => ${value}`;
  if (body === 'block') return `x => { const y = ${value}; return y; }`;
  return predicate
    ? `x => { if (${element} === "") return false; return ${element}.length > 1; }`
    : `x => { if (${optional ? 'x === undefined' : 'x === ""'}) return ""; return x; }`;
}
function guarded(receiver: string, guard: Guard, fallback: string,
  use: (array: string) => string): string {
  if (guard === 'coalesce') return `return ${use(`(${receiver} ?? [])`)};`;
  if (guard === 'ternary') return `return ${receiver} === null ? ${fallback} : ${use(receiver)};`;
  return `if (${receiver} !== null) { return ${use(receiver)}; } return ${fallback};`;
}
function search(array: string, pre: string, consumer: Consumer, body: Body,
  optional = true): string {
  const prefix = pre === 'none' ? array
    : pre === 'map' ? `${array}.map(${callback('expression', false, optional)})`
    : `${array}.filter(x => ${optional ? 'x !== undefined' : 'x !== ""'})`;
  const call = `${prefix}.${consumer}(${callback(body, true, optional && pre !== 'map')})`;
  if (consumer === 'find' || consumer === 'findLast') return `((${call} ?? "") !== "")`;
  if (consumer === 'findIndex') return `(${call} >= 0)`;
  return call;
}

let index = 0;
for (const source of ['match', 'parameter']) {
  for (const pre of ['map', 'filter', 'none']) {
    for (const consumer of ['find', 'findLast', 'findIndex', 'some', 'every'] as const) {
      for (const body of ['expression', 'block', 'early'] as const) {
        for (const depth of [1, 2]) {
          for (const guard of ['coalesce', 'ternary', 'if'] as const) {
            const selected = index++ % total === part - 1;
            if (!selected) continue;
            const name = `${source}_${pre}_${consumer}_${body}_${depth}_${guard}`;
            const module = `Case${name}`;
            const input = resolve(work, `${module}.ts`);
            const output = resolve(work, `${module}.lean`);
            const cert = resolve(work, `${module}Cert.lean`);
            const parameter = source === 'match' ? 's: string'
              : depth === 1 ? 'm: ReadonlyArray<string | undefined> | null'
              : 'm: ReadonlyArray<ReadonlyArray<string | undefined> | null> | null';
            const receiver = source === 'match' ? 's.match(/(?:ab)/g)' : 'm';
            const use = (array: string) => {
              if (depth === 1) return search(array, pre, consumer, body);
              const inner = source === 'match' ? '(item ?? "").match(/(?:ab)/g)' : 'item';
              // The guard axis belongs to the function's outer receiver.
              // Inner ternaries exercise dependent result equations too.
              const nested = guarded('n', guard === 'if' ? 'coalesce' : guard,
                'false', xs => search(xs, pre, consumer, body));
              const mapped = `${array}.map(item => { const n = ${inner}; ${nested} })`;
              // Turn the inner result back into strings for the outer search.
              const strings = `${mapped}.map(x => x ? "ab" + "" : "" + "")`;
              return search(strings, pre, consumer, body, false);
            };
            const text = `// certify: required\nexport function f(${parameter}): boolean {\n` +
              `const r = ${receiver};\n${guarded('r', guard, 'false', use)}\n}\n`;
            writeFileSync(input, text);
            inputs.push(input);
            try {
              const checked = resolve(work, `${module}.checked`);
              const key = createHash('sha256').update(fingerprint).update(text).digest('hex');
              if (existsSync(checked) && readFileSync(checked, 'utf8') === key) {
                results.push({ name, status: 'proved' });
                writeFileSync(resolve(work, 'results.json'), JSON.stringify(results, null, 2));
                console.log(`${name}: proved (cached kernel check)`);
                continue;
              }
              const translated = spawnSync(resolve(root, '.lake/build/bin/tolean'),
                ['translate', input, output, module], { cwd: root, encoding: 'utf8' });
              if (translated.status === 1) {
                const optionalSearch = pre !== 'map' &&
                  (consumer === 'find' || consumer === 'findLast');
                const expectedReason = translated.stderr.includes(
                  "'find' on an array of nullable values could give null or undefined") ||
                  translated.stderr.includes('only an array has this method');
                if (!optionalSearch || !expectedReason) throw new Error(translated.stderr);
                results.push({ name, status: 'refused', reason: translated.stderr.trim() });
                writeFileSync(resolve(work, 'results.json'), JSON.stringify(results, null, 2));
                console.log(`${name}: refused: ${translated.stderr.trim()}`);
                continue;
              }
              if (translated.status !== 0) throw new Error(translated.stderr);
              run(resolve(root, '.lake/build/bin/tolean'),
                ['certify', input, module, module, cert, `${module}Cert`]);
              run('lake', ['env', 'lean', `--root=${work}`, '-o',
                resolve(work, `${module}.olean`), output], { env });
              run('lake', ['env', 'lean', `--root=${work}`, cert], { env });
              writeFileSync(checked, key);
              results.push({ name, status: 'proved' });
            } catch (e) {
              results.push({ name, status: 'failed', reason: String(e) });
            }
            writeFileSync(resolve(work, 'results.json'), JSON.stringify(results, null, 2));
            console.log(`${name}: ${results.at(-1)!.status}`);
          }
        }
      }
    }
  }
}
const failed = results.filter(r => r.status === 'failed');
const refused = results.filter(r => r.status === 'refused');
run('pnpm', ['exec', 'tsc', '--noEmit', '--strict', '--target', 'ES2023',
  '--module', 'esnext', '--moduleResolution', 'bundler', '--skipLibCheck', ...inputs],
  { cwd: resolve(root, 'tests/typescript') });
console.log(JSON.stringify({ shard: `${part}/${total}`, variants: index,
  proved: results.length - failed.length - refused.length,
  refused: refused.length, failed: failed.length }));
if (failed.length) {
  for (const r of failed) console.error(r.reason);
  process.exitCode = 1;
}
