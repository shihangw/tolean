import { spawnSync } from 'node:child_process';
import { existsSync, mkdtempSync, rmSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import { performance } from 'node:perf_hooks';
import { fileURLToPath } from 'node:url';
import { expect, test } from 'vitest';

const tolean = process.env.TOLEAN ?? fileURLToPath(new URL('../../.lake/build/bin/tolean', import.meta.url));
const wasmExists = existsSync(new URL('../../wasm/out/tolean.js', import.meta.url));
const sizes = [800, 1600, 3200];
const limitMs = 3000;
const source = (n: number) => `const z = ${'flag ? (a = b) : '.repeat(n)}c; const = 1n;`;
const diagnostic = (text: string) => `:1:${text.indexOf('const =') + 7}: expected a name, found '='`;

// Each conditional branch is a valid parenthesized assignment. A diagnostic
// must not rescan the remaining suffix for each of these branches.
test.each(sizes)('native diagnostics stay bounded for %i conditional branches', (n) => {
  const dir = mkdtempSync(join(tmpdir(), 'tolean-default-scaling-'));
  try {
    const path = join(dir, 'Input.ts');
    const text = source(n);
    writeFileSync(path, text);
    const run = spawnSync(tolean, ['parse', path], { encoding: 'utf8', timeout: limitMs });
    expect(run.error).toBeUndefined();
    expect(run.status).toBe(1);
    expect(run.stderr.trim()).toBe(path + diagnostic(text));
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
});

test.skipIf(!wasmExists)('WASM diagnostics stay bounded for the same conditional branches', async () => {
  const { translateInWasm } = await import('./wasm.ts');
  for (const n of sizes) {
    const text = source(n);
    const start = performance.now();
    const result = translateInWasm('Input.ts', text);
    const elapsed = performance.now() - start;
    expect(result).toEqual({ kind: 'refused', message: 'Input.ts' + diagnostic(text) });
    expect(elapsed).toBeLessThan(limitMs);
  }
}, 30000);
