import { spawnSync } from 'node:child_process';
import { mkdtempSync, rmSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import { fileURLToPath } from 'node:url';
import { expect, test } from 'vitest';

const tolean = process.env.TOLEAN ?? fileURLToPath(new URL('../../.lake/build/bin/tolean', import.meta.url));
const kib = [64, 128, 192];
const limitMs = 3000;
const prefix = 'export function f(s: string): boolean { return ';
const body = (escape: string, n: number) => `/(?:${escape.repeat(Math.floor((n * 1024) / escape.length))})/`;

// The lexer reads a RegExp body in the grammar with `u` too, even without the
// flag. Reading a braced escape `\u{…}` must not measure the rest of the
// pattern, or a long run of them is quadratic.
const run = (text: string, command: string[]) => {
  const dir = mkdtempSync(join(tmpdir(), 'tolean-regexp-scaling-'));
  try {
    const path = join(dir, 'Input.ts');
    writeFileSync(path, text);
    const result = spawnSync(tolean, [...command, path, ...(command[0] === 'translate' ? [join(dir, 'Input.lean'), 'Test'] : [])], {
      encoding: 'utf8',
      timeout: limitMs,
    });
    return { path, result };
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
};

test.each(kib)('braced escapes in a flagless literal of %i KiB are refused in bounded time', (n) => {
  const literal = body('\\u{41}', n);
  const text = `${prefix}${literal}.test(s); }\n`;
  const { path, result } = run(text, ['translate']);
  expect(result.error).toBeUndefined();
  expect(result.status).toBe(1);
  // The diagnostic shortens a long literal, so only its start is compared.
  expect(result.stderr.trim()).toMatch(
    new RegExp(`^${path}:1:${text.indexOf(literal) + 1}: invalid hexadecimal regular expression escape: /\\(\\?:\\\\u\\{41\\}`),
  );
});

test.each(kib)('braced escapes in a u literal of %i KiB parse in bounded time', (n) => {
  const text = `${prefix}${body('\\u{1F600}', n)}u.test(s); }\n`;
  const { result } = run(text, ['parse']);
  expect(result.error).toBeUndefined();
  expect(result.status, result.stderr).toBe(0);
});
