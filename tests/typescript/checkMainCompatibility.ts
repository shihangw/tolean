/**
 * Compare translation bytes and certificate emission for the exact main
 * corpus. The baseline directory must contain a built archive of reference.
 * This checks emission status; the corpus certificate gate checks the proofs.
 */
import { spawnSync } from 'node:child_process';
import { mkdirSync, readFileSync, writeFileSync } from 'node:fs';
import { resolve } from 'node:path';

const root = resolve(import.meta.dirname, '../..');
const baseline = resolve(process.argv[2] ?? '.lake/ci-profile/main859');
const reference = process.argv[3] ?? '859378a1d073f27387a81c688adfbb211e4838f6';
const work = resolve(root, '.lake/main-compatibility');
mkdirSync(work, { recursive: true });
const git = (args: string[]) => {
  const r = spawnSync('git', args, { cwd: root, encoding: 'utf8' });
  if (r.status !== 0) throw new Error(r.stderr);
  return r.stdout;
};
const files = git(['ls-tree', '-r', '--name-only', reference]).trim().split('\n').filter(p =>
  /^tests\/typescript\/corpus\/(translate|certify|parse)\/accept\/[^/]+\.ts$/.test(p) ||
  /^tests\/certificates\/[^/]+\.ts$/.test(p));
const results: Array<{ file: string; accepted: boolean; certificate?: boolean }> = [];
let accepted = 0;
let emitted = 0;
function invoke(binaryRoot: string, args: string[]) {
  const r = spawnSync(resolve(binaryRoot, '.lake/build/bin/tolean'), args, {
    cwd: root, encoding: 'utf8', timeout: 20000,
  });
  if (r.error || r.signal || (r.status !== 0 && r.status !== 1)) {
    throw new Error(`${args.join(' ')}: ${r.error ?? r.stderr}`);
  }
  return r;
}
for (const file of files) {
  const input = resolve(baseline, file);
  if (readFileSync(input, 'utf8') !== git(['show', `${reference}:${file}`])) {
    throw new Error(`baseline source differs: ${file}`);
  }
  const output = resolve(work, 'Compat.lean');
  const args = ['translate', input, output, 'Compat'];
  const old = invoke(baseline, args);
  if (old.status !== 0) {
    results.push({ file, accepted: false });
    continue;
  }
  accepted++;
  const bytes = readFileSync(output);
  const next = invoke(root, args);
  if (next.status !== 0 || !bytes.equals(readFileSync(output))) {
    throw new Error(`main-accepted translation changed: ${file}\n${next.stderr}`);
  }
  const certArgs = ['certify', input, 'Compat', 'Compat',
    resolve(work, 'CompatCert.lean'), 'CompatCert'];
  const oldCertificate = invoke(baseline, certArgs);
  const nextCertificate = invoke(root, certArgs);
  if (oldCertificate.status !== nextCertificate.status) {
    throw new Error(`certificate emission status changed: ${file}\n${nextCertificate.stderr}`);
  }
  if (oldCertificate.status === 0) emitted++;
  results.push({ file, accepted: true, certificate: oldCertificate.status === 0 });
  writeFileSync(resolve(work, 'results.json'), JSON.stringify(results, null, 2));
}
writeFileSync(resolve(work, 'results.json'), JSON.stringify(results, null, 2));
console.log(JSON.stringify({ reference, files: files.length, accepted,
  emitted, refused: accepted - emitted, translationChanges: 0, certificateStatusChanges: 0 }));
