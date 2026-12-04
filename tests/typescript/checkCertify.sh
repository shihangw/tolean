#!/usr/bin/env bash
# Certifies each file in the translation and certificate corpora that tolean
# can certify, and requires Lean to accept every certificate. Run from
# tests/typescript inside `nix develop`, after `lake build` at the root.
#
# The files are independent, so they run in parallel, one job for each CPU.
# CHECK_OBLIGATIONS=0 separates the shared obligations preflight from a
# bounded shard; run ./checkObligations.sh separately before using it.
set -euo pipefail
cd "$(dirname "$0")"
if [ "${CHECK_OBLIGATIONS:-1}" != 0 ]; then
  bash ./checkObligations.sh
fi
export T=$PWD/../../.lake/build/bin/tolean
export root=$(cd ../.. && pwd)
export work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
mkdir -p "$work/Corpus" "$work/results"
export lean_path="$(cd "$root" && lake env printenv LEAN_PATH):$work"
export expectations="$root/tests/certificates/expected-failures.tsv"
export fingerprint=$(cd "$root" && {
  sha256sum lean-toolchain .lake/build/bin/tolean
  find tolean -name '*.lean' -type f -exec sha256sum {} + | sort
} | sha256sum | cut -d' ' -f1)
export cache_root="$root/.lake/certificate-check/typescript/${SHARD:-1/1}"
# Reject stale paths and malformed entries before sharding the work.
awk '!/^#/ && NF { if (NF != 2 || ($1 !~ /^tests\/certificates\/issue-/ && $1 !~ /^go-differential:20261130:[0-4]$/) || $2 !~ /^#[0-9]+$/ || seen[$1]++) exit 1 }' "$expectations"
while read -r path issue; do
  [[ -z "$path" || "$path" == \#* || "$path" == go-differential:* ]] && continue
  [ -f "$root/$path" ] || { echo "FAIL: missing expected failure $path"; exit 1; }
done <"$expectations"

# The runtime differential tests use this same generator. Keep this sample
# fixed so a newly rejected certificate has a reproducible seed.
mkdir -p "$work/Samples"
node --input-type=module - "$work/Samples" <<'JS'
import { writeFileSync } from 'node:fs';
import { Gen } from './gen.ts';
for (let seed = 20261130; seed < 20261135; seed++) {
  writeFileSync(`${process.argv[2]}/seed${seed}.ts`, new Gen(seed).program());
}
JS

# These files translate, but their certificate obligations cannot yet be
# stated over the parameters. Check the refusal rather than counting a skip.
for f in corpus/certify/reject/*.ts; do
  expected=$(sed -n 's|^// expect: ||p' "$f" | head -1)
  [ -n "$expected" ] || { echo "FAIL: no refusal expected in $f"; exit 1; }
  "$T" translate "$f" "$work/Refused.lean" Refused >/dev/null
  if out=$("$T" certify "$f" Refused Refused "$work/RefusedCert.lean" RefusedCert 2>&1); then
    echo "FAIL: certificate unexpectedly accepted for $f"; exit 1
  fi
  grep -qF "$expected" <<<"$out" || { echo "FAIL: wrong refusal for $f: $out"; exit 1; }
done

# Certify one file. The result is in $work/results/<name>: proved, skipped, or
# failed followed by Lean's output.
certifyOne() {
  local f=$1 b n out result issue rel cache status input dir
  rel=$(realpath --relative-to="$root" "$f")
  input=$f dir=$PWD
  case "$f" in
    "$work"/Samples/*)
      input=${f##*/} dir=${f%/*}
      rel="Samples/$input"
      ;;
  esac
  # Include the path because different parts of the corpus reuse basenames.
  b=$(printf '%s' "$rel" | sha256sum | cut -c1-20)
  n="Case$b"
  result="$work/results/$b"
  issue=$(awk -v p="$rel" '$1 == p {print $2}' "$expectations")
  if ! out=$(cd "$dir" && "$T" translate "$input" "$work/Corpus/$n.lean" "Corpus.$n" 2>&1) ||
      ! out=$(cd "$dir" && "$T" certify "$input" "Corpus.$n" "Corpus.$n" "$work/Corpus/${n}Cert.lean" "Corpus.${n}Cert" 2>&1); then
    if [ -n "$issue" ]; then
      printf 'failed\n%s: %s must still generate a certificate, not refuse it:\n%s\n' "$rel" "$issue" "$out" >"$result"
      return 0
    fi
    if grep -q '^// certify: required$' "$f"; then
      printf 'failed\nrequired certificate was refused\n' >"$result"
    else
      if [[ "$f" == corpus/translate/accept/* ]]; then
        case "$(basename "$f" .ts)" in
          localFunctionCertificate | localFunctionNumber | localFunctionLoopCertificates | \
          localFunctionReturnsAndChanges | localFunctionSiblingCalls | \
          localFunctions | localArrows | localFunctionOwnedArray | localFunctionLoopParameter)
            { echo failed; echo "A required local-function certificate was refused"; } >"$result"
            return 0
            ;;
        esac
      fi
      echo skipped >"$result"
    fi
    return 0
  fi
  cache="$cache_root/$( { printf '%s\n' "$fingerprint"; cat "$work/Corpus/$n.lean" "$work/Corpus/${n}Cert.lean"; } | sha256sum | cut -d' ' -f1)"
  if [ -z "$issue" ] && [ -f "$cache/accepted" ]; then
    echo proved >"$result"
    return 0
  fi
  mkdir -p "$cache"
  if ! out=$(cd "$root" && LEAN_PATH=$lean_path lake env lean --root="$work" -o "$work/Corpus/$n.olean" "$work/Corpus/$n.lean" 2>&1); then
    printf 'failed\n%s: Lean refused the translation (not an expected certificate failure):\n%s\n' "$rel" "$out" >"$result"
    return 0
  fi
  status=0
  out=$(cd "$root" && LEAN_PATH=$lean_path lake env lean --root="$work" -o "$cache/${n}Cert.olean" "$work/Corpus/${n}Cert.lean" 2>&1) || status=$?
  if [ "$status" -eq 0 ] && ! grep -q "error" <<<"$out"; then
    if [ -n "$issue" ]; then
      printf 'failed\n%s now passes; remove its %s expected-failure entry\n' "$rel" "$issue" >"$result"
    else
      cp "$work/Corpus/$n.olean" "$cache/$n.olean"
      touch "$cache/accepted"
      echo proved >"$result"
    fi
  else
    if [ -n "$issue" ] && [ "$status" -eq 1 ] && grep -q 'error:' <<<"$out"; then
      printf 'expected\n%s: Lean rejected the certificate (%s)\n' "$rel" "$issue" >"$result"
    else
      { echo failed; printf '%s\n%s\n' "$rel" "$out"; } >"$result"
    fi
  fi
}
export -f certifyOne

# SHARD=k/n certifies only the k-th of n equal parts of the corpus, so that
# CI can spread the files over several machines. Without SHARD, the script
# certifies every file.
shard=${SHARD:-1/1}
k=${shard%/*} n=${shard#*/}
jobs=${JOBS:-$(nproc 2>/dev/null || sysctl -n hw.ncpu)}
{
  if [ "$#" -gt 0 ]; then
    printf '%s\n' "$@" "$work"/Samples/*.ts
  else
    printf '%s\n' corpus/translate/accept/*.ts corpus/certify/accept/*.ts corpus/parse/accept/*.ts ../certificates/*.ts "$work"/Samples/*.ts
  fi
} |
  awk -v k="$k" -v n="$n" '(NR - 1) % n == k - 1' |
  xargs -P "$jobs" -I {} bash -c 'certifyOne "$1"' _ {}

proved=0 skipped=0 failed=0 expected=0
for result in "$work"/results/*; do
  case $(head -1 "$result") in
    proved) proved=$((proved + 1)) ;;
    skipped) skipped=$((skipped + 1)) ;;
    expected) expected=$((expected + 1)); tail -n +2 "$result" ;;
    *)
      failed=$((failed + 1))
      echo "FAIL $(basename "$result"): Lean refused the certificate"
      tail -n +2 "$result"
      ;;
  esac
done
echo "certify: $proved files proved, $expected expected failures, $skipped files without a certificate (not translated, or not certifiable yet)"
[ "$failed" -eq 0 ] || exit 1
[ "$proved" -gt 0 ] || { echo "FAIL: no file was certified"; exit 1; }
