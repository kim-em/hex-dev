#!/bin/bash
# Runs the HexReflect SPEC measurements on one leased CPU, from the repository root.
# Usage: run.sh guarded     -- normalize/normalizeM, stop latencies, p*q gaps, kernel fold,
#                              coefficient bits on the commit as is
#        run.sh unguarded   -- coefficient bits with unguarded.patch applied and built
# The caller builds HexRealTactic first. Results go to this directory.
set -u
d=$(cd "$(dirname "$0")" && pwd)
arm=$1
{ echo "commit $(git rev-parse HEAD)"; echo "arm $arm"; echo "cpus ${HEXR_CPUS:-unpinned}"
  grep -m1 "model name" /proc/cpuinfo; lean --version; date -u +%FT%TZ; } > "$d/context-$arm.txt"
tmp=$(mktemp -d "$PWD/.bench-tmp.XXXXXX")
if [ "$arm" = guarded ]; then
  TMPDIR=$tmp lake lean "$d/Norm.lean" > "$tmp/norm.out" 2>&1
  grep '^{' "$tmp/norm.out" > "$d/normalize.jsonl"
  TMPDIR=$tmp lake lean "$d/Prod.lean" > "$tmp/prod.out" 2>&1
  grep '^{' "$tmp/prod.out" > "$d/product.jsonl"
  : > "$d/kernel-fold.jsonl"; "$d/kernel_fold.sh" "$d/kernel-fold.jsonl"
fi
: > "$d/coefficient-bits-$arm.jsonl"; "$d/coefficient_bits.sh" "$arm" 3 "$d/coefficient-bits-$arm.jsonl"
rm -rf "$tmp"
date -u +%FT%TZ >> "$d/context-$arm.txt"
