#!/usr/bin/env bash
# Kernel encoding micro-benchmark: run from a checkout root on one leased CPU.
# Usage: run.sh <out.txt>. Families of 64, 256 and 1024 members, and 4096 without the baseline rows.
set -u
OUT=$1; CPU=${HEXR_CPUS%%,*}; HERE=$(cd "$(dirname "$0")" && pwd)
W=$(mktemp -d /var/tmp/kenc.XXXXXX)
for F in 64 256 1024 4096; do
  if [ "$F" = 4096 ]; then python3 "$HERE/gen.py" $F skip > "$W/K$F.lean"; else python3 "$HERE/gen.py" $F > "$W/K$F.lean"; fi
  TMPDIR=$W taskset -c "$CPU" lake env lean "$W/K$F.lean" 2>&1 | grep KTIME >> "$OUT"
done
rm -rf "$W"
