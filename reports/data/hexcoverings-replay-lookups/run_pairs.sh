#!/usr/bin/env bash
# Paired AB/BA lean-bench timing of two builds of hexcoverings_bench on one leased CPU.
# Usage: run_pairs.sh <tree A> <tree B> <out dir> <trials> <bench> [extra lean-bench flags]
# Writes <out dir>/t<trial>-<order>-<arm>.jsonl; refuses an existing out dir.
set -u
A=$1; B=$2; OUT=$3; TRIALS=$4; BENCH=$5; shift 5
CPU=${HEXR_CPUS%%,*}
mkdir "$OUT" || { echo "run_pairs.sh: $OUT exists" >&2; exit 1; }
OUT=$(CDPATH= cd -- "$OUT" && pwd) || { echo "run_pairs.sh: cannot resolve $OUT" >&2; exit 1; }
FAILED=0
runarm() { # trial order arm dir [flags]
  (CDPATH= cd -- "$4" && LEAN_BENCH_HOST=shared-build-host taskset -c "$CPU" .lake/build/bin/hexcoverings_bench run \
    "Hex.Coverings.Bench.$BENCH" "${@:5}" --export-file "$OUT/t$1-$2-$3.jsonl") > "$OUT/t$1-$2-$3.log" 2>&1 \
    || { echo "FAILED trial $1 arm $3" >> "$OUT/err"; FAILED=1; }
}
for ((t = 0; t < TRIALS; t++)); do
  if ((t % 2 == 0)); then
    runarm $t AB A "$A" "$@"; runarm $t AB B "$B" "$@"
  else
    runarm $t BA B "$B" "$@"; runarm $t BA A "$A" "$@"
  fi
done
exit "$FAILED"
