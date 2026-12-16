#!/usr/bin/env bash
# Paired AB/BA end-to-end kernel replay timing of two checker builds, on one leased CPU.
# Usage: run_pairs.sh <tree A> <tree B> <out.csv> [trials]
# Each tree is a built checkout with `hexcoverings_replay_time` (models-harness.patch applied).
# The CPU is the one leased for the job ($HEXR_CPUS).
set -u
A=$1
B=$2
OUT=$3
TRIALS=${4:-6}
CPU=${HEXR_CPUS%%,*}
# Every completed run is retained: reserve the data file atomically, refusing to overwrite it.
set -o noclobber
if ! { echo "trial,order,arm,case,decl,ns" > "$OUT"; } 2>/dev/null; then
  echo "run_pairs.sh: $OUT exists; choose a new file name" >&2
  exit 1
fi
set +o noclobber
FAILED=0
runarm() { # trial order arm dir
  (cd "$4" && lake env taskset -c "$CPU" .lake/build/bin/hexcoverings_replay_time "$1" "$2" "$3") \
    >> "$OUT" 2>> "$OUT.err" || { echo "FAILED trial $1 arm $3" >> "$OUT.err"; FAILED=1; }
}
for ((t = 0; t < TRIALS; t++)); do
  if ((t % 2 == 0)); then
    runarm $t AB A "$A"; runarm $t AB B "$B"
  else
    runarm $t BA B "$B"; runarm $t BA A "$A"
  fi
done
# A failed arm keeps the partial output but fails the run.
exit "$FAILED"
