#!/usr/bin/env bash
# Paired AB/BA timing of the compiled subresultant routes on one leased CPU.
# Usage: run_pairs.sh <tree A> <tree B> <out.csv> <trials> <timeout s> <case>...
# Each tree is a built checkout with `hexcoverings_det_twin_time` (harness-lakefile.patch and
# DetTwinTime.lean applied). A case is a harness case (octic, dense8, w12, collins, cadzero) or
# `emit:<exe>`, the end-to-end run of a fixture emitter, whose result is the sha256 of its output.
# An arm that exceeds the timeout prints `timeout` with the elapsed ns; every run is retained.
set -u
A=$1; B=$2; OUT=$3; TRIALS=$4; TO=$5; shift 5
CPU=${HEXR_CPUS%%,*}
W12=${W12_FILE:-w12bnd-8-42.txt}
set -o noclobber
if ! { echo "trial,order,arm,case,ns,result" > "$OUT"; } 2>/dev/null; then
  echo "run_pairs.sh: $OUT exists; choose a new file name" >&2; exit 1
fi
set +o noclobber
runarm() { # trial order arm dir case
  local t0 t1 st out
  case $5 in
    emit:*)
      t0=$(date +%s%N)
      out=$(cd "$4" && timeout "$TO" taskset -c "$CPU" ".lake/build/bin/${5#emit:}" | sha256sum | cut -c1-16)
      st=${PIPESTATUS[0]}; t1=$(date +%s%N)
      if [ "$st" = 124 ]; then out=timeout; fi
      echo "$1,$2,$3,$5,$((t1 - t0)),$out" >> "$OUT";;
    *)
      t0=$(date +%s%N)
      (cd "$4" && timeout "$TO" taskset -c "$CPU" .lake/build/bin/hexcoverings_det_twin_time \
        "$1" "$2" "$3" "$5" "$W12") >> "$OUT" 2>> "$OUT.err"
      st=$?; t1=$(date +%s%N)
      if [ "$st" = 124 ]; then echo "$1,$2,$3,$5,$((t1 - t0)),timeout" >> "$OUT"
      elif [ "$st" != 0 ]; then echo "FAILED trial $1 arm $3 case $5 status $st" >> "$OUT.err"; fi;;
  esac
}
for ((t = 0; t < TRIALS; t++)); do
  for c in "$@"; do
    if ((t % 2 == 0)); then runarm $t AB A "$A" "$c"; runarm $t AB B "$B" "$c"
    else runarm $t BA B "$B" "$c"; runarm $t BA A "$A" "$c"; fi
  done
done
