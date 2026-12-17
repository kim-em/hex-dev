#!/usr/bin/env bash
# Paired AB/BA wall times on one leased CPU.
# Usage: run_pairs.sh <tree A> <tree B> <out.csv> <trials> <timeout s> <case>...
# case: res:<pair> (pair number in w12bnd-8-42.txt; result = internal ms and agreement), emit:<exe> (stdout sha), bench:<exe> (`verify`).
set -u
A=$1; B=$2; OUT=$3; TRIALS=$4; TO=$5; shift 5
CPU=${HEXR_CPUS%%,*}
set -o noclobber
if ! { echo "trial,order,arm,case,ns,result" > "$OUT"; } 2>/dev/null; then echo "exists: $OUT" >&2; exit 1; fi
set +o noclobber
runarm() { # trial order arm dir case
  local t0 t1 st out
  t0=$(date +%s%N)
  case $5 in
    res:*) out=$(cd "$4" && timeout "$TO" taskset -c "$CPU" .lake/build/bin/hexresultant_pair_time w12bnd-8-42.txt "${5#res:}" | tr ' ' '_'); st=${PIPESTATUS[0]};;
    emit:*) out=$(cd "$4" && timeout "$TO" taskset -c "$CPU" ".lake/build/bin/${5#emit:}" | sha256sum | cut -c1-16); st=${PIPESTATUS[0]};;
    bench:*) out=$(cd "$4" && timeout "$TO" taskset -c "$CPU" ".lake/build/bin/${5#bench:}" verify > /dev/null 2>&1; echo "status$?"); st=0;;
  esac
  t1=$(date +%s%N)
  if [ "$st" = 124 ]; then out=timeout; fi
  echo "$1,$2,$3,$5,$((t1 - t0)),$out" >> "$OUT"
}
for ((t = 0; t < TRIALS; t++)); do
  for c in "$@"; do
    if ((t % 2 == 0)); then runarm $t AB A "$A" "$c"; runarm $t AB B "$B" "$c"
    else runarm $t BA B "$B" "$c"; runarm $t BA A "$A" "$c"; fi
  done
done
echo DONE
