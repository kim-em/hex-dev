#!/bin/bash
# HexCAD Phase 4 run3: the liftLines phase split (`phases n`) and the projection operand
# inventory (`sizes <case> <op> proj`), on one leased CPU of 96-191 (the least busy one whose
# lock is free), with the load average logged around every run.
set -u
R=reports/data/hexcad-bench
B=${BENCH:-.lake/build/bin/hexcad_bench}
mkdir -p $R /var/tmp/hex-cpu-locks
# Idle jiffies of each CPU over one second, from /proc/stat, most idle first.
idle() { grep -E '^cpu(9[6-9]|1[0-9][0-9]) ' /proc/stat | awk '{print $1, $5}'; }
a=$(idle); sleep 1; b=$(idle)
for C in $(join --nocheck-order <(echo "$a") <(echo "$b") | awk '{sub("cpu","",$1); print $3-$2, $1}' | sort -rn | cut -d' ' -f2); do
  exec 9>/var/tmp/hex-cpu-locks/$C.lock
  flock -n 9 && break
  exec 9>&-
done
{
  echo "{"
  echo "  \"commit\": \"${COMMIT}\","
  echo "  \"lean\": \"$(cat lean-toolchain)\","
  echo "  \"cpu\": \"$(grep -m1 'model name' /proc/cpuinfo | cut -d: -f2 | sed 's/^ //')\","
  echo "  \"pinned_cpu\": \"$C\","
  echo "  \"host\": \"shared-dev-desktop\","
  echo "  \"start\": \"$(date -u +%FT%TZ)\""
  echo "}"
} > $R/run3.context.json
run() {
  echo "# cpu=$C load=$(cut -d' ' -f1-3 /proc/loadavg) :: $*"
  taskset -c $C $B "$@"; echo "# rc=$? load=$(cut -d' ' -f1-3 /proc/loadavg)"
}
for n in 12 16 24 32; do run phases $n; done > $R/run3-phases.txt 2>&1
{
  for c in kahan-centre kahan-axis phi-2; do
    for op in collins mcCallum lazard; do run sizes $c $op proj; done
  done
} > $R/run3-operands.txt 2>&1
sed -i "s/\"start\"/\"end\": \"$(date -u +%FT%TZ)\", \"start\"/" $R/run3.context.json
