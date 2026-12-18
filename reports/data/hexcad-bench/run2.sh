#!/bin/bash
# HexCAD Phase 4 run2: liftLines with pinned rungs and a 300 s cap, one leased CPU ($HEXR_CPUS).
set -u
R=reports/data/hexcad-bench
mkdir -p $R
C=$HEXR_CPUS
{
  echo "{"
  echo "  \"commit\": \"${COMMIT}\","
  echo "  \"lean\": \"$(cat lean-toolchain)\","
  echo "  \"cpu\": \"$(grep -m1 'model name' /proc/cpuinfo | cut -d: -f2 | sed 's/^ //')\","
  echo "  \"pinned_cpu\": \"$C\","
  echo "  \"host\": \"shared-build-host\","
  echo "  \"start\": \"$(date -u +%FT%TZ)\","
  echo "  \"loadavg_start\": \"$(cut -d' ' -f1-3 /proc/loadavg)\""
  echo "}"
} > $R/run2.context.json
export LEAN_BENCH_HOST=shared-build-host
taskset -c $C .lake/build/bin/hexcad_bench run Hex.CAD.Bench.liftLines --outer-trials 4 --export-file $R/run2-liftLines.jsonl > $R/run2-liftLines.log 2>&1
echo "liftLines rc=$?"
sed -i "s/\"loadavg_start\"/\"end\": \"$(date -u +%FT%TZ)\", \"loadavg_end\": \"$(cut -d' ' -f1-3 /proc/loadavg)\", \"loadavg_start\"/" $R/run2.context.json
