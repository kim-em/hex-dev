#!/bin/bash
# HexCAD Phase 4 scientific runs on one leased CPU ($HEXR_CPUS).
set -u
R=reports/data/hexcad-bench
mkdir -p $R
B=.lake/build/bin/hexcad_bench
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
} > $R/run1.context.json
export LEAN_BENCH_HOST=shared-build-host
taskset -c $C $B run Hex.CAD.Bench.liftLines --outer-trials 4 --export-file $R/run1-liftLines.jsonl > $R/run1-liftLines.log 2>&1
echo "liftLines rc=$?"
F=""
for b in circleParabolaQE kahanCentreQE kahanCentreMcCallumQE kahanCentreLazardQE davenportHeintzQE quadraticRootQE boundedAboveQE kahanAxisMcCallumQE kahanAxisLazardQE phi2LazardQE; do F="$F Hex.CAD.Bench.$b"; done
taskset -c $C $B run $F --export-file $R/run1-fixed.jsonl > $R/run1-fixed.log 2>&1
echo "fixed rc=$?"
: > $R/run1-sizes.txt
for a in "kahan-centre collins" "kahan-centre mcCallum" "kahan-centre lazard" \
         "kahan-axis mcCallum" "kahan-axis lazard" "kahan-axis collins proj" "kahan-axis collins" \
         "phi-2 collins" "phi-2 mcCallum" "phi-2 lazard" \
         "phi-3 lazard proj" "phi-3 collins proj" "phi-3 lazard"; do
  /usr/bin/time -f "  rss=%MkB wall=%es" taskset -c $C timeout 1800 $B sizes $a >> $R/run1-sizes.txt 2>&1
  echo "  rc=$? ($a)" >> $R/run1-sizes.txt
done
echo "sizes done"
sed -i "s/\"loadavg_start\"/\"end\": \"$(date -u +%FT%TZ)\", \"loadavg_end\": \"$(cut -d' ' -f1-3 /proc/loadavg)\", \"loadavg_start\"/" $R/run1.context.json
