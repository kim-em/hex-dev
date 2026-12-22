#!/bin/bash
# HexCAD Phase 4 run4, at the commit in run4.context.json. Two streams run side by side; every
# measured process is pinned to its own automatically selected CPU (scripts/bench/idle_core.py)
# in its own 32G memory scope without swap, with the CPU and load average logged before it.
# usage: COMMIT=<sha> bash reports/data/hexcad-bench/run4.sh
set -u
R=reports/data/hexcad-bench
B=.lake/build/bin/hexcad_bench
export LEAN_BENCH_HOST=dev-desktop
mkdir -p $R
{
  echo "{"
  echo "  \"commit\": \"${COMMIT}\","
  echo "  \"lean\": \"$(cat lean-toolchain)\","
  echo "  \"cpu\": \"$(grep -m1 'model name' /proc/cpuinfo | cut -d: -f2 | sed 's/^ //')\","
  echo "  \"host\": \"dev-desktop\","
  echo "  \"placement\": \"one CPU per process from scripts/bench/idle_core.py, 32G scope, no swap\","
  echo "  \"start\": \"$(date -u +%FT%TZ)\","
  echo "  \"loadavg_start\": \"$(cut -d' ' -f1-3 /proc/loadavg)\""
  echo "}"
} > $R/run4.context.json
# One measured process: CPU and load first, then the command under its scope, then rc and load.
one() {
  local C; C=$(python3 scripts/bench/idle_core.py)
  echo "# cpu=$C load=$(cut -d' ' -f1-3 /proc/loadavg) start=$(date -u +%FT%TZ) :: $*"
  /usr/bin/time -f "# rss=%MkB wall=%es" taskset -c "$C" systemd-run --user --scope -q \
    -p MemoryMax=32G -p MemorySwapMax=0 "$@"
  echo "# rc=$? load=$(cut -d' ' -f1-3 /proc/loadavg) end=$(date -u +%FT%TZ)"
}
streamA() {
  for a in "kahan-centre collins" "kahan-centre mcCallum" "kahan-centre lazard" \
           "kahan-axis mcCallum" "kahan-axis lazard" "kahan-axis collins proj" "kahan-axis collins" \
           "phi-2 collins" "phi-2 mcCallum" "phi-2 lazard" \
           "phi-3 lazard proj" "phi-3 collins proj" "phi-3 lazard"; do
    one timeout 1800 $B sizes $a
  done > $R/run4-sizes.txt 2>&1
  for c in kahan-centre kahan-axis phi-2; do
    for op in collins mcCallum lazard; do one timeout 1800 $B sizes $c $op proj; done
  done > $R/run4-operands.txt 2>&1
}
streamB() {
  one $B run Hex.CAD.Bench.liftLines --outer-trials 4 --export-file $R/run4-liftLines.jsonl \
    > $R/run4-liftLines.log 2>&1
  F=""
  for b in circleParabolaQE kahanCentreQE kahanCentreMcCallumQE kahanCentreLazardQE \
           davenportHeintzQE quadraticRootQE boundedAboveQE kahanAxisMcCallumQE kahanAxisLazardQE \
           phi2LazardQE certifyKahanCentre certifyKahanAxis certifyPhi2; do
    F="$F Hex.CAD.Bench.$b"
  done
  one $B run $F --export-file $R/run4-fixed.jsonl > $R/run4-fixed.log 2>&1
  one $B compare Hex.CAD.Bench.answersCollins Hex.CAD.Bench.answersMcCallum \
    Hex.CAD.Bench.answersLazard --export-file $R/run4-compare.jsonl > $R/run4-compare.log 2>&1
  for n in 12 16 24 32; do one $B phases $n; done > $R/run4-phases.txt 2>&1
  { one timeout 3600 $B stacks kahan-axis collins; one timeout 600 $B stacks kahan-axis lazard; } \
    > $R/run4-stacks.txt 2>&1
}
streamA & PA=$!
streamB & PB=$!
wait $PA; echo "stream A rc=$?"
wait $PB; echo "stream B rc=$?"
sed -i "s/\"loadavg_start\"/\"end\": \"$(date -u +%FT%TZ)\", \"loadavg_end\": \"$(cut -d' ' -f1-3 /proc/loadavg)\", \"loadavg_start\"/" $R/run4.context.json
