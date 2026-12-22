#!/bin/bash
# HexCAD Phase 4 run5, at the commit in run5.context.json: the level-by-level projection of
# Φ_3(x, 1) under Lazard's and Collins' operators (`levels`), and `certify kahan-axis`, each
# pinned to its own CPU from scripts/bench/idle_core.py in its own 32G memory scope without swap.
# usage: COMMIT=<sha> bash reports/data/hexcad-bench/run5.sh
set -u
R=reports/data/hexcad-bench
B=.lake/build/bin/hexcad_bench
export LEAN_BENCH_HOST=dev-desktop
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
} > $R/run5.context.json
one() {
  local C; C=$(python3 scripts/bench/idle_core.py)
  echo "# cpu=$C load=$(cut -d' ' -f1-3 /proc/loadavg) start=$(date -u +%FT%TZ) :: $*"
  /usr/bin/time -f "# rss=%MkB wall=%es" taskset -c "$C" systemd-run --user --scope -q \
    -p MemoryMax=32G -p MemorySwapMax=0 "$@"
  echo "# rc=$? load=$(cut -d' ' -f1-3 /proc/loadavg) end=$(date -u +%FT%TZ)"
}
one timeout 1800 $B levels phi-3 lazard > $R/run5-levels-phi3-lazard.txt 2>&1 &
P1=$!
sleep 2
one timeout 1800 $B levels phi-3 collins > $R/run5-levels-phi3-collins.txt 2>&1 &
P2=$!
sleep 2
{ for i in 1 2 3; do one timeout 600 $B certify kahan-axis; done; } > $R/run5-certify-kahan-axis.txt 2>&1
wait $P1; wait $P2
sed -i "s/\"loadavg_start\"/\"end\": \"$(date -u +%FT%TZ)\", \"loadavg_end\": \"$(cut -d' ' -f1-3 /proc/loadavg)\", \"loadavg_start\"/" $R/run5.context.json
