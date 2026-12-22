#!/bin/bash
# HexCAD Phase 4 run6, at the commit in run6.context.json: `sizes` on `product-value` and
# `quadratic-root` under McCallum's operator, whose `used=` field names the operator that ran.
# This is diagnostic text output, as for the stress inventory, not a lean-bench run. Each run is
# pinned to its own CPU from scripts/bench/idle_core.py in its own 32G memory scope without swap.
# usage: COMMIT=<sha> bash reports/data/hexcad-bench/run6.sh
set -u
R=reports/data/hexcad-bench
B=.lake/build/bin/hexcad_bench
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
} > $R/run6.context.json
one() {
  local C; C=$(python3 scripts/bench/idle_core.py)
  echo "# cpu=$C load=$(cut -d' ' -f1-3 /proc/loadavg) start=$(date -u +%FT%TZ) :: $*"
  /usr/bin/time -f "# rss=%MkB wall=%es" taskset -c "$C" systemd-run --user --scope -q \
    -p MemoryMax=32G -p MemorySwapMax=0 "$@"
  echo "# rc=$? load=$(cut -d' ' -f1-3 /proc/loadavg) end=$(date -u +%FT%TZ)"
}
{
  one timeout 600 $B sizes product-value mcCallum
  one timeout 600 $B sizes quadratic-root mcCallum
} > $R/run6-fallback.txt 2>&1
sed -i "s/\"loadavg_start\"/\"end\": \"$(date -u +%FT%TZ)\", \"loadavg_end\": \"$(cut -d' ' -f1-3 /proc/loadavg)\", \"loadavg_start\"/" $R/run6.context.json
