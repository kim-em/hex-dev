#!/usr/bin/env bash
# Paired AB/BA of dense (A) and denseReplay (B) at one rung, from the repository root of a built
# tree: one CPU from scripts/bench/idle_core.py, pinned for the measured process only; every
# run retained. Usage: run_pair.sh <k>
set -uo pipefail
k=$1
D=reports/data/hex-virtual-subst-bench/dense-replay
exe=.lake/build/bin/hexvirtualsubst_bench
cpu=$(python3 scripts/bench/idle_core.py)
[[ "$cpu" =~ ^[0-9]+$ ]] || { echo "idle_core.py gave no CPU: $cpu" >&2; exit 1; }
echo "cpu=$cpu commit=$(git rev-parse --short HEAD) k=$k" >> "$D/runs.txt"
one() {
  local round=$1 name=$2 base="$D/r$1-$2-$k"
  echo "round $round $name start $(date -u +%FT%TZ) load $(cut -d' ' -f1-3 /proc/loadavg)" >> "$D/runs.txt"
  LEAN_BENCH_HOST=dev-desktop systemd-run --user --scope -q -p MemoryMax=32G -p MemorySwapMax=0 \
    taskset -c "$cpu" "$exe" run "Hex.VirtualSubst.Bench.$name" --param-schedule doubling \
      --param-floor "$k" --param-ceiling "$k" --export-file "$base.jsonl" > "$base.log" 2>&1
  echo "round $round $name rc=$? end $(date -u +%FT%TZ)" >> "$D/runs.txt"
}
one 1 dense; one 1 denseReplay; one 2 denseReplay; one 2 dense
