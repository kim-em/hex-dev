#!/usr/bin/env bash
# Paired AB/BA timing of the simplify child-order fix. Arm A: main plus the bench ladders;
# arm B: arm A plus the fix. One CPU chosen by scripts/bench/idle_core.py, recorded, pinned
# for the measured process only; one rung per invocation; every run retained.
set -uo pipefail
O=${O:?directory holding the arm executables bench-A and bench-B, written here}
R=${R:?repository root holding scripts/bench/idle_core.py}
P=Hex.VirtualSubst.Bench
cpu=$(python3 "$R/scripts/bench/idle_core.py")
[[ "$cpu" =~ ^[0-9]+$ ]] || { echo "idle_core.py gave no CPU: $cpu" >&2; exit 1; }
echo "cpu=$cpu start=$(date -u +%FT%TZ)" >> "$O/runs.txt"
run() {
  local arm=$1 round=$2 name=$3 k=$4
  local base="$O/r$round-$arm-$name-$k"
  echo "round $round arm $arm $name k=$k start $(date -u +%FT%TZ) load $(cut -d' ' -f1-3 /proc/loadavg)" >> "$O/runs.txt"
  LEAN_BENCH_HOST=dev-desktop systemd-run --user --scope -q -p MemoryMax=32G -p MemorySwapMax=0 \
    taskset -c "$cpu" "$O/bench-$arm" run "$P.$name" --param-schedule doubling --param-floor "$k" \
      --param-ceiling "$k" --export-file "$base.jsonl" > "$base.log" 2>&1
  echo "round $round arm $arm $name k=$k rc=$? end $(date -u +%FT%TZ)" >> "$O/runs.txt"
}
for round in 1 2; do
  if [ "$round" = 1 ]; then order="A B"; else order="B A"; fi
  for name in decideCert decideCertified; do
    for k in 8 10 12 16; do
      for arm in $order; do run "$arm" "$round" "$name" "$k"; done
    done
  done
done
