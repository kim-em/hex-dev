#!/usr/bin/env bash
# Arms: A = 8594126ce1 with #12321 reverted (b8072b9157); B = 8594126ce1 (main 8f24b89880 plus the bench ladders).
# Run from a repository root; the .txt console copies were not retained here because they name the host.
# Paired AB/BA timing of the two arms. No slot: one CPU chosen by
# scripts/bench/idle_core.py, recorded, pinned for the timing process only
# (children inherit the affinity).
set -uo pipefail
O=${O:?scratch directory holding the arm executables bench-A and bench-B}
P=Hex.VirtualSubst.Bench
QE="$P.qeChain $P.qeInner $P.qeBlocks $P.decideReflect $P.decideCertified"
cpu=$(python3 scripts/bench/idle_core.py)
[[ "$cpu" =~ ^[0-9]+$ ]] || { echo "idle_core.py gave no CPU: $cpu" >&2; exit 1; }
echo "cpu=$cpu start=$(date -Is)" | tee -a "$O/runs.txt"
run() { # arm round group names... ; ceiling
  local arm=$1 round=$2 group=$3 ceil=$4; shift 4
  echo "round $round arm $arm group $group start $(date -Is) load $(cut -d' ' -f1-3 /proc/loadavg)" >> "$O/runs.txt"
  systemd-run --user --scope -q -p MemoryMax=32G -p MemorySwapMax=0 \
    taskset -c "$cpu" "$O/bench-$arm" run "$@" --param-schedule doubling --param-floor 16 \
      --param-ceiling "$ceil" --export-file "$O/r${round}-${arm}-${group}.json" \
      > "$O/r${round}-${arm}-${group}.txt" 2>&1
  echo "round $round arm $arm group $group rc=$? end $(date -Is)" >> "$O/runs.txt"
}
for round in 1 2; do
  if [ "$round" = 1 ]; then order="A B"; else order="B A"; fi
  for arm in $order; do
    run "$arm" "$round" qe 128 $QE
    run "$arm" "$round" refute 64 $P.produceRefuteChain
  done
done
