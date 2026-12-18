#!/bin/bash
# Phase-6 paired regression for hex-mv-factor. A = the Phase-4 baseline 56fddeba3, B = the branch head.
# Usage: run.sh A_TREE B_TREE OUT_DIR CPU, both trees with hexmvfactor_bench built;
# HEX_FLINT_BENCH_PYTHON names an interpreter with python-flint 0.9.0.
# Every Hex registration, adjacent arms in the order A B B A on one CPU, then the
# dense 4, 2, 3 comparator group against FLINT at each revision in both orders.
set -u
A=$(realpath "$1"); B=$(realpath "$2"); out=$(realpath -m "$3"); cpu=$4
mkdir -p "$out/binA" "$out/binB"
cp "$A/.lake/build/bin/hexmvfactor_bench" "$out/binA/"; cp "$B/.lake/build/bin/hexmvfactor_bench" "$out/binB/"
T="systemd-run --user --scope -q -p MemoryMax=32G -p MemorySwapMax=0 taskset -c $cpu"
log() { echo "$1 exit $2 $(date -u +%FT%TZ) load=$(cut -d' ' -f1-3 /proc/loadavg)" >> "$out/meta.txt"; }
echo "A=$(git -C "$A" rev-parse HEAD) B=$(git -C "$B" rev-parse HEAD) dirtyB=$(git -C "$B" status --porcelain | wc -l) cpus=$cpu start=$(date -u +%FT%TZ) load=$(cut -d' ' -f1-3 /proc/loadavg) flint=$($HEX_FLINT_BENCH_PYTHON -I -c 'import flint;print(flint.__version__)' 2>&1)" > "$out/meta.txt"
# Hex registrations only: the FLINT arms run the same external code at both revisions.
# Registrations present in both binaries; those only in B are recorded and not timed.
list_regs() { "$1" list 2>/dev/null | grep -o 'Hex\.MvFactorBench\.[A-Za-z0-9_.]*' | grep -v -e '\.runFlint' -e '\.Flint\.' | sort -u; }
list_regs "$out/binA/hexmvfactor_bench" > "$out/registrations-A.txt"
list_regs "$out/binB/hexmvfactor_bench" > "$out/registrations-B.txt"
comm -13 "$out/registrations-A.txt" "$out/registrations-B.txt" > "$out/registrations-B-only.txt"
comm -12 "$out/registrations-A.txt" "$out/registrations-B.txt" > "$out/registrations.txt"
rm -f "$out/registrations-A.txt" "$out/registrations-B.txt"
regs=$(cat "$out/registrations.txt")
i=0
for arm in A B B A; do
  i=$((i+1)); tree=$A; [ $arm = B ] && tree=$B
  ( cd "$tree" && $T "$out/bin$arm/hexmvfactor_bench" run $regs --outer-trials 1 \
      --export-file "$out/hexmvfactor_bench-$i-$arm.json" > "$out/hexmvfactor_bench-$i-$arm.txt" 2>&1 )
  log "hexmvfactor_bench $i $arm" $?
done
p=Hex.MvFactorBench
for arm in A B; do
  tree=$A; [ $arm = B ] && tree=$B
  ( cd "$tree" && $T "$out/bin$arm/hexmvfactor_bench" compare $p.runDense4r2e3 $p.runFlintDense4r2e3 \
      --export-file "$out/flint-Dense4r2e3-$arm.json" > "$out/flint-Dense4r2e3-$arm.txt" 2>&1 )
  log "flint-Dense4r2e3 $arm" $?
  ( cd "$tree" && $T "$out/bin$arm/hexmvfactor_bench" compare $p.runFlintDense4r2e3 $p.runDense4r2e3 \
      --export-file "$out/flint-Dense4r2e3-$arm-rev.json" > "$out/flint-Dense4r2e3-$arm-rev.txt" 2>&1 )
  log "flint-Dense4r2e3-rev $arm" $?
  ( cd "$tree" && $T "$out/bin$arm/hexmvfactor_bench" run $p.Flint.runFlintOverhead \
      --export-file "$out/flint-overhead-$arm.json" > "$out/flint-overhead-$arm.txt" 2>&1 )
  log "flint-overhead $arm" $?
done
rm -rf "$out/binA" "$out/binB"
echo "end $(date -u +%FT%TZ)" >> "$out/meta.txt"
grep -rl "$out/" "$out" | xargs -r sed -i "s|$out/||g"
