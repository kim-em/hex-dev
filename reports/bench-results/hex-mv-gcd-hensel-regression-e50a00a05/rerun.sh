#!/bin/bash
# The one unchanged rerun of the four registrations above 1.04x in the paired run.
# Usage: rerun.sh A_TREE B_TREE OUT_DIR, both trees built; HEXR_CPUS names the leased CPU.
set -u
A=$(realpath "$1"); B=$(realpath "$2"); out=$(realpath -m "$3")
mkdir -p "$out/binA" "$out/binB"
for e in hexmvgcd_bench hexmvhensel_bench; do cp "$A/.lake/build/bin/$e" "$out/binA/"; cp "$B/.lake/build/bin/$e" "$out/binB/"; done
echo "A=$(git -C "$A" rev-parse HEAD) B=$(git -C "$B" rev-parse HEAD) cpus=$HEXR_CPUS start=$(date -u +%FT%TZ) load=$(cut -d' ' -f1-3 /proc/loadavg)" > "$out/meta.txt"
for spec in hexmvgcd_bench:runFlintRepeatedGcd4e2m21 hexmvgcd_bench:runFlintCofactor64 \
    hexmvgcd_bench:runFlintDense4d5 hexmvhensel_bench:runCoefficientSize; do
  e=${spec%%:*}; f=${spec#*:}
  i=0
  for arm in A B B A; do
    i=$((i+1)); tree=$A; [ $arm = B ] && tree=$B
    ( cd "$tree" && taskset -c $HEXR_CPUS "$out/bin$arm/$e" run --filter "$f" --outer-trials 1 \
        --export-file "$out/$f-$i-$arm.json" > "$out/$f-$i-$arm.txt" 2>&1 )
    echo "$f $i $arm exit $? $(date -u +%FT%TZ) load=$(cut -d' ' -f1-3 /proc/loadavg)" >> "$out/meta.txt"
  done
done
rm -rf "$out/binA" "$out/binB"
echo "end $(date -u +%FT%TZ)" >> "$out/meta.txt"
