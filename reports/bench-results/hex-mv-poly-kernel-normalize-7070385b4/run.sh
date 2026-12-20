#!/bin/bash
# Paired A B B A check of the compiled Kernel.normalize / Kernel.denote change.
# A = bd8f336a5 (main) with this change's bench/HexMvPoly/Bench.lean copied in;
# B = the change: abba/ at fc4282dd9 (the first commit, before its rebase onto
# 0cb1a09d0), abba2/ at e5b327455 (constant-stack combine, compiled toList),
# abba3/ at 7070385b4 (insertion for short input). rerun.sh and rerun3.sh are
# the one unchanged reruns after abba/ and abba3/.
# Usage: run.sh A_TREE B_TREE OUT_DIR, both trees with the three bench
# executables built; HEXR_CPUS names the one leased CPU. Binaries are
# snapshotted first; arms run adjacent from their own tree.
set -u
A=$(realpath "$1"); B=$(realpath "$2"); out=$(realpath -m "$3"); mkdir -p $out/binA $out/binB
exes="hexmvpoly_bench hexvirtualsubst_bench hexcoverings_bench"
for e in $exes; do cp $A/.lake/build/bin/$e $out/binA/; cp $B/.lake/build/bin/$e $out/binB/; done
echo "A=$(git -C $A rev-parse HEAD) B=$(git -C $B rev-parse HEAD) cpus=$HEXR_CPUS start=$(date -u +%FT%TZ) load=$(cut -d' ' -f1-3 /proc/loadavg)" > $out/meta.txt
for e in $exes; do
  f=Hex; [ $e = hexmvpoly_bench ] && f=runKernel
  i=0
  for arm in A B B A; do
    i=$((i+1)); [ $arm = A ] && t=$A || t=$B
    ( cd $t && taskset -c $HEXR_CPUS $out/bin$arm/$e run --filter $f --outer-trials 1 \
        --export-file $out/$e-$i-$arm.json > $out/$e-$i-$arm.txt 2>&1 )
    echo "$e $i $arm exit $? $(date -u +%FT%TZ) load=$(cut -d' ' -f1-3 /proc/loadavg)" >> $out/meta.txt
  done
done
rm -rf $out/binA $out/binB
echo "end $(date -u +%FT%TZ)" >> $out/meta.txt
