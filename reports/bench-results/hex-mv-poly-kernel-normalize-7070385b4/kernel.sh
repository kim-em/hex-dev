#!/bin/bash
# Paired A B B A wall time of `lake lean` on modules that kernel-reduce
# MvPoly.Kernel.normalize. Usage: kabba.sh A_TREE B_TREE OUT_DIR; HEXR_CPUS names the leased CPU.
set -u
A=$(realpath "$1"); B=$(realpath "$2"); out=$(realpath -m "$3"); mkdir -p $out
mods="conformance/HexVirtualSubst/Conformance.lean conformance/HexCoverings/KernelModels.lean conformance/HexCoverings/KernelRefutations.lean"
echo "A=$(git -C $A rev-parse HEAD) B=$(git -C $B rev-parse HEAD) cpus=$HEXR_CPUS start=$(date -u +%FT%TZ) load=$(cut -d' ' -f1-3 /proc/loadavg)" > $out/meta.txt
for m in $mods; do
  for t in $A $B; do cmp -s $A/$m $t/$m || echo "MODULE DIFFERS $m" >> $out/meta.txt; done
  n=$(basename $(dirname $m))-$(basename $m .lean)
  for t in $A $B; do ( cd $t && d=$(mktemp -d -p $t) && TMPDIR=$d lake lean $m > /dev/null 2>&1; echo "warm $t $m exit $?" >> $out/meta.txt; rm -rf "$d" ); done
  i=0
  for arm in A B B A A B B A; do
    i=$((i+1)); [ $arm = A ] && t=$A || t=$B
    ( cd $t && d=$(mktemp -d -p $t) && s=$(date +%s.%N) && TMPDIR=$d taskset -c $HEXR_CPUS lake lean $m > $out/$n-$i-$arm.txt 2>&1; c=$?; e=$(date +%s.%N)
      echo "$n $i $arm exit $c wall $(echo "$e - $s" | bc) $(date -u +%FT%TZ) load=$(cut -d' ' -f1-3 /proc/loadavg)" >> $out/meta.txt; rm -rf "$d" )
  done
done
echo "end $(date -u +%FT%TZ)" >> $out/meta.txt
