#!/bin/bash
OUT=/tmp/w12route1/chk; mkdir -p $OUT; : > $OUT/log
N="Hex.MvGcdBench.Matrix.runRationalGcd5d5 Hex.MvGcdBench.Matrix.runDenseGcd5d5 Hex.MvGcdBench.Matrix.runSparseStress12d16"
for x in AB-A AB-B BA-B BA-A; do
  J=w12gcd; [ ${x#*-} = B ] && J=w12dbg
  hexr run $J -n -c 1 -- "taskset -c \$HEXR_CPUS .lake/build/bin/hexmvgcd_bench run $N --export-file w12repro/chk-$x.json > /dev/null 2>&1; echo $x rc \$? cpu \$HEXR_CPUS; S=\$(date +%s%N); timeout 300 taskset -c \$HEXR_CPUS lake env lean --setup .lake/build/ir/HexRealTactic/Tests.setup.json w12repro/Repro15.lean >/dev/null 2>&1; echo $x repro15 rc \$? wall_ms \$(( (\$(date +%s%N)-S)/1000000 ))" > /dev/null
  until hexr status $J | grep -q 'done\|died'; do sleep 10; done
  hexr log $J all | grep -E "rc" >> $OUT/log
  hexr fetch $J w12repro/chk-$x.json $OUT/$x.json > /dev/null
done
echo done >> $OUT/log
