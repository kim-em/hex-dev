#!/bin/bash
# Paired AB/BA of Repro15 on one leased core of hex-build.
# A = /work/w12gcd (02da82ea2, PR2), B = /work/w12gcdB (02da82ea2 + the image changes).
CAP=${CAP:-900}; F=${F:-w12repro/Repro15.lean}; OUT=$1; : > $OUT
for arm in ${ORDER:-A B B A}; do
  J=w12gcd; [ $arm = B ] && J=w12gcdB
  hexr run $J -n -c 1 -- "uptime; S=\$(date +%s%N); timeout $CAP taskset -c \$HEXR_CPUS lake env lean --setup .lake/build/ir/HexRealTactic/Tests.setup.json $F; rc=\$?; echo \"== arm $arm rc \$rc wall_ms \$(( (\$(date +%s%N)-S)/1000000 )) cpu \$HEXR_CPUS\"" > /dev/null
  until hexr status $J | grep -q 'done\|died'; do sleep 10; done
  hexr log $J all | grep -E "^ [0-9]|factors|== arm" >> $OUT
done
echo done >> $OUT
