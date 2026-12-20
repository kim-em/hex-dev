#!/bin/bash
# Paired AB/BA of the HexMvGcd and HexMvFactor benches on one exact leased core of hex-build.
CORE=$1; OUT=$2; mkdir -p $OUT; : > $OUT/log
for order in AB BA; do
  for arm in $(echo $order | fold -w1); do
    J=w12gcd; [ $arm = B ] && J=w12gcdB
    hexr run $J -n -c 1 -- "export LEAN_BENCH_HOST=hex-build; uptime; taskset -c \$HEXR_CPUS .lake/build/bin/hexmvgcd_bench run \$(cat w12repro/gcdnames.txt) --export-file w12repro/g-$order-$arm.json > w12repro/g-$order-$arm.txt 2>&1; echo g rc \$? cpu \$HEXR_CPUS; taskset -c \$HEXR_CPUS .lake/build/bin/hexmvfactor_bench run \$(cat w12repro/factornames.txt) --export-file w12repro/f-$order-$arm.json > w12repro/f-$order-$arm.txt 2>&1; echo f rc \$?; uptime" > /dev/null
    until hexr status $J | grep -q 'done\|died'; do sleep 10; done
    hexr log $J all | grep -E "rc|load" >> $OUT/log
    for k in g f; do hexr fetch $J w12repro/$k-$order-$arm.json $OUT/ > /dev/null; done
  done
done
echo done >> $OUT/log
