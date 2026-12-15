#!/bin/bash
# Paired A/B of reading a shell point's coordinates once per probe:
# A = 24e162b1e (the code of the parent commit), B = 720c6b2a2. Both built with
# `lake build hexmvfactor_bench`. Adjacent arms, AB then BA, one
# automatically selected CPU. Usage: run.sh A B OUT
A=$1; B=$2; OUT=$3; mkdir -p $OUT
export LEAN_BENCH_HOST=dev-desktop
CPU=$(python3 scripts/bench/idle_core.py); echo "cpu $CPU" > $OUT/host.txt; uptime >> $OUT/host.txt
N=$(cat $OUT/names.txt)
for order in AB BA; do
  for arm in $(echo $order | fold -w1); do
    BIN=$A; [ $arm = B ] && BIN=$B
    taskset -c $CPU $BIN run $N --export-file $OUT/$order-$arm.json > $OUT/$order-$arm.txt 2>&1
    echo "$order-$arm rc $?" >> $OUT/host.txt
  done
done
uptime >> $OUT/host.txt
echo done >> $OUT/host.txt
