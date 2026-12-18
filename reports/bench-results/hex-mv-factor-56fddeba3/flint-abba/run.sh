#!/bin/bash
# HexMvFactor vs FLINT fmpz_mpoly_factor on the SPEC's target rungs, at the tree's HEAD.
# Each rung: Hex arm and FLINT arm on the leased CPU, order alternating by round (AB, BA, ...),
# plus the FLINT framing overhead once per round. Everything retained in $D.
set -u
# Run from the tree root with hexmvfactor_bench built.
D=$1; mkdir -p $D; cpu=$HEXR_CPUS
# HEX_FLINT_BENCH_PYTHON names an interpreter with python-flint 0.9.0.
B=.lake/build/bin/hexmvfactor_bench
RUNGS=${RUNGS:-"Dense2r2e2 Dense2r2e4 Dense2r2e6 Dense2r3e4 Dense3r2e2 Dense3r2e3 Dense3r2e4 Dense4r2e2 Dense4r2e3 Repeated2e2m21 Repeated2e4m21 Repeated3e2m21 Repeated3e2m3 Repeated3e1m123 Repeated3e3m21 Repeated4e1m21 Repeated4e1m123 Repeated4e2m21"}
one() { # name file
  echo "UP|$2|$cpu|$(uptime)" >> $D/uptime.txt
  systemd-run --user --scope -q -p MemoryMax=32G -p MemorySwapMax=0 taskset -c $cpu $B run $1 > $D/$2.txt 2>&1
  echo "rc=$?" >> $D/$2.txt
  echo "UP|$2|after|$cpu|$(uptime)" >> $D/uptime.txt
}
for r in $(seq ${START:-1} ${ROUNDS:-4}); do
  one Hex.MvFactorBench.Flint.runFlintOverhead r$r-overhead
  for g in $RUNGS; do
    if (( r % 2 )); then one Hex.MvFactorBench.run$g r$r-hex-$g; one Hex.MvFactorBench.runFlint$g r$r-flint-$g
    else one Hex.MvFactorBench.runFlint$g r$r-flint-$g; one Hex.MvFactorBench.run$g r$r-hex-$g; fi
  done
  echo "ROUND $r DONE"
done
echo MF DONE
