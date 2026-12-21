#!/bin/bash
# launch_rerun.sh JOB OUTNAME BASELINE_BIN CANDIDATE_BIN : unchanged rerun of the inconclusive fast workloads.
set -e
J=$1; O=$2; A=$3; B=$4
P=Hex.SignDetBench
HEXR_MEMMAX=16G hexr run $J -n -c 1 -- "cd /work/w22h-sd && python3 p6bin/p6collect.py --baseline $A --candidate $B --guard p6bin/guard --out /work/w22h-sd/bis/$O --target $P.Height.runReduce=2250000000 --target $P.Height.runCheck=2250000000 $P.runQueries $P.runSolvers $P.runSigns $P.Height.runReduce $P.Height.runCheck"
