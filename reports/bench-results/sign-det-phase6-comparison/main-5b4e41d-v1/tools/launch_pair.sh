#!/bin/bash
# launch_pair.sh N BASELINE_BIN CANDIDATE_BIN : paired AB/BA bisect comparison on one leased core.
set -e
N=$1; A=$2; B=$3
P=Hex.SignDetBench
HEXR_MEMMAX=16G hexr run w22h-bis$N -n -c 1 -- "cd /work/w22h-sd && python3 p6bin/p6collect.py --baseline $A --candidate $B --guard p6bin/guard --out /work/w22h-sd/bis/$N --target $P.Height.runReduce=2250000000 --target $P.Height.runCheck=2250000000 $P.runMatrices $P.runQueries $P.runSolvers $P.runSigns $P.Height.runReduce $P.Height.runCheck $P.MaximalMatrix.runTensorCheck"
