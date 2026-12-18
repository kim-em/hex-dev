#!/usr/bin/env bash
# Calibration runs of the kernel Laplace work estimate (`LaplaceCalibrate.lean`), from the
# repository root of a tree built with `harness-lakefile.patch`. Each job is one process pinned
# to one automatically selected CPU (`scripts/bench/idle_core.py`), trial-major, with the job
# order reversed on odd trials; every completed line is appended to `calibrate.csv`, and a job
# that fails is recorded with its exit status (`exit124` for the timeout).
set -u -o pipefail
out=reports/data/hexcoverings-laplace-work/calibrate.csv
exe=.lake/build/bin/hexcoverings_laplace_calibrate
trials=${TRIALS:-3}
jobs=(dense1 dense2 dense3 dense4 sparse3 sparse4 sparse5 sparse6 sparse7 sparse8 wide2 wide3 wide4 corpus)
[ -s "$out" ] || echo "trial,job,level,size,nodes,products,dets,ns,cpu" > "$out"
for ((t = 0; t < trials; t++)); do
  if ((t % 2)); then order=($(printf '%s\n' "${jobs[@]}" | tac)); else order=("${jobs[@]}"); fi
  for j in "${order[@]}"; do
    cpu=$(python3 scripts/bench/idle_core.py)
    timeout "${TIMEOUT:-1800}" lake env taskset -c "$cpu" "$exe" "$t" "$j" | sed "s/\$/,$cpu/" >> "$out"
    rc=$?
    ((rc == 0)) || echo "$t,$j,,,,,,exit$rc,$cpu" >> "$out"
  done
done
# The dense family of main degree 5 (about 10 minutes of kernel time) runs once.
if [ "${DENSE5:-1}" = 1 ]; then
  cpu=$(python3 scripts/bench/idle_core.py)
  timeout 3600 lake env taskset -c "$cpu" "$exe" 0 dense5 | sed "s/\$/,$cpu/" >> "$out"
  rc=$?
  ((rc == 0)) || echo "0,dense5,,,,,,exit$rc,$cpu" >> "$out"
fi
