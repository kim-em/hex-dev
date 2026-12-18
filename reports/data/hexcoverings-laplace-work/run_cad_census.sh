#!/usr/bin/env bash
# `hexcad_laplace_census` on every HexCAD corpus case under each operator, from the repository
# root of a tree built with `harness-lakefile.patch`; one process per run, pinned to one
# automatically selected CPU. Lines go to `cad-census.jsonl`; a failed run is recorded with its
# exit status (124 for the timeout).
set -u -o pipefail
out=reports/data/hexcoverings-laplace-work/cad-census.jsonl
exe=.lake/build/bin/hexcad_laplace_census
cases=$(grep -o '⟨"[^"]*"' conformance/HexCAD/Corpus.lean | cut -c3- | tr -d '"')
for c in $cases; do
  for op in lazard mcCallum collins; do
    cpu=$(python3 scripts/bench/idle_core.py)
    line=$(timeout "${TIMEOUT:-1800}" lake env taskset -c "$cpu" "$exe" "$c" "$op")
    rc=$?
    if ((rc == 0)); then echo "$line" >> "$out"
    else echo "{\"case\": \"$c\", \"requested\": \"$op\", \"exit\": $rc}" >> "$out"; fi
  done
done
