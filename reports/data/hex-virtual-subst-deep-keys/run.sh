#!/usr/bin/env bash
# Deep-formula equality stack check (issue #11913).
#
# Deep.lean is a compiled driver over HexVirtualSubst. To build it, add a scratch target to
# lakefile.lean (not committed):
#   lean_exe deepkeys where
#     srcDir := "reports/data/hex-virtual-subst-deep-keys"
#     root := `Deep
# then `lake build deepkeys`.
#
# Usage: run.sh EXE LABEL >> runs.tsv
# runs.tsv holds the retained runs: `base` is the executable built before this change (derived
# `BEq` on simplifier keys and chain children), `fix` the one built with it (`Formula.eqv`).
# Each run is capped at 32G; `8M` rows set LEAN_STACK_SIZE_KB=8192, `default` rows leave the
# runtime's stack size. Output columns: label, stack, mode, k, exit status, result line, and
# wall seconds with max RSS kB.
exe=$1; label=$2
run() { # stack mode k
  local env=(env -u LEAN_STACK_SIZE_KB)
  [ "$1" = 8M ] && env=(env LEAN_STACK_SIZE_KB=8192)
  local out
  out=$( (ulimit -c 0; systemd-run --user --scope -q -p MemoryMax=32G -p MemorySwapMax=0 \
    "${env[@]}" timeout 900 /usr/bin/time -f 'TIME %e %M' "$exe" "$2" "$3") 2>&1 )
  local rc=$?
  local res t
  res=$(printf '%s\n' "$out" | grep -E '^k=|Stack overflow' | head -1)
  t=$(printf '%s\n' "$out" | grep '^TIME' | tail -1)
  printf '%s\t%s\t%s\t%s\t%s\t%s\t%s\n' "$label" "$1" "$2" "$3" "$rc" "$res" "${t#TIME }"
}
for k in 100000 300000 1000000; do
  for m in simp comb2 comb35; do run 8M $m $k; done
done
for k in 20000000 30000000; do run default simp $k; done
