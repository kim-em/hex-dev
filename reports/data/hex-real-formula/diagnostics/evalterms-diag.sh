#!/usr/bin/env bash
# evalTerms diagnostics: instructions and cycles per term by rung, ASLR on and off.
# Run from the repository root after `lake build hexrealformula_bench`, as
#   bash reports/data/hex-real-formula/diagnostics/evalterms-diag.sh CPU > OUT
set -euo pipefail
cpu="$1"
exe=.lake/build/bin/hexrealformula_bench
tmp=$(mktemp -d)
one() { # label prefix param
  taskset -c "$cpu" $2 perf stat -x, -e instructions:u,cycles:u -o "$tmp/stat" \
    "$exe" _child --bench Hex.RealFormula.Bench.evalTerms --param "$3" \
    --target-nanos 1000000000 --cache-mode warm > "$tmp/row"
  python3 - "$1" "$3" "$tmp/row" "$tmp/stat" <<'PY'
import json, sys
label, n, row, stat = sys.argv[1], int(sys.argv[2]), sys.argv[3], sys.argv[4]
r = json.loads(open(row).read().strip().splitlines()[-1])
s = {l.split(',')[2]: float(l.split(',')[0]) for l in open(stat) if l[:1].isdigit()}
calls = r['inner_repeats'] * n
print(json.dumps({"label": label, "param": n, "inner_repeats": r['inner_repeats'],
  "ns_per_term": r['per_call_nanos'] / n,
  "instructions_per_term": s['instructions:u'] / calls,
  "cycles_per_term": s['cycles:u'] / calls}))
PY
}
for n in 32 64 256 1024; do for k in 1 2 3; do one aslr "" "$n"; done; done
for k in 1 2 3 4 5 6; do one aslr "" 256; done
for k in 1 2 3 4 5 6; do one noaslr "setarch -R" 256; done
rm -r "$tmp"
