#!/bin/bash
# `decide +kernel` on a long `Nat` fold: wall time to `(kernel) deterministic timeout` and peak
# resident memory, by `maxHeartbeats`. Plain Lean, no imports.
# Usage: kernel_fold.sh OUT.jsonl   (run from the repository root)
set -u
out=$1
work=$(mktemp -d "$PWD/.bench-kernel.XXXXXX")
export TMPDIR=$work
for hb in 1000 4000 16000 50000 100000 200000; do
  cat > "$work/Fold.lean" <<L
def f : Nat → Nat → Nat
  | 0, a => a
  | n+1, a => f n ((a * 7 + 3) % 1000003)

set_option maxHeartbeats $hb in
theorem t : f 3000000 1 ≠ 0 := by decide +kernel
L
  cap=900
  s=$(date +%s.%N)
  /usr/bin/time -f "%M" -o "$work/rss" timeout "$cap" lake env lean "$work/Fold.lean" > "$work/out.txt" 2>&1; rc=$?
  e=$(date +%s.%N)
  rss=$(tail -1 "$work/rss" 2>/dev/null | grep -E '^[0-9]+$' || echo null)
  msg=$(grep -m1 -oE "\(kernel\)[^\"]{0,80}|error: [^\"]{0,120}" "$work/out.txt" | head -1 | python3 -c 'import json,sys; print(json.dumps(sys.stdin.read().strip()))')
  python3 - "$hb" "$rc" "$s" "$e" "$cap" "$rss" "$msg" "${HEXR_CPUS:-}" >> "$out" <<'P'
import json, sys
hb, rc, s, e, cap, rss, msg, cpus = sys.argv[1:]
print(json.dumps({"kind": "kernel_fold", "maxHeartbeats": int(hb), "exit": int(rc),
  "timed_out": rc == "124", "cap_s": int(cap), "wall_s": round(float(e) - float(s), 3),
  "peak_rss_kb": None if rss == "null" else int(rss), "first_message": json.loads(msg),
  "cpus": cpus}))
P
done
rm -rf "$work"
