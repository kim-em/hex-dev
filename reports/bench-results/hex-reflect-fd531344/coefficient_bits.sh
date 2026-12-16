#!/bin/bash
# Wall time of the whole `rcf` front end under `maxHeartbeats 1000` on
#   G1: ∀ x : ℝ, x ^ 2 + c > 0        G2: ∀ x y : ℝ, x ^ 2 + y ^ 2 + c > 0
# with c = 3 ^ K of the given size in bits, one file per goal, `lake lean` from the
# repository root. A control file that only imports HexRealTactic measures import cost.
# Usage: coefficient_bits.sh ARM TRIALS OUT.jsonl   (run from the repository root)
#   ARM is a label: `guarded` on the commit as is, `unguarded` after unguarded.patch.
set -u
arm=$1; trials=$2; out=$3
here=$(cd "$(dirname "$0")" && pwd)
work=$(mktemp -d "$PWD/.bench-coeff.XXXXXX")
export TMPDIR=$work
# bits of 3^K: K = largest exponent with (3^K).bit_length() <= 2^b
sizes="4:10 12:2584 14:10337 16:41348 18:165394 20:661577 22:2646311"
cat > "$work/Control.lean" <<L
import HexRealTactic
L
for t in $(seq 1 "$trials"); do
  for f in control $(for s in $sizes; do echo "G1:$s G2:$s"; done); do
    if [ "$f" = control ]; then g=control; b=0; k=0; src=$work/Control.lean; else
      g=${f%%:*}; rest=${f#*:}; b=${rest%%:*}; k=${rest#*:}
      src=$work/${g}_$b.lean
      if [ "$g" = G1 ]; then goal="∀ x : ℝ, x ^ 2 + (3 : ℝ) ^ ($k : ℕ) > 0"
      else goal="∀ x y : ℝ, x ^ 2 + y ^ 2 + (3 : ℝ) ^ ($k : ℕ) > 0"; fi
      printf 'import HexRealTactic\nset_option maxHeartbeats 1000 in\nexample : %s := by rcf\n' "$goal" > "$src"
    fi
    # The 2^22 rows run once, with a 900 s cap; G2 at 2^22 is not run unguarded.
    cap=600
    if [ "$b" = 22 ]; then
      [ "$t" -gt 1 ] && continue
      [ "$arm" = unguarded ] && [ "$g" = G2 ] && continue
      cap=900
    fi
    s=$(date +%s.%N)
    timeout "$cap" lake lean "$src" > "$work/out.txt" 2>&1; rc=$?
    e=$(date +%s.%N)
    msg=$(grep -m1 -oE "rcf: [^\"]{0,160}|error: [^\"]{0,160}" "$work/out.txt" | head -1 | python3 -c 'import json,sys; print(json.dumps(sys.stdin.read().strip()))')
    python3 - "$arm" "$t" "$g" "$b" "$k" "$rc" "$s" "$e" "$cap" "$msg" "${HEXR_CPUS:-}" >> "$out" <<'P'
import json, sys
arm, t, g, b, k, rc, s, e, cap, msg, cpus = sys.argv[1:]
print(json.dumps({"kind": "coefficient_bits", "arm": arm, "trial": int(t), "goal": g,
  "log2_bits": int(b), "exponent": int(k), "exit": int(rc), "timed_out": rc == "124",
  "cap_s": int(cap), "wall_s": round(float(e) - float(s), 3), "first_message": json.loads(msg),
  "cpus": cpus}))
P
  done
done
rm -rf "$work"
