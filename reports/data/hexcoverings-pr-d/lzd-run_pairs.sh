#!/usr/bin/env bash
# Paired AB/BA timing on one leased CPU. Usage: run_pairs.sh <binA> <binB> <out.csv> [trials]
# binA/binB are "dir:exe" (the exe is run from dir with the trial, order and arm arguments,
# then the words of $CASES).
set -u
A=$1; B=$2; OUT=$3; TRIALS=${4:-6}
mkdir -p /var/tmp/hex-cpu-locks
cpus=$(python3 -I - <<'PYEOF'
import time
def snap():
    d = {}
    for l in open("/proc/stat"):
        f = l.split()
        if f[0].startswith("cpu") and f[0] != "cpu":
            v = list(map(int, f[1:])); d[int(f[0][3:])] = (sum(v), v[3] + v[4])
    return d
a = snap(); time.sleep(1); b = snap()
busy = {c: 1 - (b[c][1] - a[c][1]) / max(1, b[c][0] - a[c][0]) for c in range(96, 192) if c in a}
print(" ".join(str(c) for c in sorted(busy, key=busy.get)))
PYEOF
)
cpu=
for c in $cpus; do exec 8>"/var/tmp/hex-cpu-locks/$c.lock"; if flock -n 8; then cpu=$c; break; fi; exec 8>&-; done
[ -n "$cpu" ] || { echo "no free CPU" >&2; exit 1; }
set -o noclobber
{ echo "trial,order,arm,case,ns,result" > "$OUT"; } 2>/dev/null || { echo "$OUT exists" >&2; exit 1; }
set +o noclobber
echo "cpu $cpu start $(date -u +%FT%TZ) load $(cut -d' ' -f1-3 /proc/loadavg)" > "$OUT.meta"
FAILED=0
runarm() { # trial order arm spec
  local dir=${4%%:*} exe=${4#*:}
  echo "trial $1 arm $3 load-before $(cut -d' ' -f1-3 /proc/loadavg)" >> "$OUT.meta"
  (cd "$dir" && systemd-run --user --scope --quiet -p MemoryMax=32G -p MemorySwapMax=0 taskset -c "$cpu" "$exe" "$1" "$2" "$3" $CASES) \
    >> "$OUT" 2>> "$OUT.err" || { echo "FAILED trial $1 arm $3" >> "$OUT.err"; FAILED=1; }
  echo "trial $1 arm $3 load-after $(cut -d' ' -f1-3 /proc/loadavg)" >> "$OUT.meta"
}
for ((t = 0; t < TRIALS; t++)); do
  if ((t % 2 == 0)); then runarm $t AB A "$A"; runarm $t AB B "$B"
  else runarm $t BA B "$B"; runarm $t BA A "$A"; fi
done
echo "end $(date -u +%FT%TZ)" >> "$OUT.meta"
exit "$FAILED"
