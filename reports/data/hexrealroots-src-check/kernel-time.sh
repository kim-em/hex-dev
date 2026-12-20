#!/bin/bash
# Usage: ktime.sh ORDER OUT TREE_A TREE_B FILE...  (ORDER e.g. ABBA). Lease one CPU in 96-191,
# pin only the measured `lake lean` run, record CPU and load before/after every run.
set -u
order=$1; out=$(realpath -m "$2"); declare -A tree=([A]=$3 [B]=$4); shift 4; files="$*"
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
r=0
for arm in $(echo "$order" | grep -o .); do
  r=$((r+1)); cd "${tree[$arm]}" || exit 1
  for f in $files; do
    t=$(mktemp -d -p /var/tmp hexk.XXXX)
    u0=$(uptime); s=$(date +%s.%N)
    TMPDIR=$t LAKE_ARTIFACT_CACHE=false systemd-run --user --scope --quiet -p MemoryMax=32G -p MemorySwapMax=0 taskset -c "$cpu" lake lean "$f" -- -Dprofiler=true > "$t/o" 2>&1; rc=$?
    e=$(date +%s.%N); u1=$(uptime)
    tc=$(grep -A40 "cumulative profiling" "$t/o" | grep -E "^\s+type checking" | awk '{print $3}'); it=$(grep -A40 "cumulative profiling" "$t/o" | grep -E "^\s+interpretation" | awk '{print $2}'); tcs=$(grep -E "^type checking took" "$t/o" | awk '{print $4}' | paste -sd,)
    [ $rc = 0 ] || cp "$t/o" "$out.err.$arm.$r.$(basename $f)"
    echo "{\"order\":\"$order\",\"arm\":\"$arm\",\"round\":$r,\"cpu\":$cpu,\"file\":\"$f\",\"exit\":$rc,\"wall_s\":$(python3 -c "print(round($e-$s,3))"),\"type_checking\":\"$tc\",\"interpretation\":\"$it\",\"type_checking_each\":\"$tcs\",\"load_before\":\"$u0\",\"load_after\":\"$u1\"}" >> "$out"
    rm -rf "$t"
  done
done
