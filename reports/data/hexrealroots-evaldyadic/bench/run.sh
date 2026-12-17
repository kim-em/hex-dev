#!/bin/bash
# AB then BA; lease one CPU in 96-191, pin only the bench process.
set -u
out=/var/tmp/w22q/bench; A=$HOME/rcf-scratch/w22/w22q/wt-main; B=$HOME/rcf-scratch/w22/w22q/wt-evd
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
for arm in A B B A; do
  r=$((r+1)); tree=${!arm}
  for spec in "hexrealroots_bench Hex.RealRootsBench.runCancellation" "hexrealroots_bench Hex.RealRootsBench.runSturmVarAt" "hexrealroots_bench Hex.RealRootsBench.runIsolateWellSep" "hexsturm_bench Hex.SturmBench.runReplay"; do
    set -- $spec; exe=$1; name=$2
    echo "{\"round\":$r,\"arm\":\"$arm\",\"cpu\":$cpu,\"bench\":\"$name\",\"uptime_before\":\"$(uptime)\"}" >> $out/log.jsonl
    (cd $tree && taskset -c $cpu .lake/build/bin/$exe run $name --export-file $out/$r-$arm-${name##*.}.json > $out/$r-$arm-${name##*.}.txt 2>&1); rc=$?
    echo "{\"round\":$r,\"arm\":\"$arm\",\"cpu\":$cpu,\"bench\":\"$name\",\"exit\":$rc,\"uptime_after\":\"$(uptime)\"}" >> $out/log.jsonl
  done
done
