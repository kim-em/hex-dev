# Compiled timings from ctime.sh rounds: per input and measured call, the median over the rounds
# of each run (the first round of each run is dropped as warm-up), and the ratio of the medians
# over all kept rounds, B / A.
import json, sys, statistics, collections
keys = ["chain_check_ns", "kron_check_ns", "certify_ns", "checkFor_packed_ns", "checkFor_point_ns"]
d = collections.defaultdict(lambda: collections.defaultdict(list))
per_run = collections.defaultdict(list)
for l in open(sys.argv[1]):
    r = json.loads(l)
    if not r["ok"]: print("NOT OK", r); continue
    if r["round"] == 0: continue
    for k in [k for k in keys if k in r]:
        d[(r["fam"], k)][r["arm"]].append(r[k])
        per_run[(r["fam"], k, r["arm"], r["run"])].append(r[k])
for (fam, k), arms in sorted(d.items()):
    a, b = statistics.median(arms["A"]), statistics.median(arms["B"])
    runs = {key[2] + str(key[3]): round(statistics.median(v) / 1e6, 3)
            for key, v in sorted(per_run.items()) if key[0] == fam and key[1] == k}
    print(f"{fam}\t{k}\tmedianA={a/1e6:.3f}ms\tmedianB={b/1e6:.3f}ms\tB/A={b/a:.3f}\truns={runs}")
