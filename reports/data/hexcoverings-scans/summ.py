"""Summarize run_pairs.sh output: per-case B/A ratios of paired trials.

Usage: python3 summ.py <out prefix>
"""
import csv
import statistics
import sys
from collections import defaultdict

P = sys.argv[1]


def med(xs):
    return statistics.median(xs)


def paired(rows, key, val):
    d = defaultdict(dict)
    for r in rows:
        d[(r["trial"], key(r))][r["arm"]] = d[(r["trial"], key(r))].get(r["arm"], 0) + val(r)
    per = defaultdict(list)
    for (t, k), v in d.items():
        if "A" in v and "B" in v:
            per[k].append((v["A"], v["B"]))
    return per


def report(name, per):
    print(f"== {name}")
    ratios = []
    for k in sorted(per):
        rs = [b / a for a, b in per[k]]
        ratios.append(med(rs))
        print(f"  {k}: A median {med([a for a, _ in per[k]]) / 1e6:.1f} ms, "
              f"B/A median {med(rs):.3f} range {min(rs):.3f}-{max(rs):.3f} (n={len(rs)})")
    if ratios:
        print(f"  per-case medians {min(ratios):.3f}-{max(ratios):.3f}, median {med(ratios):.3f}")
    tot = defaultdict(lambda: defaultdict(float))
    for k in per:
        for i, (a, b) in enumerate(per[k]):
            tot[i]["A"] += a
            tot[i]["B"] += b
    rs = [v["B"] / v["A"] for v in tot.values()]
    if rs:
        print(f"  total B/A per trial: {', '.join(f'{r:.3f}' for r in rs)}")


rep = list(csv.DictReader(open(P + "-replay.csv")))
report("replay suite (per case, declarations summed)", paired(rep, lambda r: r["case"], lambda r: int(r["ns"])))
cor = list(csv.DictReader(open(P + "-corpus.csv")))
report("corpus refutations", paired(cor, lambda r: r["case"], lambda r: int(r["ns"])))
prof = [l.strip().split(",") for l in open(P + "-profile.csv")][1:]
whole = [dict(trial=f[0], arm=f[2], ns=f[-1]) for f in prof if f[3] == "whole"]
hashes = {(f[0], f[2]): f[-1] for f in prof if f[3] == "hash"}
report("imo1964p2 whole kernel check (CPU time)", paired(whole, lambda r: "imo1964p2", lambda r: int(r["ns"])))
print("  certificate hashes:", sorted(set(hashes.values())))
