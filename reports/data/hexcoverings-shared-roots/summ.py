"""Summarize run_pairs.sh output: per case, the median and range of the paired B/A ratios,
and whether the two arms printed the same result field in every trial (a hash of the
refutation certificate's Lean literal; for HexCAD, the operator and cell counts).
Usage: python3 summ.py pairs.csv"""
import csv, statistics, sys
from collections import defaultdict

rows = list(csv.DictReader(open(sys.argv[1])))
t = defaultdict(dict)
res = defaultdict(set)
for r in rows:
    if r["arm"] not in ("A", "B"):
        sys.exit(f"bad arm in {r}")
    key = (r["case"], r["trial"])
    if r["arm"] in t[key]:
        sys.exit(f"duplicate {key} {r['arm']}")
    t[key][r["arm"]] = int(r["ns"])
    res[r["case"]].add(r["result"])
cases = sorted({c for c, _ in t}, key=lambda c: [k for k in t if k[0] == c][0])
order = []
for r in rows:
    if r["case"] not in order:
        order.append(r["case"])
bad = 0
print("case,pairs,medianA_s,medianB_s,median_B/A,min,max,same_result")
for c in order:
    ratios, As, Bs = [], [], []
    for (cc, tr), v in t.items():
        if cc != c:
            continue
        if set(v) != {"A", "B"}:
            sys.exit(f"incomplete pair {cc} trial {tr}")
        ratios.append(v["B"] / v["A"]); As.append(v["A"]); Bs.append(v["B"])
    same = len(res[c]) == 1
    bad += not same
    print(f"{c},{len(ratios)},{statistics.median(As)/1e9:.3f},{statistics.median(Bs)/1e9:.3f},"
          f"{statistics.median(ratios):.3f},{min(ratios):.3f},{max(ratios):.3f},{same}")
sys.exit(1 if bad else 0)
