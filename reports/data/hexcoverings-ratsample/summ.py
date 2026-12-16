import sys, statistics as st
from collections import defaultdict
# Columns trial,order,arm,case,ns,result; the result field has no commas.
keys = ["trial", "order", "arm", "case", "ns", "result"]
lines = open(sys.argv[1]).read().splitlines()[1:]
rows = [dict(zip(keys, l.split(",", 5))) for l in lines if l]
t = defaultdict(dict); res = defaultdict(set)
for r in rows:
    t[(r['case'], r['trial'])][r['arm']] = int(r['ns']); res[r['case']].add(r['result'])
print("rows:", len(rows), "trials:", len({r['trial'] for r in rows}))
print("result mismatches:", [c for c, s in res.items() if len(s) > 1])
cases = sorted({c for c, _ in t}, key=lambda c: (c.split('-')[0], int(c.split('-')[1]) if c.split('-')[1].isdigit() else 0, c))
def ratios(pred):
    out = defaultdict(list)
    for (c, tr), v in t.items():
        if pred(c) and 'A' in v and 'B' in v: out[tr].append((v['A'], v['B']))
    return [sum(b for _, b in l) / sum(a for a, _ in l) for l in out.values()]
for c in cases:
    if c.split('-')[0] in ('searchCoefficient', 'solveCoefficient'):
        rs = ratios(lambda x, c=c: x == c)
        a = st.median([v['A'] for (cc, _), v in t.items() if cc == c]) / 1e6
        b = st.median([v['B'] for (cc, _), v in t.items() if cc == c]) / 1e6
        print(f"{c}: A {a:.1f} ms  B {b:.1f} ms  B/A median {st.median(rs):.4f} range {min(rs):.4f}-{max(rs):.4f}")
rs = ratios(lambda c: c.startswith('solve-'))
print(f"solve corpus: per-trial total B/A median {st.median(rs):.4f} range {min(rs):.4f}-{max(rs):.4f} n={len(rs)}")
