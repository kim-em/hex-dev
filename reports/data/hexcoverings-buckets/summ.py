import sys, statistics as st
from collections import defaultdict
# The result field (last) may contain commas: split the first five fields only.
keys = ["trial", "order", "arm", "case", "ns", "result"]
lines = open(sys.argv[1]).read().splitlines()[1:]
rows = [dict(zip(keys, l.split(",", 5))) for l in lines if l]
t = defaultdict(dict); res = defaultdict(set)
for r in rows:
    t[(r['case'], r['trial'])][r['arm']] = int(r['ns']); res[r['case']].add(r['result'])
bad = [c for c, s in res.items() if len(s) > 1]
print("result mismatches:", bad)
cases = sorted({c for c, _ in t})
def ratios(pred):
    out = defaultdict(list)
    for (c, tr), v in t.items():
        if pred(c) and 'A' in v and 'B' in v: out[tr].append((v['A'], v['B']))
    return [sum(b for _, b in l) / sum(a for a, _ in l) for l in out.values()]
for c in cases:
    if c.startswith('projectDense'):
        rs = ratios(lambda x, c=c: x == c)
        a = st.median([v['A'] for (cc, _), v in t.items() if cc == c]) / 1e6
        b = st.median([v['B'] for (cc, _), v in t.items() if cc == c]) / 1e6
        print(f"{c}: A {a:.1f} ms  B {b:.1f} ms  B/A median {st.median(rs):.4f} range {min(rs):.4f}-{max(rs):.4f}")
for g, pred in [("qe collins", lambda c: c.startswith('qe-Hex.CAD.Operator.collins')),
                ("qe mcCallum", lambda c: c.startswith('qe-Hex.CAD.Operator.mcCallum')),
                ("qe lazard", lambda c: c.startswith('qe-Hex.CAD.Operator.lazard')),
                ("qe all", lambda c: c.startswith('qe-')),
                ("solve all", lambda c: c.startswith('solve-'))]:
    rs = ratios(pred)
    print(f"{g}: per-trial total B/A median {st.median(rs):.4f} range {min(rs):.4f}-{max(rs):.4f} n={len(rs)}")
