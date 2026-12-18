import sys, statistics as st
from collections import defaultdict
keys = ["trial", "order", "arm", "case", "ns", "result"]
rows = [dict(zip(keys, l.split(",", 5))) for l in open(sys.argv[1]).read().splitlines()[1:] if l]
t = defaultdict(dict); res = defaultdict(set); order = []
for r in rows:
    t[(r['case'], r['trial'])][r['arm']] = int(r['ns']); res[r['case']].add(r['result'])
    if r['case'] not in order: order.append(r['case'])
print("result mismatches:", [c for c, s in res.items() if len(s) > 1])
for c in order:
    rs = [v['B'] / v['A'] for (cc, _), v in t.items() if cc == c and 'A' in v and 'B' in v and v['A'] > 0]
    a = st.median([v['A'] for (cc, _), v in t.items() if cc == c]) / 1e6
    b = st.median([v['B'] for (cc, _), v in t.items() if cc == c]) / 1e6
    print(f"{c}: A {a:.2f} ms  B {b:.2f} ms  B/A median {st.median(rs):.3f} range {min(rs):.3f}-{max(rs):.3f} n={len(rs)}")
