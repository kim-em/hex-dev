import sys, statistics as st
from collections import defaultdict
keys = ["trial", "order", "arm", "case", "ns", "result"]
rows = [dict(zip(keys, l.split(",", 5))) for l in open(sys.argv[1]).read().splitlines()[1:] if l]
tot = defaultdict(lambda: defaultdict(int)); res = {}
for r in rows:
    op, rest = r['case'].split('-', 1)
    grp = 'corpus' if rest.startswith('corpus/') else 'targeted'
    tot[(op, grp, r['trial'])][r['arm']] += int(r['ns']); res[r['case']] = r['result']
for op in ['search', 'certify']:
    for grp in ['corpus', 'targeted']:
        rs = [v['B'] / v['A'] for (o, g, _), v in tot.items() if o == op and g == grp]
        a = st.median([v['A'] for (o, g, _), v in tot.items() if o == op and g == grp]) / 1e6
        print(f"{op} {grp} total: A {a:.1f} ms, B/A median {st.median(rs):.4f} range {min(rs):.4f}-{max(rs):.4f}")
print("chain sizes:", sorted({(c, r.rsplit(' ', 1)[-1]) for c, r in res.items() if 'chain' in r and c.startswith('certify')}, key=lambda x: x[0]))
