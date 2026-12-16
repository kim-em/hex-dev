#!/usr/bin/env python3
"""Print per-param pct changes from guard-*.json for each given out dir; also log-sum chain vs direct."""
import json, sys, math
from pathlib import Path
res = {}
for d in sys.argv[1:]:
    for g in sorted(Path(d).glob('guard-*.json')):
        j = json.loads(g.read_text())
        f = j['function'].removeprefix('Hex.SignDetBench.')
        res.setdefault(f, {})[d] = {c['param']: c['pct_change'] for c in j['comparisons']}
        print(f"{Path(d).name:>3} {f:24} " + " ".join(f"{c['param']}:{c['pct_change']:+.1f}{'R' if c['status']=='regression' else ''}" for c in j['comparisons']))
dirs = sys.argv[1:]
print('--- chained product of pairs (%)')
for f, by in res.items():
    if all(d in by for d in dirs):
        ps = by[dirs[0]].keys()
        print(f"{f:24} " + " ".join(f"{p}:{(math.prod(1+by[d][p]/100 for d in dirs)-1)*100:+.1f}" for p in ps))
