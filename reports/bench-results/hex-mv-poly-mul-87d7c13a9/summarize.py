import json, glob, os, sys, collections
out = sys.argv[1]
def fmt(ns):
    if ns is None: return "-"
    if ns >= 1e9: return f"{ns/1e9:.3g} s"
    if ns >= 1e6: return f"{ns/1e6:.3g} ms"
    if ns >= 1e3: return f"{ns/1e3:.3g} us"
    return f"{ns:.3g} ns"
rows = collections.OrderedDict()
names = sorted({os.path.basename(f).rsplit('-blk', 1)[0] for f in glob.glob(f"{out}/*-blk1-A.json")})
for name in names:
    for blk, arm in [(1, 'A'), (1, 'B'), (2, 'B'), (2, 'A')]:
        f = f"{out}/{name}-blk{blk}-{arm}.json"
        try:
            d = json.load(open(f))
        except Exception as e:
            continue
        for r in d['results']:
            fn = r['function'].split('.')[-1]
            if r.get('kind') == 'parametric':
                for ts in r['trial_summaries']:
                    key = (name, fn, ts['param'])
                    rows.setdefault(key, []).append((arm, ts['median_per_call_nanos'], r['points'][0]['result_hash'] if False else None))
                continue
            if r.get('kind') == 'fixed' or 'median_nanos' in r:
                key = (name, fn, '')
                rows.setdefault(key, []).append((arm, r.get('median_nanos'), r.get('expected_hash_check', {}).get('status')))
            else:
                for pt in r.get('points', []):
                    key = (name, fn, pt.get('param'))
                    rows.setdefault(key, []).append((arm, pt.get('per_call_nanos') or pt.get('median_nanos'), None))
for (name, fn, param), vals in rows.items():
    a = [v for arm, v, _ in vals if arm == 'A' and v]
    b = [v for arm, v, _ in vals if arm == 'B' and v]
    ratio = (sum(b) / len(b)) / (sum(a) / len(a)) if a and b else None
    hashes = ",".join(sorted({str(h) for _, _, h in vals}))
    print(f"| {fn} {param} | " + " | ".join(f"{arm} {fmt(v)}" for arm, v, _ in vals) + f" | B/A {ratio:.3f} | {hashes} |" if ratio else f"| {fn} {param} | {vals}")
