"""Summaries of pairs.csv (run_pairs.sh) and psc.csv (psc_bench)."""
import csv, statistics as st, sys, collections

def pairs(path):
    rows = list(csv.DictReader(open(path)))
    by = collections.defaultdict(dict)
    for r in rows:
        by[(r['case'], r['trial'])][r['arm']] = r
    cases = []
    for r in rows:
        if r['case'] not in cases: cases.append(r['case'])
    print(f"{path}: {len(rows)} runs")
    print("case | trials | A median s | B median s | B/A median (min-max) | results agree")
    for c in cases:
        ts = sorted({t for (cc, t) in by if cc == c}, key=int)
        ra, rb, ratios, agree = [], [], [], True
        for t in ts:
            a, b = by[(c, t)].get('A'), by[(c, t)].get('B')
            if not a or not b: agree = False; continue
            bad = lambda x: x in ('timeout', 'empty', 'malformed', 'statustransform') or (x.startswith('status') and x != 'status0')
            ok = a['result'] == b['result'] and not bad(a['result'])
            agree &= ok
            ra.append(int(a['ns']) / 1e9); rb.append(int(b['ns']) / 1e9); ratios.append(rb[-1] / ra[-1])
        print(f"{c} | {len(ts)} | {st.median(ra):.2f} | {st.median(rb):.2f} | "
              f"{st.median(ratios):.3f} ({min(ratios):.3f}-{max(ratios):.3f}) | {agree}")

def psc(path):
    rows = list(csv.DictReader(open(path)))
    d = collections.defaultdict(list)
    for r in rows:
        d[(int(r['df']), int(r['dg']), int(r['j']), int(r['size']), r['method'])].append(int(r['ns_per_eval']))
    print(f"{path}: {len(rows)} measurements, all agree: {all(r['agree'] == 'true' for r in rows)}")
    print("df dg j size | laplace stopped full (median us) | laplace/stopped (min-max) | stopped/full")
    keys = sorted({k[:4] for k in d}, key=lambda k: (k[3], k[0], k[1]))
    for k in keys:
        L, S, F = (d[k + (m,)] for m in ('laplace', 'stopped', 'full'))
        rat = [l / s for l, s in zip(L, S)]
        print(f"{k[0]} {k[1]} {k[2]} {k[3]} | {st.median(L)/1e3:.1f} {st.median(S)/1e3:.1f} {st.median(F)/1e3:.1f} | "
              f"{st.median(rat):.2f} ({min(rat):.2f}-{max(rat):.2f}) | {st.median(S)/st.median(F):.3f}")
    by_size = collections.defaultdict(list)
    for k in keys:
        by_size[k[3]].append(st.median(d[k + ('laplace',)]) / st.median(d[k + ('stopped',)]))
    print("size | laplace/stopped median range over cases")
    for s in sorted(by_size): print(f"{s} | {min(by_size[s]):.2f}-{max(by_size[s]):.2f}")

for p in sys.argv[1:]:
    (psc if 'psc' in p else pairs)(p)
    print()
