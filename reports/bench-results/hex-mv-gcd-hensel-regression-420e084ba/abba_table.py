import json, sys, glob, os, math
# usage: abba_table.py <dir>  — summarise <exe>-<i>-<arm>.json A B B A exports
d = sys.argv[1]
def load(f):
    out = {}
    for r in json.load(open(f))['results']:
        fn = r['function']
        if 'trial_summaries' in r:
            for t in r['trial_summaries']:
                if t.get('ok_count', 0) > 0:
                    out[(fn, t['param'])] = t['median_per_call_nanos']
            out[(fn, 'hash')] = tuple(p.get('result_hash') for p in r['points'])
        else:
            if r.get('median_nanos') is not None:
                out[(fn, None)] = r['median_nanos']
            out[(fn, 'hash')] = r.get('observed_hash')
    return out
exes = sorted({os.path.basename(f).rsplit('-', 2)[0] for f in glob.glob(f'{d}/*-[1-4]-[AB].json')})
gm = lambda xs: math.exp(sum(map(math.log, xs)) / len(xs))
for e in exes:
    runs = {i: load(f'{d}/{e}-{i}-{a}.json') for i, a in [(1,'A'),(2,'B'),(3,'B'),(4,'A')] if os.path.exists(f'{d}/{e}-{i}-{a}.json')}
    if len(runs) < 4: print(f'## {e}: incomplete ({sorted(runs)})'); continue
    keys = sorted({k for k in runs[1] if k[1] != 'hash'} & {k for k in runs[2] if k[1] != 'hash'} & set(runs[3]) & set(runs[4]), key=str)
    funcs = {}
    for k in keys:
        a = gm([runs[1][k], runs[4][k]]); b = gm([runs[2][k], runs[3][k]])
        funcs.setdefault(k[0], []).append((k[1], a, b))
    print(f'## {e}: {len(funcs)} functions')
    print('| function | rungs | A (top) | B (top) | B/A top | B/A geomean | A-A spread | hash |')
    print('|---|---|---|---|---|---|---|---|')
    for fn, rows in sorted(funcs.items()):
        top = rows[-1] if rows[-1][0] is None else max(rows, key=lambda r: r[0])
        ratios = [b / a for _, a, b in rows]
        k = (fn, top[0]); spread = abs(math.log(runs[1][k] / runs[4][k]))
        h = 'same' if runs[1].get((fn,'hash')) == runs[2].get((fn,'hash')) == runs[3].get((fn,'hash')) == runs[4].get((fn,'hash')) else 'DIFF'
        fmt = lambda ns: f'{ns/1e6:.3f} ms' if ns >= 1e5 else f'{ns/1e3:.2f} µs'
        print(f'| {fn} | {len(rows)}{"" if top[0] is None else " (top "+str(top[0])+")"} | {fmt(top[1])} | {fmt(top[2])} | {top[2]/top[1]:.3f} | {gm(ratios):.3f} | {math.exp(spread):.3f} | {h} |')
