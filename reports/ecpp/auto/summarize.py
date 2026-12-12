"""Summarize a portfolio-*.json run by bit band: successes per arm, ECPP routes,
median tactic time and ECPP replay cost over the import-only baseline, failure
kinds, gains, losses and changed suggestions. Usage: summarize.py RUN.json"""
import json, sys, re, statistics as st
from collections import defaultdict
d = json.load(open(sys.argv[1]))
R = d['results']
def band(b):
    for lo, hi in [(60, 67), (74, 100), (107, 133), (164, 167), (197, 200), (231, 233), (255, 256),
                   (263, 266), (296, 299), (329, 333), (380, 384), (410, 410), (429, 432), (448, 448),
                   (480, 482), (509, 511)]:
        if lo <= b <= hi:
            return (lo, hi)
    return (b, b)
groups = defaultdict(list)
for r in R:
    groups[band(r['bits'])].append(r)
print('| bits | n | P ok | A ok | A via ECPP | A tactic s (median) | A ECPP replay s over baseline (median) |')
print('|---|---|---|---|---|---|---|')
tot = defaultdict(int)
for k in sorted(groups):
    g = groups[k]
    p = sum(r['arms']['P']['status'] == 'ok' for r in g)
    a = sum(r['arms']['A']['status'] == 'ok' for r in g)
    e = sum(r['arms']['A'].get('route') == 'ecpp' for r in g)
    tac = [r['arms']['A']['tactic_ns'] / 1e9 for r in g if 'tactic_ns' in r['arms']['A']]
    rep = [(r['arms']['A']['replay']['wall_ns'] - r['baseline']['wall_ns']) / 1e9 for r in g
           if r['arms']['A'].get('route') == 'ecpp' and r['arms']['A'].get('replay', {}).get('status') == 'ok']
    tot['n'] += len(g); tot['p'] += p; tot['a'] += a; tot['e'] += e
    f = lambda xs: f"{st.median(xs):.1f}" if xs else '–'
    lab = f"{k[0]}" if k[0] == k[1] else f"{k[0]}–{k[1]}"
    print(f"| {lab} | {len(g)} | {p} | {a} | {e} | {f(tac)} | {f(rep)} |")
print(f"| all | {tot['n']} | {tot['p']} | {tot['a']} | {tot['e']} | | |")
# failures and heartbeat errors
for arm in 'PA':
    kinds = defaultdict(int)
    for r in R:
        x = r['arms'][arm]
        if x['status'] == 'ok':
            continue
        e = x.get('error', '')
        m = re.search(r'timeout at `(.*?)`', e)
        kinds['heartbeat at ' + m.group(1) if m else ('exhausted' if 'exhausted' in e else x['status'] + ':' + e[:60])] += 1
    print(arm, dict(kinds))
gain = sorted((r['bits'], r['id']) for r in R if r['arms']['A']['status'] == 'ok' and r['arms']['P']['status'] != 'ok')
loss = sorted((r['bits'], r['id']) for r in R if r['arms']['P']['status'] == 'ok' and r['arms']['A']['status'] != 'ok')
changed = sorted((r['bits'], r['id']) for r in R if r['arms']['P']['status'] == 'ok' and r['arms']['A']['status'] == 'ok'
                 and r['arms']['P'].get('suggestion') != r['arms']['A'].get('suggestion'))
print('gain', len(gain), gain)
print('loss', loss)
print('changed', len(changed), 'min bits', min(changed)[0] if changed else None)
same_small = [r for r in R if r['bits'] <= 160 and r['arms']['P']['status'] == 'ok']
print('<=160 identical', sum(r['arms']['P'].get('suggestion') == r['arms']['A'].get('suggestion') for r in same_small), 'of', len(same_small))
rp = [r['arms'][a]['replay'] for r in R for a in 'PA' if 'replay' in r['arms'][a]]
print('replays', len(rp), 'ok', sum(x['status'] == 'ok' for x in rp))
er = [(r['arms']['A']['replay']['wall_ns'] - r['baseline']['wall_ns']) / 1e9 for r in R
      if r['arms']['A'].get('route') == 'ecpp' and 'replay' in r['arms']['A']]
pr = [(r['arms']['P']['replay']['wall_ns'] - r['baseline']['wall_ns']) / 1e9 for r in R
      if r['arms']['P'].get('route') == 'pocklington' and 'replay' in r['arms']['P']]
if er: print('ecpp replay over baseline', round(min(er), 1), round(st.median(er), 1), round(max(er), 1))
if pr: print('pock replay over baseline', round(min(pr), 1), round(st.median(pr), 1), round(max(pr), 1))
ecppok = [r['arms']['A']['tactic_ns'] / 1e9 for r in R if r['arms']['A'].get('route') == 'ecpp' and 'tactic_ns' in r['arms']['A']]
if ecppok: print('A ecpp tactic s', round(min(ecppok), 1), round(st.median(ecppok), 1), round(max(ecppok), 1))
hb = [r['arms']['A']['heartbeats'] / 1000 for r in R if r['arms']['A'].get('route') == 'ecpp' and 'heartbeats' in r['arms']['A']]
if hb: print('A ecpp heartbeats (x1000)', int(min(hb)), int(st.median(hb)), int(max(hb)))
print('cpus', sorted(set(r['cpu'] for r in R)), 'load', round(min(r['load'][0] for r in R)), round(max(r['load'][0] for r in R)))
