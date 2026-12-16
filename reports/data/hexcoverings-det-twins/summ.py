#!/usr/bin/env python3
"""Per-case medians and B/A ratios of run_pairs.sh CSVs.

Usage: summ.py FILE.csv...  The `collins/*` cases are also summed per trial and arm.
A `timeout` result is a censored sample (the arm ran at least `ns`)."""
import csv, statistics, sys
from collections import defaultdict

for path in sys.argv[1:]:
    rows = list(csv.DictReader(open(path)))
    by = defaultdict(lambda: defaultdict(list))
    res = defaultdict(set)
    tot = defaultdict(lambda: defaultdict(int))
    for r in rows:
        by[r['case']][r['arm']].append((int(r['trial']), int(r['ns']), r['result']))
        if r['result'] != 'timeout':
            res[r['case']].add(r['result'])
        if r['case'].startswith('collins/'):
            tot[r['arm']][int(r['trial'])] += int(r['ns'])
    print(f'== {path}')
    for case, arms in sorted(by.items()):
        if case.startswith('collins/'):
            continue
        line = [case]
        meds = {}
        for arm in ('A', 'B'):
            xs = arms.get(arm, [])
            cens = [ns for _, ns, rr in xs if rr == 'timeout']
            done = [ns for _, ns, rr in xs if rr != 'timeout']
            if done:
                meds[arm] = statistics.median(done)
                line.append(f'{arm} median {meds[arm] / 1e9:.6g} s (n={len(done)})')
            if cens:
                line.append(f'{arm} timeout x{len(cens)} at >= {min(cens) / 1e9:.0f} s')
        if 'A' in meds and 'B' in meds:
            ratios = sorted(b / a for (_, a, ra), (_, b, rb) in
                            zip(sorted(arms['A']), sorted(arms['B'])) if 'timeout' not in (ra, rb))
            line.append(f'B/A median {statistics.median(ratios):.4g} '
                        f'range {ratios[0]:.4g}-{ratios[-1]:.4g}')
        line.append('results agree' if len(res[case]) <= 1 else f'RESULTS DIFFER {res[case]}')
        print('  ' + '; '.join(line))
    if tot:
        ts = sorted(set(tot['A']) & set(tot['B']))
        ratios = sorted(tot['B'][t] / tot['A'][t] for t in ts)
        ncase = len({c for c in by if c.startswith('collins/')})
        agree = all(len(res[c]) <= 1 for c in by if c.startswith('collins/'))
        print(f'  collins total over {ncase} cases: A median '
              f'{statistics.median(tot["A"].values()) / 1e6:.4g} ms, B median '
              f'{statistics.median(tot["B"].values()) / 1e6:.4g} ms, B/A median '
              f'{statistics.median(ratios):.4g} range {ratios[0]:.4g}-{ratios[-1]:.4g}; '
              f'{"results agree" if agree else "RESULTS DIFFER"}')
