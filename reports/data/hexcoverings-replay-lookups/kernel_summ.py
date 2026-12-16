"""Per-case kernel replay ratios B/A (sum of a case's declarations per trial) from a
hexcoverings_replay_time pairs CSV."""
import csv, statistics as st, collections, sys
r = collections.defaultdict(dict)
for row in csv.DictReader(open(sys.argv[1])):
    d = r[(row['trial'], row['case'])]
    d[row['arm']] = d.get(row['arm'], 0) + int(row['ns'])
by = collections.defaultdict(list)
for (t, c), v in r.items():
    if 'A' in v and 'B' in v:
        by[c].append(v['B'] / v['A'])
for c, l in sorted(by.items()):
    print(f"{c}: median {st.median(l):.3f} pairs {' '.join(f'{x:.3f}' for x in l)}")
meds = [st.median(l) for l in by.values()]
print(f"cases {len(by)}: median of medians {st.median(meds):.3f}, range {min(meds):.3f}-{max(meds):.3f}")
