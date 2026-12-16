"""B/A ratios per rung from run_pairs.sh output: for each outer trial and arm, lean-bench's
median per-call time over its inner trials (trial_summaries.median_per_call_nanos in the
exported JSONL), then the B/A ratio per outer trial."""
import json, sys, glob, os, statistics as st
d = sys.argv[1]
runs = {}
for f in glob.glob(os.path.join(d, 't*-*-*.jsonl')):
    t, o, a = os.path.basename(f)[:-6].split('-')
    for r in json.load(open(f))['results']:
        for s in r['trial_summaries']:
            runs.setdefault((int(t[1:]), a), {})[s['param']] = s['median_per_call_nanos'] / 1e6
params = sorted({p for r in runs.values() for p in r})
trials = sorted({t for t, _ in runs})
for p in params:
    pairs = [(runs[(t, 'A')][p], runs[(t, 'B')][p]) for t in trials
             if p in runs.get((t, 'A'), {}) and p in runs.get((t, 'B'), {})]
    if pairs:
        rs = [b / a for a, b in pairs]
        print(f"param {p}: A {st.median(a for a, _ in pairs):.3f} ms, B {st.median(b for _, b in pairs):.3f} ms, "
              f"B/A median {st.median(rs):.3f} pairs {' '.join(f'{r:.3f}' for r in rs)}")
