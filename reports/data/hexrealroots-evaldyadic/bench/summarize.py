import json,glob,collections,statistics,sys
for p in sys.argv[1:]:
    med=collections.defaultdict(dict); hashes=collections.defaultdict(set)
    for f in sorted(glob.glob(p+'/*.json')):
        r,arm,b=f.split('/')[-1][:-5].split('-',2)
        for res in json.load(open(f))['results']:
            for t in res['trial_summaries']: med[(b,t['param'])][r+arm]=t['median_per_call_nanos']
            for q in res['points']: hashes[(b,q['param'])].add(q['result_hash'])
    print('##',p)
    for k in sorted(med):
        m=med[k]; A=[v for kk,v in m.items() if kk.endswith('A')]; B=[v for kk,v in m.items() if kk.endswith('B')]
        print(f'{k[0]} {k[1]} '+' '.join(f'{kk}={v/1e3:.1f}us' for kk,v in sorted(m.items()))+f' B/A={statistics.mean(B)/statistics.mean(A):.3f} hashes={len(hashes[k])}')
