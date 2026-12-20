import json,sys,statistics as st
names=[l.strip() for l in open(sys.argv[1]) if l.strip()]
out=sys.argv[2]; pairs=sys.argv[3:]
print(f"{'registration':34s} "+' '.join(f'{p:>26s}' for p in pairs))
for i,n in enumerate(names):
    cells=[]
    for pn in pairs:
        r=json.load(open(f'{out}/{pn}/r-{i}/analysis.json'))['registrations'][0]
        assert r['name']==n
        if not r['params']: cells.append(f"{r['verdict']:>26s}"); continue
        p=max(r['params'],key=lambda p:p['median_ratio'])
        cells.append(f"{' '.join(f'{x:.2f}' for x in p['ratios']):>26s}")
    print(f"{n.split('.')[-1][:34]:34s} "+' '.join(cells))
