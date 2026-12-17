# Summarise run_pairs.sh output: per case, medians of A and B (ms), the median paired B/A and each
# trial's B/A, and whether the result column agrees. res: cases use the harness's internal
# resultant time; other cases use the process wall time.
import csv,statistics as st,collections,re,sys
rows=[r for r in csv.reader(open(sys.argv[1])) if r[0] != "trial"]
d=collections.defaultdict(dict); cases=[]
for t,o,a,c,ns,res in rows:
    d[(c,t)][a]=(int(ns),res)
    if c not in cases: cases.append(c)
for c in cases:
    ts=sorted(t for (cc,t) in d if cc==c)
    ra=[];inA=[];inB=[];same=True
    for t in ts:
        A,B=d[(c,t)]['A'],d[(c,t)]['B']
        if c.startswith('res:'):
            ma=float(re.search(r'resultant_ms_([\d.]+)',A[1]).group(1)); mb=float(re.search(r'resultant_ms_([\d.]+)',B[1]).group(1))
            same&=('eq_true' in A[1]) and ('eq_true' in B[1]) and A[1].split('_terms_')[1]==B[1].split('_terms_')[1]
        else:
            ma,mb=A[0]/1e6,B[0]/1e6; same&=A[1]==B[1]
        inA.append(ma); inB.append(mb); ra.append(mb/ma)
    print(f"| {c} | {st.median(inA):.1f} | {st.median(inB):.1f} | {st.median(ra):.3f} | {' '.join(f'{x:.3f}' for x in ra)} | {'yes' if same else 'NO'} |")
