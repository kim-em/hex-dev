# Summarise run_pairs.sh output: per case, medians of A and B (ms), the median paired B/A and each
# trial's B/A, and whether the results agree. res: cases use the harness's internal resultant
# time and agree when both arms report agreement with pscs j = 0 and the same term count;
# emit: cases agree when the output hashes are equal; bench: cases when both exited 0. Any
# failed, empty or timed-out run (status<N>, empty, timeout) makes the case disagree; its trial
# shows as `failed`, and a case with no successful pair shows `n/a` timings.
import csv,statistics as st,collections,re,sys
rows=[r for r in csv.reader(open(sys.argv[1])) if r[0] != "trial"]
d=collections.defaultdict(dict); cases=[]
for t,o,a,c,ns,res in rows:
    d[(c,t)][a]=(int(ns),res)
    if c not in cases: cases.append(c)
for c in cases:
    ts=sorted(t for (cc,t) in d if cc==c)
    ra=[];inA=[];inB=[];same=True;per=[]
    for t in ts:
        A,B=d[(c,t)]['A'],d[(c,t)]['B']
        bad=lambda x: x[1] in ('', 'empty', 'timeout') or (x[1].startswith('status') and x[1]!='status0')
        if bad(A) or bad(B):
            same=False; per.append('failed'); continue
        if c.startswith('res:'):
            ma=float(re.search(r'resultant_ms_([\d.]+)',A[1]).group(1)); mb=float(re.search(r'resultant_ms_([\d.]+)',B[1]).group(1))
            same&=('eq_true' in A[1]) and ('eq_true' in B[1]) and A[1].split('_terms_')[1]==B[1].split('_terms_')[1]
        else:
            ma,mb=A[0]/1e6,B[0]/1e6; same&=A[1]==B[1]
        inA.append(ma); inB.append(mb); ra.append(mb/ma); per.append(f'{mb/ma:.3f}')
    m=lambda xs, p: (p % st.median(xs)) if xs else 'n/a'
    print(f"| {c} | {m(inA,'%.1f')} | {m(inB,'%.1f')} | {m(ra,'%.3f')} | {' '.join(per)} | {'yes' if same else 'NO'} |")
