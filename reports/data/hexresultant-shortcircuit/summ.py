# Summarise run_pairs.sh output: per case, medians of A and B (ms), the median paired B/A and each
# trial's B/A, and whether the results agree. res: cases use the harness's internal resultant
# time and agree when both arms report agreement with pscs j = 0 and the same term count;
# emit: cases agree when the output hashes are equal; bench: cases when both exited 0. Any
# failed, empty, malformed or timed-out run (status<N>, empty, malformed, timeout, or a result
# not of its case's form) makes the case disagree; its trial
# shows as `failed` (as does a trial with a missing arm or an unparsable harness line), and a
# case with no successful pair shows `n/a` timings.
import csv,statistics as st,collections,re,sys
rows=[r for r in csv.reader(open(sys.argv[1])) if r and r[0] != "trial" and len(r) == 6 and r[4].isdigit()]
d=collections.defaultdict(dict); cases=[]
for t,o,a,c,ns,res in rows:
    d[(c,t)][a]=(int(ns),res)
    if c not in cases: cases.append(c)
for c in cases:
    ts=sorted(t for (cc,t) in d if cc==c)
    ra=[];inA=[];inB=[];same=True;per=[]
    for t in ts:
        A,B=d[(c,t)].get('A'),d[(c,t)].get('B')
        bad=lambda x: x is None or x[1] in ('', 'empty', 'malformed', 'timeout') or (x[1].startswith('status') and x[1]!='status0') or (c.startswith('bench:') and x[1]!='status0') or (c.startswith('emit:') and not re.fullmatch(r'[0-9a-f]{16}', x[1]))
        if bad(A) or bad(B):
            same=False; per.append('failed'); continue
        if c.startswith('res:'):
            line=r'^pair_(\d+)_resultant_ms_(\d+(?:\.\d+)?)_pscs_ms_(\d+(?:\.\d+)?)_terms_(\d+)_eq_(true|false)$'
            pa=re.fullmatch(line,A[1]); pb=re.fullmatch(line,B[1])
            if not (pa and pb) or float(pa.group(2))==0 or pa.group(1)!=c[4:] or pb.group(1)!=c[4:]:
                same=False; per.append('failed'); continue
            ma=float(pa.group(2)); mb=float(pb.group(2))
            same&=pa.group(5)=='true' and pb.group(5)=='true' and pa.group(4)==pb.group(4)
        else:
            if A[0]==0:
                same=False; per.append('failed'); continue
            ma,mb=A[0]/1e6,B[0]/1e6; same&=A[1]==B[1]
        inA.append(ma); inB.append(mb); ra.append(mb/ma); per.append(f'{mb/ma:.3f}')
    m=lambda xs, p: (p % st.median(xs)) if xs else 'n/a'
    print(f"| {c} | {m(inA,'%.1f')} | {m(inB,'%.1f')} | {m(ra,'%.3f')} | {' '.join(per)} | {'yes' if same else 'NO'} |")
