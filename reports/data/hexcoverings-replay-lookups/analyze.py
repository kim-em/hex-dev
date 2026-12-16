import re,sys,glob,os,statistics as st
d=sys.argv[1]
runs={}
for f in glob.glob(os.path.join(d,'t*-*-*.log')):
    t,o,a=os.path.basename(f)[:-4].split('-'); t=t[1:]
    for l in open(f):
        m=re.match(r'\s+(\d+)\s+([\d.]+) (ns|µs|us|ms|s)\s',l)
        if m:
            v=float(m.group(2))*{'ns':1e-6,'µs':1e-3,'us':1e-3,'ms':1,'s':1e3}[m.group(3)]
            runs.setdefault((int(t),a),{}).setdefault(int(m.group(1)),[]).append(v)
params=sorted({p for r in runs.values() for p in r})
trials=sorted({t for t,_ in runs})
for p in params:
    rs=[];As=[];Bs=[]
    for t in trials:
        A=runs.get((t,'A'),{}).get(p); B=runs.get((t,'B'),{}).get(p)
        if A and B:
            a=st.median(A); b=st.median(B); As.append(a); Bs.append(b); rs.append(b/a)
    if rs: print(f"param {p}: A {st.median(As):.3f} ms, B {st.median(Bs):.3f} ms, B/A median {st.median(rs):.3f} pairs {' '.join(f'{r:.3f}' for r in rs)}")
