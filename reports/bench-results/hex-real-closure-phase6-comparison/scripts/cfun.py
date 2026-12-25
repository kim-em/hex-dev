"""usage: cfun.py BASE.c HEAD.c ; split Lean-emitted C into top-level items (prototypes, globals,
function definitions, delimited by brace depth), erase locals v_<name>_<n>_ to V, and report removed/added/changed items."""
import re,sys
tok=re.compile(r'\bv_[A-Za-z0-9_]*?_[0-9]+_\b')
def items(p):
    L=open(p).read().split('\n'); out={}; order=[]; i=0
    while i<len(L):
        l=L[i]
        if l.endswith('{') and not l.startswith(' ') and '(' in l:
            j=i; d=0
            while True:
                d+=L[j].count('{')-L[j].count('}')
                if d==0 and j>i: break
                j+=1
            name=re.search(r'([A-Za-z_][A-Za-z0-9_]*)\(',l).group(1); key=('def',name); body=L[i:j+1]; i=j+1
        elif l.strip()=='' : i+=1; continue
        else:
            m=re.search(r'([A-Za-z_][A-Za-z0-9_]*)\s*(\(|;|=|\[)',l); key=('top',m.group(1) if m else l); body=[l]; i+=1
        k=key; n=2
        while k in out: k=(key[0],key[1]+f'#{n}'); n+=1
        out[k]=[tok.sub('V',x) for x in body]; order.append(k)
    return out,order
A,oa=items(sys.argv[1]); B,ob=items(sys.argv[2])
rem=[k for k in oa if k not in B]; add=[k for k in ob if k not in A]
chg=[k for k in ob if k in A and A[k]!=B[k]]
print(f'items base {len(oa)} head {len(ob)}; removed {len(rem)}; added {len(add)}; changed {len(chg)}; common order equal {[k for k in oa if k in B]==[k for k in ob if k in A]}')
for k in rem: print('  removed',*k)
for k in add: print('  added',*k)
for k in chg: print('  changed',*k)
print('defs base',sum(k[0]=='def' for k in oa),'head',sum(k[0]=='def' for k in ob),'; common defs equal (locals erased)',all(A[k]==B[k] for k in ob if k in A and k[0]=='def'),'; common defs order equal',[k for k in oa if k in B and k[0]=='def']==[k for k in ob if k in A and k[0]=='def'])
ta=[k for k in oa if k in B and k[0]=='top']; tb=[k for k in ob if k in A and k[0]=='top']
print('common non-definition items',len(ta),'; same multiset',sorted(ta)==sorted(tb),'; positions differing',sum(x!=y for x,y in zip(ta,tb)))
for i,(x,y) in enumerate(zip(ta,tb)):
    if x!=y: print('  position',i,'base',x[1],'head',y[1])
