# Operand inventory of route 4 on swellGcd d (bench/HexMvGcd/Families.lean):
# the subresultant chain in x0 over Z[x1] of the gcd pair and of the cofactor
# pair, its polynomial sizes, and a schoolbook cost of every coefficient
# product and exact division. Usage: python3 prs.py
# Polys in y = x1: lists low->high; polys in x = x0: lists of y-polys.
def ytrim(a):
    while a and a[-1]==0: a.pop()
    return a
def yadd(a,b):
    n=max(len(a),len(b)); return ytrim([(a[i] if i<len(a) else 0)+(b[i] if i<len(b) else 0) for i in range(n)])
def yneg(a): return [-c for c in a]
cost=0
def dg(a): return max(len(str(abs(x))) for x in a) if a else 1
def ymul(a,b):
    """Schoolbook product; adds terms(a)*terms(b)*digits(a)*digits(b) to cost."""
    global cost
    if not a or not b: return []
    cost+=len(a)*len(b)*dg(a)*dg(b)
    r=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,z in enumerate(b): r[i+j]+=x*z
    return ytrim(r)
def ydiv(a,b):  # exact
    a=a[:]; q=[0]*max(1,len(a)-len(b)+1)
    while a and len(a)>=len(b):
        c,rm=divmod(a[-1],b[-1]); assert rm==0
        k=len(a)-len(b); q[k]=c
        a=yadd(a,yneg(ymul([0]*k+[c],b)))
    assert not a; return ytrim(q)
def ypow(a,e):
    r=[1]
    for _ in range(e): r=ymul(r,a)
    return r
# polys in x: list of y-polys, low->high
def xtrim(p):
    while p and not p[-1]: p.pop()
    return p
def xmul(p,q):
    r=[[] for _ in range(len(p)+len(q)-1)]
    for i,a in enumerate(p):
        for j,b in enumerate(q): r[i+j]=yadd(r[i+j],ymul(a,b))
    return xtrim(r)
products=0
def prem(a,b):
    global products
    a=[c[:] for c in a]; lb=b[-1]; db=len(b)-1
    e=len(a)-len(b)+1
    for _ in range(e):
        if len(a)-1<db: a=[ymul(c,lb) for c in a]; products+=len(a); continue
        lc=a[-1]; k=len(a)-1-db
        a=[ymul(c,lb) for c in a]; products+=len(a)
        for i,c in enumerate(b): a[i+k]=yadd(a[i+k],yneg(ymul(lc,c))); products+=1
        xtrim(a)
    return xtrim(a)
def size(p):
    yd=max(len(c) for c in p)-1; dig=max(len(str(abs(x))) for c in p for x in c)
    return len(p)-1, yd, dig
def chain(A,B):
    global products; products=0
    R=[A,B]; out=[size(A),size(B)]
    d0=len(A)-len(B); beta=[(-1)**(d0+1)]; psi=[-1]
    r=prem(A,B); r=[ydiv(c,[beta[0]]) for c in r]
    deltas=[d0]
    while r:
        R.append(r); out.append(size(r))
        if len(r)==1: break
        Ri,Ri1=R[-2],R[-1]
        lc=Ri[-1]; dprev=deltas[-1]
        # psi_{i+1} = (-lc)^dprev / psi^(dprev-1)
        num=ypow(yneg(lc),dprev); den=ypow(psi[-1] if isinstance(psi[-1],list) else [psi[-1]],dprev-1) if dprev>=1 else [1]
        p=ydiv(num,den) if dprev>=1 else ydiv([1],ypow(psi[-1] if isinstance(psi[-1],list) else [psi[-1]],1-dprev)) 
        psi.append(p)
        di=len(Ri)-len(Ri1); deltas.append(di)
        b=ymul(yneg(lc),ypow(p,di))
        r=prem(Ri,Ri1); r=[ydiv(c,b) for c in r]
    return out, products
def swell(d):
    x=[[],[1]]; common=[[1,1],[2]]  # (y+1) + 2x
    left=[[1,37]]+[[] for _ in range(d-1)]+[[1]]
    right=[[2,-41]]+[[] for _ in range(d)]+[[1]]
    return xmul(common,left), xmul(common,right), left, right
res={}
for d in (3,5):
    cost=0
    L,Rt,l,r=swell(d)
    o,pr=chain(Rt,L); o2,pr2=chain(r,l)
    res[d]=cost; print(d,'cost',cost,'gcd chain (deg_x, deg_y, digits):',o,'products',pr,'| cofactor chain:',o2,'products',pr2)
print('ratio',res[5]/res[3])
