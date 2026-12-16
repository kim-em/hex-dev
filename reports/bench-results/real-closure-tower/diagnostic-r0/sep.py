# Modified r0 diagnostic outside the Phase-4 tower and decision D-D.
import numpy as np, itertools
def info(name, desc):  # desc: coefficients descending
    r=np.roots(desc); real=sorted(x.real for x in r if abs(x.imag)<1e-9)
    d=min(abs(a-b) for a,b in itertools.combinations(r,2))
    print(f"{name}: roots={np.round(r,6).tolist()} real_sorted={np.round(real,6).tolist()} min_pair_dist={d:.6f}")
    return real[0]
r0=info("st r0 diag (X^2-2)(X^2-3)", np.polymul([1,0,-2],[1,0,-3]))
info("st r0 archived (X^2-2)^2", np.polymul([1,0,-2],[1,0,-2]))
r1=info("st r1: 8X^2+16 r0", [8,0,16*r0])
r2=info("st r2: X^4+3X^3+r1 X^2-1", [1,3,r1,0,-1])
r3=info("st r3: X^5+r1 X^3+3 r2 X^2-3", [1,0,r1,3*r2,0,-3])
r4=info("st r4: 8X^5+r3 X^4+2X^2+X-7", [8,r3,0,2,1,-7])
