import re,sys
cats=[('univariate',r'DensePoly|ZPoly|FpPoly|zMul|zSub|zAdd|remUnit|reduceUni|symMod|solveUni|ZMod64|Modular|Int_(mul|add|sub|emod|ediv|neg)|Int_instDecidableEq|lean_int|mpz|gmp'),
      ('multivariate',r'MvPoly|Mono|DenseMul|Terms|MvHensel|compareLex|sliceVar|insertVar|toUnivariate|ofUnivariate|Vector'),
      ('runtime',r'mi_|lean_|Array|List|Nat|Id_|Option|_boxed$')]
for f in sys.argv[1:]:
    tot={}; s=0
    for line in open(f):
        m=re.match(r'\s+([\d.]+)%\s+\[\.\]\s+(\S+)',line)
        if not m: continue
        p=float(m.group(1)); sym=m.group(2); s+=p
        for c,rx in cats:
            if re.search(rx,sym): tot[c]=tot.get(c,0)+p; break
        else: tot['other']=tot.get('other',0)+p
    print(f, {k:round(v,1) for k,v in tot.items()}, 'listed',round(s,1))
