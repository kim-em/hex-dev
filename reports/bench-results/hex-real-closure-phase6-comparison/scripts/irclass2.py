"""usage (in the dump dir): irclass2.py MODULE... ; per module, classify every differing declaration of
head-<M>.txt against base-<M>.txt into: variable renumbering; line reordering; join-point parameter
permutation (block parameter lists equal as multisets, everything else equal up to reordering);
numeric literal; OTHER. Variables x_N/block_N are erased before the last three tests."""
import os,re,sys,collections
exec(open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'irclass.py')).read().split("A=decls")[0])
def jp(ls):
    out=[]
    for l in novar(ls):
        m=re.match(r'(\s*block )(.*)( :=)\s*$',l)
        if m:
            ps=sorted(re.findall(r'\([^()]*\)',m.group(2))); l=m.group(1)+' '.join(ps)+m.group(3)
        out.append(l)
    return sorted(out)
tot=collections.Counter()
for m in sys.argv[1:]:
    A=decls(f'base-{m}.txt'); B=decls(f'head-{m}.txt'); c=collections.Counter(); lit=[]
    assert list(A)==list(B), m
    for n in B:
        al,bl=A[n],B[n]
        if al==bl: continue
        if ren2(al)==ren2(bl): c['variable renumbering']+=1
        elif len(al)==len(bl) and sorted(novar(al))==sorted(novar(bl)): c['line reordering']+=1
        elif len(al)==len(bl) and jp(al)==jp(bl): c['join-point parameter permutation']+=1
        elif [re.sub(r'\b\d+\b','N',l) for l in novar(al)]==[re.sub(r'\b\d+\b','N',l) for l in novar(bl)]:
            c['numeric literal']+=1; lit+=[(n.split('.')[-1] if len(n)<90 else n[:60],x.strip(),y.strip()) for x,y in zip(al,bl) if novar([x])!=novar([y])]
        else: c['OTHER']+=1; lit.append(('OTHER',n[:120],''))
    tot.update(c)
    print(f'{m}: decls {len(B)}, identical {len(B)-sum(c.values())}, '+', '.join(f'{k} {v}' for k,v in sorted(c.items())))
    for x in lit: print('    ',*x)
print('TOTAL', dict(tot))
