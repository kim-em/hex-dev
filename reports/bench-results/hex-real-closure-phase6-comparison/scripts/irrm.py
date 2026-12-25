"""usage (in dump dir): irrm.py SCRIPTSDIR MODULE ; list decls removed/added between base-M and head-M,
then classify common decls as irclass2 does."""
import os,sys,re,collections
S=sys.argv[1]; m=sys.argv[2]
src=open(os.path.join(S,'irclass2.py')).read()
pre=open(os.path.join(S,'irclass.py')).read().split("A=decls")[0]
exec(pre)
body="def jp"+src.split("tot=collections.Counter()")[0].split("def jp",1)[1]
exec("\n".join(l for l in body.split("\n") if not l.startswith("exec(")))
A=decls(f'base-{m}.txt'); B=decls(f'head-{m}.txt')
rem=[n for n in A if n not in B]; add=[n for n in B if n not in A]
print(f'{m}: base decls {len(A)}, head decls {len(B)}, removed {len(rem)}, added {len(add)}')
for n in rem: print('  removed', n)
for n in add: print('  added', n)
common=[n for n in B if n in A]
print('common order equal', [n for n in A if n in B]==common)
c=collections.Counter()
for n in common:
    al,bl=A[n],B[n]
    if al==bl: c['identical']+=1
    elif ren2(al)==ren2(bl): c['variable renumbering']+=1
    elif len(al)==len(bl) and sorted(novar(al))==sorted(novar(bl)): c['line reordering']+=1
    elif len(al)==len(bl) and jp(al)==jp(bl): c['join-point parameter permutation']+=1
    else: c['OTHER']+=1; print('  OTHER', n[:120])
print(dict(c))
