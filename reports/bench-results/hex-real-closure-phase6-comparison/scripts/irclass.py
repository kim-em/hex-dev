"""usage: irclass.py BASE.txt HEAD.txt ; compare two trace.compiler.ir.result dumps of one module.
Splits each into declarations (a 'def'/'extern' header line plus its body), then classifies each
declaration of HEAD against BASE: identical; equal after renaming variables in order of first
appearance; same multiset of lines after renaming (reordering); differs only in Nat literals; OTHER."""
import re,sys,collections
def decls(p):
    out=collections.OrderedDict(); cur=None
    for l in open(p):
        l=l.rstrip('\n')
        if l.startswith('[Compiler.IR]') or l.startswith('⚠') or l.startswith('info:') or l.startswith('warning:'): cur=None; continue
        m=re.match(r'\s{4}(def|extern) (\S+)',l)
        if m: cur=m.group(2); out[cur]=[]; 
        if cur: out[cur].append(l)
    return out
def ren(lines):
    mp={}; 
    def f(m):
        k=m.group(0)
        if k not in mp: mp[k]=f'{m.group(1)}_{len(mp)+1}'
        return mp[k]
    return [re.sub(r'\b(x|block)_(\d+)\b',lambda m:f(m) if True else '',l) for l in lines]
def ren2(lines):
    mp={}
    out=[]
    for l in lines:
        def f(m):
            k=m.group(0)
            if k not in mp: mp[k]=f'{m.group(1)}#{len(mp)+1}'
            return mp[k]
        out.append(re.sub(r'\b(x|block)_\d+\b',f,l))
    return out
def novar(lines): return [re.sub(r'\b(x|block)_\d+\b',r'\1',l) for l in lines]
A=decls(sys.argv[1]); B=decls(sys.argv[2])
print(f'declarations base {len(A)} head {len(B)}; same name set {set(A)==set(B)}; same order {list(A)==list(B)}')
cnt=collections.Counter(); notes=[]
for n,bl in B.items():
    al=A.get(n)
    if al is None: cnt['only in head']+=1; notes.append(('only in head',n)); continue
    if al==bl: cnt['identical']+=1; continue
    if ren2(al)==ren2(bl): cnt['variable renumbering']+=1; continue
    if sorted(novar(al))==sorted(novar(bl)) and len(al)==len(bl): cnt['line reordering (variables erased)']+=1; notes.append(('reorder',n)); continue
    nat=lambda ls:[re.sub(r'\b\d+\b','N',l) for l in novar(ls)]
    if nat(al)==nat(bl):
        diffs=[(x.strip(),y.strip()) for x,y in zip(al,bl) if novar([x])!=novar([y])]
        cnt['numeric literal only']+=1; notes.append(('literal',n,diffs[:3])); continue
    cnt['OTHER']+=1; notes.append(('OTHER',n))
for n in A:
    if n not in B: cnt['only in base']+=1; notes.append(('only in base',n))
for k,v in cnt.items(): print(f'  {k}: {v}')
for x in notes: print('  ',*x)
