"""usage: cclass.py BASE.c HEAD.c ; classify the difference between two Lean-emitted C files.
Locals v_<name>_<n>_ are erased to V; remaining differing lines are grouped into consecutive blocks,
each reported as a permutation of the block, a lean_unsigned_to_nat literal change, or OTHER."""
import re,sys
tok=re.compile(r'\bv_[A-Za-z0-9_]*?_[0-9]+_\b')
ra=open(sys.argv[1]).read().split('\n'); rb=open(sys.argv[2]).read().split('\n')
a=[tok.sub('V',l) for l in ra]; b=[tok.sub('V',l) for l in rb]
print(f'lines {len(ra)} {len(rb)}; raw equal {ra==rb}; raw line multiset equal {sorted(ra)==sorted(rb)}; equal with locals erased {a==b}')
if len(a)!=len(b): print('OTHER: line counts differ'); sys.exit()
d=[i for i in range(len(a)) if a[i]!=b[i]]
blocks=[]
for i in d:
    if blocks and i<=blocks[-1][-1]+2: blocks[-1].append(i)
    else: blocks.append([i])
nat=re.compile(r'^V = lean_unsigned_to_nat\((\d+)u\);\s*$')
for g in blocks:
    lo,hi=g[0],g[-1]
    A=a[lo:hi+1]; B=b[lo:hi+1]
    if sorted(A)==sorted(B): kind='permutation of lines '+f'{lo+1}-{hi+1}'
    elif len(g)==1 and nat.match(A[g[0]-lo].strip()) and nat.match(B[g[0]-lo].strip()):
        kind=f'line {lo+1}: lean_unsigned_to_nat {nat.match(A[0].strip()).group(1)}u -> {nat.match(B[0].strip()).group(1)}u'
    else: kind=f'OTHER at lines {lo+1}-{hi+1}'
    print(' ',kind)
    if kind.startswith('OTHER'):
        for j in range(lo,hi+1): print('   -',ra[j][:160]); print('   +',rb[j][:160])
