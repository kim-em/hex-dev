#!/usr/bin/env python3
"""Print a Lean file with comments removed: `--` to end of line and nested `/- ... -/`
blocks (including `/--` and `/-!`), outside string and char literals. Blank lines are
dropped and trailing whitespace stripped, so only code tokens remain to diff."""
import sys
def strip(src):
    out=[]; i=0; depth=0; n=len(src)
    while i<n:
        c=src[i]
        if depth:
            if src.startswith('/-',i): depth+=1; i+=2
            elif src.startswith('-/',i): depth-=1; i+=2
            else:
                if c=='\n': out.append('\n')
                i+=1
            continue
        if src.startswith('/-',i): depth=1; i+=2; continue
        if src.startswith('--',i):
            j=src.find('\n',i); i=n if j<0 else j; continue
        if c=='"':
            j=i+1
            while j<n and src[j]!='"':
                j+= 2 if src[j]=='\\' else 1
            out.append(src[i:j+1]); i=j+1; continue
        out.append(c); i+=1
    lines=[l.rstrip() for l in ''.join(out).split('\n')]
    return '\n'.join(l for l in lines if l)+'\n'
sys.stdout.write(strip(open(sys.argv[1],encoding='utf-8').read()))
