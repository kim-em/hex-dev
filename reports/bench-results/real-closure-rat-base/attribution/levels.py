"""Count, per sampled Hex thread, the nested `Algebraic.Context.signPoly` frames
and how many of them lie above the first `Algebraic.Context.signQuery` frame.

usage: python3 levels.py stacks.txt   (decompressed eu-stack samples)
"""
import collections
import re
import sys

counts = collections.Counter()
for sample in open(sys.argv[1]).read().split('=== sample ')[1:]:
    for thread in re.split(r'\nTID \d+:\n', sample)[1:]:
        names = re.findall(r'^#\d+\s+0x[0-9a-f]+ (\S+)', thread, re.M)
        if not any(name.startswith('lp_Hex') for name in names):
            continue
        poly = [i for i, name in enumerate(names) if 'Algebraic_Context_signPoly' in name]
        query = [i for i, name in enumerate(names) if 'Algebraic_Context_signQuery' in name]
        above = sum(i > query[0] for i in poly) if query else None
        counts[(len(poly), above)] += 1
        break
print('signPoly frames, signPoly frames above the signQuery (None: no signQuery), samples')
for (frames, above), n in sorted(counts.items(), key=str):
    print(frames, above, n)
