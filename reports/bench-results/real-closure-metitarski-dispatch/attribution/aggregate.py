import sys, re, collections
path = sys.argv[1]; top = int(sys.argv[2]) if len(sys.argv) > 2 else 40
samples = open(path).read().split('=== sample ')[1:]
incl = collections.Counter(); leaf = collections.Counter(); n = 0
for s in samples:
    threads = re.split(r'\nTID \d+:\n', s)
    best = None
    for t in threads[1:]:
        names = re.findall(r'^#\d+\s+0x[0-9a-f]+ (\S+)', t, re.M)
        if any(x.startswith('l_Hex') or x.startswith('lp_') for x in names):
            best = names; break
    if not best: continue
    n += 1
    leaf[best[0]] += 1
    for x in set(best):
        incl[x] += 1
print('samples with Hex frames:', n)
print('-- leaf'); [print(f'{c:4d} {k}') for k, c in leaf.most_common(8)]
print('-- inclusive')
for k, c in incl.most_common(top):
    if k.startswith('l_Hex') or k.startswith('lp_'): print(f'{c:4d} {k[:160]}')
