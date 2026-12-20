import json, sys, re, collections, os, statistics
def ms(s):
    m = re.match(r"([\d.]+)(ms|s)$", s or "")
    if not m: return None
    v = float(m.group(1)); return v if m.group(2) == "ms" else v * 1000
rows = collections.defaultdict(lambda: collections.defaultdict(list))
for path in sys.argv[1:]:
    for l in open(path):
        r = json.loads(l)
        if r["exit"] != 0: rows[os.path.basename(r["file"])][r["arm"]].append(None); continue
        rows[os.path.basename(r["file"])][r["arm"]].append(ms(r["type_checking"]))
print("file A_ms(runs) B_ms(runs) B/A(median)")
for f in sorted(rows, key=lambda f: (f[0:2], int(re.findall(r"\d+", f)[-1]) if re.findall(r"\d+", f) else 0)):
    a = [x for x in rows[f]["A"] if x is not None]; b = [x for x in rows[f]["B"] if x is not None]
    ma = statistics.median(a) if a else None; mb = statistics.median(b) if b else None
    print(f, "/".join("%g" % x if x is not None else "FAIL" for x in rows[f]["A"]), "/".join("%g" % x if x is not None else "FAIL" for x in rows[f]["B"]), "%.3f" % (mb / ma) if ma and mb else "-")
