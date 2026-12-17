# Per-file kernel type checking from ktime.sh jsonl: every run listed, then mean A, mean B,
# (B - A) / A.
import json, sys, re, collections
def ms(s):
    m = re.match(r"([\d.]+)(ms|s)$", s)
    return float(m.group(1)) * (1000 if m.group(2) == "s" else 1) if m else None
runs = collections.defaultdict(lambda: {"A": [], "B": []})
for l in open(sys.argv[1]):
    r = json.loads(l)
    runs[r["file"].split("/")[-1]][r["arm"]].append(ms(r["type_checking"]) if r["exit"] == 0 else None)
rows = []
for f in sorted(runs, key=lambda x: [int(t) if t.isdigit() else t for t in re.split(r"(\d+)", x)]):
    a, b = runs[f]["A"], runs[f]["B"]
    if None in a or None in b or not a or not b:
        print(f, "FAILED", a, b); continue
    ma, mb = sum(a) / len(a), sum(b) / len(b)
    rows.append((f, a, b, ma, mb, (mb - ma) / ma))
    print(f"{f}\tA={a}\tB={b}\tmeanA={ma:.1f}\tmeanB={mb:.1f}\trel={100*(mb-ma)/ma:+.1f}%")
if rows:
    print("max rel", max(r[5] for r in rows) * 100, "min rel", min(r[5] for r in rows) * 100)
