# Summarizes pairs.jsonl: arm A is `Budget.characterization := .full`, arm B `.covering`; each
# instance runs three trials, each trial one A and one B run (AB or BA). Prints the instances each
# arm decides, the instances only one decides, and over the trials both decide the summed and the
# median paired ratio B / A of elaboration plus kernel time and of wall time. Decided means
# proved or counterexample.
import collections, json, statistics, sys

rows = [json.loads(l) for l in open(sys.argv[1] if len(sys.argv) > 1 else "pairs.jsonl")]
pairs = collections.defaultdict(dict)
for r in rows:
    pairs[(r["name"], r["trial"])][r["arm"]] = r
decided = lambda r: r["outcome"] in ("proved", "counterexample")
t = lambda r: (r["elab_ns"] + r["kernel_ns"]) / 1e9
names = sorted({r["name"] for r in rows})
dec = {a: {n for (n, _), p in pairs.items() if decided(p[a])} for a in "AB"}
print(f"instances: {len(names)}, trials: {len(pairs)}")
print(f"decided: A {len(dec['A'])}, B {len(dec['B'])}")
for n in sorted(dec["B"] - dec["A"]):
    print(f"only B: {n} " + ", ".join(f"{p['B']['outcome']} {p['B']['wall_s']:.1f} s"
          for (m, _), p in sorted(pairs.items()) if m == n))
for n in sorted(dec["A"] - dec["B"]):
    print(f"only A: {n}")
both = [p for p in pairs.values() if decided(p["A"]) and decided(p["B"])]
print(f"trials both decide: {len(both)}")
for label, t in [("elab + kernel", t), ("wall", lambda r: r["wall_s"])]:
    print(f"{label} B/A: summed {sum(t(p['B']) for p in both) / sum(t(p['A']) for p in both):.3f}, "
          f"median paired {statistics.median(t(p['B']) / t(p['A']) for p in both):.3f}")
print("outcomes:", dict(collections.Counter(r["outcome"] for r in rows)))
