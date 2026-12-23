"""For each function whose body differs between main and head (keyed by name), test whether
the multiset of its lines is equal once every local variable `v_<name>_<n>_` has its number
erased. Equal multisets mean the difference is only in local numbering and statement order."""
import re, sys, collections, pathlib, json
LOCAL = re.compile(r"\bv_([A-Za-z0-9_]*?)_(\d+)_\b")
KEY = re.compile(r"\b((?:lp|l|_init_l|_init_lp|initialize)_[A-Za-z0-9_]+)")
STR = re.compile(r'"(?:[^"\\]|\\.)*"')
def br(x):
    x = STR.sub("", x); return x.count("{") - x.count("}")
def items(path):
    t = path.read_text().split("\n"); i = 0; out = {}
    while i < len(t):
        l = t[i]
        if not l or l[0].isspace() or l[0] in "#}" or l.startswith('extern "C"'): i += 1; continue
        j = i + 1
        if l.rstrip().endswith("{"):
            d = br(l)
            while j < len(t) and d > 0: d += br(t[j]); j += 1
        m = KEY.search(l)
        out.setdefault((l.rstrip().endswith("{"), m.group(1) if m else l), []).append(t[i:j])
        i = j
    return out
DECL = re.compile(r"^(?:[A-Za-z_][A-Za-z0-9_]*\*? v_[A-Za-z0-9_]*_\d+_; ?)+$")
def erase(blks):
    c = collections.Counter()
    for blk in blks:
        for x in blk:
            if DECL.match(x):
                for d in x.strip().rstrip(";").split(";"): c[LOCAL.sub(r"v_\1", d.strip())] += 1
            else: c[LOCAL.sub(r"v_\1", x)] += 1
    return c
md, hd = pathlib.Path(sys.argv[1]), pathlib.Path(sys.argv[2]); allowed = sys.argv[3]
res = {}
for f in sorted(p.name for p in md.glob("*.c")):
    a, b = items(md / f), items(hd / f)
    exact = perm = other = 0; others = []
    for k in set(a) & set(b):
        if a[k] == b[k]: exact += 1; continue
        ea, eb = erase(a[k]), erase(b[k])
        if ea == eb: perm += 1
        else: other += 1; others.append(k[1])
    onlya = [k[1] for k in set(a) - set(b)]; onlyb = [k[1] for k in set(b) - set(a)]
    res[f] = {"exact": exact, "local_perm_only": perm, "other_changed": other, "other_list": others,
              "removed_allowed": sum(allowed in x for x in onlya),
              "removed_other": [x[:200] for x in onlya if allowed not in x][:40], "n_removed_other": sum(allowed not in x for x in onlya),
              "added": [x[:200] for x in onlyb][:60], "n_added": len(onlyb)}
print(json.dumps(res, indent=1))
