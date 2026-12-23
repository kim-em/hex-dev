"""Sample.c: match HEAD's added items and changed items against main's removed powZ items,
modulo (a) local-variable numbering/order and (b) the names of the shared specializations,
which at main carry powZ.go's name and at HEAD carry clearedPowers.go's name."""
import re, sys, collections, json
exec(open(sys.argv[1]).read().split("res = {}")[0].replace("md, hd = pathlib.Path(sys.argv[1]), pathlib.Path(sys.argv[2]); allowed = sys.argv[3]", ""))
import pathlib
a, b = items(pathlib.Path("c-main/Sample.c")), items(pathlib.Path("c-head-lib/Sample.c"))
FAM = re.compile(r"\b(?:_init_)?lp_Hex_[A-Za-z0-9_]*?LiteralSample_(?:powZ_go_spec__0|clearedPowers_go_spec__1)[A-Za-z0-9_]*|\b(?:_init_)?lp_Hex_Hex_Coverings_LiteralSample_clearedPowersImpl___closed__\d+(?:_once)?\b|\b(?:_init_)?lp_Hex_Hex_Coverings_LiteralSample_powZ_go___closed__\d+(?:_once)?\b")
def canon(blks):
    out = collections.Counter()
    for k, c in erase(blks).items(): out[FAM.sub("SPEC", k)] += c
    return out
def famkey(k): return FAM.sub("SPEC", k[1]) if isinstance(k[1], str) else k[1]
rem = [k for k in set(a) - set(b)]; add = [k for k in set(b) - set(a)]
# compare multisets of canonical bodies
cr = collections.Counter(); ca = collections.Counter()
for k in rem: cr[(k[0], frozenset(canon(a[k]).items()))] += 1
for k in add: ca[(k[0], frozenset(canon(b[k]).items()))] += 1
unmatched_add = ca - cr; unmatched_rem = cr - ca
print("removed", len(rem), "added", len(add))
print("added items with no canonical twin among removed:", sum(unmatched_add.values()))
print("removed items with no canonical twin among added:", sum(unmatched_rem.values()))
um = []
for k in rem:
    if (k[0], frozenset(canon(a[k]).items())) in unmatched_rem: um.append(k[1][:150])
print("\n".join(sorted(um)))
ch = [k for k in set(a) & set(b) if a[k] != b[k]]
bad = [k[1][:150] for k in ch if canon(a[k]) != canon(b[k])]
print("changed", len(ch), "not equal after canonicalization:", len(bad)); print("\n".join(bad))
