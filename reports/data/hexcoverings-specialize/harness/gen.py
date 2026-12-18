import sys, os
out = sys.argv[1]
pat = [-3, -2, -1, 1, 1, 2, 3]
def trim(a):
    while a and a[-1] == 0: a.pop()
    return a
def f1(D): return [([k], pat[k % 7]) for k in range(D + 1)]
def f2(D): return [([a, k], pat[(k + 3 * a) % 7]) for a in range(3) for k in range(D + 1)]
def exp1(D): return [trim([pat[k % 7]]) for k in range(D + 1)]
def exp2(D):
    res = []
    for k in range(D + 1):
        c = [pat[(k + 3 * a) % 7] for a in range(3)]
        p = [4 * c[0] + 2 * c[1] + c[2], 2 * c[1] + 2 * c[2], c[2]]
        res.append(trim(p))
    return res
def kp(f): return "[" + ", ".join("(%s, %d)" % ("[" + ", ".join(map(str, e)) + "]", c) for e, c in f) + "]"
def bp(cs): return "DensePoly.ofCoeffs #[" + ", ".join("DensePoly.ofCoeffs #[%s]" % ", ".join(map(str, c)) if c else "0" for c in cs) + "]"
hdr = "/-\nCopyright (c) 2026 Lean FRO, LLC. All rights reserved.\nReleased under Apache 2.0 license as described in the file LICENSE.\nAuthors: Kim Morrison\n-/\n\nimport HexCoverings\nopen Hex Hex.Coverings\nset_option maxRecDepth 100000\n\n"
coords = {1: "[]", 2: "[(DensePoly.ofCoeffs #[1, 1], 2)]"}
# Terms in descending lexicographic order (canonical kernel lists); "a" files ascending.
for D in [8, 64, 256, 1024]:
    for j, f, e in [(1, f1, exp1), (2, f2, exp2)]:
      for tag, order in [("", lambda l: l[::-1]), ("a", lambda l: l)]:
        if tag and D not in (256, 1024): continue
        body = hdr + "def f : KPoly := %s\n" % kp(order(f(D)))
        s = "LiteralSample.specialize %s %d f" % (coords[j], j)
        open(os.path.join(out, "S%d%s-%d.lean" % (j, tag, D)), "w").write(body +
            "theorem t : ((%s).toArray.size == %d) = true := by decide +kernel\n" % (s, D + 1))
        if tag: continue
        open(os.path.join(out, "E%d-%d.lean" % (j, D)), "w").write(body +
            "def expected : BPoly := %s\ntheorem t : BPoly.beq (%s) expected = true := by decide +kernel\n" % (bp(e(D)), s))
