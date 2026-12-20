# Writes kw/kw<i>.lean from wit/w<i>.lit: R copies of the kernel check of witness i at its point.
import sys, re, os
B = ""
R = int(sys.argv[1]) if len(sys.argv) > 1 else 20
for f in sorted(os.listdir(B + "wit")):
    i = re.match(r"w(\d+)\.lit", f).group(1)
    lit = open(B + "wit/" + f).read()
    m = re.search(r"def pt\? : Option Kron.Point := some (⟨.*⟩)", lit)
    lit = lit.replace(m.group(0), "def pt : Kron.Point := " + m.group(1))
    body = ("import HexCoverings\nopen Hex Hex.RealFormula Hex.Coverings Hex.Coverings.Chain\n\n"
            "set_option maxHeartbeats 0\nset_option maxRecDepth 100000\n\n" + lit + "\n")
    for r in range(R):
        body += f"theorem t{r} : (Kron.check K pt a b cert).isSome = true := by decide +kernel\n"
    open(B + f"kw/kw{i}.lean", "w").write(body)
