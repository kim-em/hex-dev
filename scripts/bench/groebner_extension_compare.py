#!/usr/bin/env python3
"""Adjacent AB/BA timings of the generic extension-field route.

Arm A is `hexgroebner_extension` (checked `Adapter.basisWith`: reduced basis,
both containments, sparse S-pair witnesses and independent replay). Arm B is
a comparator that supports the field:

- `singular-minpoly`: Singular `std` in the ring `(p,a)` with `minpoly` the
  recorded defining polynomial, so its computation uses exactly Hex's
  presentation (Singular's generic algebraic-extension arithmetic).
- `singular-gf`: Singular `std` in its Zech-logarithm field `(p^k,a)`, whose
  generator is a root of Singular's own Conway polynomial. Codes are
  transported through the isomorphism sending Hex's generator to a root
  `a^k` of Hex's defining polynomial, found once per field before timing.
- `msolve`: `-g 2` over GF(16) and GF(256), whose moduli `t^4+t+1` and
  `t^8+t^4+t^3+t+1` are exactly the packed Hex fields `gf2^4` and `gf2^8`.

Every system has coefficients outside the prime field. All comparisons are in degree reverse lexicographic order.
Every Hex run must be accepted by replay, and its reduced basis must equal
Singular's (minpoly mode, transported coefficientwise). Each sample is the
process wall-clock time of one complete run on one leased CPU; Hex's
internal stage times are retained as well. Arms alternate AB then BA.
"""
from __future__ import annotations

import argparse
import json
import os
from pathlib import Path
import random
import re
import statistics
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
from scripts.bench.cpu_lease import cpu_lease
from scripts.oracle.groebner_extension import Field, canonical

FIELDS = {
    "gfq5^4": {"p": 5, "degree": 4, "modulus": [2, 0, 0, 0, 1]},
    "gfq7^3": {"p": 7, "degree": 3, "modulus": [4, 0, 6, 1]},
    "gf2^4": {"p": 2, "degree": 4, "modulus": [1, 1, 0, 0, 1]},
    "gf2^8": {"p": 2, "degree": 8, "modulus": [1, 1, 0, 1, 1, 0, 0, 0, 1]},
    "gf2^16": {"p": 2, "degree": 16, "modulus": [1, 0, 1, 1, 0, 1] + [0] * 10 + [1]},
}
MSOLVE = {"gf2^4": "2^4", "gf2^8": "2^8"}


def field(name):
    return Field(dict(FIELDS[name], name=name))


def lex_storage(poly):
    merged = {}
    for powers, c in poly:
        merged[tuple(powers)] = c
    return [[list(e), c] for e, c in sorted(merged.items(), reverse=True) if c]


def add_term(F, poly, powers, c):
    out = dict((tuple(e), v) for e, v in poly)
    key = tuple(powers)
    out[key] = F.add(out.get(key, 0), c)
    return [[list(e), v] for e, v in out.items() if v]


def gen_power(F, k):
    x = 1
    for _ in range(k):
        x = F.mul(x, F.p)  # the code `p` is the generator `a`
    return x


def cyclic(F, n, rng):
    """Cyclic-n with every term scaled by a random nonzero field element and
    last equation `x0...x(n-1) - a`."""
    gens = []
    for d in range(1, n):
        poly = []
        for i in range(n):
            powers = [0] * n
            for j in range(d):
                powers[(i + j) % n] += 1
            poly = add_term(F, poly, powers, rng.randrange(1, F.size))
        gens.append(poly)
    gens.append([[[1] * n, 1], [[0] * n, F.neg(gen_power(F, 1))]])
    return gens


def katsura(F, n, rng):
    """Katsura-n (n+1 variables) with the linear equation `u0 + 2 sum ui - a`
    and random nonzero scalings of each quadratic equation's terms."""
    m = n + 1
    gens = []
    two = F.add(1, 1)
    for k in range(n):
        poly = []
        for i in range(-n, n + 1):
            j = k - i
            if abs(i) <= n and abs(j) <= n:
                powers = [0] * m
                powers[abs(i)] += 1
                powers[abs(j)] += 1
                poly = add_term(F, poly, powers, rng.randrange(1, F.size))
        powers = [0] * m
        powers[k] += 1
        poly = add_term(F, poly, powers, F.neg(rng.randrange(1, F.size)))
        gens.append(poly)
    linear = [[[1 if v == 0 else 0 for v in range(m)], 1]]
    for i in range(1, m):
        linear = add_term(F, linear, [1 if v == i else 0 for v in range(m)], two)
    gens.append(add_term(F, linear, [0] * m, F.neg(gen_power(F, 1))))
    return gens


def dense(F, n, rng):
    """`n` dense quadrics in `n` variables with random coefficients."""
    monomials = [[0] * n]
    for i in range(n):
        monomials.append([1 if v == i else 0 for v in range(n)])
    for i in range(n):
        for j in range(i, n):
            powers = [0] * n
            powers[i] += 1
            powers[j] += 1
            monomials.append(powers)
    return [[[m, rng.randrange(1, F.size)] for m in monomials] for _ in range(n)]


FAMILIES = {"cyclic": cyclic, "katsura": katsura, "dense": dense}


def system(case, seed):
    family, size, field_name = case
    F = field(field_name)
    rng = random.Random(f"{seed}/{family}/{size}/{field_name}")
    gens = [lex_storage(f) for f in FAMILIES[family](F, size, rng)]
    variables = len(gens[0][0][0])
    return F, {"field": field_name, "variables": variables, "order": "grevlex", "generators": gens}


def term_text(powers, coefficient):
    return "*".join([coefficient] + [f"x{i}^{e}" for i, e in enumerate(powers) if e])


def singular_script(F, payload, mode, root=None):
    n = payload["variables"]
    names = ",".join(f"x{i}" for i in range(n))
    lines = ["option(redSB);", "option(redTail);", "int k;", "int j;"]
    if mode == "minpoly":
        lines += [f"ring r=({F.p},a),({names}),dp;", f"minpoly={F.minpoly()};"]
        value = F.singular
    else:
        # `b = a^root` is a root of Hex's modulus in Singular's GF(q).
        lines += [f"ring r=({F.p}^{F.degree},a),({names}),dp;", f"number b=a^{root};"]
        def value(code):
            terms = [f"{d}*b^{i}" for i, d in enumerate(F.digits(code)) if d]
            return "(" + "+".join(terms) + ")" if terms else "0"
    gens = ",".join("+".join(term_text(e, value(c)) for e, c in f) for f in payload["generators"])
    lines += [f"ideal I={gens};", "int t0=rtimer;", "ideal B=std(I);",
              'print("BASIS "+string(ncols(B)));']
    if mode == "minpoly":
        lines += ["poly g;",
                  'for(k=1;k<=ncols(B);k++){if(B[k]!=0){g=B[k]/leadcoef(B[k]);print("POLY");'
                  'for(j=1;j<=size(g);j++){print("TERM "+string(leadexp(g[j]))+" "+string(leadcoef(g[j])));}}}']
    lines += ["quit;", ""]
    return "\n".join(lines)


def singular_basis(F, n, text):
    basis = []
    for line in text.splitlines():
        if line == "POLY":
            basis.append([])
        elif line.startswith("TERM "):
            _, exponents, coefficient = line.split(" ", 2)
            basis[-1].append((list(map(int, exponents.split(","))), F.parse(coefficient)))
    return basis


def gf_root(F, singular):
    """Least `k` with `a^k` a root of Hex's modulus in Singular's GF(q)."""
    poly = "+".join(f"{c}*b^{i}" for i, c in enumerate(F.modulus) if c)
    script = (f"ring s=({F.p}^{F.degree},a),z,dp;\nint k;number b;\n"
              f"for(k=0;k<{F.size - 1};k++){{b=a^k;if({poly}==0){{print(\"ROOT \"+string(k));break;}}}}\n"
              "quit;\n")
    out = subprocess.run([singular, "-q", "--no-rc", "--no-warn"], input=script, text=True,
                         capture_output=True, check=True).stdout
    return int(re.search(r"ROOT (\d+)", out)[1])


def msolve_input(F, payload):
    n = payload["variables"]
    names = ",".join(f"x{i}" for i in range(n))
    polys = ["+".join(term_text(e, hex(c)) for e, c in f) for f in payload["generators"]]
    return f"{names}\n{MSOLVE[payload['field']]}\n" + ",\n".join(polys) + "\n"


def msolve_basis(n, text):
    """Parse msolve's reduced basis; coefficients are hexadecimal field bytes."""
    body = "".join(line for line in text.splitlines() if not line.startswith("#"))
    body = body.strip()
    assert body.startswith("[") and body.endswith("]:"), "invalid msolve output"
    basis = []
    for poly in body[1:-2].split(","):
        terms = []
        for term in poly.split("+"):
            factors = term.split("*")
            powers = [0] * n
            for f in factors[1:]:
                name, e = f.split("^")
                powers[int(name[1:])] = int(e)
            terms.append((powers, int(factors[0], 16)))
        basis.append(terms)
    return basis


def run(cmd, cpu, timeout):
    start = time.perf_counter()
    result = subprocess.run(["taskset", "-c", str(cpu), *cmd], capture_output=True, text=True,
                            timeout=timeout)
    elapsed = time.perf_counter() - start
    if result.returncode != 0:
        raise RuntimeError(f"{cmd[0]} failed: {result.stderr[-2000:]}")
    return elapsed, result.stdout


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--hex", type=Path, default=ROOT / ".lake/build/bin/hexgroebner_extension")
    parser.add_argument("--singular", default=os.environ.get("HEX_CMP_SINGULAR", "Singular"))
    # The libtool wrapper sets the library path for the uninstalled build.
    parser.add_argument("--msolve", default=str(Path(os.environ["HEX_CMP_MSOLVE_SOURCE"]) / "msolve")
                        if "HEX_CMP_MSOLVE_SOURCE" in os.environ else "msolve")
    parser.add_argument("--rounds", type=int, default=3)
    parser.add_argument("--seed", type=int, default=1)
    parser.add_argument("--timeout", type=float, default=600)
    parser.add_argument("--cases", default="cyclic:4,cyclic:5,katsura:3,katsura:4,dense:4")
    parser.add_argument("--fields", default="gfq5^4,gfq7^3,gf2^4,gf2^8,gf2^16")
    parser.add_argument("--work", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    args.work.mkdir(parents=True, exist_ok=True)
    cpu, lease = cpu_lease()
    records = []
    for spec in args.cases.split(","):
        family, size = spec.split(":")
        for field_name in args.fields.split(","):
            case = (family, int(size), field_name)
            label = f"{family}-{size}/{field_name}"
            F, payload = system(case, args.seed)
            stem = args.work / label.replace("/", "_").replace("^", "")
            (stem.with_suffix(".json")).write_text(json.dumps(payload))
            arms = {"hex": [str(args.hex), str(stem.with_suffix(".json"))]}
            for mode in ("minpoly", "gf"):
                if mode == "gf" and F.size >= 2 ** 16:
                    continue
                path = stem.parent / (stem.name + f".{mode}.sing")
                root = gf_root(F, args.singular) if mode == "gf" else None
                path.write_text(singular_script(F, payload, mode, root))
                arms[f"singular-{mode}"] = [args.singular, "-q", "--no-rc", "--no-warn", str(path)]
            if field_name in MSOLVE:
                path = stem.with_suffix(".ms")
                path.write_text(msolve_input(F, payload))
                arms["msolve"] = [args.msolve, "-g", "2", "-t", "1", "-f", str(path),
                                  "-o", str(stem.with_suffix(".msout"))]
            # Correctness: Hex accepted, and equal to Singular in the same presentation.
            _, hex_out = run(arms["hex"], cpu, args.timeout)
            hex_result = json.loads(hex_out)
            if not hex_result["accepted"] or not hex_result["candidateMatches"]:
                raise RuntimeError(f"{label}: Hex result not accepted")
            _, sing_out = run(arms["singular-minpoly"], cpu, args.timeout)
            oracle = singular_basis(F, payload["variables"], sing_out)
            if canonical(hex_result["basis"]) != canonical(oracle):
                raise RuntimeError(f"{label}: Hex basis differs from Singular")
            record = {"case": label, "cpu": cpu, "basisSize": hex_result["basisSize"],
                      "pairEntries": hex_result["pairEntries"],
                      "reduceEntries": hex_result["reduceEntries"], "samples": {},
                      "hexStages": []}
            for comparator in [a for a in arms if a != "hex"]:
                samples = {"hex": [], comparator: []}
                for r in range(args.rounds):
                    order = ["hex", comparator] if r % 2 == 0 else [comparator, "hex"]
                    for arm in order:
                        elapsed, out = run(arms[arm], cpu, args.timeout)
                        samples[arm].append(elapsed)
                        if arm == "hex":
                            stage = json.loads(out)
                            record["hexStages"].append({k: stage[k] for k in
                                ("candidateNanos", "basisNanos", "checkNanos")})
                record["samples"][comparator] = samples
                ratio = statistics.median(samples["hex"]) / statistics.median(samples[comparator])
                print(f"{label:24} {comparator:16} hex {statistics.median(samples['hex']):9.4f}s "
                      f"cmp {statistics.median(samples[comparator]):9.4f}s ratio {ratio:9.1f}",
                      flush=True)
            if "msolve" in arms:
                text = stem.with_suffix(".msout").read_text()
                if canonical(msolve_basis(payload["variables"], text)) != canonical(oracle):
                    raise RuntimeError(f"{label}: msolve basis differs from Singular")
            records.append(record)
            args.out.write_text(json.dumps(records, indent=1) + "\n")
    lease.close()


if __name__ == "__main__":
    main()
