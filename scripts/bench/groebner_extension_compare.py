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
Before timing, an untimed Hex run must be accepted by replay and its reduced
basis must equal Singular's (minpoly mode, transported coefficientwise). The
timed Hex arm makes exactly one checked `basisWith` call. Every timed run of
every arm is validated: the reduced basis (leading monomials for Singular's GF
mode) and, for Singular, a complete run with no diagnostics. Each sample is
the process wall-clock time on one leased CPU, with Hex's internal `basisWith`
time and Singular's internal `std` time retained beside it. Arms alternate AB
then BA over an even number of rounds. Every sample, failure and the run
metadata are appended to the output as JSON Lines as soon as they complete.
"""
from __future__ import annotations

import argparse
import itertools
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
from scripts.bench.neutral import neutral
from scripts.oracle.groebner_extension import Field, canonical

FIELDS = {
    "gfq5^4": {"p": 5, "degree": 4, "modulus": [2, 0, 0, 0, 1]},
    "gfq7^3": {"p": 7, "degree": 3, "modulus": [4, 0, 6, 1]},
    "gfq7^5": {"p": 7, "degree": 5, "modulus": [4, 1, 0, 0, 0, 1]},
    "gfq251^2": {"p": 251, "degree": 2, "modulus": [1, 0, 1]},
    "gf2^4": {"p": 2, "degree": 4, "modulus": [1, 1, 0, 0, 1]},
    "gf2^8": {"p": 2, "degree": 8, "modulus": [1, 1, 0, 1, 1, 0, 0, 0, 1]},
    "gf2^16": {"p": 2, "degree": 16, "modulus": [1, 0, 1, 1, 0, 1] + [0] * 10 + [1]},
    "gf2^40": {"p": 2, "degree": 40, "modulus": [1, 0, 0, 1, 1, 1] + [0] * 34 + [1]},
    "gf2^63": {"p": 2, "degree": 63, "modulus": [1, 1] + [0] * 61 + [1]},
    "gf2poly^16": {"p": 2, "degree": 16, "modulus": [1, 0, 1, 1, 0, 1] + [0] * 10 + [1]},
    "gf2poly^40": {"p": 2, "degree": 40, "modulus": [1, 0, 0, 1, 1, 1] + [0] * 34 + [1]},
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


def cubic(F, n, rng):
    """`n` dense cubics in `n` variables with random coefficients."""
    monomials = [list(e) for e in itertools.product(range(4), repeat=n) if sum(e) <= 3]
    return [[[m, rng.randrange(1, F.size)] for m in monomials] for _ in range(n)]


def noon(F, n, rng):
    """Noon-n: `x_i (sum_{j != i} x_j^2) - c x_i + 1` for each `i`, with every
    term scaled by a random nonzero field element."""
    gens = []
    for i in range(n):
        poly = []
        for j in range(n):
            if j != i:
                powers = [0] * n
                powers[i] += 1
                powers[j] += 2
                poly = add_term(F, poly, powers, rng.randrange(1, F.size))
        powers = [0] * n
        powers[i] = 1
        poly = add_term(F, poly, powers, rng.randrange(1, F.size))
        poly = add_term(F, poly, [0] * n, rng.randrange(1, F.size))
        gens.append(poly)
    return gens


FAMILIES = {"cyclic": cyclic, "katsura": katsura, "dense": dense, "cubic": cubic, "noon": noon}

# Named case sets for `--cases`. `wide` reaches inputs whose checked run is
# dominated by different phases: cyclic-7 and noon-7, where F4 is a large
# share, and dense quadrics and cubics and katsura-7 to -9, where the
# certificate is.
CASE_SETS = {
    "small": "cyclic:4,cyclic:5,katsura:3,katsura:4,dense:4",
    "wide": "cyclic:6,cyclic:7,katsura:6,katsura:7,katsura:8,katsura:9,dense:5,dense:6,dense:7,"
            "dense:8,dense:9,cubic:5,cubic:6,noon:5,noon:6,noon:7",
}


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
    # Both modes print the whole monic basis, so the output work matches; only
    # minpoly coefficients are parsed (GF coefficients are checked through the
    # leading monomials, which the isomorphism preserves).
    lines += [f"ideal I={gens};", 'system("--ticks-per-sec",1000000);', "int t0=rtimer;",
              "ideal B=std(I);", 'print("MICROS "+string(rtimer-t0));', "poly g;",
              'for(k=1;k<=ncols(B);k++){if(B[k]!=0){g=B[k]/leadcoef(B[k]);print("POLY");'
              'for(j=1;j<=size(g);j++){print("TERM "+string(leadexp(g[j]))+" "+string(leadcoef(g[j])));}}}',
              'print("END");', "quit;", ""]
    return "\n".join(lines)


def singular_output(text, parse=None):
    """Monic basis terms of a complete Singular run; any diagnostic is a failure."""
    lines = text.splitlines()
    if not lines or lines[-1] != "END" or any(line.lstrip().startswith("?") for line in lines):
        raise RuntimeError(f"incomplete Singular run: {text[-2000:]}")
    basis, micros = [], None
    for line in lines:
        if line == "POLY":
            basis.append([])
        elif line.startswith("TERM "):
            _, exponents, coefficient = line.split(" ", 2)
            basis[-1].append((list(map(int, exponents.split(","))),
                              parse(coefficient) if parse else coefficient))
        elif line.startswith("MICROS "):
            micros = int(line.split()[1])
    return basis, micros


def heads(basis):
    """Sorted grevlex leading monomials of a basis given by its terms."""
    key = lambda e: (sum(e), tuple(-x for x in reversed(e)))
    return sorted(tuple(max((t[0] for t in f), key=key)) for f in basis)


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


def version(cmd):
    try:
        out = subprocess.run(cmd, capture_output=True, text=True, timeout=60)
        return (out.stdout + out.stderr).strip().splitlines()[0]
    except (OSError, IndexError, subprocess.TimeoutExpired):
        return None


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--hex", type=Path, default=ROOT / ".lake/build/bin/hexgroebner_extension")
    parser.add_argument("--singular", default=os.environ.get("HEX_CMP_SINGULAR", "Singular"))
    # The libtool wrapper sets the library path for the uninstalled build.
    parser.add_argument("--msolve", default=str(Path(os.environ["HEX_CMP_MSOLVE_SOURCE"]) / "msolve")
                        if "HEX_CMP_MSOLVE_SOURCE" in os.environ else "msolve")
    parser.add_argument("--rounds", type=int, default=4, help="even: AB and BA alternate")
    parser.add_argument("--seed", type=int, default=1)
    parser.add_argument("--timeout", type=float, default=600)
    parser.add_argument("--cases", default="small",
                        help="family:size,... or a name in CASE_SETS (small, wide)")
    parser.add_argument("--fields", default="gfq5^4,gfq7^3,gf2^4,gf2^8,gf2^16")
    parser.add_argument("--work", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True, help="JSON Lines, one record per run")
    args = parser.parse_args()
    if args.rounds <= 0 or args.rounds % 2:
        parser.error("--rounds must be a positive even number")
    args.work.mkdir(parents=True, exist_ok=True)
    cpu, lease = cpu_lease()
    out = args.out.open("a")

    def emit(record):
        out.write(json.dumps(neutral(record)) + "\n")
        out.flush()
        os.fsync(out.fileno())

    emit({"kind": "metadata", "seed": args.seed, "rounds": args.rounds, "cpu": cpu,
          "loadavg": os.getloadavg(), "singular": version([args.singular, "--version"]),
          "msolve": version([args.msolve, "-V"]), "hex": str(args.hex),
          "time": time.strftime("%Y-%m-%dT%H:%M:%S")})
    for spec in CASE_SETS.get(args.cases, args.cases).split(","):
        family, size = spec.split(":")
        for field_name in args.fields.split(","):
            label = f"{family}-{size}/{field_name}"
            F, payload = system((family, int(size), field_name), args.seed)
            stem = args.work / label.replace("/", "_").replace("^", "")
            stem.with_suffix(".json").write_text(json.dumps(payload))
            arms = {"hex": [str(args.hex), "--checked", str(stem.with_suffix(".json"))]}
            checks = {}
            for mode in ("minpoly", "gf"):
                if mode == "gf" and F.size >= 2 ** 16:
                    continue  # Singular's Zech tables stop below 2^16
                path = stem.parent / (stem.name + f".{mode}.sing")
                root = gf_root(F, args.singular) if mode == "gf" else None
                path.write_text(singular_script(F, payload, mode, root))
                arms[f"singular-{mode}"] = [args.singular, "-q", "--no-rc", "--no-warn", str(path)]
            if field_name in MSOLVE:
                path = stem.with_suffix(".ms")
                path.write_text(msolve_input(F, payload))
                arms["msolve"] = [args.msolve, "-g", "2", "-t", "1", "-f", str(path),
                                  "-o", str(stem.with_suffix(".msout"))]
            try:
                # Correctness, untimed: complete certificate data and the
                # Singular basis in Hex's own presentation.
                _, full = run([str(args.hex), str(stem.with_suffix(".json"))], cpu, args.timeout)
                full = json.loads(full)
                if not full["accepted"] or not full["candidateMatches"]:
                    raise RuntimeError("Hex result not accepted")
                _, text = run(arms["singular-minpoly"], cpu, args.timeout)
                oracle, _ = singular_output(text, F.parse)
                if canonical(full["basis"]) != canonical(oracle):
                    raise RuntimeError("Hex basis differs from Singular")
                expected = canonical(full["basis"])
                checks = {
                    "hex": lambda text: canonical(json.loads(text)["basis"]) == expected,
                    "singular-minpoly": lambda text: canonical(singular_output(text, F.parse)[0]) == expected,
                    "singular-gf": lambda text: heads(singular_output(text)[0]) == heads(full["basis"]),
                    "msolve": lambda text: canonical(msolve_basis(payload["variables"],
                        stem.with_suffix(".msout").read_text())) == expected}
                emit({"kind": "case", "case": label, "basisSize": full["basisSize"],
                      "pairEntries": full["pairEntries"], "reduceEntries": full["reduceEntries"],
                      "quotientTerms": full["quotientTerms"], "candidateNanos": full["candidateNanos"],
                      "checkNanos": full["checkNanos"], "commands": arms})
            except (RuntimeError, subprocess.TimeoutExpired, ValueError, KeyError) as e:
                emit({"kind": "failure", "case": label, "stage": "correctness", "error": str(e)})
                continue
            for comparator in [a for a in arms if a != "hex"]:
                samples = {"hex": [], comparator: []}
                for r in range(args.rounds):
                    for arm in (["hex", comparator] if r % 2 == 0 else [comparator, "hex"]):
                        record = {"kind": "sample", "case": label, "comparator": comparator,
                                  "arm": arm, "round": r, "loadavg": os.getloadavg()[0]}
                        try:
                            elapsed, text = run(arms[arm], cpu, args.timeout)
                            if not checks[arm](text):
                                raise RuntimeError("basis differs")
                        except (RuntimeError, subprocess.TimeoutExpired, ValueError) as e:
                            emit(dict(record, error=str(e)))
                            continue
                        record["seconds"] = elapsed
                        if arm == "hex":
                            record["internalNanos"] = json.loads(text)["basisNanos"]
                        elif arm.startswith("singular"):
                            record["internalNanos"] = 1000 * singular_output(text)[1]
                        samples[arm].append(elapsed)
                        emit(record)
                if samples["hex"] and samples[comparator]:
                    ratio = statistics.median(samples["hex"]) / statistics.median(samples[comparator])
                    print(f"{label:24} {comparator:16} hex {statistics.median(samples['hex']):9.4f}s "
                          f"cmp {statistics.median(samples[comparator]):9.4f}s ratio {ratio:9.1f}",
                          flush=True)
    out.close()
    lease.close()


if __name__ == "__main__":
    main()
