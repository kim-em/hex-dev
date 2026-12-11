#!/usr/bin/env python3
"""Frozen corpus for issue #10674: random, p-1-hard, and special-form primes.
Candidates come from SHAKE256(domain/stratum/digits/index/counter); rejection
sampling (no nextprime rounding). Primality: sympy.isprime (BPSW, probable);
every kernel-accepted certificate later confirms its subject."""
import hashlib, json, sys
import sympy
from sympy import isprime

DOMAIN = "hex-10674-corpus/v1"


def stream(*parts):
    c = 0
    while True:
        h = hashlib.shake_256("/".join(map(str, parts + (c,))).encode()).digest(160)
        yield int.from_bytes(h, "big"), c
        c += 1


def rand_digits(digits, *tag):
    lo, hi = 10 ** (digits - 1), 10 ** digits
    for x, c in stream(DOMAIN, *tag):
        cand = (lo + x % (hi - lo)) | 1
        if cand < hi and isprime(cand):
            return cand, c


def rand_prime_bits(bits, *tag):
    for x, _ in stream(DOMAIN, *tag):
        cand = (x % (1 << bits)) | (1 << (bits - 1)) | 1
        if isprime(cand):
            return cand


def hard(digits, idx):
    """p = 2*r1*r2 + 1 with balanced primes r1, r2 ~ sqrt(p/2).  Any Pocklington
    certificate (sqrt or cube-root threshold) must split the balanced semiprime
    r1*r2, which is beyond ECM/rho once r1, r2 have roughly 25+ digits."""
    for k in range(100000):
        total_bits = int(digits * 3.3219281) - 1 + (k % 3) - 1
        half = total_bits // 2
        r1 = rand_prime_bits(half, "hard-r1", digits, idx, k)
        r2 = rand_prime_bits(total_bits - half, "hard-r2", digits, idx, k)
        p = 2 * r1 * r2 + 1
        if len(str(p)) == digits and isprime(p):
            return p, dict(r1=r1, r2=r2, k=k)
    raise RuntimeError


cases = []
SIZES = [20, 30, 40, 50, 60, 70, 80, 90, 100, 115, 130, 145, 154]
for d in SIZES:
    for i in range(6):
        p, c = rand_digits(d, "random", d, i)
        cases.append(dict(id=f"random-{d}-{i}", stratum="random", subject=str(p), counter=c))
    for i in range(4):
        p, meta = hard(d, i)
        cases.append(dict(id=f"hard-{d}-{i}", stratum="pminus1-hard", subject=str(p),
                          construction={k: str(v) for k, v in meta.items()}))
for d in [200, 250, 300]:
    for i in range(2):
        p, c = rand_digits(d, "random", d, i)
        cases.append(dict(id=f"random-{d}-{i}", stratum="random-above-ceiling",
                          subject=str(p), counter=c))

special = {
    "M61": 2 ** 61 - 1, "M89": 2 ** 89 - 1, "M107": 2 ** 107 - 1, "M127": 2 ** 127 - 1,
    "Curve25519": 2 ** 255 - 19, "P-256": 2 ** 256 - 2 ** 224 + 2 ** 192 + 2 ** 96 - 1,
    "secp256k1": 2 ** 256 - 2 ** 32 - 977, "P-384": 2 ** 384 - 2 ** 128 - 2 ** 96 + 2 ** 32 - 1,
    "Curve448": 2 ** 448 - 2 ** 224 - 1, "M521(P-521)": 2 ** 521 - 1,
    "R19": (10 ** 19 - 1) // 9, "R23": (10 ** 23 - 1) // 9, "R317": (10 ** 317 - 1) // 9,
}
for n in range(380, 520):
    if isprime(3 * 2 ** n + 1):
        special[f"3*2^{n}+1"] = 3 * 2 ** n + 1
        break
for k in range(1, 5000, 2):
    if isprime(10 ** 99 + k):
        special[f"10^99+{k}"] = 10 ** 99 + k
        break
for k in range(1, 5000, 2):
    if isprime(10 ** 149 + k):
        special[f"10^149+{k}"] = 10 ** 149 + k
        break
for k in range(1, 100000):
    q = rand_prime_bits(380, "safe", k)
    if isprime(2 * q + 1):
        special["safe-prime-381b"] = 2 * q + 1
        break
for name, p in special.items():
    assert isprime(p), name
    cases.append(dict(id=f"special-{name}", stratum="special", subject=str(p)))
for c in cases:
    n = int(c["subject"])
    c["digits"] = len(str(n))
    c["bits"] = n.bit_length()
blob = json.dumps(cases, sort_keys=True)
out = dict(domain=DOMAIN, sympy=sympy.__version__, primality="sympy.isprime (BPSW)",
           generator_sha256=hashlib.sha256(open(__file__, "rb").read()).hexdigest(),
           sha256=hashlib.sha256(blob.encode()).hexdigest(), cases=cases)
json.dump(out, open(sys.argv[1], "w"), indent=1)
print(len(cases), out["sha256"])
