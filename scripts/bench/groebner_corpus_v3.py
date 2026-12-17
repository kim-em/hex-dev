#!/usr/bin/env python3
"""Freeze corpus v3: every input of the fixed F4 corpus v2 plus larger instances.

v2's noon, minrank, dense-quadratic, triangular and positive-dimensional
families finish under default msolve in well under a second, so they measure
fixed per-process costs rather than F4 scaling. v3 keeps every v2 input
unchanged (same paths, bytes and case records) and adds larger instances of
those families, each over the same three fields as v2. Every added input is
generated here from its mathematical definition or from a seeded generator;
no polynomial file is copied from another repository.

    python3 scripts/bench/groebner_corpus_v3.py --output /new/f4-fixed-corpus-v3

reads `reports/bench-results/raw/f4-fixed-corpus-v2.tar.xz` (or `--base`),
checks its SHA-256, and writes the v3 directory; pack it with
`tar -cJf f4-fixed-corpus-v3.tar.xz -C /new f4-fixed-corpus-v3`.
`--instance NAME --field P` prints one input (for sizing new cases).
"""
import argparse
import hashlib
import io
import itertools
import json
from pathlib import Path
import random
import sys
import tarfile

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
from scripts.bench.groebner_corpus import FIELDS, canonical, encoded, generated, sha  # noqa: E402

BASE = ROOT / 'reports/bench-results/raw/f4-fixed-corpus-v2.tar.xz'
BASE_SHA256 = '56ec21d063e39e27605c37456166cca47dcad446daea018d7afcd81b97782812'
BASE_SUITE_SHA256 = '6c31fbb932b207c8ed965d12ab7c8b352adda94ccda40d7601f7c9870f689463'
NAME = 'f4-fixed-corpus-v3'
SEED = 109873000

NOON = ('Noon\'s neural-network model: 10 x_i (sum_{j != i} x_j^2) - 11 x_i + 10, i = 1..n, the integer '
        'form of x_i (sum_{j != i} x_j^2) - 1.1 x_i + 1. V. W. Noonburg, "A neural network modeled by an '
        'adaptive Lotka-Volterra system", SIAM J. Appl. Math. 49(6), 1989, 1779-1792.')
MINRANK = ('Generalized MinRank: every r x r minor of a p x q matrix whose entries are dense polynomials '
           'of degree d with seeded uniformly random coefficients, in (p-r+1)(q-r+1) variables (rank at '
           'most r-1; the same parameters as v2\'s minrank_d_p_q_r inputs). J.-C. Faugere, M. Safey El Din, '
           'P.-J. Spaenlehauer, "On the complexity of the generalized MinRank problem", J. Symbolic '
           'Comput. 55, 2013, 30-58.')
UNDERDETERMINED = ('Underdetermined random quadratic system: m < n dense quadrics (all monomials of degree at '
                   'most 2, seeded uniformly random coefficients) in n variables, a positive-dimensional ideal '
                   'of dimension n - m (here m = n - 2, two free dimensions as in v2\'s positive-dimensional '
                   'inputs); the random underdetermined quadratic systems of the MQ Challenge Types IV-VI (T. '
                   'Yasuda, X. Dahan, Y.-J. Huang, T. Takagi, K. Sakurai, "MQ Challenge: hardness evaluation '
                   'of solving multivariate quadratic problems", IACR ePrint 2015/275), here generated over '
                   'the v2 fields without field equations.')
DEFINITIONS = {
    'noon': NOON,
    'minrank': MINRANK,
    'dense-quadratic': 'v2 seeded generator `dense-quadratic` (groebner_corpus.py): n dense quadrics '
                       'with linear terms in n variables, seeded uniformly random coefficients.',
    'triangular': 'v2 generator `triangular` (groebner_corpus.py): x_i x_{n-1} - x_{i+1} for '
                  'i < n-1, and x_{n-1}^2 - 1.',
    'positive-dimensional': 'v2 generator `positive-dimensional` (groebner_corpus.py): x_i - '
                            'x_{i+1} x_{i+2} for i < n-2, leaving two free variables.',
}
# The added primary cases of each family (every one over all three v2 fields).
ADDED = {
    'noon': ['noon9', 'noon10'],
    'minrank': ['minrank_d_2_p_2_q_9_r_2', 'minrank_d_2_p_2_q_10_r_2'],
    'dense-quadratic': ['dense-quadratic12', 'dense-quadratic13'],
    'triangular': ['triangular150', 'triangular200'],
    'positive-dimensional': ['mq-n12-m10', 'mq-n13-m11'],
}


def monomial(n, *indices):
    powers = [0] * n
    for i in indices:
        powers[i] += 1
    return powers


def noon(n, p):
    polynomials = []
    for i in range(n):
        polynomial = [[monomial(n, i, j, j), 10] for j in range(n) if j != i]
        polynomial += [[monomial(n, i), -11], [monomial(n), 10]]
        polynomials.append(polynomial)
    return polynomials


def poly_mul(a, b, p):
    out = {}
    for ea, ca in a.items():
        for eb, cb in b.items():
            key = tuple(x + y for x, y in zip(ea, eb))
            out[key] = (out.get(key, 0) + ca * cb) % p
    return {k: v for k, v in out.items() if v}


def poly_sub(a, b, p):
    out = dict(a)
    for e, c in b.items():
        out[e] = (out.get(e, 0) - c) % p
    return {k: v for k, v in out.items() if v}


def determinant(matrix, p):
    """Laplace expansion along the first row (r is small)."""
    if len(matrix) == 1:
        return matrix[0][0]
    total = {}
    for j, entry in enumerate(matrix[0]):
        minor = [row[:j] + row[j+1:] for row in matrix[1:]]
        term = poly_mul(entry, determinant(minor, p), p)
        total = poly_sub(total, term, p) if j % 2 else poly_sub(total, {e: -c % p for e, c in term.items()}, p)
    return total


def minrank(d, rows, cols, r, p, seed):
    n = (rows - r + 1) * (cols - r + 1)
    rng = random.Random(seed)
    support = [e for e in itertools.product(range(d + 1), repeat=n) if sum(e) <= d]
    support.sort(key=lambda e: (sum(e), e))
    matrix = [[{e: rng.randrange(p) for e in support} for _ in range(cols)] for _ in range(rows)]
    matrix = [[{e: c for e, c in entry.items() if c} for entry in row] for row in matrix]
    polynomials = []
    for rs in itertools.combinations(range(rows), r):
        for cs in itertools.combinations(range(cols), r):
            det = determinant([[matrix[i][j] for j in cs] for i in rs], p)
            polynomials.append([[list(e), c] for e, c in det.items()])
    return n, polynomials


def underdetermined(n, m, p, seed):
    """m < n dense quadrics with linear and constant terms in n variables."""
    rng = random.Random(seed)
    support = ([monomial(n)] + [monomial(n, i) for i in range(n)]
               + [monomial(n, i, j) for i in range(n) for j in range(i, n)])
    return [[[powers, rng.randrange(p)] for powers in support] for _ in range(m)]


def instance(name, p):
    """The input `name` over F_p, and its provenance."""
    family, size = parse(name)
    seed = SEED + 1000 * sum(size) + p
    if family == 'noon':
        (n,) = size
        value = dict(p=p, variables=n, order='grevlex', generators=canonical(noon(n, p), p, n))
        return family, value, dict(generator='noon', definition=NOON)
    if family == 'minrank':
        d, rows, cols, r = size
        n, polynomials = minrank(d, rows, cols, r, p, seed)
        value = dict(p=p, variables=n, order='grevlex', generators=canonical(polynomials, p, n))
        return family, value, dict(generator='minrank', seed=seed, d=d, rows=rows, cols=cols, r=r,
                                   definition=MINRANK)
    if family == 'positive-dimensional' and len(size) == 2:
        n, m = size
        value = dict(p=p, variables=n, order='grevlex', generators=canonical(underdetermined(n, m, p, seed), p, n))
        return family, value, dict(generator='underdetermined-quadratic', seed=seed, n=n, m=m,
                                   definition=UNDERDETERMINED)
    (n,) = size
    value = generated(family, n, p, seed)
    return family, value, dict(generator=family, seed=seed, definition=DEFINITIONS[family])


def parse(name):
    if name.startswith('mq-n'):
        n, m = name.removeprefix('mq-n').split('-m')
        return 'positive-dimensional', (int(n), int(m))
    if name.startswith('minrank_'):
        _, d, _, rows, _, cols, _, r = name.removeprefix('minrank_').split('_')
        return 'minrank', (int(d), int(rows), int(cols), int(r))
    for family in ['noon', 'dense-quadratic', 'triangular', 'positive-dimensional']:
        if name.startswith(family) and name[len(family):].isdigit():
            return family, (int(name[len(family):]),)
    raise ValueError(name)


def base_files(path):
    data = path.read_bytes()
    assert sha(data) == BASE_SHA256, 'v2 corpus archive SHA-256 differs'
    files = {}
    with tarfile.open(fileobj=io.BytesIO(data), mode='r:xz') as tar:
        for member in tar.getmembers():
            if member.isfile():
                top, _, relative = member.name.partition('/')
                assert top == 'f4-fixed-corpus-v2' and relative
                files[relative] = tar.extractfile(member).read()
    assert sha(files['suite.json']) == BASE_SUITE_SHA256, 'v2 corpus suite differs'
    return files


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument('--base', type=Path, default=BASE)
    parser.add_argument('--output', type=Path)
    parser.add_argument('--instance')
    parser.add_argument('--field', type=int)
    args = parser.parse_args()
    if args.instance:
        print(json.dumps(instance(args.instance, args.field)[1]))
        return
    v2 = base_files(args.base)
    out = args.output.resolve()
    out.mkdir(exist_ok=False)
    files = {}

    def put(path, data):
        assert path not in files
        files[path] = sha(data)
        dest = out / path
        dest.parent.mkdir(parents=True, exist_ok=True)
        dest.write_bytes(data)

    # Every v2 file keeps its path and bytes; v2's own suite and generator move under v2/.
    for relative, data in sorted(v2.items()):
        if relative in ('suite.json', 'generator.py', 'sha256.json'):
            put(f'v2/{relative}', data)
        else:
            put(relative, data)
    suite = json.loads(v2['suite.json'])
    cases = list(suite['cases'])
    added = []
    for family, names in ADDED.items():
        for name in names:
            for width, p in FIELDS:
                kind, value, provenance = instance(name, p)
                assert kind == family
                relative = f'primary/{name}-{width}.json'
                put(relative, encoded(value))
                case = dict(name=f'{name}-{width}', family=family, split='primary', input=relative,
                            p=p, variables=value['variables'], order='grevlex',
                            input_sha256=files[relative], provenance=provenance)
                cases.append(case)
                added.append(case['name'])
    primary = [c for c in cases if c['split'] == 'primary']
    protocol = dict(suite['protocol'], format=3,
                    purpose='Fixed F4 performance corpus v3: every v2 input unchanged, plus larger '
                            'instances of the families v2 only sampled below one second; no performance '
                            'result or leadership claim.',
                    primary=f'{len(primary)} grevlex systems: the 90 of v2 and {len(added)} added, every '
                            'case in each of three prime fields; ten equally weighted families.',
                    base=dict(archive='f4-fixed-corpus-v2.tar.xz', sha256=BASE_SHA256,
                              suite_sha256=BASE_SUITE_SHA256),
                    added=added,
                    scoring_threshold='Also report the family-balanced ratio over the inputs where default '
                                      'msolve takes at least one second (the median of its own repetitions).',
                    generator_sha256=sha(Path(__file__).read_bytes()))
    del protocol['public_revision']
    protocol['v2_public_revision'] = suite['protocol']['public_revision']
    put('suite.json', encoded(dict(protocol=protocol, cases=cases)))
    put('generator.py', Path(__file__).read_bytes())
    (out / 'sha256.json').write_bytes(encoded(files))
    print(json.dumps(dict(output=str(out), cases=len(cases), primary=len(primary),
                          suite_sha256=files['suite.json'])))


if __name__ == '__main__':
    main()
