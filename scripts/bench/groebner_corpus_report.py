#!/usr/bin/env python3
"""Check the fixed F4 corpus and reproduce its measurement protocol."""
import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
from scripts.bench.fetch_raw import resolve
from scripts.bench.groebner_capsule import Capsule
from scripts.bench.groebner_trie_report import require


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--archive', type=Path, required=True)
    parser.add_argument('--report', type=Path, required=True)
    parser.add_argument('--check', action='store_true')
    parser.add_argument('--current', action='store_true')
    args = parser.parse_args()
    cap = Capsule(args.archive)
    suite = cap.json('suite.json')
    protocol, cases = suite['protocol'], suite['cases']
    if protocol['format'] == 3:
        return check_v3(cap, args)
    require(protocol['format'] == 2, 'corpus protocol version differs')
    require(len(cases) == 126 and len({c['name'] for c in cases}) == 126, 'case identities differ')
    require(Counter(c['split'] for c in cases) == {'primary': 90, 'lex': 9, 'heldout': 27},
            'split sizes differ')
    fields = {2, 32003, 2147483647}
    families = {'cyclic', 'kat', 'eco', 'noon', 'reimer', 'minrank', 'sparse-structured',
                'dense-quadratic', 'triangular', 'positive-dimensional'}
    primary = [c for c in cases if c['split'] == 'primary']
    require(Counter(c['family'] for c in primary) == dict.fromkeys(families, 9), 'family balance differs')
    require(Counter((c['family'], c['p']) for c in primary) ==
            {(f, p): 3 for f in families for p in fields}, 'field balance differs')
    for c in cases:
        raw = cap.read(c['input'])
        require(hashlib.sha256(raw).hexdigest() == c['input_sha256'], 'input hash differs')
        value = cap.json(c['input'])
        require(value['p'] == c['p'] and value['p'] in fields and
                value['variables'] == c['variables'] and type(value['variables']) is int and
                value['variables'] > 0 and value['order'] == c['order'] and
                c['order'] == ('lex' if c['split'] == 'lex' else 'grevlex'), 'field/order metadata differs')
        require(value['generators'], 'missing generators')
        for polynomial in value['generators']:
            require(polynomial and len({tuple(e) for e, _ in polynomial}) == len(polynomial),
                    'noncanonical polynomial support')
            for powers, coefficient in polynomial:
                require(len(powers) == c['variables'] and all(type(e) is int and e >= 0 for e in powers)
                        and type(coefficient) is int and 0 < coefficient < c['p'], 'invalid term')
        provenance = c['provenance']
        if 'path' in provenance:
            data = cap.read('upstream/gamba/' + provenance['path'])
            require(hashlib.sha256(data).hexdigest() == provenance['sha256'] and
                    provenance['revision'] == protocol['public_revision'] and
                    int(data.decode().splitlines()[1].strip().rstrip(',')) ==
                    provenance['source_characteristic'], 'public input provenance differs')
    require(hashlib.sha256(cap.read('generator.py')).hexdigest() == protocol['generator_sha256'],
            'generator hash differs')
    if args.current:
        require((ROOT / 'scripts/bench/groebner_corpus.py').read_bytes() == cap.read('generator.py'),
                'current generator differs')
    require(protocol['wall_seconds_per_process'] == 300 and protocol['address_space_bytes'] == 8*2**30
            and protocol['output_bytes_per_file'] == 256*2**20 and protocol['initial_pairs'] == 2
            and protocol['threads'] == [1, 2, 4, 8], 'resource protocol differs')
    require(protocol['hex_limits'] == {**dict.fromkeys(['work', 'packed-bytes', 'monomials', 'pairs',
            'rounds', 'matrix-entries', 'matrix-rows', 'basis'], 2**50), 'variables': 1000000,
            'batch-size': 1024}, 'Hex internal limits differ')
    lines = ['# Fixed finite-field F4 performance corpus', '',
        'This corpus contains fixed inputs and an explicit comparison protocol. '
        'It contains no timing result and establishes no performance milestone. The primary route '
        'is ordinary prime-field polynomial rings with grevlex order and complete monic reduced output. '
        'No characteristic-two field equations are added.', '',
        '## Inputs', '',
        'The primary corpus contains 90 systems: ten equally weighted families, three cases per family '
        'in each of F₂, F₃₂₀₀₃ and F₂₁₄₇₄₈₃₆₄₇. Published hard systems include Cyclic-9/10, '
        'Katsura-14/15 and Eco-14/15. Public cases overlap existing development inputs at the smaller '
        'sizes; they are not described as held out.', '',
        '| Family | Cases per field | Systems across fields |', '|---|---|---:|']
    for family in sorted(families):
        names = [c['name'] for c in primary if c['family'] == family and c['p'] == 32003]
        lines.append(f'| {family} | {", ".join(n.removesuffix("-15") for n in names)} | 9 |')
    lines += ['', 'Nine additional triangular systems use lex order and are reported separately for '
        'comparators that support that exact order. Twenty-seven additional dense-quadratic, sparse '
        'structured and positive-dimensional systems are held out: their sizes and seeds are fixed, '
        'but they must not select implementation policies or thresholds. Positive-dimensional systems '
        'leave two free variables by successive polynomial substitution.', '',
        f'Public examples and their GPL-3.0 license are retained from [GamBa `{protocol["public_revision"]}`]'
        f'(https://github.com/gblanco92/gamba/tree/{protocol["public_revision"]}/examples). '
        'GamBa’s `-2` filename suffix denotes the two-bit prime 3. F₂ cases instead use explicit '
        'integer coefficients from characteristic-zero examples where available, or written integer '
        'lifts of the 32003 examples. Cross-characteristic lifts define new systems; they do not claim '
        'a field homomorphism. Every case records its actual source characteristic, path, hash, variable '
        'precedence, target field and order. Generated inputs record their exact seeds and generator.', '',
        '## Measurement protocol', '',
        'Each process has 300 seconds of wall time, 8 GiB of address space and 256 MiB per output file. '
        'Use two initial adjacent pairs in trial-major order, alternating AB/BA. Lease a CPU for '
        'single-thread runs and retain every completed sample, outlier, failure, timeout, memory '
        'observation and host-activity record. One unchanged repeat is permitted after inconclusive '
        'results. Never wait for a quiet core or discard a completed sample.', '',
        'The Hex batch size is fixed at 1024, matching the library default. From #11271 onward, corpus runs use the library\'s default degree-class probe (500/1000), which may take the rest of a capped degree class; earlier runs used a hard cap. Internal work and storage counters have explicit 2⁵⁰ '
        'ceilings instead of the smaller development-sweep defaults. The common wall-time and '
        'address-space limits apply in addition. The variable cap is 1,000,000. Record any internal exhaustion '
        'separately from process timeouts, allocation failures and invalid inputs.', '',
        'A collector killed before writing RSS leaves that observation unknown. For an interrupted '
        'campaign, retain the original fragment and continue with `--start-index` in the fixed '
        'process schedule. A fragment reports missing processes and cannot establish full coverage. '
        'Join fragments only with identical inputs, policies and executable hashes, retain each '
        'original source/CPU record, and reject duplicate schedule positions. Censored failures '
        'remain failures and receive no invented elapsed time or memory observation.', '',
        'Measure candidate production through complete reduced output with parsing, setup and launch '
        'included consistently. Match coefficient field, variable precedence, order, deterministic '
        'guarantees and output. Record exact source revisions, licenses, compiler/runtime versions, '
        'flags, ISA availability, thread environment and executable hashes. Single-thread and equal-thread '
        '2/4/8-thread results are separate; the corpus does not assert that Hex currently implements '
        'parallel elimination. Unsupported routes remain explicit.', '',
        'For each comparator, take the geometric mean of jointly solved Hex/comparator ratios within '
        'each family across fields, then the geometric mean with equal family weights. Also report '
        'field-width strata, per-instance and per-family losses, solved counts, cactus data and peak RSS. '
        'Missing families, timeouts and coverage losses remain visible: jointly solved ratios cannot '
        'establish leadership if Hex loses solved coverage under matched resource limits.', '',
        'Candidate production yields unchecked candidates. Compare every coefficient and exponent of '
        'complete bases outside candidate timing. Certificate generation, independent native verification, '
        'kernel checking and complete checked calls need separate results. Minimum comparator coverage '
        'is msolve, Groebner.jl, Giac and Singular, supplemented by faster fully open-source engines. '
        'GamBa, Magma and FGb remain additional targets where usable. No CI timing supports a scientific '
        'performance claim.', '', '## Replay', '',
        f'Corpus capsule `{cap.path.name}`: SHA-256 `{cap.sha256}`. All inputs, original public examples, '
        'license and generator have individual SHA-256 bindings. The generator requires the pinned '
        f'public checkout and SymPy {protocol["sympy_version"]}. Reproduction uses:', '', '```bash',
        'python3 scripts/bench/groebner_corpus.py --gamba /path/to/pinned/gamba --output /new/corpus',
        'python3 scripts/bench/groebner_corpus_report.py \\',
        f'  --archive reports/bench-results/raw/{cap.path.name} \\',
        '  --report reports/bench-results/hexgroebner-corpus.md --check', '```', '',
        'Add `--current` to bind replay to the archived generator. Field-boundary, characteristic-two, '
        'canonicalization, seeded-support and positive-dimension checks run with '
        '`python3 -m unittest scripts.bench.test_groebner_corpus`.', '',
        '[Issue #10987](https://github.com/kim-em/hex-dev/issues/10987) remains open.', '']
    text = '\n'.join(lines)
    if args.check:
        require(args.report.read_text() == text, 'report differs; regenerate it')
    else:
        args.report.write_text(text)
    print('Verified fixed F4 corpus: 126 inputs, hashes, field/order identity, family balance and protocol.')


def check_v3(cap, args):
    """Corpus v3: v2 unchanged, plus generated instances over the same fields."""
    from scripts.bench import groebner_corpus_v3 as v3
    suite = cap.json('suite.json')
    protocol, cases = suite['protocol'], suite['cases']
    base = protocol['base']
    require(base['sha256'] == v3.BASE_SHA256 and base['suite_sha256'] == v3.BASE_SUITE_SHA256,
            'v3 base corpus differs')
    v2 = v3.base_files(resolve(args.archive.parent / base['archive']))
    for relative, data in v2.items():
        moved = f'v2/{relative}' if relative in ('suite.json', 'generator.py', 'sha256.json') else relative
        require(cap.read(moved) == data, f'v2 file {relative} differs in v3')
    old = json.loads(v2['suite.json'])['cases']
    require(cases[:len(old)] == old, 'v2 case records differ in v3')
    added = cases[len(old):]
    require([c['name'] for c in added] == protocol['added'] and len({c['name'] for c in cases}) == len(cases),
            'added case identities differ')
    fields = {p for _, p in v3.FIELDS}
    expected = [(family, f'{name}-{width}', p) for family, names in v3.ADDED.items()
                for name in names for width, p in v3.FIELDS]
    require([(c['family'], c['name'], c['p']) for c in added] == expected, 'added cases differ from the generator')
    for c in added:
        raw = cap.read(c['input'])
        require(hashlib.sha256(raw).hexdigest() == c['input_sha256'] and c['split'] == 'primary'
                and c['order'] == 'grevlex' and c['p'] in fields, 'added input metadata differs')
        value = cap.json(c['input'])
        require(value['p'] == c['p'] and value['variables'] == c['variables'] and value['generators'],
                'added input differs from its record')
        for polynomial in value['generators']:
            require(polynomial and len({tuple(e) for e, _ in polynomial}) == len(polynomial),
                    'noncanonical polynomial support')
            require(all(len(e) == c['variables'] and all(type(x) is int and x >= 0 for x in e)
                        and type(k) is int and 0 < k < c['p'] for e, k in polynomial), 'invalid term')
        require(c['provenance'].get('definition'), 'added input records no definition')
    require(hashlib.sha256(cap.read('generator.py')).hexdigest() == protocol['generator_sha256'],
            'generator hash differs')
    if args.current:
        require((ROOT / 'scripts/bench/groebner_corpus_v3.py').read_bytes() == cap.read('generator.py'),
                'current v3 generator differs')
        for c in added:
            _, value, provenance = v3.instance(c['name'].rsplit('-', 1)[0], c['p'])
            require(cap.read(c['input']) == v3.encoded(value) and provenance == c['provenance'],
                    f'{c["name"]} does not regenerate')
    primary = [c for c in cases if c['split'] == 'primary']
    counts = Counter(c['family'] for c in primary)
    lines = ['# Fixed finite-field F4 performance corpus v3', '',
        'Corpus v3 is corpus v2 ([hexgroebner-corpus.md](hexgroebner-corpus.md)) with every input, case '
        'record and protocol rule unchanged, plus larger instances of the five families whose largest v2 '
        'input default msolve solves in well under a second (noon, minrank, dense-quadratic, triangular and '
        'positive-dimensional): those v2 inputs measure fixed per-process costs rather than F4 scaling. It '
        'contains no timing result and establishes no performance milestone.', '',
        f'The primary split has {len(primary)} grevlex systems: the 90 of v2 and {len(added)} added, each '
        'added case in F₂, F₃₂₀₀₃ and F₂₁₄₇₄₈₃₆₄₇ as in v2. The ten families keep equal weight in the '
        'family-balanced ratio, so a family with more inputs is not weighted more. The lex and held-out '
        'splits are v2\'s.', '',
        '| Family | Added cases per field | Primary systems across fields |', '|---|---|---:|']
    for family in sorted(counts):
        names = v3.ADDED.get(family, [])
        lines.append(f'| {family} | {", ".join(names) if names else "—"} | {counts[family]} |')
    lines += ['', '## Added instances', '',
        'Every added input is generated by `scripts/bench/groebner_corpus_v3.py` from its mathematical '
        'definition or a seeded generator; no polynomial file is copied from another repository. Each case '
        'records its definition and citation and, where random, its seed.', '']
    seen = set()
    for c in added:
        key = c['provenance']['definition']
        if key in seen:
            continue
        seen.add(key)
        members = sorted({x['name'].rsplit('-', 1)[0] for x in added if x['provenance']['definition'] == key})
        lines.append(f'- {", ".join(members)}: {key}')
    lines += ['', 'Characteristic two keeps v2\'s convention: the same integer definition reduced modulo 2, '
        'in the ordinary polynomial ring without field equations, which makes noon over F₂ trivial as in v2.',
        '', '## Scoring', '',
        'The headline is v2\'s: for each comparator, the geometric mean of jointly solved Hex/comparator '
        'ratios within each family across fields, then the geometric mean with equal family weights. A second '
        'headline reports the same ratio over only the inputs on which default msolve takes at least one '
        'second (the median of its own repetitions in the frame). Headlines on v2 and v3 are not comparable; '
        'the v3 headline restricted to its 90 v2 inputs is.', '', '## Replay', '',
        f'Corpus capsule `{cap.path.name}`: SHA-256 `{cap.sha256}`. It carries v2\'s files at their v2 '
        'paths (v2\'s suite, generator and hash list under `v2/`), the added inputs, the v3 suite and the v3 '
        'generator, with individual SHA-256 bindings. Reproduction needs only the committed v2 capsule:', '',
        '```bash',
        'python3 scripts/bench/groebner_corpus_v3.py --output /new/f4-fixed-corpus-v3',
        'python3 scripts/bench/groebner_corpus_report.py \\',
        f'  --archive reports/bench-results/raw/{cap.path.name} \\',
        '  --report reports/bench-results/hexgroebner-corpus-v3.md --check --current', '```', '',
        '[Issue #10987](https://github.com/kim-em/hex-dev/issues/10987) remains open.', '']
    text = '\n'.join(lines)
    if args.check:
        require(args.report.read_text() == text, 'report differs; regenerate it')
    else:
        args.report.write_text(text)
    print(f'Verified fixed F4 corpus v3: {len(cases)} inputs, v2 unchanged, {len(added)} added inputs.')


if __name__ == '__main__':
    main()
