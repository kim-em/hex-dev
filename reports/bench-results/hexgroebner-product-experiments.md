# F4 product-cache, owned-loop and reducer-bound experiments

The production engine keeps symbolic reducer caching. The standalone explicit S-polynomial
cache, general monomial-product map, stronger pair hash, owned support loop and
subtree-priority bounds below are excluded from production: these experiments do not establish
consistent gains sufficient to justify their cumulative complexity. No language
or runtime impossibility follows from these results.

## Contract and reproducibility

Every timed arm is a frozen production executable on chungus2 (AMD EPYC 9455),
Lean 4.35.0-rc3, bundled Clang 23.1.0 and FFI Clang 23.1.3. One computation
thread uses an automatically leased CPU. Inputs run adjacent AB then BA, with
all completed samples retained regardless of host activity. Each diagnostic
experiment has 16 grevlex inputs over 32003 and 2147483647: cyclic-5/6,
Katsura-6, Eco-10, Noon-4, Reimer-5, MinRank and fixed quadratics. This is neither
a balanced nor held-out acceptance suite. Suite SHA-256 is
`59cec100d5b9dc6977e61f7b7f747ca26e987584811ab41a445dbd020e567e0b`.
Each process has a ten-second timeout and 16-GiB address-space cap.

Candidate timing includes canonicalization, F4 and final interreduction.
Process timing additionally includes parsing, startup and complete output.
Certificate generation, independent certification and kernel checking are
separate and excluded. All processes finish successfully, with equal complete
bases. S-pair caching and general product memoization change resource charges;
all other non-time counters agree. Hash-only and owned-loop contrasts preserve
every non-time counter. Fixed lean-bench cases verify full structural basis
hashes and normalize total nanoseconds by actual inner repeats.

Archives retain exact staged source manifests, source blobs, executable hashes,
commands, CPU/thread context, peak process memory, raw outputs and analysis.
Source identities are content fingerprints, independent of later rebases.
Overlay `root-sources` on the declared baseline and use the archived driver and
pinned toolchain to reproduce the default `production_compare` route. The
computational library remains Mathlib-free throughout.

## Diagnostic contrasts

Ratios are B/A. Each line has its own baseline; ratios across different changes
are never pooled or multiplied. Original and one unchanged rerun are pooled
only within the same contrast. No additional unchanged reruns are performed.

| Contrast | B fingerprint | CPUs | Processes | Candidate geometric mean | Median | Range | Process geometric mean |
| --- | --- | --- | ---: | ---: | ---: | --- | ---: |
| S-pair row cache vs symbolic-only cache/read/lookup | a8a18555d30d | 48, 18 | 128 | 0.9829 | 0.9763 | 0.8009–1.4713 | 0.9648 |
| General product map vs S-pair row cache | d87ac129f886 | 14 | 64 | 0.9904 | 1.0289 | 0.5118–1.3387 | 0.9503 |
| Mixed pair hash plus product map vs S-pair row cache | 50329d969663 | 19 | 64 | 0.9955 | 0.9884 | 0.9462–1.0603 | 0.9805 |
| Mixed pair hash vs identity hash, both product maps | 50329d969663 | 85 | 64 | 0.9980 | 0.9947 | 0.9600–1.0535 | 0.9952 |
| Owned support loop vs per-term state updates, both mixed maps | 15b6fea84d14 | 88, 56 | 128 | 0.9863 | 0.9832 | 0.3603–2.3679 | 0.9942 |

The S-pair cache has 120 fixed benchmark points: case geometric means range
0.9678–1.0070. Its original Eco observations regress by roughly 2–10%; the
unchanged diagnostic rerun remains mixed. The general map has no fixed-case
campaign. The mixed-hash map has 120 fixed points: cyclic4 1.1058, cyclic5
1.0608, cyclic6 1.2112, Katsura3 1.0134, Reimer5 0.9724 and cyclic6Small
1.0592. Its poor fixed results are retained without an unchanged rerun.

Owned-loop fixed cases have one unchanged rerun after large AB/BA disagreement,
240 completed points in total. Pooled results retain substantial variation:

| Case | Geometric mean | Median | Range |
| --- | ---: | ---: | --- |
| cyclic4 | 0.8642 | 0.9944 | 0.5456–1.0211 |
| cyclic5 | 0.9813 | 0.9775 | 0.9378–1.0320 |
| cyclic6 | 0.8978 | 0.9711 | 0.2281–1.2760 |
| katsura3 | 0.9996 | 1.0023 | 0.9281–1.0345 |
| reimer5 | 0.9763 | 0.9582 | 0.7296–1.2618 |
| cyclic6Small | 0.9546 | 0.9568 | 0.6786–2.0895 |

The owned-loop first diagnostic mean is 1.0125 and its rerun 0.9607. Its
first fixed cyclic6 mean is 0.7867 and rerun 1.0247; pooled median 0.9711
is much nearer one than the geometric mean 0.8978. These disagreements and
outliers do not support attributing the geometric-mean improvement solely to
the loop rewrite. Its extra product map is therefore omitted along with the
other variants.

## Representation, tests and attribution

The S-pair variant caches multiplied basis faces but records fresh derivations.
The general map normalizes commutative pairs of stable u32 IDs into exact u64
keys, caps entries at 32768 and charges twelve logical bytes per entry. Exact
key equality handles hash collisions. Overflow-safe widening preserves IDs.
The mixed-hash variant uses a transparent SplitMix avalanche rather than the
identity UInt64 hash; the change introduces no new axiom and does not change
global UInt64 hashing. The owned loop holds the table and accumulated work
locally, committing the same exhaustion prefix as the per-term loop.

All variants pass complete basis/certificate fixtures and their applicable
library/theory builds, independent 175 matrix, 567 SymPy/Singular basis and
1288 division/normal-form/membership oracles. The general map covers capacity,
width changes and parent work/byte limits. The owned-loop fixtures match the
mixed-map fixture bytes, including all resource counters. Native/portable paths
agree. Validation logs include project audits and generated C where inspected.
These facts establish tested behavior, not a proof of the full deterministic
F4 specification or completion of the overall issue.

An untimed native probe finds repeated products in about 95.8% of Eco-10's,
94.6% of Reimer-5's and 82% of cyclic6's product calls. Every complete basis
and non-time counter matches the uninstrumented engine. The existing arena
already interns equal monomials, so this repetition count alone does not
predict a useful second map. Probe wall times are not timing evidence.

A separate owned-loop Eco-10 profile uses CPU 27 and 1999-Hz DWARF cycle
sampling, with no lost samples. Native scanning has about 13.89% of samples,
allocation 3.38%, reference-count decrement 3.26%, the owned support loop 2.27%
and symbolic preprocessing 2.12%. About 18.12% is unresolved kernel work;
these percentages are not rescaled or attributed to an algorithm. This is one
cost profile, not an AB timing experiment. It supplies no evidence requiring
language changes before further algorithmic improvements.

## Subtree priority bounds

A separate reducer-trie prototype caches the smallest descendant support size
and largest leading degree at that size. It skips a subtree only when no leaf
can improve the current reducer, preserving the original depth-first tie choice.
Exhaustive small-query comparisons with the unpruned traversal and a linear
basis-divisor oracle pass. Explicit work cutoffs, implemented library/theory
builds, all 567 complete certificate outputs and all 175/567/1288 external oracles
pass. Only three work fields change in 483 fixtures; all other fields agree.

The contrast is fingerprint `9ca810666762` against the frozen multiplied-row
engine `064a09798b72`, before the subsequent exact arena-validation change.
All 64 diagnostic processes match full bases and every non-work counter.
CPU 30 candidate geometric mean/median are 0.9905/0.9915, range 0.9393–1.0262;
process geometric mean/median are 0.9915/0.9930, range 0.9595–1.0313. No failures,
timeouts, discarded points or unchanged rerun occur. It uses the same 16-input,
single-thread adjacent AB/BA contract described above.

The registered fixed experiment has 120 points on CPU 40, with every full hash
matching. Its case ratios are:

| Case | Geometric mean | Median | Range |
| --- | ---: | ---: | --- |
| cyclic4 | 1.0122 | 1.0128 | 0.9743–1.0444 |
| cyclic5 | 1.0071 | 1.0075 | 1.0024–1.0128 |
| cyclic6 | 0.9962 | 0.9956 | 0.9887–1.0045 |
| katsura3 | 1.0098 | 0.9979 | 0.9816–1.1404 |
| reimer5 | 0.9775 | 0.9779 | 0.9689–0.9839 |
| cyclic6Small | 0.9996 | 0.9991 | 0.9894–1.0100 |

The mixed fixed results and small diagnostic improvement do not establish enough
benefit to retain the extra node bounds and invariant. Production keeps the
unpruned deterministic lookup. The prototype, updated fixtures and every
completed sample remain in the archives; no additional unchanged rerun is used.

## Retained evidence

SHA-256 values cover every archive, including negative and inconclusive results:

- [spair-cache-production-bench-a8a18555d30d.tar.gz](raw/spair-cache-production-bench-a8a18555d30d.tar.gz): `8e191e1e310ba274a543864e09d4b37f38d68d670837e91f2333d57265ed18ed`
- [spair-cache-production-records-a8a18555d30d.tar.gz](raw/spair-cache-production-records-a8a18555d30d.tar.gz): `0feb2c340187229d8a6d953a81e78c27295fd1a912b71c9297da468fad39d8ce`
- [spair-cache-production-records-a8a18555d30d-repeat.tar.gz](raw/spair-cache-production-records-a8a18555d30d-repeat.tar.gz): `fa7fc7df9e51328fc08ee8ab4704f2212c7691c3b6442a265c7191358feb8bbb`
- [spair-cache-validation.tar.gz](raw/spair-cache-validation.tar.gz): `41023c650d0d83cfb52b97ac4c2e49db3ddd1fc91718a6b346c6168f9cbc57d6`
- [spair-monomial-reuse-probe.tar.gz](raw/spair-monomial-reuse-probe.tar.gz): `383d36ae3bdbdea4651c1b2bc416dc65b4e5022265f3f3a9092bddbaf41d9cc0`
- [product-cache-production-records-d87ac129f886.tar.gz](raw/product-cache-production-records-d87ac129f886.tar.gz): `1b96eae626cddc4312a894ca67c1d921e85c6f43b44fd4cc409fb2384e284be6`
- [hex-groebner-product-cache-production-validation.tar.gz](raw/hex-groebner-product-cache-production-validation.tar.gz): `76856b82e4592572a152d37ae552e5325f7995d9e14651f950c7a1c6d595e041`
- [hash-quality-records-50329d969663.tar.gz](raw/hash-quality-records-50329d969663.tar.gz): `8a74fc551ae26e6873a26e54299dc20b888881534d93d7a9208cd653fc7825a0`
- [product-hash-production-bench-50329d969663.tar.gz](raw/product-hash-production-bench-50329d969663.tar.gz): `b7f5fb2f0aa3ffef577119d902d908d4f3a8b6de849da2171ba57478f27d83a2`
- [product-hash-production-records-50329d969663.tar.gz](raw/product-hash-production-records-50329d969663.tar.gz): `e155759de172ebf30a615ebf885fb4d85f2fd1f94fea0dd961594659e77502d3`
- [hex-groebner-product-hash-production-validation.tar.gz](raw/hex-groebner-product-hash-production-validation.tar.gz): `4cc3c91af5b9b8457405cafc7c6057989dd32ec77dcf5ff7110da3739620693a`
- [product-batch-production-bench-15b6fea84d14.tar.gz](raw/product-batch-production-bench-15b6fea84d14.tar.gz): `3b4967e4cb9a45bbd47788d060cf153f5f600eb424d53183fc80f413891c6f04`
- [product-batch-production-bench-15b6fea84d14-repeat.tar.gz](raw/product-batch-production-bench-15b6fea84d14-repeat.tar.gz): `080b3644f729631e807440444995f5c2a55684c1e05c2337bbd356cf63559736`
- [product-batch-production-records-15b6fea84d14.tar.gz](raw/product-batch-production-records-15b6fea84d14.tar.gz): `21b3ca6eddc925a52e7460d7a2c71e4d829bb88ee6533460d04948dc58a5268c`
- [product-batch-production-records-15b6fea84d14-repeat.tar.gz](raw/product-batch-production-records-15b6fea84d14-repeat.tar.gz): `cc14322cea578c552c8afb9b274afb6bd6982a024da40d3b47ca85deca9bdf2f`
- [hex-groebner-product-batch-production-validation.tar.gz](raw/hex-groebner-product-batch-production-validation.tar.gz): `55a48db61e8269e5d3318e3beeb98ca028b8f0342ac8233d7dc027bca087cfa6`
- [reducer-pruning-production-bench-9ca810666762.tar.gz](raw/reducer-pruning-production-bench-9ca810666762.tar.gz): `b439e6a4833fc7572cf7f634f98c7248662199d10cd6445a8cc4698f5468b26a`
- [reducer-pruning-production-records-9ca810666762.tar.gz](raw/reducer-pruning-production-records-9ca810666762.tar.gz): `bd65db68158c84e4bebf9f201581828c7d6d5014b9a519bbe5782ad1d6995b88`
- [reducer-pruning-validation.tar.gz](raw/reducer-pruning-validation.tar.gz): `1161b651786daa7b8623bd2f9294514e9cd0870368cb5fb10eeb741240ec6b57`
