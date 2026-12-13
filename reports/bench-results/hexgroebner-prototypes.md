# Packed storage, reducer and SIMD experiments

These are separate development experiments, each identified by its source
fingerprint and immutable capsule. Candidate time includes canonicalization,
F4 and final interreduction. Process time also includes launch, parsing and
complete output; it uses the historical full-initialization comparison driver,
so its ratios do not predict the standalone driver's process gains. Certificate
generation, independent certification and kernel checking are excluded.

Each diagnostic campaign uses 16 inputs from seven families at primes 32003 and
2147483647, with adjacent AB then BA, one thread on an automatically leased CPU.
Every completed process, outlier and failed setup log is retained. Every diagnostic
campaign has 64 successful processes and 32 agreeing complete reduced-basis
pairs. Fixed benchmarks use the declared five repetitions and preserve complete
structural output hashes. Repeats below are the single permitted unchanged
repeat after an inconclusive observation, never retries until a desired result.
Distinct source snapshots are never pooled. No held-out or leadership claim is made.

The baseline for products, columns, current trie, AVX-512 and reducer-choice
experiments is packed comparison `802ae51122d7`. The earlier two trie snapshots
use zero-scan baseline `f3d5acec8365`. Their linked kernels, toolchains and
executable hashes remain in their own manifests. Reported ratios are B/A;
values below one favor the experiment. All rows are research variants, not
production selections.

| Variant | Fingerprint | Diagnostic processes | Candidate geometric mean | Process geometric mean | Fixed points |
| --- | --- | ---: | ---: | ---: | ---: |
| products | `af771c7004b3` | 128 | 0.9677 | 0.9968 | 240 |
| columns | `0c885cbab97e` | 64 | 1.0339 | 1.0322 | 120 |
| columns-native | `2044daa7e3ba` | 128 | 0.9858 | 0.9983 | 240 |
| trie | `c6bdd8600d7c` | 64 | 0.9404 | 1.0545 | 120 |
| trie-validator | `de40637c328a` | 128 | 0.9337 | 0.9592 | 240 |
| trie-compare | `3949a0dadd7a` | 128 | 0.9237 | 0.9622 | 240 |
| avx512 | `f116ae6fb07a` | 128 | 0.9968 | 0.9836 | 240 |
| reducer-order | `0b76971083b4` | 64 | 1.0371 | 1.0632 | 120 |
| reducer-low | `51e45b030283` | 64 | 1.0495 | 1.0809 | 120 |
| minimal-reducers | `eb0b7c2d6b5e` | 64 | 1.0743 | 1.0815 | 120 |
| json-runtime | `802ae51122d7` | 64 | 0.9771 | 1.0150 | 0 |
| text | `802ae51122d7` | 64 | 1.1301 | 0.3854 | 0 |
| minimal-init | `802ae51122d7` | 128 | 1.4120 | 0.4654 | 0 |

A separate corrected sparse-first joint-target experiment (`668abb190c63`)
retains 128 diagnostic processes and 240 fixed points. Every one of its 64
complete basis pairs agrees; pooled candidate/process ratios are 0.9080/0.9129.
Fixed Reimer ratio is 0.5361 (median 0.5582), with matrix entries reduced from
960252 to 435489 at the large prime. Eco entries fall 3268590→2939286.
Sugar scheduling remains unchanged. The capsule also retains the original
`29215102b484` failure: two completed processes exposed a complete-basis mismatch
because independent final normal-form rows had been reordered. The correction
restricts ordering to joint elimination. The failed snapshot has its own source
manifest and is never pooled with the corrected one. These timing observations
precede traced-producer integration and its further conformance checks.

Batched support products preserve termwise failure prefixes and all computation
counters. They show a modest candidate gain without an overall process gain.
Pure packed column maps add preparation cost; native support translation
recovers some candidate time but remains flat overall. Their pooled fixed
`cyclic6Small` ratio is 1.0446, so this is not a uniform improvement.

The current packed reducer trie avoids boxed node temporaries and preserves
portable traversal choice, order and exact work exhaustion. Its pooled candidate ratio is 0.9237, but individual fixed cases remain mixed. The
new preparation cost changes only work/allocated counters, with all basis and
matrix statistics preserved. Separate later checks cover the maximum tree/stack
with read-only guard pages and Clang/GCC sanitizers; the 175/567/1288 independent
oracles pass after refreshing only charged work counters. These later tests do
not change the measured kernel implementation or retroactively change its source
fingerprint. Earlier trie variants remain separate observations.

The exact AVX-512 prototype handles sixteen entries with AVX2/scalar fallbacks,
coefficient-width specialization, contiguous Mersenne folding and u32 native
scatter. Both complete diagnostic campaigns agree in every non-timing counter;
pooled candidate ratio 0.9968 does not establish an F4 gain. Fixed Reimer's pooled
geometric mean is 1.0538, with median 0.9948; every outlier remains included.
The 96 Cauchy kernel points agree in full decoded output hashes, but all eight
exports have inconclusive complexity verdicts. These are finite-size kernel
observations, not complexity proofs:

| Matrix size | Contiguous AVX-512/AVX2 | Even-column strided AVX-512/AVX2 |
| --- | ---: | ---: |
| 64 | 0.9583 | 0.9924 |
| 128 | 0.9161 | 0.9829 |
| 256 | 0.7985 | 0.9337 |
| 512 | 0.7517 | 0.9315 |

AVX-512 validation comprises six Clang and six GCC ASan/UBSan variants and
1950 relevant conformance/theory targets. A later unchanged-kernel oracle rerun passes all 175 matrix, 567 reduced-basis
and 1288 division cases; the separate validation capsule retains its log. Its protocol's later eight-lane phrase is corrected in the
capsule scope file; the A/B definition identifies sixteen-lane experimental code.

Both higher-degree-first and lower-degree-first reducer preferences increase
candidate and fixed-system work. Restricting symbolic lookup to basis leading
monomials with no proper divisor also regresses: candidate 1.0743 and process
1.0815. It retains every basis polynomial and pair obligation, but Reimer31
matrix entries increase 960252→1064156, with work 15341887→18672374. Its
fixed Reimer ratio is 1.2213. None of these policies is selected. Their target
builds and complete-basis comparisons are evidence; no full conformance or
producer proof is claimed for these algorithmic research variants.

Frontend experiments keep the library source index `802ae51122d7` but change
external prototype files and hashes. Narrow JSON imports alone do not remove
broad initialization; the text frontend and minimal-initialization prototype
reduce process startup while regressing internal candidate time. Their old
msolve observations use a libtool wrapper and requested native flags stripped
by Nix. They are historical, biased in favor of Hex, and superseded by
[effective-native standalone comparisons](hexgroebner-driver.md). Source-family
fingerprints alone do not identify external driver code; each capsule retains
that code and its separate hashes. Generic older GCC labels do not override the
actual Clang toolchain recorded in scope corrections.

Each capsule contains raw outputs, schedules, host context, exact candidate and
baseline source blobs, executable hashes and the analysis scripts. Native checks
use Clang 23.1.3 and GCC 16.2.0 where explicitly stated; generated Lean C uses
the pinned SDK compiler. Native/portable comparisons and mathematical kernel
checking remain distinct from scientific timing. Whole-process memory is valid
only where the protocol explicitly records matched GNU-time wrappers; older
`wait4` parent-floor readings are not child-memory evidence.

- [prototype-products-af771c7004b3.tar.gz](raw/prototype-products-af771c7004b3.tar.gz): `ae26e6c8d15f1a57186948140fdf3b71631d1b9e505f4d06e8a2ea1de20c06ce`.
- [prototype-columns-0c885cbab97e.tar.gz](raw/prototype-columns-0c885cbab97e.tar.gz): `fa606be7bad86e5d5bc684be7c8026215036e77afe5718f515062aba786de023`.
- [prototype-columns-native-2044daa7e3ba.tar.gz](raw/prototype-columns-native-2044daa7e3ba.tar.gz): `4a6a5441f5d90cb7575ebe0d36f7052af6d72f41056facc7c27e0275b37df677`.
- [prototype-trie-c6bdd8600d7c.tar.gz](raw/prototype-trie-c6bdd8600d7c.tar.gz): `aba4ead3e94feab802670dcba7e54f6fced35a17b0799a44f1cf350bf7baaab6`.
- [prototype-trie-validator-de40637c328a.tar.gz](raw/prototype-trie-validator-de40637c328a.tar.gz): `c4d44a4ef96af2ff057127ea54c1d5292ed95657f64a1ccb5118760312fa8b76`.
- [prototype-trie-compare-3949a0dadd7a.tar.gz](raw/prototype-trie-compare-3949a0dadd7a.tar.gz): `1863f1a0b67753e1188b1a4727919c8b59b7c3446a633e9bb1ee5d280a31c7b2`.
- [prototype-avx512-f116ae6fb07a.tar.gz](raw/prototype-avx512-f116ae6fb07a.tar.gz): `f43b7138b07770ec0915e78d6b0edd9a148f4f1aecab7babe146f18070507330`.
- [prototype-reducer-order-0b76971083b4.tar.gz](raw/prototype-reducer-order-0b76971083b4.tar.gz): `d25b79ffb22b03f831ad3c5ae7b1e86b85a42d600dcdcd1512cf48c52a5dd8b4`.
- [prototype-reducer-low-51e45b030283.tar.gz](raw/prototype-reducer-low-51e45b030283.tar.gz): `b1e131e3e782eacb98579a91e4bc39ee9a0828d7e2819a3e4a79537ea0221fb6`.
- [prototype-minimal-reducers-eb0b7c2d6b5e.tar.gz](raw/prototype-minimal-reducers-eb0b7c2d6b5e.tar.gz): `38902e163a1c5a5ecb0cccee71860d6db897d1e4fce19434687734a9d04c152e`.
- [prototype-json-runtime-802ae51122d7.tar.gz](raw/prototype-json-runtime-802ae51122d7.tar.gz): `8ab3dc668e1e23d4ae11e99b2162ca5ed4c88f90cb91269af2a27b3f91646e0f`.
- [prototype-text-802ae51122d7.tar.gz](raw/prototype-text-802ae51122d7.tar.gz): `aecb867754a19c224ecea24b2c6f52e2c220608b5f44efd6b463fdd1b821e4ea`.
- [prototype-minimal-init-802ae51122d7.tar.gz](raw/prototype-minimal-init-802ae51122d7.tar.gz): `f7909adec6a494b78644deb7df46151d18858fe6ec23fb234af87176eb4acb51`.

- [prototype-sparse-targets-668abb190c63.tar.gz](raw/prototype-sparse-targets-668abb190c63.tar.gz): `2c4f0dab10cc5f06f17c6560a7b94d45072f09b153af655b704bde23521df0e5`.
- [trie-validation-9e0ab9d9c2d6.tar.gz](raw/trie-validation-9e0ab9d9c2d6.tar.gz): `3921d2b6838540c1d8613b7371dae00424df0fb5d1097c864df23fcb598d5575`.

A larger-window trie prototype (`9fdfe4b5fab1`) admits 8192 nodes and 16383
charged visits. Its single CPU1 campaign has 64 successful processes and 32
agreeing complete bases, with candidate/process ratios 1.0010/0.9913 against
combined snapshot `a00d1a3e57a9`. All non-timing algorithm counters agree; these
inputs do not exercise the newly admitted interval. Maximum read-only guard
pages under Clang ASan/UBSan, the TrieConformance target, a 328-job core/bench
build and a fresh 188-job driver build pass. No full conformance or independent
oracle profile is claimed for this prototype. No unchanged repeat is used, and
it is not selected.

- [prototype-wide-trie-9fdfe4b5fab1.tar.gz](raw/prototype-wide-trie-9fdfe4b5fab1.tar.gz): `2c0d17439ae00760876093365880e3bbd12d2c28ade03ff0b3ef47a9567e5fce`.

A separate AVX-512 dispatch variant (`1cabf2b75854`, commit `765c8dbf43`)
keeps strided Mersenne packets on the eight-entry AVX2 path, including packets
containing two contiguous eight-entry runs. Its baseline is combined snapshot
`a5989cb5e42e`. Six Clang ASan/UBSan variants and read-only packet guard tests
pass; a fresh 188-job build freezes both standalone executables. Its single
CPU68 campaign has 64 successful processes, 32 equal complete bases and equal
non-timing counters. Candidate/process ratios are 1.0894/1.1288, with medians
0.9928/0.9970. Candidate range is 0.7766–5.7746; the largest sample is MinRank
at 2147483647, BA block 1 (0.681440→3.935043 ms), with unchanged counters.

All 120 registered CPU12 fixed points have equal full structural hashes:
cyclic4 1.0067, cyclic5 0.9816, cyclic6 0.8851, Katsura3 1.0059, Reimer5
0.9952 and cyclic6Small 0.9714. Cyclic6's median is 0.9871 and its range
0.3298–1.0521; the apparent mean gain includes that retained outlier. No
unchanged repeat, full conformance or independent oracle profile is claimed
for this variant. These observations establish no consistent system gain,
so the variant is not selected. Exact source blobs, failed test setup, corrected guard tests, build logs, all raw samples and analyses are retained.

- [prototype-contiguous512-1cabf2b75854.tar.gz](raw/prototype-contiguous512-1cabf2b75854.tar.gz): `5cb2a1173c39be9a40ff894ef3e4b1cad7e57372222ff4d50e10997b1884da0c`.

The prototype capsules retain fixed observations but omit standalone
fixed-analysis scripts. The reported figures are independently recomputable
from exported `total_nanos`, `inner_repeats` and complete result hashes.
