# Bounded packed monomial comparisons

`MonomialTable.compare` and `divides` retain their cached degree and support-mask
filters and perform the remaining coordinate comparisons in a borrowed native
call. It handles lexicographic, reversed lexicographic and pointwise comparison
for one-, two- and four-byte exponents, with at most 4096 coordinates. Stable
IDs, storage, field arithmetic, scheduling and resource counters are unchanged.
Larger arities and unsupported shapes use the original portable loops.

Arbitrary-precision indices are bounded before conversion to the u64 ABI. The
current implementation checks complete accessed row spans;
`(max(id)+1)*arity*width ≤ 2^46`, so validation cannot overflow even on 32-bit
hosts. Unused partial trailing rows require no access. Calls mutate no storage
and retain no pointers. The pure bodies remain available to the kernel.

Source fingerprint `802ae51122d7`, commit
`e896a5bcea7891a0a501d196c6621db52286304f`, exposes typed `Native.Monomial.compare`
and `divides` wrappers. The kernel theorem `compareCode_eq` proves that checked
Nat narrowing equals the unrestricted portable definition for every input; its
axiom audit reports only `propext` and `Quot.sound`.

On CPU92, the current snapshot retains 64 successful processes and 32 full-basis
and counter agreements. Candidate B/A is 0.9562, median 0.9529 and range
0.9249–1.0268; process B/A is 0.9812, median 0.9800 and range 0.9443–1.0214.
No unchanged repeat is used. Its separate 120-point fixed sweep runs on CPU65,
with every structural hash matching:

| Current fixed case | Geometric mean B/A | Median | Range |
| --- | ---: | ---: | --- |
| cyclic4 | 0.9785 | 0.9792 | 0.9328–1.0140 |
| cyclic5 | 0.9731 | 0.9711 | 0.9593–0.9909 |
| cyclic6 | 0.9594 | 0.9590 | 0.9478–0.9701 |
| katsura3 | 0.9755 | 0.9783 | 0.9248–1.0472 |
| reimer5 | 0.9669 | 0.9676 | 0.9625–0.9693 |
| cyclic6Small | 0.9576 | 0.9579 | 0.9507–0.9666 |

The current and earlier snapshots are not pooled. Their observations do not
establish which snapshot is faster. The API and accessed-span semantics select
the current design, whose own measurements support a candidate-computation
improvement. These development observations do not establish leadership.

Both arms use identical drivers and benchmark sources. The 16-input development
suite covers seven families at primes 32003 and 2147483647. Each input runs
adjacent AB then BA, one thread on an automatically leased CPU. Complete reduced
bases and every non-timing counter agree. All completed samples and outliers are
retained. Candidate time includes canonicalization, F4 and final interreduction;
process time adds startup, parsing and complete output. Certificate generation,
independent final certification and kernel checking are excluded. This is a
development suite, not a held-out or fastest-open-source acceptance suite.

The baseline is source fingerprint `f3d5acec8365`, the
[bounded zero-scan implementation](https://github.com/kim-em/hex-dev/pull/11002).
Earlier source fingerprints `03abfd63909b` (whole-arena geometry) and
`7ad863391bb7` (accessed-row spans) have separate archives below. The latter
used its one permitted unchanged repeat after an inconclusive observation;
both campaigns and their outliers remain included in its archived analyses.
Those observations, including a cyclic6Small fixed-case regression, are not
pooled with the current implementation. Accessed-span semantics are selected
because they validate exactly the bytes read by the portable loops and avoid
division. Separate campaigns do not establish which geometry variant is faster.

Clang and GCC pass all four ASan/UBSan variants. Standalone tests check 2700
array-oracle cases, maximum coordinates, read-only guard pages at both ends,
truncated rows, invalid indices and opcodes. Compiled tests compare every
native result with portable behavior and independent list order/inequalities,
including distinct arity-4096 rows, oversized left/right Nat inputs and unused
trailing bytes. Table-level tests compare all three orders with `TermOrder.cmp`
and divisibility with integer inequalities across u8/u16/u32 storage and arity
4096/4097, exercising the portable dispatch as well as native calls. The current
compiled window records 23724 calls and 4485 declines across all positive and
malformed primitive/table cases. Its F4 window accepts 3553 native answers and
declines zero. The harness requires positive accepted F4 work with zero declines.
Matrix arithmetic mask 255 and zero-packet counters remain separate.
The 1950-job relevant library/theory conformance build, independent 175 matrix,
567 basis and 1288 division checks, and all 32 fast benchmark checks pass.
Their operational duration is not scientific timing evidence.

Archives retain exact source manifests and Git blobs for both arms, executable
hashes, full outputs, samples, memory, failures, analysis, compiler identity and
validation logs. All twelve archive hashes and 2794 source blobs were
verified against the recorded Git IDs. The measured current source is identical
to the production source after the later conformance-only coverage changes.

- [inspect-production-bench-03abfd63909b.tar.gz](raw/inspect-production-bench-03abfd63909b.tar.gz): `a8338a90d8f7c95beac51361ab19a37fd54b80a832d0b47733d96f4951c33754`
- [inspect-production-records-03abfd63909b.tar.gz](raw/inspect-production-records-03abfd63909b.tar.gz): `dd032656fb3fedc8d1a3fcc210bccb92b1baced96521402ef08250f7c046c4c8`
- [inspect-validation.tar.gz](raw/inspect-validation.tar.gz): `82afa80714a6206a70c82f1f215bf3227f49deae42a366e4069eb3354dc9b4e4`
- [inspect-span-production-bench-7ad863391bb7.tar.gz](raw/inspect-span-production-bench-7ad863391bb7.tar.gz): `e8ff66d9dc56afef91977c3351e2b59cde764eacf91590071dce68c9963ab0bc`
- [inspect-span-production-bench-7ad863391bb7-repeat.tar.gz](raw/inspect-span-production-bench-7ad863391bb7-repeat.tar.gz): `d42fbe06421183d31829bba6dafc822569a872bc5ac86b075729852e7acc7d43`
- [inspect-span-production-records-7ad863391bb7.tar.gz](raw/inspect-span-production-records-7ad863391bb7.tar.gz): `059d0572fc32696ef3224e57803aa0743a3791292a1f34c48364a29aecc63905`
- [inspect-span-production-records-7ad863391bb7-repeat.tar.gz](raw/inspect-span-production-records-7ad863391bb7-repeat.tar.gz): `5f6cf8b6cd2ffe2c56de137013ccdae2ab2699e2d6992133bba5c419010f6f3e`
- [inspect-span-validation.tar.gz](raw/inspect-span-validation.tar.gz): `8f0ef10aa7ddd7c95cd7ced11bd88725e20d0eecb2586b1a04b7453a3a6e4046`

- [typed-compare-production-bench-802ae51122d7.tar.gz](raw/typed-compare-production-bench-802ae51122d7.tar.gz): `e57dfa5ef0e98b05a5daba6c2770c66aaf09b4a4c84eae1fb9a60497fa6972d3`
- [typed-compare-production-records-802ae51122d7.tar.gz](raw/typed-compare-production-records-802ae51122d7.tar.gz): `afe2030cae815c929f2504e41dfdb9c90f74f447e25c00d6970f7c50a23e76f4`
- [typed-compare-validation.tar.gz](raw/typed-compare-validation.tar.gz): `b3e6ce50f0e402e35dac496c387d01e26f7b47b4a09e3819311d5eff9615df16`

- [monomial-comparison-final-coverage.tar.gz](raw/monomial-comparison-final-coverage.tar.gz): `addcc4612f9f309744174e7c172a787485a01f9495c434525535d4e26b31b95c`
