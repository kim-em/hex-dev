# HexGroebner row formation: narrow product rows and per-round tables

Part of #10987. This report covers the symbolic row-formation path:
`Polynomial.multiply` product batches through native `products_hits`, the
monomial table and the reducer cache. Matrix elimination is out of scope.

Raw data: [`hexgroebner-row-formation-9b90e8a68.tar.gz`](hexgroebner-row-formation-9b90e8a68.tar.gz)
contains both campaigns (`samples.jsonl`, `metadata.json`, logs, summaries),
the limits used, the rejected per-round release patch, the Reimer-8 table
trace and the flat `cycles:u` profiles.

## Where row-formation time goes

On Reimer-8 over `p = 2^31-1` (main `2c9954dcc`, about 60-65 s candidate time),
a flat `cycles:u` profile gives `hex_scan_avx2_m31` 60.3% and `products_hits`
25.6%. Every other symbol is below 1%. Inside `products_hits` the hot loads are:

| Load | Share of `products_hits` |
|---|---:|
| bucket head | 18.8% |
| collision link | 10.7% |
| cached hash | 7.1% |
| forming the coordinate-array product rows | about 15% |

An instrumented Reimer-8 run gives the following counts:

- 42 preparations multiply 392,921,934 reducer entries in total. Late rounds
  each form 77-80 million.
- The largest matrix has 110,398 columns.
- The largest per-round table has 166,111 monomials, of which at most 97,846
  were present at the start of the round.
- Over the whole run, 318,012 round-local monomials would be released and
  19,497 survive into new basis elements. Main's append-only table therefore
  ends near 484k monomials.

At about 40 ns per product lookup, the cost is the number of products, not
the table size. Even the full table fits easily in this host's cache (1 MiB L2
per core, 768 MiB L3). A per-round table reduces neither the number of lookups
nor the dependent-load chain each lookup follows
(`heads -> metadata -> exponents`).

## Rejected: per-round table release (msolve `sht`/`bht` split)

The experiment releases round-local monomials when a round commits:

- `MonomialIndex.retain` and `MonomialTable.retain` keep only the surviving
  monomials and rebuild the index.
- `Computation.release` collects the tail ids still used by the new
  polynomials, renumbers them and remaps those supports. Its cost is charged
  as work and checked against the peak-byte budget.
- An `ArenaMark` in `F4.Checkpoint` records the release point, and the
  reducer cache is cleared on release.

Reduced bases were identical on every case; only `work` and `allocatedBytes`
changed. The patch is retained in the archive as
`round-release-experiment.patch`. Binary
`6e3ff670005173742e3d89c006d5ecff733ca9212c69051e244a3b394fc82282` (B)
was compared against main
`f4c96289727c369468bb2ffc8ffbaa34fa74359c547931a417654429c037e78e` (A).

Protocol and outcome:

- Cases: the first primary size of each of the 10 families, each over fields
  2, 15 and 31, plus Reimer-7 over all three fields.
- 66 AB/BA pairs on CPU 105, with no failures.
- 1-minute load average: min 23.6, median 47.7, max 66.1.

| Family | Pairs | B/A candidate | B/A process |
|---|---:|---:|---:|
| cyclic | 6 | 1.035 | 1.029 |
| dense-quadratic | 6 | 1.084 | 0.987 |
| eco | 6 | 1.089 | 1.082 |
| kat | 6 | 1.007 | 0.986 |
| minrank | 6 | 1.001 | 0.941 |
| noon | 6 | 0.952 | 0.960 |
| positive-dimensional | 6 | 1.041 | 0.974 |
| reimer | 12 | 1.106 | 1.110 |
| sparse-structured | 6 | 1.013 | 1.035 |
| triangular | 6 | 0.994 | 0.976 |
| **equal-family** | | **1.031** | **1.007** |

Reimer-7 ran 1.264 (p 15) and 1.267 (p 31) times slower. An informal
Reimer-8 run was neutral (62.5 s against 61.9 s). Releasing makes the
following rounds rebuild monomials and reducer products that the persistent
table had kept from earlier rounds. The persistent table works as a
cross-round memo, and the reducer cache depends on stable ids. The rejected
design is therefore a regression, not a missed optimization.

## Kept: compare narrow product rows in their packed width

Commit `9b90e8a68` changes only native code and conformance tests:

- **`ffi/monomial_hit.c`:** when the table width is u8 or u16 and full 64-bit
  hashes are in use, `products_hits` handles product rows differently:
  - It forms them in the packed width.
  - It takes degree, mask and the additive hash from sums of the stored
    metadata.
  - It compares candidates with `memcmp` against the stored row.
  - It reads the collision link only when the chain continues.
- **Fallbacks:** products that must be inserted, and the last term (which
  fills the published workspace), are expanded into the ordinary
  coordinate-array layout. Width overflow defers the whole batch, as before.
- **Unchanged output:** results, table bytes, workspace bytes and the `work`
  counter are all unchanged.
- **`ffi/row_update.c`:** `equal_products` gains a u8 fast path.
- **`ProductBatchConformance.narrowChecks`:** a new test compares the
  attempted and portable paths in the elaborated `#guard`s and the compiled
  native checks. It covers 5 arities, u8 and u16 tables, full and reduced
  hashes, stored and repeated virtual hits, and width overflow partway through
  a slice.

Campaign: binary B
`3461f36842382be80410b109c1ff96b22f851bd4f45c57ffc3ec41c66770e943`
against main (A, as above). The cases are the same 30 as in the release
campaign, plus Reimer-7 and Reimer-8, each over fields 2, 15 and 31. There
were 72 AB/BA pairs on CPU 150 and no failures. Bases and all counters were
identical. The 1-minute load average was min 26.5, median 45.9, max 97.3.

| Family | Pairs | B/A candidate | B/A process |
|---|---:|---:|---:|
| cyclic | 6 | 0.9643 | 0.9688 |
| dense-quadratic | 6 | 0.9475 | 0.9241 |
| eco | 6 | 0.9685 | 0.9754 |
| kat | 6 | 0.9341 | 0.9413 |
| minrank | 6 | 0.9545 | 0.9200 |
| noon | 6 | 0.8973 | 0.9275 |
| positive-dimensional | 6 | 0.9522 | 0.9035 |
| reimer | 18 | 0.8633 | 0.9371 |
| sparse-structured | 6 | 0.9189 | 0.9660 |
| triangular | 6 | 0.9218 | 0.9108 |
| **equal-family** | | **0.9317** | **0.9371** |

| Case | A candidate (s, AB/BA) | B candidate (s, AB/BA) | B/A candidate | B/A process |
|---|---|---|---:|---:|
| reimer8-31 | 67.60 / 66.89 | 61.04 / 61.52 | 0.9113 | 0.9123 |
| reimer8-15 | 63.78 / 88.13 | 60.03 / 82.07 | 0.9362 | 0.9372 |
| reimer7-31 | 1.687 / 1.913 | 1.585 / 1.885 | 0.9625 | 0.9636 |
| reimer7-15 | 1.615 / 1.824 | 1.726 / 1.655 | 0.9849 | 0.9835 |

The field-2 Reimer cases finish in under a millisecond, so their ratios
(0.63 to 0.78) measure fixed cost, not row formation. On Reimer-7,
`products_hits` cycle samples fell from 877 to 498.

## Protocol

- **Harness:** `scripts/bench/groebner_ab_campaign.py run`.
  - The process is pinned with `sched_setaffinity` to one CPU chosen by the
    shared lease.
  - Block 0 runs AB and block 1 runs BA for each case, adjacently.
  - `MIMALLOC_ALLOW_THP=0`.
  - Every completed sample is retained with the load average before and
    after. No reruns were needed.
- **Summary:** `summarize` checks that reduced-basis hashes and statistics are
  identical, then reports geometric means. The release campaign used
  `--may-differ work,allocatedBytes`.
- **Host:** AMD EPYC 9R14 (2 x 96 cores), shared with other agents during
  both campaigns. msolve is not installed, so this report has no msolve
  comparison.
- **RSS:** `children_max_rss_kib` includes the forked Python parent's
  high-water mark, about 31 MiB, so small-case RSS values are a floor, not a
  measurement.
- **Build:** gcc 11.5 through a `-D_GNU_SOURCE` wrapper. Without it,
  `HexLLL/ffi/lean_hexlll_provider.c` fails on `RTLD_DEFAULT` with that
  compiler.

## Validation

- **Lean build and guards:** `lake build` succeeded for all HexGroebner
  conformance modules, `hexgroebner_emit_f4` and `hexgroebner_compute`. Every
  `#guard` passed.
- **Fixtures:** `hexgroebner_emit_f4` output is byte-identical to
  `conformance-fixtures/HexGroebner/f4.jsonl`.
- **Driver:** `scripts/ci/check_groebner_driver.py` passed on all 1134 corpus
  outputs.
- **Matrix variants:** `HEX_GROEBNER_MATRIX_VARIANTS=Native
  scripts/ci/check_groebner_matrix.py` passed both ordinarily and with clang
  ASan/UBSan.
- **C self-tests:** `row_update_selftest.c` passed under gcc, clang and clang
  sanitizers. `monomial_hit.c` compiles with `-Wall -Wextra -Werror`.
- **Bench:** `hexgroebner_bench verify` passed all 85 benchmarks.
- **Not run:** the Mathlib-dependent `HexGroebnerTheory` build, because no
  Lean source under `HexGroebner/` changed.

## Remaining

- Each product lookup still follows the dependent chain bucket head, then
  metadata, then exponent row. A further gain needs an index layout that
  stores the hash, or the key, in the bucket slot.
- The `hit_compute`/search paths and u32-width tables still use
  coordinate-array rows.
