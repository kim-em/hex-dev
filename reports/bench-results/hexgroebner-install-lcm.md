# F4 pair installation on transient LCMs

Gebauer–Möller installation was about 550 ns per considered pair on Cyclic-7
and Noon-7 after the [in-place scan record](hexgroebner-install-scan.md), a
fifth of candidate time, and interned every pair's LCM in the shared monomial
table even though almost all pairs are then omitted (Cyclic-7 over
p = 2147483647: 87632 considered pairs, 81054 GM omissions, 3867 product
pairs). This change follows msolve's `update_basis`: for one new basis
element, a bounded native frame (`Native.Install.scan`, `ffi/pair_install.h`)
forms every pair LCM as a transient u32 exponent vector with its degree and
support mask, groups equal LCMs in a private hash table, applies the product
and retirement tests, sorts the distinct LCMs in increasing term order and
tests each against the earlier minimal LCMs. It returns per-pair flags and
per-LCM records. Lean charges work, resolves product pairs and interns the LCM
only of each queued pair. `Native.Install.planReference` is the portable
definition; the frame admits at most 16384 pairs and 2^22 pair-exponents and
otherwise, or with `nativeMonomials := false`, the reference plan is used.

## Unchanged and changed counters

Which pairs are queued, resolved and omitted is unchanged. On all 1134 F4
fixture cases the complete reduced bases and every counter except `work` and
`serialWork` equal the committed fixture. On every measured process below the
basis and all logical counters equal the baseline
(`groebner_ab.py summary` without `--allow-counter-changes`).

Two accounting counters change by definition. A considered pair now charges
`2 * (variables + 1)` work units (bookkeeping plus the transient LCM and its
grouping probe) instead of the table-dependent cost of interning; the sort
reservation, divisor tests, product resolutions and queue insertions keep their
charges, and the retirement charge, product resolutions and per-LCM charges
follow in that order after the per-pair charges. Fixture `work` decreases on
720 cases and increases on 196 (largest +0.88%, `p3/lex/redundant-leading/sugar`;
largest decrease −5.8%, `p2/grlex/generated-2`); the F4 fixture's `work` and
`serialWork` fields are regenerated. Omitted pairs no longer add monomials, so
`allocatedBytes` (through support-bitmap growth) is slightly lower; `monomials`
and `packedBytes` exhaustion occurs later. Exhaustion prefixes are exact for the
new charges in both routes.

## Checks

- `InstallConformance`: native frame against `scanPortable` and
  `planReference` on random tables at all three exponent widths, arities 1–300,
  four order codes, admission and malformed-geometry boundaries; complete F4
  and 242 exhausted work/pair prefixes per system with the native plan on and
  off (lex, grlex, grevlex; two families, 2–4 variables). Counted in
  `NativeChecks.run`.
- `pair_install_selftest.c` against an independent quadratic C model, with
  read-only guard pages, run by `check_groebner_rows.sh`; it passes under clang
  ASan/UBSan. `HEX_GROEBNER_SANITIZE=1 check_groebner_matrix.py` (Native
  variant) passes and records 26470 accepted native plans during its F4 window.
- All HexGroebner conformance modules build; matrix and division emitters
  equal their fixtures; `hexgroebner_sampling_checks`,
  `check_groebner_sampling.py`, `check_groebner_initialization.py` and
  `check_groebner_driver.py` pass. The certificate producer installs pairs
  through the same function.

## Matched measurement

A is `0503d2a20` (head of PR #11074); B is `0ec60c01b`. Protocol, corpus,
limits and runner are those of the [orchestration report](hexgroebner-orchestration.md):
six adjacent pairs per input alternating AB/BA on leased CPU 98 of the shared
AMD EPYC 9R14 host. All 180 completed samples are retained; none was repeated
or discarded. The 1-minute load average before each process ranged 44.6–59.4
(median 52.6).

| Input | Pairs | Median A candidate ms | Candidate B/A | Pair range | Process B/A | Peak RSS A/B KiB | Median 1-min load |
|---|---:|---:|---:|---|---:|---:|---:|
| cyclic7-31 | 6 | 268.6 | 0.8348 | 0.8240–0.8609 | 0.8462 | 23160/21672 | 46.0 |
| cyclic7-15 | 6 | 263.6 | 0.8419 | 0.8183–0.8913 | 0.8516 | 21624/21652 | 46.0 |
| cyclic7-2 | 6 | 166.3 | 0.7291 | 0.7237–0.7334 | 0.7446 | 15448/15512 | 48.9 |
| kat8-31 | 6 | 25.5 | 0.9389 | 0.9281–0.9521 | 0.9608 | 10848/10900 | 48.9 |
| kat8-15 | 6 | 25.4 | 0.9391 | 0.9087–0.9660 | 0.9544 | 10848/10904 | 48.9 |
| kat8-2 | 6 | 0.4 | 0.9516 | 0.8173–1.1413 | 1.0054 | 7800/7832 | 48.9 |
| eco11-31 | 6 | 1154.8 | 0.9421 | 0.9317–0.9686 | 0.9457 | 49196/50864 | 51.7 |
| eco11-15 | 6 | 1119.0 | 0.9485 | 0.9184–0.9674 | 0.9508 | 50724/49304 | 52.6 |
| eco11-2 | 6 | 120.5 | 0.8669 | 0.8531–0.8785 | 0.8808 | 15456/15512 | 53.0 |
| noon6-31 | 6 | 56.8 | 0.8831 | 0.8579–0.9207 | 0.9161 | 13920/13976 | 53.0 |
| noon6-15 | 6 | 58.2 | 0.8759 | 0.8441–0.8980 | 0.9058 | 12408/13976 | 53.0 |
| noon7-31 | 6 | 321.3 | 0.8200 | 0.7787–0.8536 | 0.8355 | 32376/33968 | 55.5 |
| noon7-15 | 6 | 314.3 | 0.8307 | 0.8205–0.8407 | 0.8460 | 30816/32400 | 57.5 |
| reimer6-31 | 6 | 82.0 | 0.9411 | 0.8923–0.9831 | 0.9504 | 15448/15536 | 57.5 |
| reimer6-15 | 6 | 79.8 | 0.9440 | 0.9408–0.9463 | 0.9537 | 15480/15504 | 59.4 |

| Family | Candidate B/A |
|---|---:|
| cyclic | 0.8002 |
| kat | 0.9432 |
| eco | 0.9184 |
| noon | 0.8520 |
| reimer | 0.9425 |
| equal-family mean | 0.8894 |

Katsura-8 over F₂ takes 0.4 ms and its range is dominated by noise.

## Installation share

The `ITIMER_PROF` stack sampler of the orchestration report ran 30
alternating processes per arm on the same CPU. The installation share of all
process samples, times the median candidate time, divided by the considered
pairs, approximates the per-pair cost (startup samples make this a slight
overestimate):

| Input | A share | A ns/pair | B share | B ns/pair |
|---|---:|---:|---:|---:|
| cyclic7-31 | 18.0% (145/804) | ~546 | 5.4% (36/670) | ~136 |
| noon7-31 | 21.7% (211/973) | ~554 | 7.0% (57/816) | ~148 |

In B roughly half of what remains is the native frame itself (3.0% and 3.3%
of samples); the rest is mostly product
resolution in the persistent resolved-pair set, queued-pair interning and the
per-install leading-monomial array.

## Raw records

Capsule [raw/install-lcm-0ec60c01b.tar.gz](raw/install-lcm-0ec60c01b.tar.gz)
(SHA-256 `3bd7efaeae1e4ab15971caa690473f76e6832f4c02dd23d1900189fb2d88ec8a`)
retains `campaign/samples.jsonl` (every process: arm, order, load, candidate
and wall time, peak RSS, basis digest, counters), campaign metadata with binary
and input digests, all sampler stacks with the sampler and symbolizer sources,
and the symbolized installation summaries. Recompute the table with

```bash
python3 scripts/bench/groebner_ab.py summary <extracted>/campaign
```

These are development-suite observations on one shared host, not the SPEC's
held-out acceptance suite; no msolve comparison was run. This change is part
of [#10987](https://github.com/kim-em/hex-dev/issues/10987).
