# F4 open-source comparators on corpus v3

This refreshes the Groebner.jl, Giac and Singular measurements on the
120-input primary split of `f4-fixed-corpus-v3`, using the Hex of cactus
frame 94 and the frame's process limits. Before this, these three
comparators had been measured only on the 90 v2 inputs, with Hex builds
from before the limits revision; see
[hexgroebner-comparators.md](hexgroebner-comparators.md) and the static
curves of the [cactus plot](hexgroebner-cactus.md). Default msolve, the
milestone target, is not rerun here: frame 94 measured it against the same
Hex executable on the same corpus.

On this corpus Hex solves every input that any of the four open-source
comparators solves, and it is faster than each of them family-balanced:

| Comparator | Solved Hex/comparator (of 120) | Family-balanced Hex/comparator (CPU) | Pairs | Comparator ≥ 1 s: Hex/comparator |
|---|---|---:|---:|---:|
| msolve default (frame 94) | 118/114 | 0.697 | 688 | 0.468 (10 families) |
| Giac | 118/101 | 0.143 | 202 | 0.041 (9 families, 40 inputs) |
| Singular | 118/80 | 0.183 | 160 | 0.018 (8 families, 20 inputs) |
| Groebner.jl, whole process | 118/101 | 0.019 | 202 | 0.020 (10 families, 80 inputs) |
| Groebner.jl, in-process call | | 0.162 | 202 | |

No comparator solves an input that Hex does not solve. Every jointly
completed pair of complete bases agrees exactly with Hex's: 202 of 202 for
Giac and Groebner.jl, and 160 of 160 for Singular.

## Protocol

- Hex is frame 94's frozen `compute` (`main` `8ad7fbcca`, compute SHA-256
  `303b2d3b…134f2`), so these ratios compose with frame 94's Hex/msolve.
  Later `main` commits that change Hex are not measured here. The harness is
  the one frame 94 ran (`4700dfc229`), and the frozen source fingerprint was
  verified against it before measuring.
- Hex flags are the corpus protocol's: degree scheduling,
  `--batch-size 1024`, and every other resource limit 2⁵⁰ (`variables`
  10⁶).
- Every process, Hex and comparator alike, runs under the frame's limits.
  It stops after 300 s of user+system CPU (RLIMIT_CPU), with a 1200 s
  wall-clock backstop. It also has an 8 GiB address space (RLIMIT_AS) and a
  2 GiB cap per output file.
- Each (comparator, input) pair is one ordinary `groebner_cli_measure.py`
  campaign through `groebner_comparator_sweep.sh`, on one leased CPU. Hex
  (A) and the comparator (B) run adjacently in the orders AB and BA, after
  every executable and its shared libraries have been read once, untimed.
  Each campaign runs in its own systemd user scope (`MemoryMax=16G`,
  `MemorySwapMax=0`), with 8 campaigns at a time, so 8 solver processes at
  most. Bases are hashed and deleted once each run has been analysed.
- Ratios are Hex/comparator process CPU time (user+system), using the
  median of the two repetitions on jointly solved inputs. Within each
  family the geometric mean is taken across fields, then the geometric
  mean over the ten families with equal weight. "Solved" means solved in
  both repetitions. As in the cactus frames, a run stopped by the output
  cap while writing a basis it had computed counts as solved. This applies
  only to Hex, on kat15 over F₃₂₀₀₃ and F₂₁₄₇₄₈₃₆₄₇; no comparator solves
  either. The "≥ 1 s" column keeps only the inputs on which the comparator's
  median CPU time is at least 1 s.
- The host is the shared 192-core development desktop. Its 1-minute load
  average was about 84–183 during the sweep. All 360 campaigns completed,
  and every run was kept.

| Comparator | Version and route |
|---|---|
| Giac | 2.1.0, own source build (`-O2 -march=native`); `gbasis(..., revlex)` |
| Singular | 4.4.1 conda-forge (GMP 6.3.0, NTL 11.6.0, FLINT 3.6.0); `slimgb` with `redSB`, `redTail` in ring `(p),(x0..),dp` |
| Groebner.jl | 0.10.12 on Julia 1.13.5 with the PackageCompiler sysimage; `DegRevLex`, `reduced=true`, `linalg=:deterministic`, one task |

The installation and the matched routes are those of
[hexgroebner-comparators.md](hexgroebner-comparators.md#matched-routes).

## Per family

Hex/comparator process CPU time, family geometric means:

| Comparator | cyclic | kat | eco | noon | reimer | minrank | sparse | dense-quad | triangular | pos-dim |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| msolve default (frame 94) | 0.765 | 0.797 | 0.507 | 1.018 | 0.724 | 0.804 | 0.589 | 0.720 | 0.496 | 0.700 |
| Giac | 0.137 | 0.351 | 0.064 | 0.197 | 0.178 | 0.109 | 0.204 | 0.076 | 0.114 | 0.175 |
| Singular | 0.100 | 0.410 | 0.023 | 0.337 | 0.107 | 0.121 | 0.384 | 0.073 | 0.482 | 0.750 |
| Groebner.jl, whole process | 0.053 | 0.004 | 0.024 | 0.028 | 0.039 | 0.024 | 0.017 | 0.012 | 0.017 | 0.010 |
| Groebner.jl, in-process call | 0.296 | 0.215 | 0.071 | 0.333 | 0.231 | 0.169 | 0.061 | 0.061 | 0.392 | 0.150 |

By field, as geometric means over jointly solved inputs:

| Comparator | F₂ | F₃₂₀₀₃ | F₂₁₄₇₄₈₃₆₄₇ |
|---|---:|---:|---:|
| Giac | 0.176 (38) | 0.113 (32) | 0.129 (31) |
| Singular | 0.355 (33) | 0.149 (25) | 0.154 (22) |
| Groebner.jl, whole process | 0.012 (39) | 0.022 (31) | 0.026 (31) |

The Groebner.jl in-process boundary compares Hex's `candidateNanos` with
one warm `groebner` call, timed after a warm-up and excluding parsing (see
[Timing boundaries](hexgroebner-comparators.md#timing-boundaries)). The
whole-process ratio is dominated by Julia start-up: Groebner.jl spends
about 0.9–3.6 s of CPU even on inputs Hex solves in about 10 ms.

## Coverage

Hex solves 118 of 120 inputs. It does not solve cyclic10 over F₃₂₀₀₃ or
F₂₁₄₇₄₈₃₆₄₇, and every comparator, msolve included, reaches the CPU limit
on both of these too.

Hex solves these inputs that the comparators do not:

- Giac (101 solved; 17 lost): cyclic10 over F₂; cyclic9 over
  F₂₁₄₇₄₈₃₆₄₇; dense-quadratic13 over all three fields; eco14 and eco15,
  kat14 and kat15, MQ n13/m11 and noon10, each over F₃₂₀₀₃ and
  F₂₁₄₇₄₈₃₆₄₇.
- Groebner.jl (101 solved; 17 lost): cyclic10 over F₂; cyclic9,
  dense-quadratic13, eco14, eco15, kat14, kat15, minrank q=10 and MQ
  n13/m11, each over F₃₂₀₀₃ and F₂₁₄₇₄₈₃₆₄₇.
- Singular (80 solved; 38 lost): over all three fields, cyclic9,
  dense-quadratic12, dense-quadratic13, minrank q=10, MQ n12/m10 and MQ
  n13/m11; over F₃₂₀₀₃ and F₂₁₄₇₄₈₃₆₄₇, eco14, eco15, kat14, kat15,
  noon10, reimer8, KLYZ12 and KLYZ13; over F₂₁₄₇₄₈₃₆₄₇ only, KLYZ22,
  minrank q=9 and noon9; and cyclic10 over F₂.

Every comparator process that did not complete stopped at the 300 s CPU
limit. On the 90 v2 inputs the comparators solve 78 (Giac), 77
(Groebner.jl) and 69 (Singular). The older static curves record 78, 77
and 70.

## Worst inputs for Hex

Inputs where Hex/comparator is highest, among jointly solved inputs, with
median CPU times for Hex and then the comparator:

- Giac: KLYZ22 over F₂ 2.25 (0.101 s / 0.045 s). In the Groebner.jl and
  Singular campaigns, Hex's two runs on this input took 0.011 s and
  0.019 s, so this pair reflects one slow Hex run. Next come
  triangular6/F₂ 0.73, noon9/F₂ 0.64 and kat8/F₂ 0.47, all at 10–30 ms.
  On every input where Giac takes at least 1 s, the ratio is at most 0.19
  (KLYZ22 over F₂₁₄₇₄₈₃₆₄₇).
- Singular: triangular150 over F₂₁₄₇₄₈₃₆₄₇ 5.69 (0.678 s / 0.119 s) and
  triangular200 over F₂₁₄₇₄₈₃₆₄₇ 5.04 (1.368 s / 0.271 s). Over F₂ and
  F₃₂₀₀₃ Singular takes 8.4–11.8 s on the same systems, and its bases
  agree with Hex's. Below those come KLYZ22/F₂ 1.36,
  positive-dimensional8/F₂ 1.17 and noon9/F₂ 1.16, all at 10–20 ms.
- Groebner.jl, whole process: noon10 over F₃₂₀₀₃ and F₂₁₄₇₄₈₃₆₄₇ 0.24
  and 0.23 (21.3 s / 89.9 s and 21.5 s / 92.4 s), then reimer8 over
  F₂₁₄₇₄₈₃₆₄₇ 0.20.
- Groebner.jl, in-process: dense-quadratic6/F₂ 0.91, noon5 over F₃₂₀₀₃
  and F₂₁₄₇₄₈₃₆₄₇ 0.90 and 0.89, and cyclic7/F₂ 0.82, all at most
  35 ms. Hex is faster than Groebner.jl's warm call on every jointly
  solved input.

Peak RSS: Hex 4.70 GiB (cyclic10 over F₃₂₀₀₃, stopped at the CPU limit),
Giac 6.65 GiB, Singular 6.53 GiB and Groebner.jl 3.74 GiB.

## Reading

Default msolve remains the closest open-source comparator. Hex/msolve is
0.697 family-balanced (118 against 114 solved), and the next best ratio is
0.143 against Giac. Neither the earlier v2 observations nor this sweep
found a comparator that beats msolve on any family. These are
single-campaign observations on a shared host, with two repetitions per
input. Plain-F4 msolve and mathicgb were not rerun.

The raw campaign records are not committed. This report holds only the
numbers derived from them.
