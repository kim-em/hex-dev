# mathicgb on the fixed F4 corpus

mathicgb (Roune and Stillman) is the Groebner-basis engine behind Macaulay2's
`groebnerBasis(..., Strategy => "F4")`. This report adds it as a HexGroebner
comparator. It is measured on the 90-system primary split of
`f4-fixed-corpus-v2`, adjacent to default msolve and to Hex `.auto`.

## Headline

Coverage counts inputs completed in every repetition. Ratios below 1 mean
the numerator is faster.

| | wall, family-balanced | CPU, family-balanced | solved (of 90) |
|---|---:|---:|---|
| mathicgb / default msolve | **1.62** | **2.03** | mathicgb 73, msolve 83 |
| Hex `.auto` / mathicgb | **0.70** | **0.73** | Hex 81, mathicgb 73 |
| Hex `.auto` / default msolve (cross-check) | 1.10 | 1.45 | Hex 81, msolve 83 |

- mathicgb is slower than default msolve overall: 1.6× by wall time and
  2.0× by CPU time. It also solves 10 fewer inputs.
- mathicgb wins on the short-input families: positive-dimensional (0.61),
  triangular (0.77) and noon (0.84) by wall. Most of those inputs take
  milliseconds, so the ratio mostly measures process start-up.
- On F₂ and F₃₂₀₀₃, where mathicgb runs F4, it is level with msolve
  (0.89 and 1.24 by wall). On F₂₁₄₇₄₈₃₆₄₇ it can only use its classic
  Buchberger reducer, and it is 3.2× slower there and solves 20 inputs
  against msolve's 26.
- Hex `.auto` is faster than mathicgb overall (0.70 by wall, 0.73 by CPU)
  and solves 8 more inputs. Hex loses on noon, triangular,
  positive-dimensional and kat. On kat, every input both solve finishes in
  under 0.2 s.
- mathicgb's times exclude tail reduction (see [Route](#route)), so every
  ratio above favours mathicgb.
- The host was heavily contended. Wall ratios against msolve are distorted;
  see [Host contention](#measurement). The CPU column agrees with the route
  campaign and the wall column does not.

## Build

`scripts/bench/groebner_mathicgb_install.sh [PREFIX]` (default
`~/comparators/mathicgb`) clones the upstream repositories from
github.com/Macaulay2 into `PREFIX/src`, builds them in `PREFIX/build` and
installs them into `PREFIX/inst`. It writes `PREFIX/mathicgb.env` with
`HEX_CMP_MATHICGB`, the `mgb` executable. It uses no root access and no
container.

| Repository | Pin | Tag |
|---|---|---|
| memtailor | `6d7da631b50eeb20218d701f5ebad7bbeb54e71a` | v1.5 |
| mathic | `62fe3187b25d3d9bfcf54530c74797db8d2c238a` | v1.7 |
| mathicgb | `31cec23f892389bcbb8c15b821764b8b61963824` | v1.6 (`mgb version`: "Mathicgb 1.6") |

Each was the head of its default branch when pinned. The build uses CMake
Release with the conda-forge GCC 15.3 of `groebner_comparators_install.sh`
and the msolve build's flags, `-O3 -march=native -frecord-gcc-switches`
(recorded in the binary). It uses static libraries and `-Dwith_tbb=OFF`, so
`mgb` is single-threaded by construction, and is still passed
`-threadCount 1`. Every unit test passes: memtailor 26/26, mathic 14/14 and
mathicgb 255/255 (GoogleTest v1.16.0, fetched by mathicgb's CMake into
`PREFIX/src/_deps`). The `mgb` SHA-256 is `1fae72be45da…`.

## Route

`groebner_comparators.py` renders each corpus JSON input as an `mgb`
`.ideal` file. The first line is `p n 1`, followed by the all-ones grading:
grevlex, with x0 > x1 > … written a, b, c, …. Every polynomial is one line
of terms such as `3a2c+6`. The command is

    mgb gb <stem> -reducer R -threadCount 1 -printInterval 0 -outputResult on

- **R = 26**, the F4 matrix reducer (`F4New`, the reducer the library API
  that Macaulay2 calls uses), for p < 2¹⁶, which covers F₂ and F₃₂₀₀₃.
  `F4Old` (25) is within noise of it on cyclic7, eco11, noon7, reimer7,
  dense-quadratic10 and minrank q7 over F₃₂₀₀₃/F₂. mgb's default classic
  reducer (21) is 2–27× slower on those inputs.
- **R = 21**, mgb's default (classic Buchberger, geobucket), for
  p = 2147483647. The F4 reducer stores coefficients in 16 bits. The library
  API rejects larger moduli for it, and the CLI does not check them, so F4 is
  not available on the F₂₁₄₇₄₈₃₆₄₇ third of the corpus.

`-printInterval 0` turns off the end-of-run statistics on stderr.

**Not a reduced basis.** `mgb` writes a minimal Groebner basis (lead terms
auto-reduced, lead monomials pairwise non-dividing), but it does not reduce
the tails. Upstream has commented out the final tail reduction in
`ClassicGBAlg::computeGrobnerBasis`, and `-autoTailReduce` affects only the
classic reducer's insertions. The library path that Macaulay2 uses also sets
`useAutoTailReduction = false`. The harness therefore interreduces mgb's
output outside timing (`groebner_comparators.interreduce`). It checks that
the basis is minimal, tail-reduces each element by the smaller reduced ones,
and makes each element monic, before comparing every coefficient and
exponent with the other arms. In this campaign 40 of the 73 inputs mathicgb solved had unreduced tails (7,308 of 17,819 basis elements). **mathicgb's process
time is therefore the time for a minimal basis, not a reduced one.** That
favours mathicgb, so Hex/mathicgb ratios here are pessimistic for Hex.

## Correctness

Every jointly completed repetition of every input produced the same complete
reduced basis in all three arms: Hex `.auto`, default msolve and mathicgb
after the final interreduction. The campaign report refuses to score a
repetition whose canonical basis digests differ, and none did. No mismatch
was found.

mathicgb failed on these inputs (single thread, 300 s, 8 GiB address space):

| Input | Outcome (both repetitions) | Peak RSS |
|---|---|---:|
| cyclic10-2, cyclic10-15, cyclic9-15, kat14-15, kat15-15, eco15-15, KLYZ12-15 | `std::bad_alloc` under the 8 GiB address-space cap, after 36–224 s (F4 reducer) | 2.1–5.5 GiB |
| KLYZ22-31 | SIGSEGV after 162 s (classic reducer) | 3.4 GiB |
| cyclic9-31, cyclic10-31, kat14-31, kat15-31, eco14-31, eco15-31, reimer8-31, KLYZ12-31, KLYZ13-31 | 300 s timeout (classic reducer) | — |

Every failure but KLYZ22-31's crash is a resource limit, the same limit
every arm runs under. The nine F₂₁₄₇₄₈₃₆₄₇ timeouts follow from the
field-size restriction: mathicgb has no F4 route for p ≥ 2¹⁶. On the
F₂₁₄₇₄₈₃₆₄₇ inputs it does solve, the classic reducer is 3.2× slower than
msolve, against 0.89–1.24× for F4 on the small fields. mathicgb handles GF(2)
without trouble: 29 of 30 inputs solved, and the missing one is cyclic10-2,
which Hex does not solve either.

## Measurement

`scripts/bench/groebner_mathicgb_campaign.py run` follows the route
campaign's method. It freezes Hex at `origin/main` (`50b0c538e`, source
fingerprint `84ead88023b2`, compute SHA-256 `11c9f5cffc8a…`). It then runs
one `groebner_cli_measure.py` campaign per input, each on its own leased CPU,
14 at a time, with three adjacent arms:

    A  Hex --route auto    B  default msolve (signature F4 first)    X  mathicgb

The new harness arm X (`--second-comparator`) adds a second external
comparator to a comparator campaign. Full inputs run all six orders of A, B
and X, trial major. Coverage inputs run ABX and XBA only, which still gives
equal mean positions. The coverage inputs are the ones the latest cactus
frame's Hex left unsolved, plus the 22 inputs on which mathicgb failed in a
one-run survey taken before the campaign. Executables and shared libraries
are read once before each schedule (untimed). The corpus protocol applies to
every process: 300 s, an 8 GiB address space and 256 MiB per output file.
Every completed process is kept, with its wall time and user+system CPU
time. There were no quiet-host checks and no reruns.

**Host contention.** Host 1-minute load was 103–303 across the campaign,
and the host had a write-back backlog of tens of GB of dirty pages. On
processes over 0.5 s, the median CPU/wall fraction was 0.52 for Hex, 0.22
for msolve and 0.60 for mathicgb. In the route campaign CPU time was close
to wall time. Wall time is therefore inflated, unevenly between arms and
most for msolve, which writes the largest outputs. The CPU-time ratios are
the steadier statistic here. Hex `.auto`/default msolve is 1.449 by CPU,
against the route campaign's 1.425 at `11844f00a`. By wall it is 1.101, which
the route campaign does not reproduce (1.394). Both views are reported.

## Results

Arms: A Hex .auto, B msolve default, X mathicgb. Full inputs: orders ABX, BXA, XAB, XBA, AXB, BAX; inputs the frame at `318e0d5bc` left unsolved by Hex or mathicgb failed in the survey (KLYZ12-15, KLYZ12-31, KLYZ13-31, KLYZ22-31, cyclic10-15, cyclic10-2, cyclic10-31, cyclic9-15, cyclic9-2, cyclic9-31, eco14-15, eco14-2, eco14-31, eco15-15, eco15-2, eco15-31, kat14-15, kat14-31, kat15-15, kat15-31, reimer8-15, reimer8-31): ABX, XBA. One leased CPU per input, adjacent arms, every completed process retained. Ratios are geometric means over jointly completed repetitions, within a family then over the ten families with equal weight; CPU is user+system time.

| Family | mathicgb/default msolve | CPU | Hex .auto/mathicgb | CPU | Hex .auto/default msolve | CPU | solved Hex .auto | solved msolve default | solved mathicgb |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| cyclic | 3.392 | 6.614 | 0.401 | 0.389 | 1.214 | 2.126 | 6 | 7 | 4 |
| kat | 1.127 | 1.202 | 1.127 | 1.016 | 1.270 | 1.222 | 5 | 7 | 5 |
| eco | 3.338 | 7.147 | 0.349 | 0.343 | 1.214 | 2.327 | 7 | 7 | 6 |
| noon | 0.844 | 1.295 | 1.365 | 1.238 | 1.153 | 1.604 | 9 | 9 | 9 |
| reimer | 2.012 | 2.385 | 0.434 | 0.542 | 0.899 | 1.291 | 9 | 9 | 8 |
| minrank | 1.623 | 1.952 | 0.656 | 0.739 | 1.065 | 1.442 | 9 | 9 | 9 |
| sparse-structured | 2.425 | 1.892 | 0.637 | 0.611 | 1.330 | 1.125 | 9 | 8 | 5 |
| dense-quadratic | 3.033 | 4.676 | 0.348 | 0.344 | 1.057 | 1.607 | 9 | 9 | 9 |
| triangular | 0.769 | 0.632 | 1.386 | 1.827 | 1.066 | 1.154 | 9 | 9 | 9 |
| positive-dimensional | 0.610 | 0.634 | 1.386 | 1.713 | 0.845 | 1.085 | 9 | 9 | 9 |
| **family-balanced** | **1.616** | **2.034** | **0.695** | **0.732** | **1.101** | **1.449** | **81** | **83** | **73** |

By field (geometric mean over every jointly completed repetition of the field's inputs):

| Field | mathicgb/default msolve | CPU | Hex .auto/mathicgb | CPU | Hex .auto/default msolve | CPU | solved Hex .auto | solved msolve default | solved mathicgb |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| F_2 | 0.890 | 0.933 | 1.234 | 1.347 | 1.098 | 1.256 | 29 | 30 | 29 |
| F_32003 | 1.240 | 1.614 | 0.855 | 0.890 | 1.050 | 1.413 | 26 | 27 | 24 |
| F_2147483647 | 3.212 | 4.406 | 0.337 | 0.371 | 1.071 | 1.580 | 26 | 26 | 20 |

Per-repetition family-balanced mathicgb/default msolve on the full inputs: 1.129–2.091.
Unsolved by Hex .auto: cyclic10-15, cyclic10-2, cyclic10-31, eco15-15, eco15-31, kat14-15, kat14-31, kat15-15, kat15-31.
Unsolved by msolve default: KLYZ12-31, cyclic10-15, cyclic10-31, eco15-15, eco15-31, kat15-15, kat15-31.
Unsolved by mathicgb: KLYZ12-15, KLYZ12-31, KLYZ13-31, KLYZ22-31, cyclic10-15, cyclic10-2, cyclic10-31, cyclic9-15, cyclic9-31, eco14-31, eco15-15, eco15-31, kat14-15, kat14-31, kat15-15, kat15-31, reimer8-31.
Solved only by Hex .auto: KLYZ12-31.
Solved only by msolve default: cyclic10-2, kat14-15, kat14-31.
Stopped by the 256 MiB output-file limit after computing the basis, counted as completed at their elapsed time (a lower bound; solved still needs every repetition): msolve default kat14-15 2/2; msolve default kat14-31 2/2.
mathicgb: Mathicgb 1.6, commits memtailor `6d7da631b50e`, mathic `62fe3187b25d`, mathicgb `31cec23f8923`, `mgb` SHA-256 `1fae72be45da`.
Host 1-minute load at campaign starts and ends: 103–303 (median 156).

## Static cactus curve

mathicgb is a static curve on the cactus (`hexgroebner-cactus.svg`), drawn
in neutral grey because all eight palette slots are taken. It was measured
by method 1 with `groebner_cactus.py add-comparator mathicgb`: Hex at
`2b0203770` (source fingerprint `84ead88023b2`, the same as above) on its
default `.f4` route, one campaign per family, adjacent AB then BA. The capsule
is `raw/f4-cactus-mathicgb-430e58866a1c-84ead88023b2.tar.xz`.

The curve also solves 73 inputs. Its family-balanced Hex `.f4`/mathicgb is
0.735 by wall and 0.709 by CPU, which agrees with the three-arm campaign's
Hex `.auto`/mathicgb of 0.695 and 0.732. Per family:

| cyclic | kat | eco | noon | reimer | minrank | sparse | dense-quad | triangular | pos-dim |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 0.405 | 1.357 | 0.309 | 1.446 | 0.447 | 0.701 | 0.574 | 0.478 | 1.517 | 1.443 |

The registration found a bug in `register`: it built the staging index
without the Magma/Maple translated record's capsules, so it failed for every
new capsule once #11351 had landed. It now links them as well.

## Records

- `raw/hexgroebner-mathicgb-50b0c538e-84ead88023b2.tar.xz` holds every
  input campaign: metadata, every sample, analyses, inputs, RSS and stderr.
  It also holds `campaign.json` and the Hex freeze manifest
  (`hex-freeze-manifest.json`). Per-sample copies of the `.ideal` input are
  omitted, since they are byte copies of `inputs/`. Outputs over 64 KiB are
  replaced by their SHA-256 in `omitted-outputs.sha256`. Large outputs were
  deleted during the campaign once their sample had been journaled, to
  relieve the host's write-back backlog, by the same rule the capsule packer
  applies. `groebner_comparator_capsule.py` packed it: owner 0/0, mtime 0,
  with host name, home directory, login and work paths rewritten.
- The tables are regenerated by
  `python3 scripts/bench/groebner_mathicgb_campaign.py report <extracted top directory>`.
