# F4 comparators: installation, smoke and fixed primary sweep

This records how the external comparators are installed on the current
measurement host and wired into the existing comparator harness. It also
records a smoke sweep that checks the wiring, and the first single-thread
sweep of the fixed 90-system primary suite against every comparator.

Hex does not meet the fastest-open-source milestone. Against msolve it is
slower on every family and solves fewer systems: 77 against 82.
[Issue #10987](https://github.com/kim-em/hex-dev/issues/10987) remains open.

## Host

The host is a cloud desktop with an AMD EPYC 9R14 (Zen 4, `znver4`,
AVX-512), 192 logical CPUs and 740 GiB RAM, running Amazon Linux 2023 with
glibc 2.34. Other users' jobs run alongside these measurements. Earlier
comparator records were collected on a different host and are not compared
with these.

## Comparators

`scripts/bench/groebner_comparators_install.sh [PREFIX]` installs everything
user-locally under `PREFIX` (default `~/opt/hex-comparators`). It needs no
root access and writes `PREFIX/comparators.env` for the sweep wrapper.

| Comparator | Version | Build |
|---|---|---|
| msolve | 0.11.0, master `037477e36e264cafb3cc673f8fda7b15fbe2d49c` (2026-12-09) | Source build: conda-forge GCC 15.3, `-O3 -march=native -frecord-gcc-switches`, GMP 6.3.0, MPFR 4.2.2, FLINT 3.6.0, OpenMP. The engine ELF records `-march=znver4` with AVX-512. `make check`: 133/133 pass. |
| Groebner.jl | 0.10.12 (latest tag), Julia 1.13.5 official tarball | A dedicated project and depot. An optional PackageCompiler 2.4.5 sysimage is built with a cyclic-5/6 workload that uses no corpus inputs. |
| Giac | 2.1.0-1 upstream stable tarball (SHA-256 `cdec2989…3f57`) | Source build: GCC 15.3, `-O2 -march=native`, no GUI/PARI/GSL/LAPACK. The newest conda-forge package, 2.1.0.1, cannot be installed against current NTL. |
| Singular | 4.4.1.5 conda-forge (`pl5321ha6f8f68_2`) | Binary package with generic x86-64 flags. |

The GNU time 1.10 wrapper comes from conda-forge, because the host has no
`/usr/bin/time`.

### Not usable

- GamBa: the v0.3 release binaries are no longer downloadable (404), and
  the Wayback Machine has no copy. Part of the source is closed, so it
  cannot be built.
- Magma and FGb: proprietary, and there is no binary or licence on this
  host.
- mathicgb (current `31cec23f`): it builds, but its `mgb gb` command line
  returns minimal bases that are not reduced, even with
  `-autoTailReduce on`. Its F4 reducer also rejects primes ≥ 2¹⁶. So it
  cannot give a matched full-reduced-basis comparison, and it is not wired.
- Macaulay2 and CoCoA: no conda-forge or user-local package. Macaulay2's
  F4 route uses mathicgb.
- OpenF4: unmaintained, and it has no matched complete-basis CLI. It was
  not built.

## Matched routes

Every comparator reads the frozen corpus JSON (`f4-fixed-corpus-v2`).
`scripts/bench/groebner_comparators.py` renders that JSON into each
comparator's input language. Each comparator computes in the same prime
field with grevlex order in the written variable precedence and writes the
complete reduced basis. The harness parses every basis and compares every
coefficient and exponent with Hex's output, outside timing. Comparator
bases are scaled to monic form before comparison, and the number scaled is
retained. In this sweep no basis needed scaling.

- msolve: `-g 2 -l 2 -t T`.
- Groebner.jl: the low-level `groebner(ring, monoms, coeffs)` with
  `DegRevLex`, `reduced=true`, `linalg=:deterministic`, `tasks=T`, Julia
  `-t T` and seed 42.
- Giac: `threads(T)`, with the acknowledgement checked, then
  `gbasis([...] % p, vars, revlex)`.
- Singular: `option(redSB); option(redTail);` with `slimgb` in ring
  `(p),(x0..),dp`. slimgb is Singular's fastest route here: on cyclic-7
  over F₃₂₀₀₃ it took 0.34 s, against 0.96 s for `std` and 0.99 s for
  `groebner`. `sba` rejects the default exponent bound. Singular has no
  parallel route, so the parallel mode rejects it.

Hex is `origin/main` `2c9954dcc` (library sources unchanged by this
branch). The driver is frozen by `groebner_freeze.py` with source
fingerprint `cc563fc58405` and compute SHA-256 `f4c96289…7e78e`. It uses
Lean v4.35.0-rc3, the host GCC 11.5 for native C, and degree scheduling.
On this host, the HexLLL FFI object needs `-D_GNU_SOURCE` for
`RTLD_DEFAULT`. The install script provides a `cc` shim for this, and the
shim is retained as a freeze compiler input.

### Timing boundaries

The primary ratio is Hex/comparator whole-process wall time. It includes
launch, startup, parsing, computation and full output, under identical
GNU-time wrappers, adjacent AB then BA, one leased CPU, 300 s and an 8 GiB
address space per process.

Groebner.jl's process time is dominated by Julia startup: about 0.85 s with
the sysimage and about 6.5 s without it. Its driver therefore also reports
a second boundary. It runs one warm-up call on cyclic-min(n,4), embedded in
the same field and number of variables. It then times one `groebner` call
on the real input, with parsing excluded. That time is compared with Hex's
internal `candidateNanos` (canonicalization, F4 and final interreduction).
Both boundaries are reported. Neither boundary alone is the whole story.

## Smoke sweep (30 inputs, one thread)

The inputs are the smallest system of each of the ten primary families,
each over F₂, F₃₂₀₀₃ and F₂₁₄₇₄₈₃₆₄₇, with two AB/BA pairs each. This sweep
was a correctness check of the wiring. Three campaigns ran concurrently on
distinct leased CPUs, and host load averages were 27–57.

| Comparator | Bases equal | Solved Hex/comparator | Family-balanced Hex/comparator | cyclic | kat | eco | noon | reimer | minrank | sparse | dense-quad | triangular | pos-dim |
|---|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| msolve | 60/60 | 30/30 | 1.922 | 5.317 | 1.857 | 5.773 | 1.405 | 1.817 | 1.069 | 2.916 | 1.389 | 1.062 | 1.027 |
| Giac | 60/60 | 30/30 | 0.514 | 1.166 | 0.440 | 0.973 | 0.418 | 0.447 | 0.323 | 0.823 | 0.439 | 0.351 | 0.335 |
| Singular | 56/60 | 30/28 | 0.604 | 0.531 | 0.558 | 0.248 | 0.945 | 0.360 | 0.764 | 0.674 | 0.788 | 0.807 | 0.791 |
| Groebner.jl process | 60/60 | 30/30 | 0.039 | 0.274 | 0.010 | 0.175 | 0.026 | 0.058 | 0.017 | 0.105 | 0.026 | 0.017 | 0.017 |
| Groebner.jl in-process | | | 1.029 | 3.085 | 1.093 | 1.201 | 1.595 | 0.835 | 0.797 | 0.296 | 2.224 | 0.940 | 0.502 |

- Every completed comparator basis agrees exactly with Hex's, over all
  three fields.
- Singular timed out on KLYZ12 over F₃₂₀₀₃ and F₂₁₄₇₄₈₃₆₄₇ in both
  blocks. Its sparse ratio uses only F₂, and that is a coverage loss for
  Singular.
- msolve has the shortest process time of every comparator on every
  family. Hex is slower than msolve overall (1.92×), and most of all on
  cyclic and eco.
- In whole-process time, Hex is faster than Giac and Singular on most
  families.
- Against Groebner.jl's warm in-process call, Hex is roughly level overall
  (1.03×). It loses on cyclic, dense-quadratic and noon, and wins on
  sparse-structured, positive-dimensional and minrank.

These ratios mix startup and computation on small inputs. They are not the
fixed-suite acceptance statistic.

Raw records are in
[`raw/f4-comparators-smoke-cc563fc58405.tar.xz`](raw/f4-comparators-smoke-cc563fc58405.tar.xz)
(SHA-256 `3aef89d790f9f9862dec87c1af6dadd143bf995973b5dc7d9eb3341dabb6455d`).
They include metadata, every sample, analyses, inputs, RSS and stderr, the
Hex freeze manifest and the msolve build log. To keep the capsule small,
output files over 64 KiB are replaced by their SHA-256 in
`omitted-outputs.sha256`.

## Fixed primary suite (90 systems, one thread)

This is the first observation of the whole primary split of
`f4-fixed-corpus-v2` against all four comparators, using the same Hex
freeze. Each comparator–family pair is one ordinary campaign of nine
systems (three sizes × three fields), with two adjacent AB/BA pairs per
system. All 40 campaigns ran concurrently on distinct leased CPUs, and
host load averages were 14–77. A first unfragmented attempt was
interrupted after 9–11 processes per comparator; its records are retained
in the capsule and are not scored.

The protocol is the corpus protocol: 300 s wall time, an 8 GiB address
space and 256 MiB per output file for every process. Ratios are
Hex/comparator whole-process times on jointly solved pairs. The
family-balanced value is the geometric mean of the ten family geometric
means. In the table, "solved" means solved in both blocks, "Timeouts"
counts processes, and "Bases equal" counts pairs in which both arms
completed and agree.

| Comparator | Solved Hex/comparator (of 90) | Bases equal | Mismatches | Timeouts Hex/comparator | Family-balanced | cyclic | kat | eco | noon | reimer | minrank | sparse | dense-quad | triangular | pos-dim |
|---|---|---|---:|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| msolve | 77/82 | 154/180 | 0 | 26/12 | 2.875 | 7.599 | 1.467 | 14.065 | 2.534 | 2.268 | 2.221 | 3.244 | 4.676 | 1.217 | 1.044 |
| Giac | 77/79 | 154/180 | 0 | 26/22 | 0.535 | 1.084 | 0.338 | 1.330 | 0.460 | 0.515 | 0.398 | 0.844 | 0.624 | 0.297 | 0.264 |
| Singular | 77/70 | 140/180 | 0 | 26/40 | 0.505 | 0.519 | 0.624 | 0.459 | 0.810 | 0.236 | 0.485 | 0.301 | 0.379 | 0.894 | 0.773 |
| Groebner.jl process | 77/77 | 154/180 | 0 | 26/26 | 0.054 | 0.423 | 0.007 | 0.535 | 0.053 | 0.143 | 0.051 | 0.111 | 0.073 | 0.007 | 0.006 |
| Groebner.jl in-process | | | | | 0.997 | 2.651 | 0.805 | 1.723 | 1.550 | 0.611 | 1.219 | 0.344 | 1.209 | 1.250 | 0.440 |

Hex/msolve geometric means by field are 2.005 over F₂ (58 pairs), 2.942
over F₃₂₀₀₃ (48) and 3.044 over F₂₁₄₇₄₈₃₆₄₇ (48). Against Giac they are
0.410, 0.541 and 0.583. Against Singular they are 0.794, 0.591 and 0.273.

### Coverage

- Hex solves 77 of 90 systems. It times out on:
  - cyclic10 over all three fields
  - cyclic9 over F₃₂₀₀₃ and F₂₁₄₇₄₈₃₆₄₇
  - eco14 and eco15 over the two large fields
  - kat14 and kat15 over the two large fields
- msolve solves 82. Beyond Hex it solves cyclic9 over the two large
  fields, eco14 over the two large fields, and cyclic10 over F₂.
  - On kat14 over the two large fields, msolve finished its computation
    in 90–134 s. It was then stopped by the matched 256 MiB output-file
    limit (`SIGXFSZ`) while printing a basis of more than 22 million terms.
  - It timed out on kat15 over the two large fields, eco15 over the two
    large fields, and cyclic10 over the two large fields.
- Giac solves 79: cyclic9 over the two large fields beyond Hex.
- Groebner.jl solves exactly Hex's 77.
- Singular solves 70. It also misses:
  - cyclic9 over F₂
  - reimer8 over the two large fields
  - KLYZ12 and KLYZ13 over the two large fields

Every completed pair of complete bases agrees. Peak RSS was 0.83 GB for
Hex, 4.5 GB for msolve, 1.9 GB for Groebner.jl, 1.7 GB for Giac and
1.1 GB for Singular.

### Reading

Against msolve, Hex loses coverage (77 against 82 solved). It is also
slower on every family: 2.9× family-balanced, 14× on eco and 7.6× on
cyclic. The fastest-open-source milestone is not met.

msolve is the fastest comparator on every family in whole-process time.
In this record, no other installed comparator beats msolve on any family.

Hex's whole-process ratio is below one against Giac and Singular. Two
cases cut the other way:

- Hex is slower than Giac on cyclic and eco, and Giac solves two more hard
  systems.
- Singular's ratio is computed after Singular's 7 coverage losses, so the
  comparison is not acceptance-grade either.

Against Groebner.jl, whole-process time is dominated by Julia startup.
Against Groebner.jl's warm in-process call, Hex is level overall (0.997):

- slower on cyclic (2.65×), eco (1.72×) and noon (1.55×)
- faster on sparse-structured, positive-dimensional and reimer

These are first, unrepeated observations. Campaigns ran concurrently on a
shared host. Hex's native C is compiled by the host's GCC 11.5, while
msolve and Giac use GCC 15.3 with native tuning. No parallel-mode sweep
has been run.

Raw records are in
[`raw/f4-comparators-primary-cc563fc58405.tar.xz`](raw/f4-comparators-primary-cc563fc58405.tar.xz)
(SHA-256 `1fca67c1edfbb6a2d5e1c22ff00b4daefc49126bac75ae02bf4793bcbfceba9b`). The capsule holds every sample, metadata and
analysis record for each of the 40 campaigns, plus the inputs, logs, the
launcher and the interrupted attempt. As in the smoke capsule, output
files over 64 KiB are replaced by their SHA-256.

## Running a matched sweep

```bash
scripts/bench/groebner_comparators_install.sh ~/opt/hex-comparators
PATH=~/opt/hex-comparators/ccwrap:$PATH python3 scripts/bench/groebner_freeze.py /tmp/hex-freeze
# Full fixed primary suite, every comparator, one thread:
scripts/bench/groebner_comparator_sweep.sh /tmp/hex-freeze \
  /path/to/f4-fixed-corpus-v2/suite.json /tmp/sweep msolve groebnerjl giac singular
```

The wrapper takes these environment settings:

- `THREADS=N`: the separate parallel mode. It leases N CPUs, and Hex keeps
  one algorithm thread.
- `SPLIT=heldout`: run the held-out split.
- `CASES=a,b,…`: run a subset.
- `CONCURRENT=1`: run the comparators side by side.

Each campaign is an ordinary `groebner_cli_measure.py` run.
