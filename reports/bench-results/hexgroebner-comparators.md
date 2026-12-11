# F4 comparator installation and smoke sweep

This records how the external comparators are installed on the current
measurement host and wired into the existing comparator harness, plus a
small smoke sweep that checks the wiring. It is not the fixed-suite
acceptance sweep and makes no leadership claim.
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
