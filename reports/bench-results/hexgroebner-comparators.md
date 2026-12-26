# F4 comparators: installation, smoke and fixed primary sweep

This records how the external comparators are installed on the current
measurement host and wired into the existing comparator harness. It also
records a smoke sweep that checks the wiring, and the first single-thread
sweep of the fixed 90-system primary suite against every comparator.

The primary sweep measures one fixed Hex build, source fingerprint
`cc563fc58405`; its ratios describe that build, not the current
implementation. Current Hex/msolve ratios, per family and family-balanced,
are in each frame of the [cactus report](hexgroebner-cactus.md), which reuses
this record's Groebner.jl and Singular runs and a later Giac run as static
comparator curves. Default msolve is the fastest comparator on every
family in this record. [hexgroebner-comparators-v3.md](hexgroebner-comparators-v3.md)
measures Giac, Singular and Groebner.jl against a current Hex build on
the 120 inputs of `f4-fixed-corpus-v3`, under the cactus frames' process
limits. The [Hex README](../../HexGroebner/README.md#performance-on-corpus-v3)
states what those measurements and the latest cactus frame establish.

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
| Giac | 2.1.0-1 upstream stable tarball (SHA-256 `cdec2989…3f57`) | Source build: GCC 15.3, `-O2 -march=native`, no GUI/PARI/GSL/LAPACK. The newest conda-forge package, 2.1.0.1, cannot be installed against current NTL. **The smoke and primary Giac rows below did not use this build's engine**; see [Giac engine](#giac-engine). |
| Singular | 4.4.1.5 conda-forge (`pl5321ha6f8f68_2`) | Binary package; its recorded flags are conda-forge's generic `-march=nocona -mtune=haswell`. |

The GNU time 1.10 wrapper comes from conda-forge, because the host has no
`/usr/bin/time`.

The msolve part of the install script was rerun into an empty prefix. It
resolved the same conda-forge builds of GCC, GMP, MPFR, FLINT, NTL and
Singular, and `make check` again passed 133/133. The executables embed
their prefix (rpath and recorded switches), so their hashes differ from
the measured ones. The measured prefix also has conda's Giac 2.0.0.19
package from an abandoned attempt; it is not used by any arm. The
micromamba bootstrap is pinned by version and SHA-256; conda packages are
pinned by version, not by build lock.

### Not usable

- GamBa: the v0.3 release binaries are no longer downloadable (404), and
  the Wayback Machine has no copy. Part of the source is closed, so it
  cannot be built.
- Magma and FGb: proprietary, and there is no binary or licence on this
  host.
- mathicgb (current `31cec23f`): its `mgb gb` command line returns
  minimal bases that are not reduced, even with `-autoTailReduce on`, and
  its F4 reducer rejects primes ≥ 2¹⁶. It is now wired with an untimed
  final interreduction and the classic reducer above 2¹⁶; see
  [hexgroebner-mathicgb.md](hexgroebner-mathicgb.md).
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

- msolve: `-g 2 -l 2 -t T`, with msolve's default signature policy. At this
  commit that default (`--signature-f4 -1`) starts with signature-based F4
  over prime fields below 2³¹ and hands over to F4 where it does not pay off;
  every msolve process in both sweeps logs `signature-based F4 -1`. The
  milestone is judged against this default. The sweep wrapper also runs
  plain F4 (`--signature-f4 0`) as the separate `msolve-f4` campaign; see
  [msolve variants](#msolve-variants).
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
Hex's native C is compiled with the lakefile's `-O3` and no `-march`, and
its experimental AVX-512 dispatch (`hexGroebnerAVX512`) is off, whereas
msolve and Giac are tuned for the host (`-march=znver4`, AVX-512). The
freeze now retains Lake's effective native compile commands
(`native_compile_commands`); this freeze predates that field.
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
Both boundaries are reported. Neither boundary alone is the whole story:
the process boundary also charges Julia for the small warm-up basis, and
the in-process boundary compares Hex's first (cold) call with Julia's
second (warm) one, which favours Groebner.jl.

## Smoke sweep (30 inputs, one thread)

The inputs are the smallest system of each of the ten primary families,
each over F₂, F₃₂₀₀₃ and F₂₁₄₇₄₈₃₆₄₇, with two AB/BA pairs each. This sweep
was a correctness check of the wiring. Three campaigns ran concurrently on
distinct leased CPUs, and host load averages were 27–57.

| Comparator | Bases equal | Solved Hex/comparator | Family-balanced Hex/comparator | cyclic | kat | eco | noon | reimer | minrank | sparse | dense-quad | triangular | pos-dim |
|---|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| msolve | 60/60 | 30/30 | 1.922 | 5.317 | 1.857 | 5.773 | 1.405 | 1.817 | 1.069 | 2.916 | 1.389 | 1.062 | 1.027 |
| Giac (libgiac 2.0.0.19, see below) | 60/60 | 30/30 | 0.514 | 1.166 | 0.440 | 0.973 | 0.418 | 0.447 | 0.323 | 0.823 | 0.439 | 0.351 | 0.335 |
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
(SHA-256 `c8c8d917f36ce16579620a4ce512d6a4126e1bed48207a8fe1f740dc74a92e8e`).
They include metadata, every sample, analyses, inputs, RSS and stderr, the
Hex freeze manifest and the msolve build log. To keep the capsule small,
output files over 64 KiB are replaced by their SHA-256 in
`omitted-outputs.sha256`. Every capsule is packed by
`scripts/bench/groebner_comparator_capsule.py`, which replaces the host
name, home directory, checkout root and login name with `<host>`, `~`,
`<repo>` and `<user>` and writes owner-free, zero-mtime tar entries; no
other content changes. In these two capsules the per-sample
`samples.jsonl` journal is written before each pair's equality is known,
so its `complete_basis_equal` is always false; `metadata.json` holds the
final values.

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
| Giac (libgiac 2.0.0.19, see below) | 77/79 | 154/180 | 0 | 26/22 | 0.535 | 1.084 | 0.338 | 1.330 | 0.460 | 0.515 | 0.398 | 0.844 | 0.624 | 0.297 | 0.264 |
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
    These four processes are retained as `failed` with GNU time's return
    code 153 (128 + `SIGXFSZ`); the harness now records such processes as
    `output_limit`, with the cap in `output_bytes_per_file`. They stay
    unsolved: the limit is part of the matched protocol (Hex's own output
    is held to it too), and a complete basis was not produced. Hex timed
    out on both, so raising the cap would not add a jointly solved pair.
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

Against msolve, this Hex build loses coverage (77 against 82 solved). It is
also slower on every family: 2.9× family-balanced, 14× on eco and 7.6× on
cyclic.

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
(SHA-256 `02d464bbba6bd35fbb15635aac11b42d6b21650be6f3a16dec3c66940e0b0d33`). The capsule holds every sample, metadata and
analysis record for each of the 40 campaigns, plus the inputs, logs, the
launcher and the interrupted attempt. As in the smoke capsule, output
files over 64 KiB are replaced by their SHA-256.

## Giac engine

The Giac rows of the smoke and primary sweeps above did not measure the
2.1.0 source build. Its `icas` front end had the conda environment's
`lib` directory first in its `RPATH`. That directory held conda-forge's
Giac 2.0.0.19 package, left from an abandoned attempt to install
2.1.0.1. So the dynamic loader resolved `libgiac.so.0`, which contains the
Gröbner engine, to the conda 2.0.0.19 build with generic flags. The
retained provenance shows this in `shared_libraries`. Its `libgiac_sha256`
and recorded compile commands describe the unused 2.1.0 library. The
front end still printed `2.1.0`, and 2.0 prints coefficients in symmetric
residues, which the parser accepts. Every basis still agreed with Hex's.

The install script now puts the build's own `lib` first and checks the
resolved library. The harness refuses Giac provenance whose loaded
`libgiac` is not the build's. The measured install's front end was
re-pointed to its own library. The smoke inputs were then rerun against
the 2.1.0 engine, with the same Hex executable (freeze `2e8761edb06c`,
compute SHA-256 `f4c96289…7e78e`):

| Comparator | Bases equal | Solved Hex/Giac | Family-balanced | cyclic | kat | eco | noon | reimer | minrank | sparse | dense-quad | triangular | pos-dim |
|---|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Giac 2.1.0 (own build) | 60/60 | 30/30 | 0.654 | 1.278 | 0.606 | 0.974 | 0.592 | 0.529 | 0.461 | 0.996 | 0.580 | 0.495 | 0.464 |

By field the ratios are 0.544 over F₂, 0.681 over F₃₂₀₀₃ and 0.756 over
F₂₁₄₇₄₈₃₆₄₇. Peak Giac RSS was 0.6 GB. The 2.1.0 engine is faster than
the 2.0.0.19 package on these inputs, but Hex's whole-process time is
still below Giac's on every family except cyclic. The primary-suite Giac
row above is against Giac 2.0.0.19 (conda-forge build).

The primary suite was later rerun against the 2.1.0 engine, paired with Hex
at `main` `603d1c5ad` (source fingerprint `1e03fa56dc8e`), for the
[cactus plot](hexgroebner-cactus.md). Giac solves 78 of 90 systems and Hex 77.
Hex/Giac is 0.563 family-balanced, and above one only on eco (1.105). Raw
records:
[`raw/f4-cactus-giac-2b1b98aa7e6f-1e03fa56dc8e.tar.xz`](raw/f4-cactus-giac-2b1b98aa7e6f-1e03fa56dc8e.tar.xz).

Raw records:
[`raw/f4-comparators-giac-smoke-2e8761edb06c.tar.xz`](raw/f4-comparators-giac-smoke-2e8761edb06c.tar.xz)
(SHA-256 `ca280711a43c6945d6d116211507a8413af029181270b42a3c5c5ef6d5f78c64`).

## msolve variants

The milestone is judged against msolve's default, which is the msolve row
above. Plain F4 (`--signature-f4 0`, campaign `msolve-f4`) was measured
afterwards with the same msolve build and a byte-identical Hex `compute`
executable (SHA-256 `f4c96289…7e78e`), frozen from the harness changes
in this PR (source fingerprint `6690937e062b`). Both msolve variants were
run on the smoke inputs as adjacent campaigns. The primary suite was then
run for plain F4 only, as ten concurrent family campaigns. The two primary
rows ran at different times under different host load. They are separate
observations, not an AB comparison of the two msolve modes.

| msolve variant | Inputs | Solved Hex/msolve | Bases equal | Family-balanced | cyclic | kat | eco | noon | reimer | minrank | sparse | dense-quad | triangular | pos-dim |
|---|---|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| default (`-1`) | smoke 30 | 30/30 | 60/60 | 2.024 | 5.543 | 2.030 | 5.730 | 1.544 | 1.917 | 1.078 | 2.841 | 1.426 | 1.212 | 1.141 |
| plain F4 (`0`) | smoke 30 | 30/30 | 60/60 | 2.027 | 6.206 | 1.775 | 5.666 | 1.474 | 1.950 | 1.194 | 2.881 | 1.407 | 1.199 | 1.124 |
| default (`-1`) | primary 90 | 77/82 | 154/180 | 2.875 | 7.599 | 1.467 | 14.065 | 2.534 | 2.268 | 2.221 | 3.244 | 4.676 | 1.217 | 1.044 |
| plain F4 (`0`) | primary 90 | 77/82 | 154/180 | 2.792 | 7.744 | 1.485 | 13.608 | 1.990 | 2.270 | 2.237 | 3.285 | 3.421 | 1.366 | 1.187 |

Plain F4 solves the same 82 systems as the default. Its unsolved set is
identical: cyclic10, eco15, kat14 and kat15 over the two large fields.
On kat14 over F₃₂₀₀₃ both of its blocks stopped at the 256 MiB output cap
(`output_limit`), and kat14 over F₂₁₄₇₄₈₃₆₄₇ timed out. By field, Hex/plain
F4 is 2.081 over F₂, 2.748 over F₃₂₀₀₃ and 2.792 over F₂₁₄₇₄₈₃₆₄₇. Peak
RSS was 4.6 GB. Hex is slower than msolve on every family in both modes.

Raw records:
[`raw/f4-comparators-msolve-variants-smoke-6690937e062b.tar.xz`](raw/f4-comparators-msolve-variants-smoke-6690937e062b.tar.xz)
(SHA-256 `71f4f5332638b6a3b2489dee58c7185ed8305c5059b1902307880ca39a98733a`)
and
[`raw/f4-comparators-msolve-f4-primary-6690937e062b.tar.xz`](raw/f4-comparators-msolve-f4-primary-6690937e062b.tar.xz)
(SHA-256 `f9b36773ef7124ed2316fa305d6d587e1bd23cdf8f98efb650ead683dfd6054f`).

## Running a matched sweep

```bash
scripts/bench/groebner_comparators_install.sh ~/opt/hex-comparators
PATH=~/opt/hex-comparators/ccwrap:$PATH python3 scripts/bench/groebner_freeze.py /tmp/hex-freeze \
  --compiler-input ~/opt/hex-comparators/ccwrap/cc
# Full fixed primary suite, every comparator and both msolve variants, one thread:
scripts/bench/groebner_comparator_sweep.sh /tmp/hex-freeze \
  /path/to/f4-fixed-corpus-v2/suite.json /tmp/sweep msolve msolve-f4 groebnerjl giac singular
# Committable capsule without host names or home paths:
python3 scripts/bench/groebner_comparator_capsule.py /tmp/sweep reports/bench-results/raw/NAME.tar.xz
```

The sweep exits nonzero if any campaign has a failed or timed-out process
or a basis mismatch, so a sweep over the hard primary systems normally
exits nonzero.

The wrapper takes these environment settings:

- `THREADS=N`: the separate parallel mode. It leases N CPUs, and Hex keeps
  one algorithm thread.
- `SPLIT=heldout`: run the held-out split.
- `CASES=a,b,…`: run a subset.
- `CONCURRENT=1`: run the comparators side by side.

Each campaign is an ordinary `groebner_cli_measure.py` run.
