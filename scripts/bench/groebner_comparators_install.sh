#!/usr/bin/env bash
# User-local install of the HexGroebner F4 external comparators.
#
#   scripts/bench/groebner_comparators_install.sh [PREFIX]
#
# PREFIX defaults to $HOME/opt/hex-comparators. Nothing outside PREFIX is
# written and no root access is used. Re-running skips completed steps.
# Afterwards PREFIX/comparators.env holds the paths the measurement harness
# (`scripts/bench/groebner_cli_measure.py --comparator ...`) needs:
#
#   msolve     source build of a pinned upstream commit, GCC 15.3
#              (conda-forge), -O3 -march=native -frecord-gcc-switches,
#              GMP/MPFR/FLINT from conda-forge; `make check` must pass.
#   Groebner.jl  pinned release in a dedicated Julia project/depot,
#              official Julia tarball (SHA-256 checked).
#   Giac       source build of the upstream stable tarball (SHA-256
#              checked), -O2 -march=native; conda-forge's newest Giac
#              package (2.1.0.1) is not installable against current NTL.
#   Singular   conda-forge binary package (generic x86-64 build flags).
#   mathicgb   built separately by `groebner_mathicgb_install.sh` (its CLI
#              returns minimal, not reduced, bases and its F4 reducer needs
#              p < 2^16; see reports/bench-results/hexgroebner-mathicgb.md).
#   GNU time   conda-forge, for the harness's peak-RSS wrapper.
#
# GamBa, Magma and FGb are not installable here: GamBa's partially closed
# binaries are no longer downloadable from its release page, and Magma/FGb
# are proprietary with no licence on this host.
set -euo pipefail

PREFIX=${1:-$HOME/opt/hex-comparators}
mkdir -p "$PREFIX"
PREFIX=$(cd "$PREFIX" && pwd -P)
HERE=$(cd "$(dirname "$0")" && pwd)
MICROMAMBA_VERSION=2.10.0
MICROMAMBA_SHA256=9a97976244929bbae28fb1fae504e74a3e7e6d1932870e3a03321f01b7fbd07b
MSOLVE_COMMIT=037477e36e264cafb3cc673f8fda7b15fbe2d49c
GROEBNER_JL_VERSION=0.10.12
JULIA_VERSION=1.13.5
JULIA_SHA256=3e43b510e4174d2cf711d181eeb6980f87116224eac9d8c9a0ec21d6ec8acad1
GIAC_TARBALL=giac_2.1.0-1.tar.gz
GIAC_SHA256=cdec29897d6a55f9e53f82285ffd85cd82bcaba0bd90a494f710be002bd73f57
JOBS=${JOBS:-32}

mkdir -p "$PREFIX/dl" "$PREFIX/src"
cd "$PREFIX"
export MAMBA_ROOT_PREFIX="$PREFIX/mamba"

if [ ! -x mm/bin/micromamba ]; then
  curl -fsSL "https://micro.mamba.pm/api/micromamba/linux-64/$MICROMAMBA_VERSION" -o dl/micromamba.tar.bz2
  echo "$MICROMAMBA_SHA256  dl/micromamba.tar.bz2" | sha256sum -c -
  mkdir -p mm && tar xjf dl/micromamba.tar.bz2 -C mm bin/micromamba
fi
MM="$PREFIX/mm/bin/micromamba"

# Libraries, Singular and GNU time.
if [ ! -x env/bin/Singular ]; then
  "$MM" create -y -p "$PREFIX/env" -c conda-forge --override-channels \
    "singular=4.4.1.5" "time=1.10" "gmp=6.3.0" "mpfr=4.2.2" "libflint=3.6.0" "ntl=11.6.0" \
    autoconf automake libtool make pkg-config > env-create.log 2>&1
fi
# Compiler used for the source builds.
if [ ! -x env-cc/bin/gcc ]; then
  "$MM" create -y -p "$PREFIX/env-cc" -c conda-forge --override-channels \
    "gcc=15.3" "gxx=15.3" > cc-env.log 2>&1
fi
E="$PREFIX/env"
BUILD_PATH="$PREFIX/env-cc/bin:$E/bin:$PATH"

# msolve.
# The stamp is written only after `make check` passes, so a failed check reruns.
if [ "$(cat msolve-check.passed 2>/dev/null)" != "$MSOLVE_COMMIT" ]; then
  [ -d msolve ] || git clone -q https://github.com/algebraic-solving/msolve.git "$PREFIX/msolve"
  git -C "$PREFIX/msolve" checkout -q "$MSOLVE_COMMIT"
  ( cd msolve && export PATH="$BUILD_PATH" &&
    ./autogen.sh &&
    ./configure CC=gcc CFLAGS="-O3 -march=native -frecord-gcc-switches" \
      CPPFLAGS="-I$E/include" LDFLAGS="-L$E/lib -Wl,-rpath,$E/lib" &&
    make -j"$JOBS" && make -j"$JOBS" check ) > msolve-build.log 2>&1
  grep -E "^# (TOTAL|PASS|FAIL)" msolve-build.log
  echo "$MSOLVE_COMMIT" > msolve-check.passed
fi

# Julia and Groebner.jl.
if [ ! -x "julia-$JULIA_VERSION/bin/julia" ]; then
  minor=${JULIA_VERSION%.*}
  curl -fsSL "https://julialang-s3.julialang.org/bin/linux/x64/$minor/julia-$JULIA_VERSION-linux-x86_64.tar.gz" \
    -o dl/julia.tar.gz
  echo "$JULIA_SHA256  dl/julia.tar.gz" | sha256sum -c -
  tar xzf dl/julia.tar.gz -C "$PREFIX"
fi
if [ ! -f julia-project/Manifest.toml ]; then
  mkdir -p julia-project julia-depot
  JULIA_DEPOT_PATH="$PREFIX/julia-depot" "julia-$JULIA_VERSION/bin/julia" --project="$PREFIX/julia-project" \
    --startup-file=no -e "using Pkg; Pkg.add(name=\"Groebner\", version=\"$GROEBNER_JL_VERSION\"); Pkg.precompile(); Pkg.status()" \
    > julia-install.log 2>&1
fi

# Optional Groebner.jl sysimage: removes package loading and most JIT from
# the process boundary. Its workload is cyclic-5/6, not corpus inputs.
if [ ! -f groebner-sysimage.so ]; then
  mkdir -p julia-tools
  JULIA_DEPOT_PATH="$PREFIX/julia-depot" "julia-$JULIA_VERSION/bin/julia" --project="$PREFIX/julia-tools" \
    --startup-file=no -e 'using Pkg; Pkg.add(name="PackageCompiler"); using PackageCompiler;
      create_sysimage(["Groebner"]; project=ARGS[1], sysimage_path=ARGS[2], precompile_execution_file=ARGS[3])' \
    "$PREFIX/julia-project" "$PREFIX/groebner-sysimage.so" "$HERE/groebner_julia_precompile.jl" > sysimage.log 2>&1
fi

# Giac.
if [ ! -x giac-2.1.0/bin/giac ]; then
  curl -fsSL "https://www-fourier.univ-grenoble-alpes.fr/~parisse/debian/dists/stable/main/source/$GIAC_TARBALL" \
    -o dl/giac.tar.gz
  echo "$GIAC_SHA256  dl/giac.tar.gz" | sha256sum -c -
  tar xzf dl/giac.tar.gz -C src
  ( cd src/giac-2.1.0 && export PATH="$BUILD_PATH" &&
    ./configure --prefix="$PREFIX/giac-2.1.0" --disable-gui --disable-fltk --disable-ao --disable-pari \
      --disable-gsl --disable-lapack --disable-png --disable-samplerate --disable-curl --disable-ecm \
      --disable-glpk --disable-micropy --disable-quickjs CC=gcc CXX=g++ \
      CFLAGS="-O2 -march=native -frecord-gcc-switches" CXXFLAGS="-O2 -march=native -frecord-gcc-switches" \
      CPPFLAGS="-I$E/include" LDFLAGS="-L$E/lib -Wl,-rpath,$PREFIX/giac-2.1.0/lib -Wl,-rpath,$E/lib" &&
    make -j"$JOBS" && make install ) > giac-build.log 2>&1
fi
# Any other libgiac on the rpath (e.g. a conda giac package in env/lib) would
# silently replace the engine.
loaded=$(ldd "$PREFIX/giac-2.1.0/bin/icas" | awk '$1 == "libgiac.so.0" {print $3}')
[ "$(readlink -f "$loaded")" = "$(readlink -f "$PREFIX/giac-2.1.0/lib/libgiac.so.0")" ] ||
  { echo "Giac loads $loaded, not its own libgiac" >&2; exit 1; }

# Some hosts' glibc hides RTLD_DEFAULT without _GNU_SOURCE, which breaks the
# HexLLL FFI object that Lake builds alongside the Groebner driver. Put
# PREFIX/ccwrap first on PATH when building/freezing Hex on such a host.
mkdir -p ccwrap
printf '#!/bin/sh\nexec /usr/bin/cc -D_GNU_SOURCE "$@"\n' > ccwrap/cc
chmod +x ccwrap/cc

cat > comparators.env <<EOF
HEX_CMP_TIME='$PREFIX/env/bin/time'
HEX_CMP_MSOLVE_SOURCE='$PREFIX/msolve'
HEX_CMP_MSOLVE='$PREFIX/msolve/.libs/msolve'
HEX_CMP_JULIA='$PREFIX/julia-$JULIA_VERSION/bin/julia'
HEX_CMP_JULIA_PROJECT='$PREFIX/julia-project'
HEX_CMP_JULIA_DEPOT='$PREFIX/julia-depot'
HEX_CMP_JULIA_SYSIMAGE='$PREFIX/groebner-sysimage.so'
HEX_CMP_GIAC='$PREFIX/giac-2.1.0/bin/giac'
HEX_CMP_SINGULAR='$PREFIX/env/bin/Singular'
HEX_CMP_CCWRAP='$PREFIX/ccwrap'
EOF
cat comparators.env
