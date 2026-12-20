#!/usr/bin/env bash
# User-local source build of mathicgb, the HexGroebner comparator behind
# Macaulay2's `groebnerBasis(..., Strategy => "F4")`.
#
#   scripts/bench/groebner_mathicgb_install.sh [PREFIX]
#
# PREFIX defaults to $HOME/comparators/mathicgb. Upstream sources are cloned
# into PREFIX/src (GoogleTest, fetched by mathicgb's own CMake for its unit
# tests, into PREFIX/src/_deps), built in PREFIX/build and installed into
# PREFIX/inst; nothing outside PREFIX is written and no root access is used.
# Re-running skips completed steps. The compiler is the conda-forge GCC 15.3
# of `groebner_comparators_install.sh` (HEX_CMP_PREFIX, default
# $HOME/opt/hex-comparators), the flags those of the msolve build
# (`-O3 -march=native -frecord-gcc-switches`), Release, static libraries and
# no TBB, so `mgb` is single-threaded by construction. The unit tests must
# pass. Afterwards PREFIX/mathicgb.env holds HEX_CMP_MATHICGB, the `mgb`
# executable for `groebner_cli_measure.py --comparator mathicgb`.
set -euo pipefail

PREFIX=${1:-$HOME/comparators/mathicgb}
CMP=${HEX_CMP_PREFIX:-$HOME/opt/hex-comparators}
# Upstream release tags (github.com/Macaulay2): mathicgb v1.6, mathic v1.7,
# memtailor v1.5, each the head of its default branch when pinned.
MEMTAILOR_COMMIT=6d7da631b50eeb20218d701f5ebad7bbeb54e71a
MATHIC_COMMIT=62fe3187b25d3d9bfcf54530c74797db8d2c238a
MATHICGB_COMMIT=31cec23f892389bcbb8c15b821764b8b61963824
JOBS=${JOBS:-16}
FLAGS="-O3 -march=native -frecord-gcc-switches"

mkdir -p "$PREFIX/src" "$PREFIX/build"
PREFIX=$(cd "$PREFIX" && pwd -P)
export PATH="$CMP/env-cc/bin:$PATH"
[ -x "$CMP/env-cc/bin/g++" ] || { echo "run groebner_comparators_install.sh first (GCC 15.3)" >&2; exit 1; }

build() {  # name commit [cmake args...]
  local name=$1 commit=$2; shift 2
  if [ "$(cat "$PREFIX/$name.built" 2>/dev/null)" = "$commit" ]; then return; fi
  [ -d "$PREFIX/src/$name" ] || git clone -q "https://github.com/Macaulay2/$name.git" "$PREFIX/src/$name"
  git -C "$PREFIX/src/$name" checkout -q "$commit"
  cmake -S "$PREFIX/src/$name" -B "$PREFIX/build/$name" -DCMAKE_BUILD_TYPE=Release \
    -DCMAKE_C_COMPILER=gcc -DCMAKE_CXX_COMPILER=g++ \
    -DCMAKE_C_FLAGS_RELEASE="$FLAGS" -DCMAKE_CXX_FLAGS_RELEASE="$FLAGS" \
    -DBUILD_SHARED_LIBS=OFF -DCMAKE_INSTALL_PREFIX="$PREFIX/inst" -DCMAKE_PREFIX_PATH="$PREFIX/inst" \
    -DFETCHCONTENT_BASE_DIR="$PREFIX/src/_deps" "$@"
  cmake --build "$PREFIX/build/$name" -j "$JOBS"
  if [ -f "$PREFIX/build/$name/CTestTestfile.cmake" ]; then
    ctest --test-dir "$PREFIX/build/$name" -j "$JOBS" --output-on-failure
  fi
  cmake --install "$PREFIX/build/$name"
  echo "$commit" > "$PREFIX/$name.built"
}

{
  build memtailor "$MEMTAILOR_COMMIT"
  build mathic "$MATHIC_COMMIT"
  build mathicgb "$MATHICGB_COMMIT" -Dwith_tbb=OFF -Denable_mgb=ON
} > "$PREFIX/build.log" 2>&1 || { tail -40 "$PREFIX/build.log" >&2; exit 1; }
grep -E "tests passed|tests failed" "$PREFIX/build.log"
"$PREFIX/inst/bin/mgb" version 2>&1 | head -3 || true
echo "HEX_CMP_MATHICGB='$PREFIX/inst/bin/mgb'" > "$PREFIX/mathicgb.env"
cat "$PREFIX/mathicgb.env"
