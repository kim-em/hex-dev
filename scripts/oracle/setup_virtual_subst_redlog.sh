#!/usr/bin/env bash
set -euo pipefail

# Build a text-only CSL REDUCE (with Redlog) from the pinned reduce-algebra
# source snapshot, in user space, for the HexVirtualSubst oracle
# `scripts/oracle/virtual_subst_redlog.py`. CI runs this script and caches the
# install under the script's hash, which covers every pin and checksum below.
#
# Install prefix: ${HEX_TOOLS_OPT:-$HOME/hex-tools/opt}/reduce-<snapshot>.
# Scratch: ${HEX_ORACLE_SCRATCH:-/var/tmp}, removed on exit unless
# HEX_KEEP_SCRATCH=1. The build runs under `nice -n 19`
# with at most ${HEX_SETUP_JOBS:-8} jobs. No root access is needed.
#
# Printed result on success: absolute path to the `redcsl` launcher.

snapshot="2026-03-08"
source_name="Reduce-source_2026-03-07.tar.bz2"
url="https://downloads.sourceforge.net/project/reduce-algebra/snapshot_${snapshot}/macintosh/${source_name}"
sha256="88e2f039821d45555f60fb75b1d61de81661a0f7386792a1b6288b84ed2007c4"

opt="${HEX_TOOLS_OPT:-${HOME}/hex-tools/opt}"
mkdir -p "${opt}"
opt="$(cd "${opt}" && pwd -P)"
# One setup at a time per install prefix: the staging directories and the
# published install are shared.
command -v flock >/dev/null 2>&1 || {
  echo "setup_virtual_subst_redlog.sh: missing required command: flock" >&2
  exit 1
}
exec 9>"${opt}/.reduce-setup.lock"
flock 9
prefix="${opt}/reduce-${snapshot}"
jobs="${HEX_SETUP_JOBS:-8}"
(( jobs > 8 )) && jobs=8

if [[ -x "${prefix}/redcsl" && -f "${prefix}/VERSION" ]]; then
  echo "${prefix}/redcsl"
  exit 0
fi

for cmd in curl sha256sum tar make gcc g++; do
  command -v "${cmd}" >/dev/null 2>&1 || {
    echo "setup_virtual_subst_redlog.sh: missing required command: ${cmd}" >&2
    exit 1
  }
done

scratch="$(mktemp -d "${HEX_ORACLE_SCRATCH:-/var/tmp}/hex-reduce.XXXXXX")"
[[ "${HEX_KEEP_SCRATCH:-0}" == 1 ]] || trap 'rm -rf -- "${scratch}"' EXIT

archive="${scratch}/${source_name}"
curl -sS -L --fail --retry 5 --retry-delay 10 --retry-all-errors -o "${archive}" "${url}"
actual="$(sha256sum "${archive}" | awk '{print $1}')"
if [[ "${actual}" != "${sha256}" ]]; then
  echo "setup_virtual_subst_redlog.sh: SHA-256 mismatch for ${source_name}" >&2
  echo "  expected ${sha256}" >&2
  echo "  actual   ${actual}" >&2
  exit 1
fi

# The REDUCE build regenerates its autotools files, so it needs GNU m4,
# Autoconf, Automake and Libtool at the pinned releases: older host versions
# regenerate files the bundled libffi and crlibm builds cannot use (#12205).
# Build each pinned release into the scratch tree unless the host's binary
# reports exactly that version.
tools="${scratch}/tools"
export PATH="${tools}/bin:${PATH}"
# GCC 15 defaults to C23, in which the gnulib bundled with m4 1.4.19 places
# `[[nodiscard]]` after `static inline` and fails to compile (gl_oset.h); the
# pinned tools are built as GNU C17 (keeping configure's default -g -O2).
tool_cflags="-std=gnu17"
gnu_tool() {
  local name="$1" version="$2" sha="$3" binary="$4"
  if command -v "${binary}" >/dev/null 2>&1 &&
    "${binary}" --version 2>/dev/null | head -n 1 | grep -qE "[[:space:]]${version//./\\.}\$"; then
    return 0
  fi
  local tarball="${scratch}/${name}-${version}.tar.gz"
  curl -sS -L --fail --retry 5 --retry-delay 10 --retry-all-errors -o "${tarball}" "https://ftp.gnu.org/gnu/${name}/${name}-${version}.tar.gz"
  [[ "$(sha256sum "${tarball}" | awk '{print $1}')" == "${sha}" ]] || {
    echo "setup_virtual_subst_redlog.sh: SHA-256 mismatch for ${name}-${version}" >&2
    exit 1
  }
  tar -C "${scratch}" -xzf "${tarball}"
  (cd "${scratch}/${name}-${version}" &&
    nice -n 19 ./configure --prefix="${tools}" CFLAGS="${CFLAGS:--g -O2} ${tool_cflags}" >/dev/null &&
    nice -n 19 make -j"${jobs}" >/dev/null && make install >/dev/null)
}
gnu_tool m4 1.4.19 3be4a26d825ffdfda52a56fc43246456989a3630093cced3fbddf4771ee58a70 m4
gnu_tool autoconf 2.72 afb181a76e1ee72832f6581c0eddf8df032b83e2e0239ef79ebedc4467d92d6e autoreconf
gnu_tool automake 1.17 397767d4db3018dd4440825b60c64258b636eaf6bf99ac8b0897f06c89310acd aclocal
gnu_tool libtool 2.5.4 da8ebb2ce4dcf46b90098daf962cffa68f4b4f62ea60f798d0ef12929ede6adf libtoolize

# CSL includes <ffi.h>, <zlib.h> and <curses.h>. For each header the host
# lacks, build the pinned upstream release as a static library in the scratch
# tree: static_lib NAME URL SHA256 HEADER [CONFIGURE-ARGS...].
export CPPFLAGS="-I${tools}/include -I${tools}/include/ncurses ${CPPFLAGS:-}"
export LDFLAGS="-L${tools}/lib -L${tools}/lib64 ${LDFLAGS:-}"
export PKG_CONFIG_PATH="${tools}/lib/pkgconfig:${tools}/lib64/pkgconfig:${PKG_CONFIG_PATH:-}"
static_lib() {
  local name="$1" url="$2" sha="$3" header="$4"
  shift 4
  if printf '#include <%s>\n' "${header}" | gcc ${CPPFLAGS} -E - >/dev/null 2>&1; then
    return
  fi
  curl -sS -L --fail --retry 5 --retry-delay 10 --retry-all-errors -o "${scratch}/${name}.tar.gz" "${url}"
  [[ "$(sha256sum "${scratch}/${name}.tar.gz" | awk '{print $1}')" == "${sha}" ]] || {
    echo "setup_virtual_subst_redlog.sh: SHA-256 mismatch for ${name}" >&2
    exit 1
  }
  tar -C "${scratch}" -xzf "${scratch}/${name}.tar.gz"
  (cd "${scratch}/${name}" && nice -n 19 ./configure --prefix="${tools}" "$@" >/dev/null &&
    nice -n 19 make -j"${jobs}" >/dev/null && make install >/dev/null)
}
static_lib libffi-3.4.6 \
  https://github.com/libffi/libffi/releases/download/v3.4.6/libffi-3.4.6.tar.gz \
  b0dea9df23c863a7a50e825440f3ebffabd65df1497108e5d437747843895a4e ffi.h \
  --disable-shared --enable-static --with-pic
static_lib zlib-1.3.1 https://zlib.net/fossils/zlib-1.3.1.tar.gz \
  9a93b2b7dfdac77ceba5a558a580e74667dd6fede4585b91eefb60f03b72df23 zlib.h --static
static_lib ncurses-6.5 https://ftp.gnu.org/gnu/ncurses/ncurses-6.5.tar.gz \
  136d91bc269a9a5785e5f9e980bc76ab57428f604ce3e5a5a90cebc767971cc6 curses.h \
  --without-shared --with-normal --without-debug --without-ada --without-manpages \
  --without-progs --without-tests --without-cxx-binding --enable-pc-files --disable-db-install \
  --with-pkg-config-libdir="${tools}/lib/pkgconfig" --enable-overwrite --disable-widec \
  --with-default-terminfo-dir=/usr/share/terminfo --with-terminfo-dirs=/usr/share/terminfo:/etc/terminfo:/lib/terminfo \
  CFLAGS=-fPIC

# The archive has no top directory; no member may be absolute or contain `..`.
tar -tjf "${archive}" > "${scratch}/members"
bad="$(awk '$0 ~ /^\// || $0 ~ /(^|\/)\.\.(\/|$)/' "${scratch}/members")"
if [[ -n "${bad}" ]]; then
  echo "setup_virtual_subst_redlog.sh: unexpected members in ${source_name}: ${bad}" >&2
  exit 1
fi
src="${scratch}/src"
mkdir -p "${src}"
tar -C "${src}" -xjf "${archive}" --no-same-owner
cd "${src}"
nice -n 19 ./configure --with-csl --without-gui > "${scratch}/configure.log" 2>&1 || {
  tail -n 40 "${scratch}/configure.log" >&2
  exit 1
}
# The top-level make ignores sub-build failures, and a parallel build can
# compile CSL before its bundled crlibm headers are installed, so make is
# rerun (which resumes) until the image exists, the last pass serially.
csl_image() {
  local d
  d="$(find "${src}/cslbuild" -maxdepth 2 -type d -name csl 2>/dev/null | head -n 1)"
  [[ -n "${d}" && -x "${d}/reduce" ]] && echo "${d}"
}
for pass in "${jobs}" "${jobs}" 1; do
  nice -n 19 make -j"${pass}" >> "${scratch}/make.log" 2>&1 || true
  [[ -n "$(csl_image)" ]] && break
done

# The build leaves `bin/redcsl`, a launcher that locates the CSL image
# relative to itself, and the image under `cslbuild/<triple>/csl/`.
build="$(csl_image || true)"
if [[ -z "${build}" || ! -x "${build}/reduce" ]]; then
  echo "setup_virtual_subst_redlog.sh: no CSL image under ${src}/cslbuild" >&2
  grep -n "fatal error\|\*\*\*" "${scratch}/make.log" | tail -n 20 >&2
  exit 1
fi
# Assemble the install under a temporary name, smoke-test its launcher (exit 0
# and Redlog deciding a sentence), and publish it by rename only then, so a
# failed or interrupted run leaves no launcher behind.
stage="${prefix}.partial"
rm -rf -- "${stage}"
mkdir -p "${stage}"
cp -a "${build}" "${stage}/csl"
cat > "${stage}/redcsl" <<'EOF'
#!/bin/sh
here="$(cd "$(dirname "$0")" && pwd -P)"
exec "${here}/csl/reduce" "$@"
EOF
chmod 755 "${stage}/redcsl"
printf '%s\n' "${snapshot}" "${sha256}" > "${stage}/VERSION"
smoke_status=0
smoke="$(printf 'off nat$ load_package redlog$ rlset ofsf$\nwrite "@@", rlqe(ex(x, x^2 < 0))$\nquit$\n' |
  timeout 120 "${stage}/redcsl" -w 2>/dev/null)" || smoke_status=$?
smoke="$(printf '%s\n' "${smoke}" | grep '^@@' | sed 's/[$[:space:]]*$//' || true)"
if [[ "${smoke_status}" -ne 0 || "${smoke}" != "@@false" ]]; then
  rm -rf -- "${stage}"
  echo "setup_virtual_subst_redlog.sh: the staged launcher failed its smoke test (exit ${smoke_status}, ${smoke:-no answer})" >&2
  exit 1
fi
rm -rf -- "${prefix}"
mv -- "${stage}" "${prefix}"
echo "${prefix}/redcsl"
