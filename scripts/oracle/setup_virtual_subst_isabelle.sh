#!/usr/bin/env bash
set -euo pipefail

# Install the pinned Isabelle release and AFP archive in user space, build the
# AFP `Virtual_Substitution` session, export its procedures to SML through the
# wrapper session in `scripts/oracle/vs-isabelle/`, and print a command line
# that runs the driver. Used by the `local` HexVirtualSubst oracle
# `scripts/oracle/virtual_subst_isabelle.py`; CI does not run this script.
#
# Install prefix: ${HEX_TOOLS_OPT:-$HOME/hex-tools/opt}. Isabelle keeps its
# heaps under its own user home (`$ISABELLE_HOME_USER`, default ~/.isabelle).
# Build threads: ${HEX_SETUP_JOBS:-8}, under `nice -n 19`. Nothing here starts
# an Isabelle server or the jEdit front end. No root access is needed.
#
# Printed result on success: the absolute path of an executable `vs_isabelle`
# script that reads driver input on stdin.

isabelle_name="Isabelle2025-2"
isabelle_url="https://isabelle.in.tum.de/website-${isabelle_name}/dist/${isabelle_name}_linux.tar.gz"
isabelle_sha256="a20a507bc7c1270d8be96a9f3fbec06345387789d2dc2c4d3df6260d47bfb33c"
afp_date="2026-05-29"
afp_url="https://isa-afp.org/release/afp-${afp_date}.tar.gz"
afp_sha256="51f0eea952b391b9053dd3eb30ba1736e1e8618ff005bf197c3b76a2b8a3c5c7"

repo_root="$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)"
template_dir="${repo_root}/scripts/oracle/vs-isabelle"
opt="${HEX_TOOLS_OPT:-${HOME}/hex-tools/opt}"
mkdir -p "${opt}"
opt="$(cd "${opt}" && pwd -P)"
# One setup at a time per install prefix: the staging directories and the
# published install are shared.
command -v flock >/dev/null 2>&1 || {
  echo "setup_virtual_subst_isabelle.sh: missing required command: flock" >&2
  exit 1
}
exec 9>"${opt}/.vs-isabelle-setup.lock"
flock 9
isabelle_home="${opt}/${isabelle_name}"
afp_dir="${opt}/afp-${afp_date}"
work="${opt}/vs-isabelle"
jobs="${HEX_SETUP_JOBS:-8}"
(( jobs > 8 )) && jobs=8

for cmd in curl sha256sum tar; do
  command -v "${cmd}" >/dev/null 2>&1 || {
    echo "setup_virtual_subst_isabelle.sh: missing required command: ${cmd}" >&2
    exit 1
  }
done

scratch="$(mktemp -d "${HEX_ORACLE_SCRATCH:-/var/tmp}/hex-vs-isabelle.XXXXXX")"
trap 'rm -rf -- "${scratch}"' EXIT

fetch() {
  local url="$1" sha="$2" out="$3"
  curl -L --fail --silent --show-error --connect-timeout 20 \
    --retry 8 --retry-all-errors --retry-delay 10 --retry-max-time 900 -o "${out}" "${url}"
  local actual
  actual="$(sha256sum "${out}" | awk '{print $1}')"
  if [[ "${actual}" != "${sha}" ]]; then
    echo "setup_virtual_subst_isabelle.sh: SHA-256 mismatch for ${url}" >&2
    echo "  expected ${sha}" >&2
    echo "  actual   ${actual}" >&2
    exit 1
  fi
}

# Every member of archive `$1` (listed in `$1.members`) must lie under the single
# top directory `$2`, with no absolute path or `..` component.
check_archive() {
  local bad
  bad="$(awk -v top="$2/" 'index($0, top) != 1 || $0 ~ /(^|\/)\.\.(\/|$)/' "$1.members")"
  if [[ -n "${bad}" ]]; then
    echo "setup_virtual_subst_isabelle.sh: unexpected members in $1:" >&2
    echo "${bad}" >&2
    exit 1
  fi
}

# Archives are unpacked and checked in the scratch tree, then moved into place
# under a temporary name and renamed, so an interrupted run never leaves a
# partial install where a later run would trust it.
publish() {
  local from="$1" to="$2"
  rm -rf -- "${to}.partial"
  mv -- "${from}" "${to}.partial"
  rm -rf -- "${to}"
  mv -- "${to}.partial" "${to}"
}

mkdir -p "${opt}"
if [[ ! -x "${isabelle_home}/bin/isabelle" ]]; then
  fetch "${isabelle_url}" "${isabelle_sha256}" "${scratch}/isabelle.tar.gz"
  tar -tzf "${scratch}/isabelle.tar.gz" > "${scratch}/isabelle.tar.gz.members"
  check_archive "${scratch}/isabelle.tar.gz" "${isabelle_name}"
  mkdir -p "${scratch}/isabelle"
  tar -xzf "${scratch}/isabelle.tar.gz" -C "${scratch}/isabelle" --no-same-owner
  [[ -x "${scratch}/isabelle/${isabelle_name}/bin/isabelle" ]] || {
    echo "setup_virtual_subst_isabelle.sh: ${isabelle_name}_linux.tar.gz has no bin/isabelle" >&2
    exit 1
  }
  publish "${scratch}/isabelle/${isabelle_name}" "${isabelle_home}"
fi
if [[ ! -f "${afp_dir}/thys/Virtual_Substitution/ROOT" ]]; then
  fetch "${afp_url}" "${afp_sha256}" "${scratch}/afp.tar.gz"
  tar -tzf "${scratch}/afp.tar.gz" > "${scratch}/afp.tar.gz.members"
  afp_top="$(sed -n '1s|/.*||p' "${scratch}/afp.tar.gz.members")"
  check_archive "${scratch}/afp.tar.gz" "${afp_top}"
  mkdir -p "${scratch}/afp"
  tar -xzf "${scratch}/afp.tar.gz" -C "${scratch}/afp" --no-same-owner
  [[ -f "${scratch}/afp/${afp_top}/thys/Virtual_Substitution/ROOT" ]] || {
    echo "setup_virtual_subst_isabelle.sh: the AFP archive has no Virtual_Substitution" >&2
    exit 1
  }
  publish "${scratch}/afp/${afp_top}" "${afp_dir}"
fi

isabelle="${isabelle_home}/bin/isabelle"

# A host without libfontconfig and system fonts stops the bundled JDK at
# startup ("Fontconfig head is null"). The JDK first reads
# `lib/fontconfig.properties`, so map its logical fonts to the fonts shipped
# with Isabelle there, inside this private install.
jdk_lib="$(find "${isabelle_home}/contrib" -maxdepth 3 -type d -path '*jdk-*/x86_64-linux/lib' | head -n 1)"
fonts="$(find "${isabelle_home}/contrib" -maxdepth 2 -type d -path '*isabelle_fonts-*/ttf' | head -n 1)"
if [[ -n "${jdk_lib}" && -n "${fonts}" && ! -f "${jdk_lib}/fontconfig.properties" ]]; then
  {
    echo "version=1"
    for family in serif sansserif monospaced dialog dialoginput; do
      case "${family}" in
        serif) base="IsabelleDejaVuSerif" ;;
        monospaced|dialoginput) base="IsabelleDejaVuSansMono" ;;
        *) base="IsabelleDejaVuSans" ;;
      esac
      for style in plain bold italic bolditalic; do
        case "${style}" in
          plain) file="${base}" ;;
          bold) file="${base}-Bold" ;;
          italic) file="${base}-Oblique"; [[ "${base}" == *Serif ]] && file="${base}-Italic" ;;
          bolditalic) file="${base}-BoldOblique"; [[ "${base}" == *Serif ]] && file="${base}-BoldItalic" ;;
        esac
        [[ -f "${fonts}/${file}.ttf" ]] || file="${base}"
        echo "${family}.${style}.latin-1=${file}"
        echo "filename.${file}=${fonts}/${file}.ttf"
      done
    done
    echo "sequence.allfonts=latin-1"
  } | awk '!seen[$0]++' > "${jdk_lib}/fontconfig.properties"
fi

# The export is built in a fresh staging directory, so a stale `vs.ML` is never
# reused, and published only after the driver passes a smoke test.
stage="${work}.stage"
rm -rf -- "${stage}"
mkdir -p "${stage}"
cp "${template_dir}/ROOT" "${template_dir}/Hex_VS_Export.thy" "${template_dir}/driver.ML" "${stage}/"
nice -n 19 "${isabelle}" build -d "${afp_dir}/thys" -D "${stage}" -o threads="${jobs}" \
  -o document=false -o browser_info=false -b Hex_VS_Export > "${scratch}/build.log" 2>&1 || {
  tail -n 60 "${scratch}/build.log" >&2
  exit 1
}
# Read the generated code from the session database, which holds it whether or
# not this run had to rebuild the session; `-p 1` drops the theory-name prefix.
"${isabelle}" export -d "${afp_dir}/thys" -d "${stage}" -O "${scratch}/export" \
  -x '*:code/vs.ML' -p 1 Hex_VS_Export > "${scratch}/export.log" 2>&1 || {
  cat "${scratch}/export.log" >&2
  exit 1
}
if [[ ! -s "${scratch}/export/code/vs.ML" ]]; then
  echo "setup_virtual_subst_isabelle.sh: the session exported no code/vs.ML" >&2
  exit 1
fi
mv -- "${scratch}/export/code/vs.ML" "${stage}/vs.ML"

# Poly/ML as bundled with the pinned Isabelle release.
poly="$(find "${isabelle_home}/contrib" -maxdepth 3 -type f -path '*polyml-*/x86_64-linux/poly' | head -n 1)"
if [[ -z "${poly}" ]]; then
  echo "setup_virtual_subst_isabelle.sh: no bundled Poly/ML under ${isabelle_home}/contrib" >&2
  exit 1
fi
ml_home="$(dirname "${poly}")"
# The bundled poly loads libgmp and libsha1 from its own directory. The launcher
# finds vs.ML and driver.ML next to itself, so it runs from the staging
# directory as from the published one.
cat > "${stage}/vs_isabelle" <<EOF
#!/bin/sh
here="\$(cd "\$(dirname "\$0")" && pwd -P)"
LD_LIBRARY_PATH="${ml_home}\${LD_LIBRARY_PATH:+:\$LD_LIBRARY_PATH}"
export LD_LIBRARY_PATH
exec "${ml_home}/poly" -q --use "\${here}/vs.ML" --use "\${here}/driver.ML" --eval 'OS.Process.exit OS.Process.success'
EOF
chmod 755 "${stage}/vs_isabelle"
{
  echo "${isabelle_name} ${isabelle_sha256}"
  echo "afp-${afp_date} ${afp_sha256}"
  LD_LIBRARY_PATH="${ml_home}" "${ml_home}/poly" -v </dev/null | head -n 1
} > "${stage}/VERSION"
# Smoke-test the staged launcher, and publish only if it exits 0 with the expected
# answer: `∃x, x - 1 = 0` (one variable, bound) must reduce to `TrueF`.
smoke_status=0
smoke="$(printf 'VSGeneral E Q 2 1 1 0 1 -1 0\n' | "${stage}/vs_isabelle" 2>/dev/null)" || smoke_status=$?
smoke="$(printf '%s\n' "${smoke}" | grep '^ANS ' || true)"
if [[ "${smoke_status}" -ne 0 || "${smoke}" != "ANS QF T" ]]; then
  echo "setup_virtual_subst_isabelle.sh: driver smoke test failed (exit ${smoke_status}, ${smoke:-no answer})" >&2
  exit 1
fi
publish "${stage}" "${work}"
echo "${work}/vs_isabelle"
