#!/usr/bin/env bash
# Matched HexGroebner F4 comparator sweep over any subset of comparators.
#
#   scripts/bench/groebner_comparator_sweep.sh FREEZE SUITE OUT [COMPARATOR...]
#
# FREEZE is a `groebner_freeze.py` output directory (Hex `compute` binary and
# manifest), SUITE a fixed-corpus `suite.json`, OUT a new directory receiving
# one `groebner_cli_measure.py` campaign per comparator. COMPARATORs default
# to all of msolve, groebnerjl, giac and singular. Comparator paths come from
# the `comparators.env` written by `groebner_comparators_install.sh`
# (HEX_CMP_ENV, default $HOME/opt/hex-comparators/comparators.env).
#
# Environment: THREADS (default 1; >1 is the separate parallel mode and skips
# Singular, which has no parallel route), SPLIT (default primary), CASES
# (comma-separated subset), CONCURRENT=1 to run the campaigns side by side on
# distinct leased CPUs, JULIA_SYSIMAGE=0 to run Groebner.jl without its
# sysimage. Each campaign is an ordinary groebner_cli_measure.py run.
set -uo pipefail

[ $# -ge 3 ] || { sed -n 2,18p "$0"; exit 2; }
FREEZE=$1 SUITE=$2 OUT=$3; shift 3
COMPARATORS=("$@"); [ ${#COMPARATORS[@]} -gt 0 ] || COMPARATORS=(msolve groebnerjl giac singular)
# shellcheck disable=SC1090
source "${HEX_CMP_ENV:-$HOME/opt/hex-comparators/comparators.env}"
THREADS=${THREADS:-1}
root=$(cd "$(dirname "$0")/../.." && pwd)
mkdir -p "$OUT"

run() {
  local cmp=$1 extra=()
  case $cmp in
    msolve) extra=(--comparator-binary "$HEX_CMP_MSOLVE" --msolve-source "$HEX_CMP_MSOLVE_SOURCE");;
    groebnerjl) extra=(--comparator-binary "$HEX_CMP_JULIA" --julia-project "$HEX_CMP_JULIA_PROJECT"
                       --julia-depot "$HEX_CMP_JULIA_DEPOT")
                [ "${JULIA_SYSIMAGE:-1}" = 0 ] || extra+=(--julia-sysimage "$HEX_CMP_JULIA_SYSIMAGE");;
    giac) extra=(--comparator-binary "$HEX_CMP_GIAC");;
    singular) extra=(--comparator-binary "$HEX_CMP_SINGULAR");;
    *) echo "unknown comparator $cmp" >&2; return 2;;
  esac
  python3 "$root/scripts/bench/groebner_cli_measure.py" \
    --manifest "$FREEZE/manifest.json" --hex "$FREEZE/binaries/compute" --suite "$SUITE" \
    --time "$HEX_CMP_TIME" --hex-scheduling degree --comparator "$cmp" "${extra[@]}" \
    --threads "$THREADS" ${SPLIT:+--split "$SPLIT"} ${CASES:+--cases "$CASES"} \
    --output "$OUT/$cmp" > "$OUT/$cmp.log" 2>&1
  echo "$cmp exit $?"
}

for cmp in "${COMPARATORS[@]}"; do
  if [ "$THREADS" -gt 1 ] && [ "$cmp" = singular ]; then
    echo "singular skipped: no parallel route"; continue
  fi
  if [ "${CONCURRENT:-0}" = 1 ]; then run "$cmp" & else run "$cmp"; fi
done
wait
