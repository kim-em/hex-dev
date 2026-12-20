#!/usr/bin/env bash
# Matched HexGroebner F4 comparator sweep over any subset of comparators.
#
#   scripts/bench/groebner_comparator_sweep.sh FREEZE SUITE OUT [COMPARATOR...]
#
# FREEZE is a `groebner_freeze.py` output directory (Hex `compute` binary and
# manifest), SUITE a fixed-corpus `suite.json`, OUT a new directory receiving
# one `groebner_cli_measure.py` campaign per comparator. COMPARATORs default
# to all of msolve, msolve-f4, groebnerjl, giac and singular (mathicgb, built
# separately by `groebner_mathicgb_install.sh`, is opt-in): `msolve` is
# msolve's default (signature-based F4 first over primes below 2^31) and
# `msolve-f4` the same binary with `--signature-f4 0`. Comparator paths come from
# the `comparators.env` written by `groebner_comparators_install.sh`
# (HEX_CMP_ENV, default $HOME/opt/hex-comparators/comparators.env); mathicgb's
# `mgb` is HEX_CMP_MATHICGB, else read from HEX_CMP_MATHICGB_ENV (default
# $HOME/comparators/mathicgb/mathicgb.env).
#
# Environment: THREADS (default 1; >1 is the separate parallel mode and skips
# Singular, which has no parallel route), SPLIT (default primary), CASES
# (comma-separated subset), CONCURRENT=1 to run the campaigns side by side on
# distinct leased CPUs, JULIA_SYSIMAGE=0 to run Groebner.jl without its
# sysimage, PREVIOUS (a second freeze directory: its Hex is the before arm P),
# ORDERS (comma-separated arm orders, default AB,BA), WARM=1 (read every
# arm's executable and shared libraries before the schedule, untimed),
# HEX_ROUTE (Hex --route for arms A and P), SECOND_ROUTE (arm R: the same Hex
# on another route) and SECOND_SIGNATURE_F4 (arm M: msolve with another
# --signature-f4), SECOND_COMPARATOR with SECOND_COMPARATOR_BINARY (arm X:
# another external comparator), CPU_SECONDS with WALL_SECONDS (time out on
# user+system CPU, with a wall-clock backstop) and OUTPUT_BYTES (per-file
# output cap), and OMIT_OUTPUTS=1 (hash and delete each run's large outputs once
# that run is analysed). Each campaign is an ordinary groebner_cli_measure.py run.
set -uo pipefail

[ $# -ge 3 ] || { sed -n 2,33p "$0"; exit 2; }
FREEZE=$1 SUITE=$2 OUT=$3; shift 3
COMPARATORS=("$@"); [ ${#COMPARATORS[@]} -gt 0 ] || COMPARATORS=(msolve msolve-f4 groebnerjl giac singular)
# shellcheck disable=SC1090
source "${HEX_CMP_ENV:-$HOME/opt/hex-comparators/comparators.env}"
if [ -z "${HEX_CMP_MATHICGB:-}" ] && [ -f "${HEX_CMP_MATHICGB_ENV:-$HOME/comparators/mathicgb/mathicgb.env}" ]; then
  # shellcheck disable=SC1090
  source "${HEX_CMP_MATHICGB_ENV:-$HOME/comparators/mathicgb/mathicgb.env}"
fi
THREADS=${THREADS:-1}
root=$(cd "$(dirname "$0")/../.." && pwd)
mkdir -p "$OUT"

run() {
  local cmp=$1 engine=$1 extra=()
  case $cmp in
    msolve) extra=(--comparator-binary "$HEX_CMP_MSOLVE" --msolve-source "$HEX_CMP_MSOLVE_SOURCE");;
    msolve-f4) engine=msolve
               extra=(--comparator-binary "$HEX_CMP_MSOLVE" --msolve-source "$HEX_CMP_MSOLVE_SOURCE"
                      --msolve-signature-f4 0);;
    groebnerjl) extra=(--comparator-binary "$HEX_CMP_JULIA" --julia-project "$HEX_CMP_JULIA_PROJECT"
                       --julia-depot "$HEX_CMP_JULIA_DEPOT")
                [ "${JULIA_SYSIMAGE:-1}" = 0 ] || extra+=(--julia-sysimage "$HEX_CMP_JULIA_SYSIMAGE");;
    giac) extra=(--comparator-binary "$HEX_CMP_GIAC");;
    singular) extra=(--comparator-binary "$HEX_CMP_SINGULAR");;
    mathicgb) extra=(--comparator-binary "$HEX_CMP_MATHICGB");;
    *) echo "unknown comparator $cmp" >&2; return 2;;
  esac
  python3 "$root/scripts/bench/groebner_cli_measure.py" \
    --manifest "$FREEZE/manifest.json" --hex "$FREEZE/binaries/compute" --suite "$SUITE" \
    --time "$HEX_CMP_TIME" --hex-scheduling degree --comparator "$engine" "${extra[@]}" \
    --threads "$THREADS" ${SPLIT:+--split "$SPLIT"} ${CASES:+--cases "$CASES"} \
    ${PREVIOUS:+--previous "$PREVIOUS/binaries/compute" --previous-manifest "$PREVIOUS/manifest.json"} \
    ${ORDERS:+--orders "$ORDERS"} ${WARM:+--warm} ${HEX_ROUTE:+--hex-route "$HEX_ROUTE"} \
    ${CPU_SECONDS:+--cpu-seconds "$CPU_SECONDS"} ${WALL_SECONDS:+--wall-seconds "$WALL_SECONDS"} \
    ${OUTPUT_BYTES:+--output-bytes "$OUTPUT_BYTES"} \
    ${OMIT_OUTPUTS:+--omit-outputs} \
    ${SECOND_ROUTE:+--second-route "$SECOND_ROUTE"} \
    ${SECOND_SIGNATURE_F4:+--second-signature-f4 "$SECOND_SIGNATURE_F4"} \
    ${SECOND_COMPARATOR:+--second-comparator "$SECOND_COMPARATOR" --second-comparator-binary "$SECOND_COMPARATOR_BINARY"} \
    --output "$OUT/$cmp" > "$OUT/$cmp.log" 2>&1
  local status=$?
  echo "$cmp exit $status"
  return $status
}

# Exit nonzero if any requested campaign fails, including concurrent ones.
failed=0 pids=()
for cmp in "${COMPARATORS[@]}"; do
  if [ "$THREADS" -gt 1 ] && { [ "$cmp" = singular ] || [ "$cmp" = mathicgb ]; }; then
    echo "$cmp skipped: no parallel route"; continue
  fi
  if [ "${CONCURRENT:-0}" = 1 ]; then run "$cmp" & pids+=($!); else run "$cmp" || failed=1; fi
done
for pid in "${pids[@]}"; do wait "$pid" || failed=1; done
exit $failed
