#!/usr/bin/env bash
# Paired AB/BA wall times on one leased CPU.
# Usage: run_pairs.sh <tree A> <tree B> <out.csv> <trials> <timeout s> <case>...
# case: emit:<exe>[:<arg>] (result = sha256 prefix of stdout), bench:<exe> (`verify`; result =
# status0), lean:<module path> (the module's compile as lake runs it, `lake env lean` with its
# setup file, to scratch outputs; result = status0). A failed run's result is status<N>,
# statustransform, empty or timeout.
set -u
A=$1; B=$2; OUT=$3; TRIALS=$4; TO=$5; shift 5
CPU=${HEXR_CPUS%%,*}
set -o noclobber
if ! { echo "trial,order,arm,case,ns,result" > "$OUT"; } 2>/dev/null; then echo "exists: $OUT" >&2; exit 1; fi
set +o noclobber
TMP=$(mktemp) || { echo "run_pairs.sh: mktemp failed" >&2; exit 1; }
SCR=$(mktemp -d) || { echo "run_pairs.sh: mktemp -d failed" >&2; exit 1; }
trap 'rm -rf "$TMP" "$SCR"' EXIT
trap 'exit 130' INT TERM
runarm() { # trial order arm dir case
  local t0 t1 st out exe arg mod setup
  : > "$TMP"
  t0=$(date +%s%N)
  case $5 in
    emit:*) exe=${5#emit:}; arg=""; case $exe in *:*) arg=${exe#*:}; exe=${exe%%:*};; esac
      (cd "$4" && timeout "$TO" taskset -c "$CPU" ".lake/build/bin/$exe" $arg) > "$TMP"; st=$?
      if [ "$st" = 0 ] && [ ! -s "$TMP" ]; then out=empty
      elif [ "$st" = 0 ]; then out=$(set -o pipefail; sha256sum < "$TMP" | cut -c1-16) || st=transform; fi;;
    bench:*) (cd "$4" && timeout "$TO" taskset -c "$CPU" ".lake/build/bin/${5#bench:}" verify > /dev/null 2>&1); st=$?
      out=status0;;
    lean:*) mod=${5#lean:}; setup=${mod#conformance/}; setup="$4/.lake/build/ir/${setup%.lean}.setup.json"
      (cd "$4" && TMPDIR="$SCR" timeout "$TO" taskset -c "$CPU" lake env lean "$mod" --setup "$setup" \
        -o "$SCR/m.olean" -i "$SCR/m.ilean" -c "$SCR/m.c" > "$TMP" 2>&1); st=$?
      out=status0;;
  esac
  t1=$(date +%s%N)
  # A failed or timed-out producer, or a failed transformation, is recorded as such, never as an
  # output; an empty output is recorded as `empty`.
  if [ "$st" = 124 ]; then out=timeout; elif [ "$st" != 0 ]; then out=status$st; elif [ -z "$out" ]; then out=empty; fi
  echo "$1,$2,$3,$5,$((t1 - t0)),$out" >> "$OUT"
}
for ((t = 0; t < TRIALS; t++)); do
  for c in "$@"; do
    if ((t % 2 == 0)); then runarm $t AB A "$A" "$c"; runarm $t AB B "$B" "$c"
    else runarm $t BA B "$B" "$c"; runarm $t BA A "$A" "$c"; fi
  done
done
echo DONE
