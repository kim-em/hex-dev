#!/usr/bin/env bash
# Paired AB/BA kernel timing of two checker builds on the one CPU leased for the job.
# Usage: run_pairs.sh <tree A> <tree B> <out prefix> <trials> [prop file]
# Each tree is a built checkout with hexcoverings_replay_time, hexcoverings_corpus_kernel and
# hexcoverings_replay_profile (harness-lakefile.append and CorpusKernel.lean applied). Per trial:
# the replay suite (<out>-replay.csv), the corpus refutations (<out>-corpus.csv) and, with a
# proposition file, the whole kernel check of its nra certificate by CPU time in a fresh process
# (<out>-profile.csv). AB on even trials, BA on odd; every run is retained.
set -u
A=$1; B=$2; OUT=$3; TRIALS=$4; PROP=${5:-}
CPU=${HEXR_CPUS%%,*}
for f in "$OUT-replay.csv" "$OUT-corpus.csv" "$OUT-profile.csv"; do
  [ -e "$f" ] && { echo "run_pairs.sh: $f exists" >&2; exit 1; }
done
echo "trial,order,arm,case,decl,ns" > "$OUT-replay.csv"
echo "trial,order,arm,case,ns" > "$OUT-corpus.csv"
echo "trial,order,arm,line" > "$OUT-profile.csv"
runarm() { # trial order arm dir
  (cd "$4" && lake env taskset -c "$CPU" .lake/build/bin/hexcoverings_replay_time "$1" "$2" "$3") \
    >> "$OUT-replay.csv" 2>> "$OUT-replay.csv.err" || echo "FAILED replay trial $1 arm $3" >> "$OUT-replay.csv.err"
  (cd "$4" && lake env taskset -c "$CPU" .lake/build/bin/hexcoverings_corpus_kernel "$1" "$2" "$3") \
    >> "$OUT-corpus.csv" 2>> "$OUT-corpus.csv.err" || echo "FAILED corpus trial $1 arm $3" >> "$OUT-corpus.csv.err"
  if [ -n "$PROP" ]; then
    (cd "$4" && ONLY=0 CPUTIME=1 LEAN_NUM_THREADS=1 lake env taskset -c "$CPU" \
      .lake/build/bin/hexcoverings_replay_profile "$PROP") 2>> "$OUT-profile.csv.err" |
      sed "s/^/$1,$2,$3,/" >> "$OUT-profile.csv"
  fi
}
for ((t = 0; t < TRIALS; t++)); do
  if ((t % 2 == 0)); then runarm $t AB A "$A"; runarm $t AB B "$B"
  else runarm $t BA B "$B"; runarm $t BA A "$A"; fi
done
