#!/usr/bin/env bash
# Profile the compile of the export modules in two trees, AB then BA, on the leased CPU.
# Usage: prof.sh <tree A> <tree B> <out dir>
set -u
A=$1; B=$2; OUT=$3; CPU=${HEXR_CPUS%%,*}
mkdir -p "$OUT"
FILES="HexCoverings/RefuteExport.lean HexCoverings/CoveringExport.lean HexCoverings/Solve.lean HexCAD/Cert.lean HexCAD/QE.lean"
one() { # trial arm dir
  for f in $FILES; do
    T=$(mktemp -d /var/tmp/w22e-prof-XXXX)
    tag=$(echo "$f" | tr '/.' '__')
    (cd "$3" && TMPDIR=$T /usr/bin/time -f "%e s %M KB" taskset -c "$CPU" lake env lean -Dprofiler=true -Dprofiler.threshold=2000 "$f" -o "$T/x.olean") \
      > "$OUT/$1-$2-$tag.txt" 2>&1
    rm -rf "$T"
  done
}
one 0 A "$A"; one 0 B "$B"; one 1 B "$B"; one 1 A "$A"
