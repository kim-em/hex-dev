#!/bin/bash
# Regenerate every fixture whose emitter imports HexMvPoly.Kernel and compare it
# byte-for-byte with the committed file. Usage: fxcheck.sh OUT_DIR
set -u
out=$(realpath -m "$1"); mkdir -p $out
pairs="hexgroebner_emit_fixtures:conformance-fixtures/HexGroebner/matrix.jsonl
hexgroebner_emit_division:conformance-fixtures/HexGroebner/division.jsonl
hexgroebner_emit_f4:conformance-fixtures/HexGroebner/f4.jsonl
hexgroebner_emit_extension:conformance-fixtures/HexGroebner/extension.jsonl
hexcoverings_emit_fixtures:conformance-fixtures/HexCoverings/search.jsonl
hexvirtualsubst_emit_fixtures:conformance-fixtures/HexVirtualSubst/elim.jsonl
hexcad_emit_fixtures:conformance-fixtures/HexCAD/qe.jsonl
hexkronecker_emit_fixtures:conformance-fixtures/HexKronecker/identities.jsonl
hexpolydet_emit_fixtures:conformance-fixtures/HexPolyDet/det.jsonl
hexmvpoly_emit_fixtures:conformance-fixtures/HexMvPoly/mvpoly.jsonl
hexdeterminantalideal_emit_fixtures:conformance-fixtures/HexDeterminantalIdeal/detideal.jsonl
hexmvhensel_emit_fixtures:conformance-fixtures/HexMvHensel/mvhensel.jsonl
hexmvfactor_emit_fixtures:conformance-fixtures/HexMvFactor/mvfactor.jsonl
hexrealformula_emit_fixtures:conformance-fixtures/HexRealFormula/formula.jsonl"
exes=$(echo "$pairs" | cut -d: -f1 | sort -u | tr '\n' ' ')
echo "head=$(git rev-parse HEAD) start=$(date -u +%FT%TZ)" | tee $out/summary.txt
lake build $exes > $out/build.log 2>&1 || { echo "BUILD FAILED"; tail -40 $out/build.log; exit 1; }
fail=0
for p in $pairs; do
  e=${p%%:*}; f=${p#*:}; n=$(basename $f .jsonl)-$e
  if ! .lake/build/bin/$e > $out/$n.fresh 2> $out/$n.err; then echo "EXIT-NONZERO $e" | tee -a $out/summary.txt; fail=1; continue; fi
  if cmp -s $f $out/$n.fresh; then r=IDENTICAL; else r=DIFFERS; fail=1; diff -u $f $out/$n.fresh > $out/$n.diff; fi
  echo "$r $e $f lines=$(wc -l < $f) sha256=$(sha256sum < $out/$n.fresh | cut -c1-16)" | tee -a $out/summary.txt
done
for mode in models refutations; do
  m=conformance/HexCoverings/Kernel${mode^}.lean
  names=$(sed -n "s/^\`hexcoverings_emit_fixtures lean-$mode \(.*\)\`.*/\1/p" $m)
  .lake/build/bin/hexcoverings_emit_fixtures lean-$mode $names > $out/Kernel-$mode.fresh
  if [ -n "$names" ] && cmp -s $m $out/Kernel-$mode.fresh; then r=IDENTICAL; else r=DIFFERS; fail=1; fi
  echo "$r hexcoverings_emit_fixtures lean-$mode $m" | tee -a $out/summary.txt
done
echo "end=$(date -u +%FT%TZ) fail=$fail" | tee -a $out/summary.txt
exit $fail
