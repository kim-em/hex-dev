# KernelRefutations experiment: computable vs noncomputable certificate defs, 6 vs 8 cases.
set -o pipefail
export LAKE_ARTIFACT_CACHE=false
M=conformance/HexCoverings/KernelRefutations.lean
O=/var/tmp/w22e-4p/kref; mkdir -p $O
lake build HexCoverings hexcoverings_emit_fixtures HexCoverings.KernelRefutations > $O/prebuild.log 2>&1 || { echo PREBUILD-FAIL; tail -30 $O/prebuild.log; exit 1; }
cp $M $O/base6.lean
.lake/build/bin/hexcoverings_emit_fixtures lean-refutations constant-false random3-7 random2-7 random2-3 random2-0 nullified-plane quintic-line quintic-squares > $O/c8.lean || { echo EMIT8-FAIL; exit 1; }
nc() { sed -e 's/^def rformula/noncomputable def rformula/' -e 's/^def refutation/noncomputable def refutation/' $1 > $2; }
nc $O/base6.lean $O/n6.lean; nc $O/c8.lean $O/n8.lean
cmp -s $O/base6.lean <(.lake/build/bin/hexcoverings_emit_fixtures lean-refutations constant-false random3-7 random2-7 random2-3 random2-0 nullified-plane) && echo BASE6-REGEN-SAME
for arm in "$@"; do
  cp $O/$arm.lean $M
  s=$(date +%s.%N)
  lake build HexCoverings.KernelRefutations > $O/$arm.log 2>&1; st=$?
  e=$(date +%s.%N)
  echo "arm=$arm exit=$st secs=$(echo "$e - $s" | bc)" | tee -a $O/times.txt
done
cp $O/base6.lean $M
