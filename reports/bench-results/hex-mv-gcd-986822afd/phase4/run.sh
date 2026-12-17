#!/bin/bash
# Phase-4 scientific runs for hex-mv-gcd and hex-mv-hensel on one leased CPU.
set -u
# Usage: run.sh OUT_DIR from a tree with both bench executables built; HEXR_CPUS names the leased CPU.
out=$(realpath -m "$1"); mkdir -p $out/bin
cp .lake/build/bin/hexmvgcd_bench .lake/build/bin/hexmvhensel_bench $out/bin/
G=$out/bin/hexmvgcd_bench; H=$out/bin/hexmvhensel_bench
T="taskset -c $HEXR_CPUS"
log() { echo "$1 exit $2 $(date -u +%FT%TZ) load=$(cut -d' ' -f1-3 /proc/loadavg)" >> $out/meta.txt; }
echo "head=$(git rev-parse HEAD) cpus=$HEXR_CPUS start=$(date -u +%FT%TZ) load=$(cut -d' ' -f1-3 /proc/loadavg) flint=$(python3 -c 'import flint;print(flint.__version__)' 2>&1) singular=$(command -v Singular >/dev/null && echo found)" > $out/meta.txt
p=Hex.MvGcdBench
$T $G run $p.runMonoContent $p.runContent $p.runPrimPart $p.runScalarContent $p.runPolyNormalize \
  $p.runPolyIsUnit $p.runToUnivariate $p.runCofactor --outer-trials 3 \
  --export-file $out/gcd-parametric.json > $out/gcd-parametric.txt 2>&1; log gcd-parametric $?
$T $G run \
  $p.runContentInFixed $p.runPrimPartInFixed $p.runGcdFixed $p.runCofactorsFixed $p.runIsCoprimeFixed $p.runGcdListFixed $p.runLcmFixed $p.runSqfDecompFixed $p.runRadicalFixed $p.runIsSquarefreeFixed $p.runContentIn6 $p.runPrimPartIn6 $p.runGcd6 $p.runCofactors6 $p.runIsCoprime6 $p.runGcdList6 $p.runLcm6 $p.runSqfDecomp6 $p.runRadical6 $p.runIsSquarefree6 $p.runSwell3 $p.runSwell5 \
  $p.Matrix.runDenseGcd4d5 $p.Matrix.runDenseGcd5d5 $p.Matrix.runSparseStress5d16 $p.Matrix.runSparseStress5d64 $p.Matrix.runSparseStress8d16 $p.Matrix.runSparseStress12d16 $p.Matrix.runRationalGcd4d5 $p.Matrix.runRationalGcd5d5 $p.Matrix.runSquarefree3m1to3 $p.Matrix.runSquarefree3m1to5 $p.Matrix.runRouteDense2 $p.Matrix.runRouteDense2Ref $p.Matrix.runRouteDense4 $p.Matrix.runRouteDense4Ref $p.Matrix.runRouteDense6 $p.Matrix.runRouteDense6Ref $p.Matrix.runDenseCoprime8 $p.Matrix.runDenseCoprime8Ref $p.Matrix.runDenseCoprime8Eval $p.Matrix.runDenseCoprime8Prepass $p.Matrix.runDenseCoprime8Proposal $p.Matrix.runDenseCoprime8Check $p.Matrix.runRouteSparse2 $p.Matrix.runRouteSparse2Ref $p.Matrix.runRouteSparse4 $p.Matrix.runRouteSparse4Ref $p.Matrix.runRouteSparse6 $p.Matrix.runRouteSparse6Ref $p.Matrix.runSparseCoprime8 $p.Matrix.runSparseCoprime8Ref $p.Matrix.runSparseCoprime8Eval $p.Matrix.runSparseCoprime8Prepass $p.Matrix.runSparseCoprime8Proposal $p.Matrix.runSparseCoprime8Check $p.Matrix.runRouteSparse8d32 $p.Matrix.runRouteSparse8d32Ref \
  --export-file $out/gcd-mode3.json > $out/gcd-mode3.txt 2>&1; log gcd-mode3 $?
c=$p.ComparatorCases
for e in CoprimeDense2 CoprimeSparse8 CoprimeRouteDense8 CoprimeRouteSparse8 Dense3d5 Dense4d5 Sparse5d4 Sparse5d16 \
         Swell3 Swell5 Rational3d5 Rational4d5 Squarefree2m1 Squarefree4m7 Cofactor16 Cofactor64; do
  $T $G compare $c.runLean$e $c.runFlint$e $c.runSingular$e --export-file $out/cmp-$e.json > $out/cmp-$e.txt 2>&1; log cmp-$e $?
done
for e in CoprimeRouteDense8 CoprimeRouteSparse8; do
  $T $G compare $c.runSingular$e $c.runFlint$e $c.runLean$e --export-file $out/cmp-$e-rev.json > $out/cmp-$e-rev.txt 2>&1; log cmp-$e-rev $?
done
for e in 2e2m21 3e2m21 3e2m3 3e1m123 4e1m21 4e2m21; do
  $T $G compare $p.runRepeatedGcd$e $p.runFlintRepeatedGcd$e --export-file $out/cmp-repeated-$e.json > $out/cmp-repeated-$e.txt 2>&1; log cmp-repeated-$e $?
done
$T $G run $p.Flint.runFlintMpolyOverhead $p.Singular.runOverhead --export-file $out/gcd-overhead.json > $out/gcd-overhead.txt 2>&1; log gcd-overhead $?
q=Hex.MvHenselBench
$T $H run $q.runMainDegree $q.runCoefficientSize --outer-trials 3 --export-file $out/hensel-parametric.json > $out/hensel-parametric.txt 2>&1; log hensel-parametric $?
$T $H run --filter $q --export-file $out/hensel-all.json > $out/hensel-all.txt 2>&1; log hensel-all $?
echo "end $(date -u +%FT%TZ)" >> $out/meta.txt
rm -rf $out/bin
