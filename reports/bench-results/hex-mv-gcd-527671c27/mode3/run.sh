#!/bin/bash
# Mode-3 record: every fixed-budget registration of hexmvgcd_bench (both sizes, route-1 arms and their
# operation-bound arms), one leased core.
# Usage: TREE=<built tree> run.sh, inside a job holding one leased CPU in $HEXR_CPUS.
set -u
cd "$TREE"
out="$TREE"/out/s4; rm -rf $out; mkdir -p $out/bin
cp .lake/build/bin/hexmvgcd_bench $out/bin/
G=$out/bin/hexmvgcd_bench; T="taskset -c $HEXR_CPUS"
echo "head=$(git rev-parse HEAD) cpus=$HEXR_CPUS start=$(date -u +%FT%TZ) load=$(cut -d' ' -f1-3 /proc/loadavg)" > $out/meta.txt
p=Hex.MvGcdBench; m=$p.Matrix; names=""
for e in ContentInFixed PrimPartInFixed GcdFixed CofactorsFixed IsCoprimeFixed GcdListFixed LcmFixed SqfDecompFixed \
         RadicalFixed IsSquarefreeFixed ContentIn6 PrimPartIn6 Gcd6 Cofactors6 IsCoprime6 GcdList6 Lcm6 SqfDecomp6 \
         Radical6 IsSquarefree6 Swell3 Swell5; do names="$names $p.run$e"; done
for e in DenseGcd4d5 DenseGcd5d5 SparseStress5d16 SparseStress5d64 SparseStress8d16 SparseStress12d16 \
         RationalGcd4d5 RationalGcd5d5 Squarefree3m1to3 Squarefree3m1to5 \
         RouteDense2 RouteDense2Ref RouteDense4 RouteDense4Ref RouteDense6 RouteDense6Ref DenseCoprime8 DenseCoprime8Ref \
         DenseCoprime8Eval DenseCoprime8Prepass DenseCoprime8Proposal DenseCoprime8Check \
         RouteSparse2 RouteSparse2Ref RouteSparse4 RouteSparse4Ref RouteSparse6 RouteSparse6Ref SparseCoprime8 SparseCoprime8Ref \
         SparseCoprime8Eval SparseCoprime8Prepass SparseCoprime8Proposal SparseCoprime8Check \
         RouteSparse8d32 RouteSparse8d32Ref; do names="$names $m.run$e"; done
$T $G run $names --export-file $out/mode3.json > $out/mode3.txt 2>&1
echo "mode3 exit $? end $(date -u +%FT%TZ) load=$(cut -d' ' -f1-3 /proc/loadavg)" >> $out/meta.txt
