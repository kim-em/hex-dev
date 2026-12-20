Paired A/B of screening Brown's modular gcd images by exact division and
route-1 cofactor probes, with a Euclidean univariate leaf. A is 02da82ea2
and B is b8e6148d2, which is A plus this change. Both are built on
hex-build, and every arm runs on one leased core of that host.

gcd/ and factor/ hold the HexMvGcd and HexMvFactor benches, run adjacently
in the order AB then BA (run.sh). All result hashes agree. The HexMvGcd
geomean B/A is 0.978. runDenseGcd5d5 is 0.322, and with the PRS leaf kept
it is about 0.73, so most of that gain comes from the Euclidean leaf.
runRationalGcd5d5 is 1.059 in both orders, even though none of the
changed code runs there: after the rational lift, both integer dispatches
end at the one-step remainder prepass, before Brown. The HexMvFactor geomean is 1.003.

repro15/ holds the zankl matrix-1-all-15 Collins member from
Repro15.lean, as `Hex.Coverings.Poly.factors`, measured as wall time for the
whole `lean` run with a 300 s cap and arms in the order A B B A. A hits the
cap both times, and B finishes in 130.4 s and 131.3 s. In an earlier
900 s-cap pair, A timed out both times as well.

final/ repeats the three Matrix gcd benches and Repro15 against the committed
code (09eb32318, whose Euclidean leaf ticks once per division step), with A
unchanged, in the order AB then BA (run.sh). All result hashes agree.
runDenseGcd5d5 is 0.327, runRationalGcd5d5 1.059 and runSparseStress12d16
1.040. On Repro15, A hits the 300 s cap twice and B finishes in 134.5 s and
132.9 s.
