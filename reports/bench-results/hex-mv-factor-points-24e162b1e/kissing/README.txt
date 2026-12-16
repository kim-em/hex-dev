Irreducible kissing_2_5 polynomials (17 of them, 22 to 192 terms, from the
nra coverings sweep) factored by `factor?` in a standalone driver, one
process per polynomial pinned with `taskset` to a CPU chosen by
scripts/bench/idle_core.py.

pairs.txt: adjacent A/B runs, AB then BA, on one CPU. A is 40bdb4690 with
the powNat fix (a4d478e37) applied; B is 24e162b1e without it, so the
comparison favours A. Times are wall milliseconds for one factorization.

B-all.txt: B on all 17 polynomials, one run each, run concurrently on
separate CPUs.
