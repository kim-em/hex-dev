Paired nra coverings sweep: each instance's proposition elaborated by
`hexcoverings_sweep` from the A tree (40bdb4690) and the B tree
(24e162b1e), adjacent arms, AB then BA, each pair pinned to one CPU chosen
by scripts/bench/idle_core.py, 8 pairs at a time, 600 s cap. Both trees use
one package set (identical manifests); each arm loads its own binary and its
own tree's build/lib. elab_ns is the elaboration time, which contains every
factorization.

Every outcome agrees between arms. The host was heavily loaded throughout
(load average about 150 to 200), and the same instance and arm varied by 3x
to 10x between the two orders; repeat-two.jsonl reruns the two instances
with the largest B/A ratio, and there the slower arm is whichever ran first
(zankl/matrix-1-all-54: A 38.0 s then B 9.6 s, B 64.9 s then A 12.7 s).
The sweep resolves no difference at the 10% level: median B/A is 1.07 in
both orders.
