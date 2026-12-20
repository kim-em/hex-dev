# Restricted elimination sets for equational constraints

A top-level equation `p = 0` that cannot vanish identically in the eliminated
variable restricts the elimination set to the guarded finite roots of `p`
(`Kernel.elimSet`; [SPEC](../HexVirtualSubst/SPEC/hex-virtual-subst.md#equational-constraints)).
The restricted set leaves out `−∞`, every `+ ε` point and the boundaries of the
other atoms. This report measures what the restricted set changes end to end,
against #11306 (`final`, its head 246ceb3da).

## End-to-end coverage

`scripts/bench/virtual_subst_coverage.py e2e` was run over the 343 instances of
the coverings sweep, with the same classification as
[the reorder report](20261214-virtual-subst-reorder.md). The run used four
instances at a time and a 900 s timeout. The restricted set decides none of
the 53 instances that `final` leaves undecided. Over the 291 instances with cases in
both runs:

| checkout | unsat decided (of 83) | sat decided (of 208) |
|---|---|---|
| `final` | 66 | 172 |
| `eq` (this change) | 66 | 172 |

No instance is gained or lost, and every case has the same outcome. No
instance timed out in either run.

The restricted set changes the decline of eight `kissing` instances, all of
which remain undecided:

- **One more binder.** Six instances eliminate one more binder before they
  decline. On `kissing_2_3` and `kissing_3_3`, the step that declined on
  `termBudget` now succeeds, and the next step declines on degree. On
  `kissing_2_4`, `kissing_3_4`, `kissing_2_5` and `kissing_2_6`, the decline
  stays on degree, one binder later.
- **Size declines.** `kissing_4_4` and `kissing_3_5` decline with the same
  residual prefix as before, but on `termBudget` where they used to decline on
  degree. A substitution that the restricted set makes smaller now proceeds far
  enough to exceed `maxTerms`.

## Cost

The full run ran on the shared host at load averages of up to about 850 on 192 CPUs.
Its wall times differ from `final` by a median of +0.7 s per instance. The
largest differences were on `hycomp` and `zankl`. Adjacent reruns of the
largest ones, with both checkouts running concurrently and one instance at a
time each, put them within a few percent:

| instance | `final` | `eq` |
|---|---|---|
| `zankl/matrix-1-all-39` | 68 s | 69 s |
| `zankl/matrix-2-all-25` | 91 s | 94 s |
| `zankl/matrix-2-all-11` | 81 s | 80 s |
| `hycomp/etcs_braking_2.01.seq_lazy_linear_enc_lemmas_global_0` | 30 s | 31 s |
| `hycomp/etcs_braking_2.01.qfree_global_0` | 210 s | 214 s |
| `hycomp/etcs_braking_2.01.redlog_global_0` | 345 s | 327 s |
| `kissing/kissing_4_4` | 13 s | 34 s |

The one real slowdown is `kissing_4_4`, which now builds output up to
`maxTerms` before it declines. A third arm ran this change with the ranking's size bound ignoring equations.
It took 37 s on `kissing_4_4`, so the slowdown comes from the restricted
elimination itself and not from the ranking.

`Kernel.pointBound` counts at most two quadratic roots and one linear root
for a restricted set, from the shape of the equation's coefficients. It does
not build root points, whose discriminants can be large.
