# Gauss pivots in virtual substitution

A Gauss pivot is an equation `b*x + c = 0` in the eliminated variable `x`, with
`b` a nonzero integer, that is a top-level conjunct of the matrix. The pivot
eliminates `x` at any degree by substituting `x := -c/b`
([SPEC](../HexVirtualSubst/SPEC/hex-virtual-subst.md#gauss-pivots)). This report
measures what the pivot adds on the real-arithmetic corpora and what it costs
per goal.

## Coverage

`scripts/bench/virtual_subst_coverage.py run` reifies every QF_NRA instance of
the coverings sweep (`coverings_sweep.instances`: the coverings, MetiTarski,
hycomp, zankl and kissing families, 343 instances). It then runs the kernel
eliminator on each case of each instance. The run uses `--timeout 400 --jobs 6`
and the native eliminator.

Each analysis records the outcome of the reified quantifier order (`base`, what
`virtual_subst` runs). It also records `smallest`, which reorders a block of
like quantifiers to eliminate the coordinate of least degree first.

- An instance is decided when every case closes (unsat) or a case closes false
  (sat).
- `+ rcf` also counts a residual with one binder left and maximum exponent at
  most 1024, the case the tactic hands to `rcf`. That count is optimistic: it
  does not run `rcf`.
- The reference verdict is the SMT-LIB `status` or the corpus verdict.

On the 250 instances that both runs analysed completely (68 unsat, 182 sat),
the before run was origin/main at 318e0d5bc and the after run is this change:

| strategy | unsat before | unsat after | sat before | sat after |
|---|---|---|---|---|
| base | 46 | 46 | 141 | 141 |
| base + rcf | 57 | 58 | 169 | 169 |
| smallest | 49 | 52 | 143 | 142 |
| smallest + rcf | 60 | 63 | 172 | 172 |

The gains:

- **base + rcf** gains `zankl/gen-17`. Its pivot leaves one binder at degree
  3, which `rcf` takes.
- **smallest** gains three `hycomp/etcs_braking` encodings. In the reified
  order, the equation that would serve as a pivot is not linear in the
  innermost variable.
- **smallest** loses the sat `circle-parabola-model`. Substituting the
  parabola into the circle leaves one binder at degree 4, so the instance moves
  from closed to `+ rcf`. It is still decided by smallest + rcf.

The before run could not complete 14 further instances in 400 s, and the after
run completes them. In two of them, `hycomp/simple_ballistics_reach.01`
(`seq_lazy_global_0` and `seq_lazy_linear_enc_global_0`, both unsat), the
reified order timed out before and now closes every case with no `rcf` step.

So the tactic's own order decides 3 more unsat instances: `gen-17` through
`rcf`, and the two ballistics instances outright. Reordering within a block
toward a pivot variable would add the three `etcs_braking` instances.

No closed answer disagrees with the reference verdict in either run.
29 instances remain incomplete after the change (43 before), and 50 fold to a
constant during reification.

## Per-goal cost

`scripts/bench/virtual_subst_gauss.py` elaborates each goal in both trees,
three copies per file, with `lake env lean --setup` on the
`HexVirtualSubstTests` setup. The runs:

- use one leased CPU, with `AB` and `BA` order alternating over 6 trials;
- record 36 runs with no failures;
- took place with a load average between 53 and 93 on the shared host.

Times are per file of three copies. The deltas are medians of paired `B − A`.

| goal | metric | before | after | paired delta |
|---|---|---|---|---|
| `Identity`: `x = a + b → x² − 2ax + a² = b²` | tactic | 1.495 s | 1.530 s | +0.010 s |
| | kernel | 0.435 s | 0.403 s | −0.066 s |
| `Chain`: `x = 1 → y = 2x → z = x + y → z ≥ 3` | tactic | 1.560 s | 1.390 s | −0.110 s |
| | kernel | 0.498 s | 0.374 s | −0.098 s |
| `AmGm`: `x² + y² ≥ 2xy`, no pivot | tactic | 0.889 s | 0.933 s | +0.021 s |
| | kernel | 0.184 s | 0.184 s | −0.003 s |

Goals with a pivot replay faster in the kernel: one substitution replaces the
quadratic test points. Looking for a pivot where there is none costs nothing
measurable. Wall time, dominated by the import, moves by less than its spread.

The raw records are in `~/.local/state/hex/proof-probes/vs-gauss-20261213-final.jsonl`
on the measurement host.
