# Proof examples and paired measurements

The `libraries.yml` `proof_probes` field identifies build-only proof sources.
A few representative files built on every PR satisfy Phase 4. A larger suite
is retained only when its SPEC names a choice or independent measured contract
that paired fresh-module evidence can affect. Absolute timing ladders inherited
from the generic proof-track contract do not by themselves name such a choice.
Ordinary correctness tests remain in library and conformance targets.

| Declared root | Evidence | Lean files | Decision or correctness coverage |
| --- | --- | ---: | --- |
| `bench/HexRationalFn/ProofProbe` | CI examples | 3 | accepted literal Bezout replay and a corrupted identity. No paired measurement selects an algorithm, representation or policy. |
| `bench/HexRealFormulaTheory/ProofProbe` | CI examples | 3 | parameterized reification and quantifier alternation. No paired measurement selects an algorithm, representation or policy. |
| `bench/HexCoveringsTheory/ProofProbe` | CI examples | 1 | `nra` on universal goals, a goal with local hypotheses, a goal involving a polynomial nullified over a cell, and existential goals with irrational models. No paired measurement selects an algorithm, representation or policy. |
| `bench/HexCADTheory/ProofProbe` | CI examples | 1 | `cad` on an alternating sentence, a quantifier elimination with a free parameter under each projection operator, a polynomial nullified over a cell, a sample coordinate of degree five and a sentence with two existential coordinates. No paired measurement selects an algorithm, representation or policy. |
| `bench/HexVirtualSubstTheory/ProofProbe` | CI examples | 15 | CI builds `Examples.lean`: `virtual_subst` on SPEC examples 1–3 by reflection, example 3 by certificate and example 1 by refutation, the closed cubic of example 4 handed to `rcf`, Gauss pivots that leave a binder vacuous, selected hypotheses and a free real parameter. The 14 files under `Routes/` are manual probes (`ci: none`) used by the [precompile](../reports/20261211-virtual-subst-precompile.md) and [biconditional](../reports/20261211-virtual-subst-iff.md) reports. The SPEC sets no ongoing paired-measurement requirement for this root. |
| `bench/HexRealTactic/ProofProbe` | CI examples | 1 | `rcf` through dispatch on a goal for each method it reaches first, a goal with local hypotheses, purified division and square root, a linear substitution, a universal conjunction and a goal over `ℚ`. The dispatch order is selected by the paired runs of `scripts/bench/real_tactic_dispatch.py`, retained in `reports/data` (HexRealTactic SPEC § Dispatch order); the probe carries no measurement. |
| `bench/HexRealCoefficients/ProofProbe` | CI examples | 1 | `rcf` with closed real coefficients: a rational power and a nested square root as algebraic coefficients, a guarded divisor `√2`, and existential, bounded and universal goals over the registered `π`. No paired measurement selects an algorithm, representation or policy. |
| `bench/HexPermGroupTheory/ProofProbe` | CI examples | 1 | One kernel replay/tactic example; no timing harness. |
| `bench/HexGraphIso/ProofProbe` | CI examples | 5 | positive/negative dense and ordered-colour replay. No paired measurement selects an algorithm, representation or policy. |
| `bench/HexGraphIso/SparseProofProbe` | CI examples | 5 | positive/negative sparse and ordered-colour replay. No paired measurement selects an algorithm, representation or policy. |
| `bench/HexGraphIsoTheory/ProofProbe` | CI examples | 3 | positive and negative Mathlib graph replay. No paired measurement selects an algorithm, representation or policy. |
| `bench/HexRealClosureTheory/ProofProbe` | CI examples | 1 | `KernelReplay.assemble` on a true closed claim, whose returned proof is added as a theorem, a false claim and a blocked term without missing evidence; `KernelReplay.FiniteData.reconstruct` rejecting an unsaturated discovery, against a saturated control (its accepted path has no caller). The generators belong to the deferred automatic kernel-proof generation contract (#11889); no paired measurement selects an algorithm, representation or policy. |
| [`bench/HexPrimality/ProofProbe`](../HexPrimality/SPEC/hex-primality.md) | Paired decision | 225 | Stage-2/construction policy and certificate replay alternatives; HexPrimality SPEC §construction and caller resources. |
| `bench/HexIntFactor/ProofProbe` | CI examples | 4 | small and ten-node factor-certificate replay and primality exhaustion. No paired measurement selects an algorithm, representation or policy. |
| `bench/HexMvPolyTheory/ProofProbe` | CI examples | 1 | ordinary kernel polynomial cancellation, powers and coefficient lookup. No paired measurement selects an algorithm, representation or policy. |
| `bench/HexRowReduceTheory/ProofProbe` | CI examples | 6 | inverse results, product equalities, singularity, unique/affine solutions and inconsistency. No paired measurement selects an algorithm, representation or policy. |
| [`bench/HexCharPolyTheory/ProofProbe`](../HexCharPolyTheory/SPEC/hex-char-poly-theory.md) | Paired decision | 4 | Packed versus original/scalar kernel targets guide certificate optimization; SPEC §Kernel certificate and measurements and SPEC/matrix-tactics §The bar against Mathlib. |
| `bench/HexMinPolyTheory/ProofProbe` | CI examples | 4 | cyclic, repeated-block, nilpotent and rational minimal polynomials. No paired measurement selects an algorithm, representation or policy. |
| [`bench/HexBareissTheory/ProofProbe`](../HexBareissTheory/SPEC/hex-bareiss-theory.md) | Paired decision | 21 | Independent numeric determinant measured contract against eval_det; SPEC §Comparator and SPEC/matrix-tactics §The bar against Mathlib. |
| `bench/HexDeterminantalIdealTheory/ProofProbe` | CI examples | 3 | full and deficient rank loci. No paired measurement selects an algorithm, representation or policy. |
| `bench/HexRankTheory/ProofProbe` | CI examples | 6 | full and deficient integer ranks and rational, quadratic and number-field carriers. No paired measurement selects an algorithm, representation or policy. |
| `bench/HexGenericRankTheory/ProofProbe` | CI examples | 4 | generic rank, discharged hypotheses, residual side goals and finite characteristic. No paired measurement selects an algorithm, representation or policy. |
| `bench/HexPolyDetTheory/ProofProbe` | CI examples | 7 | numeric, symbolic and quotient equalities plus numeric and symbolic result production, and the original quadratic/rank-one regressions. No paired measurement selects an algorithm, representation or policy. |
| `bench/HexHermiteTheory/ProofProbe` | CI examples | 4 | tall and empty kernel bases, membership and nonmembership. No paired measurement selects an algorithm, representation or policy. |
| `bench/HexSmithTheory/ProofProbe` | CI examples | 4 | chain, deficient, rectangular and empty quotient presentations. No paired measurement selects an algorithm, representation or policy. |
| `bench/HexBerlekampTheory/ProofProbe` | CI examples | 3 | factorization, irreducibility and repeated factors. No paired measurement selects an algorithm, representation or policy. |
| [`bench/HexPrimalityTheory/ProofProbe`](../HexPrimalityTheory/SPEC/hex-primality-theory.md) | Paired decision | 27 | Same-input trial/certificate crossover selects the norm_num threshold; bridge SPEC §Default and opt-in `norm_num`. |
| [`bench/HexECPPTheory/ProofProbe`](../HexECPPTheory/SPEC/hex-ecpp-theory.md) | Paired decision | 20 | Replay/parser policy defaults and admitted endpoint sizes; SPEC §Conformance and evidence. |
| `bench/HexBerlekampZassenhausTheory/ProofProbe` | CI examples | 4 | factorization, irreducibility, repeated factors and literal replay. No paired measurement selects an algorithm, representation or policy. |
| `bench/HexRealRootsTheory/ProofProbe` | CI examples | 3 | natural and refined isolation plus real-closed replay. No paired measurement selects an algorithm, representation or policy. |
| `bench/HexSignDetTheory/ProofProbe` | CI examples | 5 | Five representative replay/sign/completion/re-encoding/nested examples; diagnostics outside the root. |
| `bench/HexRCF/ProofProbe` | CI examples | 4 | quadratic positivity, an existential witness, supplied literal replay and registered real constants. No paired measurement selects an algorithm, representation or policy. |
| `bench/HexRCF/ProofProbe/Supplied` | Focused paired diagnostic | 2 | Manual `HexRCFProofProbeMeasurements` target: matched octic probes diagnose reconstruction versus imported reuse of the same supplied irreducibility proof, per the [RCF SPEC](../HexRCF/SPEC/hex-rcf.md). No general algorithm or scaling claim. |

The shared `scripts/bench/fresh_module_sweep.py` runner remains for the
primality policy, numeric determinant and Kronecker decisions, and the focused
RCF supplied-proof construction diagnostic. Its tests and
build-only/Mathlib import lints remain useful. ECPP's endpoint experiments and
characteristic-polynomial comparisons use their existing focused drivers.
The generic sweep drivers, generation grids, import-only controls, raw results
and proof-only headline reports of the reduced roots are removed. The
sign-determination archived sources and completed samples remain as specified
by its evidence contract. No replacement harness or CI job is needed.

CPU leasing lives in `scripts/bench/cpu_lease.py`; compiled measurement drivers
use it independently of proof probes. Phase state and computational LeanBench
contracts are unchanged.
