# HexRank and HexRankTheory Phase 6 findings

Source commit `b04021903`. [Phase 6 criteria](../../PLAN/Phase6.md)

## Required

### 1. Echelon correspondence

**Resolved by #11548.** `RankCert.decomposition` turns a checked certificate and a lower triangular transform of its pivot rows into `Echelon.Decomposition`, and `RankCert.decomposition_pivot_card` counts its pivots. `exists_decomposition` gives a decomposition of every matrix over a domain from the producer's pivots, and `exists_decomposition_of_checkRank` gives one with `c.rank` pivots for a checked certificate. `exists_rankCert_of_decomposition` is the reverse direction. [Forward adapter](../../HexRankTheory/Decomposition.lean#L274) · [Producer decomposition](../../HexRankTheory/Echelon.lean#L522) · [Reverse direction](../../HexRankTheory/Decomposition.lean#L295) · [Companion SPEC](../../HexRankTheory/SPEC/hex-rank-theory.md#L364)

### 2. Canonical certificate normalization

**Resolved by #11548.** With an exact quotient over a nontrivial commutative ring, `rankCertWith_denom` and `rankCertWith_adj` prove `denom = det B` and `adj = adjugate B` under the matrix equivalence. Every leading block of the producer's pivot block is nonsingular (`det_selectedSubmatrix_lead_ne_zero`), so the second pass over `[B | 1]` picks its pivot rows in the order `0, 1, …` (`augment_profile`). The producer and certificate docstrings now state the exact values. [Exact values](../../HexRankTheory/Echelon.lean#L546) · [Second-pass order](../../HexRankTheory/Echelon.lean#L341) · [Leading blocks](../../HexRankTheory/Echelon.lean#L508) · [Producer contract](../../HexRank/Produce.lean#L82)

### 3. Superseded scalar lookup

**Resolved.** `RankWitness.nthInt` and `Rank.nthInt_eq_getD` are absent from the source and compiled inventory. Block extraction uses the single-pass `pickCols` scan, and the kernel comment and SPEC state the cost of an indexed list read. [Kernel comment](../../HexRank/Kernel.lean#L93) · [Block extraction](../../HexRank/Kernel.lean#L296) · [Rank SPEC](../../HexRank/SPEC/hex-rank.md#L855)

### 4. Checker, producer and profile contracts

**Resolved.**

- `checkRank` tests the three identities. Over a domain these imply nonsingularity and distinct selections. The SPEC gives a passing repeated-column example over `ℚ[x,y]/(x²,y²)` and qualifies the inverse interpretation over the fraction field. It assigns both certificate fields to the second pass and states the exact-quotient and nontriviality conditions. The `adjugateOf` docstring also requires nonsingularity. [Checker](../../HexRank/Cert.lean#L86) · [Determinant consequence](../../HexRank/Check.lean#L54) · [Rank SPEC](../../HexRank/SPEC/hex-rank.md#L219) · [Second pass](../../HexRank/SPEC/hex-rank.md#L725) · [Extraction](../../HexRank/Produce.lean#L59)
- `PolyWitness.produce` guarantees a passing check on success and allows either outcome for a reducible defining polynomial. Its semantic companion retains the domain and defining-relation hypotheses. [Producer](../../HexRank/PolyProduce.lean#L171) · [Soundness](../../HexRankTheory/Polynomial.lean#L269)
- `rankProfileWith` specifies row and column membership under the exact-quotient contract over a nontrivial commutative ring. `rankCertWith_rank` states equality of sizes. The structure docs qualify the ordering and echelon properties by producer behavior. The profile predicates describe membership by prefix-rank increases and qualify the fraction-field reading by the domain hypothesis. [Profile producer](../../HexRank/Produce.lean#L31) · [Rank equation](../../HexRank/Produce.lean#L108) · [Reduction structures](../../HexRank/Reduce.lean#L38) · [Profile predicates](../../HexRankTheory/Profile.lean#L31)
- The SPEC and dependency list include `HexPoly` for the polynomial-quotient witness producer. The placement section gives the separate policy for carrier instantiations. [Scope](../../HexRank/SPEC/hex-rank.md#L78) · [Placement](../../HexRank/SPEC/hex-rank.md#L1083) · [Dependency list](../../libraries.yml#L169)

### 5. Private helper documentation

**Resolved.** The polynomial checker documents the list and array accumulator invariants and the alignment of pivot columns and quotient rows. The producer documents the elimination record (input row labels against the swapped, reduced rows), the zero sentinel for inversion, the unit-pivot assumption for augmented inversion, the rational and integral fields of the prepared data, and the unit and checker tests at each modulus. `prepare` rejects nonzero division remainders. [List accumulator](../../HexRank/Polynomial.lean#L87) · [Array accumulator](../../HexRank/Polynomial.lean#L112) · [Buffered lower check](../../HexRank/Polynomial.lean#L202) · [Elimination record](../../HexRank/PolyProduce.lean#L31) · [Inverse](../../HexRank/PolyProduce.lean#L22) · [Augmented inversion](../../HexRank/PolyProduce.lean#L74) · [Exact division](../../HexRank/PolyProduce.lean#L89) · [Prepared data](../../HexRank/PolyProduce.lean#L96) · [Finishing attempt](../../HexRank/PolyProduce.lean#L157)

## Optional

- **Expose checked wrapper results.** Add a law that successful `certifyRankWith` returns `rankCertWith` with a
  passing check, plus a corollary giving `some` under the exact-quotient hypotheses. This lets callers avoid
  unfolding the branch. [HexRank/Produce.lean:97](../../HexRank/Produce.lean#L97) ·
  [HexRankTheory/Cert.lean:320](../../HexRankTheory/Cert.lean#L320)
- **Share the matrix rank proof for modular witnesses.** The integer replay proof derives the same unitriangular
  determinant and cleared row-span rank bounds as `rank_eq_of_modular`. Reuse that theorem after constructing the
  modular product and integral coefficients, with a light import path for the common theorem.
  [HexRankTheory/Kernel.lean:555](../../HexRankTheory/Kernel.lean#L555) ·
  [HexRankTheory/Kernel.lean:636](../../HexRankTheory/Kernel.lean#L636) ·
  [HexRankTheory/Modular.lean:19](../../HexRankTheory/Modular.lean#L19)
- **Share the cleared-column argument.** Move `Inv.col_identity` to the invariant layer and apply it to the
  no-pivot branch in `col_skipped_dependent`. The failed-search lemma supplies precisely the clearing premise.
  [HexRankTheory/Produce.lean:71](../../HexRankTheory/Produce.lean#L71) ·
  [HexRankTheory/Profile.lean:54](../../HexRankTheory/Profile.lean#L54)
- **Use one transport proof.** The fraction-field and general injective-map statements repeat the certificate
  argument. Place the injective-map result before scalar extension and specialize it using
  `IsFractionRing.injective`, preserving the convenient corollaries.
  [HexRankTheory/Extension.lean:34](../../HexRankTheory/Extension.lean#L34) ·
  [HexRankTheory/Modular.lean:53](../../HexRankTheory/Modular.lean#L53)
- **Offer a checked-selection interface.** The downstream integer kernel proves column injectivity using the
  selected determinant. If another caller needs this, expose row and column injectivity from `RankCert.det_ne_zero`
  at the generic domain level and reuse it downstream. [HexRank/Check.lean:54](../../HexRank/Check.lean#L54) ·
  [HexModularMatrix/Kernel.lean:22](../../HexModularMatrix/Kernel.lean#L22)
- **Narrow leaf-module dependencies.** Review `Sound` 's core umbrella import and `NumberFieldTactic` 's companion
  umbrella imports against their actual dependencies. Preserve ordinary umbrella exports, handler registration
  order and `Produce` 's import of the compiler replacement.
  [HexRankTheory/Sound.lean:9](../../HexRankTheory/Sound.lean#L9) ·
  [HexRankTheory/NumberFieldTactic.lean:9](../../HexRankTheory/NumberFieldTactic.lean#L9) ·
  [HexRank/Produce.lean:11](../../HexRank/Produce.lean#L11)
- **Clarify the local heartbeat budget unit.** The number-field SPEC says 20,000 heartbeats and the implementation
  clamps the raw context to 20,000,000. Document the distinction between the user-facing setting and raw context
  units. [HexRankTheory/SPEC/hex-rank-theory.md:640](../../HexRankTheory/SPEC/hex-rank-theory.md#L640) ·
  [HexRankTheory/NumberFieldTactic.lean:44](../../HexRankTheory/NumberFieldTactic.lean#L44)

- **Expose wrapper laws for the checked decomposition.** `RankCert.perm` and `RankCert.transform` are characterized only through the generic `Decomposition.perm_lt` and the four `Decomposition.transform_*` equations. A `RankCert.perm_lt` and a wrapper-level transform equation would give callers direct rewrites; `RowReduce.exists_decomposition` could also expose the producer's pivots in its conclusion. [HexRankTheory/Decomposition.lean:263](../../HexRankTheory/Decomposition.lean#L263) · [HexRankTheory/Echelon.lean:212](../../HexRankTheory/Echelon.lean#L212)

## Automation and representation

| Surface | Review |
| --- | --- |
| Structural normalization | Keep the constructor simp equations for row scaling, scaled addition and coefficient evaluation. They reduce a constructor-headed term without searching for a certificate. [HexRank/Kernel.lean:194](../../HexRank/Kernel.lean#L194) · [HexRankTheory/Polynomial.lean:33](../../HexRankTheory/Polynomial.lean#L33) |
| Checker and rank laws | Keep large checker equivalences, packed replay, and conditional rank theorems explicit. There is no demonstrated need for global grind rules that expand conjunctions or introduce a certificate. [HexRank/Cert.lean:99](../../HexRank/Cert.lean#L99) · [HexRankTheory/Kernel.lean:484](../../HexRankTheory/Kernel.lean#L484) · [HexRankTheory/Sound.lean:81](../../HexRankTheory/Sound.lean#L81) |
| Definitional equality | Primitive arithmetic bridges and constructor equations express implementation identities. Literal identification reuses the shared layer, and algebraic transports use named theorems. [HexRankTheory/Kernel.lean:35](../../HexRankTheory/Kernel.lean#L35) · [HexRankTheory/Tactic.lean:225](../../HexRankTheory/Tactic.lean#L225) · [HexRankTheory/Sound.lean:42](../../HexRankTheory/Sound.lean#L42) |
| Names and instances | The rank and witness namespaces give context to short names. The two underscored quotation names are generated, and the number-field dictionary is locally opened. [HexRankTheory/Tactic.lean:47](../../HexRankTheory/Tactic.lean#L47) · [HexRankTheory/PolyExpr.lean:19](../../HexRankTheory/PolyExpr.lean#L19) · [HexRankTheory/NumberField.lean:15](../../HexRankTheory/NumberField.lean#L15) |

## Acceptance evidence

See [HexRankTheory/LintTests.lean](../../HexRankTheory/LintTests.lean#L26) in [HexRankTests](../../lakefile.lean#L1378), the [rank correctness guards](../../HexRankTheory/Tests.lean#L28), and the [Rank Phase 6 comparison](../bench-results/hex-rank-phase6-comparison/).
