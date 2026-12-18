# Rank zero-reference declaration dispositions

The [compiled inventory](declaration-use.json) records 45 handwritten declarations with zero named users, 22 in HexRank and 23 in HexRankTheory. The row evidence also draws on conformance, benchmarks, source rewrites and tactic registration outside the named reference count.

## HexRank (22)

| Declaration | Disposition | Evidence |
| --- | --- | --- |
| `Hex.Matrix.RankCert.matrix_eq_zero` | Retain for conformance use | The anonymous zero-matrix proof applies it to the produced certificate. [conformance/HexRank/Conformance.lean:108](../../conformance/HexRank/Conformance.lean#L108) |
| `Hex.Matrix.rowReduceFF` | Retain for conformance and benchmark use | The diagonal fixture checks the denominator and entries, and the first-pass benchmark calls the alias. [Conformance.lean:60](../../conformance/HexRank/Conformance.lean#L60) · [Bench.lean:255](../../bench/HexRank/Bench.lean#L255) |
| `Hex.Matrix.rankProfile` | Retain for conformance use | Guards inspect both pivot lists, including rows returned out of numerical order. [conformance/HexRank/Conformance.lean:62](../../conformance/HexRank/Conformance.lean#L62) |
| `Hex.Matrix.certifyRank` | Retain for conformance and benchmark use | The wide-matrix guard checks success and the benchmark calls the checked entry point. [Conformance.lean:87](../../conformance/HexRank/Conformance.lean#L87) · [Bench.lean:784](../../bench/HexRank/Bench.lean#L784) |
| `Hex.Matrix.instInhabitedRankWitness` | Retain as instance | Derived default supplies raw witness data whose validity is checked independently. [HexRank/Kernel.lean:82](../../HexRank/Kernel.lean#L82) |
| `Hex.Matrix.instReprRankWitness` | Retain as instance | Standard representation for inspecting raw integer certificates. [HexRank/Kernel.lean:82](../../HexRank/Kernel.lean#L82) |
| `Hex.Matrix.instDecidableEqRankWitness` | Retain as instance | The fixed-modulus conformance guards compare witness options. [conformance/HexRank/Conformance.lean:238](../../conformance/HexRank/Conformance.lean#L238) |
| `Hex.Matrix.RankWitness.scaleRow_nil` | Retain as rfl characterization/normalization API | Empty rows normalize without exposing the recursor. [HexRank/Kernel.lean:194](../../HexRank/Kernel.lean#L194) |
| `Hex.Matrix.RankWitness.scaleRow_cons` | Retain as rfl characterization/normalization API | The companion explicitly rewrites by the cons law. [HexRankTheory/Kernel.lean:120](../../HexRankTheory/Kernel.lean#L120) |
| `Hex.Matrix.RankWitness.scaleRow_eq_impl` | Retain as csimp implementation lemma | The attribute installs the structural compiled scaling loop. [HexRank/Kernel.lean:200](../../HexRank/Kernel.lean#L200) |
| `Hex.Matrix.RankWitness.addScaled_nil` | Retain as rfl characterization/normalization API | Empty first input normalizes to the empty list. [HexRank/Kernel.lean:220](../../HexRank/Kernel.lean#L220) |
| `Hex.Matrix.RankWitness.addScaled_cons_nil` | Retain as rfl characterization/normalization API | Empty second input gives the other truncation rule. [HexRank/Kernel.lean:222](../../HexRank/Kernel.lean#L222) |
| `Hex.Matrix.RankWitness.addScaled_cons_cons` | Retain as rfl characterization/normalization API | The companion explicitly uses the pointwise scaled-addition equation. [HexRankTheory/Kernel.lean:143](../../HexRankTheory/Kernel.lean#L143) |
| `Hex.Matrix.RankWitness.addScaled_eq_impl` | Retain as csimp implementation lemma | The attribute installs the borrowed implementation for compilation. [HexRank/Kernel.lean:228](../../HexRank/Kernel.lean#L228) |
| `Hex.Matrix.rankWitnessWith` | Retain for conformance use | Fixed composite moduli exercise rejection at a nonunit and acceptance with unit pivots. [Conformance.lean:222](../../conformance/HexRank/Conformance.lean#L222) · [Conformance.lean:238](../../conformance/HexRank/Conformance.lean#L238) |
| `Hex.Matrix.instReprPolyWitness` | Retain as instance | Standard representation for inspecting polynomial certificates. [HexRank/Polynomial.lean:38](../../HexRank/Polynomial.lean#L38) |
| `Hex.Matrix.instDecidableEqPolyWitness` | Retain as instance | Executable equality of the polynomial certificate data. [HexRank/Polynomial.lean:38](../../HexRank/Polynomial.lean#L38) |
| `Hex.Matrix.instInhabitedPolyWitness` | Retain as instance | Standard default for the raw polynomial witness type. [HexRank/Polynomial.lean:38](../../HexRank/Polynomial.lean#L38) |
| `Hex.Matrix.PolyWitness.dot_eq_impl` | Retain as csimp implementation lemma | Registers the borrowed accumulator implementation. [HexRank/Polynomial.lean:108](../../HexRank/Polynomial.lean#L108) |
| `Hex.Matrix.PolyWitness.lowerCheck_eq_impl` | Retain as csimp implementation lemma | Registers the buffered polynomial lower check and preserves the list semantics. [HexRank/Polynomial.lean:236](../../HexRank/Polynomial.lean#L236) |
| `Hex.Matrix.rankCertWith_rank` | Retain as rfl characterization/normalization API | Gives the agreement of the separately exposed certificate and rank entry points. [HexRank/Produce.lean:109](../../HexRank/Produce.lean#L109) |
| `Hex.Matrix.rowReduceWith_eq_rowReduceWithImpl` | Retain as csimp implementation lemma | The native path uses the proved rectangular array simulation. [HexRank/ReduceImpl.lean:337](../../HexRank/ReduceImpl.lean#L337) |

## HexRankTheory (23)

| Declaration | Disposition | Evidence |
| --- | --- | --- |
| `HexMatrixTheory.rank_eq_ratFunc_rank'` | Retain as SPEC-named contract | States rank invariance for the common polynomial-to-rational-function extension. [HexRankTheory/SPEC/hex-rank-theory.md:197](../../HexRankTheory/SPEC/hex-rank-theory.md#L197) |
| `HexMatrixTheory.instDecidableRankEq` | Retain as instance | An anonymous closed rank equality is discharged by kernel decision. [HexRankTheory/Tests.lean:34](../../HexRankTheory/Tests.lean#L34) |
| `HexMatrixTheory.rank_le_of_checkList'` | Retain as SPEC-named contract | Exact upper-bound replay for a specified integer literal and bound. [HexRankTheory/SPEC/hex-rank-theory.md:475](../../HexRankTheory/SPEC/hex-rank-theory.md#L475) |
| `HexMatrixTheory.le_rank_of_checkList'` | Retain as SPEC-named contract | The lower-bound counterpart of the plain replay API. [HexRankTheory/SPEC/hex-rank-theory.md:476](../../HexRankTheory/SPEC/hex-rank-theory.md#L476) |
| `HexMatrixTheory.rank_le_of_checkListPacked'` | Retain as public characterizing API | Packed replay proves the upper bound from the checked witness and a bound comparison. [HexRankTheory/Kernel.lean:682](../../HexRankTheory/Kernel.lean#L682) |
| `HexMatrixTheory.le_rank_of_checkListPacked'` | Retain as public characterizing API | Packed replay proves the matching lower bound on the caller's matrix. [HexRankTheory/Kernel.lean:688](../../HexRankTheory/Kernel.lean#L688) |
| `HexMatrixTheory.Rank.evalNumberFieldRank` | Retain as tactic elaborator entry point | The optional handler registers on `rank`, and a named algebraic-rank proof invokes the tactic. [NumberFieldTactic.lean:79](../../HexRankTheory/NumberFieldTactic.lean#L79) · [NumberFieldTests.lean:30](../../HexRankTheory/NumberFieldTests.lean#L30) |
| `HexMatrixTheory.PolyWitness.eval_nil` | Retain as rfl characterization/normalization API | Gives the zero polynomial case and is used explicitly in quotient proofs. [HexRankTheory/Quotient.lean:37](../../HexRankTheory/Quotient.lean#L37) |
| `HexMatrixTheory.rowReduceWith_spec` | Retain as SPEC-named contract | Exposes the completed reduction's determinant, pivot rows and zero rows. [HexRankTheory/SPEC/hex-rank-theory.md:219](../../HexRankTheory/SPEC/hex-rank-theory.md#L219) |
| `HexMatrixTheory.rowReduceWith_identity` | Retain as public characterizing API | Gives the all-column identity directly from an exact quotient and a matrix. [HexRankTheory/Produce.lean:116](../../HexRankTheory/Produce.lean#L116) |
| `HexMatrixTheory.rowReduceWith_cols_eq_colProfile` | Retain as SPEC-named contract | Identifies the column profile through rank increases. [HexRankTheory/SPEC/hex-rank-theory.md:294](../../HexRankTheory/SPEC/hex-rank-theory.md#L294) |
| `HexMatrixTheory.Rank.evalQuadraticRank` | Retain as tactic elaborator entry point | Dispatch tests inspect registration and the carrier tests call the tactic on quadratic entries. [Tests.lean:337](../../HexRankTheory/Tests.lean#L337) · [CarrierTests.lean:22](../../HexRankTheory/CarrierTests.lean#L22) |
| `HexMatrixTheory.PolyWitness.eval_polynomial` | Retain as public characterizing API | Direct evaluation identifies the semantic coefficient recursion with ordinary Mathlib polynomial evaluation at any argument. [HexRankTheory/Quotient.lean:57](../../HexRankTheory/Quotient.lean#L57) |
| `HexMatrixTheory.rowReduceWith_rows_eq_rowProfile` | Retain as SPEC-named contract | Identifies the row profile by prefix ranks independent of its enumeration order. [HexRankTheory/SPEC/hex-rank-theory.md:296](../../HexRankTheory/SPEC/hex-rank-theory.md#L296) |
| `HexMatrixTheory.Rank.rankTac` | Retain as tactic elaborator entry point | The shared syntax is the dispatch key used by the GenericRank extension. [HexGenericRankTheory/Tactic.lean:69](../../HexGenericRankTheory/Tactic.lean#L69) |
| `HexMatrixTheory.Rank.rankFallback` | Retain as tactic elaborator entry point | Registration and unsupported-fragment diagnostics are exercised in the dispatch tests. [Tactic.lean:256](../../HexRankTheory/Tactic.lean#L256) · [Tests.lean:335](../../HexRankTheory/Tests.lean#L335) |
| `HexMatrixTheory.Rank.evalRankTac` | Retain as tactic elaborator entry point | The test suite checks its registration order and exercises numeric success. [Tests.lean:180](../../HexRankTheory/Tests.lean#L180) · [Tests.lean:338](../../HexRankTheory/Tests.lean#L338) |
| `HexMatrixTheory.RankCert.decomposition` | Retain as SPEC-named contract | The forward echelon adapter; an anonymous test builds a decomposition from a checked certificate. [HexRankTheory/SPEC/hex-rank-theory.md:364](../../HexRankTheory/SPEC/hex-rank-theory.md#L364) · [Tests.lean:77](../../HexRankTheory/Tests.lean#L77) |
| `HexMatrixTheory.RankCert.decomposition_pivot_card` | Retain as SPEC-named contract | Counts the adapter's pivots; an anonymous test applies it and the manual cites it. [HexRankTheory/SPEC/hex-rank-theory.md:370](../../HexRankTheory/SPEC/hex-rank-theory.md#L370) · [Tests.lean:84](../../HexRankTheory/Tests.lean#L84) |
| `HexMatrixTheory.exists_rankCert_of_decomposition` | Retain as SPEC-named contract | The reverse direction; an anonymous test applies it to a symbolic decomposition. [HexRankTheory/SPEC/hex-rank-theory.md:441](../../HexRankTheory/SPEC/hex-rank-theory.md#L441) · [Tests.lean:91](../../HexRankTheory/Tests.lean#L91) |
| `HexMatrixTheory.exists_decomposition_of_checkRank` | Retain as SPEC-named contract | A decomposition with `c.rank` pivots for a checked certificate; an anonymous test applies it. [HexRankTheory/SPEC/hex-rank-theory.md:395](../../HexRankTheory/SPEC/hex-rank-theory.md#L395) · [Tests.lean:161](../../HexRankTheory/Tests.lean#L161) |
| `HexMatrixTheory.rankCertWith_denom` | Retain as SPEC-named contract | The canonical certificate's `denom` is `det B`; the tests pin its axioms and the manual cites it. [HexRankTheory/SPEC/hex-rank-theory.md:420](../../HexRankTheory/SPEC/hex-rank-theory.md#L420) · [Tests.lean:57](../../HexRankTheory/Tests.lean#L57) |
| `HexMatrixTheory.rankCertWith_adj` | Retain as SPEC-named contract | The canonical certificate's `adj` is `adjugate B`; the tests pin its axioms and the manual cites it. [HexRankTheory/SPEC/hex-rank-theory.md:424](../../HexRankTheory/SPEC/hex-rank-theory.md#L424) · [Tests.lean:61](../../HexRankTheory/Tests.lean#L61) |

## Cross-checks outside the zero table

| Source | Evidence |
| --- | --- |
| ModularMatrix producer | Uses the rank profile in both its direct and modular path and rechecks candidate certificates. [HexModularMatrix/Rank.lean:28](../../HexModularMatrix/Rank.lean#L28) · [HexModularMatrix/Rank.lean:54](../../HexModularMatrix/Rank.lean#L54) · [HexModularMatrix/Rank.lean:70](../../HexModularMatrix/Rank.lean#L70) |
| ModularMatrix kernel | Uses certificate nonsingularity to prove injectivity of the selected columns and uses `checkRank_iff` for the span identity. [HexModularMatrix/Kernel.lean:22](../../HexModularMatrix/Kernel.lean#L22) · [HexModularMatrix/Kernel.lean:124](../../HexModularMatrix/Kernel.lean#L124) |
| ModularMatrix companion | Uses both the headline soundness theorem and injective transport to the rationals. [HexModularMatrixTheory/Rank.lean:27](../../HexModularMatrixTheory/Rank.lean#L27) · [HexModularMatrixTheory/Rank.lean:90](../../HexModularMatrixTheory/Rank.lean#L90) |

The ModularMatrix sources add no caller for a zero-inventory declaration. The headline `HexMatrixTheory.checkRank_sound` already has named users and also has a direct anonymous use in the companion tests. [HexRankTheory/Tests.lean:28](../../HexRankTheory/Tests.lean#L28)


## Removed

`RankWitness.nthInt` and `Rank.nthInt_eq_getD` are absent at `b04021903`. Block extraction uses `pickCols` to scan the selected columns in one pass. [Block extraction](../../HexRank/Kernel.lean#L296)

## Coverage by module

| HexRank module | Zero entries | HexRankTheory module | Zero entries |
| --- | ---: | --- | ---: |
| Check | 1 | Decomposition | 3 |
| Int | 3 | Echelon | 3 |
| Kernel | 11 | Extension | 2 |
| Polynomial | 5 | Kernel | 4 |
| Produce | 1 | NumberFieldTactic | 1 |
| ReduceImpl | 1 | Polynomial | 1 |
| | | Produce | 2 |
| | | Profile | 1 |
| | | QuadraticTactic | 1 |
| | | Quotient | 1 |
| | | RowProfile | 1 |
| | | Tactic | 3 |
