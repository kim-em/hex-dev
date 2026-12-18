# HexRankTheory declaration review

This review covers the twenty-one production modules at `b04021903`, including the optional number-field imports and private helpers. The headline `HexMatrixTheory.checkRank_sound` derives Mathlib rank from an arbitrary passing certificate. [Companion SPEC](../../HexRankTheory/SPEC/hex-rank-theory.md#headline-correctness-theorem) · [Findings](findings.md)

## Bordered (1 inventory entry)

| Declaration | Assessment | Decision |
| --- | --- | --- |
| `det_submatrix_snoc` | Expands a bordered minor as the corner times the previous determinant minus the adjugate term, without an invertibility hypothesis. | Retain. |

## Cert (14)

| Declaration | Assessment | Decision |
| --- | --- | --- |
| `matrixEquiv_augmentIdentity`, `matrixEquiv_augmentIdentity_castAdd`, `matrixEquiv_augmentIdentity_natAdd` | The general entry equation and its two half-block specializations hide the executable representation. | Retain. |
| `rank_augmentIdentity` | Adjoining an identity block makes rank equal the number of rows over a domain. | Retain. |
| `cols_subset_reduceStep`, `cols_subset_foldl`, `reduceCols_cols_subset` | Membership in the pivot list persists through each step, a fold and a prefix pass. | Retain. |
| `mem_cols_reduceStep` | The current column enters the profile on the successful search branch. | Retain. |
| `augment_col_mem_cols` | A nonsingular left block forces its columns to pivot before the appended identity columns are scanned. | Retain. |
| `strictMono_eq_castAdd` | A strictly increasing enumeration containing the first half is forced to be its canonical embedding. | Retain as a proof helper. |
| `pivotRowAt_eq` | The exact lookup law identifies a full profile's row by its index, avoiding defaulted array unfolding. | Retain. |
| `rankCertOf_check`, `rankCertWith_check` | The exact-quotient law and nontriviality give a domain. The prepared producer takes the first-pass invariant and the canonical producer supplies it, so both return passing certificates. | Retain. The exact values of `denom` and `adj` are in Echelon (`rankCertWith_denom`, `rankCertWith_adj`). |
| `exists_rankCert` | A classical exact quotient establishes existence for any domain with decidable equality. | Retain. |

## Decomposition (25)

| Declaration | Assessment | Decision |
| --- | --- | --- |
| `Decomposition.rows_injective`, `RankCert.rows_injective` | `B * adj = d • 1` with `d ≠ 0` forces distinct rows over any commutative ring; the certificate form reads the identity from `checkRank`. | Retain. |
| `Decomposition.firstEquiv`, `Decomposition.le_of_injective`, `Decomposition.perm`, `Decomposition.perm_lt`, `RankCert.perm` | Build the row permutation from the injective selection and state its one law; the certificate form fixes the selection. | Retain. `perm_lt` specifies the pivot prefix; the remaining entries are fixed by `Equiv.extendSubtype`, and the decomposition uses only the prefix. |
| `Decomposition.pivot`, `pivot_lt`, `pivot_ge`, `lt_of_pivot_ne_top`, `card_pivot` | The pivot function and its three case laws, and the pivot count. | Retain. |
| `Decomposition.transform`, `transform_lt_lt`, `transform_lt_ge`, `transform_ge_lt`, `transform_ge_ge`, `RankCert.transform` | The lower factor and its four block equations, which are all the proofs use. | Retain. |
| `Decomposition.sum_dite_lt`, `Decomposition.mul_lt`, `Decomposition.mul_ge` | The restriction of a sum over `Fin n` to the first `r` indices, and the pivot and non-pivot rows of the product. | Retain as proof helpers. |
| `Decomposition.of_identities`, `RankCert.decomposition` | The checker's identities and a lower triangular transform `T` of the pivot rows give `Echelon.Decomposition`; the certificate form takes the identities from `checkRank`. The transform hypothesis is needed: the certificate's index sets need not be those of an echelon form. | Retain. |
| `RankCert.decomposition_pivot_card` | The decomposition has `c.rank` pivots. | Retain. |
| `exists_rankCert_of_decomposition` | A decomposition fixes the rank, so a checking certificate of that rank exists. | Retain. |

## Echelon (16)

| Declaration | Assessment | Decision |
| --- | --- | --- |
| `RowReduce.rank_reduceCols_le`, `RowReduce.reduceCols_rows_get`, `RowReduce.reduceCols_cols_get`, `RowReduce.rank_reduceCols_cols` | Relate each intermediate state of the first pass to the finished profile: its pivots are a prefix, and the rank before a pivot column is that column's index in the profile. | Retain as proof helpers. |
| `RowReduce.det_prefix_ne_zero_of_eq`, `RowReduce.det_prefix_ne_zero`, `RowReduce.det_selectedSubmatrix_lead_ne_zero` | Every leading block of the producer's pivot block is nonsingular, from the prefix invariant. | Retain. |
| `RowReduce.Inv.entry_eq_det` | A non-pivot entry of a state is the bordered determinant of its pivot block. | Retain. |
| `RowReduce.exists_lower`, `RowReduce.exists_decomposition` | The rows eliminated before each pivot step and the final non-pivot rows form `L * A.submatrix σ id` with `L` lower triangular and nonzero diagonal. | Retain. |
| `RowReduce.augment_profile`, `RowReduce.augment_denom_adj` | With nonsingular leading blocks, the pass over `[B | 1]` picks rows `0, 1, …` and returns exactly `det B` and `adjugate B`. | Retain. |
| `exists_decomposition` | Every matrix over a domain has an echelon decomposition, through a classical exact quotient. | Retain. |
| `exists_decomposition_of_checkRank` | A checked certificate's matrix has a decomposition with `c.rank` pivots; the decomposition comes from the producer, not from the certificate's index sets. | Retain. |
| `rankCertWith_denom`, `rankCertWith_adj` | The canonical certificate's fields are exactly `det B` and `adjugate B` over a nontrivial ring with an exact quotient. | Retain. |

## Extension (4)

| Declaration | Assessment | Decision |
| --- | --- | --- |
| `rank_map_eq`, `rank_map_eq_rank_fractionRing`, `rank_eq_ratFunc_rank'` | The fraction-field statement and its canonical and polynomial forms expose rank invariance through common embeddings. | Retain and consider deriving the generic fraction-field result from injective transport. |
| `instDecidableRankEq` | Integer rank equality uses the proved executable rank and avoids a generic quotient instance. | Retain. |

## Invariant (24)

| Declaration | Assessment | Decision |
| --- | --- | --- |
| `get_push`, `mem_toList_iff` | Vector lookup after append and membership via an index are general plumbing for dependent profiles. | Retain locally or reuse equivalent vector laws. |
| `block`, `coeff`, `block_mul_coeff` | The pivot block and adjugate coefficients satisfy the denominator-scaled selected-row identity. | Retain. |
| `Inv` (`denom_eq`, `denom_ne`, `pivot_row`, `other_row`, `cleared`, `cols_lt`, `cols_mono`) | The invariant ties determinant, row formulas, cleared columns and pivot order directly to each loop state. | Retain. |
| `mul_left_cancel_of_det_ne_zero` | Multiplication by a nonsingular square matrix is cancellable over a domain. | Retain, with relocation to the matrix algebra owner if broadly reused. |
| `inv_initial` | The empty block gives the initial invariant with only ring nontriviality beyond the ring laws. | Retain. |
| `inv_step_skip`, `inv_step_pivot`, `inv_step` | The zero search branch extends cleared columns and the pivot branch uses the bordered determinant to justify the exact quotients. | Retain. |
| `inv_foldl`, `inv_rowReduceWith`, `inv_reduceCols` | The loop induction gives the invariant for the full executable pass and for any prefix. | Retain. |
| `reduceCols`, `rowReduceWith_eq_reduceCols`, `reduceCols_succ` | Prefix reduction has explicit full-pass and successor equations, with the successor bounded by the column count. | Retain. |

## Kernel (42)

| Declaration | Assessment | Decision |
| --- | --- | --- |
| `natMod_eq`, `intMul_eq`, `intAdd_eq` | Private definitional bridges connect primitive kernel arithmetic to ordinary notation for rewriting. | Retain. |
| `allLt_iff`, `allLtRows_iff`, `memNat_iff`, `rowsLen_iff`, `beqInt_iff` | Exact propositions characterize bounded entries, membership, row width and list equality. | Retain. |
| `zeroRow_iff`, `unitDiag_iff`, `lowerCheck_spec` | The modular checks imply the triangular and unit-diagonal dot-product conditions with shape information. | Retain. |
| `scaleRow_length`, `scaleRow_getD`, `addScaled_length`, `addScaled_getD` | Width and pointwise formulas account for the truncating addition with explicit in-bounds premises. | Retain. |
| `zeros_length`, `zeros_getD`, `combo_length`, `combo_getD`, `combo_getD'` | Zero rows and well-shaped combinations have width and dot-product laws with the necessary index bounds. | Retain. |
| `rowsCheck_spec` | Successful checking gives the exact relations and coefficient order on the complement of the pivot rows. | Retain. |
| `Rank.nthRow_eq_getD` | The law identifies the structural row lookup used by the checker with `getD` and an empty-row default. | Retain. |
| `pivotRows_length`, `pivotRows_getElem`, `block_length`, `block_getElem` | Shape and entries identify the selected lists with the indexed pivot rows and modular block. | Retain. |
| `residue_zero`, `residue_cast`, `residue_lt` | The residue laws provide zero normalization, the `ZMod` cast and the positive-modulus digit bound. | Retain. |
| `zerosLike_eq`, `strictInc_iff`, `pickCols_eq` | Padding and sorted-index laws identify the single-pass selector with indexed reads. | Retain. |
| `zeroRowPacked_eq`, `lowerCheckPacked_eq` | Exact packed dot products give equality of the lower checks under shape, digit and slot-width bounds. | Retain. |
| `rowSpanPacked_spec`, `rowsCheckPacked_imp`, `checkRankList_of_packed` | Signed packed reads recover the exact upper span equations and imply the complete plain check. | Retain. |
| `rank_eq_of_checkList`, `rank_eq_of_checkListPacked` | Soundness of both list checkers is stated on the actual `ofLists` matrix, with packed replay using the plain theorem. | Retain. |
| `rank_eq_of_checkList'`, `rank_eq_of_checkListPacked'` | Explicit literal identification transports each checker result to the caller's matrix. | Retain. |
| `rank_le_of_checkList'`, `le_rank_of_checkList'`, `rank_le_of_checkListPacked'`, `le_rank_of_checkListPacked'` | Both bound orientations accept the literal identification, successful check and a comparison with the certified rank. | Retain as public replay laws. |

## Modular (2)

| Declaration | Assessment | Decision |
| --- | --- | --- |
| `rank_eq_of_modular` | A unitriangular product supplies the lower bound over any nontrivial commutative target, while the integral span identity supplies the upper bound. | Retain. |
| `rank_map_of_injective` | Any injective homomorphism of domains preserves rank, covering integral orders and fraction fields. | Retain as the general transport theorem. |

## NumberField (8)

| Declaration | Assessment | Decision |
| --- | --- | --- |
| `generator`, `generator_value`, `generator_relation` | The executable generator has a coordinate description and satisfies the defining relation under checked irreducibility. | Retain. |
| `polynomial_coeffs` | Converts the stored integer coefficient list to the actual defining Mathlib polynomial. | Retain. |
| `integerHom`, `integerHom_injective` | The integral quotient maps into the number field, with injectivity justified by primitivity and irreducibility. | Retain. |
| `rank_eq_integral`, `rank_eq_scaled` | Integral coordinates and checked positive row scales transport polynomial certificate soundness to field entries. | Retain. |

## NumberFieldTactic (1)

| Declaration | Assessment | Decision |
| --- | --- | --- |
| `evalCoeffsUnsafe`, `evalCoeffs`, `evalPolynomialUnsafe`, `evalPolynomial` | Private evaluator pairs provide candidate data for later kernel checks. | Retain. |
| `literalPolynomial` | Constructor and quoted-coefficient checks constrain the polynomial presentation before replay. | Retain and align the documented heartbeat unit and value. |
| `fieldEntry` | Canonical rational coordinates can be computed for supported executable field operations and are checked through the final scaled identity. | Retain. |
| `evalNumberFieldRank` | The optional elaborator recognizes checked presentations, clears denominators and submits a proof over integral witnesses. | Retain. |

## PolyExpr (4)

| Declaration | Assessment | Decision |
| --- | --- | --- |
| `instToExprPolyWitness_hexRankTheory` and its `toExpr` | Derived quotation serializes the witness data for replay. | Retain. |
| `polynomialRows` | Quotes entries as evaluations at the chosen generator, reusing literal reconstruction. | Retain. |
| `addProof` | Closed proofs use the shared synchronous path and proofs with local dependencies use auxiliary theorem closure. | Retain. |

## Polynomial (21)

| Declaration | Assessment | Decision |
| --- | --- | --- |
| `intAdd`, `intMul`, `intSub`, `cast_zero` | Private arithmetic bridges and modular cast cancellation justify coefficient computations in the semantic ring. | Retain. |
| `eval`, `eval_nil`, `eval_cons` | Horner evaluation has constructor simp laws and uses only the ring structure. | Retain. |
| `eval_add`, `eval_scale`, `eval_mul`, `map_eval` | Evaluation respects coefficient operations and commutes with a ring homomorphism. | Retain. |
| `zeroMod_sound`, `eqMod_sound` | Coefficient congruence yields evaluation equality in a ring annihilating the modulus. | Retain. |
| `nth_eq_getD`, `eval_dot`, `eval_dot_sum`, `eval_dot_comm` | Defaulted indexing and dot-product laws connect truncated polynomial lists to finite sums after evaluation. | Retain. |
| `checkDot_sound`, `zeroDots_sound`, `lowerCheck_sound` | The recorded quotient terms vanish at the chosen modular root, giving the unitriangular lower-bound conditions. | Retain. |
| `rowCheck_sound`, `rowsCheck_sound` | Exact upper identities survive evaluation at the source root and cover every nonpivot row. | Retain. |
| `ofPolys`, `ofPolys_apply`, `rank_eq_of_check` | Entrywise evaluation and conditional modular soundness give the public carrier-independent rank statement. | Retain. |

## Produce (10)

| Declaration | Assessment | Decision |
| --- | --- | --- |
| `Inv.identity`, `Inv.rows_injective`, `Inv.rank_eq` | The finished state gives the all-column factorization and rank, while nonsingularity forces distinct rows even at an intermediate state. | Retain. |
| `col_skipped_dependent` | A failed search supplies the cleared-column premise for the denominator-scaled dependency. | Retain and reuse the common column identity proof. |
| `rowReduceWith_spec`, `rowReduceWith_identity` | The finished state laws give the determinant and reduced rows, and a separate theorem exposes the all-column identity. | Retain. The laws describe the first-pass state. |
| `rowReduceWith_rows_injective`, `rowReduceWith_cols_strictMono` | The executable profile's structural guarantees are available without unfolding the invariant. | Retain. |
| `rankWith_eq`, `Rank.rank_eq` | The exact-quotient rank and its integer specialization agree with Mathlib. | Retain. |

## Profile (9)

| Declaration | Assessment | Decision |
| --- | --- | --- |
| `IsColRankProfile`, `IsRowRankProfile` | Membership is determined by prefix-rank increments. Over a domain this is the criterion for lying outside the span of earlier columns or rows over the fraction field. | Retain. |
| `Inv.col_identity` | A cleared column has the stated combination with denominator, without needing all columns cleared. | Retain and share with the skipped-column proof. |
| `Inv.rank_take`, `rank_reduceCols_succ` | The state certifies the column-prefix rank and its successor increment at a pivot. | Retain. |
| `reduceCols_cols_mono`, `mem_reduceCols_cols_of_lt`, `mem_cols_iff_pivot` | These control persistence, prefix restriction and membership of a column at its scan. | Retain. |
| `rowReduceWith_cols_eq_colProfile` | The output pivot columns are exactly the columns that raise prefix rank. | Retain. |

## Quadratic (4)

| Declaration | Assessment | Decision |
| --- | --- | --- |
| `quadratic`, `eval_quadratic` | The coefficient representation of `X² − d` has its expected evaluation over any commutative ring. | Retain. |
| `rank_eq_quadratic`, `rank_eq_quadratic'` | The source relation and reduction homomorphism specialize the rank result to domain-valued quadratic literals and their reconstructions. | Retain. |

## QuadraticTactic (3)

| Declaration | Assessment | Decision |
| --- | --- | --- |
| `integerValue`, `quadraticEntry` | Coordinate evaluation handles reduced integer constructors and quotes the two entries of the quadratic presentation. | Retain. |
| `evalQuadraticRank` | The registered handler enforces the source domain premise and submits a kernel-checked polynomial certificate. | Retain. |

## Quotient (13)

| Declaration | Assessment | Decision |
| --- | --- | --- |
| `cast_polynomial`, `polynomial_spec`, `coeff_polynomial`, `eval_polynomial`, `eval₂_polynomial` | Cast, coefficient, degree and evaluation laws connect the coefficient list to its Mathlib polynomial. | Retain the direct evaluation law and the homomorphism form. |
| `modPolynomial`, `ModQuot`, `IntQuot` | The integral quotient and leading-unit-normalized modular quotient implement the required coefficient models. | Retain. |
| `getLastD_mul_eq_one`, `modQuot_nontrivial`, `modQuot_char`, `modRoot_eval` | The modular unit check yields monicity, nontriviality and the defining relation without a primality premise. | Retain. |
| `modHom`, `rank_eq_embedded` | Reduction from the integral quotient and injective transport turn checked data into rank over the receiving domain. | Retain. |

## Rational (1)

| Declaration | Assessment | Decision |
| --- | --- | --- |
| `rank_eq_of_scaledRows` | The checked integer scaling identity and nonzero row scales transport integer rank to a rational literal. | Retain. |

## RowProfile (13)

| Declaration | Assessment | Decision |
| --- | --- | --- |
| `rowsTo`, `prefixRank`, `prefixRank_eq`, `prefixRank_top` | Bounded prefix selection and its total rank wrapper have explicit in-range and full-height laws. | Retain. |
| `range_fin_succ`, `rank_rowsTo_le`, `rank_rowsTo_succ_le`, `prefixRank_succ`, `prefixRank_eq_sum` | Adding one row inserts one span generator, yielding the zero-or-one increment and its telescoping count. | Retain. |
| `elimRow`, `prefixRank_succ_of_pivot` | The cleared-row map and least eligible pivot show that the selected row raises rank in its original row order. | Retain. |
| `reduceCols_prefix`, `findPivotRow?_reduceCols_eq` | Prefix stability transports already-selected rows and characterizes the column search between partial passes. | Retain. |
| `rowReduceWith_rows_eq_rowProfile` | The selected row indices are exactly the rows that raise prefix rank, even though the output records elimination order. | Retain. |

## Sound (6)

| Declaration | Assessment | Decision |
| --- | --- | --- |
| `matrixEquiv_identity`, `checkRank_iff_matrixEquiv` | Identity and both certificate products are transported across the existing matrix equivalence. | Retain. |
| `rank_eq_of_cert` | Over a domain, a nonsingular selected block and a denominator-scaled column factorization give matching rank bounds. | Retain. |
| `checkRank_sound` | The headline exposes rank equality for any checked certificate over a domain with decidable coefficient equality. | Retain. |
| `checkRank_sound_at`, `checkRank_sound_map` | A specialization needs only a surviving denominator in the target domain, with injectivity a sufficient condition. | Retain. |

## Tactic (20)

| Declaration | Assessment | Decision |
| --- | --- | --- |
| `instToExprRankWitness_hexRankTheory` and its `toExpr` | Derived quotation puts the actual certificate fields in the proof term. | Retain. |
| `Rel`, `rankTarget?` | The parser represents equality and both comparison directions under standard natural-number order. | Retain. |
| `Literal` (`lit`, `values`, `rat`), `classify` | Literal classification checks closure and carrier before numeric work, and its evaluated payload records the rational scales. | Retain. |
| `evalLiteral`, `witness`, `rowList` | Numeric evaluation, checked witness production and quoting share the literal layer. | Retain. |
| `diagnose`, `boundProof` | Kernel rejection is diagnosed from the check and identification, and a numeral comparison converts rank equality into the target. | Retain. |
| `entryBound`, `slotWidth`, `proveGoal` | Bounds are computed from the data and verified by the packed checker before synchronous proof insertion. | Retain. |
| `rankTac`, `rankFallback`, `evalRankTac` | Nonreserved syntax and registered handlers delegate on unsupported syntax and keep ordinary errors local. | Retain. |

The `rfl` uses for list constructors, primitive arithmetic and typed literal identification express definitional behavior. The checker and reduction proofs expose algebraic facts through named laws. Semantic statements import Mathlib in the companion, and the ordinary umbrella leaves the optional number-field handler out of its import closure. [Theory umbrella](../../HexRankTheory.lean) · [Zero-reference review](zero-references.md)
