# HexRank computational declaration review

This review covers the nine production modules at `b04021903`, including private helpers and the derived interfaces recorded in the inventory. Field projections are assessed with their structures. The [zero-reference review](zero-references.md) records retention evidence and the [findings](findings.md) give the status of the required findings. [HexRank SPEC](../../HexRank/SPEC/hex-rank.md)

## Cert (11 inventory entries)

| Declaration | Assessment | Decision |
| --- | --- | --- |
| `RankCert` (`rank`, `rows`, `cols`, `denom`, `adj`) | Shape-indexed selections store a candidate certificate. A passing check over a domain makes the selected block invertible over the fraction field, with inverse `adj / denom`. | Retain. |
| `instDecidableEqRankCert` | Rank-first field comparison gives executable dependent equality with only coefficient equality required. | Retain. |
| `scale`, `scale_eq_smul` | The exposed entrywise product reduces across module boundaries, and the equality lets proofs use ordinary scalar multiplication. | Retain. |
| `checkRank`, `checkRank_iff` | The Boolean checker and its exact propositional characterization require ring arithmetic and equality alone. | Retain. |

## Check (5)

| Declaration | Assessment | Decision |
| --- | --- | --- |
| `DomainLaws.pow_ne_zero`, `DomainLaws.eq_zero_of_mul_eq_zero` | Powers and cancellation at zero use domain laws and are independent of certificate representation. | Consider moving to the law owner with suitable operation assumptions. |
| `RankCert.det_ne_zero` | A checked right-inverse identity forces the selected minor to be nonzero over a domain. | Retain. |
| `RankCert.det_succ_eq_zero` | The column factorization kills every minor of order one above the certified rank, with no ordering premises on selections. | Retain. |
| `RankCert.matrix_eq_zero` | At certified rank zero, the all-column identity and scalar cancellation force the entire matrix to vanish. | Retain. |

## Int (5)

| Declaration | Assessment | Decision |
| --- | --- | --- |
| `rowReduceFF`, `rankProfile`, `rankCert`, `certifyRank`, `rank` | These specialize the elimination, profile, certificate, checked certificate and rank entry points to the same GMP exact quotient. | Retain. |

## Kernel (53)

| Declaration | Assessment | Decision |
| --- | --- | --- |
| `RankWitness` (`rank`, `modulus`, `rows`, `cols`, `vt`, `denom`, `z`) | Lists carry a modular triangular-product witness and independent integral row-span coefficients, with dimensions checked at replay. | Retain. |
| `repr`, `instReprRankWitness`, `decEq`, `instDecidableEqRankWitness`, `instInhabitedRankWitness` | Derived display, equality and default data operate on the raw witness. | Retain. |
| `RankWitness.nthRow` | Structural lookup with an empty-row default is characterized by the companion's `getD` law. | Retain. |
| `RankWitness.residue` | Euclidean remainder is valid on negative entries and has cast and bound laws in the companion. | Retain. |
| `RankWitness.allLt`, `RankWitness.allLtRows`, `RankWitness.strictInc`, `RankWitness.memNat`, `RankWitness.rowsLen` | The structural tests have exact companion specifications for ranges, ordering, membership and shape. | Retain. |
| `RankWitness.zerosLike`, `RankWitness.pickCols` | The sorted column scan pads past the row end, with its indexed reading law conditional on ordered indices. | Retain. |
| `RankWitness.pivotRows`, `RankWitness.block` | Row selection preserves order, and block extraction additionally selects and reduces the requested columns. | Retain. |
| `RankWitness.zeroRow`, `RankWitness.unitDiag`, `RankWitness.lowerCheck` | The modular tests check exactly the required diagonal and upper-triangular positions, accepting implicit zeros in witness columns. | Retain. |
| `RankWitness.zeroRowPacked`, `RankWitness.lowerCheckPacked` | The packed counterparts compute the same triangular conditions under the companion's digit bounds. | Retain. |
| `RankWitness.scaleRow`, `RankWitness.scaleRowImpl` | A structurally reducible scalar product and its borrowed compiled implementation share the same list semantics. | Retain. |
| `RankWitness.scaleRow_nil`, `RankWitness.scaleRow_cons`, `RankWitness.scaleRow_eq_impl` | The nil and cons equations normalize the specification, and function equality supplies the compiler replacement. | Retain. |
| `RankWitness.addScaled`, `RankWitness.addScaledImpl` | Pointwise scaled addition truncates at the shorter list, which the shape lemmas account for. | Retain. |
| `RankWitness.addScaled_nil`, `RankWitness.addScaled_cons_nil`, `RankWitness.addScaled_cons_cons`, `RankWitness.addScaled_eq_impl` | The three disjoint constructor cases normalize the list operation, and the compiler lemma identifies both implementations. | Retain. |
| `RankWitness.zeros`, `RankWitness.combo` | A width-indexed zero row seeds the linear combination, whose complete-width law requires well-shaped pivot rows. | Retain. |
| `RankWitness.beqInt` | Lockstep list equality includes shape and has an exact propositional law. | Retain. |
| `RankWitness.rowsCheck`, `RankWitness.rowsCheckPacked`, `RankWitness.rowSpanPacked` | The upper checks consume coefficients only for unselected rows and enforce the cleared row identities. | Retain. |
| `checkRankList` | Shape, ranges, sorted columns, a nonzero denominator and the two bound checks suffice for rank equality. | Retain. |
| `checkRankListPacked` | Both packing bounds are verified before using packed products, and the companion proves implication to the plain check. | Retain. |
| `toLists` | Converts typed integer rows for either the producer or checker. | Retain. |
| `witnessModuli`, `invMod?` | A finite modulus policy and extended-gcd unit test allow retries, including caller-selected composite moduli. | Retain. |
| `WitnessData`, `witnessData` | The private prepared data shares pivot selection and integral row coefficients across all modulus attempts. | Retain. |
| `upperFactorMod`, `solveColumn` | One modular elimination and triangular back substitution give the leading inverse columns, with failure at a nonunit pivot. | Retain. |
| `rankWitnessOf`, `rankWitnessWith` | Fixed-modulus witness assembly reports nonunit pivots or checker failure and supports deliberate modulus selection. | Retain. |
| `rankWitness`, `rankWitness.go` | Retries reuse prepared data, return the first checked witness and collect errors on exhaustion. | Retain. |
| `witnessExample` | The private rectangular fixture feeds two in-module executable guards. | Retain. |

## PolyProduce (1)

| Declaration | Assessment | Decision |
| --- | --- | --- |
| `QPoly`, private `Inhabited QPoly`, `asRat` | Dense rational polynomials provide temporary exact coordinates, conversion and the array default. | Retain. |
| `mulMod`, `inverse` | Reduction and extended gcd implement quotient operations. The inverse helper returns zero for a zero or nonunit input. | Retain. |
| `Elimination`, `eliminate` | The working array and original row permutation describe Gaussian elimination at invertible pivots. | Retain. |
| `inverseMatrix` | Augmented elimination extracts the right block. The inverse interpretation requires a square block with unit pivots. | Retain. |
| `asInt`, `quotient`, `dotPoly` | Checked coefficient conversion and division, and an exact polynomial dot product, construct quotient identities. | Retain. |
| `Data`, `prepare` | `prepare` checks divisibility for the lower and upper identities. It stores rational lower fields for modular reduction and integral upper fields for exact replay. | Retain. |
| `reduceRat`, `reducePoly`, `finish` | Modular reduction checks denominator and leading-coefficient units, and assembly rechecks the certificate. | Retain. |
| `produce` (local `tryModuli`) | Every successful modulus attempt passes `checkRankPoly`. A reducible defining polynomial can yield either success or error. | Retain. |

## Polynomial (38)

| Declaration | Assessment | Decision |
| --- | --- | --- |
| `PolyWitness` (`rank`, `modulus`, `leadingInv`, `rows`, `cols`, `vt`, `lowerQuot`, `denom`, `z`, `upperQuot`) | The polynomial witness adds defining-polynomial quotient coefficients to both rank bounds and a leading-coefficient unit for modular reduction. | Retain. |
| `repr`, `instReprPolyWitness`, `decEq`, `instDecidableEqPolyWitness`, `instInhabitedPolyWitness` | Derived display, equality and default data suit the raw list witness. | Retain. |
| `PolyWitness.add`, `PolyWitness.scale`, `PolyWitness.mul` | Coefficient-list arithmetic is characterized by evaluation and allows trailing zeros. | Retain. |
| `PolyWitness.zeroMod`, `PolyWitness.eqMod` | These compare coefficients modulo a modulus, with modulus zero giving exact coefficient agreement up to trailing zeros. | Retain. |
| `PolyWitness.dot`, `PolyWitness.dotImpl`, `PolyWitness.dotAcc`, `PolyWitness.add_assoc`, `PolyWitness.dotAcc_eq`, `PolyWitness.dot_eq_impl` | Associativity and the documented invariant, which adds the dot product of the remaining suffixes to the accumulator, justify the borrowed loop. | Retain. |
| `PolyWitness.dotArray`, `PolyWitness.dotArrayAcc`, `PolyWitness.dotArrayAcc_eq`, `PolyWitness.products_eq`, `PolyWitness.fold_products`, `PolyWitness.dotArray_toArray` | The array loop and accumulator laws identify its result with the same truncated list dot product. | Retain. |
| `PolyWitness.nth`, `PolyWitness.rowsLen`, `PolyWitness.block`, `PolyWitness.pivotCols` | Defaulted reads and the shape test handle rectangular data, with the transpose preserving the ambient width even at rank zero. | Retain. |
| `PolyWitness.checkDot`, `PolyWitness.zeroDots`, `PolyWitness.lowerCheck` | These replay the lower-bound congruences with supplied multiples of the defining polynomial. | Retain. |
| `PolyWitness.checkDotArray`, `PolyWitness.zeroDotsArray`, `PolyWitness.zeroDots_toArray`, `PolyWitness.lowerArray`, `PolyWitness.lowerArray_toArray`, `PolyWitness.lowerCheckImpl`, `PolyWitness.lowerCheck_eq_impl` | The array checker preserves the structural list test, with the equality used by native compilation. | Retain. |
| `PolyWitness.rowCheck`, `PolyWitness.rowsCheck` | Exact coefficient comparison proves the upper row identities after evaluation at a root. | Retain. |
| `checkRankPoly` | Positive-degree coefficient data, a modular leading unit and the two verified bounds are the appropriate Boolean interface to the quotient soundness proof. | Retain. |

## Produce (9)

| Declaration | Assessment | Decision |
| --- | --- | --- |
| `rankProfileWith`, `rankWith` | The first-pass profile and its size require only the elimination operations. With an exact quotient over a nontrivial commutative ring, the companion identifies row and column membership by prefix-rank increases and proves the reported rank. | Retain. |
| `augmentIdentity` | Builds the rectangular second-pass input with companion entry equations for both blocks. | Retain. |
| `pivotRowAt` | Total indexing defaults on arbitrary reduced forms, while the full-rank case has an exact lookup law. | Retain. |
| `adjugateOf` | Reads the right block in pivot order. For a nonsingular left block and an exact quotient, it is the adjugate multiplied by the sign of the pass's row order; when every leading block is nonsingular that order is `0, 1, …` and the sign is `1`. | Retain. |
| `rankCertOf`, `rankCertWith` | The first pass supplies the profile and the second supplies both certificate fields. With an exact quotient over a nontrivial ring, `rankCertWith`'s fields are exactly `det B` and `adjugate B` (`rankCertWith_denom`, `rankCertWith_adj` in HexRankTheory). | Retain. |
| `certifyRankWith` | The wrapper returns the certificate only after a passing check. The producer correctness theorem implies success under the exact-quotient contract. | Retain. A wrapper lemma is optional. |
| `rankCertWith_rank` | The reported certificate size is definitionally the first-pass rank. | Retain. |

## Reduce (18)

| Declaration | Assessment | Decision |
| --- | --- | --- |
| `RankProfile` (`rank`, `rows`, `cols`) | Lengths are enforced by vectors, while distinctness, order and prefix-rank semantics are producer properties. | Retain. |
| `ReducedForm` (`profile`, `denom`, `matrix`) | The type stores intermediate states. The determinant and reduced echelon descriptions apply to the completed reduction with an exact quotient. | Retain. |
| `findPivotRow?`, `findPivotRow?_some`, `findPivotRow?_none` | Least-index search and its success/failure specifications need only zero, equality and the used-row list. | Retain. |
| `reduceStep`, `reduceStep_skip`, `reduceStep_pivot_profile`, `reduceStep_pivot_denom`, `getElem_reduceStep_pivot` | The skip and three pivot characterizations expose the actual update without assuming quotient laws. | Retain. |
| `initialForm`, `rowReduceWith` | The empty-profile seed and increasing column fold capture the executable reduction and permit zero dimensions. | Retain. |

## ReduceImpl (26)

| Declaration | Assessment | Decision |
| --- | --- | --- |
| `matrixToRowsRect`, `rowsToMatrixRect`, `RowsShaped` | The array translation tracks rectangular dimensions and gives a total reconstruction. | Retain. |
| `getEntry_matrixToRowsRect`, `rowsToMatrixRect_matrixToRowsRect`, `matrixToRowsRect_shaped`, `getElem_rowsToMatrixRect` | Entry, round-trip and shape lemmas isolate representations at the array boundary. | Retain. |
| `ReducedRows` (`profile`, `denom`, `rows`), `ReducedRows.toForm` | The buffered state preserves the profile and denominator and reconstructs the logical matrix on demand. | Retain. |
| `findPivotRowArr?`, `findPivotRowArr?_eq` | The buffered search agrees with the logical search for arbitrary arrays using the shared zero default. | Retain. |
| `updateRow`, `size_updateRow`, `getD_updateRow`, `getD_modify_rows` | Size and entry laws characterize the buffer mutation and its untouched rows. | Retain. |
| `reduceStepImpl`, `getEntry_rowLoop`, `rowLoop_shaped`, `toForm_reduceStepImpl` | Entry and shape invariants show that the in-place step realizes the reference recurrence. | Retain. |
| `rowReduceWithImpl`, `toForm_foldl`, `rowReduceWithImpl_eq`, `rowReduceWith_eq_rowReduceWithImpl` | Fold simulation proves equality for every quotient function and supplies the native compiler rule. | Retain. |

The reference equations remain usable in the kernel and the compiler replacements have equality proofs. `Produce` imports the reduction replacement before compilation. Checks with no quotient argument stay separate from the exact-division assumptions used in producer correctness. The scope is a source review with the supplied environment inventory. [Producer import](../../HexRank/Produce.lean#L11) · [Phase 6 criteria](../../PLAN/Phase6.md)
