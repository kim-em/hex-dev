# HexMvFactor declaration review

This review covers the production modules of `HexMvFactor`, private helpers included. Field projections are assessed with their structures, and derived instances with the types that derive them. The [zero-reference dispositions](zero-references.md) record the retention evidence for declarations with no named user, and the [findings](findings.md) list what changed. [HexMvFactor SPEC](../../HexMvFactor/SPEC/hex-mv-factor.md)

Each heading counts the module's handwritten inventory entries (`generated: false` in the [inventory](declaration-use.json)).

Two patterns recur and are assessed once here rather than in every row.

- **Ticked twins.** Each search step that a `CoreM` caller must be able to interrupt has a monadic twin `fooM tick`, and the pure `foo` is either `Id.run (fooM (pure ()) …)` or a separate pure definition. The pure forms are what tests, conformance and benchmarks drive; the twins are what `HexCoverings` reaches through `factorM`. The twins are not proved equal to the pure forms, and they do not need to be: every decomposition either path produces is replayed by `checkDecomp`. Pure wrappers with no caller were deleted (see the findings).
- **Checkers are `@[reducible]` and list-based.** `checkDecomp`, `checkIrred`, `checkComplete` and their parts are reducible and use `List`, so that `decide` and kernel replay reduce them (SPEC "Kernel exposure"). This is deliberate definitional unfolding, not defeq abuse: the soundness theorems (`checkDecomp_sound`, `checkIrred_sound`, `checkComplete_sound`) are the interface, and the reducibility is consumed only by `decide`.

## Decomp (29)

| Declaration | Assessment | Decision |
| --- | --- | --- |
| `Factor` (`factor`, `multiplicity`), `Decomp` (`content`, `factors`) | The answer type: an integer content and nonconstant factors with positive multiplicities. | Retain. |
| `Decomp.product` | Left fold from `C content`; reducible so that `checkDecomp` replays in the kernel. | Retain. |
| `checkFactor`, `distinctFactors`, `checkDecomp` | Canonical-form replay: positive multiplicity, nonconstant, normalized, content one, pairwise distinct, and the product. Structural recursion keeps `decide` reducing. | Retain. |
| `IsDecompOf`, `checkDecomp_sound` | The semantic payload of a checked decomposition, and the theorem that replay implies it. Normalization and distinctness are deliberately left to the checker. | Retain. |
| `CheckedDecomp` (`raw`, `valid`) | Decomposition bundled with its replay evidence; what the public entry points return. | Retain. |
| `monomialFactors`, `monomialDecomp`, `structural?`, `structural_checks` | The no-search structural answers for zero, constants and monomials, with the theorem that every structural answer replays. | Retain. |
| private `checkFactor_X`, `fold_monomialFactors`, `fold_variablePowers`, `monomialDecomp_product`, `monomialFactors_all`, `X_injective`, `factorList_pairwise`, `distinctFactors_of_pairwise`, `monomialFactors_distinct`, `monomialDecomp_checks` | The proof of `structural_checks`, one lemma per replay condition; each carries a docstring. | Retain. |

## IrredData (8)

| Declaration | Assessment | Decision |
| --- | --- | --- |
| `IrredCert` (`degreeOne`, `image`, `embed`, `kronecker`) | The four certificate routes of the SPEC, indexed by arity so `embed` recurses structurally. | Retain. |
| `Split` (`left`, `right`), `Complete` (`decomp`, `certs`) | Reducibility witness and the decomposition paired positionally with certificates. | Retain. |
| `Verdict` (`irreducible`, `reducible`) | The total outcome of the Kronecker sweep. The constructors were undocumented; they now carry docstrings. The manual embeds `kronDecide` and its theorems. | Retain. |

## Point (78)

| Declaration | Assessment | Decision |
| --- | --- | --- |
| `Config` (ten fields), `Config.default`, derived `Repr`/`DecidableEq` | The SPEC's budgets and seed, with the SPEC's default values. | Retain. |
| `PointReject` (`degreeDrop`, `notSquarefree`, `leadingSplit`) | The first failed point condition, in SPEC order. Constructors now documented. | Retain. |
| `Probe` (`point`, `images`, `leading`, `uni`), `Probe.degreeMask` | Data computed once at an accepted point; the mask of main-variable degrees a factor can have. | Retain. |
| `primitiveFactors`, `squareFreeImage` | The image factorization's factors, returned as supplied when each has multiplicity one and positive degree, and the relative squarefreeness test through the checked integer gcd. | Retain. |
| `probe`, `probeM` | One point test: degree drop, squarefree image, factorization, leading-coefficient distribution. `probe` is SPEC API and conformance-driven; `probeM` is its ticked twin. The unused `_cfg` argument is the SPEC signature. | Retain. |
| `shellCoordinates`, `cubePoints`, `pointNorm`, `shellPoints`, `insertKey`, `keyPoints`, `orderShell` | The materialized enumeration of shells and its randomized order, against which PointTests checks the bounded enumeration below. `shellOrder`, which concatenated the ordered shells, had no caller and was deleted. | Retain. |
| `capAdd`, `capMul`, `cubeCountBound`, `shellCountBound` | Saturated counting so a small fuel never allocates an arity-sized cube. Different from `kronCapAdd`/`kronCapMul` in Kronecker, which saturate at `cap + 1`. | Retain. |
| `cubePointAt`, `shellPointAt`, `cubePointInto`, `shellPointInto`, `rotatedRanks` | Unranking of the budget-visible prefix of a shell, as a function and as an array written once. | Retain. |
| `boundedShellOrderM`, `boundedShellOrder` | At most `fuel` points from increasing shells, one random word per nonempty shell. | Retain. |
| `collectPrimes`, `coordinatePrimes`, `primePointAt`, `primeOrder` | Prime-coordinate points with random signs, used when small coordinates split an irreducible target. | Retain. |
| `PointSearchResult` (eight fields), `degreeSums`, `properDegree`, `insertProbe` | The scouting result and the degree-mask arithmetic that can prove the subject irreducible from admissible probes alone. | Retain. |
| `scoutWidenPoints`, `scoutPointsM`, `scoutPoints`, `scoutPrimePoints`, `scoutPrimesM`, `scoutPrimes` | Shell scouting, prime widening, and the prime scout after a failed lift. The pure `scoutPrimes` is test-driven (zero-reference table). | Retain. |

## Leading (17)

| Declaration | Assessment | Decision |
| --- | --- | --- |
| `stripCommon`, `stripPrevious`, `nonDivisors`, `divisorMultiplicity` | Wang's non-divisor pass and exact multiplicity count, without factoring integers. `stripCommon` terminates by `Nat.div_lt_self`. | Retain. |
| `leadingValues`, `runningCounts`, `assignedPart`, `columnSum`, `assignPolynomialParts` | Assignment of the leading coefficient's polynomial factors to image factors by running division, failing unless every multiplicity is used exactly. | Retain. |
| `needsAt`, `scalarMultipliers`, `attachScalars`, `rescaleImages`, `leadingImagesAgree` | Forced integer multipliers, residual scalar to the first factor, and rescaling; each division is checked. | Retain. |
| `distributeCore?`, `distribute?` | The whole distribution with its final product and agreement checks. `distribute?` is the SPEC-shaped wrapper whose index argument records the ambient arity. | Retain. |

## Input (24)

| Declaration | Assessment | Decision |
| --- | --- | --- |
| `InputReject`, `InputSearchReject`, derived instances | Why one prime, or the whole prime loop, failed to give a valid Hensel input. Constructors now documented. | Retain. |
| `shiftedNormBound`, `shiftedEstimate`, `startingExponent` | The starting-exponent heuristic; a successful lift is checked exactly, so the estimate is never trusted. | Retain. |
| `exponentSchedule` | The doubling schedule `liftAcceptedM` follows, pinned by InputTests; no production caller (zero-reference table). | Retain. |
| `primeAvoidsLeading`, `inputAtPrime`, `inputFromPrimes`, `factorPrimes`, `inputForProbe?` | Small-prime-first construction of a validated `MvHensel.Input`, replayed through `MvHensel.failure?`. | Retain. |

## Kronecker (41) and KronLaws (49)

| Declaration | Assessment | Decision |
| --- | --- | --- |
| `kronDegrees`, `radixWeights`, `radixWeight`, `radixSize`, `kronExponentWith`, `kronWith`, `kron` | Mixed-radix Kronecker substitution, with weights tabulated once. `kron` is SPEC API. | Retain. |
| `kronDegreeWith`, `kronDegree?`, `kronCapAdd`, `kronCapMul`, `kronExponentUpTo`, `kronDegreeUpTo?` | Exact and saturated encoded degree; the producer uses the saturated form so a tiny budget never builds the exponential weight table. | Retain. |
| `decodeExponentWith?`, `unKronAux`, `unKronWith?`, `unKron?` | Digit decoding, with every inverse checked by re-applying `kron`. `unKron?` is SPEC API. | Retain. |
| `zPow`, `uniProduct`, `candidateProduct?`, `exponentVectors`, `properExponentVectors`, `checkUniFactor`, `distinctUni` | The univariate factorization data and the enumeration of sub-products. Private `zPow_factorPower`, `uniProduct_factorization`, `distinctUni_of_pairwise` connect them to `Factorization`; now documented. | Retain. |
| `checkSplitCore`, `candidateRejected`, `checkKroneckerWith`, `checkKronecker` | Kronecker certificate replay without refactoring the image: every proper sub-product is rejected. | Retain. |
| `findSplit`, `findSplitAux`, `findSplitWith`, private `findSplitAux_checks`, `findSplitAux_none` | The divisor sweep, its wrapper over the tabulated weights, and its two specifications. `findSplit` has no caller in code; the manual embeds its docstring. | Retain. |
| `kronDecideWith`, `kronProduce?`, `kronDecide`, `kronDecide_checks`, `kronDecide_split` | The total decision on the intended domain, the budgeted producer, and soundness of both verdicts. | Retain. |
| KronLaws: `InBox`, `BoxSupp`, `radixWeights_*`, `radixSize_succ`, `kronExponent_*`, `decode_kronExponent`, `kronPoint`, `prod_kronPoint`, `kronWith_eq_eval₂`, `kronWith_mul`, `kronWith_C`, `coeff_kronWith`, `coeff_kron_box`, `coeff_kron_off`, `shiftSum`, `coeff_shiftSum`, `shiftSum_toList`, `kronWith_ofTerms`, `unKronAux_spec`, `unKron_kron` | The mixed-radix and substitution laws: injectivity on the box, multiplicativity, coefficient extraction and the round trip. Stated for the executable `ZPoly`, so the Mathlib-free irreducibility proof can use them. | Retain. |
| KronLaws: `denseC_*`, `one_eq_monomial`, `zpoly_cancel`, `irred_ne_zero`, `prime_of_irred`, `split_pow`, `eq_C_of_mul_eq_C`, `factor_kronProd`, `kronProd`, `candidateProduct?_eq`, `length_of_mem_exponentVectors`, `uniProduct_eq` | Integer-polynomial algebra needed by `irred_of_kron`: cancellation, primality of irreducibles in `ℤ[z]`, and divisors of products of irreducible powers. | Retain. |
| KronLaws private `foldl_*`, `pow_monomial`, `coeff_foldl`, `foldl_add_pairs`, `foldl_monomial_init`, `zpoly_ne_zero_of_mul` | Fold bookkeeping for the laws above; now documented. | Retain. |

## Irred (44)

| Declaration | Assessment | Decision |
| --- | --- | --- |
| `checkPrimitive`, `checkIrred`, `obligations` | Certificate replay and the univariate facts a successful replay still relies on (SPEC "The irreducibility certificate"). | Retain. |
| `Irred.ne_zero`, `degreeOf_constIn`, `degreeOf_eq_zero_of_unit`, `checkPrimitive_primIn`, `unit_of_C`, `boxSupp_C`, `boxSupp_C_mul`, `kron_inj`, `kron_ne_zero`, `kronProd_zero` | Supporting facts for the four route lemmas. | Retain. |
| `irred_of_degreeOne`, `irred_of_imageCert`, `irred_constIn`, `irred_of_kron`, `checkKronecker_sound` | One soundness lemma per certificate route, Mathlib-free. | Retain. |
| `checkIrred_sound`, private `checkIrred_sound_aux` | Replay plus obligations implies `MvHensel.Irred`, by induction on the certificate. | Retain. |
| `checkSplit`, `checkSplit_sound` | Cheap reducibility replay refutes irreducibility. | Retain. |
| `checkCerts`, `checkComplete`, `IsFactorizationOf`, `CheckedComplete`, `checkComplete_sound`, private `checkCerts_sound`, `distinctFactors_sound`, `normalizedDistinct_nonassociate` | Complete-answer replay and its semantic payload: normalized, pairwise nonassociated irreducible factors. | Retain. |
| `IrredCert.noKronecker`, `NoKronecker` | Detects the `kronecker` constructor through `embed`, which decides kernel replayability (SPEC API). | Retain. |
| `kronDecide_irreducible`, `kronDecide_reducible` | The Lean-checked irreducibility and reducibility claims of the Kronecker decision. | Retain. |
| private `one_ne_zero'`, `ne_zero_of_mul_eq_one`, `ne_zero_of_mul_ne_zero`, `natDegree_primitivePart`, `int_unit`, `mvC_mul`, `mvC_one`, `coeff_C_mul_zpoly` | Small ring facts used by the route lemmas; now documented. | Retain. |

## Eez (91)

| Declaration | Assessment | Decision |
| --- | --- | --- |
| `EezFailure`, `EezError`, `EezResult`, `EezProgress`, `SplitResult`, `ProbeDecline`, `ProbeSearch`, derived instances | Component-level outcomes. The error, result and progress records carry the generator state so a stopped search composes; the split and probe outcomes carry none. Constructors now documented. | Retain. |
| `MainKey`, `mainKey`, `MainKey.better`, `chooseMain` | The SPEC's main-variable rule, read off the terms without building leading coefficients. The degree tie-break is a measured heuristic; issue #12002 proposes an A/B of it. | Retain. |
| `selectedCount`, `maskLevel`, `masksWithCounts`, `singletonMasks`, `masksAtLevel`, `recombinationMasks` | One representative of every proper complementary pair, by increasing smaller-block size, up to `levels` levels; at two images there is none, since the original split is not retried. | Retain. |
| `Grouped`, `groupEntries`, `groupProbe` | Collapse a subset of image factors to a two-image probe. | Retain. |
| `productTestPrime`, `productTestPoint`, `evalModTest`, `word`, `toNat_word`, `ctx`, `Residue`, `one`, `toNat_one`, `powTable`, `powTable_spec`, `powAt`, `toNat_powAt`, `residue`, `toNat_residue`, `toNat_monoFold`, `toNat_termFold`, `evalModTestImpl`, `evalModTest_eq_impl`, `productIs` | The product test that decides which lifts the search accepts: degree sums and two modular evaluations filter, then one exact multiplication decides. The evaluation has a `csimp` word-arithmetic implementation proved equal. | Retain. |
| `liftValidM`, `liftAcceptedM`, `tryGroupedM`, `tryRecombineM`, `tryRecombine`, `tryLiftM`, `tryLift`, `tryProbeM`, `tryProbe`, `tryProbesM`, `ProbeSearch.orElseM`, `tryAcceptedM`, `tryAccepted` | Lifting and recombination at accepted probes. The pure `tryRecombine`, `tryLift` and `tryProbe` are bench- and test-driven. The callerless `liftValid`, `liftAccepted`, `henselConfig`, `tryGrouped`, `tryProbes` and `ProbeSearch.orElse` were deleted. | Retain. |
| `linearPrimitive`, `linearPrimitiveM` | Degree one in some variable with content one there: the target is irreducible without a point search. | Added. |
| `LowerProgress`, `LowerFactor`, `embedFactors`, `splitAt`, `factorQueue`, `factorSquarefree`, `factorSquarefreeFast`, `factorSquarefree_eq_fast` | One EEZ step, the same-arity queue, and a squarefree component with its content recursion, with the `csimp` integer fast path. | Retain. |
| `LowerFactorM`, `splitAtM`, `factorQueueM`, `factorSquarefreeM` | Ticked twins of the above. | Retain. |

## Factor (64)

| Declaration | Assessment | Decision |
| --- | --- | --- |
| `Failure` (six constructors), `Partial` (`found`, `reason`, `rand`) | The public failure taxonomy and the checked partial answer. | Retain. |
| `coarseDecomp`, `coarse_checks`, `coarseChecked`, `stopped`, `stoppedWith`, private `normalizedPrimitive_eq_one` | The checked one-block fallback, so every stopped search still returns a checked decomposition. | Retain. |
| `normalizeEntry`, `mergeEntry`, `insertMultiplicity`, `sortFactors`, `normalizeDecomp` | Normalization and merging of repeated factors before the final replay. | Retain. |
| `publicFailure`, `eezFailure` | Translations between the public and component failure taxonomies. | Retain. |
| `Components`, `ComponentsProgress`, `factorComponents`, `factorComponentsM` | Squarefree components in turn, retaining completed work on failure. | Retain. |
| `FactorOpsAt`, `factorBase`, `factorStep`, `factorStepFast`, `factorStep_eq_fast`, `factorOps`, `FactorOpsAtM`, `factorStepM`, `factorOpsM` | The arity-indexed recursion, structural in `n`, with its `csimp` fast path and ticked twin. | Retain. |
| `compress`, `expand`, `Failure.expand`, `factorWith`, `factor?`, `factorWithM`, `factorM` | Compression to the occurring variables and the public entry points. `factorM` is what `HexCoverings.Poly.factorsM` calls. | Retain. |
| `IrredError`, `degreeOneCert?`, `imageCertAt?`, `imagePoints`, `imageCert?`, `IrredOpsAt`, `irredBase`, `embedCert?`, `kronCert?`, `irredStep`, `irredOps`, `irredCert?` | Certificate production by route priority, structural in the arity. | Retain. |
| `certifyFactors`, `completeWith`, `complete?` | Complete answers: factor, then certify each factor. | Retain. |
