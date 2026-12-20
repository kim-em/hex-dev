# RationalFn computational declaration review

Scope: the ten production modules of `HexRationalFn` with the module hashes in
[manifest.json](manifest.json). The rows cover all 235 handwritten
declarations (Basic 26, Normalize 27, Arithmetic 39, Field 41, Map 16, Eval 18,
Cert 9, Derivative 13, Split 13, Rat 33), including the 26 named and anonymous
instances and the three private helpers. Generated structure projections,
constructors, recursors, equation lemmas and `_proof_`/`match_` auxiliaries
are covered by the declaration that produces them.

All declarations outside `Rat` are stated over an arbitrary `[Lean.Grind.Field K]
[DecidableEq K]` (with `[Lean.Grind.Field L] [DecidableEq L]` for coefficient
maps); in `Rat`, the common-factor operations are generic and the remaining
declarations are specific to `RationalFn Rat`. No row assumes characteristic zero, a finite field, a specific
multiplication plan or Mathlib. The plan-taking operations `addWith`, `subWith`,
`mulWith`, `divWith`, `powWith`, `polyPowWith`, `derivativeWith`, `splitWith`
and `normalizeWith` each have a `*With_eq` theorem identifying them with the
default-plan operation, so plan choice never changes their values. The
plan-taking helpers `exactWith`, `commonWith`, `cancelWith`, `addCoreWith` and
`certifyWith` have no such theorem. Every specification-level constant replaced at runtime
(`ofPoly`, `0`, `1`, and the `RationalFn Rat` operations `ratAdd`, `ratSub`,
`ratMul`, `ratDiv`) has a `@[csimp]` equation whose axioms are pinned by
`#guard_msgs`.

## Basic

| Declaration | API and proof assessment |
| --- | --- |
| `RationalFn` | Canonical pair with a monic denominator and the monicized-gcd coprimality invariant required by the SPEC. Proof fields carry no runtime data. |
| `ext` | Equality from the two stored polynomials; the ext attribute is the standard extensionality entry point. |
| `instDecidableEq` | Compares the stored coefficient arrays; no polynomial products. |
| `instBEq`, `instLawfulBEq` | `BEq` is the decidable equality; lawfulness is immediate. |
| `den_ne_zero` | Consequence of monicity; the standard nonvanishing fact consumed throughout. |
| `bezout` | Converts the stored gcd invariant into a Bézout `Coprime` witness. This is the form all cancellation proofs use. |
| `ofPoly` | Specification-level polynomial embedding over denominator one; replaced at runtime by `ofPolyImpl` through `ofPoly_eq`. |
| `onePoly` | Builds `#[1]` directly using `zero_ne_one` of the field, avoiding a coefficient zero test at runtime. |
| `onePoly_eq` | Identifies the direct construction with the ordinary polynomial one. |
| `ofPolyImpl` | Runtime implementation of `ofPoly` using `onePoly`. |
| `ofPoly_eq` | `@[csimp]` replacement; the compiler, not a named constant, uses it. |
| `oneImpl`, `zeroImpl` | Runtime one/zero pairs sharing `onePoly` and an empty numerator. |
| `instZero`, `instOne` | Specification-level constants via `ofPoly`. |
| `instZero_eq`, `instOne_eq` | `@[csimp]` replacements identifying the specification and runtime constants. |
| `ofPoly_zero`, `ofPoly_one` | rfl characterizations of the embedding at zero and one. |
| `C`, `X` | Constant and indeterminate, both via `ofPoly`. |
| `eq_iff` | The substantive uniqueness theorem: cross-multiplication equality implies stored equality, using coprimality, monicity and cancellation. Matches the SPEC statement. |
| `ofPoly_injective` | Injectivity of the embedding by numerator projection. |
| `num_eq_zero` | `f.num = 0 ↔ f = 0`, as required by the SPEC. |
| `den_eq_one` | The zero numerator forces denominator one, so zero has a unique representation. |

## Normalize

| Declaration | API and proof assessment |
| --- | --- |
| `defaultCutoff`, `defaultPlan` | Karatsuba plan with schoolbook base case 8, used by every default operation. |
| `exactWith` | Quotient of planned division; the divisibility proof is erased. |
| `exact_spec` | Exact division reconstructs the dividend; the essential correctness law. |
| `exact_ne_zero` | Nonzero dividend gives a nonzero quotient; supplies the denominator premise. |
| `commonWith` | Monicized planned gcd. |
| `common_eq` | Plan-independence of the common factor. |
| `common_spec` | Nonzero common factor dividing both inputs, given a nonzero right input. Hypothesis is the minimal one for the gcd to be nonzero. |
| `normalizeWith` | Fast paths for denominator one and zero numerator, then gcd cancellation and monic rescaling. Proofs are computed from the same operations that execute. |
| `normalize` | Default-plan normalization. |
| `normalizeWith_one` | Characterizes the denominator-one fast path; SPEC-named. |
| `normalizeWith_spec`, `normalize_spec` | The output represents the input fraction on every branch. |
| `normalize_unique` | Any canonical pair representing the fraction equals the normalization; SPEC-named. |
| `normalizeWith_eq` | Plan-independence of normalization. |
| `normalize_self` | Normalization fixes canonical pairs. |
| `ofFraction?` | Checked construction, rejecting exactly zero denominators (including `0/0`). |
| `ofFraction?_eq_none`, `ofFraction?_eq_some` | Complete characterization of the checked constructor. |
| `normalize_mul` | Common nonzero factors do not change the value. |
| `Cofactors` | Common monic factor plus coprime cofactors with reconstruction proofs. |
| `cancelWith` | Fast path at `q = 1`, otherwise gcd plus two exact divisions. |
| `Cofactors.left_dvd`, `Cofactors.right_dvd` | Cofactors divide their inputs; used by addition and multiplication coprimality proofs. |
| `cancelWith_one` | Characterizes the `q = 1` fast path (no gcd computed); SPEC-named. |
| `Cofactors.monic_left`, `Cofactors.monic_right` | Removing a monic factor preserves monicity; supply the result denominators' monicity. |

## Arithmetic

| Declaration | API and proof assessment |
| --- | --- |
| `ofCoprime` | Constructor from a monic denominator and Bézout witness; all operations build results through it. |
| `neg`, `instNeg` | Negates the numerator only. |
| `add_coprime` | Coprimality of the cross sum with both denominator cofactors; the key lemma for shared-factor addition. |
| `addCoreWith` | Addition cancelling only against the shared denominator factor. |
| `addCoreWith_spec` | Represents the sum of fractions. |
| `addWith`, `instAdd` | Zero, equal-denominator and polynomial fast paths before `addCoreWith`. |
| `addWith_spec`, `add_spec` | Every branch represents the sum. |
| `addWith_eq` | Plan-independence. |
| `subWith`, `instSub`, `subWith_eq` | Subtraction as addition of the negation, plan-independent. |
| `mulWith`, `instMul` | Cross-cancellation before forming products; zero short-circuit. |
| `mulWith_spec`, `mul_spec`, `mulWith_eq` | Represents the product; plan-independent. |
| `inv`, `instInv` | Swaps and rescales a nonzero pair without a gcd; monic-numerator fast path. Total, sending zero to zero. |
| `inv_spec` | Represents the reversed fraction under `f.num ≠ 0`, the necessary hypothesis. |
| `inv_zero` | Totalization at zero (simp). |
| `divWith`, `instDiv`, `divWith_eq` | Division as multiplication by the total inverse; plan-independent. |
| `inv?`, `div?` | Checked operations rejecting exactly a zero argument. |
| `inv?_eq_none`, `div?_eq_none`, `inv?_eq_some`, `div?_eq_some` | Complete characterization of the checked operations. |
| `polyPowWith`, `polyPowWith_eq` | Planned binary powering with its correctness law. |
| `powWith`, `instHPowNat` | Powers numerator and denominator separately (coprimality is preserved), no gcd. |
| `num_pow`, `den_pow`, `powWith_eq` | Exact component characterization of powers; plan-independence. |

## Field

| Declaration | API and proof assessment |
| --- | --- |
| `Represents` | Cross-product presentation relation; the vocabulary for all algebraic laws. |
| `represents_self`, `represents_ofPoly` | rfl base presentations. |
| `Represents.eq` | Two values represented by one presentation with nonzero denominator are equal. |
| `Represents.add`, `Represents.mul`, `Represents.neg` | Operations respect arbitrary (possibly non-reduced) presentations. |
| `add_zero`, `add_comm`, `add_assoc`, `mul_comm`, `mul_assoc`, `mul_one`, `zero_mul`, `left_distrib`, `neg_add_cancel` | Commutative ring axioms on the executable operations, consumed by `instCommRing` and by the companion's `Field.ofMinimalAxioms`. |
| `ofPoly_add`, `ofPoly_mul`, `ofPoly_neg` | The embedding is a ring map. |
| `pow_zero`, `pow_succ` | Power laws of binary powering. |
| `instNatCast`, `instOfNat`, `instIntCast`, `instSMulNat`, `instSMulInt` | Casts route through the executable zero/one and `ofPoly`; smul is cast-multiplication. |
| `natCast_eq` | Identifies the case-split `NatCast` with `ofPoly ∘ Nat.cast`. |
| `instCommRing` | `Lean.Grind.CommRing` on the executable operations. |
| `mul_inv_cancel`, `zero_ne_one`, `inv_inv` | Field axioms; `inv_inv` used for `zpow_neg`. |
| `instHPowInt` | Integer powers by natural power and total inverse. |
| `instField` | `Lean.Grind.Field`, so `RationalFn K` is a valid coefficient field for towers. |
| `C_zero`, `C_one`, `C_add`, `C_sub`, `C_mul`, `C_inv` | The constant embedding is a field map; `C_sub`, `C_mul`, `C_inv` discharge `liftConstants`. |
| `C_injective`, `C_eq_zero_iff` | Injectivity; `C_eq_zero_iff` is the zero-reflection hypothesis of `mapCoeffs`. |

## Map

| Declaration | API and proof assessment |
| --- | --- |
| `mapCoeffs` | Transports both stored polynomials coefficientwise; canonicity is proved from map laws, so no gcd runs. The six hypotheses are exactly those `DensePoly.Interpret` needs for gcd/monicize transport. |
| `mapCoeffs_num`, `mapCoeffs_den` | rfl component characterizations (simp), SPEC-named. |
| `coeff_add` (private) | Derives additivity from subtraction; used by the transport laws. |
| `mapCoeffs_eq_zero`, `mapCoeffs_zero`, `mapCoeffs_one` | Zero preservation and reflection; one. |
| `Represents.mapCoeffs` | Transport of an arbitrary presentation. |
| `mapCoeffs_add`, `mapCoeffs_mul`, `mapCoeffs_neg`, `mapCoeffs_sub`, `mapCoeffs_inv`, `mapCoeffs_div`, `mapCoeffs_C` | Transport is a field homomorphism on the executable operations, including totalized inversion. |
| `liftConstants` | Embeds `RationalFn K` into `RationalFn (RationalFn K)` via `C`; SPEC-named. |

## Eval

| Declaration | API and proof assessment |
| --- | --- |
| `Regular` | Nonvanishing of the canonical denominator. |
| `eval?` | Partial evaluation, `none` exactly at canonical poles. |
| `eval?_eq_some`, `eval?_eq_none` | Complete characterization; `eval?_eq_some` is SPEC-named. |
| `Represents.den_dvd` | Canonical denominator divides any presentation denominator. |
| `Represents.regular`, `Represents.eval` | Evaluation through an arbitrary presentation where its denominator is nonzero. |
| `eval?_normalize` | Normalization evaluates as the input fraction wherever the input denominator is nonzero. |
| `regular_add`, `regular_mul`, `regular_neg`, `regular_sub` | Regularity closure. |
| `eval?_add`, `eval?_mul`, `eval?_neg`, `eval?_sub`, `eval?_inv`, `eval?_div` | Evaluation is a homomorphism on regular points; inverse and division require a nonzero value, the necessary hypothesis. |

## Cert

| Declaration | API and proof assessment |
| --- | --- |
| `Cert` | Proposed pair plus Bézout coefficients. |
| `check` | Decides input validity, monicity, fraction equality and the Bézout identity. |
| `check_iff` | Exact characterization of acceptance. |
| `ofCert` | Construction from an accepted certificate, without Euclidean search. |
| `check_sound` | Accepted certificates equal the unique normalization; SPEC-named. |
| `ofCert?`, `ofCert?_eq_none` | Checked construction and its failure characterization. |
| `certifyWith`, `certify_checks` | Certificate producer and completeness: every produced certificate is accepted. |

## Derivative

| Declaration | API and proof assessment |
| --- | --- |
| `derivativeWith`, `derivative` | Quotient rule followed by normalization. |
| `derivativeWith_spec`, `derivative_spec` | Represents the quotient-rule fraction. |
| `derivativeWith_eq` | Plan-independence. |
| `Represents.derivative` | Quotient rule for an arbitrary presentation. |
| `Represents.eq_of_cross` | Equality from cross-multiplied presentations; a general `Represents` lemma housed in this module because only derivative proofs use it. |
| `poly_derivative_add` (private) | Polynomial derivative additivity, used by `derivative_add`. |
| `derivative_add`, `derivative_mul` | Additivity and Leibniz rule in every characteristic. |
| `derivative_ofPoly`, `derivative_C`, `derivative_X` | Derivative on polynomials, constants and the indeterminate. |

## Split

| Declaration | API and proof assessment |
| --- | --- |
| `Proper` | Numerator degree below denominator degree, zero included. |
| `proper_iff` | Uniform size characterization. |
| `remainder_coprime` | The remainder stays coprime to the denominator, so `splitWith` needs no gcd. |
| `splitWith`, `split` | One division; the proper part reuses the stored denominator. |
| `splitWith_spec`, `split_spec` | Reconstruction plus properness. |
| `den_add_ofPoly` | Adding a polynomial leaves the denominator unchanged. |
| `quotient_unique` (private) | Uniqueness of polynomial division quotient; used by `split_unique`. |
| `split_unique` | Uniqueness of the decomposition; SPEC-named. |
| `splitWith_eq` | Plan-independence. |
| `toPoly?`, `toPoly?_eq_some` | Polynomial recognition by denominator one, characterized exactly. |

## Rat

| Declaration | API and proof assessment |
| --- | --- |
| `LawfulCommon` | The hypothesis that a common-factor function computes the monic gcd; the only premise of the `By` operations. |
| `LawfulCommon.eq_commonWith` | A lawful common-factor function is `commonWith` for every plan, so the `By` operations reduce to the planned ones. |
| `LawfulCommon.spec` | Nonzero common factor dividing both inputs; supplies the divisibility proofs inside `cancelBy` and `normalizeBy`. |
| `cancelBy`, `normalizeBy`, `addCoreBy`, `addBy`, `mulBy` | The bodies of `cancelWith`, `normalizeWith`, `addCoreWith`, `addWith` and `mulWith` with the common factor supplied as an argument. Proofs come from the same operations that execute. |
| `cancelBy_eq`, `normalizeBy_eq`, `addBy_eq`, `mulBy_eq` | Common-factor independence: with a lawful common factor each `By` operation is the planned operation. `addBy_eq` and `mulBy_eq` prove the csimp equations. |
| `ratCommon` | The monic gcd over `Rat` through `ZPoly.ratGcd`: clear denominators, take the modular `ℤ[x]` gcd, return the monic associate. |
| `ratCommon_lawful` | `ZPoly.ratGcd_eq` shows `ratCommon` is lawful. |
| `ratAdd`, `ratSub`, `ratMul`, `ratDiv` | Reducible definitions equal to the default-plan generic operations; the instances use them so that `@[csimp]` can replace them. |
| `ratAddImpl`, `ratSubImpl`, `ratMulImpl`, `ratDivImpl` | Compiled arithmetic: `addBy`/`mulBy` with `ratCommon`; subtraction and division go through negation and inversion as in the generic operations. |
| `ratAdd_csimp`, `ratSub_csimp`, `ratMul_csimp`, `ratDiv_csimp` | `@[csimp]` replacements; axioms pinned by `#guard_msgs`. |
| `instAddRat`, `instSubRat`, `instMulRat`, `instDivRat` | Operator instances for `RationalFn Rat`, definitionally the generic ones. |
| `instFieldRat` | The generic field with the four `RationalFn Rat` operations; definitionally `instField`. |
| `instCommRingRat` | The ring structure of `instFieldRat`, so ring-level users find the same arithmetic. |
| `instFieldRat_eq` | `rfl` identification with `instField`; rewriting with it exposes the coefficient field's instance. |

## Removed

These four declarations were deleted; each former call site now uses the
replacement shown.

| Declaration | Replacement at former call sites |
| --- | --- |
| `inv_ne_zero` (Normalize) | `fun hz => leadingCoeff_ne_zero h (Lean.Grind.Field.inv_eq_zero_iff.mp hz)` in `inv` and, bound once as `hc`, in `normalizeWith`. |
| `exact_remainder` (Normalize) | No call site. `exact_spec` already proves reconstruction from `mod_eq_zero_of_dvd`. |
| `eval_ne_zero_of_dvd` (Eval) | Inlined into its only caller, `Represents.regular`, using `eval_mul_commring`. |
| `remainder_bound` (Split) | `DensePoly.divModWith_size_lt` in `splitWith_spec` and `split_unique`. |
