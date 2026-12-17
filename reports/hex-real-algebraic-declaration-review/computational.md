# HexRealAlgebraic · Computational declaration review

Source assessment of the seven production modules at `d93071d21`. The primitives and
compiler substitutions stay in the Mathlib-free library. The companion
proves closure and interpretation and supplies the proof-only law witness.

Tables include handwritten structure fields and private helpers. Generated equations,
eliminators and derived projections are covered by their owning declarations. Source
counts include the private helpers omitted from the environment inventory. [HexRealAlgebraic/SPEC/hex-real-algebraic.md](../../HexRealAlgebraic/SPEC/hex-real-algebraic.md)

| Module | Inventory | Additional private | Total |
| --- | ---: | ---: | ---: |
| `Basic` | 46 | 0 | 46 |
| `Complex` | 4 | 0 | 4 |
| `FieldSign` | 1 | 0 | 1 |
| `Laws` | 50 | 2 | 52 |
| `Norm` | 2 | 0 | 2 |
| `Order` | 26 | 2 | 28 |
| `Roots` | 32 | 0 | 32 |
| Total | 161 | 4 | 165 |

## Basic

[HexRealAlgebraic/Basic.lean](../../HexRealAlgebraic/Basic.lean)

| Declaration | Assessment | Decision |
| --- | --- | --- |
| `RealAlgebraicNumber` / `toAlgebraic` | One canonical ambient value and an erased reality proof give a minimal carrier and an explicit projection. | Retain |
| `ofAlgebraic` / `toAlgebraic_ofAlgebraic` | The proof-taking constructor reuses the canonical value, and the simp projection equation exposes that value. | Retain |
| `ofAlgebraic?` | The checked constructor accepts precisely real ambient inputs.  | Retain |
| `ofRoot?` | The lazy root's stored refinement permits rejection before exactification and the companion proves complete equality with the reference path. | Retain |
| `ofAlgebraic?_isSome` / `ofAlgebraic?_eq_some` | The two simp lemmas expose both success and preservation of the returned underlying value. | Retain |
| `ext` / `ext_iff` | Projection equality determines the subtype and the protected iff exposes this fact without opening the representation. | Retain |
| `zero` | Zero uses the stored canonical zero isolation with a kernel-checked reality proof. | Retain |
| `instZero` / `instInhabited` / `instBEq` | Zero and the default share a representative and Boolean equality delegates to canonical ambient equality. | Retain |
| `Internal.pack` / `pack_val` | One closure check packages each real result and its projection theorem exposes the checked branch under the necessary hypothesis. | Retain |
| `ofRat` | The rational constructor delegates to ambient canonical arithmetic and its companion proves reality and value. | Retain |
| `instOne` / `instNatCast` / `instIntCast` / `instOfNatHAddNatOfNat` | These instances use rational construction and the numeral instance covers numerals from two at low priority. | Retain |
| `add` / `sub` / `mul` / `neg` / `inv` / `div` | One check on each canonical result preserves total-field conventions, with companion projection and interpretation laws. | Retain |
| `natPow` / `intPow` | Both powers reuse the ambient algorithms and check only the result, with companion projection and interpretation laws. | Retain |
| `smul` | Rational scalar multiplication reuses the ambient implementation with companion closure and value lemmas. | Retain |
| `instAdd` / `instSub` / `instMul` / `instNeg` / `instInv` / `instDiv` | Each primitive notation instance directly selects its executable operation. | Retain |
| `instPowNat` / `instPowInt` / `instSMulRat` / `instSMulNat` / `instSMulInt` | The data instances reuse native powers and rational scaling before any law dictionary is selected. | Retain |
| `conj` / `conj_eq` | Canonical conjugation on real inputs is characterized by the simp equation fixing the value. | Retain |
| `approxBall` / `approx` | The two views preserve the complex radius and project the dyadic real centre, respectively, for any integer precision. | Retain |
| `instRepr` | The formatter emits a checked reconstruction and the companion proves the numeric term and fallback invariant. | Retain |
## Complex

[HexRealAlgebraic/Complex.lean](../../HexRealAlgebraic/Complex.lean)

| Declaration | Assessment | Decision |
| --- | --- | --- |
| `ofReal` / `instCoeRealAlgebraicNumber` | The inclusion and coercion reuse the canonical ambient value and the companion identifies its complex interpretation. | Retain |
| `re` / `im` | Each coordinate uses a direct real-input branch and the standard conjugation formula elsewhere, with exact projection laws in Theory. | Retain |
## FieldSign

[HexRealAlgebraic/FieldSign.lean](../../HexRealAlgebraic/FieldSign.lean)

| Declaration | Assessment | Decision |
| --- | --- | --- |
| `signField` | Fixed-field sign stays in the generator's power basis and takes its reality witness from the generator subtype. | Retain |
## Laws

[HexRealAlgebraic/Laws.lean](../../HexRealAlgebraic/Laws.lean)

| Declaration | Assessment | Decision |
| --- | --- | --- |
| `Laws` | This proof-only package states laws over the primitive data and supports the core instances without circular field assumptions. | Retain |
| `Laws.beq_iff` | The field of the law package identifies native Boolean equality with structural equality. | Retain |
| `Laws.add_zero` / `Laws.add_comm` / `Laws.add_assoc` | These addition axioms supply the required identity, symmetry and associativity on executable addition. | Retain |
| `Laws.mul_assoc` / `Laws.mul_one` / `Laws.one_mul` / `Laws.mul_comm` | These multiplication axioms supply the commutative monoid laws on the native product. | Retain |
| `Laws.left_distrib` / `Laws.right_distrib` / `Laws.zero_mul` / `Laws.mul_zero` | The core dictionary consumes both distributive and zero laws directly. | Retain |
| `Laws.pow_zero` / `Laws.pow_succ` | The natural power laws characterize native repeated squaring on all exponents. | Retain |
| `Laws.natCast_zero` / `Laws.natCast_one` / `Laws.natCast_succ` / `Laws.nsmul_eq_mul` | These laws identify casts and scaling with the additive and multiplicative operations. | Retain |
| `Laws.neg_add_cancel` / `Laws.sub_eq_add_neg` / `Laws.neg_zsmul` / `Laws.intCast_neg` | These equations connect executable negation, subtraction, integer scaling and casts. | Retain |
| `Laws.div_eq_mul_inv` / `Laws.zero_ne_one` / `Laws.inv_zero` / `Laws.mul_inv_cancel` | These are the total-field laws, with nonzero required for inverse cancellation. | Retain |
| `Laws.zpow_zero` / `Laws.zpow_succ` / `Laws.zpow_neg` | Zero, natural successors and negative exponents characterize the executable integer power. | Retain |
| `Laws.le_refl` / `Laws.le_trans` / `Laws.le_antisymm` / `Laws.le_total` | These are exactly the linear-order laws for the native relation. | Retain |
| `Laws.lt_iff` / `Laws.compare_ge` | These clauses link strict order and reversed three-way comparison to the native non-strict order. | Retain |
| `Laws.add_le_iff` / `Laws.zero_lt_one` / `Laws.mul_lt_left` / `Laws.mul_lt_right` | Translation reflection, positive one and both monotonicity laws match the ordered-ring adapter. | Retain |
| `instLawfulBEqOfLaws` / `instDecidableEqOfLaws` | The conditional instances certify and decide equality using the same executable Boolean comparison. | Retain |
| `instIsLinearOrderOfLaws` / `instLawfulOrderLTOfLaws` | Both dictionaries transfer the proof package directly to the native order. | Retain |
| `instLawfulOrderBEqOfLaws` / `instLawfulOrderOrdOfLaws` | The adapters identify Boolean equality and both comparison directions with executable inequalities. | Retain |
| `instLawfulOrderLeftLeaningMin` / `instLawfulOrderLeftLeaningMax` | These unconditional instances expose the corresponding branches and left tie convention. | Retain |
| `instFieldOfLaws` | The higher-priority adapter supplies core field proofs and selects the original data instances. | Retain |
| `instOrderedRing` | The higher-priority ordered-ring proof uses the native field and preorder dictionaries. | Retain |
| `fieldCube` / `cube` | The private generic and concrete definitions compile the conditional field power through a real executable call site. | Retain as a compilation regression |
## Norm

[HexRealAlgebraic/Norm.lean](../../HexRealAlgebraic/Norm.lean)

| Declaration | Assessment | Decision |
| --- | --- | --- |
| `normSq` | The conjugate product uses one reality check and the companion identifies the real projection with the squared norm. | Retain |
| `abs` | The real branch reuses real absolute value and the general branch takes a proved available nonnegative square root. | Retain |
## Order

[HexRealAlgebraic/Order.lean](../../HexRealAlgebraic/Order.lean)

| Declaration | Assessment | Decision |
| --- | --- | --- |
| `compare` | The wrapper selects ambient real comparison using canonical equality, interval shortcuts and the exact fallback. | Retain |
| `instOrd` / `instLT` / `instLE` / `instDecidableLT` / `instDecidableLE` | Three-way comparison determines both order predicates and their executable decisions. | Retain |
| `min` / `max` / `instMin` / `instMax` | Both extrema and their instance wrappers preserve the left argument on ties. | Retain |
| `sign` / `abs` | Comparison with zero determines the integer sign and the real absolute value, with semantic laws in Theory. | Retain |
| `linear_coprime` / `linear_pos` | The private lemmas certify reduced coefficients and a positive denominator from primitive positive-leading linear storage. | Retain |
| `toRat?` / `toRat?_formula` | Linear degree selects a reduced rational directly, and the formula theorem opens a quotient proof without runtime normalization. | Retain |
| `floorLowerOf` / `floorUpperOf` / `floorLower` / `floorUpper` | The ball-based endpoint floors serve both the precision-two candidate definitions and the executable floor. | Retain |
| `floor` / `floor_of_toRat?_none` | Rational inputs use rational floor. One enclosure supplies both candidates otherwise, with an exact comparison on demand. The branch law expresses this choice using the named candidates. | Retain |
| `ceil` | Rational ceiling and the nonrational successor-of-floor formula have the independently proved usual ceiling laws. | Retain |
| `squareOrder?` | Reads the order against `q` off the certified real interval of an isolating square when the interval excludes `q`. | Retain |
| `searchRat` | Refines along a target list until the interval excludes `q`, failing on an empty schedule or a failed refinement; the companion proves a decided search sound for any schedule. | Retain |
| `compareRat` | Compares with a rational without constructing `ofRat q` on its fast paths: a rational input compares as a rational, otherwise the stored isolation is probed and refined along targets up to one more than the separation precision of the product with the linear factor, with `compare a (ofRat q)` as the fallback. The companion's `compareRat_eq` identifies it with `compare`. | Retain |
| `ltRat` / `gtRat` | Boolean wrappers of `compareRat`, characterized by `ltRat_iff` and `gtRat_iff`. | Retain |
## Roots

[HexRealAlgebraic/Roots.lean](../../HexRealAlgebraic/Roots.lean)

| Declaration | Assessment | Decision |
| --- | --- | --- |
| `RealAlgebraicPoly` / `RealAlgebraicPoly.toAlgebraic` | The subtype adds just the coefficient reality invariant and exposes the normalized ambient polynomial. | Retain |
| `ofArray` | The constructor normalizes projected coefficients once, with pointwise and Horner interpretation laws in Theory. | Retain |
| `RealAlgebraicPoly.ofAlgebraic?` / `RealAlgebraicPoly.ofAlgebraic?_isSome` / `RealAlgebraicPoly.ofAlgebraic?_eq_some` | Reality of all stored coefficients characterizes success, and the success equation identifies the exact input polynomial by projection. | Retain |
| `RealRootCount` / `RealRootCount.root` / `RealRootCount.multiplicity` / `RealRootCount.multiplicity_pos` | The data fields store an exact real value and a positive count, with the positivity proof erased. | Retain |
| `RealRootSet` | The constructors `.all` and `.finite` preserve universal versus finite membership, and `.finite` accepts any entry array. | Retain |
| `finite?` / `toArray` | The option returns the finite entries or `none` for `.all`. The convenience projection sends `.all` to an empty array. | Retain |
| `contains` | Universal membership is true and finite membership uses canonical Boolean equality, with full semantic correspondence. | Retain |
| `realRoot?` / `realRoot?_eq` | The selector rejects nonreal lazy inputs. Its option-map equation attaches the stored count to the successful real value. | Retain |
| `realRoots` | The reference filter-map and stable nondecreasing sort apply to arbitrary root sets. | Retain |
| `Internal.factorPicker` / `Internal.factorPicker_eq` | The factorization equality justifies reusing the same factor scan, with exact equality when the fallback is the reference selector. | Retain |
| `Internal.parentExact?` / `Internal.parentExact?_eq` | Certified isolation and refinement data permit reuse of parent-root selection, with complete option equality. | Retain |
| `Internal.rootPicker` / `Internal.rootPicker_eq` | These carry factor and isolation witnesses through selection and prove the same result under the reference fallback. | Retain |
| `Internal.rootSelectors` / `Internal.rootSelectors_eq` | Only repeated real parent groups build a shared selector, with a pointwise function equality and a concrete return pair to preserve sharing. | Retain |
| `realRootsImpl` / `realRoots_eq_impl` | The implementation uses the certified selector and the compiler-only equality relates the complete result to the reference. | Retain |
| `roots` | Applying the root filter to the ambient driver preserves zero, completeness, strict order and exact counts by the headline theorem. | Retain |
| `realAlgebraicRoots` | The integer convenience wrapper sorts after filtering and has a separate nonzero-input membership theorem. | Retain |
| `sqrtRoot?` / `sqrt?` | The selector and public option share one computation, with success, failure and correctness exposed in the companion. | Retain |
| `sqrt` | Nonnegativity justifies the successful same computation and the companion supplies uniqueness and the square identity. | Retain |

See the [zero-reference dispositions](zero-references.md)
and [Phase 6 findings](findings.md).
