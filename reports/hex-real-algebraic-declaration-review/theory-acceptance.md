# HexRealAlgebraicTheory · Companion declaration review

Source assessment of the 18 production modules at `d93071d21`. The interpretations and
proof transports live in the companion. The field and order instances
explicitly select executable data. The root-driver headline and the
independent scalar and representation obligations have separate statements.

Tables include handwritten structure fields and private helpers. Generated equations,
eliminators and derived projections are covered by their owning declarations. Source
counts include the private helpers omitted from the environment inventory. [HexRealAlgebraicTheory/SPEC/hex-real-algebraic-theory.md](../../HexRealAlgebraicTheory/SPEC/hex-real-algebraic-theory.md)

186 inventory entries and 9 additional private declarations across 18 modules.

## Algebraic · [HexRealAlgebraicTheory/Algebraic.lean](../../HexRealAlgebraicTheory/Algebraic.lean)

| Declaration | Assessment | Decision |
| --- | --- | --- |
| `isAlgebraic` | The stored nonzero integer annihilator gives algebraicity over the rationals. | Retain |
| `range_toReal` | Clearing denominators and selecting a real root proves surjectivity onto exactly the algebraic reals. | Retain |
## Approx · [HexRealAlgebraicTheory/Approx.lean](../../HexRealAlgebraicTheory/Approx.lean)

| Declaration | Assessment | Decision |
| --- | --- | --- |
| `approx_error` / `approx_bound` | The disc radius and requested tolerance bound the real-centre error for every integer precision. | Retain |
| `approx_enclosure` | The same error bound gives both closed endpoints used by rounding. | Retain |
| `rounding_width` | Precision two yields the specific half-unit width needed for the floor candidate proof. | Retain |
## Basic · [HexRealAlgebraicTheory/Basic.lean](../../HexRealAlgebraicTheory/Basic.lean)

| Declaration | Assessment | Decision |
| --- | --- | --- |
| `ofReal_re` | The ambient reality test identifies the complex value with its included real part. | Retain |
| `zero_isReal` / `ofRat_isReal` / `one_isReal` | The canonical constants and rational values are real with unconditional simp statements. | Retain |
| `neg_isReal` / `add_isReal` / `sub_isReal` / `mul_isReal` / `inv_isReal` / `div_isReal` | Operand reality suffices for closure, including total inverse and division at zero. | Retain |
| `natPow_isReal` / `intPow_isReal` / `smul_isReal` | The closure premises refer only to the input value and cover every exponent and rational scalar. | Retain |
| `ofRoot?_eq` | Reference equality covers both successful exactification and early nonreal rejection. | Retain |
| `toReal` / `ofReal_toReal` / `toReal_injective` | The real-coordinate interpretation recovers the ambient complex value by inclusion and reflects equality. | Retain |
| `beq_iff` | Canonical ambient Boolean equality transports to structural subtype equality without a field assumption. | Retain |
| `zero_toAlgebraic` / `ofRat_toAlgebraic` / `one_toAlgebraic` | Simp projection laws fix the canonical representatives of constants and rationals. | Retain |
| `add_toAlgebraic` / `sub_toAlgebraic` / `mul_toAlgebraic` / `div_toAlgebraic` / `neg_toAlgebraic` / `inv_toAlgebraic` | These projection laws prove closure checks preserve the canonical results and currently unfold the notation dictionaries by name. | Retain statements and shorten proofs |
| `natPow_toAlgebraic` / `intPow_toAlgebraic` / `smul_toAlgebraic` | These projection laws eliminate the closure check for the native powers and rational scalar operation. | Retain |
| `zero_toReal` / `ofRat_toReal` / `one_toReal` | These simp laws normalize the interpretation of standard constants and rational construction. | Retain |
| `add_toReal` / `sub_toReal` / `mul_toReal` / `div_toReal` / `neg_toReal` / `inv_toReal` | The real arithmetic simp laws follow from the exact ambient projection and preserve total operations. | Retain |
| `natPow_toReal` / `intPow_toReal` / `pow_toReal` / `zpow_toReal` | Named operations and power notation each have a direct simp rule at their own head. | Retain |
| `smul_toReal` / `qsmul_toReal` | Rational scaling normalizes both the native operation and scalar notation to multiplication by the real cast. | Retain |
| `nsmul_toReal` / `zsmul_toReal` | The explicit notation bridges are useful when applying the laws directly, while Mathlib's scalar-to-product simp rules take precedence. | Retain |
| `compare_eq` / `lt_iff` / `le_iff` | These comparison and order equivalences transport the underlying real comparison and support the field and order dictionaries. | Retain |
## Complex · [HexRealAlgebraicTheory/Complex.lean](../../HexRealAlgebraicTheory/Complex.lean)

| Declaration | Assessment | Decision |
| --- | --- | --- |
| `re_formula` / `im_formula` | Private conjugation identities supply the projection closure proofs and canonical formula equations. | Retain |
| `re_toComplex` / `im_toComplex` | These characterize the ambient projection values on both runtime branches. | Retain |
| `re_toReal` / `im_toReal` | Simp sends the two real-valued projections directly to the corresponding Mathlib coordinates. | Retain |
| `ofReal_toComplex` | Complex interpretation commutes with inclusion via the real interpretation. | Retain |
| `re_toAlgebraic` / `im_toAlgebraic` | Both projection formulas hold for every canonical complex algebraic value, including the fast real branches. | Retain |
| `re_ofReal` / `im_ofReal` | Simp recovers the original real value and a zero imaginary part under inclusion. | Retain |
| `re_add_im` / `ext_re_im` | Reconstruction and extensionality express the two-coordinate description on the canonical carrier. | Retain |
| `re_conj` / `im_conj` | Conjugation fixes the real coordinate and negates the imaginary coordinate. | Retain |
| `re_add` / `im_add` / `re_neg` / `im_neg` / `re_sub` / `im_sub` | Simp pushes projections through linear operations with no reality side conditions. | Retain |
| `re_mul` / `im_mul` | The two product formulas expose the standard coordinate identities without expanding the implementation. | Retain |
| `re_zero` / `im_zero` / `re_one` / `im_one` / `re_I` / `im_I` | These constant rules finish normalization of coordinate expressions. | Retain |
| `le_parts` | Ambient partial order requires ordered real parts and equal imaginary parts. | Retain |
| `ofRealHom` / `ofRealOrder` | Bundling the existing inclusion exposes composition with ambient algebra and order maps. | Retain and add application lemmas |
| `sqrt_ofReal` | Nonnegativity identifies the shared principal square-root branch under inclusion. | Retain |
## Field · [HexRealAlgebraicTheory/Field.lean](../../HexRealAlgebraicTheory/Field.lean)

| Declaration | Assessment | Decision |
| --- | --- | --- |
| `field` | Injective transport supplies field laws using the established correspondence with real arithmetic before the law package exists. | Retain |
| `instField` | Explicit data fields preserve every executable arithmetic operation, cast, scalar action and power. | Retain |
## FieldSign · [HexRealAlgebraicTheory/FieldSign.lean](../../HexRealAlgebraicTheory/FieldSign.lean)

| Declaration | Assessment | Decision |
| --- | --- | --- |
| `signField_spec` | The sign of the selected embedding characterizes the actual fixed-field algorithm. | Retain |
| `signField_eq` | The canonical-sign comparison preserves the exact result of materialization given the stored reality witness. | Retain and add a witness-free corollary |
## Instances · [HexRealAlgebraicTheory/Instances.lean](../../HexRealAlgebraicTheory/Instances.lean)

| Declaration | Assessment | Decision |
| --- | --- | --- |
| `instSemiringOfField` / `instIsPreorderOfLaws` | These local instances pin the dependent parent arguments for the anonymous ordered-ring coherence check. | Retain |
| `orderedCube` | The private compiled regression exercises comparison and powering with primitive instances disabled. | Retain as a compilation regression |
## IntegerRoots · [HexRealAlgebraicTheory/IntegerRoots.lean](../../HexRealAlgebraicTheory/IntegerRoots.lean)

| Declaration | Assessment | Decision |
| --- | --- | --- |
| `mem_realAlgebraicRoots` | Array membership transfers to the underlying complex root enumeration without a nonzero premise. | Retain |
| `mem_realAlgebraicRoots_iff` | Evaluation characterizes membership for nonzero input, excluding the integer convenience API's empty zero case. | Retain |
| `realAlgebraicRoots_nodup` / `realAlgebraicRoots_sorted` | The resulting values are distinct and strictly increasing under exact comparison. | Retain |
| `realAlgebraicRoots_eq_empty` | Natural degree zero covers both zero and nonzero constants for this array API. | Retain |
## Laws · [HexRealAlgebraicTheory/Laws.lean](../../HexRealAlgebraicTheory/Laws.lean)

| Declaration | Assessment | Decision |
| --- | --- | --- |
| `instLaws` | The constructive operations inherit all required proofs from the independently established Mathlib field and order. | Retain |
## Norm · [HexRealAlgebraicTheory/Norm.lean](../../HexRealAlgebraicTheory/Norm.lean)

| Declaration | Assessment | Decision |
| --- | --- | --- |
| `normSq_toReal` / `abs_toReal` | Simp identifies the actual conjugate-product and square-root computations with Mathlib's squared norm and norm. | Retain |
| `normSq_nonneg` / `abs_nonneg` | The represented norms lie in the nonnegative cone of the executable order. | Retain |
| `normSq_eq_zero` / `abs_eq_zero` | Simp reflects vanishing exactly to zero of the canonical complex input. | Retain |
| `normSq_conj` / `abs_conj` / `normSq_mul` / `abs_mul` | Conjugation invariance and multiplicativity normalize exact real norm values. | Retain |
| `abs_sq` | The square identity relates the two native operations, including zero. | Retain |
| `abs_ofReal` | On included real values the complex modulus agrees with executable real absolute value. | Retain |
## Order · [HexRealAlgebraicTheory/Order.lean](../../HexRealAlgebraicTheory/Order.lean)

| Declaration | Assessment | Decision |
| --- | --- | --- |
| `instSemanticBEq` / `instSemanticDecidableEq` | Lower-priority semantic equality witnesses bootstrap the Mathlib order before the core law adapters are available. | Retain |
| `min_toReal` / `max_toReal` | Simp interpretation laws transfer the executable extrema to real extrema. | Retain |
| `linearOrder` / `instLinearOrder` | The transfer supplies proofs and the executable dictionary fixes the order, comparison, decisions and extrema explicitly. | Retain |
| `instIsStrictOrderedRing` | Injective real interpretation witnesses compatibility of the existing order and field operations. | Retain |
| `toRealHom` / `toRealOrderEmbedding` | The bundled maps expose the same injective interpretation for generic algebra and order reasoning. | Retain and add application lemmas |
| `abs_eq` / `abs_toReal` | The first identifies the executable operation with Mathlib notation and the second normalizes its real value. | Retain |
| `sign_eq` | The three signs are characterized by negative, zero and positive real values. | Retain as an explicit case formula |
## Polynomial · [HexRealAlgebraicTheory/Polynomial.lean](../../HexRealAlgebraicTheory/Polynomial.lean)

| Declaration | Assessment | Decision |
| --- | --- | --- |
| `toPolynomial` | Horner interpretation operates on the normalized stored coefficients in the real polynomial ring. | Retain |
| `map_horner` / `map_real_horner` | Private fold inductions transport normalized real coefficients and projected array inputs into the complex polynomial ring. | Retain |
| `map_toPolynomial` / `ofReal_eval` | The map and evaluation equations expose compatibility with complex interpretation. | Retain |
| `toPolynomial_ofArray` | The interpreted normalized array equals its original Horner fold, including trailing zeros. | Retain |
| `toPolynomial_eq_zero` / `natDegree_toPolynomial` | Injective coefficient inclusion preserves and reflects zero and preserves natural degree. | Retain |
| `coeff_real_horner` / `coeff_ofArray` | The private fold proof and public coefficient lemma expose all indices with out-of-range zero. | Retain |
| `ofPolynomial` / `toPolynomial_ofPolynomial` | A finite dense coefficient array represents any Mathlib polynomial and interpretation recovers its coefficient map. | Retain |
## Rational · [HexRealAlgebraicTheory/Rational.lean](../../HexRealAlgebraicTheory/Rational.lean)

| Declaration | Assessment | Decision |
| --- | --- | --- |
| `ofRat_injective` | Exact real interpretation recovers the original rational. | Retain |
| `eq_of_degree_one` / `ofRat_degree` | Linear canonical degree identifies a rational and every rational has linear canonical degree, including zero. | Retain |
| `toRat?_eq_some` | This iff characterizes successful rational recognition and the exact answer in one rewrite. | Retain |
| `squareOrder?_sound` / `searchRat_sound` | An excluding interval certifies the order of the isolated root, and refinement along any schedule keeps the root, so a decided search is sound. | Retain |
| `compareRat_eq` | Comparison with a rational equals comparison with its canonical embedding, on every branch including the fallback. | Retain |
| `ltRat_iff` / `gtRat_iff` | The Boolean wrappers are the strict orders against `ofRat q`. | Retain |
## RealClosed · [HexRealAlgebraicTheory/RealClosed.lean](../../HexRealAlgebraicTheory/RealClosed.lean)

| Declaration | Assessment | Decision |
| --- | --- | --- |
| `isSquare_of_nonneg` | The executable nonnegative square root supplies an actual square witness. | Retain |
| `exists_isRoot_of_odd_natDegree` | Completeness of the finite executable driver recovers a canonical witness from a real root of the interpreted polynomial. | Retain |
| `instIsRealClosed` | Square closure and odd-degree root existence supply the companion instance with independent Lean proofs. | Retain |
## Repr · [HexRealAlgebraicTheory/Repr.lean](../../HexRealAlgebraicTheory/Repr.lean)

| Declaration | Assessment | Decision |
| --- | --- | --- |
| `decimalValue_error` / `digitsFor_bound` | Decimal truncation and the digit budget bound the exact numeric term used by the printer. | Retain |
| `reprTerm` / `reprTerm_eq` | The emitted nearest-root term is modeled numerically and proved to recover the same canonical ambient value. | Retain |
| `repr_isSome` / `repr_roundtrip` | These named contracts prove the emitted checked construction succeeds and returns the original subtype value. | Retain |
## Roots · [HexRealAlgebraicTheory/Roots.lean](../../HexRealAlgebraicTheory/Roots.lean)

| Declaration | Assessment | Decision |
| --- | --- | --- |
| `Contains` / `contains_iff` | Semantic membership ranges over all real values and matches canonical Boolean membership at executable inputs. | Retain |
| `realRoot?_sound` / `realRoot?_complete` | The core selector equation and scalar checked-constructor laws show that success preserves value and count and that a real interpretation supplies an accepted entry. | Retain |
| `contains_realRoots` | Filter and sort preserve precisely the real members of an arbitrary complex root set. | Retain |
| `contains_roots_iff` / `roots_all_iff` | Evaluation and polynomial zero characterize semantic membership and the universal case. | Retain |
| `realRoots_sorted` / `realRoots_noDuplicates` | Nondecreasing order is unconditional on arbitrary arrays and distinctness requires distinct source roots. | Retain |
| `roots_sorted` | Combining these facts gives strict order for the actual root driver. | Retain |
| `findMultiplicity_mem` | The private lookup proof recovers a stored count from pairwise distinct ambient root values. | Retain |
| `roots_multiplicity` / `roots_positive` | Actual entries have the interpreted root multiplicity and positivity follows from their stored witness. | Retain |
| `roots_spec` | The headline assembles the five driver guarantees with no nonzero-input restriction. | Retain |
| `ofArray_roots_finite` | An array with a nonzero entry gives a finite root set, the form HexCoverings needs for coefficient arrays. | Retain |
## Rounding · [HexRealAlgebraicTheory/Rounding.lean](../../HexRealAlgebraicTheory/Rounding.lean)

| Declaration | Assessment | Decision |
| --- | --- | --- |
| `intCast_toReal` | Simp projects executable integer casts to the corresponding real integers. | Retain |
| `rat_floor_bounds` | The private cast lemma supplies the defining real inequalities for executable rational floor. | Retain |
| `floor_enclosure` / `floor_candidates` | Containment and half-unit width give the two consecutive candidate bounds needed by floor. | Retain |
| `floor_bounds` / `floor_toReal` | The defining real inequalities characterize executable floor. The proof uses the core branch equation `floor_of_toRat?_none` for nonrational inputs. | Retain |
| `ceil_toReal` / `ceil_eq` | Rational recognition excludes integers on the nonrational branch and yields the usual real ceiling and negation equations. | Retain |
| `instFloorRing` | Executable floor and ceiling satisfy both Galois connections, with anonymous notation-coherence checks. | Retain |
| `floor_le` / `lt_floor_add_one` / `ceil_bounds` | These transport the defining inequalities back to executable comparison and integer casts. | Retain |
## Sqrt · [HexRealAlgebraicTheory/Sqrt.lean](../../HexRealAlgebraicTheory/Sqrt.lean)

| Declaration | Assessment | Decision |
| --- | --- | --- |
| `complex_sqrt` | The private bridge puts the ambient principal square root on the real nonnegative branch under the stated comparison hypothesis. | Retain |
| `sqrtRoot?_sound` / `sqrtRoot?_isSome` | The internal selector certifies successful values and makes success under nonnegativity explicit. | Retain |
| `sqrt?_isSome` / `sqrt?_eq_none` | The public option succeeds exactly on nonnegative inputs and rejects exactly negative inputs. | Retain |
| `sqrt?_sound` / `sqrt?_eq_some` | Successful output satisfies the square-root conditions and the option equals the total form when nonnegative. | Retain |
| `sqrt_nonneg` / `sqrt_sq` / `sqrt_toReal` | These give the nonnegative branch, square identity and real interpretation of the total operation. | Retain |
| `sqrt_unique` / `sqrt_square` | Uniqueness of the nonnegative root yields absolute value when the input is a square. | Retain |

See the [zero-reference dispositions](zero-references.md)
and [Phase 6 findings](findings.md).
