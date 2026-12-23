# HexReflectTheory declaration review

This review covers the six modules of `HexReflectTheory`, private helpers included. Each heading counts the module's handwritten inventory entries (`generated: false` in the [inventory](declaration-use.json)). The [zero-reference dispositions](zero-references.md) give the evidence for the eleven entries with no named user.

HexReflectTheory has no standalone symbolic algorithm. Its definitions are evaluation homomorphisms, the residue provider, the signed residue representative `signedResidue` and two display metaprograms, which run in Lean at elaboration time; everything else is a theorem.

## Carrier (2)

| Declaration | Assessment | Decision |
| --- | --- | --- |
| `coeffLaws_ofRingHom` | Builds the provider's `CoeffLaws` from any Mathlib ring homomorphism that agrees with the integer cast. The one bridge every correspondence theorem uses. | Retain. |
| `isCharP_of_charP` | Mathlib `CharP` evidence in the Grind form characteristic-aware normalization reads. Used by conformance and the manual. | Retain. |

## Correspondence (11)

| Declaration | Assessment | Decision |
| --- | --- | --- |
| `eval₂_ringHom_ofIntTerms`, `eval₂_ringHom_ofIntTermsC` | The general ring-homomorphism form of the conversion theorem, without and with characteristic. Phase 6 drops an unused `[DecidableEq C]` from both. | Retain. |
| `eval₂_equiv_ringHom_ofIntTerms`, `eval₂_equiv_ringHom_ofIntTermsC` | The same statements transported through `HexMvPolyTheory.equiv` to `MvPolynomial.eval₂`. | Retain. |
| `eval₂_congr` | `Hex.MvPoly.eval₂` reads only zero, one, addition and multiplication, so two rings agreeing on those evaluate alike; the bridge for the classified-ring theorems. | Retain. |
| `eval₂_equiv_classified`, `eval₂_equiv_classifiedC` | The correspondence for the provider's exact classified Grind ring (SPEC). | Retain; see the dispositions. |
| `eval₂_intCastRingHom_ofIntTerms` | The integer-cast specialization used by the `aeval` form. | Retain. |
| `eval₂_equiv_ofIntTerms`, `eval₂_equiv_ofIntTermsC`, `aeval_algEquiv_ofIntTerms` | The `MvPolynomial` conversion theorem in the forms the SPEC, README and manual state. | Retain; see the dispositions. |

## Display (7)

| Declaration | Assessment | Decision |
| --- | --- | --- |
| `prod_pow_getD`, `eval_cons`, `eval_nil` | The `simp` set `displayPolynomial` uses to rewrite a quoted polynomial's evaluation term by term in the source atoms. | Retain. |
| `signedResidue`, `residue_signed` | The signed representative of a residue coefficient and the theorem that displaying it preserves the interpretation in characteristic `p`. | Retain. |
| `displayPolynomial`, `closedNormNum` | The shared side-condition display and closed-numeral normalizer of the rank and determinantal-ideal frontends, both of which call them. | Retain. |

## Kernel (16)

| Declaration | Assessment | Decision |
| --- | --- | --- |
| private `zeroExp_getD`, `unitExp_getD`, `mono_unitExp`, `mono_scaleExp` | Exponent-list facts about the replay's unit and scaled monomials. | Retain. |
| `denote_atom`, `denote_constant`, `pow_halves`, `denote_powBySq`, `denote_scaleExp`, `denote_power` | What each replay primitive denotes; `pow_halves` is the exponent split of repeated squaring, shared with the residue replay. | Retain. |
| `hom`, `eval_C`, `eval_X`, `eval_smul` | The sealed environment's evaluation homomorphism and its laws on constants, variables (`@[simp]`, new in Phase 6) and scaling. `eval_ringList` uses `eval_C` and `eval_X` instead of unfolding `hom`; `eval_smul` has no current caller. | Retain; see the dispositions. |
| `eval_ringList`, `eval_checked` | Interpretation of the integer replay, and its transfer to any list that passes structural equality (SPEC). | Retain. |

## KernelResidue (8)

| Declaration | Assessment | Decision |
| --- | --- | --- |
| `homMod`, `eval_XMod` | The evaluation homomorphism in characteristic `p` and its `@[simp]` law on variables, new in Phase 6, which `eval_ringListMod` uses instead of unfolding `homMod`. | Retain. |
| `denote_constantMod`, `denote_atomMod`, `denote_powBySqMod`, `denote_powerMod` | What each residue replay primitive denotes. | Retain. |
| `eval_ringListMod`, `eval_checkedMod` | Interpretation of the residue replay, and its transfer to any list that passes structural equality (SPEC); HexGenericRankTheory applies `eval_checkedMod` in its certificates. | Retain. |

## Residue (11)

| Declaration | Assessment | Decision |
| --- | --- | --- |
| `residueHom`, `residueHom_injective`, `residueHom_apply`, `residueHom_comp`, `residueHom_mvPolynomial`, `residueHom_polynomial` | The interpretation of `ZMod64 p` in a ring of characteristic `p`, its injectivity, evaluation and the polynomial maps it induces (SPEC). | Retain. |
| `residueCoeffLaws`, `residuePrime` | The provider's coefficient laws and its prime-modulus evidence, a Lean proof from `CharP` and `IsDomain`. | Retain. |
| `residueCoefficientsId`, `residueCoeffProvider`, `residueCoefficients` | The provider's identifier, implementation and registration. | Retain. |
