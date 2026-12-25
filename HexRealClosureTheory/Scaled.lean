/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexRealClosure.Scaled
public import HexPolyTheory.Interpret

public section

/-!
# Interpretation of `Scaled` long division

`Scaled.divMod`, `Scaled.mod`, `Scaled.gcd` and `Scaled.xgcdLeft` return the
same results as the shared `DensePoly` operations for the coefficient division
`a / b := a * b⁻¹`, whose interpretation in a field is ordinary division. So a coefficient interpretation with
`f a = 0 ↔ a = 0` that preserves subtraction, multiplication and inversion
carries `Scaled.divMod` and `Scaled.gcd` to the shared field operations
(`Scaled.map_divMod_eq_divMod`, `Scaled.map_gcd_eq_gcd`) and the gcd to an associate of Mathlib's gcd
(`Scaled.interpret_gcd`). If it also preserves one and addition, it carries the
one-sided extended gcd to an interpreted Bézout identity
(`Scaled.interpret_bezout`).
-/

namespace Hex.RealClosure.Scaled

open HexPolyTheory HexPolyTheory.Interpret

universe u v

variable {E : Type u} {K : Type v} [Zero E] [DecidableEq E]
variable [One E] [Add E] [Sub E] [Mul E] [Inv E]
variable [Field K] [DecidableEq K]
variable (f : E → K) (hz : ∀ a, f a = 0 ↔ a = 0)
variable (h1 : f 1 = 1) (ha : ∀ a b, f (a + b) = f a + f b)
variable (hs : ∀ a b, f (a - b) = f a - f b)
variable (hm : ∀ a b, f (a * b) = f a * f b)
variable (hi : ∀ a, f a⁻¹ = (f a)⁻¹)

omit [Zero E] [DecidableEq E] [One E] [Add E] [Sub E] [DecidableEq K] in
include hm hi in
private theorem mulInv_hom :
    ∀ a b : E, f (a * b⁻¹) = f a / f b := by
  intro a b
  rw [hm, hi, div_eq_mul_inv]

include hs hm hi in
/-- If `f` preserves and reflects zero and preserves subtraction, multiplication and inversion,
mapping coefficients through `f` carries `Scaled.divMod` to `DensePoly.divMod` over `K`. -/
theorem map_divMod_eq_divMod (p q : DensePoly E) :
    let r := divMod p q
    (DensePoly.Interpret.map f hz r.1, DensePoly.Interpret.map f hz r.2) =
      DensePoly.divMod (DensePoly.Interpret.map f hz p) (DensePoly.Interpret.map f hz q) := by
  have hr := mulInv_hom f hm hi
  rw [divMod_eq]
  let := mulInv E
  exact DensePoly.Interpret.map_divMod f hz hs hm hr p q

include hs hm hi in
/-- If `f` preserves and reflects zero and preserves subtraction, multiplication and inversion,
mapping coefficients through `f` carries `Scaled.gcd` to `DensePoly.gcd` over `K`. -/
theorem map_gcd_eq_gcd (p q : DensePoly E) :
    DensePoly.Interpret.map f hz (gcd p q) =
      DensePoly.gcd (DensePoly.Interpret.map f hz p) (DensePoly.Interpret.map f hz q) := by
  have hr := mulInv_hom f hm hi
  rw [gcd_eq]
  let := mulInv E
  exact DensePoly.Interpret.map_gcd f hz hs hm hr p q

include hs hm hi in
/-- `Scaled.gcd` is associated to Mathlib's gcd of the interpretations. -/
theorem interpret_gcd (p q : DensePoly E) :
    Associated (interpret f hz (gcd p q))
      (EuclideanDomain.gcd (interpret f hz p) (interpret f hz q)) := by
  have hr := mulInv_hom f hm hi
  rw [gcd_eq]
  let := mulInv E
  exact HexPolyTheory.Interpret.interpret_gcd f hz hs hm hr p q

include h1 ha hs hm hi in
/-- The left coefficient of `Scaled.xgcdLeft` satisfies an interpreted Bézout
identity with some right coefficient. -/
theorem interpret_bezout (p q : DensePoly E) :
    ∃ t : Polynomial K, interpret f hz (xgcdLeft p q).left * interpret f hz p +
      t * interpret f hz q = interpret f hz (xgcdLeft p q).gcd := by
  have hr := mulInv_hom f hm hi
  rw [xgcdLeft_eq]
  let := mulInv E
  refine ⟨interpret f hz (DensePoly.xgcd p q).right, ?_⟩
  rw [DensePoly.xgcdLeft_left_eq_xgcd, DensePoly.xgcdLeft_gcd_eq_xgcd]
  exact HexPolyTheory.Interpret.interpret_bezout f hz hs hm hr ha h1 p q

end Hex.RealClosure.Scaled
