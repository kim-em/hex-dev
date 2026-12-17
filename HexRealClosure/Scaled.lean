/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexPoly.Euclid.DivGcd
public import HexPoly.Interpret

public section

/-!
# Long division inverting the divisor's leading coefficient once

`Scaled.divMod`, `Scaled.mod`, `Scaled.gcd` and `Scaled.xgcdLeft` compute the
shared `DensePoly` long division, gcd and one-sided extended gcd, but invert the
divisor's leading coefficient once per division and multiply each quotient term
by that inverse, instead of dividing once per quotient term. Over a tower each
coefficient inverse is itself an extended gcd one level down, so this matters
for inversion and Yun's decomposition.

Each operation returns the same result as the shared `DensePoly` operation for the coefficient
division `a / b := a * b⁻¹` (`Scaled.mulInv`; `Scaled.divMod_eq` and the
theorems after it), so the shared interpretation theorems apply unchanged.
Wherever coefficient division agrees with `a * b⁻¹`, as over `Rat`,
`RationalFn Rat` and tower elements, the output is unchanged from the shared
operation (`Scaled.divMod_of_div`, `Scaled.gcd_of_div`, `Scaled.xgcdLeft_of_div`).
-/

namespace Hex.RealClosure.Scaled

universe u v

variable {E : Type u} [Zero E] [DecidableEq E] [One E] [Add E] [Sub E] [Mul E] [Inv E]

/-- Coefficient division through the divisor's inverse, `a / b := a * b⁻¹`. -/
@[expose, reducible] def mulInv (E : Type u) [Mul E] [Inv E] : Div E :=
  ⟨fun a b => a * b⁻¹⟩

/-- Division with remainder, inverting the divisor's leading coefficient once. -/
@[expose] def divMod (p q : DensePoly E) : DensePoly E × DensePoly E :=
  if p.natDegree < q.natDegree then (0, p)
  else
    let s := q.leadingCoeff⁻¹
    DensePoly.divModArray p q (fun coeff => coeff * s)

/-- Remainder only, inverting the divisor's leading coefficient once. -/
@[expose] def mod (p q : DensePoly E) : DensePoly E :=
  if p.natDegree < q.natDegree then p
  else
    let s := q.leadingCoeff⁻¹
    DensePoly.modArray p q (fun coeff => coeff * s)

/-- Euclidean loop of `DensePoly.gcdAux` over `Scaled.mod`. -/
@[expose] def gcdAux (r₀ r₁ : DensePoly E) : Nat → DensePoly E
  | 0 => r₀
  | fuel + 1 => if r₁.isZero then r₀ else gcdAux r₁ (mod r₀ r₁) fuel

/-- The gcd of `DensePoly.gcd`, with one inverse per division. -/
@[expose] def gcd (p q : DensePoly E) : DensePoly E :=
  gcdAux p q (p.size + q.size + 1)

/-- One-sided extended Euclidean loop of `DensePoly.xgcdLeftAux` over
`Scaled.divMod`. -/
@[expose] def xgcdLeftAux (r₀ s₀ r₁ s₁ : DensePoly E) :
    Nat → DensePoly.XGCDLeftResult E
  | 0 => { gcd := r₀, left := s₀ }
  | fuel + 1 =>
    if r₁.isZero then { gcd := r₀, left := s₀ }
    else
      let qr := divMod r₀ r₁
      xgcdLeftAux r₁ s₁ qr.2 (s₀ - qr.1 * s₁) fuel

/-- The one-sided extended gcd of `DensePoly.xgcdLeft`, with one inverse per
division. -/
@[expose] def xgcdLeft (p q : DensePoly E) : DensePoly.XGCDLeftResult E :=
  xgcdLeftAux p 1 q 0 (p.size + q.size + 1)

theorem divMod_eq (p q : DensePoly E) :
    divMod p q = (letI := mulInv E; DensePoly.divMod p q) := by
  unfold divMod DensePoly.divMod
  split
  · rfl
  · rfl

omit [One E] [Add E] in
theorem mod_eq (p q : DensePoly E) :
    mod p q = (divMod p q).2 := by
  unfold mod divMod
  split
  · rfl
  · exact DensePoly.modArray_eq_divModArray_snd p q _

theorem gcdAux_eq (r₀ r₁ : DensePoly E) (fuel : Nat) :
    gcdAux r₀ r₁ fuel = (letI := mulInv E; DensePoly.gcdAux r₀ r₁ fuel) := by
  induction fuel generalizing r₀ r₁ with
  | zero => rfl
  | succ fuel ih =>
    unfold gcdAux DensePoly.gcdAux
    by_cases hr : r₁.isZero = true
    · simp [hr]
    · have hf : r₁.isZero = false := by simpa using hr
      simp only [hf, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte]
      rw [mod_eq, divMod_eq]
      exact ih _ _

theorem gcd_eq (p q : DensePoly E) :
    gcd p q = (letI := mulInv E; DensePoly.gcd p q) :=
  gcdAux_eq p q _

theorem xgcdLeftAux_eq (r₀ s₀ r₁ s₁ : DensePoly E) (fuel : Nat) :
    xgcdLeftAux r₀ s₀ r₁ s₁ fuel =
      (letI := mulInv E; DensePoly.xgcdLeftAux r₀ s₀ r₁ s₁ fuel) := by
  induction fuel generalizing r₀ s₀ r₁ s₁ with
  | zero => rfl
  | succ fuel ih =>
    unfold xgcdLeftAux DensePoly.xgcdLeftAux
    by_cases hr : r₁.isZero = true
    · simp [hr]
    · have hf : r₁.isZero = false := by simpa using hr
      simp only [hf, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte]
      rw [divMod_eq]
      exact ih _ _ _ _

theorem xgcdLeft_eq (p q : DensePoly E) :
    xgcdLeft p q = (letI := mulInv E; DensePoly.xgcdLeft p q) :=
  xgcdLeftAux_eq p 1 q 0 _

/-- The gcd returned by `Scaled.xgcdLeft` is `Scaled.gcd`. -/
theorem xgcdLeft_gcd (p q : DensePoly E) : (xgcdLeft p q).gcd = gcd p q := by
  rw [xgcdLeft_eq, gcd_eq]
  letI := mulInv E
  exact (DensePoly.xgcdLeft_gcd_eq_xgcd p q).trans (DensePoly.xgcd_gcd_eq_gcd p q)

omit [Zero E] [DecidableEq E] [One E] [Add E] [Sub E] in
/-- A coefficient division given by `a * b⁻¹` is `Scaled.mulInv`. -/
private theorem mulInv_of_div [inst : Div E] (h : ∀ a b : E, a / b = a * b⁻¹) :
    mulInv E = inst := by
  obtain ⟨d⟩ := inst
  have hd : (fun a b => a * b⁻¹) = d := funext fun a => funext fun b => (h a b).symm
  subst hd
  rfl

/-- When coefficient division is `a * b⁻¹`, `Scaled.divMod` is `DensePoly.divMod`. -/
theorem divMod_of_div [Div E] (h : ∀ a b : E, a / b = a * b⁻¹) (p q : DensePoly E) :
    divMod p q = DensePoly.divMod p q := by
  rw [divMod_eq, mulInv_of_div h]

/-- When coefficient division is `a * b⁻¹`, `Scaled.gcd` is `DensePoly.gcd`. -/
theorem gcd_of_div [Div E] (h : ∀ a b : E, a / b = a * b⁻¹) (p q : DensePoly E) :
    gcd p q = DensePoly.gcd p q := by
  rw [gcd_eq, mulInv_of_div h]

/-- When coefficient division is `a * b⁻¹`, `Scaled.xgcdLeft` is `DensePoly.xgcdLeft`. -/
theorem xgcdLeft_of_div [Div E] (h : ∀ a b : E, a / b = a * b⁻¹) (p q : DensePoly E) :
    xgcdLeft p q = DensePoly.xgcdLeft p q := by
  rw [xgcdLeft_eq, mulInv_of_div h]

omit [Zero E] [DecidableEq E] [One E] [Add E] [Sub E] [Mul E] [Inv E] in
private theorem field_div {K : Type v} [Lean.Grind.Field K] (a b : K) : a / b = a * b⁻¹ :=
  Lean.Grind.Field.div_eq_mul_inv a b

/-- Over a field `Scaled.gcd` is `DensePoly.gcd`. -/
theorem gcd_field {K : Type v} [Lean.Grind.Field K] [DecidableEq K] (p q : DensePoly K) :
    gcd p q = DensePoly.gcd p q :=
  gcd_of_div field_div p q

/-- Over a field `Scaled.divMod` is `DensePoly.divMod`. -/
theorem divMod_field {K : Type v} [Lean.Grind.Field K] [DecidableEq K] (p q : DensePoly K) :
    divMod p q = DensePoly.divMod p q :=
  divMod_of_div field_div p q

/-- Over a field the quotient of `Scaled.divMod` is polynomial division. -/
theorem div_field {K : Type v} [Lean.Grind.Field K] [DecidableEq K] (p q : DensePoly K) :
    (divMod p q).1 = p / q := by
  rw [divMod_field]
  rfl

section Map

variable {F : Type v} [Zero F] [DecidableEq F] [One F] [Add F] [Sub F] [Mul F] [Inv F]
variable (φ : E → F) (hz : ∀ x, φ x = 0 ↔ x = 0)
variable (hs : ∀ a b, φ (a - b) = φ a - φ b) (hm : ∀ a b, φ (a * b) = φ a * φ b)
variable (hi : ∀ a, φ a⁻¹ = (φ a)⁻¹)

omit [Zero E] [DecidableEq E] [One E] [Add E] [Sub E]
  [Zero F] [DecidableEq F] [One F] [Add F] [Sub F] in
include hm hi in
private theorem mulInv_hom :
    ∀ a b : E, φ (a * b⁻¹) = φ a * (φ b)⁻¹ := by
  intro a b
  rw [hm, hi]

include hs hm hi in
/-- `Scaled.divMod` commutes with a zero-reflecting coefficient interpretation
preserving subtraction, multiplication and inversion. -/
theorem divMod_map (p q : DensePoly E) :
    divMod (DensePoly.Interpret.map φ hz p) (DensePoly.Interpret.map φ hz q) =
      (DensePoly.Interpret.map φ hz (divMod p q).1,
        DensePoly.Interpret.map φ hz (divMod p q).2) := by
  rw [divMod_eq, divMod_eq]
  letI := mulInv E
  letI := mulInv F
  exact (DensePoly.Interpret.map_divMod φ hz hs hm (mulInv_hom φ hm hi) p q).symm

include hs hm hi in
/-- `Scaled.gcd` commutes with a zero-reflecting coefficient interpretation
preserving subtraction, multiplication and inversion. -/
theorem gcd_map (p q : DensePoly E) :
    gcd (DensePoly.Interpret.map φ hz p) (DensePoly.Interpret.map φ hz q) =
      DensePoly.Interpret.map φ hz (gcd p q) := by
  rw [gcd_eq, gcd_eq]
  letI := mulInv E
  letI := mulInv F
  exact (DensePoly.Interpret.map_gcd φ hz hs hm (mulInv_hom φ hm hi) p q).symm

end Map

end Hex.RealClosure.Scaled
