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
coefficient inverse is itself an inversion one level down (an extended gcd, or a
pseudo-division by a linear remainder, `Algebraic.Element.invert`), so this
matters for inversion and Yun's decomposition.

Each operation returns the same result as the shared `DensePoly` operation for the coefficient
division `a / b := a * b⁻¹` (`Scaled.mulInv`; `Scaled.divMod_eq` and the
theorems after it), so the shared interpretation theorems apply unchanged.
Wherever coefficient division agrees with `a * b⁻¹`, as over `Rat`,
`RationalFn Rat` and tower elements, the output is unchanged from the shared
operation (`Scaled.divMod_of_div`, `Scaled.gcd_of_div`).

The last division of a gcd or extended gcd divides by the gcd itself, so it has
already inverted the gcd's leading coefficient. `Scaled.gcdInv` and
`Scaled.xgcdLeftInv` also return that inverse when a division computed one, and
`Scaled.recip` reuses it, so normalizing the gcd (`Scaled.monicGcd`) or scaling
a Bézout coefficient by it needs no further inverse; with no saved inverse,
`Scaled.recip` inverts the leading coefficient. `Scaled.divModBy` divides
several dividends by one divisor with a single inverse of its leading
coefficient, which removes a repeated inverse whenever more than one of those
divisions would invert. Each variant is
identified with the plain operation (`Scaled.gcdInv_fst`, `Scaled.recip_gcdInv`,
`Scaled.monicGcd_eq`, `Scaled.xgcdLeftInv_fst`, `Scaled.recip_xgcdLeftInv`,
`Scaled.divModBy_inv`).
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

/-- Division with remainder by `q`, multiplying each quotient term by a supplied
`s`, normally `q.leadingCoeff⁻¹` computed once for several dividends. -/
@[expose] def divModBy (s : E) (p q : DensePoly E) : DensePoly E × DensePoly E :=
  if p.natDegree < q.natDegree then (0, p)
  else DensePoly.divModArray p q (fun coeff => coeff * s)

/-- The reciprocal of `r`'s leading coefficient: the inverse a division already
computed for it, if supplied, and otherwise a fresh inverse. -/
@[expose] def recip (r : DensePoly E) : Option E → E
  | some s => s
  | none => r.leadingCoeff⁻¹

/-- `Scaled.mod`, together with the inverse of the divisor's leading coefficient
when the division computed one. -/
@[expose] def modInv (p q : DensePoly E) : DensePoly E × Option E :=
  if p.natDegree < q.natDegree then (p, none)
  else
    let s := q.leadingCoeff⁻¹
    (DensePoly.modArray p q (fun coeff => coeff * s), some s)

/-- `Scaled.divMod`, together with the inverse of the divisor's leading
coefficient when the division computed one. -/
@[expose] def divModInv (p q : DensePoly E) :
    (DensePoly E × DensePoly E) × Option E :=
  if p.natDegree < q.natDegree then ((0, p), none)
  else
    let s := q.leadingCoeff⁻¹
    (DensePoly.divModArray p q (fun coeff => coeff * s), some s)

/-- `Scaled.gcdAux`, also returning the inverse of the gcd's leading coefficient
computed by the last division, if any. `last` is that inverse for `r₀`. -/
@[expose] def gcdAuxInv (r₀ r₁ : DensePoly E) (last : Option E) :
    Nat → DensePoly E × Option E
  | 0 => (r₀, last)
  | fuel + 1 =>
    if r₁.isZero then (r₀, last)
    else
      let m := modInv r₀ r₁
      gcdAuxInv r₁ m.1 m.2 fuel

/-- `Scaled.gcd`, also returning the inverse of its leading coefficient when the
last division computed one; `recip` completes it (`Scaled.recip_gcdInv`). -/
@[expose] def gcdInv (p q : DensePoly E) : DensePoly E × Option E :=
  gcdAuxInv p q none (p.size + q.size + 1)

/-- The monic gcd `DensePoly.monicize (Scaled.gcd p q)`, scaling by the inverse
that the gcd's last division already computed (`Scaled.monicGcd_eq`). -/
@[expose] def monicGcd (p q : DensePoly E) : DensePoly E :=
  let g := gcdInv p q
  if g.1.isZero then 0 else DensePoly.scale (recip g.1 g.2) g.1

/-- `Scaled.xgcdLeftAux`, also returning the inverse of the gcd's leading
coefficient computed by the last division, if any. `last` is that inverse for
`r₀`. -/
@[expose] def xgcdLeftAuxInv (r₀ s₀ r₁ s₁ : DensePoly E) (last : Option E) :
    Nat → DensePoly.XGCDLeftResult E × Option E
  | 0 => ({ gcd := r₀, left := s₀ }, last)
  | fuel + 1 =>
    if r₁.isZero then ({ gcd := r₀, left := s₀ }, last)
    else
      let qr := divModInv r₀ r₁
      xgcdLeftAuxInv r₁ s₁ qr.1.2 (s₀ - qr.1.1 * s₁) qr.2 fuel

/-- `Scaled.xgcdLeft`, also returning the inverse of the gcd's leading coefficient
when the last division computed one; `recip` completes it
(`Scaled.recip_xgcdLeftInv`). -/
@[expose] def xgcdLeftInv (p q : DensePoly E) :
    DensePoly.XGCDLeftResult E × Option E :=
  xgcdLeftAuxInv p 1 q 0 none (p.size + q.size + 1)

omit [One E] [Add E] in
/-- `divModBy` with the inverse of the divisor's leading coefficient is `divMod`. -/
theorem divModBy_inv (p q : DensePoly E) :
    divModBy q.leadingCoeff⁻¹ p q = divMod p q := rfl

omit [One E] [Add E] [Sub E] [Mul E] in
/-- With no saved inverse, `recip` inverts the leading coefficient. -/
theorem recip_none (r : DensePoly E) : recip r none = r.leadingCoeff⁻¹ := rfl

omit [One E] [Add E] in
/-- The remainder returned by `modInv` is `mod`. -/
theorem modInv_fst (p q : DensePoly E) : (modInv p q).1 = mod p q := by
  unfold modInv mod
  split <;> rfl

omit [One E] [Add E] in
/-- Applying `recip q` to the optional inverse returned by `modInv` yields `q.leadingCoeff⁻¹`,
computing it if absent. -/
theorem recip_modInv (p q : DensePoly E) :
    recip q (modInv p q).2 = q.leadingCoeff⁻¹ := by
  unfold modInv
  split <;> rfl

omit [One E] [Add E] in
/-- The quotient and remainder returned by `divModInv` are `divMod`. -/
theorem divModInv_fst (p q : DensePoly E) : (divModInv p q).1 = divMod p q := by
  unfold divModInv divMod
  split <;> rfl

omit [One E] [Add E] in
/-- Applying `recip q` to the optional inverse returned by `divModInv` yields `q.leadingCoeff⁻¹`,
computing it if absent. -/
theorem recip_divModInv (p q : DensePoly E) :
    recip q (divModInv p q).2 = q.leadingCoeff⁻¹ := by
  unfold divModInv
  split <;> rfl

omit [One E] [Add E] in
/-- If `recip r₀ last = r₀.leadingCoeff⁻¹`, the first component equals `gcdAux` at the same fuel,
and `recip` applied to that polynomial and the returned option gives its inverse leading
coefficient. The hypothesis holds for `last = none`. -/
theorem gcdAuxInv_spec (r₀ r₁ : DensePoly E) (last : Option E) (fuel : Nat)
    (h : recip r₀ last = r₀.leadingCoeff⁻¹) :
    (gcdAuxInv r₀ r₁ last fuel).1 = gcdAux r₀ r₁ fuel ∧
      recip (gcdAuxInv r₀ r₁ last fuel).1 (gcdAuxInv r₀ r₁ last fuel).2 =
        (gcdAux r₀ r₁ fuel).leadingCoeff⁻¹ := by
  induction fuel generalizing r₀ r₁ last with
  | zero => exact ⟨rfl, h⟩
  | succ fuel ih =>
    unfold gcdAuxInv gcdAux
    by_cases hr : r₁.isZero = true
    · simpa only [hr, ↓reduceIte, true_and] using h
    · simp only [hr, Bool.false_eq_true, ↓reduceIte]
      rw [← modInv_fst]
      exact ih _ _ _ (recip_modInv r₀ r₁)

omit [One E] [Add E] in
/-- The gcd returned by `gcdInv` is `gcd`. -/
theorem gcdInv_fst (p q : DensePoly E) : (gcdInv p q).1 = gcd p q :=
  (gcdAuxInv_spec p q none _ rfl).1

omit [One E] [Add E] in
/-- Applying `recip` to the computed gcd and the optional inverse returned by `gcdInv` yields the
inverse of the gcd's leading coefficient, computing it if absent. -/
theorem recip_gcdInv (p q : DensePoly E) :
    recip (gcd p q) (gcdInv p q).2 = (gcd p q).leadingCoeff⁻¹ := by
  have h := (gcdAuxInv_spec p q none (p.size + q.size + 1) rfl).2
  rwa [(gcdAuxInv_spec p q none _ rfl).1] at h

omit [One E] [Add E] in
/-- `monicGcd` agrees with `DensePoly.monicize (gcd p q)`: it leaves zero fixed and otherwise
scales by the inverse leading coefficient. -/
theorem monicGcd_eq (p q : DensePoly E) :
    monicGcd p q = DensePoly.monicize (gcd p q) := by
  simp only [monicGcd, DensePoly.monicize, gcdInv_fst, recip_gcdInv]

omit [One E] in
/-- If `recip r₀ last = r₀.leadingCoeff⁻¹`, the first component equals `xgcdLeftAux` at the same
fuel, and `recip` applied to its `gcd` field and the returned option gives the inverse leading
coefficient of that field. The hypothesis holds for `last = none`. -/
theorem xgcdLeftAuxInv_spec (r₀ s₀ r₁ s₁ : DensePoly E) (last : Option E) (fuel : Nat)
    (h : recip r₀ last = r₀.leadingCoeff⁻¹) :
    (xgcdLeftAuxInv r₀ s₀ r₁ s₁ last fuel).1 = xgcdLeftAux r₀ s₀ r₁ s₁ fuel ∧
      recip (xgcdLeftAuxInv r₀ s₀ r₁ s₁ last fuel).1.gcd
          (xgcdLeftAuxInv r₀ s₀ r₁ s₁ last fuel).2 =
        (xgcdLeftAux r₀ s₀ r₁ s₁ fuel).gcd.leadingCoeff⁻¹ := by
  induction fuel generalizing r₀ s₀ r₁ s₁ last with
  | zero => exact ⟨rfl, h⟩
  | succ fuel ih =>
    unfold xgcdLeftAuxInv xgcdLeftAux
    by_cases hr : r₁.isZero = true
    · simpa only [hr, ↓reduceIte, true_and] using h
    · simp only [hr, Bool.false_eq_true, ↓reduceIte]
      rw [← divModInv_fst]
      exact ih _ _ _ _ _ (recip_divModInv r₀ r₁)

/-- The first component of `xgcdLeftInv` is the one-sided extended Euclidean result `xgcdLeft`. -/
theorem xgcdLeftInv_fst (p q : DensePoly E) : (xgcdLeftInv p q).1 = xgcdLeft p q :=
  (xgcdLeftAuxInv_spec p 1 q 0 none _ rfl).1

/-- Applying `recip` to the computed gcd and the optional inverse returned by `xgcdLeftInv`
yields the inverse of the gcd's leading coefficient, computing it if absent. -/
theorem recip_xgcdLeftInv (p q : DensePoly E) :
    recip (xgcdLeft p q).gcd (xgcdLeftInv p q).2 =
      (xgcdLeft p q).gcd.leadingCoeff⁻¹ := by
  have h := (xgcdLeftAuxInv_spec p 1 q 0 none (p.size + q.size + 1) rfl).2
  rwa [(xgcdLeftAuxInv_spec p 1 q 0 none _ rfl).1] at h

/-- `divMod` is `DensePoly.divMod` for the coefficient division `mulInv`. -/
theorem divMod_eq (p q : DensePoly E) :
    divMod p q = (letI := mulInv E; DensePoly.divMod p q) := by
  unfold divMod DensePoly.divMod
  split
  · rfl
  · rfl

omit [One E] [Add E] in
/-- `mod` is the remainder of `divMod`. -/
theorem mod_eq (p q : DensePoly E) :
    mod p q = (divMod p q).2 := by
  unfold mod divMod
  split
  · rfl
  · exact DensePoly.modArray_eq_divModArray_snd p q _

/-- `gcdAux` is `DensePoly.gcdAux` for the coefficient division `mulInv`. -/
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

/-- `gcd` is `DensePoly.gcd` for the coefficient division `mulInv`. -/
theorem gcd_eq (p q : DensePoly E) :
    gcd p q = (letI := mulInv E; DensePoly.gcd p q) :=
  gcdAux_eq p q _

/-- `xgcdLeftAux` is `DensePoly.xgcdLeftAux` for the coefficient division `mulInv`. -/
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

/-- `xgcdLeft` is `DensePoly.xgcdLeft` for the coefficient division `mulInv`. -/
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
theorem divMod_transport (p q : DensePoly E) :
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
theorem gcd_transport (p q : DensePoly E) :
    gcd (DensePoly.Interpret.map φ hz p) (DensePoly.Interpret.map φ hz q) =
      DensePoly.Interpret.map φ hz (gcd p q) := by
  rw [gcd_eq, gcd_eq]
  letI := mulInv E
  letI := mulInv F
  exact (DensePoly.Interpret.map_gcd φ hz hs hm (mulInv_hom φ hm hi) p q).symm

end Map

end Hex.RealClosure.Scaled
