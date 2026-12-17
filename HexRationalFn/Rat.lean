/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexRationalFn.Field
public import HexPolyZGcd.Maximal

public section

/-!
Compiled arithmetic on `RationalFn Rat` through the modular integer gcd.

Addition, subtraction, multiplication and division normalize through the monic
gcd `commonWith` on the branches that need a gcd. Over `Rat` the field Euclidean
algorithm suffers coefficient growth, so compiled code reached through the
`RationalFn Rat` instances computes that gcd with `ZPoly.ratGcd` instead: clear
denominators, take the `ℤ[x]` gcd (the modular dispatcher with its fallback
routes), and return the monic associate. Direct calls to the generic operations,
such as `addWith` or `div?`, keep the generic compiled gcd.

The kernel definitions are unchanged. `cancelBy`, `normalizeBy`, `addBy` and
`mulBy` repeat the bodies of `cancelWith`, `normalizeWith`, `addWith` and
`mulWith` with the common factor supplied as an argument; any lawful common
factor function makes them equal to the originals. The `RationalFn Rat`
instances below use monomorphic operations that unfold to the generic ones, and
`@[csimp]` replaces each of them in compiled code by the version built on
`ZPoly.ratGcd`. The instances have default priority: declared after the generic
instances, they are found first, while a locally raised instance still wins.
-/

namespace Hex.RationalFn

universe u
variable {K : Type u} [Lean.Grind.Field K] [DecidableEq K]
open DensePoly

/-- A function computing the monic gcd of two polynomials. -/
abbrev LawfulCommon (common : DensePoly K → DensePoly K → DensePoly K) : Prop :=
  ∀ p q, common p q = monicize (gcd p q)

/-- Every lawful common-factor function is the planned monic gcd. -/
theorem LawfulCommon.eq_commonWith {common : DensePoly K → DensePoly K → DensePoly K}
    (hc : LawfulCommon common) (plan : MulPlan K) : common = commonWith plan := by
  funext p q
  rw [hc, common_eq]

/-- A lawful common factor with a nonzero right input is nonzero and divides both inputs. -/
theorem LawfulCommon.spec {common : DensePoly K → DensePoly K → DensePoly K}
    (hc : LawfulCommon common) (plan : MulPlan K) (p q : DensePoly K) (hq : q ≠ 0) :
    common p q ≠ 0 ∧ common p q ∣ p ∧ common p q ∣ q := by
  rw [hc.eq_commonWith plan]
  exact common_spec plan p q hq

/-- `cancelWith` with the common factor supplied by `common`. -/
@[expose]
def cancelBy (common : DensePoly K → DensePoly K → DensePoly K) (hc : LawfulCommon common)
    (plan : MulPlan K) (p q : DensePoly K) (hq : q ≠ 0) : Cofactors p q :=
  if hq1 : q = 1 then
    ⟨1, p, 1, monic_one, by grind, by grind, .one_right p⟩
  else
  let d := common p q
  have hd := hc.spec plan p q hq
  ⟨d, exactWith plan p d hd.2.1, exactWith plan q d hd.2.2,
    by change (common p q).Monic
       rw [hc]
       exact monicize_monic (gcd_ne_zero_right p q hq),
    exact_spec plan p d hd.2.1, exact_spec plan q d hd.2.2,
    coprime_cofactors hd.1 (exact_spec plan p d hd.2.1)
      (exact_spec plan q d hd.2.2)
      (by rw [hc]; exact bezout_monicize_gcd p q)⟩

/-- `normalizeWith` with the common factor supplied by `common`. -/
@[expose]
def normalizeBy (common : DensePoly K → DensePoly K → DensePoly K) (hc : LawfulCommon common)
    (plan : MulPlan K) (p q : DensePoly K) (hq : q ≠ 0) : RationalFn K :=
  if q = 1 then ofPoly p else
  if p = 0 then 0 else
    let d := common p q
    have hd := hc.spec plan p q hq
    let a := exactWith plan p d hd.2.1
    let b := exactWith plan q d hd.2.2
    have hb : b ≠ 0 := exact_ne_zero plan q d hd.2.2 hq
    have hab : Coprime a b := coprime_cofactors hd.1
      (exact_spec plan p d hd.2.1) (exact_spec plan q d hd.2.2)
      (by rw [hc]; exact bezout_monicize_gcd p q)
    have hc' : b.leadingCoeff⁻¹ ≠ 0 := fun hz =>
      leadingCoeff_ne_zero hb (Lean.Grind.Field.inv_eq_zero_iff.mp hz)
    ⟨scale b.leadingCoeff⁻¹ a, scale b.leadingCoeff⁻¹ b,
      by rw [scale_inv_eq_monicize hb]; exact monicize_monic hb,
      (coprime_iff _ _).mp
        (((hab.scale_left hc').symm.scale_left hc').symm)⟩

/-- `addCoreWith` with the common factor supplied by `common`. -/
@[expose]
def addCoreBy (common : DensePoly K → DensePoly K → DensePoly K) (hc : LawfulCommon common)
    (plan : MulPlan K) (f g : RationalFn K) : RationalFn K :=
  let h := cancelBy common hc plan f.den g.den g.den_ne_zero
  let t := plan.mul f.num h.right + plan.mul g.num h.left
  if t = 0 then 0 else
    let e := cancelBy common hc plan t h.common (monic_ne_zero h.monic)
    have hed : e.common ∣ g.den :=
      dvd_trans ⟨e.right, e.right_spec⟩ ⟨h.right, h.right_spec⟩
    let d := exactWith plan g.den e.common hed
    have hd : g.den = e.common * d := exact_spec plan g.den e.common hed
    have hde : d = e.right * h.right := by
      apply DensePoly.mul_right_cancel (monic_ne_zero e.monic)
      have hh := h.right_spec
      have he := e.right_spec
      grind
    ofCoprime e.left (plan.mul h.left d)
      (by rw [plan.mul_eq]
          exact mul_monic (h.monic_left f.monic_den) (monic_of_mul e.monic (hd ▸ g.monic_den)))
      (by
        rw [plan.mul_eq, hde]
        have ht : Coprime t h.left ∧ Coprime t h.right := by
          dsimp only [t]
          rw [plan.mul_eq, plan.mul_eq]
          exact add_coprime f g h
        exact (ht.1.of_dvd e.left_dvd (dvd_refl_poly _)).mul_right
          (e.coprime.mul_right (ht.2.of_dvd e.left_dvd (dvd_refl_poly _))))

/-- `addWith` with the common factor supplied by `common`. -/
@[expose]
def addBy (common : DensePoly K → DensePoly K → DensePoly K) (hc : LawfulCommon common)
    (plan : MulPlan K) (f g : RationalFn K) : RationalFn K :=
  if f.num = 0 then g else if g.num = 0 then f else
  if f.den = g.den then normalizeBy common hc plan (f.num + g.num) f.den f.den_ne_zero else
  if hf : f.den = 1 then
    ofCoprime (plan.mul f.num g.den + g.num) g.den g.monic_den (by
      rw [plan.mul_eq]
      have h := g.bezout.add_mul (r := f.num)
      have he : g.num + f.num * g.den = f.num * g.den + g.num := by grind
      rw [he] at h
      exact h)
  else if hg : g.den = 1 then
    ofCoprime (f.num + plan.mul g.num f.den) f.den f.monic_den (by
      rw [plan.mul_eq]; exact f.bezout.add_mul)
  else addCoreBy common hc plan f g

/-- `mulWith` with the common factor supplied by `common`. -/
@[expose]
def mulBy (common : DensePoly K → DensePoly K → DensePoly K) (hc : LawfulCommon common)
    (plan : MulPlan K) (f g : RationalFn K) : RationalFn K :=
  if f.num = 0 ∨ g.num = 0 then 0 else
    let u := cancelBy common hc plan f.num g.den g.den_ne_zero
    let v := cancelBy common hc plan g.num f.den f.den_ne_zero
    ofCoprime (plan.mul u.left v.left) (plan.mul v.right u.right)
      (by rw [plan.mul_eq]; exact mul_monic (v.monic_right f.monic_den) (u.monic_right g.monic_den))
      (by
        rw [plan.mul_eq, plan.mul_eq]
        exact Coprime.mul (f.bezout.of_dvd u.left_dvd v.right_dvd) u.coprime
          v.coprime (g.bezout.of_dvd v.left_dvd u.right_dvd))

/-- A lawful common factor reproduces `cancelWith`. -/
theorem cancelBy_eq {common : DensePoly K → DensePoly K → DensePoly K}
    (hc : LawfulCommon common) (plan : MulPlan K) :
    cancelBy common hc plan = cancelWith plan := by
  have h := hc.eq_commonWith plan
  subst h
  rfl

/-- A lawful common factor reproduces `normalizeWith`. -/
theorem normalizeBy_eq {common : DensePoly K → DensePoly K → DensePoly K}
    (hc : LawfulCommon common) (plan : MulPlan K) :
    normalizeBy common hc plan = normalizeWith plan := by
  have h := hc.eq_commonWith plan
  subst h
  rfl

/-- A lawful common factor reproduces `addWith`. -/
theorem addBy_eq {common : DensePoly K → DensePoly K → DensePoly K}
    (hc : LawfulCommon common) (plan : MulPlan K) :
    addBy common hc plan = addWith plan := by
  have h := hc.eq_commonWith plan
  subst h
  rfl

/-- A lawful common factor reproduces `mulWith`. -/
theorem mulBy_eq {common : DensePoly K → DensePoly K → DensePoly K}
    (hc : LawfulCommon common) (plan : MulPlan K) :
    mulBy common hc plan = mulWith plan := by
  have h := hc.eq_commonWith plan
  subst h
  rfl

/-- The monic gcd over `Rat`, computed by the modular integer gcd. -/
@[expose]
def ratCommon (p q : DensePoly Rat) : DensePoly Rat :=
  ZPoly.ratGcd p q

/-- The modular rational gcd is a lawful common factor. -/
theorem ratCommon_lawful : LawfulCommon ratCommon := fun p q => ZPoly.ratGcd_eq p q

/-- Addition on `RationalFn Rat`, by definition the generic planned sum. -/
@[reducible, expose]
def ratAdd (f g : RationalFn Rat) : RationalFn Rat := addWith defaultPlan f g

/-- Compiled addition on `RationalFn Rat` through the modular integer gcd. -/
def ratAddImpl (f g : RationalFn Rat) : RationalFn Rat :=
  addBy ratCommon ratCommon_lawful defaultPlan f g

/-- Compiled addition on `RationalFn Rat` uses the modular integer gcd. -/
@[csimp] theorem ratAdd_csimp : @ratAdd = @ratAddImpl := by
  funext f g
  simp only [ratAdd, ratAddImpl, addBy_eq]

/-- Subtraction on `RationalFn Rat`, by definition the generic planned difference. -/
@[reducible, expose]
def ratSub (f g : RationalFn Rat) : RationalFn Rat := subWith defaultPlan f g

/-- Compiled subtraction on `RationalFn Rat` through the modular integer gcd. -/
def ratSubImpl (f g : RationalFn Rat) : RationalFn Rat :=
  addBy ratCommon ratCommon_lawful defaultPlan f (-g)

/-- Compiled subtraction on `RationalFn Rat` uses the modular integer gcd. -/
@[csimp] theorem ratSub_csimp : @ratSub = @ratSubImpl := by
  funext f g
  simp only [ratSub, subWith, ratSubImpl, addBy_eq]

/-- Multiplication on `RationalFn Rat`, by definition the generic planned product. -/
@[reducible, expose]
def ratMul (f g : RationalFn Rat) : RationalFn Rat := mulWith defaultPlan f g

/-- Compiled multiplication on `RationalFn Rat` through the modular integer gcd. -/
def ratMulImpl (f g : RationalFn Rat) : RationalFn Rat :=
  mulBy ratCommon ratCommon_lawful defaultPlan f g

/-- Compiled multiplication on `RationalFn Rat` uses the modular integer gcd. -/
@[csimp] theorem ratMul_csimp : @ratMul = @ratMulImpl := by
  funext f g
  simp only [ratMul, ratMulImpl, mulBy_eq]

/-- Division on `RationalFn Rat`, by definition the generic planned quotient. -/
@[reducible, expose]
def ratDiv (f g : RationalFn Rat) : RationalFn Rat := divWith defaultPlan f g

/-- Compiled division on `RationalFn Rat` through the modular integer gcd. -/
def ratDivImpl (f g : RationalFn Rat) : RationalFn Rat :=
  mulBy ratCommon ratCommon_lawful defaultPlan f g⁻¹

/-- Compiled division on `RationalFn Rat` uses the modular integer gcd. -/
@[csimp] theorem ratDiv_csimp : @ratDiv = @ratDivImpl := by
  funext f g
  simp only [ratDiv, divWith, ratDivImpl, mulBy_eq]

/-- Addition on `RationalFn Rat`; definitionally the generic instance. -/
instance instAddRat : Add (RationalFn Rat) := ⟨ratAdd⟩

/-- Subtraction on `RationalFn Rat`; definitionally the generic instance. -/
instance instSubRat : Sub (RationalFn Rat) := ⟨ratSub⟩

/-- Multiplication on `RationalFn Rat`; definitionally the generic instance. -/
instance instMulRat : Mul (RationalFn Rat) := ⟨ratMul⟩

/-- Division on `RationalFn Rat`; definitionally the generic instance. -/
instance instDivRat : Div (RationalFn Rat) := ⟨ratDiv⟩

/-- The field `RationalFn Rat`; definitionally `instField`, with the arithmetic above. -/
instance instFieldRat : Lean.Grind.Field (RationalFn Rat) :=
  { instField with add := ratAdd, sub := ratSub, mul := ratMul, div := ratDiv }

/-- The commutative ring underlying `instFieldRat`. -/
instance instCommRingRat : Lean.Grind.CommRing (RationalFn Rat) :=
  instFieldRat.toCommRing

/-- The `RationalFn Rat` field instance is definitionally the generic one; rewriting with
this exposes the coefficient field's instance as an argument. -/
theorem instFieldRat_eq : instFieldRat = (instField : Lean.Grind.Field (RationalFn Rat)) := rfl

end Hex.RationalFn

/-- info: 'Hex.RationalFn.ratAdd_csimp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hex.RationalFn.ratAdd_csimp
/-- info: 'Hex.RationalFn.ratSub_csimp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hex.RationalFn.ratSub_csimp
/-- info: 'Hex.RationalFn.ratMul_csimp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hex.RationalFn.ratMul_csimp
/-- info: 'Hex.RationalFn.ratDiv_csimp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Hex.RationalFn.ratDiv_csimp
