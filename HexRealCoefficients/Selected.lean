/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexRealCoefficients.Field
public import HexNumberFieldTheory.Exact
public import HexNumberFieldTheory.Nearest
public import HexRealFormulaTheory.Semantics

public section

/-! Reconstruct a canonical algebraic number from a checked selected root. -/

namespace Hex.RCF.RealCoefficients.Selected

open Hex

private theorem cast_root {p q : ZPoly} (h : p = q)
    (r : AlgebraicNumber.OrientedIsolation p) :
    (h ▸ r).rep.root = r.rep.root := by
  cases h
  rfl

/-- The canonical algebraic number for the root of `p` selected by the square `s`. -/
@[expose] def algebraic (p : ZPoly) (s : DyadicSquare)
    (hw : atomWitness p s) (hp : (mahlerPrec p : Int) ≤ s.prec)
    (prim : ZPoly.Primitive p) (pos_lc : 0 < p.leadingCoeff)
    (pos_degree : 0 < p.natDegree) (checked : ZPoly.CheckedIrreducible p)
    (squarefree : HasOnlySimpleRoots p) : AlgebraicNumber :=
  AlgebraicNumber.ofNormalized p prim pos_lc pos_degree checked squarefree
    (Field.literalRep p s hw hp)
    (AlgebraicNumber.ofNormalized?_isSome p prim pos_lc pos_degree checked
      squarefree (Field.literalRep p s hw hp))

/-- Canonicalizing a checked selected root retains its defining polynomial. -/
theorem algebraic_p (p : ZPoly) (s : DyadicSquare)
    (hw : atomWitness p s) (hp : (mahlerPrec p : Int) ≤ s.prec)
    (prim : ZPoly.Primitive p) (pos_lc : 0 < p.leadingCoeff)
    (pos_degree : 0 < p.natDegree) (checked : ZPoly.CheckedIrreducible p)
    (squarefree : HasOnlySimpleRoots p) :
    (algebraic p s hw hp prim pos_lc pos_degree checked squarefree).p = p := by
  unfold algebraic
  exact AlgebraicNumber.ofNormalized_p p prim pos_lc pos_degree checked
    squarefree (Field.literalRep p s hw hp) _

/-- `AlgebraicNumber.ofNormalized` built from `rep` has complex value the root of `rep`. -/
theorem normalized_toComplex (p : ZPoly)
    (prim : ZPoly.Primitive p) (pos_lc : 0 < p.leadingCoeff)
    (pos_degree : 0 < p.natDegree) (checked : ZPoly.CheckedIrreducible p)
    (squarefree : HasOnlySimpleRoots p) (rep : RefinedIsolation p)
    (h : (AlgebraicNumber.ofNormalized? p prim pos_lc pos_degree checked
      squarefree rep).isSome) :
    (AlgebraicNumber.ofNormalized p prim pos_lc pos_degree checked squarefree
      rep h).toComplex = rep.root := by
  unfold AlgebraicNumber.ofNormalized
  have hr := AlgebraicNumber.ofNormalized?_toComplex p prim pos_lc pos_degree
    checked squarefree rep (Option.some_get h).symm
  let a := (AlgebraicNumber.ofNormalized? p prim pos_lc pos_degree checked
    squarefree rep).get h
  let hpoly : a.p = p := AlgebraicNumber.ofNormalized?_p p prim pos_lc pos_degree
    checked squarefree rep (Option.some_get h).symm
  change (hpoly ▸ a.isolation).rep.root = _
  exact (cast_root hpoly a.isolation).trans hr

/-- `algebraic p s ...` has complex value the root selected by the square `s`. -/
theorem algebraic_toComplex (p : ZPoly) (s : DyadicSquare)
    (hw : atomWitness p s) (hp : (mahlerPrec p : Int) ≤ s.prec)
    (prim : ZPoly.Primitive p) (pos_lc : 0 < p.leadingCoeff)
    (pos_degree : 0 < p.natDegree) (checked : ZPoly.CheckedIrreducible p)
    (squarefree : HasOnlySimpleRoots p) :
    (algebraic p s hw hp prim pos_lc pos_degree checked squarefree).toComplex =
      (Field.literalRep p s hw hp).root :=
  normalized_toComplex p prim pos_lc pos_degree checked squarefree
    (Field.literalRep p s hw hp) _

/-- Authenticate the selected embedding of a checked normalized construction
using only its original isolation square. Canonicalization is not replayed. -/
theorem normalized_toReal (p : ZPoly)
    (prim : ZPoly.Primitive p) (pos_lc : 0 < p.leadingCoeff)
    (pos_degree : 0 < p.natDegree) (checked : ZPoly.CheckedIrreducible p)
    (squarefree : HasOnlySimpleRoots p) (rep : RefinedIsolation p)
    (h : (AlgebraicNumber.ofNormalized? p prim pos_lc pos_degree checked
      squarefree rep).isSome)
    (hreal : (AlgebraicNumber.ofNormalized p prim pos_lc pos_degree checked
      squarefree rep h).isReal = true)
    (q : ZPoly) (hpoly : p = q)
    (s : DyadicSquare) (hw : atomWitness q s)
    (hp : (mahlerPrec q : Int) ≤ s.prec) (hs : rep.1.square = s) :
    (Field.literalRep q s hw hp).root.re =
      (RealAlgebraicNumber.ofAlgebraic
        (AlgebraicNumber.ofNormalized p prim pos_lc pos_degree checked
          squarefree rep h) hreal).toReal := by
  subst q
  subst s
  have hr : (Field.literalRep p rep.1.square hw hp).root = rep.root := by
    change HexRootsTheory.SimpleRoot.rootOf
      (SimpleRoot.mk (Field.literalRep p rep.1.square hw hp)) = _
    rw [Field.literalRep_mk, HexRootsTheory.SimpleRoot.ofSquare_mk]
    rfl
  change _ = (AlgebraicNumber.ofNormalized p prim pos_lc pos_degree checked
    squarefree rep h).toComplex.re
  rw [normalized_toComplex, hr]

/-- The real version retains the selected complex root, rather than taking
an arbitrary conjugate or projecting a nonreal value. -/
@[expose] def real (p : ZPoly) (s : DyadicSquare)
    (hw : atomWitness p s) (hp : (mahlerPrec p : Int) ≤ s.prec)
    (prim : ZPoly.Primitive p) (pos_lc : 0 < p.leadingCoeff)
    (pos_degree : 0 < p.natDegree) (checked : ZPoly.CheckedIrreducible p)
    (squarefree : HasOnlySimpleRoots p) (hreal : s.meetsRealAxis = true) :
    RealAlgebraicNumber :=
  RealAlgebraicNumber.ofAlgebraic
    (algebraic p s hw hp prim pos_lc pos_degree checked squarefree) (by
      rw [AlgebraicNumber.isReal_iff, algebraic_toComplex]
      exact Field.literalRep_real p s hw hp hreal)

/-- `real p s ...` has real value the real part of the root selected by the square `s`. -/
theorem real_toReal (p : ZPoly) (s : DyadicSquare)
    (hw : atomWitness p s) (hp : (mahlerPrec p : Int) ≤ s.prec)
    (prim : ZPoly.Primitive p) (pos_lc : 0 < p.leadingCoeff)
    (pos_degree : 0 < p.natDegree) (checked : ZPoly.CheckedIrreducible p)
    (squarefree : HasOnlySimpleRoots p) (hreal : s.meetsRealAxis = true) :
    (real p s hw hp prim pos_lc pos_degree checked squarefree hreal).toReal =
      (Field.literalRep p s hw hp).root.re := by
  apply Complex.ofReal_injective
  rw [RealAlgebraicNumber.ofReal_toReal]
  change (algebraic p s hw hp prim pos_lc pos_degree checked squarefree).toComplex = _
  rw [algebraic_toComplex]
  exact Complex.ext rfl (Field.literalRep_real p s hw hp hreal)

/-- The real projection of a checked isolating square's centre names the same
canonical algebraic number through the nearest-root interface. -/
theorem real_rootNear (p : ZPoly) (s : DyadicSquare)
    (hw : atomWitness p s) (hp : (mahlerPrec p : Int) ≤ s.prec)
    (prim : ZPoly.Primitive p) (pos_lc : 0 < p.leadingCoeff)
    (pos_degree : 0 < p.natDegree) (checked : ZPoly.CheckedIrreducible p)
    (squarefree : HasOnlySimpleRoots p) (hreal : s.meetsRealAxis = true) :
    p.rootNear s.re.toRat 0 =
      (real p s hw hp prim pos_lc pos_degree checked squarefree hreal).toAlgebraic := by
  let rep := Field.literalRep p s hw hp
  let a := real p s hw hp prim pos_lc pos_degree checked squarefree hreal
  have hap : a.toAlgebraic.p = p :=
    algebraic_p p s hw hp prim pos_lc pos_degree checked squarefree
  have hav : a.toAlgebraic.toComplex = rep.root := by
    change (algebraic p s hw hp prim pos_lc pos_degree checked squarefree).toComplex = _
    exact algebraic_toComplex p s hw hp prim pos_lc pos_degree checked squarefree
  have hb := Field.literalRep_bounds p s hw hp
  have hleft : (((s.re - s.radiusHi).toRat : Rat) : ℝ) =
      ((s.re.toRat : Rat) : ℝ) - ((s.radiusHi.toRat : Rat) : ℝ) := by
    change HexRootsTheory.Dyadic.toReal (s.re - s.radiusHi) =
      HexRootsTheory.Dyadic.toReal s.re - HexRootsTheory.Dyadic.toReal s.radiusHi
    exact HexRootsTheory.Dyadic.toReal_sub s.re s.radiusHi
  have hright : (((s.re + s.radiusHi).toRat : Rat) : ℝ) =
      ((s.re.toRat : Rat) : ℝ) + ((s.radiusHi.toRat : Rat) : ℝ) := by
    change HexRootsTheory.Dyadic.toReal (s.re + s.radiusHi) =
      HexRootsTheory.Dyadic.toReal s.re + HexRootsTheory.Dyadic.toReal s.radiusHi
    exact HexRootsTheory.Dyadic.toReal_add s.re s.radiusHi
  rw [hleft, hright] at hb
  have habs : |((s.re.toRat : Rat) : ℝ) - rep.root.re| <
      ((s.radiusHi.toRat : Rat) : ℝ) := by
    exact abs_lt.mpr ⟨by linarith [hb.2], by linarith [hb.1]⟩
  have hbound : HexRootsTheory.Dyadic.toReal s.radiusHi ≤
      (2 : ℝ) ^ (-(mahlerPrec p : ℤ)) * (1449 / 1024 : ℝ) := by
    rw [HexRootsTheory.DyadicSquare.radiusHi_eq,
      HexRootsTheory.DyadicSquare.halfWidth_eq]
    have hsqrt : HexRootsTheory.Dyadic.toReal Hex.sqrt2Hi =
        (1449 / 1024 : ℝ) := by
      norm_num [Hex.sqrt2Hi, HexRootsTheory.Dyadic.toReal_ofIntWithPrec]
    rw [hsqrt]
    apply mul_le_mul_of_nonneg_right _ (by norm_num)
    apply zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
    omega
  -- The nearest-root bound allows twice the separation unit.
  have hgap : ((s.radiusHi.toRat : Rat) : ℝ) <
      2 * ((2 : ℝ) ^ (-(mahlerPrec p : ℤ)) * (1449 / 1024)) := by
    change HexRootsTheory.Dyadic.toReal s.radiusHi < _
    have hpos : 0 <
        (2 : ℝ) ^ (-(mahlerPrec p : ℤ)) * (1449 / 1024) := by positivity
    linarith
  have hrealroot : rep.root.im = 0 := Field.literalRep_real p s hw hp hreal
  have hroot : rep.root = ((rep.root.re : ℝ) : ℂ) := by
    apply Complex.ext
    · simp
    · simpa using hrealroot
  have hpoint : AlgebraicNumber.point s.re.toRat 0 =
      (((s.re.toRat : Rat) : ℝ) : ℂ) := by
    simp [AlgebraicNumber.point]
  have hnorm : ‖AlgebraicNumber.point s.re.toRat 0 - a.toAlgebraic.toComplex‖ =
      |((s.re.toRat : Rat) : ℝ) - rep.root.re| := by
    rw [hpoint, hav, hroot, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    simp
  have hclose : ‖AlgebraicNumber.point s.re.toRat 0 - a.toAlgebraic.toComplex‖ <
      2 * ((2 : ℝ) ^ (-(mahlerPrec a.toAlgebraic.p : ℤ)) * (1449 / 1024)) := by
    rw [hnorm, hap]
    exact habs.trans hgap
  have hnear := ZPoly.rootNear_of_close a.toAlgebraic s.re.toRat 0 hclose
  rw [hap] at hnear
  exact hnear

/-- Reconstruct a real element from an ordinary computed field coordinate. -/
def field (p : ZPoly) (s : DyadicSquare)
    (hw : atomWitness p s) (hp : (mahlerPrec p : Int) ≤ s.prec)
    (prim : ZPoly.Primitive p) (pos_lc : 0 < p.leadingCoeff)
    (pos_degree : 0 < p.natDegree) (checked : ZPoly.CheckedIrreducible p)
    (squarefree : HasOnlySimpleRoots p) (hreal : s.meetsRealAxis = true)
    (v : QAdjoin (real p s hw hp prim pos_lc pos_degree checked squarefree hreal).toAlgebraic) :
    RealAlgebraicNumber :=
  Coefficients.ofField (real p s hw hp prim pos_lc pos_degree checked squarefree hreal) v

/-- The literal power-basis generator evaluates to the selected real root. -/
theorem generator_value (p : ZPoly) (s : DyadicSquare)
    (hw : atomWitness p s) (hp : (mahlerPrec p : Int) ≤ s.prec)
    (hreal : s.meetsRealAxis = true) :
    Field.value (Field.literalRep p s hw hp)
        (PolyQuot.ofSquare p s (DensePoly.ofList [0, 1]) hw hp) =
      (Field.literalRep p s hw hp).root.re := by
  let rep := Field.literalRep p s hw hp
  apply Complex.ofReal_injective
  rw [Field.value_complex rep (Field.literalRep_mk p s hw hp)
    (Field.literalRep_real p s hw hp hreal)]
  change Polynomial.eval₂ (algebraMap ℚ ℂ) rep.root
    (HexPolyTheory.toPolynomial
      (PolyQuot.reduceCoeffs p (DensePoly.ofList [0, 1]))) =
      ((rep.root.re : ℝ) : ℂ)
  rw [PolyQuot.eval_reduceCoeffs]
  have hX : HexPolyTheory.toPolynomial (DensePoly.ofList ([0, 1] : List Rat)) =
      Polynomial.X := by
    ext n
    rw [HexPolyTheory.coeff_toPolynomial, Polynomial.coeff_X]
    simp only [DensePoly.coeff_ofList]
    rcases n with _ | _ | n <;> simp [List.getD]; rfl
  rw [hX, Polynomial.eval₂_X]
  exact Complex.ext rfl (Field.literalRep_real p s hw hp hreal)

/-- Literal fixed-field coordinates retain the value of their unreduced
rational polynomial at the selected root. -/
theorem value_ofSquare (p : ZPoly) (s : DyadicSquare)
    (hw : atomWitness p s) (hp : (mahlerPrec p : Int) ≤ s.prec)
    (hreal : s.meetsRealAxis = true) (f : DensePoly Rat) :
    Field.value (Field.literalRep p s hw hp)
        (PolyQuot.ofSquare p s f hw hp) =
      (LiteralSign.realPoly f).eval (Field.literalRep p s hw hp).root.re := by
  let rep := Field.literalRep p s hw hp
  have hpoly : LiteralSign.realPoly f =
      (HexPolyTheory.toPolynomial f).map (Rat.castHom ℝ) := by
    ext i
    simp [LiteralSign.realPoly]
  apply Complex.ofReal_injective
  rw [Field.value_complex rep (Field.literalRep_mk p s hw hp)
    (Field.literalRep_real p s hw hp hreal)]
  change (HexPolyTheory.toPolynomial (PolyQuot.reduceCoeffs p f)).eval₂
      (algebraMap Rat ℂ) rep.root =
    (((LiteralSign.realPoly f).eval rep.root.re : ℝ) : ℂ)
  rw [PolyQuot.eval_reduceCoeffs, hpoly, Polynomial.eval_map]
  have he : (rep.root.re : ℂ) = rep.root :=
    Complex.ext rfl (Field.literalRep_real p s hw hp hreal).symm
  calc
    (HexPolyTheory.toPolynomial f).eval₂ (algebraMap Rat ℂ) rep.root =
        (HexPolyTheory.toPolynomial f).eval₂
          (Complex.ofRealHom.comp (Rat.castHom ℝ))
          (Complex.ofRealHom rep.root.re) := by rw [← he]; rfl
    _ = Complex.ofRealHom
        ((HexPolyTheory.toPolynomial f).eval₂ (Rat.castHom ℝ) rep.root.re) :=
      (Polynomial.hom_eval₂ (HexPolyTheory.toPolynomial f)
        (Rat.castHom ℝ) Complex.ofRealHom rep.root.re).symm

/-- A computed coordinate in the generated field has the value certified by
the literal coordinate polynomial at the same selected root. -/
theorem field_toReal (p : ZPoly) (s : DyadicSquare)
    (hw : atomWitness p s) (hp : (mahlerPrec p : Int) ≤ s.prec)
    (prim : ZPoly.Primitive p) (pos_lc : 0 < p.leadingCoeff)
    (pos_degree : 0 < p.natDegree) (checked : ZPoly.CheckedIrreducible p)
    (squarefree : HasOnlySimpleRoots p) (hreal : s.meetsRealAxis = true)
    (v : QAdjoin (real p s hw hp prim pos_lc pos_degree checked squarefree hreal).toAlgebraic)
    (f : DensePoly Rat) (hcoeff : v.coeffs = f) :
    (field p s hw hp prim pos_lc pos_degree checked squarefree hreal v).toReal =
      Field.value (Field.literalRep p s hw hp)
        (PolyQuot.ofSquare p s f hw hp) := by
  rw [field, Coefficients.ofField_toReal, real_toReal, hcoeff]
  have hmap : LiteralSign.realPoly f =
      (HexPolyTheory.toPolynomial f).map (Rat.castHom ℝ) := by
    ext i
    simp [LiteralSign.realPoly]
  calc
    (HexPolyTheory.toPolynomial f).eval₂ (Rat.castHom ℝ)
        (Field.literalRep p s hw hp).root.re =
        (LiteralSign.realPoly f).eval (Field.literalRep p s hw hp).root.re := by
      rw [hmap, Polynomial.eval_map]
    _ = _ := (value_ofSquare p s hw hp hreal f).symm

/-- The selected field constructor preserves evaluation of its rational
coordinates at the selected generator. -/
theorem field_eval (p : ZPoly) (s : DyadicSquare)
    (hw : atomWitness p s) (hp : (mahlerPrec p : Int) ≤ s.prec)
    (prim : ZPoly.Primitive p) (pos_lc : 0 < p.leadingCoeff)
    (pos_degree : 0 < p.natDegree) (checked : ZPoly.CheckedIrreducible p)
    (squarefree : HasOnlySimpleRoots p) (hreal : s.meetsRealAxis = true)
    (value : QAdjoin
      (real p s hw hp prim pos_lc pos_degree checked squarefree hreal).toAlgebraic)
    (f : DensePoly Rat) (hcoeff : value.coeffs = f) :
    (LiteralSign.realPoly f).eval
        (real p s hw hp prim pos_lc pos_degree checked squarefree hreal).toReal =
      (field p s hw hp prim pos_lc pos_degree checked squarefree hreal value).toReal := by
  rw [real_toReal, field_toReal p s hw hp prim pos_lc pos_degree checked
    squarefree hreal value f hcoeff, value_ofSquare p s hw hp hreal f]

/-- When `values 0` is the generator of the field, the valuation given by `values` is the
one-coordinate valuation at `real p s ...`. -/
theorem valuation (p : ZPoly) (s : DyadicSquare)
    (hw : atomWitness p s) (hp : (mahlerPrec p : Int) ≤ s.prec)
    (prim : ZPoly.Primitive p) (pos_lc : 0 < p.leadingCoeff)
    (pos_degree : 0 < p.natDegree) (checked : ZPoly.CheckedIrreducible p)
    (squarefree : HasOnlySimpleRoots p) (hreal : s.meetsRealAxis = true)
    (values : Fin 1 → PolyQuot p (SimpleRoot.ofSquare p s hw hp))
    (hvalue : values 0 = PolyQuot.ofSquare p s (DensePoly.ofList [0, 1]) hw hp) :
    (fun i => Field.value (Field.literalRep p s hw hp) (values i)) =
      Hex.RealFormula.append Fin.elim0
        (real p s hw hp prim pos_lc pos_degree checked squarefree hreal).toReal := by
  funext i
  fin_cases i
  simpa [hvalue, Hex.RealFormula.append] using
    (generator_value p s hw hp hreal).trans
      (real_toReal p s hw hp prim pos_lc pos_degree checked squarefree hreal).symm

/-- When `values 0` has the coordinates `f` of `v`, the valuation given by `values` is the
one-coordinate valuation at the real value of `field p s ... v`. -/
theorem field_valuation (p : ZPoly) (s : DyadicSquare)
    (hw : atomWitness p s) (hp : (mahlerPrec p : Int) ≤ s.prec)
    (prim : ZPoly.Primitive p) (pos_lc : 0 < p.leadingCoeff)
    (pos_degree : 0 < p.natDegree) (checked : ZPoly.CheckedIrreducible p)
    (squarefree : HasOnlySimpleRoots p) (hreal : s.meetsRealAxis = true)
    (v : QAdjoin (real p s hw hp prim pos_lc pos_degree checked squarefree hreal).toAlgebraic)
    (f : DensePoly Rat) (hcoeff : v.coeffs = f)
    (values : Fin 1 → PolyQuot p (SimpleRoot.ofSquare p s hw hp))
    (hvalue : values 0 = PolyQuot.ofSquare p s f hw hp) :
    (fun i => Field.value (Field.literalRep p s hw hp) (values i)) =
      Hex.RealFormula.append Fin.elim0
        (field p s hw hp prim pos_lc pos_degree checked squarefree hreal v).toReal := by
  funext i
  fin_cases i
  simpa [hvalue, Hex.RealFormula.append] using
    (field_toReal p s hw hp prim pos_lc pos_degree checked squarefree hreal v f hcoeff).symm

end Hex.RCF.RealCoefficients.Selected
