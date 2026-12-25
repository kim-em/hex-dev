/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexNumberFieldTheory.AdjoinRoot
public import HexRealCoefficients.Coefficients
public import HexRealCoefficients.LiteralSign
public import HexBerlekampZassenhausTheory.FactorSoundness
public import HexBerlekampZassenhausTheory.QuadraticNormIrreducible
public import HexRootsTheory.Conjugate

public section
/-! Real interpretation of coordinates in a fixed number field `PolyQuot p root`
whose selected root is named by a printable dyadic square. `literalRep` rebuilds
the selected root from the square, `value` interprets reduced rational
coordinates at that real root, and the `value_*` lemmas show that it is a ring
homomorphism that reflects zero and computes inverses and quotients.
`checkSignTable` binds rational sign certificates to the defining polynomial and
square, with `checkSignTable_spec` and `checkSignTable_lookup` giving their
meaning; `checkedIrreducible` and `checkedIrreducibleQuadraticNorm` supply the
irreducibility instance, and `ofField_value`, `generator_value` and
`common_value` relate coordinates to the original coefficients. -/

namespace Hex.RCF.RealCoefficients.Field

/-- A short checked irreducibility witness supplies the instance needed for
zero reflection in a literal fixed field. The expensive default factorizer is
used by the soundness theorem, not replayed on this witness. -/
theorem checkedIrreducible (p : ZPoly) (w : ZPoly.IrredWitness)
    (h : ZPoly.checkIrredWitness p w = true) (hd : 0 < p.natDegree) :
    ZPoly.CheckedIrreducible p :=
  .ofIsIrreducible ((ZPoly.isIrreducible_iff p).mpr
    (ZPoly.irreducible_of_checkIrredWitness p w h)) hd

/-- A checked iterated quadratic norm certifies the irreducibility of
multiquadratic common-field polynomials such as the one for `√3 + √2`. -/
theorem checkedIrreducibleQuadraticNorm (p : ZPoly)
    (cert : QuadraticNormCertificate) (h : cert.check p = true)
    (hd : 0 < p.natDegree) : ZPoly.CheckedIrreducible p :=
  .ofIsIrreducible ((ZPoly.isIrreducible_iff p).mpr
    ((ZPoly.Irreducible_iff_polynomialIrreducible p).mpr
      (HexBerlekampZassenhausTheory.irreducible_of_check h))) hd

/-- Rebuild a selected root directly from printable square data. -/
@[expose] def literalRep (p : ZPoly) (s : DyadicSquare)
    (hw : atomWitness p s) (hp : (mahlerPrec p : Int) ≤ s.prec) :
    RefinedIsolation p :=
  ⟨⟨s, .ofWitness hw⟩, hp⟩

/-- The isolating square of `literalRep p s hw hp` is `s`. -/
@[simp] theorem literalRep_square (p : ZPoly) (s : DyadicSquare)
    (hw : atomWitness p s) (hp : (mahlerPrec p : Int) ≤ s.prec) :
    (literalRep p s hw hp).1.square = s := rfl

/-- The literal representative names the same root used by the coordinate field. -/
theorem literalRep_mk (p : ZPoly) (s : DyadicSquare)
    (hw : atomWitness p s) (hp : (mahlerPrec p : Int) ≤ s.prec) :
    SimpleRoot.mk (literalRep p s hw hp) = SimpleRoot.ofSquare p s hw hp := by
  exact (HexRootsTheory.SimpleRoot.ofSquare_mk (literalRep p s hw hp) hw hp).symm

/-- A real-axis square selects a real embedding of its fixed field. -/
theorem literalRep_real (p : ZPoly) (s : DyadicSquare)
    (hw : atomWitness p s) (hp : (mahlerPrec p : Int) ≤ s.prec)
    (hreal : s.meetsRealAxis = true) :
    (literalRep p s hw hp).root.im = 0 :=
  (HexRootsTheory.RefinedIsolation.meetsRealAxis_iff _).mp hreal

/-- The selected real root zeros the rational defining polynomial used by
the sign table. -/
theorem literalRep_root (p : ZPoly) (s : DyadicSquare)
    (hw : atomWitness p s) (hp : (mahlerPrec p : Int) ≤ s.prec)
    (hreal : s.meetsRealAxis = true) :
    (LiteralSign.realPoly (ZPoly.toRatPoly p)).IsRoot
      (literalRep p s hw hp).root.re := by
  let rep := literalRep p s hw hp
  have hr : (rep.root.re : ℂ) = rep.root :=
    Complex.ext rfl (literalRep_real p s hw hp hreal).symm
  have hpoly : (LiteralSign.realPoly (ZPoly.toRatPoly p)).map Complex.ofRealHom =
      HexRootsTheory.toPolyℂ p := by
    ext i
    simp [LiteralSign.realPoly, HexRootsTheory.toPolyℂ]
  have hz := HexRootsTheory.RefinedIsolation.isRoot rep
  apply Complex.ofReal_injective
  change Complex.ofRealHom
    ((LiteralSign.realPoly (ZPoly.toRatPoly p)).eval rep.root.re) = 0
  have heval := Polynomial.eval_map_apply (f := Complex.ofRealHom)
    (p := LiteralSign.realPoly (ZPoly.toRatPoly p)) rep.root.re
  rw [← heval, hpoly]
  change (HexRootsTheory.toPolyℂ p).eval (rep.root.re : ℂ) = 0
  rw [hr]
  exact hz

/-- The square's rational circumscribed radius gives strict open endpoints
for a rational Tarski query at its selected root. -/
theorem literalRep_bounds (p : ZPoly) (s : DyadicSquare)
    (hw : atomWitness p s) (hp : (mahlerPrec p : Int) ≤ s.prec) :
    (((s.re - s.radiusHi).toRat : Rat) : ℝ) <
        (literalRep p s hw hp).root.re ∧
      (literalRep p s hw hp).root.re <
        (((s.re + s.radiusHi).toRat : Rat) : ℝ) := by
  let rep := literalRep p s hw hp
  have hmem : rep.root ∈ HexRootsTheory.DyadicSquare.closedDisc s :=
    HexRootsTheory.RefinedIsolation.root_mem_closedDisc rep
  have hdist : dist rep.root (HexRootsTheory.DyadicSquare.center s) ≤
      HexRootsTheory.DyadicSquare.radius s := by
    simpa only [HexRootsTheory.DyadicSquare.closedDisc,
      Metric.mem_closedBall] using hmem
  have hcenter : (HexRootsTheory.DyadicSquare.center s).re =
      HexRootsTheory.Dyadic.toReal s.re := by
    simp [HexRootsTheory.DyadicSquare.center_eq, Hex.DyadicSquare.center]
  have hreal : |rep.root.re - HexRootsTheory.Dyadic.toReal s.re| ≤
      HexRootsTheory.DyadicSquare.radius s := by
    have h := Complex.abs_re_le_norm
      (rep.root - HexRootsTheory.DyadicSquare.center s)
    rw [Complex.sub_re, hcenter] at h
    rw [dist_eq_norm] at hdist
    exact h.trans hdist
  have hstrict := hreal.trans_lt (HexRootsTheory.DyadicSquare.radius_lt_radiusHi s)
  have hpair := abs_lt.mp hstrict
  have hleft : (((s.re - s.radiusHi).toRat : Rat) : ℝ) =
      HexRootsTheory.Dyadic.toReal s.re -
        HexRootsTheory.Dyadic.toReal s.radiusHi := by
    rw [← HexRootsTheory.Dyadic.toReal_sub]
    rfl
  have hright : (((s.re + s.radiusHi).toRat : Rat) : ℝ) =
      HexRootsTheory.Dyadic.toReal s.re +
        HexRootsTheory.Dyadic.toReal s.radiusHi := by
    rw [← HexRootsTheory.Dyadic.toReal_add]
    rfl
  rw [hleft, hright]
  constructor <;> linarith [hpair.1, hpair.2]

variable {p : ZPoly} {x : SimpleRoot p}

/-- Interpret the existing reduced rational coordinates at a specified real
root. The root and its isolating representative remain explicit parameters. -/
noncomputable def value (rep : RefinedIsolation p) (a : PolyQuot p x) : ℝ :=
  (HexPolyTheory.toPolynomial a.coeffs).eval₂ (Rat.castHom ℝ) rep.root.re

/-- The coordinate polynomial used by literal Tarski queries denotes exactly
the selected real field value. -/
theorem value_realPoly (rep : RefinedIsolation p) (a : PolyQuot p x) :
    value rep a = (LiteralSign.realPoly a.coeffs).eval rep.root.re := by
  have hmap : LiteralSign.realPoly a.coeffs =
      (HexPolyTheory.toPolynomial a.coeffs).map (Rat.castHom ℝ) := by
    ext i
    simp [LiteralSign.realPoly]
  rw [hmap, Polynomial.eval_map]
  rfl

/-- A value converted from an existing fixed number field has exactly the
selected real embedding used by the fixed-field decision procedure. -/
theorem ofField_value (generator : RealAlgebraicNumber)
    (a : QAdjoin generator.toAlgebraic) :
    (Coefficients.ofField generator a).toReal =
      value generator.toAlgebraic.rep a := by
  rw [Coefficients.ofField_toReal]
  rfl

/-- Bind every rational sign certificate to the defining polynomial and the
specific literal square whose root names this field. -/
@[expose] def checkSignTable (p : ZPoly) (s : DyadicSquare)
    (hw : atomWitness p s) (hp : (mahlerPrec p : Int) ≤ s.prec)
    (table : LiteralSign.Table
      (PolyQuot p (SimpleRoot.ofSquare p s hw hp))) : Bool :=
  decide (table.head = ZPoly.toRatPoly p) &&
    decide (table.lower = (s.re - s.radiusHi).toRat) &&
    decide (table.upper = (s.re + s.radiusHi).toRat) &&
    s.meetsRealAxis &&
    table.check PolyQuot.coeffs

/-- Accepted literal signs agree with the selected real embedding of the
field. Missing table entries use the semantic fallback in `Table.sign`. -/
theorem checkSignTable_spec (p : ZPoly) (s : DyadicSquare)
    (hw : atomWitness p s) (hp : (mahlerPrec p : Int) ≤ s.prec)
    (table : LiteralSign.Table
      (PolyQuot p (SimpleRoot.ofSquare p s hw hp)))
    (checked : checkSignTable p s hw hp table = true)
    (a : PolyQuot p (SimpleRoot.ofSquare p s hw hp)) :
    table.sign (value (literalRep p s hw hp)) a =
      (SignType.sign (value (literalRep p s hw hp) a) : Int) := by
  simp only [checkSignTable, Bool.and_eq_true, decide_eq_true_eq] at checked
  obtain ⟨⟨⟨⟨hhead, hlower⟩, hupper⟩, hreal⟩, htable⟩ := checked
  have hx : (LiteralSign.realPoly table.head).IsRoot
      (literalRep p s hw hp).root.re := by
    rw [hhead]
    exact literalRep_root p s hw hp hreal
  have hl : (table.lower : ℝ) < (literalRep p s hw hp).root.re := by
    rw [hlower]
    exact (literalRep_bounds p s hw hp).1
  have hu : (literalRep p s hw hp).root.re < (table.upper : ℝ) := by
    rw [hupper]
    exact (literalRep_bounds p s hw hp).2
  exact table.sign_spec PolyQuot.coeffs (value (literalRep p s hw hp))
    (literalRep p s hw hp).root.re
    hx hl hu
    (fun a => value_realPoly (literalRep p s hw hp) a) htable a

/-- A recorded hit can be used directly by executable consumers without
relying on the semantic fallback for absent table entries. -/
theorem checkSignTable_lookup (p : ZPoly) (s : DyadicSquare)
    (hw : atomWitness p s) (hp : (mahlerPrec p : Int) ≤ s.prec)
    (table : LiteralSign.Table
      (PolyQuot p (SimpleRoot.ofSquare p s hw hp)))
    (checked : checkSignTable p s hw hp table = true)
    (a : PolyQuot p (SimpleRoot.ofSquare p s hw hp)) (observed : Int)
    (hit : table.lookup? a = some observed) :
    observed = (SignType.sign (value (literalRep p s hw hp) a) : Int) := by
  have hs := checkSignTable_spec p s hw hp table checked a
  unfold LiteralSign.Table.sign at hs
  rw [hit] at hs
  exact hs

/-- Real interpretation retains the selected complex embedding when its root
is real. No projection of a nonreal field is admitted by this correspondence. -/
theorem value_complex (rep : RefinedIsolation p) (hrep : SimpleRoot.mk rep = x)
    (hr : rep.root.im = 0) (a : PolyQuot p x) :
    (value rep a : ℂ) = PolyQuot.toComplex a rep hrep := by
  change Complex.ofRealHom
    ((HexPolyTheory.toPolynomial a.coeffs).eval₂ (Rat.castHom ℝ) rep.root.re) = _
  rw [Polynomial.hom_eval₂]
  change (HexPolyTheory.toPolynomial a.coeffs).eval₂
    (Complex.ofRealHom.comp (Rat.castHom ℝ)) (rep.root.re : ℂ) = _
  have he : (rep.root.re : ℂ) = rep.root := Complex.ext rfl hr.symm
  rw [he]
  rfl

/-- The generator of an existing real `QAdjoin` field is interpreted at its
selected real value. This is the one-coefficient bridge used before taking a
common field for several independent coefficients. -/
theorem generator_value (a : RealAlgebraicNumber) :
    value a.toAlgebraic.rep a.toAlgebraic.toQAdjoin = a.toReal := by
  apply Complex.ofReal_injective
  rw [value_complex a.toAlgebraic.rep a.toAlgebraic.rep_mk
    ((AlgebraicNumber.isReal_iff a.toAlgebraic).mp a.property),
    AlgebraicNumber.toQAdjoin_toComplex, RealAlgebraicNumber.ofReal_toReal]

/-- Each coordinate in a checked common number field still denotes its
original real algebraic coefficient. A separate reality check on the chosen
generator rules out silently using a nonreal embedding. -/
theorem common_value (bs : Array RealAlgebraicNumber)
    (hreal : (QAdjoin.common (bs.map RealAlgebraicNumber.toAlgebraic)).generator.isReal = true)
    (i : Nat) (hi : i < bs.size) :
    value (QAdjoin.common (bs.map RealAlgebraicNumber.toAlgebraic)).generator.rep
        ((QAdjoin.common (bs.map RealAlgebraicNumber.toAlgebraic)).entries[i]'(by simp [hi])) =
      bs[i].toReal := by
  let inputs := bs.map RealAlgebraicNumber.toAlgebraic
  let common := QAdjoin.common inputs
  have hgen : common.generator.rep.root.im = 0 :=
    (AlgebraicNumber.isReal_iff common.generator).mp hreal
  apply Complex.ofReal_injective
  rw [value_complex common.generator.rep common.generator.rep_mk hgen]
  rw [← PolyQuot.toAlgebraicNumber_toComplex]
  change ((QAdjoin.common inputs).entries[i]'(by simpa [inputs] using hi)).toAlgebraicNumber.toComplex =
    (bs[i].toReal : ℂ)
  rw [QAdjoin.common_get inputs i (by simpa [inputs] using hi)]
  simpa [inputs] using (RealAlgebraicNumber.ofReal_toReal bs[i]).symm

/-- Change an existing field coordinate to the printable square presentation
of the same selected root. Only the dependent root index changes. -/
def onSquare (a : AlgebraicNumber)
    (hw : atomWitness a.p a.rep.1.square)
    (hp : (mahlerPrec a.p : Int) ≤ a.rep.1.square.prec)
    (v : QAdjoin a) :
    PolyQuot a.p (SimpleRoot.ofSquare a.p a.rep.1.square hw hp) :=
  (HexRootsTheory.SimpleRoot.ofSquare_mk a.rep hw hp).symm ▸ v

private theorem cast_coeffs {p : ZPoly} {x y : SimpleRoot p}
    (h : x = y) (v : PolyQuot p y) :
    (h.symm ▸ v : PolyQuot p x).coeffs = v.coeffs := by
  cases h
  rfl

/-- Moving a field coordinate to the square presentation with `onSquare` preserves its real
value. -/
theorem onSquare_value (a : RealAlgebraicNumber)
    (hw : atomWitness a.toAlgebraic.p a.toAlgebraic.rep.1.square)
    (hp : (mahlerPrec a.toAlgebraic.p : Int) ≤ a.toAlgebraic.rep.1.square.prec)
    (v : QAdjoin a.toAlgebraic) :
    value (literalRep a.toAlgebraic.p a.toAlgebraic.rep.1.square hw hp)
      (onSquare a.toAlgebraic hw hp v) =
    value a.toAlgebraic.rep v := by
  have hroot : (literalRep a.toAlgebraic.p a.toAlgebraic.rep.1.square hw hp).root =
      a.toAlgebraic.rep.root := by
    exact congrArg HexRootsTheory.SimpleRoot.rootOf
      (HexRootsTheory.SimpleRoot.ofSquare_mk a.toAlgebraic.rep hw hp)
  have hcoeff : (onSquare a.toAlgebraic hw hp v).coeffs = v.coeffs := by
    exact cast_coeffs (HexRootsTheory.SimpleRoot.ofSquare_mk a.toAlgebraic.rep hw hp) v
  unfold value
  rw [hcoeff, hroot]

/-- A checked canonical-number identity binds a literal field coordinate to a
user-facing real algebraic coefficient without changing the selected root. -/
theorem value_of_algebraic_eq {p : ZPoly} {s : DyadicSquare}
    (hw : atomWitness p s) (hp : (mahlerPrec p : Int) ≤ s.prec)
    [ZPoly.CheckedIrreducible p] (hreal : s.meetsRealAxis = true)
    (v : PolyQuot p (SimpleRoot.ofSquare p s hw hp))
    (a : RealAlgebraicNumber)
    (h : v.toAlgebraicNumber (literalRep p s hw hp)
      (literalRep_mk p s hw hp) = a.toAlgebraic) :
    value (literalRep p s hw hp) v = a.toReal := by
  apply Complex.ofReal_injective
  rw [value_complex (literalRep p s hw hp) (literalRep_mk p s hw hp)
    (literalRep_real p s hw hp hreal)]
  rw [← PolyQuot.toAlgebraicNumber_toComplex, h]
  exact (RealAlgebraicNumber.ofReal_toReal a).symm

/-- A recorded sign is the sign at the selected complex embedding, which is
real for this checked square. The finite table must contain the queried key. -/
theorem checkSignTable_lookup_complex (p : ZPoly) (s : DyadicSquare)
    (hw : atomWitness p s) (hp : (mahlerPrec p : Int) ≤ s.prec)
    (hreal : s.meetsRealAxis = true)
    (table : LiteralSign.Table
      (PolyQuot p (SimpleRoot.ofSquare p s hw hp)))
    (checked : checkSignTable p s hw hp table = true)
    (a : PolyQuot p (SimpleRoot.ofSquare p s hw hp)) (observed : Int)
    (hit : table.lookup? a = some observed) :
    observed = (SignType.sign
      (PolyQuot.toComplex a (literalRep p s hw hp)
        (literalRep_mk p s hw hp)).re : Int) := by
  have hv := congrArg Complex.re
    (value_complex (literalRep p s hw hp) (literalRep_mk p s hw hp)
      (literalRep_real p s hw hp hreal) a)
  simp only [Complex.ofReal_re] at hv
  rw [← hv]
  exact checkSignTable_lookup p s hw hp table checked a observed hit

variable (rep : RefinedIsolation p) (hrep : SimpleRoot.mk rep = x)
variable (hr : rep.root.im = 0)
include hrep hr

/-- `value` sends zero to zero. -/
@[simp] theorem value_zero : value rep (0 : PolyQuot p x) = 0 := by
  apply Complex.ofReal_injective
  rw [value_complex rep hrep hr, PolyQuot.map_zero, Complex.ofReal_zero]

/-- `value` sends one to one. -/
@[simp] theorem value_one : value rep (1 : PolyQuot p x) = 1 := by
  apply Complex.ofReal_injective
  rw [value_complex rep hrep hr, PolyQuot.map_one, Complex.ofReal_one]

/-- `value` is additive. -/
theorem value_add (a b : PolyQuot p x) :
    value rep (a + b) = value rep a + value rep b := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_add, value_complex rep hrep hr,
    value_complex rep hrep hr, value_complex rep hrep hr, PolyQuot.map_add]

/-- `value` commutes with subtraction. -/
theorem value_sub (a b : PolyQuot p x) :
    value rep (a - b) = value rep a - value rep b := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sub, value_complex rep hrep hr,
    value_complex rep hrep hr, value_complex rep hrep hr, PolyQuot.map_sub]

/-- When `rep` represents `x` and `rep.root` is real, `value` is multiplicative. -/
theorem value_mul (a b : PolyQuot p x) :
    value rep (a * b) = value rep a * value rep b := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul, value_complex rep hrep hr,
    value_complex rep hrep hr, value_complex rep hrep hr, PolyQuot.map_mul]

/-- `value` commutes with negation. -/
theorem value_neg (a : PolyQuot p x) : value rep (-a) = -(value rep a) := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_neg, value_complex rep hrep hr,
    value_complex rep hrep hr, PolyQuot.map_neg]

/-- When `rep` represents `x` and `rep.root` is real, `value` commutes with
natural-number powers. -/
theorem value_pow (a : PolyQuot p x) (n : Nat) :
    value rep (a ^ n) = (value rep a) ^ n := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_pow, value_complex rep hrep hr,
    value_complex rep hrep hr]
  exact PolyQuot.map_natPow a n rep hrep

/-- `value` sends the cast of a natural number `n` to `n`. -/
theorem value_natCast (n : Nat) : value rep (n : PolyQuot p x) = (n : ℝ) := by
  apply Complex.ofReal_injective
  rw [value_complex rep hrep hr]
  change PolyQuot.toComplex ((n : Rat) • (1 : PolyQuot p x)) rep hrep = _
  rw [PolyQuot.map_smul, PolyQuot.map_one, mul_one]
  norm_cast

variable [ZPoly.CheckedIrreducible p]

/-- Zero reflection comes from the existing injective field embedding and the
reduced-coordinate invariant, not equality of canonical algebraic numbers. -/
theorem value_eq_zero (a : PolyQuot p x) : value rep a = 0 ↔ a = 0 := by
  constructor
  · intro h
    apply PolyQuot.toComplex_injective rep hrep
    dsimp only
    rw [PolyQuot.map_zero, ← value_complex rep hrep hr, h, Complex.ofReal_zero]
  · rintro rfl
    exact value_zero rep hrep hr

/-- Over an irreducible defining polynomial, when `rep` represents `x` and `rep.root` is real,
`value` commutes with inversion. -/
theorem value_inv (a : PolyQuot p x) : value rep a⁻¹ = (value rep a)⁻¹ := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_inv, value_complex rep hrep hr,
    value_complex rep hrep hr, PolyQuot.map_inv]

/-- Over an irreducible defining polynomial, when `rep` represents `x` and `rep.root` is real,
`value` commutes with division. -/
theorem value_div (a b : PolyQuot p x) :
    value rep (a / b) = value rep a / value rep b := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_div, value_complex rep hrep hr,
    value_complex rep hrep hr, value_complex rep hrep hr, PolyQuot.map_div]

omit hrep hr [ZPoly.CheckedIrreducible p] in
/-- An element of `PolyQuot p x` with a nonzero coordinate polynomial is nonzero. -/
theorem coordinate_ne_zero (a : PolyQuot p x) (h : a.coeffs ≠ 0) : a ≠ 0 := by
  intro ha
  apply h
  rw [ha]
  rfl

/-- Over an irreducible defining polynomial, when `rep` represents `x` and `rep.root` is real,
the real value `source` of a nonzero field element is nonzero. -/
theorem value_ne_zero (a : PolyQuot p x)
    (source : ℝ) (hsource : value rep a = source) (hne : a ≠ 0) : source ≠ 0 := by
  rw [← hsource]
  exact fun h => hne ((value_eq_zero rep hrep hr a).mp h)

/-- A recorded quotient is authenticated by zero or multiplication identities,
without replaying the inverse search. -/
theorem value_quotient
    (a b quotient : PolyQuot p x)
    (checked : if b = 0 then quotient = 0 else quotient * b = a) :
    value rep quotient = value rep a / value rep b := by
  by_cases hb : b = 0
  · have hq : quotient = 0 := by simpa only [ite_eq_left hb] using checked
    rw [hq, hb, value_zero rep hrep hr, div_zero]
  · have hv : value rep b ≠ 0 :=
      fun h => hb ((value_eq_zero rep hrep hr b).mp h)
    apply (eq_div_iff hv).mpr
    have hm : quotient * b = a := by simpa only [ite_eq_right hb] using checked
    rw [← value_mul rep hrep hr, hm]

omit hrep hr [ZPoly.CheckedIrreducible p] in
/-- The fixed-coordinate interpretation agrees with the existing conversion
from a user's `QAdjoin` value, at that generator's chosen real embedding. -/
theorem value_ofField (generator : RealAlgebraicNumber)
    (a : QAdjoin generator.toAlgebraic) :
    value generator.toAlgebraic.rep a = (Coefficients.ofField generator a).toReal := by
  rw [Coefficients.ofField_toReal]
  rfl

end Hex.RCF.RealCoefficients.Field
