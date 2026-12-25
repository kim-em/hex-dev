/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexRealCoefficients.Field

public section

/-!
A proposed coordinate in a common field must denote the selected source root.
The source polynomial equation by itself is insufficient: the source's
certified square distinguishes its chosen root from its conjugates.
-/

namespace Hex.RCF.RealCoefficients.CommonPresentation

/-- Evaluate a rational polynomial at a common-field coordinate using only
the existing total reduced-coordinate operations. -/
@[expose] def evalAt {p : ZPoly} {root : SimpleRoot p}
    (f : DensePoly Rat) (v : PolyQuot p root) : PolyQuot p root :=
  DensePoly.evalCoeffList (f.toArray.toList.map PolyQuot.ofRat) v

private theorem value_ofRat {p : ZPoly} {s : DyadicSquare}
    (hw : atomWitness p s) (hp : (mahlerPrec p : Int) ≤ s.prec)
    (hreal : s.meetsRealAxis = true) (q : Rat) :
    Field.value (Field.literalRep p s hw hp)
      (PolyQuot.ofRat q : PolyQuot p (SimpleRoot.ofSquare p s hw hp)) =
        (q : ℝ) := by
  apply Complex.ofReal_injective
  rw [Field.value_complex (Field.literalRep p s hw hp)
    (Field.literalRep_mk p s hw hp)
    (Field.literalRep_real p s hw hp hreal)]
  change PolyQuot.toComplex (q • (1 : PolyQuot p
    (SimpleRoot.ofSquare p s hw hp)))
      (Field.literalRep p s hw hp) (Field.literalRep_mk p s hw hp) = (q : ℂ)
  rw [PolyQuot.map_smul, PolyQuot.map_one, mul_one]

private theorem evalList_value {p : ZPoly} {s : DyadicSquare}
    (hw : atomWitness p s) (hp : (mahlerPrec p : Int) ≤ s.prec)
    (hreal : s.meetsRealAxis = true) (cs : List Rat)
    (v : PolyQuot p (SimpleRoot.ofSquare p s hw hp)) :
    Field.value (Field.literalRep p s hw hp)
      (DensePoly.evalCoeffList (cs.map PolyQuot.ofRat) v) =
    DensePoly.evalCoeffList (cs.map (fun (q : Rat) => (q : ℝ)))
      (Field.value (Field.literalRep p s hw hp) v) := by
  induction cs with
  | nil =>
      exact Field.value_zero (Field.literalRep p s hw hp)
        (Field.literalRep_mk p s hw hp)
        (Field.literalRep_real p s hw hp hreal)
  | cons c cs ih =>
      simp only [List.map_cons, DensePoly.evalCoeffList]
      rw [Field.value_add (Field.literalRep p s hw hp)
          (Field.literalRep_mk p s hw hp)
          (Field.literalRep_real p s hw hp hreal),
        Field.value_mul (Field.literalRep p s hw hp)
          (Field.literalRep_mk p s hw hp)
          (Field.literalRep_real p s hw hp hreal),
        ih, value_ofRat hw hp hreal]

/-- The total Horner computation evaluates to the same real value at the
selected common-field root. -/
theorem evalAt_value {p : ZPoly} {s : DyadicSquare}
    (hw : atomWitness p s) (hp : (mahlerPrec p : Int) ≤ s.prec)
    (hreal : s.meetsRealAxis = true) (f : DensePoly Rat)
    (v : PolyQuot p (SimpleRoot.ofSquare p s hw hp)) :
    Field.value (Field.literalRep p s hw hp) (evalAt f v) =
      DensePoly.evalCoeffList (f.toArray.toList.map (fun (q : Rat) => (q : ℝ)))
        (Field.value (Field.literalRep p s hw hp) v) :=
  evalList_value hw hp hreal f.toArray.toList v

/-- The finite real Horner expression is the ordinary polynomial evaluation
used to state the source equation. -/
theorem horner_realPoly (f : DensePoly Rat) (x : ℝ) :
    DensePoly.evalCoeffList (f.toArray.toList.map (fun (q : Rat) => (q : ℝ))) x =
      (LiteralSign.realPoly f).eval x := by
  have hpoly : LiteralSign.realPoly f =
      (HexPolyTheory.toPolynomial f).map (Rat.castHom ℝ) := by
    ext i
    simp [LiteralSign.realPoly]
  rw [hpoly, Polynomial.eval_map,
    HexPolyTheory.eval₂_horner (Rat.castHom ℝ) f x]
  change DensePoly.evalCoeffList
      (f.toArray.toList.map (fun (q : Rat) => (q : ℝ))) x =
    f.toArray.toList.foldr (fun (c : Rat) (acc : ℝ) => (c : ℝ) + x * acc) 0
  generalize f.toArray.toList = cs
  induction cs with
  | nil => rfl
  | cons c cs ih =>
      simp [DensePoly.evalCoeffList, ih, mul_comm, add_comm]

/-- The literal generator coordinate is the identity polynomial. -/
theorem generator_eval (x : ℝ) :
    (LiteralSign.realPoly (DensePoly.ofList [0, 1])).eval x = x := by
  rw [← horner_realPoly]
  have hlist : (DensePoly.ofList ([0, 1] : List Rat)).toArray.toList = [0, 1] := by
    decide
  rw [hlist]
  norm_num [DensePoly.evalCoeffList]

/-- When the checked square `s` meets the real axis, the value of `evalAt f v` at the
selected real root is the real polynomial of `f` evaluated at the value of `v`. -/
theorem evalAt_realPoly {p : ZPoly} {s : DyadicSquare}
    (hw : atomWitness p s) (hp : (mahlerPrec p : Int) ≤ s.prec)
    (hreal : s.meetsRealAxis = true) (f : DensePoly Rat)
    (v : PolyQuot p (SimpleRoot.ofSquare p s hw hp)) :
    Field.value (Field.literalRep p s hw hp) (evalAt f v) =
      (LiteralSign.realPoly f).eval
        (Field.value (Field.literalRep p s hw hp) v) := by
  rw [evalAt_value hw hp hreal, horner_realPoly]

/-- A checked generator coordinate also authenticates any rational polynomial
in that generator. This is the value-preservation step for `QAdjoin` sources. -/
theorem evalAt_selected {p : ZPoly} {s : DyadicSquare}
    (hw : atomWitness p s) (hp : (mahlerPrec p : Int) ≤ s.prec)
    (hreal : s.meetsRealAxis = true) (f : DensePoly Rat)
    (v : PolyQuot p (SimpleRoot.ofSquare p s hw hp)) (source : ℝ)
    (hsource : Field.value (Field.literalRep p s hw hp) v = source) :
    Field.value (Field.literalRep p s hw hp) (evalAt f v) =
      (LiteralSign.realPoly f).eval source := by
  rw [evalAt_realPoly hw hp hreal, hsource]

/-- Ordinary `QAdjoin` arithmetic denotes polynomial evaluation at the
selected real generator, with literal coefficient data. -/
theorem ofField_eval (generator : RealAlgebraicNumber)
    (value : QAdjoin generator.toAlgebraic) (f : DensePoly Rat)
    (hcoeff : value.coeffs = f) :
    (Coefficients.ofField generator value).toReal =
      (LiteralSign.realPoly f).eval generator.toReal := by
  rw [Coefficients.ofField_toReal, hcoeff]
  have hpoly : LiteralSign.realPoly f =
      (HexPolyTheory.toPolynomial f).map (Rat.castHom ℝ) := by
    ext i
    simp [LiteralSign.realPoly]
  rw [hpoly, Polynomial.eval_map]

/-- Transfer a real root of the integer source polynomial to its complex embedding. -/
theorem root_complex (q : ZPoly) (x : ℝ)
    (hroot : (LiteralSign.realPoly (ZPoly.toRatPoly q)).IsRoot x) :
    (HexRootsTheory.toPolyℂ q).IsRoot (x : ℂ) := by
  have hpoly : (LiteralSign.realPoly (ZPoly.toRatPoly q)).map Complex.ofRealHom =
      HexRootsTheory.toPolyℂ q := by
    ext i
    simp [LiteralSign.realPoly, HexRootsTheory.toPolyℂ]
  change (HexRootsTheory.toPolyℂ q).eval (x : ℂ) = 0
  rw [← hpoly, Polynomial.eval_map]
  change (LiteralSign.realPoly (ZPoly.toRatPoly q)).eval₂
    Complex.ofRealHom (Complex.ofRealHom x) = 0
  rw [Polynomial.eval₂_at_apply]
  exact map_zero Complex.ofRealHom ▸ congrArg Complex.ofRealHom hroot

/-- Check a source polynomial equation by total arithmetic in the proposed
common field. This checks zero directly in reduced rational coordinates. -/
@[expose] def checkEquation {p : ZPoly} {root : SimpleRoot p}
    (sourcePolynomial : DensePoly Rat) (v : PolyQuot p root) : Bool :=
  decide (evalAt sourcePolynomial v = 0)

/-- A passing finite equation check proves the source polynomial equation at
the coordinate's real value. Root selection needs the separate enclosure
check below. -/
theorem checkEquation_sound {p : ZPoly} {s : DyadicSquare}
    (hw : atomWitness p s) (hp : (mahlerPrec p : Int) ≤ s.prec)
    (hreal : s.meetsRealAxis = true)
    (sourcePolynomial : DensePoly Rat)
    (v : PolyQuot p (SimpleRoot.ofSquare p s hw hp))
    (accepted : checkEquation sourcePolynomial v = true) :
    (LiteralSign.realPoly sourcePolynomial).IsRoot
      (Field.value (Field.literalRep p s hw hp) v) := by
  have heq : evalAt sourcePolynomial v = 0 :=
    of_decide_eq_true accepted
  have hvalue := congrArg (Field.value (Field.literalRep p s hw hp)) heq
  rw [evalAt_realPoly hw hp hreal,
    Field.value_zero (Field.literalRep p s hw hp)
      (Field.literalRep_mk p s hw hp)
      (Field.literalRep_real p s hw hp hreal)] at hvalue
  exact hvalue

/-- The squared-radius margin for placing a real coordinate in a source
isolation's complex disc. All constants are rational dyadics. -/
@[expose] def discSlack {p : ZPoly} {root : SimpleRoot p}
    (sourceSquare : DyadicSquare) (v : PolyQuot p root) : PolyQuot p root :=
  let re := sourceSquare.re.toRat
  let im := sourceSquare.im.toRat
  let width := sourceSquare.halfWidth.toRat
  PolyQuot.ofRat (2 * width ^ 2 - im ^ 2) -
    (v - PolyQuot.ofRat re) * (v - PolyQuot.ofRat re)

/-- When the checked square `s` meets the real axis, the value of `discSlack sourceSquare v`
at the selected real root is the squared-radius margin `2 * w ^ 2 - b ^ 2 - (x - a) ^ 2`,
where `x` is the value of `v` and the source square has center `a + b i` and half-width
`w`. -/
theorem discSlack_value {p : ZPoly} {s : DyadicSquare}
    (hw : atomWitness p s) (hp : (mahlerPrec p : Int) ≤ s.prec)
    (hreal : s.meetsRealAxis = true) (sourceSquare : DyadicSquare)
    (v : PolyQuot p (SimpleRoot.ofSquare p s hw hp)) :
    Field.value (Field.literalRep p s hw hp) (discSlack sourceSquare v) =
      (2 * (sourceSquare.halfWidth.toRat : ℝ) ^ 2 -
        (sourceSquare.im.toRat : ℝ) ^ 2) -
      (Field.value (Field.literalRep p s hw hp) v -
        (sourceSquare.re.toRat : ℝ)) ^ 2 := by
  unfold discSlack
  rw [Field.value_sub (Field.literalRep p s hw hp)
      (Field.literalRep_mk p s hw hp)
      (Field.literalRep_real p s hw hp hreal),
    Field.value_mul (Field.literalRep p s hw hp)
      (Field.literalRep_mk p s hw hp)
      (Field.literalRep_real p s hw hp hreal),
    value_ofRat hw hp hreal,
    Field.value_sub (Field.literalRep p s hw hp)
      (Field.literalRep_mk p s hw hp)
      (Field.literalRep_real p s hw hp hreal),
    value_ofRat hw hp hreal]
  push_cast
  ring

/-- A positive squared-radius margin places a real value inside the source disc. -/
theorem mem_disc (sourceSquare : DyadicSquare) (x : ℝ)
    (hslack : 0 < 2 * (sourceSquare.halfWidth.toRat : ℝ) ^ 2 -
      (sourceSquare.im.toRat : ℝ) ^ 2 -
      (x - (sourceSquare.re.toRat : ℝ)) ^ 2) :
    (x : ℂ) ∈ HexRootsTheory.DyadicSquare.closedDisc sourceSquare := by
  let z : ℂ := (x : ℂ) - HexRootsTheory.DyadicSquare.center sourceSquare
  have hre : z.re = x - (sourceSquare.re.toRat : ℝ) := by
    simp [z, HexRootsTheory.DyadicSquare.center_eq,
      Hex.DyadicSquare.center, HexRootsTheory.Dyadic.toReal]
  have him : z.im = -(sourceSquare.im.toRat : ℝ) := by
    simp [z, HexRootsTheory.DyadicSquare.center_eq,
      Hex.DyadicSquare.center, HexRootsTheory.Dyadic.toReal]
  have hwidth : (sourceSquare.halfWidth.toRat : ℝ) =
      HexRootsTheory.DyadicSquare.halfWidth sourceSquare := by
    change HexRootsTheory.Dyadic.toReal sourceSquare.halfWidth = _
    simp [Hex.DyadicSquare.halfWidth]
  have hradiusWidth : HexRootsTheory.DyadicSquare.radius sourceSquare =
      (sourceSquare.halfWidth.toRat : ℝ) * Real.sqrt 2 := by
    rw [HexRootsTheory.DyadicSquare.radius_eq,
      ← HexRootsTheory.DyadicSquare.halfWidth_eq, ← hwidth]
  have hsq : ‖z‖ ^ 2 <
      HexRootsTheory.DyadicSquare.radius sourceSquare ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him,
      hradiusWidth]
    have hsqrt : (Real.sqrt 2) ^ 2 = 2 := by norm_num
    nlinarith
  have hradius : 0 ≤ HexRootsTheory.DyadicSquare.radius sourceSquare := by
    rw [HexRootsTheory.DyadicSquare.radius_eq]
    positivity
  have hdist : ‖z‖ < HexRootsTheory.DyadicSquare.radius sourceSquare := by
    nlinarith [norm_nonneg z]
  apply Metric.mem_closedBall.mpr
  simpa only [dist_eq_norm] using le_of_lt hdist

/-- Verify an enclosure by a recorded positive sign for the squared-radius
margin. The sign table is bound to the literal common generator and square. -/
@[expose] def checkDisc {p : ZPoly} {s : DyadicSquare}
    (hw : atomWitness p s) (hp : (mahlerPrec p : Int) ≤ s.prec)
    (table : LiteralSign.Table
      (PolyQuot p (SimpleRoot.ofSquare p s hw hp)))
    (sourceSquare : DyadicSquare)
    (v : PolyQuot p (SimpleRoot.ofSquare p s hw hp)) : Bool :=
  Field.checkSignTable p s hw hp table &&
    table.lookup? (discSlack sourceSquare v) == some 1

/-- When `checkDisc` accepts, the real value of `v` lies in the closed disc of the source
square. -/
theorem checkDisc_sound {p : ZPoly} {s : DyadicSquare}
    (hw : atomWitness p s) (hp : (mahlerPrec p : Int) ≤ s.prec)
    (table : LiteralSign.Table
      (PolyQuot p (SimpleRoot.ofSquare p s hw hp)))
    (sourceSquare : DyadicSquare)
    (v : PolyQuot p (SimpleRoot.ofSquare p s hw hp))
    (accepted : checkDisc hw hp table sourceSquare v = true) :
    ((Field.value (Field.literalRep p s hw hp) v : ℝ) : ℂ) ∈
      HexRootsTheory.DyadicSquare.closedDisc sourceSquare := by
  have hparts : Field.checkSignTable p s hw hp table = true ∧
      table.lookup? (discSlack sourceSquare v) = some 1 := by
    simpa only [checkDisc, Bool.and_eq_true, beq_iff_eq] using accepted
  have hs := Field.checkSignTable_lookup p s hw hp table hparts.1
    (discSlack sourceSquare v) 1 hparts.2
  have hsign : SignType.sign
      (Field.value (Field.literalRep p s hw hp) (discSlack sourceSquare v)) = 1 := by
    cases h : SignType.sign
      (Field.value (Field.literalRep p s hw hp) (discSlack sourceSquare v)) with
    | zero => simp [h] at hs
    | neg => simp [h] at hs
    | pos => rfl
  have hpos := sign_eq_one_iff.mp hsign
  have hreal : s.meetsRealAxis = true := by
    have h := hparts.1
    simp only [Field.checkSignTable, Bool.and_eq_true] at h
    exact h.1.2
  rw [discSlack_value hw hp hreal sourceSquare v] at hpos
  exact mem_disc sourceSquare _ hpos

/-- A real root of the source polynomial inside the source's certified disc
is the exact selected real algebraic value. -/
theorem source_value (a : RealAlgebraicNumber) (x : ℝ)
    (hroot : (HexRootsTheory.toPolyℂ a.toAlgebraic.p).IsRoot (x : ℂ))
    (hdisc : (x : ℂ) ∈
      HexRootsTheory.DyadicSquare.closedDisc a.toAlgebraic.rep.1.square) :
    x = a.toReal := by
  apply Complex.ofReal_injective
  calc
    (x : ℂ) = HexRootsTheory.RefinedIsolation.root a.toAlgebraic.rep :=
      HexRootsTheory.RefinedIsolation.eq_root_of_mem_closedDisc
        a.toAlgebraic.rep hroot hdisc
    _ = a.toAlgebraic.toComplex := rfl
    _ = (a.toReal : ℂ) := (RealAlgebraicNumber.ofReal_toReal a).symm

/-- A finite equation check and a sign-table enclosure check together bind
one coordinate to one source value. -/
@[expose] def checkEntry {p : ZPoly} {s : DyadicSquare}
    (hw : atomWitness p s) (hp : (mahlerPrec p : Int) ≤ s.prec)
    (table : LiteralSign.Table
      (PolyQuot p (SimpleRoot.ofSquare p s hw hp)))
    (sourcePolynomial : DensePoly Rat) (sourceSquare : DyadicSquare)
    (v : PolyQuot p (SimpleRoot.ofSquare p s hw hp)) : Bool :=
  checkEquation sourcePolynomial v && checkDisc hw hp table sourceSquare v

/-- Project the authenticated sign table from an accepted entry without replaying it. -/
theorem checkEntry_signs {p : ZPoly} {s : DyadicSquare}
    (hw : atomWitness p s) (hp : (mahlerPrec p : Int) ≤ s.prec)
    (table : LiteralSign.Table (PolyQuot p (SimpleRoot.ofSquare p s hw hp)))
    (sourcePolynomial : DensePoly Rat) (sourceSquare : DyadicSquare)
    (v : PolyQuot p (SimpleRoot.ofSquare p s hw hp))
    (accepted : checkEntry hw hp table sourcePolynomial sourceSquare v = true) :
    Field.checkSignTable p s hw hp table = true := by
  simp only [checkEntry, checkDisc, Bool.and_eq_true] at accepted
  exact accepted.2.1

/-- Accepted literal sign tables certify that their selected square meets the real axis. -/
theorem signTable_real {p : ZPoly} {s : DyadicSquare}
    (hw : atomWitness p s) (hp : (mahlerPrec p : Int) ≤ s.prec)
    (table : LiteralSign.Table (PolyQuot p (SimpleRoot.ofSquare p s hw hp)))
    (accepted : Field.checkSignTable p s hw hp table = true) :
    s.meetsRealAxis = true := by
  simp only [Field.checkSignTable, Bool.and_eq_true] at accepted
  exact accepted.1.2

/-- When `checkEntry` accepts `v` against the polynomial and square of `source`, the value
of `v` is `source.toReal`. -/
theorem checkEntry_sound {p : ZPoly} {s : DyadicSquare}
    (hw : atomWitness p s) (hp : (mahlerPrec p : Int) ≤ s.prec)
    (table : LiteralSign.Table
      (PolyQuot p (SimpleRoot.ofSquare p s hw hp)))
    (source : RealAlgebraicNumber) (sourcePolynomial : DensePoly Rat)
    (sourceSquare : DyadicSquare)
    (hpolynomial : ZPoly.toRatPoly source.toAlgebraic.p = sourcePolynomial)
    (hsource : source.toAlgebraic.rep.1.square = sourceSquare)
    (v : PolyQuot p (SimpleRoot.ofSquare p s hw hp))
    (accepted : checkEntry hw hp table sourcePolynomial sourceSquare v = true) :
    Field.value (Field.literalRep p s hw hp) v = source.toReal := by
  have hparts : checkEquation sourcePolynomial v = true ∧
      checkDisc hw hp table sourceSquare v = true := by
    simpa only [checkEntry, Bool.and_eq_true] using accepted
  have hreal : s.meetsRealAxis = true := by
    have h := hparts.2
    simp only [checkDisc, Bool.and_eq_true, Field.checkSignTable] at h
    exact h.1.1.2
  have hdisc : ((Field.value (Field.literalRep p s hw hp) v : ℝ) : ℂ) ∈
      HexRootsTheory.DyadicSquare.closedDisc source.toAlgebraic.rep.1.square := by
    rw [hsource]
    exact checkDisc_sound hw hp table sourceSquare v hparts.2
  exact source_value source _
    (root_complex source.toAlgebraic.p _ (by
      rw [hpolynomial]
      exact checkEquation_sound hw hp hreal sourcePolynomial v hparts.1)) hdisc

/-- A source whose selected real value has already been proved mathematically
can use the same finite replay without reducing its canonical construction. -/
theorem checkEntry_sound_of_selected {p : ZPoly} {s : DyadicSquare}
    (hw : atomWitness p s) (hp : (mahlerPrec p : Int) ≤ s.prec)
    (table : LiteralSign.Table
      (PolyQuot p (SimpleRoot.ofSquare p s hw hp)))
    (sourcePolynomial : DensePoly Rat) (sourceSquare : DyadicSquare)
    (sourceP : ZPoly)
    (hwSource : atomWitness sourceP sourceSquare)
    (hpSource : (mahlerPrec sourceP : Int) ≤ sourceSquare.prec)
    (hpolynomial : ZPoly.toRatPoly sourceP = sourcePolynomial)
    (sourceValue : ℝ)
    (hselected : (Field.literalRep sourceP sourceSquare hwSource hpSource).root.re =
      sourceValue)
    (v : PolyQuot p (SimpleRoot.ofSquare p s hw hp))
    (accepted : checkEntry hw hp table sourcePolynomial sourceSquare v = true) :
    Field.value (Field.literalRep p s hw hp) v = sourceValue := by
  have hparts : checkEquation sourcePolynomial v = true ∧
      checkDisc hw hp table sourceSquare v = true := by
    simpa only [checkEntry, Bool.and_eq_true] using accepted
  have hreal : s.meetsRealAxis = true := by
    have h := hparts.2
    simp only [checkDisc, Bool.and_eq_true, Field.checkSignTable] at h
    exact h.1.1.2
  have hroot : (HexRootsTheory.toPolyℂ sourceP).IsRoot
      ((Field.value (Field.literalRep p s hw hp) v : ℝ) : ℂ) := by
    apply root_complex sourceP
    rw [hpolynomial]
    exact checkEquation_sound hw hp hreal sourcePolynomial v hparts.1
  have hdisc : ((Field.value (Field.literalRep p s hw hp) v : ℝ) : ℂ) ∈
      HexRootsTheory.DyadicSquare.closedDisc
        (Field.literalRep sourceP sourceSquare hwSource hpSource).1.square := by
    simpa only [Field.literalRep_square] using
      (checkDisc_sound hw hp table sourceSquare v hparts.2)
  have hsame := HexRootsTheory.RefinedIsolation.eq_root_of_mem_closedDisc
    (Field.literalRep sourceP sourceSquare hwSource hpSource) hroot hdisc
  have hre := congrArg Complex.re hsame
  simpa only [Complex.ofReal_re, hselected] using hre

/-- Check each source against its corresponding coordinate in the original
order, including duplicates. The common root and its selected square are
shared by all entries. -/
@[expose] def checkPresentation {p : ZPoly} {s : DyadicSquare}
    (hw : atomWitness p s) (hp : (mahlerPrec p : Int) ≤ s.prec)
    (table : LiteralSign.Table
      (PolyQuot p (SimpleRoot.ofSquare p s hw hp)))
    {n : Nat} (sourcePolynomials : Fin n → DensePoly Rat)
    (sourceSquares : Fin n → DyadicSquare)
    (coordinates : Fin n → PolyQuot p (SimpleRoot.ofSquare p s hw hp)) : Bool :=
  Field.checkSignTable p s hw hp table &&
    (List.finRange n).all fun i =>
      checkEquation (sourcePolynomials i) (coordinates i) &&
        table.lookup? (discSlack (sourceSquares i) (coordinates i)) == some 1

/-- A successful finite replay gives the exact ordered source valuation,
including the empty collection. -/
theorem checkPresentation_sound {p : ZPoly} {s : DyadicSquare}
    (hw : atomWitness p s) (hp : (mahlerPrec p : Int) ≤ s.prec)
    (table : LiteralSign.Table
      (PolyQuot p (SimpleRoot.ofSquare p s hw hp)))
    {n : Nat} (sources : Fin n → RealAlgebraicNumber)
    (sourcePolynomials : Fin n → DensePoly Rat)
    (sourceSquares : Fin n → DyadicSquare)
    (coordinates : Fin n → PolyQuot p (SimpleRoot.ofSquare p s hw hp))
    (hpolynomial : ∀ i, ZPoly.toRatPoly (sources i).toAlgebraic.p = sourcePolynomials i)
    (hsource : ∀ i, (sources i).toAlgebraic.rep.1.square = sourceSquares i)
    (accepted : checkPresentation hw hp table sourcePolynomials sourceSquares coordinates = true) :
    (fun i => Field.value (Field.literalRep p s hw hp) (coordinates i)) =
      (fun i => (sources i).toReal) := by
  funext i
  have hparts : Field.checkSignTable p s hw hp table = true ∧
      (List.finRange n).all (fun j =>
        checkEquation (sourcePolynomials j) (coordinates j) &&
          table.lookup? (discSlack (sourceSquares j) (coordinates j)) == some 1) = true := by
    simpa only [checkPresentation, Bool.and_eq_true] using accepted
  have hrow := List.all_eq_true.mp hparts.2 i (List.mem_finRange i)
  have hentry : checkEntry hw hp table (sourcePolynomials i)
      (sourceSquares i) (coordinates i) = true := by
    simp only [checkEntry, checkDisc, Bool.and_eq_true, beq_iff_eq] at hrow ⊢
    exact ⟨hrow.1, hparts.1, hrow.2⟩
  exact checkEntry_sound hw hp table (sources i) (sourcePolynomials i)
    (sourceSquares i) (hpolynomial i) (hsource i) (coordinates i) hentry

/-- Identify every coordinate with an ordered family of real source values
whose selected roots are known mathematically. This route avoids reducing
source constructors or comparing their stored isolating squares. -/
theorem checkPresentation_sound_of_selected {p : ZPoly} {s : DyadicSquare}
    (hw : atomWitness p s) (hp : (mahlerPrec p : Int) ≤ s.prec)
    (table : LiteralSign.Table
      (PolyQuot p (SimpleRoot.ofSquare p s hw hp)))
    {n : Nat} (sourcePolynomials : Fin n → DensePoly Rat)
    (sourceSquares : Fin n → DyadicSquare)
    (coordinates : Fin n → PolyQuot p (SimpleRoot.ofSquare p s hw hp))
    (sourceP : Fin n → ZPoly)
    (hwSource : ∀ i, atomWitness (sourceP i) (sourceSquares i))
    (hpSource : ∀ i, (mahlerPrec (sourceP i) : Int) ≤ (sourceSquares i).prec)
    (hpolynomial : ∀ i, ZPoly.toRatPoly (sourceP i) = sourcePolynomials i)
    (sourceValues : Fin n → ℝ)
    (hselected : ∀ i,
      (Field.literalRep (sourceP i) (sourceSquares i)
        (hwSource i) (hpSource i)).root.re = sourceValues i)
    (accepted : checkPresentation hw hp table sourcePolynomials sourceSquares coordinates = true) :
    (fun i => Field.value (Field.literalRep p s hw hp) (coordinates i)) =
      sourceValues := by
  funext i
  have hparts : Field.checkSignTable p s hw hp table = true ∧
      (List.finRange n).all (fun j =>
        checkEquation (sourcePolynomials j) (coordinates j) &&
          table.lookup? (discSlack (sourceSquares j) (coordinates j)) == some 1) = true := by
    simpa only [checkPresentation, Bool.and_eq_true] using accepted
  have hrow := List.all_eq_true.mp hparts.2 i (List.mem_finRange i)
  have hentry : checkEntry hw hp table (sourcePolynomials i)
      (sourceSquares i) (coordinates i) = true := by
    simp only [checkEntry, checkDisc, Bool.and_eq_true, beq_iff_eq] at hrow ⊢
    exact ⟨hrow.1, hparts.1, hrow.2⟩
  exact checkEntry_sound_of_selected hw hp table (sourcePolynomials i)
    (sourceSquares i) (sourceP i) (hwSource i) (hpSource i)
    (hpolynomial i) (sourceValues i) (hselected i) (coordinates i) hentry

/-- Once the ordered generators have been checked, field-element sources
are authenticated by literal rational polynomials in those generators. -/
theorem checkPolynomials_sound {p : ZPoly} {s : DyadicSquare}
    (hw : atomWitness p s) (hp : (mahlerPrec p : Int) ≤ s.prec)
    (table : LiteralSign.Table
      (PolyQuot p (SimpleRoot.ofSquare p s hw hp)))
    {n : Nat} (sourcePolynomials : Fin n → DensePoly Rat)
    (sourceSquares : Fin n → DyadicSquare)
    (anchors : Fin n → PolyQuot p (SimpleRoot.ofSquare p s hw hp))
    (sourceP : Fin n → ZPoly)
    (hwSource : ∀ i, atomWitness (sourceP i) (sourceSquares i))
    (hpSource : ∀ i, (mahlerPrec (sourceP i) : Int) ≤ (sourceSquares i).prec)
    (hpolynomial : ∀ i, ZPoly.toRatPoly (sourceP i) = sourcePolynomials i)
    (anchorValues : Fin n → ℝ)
    (hselected : ∀ i,
      (Field.literalRep (sourceP i) (sourceSquares i)
        (hwSource i) (hpSource i)).root.re = anchorValues i)
    (fields : Fin n → DensePoly Rat) (sourceValues : Fin n → ℝ)
    (hvalue : ∀ i, (LiteralSign.realPoly (fields i)).eval (anchorValues i) =
      sourceValues i)
    (accepted : checkPresentation hw hp table sourcePolynomials sourceSquares anchors = true) :
    (fun i => Field.value (Field.literalRep p s hw hp)
      (evalAt (fields i) (anchors i))) = sourceValues := by
  have hanchors := checkPresentation_sound_of_selected hw hp table
    sourcePolynomials sourceSquares anchors sourceP hwSource hpSource
    hpolynomial anchorValues hselected accepted
  funext i
  exact (evalAt_selected hw hp
    (by
      have hparts : Field.checkSignTable p s hw hp table = true ∧
          (List.finRange n).all (fun j =>
            checkEquation (sourcePolynomials j) (anchors j) &&
              table.lookup? (discSlack (sourceSquares j) (anchors j)) == some 1) = true := by
        simpa only [checkPresentation, Bool.and_eq_true] using accepted
      have hcheck := hparts.1
      simp only [Field.checkSignTable, Bool.and_eq_true] at hcheck
      exact hcheck.1.2)
    (fields i) (anchors i) (anchorValues i) (congrFun hanchors i)).trans
      (hvalue i)

/-- The literal identity coordinate evaluates at the selected real generator. -/
theorem literalGenerator {p : ZPoly} {s : DyadicSquare}
    (hw : atomWitness p s) (hp : (mahlerPrec p : Int) ≤ s.prec)
    (hreal : s.meetsRealAxis = true) :
    Field.value (Field.literalRep p s hw hp)
        (PolyQuot.ofSquare p s (DensePoly.ofList [0, 1]) hw hp) =
      (Field.literalRep p s hw hp).root.re := by
  apply Complex.ofReal_injective
  rw [Field.value_complex (Field.literalRep p s hw hp)
    (Field.literalRep_mk p s hw hp) (Field.literalRep_real p s hw hp hreal)]
  change (HexPolyTheory.toPolynomial
    (PolyQuot.reduceCoeffs p (DensePoly.ofList [0, 1]))).eval₂
    (algebraMap Rat ℂ) (Field.literalRep p s hw hp).root = _
  rw [PolyQuot.eval_reduceCoeffs]
  have hX : HexPolyTheory.toPolynomial (DensePoly.ofList ([0, 1] : List Rat)) =
      Polynomial.X := by
    ext n
    rw [HexPolyTheory.coeff_toPolynomial, Polynomial.coeff_X]
    simp only [DensePoly.coeff_ofList]
    rcases n with _ | _ | n <;> simp [List.getD]; rfl
  rw [hX, Polynomial.eval₂_X]
  exact Complex.ext rfl (Field.literalRep_real p s hw hp hreal)

/-- A recorded power equation and nonnegative sign select the real root of an
already authenticated base in this same fixed field. Degree zero is rejected. -/
@[expose] def checkRoot {p : ZPoly} {root : SimpleRoot p}
    (table : LiteralSign.Table (PolyQuot p root)) (v base : PolyQuot p root)
    (degree : Nat) : Bool :=
  decide (degree ≠ 0) && decide (v ^ degree = base) &&
    (table.lookup? v).any (fun observed => decide (0 ≤ observed))

/-- Frozen power/sign evidence identifies the nonnegative real-power branch.
The base identity and root sign concern the same selected embedding. -/
theorem checkRoot_sound {p : ZPoly} {s : DyadicSquare}
    (hw : atomWitness p s) (hp : (mahlerPrec p : Int) ≤ s.prec)
    (hreal : s.meetsRealAxis = true)
    (table : LiteralSign.Table (PolyQuot p (SimpleRoot.ofSquare p s hw hp)))
    (checked : Field.checkSignTable p s hw hp table = true)
    (v base : PolyQuot p (SimpleRoot.ofSquare p s hw hp))
    (source : ℝ) (identity : Field.value (Field.literalRep p s hw hp) base = source)
    (degree : Nat) (accepted : checkRoot table v base degree = true) :
    Field.value (Field.literalRep p s hw hp) v = source ^ (1 / (degree : ℝ)) := by
  have parts : (degree ≠ 0 ∧ v ^ degree = base) ∧
      (table.lookup? v).any (fun observed => decide (0 ≤ observed)) = true := by
    simpa only [checkRoot, Bool.and_eq_true, decide_eq_true_eq] using accepted
  have power := congrArg (Field.value (Field.literalRep p s hw hp)) parts.1.2
  rw [Field.value_pow (Field.literalRep p s hw hp)
    (Field.literalRep_mk p s hw hp) (Field.literalRep_real p s hw hp hreal), identity] at power
  have nonnegative : 0 ≤ Field.value (Field.literalRep p s hw hp) v := by
    cases hit : table.lookup? v with
    | none => simp [hit] at parts
    | some observed =>
        have positive : 0 ≤ observed := by simpa [hit] using parts.2
        have sign := Field.checkSignTable_lookup p s hw hp table checked v observed hit
        cases h : SignType.sign (Field.value (Field.literalRep p s hw hp) v) with
        | zero => exact le_of_eq (sign_eq_zero_iff.mp h).symm
        | neg => simp [h] at sign; omega
        | pos => exact le_of_lt (sign_eq_one_iff.mp h)
  rw [← power, one_div, Real.pow_rpow_inv_natCast nonnegative parts.1.1]

/-- A recorded nonpositive sign of a field element. -/
@[expose] def checkNonpos {p : ZPoly} {root : SimpleRoot p}
    (table : LiteralSign.Table (PolyQuot p root)) (v : PolyQuot p root) : Bool :=
  (table.lookup? v).any (fun observed => decide (observed ≤ 0))

/-- A recorded nonpositive sign of a field element makes the square root of
its value zero, as `Real.sqrt` of a nonpositive real is zero. -/
theorem sqrt_eq_zero_of_checkNonpos {p : ZPoly} {s : DyadicSquare}
    (hw : atomWitness p s) (hp : (mahlerPrec p : Int) ≤ s.prec)
    (table : LiteralSign.Table (PolyQuot p (SimpleRoot.ofSquare p s hw hp)))
    (checked : Field.checkSignTable p s hw hp table = true)
    (v : PolyQuot p (SimpleRoot.ofSquare p s hw hp))
    (source : ℝ) (identity : Field.value (Field.literalRep p s hw hp) v = source)
    (accepted : checkNonpos table v = true) :
    Real.sqrt source = 0 := by
  apply Real.sqrt_eq_zero_of_nonpos
  rw [← identity]
  cases hit : table.lookup? v with
  | none => simp [checkNonpos, hit] at accepted
  | some observed =>
      have nonpositive : observed ≤ 0 := by simpa [checkNonpos, hit] using accepted
      have sign := Field.checkSignTable_lookup p s hw hp table checked v observed hit
      cases h : SignType.sign (Field.value (Field.literalRep p s hw hp) v) with
      | zero => exact le_of_eq (sign_eq_zero_iff.mp h)
      | neg => exact le_of_lt (sign_eq_neg_one_iff.mp h)
      | pos => simp [h] at sign; omega

end Hex.RCF.RealCoefficients.CommonPresentation
