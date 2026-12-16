/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexRootsTheory.Certificate
public import HexRootsTheory.Taylor

public section

/-!
# Atom checks are invariant under exact reflection

`AtomCertificate.neg`, `.normalize` and `.conj` transport a certificate to a
reflected polynomial or square without re-running a checker. This file proves
that every atom check gives the same answer before and after each transport,
so every structural certificate satisfies `atomWitness`.

The exact Taylor coefficients transform by complex conjugation (`conj`), or by
a sign `ε·(-1)^k` (`neg`) or `ε` (`normalize`). The Newton-Kantorovich and exact
Pellet checks see the coefficients only through sign- and conjugation-invariant
quantities. The soft Graeffe check rounds ball centres by truncation toward
zero, an odd function, so ball arithmetic commutes with both transformations,
and one Graeffe step removes the sign pattern.
-/

namespace Hex

namespace Dyadic

theorem abs_neg (x : _root_.Dyadic) : Dyadic.abs (-x) = Dyadic.abs x := by
  apply HexRootsTheory.Dyadic.toReal_injective
  simp

end Dyadic

namespace GaussDyadic

/-- Negate both coordinates. -/
@[expose] def neg (z : GaussDyadic) : GaussDyadic := (-z.1, -z.2)

/-- Negate when the flag is set. -/
@[expose] def negIf (b : Bool) (z : GaussDyadic) : GaussDyadic := if b then neg z else z

@[simp] theorem negIf_false (z : GaussDyadic) : negIf false z = z := rfl

@[simp] theorem negIf_true (z : GaussDyadic) : negIf true z = neg z := rfl

@[simp] theorem neg_neg (z : GaussDyadic) : neg (neg z) = z := by
  rcases z with ⟨a, b⟩
  simp only [neg, Prod.mk.injEq]
  constructor <;> grind

theorem negIf_negIf (a b : Bool) (z : GaussDyadic) :
    negIf a (negIf b z) = negIf (a ^^ b) z := by
  cases a <;> cases b <;> simp

theorem mul_neg_left (z w : GaussDyadic) : mul (neg z) w = neg (mul z w) := by
  simp only [mul, neg, Prod.mk.injEq]
  constructor <;> grind

theorem mul_neg_right (z w : GaussDyadic) : mul z (neg w) = neg (mul z w) := by
  simp only [mul, neg, Prod.mk.injEq]
  constructor <;> grind

theorem mul_negIf (a b : Bool) (z w : GaussDyadic) :
    mul (negIf a z) (negIf b w) = negIf (a ^^ b) (mul z w) := by
  cases a <;> cases b <;> simp [mul_neg_left, mul_neg_right]

theorem mul_conj (z w : GaussDyadic) : mul (conj z) (conj w) = conj (mul z w) := by
  simp only [mul, conj, Prod.mk.injEq]
  constructor <;> grind

theorem add_neg (z w : GaussDyadic) : add (neg z) (neg w) = neg (add z w) := by
  simp only [add, neg, Prod.mk.injEq]
  constructor <;> grind

theorem sub_neg (z w : GaussDyadic) : sub (neg z) (neg w) = neg (sub z w) := by
  simp only [sub, neg, Prod.mk.injEq]
  constructor <;> grind

theorem add_conj (z w : GaussDyadic) : add (conj z) (conj w) = conj (add z w) := by
  simp only [add, conj, Prod.mk.injEq]
  constructor <;> grind

theorem sub_conj (z w : GaussDyadic) : sub (conj z) (conj w) = conj (sub z w) := by
  simp only [sub, conj, Prod.mk.injEq]
  constructor <;> grind

theorem normSq_conj (z : GaussDyadic) : normSq (conj z) = normSq z := by
  simp only [normSq, conj]
  grind

theorem normSq_neg (z : GaussDyadic) : normSq (neg z) = normSq z := by
  simp only [normSq, neg]
  grind

theorem normSq_negIf (b : Bool) (z : GaussDyadic) : normSq (negIf b z) = normSq z := by
  cases b <;> simp [normSq_neg]

theorem lo_conj (z : GaussDyadic) : lo (conj z) = lo z := by
  simp [lo, conj, Dyadic.abs_neg]

theorem hi_conj (z : GaussDyadic) : hi (conj z) = hi z := by
  simp [hi, conj, Dyadic.abs_neg]

theorem lo_negIf (b : Bool) (z : GaussDyadic) : lo (negIf b z) = lo z := by
  cases b <;> simp [lo, neg, Dyadic.abs_neg]

theorem hi_negIf (b : Bool) (z : GaussDyadic) : hi (negIf b z) = hi z := by
  cases b <;> simp [hi, neg, Dyadic.abs_neg]

@[simp] theorem neg_zero : neg (0, 0) = (0, 0) := by
  simp only [neg, Prod.mk.injEq]
  constructor <;> grind

@[simp] theorem negIf_zero (b : Bool) : negIf b (0, 0) = (0, 0) := by
  cases b <;> simp

@[simp] theorem conj_zero : conj (0, 0) = (0, 0) := by
  simp only [conj, Prod.mk.injEq]
  constructor <;> grind

end GaussDyadic

namespace ZPoly

/-- Whether leading-sign normalization negates `p`. -/
@[expose] def leadingCoeffNeg (p : ZPoly) : Bool := decide (DensePoly.leadingCoeff p < 0)

theorem coeff_normalizePrimitiveSign (p : ZPoly) (j : Nat) :
    (normalizePrimitiveSign p).coeff j = (if p.leadingCoeffNeg then -1 else 1) * p.coeff j := by
  unfold normalizePrimitiveSign leadingCoeffNeg
  by_cases h : DensePoly.leadingCoeff p < 0
  · simp [h, DensePoly.coeff_scale_semiring]
  · simp [h]

/-- On primitive input, root negation multiplies coefficient `j` by
`±(-1)^j`, with the sign chosen by leading-sign normalization. -/
theorem coeff_negRoots {p : ZPoly} (hprim : Primitive p) (j : Nat) :
    p.negRoots.coeff j =
      (if (dilate (-1) p).leadingCoeffNeg then -1 else 1) * ((-1) ^ j * p.coeff j) := by
  rw [negRoots_eq_reflect hprim, coeff_normalizePrimitiveSign, coeff_dilate]

end ZPoly

namespace DyadicSquare

@[simp] theorem neg_prec (s : DyadicSquare) : s.neg.prec = s.prec := rfl

@[simp] theorem conj_prec (s : DyadicSquare) : s.conj.prec = s.prec := rfl

theorem neg_center (s : DyadicSquare) : s.neg.center = GaussDyadic.neg s.center := rfl

theorem conj_center (s : DyadicSquare) : s.conj.center = GaussDyadic.conj s.center := rfl

end DyadicSquare

namespace GaussDyadic

theorem scaleConj_negIf (b : Bool) (z : GaussDyadic) (u : _root_.Dyadic) :
    (((negIf b z).1 * u, -((negIf b z).2) * u) : GaussDyadic) =
      negIf b (z.1 * u, -(z.2) * u) := by
  rcases z with ⟨x, y⟩
  cases b
  all_goals simp only [negIf, neg, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq]
  constructor <;> grind

theorem scaleConj_conj (z : GaussDyadic) (u : _root_.Dyadic) :
    (((conj z).1 * u, -((conj z).2) * u) : GaussDyadic) = conj (z.1 * u, -(z.2) * u) := by
  rcases z with ⟨x, y⟩
  simp only [conj, Prod.mk.injEq]
  constructor <;> grind

theorem defectBound_conj (d : GaussDyadic) :
    Hex.Dyadic.abs (1 - (conj d).1) + Hex.Dyadic.abs (conj d).2 =
      Hex.Dyadic.abs (1 - d.1) + Hex.Dyadic.abs d.2 := by
  simp [conj, Dyadic.abs_neg]

end GaussDyadic

/-- The Newton-Kantorovich check sees the Taylor coefficients only up to
per-coefficient signs. -/
theorem TaylorShift.nkWitnessCheck_negIf {p p' : ZPoly} {s s' : DyadicSquare}
    (hprec : s'.prec = s.prec) (shift : TaylorShift p s.center)
    (shift' : TaylorShift p' s'.center) (e : Nat → Bool)
    (hsize : shift'.coeffs.size = shift.coeffs.size)
    (hcoeff : ∀ k, shift'.coeffs.getD k (0, 0) =
      GaussDyadic.negIf (e k) (shift.coeffs.getD k (0, 0))) :
    TaylorShift.nkWitnessCheck s' shift' = TaylorShift.nkWitnessCheck s shift := by
  unfold TaylorShift.nkWitnessCheck
  simp only [hsize, hcoeff, DyadicSquare.radiusHi, hprec, GaussDyadic.normSq_negIf,
    GaussDyadic.scaleConj_negIf, GaussDyadic.mul_negIf, GaussDyadic.lo_negIf,
    GaussDyadic.hi_negIf, Bool.xor_self, GaussDyadic.negIf_false]
  rfl

/-- The Newton-Kantorovich check is invariant under conjugating every Taylor
coefficient. -/
theorem TaylorShift.nkWitnessCheck_conj {p p' : ZPoly} {s s' : DyadicSquare}
    (hprec : s'.prec = s.prec) (shift : TaylorShift p s.center)
    (shift' : TaylorShift p' s'.center)
    (hsize : shift'.coeffs.size = shift.coeffs.size)
    (hcoeff : ∀ k, shift'.coeffs.getD k (0, 0) =
      GaussDyadic.conj (shift.coeffs.getD k (0, 0))) :
    TaylorShift.nkWitnessCheck s' shift' = TaylorShift.nkWitnessCheck s shift := by
  unfold TaylorShift.nkWitnessCheck
  simp only [hsize, hcoeff, DyadicSquare.radiusHi, hprec, GaussDyadic.normSq_conj,
    GaussDyadic.scaleConj_conj, GaussDyadic.mul_conj, GaussDyadic.lo_conj,
    GaussDyadic.hi_conj, GaussDyadic.defectBound_conj]
  rfl

/-- A Pellet comparison sees the coefficients only through `lo` and `hi`. -/
theorem pelletAt_congr {cs cs' : Array GaussDyadic} (hsize : cs'.size = cs.size)
    (hlo : ∀ i, GaussDyadic.lo (cs'.getD i (0, 0)) = GaussDyadic.lo (cs.getD i (0, 0)))
    (hhi : ∀ i, GaussDyadic.hi (cs'.getD i (0, 0)) = GaussDyadic.hi (cs.getD i (0, 0)))
    (k : Nat) (rlo rhi : _root_.Dyadic) :
    pelletAt cs' k rlo rhi = pelletAt cs k rlo rhi := by
  unfold pelletAt
  simp only [hsize, hlo, hhi]

/-- The exact three-radius Pellet check sees the coefficients only through
`lo` and `hi`. -/
theorem TaylorShift.witnessCheck_congr {p p' : ZPoly} {s s' : DyadicSquare}
    (hprec : s'.prec = s.prec) (shift : TaylorShift p s.center)
    (shift' : TaylorShift p' s'.center)
    (hsize : shift'.coeffs.size = shift.coeffs.size)
    (hlo : ∀ i, GaussDyadic.lo (shift'.coeffs.getD i (0, 0)) =
      GaussDyadic.lo (shift.coeffs.getD i (0, 0)))
    (hhi : ∀ i, GaussDyadic.hi (shift'.coeffs.getD i (0, 0)) =
      GaussDyadic.hi (shift.coeffs.getD i (0, 0))) (k : Nat) :
    TaylorShift.witnessCheck s' shift' k = TaylorShift.witnessCheck s shift k := by
  simp only [TaylorShift.witnessCheck, DyadicSquare.radiusLo, DyadicSquare.radiusHi, hprec,
    pelletAt_congr hsize hlo hhi]

/-! ## Soft Graeffe check -/

namespace CoeffBall

theorem truncate_neg (x : _root_.Dyadic) (prec : Int) :
    truncate (-x) prec = -(truncate x prec) := by
  unfold truncate
  have hlt : ∀ y : _root_.Dyadic, y < 0 ↔ HexRootsTheory.Dyadic.toReal y < 0 := by
    intro y
    rw [← HexRootsTheory.Dyadic.toReal_zero, HexRootsTheory.Dyadic.toReal_lt_toReal_iff]
  by_cases hx : x < 0
  · have hnx : ¬ -x < 0 := by
      rw [hlt] at hx ⊢; simp only [HexRootsTheory.Dyadic.toReal_neg]; linarith
    simp only [hx, hnx, ↓reduceIte, _root_.Dyadic.roundUp_eq_neg_roundDown_neg]
    apply HexRootsTheory.Dyadic.toReal_injective
    simp
  · by_cases hnx : -x < 0
    · have hnn : - -x = x := by
        apply HexRootsTheory.Dyadic.toReal_injective; simp
      simp only [hx, hnx, ↓reduceIte, _root_.Dyadic.roundUp_eq_neg_roundDown_neg, hnn]
    · have h0 : x = 0 := by
        apply HexRootsTheory.Dyadic.toReal_injective
        rw [hlt] at hx hnx
        simp only [HexRootsTheory.Dyadic.toReal_neg] at hnx
        simp only [HexRootsTheory.Dyadic.toReal_zero]
        linarith
      subst h0
      rfl

theorem sigPrec_neg (bits : Nat) (x : _root_.Dyadic) : sigPrec bits (-x) = sigPrec bits x := by
  simp [sigPrec, Dyadic.abs_neg]

/-- Negate a ball's centre. -/
@[expose] def neg (b : CoeffBall) : CoeffBall := ⟨GaussDyadic.neg b.center, b.radius⟩

/-- Negate a ball's centre when the flag is set. -/
@[expose] def negIf (f : Bool) (b : CoeffBall) : CoeffBall := if f then neg b else b

/-- Conjugate a ball's centre. -/
@[expose] def conj (b : CoeffBall) : CoeffBall := ⟨GaussDyadic.conj b.center, b.radius⟩

@[simp] theorem negIf_false (b : CoeffBall) : negIf false b = b := rfl

@[simp] theorem negIf_true (b : CoeffBall) : negIf true b = neg b := rfl

private theorem displacement_neg (a t : _root_.Dyadic) :
    Dyadic.abs (-a - -t) = Dyadic.abs (a - t) := by
  rw [show -a - -t = -(a - t) by grind, Dyadic.abs_neg]

theorem normalize_neg (bits : Nat) (z : GaussDyadic) (error : _root_.Dyadic) :
    normalize bits (GaussDyadic.neg z) error = neg (normalize bits z error) := by
  simp only [normalize, GaussDyadic.neg, neg, sigPrec_neg, truncate_neg, displacement_neg]

theorem normalize_negIf (f : Bool) (bits : Nat) (z : GaussDyadic) (error : _root_.Dyadic) :
    normalize bits (GaussDyadic.negIf f z) error = negIf f (normalize bits z error) := by
  cases f
  · rfl
  · exact normalize_neg bits z error

theorem normalize_conj (bits : Nat) (z : GaussDyadic) (error : _root_.Dyadic) :
    normalize bits (GaussDyadic.conj z) error = conj (normalize bits z error) := by
  simp only [normalize, GaussDyadic.conj, conj, sigPrec_neg, truncate_neg, displacement_neg]

theorem normOne_negIf (f : Bool) (z : GaussDyadic) :
    normOne (GaussDyadic.negIf f z) = normOne z := by
  cases f <;> simp [normOne, GaussDyadic.negIf, GaussDyadic.neg, Dyadic.abs_neg]

theorem normOne_conj (z : GaussDyadic) : normOne (GaussDyadic.conj z) = normOne z := by
  simp [normOne, GaussDyadic.conj, Dyadic.abs_neg]

theorem add_negIf (f : Bool) (bits : Nat) (x y : CoeffBall) :
    add bits (negIf f x) (negIf f y) = negIf f (add bits x y) := by
  cases f
  · rfl
  · simp only [add, negIf_true, neg, GaussDyadic.add_neg, normalize_neg]

theorem sub_negIf (f : Bool) (bits : Nat) (x y : CoeffBall) :
    sub bits (negIf f x) (negIf f y) = negIf f (sub bits x y) := by
  cases f
  · rfl
  · simp only [sub, negIf_true, neg, GaussDyadic.sub_neg, normalize_neg]

theorem mul_negIf (f g : Bool) (bits : Nat) (x y : CoeffBall) :
    mul bits (negIf f x) (negIf g y) = negIf (f ^^ g) (mul bits x y) := by
  have hc : ∀ (f : Bool) (b : CoeffBall), (negIf f b).center = GaussDyadic.negIf f b.center := by
    intro f b; cases f <;> rfl
  have hr : ∀ (f : Bool) (b : CoeffBall), (negIf f b).radius = b.radius := by
    intro f b; cases f <;> rfl
  simp only [mul, hc, hr, normOne_negIf, GaussDyadic.mul_negIf, normalize_negIf]

theorem add_conj (bits : Nat) (x y : CoeffBall) :
    add bits (conj x) (conj y) = conj (add bits x y) := by
  simp only [add, conj, GaussDyadic.add_conj, normalize_conj]

theorem sub_conj (bits : Nat) (x y : CoeffBall) :
    sub bits (conj x) (conj y) = conj (sub bits x y) := by
  simp only [sub, conj, GaussDyadic.sub_conj, normalize_conj]

theorem mul_conj (bits : Nat) (x y : CoeffBall) :
    mul bits (conj x) (conj y) = conj (mul bits x y) := by
  simp only [mul, conj, normOne_conj, GaussDyadic.mul_conj, normalize_conj]

@[simp] theorem negIf_zero (f : Bool) : negIf f zero = zero := by
  cases f
  · rfl
  · simp only [negIf_true, neg, zero, GaussDyadic.neg_zero]

@[simp] theorem conj_zero : conj zero = zero := by
  simp only [conj, zero, GaussDyadic.conj_zero]

theorem lo_negIf (f : Bool) (b : CoeffBall) : (negIf f b).lo = b.lo := by
  cases f <;> simp [lo, negIf, neg, GaussDyadic.neg, Dyadic.abs_neg]

theorem hi_negIf (f : Bool) (b : CoeffBall) : (negIf f b).hi = b.hi := by
  have := normOne_negIf f b.center
  cases f <;> simp_all [hi, negIf, neg, GaussDyadic.negIf]

theorem lo_conj (b : CoeffBall) : (conj b).lo = b.lo := by
  simp [lo, conj, GaussDyadic.conj, Dyadic.abs_neg]

theorem hi_conj (b : CoeffBall) : (conj b).hi = b.hi := by
  simp [hi, conj, normOne_conj]

end CoeffBall

/-- A soft Pellet comparison sees the balls only through `lo` and `hi`. -/
theorem softPelletAt_congr {cs cs' : Array CoeffBall} (hsize : cs'.size = cs.size)
    (hlo : ∀ i, (cs'.getD i CoeffBall.zero).lo = (cs.getD i CoeffBall.zero).lo)
    (hhi : ∀ i, (cs'.getD i CoeffBall.zero).hi = (cs.getD i CoeffBall.zero).hi)
    (k : Nat) (rlo rhi : _root_.Dyadic) :
    softPelletAt cs' k rlo rhi = softPelletAt cs k rlo rhi := by
  unfold softPelletAt
  simp only [hsize, hlo, hhi]

theorem softPelletThree_congr {cs cs' : Array CoeffBall} (hsize : cs'.size = cs.size)
    (hlo : ∀ i, (cs'.getD i CoeffBall.zero).lo = (cs.getD i CoeffBall.zero).lo)
    (hhi : ∀ i, (cs'.getD i CoeffBall.zero).hi = (cs.getD i CoeffBall.zero).hi)
    (k : Nat) (rs : SoftRadii) :
    softPelletThree cs' k rs = softPelletThree cs k rs := by
  simp only [softPelletThree, softPelletAt_congr hsize hlo hhi]

/-- A Graeffe step erases a coefficient sign pattern that is constant on even
and on odd indices. -/
theorem graeffe_negIf (bits : Nat) {cs cs' : Array CoeffBall} (e : Nat → Bool)
    (hsize : cs'.size = cs.size)
    (hcoeff : ∀ j, cs'.getD j CoeffBall.zero = CoeffBall.negIf (e j) (cs.getD j CoeffBall.zero))
    (heven : ∀ i j, (e (2 * i) ^^ e (2 * j)) = false)
    (hodd : ∀ i j, (e (2 * i + 1) ^^ e (2 * j + 1)) = false) :
    graeffe bits cs' = graeffe bits cs := by
  unfold graeffe graeffeEven graeffeOdd
  simp only [hsize, hcoeff, CoeffBall.mul_negIf, heven, hodd, CoeffBall.negIf_false]

/-- A Graeffe step commutes with conjugating every ball. -/
theorem graeffe_conj (bits : Nat) {cs cs' : Array CoeffBall}
    (hsize : cs'.size = cs.size)
    (hcoeff : ∀ j, cs'.getD j CoeffBall.zero = CoeffBall.conj (cs.getD j CoeffBall.zero)) :
    (graeffe bits cs').size = (graeffe bits cs).size ∧
      ∀ j, (graeffe bits cs').getD j CoeffBall.zero =
        CoeffBall.conj ((graeffe bits cs).getD j CoeffBall.zero) := by
  refine ⟨by simp [hsize], ?_⟩
  intro j
  have hfold : ∀ (l : List Nat) (f : Nat → CoeffBall) (a : CoeffBall),
      l.foldl (fun acc i => CoeffBall.add bits acc (CoeffBall.conj (f i))) (CoeffBall.conj a) =
        CoeffBall.conj (l.foldl (fun acc i => CoeffBall.add bits acc (f i)) a) := by
    intro l f a
    induction l generalizing a with
    | nil => rfl
    | cons i l ih => simp only [List.foldl_cons, CoeffBall.add_conj, ih]
  have hfold0 : ∀ (l : List Nat) (f : Nat → CoeffBall),
      l.foldl (fun acc i => CoeffBall.add bits acc (CoeffBall.conj (f i))) CoeffBall.zero =
        CoeffBall.conj (l.foldl (fun acc i => CoeffBall.add bits acc (f i)) CoeffBall.zero) := by
    intro l f
    have := hfold l f CoeffBall.zero
    rwa [CoeffBall.conj_zero] at this
  simp only [graeffe, graeffeEven, graeffeOdd, hsize, hcoeff, CoeffBall.mul_conj,
    Array.getD_eq_getD_getElem?, Array.getElem?_map, Array.getElem?_range]
  split
  · simp only [Option.map_some, Option.getD_some]
    split
    · simp only [hfold0]
    · simp only [hfold0, CoeffBall.sub_conj]
  · simp

/-- The soft Graeffe loop is unchanged by a sign pattern that is constant on
even and on odd indices. -/
theorem softGraeffeLoop_negIf (bits k rounds : Nat) {cs cs' : Array CoeffBall}
    (rs : SoftRadii) (e : Nat → Bool) (hsize : cs'.size = cs.size)
    (hcoeff : ∀ j, cs'.getD j CoeffBall.zero = CoeffBall.negIf (e j) (cs.getD j CoeffBall.zero))
    (heven : ∀ i j, (e (2 * i) ^^ e (2 * j)) = false)
    (hodd : ∀ i j, (e (2 * i + 1) ^^ e (2 * j + 1)) = false) :
    softGraeffeLoop bits k rounds cs' rs = softGraeffeLoop bits k rounds cs rs := by
  have hlo : ∀ i, (cs'.getD i CoeffBall.zero).lo = (cs.getD i CoeffBall.zero).lo := by
    intro i; rw [hcoeff, CoeffBall.lo_negIf]
  have hhi : ∀ i, (cs'.getD i CoeffBall.zero).hi = (cs.getD i CoeffBall.zero).hi := by
    intro i; rw [hcoeff, CoeffBall.hi_negIf]
  cases rounds with
  | zero => exact softPelletThree_congr hsize hlo hhi k rs
  | succ rounds =>
      simp only [softGraeffeLoop, softPelletThree_congr hsize hlo hhi k rs,
        graeffe_negIf bits e hsize hcoeff heven hodd]

/-- The soft Graeffe loop is unchanged by conjugating every ball. -/
theorem softGraeffeLoop_conj (bits k rounds : Nat) {cs cs' : Array CoeffBall}
    (rs : SoftRadii) (hsize : cs'.size = cs.size)
    (hcoeff : ∀ j, cs'.getD j CoeffBall.zero = CoeffBall.conj (cs.getD j CoeffBall.zero)) :
    softGraeffeLoop bits k rounds cs' rs = softGraeffeLoop bits k rounds cs rs := by
  induction rounds generalizing cs cs' rs with
  | zero =>
      exact softPelletThree_congr hsize (fun i => by rw [hcoeff, CoeffBall.lo_conj])
        (fun i => by rw [hcoeff, CoeffBall.hi_conj]) k rs
  | succ rounds ih =>
      obtain ⟨hsize', hcoeff'⟩ := graeffe_conj bits hsize hcoeff
      simp only [softGraeffeLoop,
        softPelletThree_congr hsize (fun i => by rw [hcoeff, CoeffBall.lo_conj])
          (fun i => by rw [hcoeff, CoeffBall.hi_conj]) k rs,
        ih rs.square hsize' hcoeff']

namespace GaussDyadic

theorem mul_negIf_left (b : Bool) (z w : GaussDyadic) :
    mul (negIf b z) w = negIf b (mul z w) := by
  cases b <;> simp [mul_neg_left]

theorem ofInt_neg (n : Int) : ofInt (-n) = neg (ofInt n) := by
  simp only [ofInt, neg, Prod.mk.injEq]
  constructor
  · apply HexRootsTheory.Dyadic.toReal_injective; simp
  · rfl

theorem conj_ofInt (n : Int) : conj (ofInt n) = ofInt n := by
  simp [ofInt, conj]

end GaussDyadic

private theorem softTaylorState_succ (p : ZPoly) (c : GaussDyadic) (bits k n : Nat) :
    softTaylorState p c bits k (n + 1) =
      softTaylorStep p c bits k (softTaylorState p c bits k n) n := by
  simp [softTaylorState, List.range_succ, List.foldl_append]

private theorem parity_step (g : Bool) (r : Nat) :
    ((g && r % 2 == 1) ^^ g) = (g && (r + 1) % 2 == 1) := by
  rcases Nat.mod_two_eq_zero_or_one r with h | h <;> cases g <;>
    simp [h, Nat.add_mod]

/-- Soft Taylor accumulation under a coefficient sign pattern `f` and an
optional negation of the centre. -/
theorem softTaylorState_negIf {p p' : ZPoly} {c c' : GaussDyadic} (bits k : Nat)
    (g : Bool) (hc : c' = GaussDyadic.negIf g c) (f : Nat → Bool)
    (hcoeff : ∀ j, p'.coeff j = if f j then -p.coeff j else p.coeff j) (F : Bool)
    (hF : ∀ r, (f (k + r) ^^ (g && r % 2 == 1)) = F) (n : Nat) :
    softTaylorState p' c' bits k n =
      (CoeffBall.negIf F (softTaylorState p c bits k n).1,
        CoeffBall.negIf (g && n % 2 == 1) (softTaylorState p c bits k n).2) := by
  induction n with
  | zero => simp [softTaylorState]
  | succ n ih =>
      rw [softTaylorState_succ, softTaylorState_succ, ih]
      have hpoint : ∀ (b : Bool) (x : Int), CoeffBall.point bits
          (GaussDyadic.ofInt (if b then -x else x)) =
            CoeffBall.negIf b (CoeffBall.point bits (GaussDyadic.ofInt x)) := by
        intro b x
        cases b
        · rfl
        · simp only [ite_true, GaussDyadic.ofInt_neg, CoeffBall.point,
            CoeffBall.normalize_neg, CoeffBall.negIf_true]
      have hscalar : (Int.ofNat (Nat.binom (k + n) k) * p'.coeff (k + n)) =
          if f (k + n) then -(Int.ofNat (Nat.binom (k + n) k) * p.coeff (k + n))
          else Int.ofNat (Nat.binom (k + n) k) * p.coeff (k + n) := by
        rw [hcoeff]; split <;> simp
      have hcball : CoeffBall.point bits c' = CoeffBall.negIf g (CoeffBall.point bits c) := by
        rw [hc, CoeffBall.point, CoeffBall.normalize_negIf]; rfl
      simp only [softTaylorStep, hscalar, hpoint, hcball, CoeffBall.mul_negIf, hF,
        CoeffBall.add_negIf, parity_step]

/-- Soft Taylor accumulation at the conjugate centre is the conjugate. -/
theorem softTaylorState_conj (p : ZPoly) (c : GaussDyadic) (bits k n : Nat) :
    softTaylorState p (GaussDyadic.conj c) bits k n =
      (CoeffBall.conj (softTaylorState p c bits k n).1,
        CoeffBall.conj (softTaylorState p c bits k n).2) := by
  have hpoint : ∀ x : Int, CoeffBall.point bits (GaussDyadic.ofInt x) =
      CoeffBall.conj (CoeffBall.point bits (GaussDyadic.ofInt x)) := by
    intro x
    rw [CoeffBall.point, ← CoeffBall.normalize_conj, GaussDyadic.conj_ofInt]
  induction n with
  | zero =>
      simp only [softTaylorState, List.range_zero, List.foldl_nil, CoeffBall.conj_zero]
      exact congrArg _ (hpoint 1)
  | succ n ih =>
      rw [softTaylorState_succ, softTaylorState_succ, ih]
      have hmulP : ∀ (x : Int) (b : CoeffBall),
          CoeffBall.mul bits (CoeffBall.point bits (GaussDyadic.ofInt x)) (CoeffBall.conj b) =
            CoeffBall.conj (CoeffBall.mul bits (CoeffBall.point bits (GaussDyadic.ofInt x)) b) := by
        intro x b
        conv_lhs => rw [hpoint x]
        rw [CoeffBall.mul_conj]
      have hc : CoeffBall.point bits (GaussDyadic.conj c) =
          CoeffBall.conj (CoeffBall.point bits c) := CoeffBall.normalize_conj bits c 0
      simp only [softTaylorStep, hmulP, hc, CoeffBall.add_conj, CoeffBall.mul_conj]

theorem taylorBalls_negIf {p p' : ZPoly} {s s' : DyadicSquare} (bits : Nat)
    (hprec : s'.prec = s.prec) (g : Bool) (hc : s'.center = GaussDyadic.negIf g s.center)
    (hsize : p'.size = p.size) (f : Nat → Bool)
    (hcoeff : ∀ j, p'.coeff j = if f j then -p.coeff j else p.coeff j) (F : Nat → Bool)
    (hF : ∀ k r, (f (k + r) ^^ (g && r % 2 == 1)) = F k) :
    ∀ j, (taylorBalls p' s' bits).getD j CoeffBall.zero =
      CoeffBall.negIf (F j) ((taylorBalls p s bits).getD j CoeffBall.zero) := by
  intro j
  simp only [taylorBalls, Array.getD_eq_getD_getElem?, Array.getElem?_map,
    Array.getElem?_range, hsize, hprec]
  split
  · simp only [Option.map_some, Option.getD_some, softTaylorCoeff,
      softTaylorState_negIf bits j g hc f hcoeff (F j) (hF j), hsize]
    have hp : ∀ x : CoeffBall, CoeffBall.mul bits (CoeffBall.negIf (F j) x)
        (CoeffBall.point bits ((Dyadic.ofIntWithPrec 1 s.prec) ^ j, 0)) =
          CoeffBall.negIf (F j) (CoeffBall.mul bits x
            (CoeffBall.point bits ((Dyadic.ofIntWithPrec 1 s.prec) ^ j, 0))) := by
      intro x
      have := CoeffBall.mul_negIf (F j) false bits x
        (CoeffBall.point bits ((Dyadic.ofIntWithPrec 1 s.prec) ^ j, 0))
      simpa using this
    exact hp _
  · simp

theorem taylorBalls_conj (p : ZPoly) (s : DyadicSquare) (bits : Nat) :
    ∀ j, (taylorBalls p s.conj bits).getD j CoeffBall.zero =
      CoeffBall.conj ((taylorBalls p s bits).getD j CoeffBall.zero) := by
  intro j
  simp only [taylorBalls, Array.getD_eq_getD_getElem?, Array.getElem?_map,
    Array.getElem?_range, DyadicSquare.conj_prec, DyadicSquare.conj_center]
  split
  · simp only [Option.map_some, Option.getD_some, softTaylorCoeff, softTaylorState_conj]
    have hh : CoeffBall.point bits ((Dyadic.ofIntWithPrec 1 s.prec) ^ j, 0) =
        CoeffBall.conj (CoeffBall.point bits ((Dyadic.ofIntWithPrec 1 s.prec) ^ j, 0)) := by
      rw [CoeffBall.point, ← CoeffBall.normalize_conj]
      simp only [GaussDyadic.conj, Dyadic.neg_zero]
    rw [hh, CoeffBall.mul_conj, ← hh]
  · simp

theorem seededTaylorBalls_negIf {cs cs' : Array GaussDyadic} {s s' : DyadicSquare}
    (bits : Nat) (hprec : s'.prec = s.prec) (hsize : cs'.size = cs.size) (e : Nat → Bool)
    (hcoeff : ∀ k, cs'.getD k (0, 0) = GaussDyadic.negIf (e k) (cs.getD k (0, 0))) :
    ∀ j, (seededTaylorBalls cs' s' bits).getD j CoeffBall.zero =
      CoeffBall.negIf (e j) ((seededTaylorBalls cs s bits).getD j CoeffBall.zero) := by
  intro j
  simp only [seededTaylorBalls, Array.getD_eq_getD_getElem?, Array.getElem?_map,
    Array.getElem?_range, hsize, hprec]
  split
  · simp only [Option.map_some, Option.getD_some]
    rw [← Array.getD_eq_getD_getElem?, hcoeff, GaussDyadic.mul_negIf_left, CoeffBall.point,
      CoeffBall.normalize_negIf, Array.getD_eq_getD_getElem?]
    rfl
  · simp

theorem seededTaylorBalls_conj {cs cs' : Array GaussDyadic} {s s' : DyadicSquare}
    (bits : Nat) (hprec : s'.prec = s.prec) (hsize : cs'.size = cs.size)
    (hcoeff : ∀ k, cs'.getD k (0, 0) = GaussDyadic.conj (cs.getD k (0, 0))) :
    ∀ j, (seededTaylorBalls cs' s' bits).getD j CoeffBall.zero =
      CoeffBall.conj ((seededTaylorBalls cs s bits).getD j CoeffBall.zero) := by
  intro j
  simp only [seededTaylorBalls, Array.getD_eq_getD_getElem?, Array.getElem?_map,
    Array.getElem?_range, hsize, hprec]
  split
  · simp only [Option.map_some, Option.getD_some]
    have hh : ∀ (a : GaussDyadic) (d : _root_.Dyadic),
        GaussDyadic.mul (GaussDyadic.conj a) (d, 0) =
          GaussDyadic.conj (GaussDyadic.mul a (d, 0)) := by
      intro a d
      have := GaussDyadic.mul_conj a (d, 0)
      simpa [GaussDyadic.conj] using this
    rw [← Array.getD_eq_getD_getElem?, hcoeff, hh, CoeffBall.point,
      CoeffBall.normalize_conj, Array.getD_eq_getD_getElem?]
    rfl
  · simp

end Hex

namespace HexRootsTheory

open Hex

noncomputable section

private def sgn (b : Bool) : ℂ := if b then -1 else 1

private theorem sgn_xor (a b : Bool) : sgn (a ^^ b) = sgn a * sgn b := by
  cases a <;> cases b <;> simp [sgn]

private theorem neg_one_pow_eq_sgn (k : Nat) : (-1 : ℂ) ^ k = sgn (k % 2 == 1) := by
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have : (m + m) % 2 = 0 := by omega
    simp [sgn, ← two_mul, pow_mul]
  · have : (2 * m + 1) % 2 = 1 := by omega
    simp [sgn, this, pow_succ, pow_mul]

private theorem toComplex_negIf (b : Bool) (z : Hex.GaussDyadic) :
    GaussDyadic.toComplex (Hex.GaussDyadic.negIf b z) = sgn b * GaussDyadic.toComplex z := by
  cases b <;> apply Complex.ext <;>
    simp [sgn, Hex.GaussDyadic.negIf, Hex.GaussDyadic.neg, GaussDyadic.toComplex]

private theorem toComplex_neg (z : Hex.GaussDyadic) :
    GaussDyadic.toComplex (Hex.GaussDyadic.neg z) = -GaussDyadic.toComplex z := by
  apply Complex.ext <;> simp [Hex.GaussDyadic.neg, GaussDyadic.toComplex]

private theorem intSign_cast (b : Bool) : (((if b then -1 else 1 : Int)) : ℂ) = sgn b := by
  cases b <;> simp [sgn]

/-- Leading-sign normalization multiplies every exact Taylor coefficient by the
same sign. -/
theorem taylor_normalize (p : Hex.ZPoly) (z : Hex.GaussDyadic) (k : Nat) :
    (Hex.taylor (Hex.ZPoly.normalizePrimitiveSign p) z).getD k (0, 0) =
      Hex.GaussDyadic.negIf p.leadingCoeffNeg ((Hex.taylor p z).getD k (0, 0)) := by
  rw [Hex.taylor_getD, Hex.taylor_getD, Hex.ZPoly.size_normalizePrimitiveSign]
  split
  · apply GaussDyadic.toComplex_injective
    rw [toComplex_negIf, toComplex_taylorCoeff, toComplex_taylorCoeff,
      Hex.ZPoly.size_normalizePrimitiveSign, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r _
    rw [Hex.ZPoly.coeff_normalizePrimitiveSign]
    cases p.leadingCoeffNeg <;> push_cast <;> simp [sgn]
  · simp

/-- On primitive input, root negation multiplies Taylor coefficient `k` at the
negated centre by `±(-1)^k`. -/
theorem taylor_negRoots {p : Hex.ZPoly} (hprim : Hex.ZPoly.Primitive p)
    (z : Hex.GaussDyadic) (k : Nat) :
    (Hex.taylor p.negRoots (Hex.GaussDyadic.neg z)).getD k (0, 0) =
      Hex.GaussDyadic.negIf ((Hex.ZPoly.dilate (-1) p).leadingCoeffNeg ^^ (k % 2 == 1))
        ((Hex.taylor p z).getD k (0, 0)) := by
  rw [Hex.taylor_getD, Hex.taylor_getD, Hex.ZPoly.size_negRoots hprim]
  split
  · apply GaussDyadic.toComplex_injective
    rw [toComplex_negIf, toComplex_taylorCoeff, toComplex_taylorCoeff,
      Hex.ZPoly.size_negRoots hprim, Finset.mul_sum, toComplex_neg, sgn_xor,
      ← neg_one_pow_eq_sgn]
    apply Finset.sum_congr rfl
    intro r _
    rw [Hex.ZPoly.coeff_negRoots hprim]
    have hcast : (((if (Hex.ZPoly.dilate (-1) p).leadingCoeffNeg then -1 else 1 : Int)) : ℂ) =
        sgn (Hex.ZPoly.dilate (-1) p).leadingCoeffNeg := intSign_cast _
    push_cast at hcast ⊢
    rw [hcast]
    have hsq : (-1 : ℂ) ^ r * (-1) ^ r = 1 := by rw [← mul_pow]; norm_num
    rw [neg_pow, pow_add]
    linear_combination
      (sgn (Hex.ZPoly.dilate (-1) p).leadingCoeffNeg * (-1) ^ k * ((k + r).choose k : ℂ) *
        (p.coeff (k + r) : ℂ) * GaussDyadic.toComplex z ^ r) * hsq
  · simp

/-- Exact Taylor coefficients of an integer polynomial at the conjugate centre
are the conjugates. -/
theorem taylor_conj (p : Hex.ZPoly) (z : Hex.GaussDyadic) (k : Nat) :
    (Hex.taylor p (Hex.GaussDyadic.conj z)).getD k (0, 0) =
      Hex.GaussDyadic.conj ((Hex.taylor p z).getD k (0, 0)) := by
  rw [Hex.taylor_getD, Hex.taylor_getD]
  split
  · apply GaussDyadic.toComplex_injective
    rw [GaussDyadic.toComplex_conj, toComplex_taylorCoeff, toComplex_taylorCoeff,
      GaussDyadic.toComplex_conj, Complex.star_def, map_sum]
    apply Finset.sum_congr rfl
    intro r _
    simp [map_mul, map_pow, map_natCast, map_intCast]
  · simp

end

end HexRootsTheory

namespace Hex

private theorem natDegree_eq {p p' : ZPoly} (hsize : p'.size = p.size) :
    p'.natDegree = p.natDegree := by
  rw [DensePoly.natDegree_eq_size_sub_one, DensePoly.natDegree_eq_size_sub_one, hsize]

/-- Every atom check is unchanged by a sign pattern on the Taylor coefficients
that comes from a sign pattern on the polynomial coefficients and an optional
negation of the centre. -/
theorem atomChecks_negIf {p p' : ZPoly} {s s' : DyadicSquare}
    (hprec : s'.prec = s.prec) (g : Bool) (hc : s'.center = GaussDyadic.negIf g s.center)
    (hsize : p'.size = p.size) (f : Nat → Bool)
    (hcoeff : ∀ j, p'.coeff j = if f j then -p.coeff j else p.coeff j) (F : Nat → Bool)
    (hF : ∀ k r, (f (k + r) ^^ (g && r % 2 == 1)) = F k)
    (heven : ∀ i j, (F (2 * i) ^^ F (2 * j)) = false)
    (hodd : ∀ i j, (F (2 * i + 1) ^^ F (2 * j + 1)) = false)
    (htaylor : ∀ k, (taylor p' s'.center).getD k (0, 0) =
      GaussDyadic.negIf (F k) ((taylor p s.center).getD k (0, 0))) :
    nkWitnessCheck p' s' = nkWitnessCheck p s ∧ ∀ k, witnessCheck p' s' k = witnessCheck p s k := by
  have htsize : (taylor p' s'.center).size = (taylor p s.center).size := by
    rw [taylor_size, taylor_size, hsize]
  refine ⟨TaylorShift.nkWitnessCheck_negIf hprec _ _ F htsize htaylor, fun k => ?_⟩
  have hexact := TaylorShift.witnessCheck_congr hprec (TaylorShift.compute p s.center)
    (TaylorShift.compute p' s'.center) htsize
    (fun i => by simp only [TaylorShift.compute, htaylor, GaussDyadic.lo_negIf])
    (fun i => by simp only [TaylorShift.compute, htaylor, GaussDyadic.hi_negIf]) k
  have hAt : ∀ bits, softWitnessAt p' s' k bits = softWitnessAt p s k bits := by
    intro bits
    simp only [softWitnessAt, natDegree_eq hsize]
    exact softGraeffeLoop_negIf bits k _ _ F (by simp [taylorBalls, hsize])
      (taylorBalls_negIf bits hprec g hc hsize f hcoeff F hF) heven hodd
  have hSeed : ∀ bits, (TaylorShift.compute p' s'.center).softSeededWitness s' k bits =
      (TaylorShift.compute p s.center).softSeededWitness s k bits := by
    intro bits
    simp only [TaylorShift.softSeededWitness, natDegree_eq hsize, TaylorShift.compute]
    exact softGraeffeLoop_negIf bits k _ _ F (by simp [seededTaylorBalls, htsize])
      (seededTaylorBalls_negIf bits hprec htsize F htaylor) heven hodd
  simp only [witnessCheck, TaylorShift.combinedWitnessCheck, TaylorShift.softWitnessCheck,
    hprec, hexact, hAt, hSeed]

/-- Conjugating the square changes no atom check. -/
theorem atomChecks_conj (p : ZPoly) (s : DyadicSquare) :
    nkWitnessCheck p s.conj = nkWitnessCheck p s ∧
      ∀ k, witnessCheck p s.conj k = witnessCheck p s k := by
  have htaylor : ∀ k, (taylor p s.conj.center).getD k (0, 0) =
      GaussDyadic.conj ((taylor p s.center).getD k (0, 0)) := fun k => by
    rw [DyadicSquare.conj_center]; exact HexRootsTheory.taylor_conj p s.center k
  have htsize : (taylor p s.conj.center).size = (taylor p s.center).size := by
    rw [taylor_size, taylor_size]
  refine ⟨TaylorShift.nkWitnessCheck_conj (s := s) (s' := s.conj) rfl
    (TaylorShift.compute p s.center) (TaylorShift.compute p s.conj.center) htsize htaylor,
    fun k => ?_⟩
  have hexact := TaylorShift.witnessCheck_congr (s := s) (s' := s.conj) rfl
    (TaylorShift.compute p s.center) (TaylorShift.compute p s.conj.center) htsize
    (fun i => by simp only [TaylorShift.compute, htaylor, GaussDyadic.lo_conj])
    (fun i => by simp only [TaylorShift.compute, htaylor, GaussDyadic.hi_conj]) k
  have hAt : ∀ bits, softWitnessAt p s.conj k bits = softWitnessAt p s k bits := by
    intro bits
    simp only [softWitnessAt]
    exact softGraeffeLoop_conj bits k _ _ (by simp [taylorBalls])
      (taylorBalls_conj p s bits)
  have hSeed : ∀ bits, (TaylorShift.compute p s.conj.center).softSeededWitness s.conj k bits =
      (TaylorShift.compute p s.center).softSeededWitness s k bits := by
    intro bits
    simp only [TaylorShift.softSeededWitness, TaylorShift.compute]
    exact softGraeffeLoop_conj bits k _ _ (by simp [seededTaylorBalls, htsize])
      (seededTaylorBalls_conj bits rfl htsize htaylor)
  simp only [witnessCheck, TaylorShift.combinedWitnessCheck, TaylorShift.softWitnessCheck,
    DyadicSquare.conj_prec, hexact, hAt, hSeed]

private theorem neg_one_pow_mul (j : Nat) (x : Int) :
    (-1) ^ j * x = if j % 2 == 1 then -x else x := by
  rcases Nat.even_or_odd j with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have : (m + m) % 2 = 0 := by omega
    simp [← two_mul, pow_mul]
  · have : (2 * m + 1) % 2 = 1 := by omega
    simp [this, pow_succ, pow_mul]

/-- Root negation of a primitive polynomial, with the reflected square, changes
no atom check. -/
theorem atomChecks_negRoots {p : ZPoly} (hprim : ZPoly.Primitive p) (s : DyadicSquare) :
    nkWitnessCheck p.negRoots s.neg = nkWitnessCheck p s ∧
      ∀ k, witnessCheck p.negRoots s.neg k = witnessCheck p s k := by
  refine atomChecks_negIf (p := p) (p' := p.negRoots) (s := s) (s' := s.neg) rfl true rfl
    (ZPoly.size_negRoots hprim) (fun j => (ZPoly.dilate (-1) p).leadingCoeffNeg ^^ (j % 2 == 1)) ?_
    (fun k => (ZPoly.dilate (-1) p).leadingCoeffNeg ^^ (k % 2 == 1))
    ?_ ?_ ?_ ?_
  · intro j
    rw [ZPoly.coeff_negRoots hprim, neg_one_pow_mul]
    cases (ZPoly.dilate (-1) p).leadingCoeffNeg <;> cases j % 2 == 1 <;> simp
  · intro k r
    rcases Nat.mod_two_eq_zero_or_one k with hk | hk <;>
      rcases Nat.mod_two_eq_zero_or_one r with hr | hr <;>
      simp [Nat.add_mod, hk, hr]
  · intro i j; simp
  · intro i j; simp [Nat.add_mod]
  · intro k
    rw [DyadicSquare.neg_center]
    exact HexRootsTheory.taylor_negRoots hprim s.center k

/-- Leading-sign normalization changes no atom check. -/
theorem atomChecks_normalize (p : ZPoly) (s : DyadicSquare) :
    nkWitnessCheck (ZPoly.normalizePrimitiveSign p) s = nkWitnessCheck p s ∧
      ∀ k, witnessCheck (ZPoly.normalizePrimitiveSign p) s k = witnessCheck p s k := by
  refine atomChecks_negIf (p := p) (p' := ZPoly.normalizePrimitiveSign p) (s := s) (s' := s) rfl
    false rfl (ZPoly.size_normalizePrimitiveSign p) (fun _ => p.leadingCoeffNeg) ?_
    (fun _ => p.leadingCoeffNeg) ?_ ?_ ?_ ?_
  · intro j
    rw [ZPoly.coeff_normalizePrimitiveSign]
    cases p.leadingCoeffNeg <;> simp
  · intro k r; simp
  · intro i j; simp
  · intro i j; simp
  · exact HexRootsTheory.taylor_normalize p s.center

private theorem transport {p p' : ZPoly} {s s' : DyadicSquare}
    (h : nkWitnessCheck p' s' = nkWitnessCheck p s ∧
      ∀ k, witnessCheck p' s' k = witnessCheck p s k)
    (hw : Hex.atomWitness p s) : Hex.atomWitness p' s' := by
  unfold Hex.atomWitness nkWitness witness at *
  rw [h.1, h.2]
  exact hw

/-- Every structural atom certificate satisfies `atomWitness`: exact
reflection and leading-sign normalization change no atom check. -/
theorem AtomCertificate.atomWitness {p : ZPoly} {s : DyadicSquare} :
    AtomCertificate p s → Hex.atomWitness p s
  | .nk h => Or.inl h
  | .pellet h => Or.inr h
  | @AtomCertificate.neg p s hprim certificate =>
      transport (atomChecks_negRoots hprim s) certificate.atomWitness
  | @AtomCertificate.normalize p s certificate =>
      transport (atomChecks_normalize p s) certificate.atomWitness
  | @AtomCertificate.conj p s certificate =>
      transport (atomChecks_conj p s) certificate.atomWitness

end Hex

/--
info: 'Hex.atomChecks_negRoots' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Hex.atomChecks_negRoots

/--
info: 'Hex.atomChecks_normalize' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Hex.atomChecks_normalize

/--
info: 'Hex.atomChecks_conj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Hex.atomChecks_conj

/--
info: 'Hex.AtomCertificate.atomWitness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Hex.AtomCertificate.atomWitness
