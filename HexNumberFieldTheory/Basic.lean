/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexNumberField
public import HexNumberFieldTheory.Orientation
public import HexResultantTheory
public import HexBerlekampZassenhausTheory
public import HexRootsTheory
public import HexPolyZTheory
public import Mathlib.FieldTheory.Minpoly.Field

public section

/-!
# Semantic interpretation of executable algebraic numbers

This module fixes the complex value represented by every selected isolation and
the evaluation map for a checked fixed presentation. Separate modules state
the algebraic laws and completeness results over this semantic boundary.
-/

namespace Hex

/-- Checked irreducibility evidence implies irreducibility of the integer polynomial. -/
theorem ZPoly.IrreducibleEvidence.irreducible {p : ZPoly} (h : ZPoly.IrreducibleEvidence p) :
    ZPoly.Irreducible p := by
  cases h with
  | isIrreducible h _ => exact (ZPoly.isIrreducible_iff p).mp h
  | factor work multiplicity hmem _ =>
    rw [work.result_eq] at hmem
    exact HexBerlekampZassenhausTheory.factorize_irreducible_of_nonUnit _ _ hmem

/-- A checked irreducible polynomial is irreducible. -/
theorem ZPoly.CheckedIrreducible.irreducible (p : ZPoly) [h : ZPoly.CheckedIrreducible p] :
    ZPoly.Irreducible p :=
  h.evidence.irreducible

/-- The factorization-backed Boolean checker accepts every checked irreducible polynomial. -/
theorem ZPoly.CheckedIrreducible.isIrreducible_eq_true (p : ZPoly)
    [ZPoly.CheckedIrreducible p] : ZPoly.isIrreducible p = true :=
  (ZPoly.isIrreducible_iff p).mpr (ZPoly.CheckedIrreducible.irreducible p)

/-- The former Boolean field of `ZPoly.CheckedIrreducible`, now a companion consequence. -/
@[deprecated ZPoly.CheckedIrreducible.isIrreducible_eq_true (since := "2026-12-19")]
theorem ZPoly.CheckedIrreducible.is_true {p : ZPoly} [ZPoly.CheckedIrreducible p] :
    ZPoly.isIrreducible p = true :=
  ZPoly.CheckedIrreducible.isIrreducible_eq_true p

/-- A computationally checked irreducible integer polynomial remains
irreducible after extension of coefficients to the rationals. -/
theorem ZPoly.CheckedIrreducible.irreducibleRat (p : ZPoly)
    [ZPoly.CheckedIrreducible p] :
    _root_.Irreducible (HexPolyZTheory.toPolyℚ p) := by
  have hirrZ : _root_.Irreducible (HexPolyZTheory.toPolynomial p) :=
    (Hex.ZPoly.Irreducible_iff_polynomialIrreducible p).mp
      (ZPoly.CheckedIrreducible.irreducible p)
  have hdegree : (HexPolyZTheory.toPolynomial p).natDegree ≠ 0 := by
    rw [HexPolyTheory.natDegree_toPolynomial]
    exact Nat.ne_of_gt (ZPoly.CheckedIrreducible.pos_degree (p := p))
  have hprimitive : (HexPolyZTheory.toPolynomial p).IsPrimitive :=
    hirrZ.isPrimitive hdegree
  exact
    ((Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast
      hprimitive).mp hirrZ)

/-- A computationally checked irreducible integer polynomial is separable over
the rationals. The factorization correspondence supplies irreducibility; this
is the semantic bridge used by quotient-root interpretation. -/
theorem ZPoly.CheckedIrreducible.separable (p : ZPoly)
    [ZPoly.CheckedIrreducible p] :
    (HexPolyZTheory.toPolyℚ p).Separable := by
  exact (ZPoly.CheckedIrreducible.irreducibleRat p).separable

namespace AlgebraicRoot

/-- The complex value selected by a factorization-lazy algebraic root. -/
@[expose]
noncomputable def toComplex (a : AlgebraicRoot) : ℂ :=
  a.rep.root

/-- The selected value zeros the enclosing integer polynomial. -/
theorem toComplex_isRoot (a : AlgebraicRoot) :
    (HexRootsTheory.toPolyℂ a.p).eval a.toComplex = 0 := by
  exact HexRootsTheory.RefinedIsolation.isRoot a.rep

end AlgebraicRoot

namespace AlgebraicNumber

/-- The complex value selected by a canonical algebraic number. -/
@[expose]
noncomputable def toComplex (a : AlgebraicNumber) : ℂ :=
  a.rep.root

/-- A canonical algebraic number stores its primitive positive associate of the
rational minimal polynomial. -/
theorem p_eq_minpoly (a : AlgebraicNumber) :
    (a.p.leadingCoeff : Rat)⁻¹ • HexPolyZTheory.toPolyℚ a.p =
      minpoly Rat a.toComplex := by
  let : ZPoly.CheckedIrreducible a.p := a.checked
  have hroot :
      Polynomial.aeval a.toComplex (HexPolyZTheory.toPolyℚ a.p) = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
    have hcomp :
        (algebraMap Rat ℂ).comp (Int.castRingHom Rat) =
          Int.castRingHom ℂ :=
      RingHom.ext_int _ _
    rw [show
        (HexPolyZTheory.toPolyℚ a.p).map (algebraMap Rat ℂ) =
          HexRootsTheory.toPolyℂ a.p by
      dsimp [HexPolyZTheory.toPolyℚ, HexRootsTheory.toPolyℂ]
      rw [Polynomial.map_map, hcomp]]
    exact AlgebraicRoot.toComplex_isRoot a.toRoot
  have hmin := minpoly.eq_of_irreducible
    (ZPoly.CheckedIrreducible.irreducibleRat a.p) hroot
  have hlc :
      (HexPolyZTheory.toPolyℚ a.p).leadingCoeff =
        (a.p.leadingCoeff : Rat) := by
    rw [HexPolyZTheory.toPolyℚ,
      Polynomial.leadingCoeff_map_of_injective
        (RingHom.injective_int (Int.castRingHom Rat)),
      HexPolyTheory.leadingCoeff_toPolynomial]
    rfl
  rw [hlc] at hmin
  simpa [Polynomial.smul_eq_C_mul, mul_comm] using hmin

end AlgebraicNumber

namespace PolyQuot

variable {p : ZPoly} {x : SimpleRoot p}

/-- Evaluate canonical fixed-field coordinates at their selected complex root.
The representative and quotient equality are explicit inputs so this semantic
map does not depend on an irreducibility proof. -/
@[expose]
noncomputable def toComplex (a : PolyQuot p x)
    (rep : RefinedIsolation p) (_h : SimpleRoot.mk rep = x) : ℂ :=
  (HexPolyTheory.toPolynomial a.coeffs).eval₂ (algebraMap Rat ℂ)
    rep.root

/-- Reduction modulo the defining polynomial preserves evaluation at the
selected root. -/
theorem eval_reduceCoeffs (f : DensePoly Rat)
    (rep : RefinedIsolation p) :
    (HexPolyTheory.toPolynomial (reduceCoeffs p f)).eval₂
        (algebraMap Rat ℂ) rep.root =
      (HexPolyTheory.toPolynomial f).eval₂
        (algebraMap Rat ℂ) rep.root := by
  have hp :
      (HexPolyTheory.toPolynomial (ZPoly.toRatPoly p)).eval₂
          (algebraMap Rat ℂ) rep.root = 0 := by
    rw [HexPolyZTheory.toPolynomial_toRatPoly,
      Polynomial.eval₂_eq_eval_map]
    have hcomp :
        (algebraMap Rat ℂ).comp (Int.castRingHom Rat) =
          Int.castRingHom ℂ :=
      RingHom.ext_int _ _
    rw [show
        (HexPolyZTheory.toPolyℚ p).map (algebraMap Rat ℂ) =
          HexRootsTheory.toPolyℂ p by
      dsimp [HexPolyZTheory.toPolyℚ, HexRootsTheory.toPolyℂ]
      rw [Polynomial.map_map, hcomp]]
    exact HexRootsTheory.RefinedIsolation.isRoot rep
  have hdiv := congrArg
    (fun g : DensePoly Rat =>
      (HexPolyTheory.toPolynomial g).eval₂
        (algebraMap Rat ℂ) rep.root)
    (DensePoly.div_mul_add_mod f (ZPoly.toRatPoly p))
  simpa only [reduceCoeffs, HexPolyTheory.toPolynomial_add,
    HexPolyTheory.toPolynomial_mul, Polynomial.eval₂_add,
    Polynomial.eval₂_mul, hp, mul_zero, zero_add] using hdiv

/-- Fixed-presentation addition agrees with complex addition. -/
theorem map_add (a b : PolyQuot p x) (rep : RefinedIsolation p)
    (h : SimpleRoot.mk rep = x) :
    toComplex (a + b) rep h = toComplex a rep h + toComplex b rep h := by
  change
    (HexPolyTheory.toPolynomial
      (reduceCoeffs p (a.coeffs + b.coeffs))).eval₂
        (algebraMap Rat ℂ) rep.root =
      (HexPolyTheory.toPolynomial a.coeffs).eval₂
          (algebraMap Rat ℂ) rep.root +
        (HexPolyTheory.toPolynomial b.coeffs).eval₂
          (algebraMap Rat ℂ) rep.root
  rw [eval_reduceCoeffs, HexPolyTheory.toPolynomial_add,
    Polynomial.eval₂_add]

/-- Fixed-presentation multiplication agrees with complex multiplication. -/
theorem map_mul (a b : PolyQuot p x) (rep : RefinedIsolation p)
    (h : SimpleRoot.mk rep = x) :
    toComplex (a * b) rep h = toComplex a rep h * toComplex b rep h := by
  change
    (HexPolyTheory.toPolynomial
      (reduceCoeffs p (a.coeffs * b.coeffs))).eval₂
        (algebraMap Rat ℂ) rep.root =
      (HexPolyTheory.toPolynomial a.coeffs).eval₂
          (algebraMap Rat ℂ) rep.root *
        (HexPolyTheory.toPolynomial b.coeffs).eval₂
          (algebraMap Rat ℂ) rep.root
  rw [eval_reduceCoeffs, HexPolyTheory.toPolynomial_mul,
    Polynomial.eval₂_mul]

end PolyQuot

private def RefinedIsolation.castPoly {p q : ZPoly} (h : p = q)
    (r : RefinedIsolation q) : RefinedIsolation p :=
  h.symm ▸ r

private theorem RefinedIsolation.castPoly_square {p q : ZPoly} (h : p = q)
    (r : RefinedIsolation q) :
    (r.castPoly h).1.square = r.1.square := by
  cases h
  rfl

private theorem RefinedIsolation.castPoly_root {p q : ZPoly} (h : p = q)
    (r : RefinedIsolation q) :
    (r.castPoly h).root = r.root := by
  cases h
  rfl

private theorem RefinedIsolation.castPoly_heq {p q : ZPoly} (h : p = q)
    (r : RefinedIsolation q) : HEq (r.castPoly h) r := by
  cases h
  rfl

private theorem AlgebraicNumber.IsCanonical.castPoly {p q : ZPoly}
    (h : p = q) {squarefreeP : HasOnlySimpleRoots p}
    {squarefreeQ : HasOnlySimpleRoots q} {r : RefinedIsolation q}
    (hr : AlgebraicNumber.IsCanonical q squarefreeQ r) :
    AlgebraicNumber.IsCanonical p squarefreeP (r.castPoly h) := by
  cases h
  have hsimple : squarefreeP = squarefreeQ := Subsingleton.elim _ _
  cases hsimple
  exact hr

/-- Deterministic isolation provenance makes a canonical representative unique
once its polynomial and semantic root are fixed. -/
private theorem RefinedIsolation.eq_of_canonical {p : ZPoly}
    {squarefree₁ squarefree₂ : HasOnlySimpleRoots p}
    {r s : RefinedIsolation p}
    (hr : AlgebraicNumber.IsCanonical p squarefree₁ r)
    (hs : AlgebraicNumber.IsCanonical p squarefree₂ s)
    (hroot : r.root = s.root) : r = s := by
  have hsimple : squarefree₁ = squarefree₂ := Subsingleton.elim _ _
  subst squarefree₂
  unfold AlgebraicNumber.IsCanonical at hr hs
  rcases hr with ⟨rfl, hr⟩ | ⟨hpne, isolations, refined, hisolate,
      hrefine, hrmem⟩
  · rcases hs with ⟨_, hs⟩ | ⟨hsne, _⟩
    · exact (eq_of_heq hr).trans (eq_of_heq hs).symm
    · exact (hsne rfl).elim
  · rcases hs with ⟨hpX, _⟩ | ⟨_, isolations', refined', hisolate',
        hrefine', hsmem⟩
    · exact (hpne hpX).elim
    · have hisolations : isolations = isolations' :=
        Option.some.inj (hisolate.symm.trans hisolate')
      subst isolations'
      have hrefined : refined = refined' :=
        Option.some.inj (hrefine.symm.trans hrefine')
      subst refined'
      obtain ⟨i, hiList, hir⟩ := List.getElem_of_mem hrmem
      obtain ⟨j, hjList, hjs⟩ := List.getElem_of_mem hsmem
      have hiRefined : i < refined.size := by simpa using hiList
      have hjRefined : j < refined.size := by simpa using hjList
      have hri : refined[i] = r := by
        rw [← hir]
        exact (Array.getElem_toList hiRefined).symm
      have hsj : refined[j] = s := by
        rw [← hjs]
        exact (Array.getElem_toList hjRefined).symm
      obtain ⟨hsize, hget⟩ :=
        HexRootsTheory.array_mapM_some_get hrefine
      have hi : i < isolations.size := by simpa [hsize] using hiRefined
      have hj : j < isolations.size := by simpa [hsize] using hjRefined
      have htoI := hget i hi hiRefined
      have htoJ := hget j hj hjRefined
      have hrawI : refined[i].1 = isolations[i] := by
        rw [DyadicRootIsolation.toRefined?] at htoI
        split at htoI
        · exact (congrArg Subtype.val (Option.some.inj htoI)).symm
        · simp at htoI
      have hrawJ : refined[j].1 = isolations[j] := by
        rw [DyadicRootIsolation.toRefined?] at htoJ
        split at htoJ
        · exact (congrArg Subtype.val (Option.some.inj htoJ)).symm
        · simp at htoJ
      have hij : i = j := by
        by_contra hij
        apply HexRootsTheory.isolateComplexRoots?_roots_ne p squarefree₁
          (separationDepth p : Int) .nkThenPellet hisolate hi hj hij
        rw [← hrawI, ← hrawJ]
        change HexRootsTheory.DyadicRootIsolation.root r.1 =
          HexRootsTheory.DyadicRootIsolation.root s.1 at hroot
        simpa [hri, hsj] using hroot
      subst j
      exact hri.symm.trans hsj

private theorem AlgebraicNumber.eq_polynomial {a b : AlgebraicNumber}
    (h : a.toComplex = b.toComplex) : a.p = b.p := by
  have hscaled :
      Polynomial.C (a.p.leadingCoeff : Rat)⁻¹ *
          HexPolyZTheory.toPolyℚ a.p =
        Polynomial.C (b.p.leadingCoeff : Rat)⁻¹ *
          HexPolyZTheory.toPolyℚ b.p := by
    simpa [Polynomial.smul_eq_C_mul] using
      (AlgebraicNumber.p_eq_minpoly a).trans
        ((congrArg (minpoly Rat) h).trans
          (AlgebraicNumber.p_eq_minpoly b).symm)
  have halc : (a.p.leadingCoeff : Rat) ≠ 0 := by
    exact_mod_cast (ne_of_gt a.pos_lc)
  have hblc : (b.p.leadingCoeff : Rat) ≠ 0 := by
    exact_mod_cast (ne_of_gt b.pos_lc)
  have haunit : IsUnit (Polynomial.C (a.p.leadingCoeff : Rat)⁻¹) :=
    Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (inv_ne_zero halc))
  have hbunit : IsUnit (Polynomial.C (b.p.leadingCoeff : Rat)⁻¹) :=
    Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (inv_ne_zero hblc))
  have hrat : Associated (HexPolyZTheory.toPolyℚ a.p)
      (HexPolyZTheory.toPolyℚ b.p) :=
    (associated_unit_mul_left _ _ haunit).symm |>.trans <|
      (Associated.of_eq hscaled).trans (associated_unit_mul_left _ _ hbunit)
  have haprim := HexPolyZTheory.isPrimitive_toPolynomial_of_primitive a.p a.prim
  have hbprim := HexPolyZTheory.isPrimitive_toPolynomial_of_primitive b.p b.prim
  have hint : Associated (HexPolyZTheory.toPolynomial a.p)
      (HexPolyZTheory.toPolynomial b.p) :=
    dvd_dvd_iff_associated.mp ⟨
      (Polynomial.IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast _ _ haprim).mpr
        hrat.dvd,
      (Polynomial.IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast _ _ hbprim).mpr
        hrat.symm.dvd⟩
  exact
    HexBerlekampZassenhausTheory.zpoly_eq_of_toPolynomial_associated_of_primitive_pos_leading
        a.prim b.prim a.pos_lc b.pos_lc hint

private def AlgebraicNumber.OrientedIsolation.castPoly {p q : ZPoly} (h : p = q)
    (r : AlgebraicNumber.OrientedIsolation q) : AlgebraicNumber.OrientedIsolation p :=
  h.symm ▸ r

private theorem AlgebraicNumber.OrientedIsolation.castPoly_base {p q : ZPoly} (h : p = q)
    (r : AlgebraicNumber.OrientedIsolation q) :
    (r.castPoly h).base = r.base.castPoly h := by cases h; rfl

private theorem AlgebraicNumber.OrientedIsolation.castPoly_root {p q : ZPoly} (h : p = q)
    (r : AlgebraicNumber.OrientedIsolation q) :
    (r.castPoly h).rep.root = r.rep.root := by cases h; rfl

private theorem AlgebraicNumber.OrientedIsolation.castPoly_heq {p q : ZPoly} (h : p = q)
    (r : AlgebraicNumber.OrientedIsolation q) : HEq (r.castPoly h) r := by cases h; rfl

/-- Canonical algebraic numbers are determined by their represented complex
value. -/
theorem AlgebraicNumber.toComplex_injective :
    Function.Injective AlgebraicNumber.toComplex := by
  intro a b hroot
  have hp := AlgebraicNumber.eq_polynomial hroot
  apply AlgebraicNumber.ext a b hp
  let s := b.isolation.castPoly hp
  have hs : AlgebraicNumber.IsCanonical a.p a.squarefree s.base := by
    rw [AlgebraicNumber.OrientedIsolation.castPoly_base]
    exact AlgebraicNumber.IsCanonical.castPoly hp b.canonical
  have heq : a.isolation.rep.root = s.rep.root := by
    rw [AlgebraicNumber.OrientedIsolation.castPoly_root]
    exact hroot
  have hb := RefinedIsolation.eq_of_canonical a.canonical hs
    (AlgebraicNumber.OrientedIsolation.base_root_eq _ _ heq)
  have hi : a.isolation = s := AlgebraicNumber.OrientedIsolation.ext _ _ hb
    (AlgebraicNumber.OrientedIsolation.side_eq _ _ heq)
  have hcast : HEq s b.isolation := b.isolation.castPoly_heq hp
  exact (heq_of_eq hi).trans hcast

/--
info: 'Hex.AlgebraicNumber.toComplex_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms AlgebraicNumber.toComplex_injective

/-- Canonical zero denotes complex zero. -/
@[simp] theorem AlgebraicNumber.zero_toComplex :
    (0 : AlgebraicNumber).toComplex = 0 := by
  have hroot := AlgebraicRoot.toComplex_isRoot
    (0 : AlgebraicNumber).toRoot
  change (HexRootsTheory.toPolyℂ (0 : AlgebraicNumber).p).eval
    (0 : AlgebraicNumber).toComplex = 0 at hroot
  rw [AlgebraicNumber.zero_p] at hroot
  simpa [HexRootsTheory.toPolyℂ, ZPoly.X] using hroot

/-- Successful canonicalization preserves the complex root selected by the
supplied refined isolation, including the explicit canonical-zero path. -/
theorem AlgebraicNumber.ofNormalized?_toComplex
    (p : ZPoly) (prim : ZPoly.Primitive p) (pos_lc : 0 < p.leadingCoeff)
    (pos_degree : 0 < p.natDegree)
    (checked : ZPoly.CheckedIrreducible p) (squarefree : HasOnlySimpleRoots p)
    (rep : RefinedIsolation p) {a : AlgebraicNumber}
    (h : AlgebraicNumber.ofNormalized? p prim pos_lc pos_degree checked
      squarefree rep = some a) :
    a.toComplex = rep.root := by
  rcases AlgebraicNumber.ofNormalized?_spec p prim pos_lc pos_degree checked
      squarefree rep h with hzero | hinter
  · rcases hzero with ⟨hp, rfl⟩
    subst p
    rw [AlgebraicNumber.zero_toComplex]
    have hroot : rep.root = 0 := by
      simpa [HexRootsTheory.toPolyℂ, ZPoly.X] using
        HexRootsTheory.RefinedIsolation.isRoot rep
    exact hroot.symm
  · obtain ⟨hp, hinter⟩ := hinter
    let arep : RefinedIsolation p := hp ▸ a.rep
    have haroot : arep.root = a.rep.root := by
      cases hp
      rfl
    have hroot :=
      (HexRootsTheory.RefinedIsolation.intersects_iff_root_eq
        arep rep).mp hinter
    change a.rep.root = rep.root
    rw [← haroot]
    exact hroot

/-- Canonical Boolean equality is equality of represented complex values. -/
theorem AlgebraicNumber.beq_iff (a b : AlgebraicNumber) :
    (a == b) ↔ a.toComplex = b.toComplex := by
  change AlgebraicNumber.beq a b = true ↔ a.toComplex = b.toComplex
  rw [AlgebraicNumber.beq]
  rw [Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨hp, hmeet⟩
    let brep : RefinedIsolation a.p := b.rep.castPoly hp
    let : ZPoly.CheckedIrreducible a.p := a.checked
    have hinter : Intersects a.rep brep := by
      change a.rep.1.square.discsMeet brep.1.square = true
      rw [show brep.1.square = b.rep.1.square by
        exact RefinedIsolation.castPoly_square hp b.rep]
      exact hmeet
    have hroot :=
      (HexRootsTheory.RefinedIsolation.intersects_iff_root_eq
        a.rep brep).mp hinter
    change a.rep.root = b.rep.root
    rw [← RefinedIsolation.castPoly_root hp b.rep]
    exact hroot
  · intro hroot
    have hp := AlgebraicNumber.eq_polynomial hroot
    refine ⟨hp, ?_⟩
    let brep : RefinedIsolation a.p := b.rep.castPoly hp
    let : ZPoly.CheckedIrreducible a.p := a.checked
    have hroot' : a.rep.root = brep.root := by
      rw [show brep.root = b.rep.root by
        exact RefinedIsolation.castPoly_root hp b.rep]
      exact hroot
    have hinter : Intersects a.rep brep :=
      (HexRootsTheory.RefinedIsolation.intersects_iff_root_eq
        a.rep brep).mpr hroot'
    change a.rep.1.square.discsMeet b.rep.1.square = true
    change a.rep.1.square.discsMeet brep.1.square = true at hinter
    rw [show brep.1.square = b.rep.1.square by
      exact RefinedIsolation.castPoly_square hp b.rep] at hinter
    exact hinter

/-- Canonical Boolean equality agrees with Lean equality. -/
instance : LawfulBEq AlgebraicNumber where
  eq_of_beq := by
    intro a b h
    exact AlgebraicNumber.toComplex_injective
      ((AlgebraicNumber.beq_iff a b).mp h)
  rfl := by
    intro a
    exact (AlgebraicNumber.beq_iff a a).mpr rfl

/-- Propositional equality is decided by canonical Boolean equality. -/
instance : DecidableEq AlgebraicNumber :=
  instDecidableEqOfLawfulBEq

/-- The executable zero predicate recognizes exactly the complex value zero. -/
theorem AlgebraicRoot.isZero_iff (a : AlgebraicRoot) :
    a.isZero ↔ a.toComplex = 0 := by
  rw [AlgebraicRoot.isZero, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨hcoeff, hcontains⟩
    have hzeroRoot : (HexRootsTheory.toPolyℂ a.p).IsRoot 0 := by
      change (HexRootsTheory.toPolyℂ a.p).eval 0 = 0
      rw [← Polynomial.coeff_zero_eq_eval_zero,
        HexRootsTheory.coeff_toPolyℂ, hcoeff]
      simp
    have hzeroMem :
        (0 : ℂ) ∈ HexRootsTheory.DyadicSquare.closedDisc a.rep.1.square := by
      have hmem :=
        (HexRootsTheory.DyadicSquare.discContains_iff_mem_closedDisc
          a.rep.1.square (0, 0)).mp hcontains
      simp at hmem
      exact hmem
    have hroot :=
      HexRootsTheory.RefinedIsolation.eq_root_of_mem_closedDisc
        a.rep hzeroRoot hzeroMem
    exact hroot.symm
  · intro hroot
    have hpolyRoot := AlgebraicRoot.toComplex_isRoot a
    have hcoeffComplex : (a.p.coeff 0 : ℂ) = 0 := by
      rw [hroot] at hpolyRoot
      rw [← Polynomial.coeff_zero_eq_eval_zero,
        HexRootsTheory.coeff_toPolyℂ] at hpolyRoot
      exact hpolyRoot
    have hcoeff : a.p.coeff 0 = 0 := by
      exact_mod_cast hcoeffComplex
    refine ⟨hcoeff, ?_⟩
    have hmem := HexRootsTheory.RefinedIsolation.root_mem_closedDisc a.rep
    change a.toComplex ∈
      HexRootsTheory.DyadicSquare.closedDisc a.rep.1.square at hmem
    rw [hroot] at hmem
    apply
      (HexRootsTheory.DyadicSquare.discContains_iff_mem_closedDisc
        a.rep.1.square (0, 0)).mpr
    simp
    exact hmem

/-- The canonical algebraic-number zero test recognizes exactly complex zero. -/
theorem AlgebraicNumber.isZero_iff (a : AlgebraicNumber) :
    a.isZero ↔ a.toComplex = 0 := by
  rw [AlgebraicNumber.isZero, beq_iff_eq]
  constructor
  · intro hp
    have hroot := AlgebraicRoot.toComplex_isRoot a.toRoot
    change (HexRootsTheory.toPolyℂ a.p).eval a.toComplex = 0 at hroot
    rw [hp] at hroot
    simpa [HexRootsTheory.toPolyℂ, ZPoly.X] using hroot
  · intro hroot
    have hp := AlgebraicNumber.eq_polynomial
      (hroot.trans AlgebraicNumber.zero_toComplex.symm)
    simpa [AlgebraicNumber.zero_p] using hp

end Hex
