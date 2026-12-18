/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexMvHenselTheory.Ideal

public section

/-!
The checked lift and the public operations of the multivariate Hensel lift
in Mathlib's language.

`IsLift` is the Mathlib form of `IsLiftOf`: the factors multiply to the
target, evaluate to the univariate images at the point, and have the
prescribed leading coefficients in the main variable.  Uniqueness and the
irreducibility transfer are transported along it.
-/

namespace HexMvHenselTheory

open Hex
open MvPolynomial

open scoped HexMvPolyTheory

noncomputable section

variable {n : Nat} {cmp : Mono (n + 1) → Mono (n + 1) → Ordering} [IsMonomialOrder cmp]
  {cmp' : Mono n → Mono n → Ordering} [IsMonomialOrder cmp']

local notation "e" => HexMvPolyTheory.equiv (R := Int) (cmp := cmp)
local notation "e'" => HexMvPolyTheory.equiv (R := Int) (cmp := cmp')

/-- Under the Mathlib equivalence, a product fold from `a` is `a` times the product of the
images. -/
private theorem foldl_mul (a : MvPoly (n + 1) Int cmp) (fs : List (MvPoly (n + 1) Int cmp)) :
    e (fs.foldl (· * ·) a) = e a * (fs.map e).prod := by
  induction fs generalizing a with
  | nil => simp
  | cons x fs ih => rw [List.foldl_cons, ih, List.map_cons, List.prod_cons, map_mul, mul_assoc]

/-- The ordered executable product is the list product. -/
theorem mvProduct_eq (fs : List (MvPoly (n + 1) Int cmp)) :
    e (MvHensel.mvProduct fs) = (fs.map e).prod := by
  rw [MvHensel.mvProduct, foldl_mul, map_one, one_mul]

/-- `mvProduct_eq` in the `toMvPolynomial` form that `simp` normalises to. -/
@[simp] theorem toMvPolynomial_mvProduct (fs : List (MvPoly (n + 1) Int cmp)) :
    HexMvPolyTheory.toMvPolynomial (MvHensel.mvProduct fs) =
      (fs.map HexMvPolyTheory.toMvPolynomial).prod :=
  by
    have h : (⇑(HexMvPolyTheory.equiv (R := Int) (cmp := cmp)) : _ → _) =
        HexMvPolyTheory.toMvPolynomial := funext HexMvPolyTheory.equiv_apply
    rw [← h]
    exact mvProduct_eq fs

/-- A Mathlib factor tuple lifting the univariate images of a Hensel input. -/
def IsLift (inp : MvHensel.Input n cmp cmp')
    (Fs : List (MvPolynomial (Fin (n + 1)) ℤ)) : Prop :=
  Fs.length = inp.images.length ∧
  Fs.prod = e inp.target ∧
  (∀ j, j < inp.images.length →
    imageMap inp.setup.main inp.setup.point (Fs.getD j 0) =
      HexPolyZTheory.equiv (inp.images.getD j 0)) ∧
  (∀ j, j < inp.images.length →
    (view inp.setup.main (Fs.getD j 0)).leadingCoeff = e' (inp.leading.getD j 0))

/-- Reading an entry of the mapped list, with default `0`, maps the entry of the original list. -/
private theorem getD_map_equiv (fs : List (MvPoly (n + 1) Int cmp)) (j : Nat) :
    (fs.map e).getD j 0 = e (fs.getD j 0) := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases fs[j]? <;> simp

/-- The Mathlib-free lift predicate is `IsLift` after transport. -/
theorem isLiftOf_iff (inp : MvHensel.Input n cmp cmp')
    (fs : List (MvPoly (n + 1) Int cmp)) :
    MvHensel.IsLiftOf inp fs ↔ IsLift inp (fs.map e) := by
  unfold MvHensel.IsLiftOf IsLift
  refine and_congr (by rw [List.length_map]) (and_congr ?_ (and_congr ?_ ?_))
  · rw [← mvProduct_eq]
    exact (HexMvPolyTheory.equiv (R := Int) (cmp := cmp)).injective.eq_iff.symm
  · refine forall_congr' fun j => imp_congr_right fun _ => ?_
    rw [getD_map_equiv, ← imageAt_eq (cmp' := cmp')]
    exact HexPolyZTheory.equiv.injective.eq_iff.symm
  · refine forall_congr' fun j => imp_congr_right fun _ => ?_
    rw [getD_map_equiv, ← lcIn_eq (cmp' := cmp')]
    exact (HexMvPolyTheory.equiv (R := Int) (cmp := cmp')).injective.eq_iff.symm

/-- Mapping a list of Mathlib polynomials to `MvPoly` and back returns it. -/
private theorem map_symm (Fs : List (MvPolynomial (Fin (n + 1)) ℤ)) :
    (Fs.map (HexMvPolyTheory.equiv (R := Int) (cmp := cmp)).symm).map e = Fs := by
  rw [List.map_map]
  conv => rhs; rw [← List.map_id Fs]
  congr 1
  funext x
  exact RingEquiv.apply_symm_apply _ x

/-- A valid input has at most one Mathlib lift. -/
theorem lift_unique' {inp : MvHensel.Input n cmp cmp'}
    {Fs Gs : List (MvPolynomial (Fin (n + 1)) ℤ)}
    (h : MvHensel.valid inp = true) (hF : IsLift inp Fs) (hG : IsLift inp Gs) :
    Fs = Gs := by
  rw [← map_symm (cmp := cmp) Fs, ← map_symm (cmp := cmp) Gs] at *
  rw [← isLiftOf_iff] at hF hG
  rw [MvHensel.lift_unique h hF hG]

/-- Divisibility of `MvPoly` corresponds to divisibility under the Mathlib equivalence. -/
private theorem dvd_iff (d f : MvPoly n Int cmp') :
    MvPoly.instDvd.dvd d f ↔ e' d ∣ e' f := by
  constructor
  · rintro ⟨q, rfl⟩
    exact ⟨e' q, by rw [map_mul, _root_.mul_comm]⟩
  · rintro ⟨c, hc⟩
    refine ⟨HexMvPolyTheory.equiv.symm c, HexMvPolyTheory.equiv.injective ?_⟩
    rw [map_mul, RingEquiv.apply_symm_apply, hc, _root_.mul_comm]

/-- Primitivity in the main variable is Mathlib primitivity of the recursive
view. -/
theorem primIn_iff (i : Fin (n + 1)) (p : MvPoly (n + 1) Int cmp) :
    MvHensel.PrimIn i cmp' p ↔ (view i (e p)).IsPrimitive := by
  unfold MvHensel.PrimIn Polynomial.IsPrimitive
  constructor
  · intro h r hr
    obtain ⟨d, rfl⟩ := (HexMvPolyTheory.equiv (R := Int) (cmp := cmp')).surjective r
    rw [isUnit_iff_dvd_one, ← map_one e']
    refine (dvd_iff d 1).mp (h d fun k => (dvd_iff _ _).mpr ?_)
    have := (Polynomial.C_dvd_iff_dvd_coeff _ _).mp hr k
    rw [coeff_view_eq (cmp' := cmp')] at this
    convert this using 3
    congr
  · intro h d hd
    have := h (e' d) ((Polynomial.C_dvd_iff_dvd_coeff _ _).mpr fun k => by
      rw [coeff_view_eq (cmp' := cmp')]
      exact (dvd_iff _ _).mp (hd k))
    rw [isUnit_iff_dvd_one, ← map_one e'] at this
    exact (dvd_iff d 1).mpr this

/-- Under the Mathlib equivalence, the degree of a product of integer polynomials is at most
the sum of the degrees. -/
private theorem natDegree_mul_le (F G : ZPoly) : (F * G).natDegree ≤ F.natDegree + G.natDegree := by
  have := Polynomial.natDegree_mul_le (p := HexPolyZTheory.equiv F) (q := HexPolyZTheory.equiv G)
  rw [← map_mul] at this
  simpa only [HexPolyZTheory.equiv_apply, HexPolyTheory.natDegree_toPolynomial] using this

/-- If the target is primitive in the main variable and keeps its main-variable degree under
evaluation at the point, and the integer images are irreducible, then every factor in a
checked lift is irreducible in `MvPolynomial (Fin (n + 1)) ℤ`. -/
theorem irreducible_of_image {inp : MvHensel.Input n cmp cmp'} {cert : MvHensel.Cert n cmp}
    (h : MvHensel.check inp cert = true)
    (hdeg : (imageMap inp.setup.main inp.setup.point (e inp.target)).natDegree =
      (e inp.target).degreeOf inp.setup.main)
    (hprim : (view inp.setup.main (e inp.target)).IsPrimitive)
    (hirr : ∀ j, j < inp.images.length →
      Irreducible (HexPolyZTheory.equiv (inp.images.getD j 0))) :
    ∀ j, j < cert.factors.length → Irreducible (e (cert.factors.getD j 0)) := by
  obtain ⟨hlen, hprod, himage, -⟩ := MvHensel.check_sound h
  have hdeg' : (MvHensel.imageAt inp.setup.main cmp' inp.setup.point inp.target).natDegree =
      MvPoly.degreeOf inp.setup.main inp.target := by
    rw [← imageAt_eq (cmp' := cmp'), HexPolyZTheory.equiv_apply,
      HexPolyTheory.natDegree_toPolynomial, HexMvPolyTheory.equiv_apply,
      ← HexMvPolyTheory.degreeOf_toMvPolynomial] at hdeg
    exact hdeg
  have hT : e inp.target ≠ 0 := fun h0 => hprim.ne_zero (by rw [h0, map_zero])
  intro j hj
  have hj' : j < inp.images.length := hlen ▸ hj
  obtain ⟨r, hr⟩ := MvHensel.dvd_mvProduct cert.factors j hj
  have ht : inp.target = cert.factors.getD j 0 * r := by rw [← hprod]; exact hr
  have hTe : e inp.target = e (cert.factors.getD j 0) * e r := by rw [ht, map_mul]
  have hf : cert.factors.getD j 0 ≠ 0 := by
    intro h0
    rw [h0, map_zero, zero_mul] at hTe
    exact hT hTe
  have hr0 : r ≠ 0 := by
    intro h0
    rw [h0, map_zero, mul_zero] at hTe
    exact hT hTe
  have hsum := MvHensel.degreeOf_mul inp.setup.main hf hr0
  rw [← ht] at hsum
  have himg := natDegree_mul_le (MvHensel.imageAt inp.setup.main cmp' inp.setup.point
    (cert.factors.getD j 0)) (MvHensel.imageAt inp.setup.main cmp' inp.setup.point r)
  rw [← MvHensel.imageAt_mul, ← ht] at himg
  have hf_le := MvHensel.natDegree_imageAt_le inp.setup.main cmp' inp.setup.point
    (cert.factors.getD j 0)
  have hr_le := MvHensel.natDegree_imageAt_le inp.setup.main cmp' inp.setup.point r
  rw [← irred_iff]
  exact MvHensel.irred_of_image inp.setup.main cmp' inp.setup.point
    ((primIn_iff _ _).mpr hprim) ht (by omega)
    (himage j hj' ▸ (irred_iff_zpoly _).mpr (hirr j hj'))

/-- With a valid input whose target is primitive in the main variable and
irreducible integer images, every factor in a checked lift is irreducible in
`MvPolynomial (Fin (n + 1)) ℤ`. -/
theorem irreducible_of_image_irreducible' {inp : MvHensel.Input n cmp cmp'}
    {cert : MvHensel.Cert n cmp}
    (hv : MvHensel.valid inp = true) (h : MvHensel.check inp cert = true)
    (hprim : (view inp.setup.main (e inp.target)).IsPrimitive)
    (hirr : ∀ j, j < inp.images.length →
      Irreducible (HexPolyZTheory.equiv (inp.images.getD j 0))) :
    ∀ j, j < cert.factors.length → Irreducible (e (cert.factors.getD j 0)) := by
  refine irreducible_of_image h ?_ hprim hirr
  rw [← imageAt_eq (cmp' := cmp'), HexPolyZTheory.equiv_apply,
    HexPolyTheory.natDegree_toPolynomial, HexMvPolyTheory.equiv_apply,
    ← HexMvPolyTheory.degreeOf_toMvPolynomial]
  exact (MvHensel.valid_spec hv).degree

/-- Every certificate returned by `lift` is a Mathlib lift. -/
theorem lift_isLift {inp : MvHensel.Input n cmp cmp'} {cert : MvHensel.Cert n cmp}
    (h : MvHensel.lift inp = .ok cert) : IsLift inp (cert.factors.map e) :=
  (isLiftOf_iff inp _).mp (MvHensel.check_sound (MvHensel.lift_checks h))

/-- A certificate returned by `lift` is the unique Mathlib lift. -/
theorem lift_eq {inp : MvHensel.Input n cmp cmp'} {cert : MvHensel.Cert n cmp}
    {Fs : List (MvPolynomial (Fin (n + 1)) ℤ)}
    (h : MvHensel.lift inp = .ok cert) (hF : IsLift inp Fs) : cert.factors.map e = Fs :=
  lift_unique' (MvHensel.lift_valid h) (lift_isLift h) hF

/-! # The coefficient operations -/

/-- Truncation keeps exactly the monomials inside the box. -/
theorem coeff_truncate (i : Fin (n + 1)) (d : Fin n → ℕ) (p : MvPoly (n + 1) Int cmp)
    (s : Fin (n + 1) →₀ ℕ) :
    (e (MvHensel.truncate i d p)).coeff s =
      if ∀ j, s (i.succAbove j) ≤ d j then (e p).coeff s else 0 := by
  rcases HexMvPolyTheory.monoEquiv.surjective s with ⟨u, rfl⟩
  simp only [HexMvPolyTheory.equiv_apply, HexMvPolyTheory.coeff_toMvPolynomial,
    MvHensel.coeff_truncate, remainingVar_eq, HexMvPolyTheory.monoEquiv_apply, Mono.degreeOf]

/-- `coeff_truncate` in the `toMvPolynomial` form that `simp` normalises to. -/
@[simp] theorem coeff_toMvPolynomial_truncate (i : Fin (n + 1)) (d : Fin n → ℕ)
    (p : MvPoly (n + 1) Int cmp) (s : Fin (n + 1) →₀ ℕ) :
    (HexMvPolyTheory.toMvPolynomial (MvHensel.truncate i d p)).coeff s =
      if ∀ j, s (i.succAbove j) ≤ d j then (HexMvPolyTheory.toMvPolynomial p).coeff s else 0 :=
  by simpa using coeff_truncate i d p s

/-- Installing a leading coefficient replaces the coefficient of the recursive
view at the main-variable degree. -/
theorem view_setLc (i : Fin (n + 1)) (L : MvPoly n Int cmp') (p : MvPoly (n + 1) Int cmp) :
    view i (e (MvHensel.setLc i cmp' L p)) =
      (view i (e p)).update (MvPoly.degreeOf i p) (e' L) := by
  ext k s
  rcases HexMvPolyTheory.monoEquiv.surjective s with ⟨m, rfl⟩
  rw [Polynomial.coeff_update_apply]
  split_ifs with hk
  · rw [coeff_view]
    simp only [HexMvPolyTheory.equiv_apply, HexMvPolyTheory.coeff_toMvPolynomial,
      MvHensel.Frame.coeff_setLc, MvPoly.degreeOf_insertVar, ite_eq_left hk,
      MvPoly.removeVar_insertVar]
  · rw [coeff_view, coeff_view]
    simp only [HexMvPolyTheory.equiv_apply, HexMvPolyTheory.coeff_toMvPolynomial,
      MvHensel.Frame.coeff_setLc, MvPoly.degreeOf_insertVar, ite_eq_right hk]

/-- `view_setLc` in the `toMvPolynomial` form that `simp` normalises to. -/
@[simp] theorem view_toMvPolynomial_setLc (i : Fin (n + 1)) (L : MvPoly n Int cmp')
    (p : MvPoly (n + 1) Int cmp) :
    view i (HexMvPolyTheory.toMvPolynomial (MvHensel.setLc i cmp' L p)) =
      (view i (HexMvPolyTheory.toMvPolynomial p)).update (MvPoly.degreeOf i p)
        (HexMvPolyTheory.toMvPolynomial L) :=
  by simpa using view_setLc i L p

/-- Seeding embeds the image coefficientwise and installs the leading
coefficient at the top. -/
theorem view_seed (i : Fin (n + 1)) (L : MvPoly n Int cmp') (F : ZPoly) (hF : F.size ≠ 0) :
    view i (e (MvHensel.seed i cmp' L F)) =
      ((HexPolyZTheory.equiv F).map C).update (F.size - 1) (e' L) := by
  ext k s
  rcases HexMvPolyTheory.monoEquiv.surjective s with ⟨m, rfl⟩
  rw [Polynomial.coeff_update_apply, coeff_view, HexMvPolyTheory.equiv_apply,
    HexMvPolyTheory.coeff_toMvPolynomial]
  unfold MvHensel.seed
  rw [ite_eq_right hF]
  dsimp only
  rw [(letI : Lean.Grind.Semiring ℤ := Lean.Grind.instCommRingInt.toCommSemiring.toSemiring
    MvPoly.ofUnivariate_coeff (R := ℤ) (cmp := cmp) (cmp' := cmp') i _ k m)]
  rw [DensePoly.coeff_ofCoeffs, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn]
  by_cases hk : k < F.size
  · rw [dite_eq_left hk, Option.getD_some]
    by_cases htop : k + 1 = F.size
    · rw [ite_eq_left htop, ite_eq_left (by omega), HexMvPolyTheory.equiv_apply,
        HexMvPolyTheory.coeff_toMvPolynomial]
    · rw [ite_eq_right htop, ite_eq_right (by omega), Polynomial.coeff_map,
        HexPolyZTheory.equiv_apply, HexPolyTheory.coeff_toPolynomial,
        ← HexMvPolyTheory.coeff_toMvPolynomial, HexMvPolyTheory.toMvPolynomial_C]
  · rw [dite_eq_right hk, Option.getD_none, ite_eq_right (by omega), Polynomial.coeff_map,
      HexPolyZTheory.equiv_apply, HexPolyTheory.coeff_toPolynomial,
      DensePoly.coeff_eq_zero_of_size_le F (by omega)]
    show MvPoly.coeff m (0 : MvPoly n Int cmp') = (C (0 : ℤ)).coeff _
    simp

/-- `view_seed` in the `toMvPolynomial` form that `simp` normalises to. -/
@[simp] theorem view_toMvPolynomial_seed (i : Fin (n + 1)) (L : MvPoly n Int cmp') (F : ZPoly)
    (hF : F.size ≠ 0) :
    view i (HexMvPolyTheory.toMvPolynomial (MvHensel.seed (cmp := cmp) i cmp' L F)) =
      ((HexPolyZTheory.toPolynomial F).map C).update (F.size - 1)
        (HexMvPolyTheory.toMvPolynomial L) :=
  by simpa using view_seed (cmp := cmp) i L F hF

/-- Seeding the zero image gives zero, whatever the leading coefficient. -/
theorem view_seed_zero (i : Fin (n + 1)) (L : MvPoly n Int cmp') :
    view i (e (MvHensel.seed i cmp' L (0 : ZPoly))) = 0 := by
  unfold MvHensel.seed
  rw [ite_eq_left DensePoly.size_zero, map_zero, map_zero]

/-- `view_seed_zero` in the `toMvPolynomial` form that `simp` normalises to. -/
@[simp] theorem view_toMvPolynomial_seed_zero (i : Fin (n + 1)) (L : MvPoly n Int cmp') :
    view i (HexMvPolyTheory.toMvPolynomial
      (MvHensel.seed (cmp := cmp) i cmp' L (0 : ZPoly))) = 0 :=
  by simpa using view_seed_zero (cmp := cmp) i L

/-! # The solvers -/

local notation "eZ" => HexPolyZTheory.equiv

/-- Coefficientwise congruence modulo `q` is congruence modulo the constant
`q`. -/
theorem uniCongr_iff (q : ℕ) (f g : ZPoly) :
    MvHensel.UniCongr q f g ↔ eZ f - eZ g ∈ Ideal.span {(q : Polynomial ℤ)} := by
  rw [Ideal.mem_span_singleton, ← map_natCast Polynomial.C, Polynomial.C_dvd_iff_dvd_coeff]
  refine forall_congr' fun k => ?_
  rw [Polynomial.coeff_sub, HexPolyZTheory.equiv_apply, HexPolyZTheory.equiv_apply,
    HexPolyTheory.coeff_toPolynomial, HexPolyTheory.coeff_toPolynomial]
  exact ⟨Int.dvd_of_emod_eq_zero, Int.emod_eq_zero_of_dvd⟩

/-- The executable addition `zAdd` is ring addition. -/
private theorem zAdd_eq (f g : ZPoly) : MvHensel.zAdd f g = f + g := by
  simp [MvHensel.zAdd, ← DensePoly.add_eq_addImpl]
  rfl

/-- Under the Mathlib equivalence, the partial-fraction combination fold from `acc` is `acc` plus
the sum of the products of the images of the pairs. -/
private theorem foldl_comb (acc : ZPoly) (L : List (ZPoly × ZPoly)) :
    eZ (L.foldl (fun acc pair => MvHensel.zAdd acc (MvHensel.zMul pair.1 pair.2)) acc) =
      eZ acc + (L.map fun x => eZ x.1 * eZ x.2).sum := by
  induction L generalizing acc with
  | nil => simp
  | cons x L ih =>
      rw [List.foldl_cons, ih, zAdd_eq, MvHensel.zMul_eq, map_add, map_mul, List.map_cons,
        List.sum_cons, add_assoc]

/-- The executable partial-fraction combination is the sum of products. -/
theorem uniCombination_eq (as bs : List ZPoly) :
    eZ (MvHensel.uniCombination as bs) = ((as.zip bs).map fun x => eZ x.1 * eZ x.2).sum := by
  rw [MvHensel.uniCombination, foldl_comb]
  convert zero_add _ using 2
  ext k
  rw [HexPolyZTheory.equiv_apply, HexPolyTheory.coeff_toPolynomial, Polynomial.coeff_zero]
  rfl

/-- `uniCombination_eq` in the `toPolynomial` form that `simp` normalises to. -/
@[simp] theorem toPolynomial_uniCombination (as bs : List ZPoly) :
    HexPolyZTheory.toPolynomial (MvHensel.uniCombination as bs) =
      ((as.zip bs).map fun x =>
        HexPolyZTheory.toPolynomial x.1 * HexPolyZTheory.toPolynomial x.2).sum :=
  by simpa using uniCombination_eq as bs

/-- `solveUni` solves the univariate partial-fraction equation modulo `q`. Since the solver
truncates to the shorter of `images` and `witness`, its output has one component per image
when `witness.length = images.length`, by `MvHensel.solveUni_length`. -/
theorem solveUni_spec' {q : ℕ} {images witness : List ZPoly} {c : ZPoly}
    (hq : 1 < q) (hw : witness.length = images.length)
    (hpos : ∀ j, j < images.length → 0 < (eZ (images.getD j 0)).natDegree)
    (hunit : ∀ j, j < images.length →
      Int.gcd (images.getD j 0).leadingCoeff (q : ℤ) = 1)
    (hid : ((witness.zip (MvHensel.complements images)).map fun x => eZ x.1 * eZ x.2).sum -
      1 ∈ Ideal.span {(q : Polynomial ℤ)})
    (hc : (MvHensel.reduceUni q c).natDegree < (MvHensel.uniProduct images).natDegree) :
    (((MvHensel.solveUni q images witness c).zip (MvHensel.complements images)).map
        fun x => eZ x.1 * eZ x.2).sum - eZ c ∈ Ideal.span {(q : Polynomial ℤ)} := by
  rw [← uniCombination_eq, ← uniCongr_iff]
  refine MvHensel.solveUni_spec hq hw (fun j hj => ?_) hunit ((uniCongr_iff _ _ _).mpr ?_) hc
  · simpa only [HexPolyZTheory.equiv_apply, HexPolyTheory.natDegree_toPolynomial] using hpos j hj
  · rw [uniCombination_eq, HexPolyZTheory.equiv_apply, HexPolyZTheory.toPolynomial_one]
    exact hid

/-- Each component returned by `solveUni` has degree below its image, whenever that image
has positive degree. -/
theorem solveUni_degree' {q : ℕ} {images witness : List ZPoly} {c : ZPoly} (j : ℕ)
    (hpos : 0 < (eZ (images.getD j 0)).natDegree) :
    (eZ ((MvHensel.solveUni q images witness c).getD j 0)).natDegree <
      (eZ (images.getD j 0)).natDegree := by
  simp only [HexPolyZTheory.equiv_apply, HexPolyTheory.natDegree_toPolynomial]
  simp only [HexPolyZTheory.equiv_apply, HexPolyTheory.natDegree_toPolynomial] at hpos
  exact MvHensel.solveUni_degree j hpos

/-- Each component returned by `solveUni` has its coefficients in the symmetric interval
`(-q/2, q/2]`. -/
theorem solveUni_symCanonical' {q : ℕ} {images witness : List ZPoly} {c : ZPoly}
    (hq : 0 < q) (j k : ℕ) :
    -(q : ℤ) < 2 * (eZ ((MvHensel.solveUni q images witness c).getD j 0)).coeff k ∧
      2 * (eZ ((MvHensel.solveUni q images witness c).getD j 0)).coeff k ≤ q := by
  rw [HexPolyZTheory.equiv_apply, HexPolyTheory.coeff_toPolynomial]
  exact MvHensel.solveUni_symCanonical hq j k

/-- A degree-bounded solution of the univariate partial-fraction equation modulo `q` agrees
with `solveUni` componentwise modulo `q`. -/
theorem solveUni_unique' {q : ℕ} {images witness tau : List ZPoly} {c : ZPoly}
    (hq : 1 < q) (hw : witness.length = images.length)
    (hunit : ∀ j, j < images.length →
      Int.gcd (images.getD j 0).leadingCoeff (q : ℤ) = 1)
    (hid : ((witness.zip (MvHensel.complements images)).map fun x => eZ x.1 * eZ x.2).sum -
      1 ∈ Ideal.span {(q : Polynomial ℤ)})
    (hlen : tau.length = images.length)
    (hdegree : ∀ j, j < images.length →
      (eZ (tau.getD j 0)).natDegree < (eZ (images.getD j 0)).natDegree)
    (hsum : ((tau.zip (MvHensel.complements images)).map fun x => eZ x.1 * eZ x.2).sum -
      eZ c ∈ Ideal.span {(q : Polynomial ℤ)}) :
    ∀ j, j < images.length →
      eZ (tau.getD j 0) - eZ ((MvHensel.solveUni q images witness c).getD j 0) ∈
        Ideal.span {(q : Polynomial ℤ)} := by
  intro j hj
  rw [← uniCongr_iff]
  refine MvHensel.solveUni_unique hq hw hunit ((uniCongr_iff _ _ _).mpr ?_) hlen
    (fun j hj => ?_) ?_ j hj
  · rw [uniCombination_eq, HexPolyZTheory.equiv_apply, HexPolyZTheory.toPolynomial_one]
    exact hid
  · simpa only [HexPolyZTheory.equiv_apply, HexPolyTheory.natDegree_toPolynomial] using
      hdegree j hj
  · rw [uniCongr_iff, uniCombination_eq]
    exact hsum

/-- When `mvCombination?` succeeds, its sum corresponds under the Mathlib equivalence to
`∑ e a_j * e b_j` over the zipped lists. -/
private theorem mvCombination_eq :
    ∀ (as bs : List (MvPoly (n + 1) Int cmp)) (sum : MvPoly (n + 1) Int cmp),
      MvHensel.mvCombination? as bs = some sum →
        e sum = ((as.zip bs).map fun x => e x.1 * e x.2).sum
  | [], [], sum, h => by
      simp only [MvHensel.mvCombination?, Option.some.injEq] at h
      subst h
      simp
  | a :: as, b :: bs, sum, h => by
      simp only [MvHensel.mvCombination?, Option.bind_eq_bind] at h
      cases ht : MvHensel.mvCombination? as bs with
      | none => simp [ht] at h
      | some tail =>
          simp only [ht, Option.bind_some, Option.some.injEq] at h
          subst h
          rw [map_add, map_mul, mvCombination_eq as bs tail ht, List.zip_cons_cons,
            List.map_cons, List.sum_cons]
  | [], _ :: _, _, h => by simp [MvHensel.mvCombination?] at h
  | _ :: _, [], _, h => by simp [MvHensel.mvCombination?] at h

/-- Shifting by the zero point is the identity. -/
private theorem shift_zero (i : Fin (n + 1)) (p : MvPoly (n + 1) Int cmp) :
    MvHensel.shift i 0 p = p := by
  apply (HexMvPolyTheory.equiv (R := Int) (cmp := cmp)).injective
  rw [shift_eq]
  change shiftMap i 0 (e p) = AlgHom.id ℤ _ (e p)
  congr 1
  apply MvPolynomial.algHom_ext
  intro k
  refine Fin.succAboveCases i ?_ (fun j => ?_) k <;> simp

/-- Under the hypotheses of `diophantine_spec`, the recursive solve succeeds
and solves the multivariate partial-fraction equation modulo the box ideal at
the origin and `q`, with one component per image and the degree bound in the
main variable. -/
theorem diophantine_spec' {q : ℕ} {i : Fin (n + 1)}
    {d : Fin n → ℕ} {bs : List (MvPoly (n + 1) Int cmp)}
    {images witness : List ZPoly} {c : MvPoly (n + 1) Int cmp}
    (huni : MvHensel.UniValid q images witness)
    (hbs : bs.length = images.length)
    (hc : MvPoly.degreeOf i c < (MvHensel.uniProduct images).natDegree)
    (hb : ∀ j, j < bs.length →
      MvHensel.imageAt i cmp' (fun _ => 0) (bs.getD j 0) =
        (MvHensel.complements images).getD j 0)
    (hbdeg : ∀ j, j < bs.length →
      MvPoly.degreeOf i (bs.getD j 0) + (images.getD j 0).natDegree ≤
        (MvHensel.uniProduct images).natDegree) :
    ∃ answer, MvHensel.diophantine q i cmp' d bs images witness c = some answer ∧
      answer.length = images.length ∧
      ((answer.zip bs).map fun x => e x.1 * e x.2).sum - e c ∈
        boxIdeal i 0 d ⊔ Ideal.span {(q : MvPolynomial (Fin (n + 1)) ℤ)} ∧
      ∀ j, j < images.length →
        (e (answer.getD j 0)).degreeOf i < (images.getD j 0).natDegree := by
  obtain ⟨answer, sum, hsolve, hsum, hbox, hdeg⟩ :=
    MvHensel.diophantine_spec (cmp' := cmp') (d := d) huni hbs hc hb hbdeg
  refine ⟨answer, hsolve, (MvHensel.Frame.mvCombination_length hsum).trans hbs, ?_, fun j hj => ?_⟩
  · rw [← mvCombination_eq answer bs sum hsum, ← boxCongr_iff i 0, shift_zero, shift_zero]
    exact hbox
  · rw [HexMvPolyTheory.equiv_apply, ← HexMvPolyTheory.degreeOf_toMvPolynomial]
    exact hdeg j hj

end

end HexMvHenselTheory
