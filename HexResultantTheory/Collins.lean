/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexResultantTheory.Sylvester
public import TauCeti.Geometry.RealAlgebraic.Projection.Collins

public section

/-!
The executable Collins projection is Tau Ceti's.

`DensePoly.collinsProjectionWith det F` lists members of Tau Ceti's
`Finset.collinsProjection` of the converted family
(`mem_collinsProjection_of_mem`), and every member of Tau Ceti's projection is a
listed member or its negation (`exists_mem_collinsProjectionWith`), for any
determinant algorithm `det` that agrees with the dependency-free Laplace
determinant. The list computes each unordered pair of reducta once; the other
order differs by the sign of `Polynomial.psc_comm`. Along an injective
coefficient map `φ`, every member of the projection of the mapped family is,
up to sign, the `φ`-image of a listed member (`exists_mem_collinsProjection_map`);
this is the form used for multivariate coefficients, where `φ` is the bridge to
`MvPolynomial`.

The pieces are: reducta are truncations (`toPolynomial_reductum`,
`mem_reducta_toPolynomial`), the derivative commutes with conversion, degrees
are preserved, and each `pscWith` entry is Tau Ceti's `psc` at the same
formal degrees (`coeffMinorAt_eq_psc`).
-/

namespace Hex

universe u v

variable {R : Type u}

open HexPolyTheory (toPolynomial)

namespace DensePoly

section

variable [CommRing R] [DecidableEq R]

/-- Executable reducta are Tau Ceti's reducta. -/
theorem toPolynomial_reductum (p : DensePoly R) (k : Nat) :
    toPolynomial (p.reductum k) = (toPolynomial p).reductum k := by
  ext i
  rw [HexPolyTheory.coeff_toPolynomial, coeff_reductum, Polynomial.coeff_reductum,
    HexPolyTheory.coeff_toPolynomial]
  rfl

/-- The reducta of a converted polynomial are the conversions of its executable
reducta. -/
theorem mem_reducta_toPolynomial {p : DensePoly R} {r : Polynomial R} :
    r ∈ (toPolynomial p).reducta ↔ ∃ s ∈ p.reducta, toPolynomial s = r := by
  rw [Polynomial.mem_reducta]
  simp only [reducta, List.mem_map, List.mem_range]
  constructor
  · -- Tau Ceti's reducta range over every cutoff; those past the degree
    -- repeat the reductum at `natDegree + 1`.
    rintro ⟨k, rfl⟩
    refine ⟨p.reductum (min k (p.natDegree + 1)), ⟨_, by omega, rfl⟩, ?_⟩
    rw [toPolynomial_reductum, ← HexPolyTheory.natDegree_toPolynomial,
      ← Polynomial.reductum_reductum, Polynomial.reductum_natDegree_add_one]
  · rintro ⟨_, ⟨k, -, rfl⟩, rfl⟩
    exact ⟨k, (toPolynomial_reductum p k).symm⟩

namespace Subresultant

/-- A determinant algorithm is lawful when it agrees with the dependency-free
Laplace determinant. -/
def LawfulDet (det : ∀ {k : Nat}, SubresultantMinor.Square R k → R) : Prop :=
  ∀ {k : Nat} (M : SubresultantMinor.Square R k), det M = SubresultantMinor.det M

omit [DecidableEq R] in
/-- The Laplace determinant is lawful. -/
theorem lawfulDet_det : LawfulDet (R := R) SubresultantMinor.det := fun _ => rfl

variable {det : ∀ {k : Nat}, SubresultantMinor.Square R k → R}

/-- Each executable principal subresultant coefficient at the actual degrees is
Tau Ceti's `psc` at the same degrees. -/
theorem pscWith_eq_psc (hdet : LawfulDet det) (f g : DensePoly R) {j : Nat}
    (hj : j ≤ min f.natDegree g.natDegree) :
    pscWith det f.natDegree g.natDegree j f g =
      Polynomial.psc (toPolynomial f) (toPolynomial g)
        (toPolynomial f).natDegree (toPolynomial g).natDegree j := by
  unfold pscWith
  refine (hdet _).trans ?_
  rw [HexPolyTheory.natDegree_toPolynomial, HexPolyTheory.natDegree_toPolynomial]
  exact coeffMinorAt_eq_psc _ _ j f g (by rw [natDegree_eq_size_sub_one]; omega)
    (by rw [natDegree_eq_size_sub_one]; omega) hj

/-- The members of `pscsWith det f g` are Tau Ceti's principal subresultant
coefficients at the actual degrees. -/
theorem mem_pscsWith (hdet : LawfulDet det) (f g : DensePoly R) (a : R) :
    a ∈ pscsWith det f g ↔
      ∃ j ≤ min (toPolynomial f).natDegree (toPolynomial g).natDegree,
        Polynomial.psc (toPolynomial f) (toPolynomial g)
          (toPolynomial f).natDegree (toPolynomial g).natDegree j = a := by
  simp only [pscsWith, List.mem_map, List.mem_range, Nat.lt_succ_iff,
    HexPolyTheory.natDegree_toPolynomial]
  constructor
  · rintro ⟨j, hj, rfl⟩
    refine ⟨j, hj, ?_⟩
    rw [pscWith_eq_psc hdet f g hj, HexPolyTheory.natDegree_toPolynomial,
      HexPolyTheory.natDegree_toPolynomial]
  · rintro ⟨j, hj, rfl⟩
    refine ⟨j, hj, ?_⟩
    rw [pscWith_eq_psc hdet f g hj, HexPolyTheory.natDegree_toPolynomial,
      HexPolyTheory.natDegree_toPolynomial]

end Subresultant

open Subresultant

/-- The coefficient entries of one executable reductum. -/
private theorem mem_coeffs (r : DensePoly R) (a : R) :
    a ∈ (List.range (r.natDegree + 1)).map r.coeff ↔
      ∃ i ≤ (toPolynomial r).natDegree, (toPolynomial r).coeff i = a := by
  simp only [List.mem_map, List.mem_range, Nat.lt_succ_iff,
    HexPolyTheory.natDegree_toPolynomial, HexPolyTheory.coeff_toPolynomial]

open scoped Classical in
/-- Quantifying over the reducta of the converted family is quantifying over the
executable reducta. -/
private theorem exists_reducta_iff (F : List (DensePoly R))
    (Q : Polynomial R → Prop) :
    (∃ p ∈ (F.map toPolynomial).toFinset, ∃ r ∈ p.reducta, Q r) ↔
      ∃ r, (∃ p ∈ F, r ∈ p.reducta) ∧ Q (toPolynomial r) := by
  simp only [List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨_, ⟨p, hp, rfl⟩, r, hr, hQ⟩
    obtain ⟨s, hs, rfl⟩ := mem_reducta_toPolynomial.1 hr
    exact ⟨s, ⟨p, hp, hs⟩, hQ⟩
  · rintro ⟨s, ⟨p, hp, hs⟩, hQ⟩
    exact ⟨_, ⟨p, hp, rfl⟩, _, mem_reducta_toPolynomial.2 ⟨s, hs, rfl⟩, hQ⟩

variable {det : ∀ {k : Nat}, SubresultantMinor.Square R k → R}

/-- Below its degree, the coefficient matrix of a polynomial with itself has
two equal columns, `0` and `deg - j`. -/
theorem det_coeffMatrixAt_self {d j : Nat} (hj : j < d) (r : DensePoly R) :
    SubresultantMinor.det (coeffMatrixAt d d j j r r) = 0 := by
  refine SubresultantMinor.det_eq_zero_of_col_eq _ ⟨0, by omega⟩ ⟨d - j, by omega⟩
    (by simp only [ne_eq, Fin.mk.injEq]; omega) fun i => ?_
  simp only [coeffMatrixAt, Nat.sub_self]
  split_ifs <;> first | omega | rfl

/-- A lawful determinant computes the principal subresultant coefficients of a
polynomial with itself in closed form. -/
theorem pscsWith_self (hdet : LawfulDet det) (r : DensePoly R) :
    pscsWith det r r = selfPscs r := by
  have empty {n : Nat} (h : n = 0) (M : SubresultantMinor.Square R n) :
      SubresultantMinor.det M = 1 := by
    subst h
    rfl
  unfold pscsWith selfPscs
  rw [Nat.min_self, List.range_succ, List.map_append]
  congr 1
  · refine List.ext_getElem (by simp) fun i h _ => ?_
    simp only [List.getElem_map, List.getElem_range, List.getElem_replicate]
    unfold pscWith
    rw [hdet]
    exact det_coeffMatrixAt_self (by simpa using h) r
  · simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
    unfold pscWith
    rw [hdet]
    exact empty (by omega) _

/-- Every member of `pairPscsWith det T` is a principal subresultant
coefficient of a pair of members of `T`. -/
theorem mem_pairPscsWith (hdet : LawfulDet det) {T : List (DensePoly R)} {a : R}
    (h : a ∈ pairPscsWith det T) :
    ∃ r ∈ T, ∃ s ∈ T, a ∈ pscsWith det r s := by
  induction T with
  | nil => simp [pairPscsWith] at h
  | cons t rest ih =>
    simp only [pairPscsWith, ← pscsWith_self hdet, List.mem_append, List.mem_flatMap] at h
    rcases h with (ha | ⟨s, hs, ha⟩) | h
    · exact ⟨t, List.mem_cons_self, t, List.mem_cons_self, ha⟩
    · exact ⟨t, List.mem_cons_self, s, List.mem_cons_of_mem _ hs, ha⟩
    · obtain ⟨r, hr, s, hs, ha⟩ := ih h
      exact ⟨r, List.mem_cons_of_mem _ hr, s, List.mem_cons_of_mem _ hs, ha⟩

/-- For members `r` and `s` of `T`, `pairPscsWith det T` contains the principal
subresultant coefficients of `r` and `s` in one of the two orders. -/
theorem pscsWith_subset_pairPscsWith (hdet : LawfulDet det) {T : List (DensePoly R)}
    {r s : DensePoly R} (hr : r ∈ T) (hs : s ∈ T) :
    (∀ a ∈ pscsWith det r s, a ∈ pairPscsWith det T) ∨
      ∀ a ∈ pscsWith det s r, a ∈ pairPscsWith det T := by
  induction T with
  | nil => simp at hr
  | cons t rest ih =>
    simp only [pairPscsWith, ← pscsWith_self hdet, List.mem_append, List.mem_flatMap]
    rcases List.mem_cons.1 hr with rfl | hr'
    · rcases List.mem_cons.1 hs with rfl | hs'
      · exact .inl fun a ha => .inl (.inl ha)
      · exact .inl fun a ha => .inl (.inr ⟨s, hs', ha⟩)
    rcases List.mem_cons.1 hs with rfl | hs'
    · exact .inr fun a ha => .inl (.inr ⟨r, hr', ha⟩)
    rcases ih hr' hs' with h | h
    · exact .inl fun a ha => .inr (h a ha)
    · exact .inr fun a ha => .inr (h a ha)

/-- Swapping the two polynomials changes each principal subresultant
coefficient at most by its sign (Tau Ceti's `Polynomial.psc_comm`). -/
theorem exists_mem_pscsWith_swap (hdet : LawfulDet det) (r s : DensePoly R) {a : R}
    (ha : a ∈ pscsWith det r s) : ∃ q ∈ pscsWith det s r, a = q ∨ a = -q := by
  obtain ⟨j, hj, rfl⟩ := (mem_pscsWith hdet r s a).1 ha
  refine ⟨_, (mem_pscsWith hdet s r _).2 ⟨j, by omega, rfl⟩, ?_⟩
  rw [Polynomial.psc_comm]
  rcases neg_one_pow_eq_or R ((((toPolynomial r).natDegree - j) *
      ((toPolynomial s).natDegree - j))) with h | h <;> rw [h] <;> simp

/-- Tau Ceti's Collins projection as a list: `collinsProjectionWith` with the
principal subresultant coefficients of every ordered pair. -/
private def orderedProjection (det : ∀ {k : Nat}, SubresultantMinor.Square R k → R)
    (F : List (DensePoly R)) : List R :=
  let T := (F.flatMap reducta).eraseDups
  T.flatMap (fun r => (List.range (r.natDegree + 1)).map r.coeff) ++
    T.flatMap (fun r => Subresultant.pscsWith det r r.derivative) ++
    T.flatMap fun r => T.flatMap fun s => Subresultant.pscsWith det r s

open scoped Classical in
/-- The ordered-pair list is exactly Tau Ceti's Collins projection. -/
private theorem mem_orderedProjection (hdet : LawfulDet det)
    (F : List (DensePoly R)) (a : R) :
    a ∈ orderedProjection det F ↔
      a ∈ (F.map toPolynomial).toFinset.collinsProjection := by
  rw [Finset.mem_collinsProjection]
  simp only [orderedProjection, List.mem_append, List.mem_flatMap, List.mem_eraseDups,
    or_assoc]
  have hderiv (r : DensePoly R) :
      toPolynomial r.derivative = (toPolynomial r).derivative :=
    HexPolyTheory.toPolynomial_derivative r
  refine or_congr ?_ (or_congr ?_ ?_)
  · rw [exists_reducta_iff F fun r => ∃ i ≤ r.natDegree, r.coeff i = a]
    simp only [mem_coeffs]
  · rw [exists_reducta_iff F fun r =>
      ∃ j ≤ min r.natDegree r.derivative.natDegree,
        Polynomial.psc r r.derivative r.natDegree r.derivative.natDegree j = a]
    simp only [mem_pscsWith hdet, hderiv]
  · rw [exists_reducta_iff F fun r => ∃ q ∈ (F.map toPolynomial).toFinset,
      ∃ s ∈ q.reducta, ∃ j ≤ min r.natDegree s.natDegree,
        Polynomial.psc r s r.natDegree s.natDegree j = a]
    refine exists_congr fun r => and_congr_right fun _ => ?_
    rw [exists_reducta_iff F fun s => ∃ j ≤ min (toPolynomial r).natDegree s.natDegree,
      Polynomial.psc (toPolynomial r) s (toPolynomial r).natDegree s.natDegree j = a]
    simp only [mem_pscsWith hdet]

open scoped Classical in
/-- Every member of the executable Collins projection, for a lawful
determinant, is a member of Tau Ceti's `Finset.collinsProjection` of the
converted family. -/
theorem mem_collinsProjection_of_mem (hdet : LawfulDet det)
    (F : List (DensePoly R)) {a : R} (ha : a ∈ collinsProjectionWith det F) :
    a ∈ (F.map toPolynomial).toFinset.collinsProjection := by
  rw [← mem_orderedProjection hdet]
  simp only [collinsProjectionWith, orderedProjection, List.mem_append,
    List.mem_flatMap] at ha ⊢
  rcases ha with (h | h) | h
  · exact .inl (.inl h)
  · exact .inl (.inr h)
  · obtain ⟨r, hr, s, hs, ha⟩ := mem_pairPscsWith hdet h
    exact .inr ⟨r, hr, s, hs, ha⟩

open scoped Classical in
/-- **The executable Collins projection is Tau Ceti's, up to sign.** For a
lawful determinant, every member of `Finset.collinsProjection` of the converted
family is a member of `collinsProjectionWith det F` or its negation. -/
theorem exists_mem_collinsProjectionWith (hdet : LawfulDet det)
    (F : List (DensePoly R)) {a : R}
    (ha : a ∈ (F.map toPolynomial).toFinset.collinsProjection) :
    ∃ q ∈ collinsProjectionWith det F, a = q ∨ a = -q := by
  rw [← mem_orderedProjection hdet] at ha
  have hpair {b : R} (hb : b ∈ pairPscsWith det (F.flatMap reducta).eraseDups) :
      b ∈ collinsProjectionWith det F := by
    simp only [collinsProjectionWith, List.mem_append]
    exact .inr hb
  simp only [orderedProjection, List.mem_append, List.mem_flatMap] at ha
  rcases ha with (h | h) | ⟨r, hr, s, hs, ha⟩
  · refine ⟨a, ?_, .inl rfl⟩
    simp only [collinsProjectionWith, List.mem_append, List.mem_flatMap]
    exact .inl (.inl h)
  · refine ⟨a, ?_, .inl rfl⟩
    simp only [collinsProjectionWith, List.mem_append, List.mem_flatMap]
    exact .inl (.inr h)
  · rcases pscsWith_subset_pairPscsWith hdet hr hs with h | h
    · exact ⟨a, hpair (h a ha), .inl rfl⟩
    · obtain ⟨q, hq, hpm⟩ := exists_mem_pscsWith_swap hdet r s ha
      exact ⟨q, hpair (h q hq), hpm⟩

open scoped Classical in
/-- The default executable Collins projection, with the Laplace determinant, is
Tau Ceti's up to sign. -/
theorem exists_mem_collinsProjection (F : List (DensePoly R)) {a : R}
    (ha : a ∈ (F.map toPolynomial).toFinset.collinsProjection) :
    ∃ q ∈ collinsProjection F, a = q ∨ a = -q :=
  exists_mem_collinsProjectionWith lawfulDet_det F ha

end

open Subresultant

open scoped Classical in
/-- **Collins projection along an injective coefficient map.** If
`φ : R →+* A` is injective, every member of the Collins projection of the
family `F.map (fun p => (toPolynomial p).map φ)` is the `φ`-image of a member
of the executable projection list or its negation. Injectivity keeps every
formal degree fixed. -/
theorem exists_mem_collinsProjection_map [CommRing R] [DecidableEq R] {A : Type v}
    [CommRing A] {φ : R →+* A} (hφ : Function.Injective φ)
    {det : ∀ {k : Nat}, SubresultantMinor.Square R k → R} (hdet : LawfulDet det)
    (F : List (DensePoly R)) {a : A}
    (ha : a ∈ (F.map fun p => (toPolynomial p).map φ).toFinset.collinsProjection) :
    ∃ q ∈ collinsProjectionWith det F, a = φ q ∨ a = -φ q := by
  have hfam : (F.map fun p => (toPolynomial p).map φ).toFinset =
      (F.map toPolynomial).toFinset.image (Polynomial.map φ) := by
    ext q
    simp
  rw [hfam, Finset.collinsProjection_image_map hφ, Finset.mem_image] at ha
  obtain ⟨b, hb, rfl⟩ := ha
  obtain ⟨q, hq, hbq | hbq⟩ := exists_mem_collinsProjectionWith hdet F hb
  · exact ⟨q, hq, .inl (by rw [hbq])⟩
  · exact ⟨q, hq, .inr (by rw [hbq, map_neg])⟩

end DensePoly
end Hex
