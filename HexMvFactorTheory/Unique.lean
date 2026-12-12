/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexMvFactorTheory.Irreducible
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.Data.List.Prime

@[expose] public section

/-!
Uniqueness of factorizations into nonconstant irreducibles up to the integer
content, against `UniqueFactorizationMonoid (MvPolynomial (Fin n) ℤ)`.

Two factorizations of the same polynomial have associated contents, and each
factor of one is associated to a factor of the other with the same
multiplicity.  In particular every successful `completeWith` run returns the
factorization, up to signs and order.
-/

namespace HexMvFactorTheory

open MvPolynomial

noncomputable section

section Generic

variable {α : Type*} [CommMonoidWithZero α]

/-- The product of the prescribed powers. -/
def powProd (L : List (α × Nat)) : α := (L.map fun x => x.1 ^ x.2).prod

theorem prime_dvd {p : α} (hp : Prime p) {L : List (α × Nat)}
    (h : p ∣ powProd L) : ∃ y ∈ L, p ∣ y.1 := by
  obtain ⟨a, ha, hd⟩ := (hp.dvd_prod_iff).mp h
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp ha
  exact ⟨y, hy, hp.dvd_of_dvd_pow hd⟩

theorem not_dvd [IsCancelMulZero α] {p : α} (hp : Prime p) {L : List (α × Nat)}
    (hL : ∀ y ∈ L, Irreducible y.1 ∧ ¬ Associated p y.1) : ¬ p ∣ powProd L := by
  intro h
  obtain ⟨y, hy, hd⟩ := prime_dvd hp h
  exact (hL y hy).2 (hp.irreducible.associated_of_dvd (hL y hy).1 hd)

theorem pow_dvd_powProd {L : List (α × Nat)} {x : α × Nat} (hx : x ∈ L) :
    x.1 ^ x.2 ∣ powProd L :=
  List.dvd_prod (List.mem_map.mpr ⟨x, hx, rfl⟩)

variable [UniqueFactorizationMonoid α]

theorem powProd_dvd :
    ∀ {L : List (α × Nat)}, (∀ x ∈ L, Irreducible x.1) →
      L.Pairwise (fun x y => ¬ Associated x.1 y.1) →
      ∀ {r : α}, (∀ x ∈ L, x.1 ^ x.2 ∣ r) → powProd L ∣ r
  | [], _, _, _, _ => by simp [powProd]
  | x :: L, hL, hpair, r, h => by
      obtain ⟨r', hr'⟩ := h x (List.mem_cons_self ..)
      have hx : Prime x.1 :=
        UniqueFactorizationMonoid.irreducible_iff_prime.mp (hL x (List.mem_cons_self ..))
      have hrest : powProd L ∣ r' := by
        apply powProd_dvd (fun y hy => hL y (List.mem_cons_of_mem _ hy))
          (List.pairwise_cons.mp hpair).2
        intro y hy
        have hy' : Prime y.1 :=
          UniqueFactorizationMonoid.irreducible_iff_prime.mp (hL y (List.mem_cons_of_mem _ hy))
        apply hy'.pow_dvd_of_dvd_mul_left _ _ (hr' ▸ h y (List.mem_cons_of_mem _ hy))
        intro hd
        apply (List.pairwise_cons.mp hpair).1 y hy
        exact (hy'.irreducible.associated_of_dvd (hL x (List.mem_cons_self ..))
          (hy'.dvd_of_dvd_pow hd)).symm
      rw [hr']
      change x.1 ^ x.2 * powProd L ∣ x.1 ^ x.2 * r'
      exact mul_dvd_mul_left _ hrest

theorem le_of_pow_dvd {p : α} (hp : Irreducible p) {k : Nat} :
    ∀ {L : List (α × Nat)}, (∀ x ∈ L, Irreducible x.1) →
      L.Pairwise (fun x y => ¬ Associated x.1 y.1) →
      p ^ k ∣ powProd L → ∀ {y}, y ∈ L → Associated p y.1 → k ≤ y.2
  | [], _, _, _, _, hy, _ => by simp at hy
  | z :: L, hL, hpair, h, y, hy, hpy => by
      have hpp : Prime p := UniqueFactorizationMonoid.irreducible_iff_prime.mp hp
      change p ^ k ∣ z.1 ^ z.2 * powProd L at h
      by_cases hz : Associated p z.1
      · have hnot : ¬ p ∣ powProd L := by
          apply not_dvd hpp
          intro w hw
          refine ⟨hL w (List.mem_cons_of_mem _ hw), fun hpw => ?_⟩
          exact (List.pairwise_cons.mp hpair).1 w hw (hz.symm.trans hpw)
        have h1 := hpp.pow_dvd_of_dvd_mul_right k hnot h
        rw [← (hz.pow_pow (n := z.2)).dvd_iff_dvd_right,
          pow_dvd_pow_iff hpp.ne_zero hpp.not_isUnit] at h1
        rcases List.mem_cons.mp hy with rfl | hy
        · exact h1
        · exact absurd (hz.symm.trans hpy) ((List.pairwise_cons.mp hpair).1 y hy)
      · have hnot : ¬ p ∣ z.1 ^ z.2 := fun hd =>
          hz (hp.associated_of_dvd (hL z (List.mem_cons_self ..)) (hpp.dvd_of_dvd_pow hd))
        have h1 := hpp.pow_dvd_of_dvd_mul_left k hnot h
        rcases List.mem_cons.mp hy with rfl | hy
        · exact absurd hpy hz
        · exact le_of_pow_dvd hp (fun w hw => hL w (List.mem_cons_of_mem _ hw))
            (List.pairwise_cons.mp hpair).2 h1 hy hpy

end Generic

variable {n : Nat}

/-- A nonconstant polynomial does not divide a nonzero constant. -/
theorem not_dvd_C {p : MvPolynomial (Fin n) ℤ} (hp : 0 < p.totalDegree) {c : ℤ}
    (hc : c ≠ 0) : ¬ p ∣ C c := by
  rintro ⟨q, hq⟩
  have hq0 : q ≠ 0 := by
    rintro rfl
    rw [mul_zero, C_eq_zero] at hq
    exact hc hq
  have hp0 : p ≠ 0 := by
    rintro rfl
    simp at hp
  have := congrArg totalDegree hq
  rw [totalDegree_C, totalDegree_mul_of_isDomain hp0 hq0] at this
  omega

private theorem associated_of_C {c c' : ℤ}
    (h : Associated (C c : MvPolynomial (Fin n) ℤ) (C c')) : Associated c c' := by
  obtain ⟨u, hu⟩ := h
  obtain ⟨w, hw, hwu⟩ := (isUnit_iff (u : MvPolynomial (Fin n) ℤ)).mp u.isUnit
  rw [hwu, ← C_mul, C_inj] at hu
  have hwunit : IsUnit w := IsUnit.of_mul_eq_one (b := w) hw
  exact ⟨hwunit.unit, hu⟩

private theorem pow_dvd_other {P : MvPolynomial (Fin n) ℤ} {c c' : ℤ}
    {fs fs' : List (MvPolynomial (Fin n) ℤ × Nat)}
    (h : IsFactorization P c fs) (h' : IsFactorization P c' fs') :
    ∀ x ∈ fs, x.1 ^ x.2 ∣ powProd fs' := by
  unfold IsFactorization at h h'
  obtain ⟨hP, hprod, hfs, -⟩ := h
  obtain ⟨-, hprod', -, -⟩ := h'
  intro x hx
  have hc' : c' ≠ 0 := by
    rintro rfl
    rw [C_0, zero_mul] at hprod'
    exact hP hprod'
  have hxp : Prime x.1 :=
    UniqueFactorizationMonoid.irreducible_iff_prime.mp (hfs x hx).1
  apply hxp.pow_dvd_of_dvd_mul_left _ (not_dvd_C (hfs x hx).2.1 hc')
  change x.1 ^ x.2 ∣ C c' * (fs'.map fun x => x.1 ^ x.2).prod
  rw [← hprod', hprod]
  exact dvd_mul_of_dvd_right (pow_dvd_powProd hx) _

/-- Factorizations into nonconstant irreducibles up to the integer content
are unique: the contents are associated and every factor of one is
associated to a factor of the other with the same multiplicity. -/
theorem factorization_unique {P : MvPolynomial (Fin n) ℤ} {c c' : ℤ}
    {fs fs' : List (MvPolynomial (Fin n) ℤ × Nat)}
    (h : IsFactorization P c fs) (h' : IsFactorization P c' fs') :
    Associated c c' ∧ ∀ x ∈ fs, ∃ y ∈ fs', Associated x.1 y.1 ∧ x.2 = y.2 := by
  have hd := pow_dvd_other h h'
  have hd' := pow_dvd_other h' h
  unfold IsFactorization at h h'
  obtain ⟨hP, hprod, hfs, hpair⟩ := h
  obtain ⟨-, hprod', hfs', hpair'⟩ := h'
  have hirr : ∀ x ∈ fs, Irreducible x.1 := fun x hx => (hfs x hx).1
  have hirr' : ∀ x ∈ fs', Irreducible x.1 := fun x hx => (hfs' x hx).1
  refine ⟨?_, fun x hx => ?_⟩
  · have hQ : Associated (powProd fs) (powProd fs') :=
      associated_of_dvd_dvd (powProd_dvd hirr hpair hd) (powProd_dvd hirr' hpair' hd')
    have hQ0 : powProd fs ≠ 0 := by
      intro h0
      apply hP
      rw [hprod]
      change C c * powProd fs = 0
      rw [h0, mul_zero]
    have hCC : Associated (C c * powProd fs) (C c' * powProd fs') := by
      change Associated (C c * (fs.map fun x => x.1 ^ x.2).prod)
        (C c' * (fs'.map fun x => x.1 ^ x.2).prod)
      rw [← hprod, ← hprod']
    exact associated_of_C (hCC.of_mul_right hQ hQ0)
  · have hxp : Prime x.1 := UniqueFactorizationMonoid.irreducible_iff_prime.mp (hirr x hx)
    have hdx : x.1 ∣ powProd fs' :=
      (dvd_pow_self x.1 (Nat.pos_iff_ne_zero.mp (hfs x hx).2.2)).trans (hd x hx)
    obtain ⟨y, hy, hxy⟩ := prime_dvd hxp hdx
    have hassoc := hxp.irreducible.associated_of_dvd (hirr' y hy) hxy
    refine ⟨y, hy, hassoc, Nat.le_antisymm ?_ ?_⟩
    · exact le_of_pow_dvd (hirr x hx) hirr' hpair' (hd x hx) hy hassoc
    · exact le_of_pow_dvd (hirr' y hy) hirr hpair (hd' y hy) hx hassoc.symm

/-- A successful `completeWith` run is the factorization: any other
factorization of `e f` into nonconstant irreducibles up to an integer content
has an associated content and the same factors up to association, with the
same multiplicities. -/
theorem complete_unique {n : Nat} {cmp : Hex.Mono n → Hex.Mono n → Ordering}
    [Hex.IsMonomialOrder cmp] {cfg : Hex.MvFactor.Config} {f : Hex.MvPoly n Int cmp}
    {K : Hex.MvFactor.CheckedComplete f} {r : Hex.Rand}
    (h : Hex.MvFactor.completeWith cfg f = .ok (K, r)) {c : ℤ}
    {fs : List (MvPolynomial (Fin n) ℤ × Nat)}
    (h' : IsFactorization (HexMvPolyTheory.equiv f) c fs) :
    Associated K.raw.decomp.content c ∧
      (∀ x ∈ factorList K.raw.decomp, ∃ y ∈ fs, Associated x.1 y.1 ∧ x.2 = y.2) ∧
      ∀ y ∈ fs, ∃ x ∈ factorList K.raw.decomp, Associated y.1 x.1 ∧ y.2 = x.2 :=
  ⟨(factorization_unique (factorization_spec_of_complete h) h').1,
    (factorization_unique (factorization_spec_of_complete h) h').2,
    (factorization_unique h' (factorization_spec_of_complete h)).2⟩

end

end HexMvFactorTheory
