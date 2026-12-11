/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGFqTheory.Minimality.Reject
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.RingTheory.Norm.Basic
public import Mathlib.RingTheory.Adjoin.PowerBasis

public section

/-!
The constant coefficient of an admissible polynomial.

For irreducible `g` of degree `n` with root `α`, the norm of `α` from
`F_p[x] / (g)` to `F_p` is `α^((p^n - 1) / (p - 1))`
(`FiniteField.algebraMap_norm_eq_pow`) and also `(-1)^n g(0)`
(`PowerBasis.norm_gen_eq_coeff_zero_minpoly`, with `g` the minimal polynomial
of `α`). Compatibility with `C(p, 1) = x - a` says that this norm is `a`, so
the lowest digit of the rank of every admissible `g` is `a`
(`rank_mod_of_admissible`): only every `p`-th rank can be admissible.
-/

namespace HexGFqTheory

namespace Minimality

open Polynomial Hex Hex.Conway HexPolyFpTheory

variable {p : ℕ} [Hex.ZMod64.Bounds p] [Hex.ZMod64.PrimeModulus p]

omit [Hex.ZMod64.PrimeModulus p] in
/-- The value at `β` of the degree-one candidate `x - a`. -/
theorem eval₂_ofRank_one {R : Type*} [CommRing R] (f : ZMod p →+* R) {a : ℕ} (ha : a < p)
    (β : R) : (toMathlibPolynomial (ofRank p 1 a)).eval₂ f β = β - f a := by
  have hc : Nat.castRingHom (ZMod p) (rankCoeff p 1 a 0) = -(a : ZMod p) := by
    rw [eq_natCast, rankCoeff_eq, sign, ite_eq_right (by omega), pow_zero, Nat.div_one,
      Nat.mod_eq_of_lt ha, ZMod.natCast_mod, Nat.cast_sub ha.le, ZMod.natCast_self, zero_sub]
  rw [toMathlib_ofRank, eval₂_map, eval₂_rankPoly, Finset.sum_range_one, pow_zero, mul_one,
    pow_one, RingHom.comp_apply, hc, map_neg]
  ring

/-- The norm of the class of `x` is `(-1)^n` times the constant coefficient. -/
theorem norm_eq_pow {g : FpPoly p} {hf : 0 < FpPoly.degree g} {hp : Hex.Nat.Prime p}
    {hirr : FpPoly.Irreducible g} (hm : DensePoly.Monic g) :
    constHom g hf hp hirr ((-1) ^ FpPoly.degree g * (toMathlibPolynomial g).coeff 0) =
      ofPolyHom g hf hp hirr FpPoly.X ^ ((p ^ FpPoly.degree g - 1) / (p - 1)) := by
  have : Fact (Nat.Prime p) := ⟨mathlibPrime_of_hexPrime hp⟩
  let _ : Algebra (ZMod p) (GFqField.FiniteField g hf hp hirr) := (constHom g hf hp hirr).toAlgebra
  set α := ofPolyHom g hf hp hirr FpPoly.X
  set G := toMathlibPolynomial g
  have hcard : Fintype.card (GFqField.FiniteField g hf hp hirr) = p ^ FpPoly.degree g :=
    FiniteField.fintype_card
  have haeval : ∀ F : (ZMod p)[X], aeval α F = evalHom g hf hp hirr F := fun F => rfl
  have hint : IsIntegral (ZMod p) α := Algebra.IsIntegral.isIntegral α
  have htop : Algebra.adjoin (ZMod p) {α} = ⊤ := by
    rw [eq_top_iff]
    intro x _
    rw [Algebra.adjoin_singleton_eq_range_aeval]
    refine ⟨toMathlibPolynomial (Hex.GFqField.repr x), ?_⟩
    show aeval α _ = x
    rw [haeval, evalHom_toMathlib]
    rw [ofPolyHom_apply]
    apply Hex.GFqField.ext
    apply Hex.GFqRing.ext
    simp [Hex.GFqField.ofPoly, Hex.GFqField.repr]
  set pb := PowerBasis.ofAdjoinEqTop hint htop
  have hfin : Module.finrank (ZMod p) (GFqField.FiniteField g hf hp hirr) = FpPoly.degree g := by
    have := Module.card_eq_pow_finrank (K := ZMod p) (V := GFqField.FiniteField g hf hp hirr)
    rw [hcard, ZMod.card] at this
    exact (Nat.pow_right_injective hp.two_le this).symm
  have hmin : minpoly (ZMod p) α = G := by
    refine (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint)
      (toMathlibPolynomial_monic g hm) (minpoly.dvd _ _ ?_) ?_).symm
    · rw [haeval]
      exact evalHom_modulus
    · rw [natDegree_toMathlibPolynomial]
      have := pb.finrank
      rw [PowerBasis.ofAdjoinEqTop_dim] at this
      rw [← this, hfin]
      rfl
  have hdim : pb.dim = FpPoly.degree g := by
    rw [← pb.finrank, hfin]
  have hnorm := Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly pb
  rw [PowerBasis.ofAdjoinEqTop_gen, hdim, hmin] at hnorm
  have := FiniteField.algebraMap_norm_eq_pow (K := ZMod p) (x := α)
  rw [hnorm, Nat.card_eq_fintype_card, hcard, Nat.card_zmod] at this
  exact this

omit [Hex.ZMod64.PrimeModulus p] in
theorem cast_digit_zero (n : ℕ) (g : FpPoly p) :
    ((digit n g 0 : ℕ) : ZMod p) = (-1) ^ n * (toMathlibPolynomial g).coeff 0 := by
  rw [coeff_toMathlibPolynomial, HexModArithTheory.ZMod64.toZMod, digit, Nat.sub_zero]
  have ht := Hex.ZMod64.toNat_lt (g.coeff 0)
  split
  · rename_i h
    rw [(Nat.even_iff.mpr h).neg_one_pow, one_mul]
  · rename_i h
    rw [(Nat.odd_iff.mpr (by omega)).neg_one_pow, ZMod.natCast_mod, Nat.cast_sub ht.le,
      ZMod.natCast_self, zero_sub, neg_one_mul]

/-- Compatibility with `C(p, 1) = x - a` fixes the lowest digit of the rank. -/
theorem rank_mod_of_admissible (hp : Hex.Nat.Prime p) {n a : ℕ} (hn : 1 < n) (ha : a < p)
    (h1 : IsConway p 1 (ofRank p 1 a)) {g : FpPoly p} (A : Admissible p n (below p n) g) :
    rank n g % p = a := by
  have : Fact (Nat.Prime p) := ⟨mathlibPrime_of_hexPrime hp⟩
  obtain ⟨c, hc, hcomp⟩ := A.compatible 1 Nat.one_pos (one_dvd n) hn
  have hc' : IsConway p 1 c := by
    unfold below at hc
    rwa [dite_eq_left hn] at hc
  obtain rfl := hc'.unique h1
  have hf : 0 < FpPoly.degree g := by rw [A.degree]; omega
  have h0 := congrArg (ofPolyHom g hf hp A.irreducible) hcomp
  rw [ofPolyHom_compose, ofPolyHom_residue, map_zero, eval₂_ofRank_one _ ha] at h0
  have hpow := sub_eq_zero.mp h0
  have hnorm := norm_eq_pow (hf := hf) (hp := hp) (hirr := A.irreducible) A.monic
  rw [A.degree] at hnorm
  rw [pow_one] at hpow
  rw [hpow] at hnorm
  have heq := (constHom g hf hp A.irreducible).injective hnorm
  rw [← cast_digit_zero] at heq
  have hd := digit_lt n g 0
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hd, Nat.mod_eq_of_lt ha] at heq
  rw [← heq, show rank n g % p = rank n g / p ^ 0 % p by rw [pow_zero, Nat.div_one]]
  exact rank_digit g (by omega)

end Minimality

end HexGFqTheory
