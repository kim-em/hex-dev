/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexConway.Order
public import HexGFqTheory.Basic
public import HexGFqTheory.Minimality.Digits
public import HexPolyFpTheory.Basic

public section

/-!
Conway's order on monic polynomials of degree `n`, on the Mathlib side.

`rank n g` reads the signed coefficients of `g` as base-`p` digits, so it is
injective on monic polynomials of degree `n` (`ofRank_rank`), and
`IsConway p n` has at most one solution (`IsConway.unique`).

`rankPoly p n k` is the rank-`k` polynomial with its coefficients as natural
numbers below `p`; the packed checker works with it, and
`toMathlib_ofRank` identifies its image in `(ZMod p)[X]` with `ofRank p n k`.
-/

namespace HexGFqTheory

namespace Minimality

open Polynomial Hex Hex.Conway HexGFqTheory.Packed HexPolyFpTheory

variable {p : ℕ} [Hex.ZMod64.Bounds p]

omit [Hex.ZMod64.Bounds p] in
theorem rankCoeff_lt (hp : 0 < p) (n k i : ℕ) : rankCoeff p n k i < p := by
  unfold rankCoeff
  split
  · exact Nat.mod_lt _ hp
  · exact Nat.mod_lt _ hp

theorem digit_lt (n : ℕ) (g : FpPoly p) (i : ℕ) : digit n g i < p := by
  unfold digit
  split
  · exact Hex.ZMod64.toNat_lt _
  · exact Nat.mod_lt _ Hex.ZMod64.Bounds.pPos

omit [Hex.ZMod64.Bounds p] in
/-- Negation modulo `p` is an involution on `[0, p)`. -/
theorem neg_neg_mod {t : ℕ} (ht : t < p) : (p - (p - t) % p) % p = t := by
  rcases Nat.eq_zero_or_pos t with h | h
  · subst h
    simp
  · rw [Nat.mod_eq_of_lt (by omega : p - t < p), Nat.sub_sub_self ht.le, Nat.mod_eq_of_lt ht]

theorem rank_eq_ofDigits (n : ℕ) (g : FpPoly p) :
    rank n g = Nat.ofDigits p ((List.range n).map (digit n g)) := by
  unfold rank
  generalize List.range n = L
  induction L with
  | nil => rfl
  | cons a L ih =>
      rw [List.foldr_cons, ih, List.map_cons, Nat.ofDigits_cons]

theorem rank_lt (hp : 1 < p) (n : ℕ) (g : FpPoly p) : rank n g < p ^ n := by
  rw [rank_eq_ofDigits]
  have := Nat.ofDigits_lt_base_pow_length (b := p) (l := (List.range n).map (digit n g))
    hp ?_
  · simpa using this
  · intro x hx
    rw [List.mem_map] at hx
    obtain ⟨i, -, rfl⟩ := hx
    exact digit_lt n g i

theorem rank_digit {n i : ℕ} (g : FpPoly p) (hi : i < n) :
    rank n g / p ^ i % p = digit n g i := by
  rw [rank_eq_ofDigits,
    HexGFqTheory.FpPoly.ofDigits_div_pow_mod Hex.ZMod64.Bounds.pPos _ (fun x hx => by
    rw [List.mem_map] at hx
    obtain ⟨j, -, rfl⟩ := hx
    exact digit_lt n g j) i (by simpa using hi)]
  simp [List.getD_eq_getElem?_getD, hi]

theorem rankCoeff_rank {n i : ℕ} (g : FpPoly p) (hi : i < n) :
    rankCoeff p n (rank n g) i = (g.coeff i).toNat := by
  unfold rankCoeff
  simp only
  rw [rank_digit g hi]
  unfold digit
  split
  · rfl
  · exact neg_neg_mod (Hex.ZMod64.toNat_lt _)

/-- The candidate of rank `k`, with natural-number coefficients below `p`. -/
@[expose] noncomputable def rankPoly (p n k : ℕ) : ℕ[X] :=
  ofFn (n + 1) fun i => if i < n then rankCoeff p n k i else 1

theorem coeff_ofRank (n k i : ℕ) :
    (ofRank p n k).coeff i =
      if i < n then Hex.ZMod64.ofNat p (rankCoeff p n k i) else if i = n then 1 else 0 := by
  unfold ofRank Hex.FpPoly.ofCoeffs
  rw [Hex.DensePoly.coeff_ofCoeffs]
  simp only [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_append]
  by_cases hi : i < n
  · simp [hi]
  · by_cases hn : i = n
    · subst hn
      simp
    · simp [hi, hn, show ¬ i - n = 0 by omega]
      rfl

theorem toMathlib_ofRank (n k : ℕ) :
    toMathlibPolynomial (ofRank p n k) = (rankPoly p n k).map (Nat.castRingHom (ZMod p)) := by
  ext i
  rw [coeff_toMathlibPolynomial, coeff_ofRank, coeff_map, rankPoly, coeff_ofFn]
  by_cases hi : i < n
  · simp only [hi, ite_true, show i < n + 1 by omega, eq_natCast]
    rw [HexModArithTheory.ZMod64.toZMod, Hex.ZMod64.toNat_ofNat, ZMod.natCast_mod]
  · by_cases hn : i = n
    · subst hn
      simp only [lt_irrefl, ite_false, ite_true, lt_add_one, map_one]
      exact HexModArithTheory.ZMod64.toZMod_one
    · simp only [hi, hn, ite_false, show ¬ i < n + 1 by omega, map_zero]
      exact HexModArithTheory.ZMod64.toZMod_zero

omit [Hex.ZMod64.Bounds p] in
theorem below_rankPoly (p n k : ℕ) : Below (n + 1) (rankPoly p n k) := below_ofFn _ _

omit [Hex.ZMod64.Bounds p] in
theorem rankPoly_coeff_lt (hp : 2 ≤ p) (n k i : ℕ) : (rankPoly p n k).coeff i < p := by
  rw [rankPoly, coeff_ofFn]
  split
  · split
    · exact rankCoeff_lt (by omega) _ _ _
    · omega
  · omega

omit [Hex.ZMod64.Bounds p] in
theorem monic_rankPoly (p n k : ℕ) : ((rankPoly p n k).map (Nat.castRingHom (ZMod p))).Monic := by
  apply Polynomial.monic_of_natDegree_le_of_coeff_eq_one n
  · exact natDegree_le_iff_coeff_eq_zero.mpr fun i hi =>
      ((below_rankPoly p n k).map _) i (by omega)
  · rw [coeff_map, rankPoly, coeff_ofFn]
    simp

omit [Hex.ZMod64.Bounds p] in
theorem natDegree_rankPoly (hp : 2 ≤ p) (n k : ℕ) :
    ((rankPoly p n k).map (Nat.castRingHom (ZMod p))).natDegree = n := by
  have : Fact (1 < p) := ⟨hp⟩
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · exact natDegree_le_iff_coeff_eq_zero.mpr fun i hi =>
      ((below_rankPoly p n k).map _) i (by omega)
  · rw [coeff_map, rankPoly, coeff_ofFn]
    simp

/-- A monic polynomial of degree `n` is the polynomial of its own rank. -/
theorem ofRank_rank {n : ℕ} {g : FpPoly p} (hm : DensePoly.Monic g)
    (hd : FpPoly.degree g = n) : ofRank p n (rank n g) = g := by
  apply fpPolyEquiv.injective
  rw [fpPolyEquiv_apply, fpPolyEquiv_apply, toMathlib_ofRank]
  have hmon := toMathlibPolynomial_monic g hm
  have hdeg : (toMathlibPolynomial g).natDegree = n := by
    rw [natDegree_toMathlibPolynomial]
    exact hd
  ext i
  rw [coeff_map, rankPoly, coeff_ofFn]
  by_cases hi : i < n
  · rw [ite_eq_left (by omega), ite_eq_left hi, rankCoeff_rank g hi, coeff_toMathlibPolynomial]
    rfl
  · by_cases hn : i = n
    · subst hn
      rw [ite_eq_left (by omega), ite_eq_right hi, map_one, ← hdeg]
      exact hmon.coeff_natDegree.symm
    · rw [ite_eq_right (by omega), map_zero, coeff_eq_zero_of_natDegree_lt (by omega)]

/-- `IsConway p n` determines its polynomial. -/
theorem _root_.Hex.Conway.IsConway.unique {n : ℕ} {g g' : FpPoly p} (h : IsConway p n g)
    (h' : IsConway p n g') : g = g' := by
  rw [isConway_iff] at h h'
  have := le_antisymm (h.2 g' h'.1) (h'.2 g h.1)
  rw [← ofRank_rank h.1.monic h.1.degree, ← ofRank_rank h'.1.monic h'.1.degree, this]

end Minimality

end HexGFqTheory
