/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGFqTheory.Minimality.Encode
public import HexGFqTheory.Minimality.Field

public section

/-!
Soundness of the rejection certificates in `HexConway.Reject`.

`checkOne_sound` and `checkLinear_sound` show that a code accepted for the
rank-`k` candidate refutes `Admissible p n (below p n)` for it, provided every
divisor entry `(m, r)` that a code may cite is the Conway polynomial
`ofRank p m r`. `checkRange_sound` lifts this to a block of consecutive codes.
-/

namespace HexGFqTheory

namespace Minimality

open Polynomial Hex Hex.Conway Hex.Conway.Reject Hex.Conway.Packed HexGFqTheory.Packed
  HexPolyFpTheory

variable {p : ℕ} [Hex.ZMod64.Bounds p]

/-- A root refutes irreducibility in degree at least two. -/
theorem not_irreducible_of_root (hp : 2 ≤ p) {n k a : ℕ} (hn : 2 ≤ n)
    (h0 : evalRank p n k a = 0) : ¬ FpPoly.Irreducible (ofRank p n k) := by
  have : Fact (1 < p) := ⟨hp⟩
  set G := (rankPoly p n k).map (Nat.castRingHom (ZMod p))
  have hroot : IsRoot G (a : ZMod p) := by
    rw [IsRoot, ← evalRank_cast, h0, Nat.cast_zero]
  have hG := natDegree_rankPoly hp n k
  refine not_irreducible_of_mul (by rw [toMathlib_ofRank]; exact
    (mul_divByMonic_eq_iff_isRoot.mpr hroot).symm) ?_ ?_
  · rw [natDegree_X_sub_C]
  · rw [natDegree_divByMonic _ (monic_X_sub_C _), natDegree_X_sub_C, hG]
    omega

theorem _root_.HexGFqTheory.Packed.Rep.mod {W x : ℕ} {P : ℕ[X]} (h : Rep W x P) (k : ℕ) :
    Rep W (x % 2 ^ (W * k)) (ofFn k P.coeff) := by
  have hlt : x % 2 ^ (W * k) < 2 ^ (W * k) := Nat.mod_lt _ (by positivity)
  have := rep_of_lt hlt
  rwa [ofFn_congr (g := P.coeff) fun i hi => by
    rw [show W * k = W * i + W * (k - i) by rw [← mul_add]; congr 1; omega, pow_add,
      Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _
        (pow_dvd_pow 2 (Nat.le_mul_of_pos_right W (by omega))), h.digit]] at this

/-- Two nonconstant packed factors refute irreducibility. -/
theorem not_irreducible_of_factor (hp : 2 ≤ p) {n k pay : ℕ}
    (hc : (ctx p n 0).canon (2 * n) pay = true)
    (hh : 2 ^ width p n ≤ pay % 2 ^ (width p n * n))
    (hq : 2 ^ width p n ≤ pay / 2 ^ (width p n * n))
    (hpk : (ctx p n 0).norm (pay % 2 ^ (width p n * n) * (pay / 2 ^ (width p n * n))) =
      packOf p n (width p n) k) :
    ¬ FpPoly.Irreducible (ofRank p n k) := by
  have hp0 : 0 < p := by omega
  obtain ⟨P, hP, hPb, hPp⟩ := canon_spec hp0 le_rfl hc
  have hH := hP.mod n
  have hQ := hP.shift (L := n) (k := n) (hPb.mono (by omega))
  set H := ofFn n P.coeff
  set Q := ofFn n fun i => P.coeff (i + n)
  have hHp : ∀ i, H.coeff i < p := fun i => by
    simp only [H, coeff_ofFn]; split
    · exact hPp i
    · exact hp0
  have hQp : ∀ i, Q.coeff i < p := fun i => by
    simp only [Q, coeff_ofFn]; split
    · exact hPp _
    · exact hp0
  -- a nonconstant factor has a nonzero coefficient beyond the constant term
  have hdeg : ∀ {F : ℕ[X]} {y : ℕ}, Rep (width p n) y F → (∀ i, F.coeff i < p) →
      2 ^ width p n ≤ y → 1 ≤ (F.map (Nat.castRingHom (ZMod p))).natDegree := by
    intro F y hF hFp hy
    by_contra hlt
    have hb : Below 1 F := fun i hi => by
      have h1 : (F.map (Nat.castRingHom (ZMod p))).coeff i = 0 :=
        coeff_eq_zero_of_natDegree_lt (by omega)
      rw [coeff_map, eq_natCast] at h1
      exact cast_eq_zero (hFp i) h1
    have := hF.lt hb
    rw [mul_one] at this
    omega
  have hn : 1 ≤ n := by
    by_contra h0
    have : n = 0 := by omega
    subst this
    rw [Nat.mul_zero, pow_zero, Nat.mod_one] at hh
    have := Nat.one_le_two_pow (n := width p 0)
    omega
  have hb : n * (p * p) < 2 ^ bits p n := lt_of_le_of_lt (by
    calc n * (p * p) = 1 * 1 * (n * (p * p)) := by ring
      _ ≤ n * p * (n * (p * p)) := Nat.mul_le_mul_right _ (Nat.mul_le_mul hn (by omega))
      _ = n * n * p * p * p := by ring) (bound_lt (p := p) (n := n))
  have hHQ : ∀ i, (H * Q).coeff i ≤ n * (p * p) := fun i =>
    coeff_mul_le (below_ofFn _ _) (fun i => (hHp i).le) (fun i => (hQp i).le) i
  have hbW : 2 ^ bits p n ≤ 2 ^ width p n := Nat.pow_le_pow_right (by norm_num) bits_le_width
  have hR := hH.mul hQ fun i => by have := hHQ i; omega
  have hRb : Below (2 * n) (H * Q) := ((below_ofFn _ _).mul (below_ofFn _ _)).mono (by omega)
  have hN := norm_rep hp0 0 hR (fun i => by have := hHQ i; omega) hRb
  rw [hpk] at hN
  have heq := (rep_packOf hp n k).unique hN
  refine not_irreducible_of_mul (A := H.map (Nat.castRingHom (ZMod p)))
    (B := Q.map (Nat.castRingHom (ZMod p))) ?_ (hdeg hH hHp hh) (hdeg hQ hQp hq)
  rw [toMathlib_ofRank, heq, map_ofFn_mod, ← eq_ofFn hRb, Polynomial.map_mul]

omit [Hex.ZMod64.Bounds p] in
theorem ok_negOf (hp : 2 ≤ p) {n k : ℕ} (hn : 2 ≤ n)
    (hmu : (ctx p n (negOf p n (width p n) k)).muOk = true) :
    Ok p n (negOf p n (width p n) k) ((rankPoly p n k).map (Nat.castRingHom (ZMod p))) where
  two_le_p := hp
  two_le_n := hn
  monic := monic_rankPoly p n k
  natDegree := natDegree_rankPoly hp n k
  negRep := ⟨negPoly p n k, rep_negOf hp n k, below_negPoly p n k, negPoly_coeff_lt hp n k,
    map_negPoly hp n k⟩
  muOk := hmu

theorem canon_zero {n : ℕ} {G : (ZMod p)[X]} : Canon p n G 0 0 :=
  ⟨0, rep_zero, fun i _ => coeff_zero i, fun i => by rw [coeff_zero]; exact Hex.ZMod64.Bounds.pPos,
    by simp⟩

variable [Hex.ZMod64.PrimeModulus p]

omit [Hex.ZMod64.PrimeModulus p] in
theorem pos_degree {n k : ℕ} {lower : ℕ → FpPoly p → Prop} (hn : 1 ≤ n)
    (A : Admissible p n lower (ofRank p n k)) : 0 < FpPoly.degree (ofRank p n k) := by
  rw [A.degree]
  omega

/-- An order witness refutes primitivity. -/
theorem not_admissible_of_order (hp : Hex.Nat.Prime p) {n k d : ℕ} (hn : 2 ≤ n)
    (hmu : (ctx p n (negOf p n (width p n) k)).muOk = true)
    (hd0 : 0 < d) (hdN : d < p ^ n - 1) (hpow : (ctx p n (negOf p n (width p n) k)).powX d = 1)
    {lower : ℕ → FpPoly p → Prop} : ¬ Admissible p n lower (ofRank p n k) := by
  intro A
  have hok := ok_negOf hp.two_le hn hmu
  have hdvd := (canon_powX hok d).one hpow
  have hf := pos_degree (by omega) A
  have hz := evalHom_eq_zero_of_dvd (hf := hf) (hp := hp) (hirr := A.irreducible)
    (show toMathlibPolynomial (ofRank p n k) ∣ X ^ d - 1 by rwa [toMathlib_ofRank])
  rw [map_sub, map_pow, evalHom_X, map_one] at hz
  have hz' := sub_eq_zero.mp hz
  rw [← ofPolyHom_residue A.monic] at hz'
  exact A.primitive.2 d hd0 hdN ((residue_eq_one_iff A.monic d).mp hz')

omit [Hex.ZMod64.Bounds p] [Hex.ZMod64.PrimeModulus p] in
/-- The Horner list of a divisor entry consists of residues. -/
theorem coeffsTop_lt (hp : 1 < p) (m r : ℕ) : ∀ a ∈ coeffsTop p m r, a < p := by
  intro a ha
  rw [coeffsTop, coeffsTop_go, List.append_nil, List.mem_cons, List.mem_map] at ha
  rcases ha with rfl | ⟨t, -, rfl⟩
  · exact hp
  · exact sign_lt (by omega) _ _ _ (Nat.mod_lt _ (by omega))

/-- A nonzero value of a divisor entry at the norm refutes compatibility with
that entry, which is the only Conway choice at its degree. -/
theorem not_admissible_of_incompat (hp : Hex.Nat.Prime p) {n k m r : ℕ} (hn : 2 ≤ n)
    (hmu : (ctx p n (negOf p n (width p n) k)).muOk = true)
    (hm : 0 < m) (hmn : m ∣ n) (hlt : m < n) (hC : IsConway p m (ofRank p m r))
    (hne : (ctx p n (negOf p n (width p n) k)).eval
      ((ctx p n (negOf p n (width p n) k)).powX ((p ^ n - 1) / (p ^ m - 1)))
      (coeffsTop p m r) 0 ≠ 0) :
    ¬ Admissible p n (below p n) (ofRank p n k) := by
  intro A
  have hok := ok_negOf hp.two_le hn hmu
  set e := (p ^ n - 1) / (p ^ m - 1)
  have hcan := (canon_powX hok e).eval hok (coeffsTop p m r) 0 0 canon_zero
    (coeffsTop_lt hp.two_le m r)
  rw [horner_coeffsTop] at hcan
  have hndvd := hcan.ne_zero (monic_rankPoly p n k) (natDegree_rankPoly hp.two_le n k) hne
  obtain ⟨c, hc, hcomp⟩ := A.compatible m hm hmn hlt
  have hc' : IsConway p m c := by
    unfold below at hc
    rwa [dite_eq_left hlt] at hc
  obtain rfl := hc'.unique hC
  have hf := pos_degree (by omega) A
  have h0 := congrArg (ofPolyHom _ hf hp A.irreducible) hcomp
  rw [ofPolyHom_compose, ofPolyHom_residue, map_zero, toMathlib_ofRank] at h0
  apply hndvd
  rw [← toMathlib_ofRank, ← evalHom_eq_zero_iff (hf := hf) (hp := hp) (hirr := A.irreducible)
    A.monic, evalHom_comp, map_pow, evalHom_X]
  exact h0

/-- An accepted code refutes admissibility of the rank-`k` candidate of degree
`n ≥ 2`, given that the divisor entries it may cite are Conway polynomials. -/
theorem checkOne_sound (hp : Hex.Nat.Prime p) {n : ℕ} {lower : List (ℕ × ℕ)}
    (hlower : ∀ mr ∈ lower, 0 < mr.1 ∧ mr.1 ∣ n ∧ mr.1 < n ∧ IsConway p mr.1 (ofRank p mr.1 mr.2))
    {k code : ℕ} (h : checkOne p n lower k code = true) :
    ¬ Admissible p n (below p n) (ofRank p n k) := by
  have hp2 := hp.two_le
  simp only [checkOne] at h
  split_ifs at h with h0 h4 h1 h3
  · simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, Nat.beq_eq] at h
    exact fun A => not_irreducible_of_root hp2 h.1.1 h.2 A.irreducible
  · simp only [Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at h
    obtain ⟨⟨⟨hc, hh⟩, hq⟩, hpk⟩ := h
    have hmask : ∀ x t : ℕ, Nat.land x (Nat.sub (Nat.shiftLeft 1 t) 1) = x % 2 ^ t := by
      intro x t
      show x &&& (1 <<< t - 1) = _
      rw [Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod]
    have hsh : ∀ x t : ℕ, Nat.shiftRight x t = x / 2 ^ t := fun x t => Nat.shiftRight_eq_div_pow x t
    have hone : Nat.shiftLeft 1 (width p n) = 2 ^ width p n := Nat.one_shiftLeft _
    rw [hmask] at hh hpk
    rw [hsh] at hq hpk
    rw [hone] at hh hq
    exact fun A => not_irreducible_of_factor hp2 hc hh hq hpk A.irreducible
  · simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, Nat.beq_eq] at h
    obtain ⟨⟨hmu, hn⟩, ⟨hd0, hdN⟩, hpow⟩ := h
    exact not_admissible_of_order hp hn hmu hd0 hdN hpow
  · simp only [Bool.and_eq_true, Nat.ble_eq] at h
    obtain ⟨⟨hmu, hn⟩, h⟩ := h
    split at h
    · rename_i m r hget
      have hmem : (m, r) ∈ lower := List.mem_of_getElem? hget
      obtain ⟨hm, hmn, hlt, hC⟩ := hlower _ hmem
      exact not_admissible_of_incompat hp hn hmu hm hmn hlt hC
        (Nat.ne_of_beq_eq_false (by rw [Bool.not_eq_true'] at h; exact h))
    · simp at h
  · simp at h

/-- In degree one the class of `x` is the root `k` of `x - k`. -/
theorem ofPolyHom_X_linear (hp : Hex.Nat.Prime p) {k : ℕ} (hk : k < p)
    {hf : 0 < FpPoly.degree (ofRank p 1 k)} {hirr : FpPoly.Irreducible (ofRank p 1 k)} :
    ofPolyHom (ofRank p 1 k) hf hp hirr FpPoly.X =
      constHom (ofRank p 1 k) hf hp hirr (k : ZMod p) := by
  have h0 := evalHom_modulus (g := ofRank p 1 k) (hf := hf) (hp := hp) (hirr := hirr)
  rw [toMathlib_ofRank, evalHom_apply, eval₂_map, eval₂_rankPoly] at h0
  simp only [Finset.range_one, Finset.sum_singleton, pow_zero, mul_one, pow_one,
    RingHom.comp_apply] at h0
  have hc : ((rankCoeff p 1 k 0 : ℕ) : ZMod p) = -(k : ZMod p) := by
    rw [rankCoeff_eq, sign, ite_eq_right (by omega), pow_zero, Nat.div_one, Nat.mod_eq_of_lt hk,
      ZMod.natCast_mod,
      Nat.cast_sub hk.le, ZMod.natCast_self, zero_sub]
  simp only [eq_natCast] at h0
  rw [hc, map_neg] at h0
  exact (neg_add_eq_zero.mp h0).symm

/-- An accepted code refutes admissibility of the degree-one candidate `x - k`. -/
theorem checkLinear_sound (hp : Hex.Nat.Prime p) {k code : ℕ}
    (h : checkLinear p k code = true) {lower : ℕ → FpPoly p → Prop} :
    ¬ Admissible p 1 lower (ofRank p 1 k) := by
  intro A
  have : Fact (Nat.Prime p) := ⟨mathlibPrime_of_hexPrime hp⟩
  have hf := pos_degree le_rfl A
  simp only [checkLinear, Bool.and_eq_true, Nat.blt_eq] at h
  obtain ⟨hk, h⟩ := h
  have hα := ofPolyHom_X_linear hp hk (hf := hf) (hirr := A.irreducible)
  have hinj := (constHom (ofRank p 1 k) hf hp A.irreducible).injective
  split_ifs at h with h1 h2
  · simp only [Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at h
    obtain ⟨⟨hd0, hdN⟩, hpow⟩ := h
    apply A.primitive.2 _ hd0 (by rw [pow_one]; exact hdN)
    rw [← residue_eq_one_iff A.monic, ofPolyHom_residue, hα, ← map_pow]
    have : ((k : ZMod p)) ^ ((p - 1) / (code / 8)) = 1 := by
      have h' : k ^ ((p - 1) / (code / 8)) % p = 1 := hpow
      have := congrArg (Nat.cast : ℕ → ZMod p) h'
      rwa [ZMod.natCast_mod, Nat.cast_pow, Nat.cast_one] at this
    exact (congrArg _ this).trans (map_one _)
  · have hfull := A.primitive.1
    rw [← residue_eq_one_iff A.monic, ofPolyHom_residue, hα, ← map_pow, pow_one] at hfull
    have := hinj (hfull.trans (map_one _).symm)
    have hne := Nat.ne_of_beq_eq_false (by rw [Bool.not_eq_true'] at h; exact h)
    apply hne
    have h3 : ((k ^ (p - 1) : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
      rw [Nat.cast_pow, Nat.cast_one]
      exact this
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hp.two_le] at h3
    exact h3

/-- A block of accepted codes refutes admissibility of the candidates of ranks
`r₀ + step * (j + i)`. -/
theorem checkRange_sound (hp : Hex.Nat.Prime p) {n : ℕ} {lower : List (ℕ × ℕ)}
    (hlower : ∀ mr ∈ lower, 0 < mr.1 ∧ mr.1 ∣ n ∧ mr.1 < n ∧ IsConway p mr.1 (ofRank p mr.1 mr.2))
    {r₀ step : ℕ} :
    ∀ {j : ℕ} {codes : List ℕ}, checkRange p n lower r₀ step j codes = true →
      ∀ i < codes.length, ¬ Admissible p n (below p n) (ofRank p n (r₀ + step * (j + i)))
  | _, [], _, i, hi => absurd hi (by simp)
  | j, code :: codes, h, i, hi => by
      simp only [checkRange, Bool.and_eq_true] at h
      obtain ⟨h1, h2⟩ := h
      cases i with
      | zero =>
          rw [Nat.add_zero]
          split at h1
          · rename_i hn
            subst hn
            exact checkLinear_sound hp h1
          · exact checkOne_sound hp hlower h1
      | succ i =>
          have := checkRange_sound hp hlower h2 i (by simpa using hi)
          rwa [show j + 1 + i = j + (i + 1) by omega] at this

end Minimality

end HexGFqTheory
