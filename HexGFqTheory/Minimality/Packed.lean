/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexConway.Packed
public import HexGFqTheory.Minimality.Digits
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Polynomial.Monic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Algebra.Ring.GeomSum

public section

/-!
Semantics of the packed arithmetic in `HexConway.Packed`.

`norm_rep` is digitwise Barrett reduction: a packed value whose digits are
below `2^bits` normalizes to the packing of its digits modulo `p`.

`Canon p n G f x` says that `x` packs a polynomial with coefficients below `p`
and degree below `n` that is congruent to `f` modulo `G`. When the context is
built from `-G` and passes `muOk` (`Ok`), every product is canonical again
(`Canon.mul`): polynomial Barrett reduction with `μ = ⌊x^(2n-2) / G⌋` is exact
for products of reduced polynomials (`barrett`). Square-and-multiply and
Horner evaluation follow (`canon_powX`, `Canon.eval`), and a canonical value
decides equality with one and with zero modulo `G` (`Canon.one`,
`Canon.ne_zero`).
-/

namespace HexGFqTheory

namespace Packed

open Polynomial Hex.Conway.Packed

theorem eval_ofFn (L : ℕ) (f : ℕ → ℕ) (b : ℕ) :
    (ofFn L f).eval b = ∑ i ∈ Finset.range L, f i * b ^ i := by
  rw [ofFn, eval_finsetSum]
  simp only [eval_monomial]

theorem ofFn_congr {L : ℕ} {f g : ℕ → ℕ} (h : ∀ i < L, f i = g i) : ofFn L f = ofFn L g := by
  ext i
  rw [coeff_ofFn, coeff_ofFn]
  split
  · exact h i (by assumption)
  · rfl

/-- Coefficients of a product of polynomials with small coefficients. -/
theorem coeff_mul_le {P Q : ℕ[X]} {L A B : ℕ} (hL : Below L P) (hA : ∀ i, P.coeff i ≤ A)
    (hB : ∀ i, Q.coeff i ≤ B) (k : ℕ) : (P * Q).coeff k ≤ L * (A * B) := by
  rw [coeff_mul]
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.antidiagonal k)
    (fun x : ℕ × ℕ => x.1 < L) (fun x => P.coeff x.1 * Q.coeff x.2)
  have hzero : ∑ x ∈ (Finset.antidiagonal k).filter (fun x : ℕ × ℕ => ¬ x.1 < L),
      P.coeff x.1 * Q.coeff x.2 = 0 :=
    Finset.sum_eq_zero fun x hx => by
      rw [Finset.mem_filter] at hx
      rw [hL _ (by omega), zero_mul]
  rw [← hsplit, hzero, add_zero]
  calc ∑ x ∈ (Finset.antidiagonal k).filter (fun x : ℕ × ℕ => x.1 < L),
        P.coeff x.1 * Q.coeff x.2
      ≤ ∑ _x ∈ (Finset.antidiagonal k).filter (fun x : ℕ × ℕ => x.1 < L), A * B :=
        Finset.sum_le_sum fun x _ => Nat.mul_le_mul (hA _) (hB _)
    _ = ((Finset.antidiagonal k).filter (fun x : ℕ × ℕ => x.1 < L)).card * (A * B) := by
        rw [Finset.sum_const, smul_eq_mul]
    _ ≤ L * (A * B) := by
        apply Nat.mul_le_mul_right
        calc ((Finset.antidiagonal k).filter (fun x : ℕ × ℕ => x.1 < L)).card
            ≤ (Finset.range L).card := by
              apply Finset.card_le_card_of_injOn (fun x => x.1)
              · intro x hx
                rw [Finset.mem_coe, Finset.mem_filter] at hx
                rw [Finset.mem_coe, Finset.mem_range]
                exact hx.2
              · intro x hx y hy hxy
                rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_antidiagonal] at hx hy
                ext
                · exact hxy
                · simp only at hxy
                  omega
          _ = L := Finset.card_range L

/-! # Parameters -/

variable {p n : ℕ}

theorem bound_lt : n * n * p * p * p < 2 ^ bits p n := Nat.lt_log2_self

theorem bits_le_width : bits p n ≤ width p n := Nat.le_add_right _ _

theorem shift_le_width : shift p n ≤ width p n := Nat.le_add_left _ _

theorem width_pos : 0 < width p n := by
  unfold width bits
  omega

theorem pow_bits_mul_lt : 2 ^ bits p n * p < 2 ^ shift p n := by
  rw [shift, add_assoc, pow_add]
  exact Nat.mul_lt_mul_of_pos_left Nat.lt_log2_self (by positivity)

theorem mu_mul (hp : 0 < p) : 2 ^ shift p n ≤ mu p n * p ∧ mu p n * p < 2 ^ shift p n + p := by
  unfold mu
  have h1 := Nat.div_add_mod (2 ^ shift p n + p - 1) p
  have h2 := Nat.mod_lt (2 ^ shift p n + p - 1) hp
  constructor
  · rw [mul_comm]
    have : 2 ^ shift p n + p - 1 - (2 ^ shift p n + p - 1) % p ≥ 2 ^ shift p n := by
      have : 0 < 2 ^ shift p n := by positivity
      omega
    omega
  · rw [mul_comm]
    have : 0 < 2 ^ shift p n := by positivity
    omega

theorem mu_le (hp : 0 < p) : mu p n ≤ 2 ^ shift p n := by
  unfold mu
  rw [Nat.div_le_iff_le_mul_add_pred hp]
  have : 2 ^ shift p n ≤ p * 2 ^ shift p n := Nat.le_mul_of_pos_left _ hp
  omega

/-- Digitwise Barrett division. -/
theorem barrett_digit (hp : 0 < p) {d : ℕ} (hd : d < 2 ^ bits p n) :
    d * mu p n / 2 ^ shift p n = d / p := by
  obtain ⟨hlo, hhi⟩ := mu_mul (n := n) hp
  have hb := pow_bits_mul_lt (p := p) (n := n)
  have hq := Nat.div_add_mod d p
  have hr := Nat.mod_lt d hp
  set q := d / p
  set r := d % p
  set S := 2 ^ shift p n
  set m := mu p n
  apply Nat.div_eq_of_lt_le
  · -- q * S ≤ d * m, since p * (d * m) ≥ d * S ≥ p * q * S
    have : p * (q * S) ≤ p * (d * m) := by
      calc p * (q * S) = (p * q) * S := by ring
        _ ≤ d * S := Nat.mul_le_mul_right _ (by omega)
        _ ≤ d * (m * p) := Nat.mul_le_mul_left _ hlo
        _ = p * (d * m) := by ring
    exact Nat.le_of_mul_le_mul_left this hp
  · -- d * m < (q + 1) * S
    have h3 : d * (p - 1) < S :=
      calc d * (p - 1) ≤ d * p := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
        _ < 2 ^ bits p n * p := Nat.mul_lt_mul_of_pos_right hd hp
        _ < S := hb
    have h4 : d * (m * p) ≤ d * S + d * (p - 1) := by
      rw [← Nat.mul_add]
      exact Nat.mul_le_mul_left _ (by omega)
    have : p * (d * m) < p * ((q + 1) * S) := by
      calc p * (d * m) = d * (m * p) := by ring
        _ < d * S + S := by omega
        _ = (d + 1) * S := by ring
        _ ≤ (p * q + p) * S := Nat.mul_le_mul_right _ (by omega)
        _ = p * ((q + 1) * S) := by ring
    exact Nat.lt_of_mul_lt_mul_left this

theorem shift_lt_width : shift p n < width p n := by
  unfold width bits
  omega

theorem p_lt_two_pow_shift : p < 2 ^ shift p n :=
  lt_of_le_of_lt (Nat.le_mul_of_pos_left p (by positivity)) (pow_bits_mul_lt (n := n))

theorem p_lt_two_pow_width : p < 2 ^ width p n :=
  lt_of_lt_of_le p_lt_two_pow_shift (Nat.pow_le_pow_right (by norm_num) shift_le_width)

theorem rep_spread {d : ℕ} (hd : d < 2 ^ width p n) :
    Rep (width p n) (spread p n d) (ofFn (2 * n) fun _ => d) := by
  refine ⟨?_, fun i => ?_⟩
  · rw [eval_ofFn, ← Finset.mul_sum, Nat.geomSum_eq, ← pow_mul, spread]
    calc 2 ≤ 2 ^ 1 := by norm_num
      _ ≤ 2 ^ width p n := Nat.pow_le_pow_right (by norm_num) width_pos
  · rw [coeff_ofFn]
    split
    · exact hd
    · positivity

theorem norm_eq (neg x : ℕ) :
    (ctx p n neg).norm x = x - p * ((x * mu p n &&& mask p n) / 2 ^ shift p n) := by
  show x - p * ((x * mu p n &&& mask p n) >>> shift p n) = _
  rw [Nat.shiftRight_eq_div_pow]

/-- Digitwise reduction modulo `p`. -/
theorem norm_rep (hp : 0 < p) (neg : ℕ) {x : ℕ} {P : ℕ[X]} (hx : Rep (width p n) x P)
    (hb : ∀ i, P.coeff i < 2 ^ bits p n) (hL : Below (2 * n) P) :
    Rep (width p n) ((ctx p n neg).norm x) (ofFn (2 * n) fun i => P.coeff i % p) := by
  set W := width p n
  set s := shift p n
  have hWs : 2 ^ W = 2 ^ bits p n * 2 ^ s := by rw [← pow_add]; rfl
  have hmu := mu_le (n := n) hp
  have hmuW : mu p n < 2 ^ W :=
    lt_of_le_of_lt hmu (Nat.pow_lt_pow_right (by norm_num) shift_lt_width)
  have hdig : ∀ i, P.coeff i * mu p n < 2 ^ W := fun i => by
    rw [hWs]
    calc P.coeff i * mu p n ≤ P.coeff i * 2 ^ s := Nat.mul_le_mul_left _ hmu
      _ < 2 ^ bits p n * 2 ^ s := Nat.mul_lt_mul_of_pos_right (hb i) (by positivity)
  have h1 : Rep W (x * mu p n) (P * C (mu p n)) :=
    hx.mul (rep_C hmuW) fun i => by rw [coeff_mul_C]; exact hdig i
  have hL1 : Below (2 * n) (P * C (mu p n)) := fun i hi => by rw [coeff_mul_C, hL i hi, zero_mul]
  have hm : 2 ^ W - 2 ^ s < 2 ^ W := Nat.sub_lt (by positivity) (by positivity)
  have h2 := h1.land (rep_spread (n := n) hm) hL1
  rw [← mask] at h2
  have hq : (ofFn (2 * n) fun i =>
      (P * C (mu p n)).coeff i &&& (ofFn (2 * n) fun _ => 2 ^ W - 2 ^ s).coeff i) =
      ofFn (2 * n) fun i => P.coeff i / p * 2 ^ s := by
    apply ofFn_congr
    intro i hi
    rw [coeff_mul_C, coeff_ofFn, ite_eq_left hi, land_high (hdig i) shift_le_width,
      barrett_digit hp (hb i)]
  rw [hq] at h2
  have hT : x * mu p n &&& mask p n =
      2 ^ s * ∑ i ∈ Finset.range (2 * n), P.coeff i / p * (2 ^ W) ^ i := by
    rw [h2.1, eval_ofFn, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hx' : x = ∑ i ∈ Finset.range (2 * n), P.coeff i * (2 ^ W) ^ i := by
    rw [hx.1, eq_ofFn hL, eval_ofFn]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [coeff_ofFn, ite_eq_left (Finset.mem_range.mp hi)]
  have hsplit : x = p * ∑ i ∈ Finset.range (2 * n), P.coeff i / p * (2 ^ W) ^ i +
      ∑ i ∈ Finset.range (2 * n), P.coeff i % p * (2 ^ W) ^ i := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, hx']
    refine Finset.sum_congr rfl fun i _ => ?_
    have := Nat.div_add_mod (P.coeff i) p
    calc P.coeff i * (2 ^ W) ^ i = (p * (P.coeff i / p) + P.coeff i % p) * (2 ^ W) ^ i := by
          rw [this]
      _ = _ := by ring
  refine ⟨?_, fun i => ?_⟩
  · rw [norm_eq, hT, Nat.mul_div_cancel_left _ (by positivity), eval_ofFn]
    conv_lhs => rw [hsplit]
    rw [Nat.add_sub_cancel_left]
  · rw [coeff_ofFn]
    split
    · exact lt_trans (Nat.mod_lt _ hp) p_lt_two_pow_width
    · positivity

theorem two_npp_lt (hp : 2 ≤ p) (hn : 2 ≤ n) : 2 * (n * (p * p)) < 2 ^ bits p n := by
  refine lt_of_le_of_lt ?_ (bound_lt (p := p) (n := n))
  have : 2 ≤ n * p := by nlinarith
  calc 2 * (n * (p * p)) ≤ (n * p) * (n * (p * p)) := Nat.mul_le_mul_right _ this
    _ = n * n * p * p * p := by ring

theorem rep_zero : Rep W 0 (0 : ℕ[X]) :=
  ⟨by rw [eval_zero], fun i => by rw [coeff_zero]; positivity⟩

theorem rep_X_pow (k : ℕ) (hW : 0 < W) : Rep W (2 ^ (W * k)) (X ^ k : ℕ[X]) :=
  ⟨by rw [eval_pow, eval_X, pow_mul], fun i => by
    rw [coeff_X_pow]
    split <;> exact lt_of_le_of_lt (by omega) (Nat.one_lt_two_pow (by omega))⟩

theorem Rep.digit_eq_zero {x : ℕ} {P : ℕ[X]} {L : ℕ} (h : Rep W x P)
    (hx : x < 2 ^ (W * L)) : Below L P := fun i hi => by
  rw [← h.digit i, Nat.div_eq_of_lt (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num)
    (Nat.mul_le_mul_left _ hi)))]
  rfl

theorem canon_eq (neg k x : ℕ) :
    (ctx p n neg).canon k x = true ↔
      x / 2 ^ (width p n * k) = 0 ∧ x &&& over p n = 0 ∧ (ctx p n neg).norm x = x := by
  show (Nat.beq (x >>> (width p n * k)) 0 && Nat.beq (x &&& over p n) 0 &&
    Nat.beq ((ctx p n neg).norm x) x) = true ↔ _
  simp only [Bool.and_eq_true, Nat.beq_eq, Nat.shiftRight_eq_div_pow, and_assoc]

/-- A value passing `canon k` packs a polynomial of degree below `k` with
coefficients below `p`. -/
theorem canon_spec (hp : 0 < p) {neg k x : ℕ} (hk : k ≤ 2 * n)
    (h : (ctx p n neg).canon k x = true) :
    ∃ P, Rep (width p n) x P ∧ Below k P ∧ ∀ i, P.coeff i < p := by
  obtain ⟨h1, h2, h3⟩ := (canon_eq neg k x).mp h
  have hlt : x < 2 ^ (width p n * k) := by
    rcases Nat.div_eq_zero_iff.mp h1 with h | h
    · exact absurd h (by positivity)
    · exact h
  have hR := rep_of_lt hlt
  set P := ofFn k fun i => x / 2 ^ (width p n * i) % 2 ^ width p n
  have hPk : Below k P := below_ofFn _ _
  have hP2 : Below (2 * n) P := hPk.mono hk
  have hm : 2 ^ width p n - 2 ^ bits p n < 2 ^ width p n :=
    Nat.sub_lt (by positivity) (by positivity)
  have hO := hR.land (rep_spread (n := n) hm) hP2
  rw [← over, h2] at hO
  have hz := hO.unique rep_zero
  have hb : ∀ i, P.coeff i < 2 ^ bits p n := fun i => by
    by_cases hi : i < 2 * n
    · have := congrArg (fun F => F.coeff i) hz
      simp only [coeff_ofFn, ite_eq_left hi, coeff_zero] at this
      rw [land_high (hR.2 i) bits_le_width] at this
      have h0 : P.coeff i / 2 ^ bits p n = 0 := by
        rcases Nat.mul_eq_zero.mp this with h | h
        · exact h
        · exact absurd h (by positivity)
      rcases Nat.div_eq_zero_iff.mp h0 with h | h
      · exact absurd h (by positivity)
      · exact h
    · rw [hP2 i (by omega)]
      positivity
  have hN := norm_rep hp neg hR hb hP2
  rw [h3] at hN
  have hu := hR.unique hN
  refine ⟨P, hR, hPk, fun i => ?_⟩
  have := congrArg (fun F => F.coeff i) hu
  rw [this, coeff_ofFn]
  split
  · exact Nat.mod_lt _ hp
  · exact hp

/-- Polynomial Barrett reduction is exact on products of reduced polynomials:
if `x^(2n-2) - μ G` has degree below `n` and `P` has degree below `2n - 1`,
then the quotient estimate `⌊⌊P / x^n⌋ μ / x^(n-2)⌋` leaves a remainder of
degree below `n`. -/
theorem barrett {R : Type*} [CommRing R] {n : ℕ} {G μ P A Q : R[X]}
    (hG : Below (n + 1) G) (hr : Below n (X ^ (2 * n - 2) - μ * G))
    (hP : Below (2 * n - 1) P) (hA : ∀ i, A.coeff i = P.coeff (i + n))
    (hQ : ∀ i, Q.coeff i = (A * μ).coeff (i + (n - 2))) (hn : 2 ≤ n) :
    Below n (P - Q * G) := by
  have hB : Below n (P - X ^ n * A) := fun i hi => by
    rw [coeff_sub, coeff_X_pow_mul', ite_eq_left hi, hA, Nat.sub_add_cancel hi, sub_self]
  have hAb : Below (n - 1) A := fun i hi => by rw [hA]; exact hP _ (by omega)
  have hLb : Below (n - 2) (A * μ - X ^ (n - 2) * Q) := fun i hi => by
    rw [coeff_sub, coeff_X_pow_mul', ite_eq_left hi, hQ, Nat.sub_add_cancel hi, sub_self]
  have hX : X ^ (n - 2) * X ^ n = (X ^ (2 * n - 2) : R[X]) := by
    rw [← pow_add]
    congr 1
    omega
  have hid : X ^ (n - 2) * (P - Q * G) = X ^ (n - 2) * (P - X ^ n * A) +
      A * (X ^ (2 * n - 2) - μ * G) + (A * μ - X ^ (n - 2) * Q) * G := by
    linear_combination A * hX
  have hsum : Below (2 * n - 2) (X ^ (n - 2) * (P - Q * G)) := by
    rw [hid]
    refine (((below_X_pow_mul (k := n - 2) hB).mono (by omega)).add ?_).add ?_
    · exact (hAb.mul hr).mono (by omega)
    · exact (hLb.mul hG).mono (by omega)
  intro i hi
  have := hsum (i + (n - 2)) (by omega)
  rwa [coeff_X_pow_mul] at this

/-- The context for the candidate `G`: `neg` packs `-G`, and `muOk` holds. -/
structure Ok (p n neg : ℕ) (G : (ZMod p)[X]) : Prop where
  two_le_p : 2 ≤ p
  two_le_n : 2 ≤ n
  monic : G.Monic
  natDegree : G.natDegree = n
  negRep : ∃ N : ℕ[X], Rep (width p n) neg N ∧ Below (n + 1) N ∧ (∀ i, N.coeff i < p) ∧
    N.map (Nat.castRingHom (ZMod p)) = -G
  muOk : (ctx p n neg).muOk = true

theorem muOk_eq (neg : ℕ) :
    (ctx p n neg).muOk = true ↔ (ctx p n neg).canon (n - 1) (ctx p n neg).quo = true ∧
      (ctx p n neg).norm (2 ^ (width p n * (2 * n - 2)) + (ctx p n neg).quo * neg) /
        2 ^ (width p n * n) = 0 := by
  show ((ctx p n neg).canon (n - 1) (ctx p n neg).quo &&
    Nat.beq ((ctx p n neg).norm (1 <<< (width p n * (2 * n - 2)) + (ctx p n neg).quo * neg)
      >>> (width p n * n)) 0) = true ↔ _
  simp only [Bool.and_eq_true, Nat.beq_eq, Nat.shiftRight_eq_div_pow, Nat.one_shiftLeft]

theorem Ok.below_G {neg : ℕ} {G : (ZMod p)[X]} (h : Ok p n neg G) : Below (n + 1) G :=
  fun i hi => coeff_eq_zero_of_natDegree_lt (by rw [h.natDegree]; omega)

theorem cast_eq_zero {p a : ℕ} (ha : a < p) (h : (a : ZMod p) = 0) : a = 0 := by
  rw [ZMod.natCast_eq_zero_iff] at h
  exact Nat.eq_zero_of_dvd_of_lt h ha

/-- The Barrett multiplier that `muOk` validates. -/
theorem Ok.quo {neg : ℕ} {G : (ZMod p)[X]} (h : Ok p n neg G) :
    ∃ U : ℕ[X], Rep (width p n) (ctx p n neg).quo U ∧ Below (n - 1) U ∧
      (∀ i, U.coeff i < p) ∧
      Below n (X ^ (2 * n - 2) - U.map (Nat.castRingHom (ZMod p)) * G) := by
  have hp : 0 < p := by have := h.two_le_p; omega
  have hn := h.two_le_n
  obtain ⟨hc, hz⟩ := (muOk_eq neg).mp h.muOk
  obtain ⟨U, hU, hUb, hUp⟩ := canon_spec hp (by omega) hc
  obtain ⟨N, hN, hNb, hNp, hNG⟩ := h.negRep
  refine ⟨U, hU, hUb, hUp, ?_⟩
  have hb := two_npp_lt h.two_le_p hn
  have hUN : ∀ i, (U * N).coeff i ≤ n * (p * p) := fun i =>
    (coeff_mul_le (hUb.mono (by omega)) (fun i => (hUp i).le) (fun i => (hNp i).le) i)
  have hX1 : ∀ i, (X ^ (2 * n - 2) : ℕ[X]).coeff i ≤ 1 := fun i => by
    rw [coeff_X_pow]; split <;> omega
  have hpos : 0 < n * (p * p) := by positivity
  have hEb : ∀ i, (X ^ (2 * n - 2) + U * N).coeff i < 2 ^ bits p n := fun i => by
    rw [coeff_add]
    have := Nat.add_le_add (hX1 i) (hUN i)
    omega
  have hbW : 2 ^ bits p n ≤ 2 ^ width p n := Nat.pow_le_pow_right (by norm_num) bits_le_width
  have hE := (rep_X_pow (W := width p n) (2 * n - 2) width_pos).add (hU.mul hN fun i => by
      have := hUN i
      omega)
    fun i => lt_of_lt_of_le (hEb i) hbW
  have hEL : Below (2 * n) (X ^ (2 * n - 2) + U * N) :=
    ((below_X_pow _).mono (by omega)).add ((hUb.mul hNb).mono (by omega))
  have hR := norm_rep hp neg hE hEb hEL
  have hRb := hR.digit_eq_zero (L := n) (by
    rcases Nat.div_eq_zero_iff.mp hz with h | h
    · exact absurd h (by positivity)
    · exact h)
  intro i hi
  have hmap : (X ^ (2 * n - 2) - U.map (Nat.castRingHom (ZMod p)) * G) =
      (X ^ (2 * n - 2) + U * N).map (Nat.castRingHom (ZMod p)) := by
    rw [Polynomial.map_add, Polynomial.map_mul, hNG, Polynomial.map_pow, map_X]
    ring
  rw [hmap, coeff_map]
  by_cases h2 : i < 2 * n
  · have := hRb i hi
    rw [coeff_ofFn, ite_eq_left h2] at this
    rw [eq_natCast, ← ZMod.natCast_mod, this, Nat.cast_zero]
  · rw [hEL i (by omega), map_zero]

/-- `x` packs a polynomial with coefficients below `p` and degree below `n`
that is congruent to `f` modulo `G`. -/
@[expose] def Canon (p n : ℕ) (G f : (ZMod p)[X]) (x : ℕ) : Prop :=
  ∃ P : ℕ[X], Rep (width p n) x P ∧ Below n P ∧ (∀ i, P.coeff i < p) ∧
    G ∣ P.map (Nat.castRingHom (ZMod p)) - f

theorem map_ofFn_mod (L : ℕ) (f : ℕ → ℕ) :
    (ofFn L fun i => f i % p).map (Nat.castRingHom (ZMod p)) =
      (ofFn L f).map (Nat.castRingHom (ZMod p)) := by
  ext i
  rw [coeff_map, coeff_map, coeff_ofFn, coeff_ofFn]
  split
  · simp only [eq_natCast, ZMod.natCast_mod]
  · rfl

theorem mul_eq (neg x y : ℕ) :
    (ctx p n neg).mul x y = (ctx p n neg).norm (x * y +
      (ctx p n neg).norm (x * y / 2 ^ (width p n * n) * (ctx p n neg).quo /
        2 ^ (width p n * (n - 2))) * neg) := by
  unfold Ctx.mul
  simp only [← Nat.shiftRight_eq_div_pow]
  rfl

theorem coeff_le_of_lt {P : ℕ[X]} (h : ∀ i, P.coeff i < p) (i : ℕ) : P.coeff i ≤ p :=
  (h i).le

/-- Products of canonical values are canonical. -/
theorem Canon.mul {neg : ℕ} {G f g : (ZMod p)[X]} (h : Ok p n neg G) {x y : ℕ}
    (hx : Canon p n G f x) (hy : Canon p n G g y) :
    Canon p n G (f * g) ((ctx p n neg).mul x y) := by
  obtain ⟨X1, hX, hXb, hXp, hXf⟩ := hx
  obtain ⟨Y1, hY, hYb, hYp, hYg⟩ := hy
  obtain ⟨U, hU, hUb, hUp, hr⟩ := h.quo
  obtain ⟨N, hN, hNb, hNp, hNG⟩ := h.negRep
  have hp2 := h.two_le_p
  have hn := h.two_le_n
  have hp : 0 < p := by omega
  have hb := two_npp_lt hp2 hn
  have hbound := bound_lt (p := p) (n := n)
  have hbW : 2 ^ bits p n ≤ 2 ^ width p n := Nat.pow_le_pow_right (by norm_num) bits_le_width
  have hpos : 0 < n * (p * p) := by positivity
  set cz := Nat.castRingHom (ZMod p)
  -- the product
  have hXY : ∀ i, (X1 * Y1).coeff i ≤ n * (p * p) := fun i =>
    coeff_mul_le hXb (coeff_le_of_lt hXp) (coeff_le_of_lt hYp) i
  have hP := hX.mul hY fun i => by have := hXY i; omega
  have hPb : Below (2 * n - 1) (X1 * Y1) := (hXb.mul hYb).mono (by omega)
  -- its high half
  have hA := hP.shift (L := n) (k := n) (hPb.mono (by omega))
  set A := ofFn n fun i => (X1 * Y1).coeff (i + n)
  have hAle : ∀ i, A.coeff i ≤ n * (p * p) := fun i => by
    simp only [A, coeff_ofFn]
    split
    · exact hXY _
    · exact Nat.zero_le _
  have hAU : ∀ i, (A * U).coeff i ≤ n * (n * (p * p) * p) := fun i =>
    coeff_mul_le (below_ofFn _ _) hAle (coeff_le_of_lt hUp) i
  have hAUlt : ∀ i, (A * U).coeff i < 2 ^ bits p n := fun i =>
    lt_of_le_of_lt (hAU i)
      (by rw [show n * (n * (p * p) * p) = n * n * p * p * p by ring]; exact hbound)
  have hAUr := hA.mul hU fun i => lt_of_lt_of_le (hAUlt i) hbW
  have hAUb : Below (2 * n - 2) (A * U) := ((below_ofFn _ _).mul hUb).mono (by omega)
  -- the quotient estimate
  have hS := hAUr.shift (L := n) (k := n - 2) (hAUb.mono (by omega))
  set S := ofFn n fun i => (A * U).coeff (i + (n - 2))
  have hSlt : ∀ i, S.coeff i < 2 ^ bits p n := fun i => by
    simp only [S, coeff_ofFn]
    split
    · exact hAUlt _
    · positivity
  have hSb : Below n S := below_ofFn _ _
  have hQ := norm_rep hp neg hS hSlt (hSb.mono (by omega))
  set Qp := ofFn (2 * n) fun i => S.coeff i % p
  have hQb : Below n Qp := fun i hi => by
    simp only [Qp, coeff_ofFn, hSb i hi, Nat.zero_mod, ite_self]
  have hQp : ∀ i, Qp.coeff i < p := fun i => by
    simp only [Qp, coeff_ofFn]
    split
    · exact Nat.mod_lt _ hp
    · exact hp
  -- the remainder
  have hQN : ∀ i, (Qp * N).coeff i ≤ n * (p * p) := fun i =>
    coeff_mul_le hQb (coeff_le_of_lt hQp) (coeff_le_of_lt hNp) i
  have hQNr := hQ.mul hN fun i => by have := hQN i; omega
  have hTlt : ∀ i, (X1 * Y1 + Qp * N).coeff i < 2 ^ bits p n := fun i => by
    rw [coeff_add]
    have := hXY i
    have := hQN i
    omega
  have hT := hP.add hQNr fun i => lt_of_lt_of_le (hTlt i) hbW
  have hTb : Below (2 * n) (X1 * Y1 + Qp * N) :=
    (hPb.mono (by omega)).add ((hQb.mul hNb).mono (by omega))
  have hR := norm_rep hp neg hT hTlt hTb
  rw [← mul_eq] at hR
  set R := ofFn (2 * n) fun i => (X1 * Y1 + Qp * N).coeff i % p
  -- the image modulo `p`
  have hRmap : R.map cz = (X1 * Y1).map cz - Qp.map cz * G := by
    rw [map_ofFn_mod, ← eq_ofFn hTb, Polynomial.map_add, Polynomial.map_mul (p := Qp), hNG]
    ring
  have hQmap : ∀ i, (Qp.map cz).coeff i =
      (A.map cz * U.map cz).coeff (i + (n - 2)) := fun i => by
    rw [← Polynomial.map_mul, coeff_map, coeff_map]
    simp only [Qp, S, coeff_ofFn, cz, eq_natCast]
    by_cases hi : i < n
    · rw [ite_eq_left (by omega), ite_eq_left hi, ZMod.natCast_mod]
    · rw [hAUb (i + (n - 2)) (by omega)]
      split <;> simp
  have hAmap : ∀ i, (A.map cz).coeff i = ((X1 * Y1).map cz).coeff (i + n) := fun i => by
    rw [coeff_map, coeff_map]
    simp only [A, coeff_ofFn]
    split
    · rfl
    · rw [hPb (i + n) (by omega)]
  have hBar := barrett h.below_G hr ((hXb.mul hYb).map cz |>.mono (by omega)) hAmap hQmap hn
  rw [← hRmap] at hBar
  have hRp : ∀ i, R.coeff i < p := fun i => by
    simp only [R, coeff_ofFn]
    split
    · exact Nat.mod_lt _ hp
    · exact hp
  refine ⟨R, hR, fun i hi => cast_eq_zero (hRp i) ?_, hRp, ?_⟩
  · have := hBar i hi
    rwa [coeff_map] at this
  · rw [hRmap, Polynomial.map_mul]
    have : X1.map cz * Y1.map cz - Qp.map cz * G - f * g =
        X1.map cz * (Y1.map cz - g) + g * (X1.map cz - f) - G * Qp.map cz := by ring
    rw [this]
    exact dvd_sub (dvd_add (dvd_mul_of_dvd_right hYg _) (dvd_mul_of_dvd_right hXf _))
      (dvd_mul_right _ _)

theorem Canon.congr {G f f' : (ZMod p)[X]} {x : ℕ} (h : Canon p n G f x) (hf : f = f') :
    Canon p n G f' x := hf ▸ h

theorem canon_one {G : (ZMod p)[X]} (hp : 2 ≤ p) (hn : 1 ≤ n) : Canon p n G 1 1 :=
  ⟨C 1, rep_C (Nat.one_lt_two_pow width_pos.ne'), (below_C _).mono hn,
    fun i => by rw [coeff_C]; split <;> omega, by simp⟩

theorem canon_X {G : (ZMod p)[X]} (hp : 2 ≤ p) (hn : 2 ≤ n) :
    Canon p n G X (2 ^ width p n) :=
  ⟨X, rep_X width_pos, fun i hi => by rw [coeff_X]; split <;> omega,
    fun i => by rw [coeff_X]; split <;> omega, by simp⟩

theorem powAux_succ (c : Ctx) (fuel e base acc : ℕ) (he : e ≠ 0) :
    c.powAux (fuel + 1) e base acc =
      c.powAux fuel (e / 2) (c.mul base base) (if e % 2 = 0 then acc else c.mul acc base) := by
  show cond (Nat.beq e 0) acc (c.powAux fuel (e >>> 1) (c.mul base base)
    (cond (Nat.beq (e &&& 1) 0) acc (c.mul acc base))) = _
  have h0 : Nat.beq e 0 = false := Bool.eq_false_iff.mpr fun h => he (Nat.eq_of_beq_eq_true h)
  rw [h0, Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]
  by_cases h2 : e % 2 = 0
  · simp [h2]
  · simp [h2]

theorem Canon.powAux {neg : ℕ} {G : (ZMod p)[X]} (h : Ok p n neg G) :
    ∀ (fuel e base acc : ℕ) (b a : (ZMod p)[X]), Canon p n G b base → Canon p n G a acc →
      e < 2 ^ fuel → Canon p n G (a * b ^ e) ((ctx p n neg).powAux fuel e base acc)
  | 0, e, base, acc, b, a, _, ha, he => by
      obtain rfl : e = 0 := by simpa using he
      exact ha.congr (by simp)
  | fuel + 1, e, base, acc, b, a, hb, ha, he => by
      by_cases h0 : e = 0
      · subst h0
        exact ha.congr (by simp)
      rw [powAux_succ _ _ _ _ _ h0]
      have hacc : Canon p n G (if e % 2 = 0 then a else a * b)
          (if e % 2 = 0 then acc else (ctx p n neg).mul acc base) := by
        split
        · exact ha
        · exact ha.mul h hb
      refine (Canon.powAux h fuel (e / 2) _ _ (b * b) _ (hb.mul h hb) hacc (by omega)).congr ?_
      have he2 := Nat.div_add_mod e 2
      conv_rhs => rw [← he2]
      rw [pow_add, pow_mul, sq]
      split
      · rename_i h2
        rw [h2, pow_zero, mul_one]
      · rename_i h2
        rw [show e % 2 = 1 by omega, pow_one]
        ring

/-- The packed residue of `x^e`. -/
theorem canon_powX {neg : ℕ} {G : (ZMod p)[X]} (h : Ok p n neg G) (e : ℕ) :
    Canon p n G (X ^ e) ((ctx p n neg).powX e) := by
  show Canon p n G _ ((ctx p n neg).powAux (e.log2 + 1) e (1 <<< width p n) 1)
  rw [Nat.one_shiftLeft]
  exact (Canon.powAux h _ e _ _ X 1 (canon_X h.two_le_p h.two_le_n)
    (canon_one h.two_le_p (by have := h.two_le_n; omega)) Nat.lt_log2_self).congr (one_mul _)

theorem Canon.step {neg : ℕ} {G v b : (ZMod p)[X]} (h : Ok p n neg G) {acc x a : ℕ}
    (hacc : Canon p n G v acc) (hx : Canon p n G b x) (ha : a < p) :
    Canon p n G (v * b + C (a : ZMod p)) ((ctx p n neg).norm ((ctx p n neg).mul acc x + a)) := by
  obtain ⟨R, hR, hRb, hRp, hRd⟩ := hacc.mul h hx
  have hp2 := h.two_le_p
  have hn := h.two_le_n
  have hp : 0 < p := by omega
  have hb := two_npp_lt hp2 hn
  have hpp : p + p ≤ 2 * (n * (p * p)) := by nlinarith
  have hlt : ∀ i, (R + C a).coeff i < 2 ^ bits p n := fun i => by
    rw [coeff_add, coeff_C]
    have := hRp i
    split <;> omega
  have hS := hR.add (rep_C (lt_trans ha p_lt_two_pow_width)) fun i =>
    lt_of_lt_of_le (hlt i) (Nat.pow_le_pow_right (by norm_num) bits_le_width)
  have hSb : Below n (R + C a) := hRb.add ((below_C _).mono (by omega))
  have hN := norm_rep hp neg hS hlt (hSb.mono (by omega))
  refine ⟨_, hN, fun i hi => ?_, fun i => ?_, ?_⟩
  · rw [coeff_ofFn, hSb i hi, Nat.zero_mod, ite_self]
  · rw [coeff_ofFn]
    split
    · exact Nat.mod_lt _ hp
    · exact hp
  · rw [map_ofFn_mod, ← eq_ofFn (hSb.mono (by omega)), Polynomial.map_add, Polynomial.map_C]
    have : R.map (Nat.castRingHom (ZMod p)) + C ((Nat.castRingHom (ZMod p)) a) -
        (v * b + C (a : ZMod p)) = R.map (Nat.castRingHom (ZMod p)) - v * b := by
      simp only [eq_natCast]
      ring
    rw [this]
    exact hRd

/-- Horner evaluation on packed values. -/
theorem Canon.eval {neg : ℕ} {G b : (ZMod p)[X]} (h : Ok p n neg G) {x : ℕ}
    (hx : Canon p n G b x) :
    ∀ (cs : List ℕ) (acc : ℕ) (v : (ZMod p)[X]), Canon p n G v acc → (∀ a ∈ cs, a < p) →
      Canon p n G (cs.foldl (fun v (a : ℕ) => v * b + C (a : ZMod p)) v)
        ((ctx p n neg).eval x cs acc)
  | [], acc, v, hv, _ => hv
  | a :: as, acc, v, hv, hcs =>
      Canon.eval h hx as _ _ (hv.step h hx (hcs a (by simp)))
        fun a' ha' => hcs a' (by simp [ha'])

/-- A canonical value equal to one represents a polynomial congruent to one. -/
theorem Canon.one {G f : (ZMod p)[X]} {x : ℕ} (hx : Canon p n G f x)
    (h1 : x = 1) : G ∣ f - 1 := by
  obtain ⟨P, hP, -, -, hd⟩ := hx
  subst h1
  have := hP.unique (rep_C (Nat.one_lt_two_pow width_pos.ne'))
  rw [this, Polynomial.map_C, map_one] at hd
  rw [← dvd_neg, neg_sub]
  exact hd

/-- A nonzero canonical value represents a polynomial not divisible by `G`. -/
theorem Canon.ne_zero {G f : (ZMod p)[X]} {x : ℕ} (hx : Canon p n G f x) (hG : G.Monic)
    (hdeg : G.natDegree = n) (h0 : x ≠ 0) : ¬ G ∣ f := by
  obtain ⟨P, hP, hPb, hPp, hd⟩ := hx
  intro hf
  have hdP : G ∣ P.map (Nat.castRingHom (ZMod p)) := by
    have := dvd_add hd hf
    rwa [sub_add_cancel] at this
  have hz : P.map (Nat.castRingHom (ZMod p)) = 0 := by
    by_contra hne
    refine hG.not_dvd_of_natDegree_lt hne ?_ hdP
    rw [hdeg]
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      exact absurd (by
        ext i
        simp [coeff_map, hPb i (Nat.zero_le _)]) hne
    · exact lt_of_le_of_lt (natDegree_le_iff_coeff_eq_zero.mpr fun i hi =>
        (hPb.map _) i (by omega)) (Nat.sub_lt hn Nat.one_pos)
  have hP0 : P = 0 := by
    ext i
    have := congrArg (fun F => F.coeff i) hz
    simp only [coeff_map, coeff_zero, eq_natCast] at this
    rw [cast_eq_zero (hPp i) this, coeff_zero]
  exact h0 (by rw [hP.1, hP0, eval_zero])

end Packed

end HexGFqTheory
