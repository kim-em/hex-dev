/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import Mathlib.Algebra.Polynomial.Inductions
public import Mathlib.Algebra.Polynomial.Eval.Coeff
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Nat.Bitwise

public section

/-!
Packed natural numbers as polynomials evaluated at a power of two.

`HexConway.Packed` stores `Σ a_i x^i` as the natural number `Σ a_i 2^(W i)`.
`Rep W x P` says that `x` is this packing of `P : ℕ[X]` with every
coefficient below `2^W`, so that the digits of `x` are the coefficients of `P`
(`Rep.digit`). Arithmetic on packed numbers is then polynomial arithmetic in
`ℕ[X]` (`Rep.mul`, `Rep.add`) as long as no coefficient reaches `2^W`, and
shifts by whole digits and bitwise conjunction act digit by digit
(`Rep.shift`, `Rep.land`).

`Below L P` says that `P` has no coefficient at `x^i` for `i ≥ L`.
-/

namespace HexGFqTheory

namespace Packed

open Polynomial

section Below

variable {R : Type*} [Semiring R]

/-- `P` has no coefficient at or above `x^L`. -/
@[expose] def Below (L : ℕ) (P : R[X]) : Prop :=
  ∀ i, L ≤ i → P.coeff i = 0

theorem Below.mono {a b : ℕ} {P : R[X]} (h : Below a P) (hab : a ≤ b) : Below b P :=
  fun i hi => h i (by omega)

theorem Below.add {L : ℕ} {P Q : R[X]} (hP : Below L P) (hQ : Below L Q) :
    Below L (P + Q) := fun i hi => by rw [coeff_add, hP i hi, hQ i hi, add_zero]

theorem Below.mul {a b : ℕ} {P Q : R[X]} (hP : Below a P) (hQ : Below b Q) :
    Below (a + b - 1) (P * Q) := by
  intro k hk
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun x hx => ?_
  rw [Finset.mem_antidiagonal] at hx
  by_cases ha : a ≤ x.1
  · rw [hP _ ha, zero_mul]
  · rw [hQ _ (by omega), mul_zero]

theorem below_X_pow (k : ℕ) : Below (k + 1) (X ^ k : R[X]) := fun i hi => by
  rw [coeff_X_pow, ite_eq_right (by omega)]

theorem below_C (c : R) : Below 1 (C c) := fun i hi => by
  rw [coeff_C, ite_eq_right (by omega)]

theorem Below.map {S : Type*} [Semiring S] (f : R →+* S) {L : ℕ} {P : R[X]}
    (h : Below L P) : Below L (P.map f) := fun i hi => by
  rw [coeff_map, h i hi, map_zero]

theorem below_X_pow_mul {k L : ℕ} {P : R[X]} (h : Below L P) :
    Below (L + k) (X ^ k * P) := fun i hi => by
  rw [coeff_X_pow_mul', ite_eq_left (by omega), h _ (by omega)]

end Below

section Ring

variable {R : Type*} [Ring R]

theorem Below.sub {L : ℕ} {P Q : R[X]} (hP : Below L P) (hQ : Below L Q) :
    Below L (P - Q) := fun i hi => by rw [coeff_sub, hP i hi, hQ i hi, sub_zero]

theorem Below.neg {L : ℕ} {P : R[X]} (hP : Below L P) : Below L (-P) := fun i hi => by
  rw [coeff_neg, hP i hi, neg_zero]

end Ring

/-- The polynomial with coefficients `f 0, …, f (L - 1)`. -/
@[expose] noncomputable def ofFn (L : ℕ) (f : ℕ → ℕ) : ℕ[X] :=
  ∑ i ∈ Finset.range L, monomial i (f i)

theorem coeff_ofFn (L : ℕ) (f : ℕ → ℕ) (i : ℕ) :
    (ofFn L f).coeff i = if i < L then f i else 0 := by
  rw [ofFn, finsetSum_coeff]
  simp only [coeff_monomial, Finsupp.single_apply]
  rw [Finset.sum_ite_eq' (Finset.range L) i f]
  simp only [Finset.mem_range]

theorem below_ofFn (L : ℕ) (f : ℕ → ℕ) : Below L (ofFn L f) := fun i hi => by
  rw [coeff_ofFn, ite_eq_right (by omega)]

theorem eq_ofFn {L : ℕ} {P : ℕ[X]} (h : Below L P) : P = ofFn L P.coeff := by
  ext i
  rw [coeff_ofFn]
  split
  · rfl
  · exact h i (by omega)

theorem ofFn_succ (L : ℕ) (f : ℕ → ℕ) :
    ofFn (L + 1) f = C (f 0) + X * ofFn L (fun i => f (i + 1)) := by
  ext i
  rw [coeff_add, coeff_ofFn, coeff_C]
  cases i with
  | zero => simp
  | succ i =>
      rw [coeff_X_mul, coeff_ofFn]
      simp

/-- `x` packs `P` in digits of width `W`. -/
@[expose] def Rep (W x : ℕ) (P : ℕ[X]) : Prop :=
  x = P.eval (2 ^ W) ∧ ∀ i, P.coeff i < 2 ^ W

variable {W : ℕ}

theorem Rep.divX {x : ℕ} {P : ℕ[X]} (h : Rep W x P) :
    x % 2 ^ W = P.coeff 0 ∧ Rep W (x / 2 ^ W) P.divX := by
  have hx : x = P.coeff 0 + 2 ^ W * P.divX.eval (2 ^ W) := by
    conv_lhs => rw [h.1, ← divX_mul_X_add P]
    rw [eval_add, eval_mul, eval_X, eval_C]
    ring
  have hc := h.2 0
  refine ⟨?_, ?_, fun i => ?_⟩
  · rw [hx, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc]
  · rw [hx, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hc, zero_add]
  · rw [coeff_divX]
    exact h.2 _

/-- The digits of a packed number are the coefficients. -/
theorem Rep.digit {x : ℕ} {P : ℕ[X]} (h : Rep W x P) (i : ℕ) :
    x / 2 ^ (W * i) % 2 ^ W = P.coeff i := by
  induction i generalizing x P with
  | zero => simpa using h.divX.1
  | succ i ih =>
      have := ih h.divX.2
      rw [coeff_divX, Nat.div_div_eq_div_mul, ← pow_add] at this
      rwa [show W * (i + 1) = W + W * i by ring]

theorem Rep.unique {x : ℕ} {P Q : ℕ[X]} (hP : Rep W x P) (hQ : Rep W x Q) : P = Q := by
  ext i
  rw [← hP.digit i, ← hQ.digit i]

theorem Rep.lt {x : ℕ} {P : ℕ[X]} {L : ℕ} (h : Rep W x P) (hL : Below L P) :
    x < 2 ^ (W * L) := by
  induction L generalizing x P with
  | zero =>
      have : P = 0 := by
        ext i
        rw [hL i (Nat.zero_le _), coeff_zero]
      rw [h.1, this, eval_zero]
      exact Nat.one_pos
  | succ L ih =>
      obtain ⟨h0, h1⟩ := h.divX
      have hy := ih h1 (fun i hi => by rw [coeff_divX]; exact hL _ (by omega))
      have hx := Nat.div_add_mod x (2 ^ W)
      have hc : x % 2 ^ W < 2 ^ W := Nat.mod_lt _ (by positivity)
      rw [show W * (L + 1) = W + W * L by ring, pow_add]
      calc x = 2 ^ W * (x / 2 ^ W) + x % 2 ^ W := hx.symm
        _ < 2 ^ W * (x / 2 ^ W) + 2 ^ W := by omega
        _ = 2 ^ W * (x / 2 ^ W + 1) := by ring
        _ ≤ 2 ^ W * 2 ^ (W * L) := Nat.mul_le_mul_left _ hy

/-- A number below `2^(W L)` packs its first `L` digits. -/
theorem rep_of_lt {x L : ℕ} (h : x < 2 ^ (W * L)) :
    Rep W x (ofFn L fun i => x / 2 ^ (W * i) % 2 ^ W) := by
  refine ⟨?_, fun i => ?_⟩
  · induction L generalizing x with
    | zero =>
        simp only [mul_zero, pow_zero, Nat.lt_one_iff] at h
        subst h
        simp [ofFn]
    | succ L ih =>
        rw [ofFn_succ, eval_add, eval_mul, eval_X, eval_C]
        have hy : x / 2 ^ W < 2 ^ (W * L) := by
          rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]
          rwa [show W * L + W = W * (L + 1) by ring]
        have := ih hy
        have hd : (fun i => x / 2 ^ W / 2 ^ (W * i) % 2 ^ W) =
            fun i => x / 2 ^ (W * (i + 1)) % 2 ^ W := by
          funext i
          rw [Nat.div_div_eq_div_mul, ← pow_add, show W + W * i = W * (i + 1) by ring]
        rw [hd] at this
        rw [← this]
        simp only [mul_zero, pow_zero, Nat.div_one]
        have := Nat.div_add_mod x (2 ^ W)
        linarith
  · rw [coeff_ofFn]
    split
    · exact Nat.mod_lt _ (by positivity)
    · positivity

theorem Rep.add {x y : ℕ} {P Q : ℕ[X]} (hP : Rep W x P) (hQ : Rep W y Q)
    (hb : ∀ i, (P + Q).coeff i < 2 ^ W) : Rep W (x + y) (P + Q) :=
  ⟨by rw [hP.1, hQ.1, eval_add], hb⟩

theorem Rep.mul {x y : ℕ} {P Q : ℕ[X]} (hP : Rep W x P) (hQ : Rep W y Q)
    (hb : ∀ i, (P * Q).coeff i < 2 ^ W) : Rep W (x * y) (P * Q) :=
  ⟨by rw [hP.1, hQ.1, eval_mul], hb⟩

theorem rep_C {c : ℕ} (hc : c < 2 ^ W) : Rep W c (C c) :=
  ⟨by rw [eval_C], fun i => by rw [coeff_C]; split <;> omega⟩

theorem rep_X (hW : 0 < W) : Rep W (2 ^ W) (X : ℕ[X]) :=
  ⟨by rw [eval_X], fun i => by
    rw [coeff_X]
    split <;> exact Nat.one_lt_two_pow (by omega) |>.trans_le' (by omega)⟩

/-- Shifting right by `k` digits drops the low `k` coefficients. -/
theorem Rep.shift {x : ℕ} {P : ℕ[X]} {L : ℕ} (h : Rep W x P) (hL : Below (L + k) P) :
    Rep W (x / 2 ^ (W * k)) (ofFn L fun i => P.coeff (i + k)) := by
  have hlt : x / 2 ^ (W * k) < 2 ^ (W * L) := by
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, ← mul_add, add_comm]
    exact h.lt (by rwa [add_comm] at hL)
  have := rep_of_lt hlt
  have hd : (fun i => x / 2 ^ (W * k) / 2 ^ (W * i) % 2 ^ W) = fun i => P.coeff (i + k) := by
    funext i
    rw [Nat.div_div_eq_div_mul, ← pow_add, ← mul_add, add_comm k, h.digit]
  rwa [hd] at this

theorem testBit_digit (x W i j : ℕ) (hj : j < W) :
    (x / 2 ^ (W * i) % 2 ^ W).testBit j = x.testBit (W * i + j) := by
  rw [Nat.testBit_mod_two_pow, decide_eq_true hj, Bool.true_and,
    ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight]

theorem land_digit (x y W i : ℕ) :
    (x &&& y) / 2 ^ (W * i) % 2 ^ W =
      (x / 2 ^ (W * i) % 2 ^ W) &&& (y / 2 ^ (W * i) % 2 ^ W) := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and]
  by_cases hj : j < W
  · rw [testBit_digit _ _ _ _ hj, testBit_digit _ _ _ _ hj, testBit_digit _ _ _ _ hj,
      Nat.testBit_and]
  · rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow,
      decide_eq_false hj]
    rfl

/-- Conjunction acts digit by digit. -/
theorem Rep.land {x y : ℕ} {P Q : ℕ[X]} {L : ℕ} (hP : Rep W x P) (hQ : Rep W y Q)
    (hL : Below L P) :
    Rep W (x &&& y) (ofFn L fun i => P.coeff i &&& Q.coeff i) := by
  have hlt : x &&& y < 2 ^ (W * L) := lt_of_le_of_lt Nat.and_le_left (hP.lt hL)
  have := rep_of_lt hlt
  have hd : (fun i => (x &&& y) / 2 ^ (W * i) % 2 ^ W) =
      fun i => P.coeff i &&& Q.coeff i := by
    funext i
    rw [land_digit, hP.digit, hQ.digit]
  rwa [hd] at this

/-- Clearing the low `s` bits of a digit. -/
theorem land_high {e W s : ℕ} (he : e < 2 ^ W) (hs : s ≤ W) :
    e &&& (2 ^ W - 2 ^ s) = e / 2 ^ s * 2 ^ s := by
  have hsub : 2 ^ W - 2 ^ s = (2 ^ (W - s) - 1) * 2 ^ s := by
    rw [Nat.sub_mul, one_mul, ← pow_add, Nat.sub_add_cancel hs]
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and, hsub, ← Nat.shiftLeft_eq, ← Nat.shiftLeft_eq,
    ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftLeft, Nat.testBit_shiftLeft,
    Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one]
  by_cases hjs : s ≤ j
  · simp only [hjs, decide_true, Bool.true_and]
    rw [Nat.add_sub_cancel' hjs]
    by_cases hjW : j < W
    · simp [show j - s < W - s by omega]
    · have : e.testBit j = false :=
        Nat.testBit_lt_two_pow
          (lt_of_lt_of_le he (Nat.pow_le_pow_right (by norm_num) (by omega)))
      simp [show ¬ j - s < W - s by omega, this]
  · simp [hjs]

end Packed

end HexGFqTheory
