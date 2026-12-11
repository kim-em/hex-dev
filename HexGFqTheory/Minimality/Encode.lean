/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexConway.Reject
public import HexGFqTheory.Minimality.Order
public import HexGFqTheory.Minimality.Packed

public section

/-!
The candidate encodings used by `HexConway.Reject`.

`packOf` and `negOf` pack the rank-`k` candidate and its negation
(`rep_packOf`, `rep_negOf`), `evalRank` evaluates it modulo `p`
(`evalRank_cast`), and `coeffsTop` lists its coefficients for Horner
evaluation (`horner_coeffsTop`).
-/

namespace HexGFqTheory

namespace Minimality

open Polynomial Hex Hex.Conway Hex.Conway.Reject Hex.Conway.Packed HexGFqTheory.Packed

/-- The signed digit at `x^l` of a degree-`n` candidate, from the base-`p` digit `c`. -/
@[expose] def sign (p n l c : ℕ) : ℕ :=
  if (n - l) % 2 = 0 then c else (p - c) % p

theorem rankCoeff_eq (p n k i : ℕ) : rankCoeff p n k i = sign p n i (k / p ^ i % p) := rfl

theorem cond_beq (a : ℕ) (x y : ℕ) :
    cond (Nat.beq (a % 2) 0) x y = if a % 2 = 0 then x else y := by
  by_cases h : a % 2 = 0
  · simp [h]
  · simp [h, Bool.eq_false_iff.mpr fun h2 => h (Nat.eq_of_beq_eq_true h2)]

theorem packOf_go (p n W : ℕ) :
    ∀ j i k acc, packOf.go p n W j i k acc =
      acc + (∑ t ∈ Finset.range j, sign p n (i + t) (k / p ^ t % p) * 2 ^ (W * (i + t))) +
        2 ^ (W * (i + j))
  | 0, i, k, acc => by
      show acc + 1 <<< (W * i) = _
      simp [Nat.one_shiftLeft]
  | j + 1, i, k, acc => by
      show packOf.go p n W j (i + 1) (k / p)
        (acc + (cond (Nat.beq ((n - i) % 2) 0) (k % p) ((p - k % p) % p)) <<< (W * i)) = _
      rw [packOf_go p n W j, cond_beq, Nat.shiftLeft_eq, Finset.sum_range_succ']
      simp only [sign, pow_zero, Nat.div_one, add_zero, Nat.div_div_eq_div_mul, ← pow_succ']
      rw [show i + 1 + j = i + (j + 1) by omega]
      simp only [show ∀ t, i + 1 + t = i + (t + 1) from fun t => by omega]
      ring

/-- The negated signed digit. -/
@[expose] def nsign (p n l c : ℕ) : ℕ :=
  if (n - l) % 2 = 0 then (p - c) % p else c

theorem nsign_eq {p n l c : ℕ} (hc : c < p) : nsign p n l c = (p - sign p n l c) % p := by
  unfold nsign sign
  split
  · rfl
  · exact (neg_neg_mod hc).symm

theorem negOf_go (p n W : ℕ) :
    ∀ j i k acc, negOf.go p n W j i k acc =
      acc + (∑ t ∈ Finset.range j, nsign p n (i + t) (k / p ^ t % p) * 2 ^ (W * (i + t))) +
        (p - 1) * 2 ^ (W * (i + j))
  | 0, i, k, acc => by
      show acc + (p - 1) <<< (W * i) = _
      simp [Nat.shiftLeft_eq]
  | j + 1, i, k, acc => by
      show negOf.go p n W j (i + 1) (k / p)
        (acc + (cond (Nat.beq ((n - i) % 2) 0) ((p - k % p) % p) (k % p)) <<< (W * i)) = _
      rw [negOf_go p n W j, cond_beq, Nat.shiftLeft_eq, Finset.sum_range_succ']
      simp only [nsign, pow_zero, Nat.div_one, add_zero, Nat.div_div_eq_div_mul, ← pow_succ']
      rw [show i + 1 + j = i + (j + 1) by omega]
      simp only [show ∀ t, i + 1 + t = i + (t + 1) from fun t => by omega]
      ring

theorem sign_lt {p : ℕ} (hp : 0 < p) (n l c : ℕ) (hc : c < p) : sign p n l c < p := by
  unfold sign
  split
  · exact hc
  · exact Nat.mod_lt _ hp

theorem nsign_lt {p : ℕ} (hp : 0 < p) (n l c : ℕ) (hc : c < p) : nsign p n l c < p := by
  unfold nsign
  split
  · exact Nat.mod_lt _ hp
  · exact hc

theorem eval_rankPoly (p n k b : ℕ) :
    (rankPoly p n k).eval b = (∑ t ∈ Finset.range n, rankCoeff p n k t * b ^ t) + b ^ n := by
  rw [rankPoly, eval_ofFn, Finset.sum_range_succ, ite_eq_right (lt_irrefl n), one_mul]
  congr 1
  exact Finset.sum_congr rfl fun t ht => by rw [ite_eq_left (Finset.mem_range.mp ht)]

theorem rep_packOf {p : ℕ} (hp : 2 ≤ p) (n k : ℕ) :
    Rep (width p n) (packOf p n (width p n) k) (rankPoly p n k) := by
  refine ⟨?_, fun i => lt_trans (rankPoly_coeff_lt hp n k i) p_lt_two_pow_width⟩
  rw [eval_rankPoly, packOf, packOf_go]
  simp only [zero_add, rankCoeff_eq, pow_mul]

/-- The packed negation of the rank-`k` candidate, as a polynomial. -/
@[expose] noncomputable def negPoly (p n k : ℕ) : ℕ[X] :=
  ofFn (n + 1) fun i => if i < n then nsign p n i (k / p ^ i % p) else p - 1

theorem rep_negOf {p : ℕ} (hp : 2 ≤ p) (n k : ℕ) :
    Rep (width p n) (negOf p n (width p n) k) (negPoly p n k) := by
  refine ⟨?_, fun i => ?_⟩
  · rw [negPoly, eval_ofFn, Finset.sum_range_succ, ite_eq_right (lt_irrefl n), negOf, negOf_go]
    simp only [zero_add, pow_mul]
    congr 1
    exact Finset.sum_congr rfl fun t ht => by rw [ite_eq_left (Finset.mem_range.mp ht)]
  · refine lt_trans ?_ p_lt_two_pow_width
    rw [negPoly, coeff_ofFn]
    split
    · split
      · exact nsign_lt (by omega) _ _ _ (Nat.mod_lt _ (by omega))
      · omega
    · omega

theorem below_negPoly (p n k : ℕ) : Below (n + 1) (negPoly p n k) := below_ofFn _ _

theorem negPoly_coeff_lt {p : ℕ} (hp : 2 ≤ p) (n k i : ℕ) : (negPoly p n k).coeff i < p := by
  rw [negPoly, coeff_ofFn]
  split
  · split
    · exact nsign_lt (by omega) _ _ _ (Nat.mod_lt _ (by omega))
    · omega
  · omega

theorem map_negPoly {p : ℕ} (hp : 2 ≤ p) (n k : ℕ) :
    (negPoly p n k).map (Nat.castRingHom (ZMod p)) =
      -(rankPoly p n k).map (Nat.castRingHom (ZMod p)) := by
  ext i
  rw [coeff_neg, coeff_map, coeff_map, negPoly, rankPoly, coeff_ofFn, coeff_ofFn]
  simp only [eq_natCast]
  split
  · split
    · rename_i hi
      have hc : k / p ^ i % p < p := Nat.mod_lt _ (by omega)
      rw [nsign_eq hc, rankCoeff_eq, ZMod.natCast_mod, Nat.cast_sub
        (sign_lt (by omega) n i _ hc).le, ZMod.natCast_self, zero_sub]
    · rw [Nat.cast_sub (by omega), ZMod.natCast_self, Nat.cast_one, zero_sub]
  · simp

theorem evalRank_go (p n a : ℕ) :
    ∀ j i k pw acc, ((evalRank.go p n a j i k pw acc : ℕ) : ZMod p) =
      acc + (∑ t ∈ Finset.range j, (sign p n (i + t) (k / p ^ t % p) : ZMod p) * (pw * a ^ t)) +
        pw * a ^ j
  | 0, i, k, pw, acc => by
      show (((acc + pw) % p : ℕ) : ZMod p) = _
      simp
  | j + 1, i, k, pw, acc => by
      show ((evalRank.go p n a j (i + 1) (k / p) (pw * a % p)
        (acc + (cond (Nat.beq ((n - i) % 2) 0) (k % p) ((p - k % p) % p)) * pw) : ℕ) : ZMod p) = _
      rw [evalRank_go p n a j, cond_beq, Finset.sum_range_succ']
      simp only [ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, pow_zero, Nat.div_one,
        add_zero, Nat.div_div_eq_div_mul, ← pow_succ', mul_one]
      simp only [show ∀ t, i + 1 + t = i + (t + 1) from fun t => by omega, mul_assoc,
        ← pow_succ']
      simp only [sign, Nat.cast_ite]
      ring

theorem eval₂_rankPoly {R : Type*} [CommSemiring R] (f : ℕ →+* R) (p n k : ℕ) (b : R) :
    (rankPoly p n k).eval₂ f b =
      (∑ t ∈ Finset.range n, f (rankCoeff p n k t) * b ^ t) + b ^ n := by
  rw [rankPoly, ofFn, eval₂_finsetSum, Finset.sum_range_succ]
  simp only [eval₂_monomial, lt_irrefl, ite_false, map_one, one_mul]
  congr 1
  exact Finset.sum_congr rfl fun t ht => by rw [ite_eq_left (Finset.mem_range.mp ht)]

theorem evalRank_cast (p n k a : ℕ) :
    ((evalRank p n k a : ℕ) : ZMod p) =
      ((rankPoly p n k).map (Nat.castRingHom (ZMod p))).eval (a : ZMod p) := by
  rw [evalRank, evalRank_go, eval_map, eval₂_rankPoly]
  simp [rankCoeff_eq]

theorem coeffsTop_go (p m : ℕ) :
    ∀ j i k acc, coeffsTop.go p m j i k acc =
      1 :: ((List.range j).reverse.map fun t => sign p m (i + t) (k / p ^ t % p)) ++ acc
  | 0, i, k, acc => rfl
  | j + 1, i, k, acc => by
      show coeffsTop.go p m j (i + 1) (k / p)
        ((cond (Nat.beq ((m - i) % 2) 0) (k % p) ((p - k % p) % p)) :: acc) = _
      have hf : (fun t => sign p m (i + 1 + t) (k / p / p ^ t % p)) =
          (fun t => sign p m (i + t) (k / p ^ t % p)) ∘ Nat.succ := by
        funext t
        simp only [Function.comp_apply, Nat.div_div_eq_div_mul, ← pow_succ',
          show i + 1 + t = i + (t + 1) by omega]
      rw [coeffsTop_go p m j, cond_beq, hf, List.range_succ_eq_map, List.reverse_cons,
        List.map_append, List.map_reverse, List.map_reverse, List.map_map]
      simp [sign]

theorem horner_range {p : ℕ} (b : (ZMod p)[X]) (f : ℕ → ℕ) :
    ∀ (m : ℕ) (v : (ZMod p)[X]),
      ((List.range m).reverse.map f).foldl (fun v (a : ℕ) => v * b + C (a : ZMod p)) v =
        v * b ^ m + ∑ i ∈ Finset.range m, C (f i : ZMod p) * b ^ i
  | 0, v => by simp
  | m + 1, v => by
      rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
        List.map_cons, List.foldl_cons, horner_range b f m, Finset.sum_range_succ]
      ring

theorem horner_coeffsTop (p m r : ℕ) (b : (ZMod p)[X]) :
    (coeffsTop p m r).foldl (fun v (a : ℕ) => v * b + C (a : ZMod p)) 0 =
      ((rankPoly p m r).map (Nat.castRingHom (ZMod p))).comp b := by
  rw [coeffsTop, coeffsTop_go, List.append_nil, List.foldl_cons, horner_range, comp, eval₂_map,
    eval₂_rankPoly]
  simp [rankCoeff_eq, add_comm]

end Minimality

end HexGFqTheory
