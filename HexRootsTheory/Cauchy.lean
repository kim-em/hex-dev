/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexRootsTheory.Geometry
public import HexRootsTheory.MahlerPrec
public import Mathlib.Analysis.Polynomial.CauchyBound

public section

/-!
# Coverage by the initial root-bound square

The executable integer ceiling and base-two ceiling are related to Mathlib's
Cauchy root bound, and the executable Fujiwara test to the Fujiwara-type bound
`‖z‖ < 2R` proved here. Consequently the singleton component used to start the
driver, sized by the smaller exponent, contains every complex root.
-/

open Polynomial Finset

namespace HexRootsTheory

noncomputable section

private theorem le_foldl_max_init (l : List Int) (init : Nat) :
    init ≤ l.foldl (fun acc a => max acc a.natAbs) init := by
  induction l generalizing init with
  | nil => simp
  | cons a l ih =>
      simp only [List.foldl_cons]
      exact (Nat.le_max_left _ _).trans (ih _)

private theorem le_foldl_max_of_mem (l : List Int) (init : Nat) {a : Int}
    (ha : a ∈ l) :
    a.natAbs ≤ l.foldl (fun acc b => max acc b.natAbs) init := by
  induction l generalizing init with
  | nil => simp at ha
  | cons b l ih =>
      simp only [List.foldl_cons]
      rw [List.mem_cons] at ha
      rcases ha with rfl | ha
      · exact (Nat.le_max_right _ _).trans (le_foldl_max_init l _)
      · exact ih _ ha

/-- Every non-leading coefficient is bounded by the exact maximum used in
`cauchyExp`. -/
private theorem coeff_le_cauchyMax (p : Hex.ZPoly) {i : Nat} (hi : i < p.size - 1) :
    (p.coeff i).natAbs ≤
      (p.toArray.extract 0 (p.size - 1)).foldl
        (init := 0) fun acc a => max acc a.natAbs := by
  let a := p.toArray.extract 0 (p.size - 1)
  have hia : i < a.size := by
    simp only [a, Array.size_extract, Hex.DensePoly.toArray_size]
    omega
  have hget : a[i] = p.coeff i := by
    simp only [a, Array.getElem_extract]
    simp only [zero_add]
    rw [Array.getElem_eq_getD (0 : Int)]
    exact Hex.DensePoly.toArray_getD p i
  have hmem : p.coeff i ∈ a.toList := by
    rw [← hget]
    exact Array.getElem_mem_toList hia
  change (p.coeff i).natAbs ≤ a.foldl (fun acc b => max acc b.natAbs) 0
  rw [← Array.foldl_toList]
  exact le_foldl_max_of_mem a.toList 0 hmem

/-- The Mathlib Cauchy bound is no larger than the power of two selected by
the executable integer calculation. -/
theorem cauchyBound_le_two_pow (p : Hex.ZPoly) (h : 0 < p.natDegree) :
    (Polynomial.cauchyBound (toPolyℂ p) : ℝ) ≤ (2 : ℝ) ^ Hex.cauchyExp p := by
  have hsize : 0 < p.size := by
    by_contra hp
    have hp0 : p.size = 0 := Nat.eq_zero_of_not_pos hp
    simp [Hex.DensePoly.natDegree, Hex.DensePoly.degree?, hp0] at h
  have hdegree : p.natDegree = p.size - 1 :=
    Hex.DensePoly.natDegree_eq_size_sub_one p
  let L := p.leadingCoeff.natAbs
  let M := (p.toArray.extract 0 (p.size - 1)).foldl
    (init := 0) fun acc a => max acc a.natAbs
  let Q := (L + M + L - 1) / L
  have hlead : p.leadingCoeff ≠ 0 := by
    rw [Hex.DensePoly.leadingCoeff_eq_coeff_last p hsize]
    exact Hex.DensePoly.coeff_last_ne_zero_of_pos_size p hsize
  have hL : 0 < L := Int.natAbs_pos.mpr hlead
  have hsup : (Finset.range (toPolyℂ p).natDegree).sup
      (fun i => ‖(toPolyℂ p).coeff i‖₊) ≤ (M : NNReal) := by
    apply Finset.sup_le
    intro i hi
    rw [Finset.mem_range, natDegree_toPolyℂ, hdegree] at hi
    rw [coeff_toPolyℂ, Complex.nnnorm_intCast]
    rw [← NNReal.natCast_natAbs]
    exact_mod_cast coeff_le_cauchyMax p hi
  have hceil : L + M ≤ L * Q := by
    change L + M ≤ L * ((L + M) ⌈/⌉ L)
    exact le_smul_ceilDiv hL
  have hratio : (M : ℝ) / L + 1 ≤ (Q : ℝ) := by
    have hLreal : (0 : ℝ) < L := by exact_mod_cast hL
    rw [div_add_one hLreal.ne']
    apply (div_le_iff₀ hLreal).mpr
    exact_mod_cast (show M + L ≤ Q * L by simpa [Nat.add_comm, Nat.mul_comm] using hceil)
  have hQ : (Q : ℝ) ≤ (2 : ℝ) ^ Hex.ceilLog2 Q := by
    exact_mod_cast le_two_pow_ceilLog2 Q
  calc
    (Polynomial.cauchyBound (toPolyℂ p) : ℝ) =
        (((Finset.range (toPolyℂ p).natDegree).sup
          (fun i => ‖(toPolyℂ p).coeff i‖₊) : NNReal) : ℝ) /
            ‖(toPolyℂ p).leadingCoeff‖₊ + 1 := by
      rfl
    _ ≤ (M : ℝ) / L + 1 := by
      have hleadnorm : (‖(toPolyℂ p).leadingCoeff‖₊ : ℝ) = L := by
        have hleadnormNN : ‖(toPolyℂ p).leadingCoeff‖₊ = (L : NNReal) := by
          rw [Polynomial.leadingCoeff, natDegree_toPolyℂ, hdegree, coeff_toPolyℂ,
            Complex.nnnorm_intCast, ← NNReal.natCast_natAbs,
            ← Hex.DensePoly.leadingCoeff_eq_coeff_last p hsize]
        exact congrArg ((↑) : NNReal → ℝ) hleadnormNN
      rw [hleadnorm]
      gcongr
      exact_mod_cast hsup
    _ ≤ (Q : ℝ) := hratio
    _ ≤ (2 : ℝ) ^ Hex.ceilLog2 Q := hQ
    _ = (2 : ℝ) ^ Hex.cauchyExp p := by
      simp only [Hex.cauchyExp, L, M, Q, ite_eq_right (Nat.ne_of_gt hL)]

private theorem sum_half_pow_succ (n : Nat) :
    ∑ j ∈ range n, (1 / 2 : ℝ) ^ (j + 1) = 1 - (1 / 2 : ℝ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      ring

private theorem sum_half_pow_sub_lt_one (n : Nat) :
    ∑ i ∈ range n, (1 / 2 : ℝ) ^ (n - i) < 1 := by
  have hreflect := Finset.sum_range_reflect (fun j => (1 / 2 : ℝ) ^ (j + 1)) n
  have hrw : ∑ i ∈ range n, (1 / 2 : ℝ) ^ (n - i) =
      ∑ j ∈ range n, (fun j => (1 / 2 : ℝ) ^ (j + 1)) (n - 1 - j) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_range] at hi
    congr 1
    omega
  rw [hrw, hreflect, sum_half_pow_succ]
  have : (0 : ℝ) < (1 / 2) ^ n := by positivity
  linarith

/-- Fujiwara-type root bound: if `|aᵢ| ≤ |aₙ|·R^{n−i}` for every `i < n` and
`R > 0`, every complex root satisfies `‖z‖ < 2R`. -/
theorem norm_lt_of_fujiwara (p : Hex.ZPoly) (h : 0 < p.natDegree) {R : ℝ}
    (hR : 0 < R)
    (hcoeff : ∀ i < p.natDegree, ((p.coeff i).natAbs : ℝ) ≤
      (p.leadingCoeff.natAbs : ℝ) * R ^ (p.natDegree - i))
    {z : ℂ} (hz : (toPolyℂ p).IsRoot z) : ‖z‖ < 2 * R := by
  by_contra hge
  push_neg at hge
  have hdegree : p.natDegree = p.size - 1 :=
    Hex.DensePoly.natDegree_eq_size_sub_one p
  have hsize : 0 < p.size := by omega
  set n := p.natDegree with hn
  have hlead : p.leadingCoeff ≠ 0 := by
    rw [Hex.DensePoly.leadingCoeff_eq_coeff_last p hsize]
    exact Hex.DensePoly.coeff_last_ne_zero_of_pos_size p hsize
  have hleadCoeff : p.coeff n = p.leadingCoeff := by
    rw [Hex.DensePoly.leadingCoeff_eq_coeff_last p hsize]
    congr 1
  set L : ℝ := (p.leadingCoeff.natAbs : ℝ) with hL
  have hLpos : 0 < L := by
    rw [hL]
    exact_mod_cast Int.natAbs_pos.mpr hlead
  have hzpos : 0 < ‖z‖ := by linarith
  have hnorm : ∀ i : Nat, ‖((p.coeff i : Int) : ℂ)‖ = ((p.coeff i).natAbs : ℝ) := by
    intro i
    rw [Complex.norm_intCast, Nat.cast_natAbs, Int.cast_abs]
  have heval := hz.eq_zero
  rw [Polynomial.eval_eq_sum_range, natDegree_toPolyℂ, ← hn,
    Finset.sum_range_succ] at heval
  simp only [coeff_toPolyℂ] at heval
  have hlast : ‖((p.coeff n : Int) : ℂ) * z ^ n‖ = L * ‖z‖ ^ n := by
    rw [norm_mul, hnorm, norm_pow, hleadCoeff]
  have hrest : ‖∑ i ∈ range n, ((p.coeff i : Int) : ℂ) * z ^ i‖ ≤
      ∑ i ∈ range n, L * ‖z‖ ^ n * (1 / 2 : ℝ) ^ (n - i) := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
    intro i hi
    rw [Finset.mem_range] at hi
    rw [norm_mul, hnorm, norm_pow]
    have hRi : R ^ (n - i) ≤ (‖z‖ / 2) ^ (n - i) :=
      pow_le_pow_left₀ hR.le (by linarith) _
    have hsplit : ‖z‖ ^ n = ‖z‖ ^ (n - i) * ‖z‖ ^ i := by
      rw [← pow_add]
      congr 1
      omega
    calc ((p.coeff i).natAbs : ℝ) * ‖z‖ ^ i
        ≤ L * R ^ (n - i) * ‖z‖ ^ i := by
          gcongr
          exact hcoeff i hi
      _ ≤ L * (‖z‖ / 2) ^ (n - i) * ‖z‖ ^ i := by gcongr
      _ = L * ‖z‖ ^ n * (1 / 2 : ℝ) ^ (n - i) := by
          rw [hsplit, div_pow, one_div_pow]
          field_simp
  have hsum : ∑ i ∈ range n, L * ‖z‖ ^ n * (1 / 2 : ℝ) ^ (n - i) < L * ‖z‖ ^ n := by
    rw [← Finset.mul_sum]
    have hpos : 0 < L * ‖z‖ ^ n := by positivity
    calc L * ‖z‖ ^ n * ∑ i ∈ range n, (1 / 2 : ℝ) ^ (n - i)
        < L * ‖z‖ ^ n * 1 := mul_lt_mul_of_pos_left (sum_half_pow_sub_lt_one n) hpos
      _ = L * ‖z‖ ^ n := mul_one _
  have heq : ((p.coeff n : Int) : ℂ) * z ^ n =
      -∑ i ∈ range n, ((p.coeff i : Int) : ℂ) * z ^ i := by
    linear_combination heval
  have := congrArg norm heq
  rw [norm_neg, hlast] at this
  linarith

/-- A passing executable Fujiwara test bounds every root by `2^{t+1}`. -/
theorem norm_lt_of_fujiwaraOk (p : Hex.ZPoly) (h : 0 < p.natDegree) {t : Nat}
    (ht : Hex.fujiwaraOk p t = true) {z : ℂ} (hz : (toPolyℂ p).IsRoot z) :
    ‖z‖ < (2 : ℝ) ^ (t + 1) := by
  have hbound := norm_lt_of_fujiwara p h (R := (2 : ℝ) ^ t) (by positivity) (by
    intro i hi
    simp only [Hex.fujiwaraOk, List.all_eq_true, List.mem_range, decide_eq_true_eq] at ht
    have hnat := ht i hi
    rw [← pow_mul, mul_comm t]
    exact_mod_cast hnat) hz
  rw [pow_succ]
  linarith

/-- Every root lies strictly inside the executable root-bound radius. -/
theorem norm_lt_two_pow_rootBoundExp (p : Hex.ZPoly) (h : 0 < p.natDegree)
    {z : ℂ} (hz : (toPolyℂ p).IsRoot z) :
    ‖z‖ < (2 : ℝ) ^ Hex.rootBoundExp p := by
  have hp : toPolyℂ p ≠ 0 := by
    intro hp0
    have hnat : (toPolyℂ p).natDegree = p.natDegree := natDegree_toPolyℂ p
    rw [hp0, Polynomial.natDegree_zero] at hnat
    omega
  have hcauchy : ‖z‖ < (2 : ℝ) ^ Hex.cauchyExp p :=
    (show ‖z‖ < (Polynomial.cauchyBound (toPolyℂ p) : ℝ) by
      exact_mod_cast hz.norm_lt_cauchyBound hp).trans_le (cauchyBound_le_two_pow p h)
  have hfujiwara : ‖z‖ < (2 : ℝ) ^ Hex.fujiwaraExp p := by
    unfold Hex.fujiwaraExp; dsimp only
    split
    · rename_i hok
      exact norm_lt_of_fujiwaraOk p h (Bool.and_eq_true_iff.mp hok).2 hz
    · exact hcauchy
  unfold Hex.rootBoundExp
  rcases Nat.le_total (Hex.cauchyExp p) (Hex.fujiwaraExp p) with hle | hle
  · rw [Nat.min_eq_left hle]
    exact hcauchy
  · rw [Nat.min_eq_right hle]
    exact hfujiwara

/-- Every root of the complex cast lies in the closed square stored in the
executable initial component. -/
theorem isRoot_mem_cauchySquare (p : Hex.ZPoly) (h : 0 < p.natDegree)
    {z : ℂ} (hz : (toPolyℂ p).IsRoot z) :
    z ∈ DyadicSquare.closedSquare
      ⟨0, 0, -(Hex.rootBoundExp p : Int)⟩ := by
  have hnorm : ‖z‖ < (2 : ℝ) ^ Hex.rootBoundExp p :=
    norm_lt_two_pow_rootBoundExp p h hz
  change supNorm
      (z - DyadicSquare.center ⟨0, 0, -(Hex.rootBoundExp p : Int)⟩) ≤
    DyadicSquare.halfWidth ⟨0, 0, -(Hex.rootBoundExp p : Int)⟩
  have hcenter : DyadicSquare.center
      ⟨0, 0, -(Hex.rootBoundExp p : Int)⟩ = 0 := by
    apply Complex.ext <;>
      simp [DyadicSquare.center, Hex.DyadicSquare.center, GaussDyadic.toComplex]
  rw [hcenter, sub_zero]
  calc
    supNorm z ≤ ‖z‖ := max_le (Complex.abs_re_le_norm z) (Complex.abs_im_le_norm z)
    _ ≤ (2 : ℝ) ^ Hex.rootBoundExp p := hnorm.le
    _ = DyadicSquare.halfWidth ⟨0, 0, -(Hex.rootBoundExp p : Int)⟩ := by
      rw [DyadicSquare.halfWidth_eq]
      simp

/-- Component-level form of Cauchy coverage: every root occurs in the union
of the squares returned by `Component.cauchy`. -/
theorem exists_mem_component_cauchy (p : Hex.ZPoly) (h : 0 < p.natDegree)
    {z : ℂ} (hz : (toPolyℂ p).IsRoot z) :
    ∃ s ∈ (Hex.Component.cauchy p h).squares.toList,
      z ∈ DyadicSquare.closedSquare s := by
  refine ⟨⟨0, 0, -(Hex.rootBoundExp p : Int)⟩, ?_, isRoot_mem_cauchySquare p h hz⟩
  simp [Hex.Component.cauchy]

end

end HexRootsTheory
