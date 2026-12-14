/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexMvHensel.Prefix

@[expose] public section

/-!
Box congruences under multiplication by a power of one non-main variable, the
first-order expansion of a product of corrected factors, and top
main-variable coefficients of products.
-/

namespace Hex.MvHensel.Frame

open Hex
open Hex.MvPoly

variable {n : Nat}
  {cmp : Mono (n + 1) → Mono (n + 1) → Ordering}
  {cmp' : Mono n → Mono n → Ordering}
  [IsMonomialOrder cmp] [IsMonomialOrder cmp']

/-! # Box congruences and one non-main power -/

/-- Multiplying by `y ^ e`, for a remaining variable `y`, carries a congruence on
the box `d` to a congruence on any box `d'` that is at most `d` away from `y`
and at most `d y + e` in `y`; this is how a correction at `y`-degree `e`
enters the next Hensel step. -/
theorem boxCongr_mul_pow {i : Fin (n + 1)} {q : Nat} (y : Fin n) (e : Nat)
    {d d' : Fin n → Nat} (hd : ∀ j, j ≠ y → d' j ≤ d j) (hdy : d' y ≤ d y + e)
    {W W' : MvPoly (n + 1) Int cmp} (h : BoxCongr i d q W W') :
    BoxCongr i d' q (W * MvPoly.X (remainingVar i y) ^ e)
      (W' * MvPoly.X (remainingVar i y) ^ e) := by
  intro u hu
  rw [X_pow]
  by_cases hex : ∃ a, Mono.mul a (Mono.scale e (Mono.unit (remainingVar i y))) = u
  · obtain ⟨a, rfl⟩ := hex
    rw [coeff_mul_monomial, coeff_mul_monomial]
    apply h a
    intro j
    have hj := hu j
    rw [degreeOf_monoMul, degreeOf_scale_unit] at hj
    by_cases hjy : j = y
    · subst j
      rw [ite_eq_left rfl] at hj
      omega
    · have hne : remainingVar i j ≠ remainingVar i y := fun h' => hjy (remainingVar_inj h')
      rw [ite_eq_right hne] at hj
      have := hd j hjy
      omega
  · have hn : ∀ a, Mono.mul a (Mono.scale e (Mono.unit (remainingVar i y))) ≠ u :=
      fun a ha => hex ⟨a, ha⟩
    rw [coeff_mul_monomial_of_not _ _ _ hn, coeff_mul_monomial_of_not _ _ _ hn, Int.sub_self,
      Int.zero_emod]

/-- A multiple of `y ^ e * y ^ e` vanishes on any box whose `y`-bound is below
`2 * e`, which is why quadratic correction terms drop out of a Hensel step. -/
theorem boxCongr_mul_pow_sq {i : Fin (n + 1)} {q : Nat} (y : Fin n) (e : Nat)
    {d : Fin n → Nat} (hdy : d y < 2 * e) (W : MvPoly (n + 1) Int cmp) :
    BoxCongr i d q (W * MvPoly.X (remainingVar i y) ^ e * MvPoly.X (remainingVar i y) ^ e)
      0 := by
  intro u hu
  rw [X_pow, MvPoly.coeff_zero, Int.sub_zero]
  by_cases hex : ∃ a, Mono.mul a (Mono.scale e (Mono.unit (remainingVar i y))) = u
  · obtain ⟨a, rfl⟩ := hex
    rw [coeff_mul_monomial]
    by_cases hex' : ∃ b, Mono.mul b (Mono.scale e (Mono.unit (remainingVar i y))) = a
    · obtain ⟨b, rfl⟩ := hex'
      have hj := hu y
      rw [degreeOf_monoMul, degreeOf_monoMul, degreeOf_scale_unit, ite_eq_left rfl] at hj
      omega
    · have hn : ∀ b, Mono.mul b (Mono.scale e (Mono.unit (remainingVar i y))) ≠ a :=
        fun b hb => hex' ⟨b, hb⟩
      rw [coeff_mul_monomial_of_not _ _ _ hn, Int.zero_emod]
  · have hn : ∀ a, Mono.mul a (Mono.scale e (Mono.unit (remainingVar i y))) ≠ u :=
      fun a ha => hex ⟨a, ha⟩
    rw [coeff_mul_monomial_of_not _ _ _ hn, Int.zero_emod]

/-- First-order expansion of a product of corrected factors in a box where
the square of the correction power vanishes. -/
theorem prod_expand {i : Fin (n + 1)} {q : Nat} {d : Fin n → Nat}
    (Z : MvPoly (n + 1) Int cmp) (hZ : ∀ W, BoxCongr i d q (W * Z * Z) 0) :
    ∀ (cs rs : List (MvPoly (n + 1) Int cmp)), cs.length = rs.length →
      BoxCongr i d q (prod (List.zipWith (fun c r => c + r * Z) cs rs))
        (prod cs + dot rs (complementProducts (· * ·) 1 cs) * Z)
  | [], [], _ => by
      rw [List.zipWith_nil_left, complementProducts_nil, dot_nil_right]
      have heq : prod ([] : List (MvPoly (n + 1) Int cmp)) + 0 * Z =
          prod ([] : List (MvPoly (n + 1) Int cmp)) := by grind
      rw [heq]
      exact boxCongr_refl _ _ _ _
  | c :: cs, r :: rs, hlen => by
      rw [List.zipWith_cons_cons, prod_cons, prod_cons, complementProducts_cons, dot_cons,
        dot_map_left_mul]
      have ih := prod_expand Z hZ cs rs (by simpa using hlen)
      refine boxCongr_trans (boxCongr_mul (boxCongr_refl i d q (c + r * Z)) ih) ?_
      generalize prod cs = P
      generalize dot rs (complementProducts (· * ·) 1 cs) = S
      have heq : (c + r * Z) * (P + S * Z) =
          (c * P + (r * P + c * S) * Z) + r * S * Z * Z := by grind
      rw [heq]
      have h2 := boxCongr_add (boxCongr_refl i d q (c * P + (r * P + c * S) * Z)) (hZ (r * S))
      have h0 : c * P + (r * P + c * S) * Z + 0 = c * P + (r * P + c * S) * Z := by grind
      rw [h0] at h2
      exact h2
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

/-- The dot product `Σ_j a_j b_j` respects coefficientwise box congruence in the
left argument. -/
theorem boxCongr_dot {i : Fin (n + 1)} {q : Nat} {d : Fin n → Nat} :
    ∀ (as as' bs : List (MvPoly (n + 1) Int cmp)), as.length = as'.length →
      (∀ j, j < as.length → BoxCongr i d q (as.getD j 0) (as'.getD j 0)) →
        BoxCongr i d q (dot as bs) (dot as' bs)
  | [], [], _, _, _ => boxCongr_refl _ _ _ _
  | _ :: _, _ :: _, [], _, _ => by
      rw [dot_nil_right, dot_nil_right]
      exact boxCongr_refl _ _ _ _
  | a :: as, a' :: as', b :: bs, hlen, h => by
      rw [dot_cons, dot_cons]
      exact boxCongr_add (boxCongr_mul (by simpa using h 0 (by simp)) (boxCongr_refl _ _ _ _))
        (boxCongr_dot as as' bs (by simpa using hlen)
          (fun j hj => by simpa using h (j + 1) (by simpa using hj)))
  | [], _ :: _, _, h, _ => by simp at h
  | _ :: _, [], _, h, _ => by simp at h

/-- A box congruence on `d` restricts to every smaller box `d'`. -/
theorem boxCongr_mono {i : Fin (n + 1)} {q : Nat} {d d' : Fin n → Nat}
    (hd : ∀ j, d' j ≤ d j) {p p' : MvPoly (n + 1) Int cmp} (h : BoxCongr i d q p p') :
    BoxCongr i d' q p p' :=
  fun u hu => h u (fun j => Nat.le_trans (hu j) (hd j))

/-! # Restriction to one non-main slice -/

/-- Monomials not involving the selected variable. -/
def keepZero (j : Fin (n + 1)) (u : Mono (n + 1)) : Bool := decide (Mono.degreeOf j u = 0)

/-- Monomials not involving `x_j` are closed under products and under taking
factors, so restriction to them is multiplicative. -/
theorem keepZero_mul (j : Fin (n + 1)) (a b : Mono (n + 1)) :
    keepZero j (Mono.mul a b) = (keepZero j a && keepZero j b) := by
  unfold keepZero
  rw [degreeOf_monoMul]
  by_cases ha : Mono.degreeOf j a = 0 <;> by_cases hb : Mono.degreeOf j b = 0 <;>
    simp [ha, hb]

/-- The constant monomial does not involve `x_j`. -/
theorem keepZero_zero (j : Fin (n + 1)) : keepZero j (Mono.zero : Mono (n + 1)) = true := by
  unfold keepZero
  simp

/-- The `x_j ^ 0` coefficient slice keeps exactly the terms not involving `x_j`. -/
theorem sliceVar_zero_eq_restrictBy (j : Fin (n + 1)) (p : MvPoly (n + 1) Int cmp) :
    sliceVar j 0 p = MvPoly.restrictBy (keepZero j) p := by
  apply MvPoly.ext
  intro u
  rw [coeff_sliceVar, setDeg, MvPoly.coeff_restrictBy]
  unfold keepZero
  by_cases hu : Mono.degreeOf j u = 0
  · rw [ite_eq_left hu, ← hu, MvPoly.insertVar_removeVar, hu]
    simp
  · rw [ite_eq_right hu]
    simp [hu]

/-- Restriction to a set of monomials is idempotent. -/
theorem restrictBy_idem (keep : Mono (n + 1) → Bool) (p : MvPoly (n + 1) Int cmp) :
    MvPoly.restrictBy keep (MvPoly.restrictBy keep p) = MvPoly.restrictBy keep p :=
  restrictBy_eq_self (supp_restrictBy keep p)

/-! # Top coefficients in the main variable -/

/-- The coefficient of `x_i ^ e`, as a polynomial in the remaining variables. -/
def topAt (i : Fin (n + 1)) (cmp' : Mono n → Mono n → Ordering) [IsMonomialOrder cmp']
    (e : Nat) (p : MvPoly (n + 1) Int cmp) : MvPoly n Int cmp' :=
  (MvPoly.toUnivariate i cmp' p).coeff e

/-- The coefficient of `m` in `topAt i cmp' e p` is the coefficient of
`x_i ^ e * m` in `p`. -/
theorem coeff_topAt (i : Fin (n + 1)) (e : Nat) (p : MvPoly (n + 1) Int cmp) (m : Mono n) :
    MvPoly.coeff m (topAt i cmp' e p) = MvPoly.coeff (MvPoly.insertVar i e m) p := by
  unfold topAt
  rw [MvPoly.toUnivariate_coeff]

/-- The leading coefficient in `x_i` is the coefficient of `x_i ^ d`, where `d` is
the degree of `p` in `x_i`. -/
theorem lcIn_eq_topAt (i : Fin (n + 1)) (p : MvPoly (n + 1) Int cmp) :
    lcIn i cmp' p = topAt i cmp' (MvPoly.degreeOf i p) p := by
  unfold lcIn topAt
  rw [toUnivariate_coeff_degree]

/-- If `p` and `q` have degree at most `a` and `b` in `x_i`, the coefficient of
`x_i ^ (a + b)` in `p * q` is the product of the coefficients of `x_i ^ a` and
`x_i ^ b`. -/
theorem topAt_mul (i : Fin (n + 1)) {a b : Nat} {p q : MvPoly (n + 1) Int cmp}
    (hp : MvPoly.degreeOf i p ≤ a) (hq : MvPoly.degreeOf i q ≤ b) :
    topAt i cmp' (a + b) (p * q) = topAt i cmp' a p * topAt i cmp' b q := by
  unfold topAt
  rw [toUnivariate_mul]
  generalize hP : MvPoly.toUnivariate i cmp' p = P
  generalize hQ : MvPoly.toUnivariate i cmp' q = Q
  have hPs : P.size ≤ a + 1 := by
    rw [← hP]
    exact Nat.le_trans (toUnivariate_size_le_degree i cmp' p) (by omega)
  have hQs : Q.size ≤ b + 1 := by
    rw [← hQ]
    exact Nat.le_trans (toUnivariate_size_le_degree i cmp' q) (by omega)
  have hmul := DensePoly.size_mul_le P Q
  by_cases hPa : P.size = a + 1
  · by_cases hQb : Q.size = b + 1
    · have htop := DensePoly.coeff_mul_top P Q (by omega) (by omega)
      rw [hPa, hQb] at htop
      simpa using htop
    · rw [DensePoly.coeff_eq_zero_of_size_le Q (i := b) (by omega),
        DensePoly.coeff_eq_zero_of_size_le (P * Q) (by omega)]
      show (0 : MvPoly n Int cmp') = _ * 0
      grind
  · rw [DensePoly.coeff_eq_zero_of_size_le P (i := a) (by omega),
      DensePoly.coeff_eq_zero_of_size_le (P * Q) (by omega)]
    show (0 : MvPoly n Int cmp') = 0 * _
    grind

/-- The coefficient of `x_i ^ 0` in `1` is `1`. -/
theorem topAt_one (i : Fin (n + 1)) :
    topAt i cmp' 0 (1 : MvPoly (n + 1) Int cmp) = 1 := by
  apply MvPoly.ext
  intro m
  rw [coeff_topAt, MvPoly.coeff_one, MvPoly.coeff_one]
  by_cases hm : m = Mono.zero
  · subst m
    rw [ite_eq_left insertVar_zero_zero, ite_eq_left rfl]
  · rw [ite_eq_right hm, ite_eq_right]
    intro h
    apply hm
    have := congrArg (MvPoly.removeVar i) h
    rw [MvPoly.removeVar_insertVar] at this
    rw [this]
    apply mono_ext
    intro j
    rw [degreeOf_removeVar, degreeOf_zero, degreeOf_zero]

/-- The polynomial `1` has degree `0` in every variable. -/
theorem degreeOf_one (j : Fin (n + 1)) :
    MvPoly.degreeOf j (1 : MvPoly (n + 1) Int cmp) = 0 := by
  apply Nat.le_zero.mp
  apply degreeOf_le
  intro u hu
  rw [MvPoly.coeff_one] at hu
  by_cases h : u = Mono.zero
  · subst u
    exact Nat.le_of_eq (degreeOf_zero _)
  · rw [ite_eq_right h] at hu
    exact absurd rfl hu

/-- The degree in `x_i` of a product is at most the sum of the degrees of the
factors. -/
theorem degreeOf_prod_le (i : Fin (n + 1)) :
    ∀ (cs : List (MvPoly (n + 1) Int cmp)),
      MvPoly.degreeOf i (prod cs) ≤ (cs.map (MvPoly.degreeOf i)).sum
  | [] => by
      rw [prod_nil, degreeOf_one]
      exact Nat.le_refl _
  | c :: cs => by
      rw [prod_cons, List.map_cons, List.sum_cons]
      exact Nat.le_trans (degreeOf_mul_le i c (prod cs))
        (Nat.add_le_add_left (degreeOf_prod_le i cs) _)

/-- The coefficient of `x_i ^ D` in a product, where `D` is the sum of the factor
degrees in `x_i`, is the product of the leading coefficients in `x_i`; this
ties the leading coefficient of a product to the imposed factor leading
coefficients. -/
theorem topAt_prod (i : Fin (n + 1)) :
    ∀ (cs : List (MvPoly (n + 1) Int cmp)),
      topAt i cmp' (cs.map (MvPoly.degreeOf i)).sum (prod cs) =
        prod (cs.map (lcIn i cmp'))
  | [] => topAt_one i
  | c :: cs => by
      rw [prod_cons, List.map_cons, List.sum_cons, topAt_mul i (Nat.le_refl _)
        (degreeOf_prod_le i cs), topAt_prod i cs, List.map_cons, prod_cons, lcIn_eq_topAt]

/-- For each factor, its degree in `x_i` plus the degree of the complementary
product of the other factors is at most the sum of all factor degrees. -/
theorem comp_degree (i : Fin (n + 1)) :
    ∀ (xs : List (MvPoly (n + 1) Int cmp)) (j : Nat), j < xs.length →
      MvPoly.degreeOf i ((complementProducts (· * ·) 1 xs).getD j 0) +
          MvPoly.degreeOf i (xs.getD j 0) ≤ (xs.map (MvPoly.degreeOf i)).sum
  | [], j, hj => absurd hj (Nat.not_lt_zero j)
  | x :: xs, 0, _ => by
      rw [complementProducts_cons, List.getD_cons_zero, List.getD_cons_zero, List.map_cons,
        List.sum_cons]
      have := degreeOf_prod_le i xs
      omega
  | x :: xs, j + 1, hj => by
      have hj' : j < xs.length := by simpa using hj
      rw [complementProducts_cons, List.getD_cons_succ, List.getD_cons_succ, List.map_cons,
        List.sum_cons, getD_map_of_lt _ _ _ (by rw [length_complementProducts]; exact hj')]
      have h1 := degreeOf_mul_le i x ((complementProducts (· * ·) 1 xs).getD j 0)
      have h2 := comp_degree i xs j hj'
      omega

/-! # Integer polynomial products -/

/-- The executable product `zMul` is multiplication of integer polynomials. -/
theorem zMul_fun : zMul = (· * · : ZPoly → ZPoly → ZPoly) :=
  funext fun f => funext fun g => zMul_eq f g

/-- The executable complementary products `complements` agree with
`complementProducts` for polynomial multiplication. -/
theorem complements_eq (Fs : List ZPoly) :
    complements Fs = complementProducts (· * ·) 1 Fs := by
  unfold complements
  rw [zMul_fun]

/-- A nonzero integer polynomial has a nonzero leading coefficient. -/
theorem leadingCoeff_ne_zero_of_size {F : ZPoly} (hF : F.size ≠ 0) :
    F.leadingCoeff ≠ 0 := by
  rw [DensePoly.leadingCoeff_eq_coeff_last F (Nat.pos_of_ne_zero hF)]
  exact DensePoly.coeff_last_ne_zero_of_pos_size F (Nat.pos_of_ne_zero hF)

/-- A product of nonzero integer polynomials has degree the sum of the factor
degrees and a nonzero leading coefficient. -/
theorem size_prod :
    ∀ (Fs : List ZPoly), (∀ F ∈ Fs, F.size ≠ 0) →
      (prod Fs).size = (Fs.map DensePoly.natDegree).sum + 1 ∧
        (prod Fs).leadingCoeff ≠ 0
  | [], _ => by
      rw [prod_nil]
      exact ⟨DensePoly.size_one (by decide), by rw [DensePoly.leadingCoeff_one]; decide⟩
  | F :: Fs, h => by
      have hF := h F (List.mem_cons_self ..)
      obtain ⟨ihs, ihl⟩ := size_prod Fs (fun G hG => h G (List.mem_cons_of_mem _ hG))
      have hlc : F.leadingCoeff * (prod Fs).leadingCoeff ≠ 0 :=
        Int.mul_ne_zero (leadingCoeff_ne_zero_of_size hF) ihl
      rw [prod_cons, List.map_cons, List.sum_cons]
      refine ⟨?_, ?_⟩
      · rw [DensePoly.size_mul_of_top_ne F (prod Fs) (Nat.pos_of_ne_zero hF) (by omega) hlc,
          ihs, DensePoly.natDegree_eq_size_sub_one]
        omega
      · rw [DensePoly.leadingCoeff_mul F (prod Fs) (Nat.pos_of_ne_zero hF) (by omega) hlc]
        exact hlc

/-- The degree of a product of nonzero integer polynomials is the sum of the
factor degrees. -/
theorem natDegree_prod (Fs : List ZPoly) (h : ∀ F ∈ Fs, F.size ≠ 0) :
    (prod Fs).natDegree = (Fs.map DensePoly.natDegree).sum := by
  rw [DensePoly.natDegree_eq_size_sub_one, (size_prod Fs h).1]
  omega

/-! # Translation is multiplicative -/

section ShiftMul

variable {k : Nat} {order : Mono k → Mono k → Ordering} [IsMonomialOrder order]

/-- Translation of all variables is multiplicative over a nonempty product. -/
theorem shiftAll_prod (a : Fin k → Int) :
    ∀ (L : MvPoly k Int order) (Ls : List (MvPoly k Int order)),
      shiftAll a (prod (L :: Ls)) = prod ((L :: Ls).map (shiftAll a))
  | L, [] => by
      rw [prod_cons, prod_nil, List.map_cons, List.map_nil, prod_cons, prod_nil]
      have h1 : L * 1 = L := by grind
      have h2 : shiftAll a L * 1 = shiftAll a L := by grind
      rw [h1, h2]
  | L, M :: Ms => by
      rw [prod_cons, shiftAll_mul, shiftAll_prod a M Ms]
      simp only [List.map_cons]
      conv => rhs; rw [prod_cons]

/-- Monomials using only the first `c` variables. -/
def keepPrefix (c : Nat) (u : Mono k) : Bool :=
  decide (∀ j : Fin k, c ≤ j.val → Mono.degreeOf j u = 0)

/-- Monomials using only the first `c` variables are closed under products and
under taking factors, so restriction to them is multiplicative. -/
theorem keepPrefix_mul (c : Nat) (a b : Mono k) :
    keepPrefix c (Mono.mul a b) = (keepPrefix c a && keepPrefix c b) := by
  unfold keepPrefix
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · intro h
    refine ⟨fun j hj => ?_, fun j hj => ?_⟩ <;>
    · have := h j hj
      rw [degreeOf_monoMul] at this
      omega
  · rintro ⟨ha, hb⟩ j hj
    rw [degreeOf_monoMul, ha j hj, hb j hj]

/-- `prefixVars c` is restriction to the monomials using only the first `c`
variables. -/
theorem prefixVars_eq_restrictBy (c : Nat) (p : MvPoly k Int order) :
    prefixVars c p = MvPoly.restrictBy (keepPrefix c) p := rfl

/-- Setting every variable after the first `c` to zero is multiplicative over
products. -/
theorem prefixVars_prod (c : Nat) (Ls : List (MvPoly k Int order)) :
    prefixVars c (prod Ls) = prod (Ls.map (prefixVars c)) := by
  rw [prefixVars_eq_restrictBy]
  exact prod_map _ (restrictBy_mul _ (keepPrefix_mul c)) (restrictBy_one _ (by
    unfold keepPrefix
    simp [degreeOf_zero])) Ls

/-- Setting later variables to zero does not change the constant term. -/
theorem coeff_zero_prefixVars (c : Nat) (p : MvPoly k Int order) :
    MvPoly.coeff Mono.zero (prefixVars c p) = MvPoly.coeff Mono.zero p := by
  unfold prefixVars
  rw [MvPoly.coeff_restrictBy]
  simp [degreeOf_zero]

end ShiftMul

end Hex.MvHensel.Frame
