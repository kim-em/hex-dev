/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexVirtualSubst
public import HexRealFormulaTheory.Evaluation
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination

@[expose] public section

/-!
Real evaluation of list-form polynomials.

Every law here is unconditional: list evaluation stops at the shorter of the
point and the exponent list, so no arity or canonicity hypothesis is needed.
Arity enters only when the eliminated last coordinate is split off.
-/

namespace Hex.VirtualSubst

open Hex.RealFormula Hex.MvPoly.Kernel

/-- Real evaluation of a list polynomial at a list point. -/
noncomputable def ev (l : List ℝ) (p : ListPoly) : ℝ := RealFormula.Kernel.evalPoly l p

/-- The empty term list evaluates to `0`. -/
@[simp] theorem ev_nil (l : List ℝ) : ev l [] = 0 := rfl

/-- Evaluation of `t :: ts` is the coefficient of `t` times its monomial value, plus the evaluation
of `ts`. -/
@[simp] theorem ev_cons (l : List ℝ) (t : Term Int) (ts : ListPoly) :
    ev l (t :: ts) = (t.2 : ℝ) * evalMono l t.1 + ev l ts := rfl

/-- The kernel power `MvPoly.Kernel.pow x k` of a real is `x ^ k`. -/
theorem pow_real (x : ℝ) (k : Nat) : MvPoly.Kernel.pow x k = x ^ k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [MvPoly.Kernel.pow, ih, pow_succ]

/-- Exponent lists that `expCmp` compares as equal are equal. -/
theorem expCmp_eq {a b : List Nat} (h : expCmp a b = .eq) : a = b := by
  induction a generalizing b with
  | nil => cases b <;> simp_all
  | cons x xs ih =>
    cases b with
    | nil => simp at h
    | cons y ys =>
      simp only [expCmp_cons_cons] at h
      by_cases h1 : Nat.blt x y = true
      · simp [h1] at h
      · by_cases h2 : Nat.blt y x = true
        · simp [h1, h2] at h
        · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte] at h
          simp only [Nat.blt_eq, not_lt] at h1 h2
          rw [ih h, Nat.le_antisymm h2 h1]

/-- The monomial of the pointwise sum `addExp a b` of exponent lists evaluates to the product of the
values of the monomials `a` and `b`. -/
theorem evalMono_addExp (l : List ℝ) (a b : List Nat) :
    evalMono l (addExp a b) = evalMono l a * evalMono l b := by
  induction l generalizing a b with
  | nil => cases a <;> cases b <;> simp [evalMono]
  | cons x xs ih =>
    cases a with
    | nil => simp [evalMono]
    | cons i is =>
      cases b with
      | nil => simp [evalMono]
      | cons j js =>
        simp only [addExp_cons_cons, evalMono, ih, pow_real]
        change x ^ (i + j) * _ = _
        rw [pow_add]; ring

/-- Inserting a term into a term list adds the value of that term to the evaluation. -/
theorem ev_insert (l : List ℝ) (t : Term Int) (p : ListPoly) :
    ev l (MvPoly.Kernel.insert t p) = (t.2 : ℝ) * evalMono l t.1 + ev l p := by
  induction p with
  | nil =>
    simp only [MvPoly.Kernel.insert]
    split <;> simp_all
  | cons u us ih =>
    simp only [MvPoly.Kernel.insert]
    split
    · split <;> simp_all
    · rename_i h
      have he := expCmp_eq h
      split
      · rename_i hc
        have hc' : (t.2 : ℝ) + u.2 = 0 := by exact_mod_cast hc
        simp only [ev_cons, he]
        linear_combination (-(evalMono l u.1)) * hc'
      · simp only [ev_cons, he]; push_cast; ring
    · simp only [ev_cons, ih]; ring

/-- `ev` of `normalize p` agrees with `ev p`: normalization preserves the polynomial function. -/
theorem ev_normalize (l : List ℝ) (p : ListPoly) : ev l (normalize p) = ev l p := by
  induction p with
  | nil => rfl
  | cons t ts ih => simp [normalize, ev_insert, ih]

/-- Evaluation of the insertion sum `insertSum p q` is the sum of the evaluations. -/
theorem ev_insertSum (l : List ℝ) (p q : ListPoly) :
    ev l (insertSum p q) = ev l p + ev l q := by
  induction p with
  | nil => simp [insertSum]
  | cons t ts ih => simp only [insertSum, ev_insert, ih, ev_cons]; ring

/-- Evaluation of a merge of term lists is the sum of the evaluations, for any fuel. -/
theorem ev_merge (l : List ℝ) (fuel : Nat) (p q : ListPoly) :
    ev l (merge fuel p q) = ev l p + ev l q := by
  induction fuel generalizing p q with
  | zero =>
    cases p <;> cases q <;> simp [merge, ev_insertSum]
  | succ k ih =>
    cases p with
    | nil => simp [merge]
    | cons t ts =>
      cases q with
      | nil => simp [merge]
      | cons u us =>
        simp only [merge]
        split
        · simp only [ev_cons, ih]; ring
        · simp only [ev_cons, ih]; ring
        · rename_i h
          have he := expCmp_eq h
          split
          · rename_i hc
            have hc' : (t.2 : ℝ) + u.2 = 0 := by exact_mod_cast hc
            simp only [ev_cons, ih, he]
            linear_combination (-(evalMono l u.1)) * hc'
          · simp only [ev_cons, ih, he]; push_cast; ring

/-- Evaluation of a sum is the sum of the evaluations. -/
theorem ev_add (l : List ℝ) (p q : ListPoly) : ev l (ListPoly.add p q) = ev l p + ev l q :=
  ev_merge l _ p q

/-- If `f` acts on integer coefficients as multiplication by the real `k`, then mapping `f` over the
coefficients multiplies the evaluation by `k`. -/
theorem ev_mapCoeffs (l : List ℝ) (f : Int → Int) (k : ℝ) (hf : ∀ c, ((f c : Int) : ℝ) = k * c)
    (p : ListPoly) : ev l (mapCoeffs f p) = k * ev l p := by
  induction p with
  | nil => simp [mapCoeffs]
  | cons t ts ih =>
    simp only [mapCoeffs]
    split
    · rename_i hc
      have : k * (t.2 : ℝ) = 0 := by rw [← hf, hc]; simp
      simp only [ev_cons, ih]
      linear_combination (-(evalMono l t.1)) * this
    · simp only [ev_cons, ih, hf]; ring

/-- Evaluation of a negation is the negation of the evaluation. -/
theorem ev_neg (l : List ℝ) (p : ListPoly) : ev l (ListPoly.neg p) = -ev l p := by
  have := ev_mapCoeffs l Neg.neg (-1) (fun c => by push_cast; ring) p
  simpa [ListPoly.neg, MvPoly.Kernel.neg] using this

/-- Evaluation of a difference is the difference of the evaluations. -/
theorem ev_sub (l : List ℝ) (p q : ListPoly) : ev l (ListPoly.sub p q) = ev l p - ev l q := by
  have := ev_add l p (ListPoly.neg q)
  simp only [ListPoly.add, ListPoly.neg] at this
  have h2 := ev_neg l q
  simp only [ListPoly.neg] at h2
  simp only [ListPoly.sub, MvPoly.Kernel.sub, this, h2, sub_eq_add_neg]

/-- Evaluation of an integer scalar multiple is that multiple of the evaluation. -/
theorem ev_smul (l : List ℝ) (a : Int) (p : ListPoly) :
    ev l (ListPoly.smul a p) = a * ev l p := by
  have := ev_mapCoeffs l (fun c => a * c) a (fun c => by push_cast; ring) p
  simpa [ListPoly.smul, MvPoly.Kernel.smul] using this

/-- Multiplying a polynomial by a term multiplies its evaluation by the value of that term. -/
theorem ev_mulTerm (l : List ℝ) (t : Term Int) (p : ListPoly) :
    ev l (mulTerm t p) = (t.2 : ℝ) * evalMono l t.1 * ev l p := by
  induction p with
  | nil => simp
  | cons u us ih =>
    simp only [mulTerm_cons, ev_insert, evalMono_addExp, ih, ev_cons]
    push_cast; ring

/-- Evaluation of `sumRows ps` is the sum of the evaluations of the rows. -/
theorem ev_sumRows (l : List ℝ) (ps : List ListPoly) :
    ev l (sumRows ps) = (ps.map (ev l)).sum := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [sumRows, List.map_cons, List.sum_cons, ← ih]
    exact ev_merge l _ _ _

/-- One round of pairwise merging preserves the sum of the evaluations of the rows. -/
theorem ev_mergeRound (l : List ℝ) (ps : List ListPoly) :
    ((mergeRound ps).map (ev l)).sum = (ps.map (ev l)).sum := by
  induction ps using mergeRound.induct with
  | case1 => rfl
  | case2 p => rfl
  | case3 p q ps ih =>
    simp only [mergeRound, List.map_cons, List.sum_cons, ih]
    rw [show ev l (MvPoly.Kernel.add p q) = ev l p + ev l q from ev_merge l _ _ _]
    ring

/-- Evaluation of the balanced merge `mergeRows fuel ps` is the sum of the evaluations of the rows,
for any fuel. -/
theorem ev_mergeRows (l : List ℝ) (fuel : Nat) (ps : List ListPoly) :
    ev l (mergeRows fuel ps) = (ps.map (ev l)).sum := by
  induction fuel generalizing ps with
  | zero =>
    match ps with
    | [] => rfl
    | [p] => simp [mergeRows]
    | p :: q :: ps => simp only [mergeRows]; exact ev_sumRows l _
  | succ k ih =>
    match ps with
    | [] => rfl
    | [p] => simp [mergeRows]
    | p :: q :: ps => simp only [mergeRows]; rw [ih, ev_mergeRound]

/-- Evaluation of a product is the product of the evaluations. -/
theorem ev_mul (l : List ℝ) (p q : ListPoly) : ev l (ListPoly.mul p q) = ev l p * ev l q := by
  simp only [ListPoly.mul, MvPoly.Kernel.mul, ev_mergeRows, List.map_map]
  induction p with
  | nil => simp
  | cons t ts ih =>
    simp only [List.map_cons, List.sum_cons, Function.comp_apply, ev_mulTerm, ih, ev_cons]
    ring

/-- A monomial whose exponents are all zero evaluates to `1`. -/
theorem evalMono_zeros (l : List ℝ) (e : List Nat) (h : e.all (· == 0) = true) :
    evalMono l e = 1 := by
  induction e generalizing l with
  | nil => cases l <;> rfl
  | cons k ks ih =>
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    cases l with
    | nil => rfl
    | cons x xs => simp [evalMono, h.1, ih xs h.2, MvPoly.Kernel.pow]

/-- Every entry of `zeroExp n` is zero. -/
theorem zeroExp_all (n : Nat) : (zeroExp n).all (· == 0) = true := by
  induction n with
  | zero => rfl
  | succ n ih => simp [zeroExp, ih]

/-- The constant polynomial `ListPoly.const n c` evaluates to `c` at every point. -/
@[simp] theorem ev_const (l : List ℝ) (n : Nat) (c : Int) : ev l (ListPoly.const n c) = c := by
  unfold ListPoly.const
  split
  · simp_all
  · simp [evalMono_zeros l _ (zeroExp_all n)]

/-- If `constVal? p = some v`, then `p` evaluates to `v` at every point. -/
theorem ev_constVal {p : ListPoly} {v : Int} (h : ListPoly.constVal? p = some v)
    (l : List ℝ) : ev l p = v := by
  unfold ListPoly.constVal? at h
  split at h
  · rename_i hall
    cases h
    induction p with
    | nil => simp
    | cons t ts ih =>
      simp only [List.all_cons, Bool.and_eq_true] at hall
      simp only [ev_cons, evalMono_zeros l _ hall.1, ih hall.2, List.foldr_cons]
      push_cast; ring
  · cases h

/-- A polynomial with no terms evaluates to `0`. -/
theorem ev_isEmpty {p : ListPoly} (h : p.isEmpty = true) (l : List ℝ) : ev l p = 0 := by
  cases p <;> simp_all

/-! # Splitting off the last coordinate -/

/-- Evaluation of a monomial at `ρ ++ [x]` is the value at `ρ` of its first `ρ.length` exponents,
times `x` to the power of its exponent of coordinate `ρ.length` (zero when that entry is absent). -/
theorem evalMono_split (x : ℝ) : ∀ (ρ : List ℝ) (e : List Nat),
    evalMono (ρ ++ [x]) e = evalMono ρ (e.take ρ.length) * x ^ ListPoly.lastExp ρ.length e
  | [], [] => by simp [evalMono, ListPoly.lastExp]
  | [], k :: ks => by simp [evalMono, ListPoly.lastExp, pow_real]
  | y :: ys, [] => by simp [evalMono, ListPoly.lastExp]
  | y :: ys, k :: ks => by
    simp only [List.cons_append, evalMono, List.length_cons, List.take_succ_cons,
      evalMono_split x ys ks, ListPoly.lastExp, List.getD_cons_succ]
    ring

/-- Evaluation of the coefficient filtered at exponent `k`. -/
theorem ev_coeffRaw (ρ : List ℝ) (k : Nat) (p : ListPoly) :
    ev ρ (p.filterMap fun t => if ListPoly.lastExp ρ.length t.1 = k then
      some (t.1.take ρ.length, t.2) else none) =
    ((p.filter fun t => ListPoly.lastExp ρ.length t.1 = k).map
      fun t => (t.2 : ℝ) * evalMono ρ (t.1.take ρ.length)).sum := by
  induction p with
  | nil => simp
  | cons t ts ih =>
    by_cases h : ListPoly.lastExp ρ.length t.1 = k
    · simp [h, ih]
    · simp [h, ih]

/-- Evaluation at `ρ` of the coefficient of `x ^ k`, for `x` the coordinate `ρ.length`, is the sum
over the terms of `p` of degree `k` in `x` of the coefficient times the monomial value at `ρ` of the
remaining exponents. -/
theorem ev_coeff (ρ : List ℝ) (k : Nat) (p : ListPoly) :
    ev ρ (ListPoly.coeff ρ.length k p) =
    ((p.filter fun t => ListPoly.lastExp ρ.length t.1 = k).map
      fun t => (t.2 : ℝ) * evalMono ρ (t.1.take ρ.length)).sum := by
  rw [ListPoly.coeff, ev_normalize, ev_coeffRaw]

/-- A polynomial of degree at most two in the last coordinate. -/
theorem ev_split (ρ : List ℝ) (x : ℝ) (p : ListPoly)
    (hp : ListPoly.lastDegree ρ.length p ≤ 2) :
    ev (ρ ++ [x]) p =
      ev ρ (ListPoly.coeff ρ.length 2 p) * x ^ 2 +
      ev ρ (ListPoly.coeff ρ.length 1 p) * x + ev ρ (ListPoly.coeff ρ.length 0 p) := by
  simp only [ev_coeff]
  induction p with
  | nil => simp
  | cons t ts ih =>
    simp only [ListPoly.lastDegree, List.foldr_cons] at hp
    have h1 : ListPoly.lastExp ρ.length t.1 ≤ 2 := le_trans (le_max_left _ _) hp
    have h2 : ListPoly.lastDegree ρ.length ts ≤ 2 := le_trans (le_max_right _ _) hp
    have ih := ih h2
    simp only [ev_cons, evalMono_split, ih]
    interval_cases hk : ListPoly.lastExp ρ.length t.1 <;>
      simp [hk] <;> ring

end Hex.VirtualSubst
