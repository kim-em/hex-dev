/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexVirtualSubstTheory.Formula
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.List.GetD

@[expose] public section

/-!
Exchanging two coordinates of a formula is evaluation at the point with the
same two entries exchanged.
-/

namespace Hex.VirtualSubst

open Hex.RealFormula Hex.MvPoly.Kernel

variable {α : Type}

/-- Exchanging two entries preserves the length of a list. -/
theorem length_swapList (d : α) (j k : Nat) (l : List α) :
    (swapList d j k l).length = l.length := by
  simp [swapList]

/-- Entry `i` of `swapList d j k l` is entry `swapIndex j k i` of `l`, for `i` within the list. -/
theorem getD_swapList {d : α} {j k i : Nat} {l : List α} (hi : i < l.length) :
    (swapList d j k l).getD i d = l.getD (swapIndex j k i) d := by
  simp only [swapList, swapIndex, List.getD_eq_getElem?_getD, List.getElem?_set, List.length_set]
  by_cases h1 : i = j <;> by_cases h2 : i = k <;> subst_vars <;> simp_all <;> split_ifs <;> simp_all

/-- The exchange of positions `j` and `k` maps `{0, …, n - 1}` into itself when `j, k < n`. -/
theorem swapIndex_lt {j k i n : Nat} (hj : j < n) (hk : k < n) (hi : i < n) :
    swapIndex j k i < n := by
  unfold swapIndex; split_ifs <;> omega

/-- The exchange of positions `j` and `k` is an involution. -/
theorem swapIndex_swapIndex (j k i : Nat) : swapIndex j k (swapIndex j k i) = i := by
  unfold swapIndex; split_ifs <;> omega

/-- Two lists of equal length that agree entrywise under `getD` with default `d` are equal. -/
theorem ext_getD {d : α} {l l' : List α} (h : l.length = l'.length)
    (h' : ∀ i < l.length, l.getD i d = l'.getD i d) : l = l' := by
  apply List.ext_getElem h
  intro i h1 h2
  rw [← List.getD_eq_getElem _ d h1, ← List.getD_eq_getElem _ d h2, h' i h1]

/-- Exchanging entries `j` and `k` twice returns the original list, when both positions are in
range. -/
theorem swapList_swapList {d : α} {j k : Nat} {l : List α} (hj : j < l.length)
    (hk : k < l.length) : swapList d j k (swapList d j k l) = l := by
  apply ext_getD (d := d) (by simp [length_swapList])
  intro i hi
  rw [length_swapList, length_swapList] at hi
  rw [getD_swapList (by rw [length_swapList]; exact hi),
    getD_swapList (swapIndex_lt hj hk hi), swapIndex_swapIndex]

/-- Exchanging two entries that both lie past a prefix `A` exchanges them in the suffix, at
positions shifted by `A.length`. -/
theorem swapList_append {d : α} {j k : Nat} (A w : List α) (hj : A.length ≤ j)
    (hk : A.length ≤ k) :
    swapList d j k (A ++ w) = A ++ swapList d (j - A.length) (k - A.length) w := by
  apply ext_getD (d := d) (by simp [length_swapList])
  intro i hi
  rw [length_swapList] at hi
  rw [getD_swapList hi]
  by_cases hiA : i < A.length
  · have : swapIndex j k i = i := by unfold swapIndex; split_ifs <;> omega
    rw [this, List.getD_append _ _ _ _ hiA, List.getD_append _ _ _ _ hiA]
  · have hs : swapIndex j k i = A.length + swapIndex (j - A.length) (k - A.length) (i - A.length) := by
      unfold swapIndex; split_ifs <;> omega
    have hiw : i - A.length < w.length := by simp at hi; omega
    rw [hs, List.getD_append_right _ _ _ _ (by omega), List.getD_append_right _ _ _ _ (by omega),
      getD_swapList hiw]
    congr 1; omega

/-- When `e.length = l.length`, the monomial with exponent list `e` evaluated at `l` is the
product `∏ i, l[i] ^ e[i]` over the coordinates. -/
theorem evalMono_eq_prod : ∀ (l : List ℝ) (e : List Nat), e.length = l.length →
    evalMono l e = ∏ i ∈ Finset.range l.length, l.getD i 0 ^ e.getD i 0
  | [], [], _ => by simp [evalMono]
  | x :: xs, k :: ks, h => by
    rw [List.length_cons, Finset.prod_range_succ']
    simp only [evalMono, pow_real, List.getD_cons_zero, List.getD_cons_succ]
    rw [evalMono_eq_prod xs ks (by simpa using h), mul_comm]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

/-- When `e.length = l.length` and `j, k < l.length`, exchanging exponents `j` and `k` of a
monomial is evaluation at the point with coordinates `j` and `k` exchanged. -/
theorem evalMono_swap {j k : Nat} {l : List ℝ} {e : List Nat} (he : e.length = l.length)
    (hj : j < l.length) (hk : k < l.length) :
    evalMono l (swapList 0 j k e) = evalMono (swapList 0 j k l) e := by
  rw [evalMono_eq_prod l _ (by rw [length_swapList, he]),
    evalMono_eq_prod _ e (by rw [length_swapList, he]), length_swapList]
  refine Finset.prod_nbij' (swapIndex j k) (swapIndex j k) ?_ ?_ ?_ ?_ ?_
  · intro a ha; simp only [Finset.mem_range] at ha ⊢; exact swapIndex_lt hj hk ha
  · intro a ha; simp only [Finset.mem_range] at ha ⊢; exact swapIndex_lt hj hk ha
  · intro a _; exact swapIndex_swapIndex j k a
  · intro a _; exact swapIndex_swapIndex j k a
  · intro a ha
    simp only [Finset.mem_range] at ha
    have hs := swapIndex_lt hj hk ha
    rw [getD_swapList (by rw [he]; exact ha), getD_swapList hs, swapIndex_swapIndex]

/-- For `j, k < l.length`, exchanging coordinates `j` and `k` of a polynomial whose exponent lists
have the length of `l` is evaluation at `l` with those coordinates exchanged. -/
theorem ev_swap {j k : Nat} {l : List ℝ} (hj : j < l.length) (hk : k < l.length) :
    ∀ p : ListPoly, (∀ t ∈ p, t.1.length = l.length) →
      ev l (ListPoly.swap j k p) = ev (swapList 0 j k l) p
  | [], _ => by simp [ListPoly.swap]
  | t :: ts, h => by
    simp only [ListPoly.swap, List.map_cons, ev_cons] at *
    rw [evalMono_swap (h t (List.mem_cons_self ..)) hj hk,
      ← ev_swap hj hk ts fun u hu => h u (List.mem_cons_of_mem _ hu), ListPoly.swap]

/-- For `j, k < l.length`, exchanging coordinates `j` and `k` of a formula of arity `l.length` is
evaluation at `l` with those coordinates exchanged. -/
theorem holds_swap {j k : Nat} {l : List ℝ} (hj : j < l.length) (hk : k < l.length)
    {φ : Formula} (hφ : φ.Valid l.length) :
    holds l (Formula.swap j k φ) ↔ holds (swapList 0 j k l) φ := by
  induction φ with
  | atom p c => simp only [Formula.swap, holds, ev_swap hj hk p hφ]
  | tt | ff => rfl
  | not p ih => exact not_congr (ih hφ)
  | and p q ihp ihq => exact and_congr (ihp hφ.1) (ihq hφ.2)
  | or p q ihp ihq => exact or_congr (ihp hφ.1) (ihq hφ.2)
  | iff p q ihp ihq => exact iff_congr (ihp hφ.1) (ihq hφ.2)

/-- If `φ` has arity `l.length` and `j, k < l.length`, then `Formula.swapTo j k φ` holds at `l`
exactly when `φ` holds at `l` with coordinates `j` and `k` exchanged. -/
theorem holds_swapTo {j k : Nat} {l : List ℝ} (hj : j < l.length) (hk : k < l.length)
    {φ : Formula} (hφ : φ.Valid l.length) :
    holds l (Formula.swapTo j k φ) ↔ holds (swapList 0 j k l) φ := by
  unfold Formula.swapTo
  split
  · subst_vars
    have : swapList 0 k k l = l := by
      apply ext_getD (d := 0) (length_swapList _ _ _ _)
      intro i hi
      rw [getD_swapList (by rw [length_swapList] at hi; exact hi)]
      unfold swapIndex
      split_ifs <;> simp_all
    rw [this]
  · exact holds_swap hj hk hφ

end Hex.VirtualSubst
