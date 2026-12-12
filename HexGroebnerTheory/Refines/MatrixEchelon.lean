/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebnerTheory.Refines.MatrixRows
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

@[expose] public section

/-! Leading columns of an echelon basis.

For valid monic rows with pairwise distinct leading columns, the leading
(smallest) column of every nonzero vector of their span is the leading column
of one of the rows. -/

noncomputable section

namespace HexGroebnerTheory.Refines.Rows
open Hex.Groebner

/-- The leading column of a nonzero vector in the span of valid monic rows with
distinct leading columns is a row's leading column. -/
theorem lead_of_span (field : PrimeField) (columns : Nat) (f : ℕ → SparseRow) (n : ℕ)
    (hvalid : ∀ i < n, RowValid field columns (f i)) (hmonic : ∀ i < n, Monic field (f i))
    (hinj : ∀ i < n, ∀ j < n, lead (f i) = lead (f j) → i = j)
    (v : ℕ →₀ K field)
    (hv : v ∈ Submodule.span (K field) ((fun i => rowVec field (f i)) '' Set.Ico 0 n))
    (c : ℕ) (hc : v c ≠ 0) (hbelow : ∀ j < c, v j = 0) :
    ∃ i < n, lead (f i) = c := by
  obtain ⟨l, hl, rfl⟩ := (Finsupp.mem_span_image_iff_linearCombination (K field)).mp hv
  rw [Finsupp.mem_supported] at hl
  have hsupp : ∀ i ∈ l.support, i < n := fun i hi => (Set.mem_Ico.mp (hl hi)).2
  have heval : ∀ x, Finsupp.linearCombination (K field) (fun i => rowVec field (f i)) l x =
      ∑ i ∈ l.support, l i * rowVec field (f i) x := by
    intro x
    rw [Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.finsetSum_apply]
    simp
  rcases l.support.eq_empty_or_nonempty with hempty | hne
  · exfalso; apply hc; rw [heval, hempty, Finset.sum_empty]
  obtain ⟨i0, hi0, hmin⟩ := l.support.exists_min_image (fun i => lead (f i)) hne
  have hn0 := hsupp i0 hi0
  have hlow : ∀ x < lead (f i0), Finsupp.linearCombination (K field)
      (fun i => rowVec field (f i)) l x = 0 := by
    intro x hx
    rw [heval]
    apply Finset.sum_eq_zero
    intro i hi
    rw [rowVec_apply_lt_lead field columns (f i) (hvalid i (hsupp i hi)) x
      (lt_of_lt_of_le hx (hmin i hi)), mul_zero]
  have hat : Finsupp.linearCombination (K field) (fun i => rowVec field (f i)) l (lead (f i0)) ≠ 0 := by
    rw [heval, Finset.sum_eq_single i0]
    · have hm := hmonic i0 hn0
      have := rowVec_apply_column field columns (f i0) (hvalid i0 hn0) 0 hm.1
      rw [show column (f i0) 0 = lead (f i0) from rfl, hm.2] at this
      rw [this]
      simpa using Finsupp.mem_support_iff.mp hi0
    · intro i hi hne'
      have hle := hmin i hi
      have hlt : lead (f i0) < lead (f i) := by
        rcases Nat.lt_or_eq_of_le hle with h | h
        · exact h
        · exact absurd (hinj i (hsupp i hi) i0 hn0 h.symm) hne'
      rw [rowVec_apply_lt_lead field columns (f i) (hvalid i (hsupp i hi)) _ hlt, mul_zero]
    · intro h; exact absurd hi0 h
  refine ⟨i0, hn0, ?_⟩
  rcases Nat.lt_trichotomy (lead (f i0)) c with h | h | h
  · exact absurd (hbelow _ h) hat
  · exact h
  · exact absurd (hlow c h) hc

/-- info: 'HexGroebnerTheory.Refines.Rows.lead_of_span' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lead_of_span

end HexGroebnerTheory.Refines.Rows
