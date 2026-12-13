/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebnerTheory.Refines.Solve.Basic

@[expose] public section

/-! Back-substitution among echelon rows.

`Symbolic.interreduce` eliminates the new pivots of an F4 matrix again, with no
reducers, as targets in strictly decreasing leading-column order. When every
target yields a pivot, `EchelonSpec` forces the pivot attribution: the `i`-th
created pivot comes from the `i`-th target, keeps its leading column, and
vanishes below it (`created_lead`). Together with `EchelonSpec.created` this
makes the pivots fully reduced among themselves (`back_reduced`): no pivot has
an entry in another pivot's leading column. -/

noncomputable section

namespace HexGroebnerTheory.Refines.Solve
open Hex.Groebner Rows Elimination

variable {field : PrimeField}

/-- Vectors vanishing at every column below `L`. -/
def zeroBelow (field : PrimeField) (L : Nat) : Submodule (K field) (ℕ →₀ K field) where
  carrier := {w | ∀ c < L, w c = 0}
  add_mem' ha hb c hc := by simp [ha c hc, hb c hc]
  zero_mem' c _ := rfl
  smul_mem' a w hw c hc := by simp [hw c hc]

/-- A valid nonzero row is nonzero at its leading column. -/
theorem rowVec_lead_ne {columns : Nat} {r : SparseRow} (hv : RowValid field columns r)
    (hpos : 0 < r.size) : rowVec field r (lead r) ≠ 0 := by
  rw [show lead r = column r 0 from rfl, rowVec_apply_column field columns r hv 0 hpos]
  have hp := hv.coeff_pos 0 hpos
  have hlt := hv.coeff_lt 0 hpos
  rw [Ne, ZMod.natCast_eq_zero_iff]
  intro hdvd
  exact absurd (Nat.le_of_dvd hp hdvd) (Nat.not_le_of_lt hlt)

/-- A valid row vanishing below `L` and nonzero at `L` has leading column `L`. -/
theorem lead_eq_of_first_nonzero {columns : Nat} {r : SparseRow} (hv : RowValid field columns r) {L : Nat}
    (hz : ∀ c < L, rowVec field r c = 0) (hL : rowVec field r L ≠ 0) : lead r = L := by
  have hpos : 0 < r.size := by
    by_contra h0
    exact hL (rowVec_apply_eq_zero field r L fun k hk => absurd hk (by omega))
  rcases Nat.lt_trichotomy (lead r) L with h | h | h
  · exact absurd (hz _ h) (rowVec_lead_ne hv hpos)
  · exact h
  · exact absurd (rowVec_apply_lt_lead field columns r hv L h) hL

/-- A strictly increasing self-map of `[0, n)` is the identity. -/
theorem strictMono_eq_id {n : Nat} {f : Nat → Nat} (hf : ∀ i j, i < j → j < n → f i < f j)
    (hlt : ∀ i < n, f i < n) : ∀ i < n, f i = i := by
  have hge : ∀ i < n, i ≤ f i := by
    intro i
    induction i with
    | zero => intro _; omega
    | succ i ih => intro hi; have := ih (by omega); have := hf i (i + 1) (by omega) hi; omega
  have hle : ∀ k, ∀ i < n, i + k = n - 1 → f i + k ≤ n - 1 := by
    intro k
    induction k with
    | zero => intro i hi _; have := hlt i hi; omega
    | succ k ih => intro i hi he; have := ih (i + 1) (by omega) (by omega); have := hf i (i + 1) (by omega) (by omega); omega
  intro i hi
  have := hge i hi; have := hle (n - 1 - i) i hi (by omega); omega

/-- With no reducers, every pivot is a target pivot. -/
theorem fromTarget_of_empty {columns : Nat} {targets : Array SparseRow} {E : Hex.Groebner.Echelon}
    (hE : EchelonSpec field columns #[] targets E) : ∀ q ∈ E.rows, q.fromTarget = true := by
  intro q hq
  by_contra hft
  simp only [Bool.not_eq_true] at hft
  have hmem : rowVec field q.row ∈ Submodule.span (K field) (pivotVecs field E.rows false) :=
    Submodule.subset_span ⟨q, hq, hft, rfl⟩
  rw [hE.reducer_span] at hmem
  have hvecs : vecs field #[] = ∅ := by ext v; simp [vecs]
  rw [hvecs, Submodule.span_empty, Submodule.mem_bot] at hmem
  have := rowVec_lead_ne (hE.valid q hq) (hE.monic q hq).1
  rw [hmem] at this
  exact this rfl

/-- Pivots of a back-substitution whose targets all yield pivots, in creation
order: pivot `i` comes from target `i`, vanishes below its leading column, and
keeps that leading column. -/
theorem created_lead {columns : Nat} {targets : Array SparseRow} {E : Hex.Groebner.Echelon}
    (hE : EchelonSpec field columns #[] targets E) (hsize : E.rows.size = targets.size)
    (hvalid : ∀ i (hi : i < targets.size), RowValid field columns targets[i] ∧ 0 < targets[i].size)
    (hdec : ∀ i j (hij : i < j) (hj : j < targets.size), lead targets[j] < lead (targets[i]'(by omega))) :
    ∃ order : List Pivot, order.Perm E.rows.toList ∧ ∃ hlen : order.length = targets.size,
      (∀ i (hi : i < order.length), lead order[i].row = lead (targets[i]'(hlen ▸ hi)) ∧
        ∀ c < lead (targets[i]'(hlen ▸ hi)), rowVec field order[i].row c = 0) ∧
      ∀ i j (hj : j < i) (hi : i < order.length),
        rowVec field order[i].row (lead (order[j]'(by omega)).row) = 0 := by
  have hp : Fact field.modulus.toNat.Prime := ⟨fieldPrime field⟩
  obtain ⟨order, origin, hperm, hmono, hcr⟩ := hE.created
  have hfilt : E.rows.toList.filter (·.fromTarget) = E.rows.toList :=
    List.filter_eq_self.mpr fun q hq => by simpa using fromTarget_of_empty hE q (by simpa using hq)
  rw [hfilt] at hperm
  have hlen : order.length = targets.size := by rw [hperm.length_eq]; simpa using hsize
  have horig : ∀ i < order.length, origin i = i :=
    strictMono_eq_id hmono fun i hi => hlen ▸ (hcr i hi).1
  refine ⟨order, hperm, hlen, ?_, fun i j hj hi => (hcr i hi).2.2.2.2 j hj⟩
  -- Strong induction on the creation index.
  have key : ∀ i (hi : i < order.length),
      (∀ c < lead (targets[i]'(hlen ▸ hi)), rowVec field order[i].row c = 0) ∧
        rowVec field order[i].row (lead (targets[i]'(hlen ▸ hi))) ≠ 0 := by
    intro i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      intro hi
      obtain ⟨_, hm0, hmp, ⟨v, hv, heq⟩, _⟩ := hcr i hi
      have hti : targets[origin i]! = targets[i]'(hlen ▸ hi) := by
        rw [horig i hi, getElem!_pos targets i (hlen ▸ hi)]
      rw [hti] at heq
      set L := lead (targets[i]'(hlen ▸ hi))
      -- Every earlier pivot vanishes at and below `L`.
      have hvz : v ∈ zeroBelow field (L + 1) := by
        refine (Submodule.span_le.mpr ?_) hv
        rintro w (hw | ⟨j, hj, rfl⟩)
        · simp [vecs] at hw
        · intro c hc
          have hlt := hdec j i hj (hlen ▸ hi)
          exact (ih j hj (by omega)).1 c (by omega)
      have hm : ((order[i].multiplier.toNat : ℕ) : K field) ≠ 0 := by
        rw [Ne, ZMod.natCast_eq_zero_iff]
        intro hd; exact absurd (Nat.le_of_dvd hm0 hd) (by omega)
      have ht := hvalid i (hlen ▸ hi)
      refine ⟨fun c hc => ?_, ?_⟩
      · rw [heq, Finsupp.smul_apply, Finsupp.sub_apply,
          rowVec_apply_lt_lead field columns _ ht.1 c hc, hvz c (by omega)]
        simp
      · rw [heq, Finsupp.smul_apply, Finsupp.sub_apply, hvz L (by omega), sub_zero, smul_eq_mul]
        exact mul_ne_zero hm (rowVec_lead_ne ht.1 ht.2)
  intro i hi
  have hq : order[i] ∈ E.rows := by
    rw [← Array.mem_toList_iff, ← hperm.mem_iff]; exact List.getElem_mem hi
  exact ⟨lead_eq_of_first_nonzero (hE.valid _ hq) (key i hi).1 (key i hi).2, (key i hi).1⟩

/-- Back-substitution: when every target yields a pivot and the targets have
strictly decreasing leading columns, no pivot has an entry in the leading
column of another. -/
theorem back_reduced {columns : Nat} {targets : Array SparseRow} {E : Hex.Groebner.Echelon}
    (hE : EchelonSpec field columns #[] targets E) (hsize : E.rows.size = targets.size)
    (hvalid : ∀ i (hi : i < targets.size), RowValid field columns targets[i] ∧ 0 < targets[i].size)
    (hdec : ∀ i j (hij : i < j) (hj : j < targets.size), lead targets[j] < lead (targets[i]'(by omega))) :
    ∀ q ∈ E.rows, ∀ q' ∈ E.rows, lead q.row ≠ lead q'.row → rowVec field q.row (lead q'.row) = 0 := by
  obtain ⟨order, hperm, hlen, hlead, hback⟩ := created_lead hE hsize hvalid hdec
  intro q hq q' hq' hne
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (hperm.mem_iff.mpr (Array.mem_toList_iff.mpr hq))
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (hperm.mem_iff.mpr (Array.mem_toList_iff.mpr hq'))
  rcases Nat.lt_trichotomy j i with h | rfl | h
  · exact hback i j h hi
  · exact absurd rfl hne
  · rw [(hlead j hj).1]
    exact (hlead i hi).2 _ (hdec i j h (hlen ▸ hj))

end HexGroebnerTheory.Refines.Solve
