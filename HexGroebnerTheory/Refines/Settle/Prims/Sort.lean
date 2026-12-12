/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebnerTheory.Refines.Settle.Stable
public import HexGroebnerTheory.Refines.Sort
import all HexGroebner.Runtime
import all HexGroebner.Monomial
import all HexGroebnerTheory.Refines.Sort

/-! Stability of `Computation.sort`: the merge sort reads the arena only
through monomial comparisons, which ignore its cumulative work. -/

@[expose] public section

namespace HexGroebnerTheory.Refines.Settle
open Hex.Groebner Computation

/-- Monomial comparison ignores the arena's cumulative work. -/
theorem compare_work (T : MonomialTable) (W : Nat) :
    MonomialTable.compare { T with work := W } = MonomialTable.compare T := by rfl

private theorem mergeRuns_work (T : MonomialTable) (W : Nat) (order : TermOrder) (source : Array Nat)
    (middle stop : Nat) : ∀ k destination left right out, stop - out = k →
      MonomialTable.mergeRuns { T with work := W } order source middle stop destination left right out =
        MonomialTable.mergeRuns T order source middle stop destination left right out := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro destination left right out hk
    conv_lhs => rw [MonomialTable.mergeRuns]
    conv_rhs => rw [MonomialTable.mergeRuns]
    rw [compare_work]
    split
    · split
      · exact ih (stop - (out + 1)) (by omega) _ _ _ _ rfl
      · exact ih (stop - (out + 1)) (by omega) _ _ _ _ rfl
    · rfl

private theorem mergeRuns_eq (T : MonomialTable) (W : Nat) :
    MonomialTable.mergeRuns { T with work := W } = MonomialTable.mergeRuns T := by
  funext order source middle stop destination left right out
  exact mergeRuns_work T W order source middle stop _ destination left right out rfl

private theorem sortIds_work (T : MonomialTable) (W : Nat) (order : TermOrder) (ids : Array Nat) :
    Computation.sortIds { T with work := W } order ids = Computation.sortIds T order ids := by
  rw [Computation.sortIds, Computation.sortIds, MonomialTable.sortDescending_eq,
    MonomialTable.sortDescending_eq]
  unfold MonomialTable.sortPortable
  rw [mergeRuns_eq]

/-- Coherence ignores the arena's cumulative work. -/
theorem Coherent.work {T : MonomialTable} {n : Nat} (h : Coherent T n) (W : Nat) :
    Coherent { T with work := W } n :=
  ⟨h.arity, h.exponents, h.metadata, h.count, h.degree, h.mask, h.injective⟩

/-- **Sorting is stable**, with result a permutation of the identifiers in
non-increasing order; every property `R` of the unchanged arena and support
scratch is kept. -/
theorem Stable.sort (f : Flags) (context : Context) (ids : Array Nat) (v₀ : Values)
    (R : MonomialTable → SupportWorkspace → Prop) :
    Stable f (fun s => values s = v₀ ∧ Coherent s.table context.variables ∧ R s.table s.support)
      (fun L => Computation.sort context L ids)
      (fun r s => r.toList.Perm ids.toList ∧
        (∀ {i j : Nat} (hij : i < j) (hj : j < r.size),
          s.table.compare context.order r[j] r[i] ≠ .gt) ∧
        Coherent s.table context.variables ∧ R s.table s.support) := by
  unfold Computation.sort
  refine Stable.get_bind (fun L s s' _ _ _ hv => ?_) fun s₀ hs₀ => ?_
  · have h := congrArg (fun v : Values => Computation.sortIds v.table context.order ids) hv
    simp only [values, sortIds_work] at h
    simp only [h]
  · refine Stable.bind (Q := fun _ s => (Coherent s.table context.variables ∧ R s.table s.support) ∧
        values s = values s₀) (Stable.spend _ fun _ h => ⟨h.1.2, h.2⟩) fun _ =>
      Stable.pure _ fun s ⟨⟨hT, hR⟩, hv⟩ => ?_
    have hc : s.table.compare = s₀.table.compare := by
      have := congrArg (fun v : Values => MonomialTable.compare v.table) hv
      simpa only [values, compare_work] using this
    have hT₀ : Coherent (values s₀).table context.variables := by
      rw [← hv]; exact Coherent.work hT 0
    rw [hc, ← compare_work s₀.table 0, ← sortIds_work s₀.table 0]
    exact ⟨sortIds_perm hT₀ _ _, fun hij hj => sortIds_sorted hT₀ _ _ hij hj, hT, hR⟩

end HexGroebnerTheory.Refines.Settle
