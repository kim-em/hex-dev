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
      Computation.mergeRuns { T with work := W } order source middle stop destination left right out =
        Computation.mergeRuns T order source middle stop destination left right out := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro destination left right out hk
    conv_lhs => rw [Computation.mergeRuns]
    conv_rhs => rw [Computation.mergeRuns]
    rw [compare_work]
    split
    · split
      · exact ih (stop - (out + 1)) (by omega) _ _ _ _ rfl
      · exact ih (stop - (out + 1)) (by omega) _ _ _ _ rfl
    · rfl

private theorem mergeRuns_eq (T : MonomialTable) (W : Nat) :
    Computation.mergeRuns { T with work := W } = Computation.mergeRuns T := by
  funext order source middle stop destination left right out
  exact mergeRuns_work T W order source middle stop _ destination left right out rfl

private theorem sortIds_work (T : MonomialTable) (W : Nat) (order : TermOrder) (ids : Array Nat) :
    Computation.sortIds { T with work := W } order ids = Computation.sortIds T order ids := by
  unfold Computation.sortIds
  rw [mergeRuns_eq]

/-- Coherence ignores the arena's cumulative work. -/
theorem Coherent.work {T : MonomialTable} {n : Nat} (h : Coherent T n) (W : Nat) :
    Coherent { T with work := W } n :=
  ⟨h.arity, h.exponents, h.metadata, h.count, h.degree, h.mask, h.injective⟩

/-- **Sorting is stable**, with result the identifiers in non-increasing order
on a coherent arena. -/
theorem Stable.sort (f : Flags) (context : Context) (ids : Array Nat) (v₀ : Values) :
    Stable f (fun s => values s = v₀) (fun L => Computation.sort context L ids)
      (fun r _ => ∀ n, Coherent v₀.table n → r.toList.Perm ids.toList ∧
        ∀ {i j : Nat} (hij : i < j) (hj : j < r.size),
          v₀.table.compare context.order r[j] r[i] ≠ .gt) := by
  unfold Computation.sort
  refine Stable.get_bind (fun L s s' _ _ _ hv => ?_) fun s₀ hs₀ => ?_
  · have h := congrArg (fun v : Values => Computation.sortIds v.table context.order ids) hv
    simp only [values, sortIds_work] at h
    simp only [h]
  · refine Stable.bind (Q := fun _ _ => True) (Stable.spend _ fun _ _ => trivial) fun _ =>
      Stable.pure _ fun _ _ => ?_
    subst hs₀
    intro n hT
    rw [← sortIds_work s₀.table 0]
    exact ⟨sortIds_perm hT _ _, fun hij hj => sortIds_sorted hT _ _ hij hj⟩

end HexGroebnerTheory.Refines.Settle
