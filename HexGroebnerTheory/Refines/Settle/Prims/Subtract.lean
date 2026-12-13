/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebnerTheory.Refines.Settle.Prims.Arith
public import HexGroebnerTheory.Refines.Settle.Prims.Sort
public import HexGroebnerTheory.Refines.Multiply.Subtract
import all HexGroebner.Polynomial
import all HexGroebner.Runtime

/-! Stability of `Polynomial.subtract`: the merge reads the arena only through
monomial comparisons. The postcondition is that of `Subtract.subtract_spec`. -/

@[expose] public section

namespace HexGroebnerTheory.Refines.Settle
open Hex.Groebner Computation

private theorem subtract_any (f : Flags) (context : Context) (p q : Hex.Groebner.Polynomial) :
    Stable f (fun _ => True) (fun L => Hex.Groebner.Polynomial.subtract context L p q)
      (fun _ _ => True) := by
  unfold Hex.Groebner.Polynomial.subtract
  refine Stable.get_bind (fun L s s' _ _ _ hv => ?_) fun s₀ _ => ?_
  · have hc := congrArg (fun v : Values => MonomialTable.compare v.table) hv
    simp only [values, compare_work] at hc
    simp only [hc]
  refine Stable.bind (Q := fun _ _ => True) (Stable.spend _ fun _ _ => trivial) fun _ => ?_
  refine Stable.bind (Q := fun _ _ => True) (Stable.allocate _ fun _ _ => trivial) fun _ => ?_
  refine Stable.bind (Q := fun _ _ => True) ?_ fun _ => Stable.pure _ fun _ _ => trivial
  refine Stable.forIn_range (Nat.zero_le _) (fun _ _ _ => True) (fun _ _ => True) ?_ fun _ _ _ => trivial
  intro k _ _ acc
  refine Stable.ite (fun _ => Stable.pure _ fun _ _ => trivial) fun _ => ?_
  dsimp only
  generalize (if acc.2.1 ≥ p.size then Ordering.lt else if acc.2.2 ≥ q.size then Ordering.gt else
    s₀.table.compare context.order (p.monomial acc.2.1) (q.monomial acc.2.2)) = o
  cases o with
  | lt => exact Stable.pure _ fun _ _ => trivial
  | gt => exact Stable.pure _ fun _ _ => trivial
  | eq => exact Stable.ite (fun _ => Stable.pure _ fun _ _ => trivial) fun _ => Stable.pure _ fun _ _ => trivial

/-- **Subtraction is stable**, with result the canonical difference
(`Subtract.subtract_spec`); every property `R` of the unchanged arena and
support scratch is kept. -/
theorem Stable.subtract (f : Flags) (context : Context) (p q : Hex.Groebner.Polynomial)
    (R : MonomialTable → SupportWorkspace → Prop) :
    Stable f (fun s => R s.table s.support ∧ Coherent s.table context.variables ∧
        Canonical context s.table p ∧ Canonical context s.table q)
      (fun L => Hex.Groebner.Polynomial.subtract context L p q)
      (fun r s => Canonical context s.table r ∧
        denotePoly context s.table r = denotePoly context s.table p - denotePoly context s.table q ∧
        R s.table s.support) := by
  refine (Stable.and_post ((subtract_any f context p q).weaken (fun _ _ => trivial) fun _ _ h => h)
    fun s L r s' ⟨hR, hT, hp, hq⟩ _ hrun => ?_).weaken (fun _ h => h) fun _ _ h => h.2
  obtain ⟨h1, h2, h3, h4⟩ := Subtract.subtract_spec hT hp hq hrun
  rw [h1, h2]
  exact ⟨h3, h4, hR⟩

end HexGroebnerTheory.Refines.Settle
