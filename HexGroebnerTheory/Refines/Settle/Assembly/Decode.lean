/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebnerTheory.Refines.Settle.Stable
public import HexGroebner.F4
import all HexGroebner.F4
import all HexGroebner.Polynomial
import all HexGroebner.Monomial

@[expose] public section

/-! Stability of `F4.decodeBasis`, the final step of the F4 driver: for every
basis and every flag class, decoding is `Stable` from every workspace. Each
polynomial charges its exponent visits and reserves its raw payload; reading
the arena does not depend on its `work` field. Private, like `decodeBasis`. -/

namespace HexGroebnerTheory.Refines.Settle
open Hex.Groebner Computation

/-- **Decoding is stable.** -/
private theorem decodeBasis_stable (context : Context) (basis : Array BasisElement) (f : Flags)
    (P : Workspace → Prop) :
    Stable f P (fun L => F4.decodeBasis context L basis) (fun _ _ => True) := by
  unfold F4.decodeBasis
  dsimp only
  refine Stable.get_bind (fun L s s' _ _ _ hv => ?_) fun s₀ _ => ?_
  · have ht : { s.table with work := 0 } = { s'.table with work := 0 } := congrArg Values.table hv
    have hc : s.table.count = s'.table.count := by
      have := congrArg MonomialTable.count ht; exact this
    have he : ∀ id, s.table.exponentsAt id = s'.table.exponentsAt id := fun id => by
      have := congrArg (fun T : MonomialTable => T.exponentsAt id) ht; exact this
    simp only [hc, he]
  refine Stable.weaken (P := fun _ => True) (Q := fun _ _ => True) ?_ (fun _ _ => trivial) (fun _ _ _ => trivial)
  refine Stable.bind (Q := fun _ _ => True) ?_ fun r => Stable.pure r.2 fun _ _ => trivial
  refine Stable.forIn_array (I := fun _ _ _ => True) (Q := fun _ _ => True) ?_ fun _ _ _ => trivial
  intro pre g suf _ acc
  refine Stable.bind (Q := fun _ _ => True) (Stable.spend _ fun _ _ => trivial) fun _ => ?_
  refine Stable.bind (Q := fun _ _ => True) (Stable.allocate _ fun _ _ => trivial) fun _ => ?_
  refine Stable.bind (Q := fun _ _ => True) ?_ fun r => Stable.pure _ fun _ _ => trivial
  refine Stable.forIn_range (Nat.zero_le _) (fun _ _ _ => True) (fun _ _ => True) ?_ fun _ _ _ => trivial
  intro i _ _ b
  split <;> exact Stable.bind (Q := fun _ _ => True) (Stable.pure _ fun _ _ => trivial)
    fun _ => Stable.pure _ fun _ _ => trivial

end HexGroebnerTheory.Refines.Settle
