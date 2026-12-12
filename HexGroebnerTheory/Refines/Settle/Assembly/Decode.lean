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

/-- `toRaw` does not read the arena's `work` field. -/
private theorem toRaw_work (field : PrimeField) (T : MonomialTable) (w : Nat) (p : Polynomial) :
    p.toRaw field { T with work := w } = p.toRaw field T := rfl

/-- **Decoding is stable.** -/
private theorem decodeBasis_stable (context : Context) (basis : Array BasisElement) (f : Flags)
    (P : Workspace → Prop) :
    Stable f P (fun L => F4.decodeBasis context L basis) (fun _ _ => True) := by
  refine Stable.congr (y := fun L => ForIn.forIn basis (#[] : Array RawPolynomial) (fun g acc =>
      Computation.spend L (g.polynomial.size * (context.variables + 1)) >>= fun _ =>
      Computation.allocate L (8 * g.polynomial.size * (context.variables + 1)) >>= fun _ =>
      (MonadState.get : Computation Workspace) >>= fun d =>
      Pure.pure (ForInStep.yield (acc.push (g.polynomial.toRaw context.field d.table)))) >>=
      fun r => Pure.pure r) ?_ fun L _ => rfl
  refine Stable.weaken (P := fun _ => True) (Q := fun _ _ => True) ?_ (fun _ _ => trivial) (fun _ _ _ => trivial)
  refine Stable.bind (Q := fun _ _ => True) ?_ fun r => Stable.pure r fun _ _ => trivial
  refine Stable.forIn_array (I := fun _ _ _ => True) (Q := fun _ _ => True) ?_ fun _ _ _ => trivial
  intro pre g suf _ acc
  refine Stable.bind (Q := fun _ _ => True) (Stable.spend _ fun _ _ => trivial) fun _ => ?_
  refine Stable.bind (Q := fun _ _ => True) (Stable.allocate _ fun _ _ => trivial) fun _ => ?_
  refine Stable.get_bind (fun L s s' _ _ _ hv => ?_) fun s₀ _ => Stable.pure _ fun _ _ => trivial
  have ht : { s.table with work := 0 } = { s'.table with work := 0 } := congrArg Values.table hv
  rw [← toRaw_work context.field s.table 0, ← toRaw_work context.field s'.table 0, ht]

end HexGroebnerTheory.Refines.Settle
