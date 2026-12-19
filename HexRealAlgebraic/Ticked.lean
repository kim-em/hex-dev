/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexRealAlgebraic.Roots
public import HexNumberField.Ticked

public section

/-!
Ticked twin of `ZPoly.realAlgebraicRoots`, through `ZPoly.algebraicRootsM?`. The reality
filter and the final sort each run between two ticks.
-/

namespace Hex

namespace ZPoly

variable {m : Type → Type} [Monad m]

/-- `realAlgebraicRoots` through `algebraicRootsM?`. -/
@[expose] def realAlgebraicRootsM (tick : m Unit) (p : ZPoly) :
    m {r : Array RealAlgebraicNumber // r = p.realAlgebraicRoots} := do
  let r ← algebraicRootsM? tick p
  tick
  let real := (r.1.getD (Hex.panicWith #[] "ZPoly.algebraicRoots: certification failed")).filterMap
    RealAlgebraicNumber.ofAlgebraic?
  tick
  pure ⟨(real.toList.mergeSort fun a b => decide (a ≤ b)).toArray, by
    simp only [real, r.2]; rw [realAlgebraicRoots, algebraicRoots]⟩

end ZPoly

end Hex
