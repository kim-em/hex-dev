/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

import HexCoverings
open Hex Hex.RealFormula Hex.Coverings Hex.Coverings.Chain

-- Variables: x is the main (DensePoly) variable; coefficients are `Poly 2` in y = x₀, z = x₁.
def mono (a b : Nat) : Mono 2 := ⟨#[a, b], rfl⟩
def P (ts : List ((Nat × Nat) × Int)) : Poly 2 := MvPoly.ofTerms (ts.map fun ((a, b), c) => (mono a b, c))
def D0 : Nat := 16
-- f = x^D + y·x + z
def f (D : Nat) : DensePoly (Poly 2) := DensePoly.ofList ([P [((0, 1), 1)], P [((1, 0), 1)]] ++ List.replicate (D - 2) 0 ++ [1])
-- g = lc·x² + x + 1
def g (_D : Nat) : DensePoly (Poly 2) := DensePoly.ofList [1, 1, P [((1, 0), 1), ((0, 1), 1), ((0, 0), 1)]]

@[noinline] def tm (label : String) (act : Unit → α) : IO α := do
  let t0 ← IO.monoNanosNow
  let r := act ()
  let t1 ← IO.monoNanosNow
  IO.println s!"{label} interpreted_ms={(t1 - t0).toFloat / 1e6}"
  return r

def main : IO Unit := do
  let D ← (IO.mkRef D0) >>= (·.get)
  let f := f D
  let g := g D
  let cf := coeffLists f
  let cg := coeffLists g
  let cert := produce f g
  let pt0 := Kron.pointFor 2 cf cg cert
  let r0 ← tm "Kron.check natural" fun _ => Kron.check 2 pt0 cf cg cert
  let prod := (pt0.vars.map Prod.snd).foldl (· * ·) 1
  let W := 2 ^ 32 / prod
  let pt : Kron.Point := ⟨W, pt0.vars⟩
  IO.println s!"natural W={pt0.W} bits={pt0.bits}; wide W={W} bits={pt.bits} ok={pt.ok} cap={Kron.maxBits}"
  let r ← tm "Kron.check wide" fun _ => Kron.check 2 pt cf cg cert
  IO.println s!"wide some={r.isSome} same={r == r0}"

#eval main
