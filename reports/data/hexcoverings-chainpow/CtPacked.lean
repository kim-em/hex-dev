/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

import HexCoverings
open Hex Hex.RealFormula Hex.Coverings Hex.Coverings.Chain

-- A pair whose point exceeds `Kron.maxBits`, so `certify` checks it packed: three base variables
-- of degree 1500 in the leading coefficient of `g`.
def mono (a b c : Nat) : Mono 3 := ⟨#[a, b, c], rfl⟩
def P (ts : List ((Nat × Nat × Nat) × Int)) : Poly 3 :=
  MvPoly.ofTerms (ts.map fun ((a, b, c), k) => (mono a b c, k))
def f (D : Nat) : DensePoly (Poly 3) :=
  DensePoly.ofList ([P [((0, 1, 0), 1)], P [((1, 0, 0), 1)]] ++ List.replicate (D - 2) 0 ++ [1])
def g (e : Nat) : DensePoly (Poly 3) :=
  DensePoly.ofList [1, 1, P [((e, 0, 0), 1), ((0, e, 0), 1), ((0, 0, e), 1), ((0, 0, 0), 1)]]

@[noinline] def tm (act : Unit → α) : IO (α × Nat) := do
  let t0 ← IO.monoNanosNow
  let r := act ()
  let t1 ← IO.monoNanosNow
  return (r, t1 - t0)

def main : IO Unit := do
  let D ← (IO.mkRef 6) >>= (·.get)
  let e ← (IO.mkRef 1500) >>= (·.get)
  let f := f D
  let g := g e
  let cf := coeffLists f
  let cg := coeffLists g
  let cert := produce f g
  let pt := Kron.pointFor 3 cf cg cert
  let wp : Witness := ⟨cf, cg, cert, none⟩
  for r in [0:15] do
    let (a, ta) ← tm fun _ => Chain.check 3 cf cg cert
    let (c, tc) ← tm fun _ => certify f g
    let (d, td) ← tm fun _ => checkFor 3 wp cf cg
    IO.println ("{" ++ s!"\"fam\":\"packed3\",\"round\":{r},\"bits\":{pt.bits},\"chain_check_ns\":{ta},\"certify_ns\":{tc},\"checkFor_packed_ns\":{td},\"point\":{(c.1.bind (·.point)).isSome},\"ok\":{a.isSome && c.1.isSome && d.isSome}" ++ "}")

#eval main
