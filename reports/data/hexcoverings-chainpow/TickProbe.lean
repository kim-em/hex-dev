/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

import HexCoverings
open Hex Hex.RealFormula Hex.Coverings Hex.Coverings.Chain

def mono (a b : Nat) : Mono 2 := ⟨#[a, b], rfl⟩
def P (ts : List ((Nat × Nat) × Int)) : Poly 2 := MvPoly.ofTerms (ts.map fun ((a, b), c) => (mono a b, c))
def f (D : Nat) : DensePoly (Poly 2) := DensePoly.ofList ([P [((0, 1), 1)], P [((1, 0), 1)]] ++ List.replicate (D - 2) 0 ++ [1])
def g (_D : Nat) : DensePoly (Poly 2) := DensePoly.ofList [1, 1, P [((1, 0), 1), ((0, 1), 1), ((0, 0), 1)]]

def run (D bitsLog stopAt : Nat) : IO Unit := do
  let f := f D; let g := g D
  let cf := coeffLists f; let cg := coeffLists g
  let cert := produce f g
  let pt0 := Kron.pointFor 2 cf cg cert
  let prod := (pt0.vars.map Prod.snd).foldl (· * ·) 1
  let pt : Kron.Point := ⟨2 ^ bitsLog / prod, pt0.vars⟩
  for (name, act) in [("kron-wide", fun (t : ExceptT String IO Unit) => (Kron.checkM t 2 pt cf cg cert).run),
                      ("packed", fun t => (checkM t 2 cf cg cert).run)] do
    let n ← IO.mkRef 0
    let last ← IO.mkRef (← IO.monoNanosNow)
    let gap ← IO.mkRef 0
    let tick : ExceptT String IO Unit := do
      let now ← IO.monoNanosNow
      gap.modify (max · (now - (← last.get)))
      last.set now
      n.modify (· + 1)
      if (← n.get) ≥ stopAt then throw "stop"
    let t0 ← IO.monoNanosNow
    last.set t0
    let r ← act tick
    let t1 ← IO.monoNanosNow
    IO.println s!"D={D} bits=2^{bitsLog} {name} stopAt={stopAt} ticks={← n.get} result={match r with | .error e => e | .ok o => toString o.isSome} ms={(t1 - t0).toFloat / 1e6} maxGapMs={(← gap.get).toFloat / 1e6}"

#eval do
  run 16 28 2
  run 16 28 1000000
  run 64 20 50
