/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

import HexCoverings
import HexCoverings.Corpus

/-!
Paired timing harness for the rational-sample change: `search` and `solve` on the bench's
coefficient family (`B x - (B + 1) ≥ 0 ∧ (B + 1) x - (B + 2) ≤ 0`, `B = 2^b + 1`) and `solve`
on the HexCoverings corpus. Usage: `hexcoverings_rat_time <trial> <order> <arm>`; one CSV line
`trial,order,arm,case,ns,result` per case (the result field has no commas).
-/

open Hex Hex.RealFormula Hex.Coverings

def coefficientQF (b : Nat) : QF 1 :=
  let x : RealFormula.Poly 1 := MvPoly.X 0
  let c (i : Int) : RealFormula.Poly 1 := MvPoly.C i
  let B : Int := 2 ^ b + 1
  .and (.atom ⟨c B * x - c (B + 1), .ge⟩) (.and (.atom ⟨c (B + 1) * x - c (B + 2), .le⟩) .tt)

def searchTag {n : Nat} : SearchOutcome n → String
  | .sat _ => "sat"
  | .unsat c => s!"unsat:{c.length}"
  | .unknown r => s!"unknown:{r.length}"

def outcomeTag {n : Nat} : Outcome n → String
  | .sat _ => "sat"
  | .unsat _ _ => "unsat"
  | .unknown r => s!"unknown:{r.length}"

def main (args : List String) : IO UInt32 := do
  let [trial, order, arm] := args | IO.eprintln "usage: <trial> <order> <arm>"; return 2
  let line (case : String) (f : Unit → IO String) : IO Unit := do
    let t0 ← IO.monoNanosNow
    let r ← f ()
    let t1 ← IO.monoNanosNow
    IO.println s!"{trial},{order},{arm},{case},{t1 - t0},{r}"
    (← IO.getStdout).flush
  for b in [256, 1024, 4096, 16384] do
    let φ := coefficientQF b
    line s!"searchCoefficient-{b}" fun _ => pure (searchTag (search φ))
    line s!"solveCoefficient-{b}" fun _ => pure (outcomeTag (solve φ))
  for c in Hex.Coverings.Corpus.all do
    line s!"solve-{c.name}" fun _ => pure (outcomeTag (solve c.formula))
  return 0
