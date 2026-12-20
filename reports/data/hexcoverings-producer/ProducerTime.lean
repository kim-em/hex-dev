/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

import HexCoverings
import HexCAD
import HexCoverings.Corpus
import HexCAD.Corpus

/-!
Paired timing harness for the producer-complexity change: the dense raw Collins projection
(`collinsRawM`), compiled `qe` on the HexCAD corpus under each operator, and `solve` on the
HexCoverings corpus. Usage: `hexcoverings_producer_time <trial> <order> <arm>`; one CSV line
`trial,order,arm,case,ns,result` per case.
-/

open Hex Hex.RealFormula Hex.Coverings

/-- `Σ_{b≤d} (b + 1 + (b mod 3 - 1) x) yᵇ`, the bench's `dense d`. -/
def dense (d : Nat) : RealFormula.Poly 2 := Id.run do
  let x : RealFormula.Poly 2 := MvPoly.X 0
  let y : RealFormula.Poly 2 := MvPoly.X 1
  let mut acc : RealFormula.Poly 2 := 0
  let mut yb : RealFormula.Poly 2 := 1
  for b in [0:d + 1] do
    acc := acc + (MvPoly.C ((b : Int) + 1) + MvPoly.C (((b % 3 : Nat) : Int) - 1) * x) * yb
    yb := yb * y
  return acc

def outcomeTag {n : Nat} : Outcome n → String
  | .sat _ => "sat"
  | .unsat _ _ => "unsat"
  | .unknown r => s!"unknown:{r.length}"

def main (args : List String) : IO UInt32 := do
  let (trial, order, arm, scale) ← match args with
    | [t, o, a] => pure (t, o, a, none)
    | [t, o, a, ds] => pure (t, o, a, some (ds.splitOn "," |>.map String.toNat!))
    | _ => IO.eprintln "usage: <trial> <order> <arm> [d,d,...]"; return 2
  let line (case : String) (f : Unit → IO String) : IO Unit := do
    let t0 ← IO.monoNanosNow
    let r ← f ()
    let t1 ← IO.monoNanosNow
    IO.println s!"{trial},{order},{arm},{case},{t1 - t0},{r}"
    (← IO.getStdout).flush
  if let some ds := scale then
    for d in ds do
      line s!"projectDense-{d}" fun _ => pure s!"{(Id.run (collinsRawM (pure ()) 1 [dense d])).length}"
    return 0
  for d in [3, 4, 5, 6] do
    let fs := [dense d]
    line s!"projectDense-{d}" fun _ => pure s!"{(Id.run (collinsRawM (pure ()) 1 fs)).length}"
  for op in [Hex.CAD.Operator.collins, .mcCallum, .lazard] do
    for c in Hex.CAD.Corpus.all do
      line s!"qe-{reprStr op}-{c.name}" fun _ => pure <|
        match Hex.CAD.qe c.formula { operator := op } with
        | .ok r => s!"ok:{reprStr r.operator}:{r.stats.cells.toList}"
        | .error e => s!"error:{e.length}"
  for c in Hex.Coverings.Corpus.all do
    line s!"solve-{c.name}" fun _ => pure (outcomeTag (solve c.formula))
  return 0
