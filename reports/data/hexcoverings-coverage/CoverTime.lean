/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

import HexCoverings
import HexCoverings.Corpus

/-!
Paired timing harness for the coverage change: `search` and `solve` on the bench's `atoms k`
family (a covering of `x` with `Θ(k)` cells) and `solve` on the HexCoverings corpus. Usage:
`hexcoverings_cover_time <trial> <order> <arm>`; one CSV line `trial,order,arm,case,ns,result`
per case (the result field has no commas).
-/

open Hex Hex.RealFormula Hex.Coverings

def atomsK (k : Nat) : QF 1 :=
  let x : RealFormula.Poly 1 := MvPoly.X 0
  let c (i : Int) : RealFormula.Poly 1 := MvPoly.C i
  let at' (p : RealFormula.Poly 1) (r : Cmp) : QF 1 := .atom ⟨p, r⟩
  let atoms := [at' x .ge, at' (x - c k) .le] ++
    (List.range k).map fun (i : Nat) => at' ((x - c i) * (x - c ((i : Int) + 1))) .gt
  atoms.foldr (fun a acc => .and a acc) .tt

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
  for k in [16, 32, 64, 128, 256] do
    let φ := atomsK k
    line s!"searchAtoms-{k}" fun _ => pure (searchTag (search φ))
    line s!"solveAtoms-{k}" fun _ => pure (outcomeTag (solve φ))
  for c in Hex.Coverings.Corpus.all do
    line s!"solve-{c.name}" fun _ => pure (outcomeTag (solve c.formula))
  return 0
